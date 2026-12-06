module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Moreira, "An Alternative Settlement
   Rule for State-of-Charge-Limited Resources in Electricity Markets", arXiv:2610.39313v1
   (2026-10-29), https://arxiv.org/abs/2610.39313. Original paper copyright (c) 2026 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_39313.Defs
import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Profit Analysis for SOC-Unlimited Conventional Generators

Formalizes the single-period day-ahead (DA) and real-time (RT) linear programs, Lagrangian and
strong LP duality, unconditional cost recovery, two-settlement nonnegativity, and capacity
sensitivity for conventional (state-of-charge-unlimited) generators.

## Main declarations

- **Standard-form LP bridge**: `Papers.arxiv_2610_39313.generatorMatrix`,
  `Papers.arxiv_2610_39313.generatorRhs`, `Papers.arxiv_2610_39313.generatorObjCoeff`,
  `Papers.arxiv_2610_39313.generatorVec`, `Papers.arxiv_2610_39313.generatorDualVec`,
  `Papers.arxiv_2610_39313.isGeneratorOptimal_iff_isPrimalOptimal`,
  `Papers.arxiv_2610_39313.isGeneratorDualOptimal_iff_isDualOptimal`.
- **Lagrangian, weak duality, and strong duality**:
  `Papers.arxiv_2610_39313.generatorLagrangian_eq`,
  `Papers.arxiv_2610_39313.generatorLagrangian_eq_dualObj_of_dualFeasible`,
  `Papers.arxiv_2610_39313.generatorLagrangian_unbounded_of_stationarity_ne`,
  `Papers.arxiv_2610_39313.generator_weakDuality`,
  `Papers.arxiv_2610_39313.exists_isGeneratorDualOptimal_of_isOptimal`,
  `Papers.arxiv_2610_39313.exists_isGeneratorOptimal_and_isDualOptimal`.
- **Cost recovery, optimal characterization, and two-settlement nonnegativity**:
  `Papers.arxiv_2610_39313.generator_profit_nonneg_of_isOptimal`,
  `Papers.arxiv_2610_39313.generator_price_ge_cost_of_pos_optimal`,
  `Papers.arxiv_2610_39313.generatorOptimalProfit`,
  `Papers.arxiv_2610_39313.generator_profit_eq_optimalProfit_of_isOptimal`,
  `Papers.arxiv_2610_39313.isGeneratorOptimal_of_gt_cost`,
  `Papers.arxiv_2610_39313.isGeneratorOptimal_of_lt_cost`,
  `Papers.arxiv_2610_39313.generatorTwoSettlementProfit_nonneg_of_isOptimal`,
  `Papers.arxiv_2610_39313.generatorTwoSettlementProfit_neg_necessary`.
- **Capacity sensitivity and intended-domain witness**:
  `Papers.arxiv_2610_39313.hasDerivAt_generatorOptimalProfit_capacity`,
  `Papers.arxiv_2610_39313.hasDerivAt_generatorOptimalNegProfit_capacity`,
  `Papers.arxiv_2610_39313.generator_intendedDomain_witness`.

## Source correspondence

Section III-A of Alexandre Moreira, *An Alternative Settlement Rule for State-of-Charge-Limited
Resources in Electricity Markets* (`arXiv:2610.39313v1`, `2026-10-29`):
- Models in Eqs. (1)–(2) and Eqs. (8)–(9), Lagrangian, minimax dual, and strong duality equality.
- Unconditional cost recovery, repaired positive-dispatch price condition (`λ ≥ C_g`),
  two-settlement total profit `TP^G_g`, and repaired necessary condition for `TP^G_g < 0`.
- Section III-B Remark capacity sensitivity derivative `HasDerivAt`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_39313

/-! ### Standard-form LP embedding for single-period generator dispatch -/

/-- Constraint matrix `[1, 1]` for the standard-form generator capacity LP `p + s = Pbar`. -/
def generatorMatrix : Matrix Unit (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

lemma generatorMatrix_def :
    generatorMatrix = Matrix.of fun (_ : Unit) (_ : Fin 2) ↦ (1 : ℝ) := by rfl

@[simp, grind =] lemma generatorMatrix_apply (i : Unit) (j : Fin 2) :
    generatorMatrix i j = 1 := by rfl

/-- Right-hand side vector `fun _ ↦ g.capacity` for the generator capacity equality. -/
def generatorRhs (g : Generator) : Unit → ℝ := fun _ ↦ g.capacity

lemma generatorRhs_def (g : Generator) : generatorRhs g = fun _ ↦ g.capacity := by rfl

@[simp, grind =] lemma generatorRhs_apply (g : Generator) (i : Unit) :
    generatorRhs g i = g.capacity := by rfl

/-- Objective coefficient vector `[-(price - g.cost), 0]` for `(p, s)` in the generator LP. -/
def generatorObjCoeff (g : Generator) (price : ℝ) : Fin 2 → ℝ :=
  fun j ↦ match j with | 0 => -(price - g.cost) | 1 => 0

lemma generatorObjCoeff_def (g : Generator) (price : ℝ) :
    generatorObjCoeff g price = fun j ↦ match j with | 0 => -(price - g.cost) | 1 => 0 := by rfl

@[simp] lemma generatorObjCoeff_zero (g : Generator) (price : ℝ) :
    generatorObjCoeff g price 0 = -(price - g.cost) := by rfl

@[simp] lemma generatorObjCoeff_one (g : Generator) (price : ℝ) :
    generatorObjCoeff g price 1 = 0 := by rfl

/-- Standard-form primal vector `[p, g.capacity - p]` corresponding to dispatch `p`. -/
def generatorVec (g : Generator) (p : ℝ) : Fin 2 → ℝ :=
  fun j ↦ match j with | 0 => p | 1 => g.capacity - p

lemma generatorVec_def (g : Generator) (p : ℝ) :
    generatorVec g p = fun j ↦ match j with | 0 => p | 1 => g.capacity - p := by rfl

@[simp] lemma generatorVec_zero (g : Generator) (p : ℝ) : generatorVec g p 0 = p := by rfl

@[simp] lemma generatorVec_one (g : Generator) (p : ℝ) :
    generatorVec g p 1 = g.capacity - p := by rfl

/-- Standard-form dual vector `fun _ ↦ -y.piOver` corresponding to `GeneratorDual`. -/
def generatorDualVec (y : GeneratorDual) : Unit → ℝ := fun _ ↦ -y.piOver

lemma generatorDualVec_def (y : GeneratorDual) :
    generatorDualVec y = fun _ ↦ -y.piOver := by rfl

@[simp, grind =] lemma generatorDualVec_apply (y : GeneratorDual) (i : Unit) :
    generatorDualVec y i = -y.piOver := by rfl

private lemma generatorVec_mulVec (g : Generator) (p : ℝ) :
    generatorMatrix *ᵥ generatorVec g p = generatorRhs g := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma generatorVec_dotProduct (g : Generator) (price p : ℝ) :
    generatorObjCoeff g price ⬝ᵥ generatorVec g p = generatorNegProfit g price p := by
  rw [generatorNegProfit_def, generatorProfit_def]
  simp only [dotProduct, Fin.sum_univ_two, generatorObjCoeff_zero, generatorObjCoeff_one,
    generatorVec_zero, generatorVec_one]
  ring

private lemma generatorDualVec_dotProduct (g : Generator) (y : GeneratorDual) :
    generatorRhs g ⬝ᵥ generatorDualVec y = generatorDualObj g y := by
  rw [generatorDualObj_def]
  simp only [dotProduct, Fintype.sum_unique, generatorRhs_apply, generatorDualVec_apply]
  ring

private lemma generatorVec_eq_of_isPrimalFeasible {g : Generator} {x : Fin 2 → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible generatorMatrix (generatorRhs g) x) :
    x = generatorVec g (x 0) ∧ IsGeneratorFeasible g (x 0) := by
  have hsum : x 0 + x 1 = g.capacity := by
    have h0 := congrFun hx.mulVec_eq ()
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hx1 : x 1 = g.capacity - x 0 := by linarith
  refine ⟨funext fun j ↦ ?_, isGeneratorFeasible_iff.mpr ⟨hx.nonneg 0, ?_⟩⟩
  · fin_cases j <;> simp [hx1]
  · linarith [hx.nonneg 1]

/-- Generator dispatch feasibility is equivalent to standard-form primal feasibility of
`generatorVec g p`. -/
theorem isPrimalFeasible_generatorVec_iff (g : Generator) (p : ℝ) :
    LinearProgramming.IsPrimalFeasible generatorMatrix (generatorRhs g) (generatorVec g p) ↔
      IsGeneratorFeasible g p := by
  rw [LinearProgramming.isPrimalFeasible_iff, isGeneratorFeasible_iff]
  refine ⟨fun ⟨_, hnn⟩ ↦ ⟨hnn 0, sub_nonneg.mp (hnn 1)⟩, fun ⟨hp0, hpc⟩ ↦ ?_⟩
  refine ⟨generatorVec_mulVec g p, fun j ↦ ?_⟩
  fin_cases j
  · exact hp0
  · exact sub_nonneg.mpr hpc

/-- Generator dispatch optimality is equivalent to standard-form primal optimality of
`generatorVec g p`. -/
theorem isGeneratorOptimal_iff_isPrimalOptimal (g : Generator) (price p : ℝ) :
    IsGeneratorOptimal g price p ↔
      LinearProgramming.IsPrimalOptimal generatorMatrix (generatorRhs g)
        (generatorObjCoeff g price) (generatorVec g p) := by
  rw [isGeneratorOptimal_iff, LinearProgramming.isPrimalOptimal_iff,
    isPrimalFeasible_generatorVec_iff]
  refine and_congr_right fun _ ↦ ⟨fun hopt x hx ↦ ?_, fun hopt p' hp' ↦ ?_⟩
  · obtain ⟨hxeq, hp'⟩ := generatorVec_eq_of_isPrimalFeasible hx
    rw [hxeq, generatorVec_dotProduct, generatorVec_dotProduct]
    exact hopt (x 0) hp'
  · rw [← generatorVec_dotProduct g price p, ← generatorVec_dotProduct g price p']
    exact hopt (generatorVec g p') ((isPrimalFeasible_generatorVec_iff g p').mpr hp')

/-- Standard-form dual feasibility at `generatorDualVec y` requires `0 ≤ y.piOver` and
`price - g.cost ≤ y.piOver`. -/
theorem isDualFeasible_generatorDualVec_iff (g : Generator) (price : ℝ) (y : GeneratorDual) :
    LinearProgramming.IsDualFeasible generatorMatrix (generatorObjCoeff g price)
        (generatorDualVec y) ↔
      0 ≤ y.piOver ∧ price - g.cost ≤ y.piOver := by
  rw [LinearProgramming.isDualFeasible_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_unique,
      generatorMatrix_apply, generatorDualVec_apply, one_mul, generatorObjCoeff_zero,
      generatorObjCoeff_one] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hpo, hle⟩ j
    fin_cases j
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_unique,
        generatorMatrix_apply, generatorDualVec_apply, one_mul]
      dsimp [generatorObjCoeff]
      linarith
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_unique,
        generatorMatrix_apply, generatorDualVec_apply, one_mul]
      dsimp [generatorObjCoeff]
      linarith

/-- Any standard-form dual feasible multiplier induces a dual feasible `GeneratorDual` with the
same dual objective value. -/
theorem exists_isGeneratorDualFeasible_of_isDualFeasible (g : Generator) (price : ℝ)
    {z : Unit → ℝ}
    (hz : LinearProgramming.IsDualFeasible generatorMatrix (generatorObjCoeff g price) z) :
    ∃ y : GeneratorDual, IsGeneratorDualFeasible g price y ∧
      generatorDualVec y = z ∧ generatorDualObj g y = generatorRhs g ⬝ᵥ z := by
  let y : GeneratorDual := ⟨-z () - (price - g.cost), -z ()⟩
  have h0 := hz 0
  have h1 := hz 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_unique,
    generatorMatrix_apply, one_mul, generatorObjCoeff_zero, generatorObjCoeff_one] at h0 h1
  refine ⟨y, isGeneratorDualFeasible_iff.mpr ⟨by linarith, by linarith, by simp [y]⟩, ?_, ?_⟩
  · ext ⟨⟩
    simp [y]
  · rw [generatorDualObj_def]
    simp only [y, dotProduct, Fintype.sum_unique, generatorRhs_apply]
    ring

/-- Every `IsGeneratorDualFeasible` dual variable corresponds to `IsDualFeasible` on
`generatorDualVec y`. -/
theorem IsGeneratorDualFeasible.to_isDualFeasible {g : Generator} {price : ℝ}
    {y : GeneratorDual} (hy : IsGeneratorDualFeasible g price y) :
    LinearProgramming.IsDualFeasible generatorMatrix (generatorObjCoeff g price)
      (generatorDualVec y) := by
  rw [isGeneratorDualFeasible_iff] at hy
  rw [isDualFeasible_generatorDualVec_iff]
  exact ⟨hy.2.1, by linarith [hy.1, hy.2.2]⟩

/-- Generator dual optimality is equivalent to dual feasibility together with standard-form dual
optimality of `generatorDualVec y`. -/
theorem isGeneratorDualOptimal_iff_isDualOptimal (g : Generator) (price : ℝ)
    (y : GeneratorDual) :
    IsGeneratorDualOptimal g price y ↔
      IsGeneratorDualFeasible g price y ∧
        LinearProgramming.IsDualOptimal generatorMatrix (generatorRhs g)
          (generatorObjCoeff g price) (generatorDualVec y) := by
  rw [isGeneratorDualOptimal_iff, LinearProgramming.isDualOptimal_iff]
  constructor
  · rintro ⟨hy, hmax⟩
    refine ⟨hy, hy.to_isDualFeasible, fun z hz ↦ ?_⟩
    obtain ⟨y', hy', -, hy'eq⟩ := exists_isGeneratorDualFeasible_of_isDualFeasible g price hz
    rw [← hy'eq, generatorDualVec_dotProduct]
    exact hmax y' hy'
  · rintro ⟨hy, -, hmax⟩
    refine ⟨hy, fun y' hy' ↦ ?_⟩
    rw [← generatorDualVec_dotProduct g y, ← generatorDualVec_dotProduct g y']
    exact hmax (generatorDualVec y') hy'.to_isDualFeasible

/-! ### Lagrangian, minimax dual, weak duality, and strong duality -/

/-- Algebraic expansion of the generator Lagrangian separating `p` and constant dual term. -/
theorem generatorLagrangian_eq (g : Generator) (price p : ℝ) (y : GeneratorDual) :
    generatorLagrangian g price p y =
      (y.piOver - y.piUnder - (price - g.cost)) * p - y.piOver * g.capacity := by
  rw [generatorLagrangian_def g price p y]
  ring

/-- On any dual feasible multiplier, the generator Lagrangian is independent of `p` and equals
`generatorDualObj g y`. -/
theorem generatorLagrangian_eq_dualObj_of_dualFeasible {g : Generator} {price : ℝ}
    {y : GeneratorDual} (hy : IsGeneratorDualFeasible g price y) (p : ℝ) :
    generatorLagrangian g price p y = generatorDualObj g y := by
  rw [isGeneratorDualFeasible_iff] at hy
  rw [generatorLagrangian_eq, hy.2.2, sub_self, zero_mul, zero_sub, generatorDualObj_def, neg_mul]

/-- If dual stationarity fails, the generator Lagrangian is unbounded below over `p : ℝ`. -/
theorem generatorLagrangian_unbounded_of_stationarity_ne (g : Generator) (price : ℝ)
    {y : GeneratorDual} (hne : y.piOver - y.piUnder ≠ price - g.cost) (B : ℝ) :
    ∃ p : ℝ, generatorLagrangian g price p y < B := by
  set α : ℝ := y.piOver - y.piUnder - (price - g.cost)
  have hα : α ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨(B - 1 + y.piOver * g.capacity) / α, ?_⟩
  rw [generatorLagrangian_eq]
  change α * ((B - 1 + y.piOver * g.capacity) / α) - y.piOver * g.capacity < B
  rw [mul_div_cancel₀ _ hα]
  linarith

/-- Weak duality for the single-period generator LP: `generatorDualObj g y ≤ -generatorProfit`,
equivalently `generatorProfit g price p ≤ y.piOver * g.capacity`. -/
theorem generator_weakDuality {g : Generator} {price p : ℝ} {y : GeneratorDual}
    (hp : IsGeneratorFeasible g p) (hy : IsGeneratorDualFeasible g price y) :
    generatorDualObj g y ≤ generatorNegProfit g price p := by
  rw [← generatorVec_dotProduct, ← generatorDualVec_dotProduct]
  exact LinearProgramming.weak_duality ((isPrimalFeasible_generatorVec_iff g p).mpr hp)
    hy.to_isDualFeasible

/-- **Generator strong LP duality**: every optimal dispatch `p` admits an optimal dual pair `y`
satisfying `generatorNegProfit g price p = generatorDualObj g y`, i.e.
`-p * (price - g.cost) = -y.piOver * g.capacity`. -/
theorem exists_isGeneratorDualOptimal_of_isOptimal {g : Generator} {price p : ℝ}
    (hp : IsGeneratorOptimal g price p) :
    ∃ y : GeneratorDual, IsGeneratorDualOptimal g price y ∧
      generatorNegProfit g price p = generatorDualObj g y := by
  have hp' := (isGeneratorOptimal_iff_isPrimalOptimal g price p).mp hp
  obtain ⟨z, hz, hEq⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hp'
  obtain ⟨y, hy, hzy, hObj⟩ :=
    exists_isGeneratorDualFeasible_of_isDualFeasible g price hz.isDualFeasible
  refine ⟨y, (isGeneratorDualOptimal_iff_isDualOptimal g price y).mpr ⟨hy, hzy.symm ▸ hz⟩, ?_⟩
  rw [← generatorVec_dotProduct, hEq.symm, hObj]

/-- Unconditional existence of joint primal and dual optimal solutions for any generator and
clearing price. -/
theorem exists_isGeneratorOptimal_and_isDualOptimal (g : Generator) (price : ℝ) :
    ∃ p : ℝ, ∃ y : GeneratorDual,
      IsGeneratorOptimal g price p ∧ IsGeneratorDualOptimal g price y ∧
        generatorProfit g price p = y.piOver * g.capacity := by
  have hP : ∃ x, LinearProgramming.IsPrimalFeasible generatorMatrix (generatorRhs g) x :=
    ⟨generatorVec g 0,
      (isPrimalFeasible_generatorVec_iff g 0).mpr ⟨le_rfl, g.capacity_nonneg⟩⟩
  have hD : ∃ z, LinearProgramming.IsDualFeasible generatorMatrix (generatorObjCoeff g price) z :=
    ⟨generatorDualVec ⟨max (-(price - g.cost)) 0, max (price - g.cost) 0⟩,
      (isDualFeasible_generatorDualVec_iff g price _).mpr ⟨le_max_right _ _, le_max_left _ _⟩⟩
  obtain ⟨x, z, hx, hz, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  obtain ⟨hxeq, -⟩ := generatorVec_eq_of_isPrimalFeasible hx.isPrimalFeasible
  obtain ⟨y, hy, hzy, hObj⟩ :=
    exists_isGeneratorDualFeasible_of_isDualFeasible g price hz.isDualFeasible
  have hpOpt : IsGeneratorOptimal g price (x 0) :=
    (isGeneratorOptimal_iff_isPrimalOptimal g price (x 0)).mpr (hxeq ▸ hx)
  have hyOpt : IsGeneratorDualOptimal g price y :=
    (isGeneratorDualOptimal_iff_isDualOptimal g price y).mpr ⟨hy, hzy.symm ▸ hz⟩
  refine ⟨x 0, y, hpOpt, hyOpt, ?_⟩
  have hNeg : generatorNegProfit g price (x 0) = generatorDualObj g y := by
    rw [← generatorVec_dotProduct, ← hxeq, hEq, ← hObj]
  rw [generatorNegProfit_def, generatorDualObj_def] at hNeg
  linarith

/-! ### Cost recovery, optimal characterization, and two-settlement nonnegativity -/

/-- Unconditional single-period cost recovery for generators without fixed costs: at any optimal
dispatch `p`, `0 ≤ generatorProfit g price p` regardless of whether `price ≥ g.cost`. -/
theorem generator_profit_nonneg_of_isOptimal {g : Generator} {price p : ℝ}
    (hp : IsGeneratorOptimal g price p) : 0 ≤ generatorProfit g price p := by
  obtain ⟨y, hyOpt, hEq⟩ := exists_isGeneratorDualOptimal_of_isOptimal hp
  have hpo : 0 ≤ y.piOver := hyOpt.1.2.1
  rw [generatorNegProfit_def, generatorDualObj_def] at hEq
  have hprof : generatorProfit g price p = y.piOver * g.capacity := by linarith
  rw [hprof]
  exact mul_nonneg hpo g.capacity_nonneg

/-- Repaired DA/RT price inequality for generators: when an optimal dispatch `p` is strictly
positive (`0 < p`), the clearing price satisfies `g.cost ≤ price`. -/
theorem generator_price_ge_cost_of_pos_optimal {g : Generator} {price p : ℝ}
    (hp : IsGeneratorOptimal g price p) (hpos : 0 < p) : g.cost ≤ price := by
  have hprof : 0 ≤ p * (price - g.cost) := by
    simpa [generatorProfit_def] using generator_profit_nonneg_of_isOptimal hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprof hpos)

/-- Closed-form optimal single-period generator profit `max (price - g.cost) 0 * g.capacity`. -/
def generatorOptimalProfit (g : Generator) (price : ℝ) : ℝ :=
  max (price - g.cost) 0 * g.capacity

lemma generatorOptimalProfit_def (g : Generator) (price : ℝ) :
    generatorOptimalProfit g price = max (price - g.cost) 0 * g.capacity := by rfl

/-- Any optimal generator dispatch achieves profit equal to `generatorOptimalProfit g price`. -/
theorem generator_profit_eq_optimalProfit_of_isOptimal {g : Generator} {price p : ℝ}
    (hp : IsGeneratorOptimal g price p) :
    generatorProfit g price p = generatorOptimalProfit g price := by
  rw [generatorOptimalProfit_def]
  have hle : generatorProfit g price p ≤ max (price - g.cost) 0 * g.capacity := by
    rw [generatorProfit_def, mul_comm p]
    exact mul_le_mul (le_max_left _ _) hp.isGeneratorFeasible.le_capacity
      hp.isGeneratorFeasible.nonneg (le_max_right _ _)
  refine le_antisymm hle ?_
  by_cases hpc : g.cost ≤ price
  · have hge := hp.le_profit (p' := g.capacity) ⟨g.capacity_nonneg, le_rfl⟩
    rw [generatorProfit_def] at hge
    rw [max_eq_left (sub_nonneg.mpr hpc), mul_comm]
    exact hge
  · have hge := hp.le_profit (p' := 0) ⟨le_rfl, g.capacity_nonneg⟩
    rw [generatorProfit_def, zero_mul] at hge
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hpc)), zero_mul]
    exact hge

/-- When `g.cost < price`, any optimal generator dispatch runs at full capacity `p = g.capacity`. -/
theorem isGeneratorOptimal_of_gt_cost {g : Generator} {price p : ℝ}
    (hlt : g.cost < price) (hp : IsGeneratorOptimal g price p) : p = g.capacity := by
  have hEq := generator_profit_eq_optimalProfit_of_isOptimal hp
  rw [generatorProfit_def, generatorOptimalProfit_def, max_eq_left (sub_pos.mpr hlt).le,
    mul_comm (price - g.cost)] at hEq
  exact mul_right_cancel₀ (sub_ne_zero.mpr hlt.ne') hEq

/-- When `price < g.cost`, any optimal generator dispatch shuts down (`p = 0`). -/
theorem isGeneratorOptimal_of_lt_cost {g : Generator} {price p : ℝ}
    (hlt : price < g.cost) (hp : IsGeneratorOptimal g price p) : p = 0 := by
  have hEq := generator_profit_eq_optimalProfit_of_isOptimal hp
  rw [generatorProfit_def, generatorOptimalProfit_def, max_eq_right (sub_neg.mpr hlt).le,
    zero_mul] at hEq
  exact (mul_eq_zero.mp hEq).resolve_right (sub_ne_zero.mpr hlt.ne)

/-- Running at full capacity is optimal whenever `g.cost ≤ price`. -/
theorem isGeneratorOptimal_capacity_of_ge_cost (g : Generator) {price : ℝ}
    (hle : g.cost ≤ price) : IsGeneratorOptimal g price g.capacity := by
  rw [isGeneratorOptimal_iff]
  refine ⟨⟨g.capacity_nonneg, le_rfl⟩, fun p' hp' ↦ ?_⟩
  rw [generatorNegProfit_def, generatorNegProfit_def, generatorProfit_def, generatorProfit_def]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hp'.le_capacity (sub_nonneg.mpr hle))

/-- Dispatching zero output is optimal whenever `price ≤ g.cost`. -/
theorem isGeneratorOptimal_zero_of_le_cost (g : Generator) {price : ℝ}
    (hle : price ≤ g.cost) : IsGeneratorOptimal g price 0 := by
  rw [isGeneratorOptimal_iff]
  refine ⟨⟨le_rfl, g.capacity_nonneg⟩, fun p' hp' ↦ ?_⟩
  rw [generatorNegProfit_def, generatorNegProfit_def, generatorProfit_def, generatorProfit_def,
    zero_mul, neg_zero, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos hp'.nonneg (sub_nonpos.mpr hle)

/-- Decomposition of two-settlement generator profit into price-spread and RT-profit terms. -/
theorem generatorTwoSettlementProfit_eq_da_diff_add_rt (g : Generator)
    (priceDA priceRT pDA pRT : ℝ) :
    generatorTwoSettlementProfit g priceDA priceRT pDA pRT =
      pDA * (priceDA - priceRT) + generatorProfit g priceRT pRT := by
  rw [generatorTwoSettlementProfit_def g, generatorProfit_def g]
  ring

/-- **SOC-unlimited property**: for any optimal DA dispatch `pDA` and optimal RT dispatch `pRT`,
the combined two-settlement generator profit `TP^G_g` is unconditionally nonnegative across all DA
and RT clearing prices. -/
theorem generatorTwoSettlementProfit_nonneg_of_isOptimal {g : Generator}
    {priceDA priceRT pDA pRT : ℝ} (hDA : IsGeneratorOptimal g priceDA pDA)
    (hRT : IsGeneratorOptimal g priceRT pRT) :
    0 ≤ generatorTwoSettlementProfit g priceDA priceRT pDA pRT := by
  have h1 : 0 ≤ generatorProfit g priceDA pDA := generator_profit_nonneg_of_isOptimal hDA
  have h2 : generatorProfit g priceRT pDA ≤ generatorProfit g priceRT pRT :=
    hRT.le_profit hDA.isGeneratorFeasible
  rw [generatorTwoSettlementProfit_def, ← generatorProfit_def g priceDA pDA]
  have hdiff : 0 ≤ (pRT - pDA) * (priceRT - g.cost) := by
    rw [generatorProfit_def, generatorProfit_def] at h2
    linarith
  exact add_nonneg h1 hdiff

/-- Repaired necessary condition for negative two-settlement generator profit: under
`g.cost ≤ priceDA`, `g.cost ≤ priceRT`, `0 ≤ pDA`, and `0 ≤ pRT`, `TP^G_g < 0` implies
`pRT < pDA` and `priceDA < priceRT`. -/
theorem generatorTwoSettlementProfit_neg_necessary {g : Generator} {priceDA priceRT pDA pRT : ℝ}
    (hDA : g.cost ≤ priceDA) (hRT : g.cost ≤ priceRT) (hpDA : 0 ≤ pDA) (hpRT : 0 ≤ pRT)
    (hneg : generatorTwoSettlementProfit g priceDA priceRT pDA pRT < 0) :
    pRT < pDA ∧ priceDA < priceRT := by
  have h1 : 0 ≤ pDA * (priceDA - g.cost) := mul_nonneg hpDA (sub_nonneg.mpr hDA)
  have h2 : 0 ≤ pRT * (priceRT - g.cost) := mul_nonneg hpRT (sub_nonneg.mpr hRT)
  rw [generatorTwoSettlementProfit_def] at hneg
  have hterm : (pRT - pDA) * (priceRT - g.cost) < 0 := by linarith
  have hp_lt : pRT < pDA := by
    by_contra hge
    have hge' : 0 ≤ pRT - pDA := sub_nonneg.mpr (not_lt.mp hge)
    exact (not_lt.mpr (mul_nonneg hge' (sub_nonneg.mpr hRT))) hterm
  have hspread : pDA * (priceDA - priceRT) + pRT * (priceRT - g.cost) < 0 := by linarith
  have hda_rt : pDA * (priceDA - priceRT) < 0 := by linarith
  have hprice_lt : priceDA < priceRT := by
    by_contra hge
    have hge' : 0 ≤ priceDA - priceRT := sub_nonneg.mpr (not_lt.mp hge)
    exact (not_lt.mpr (mul_nonneg hpDA hge')) hda_rt
  exact ⟨hp_lt, hprice_lt⟩

/-! ### Capacity sensitivity and intended-domain witness -/

/-- When `cost < price`, the derivative of optimal generator profit with respect to capacity is
`price - cost > 0`. -/
theorem hasDerivAt_generatorOptimalProfit_capacity {cost price : ℝ} (hlt : cost < price)
    (cap₀ : ℝ) :
    HasDerivAt (fun cap ↦ max (price - cost) 0 * cap) (price - cost) cap₀ := by
  have hmax : max (price - cost) 0 = price - cost := max_eq_left (sub_pos.mpr hlt).le
  simpa [hmax] using (hasDerivAt_id cap₀).const_mul (price - cost)

/-- When `cost < price`, the derivative of the minimization value `q^{G,DA}_g` with respect to
capacity is `-(price - cost) < 0`. -/
theorem hasDerivAt_generatorOptimalNegProfit_capacity {cost price : ℝ} (hlt : cost < price)
    (cap₀ : ℝ) :
    HasDerivAt (fun cap ↦ -(max (price - cost) 0 * cap)) (-(price - cost)) cap₀ := by
  have h : HasDerivAt (fun cap ↦ (-1 : ℝ) * (max (price - cost) 0 * cap))
      ((-1 : ℝ) * (price - cost)) cap₀ :=
    (hasDerivAt_generatorOptimalProfit_capacity hlt cap₀).const_mul (-1)
  simpa using h

/-- Non-degenerate intended-domain witness for conventional generator DA/RT optimization, strong
duality, and positive two-settlement profit (`capacity = 50`, `cost = 20`, `λ^DA = 30`,
`λ^RT = 50`). -/
theorem generator_intendedDomain_witness :
    let g : Generator := ⟨20, 50, by norm_num⟩
    let yDA : GeneratorDual := ⟨0, 10⟩
    let yRT : GeneratorDual := ⟨0, 30⟩
    IsGeneratorOptimal g 30 50 ∧ IsGeneratorDualOptimal g 30 yDA ∧
      generatorNegProfit g 30 50 = generatorDualObj g yDA ∧
      IsGeneratorOptimal g 50 50 ∧ IsGeneratorDualOptimal g 50 yRT ∧
      generatorNegProfit g 50 50 = generatorDualObj g yRT ∧
      generatorTwoSettlementProfit g 30 50 50 50 = 500 := by
  let g : Generator := ⟨20, 50, by norm_num⟩
  let yDA : GeneratorDual := ⟨0, 10⟩
  let yRT : GeneratorDual := ⟨0, 30⟩
  have hpDA : IsGeneratorOptimal g 30 50 :=
    isGeneratorOptimal_capacity_of_ge_cost g (by norm_num [g])
  have hpRT : IsGeneratorOptimal g 50 50 :=
    isGeneratorOptimal_capacity_of_ge_cost g (by norm_num [g])
  have hyDA_feas : IsGeneratorDualFeasible g 30 yDA := by
    rw [isGeneratorDualFeasible_iff]
    refine ⟨le_rfl, by norm_num, by norm_num [yDA, g]⟩
  have hyRT_feas : IsGeneratorDualFeasible g 50 yRT := by
    rw [isGeneratorDualFeasible_iff]
    refine ⟨le_rfl, by norm_num, by norm_num [yRT, g]⟩
  have hEqDA : generatorNegProfit g 30 50 = generatorDualObj g yDA := by
    rw [generatorNegProfit_def, generatorProfit_def, generatorDualObj_def]
    norm_num [g, yDA]
  have hEqRT : generatorNegProfit g 50 50 = generatorDualObj g yRT := by
    rw [generatorNegProfit_def, generatorProfit_def, generatorDualObj_def]
    norm_num [g, yRT]
  have hyDA_opt : IsGeneratorDualOptimal g 30 yDA := by
    rw [isGeneratorDualOptimal_iff]
    refine ⟨hyDA_feas, fun y' hy' ↦ ?_⟩
    rw [← hEqDA]
    exact generator_weakDuality hpDA.isGeneratorFeasible hy'
  have hyRT_opt : IsGeneratorDualOptimal g 50 yRT := by
    rw [isGeneratorDualOptimal_iff]
    refine ⟨hyRT_feas, fun y' hy' ↦ ?_⟩
    rw [← hEqRT]
    exact generator_weakDuality hpRT.isGeneratorFeasible hy'
  refine ⟨hpDA, hyDA_opt, hEqDA, hpRT, hyRT_opt, hEqRT, ?_⟩
  rw [generatorTwoSettlementProfit_def]
  norm_num [g]

end Papers.arxiv_2610_39313

end
