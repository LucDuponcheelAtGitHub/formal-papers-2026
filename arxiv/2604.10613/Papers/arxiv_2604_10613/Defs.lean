module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arushi Arushi, Naresh Kumar, "A High-Order
   Conformal FEM for Multidimensional Nonlinear Collisional Breakage Equations: Analysis and
   Computation", arXiv:2604.10613v1, https://arxiv.org/abs/2604.10613. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlinear Collisional Breakage Equations: Domains, Weak Forms, Operator Bounds, and Moment Laws

Core carriers, continuous and truncated integral operators, structural kernel predicates, moment
laws, variational weak forms, semidiscrete Galerkin formulations, and second-order backward
differentiation formula ($\mathrm{BDF}2$) discretizations for multidimensional nonlinear
collisional breakage equations ($\mathrm{NCBE}$) on $\mathbb{R}_+^d$ and bounded hyperrectangles
$\mathcal{D} = (0, x_{\max})$, verified under standard Lean axioms.

## Main declarations
- Domains, measures, and weights: `posOrthant`, `lowerBox`, `upperRay`, `contGainDomain`,
  `truncDomain`, `truncMeasure`, `truncVol`, `volume_truncDomain_toReal`, `upperTruncBox`,
  `TruncL2`, `hypervolWeight`, `momentWeight`.
- Continuous model and moment dynamics: `contGain`, `contLoss`, `IsContNCBESolution`,
  `IsSymmetricCollisionKernel`, `HasNoOversizeFragments`, `HasFragmentMultiplicity`,
  `ConservesFragmentHypervolume`, `contMoment`, `totalNumber`, `totalHypervol`,
  `contGain_sub_contLoss_totalNumber_eq`, `contGain_sub_contLoss_totalNumber_nonneg`,
  `contGain_sub_contLoss_totalHypervol_eq_zero`, `IsContNCBESolution.hasDerivAt_totalNumber`,
  `IsContNCBESolution.hasDerivAt_totalHypervol`.
- Truncated operators, multilinearity, and $L^2(\mathcal{D})$ bounds: `IsBoundedCollisionKernel`,
  `IsBoundedBreakageKernel`, `aggForm`, `breakForm`, `aggForm_diag_sub_diag`,
  `breakForm_diag_sub_diag`, `abs_aggForm_le`, `abs_breakForm_le`, `stabilityConst`,
  `abs_breakForm_sub_aggForm_diag_le`, `IsWeakSolutionOn`, `IsSemidiscreteSolution`.
- Fully discrete $\mathrm{BDF}2$ scheme and triple norm: `timeStep`, `timeNode`,
  `backwardEulerDiff`, `bdf2Diff`, `bdf2TripleNormSq`, `bdf2TripleNormSq_eq_four_mul_bdf2GNorm`,
  `norm_sq_le_bdf2TripleNormSq`, `inner_backwardEulerDiff_self`, `inner_bdf2Diff_self`,
  `IsBDF2Solution`.

## Source correspondence
- `arXiv:2604.10613v1` (`NCFE.tex`):
  - Section 1.2 (lines 87–148), Eqs. (1)–(4):
    continuous $\mathrm{NCBE}$ operators, kernel invariants, and exact zeroth/first-product moment
    dynamics on $\mathbb{R}_+^d$.
  - Section 2 (lines 206–254), Eqs. (5)–(6), and Section 3.1 (lines 328–332), Eq. (9): truncated
    hyperrectangle $\mathcal{D}$, trilinear operators $\mathcal{A}$ and $\mathcal{B}$,
    Cauchy–Schwarz $L^2(\mathcal{D})$ bounds, stability constant $K$, and continuous/semidiscrete
    Galerkin variational formulations.
  - Section 4 (lines 807–1026), Eqs. (11)–(12): uniform time grid, backward Euler and
    $\mathrm{BDF}2$ difference quotients, discrete triple norm, telescoping inner-product
    identities, and the fully discrete $\mathrm{BDF}2$ Galerkin scheme.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2604_10613

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Spatial Domains, Truncated Measures, and Monomial Weights -/

section DomainsAndWeights
variable {d : ℕ}

/-- Strictly positive orthant $\mathbb{R}_+^d$. -/
def posOrthant (d : ℕ) : Set Euc[d] := {x | ∀ i, 0 < x i}
theorem posOrthant_def (d : ℕ) : posOrthant d = {x | ∀ i, 0 < x i} := by rfl
@[simp, grind =] theorem mem_posOrthant_iff {x : Euc[d]} : x ∈ posOrthant d ↔ ∀ i, 0 < x i := by
  rfl

/-- Openness of the positive orthant $\mathbb{R}_+^d$. -/
theorem isOpen_posOrthant (d : ℕ) : IsOpen (posOrthant d) := by
  rw [show posOrthant d = ⋂ i : Fin d, (fun x : Euc[d] ↦ x i) ⁻¹' Ioi 0 by ext; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (EuclideanSpace.proj i).continuous

/-- Measurability of the positive orthant $\mathbb{R}_+^d$. -/
theorem measurableSet_posOrthant (d : ℕ) : MeasurableSet (posOrthant d) :=
  (isOpen_posOrthant d).measurableSet

/-- Lower coordinate box $(0, y] = \{x \in \mathbb{R}^d \mid \forall i,\, 0 < x_i \le y_i\}$. -/
def lowerBox (y : Euc[d]) : Set Euc[d] := {x | ∀ i, 0 < x i ∧ x i ≤ y i}
theorem lowerBox_def (y : Euc[d]) : lowerBox y = {x | ∀ i, 0 < x i ∧ x i ≤ y i} := by rfl
@[simp, grind =] theorem mem_lowerBox_iff {x y : Euc[d]} :
    x ∈ lowerBox y ↔ ∀ i, 0 < x i ∧ x i ≤ y i := by rfl

/-- Measurability of $(0, y]$. -/
theorem measurableSet_lowerBox (y : Euc[d]) : MeasurableSet (lowerBox y) := by
  rw [show lowerBox y = ⋂ i : Fin d, (fun x : Euc[d] ↦ x i) ⁻¹' Ioc 0 (y i) by ext; simp]
  exact .iInter fun i ↦ measurableSet_Ioc.preimage (EuclideanSpace.proj i).continuous.measurable

/-- Upper coordinate ray $[x, \infty) = \{y \in \mathbb{R}^d \mid \forall i,\, x_i \le y_i\}$. -/
def upperRay (x : Euc[d]) : Set Euc[d] := {y | ∀ i, x i ≤ y i}
theorem upperRay_def (x : Euc[d]) : upperRay x = {y | ∀ i, x i ≤ y i} := by rfl
@[simp, grind =] theorem mem_upperRay_iff {x y : Euc[d]} : y ∈ upperRay x ↔ ∀ i, x i ≤ y i := by
  rfl

/-- Measurability of $[x, \infty)$. -/
theorem measurableSet_upperRay (x : Euc[d]) : MeasurableSet (upperRay x) := by
  rw [show upperRay x = ⋂ i : Fin d, (fun y : Euc[d] ↦ y i) ⁻¹' Ici (x i) by ext; simp]
  exact .iInter fun i ↦ measurableSet_Ici.preimage (EuclideanSpace.proj i).continuous.measurable

/-- Fubini domain duality on $\mathbb{R}_+^d$ between $[x, \infty)$ and $(0, y]$. -/
theorem mem_posOrthant_and_mem_upperRay_iff {x y : Euc[d]} :
    x ∈ posOrthant d ∧ y ∈ upperRay x ↔ y ∈ posOrthant d ∧ x ∈ lowerBox y :=
  ⟨fun ⟨hx, hy⟩ ↦ ⟨fun i ↦ (hx i).trans_le (hy i), fun i ↦ ⟨hx i, hy i⟩⟩,
   fun ⟨_, hx⟩ ↦ ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩⟩

/-- Three-variable integration domain for the continuous breakage gain operator. -/
def contGainDomain (d : ℕ) : Set (Euc[d] × Euc[d] × Euc[d]) :=
  {p | p.1 ∈ posOrthant d ∧ p.2.1 ∈ upperRay p.1 ∧ p.2.2 ∈ posOrthant d}
theorem contGainDomain_def (d : ℕ) : contGainDomain d =
    {p | p.1 ∈ posOrthant d ∧ p.2.1 ∈ upperRay p.1 ∧ p.2.2 ∈ posOrthant d} := by rfl
@[simp, grind =] theorem mem_contGainDomain_iff {p : Euc[d] × Euc[d] × Euc[d]} :
    p ∈ contGainDomain d ↔ p.1 ∈ posOrthant d ∧ p.2.1 ∈ upperRay p.1 ∧ p.2.2 ∈ posOrthant d := by
  rfl

/-- Measurability of `contGainDomain d`. -/
theorem measurableSet_contGainDomain (d : ℕ) : MeasurableSet (contGainDomain d) := by
  have hRay : MeasurableSet {p : Euc[d] × Euc[d] × Euc[d] | ∀ i, p.1 i ≤ p.2.1 i} := by
    rw [show {p : Euc[d] × Euc[d] × Euc[d] | ∀ i, p.1 i ≤ p.2.1 i} =
      ⋂ i : Fin d, {p | p.1 i ≤ p.2.1 i} by ext; simp]
    exact .iInter fun i ↦ (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  exact ((measurableSet_posOrthant d).preimage measurable_fst).inter
    (hRay.inter ((measurableSet_posOrthant d).preimage (measurable_snd.comp measurable_snd)))

/-- Bounded open computational hyperrectangle $\mathcal{D} = (0, x_{\max})$. -/
def truncDomain (xMax : Fin d → ℝ) : Opens Euc[d] := FiniteElement.openBox (0 : Fin d → ℝ) xMax
theorem truncDomain_def (xMax : Fin d → ℝ) :
    truncDomain xMax = FiniteElement.openBox (0 : Fin d → ℝ) xMax := by rfl
@[simp, grind =] theorem mem_truncDomain_iff {xMax : Fin d → ℝ} {x : Euc[d]} :
    x ∈ truncDomain xMax ↔ ∀ i, 0 < x i ∧ x i < xMax i := by simp [truncDomain_def]

/-- Measurability of $\mathcal{D}$. -/
theorem measurableSet_truncDomain (xMax : Fin d → ℝ) :
    MeasurableSet (truncDomain xMax : Set Euc[d]) := (truncDomain xMax).isOpen.measurableSet

/-- Inclusion $\mathcal{D} \subseteq \mathbb{R}_+^d$. -/
theorem truncDomain_subset_posOrthant (xMax : Fin d → ℝ) :
    (truncDomain xMax : Set Euc[d]) ⊆ posOrthant d := fun _ hx i ↦ (mem_truncDomain_iff.mp hx i).1

/-- Lebesgue measure restricted to $\mathcal{D}$. -/
def truncMeasure (xMax : Fin d → ℝ) : Measure Euc[d] :=
  Measure.restrict volume (truncDomain xMax : Set Euc[d])
theorem truncMeasure_def (xMax : Fin d → ℝ) :
    truncMeasure xMax = Measure.restrict volume (truncDomain xMax : Set Euc[d]) := by rfl

/-- Finite-measure instance for `truncMeasure xMax`. -/
instance instIsFiniteMeasureTruncMeasure (xMax : Fin d → ℝ) :
    IsFiniteMeasure (truncMeasure xMax) :=
  ⟨by rw [truncMeasure_def, Measure.restrict_apply_univ, truncDomain_def]
      exact (FiniteElement.volume_openBox_ne_top (0 : Fin d → ℝ) xMax).lt_top⟩

/-- Hypervolume $|\mathcal{D}| = \prod_{i=1}^d x_{i,\max}$ of the truncated computational box. -/
def truncVol (xMax : Fin d → ℝ) : ℝ := ∏ i : Fin d, xMax i
theorem truncVol_def : (truncVol : (Fin d → ℝ) → ℝ) = fun xMax ↦ ∏ i : Fin d, xMax i := by rfl
@[simp, grind =] theorem truncVol_apply (xMax : Fin d → ℝ) : truncVol xMax = ∏ i, xMax i := by rfl

/-- Nonnegativity of `truncVol xMax` when `0 ≤ xMax`. -/
theorem truncVol_nonneg {xMax : Fin d → ℝ} (hx : ∀ i, 0 ≤ xMax i) : 0 ≤ truncVol xMax :=
  Finset.prod_nonneg fun i _ ↦ hx i

/-- Strict positivity of `truncVol xMax` when `0 < xMax`. -/
theorem truncVol_pos {xMax : Fin d → ℝ} (hx : ∀ i, 0 < xMax i) : 0 < truncVol xMax :=
  Finset.prod_pos fun i _ ↦ hx i

/-- Exact real Lebesgue measure of $\mathcal{D}$ equals `truncVol xMax` for `0 ≤ xMax`. -/
theorem volume_truncDomain_toReal {xMax : Fin d → ℝ} (hx : ∀ i, 0 ≤ xMax i) :
    (volume (truncDomain xMax : Set Euc[d])).toReal = truncVol xMax := by
  rw [truncDomain_def, FiniteElement.volume_openBox_of_le (fun i ↦ by simpa using hx i)]
  simp only [Pi.zero_apply, sub_zero]; exact ENNReal.toReal_ofReal (truncVol_nonneg hx)

/-- Total real mass `(truncMeasure xMax).real univ` equals `truncVol xMax` for `0 ≤ xMax`. -/
theorem truncMeasure_real_univ {xMax : Fin d → ℝ} (hx : ∀ i, 0 ≤ xMax i) :
    (truncMeasure xMax).real univ = truncVol xMax := by
  rw [Measure.real_def, truncMeasure_def, Measure.restrict_apply_univ,
    volume_truncDomain_toReal hx]

/-- Truncated upper integration box $[x, x_{\max})$. -/
def upperTruncBox (xMax : Fin d → ℝ) (x : Euc[d]) : Set Euc[d] :=
  {y | ∀ i, x i ≤ y i ∧ y i < xMax i}
theorem upperTruncBox_def (xMax : Fin d → ℝ) (x : Euc[d]) :
    upperTruncBox xMax x = {y | ∀ i, x i ≤ y i ∧ y i < xMax i} := by rfl
@[simp, grind =] theorem mem_upperTruncBox_iff {xMax : Fin d → ℝ} {x y : Euc[d]} :
    y ∈ upperTruncBox xMax x ↔ ∀ i, x i ≤ y i ∧ y i < xMax i := by rfl

/-- Measurability of $[x, x_{\max})$. -/
theorem measurableSet_upperTruncBox (xMax : Fin d → ℝ) (x : Euc[d]) :
    MeasurableSet (upperTruncBox xMax x) := by
  rw [show upperTruncBox xMax x = ⋂ i : Fin d, (fun y : Euc[d] ↦ y i) ⁻¹' Ico (x i) (xMax i) by
    ext; simp]
  exact .iInter fun i ↦ measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

/-- Inclusion $[x, x_{\max}) \subseteq \mathcal{D}$ whenever $x \in \mathcal{D}$. -/
theorem upperTruncBox_subset_truncDomain {xMax : Fin d → ℝ} {x : Euc[d]}
    (hx : x ∈ truncDomain xMax) : upperTruncBox xMax x ⊆ (truncDomain xMax : Set Euc[d]) :=
  fun _ hy ↦ mem_truncDomain_iff.mpr fun i ↦
    ⟨(mem_truncDomain_iff.mp hx i).1.trans_le (hy i).1, (hy i).2⟩

/-- Pointwise Fubini domain duality on $\mathcal{D}$ between $[x, x_{\max})$ and $(0, y]$. -/
theorem mem_truncDomain_and_mem_upperTruncBox_iff {xMax : Fin d → ℝ} {x y : Euc[d]} :
    x ∈ truncDomain xMax ∧ y ∈ upperTruncBox xMax x ↔ y ∈ truncDomain xMax ∧ x ∈ lowerBox y := by
  simp only [mem_truncDomain_iff, mem_upperTruncBox_iff, mem_lowerBox_iff]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨fun i ↦ ⟨(hx i).1.trans_le (hy i).1, (hy i).2⟩,
      fun i ↦ ⟨(hx i).1, (hy i).1⟩⟩,
    fun ⟨hy, hx⟩ ↦ ⟨fun i ↦ ⟨(hx i).1, (hx i).2.trans_lt (hy i).2⟩, fun i ↦ ⟨(hx i).2, (hy i).2⟩⟩⟩

/-- Canonical Hilbert space $L^2(\mathcal{D})$ over the truncated computational box. -/
abbrev TruncL2 (xMax : Fin d → ℝ) : Type := Lp ℝ 2 (truncMeasure xMax)

/-- Coordinate product hypervolume weight $\prod_{i=1}^d x_i$. -/
def hypervolWeight (x : Euc[d]) : ℝ := ∏ i : Fin d, x i
theorem hypervolWeight_def : (hypervolWeight : Euc[d] → ℝ) = fun x ↦ ∏ i, x i := by rfl
@[simp, grind =] theorem hypervolWeight_apply (x : Euc[d]) : hypervolWeight x = ∏ i, x i := by rfl

/-- Multi-index monomial moment weight $\prod_{i=1}^d x_i^{k_i}$. -/
def momentWeight (k : Fin d → ℕ) (x : Euc[d]) : ℝ := ∏ i : Fin d, (x i) ^ (k i)
theorem momentWeight_def (k : Fin d → ℕ) :
    momentWeight k = fun x : Euc[d] ↦ ∏ i, (x i) ^ (k i) := by rfl
@[simp, grind =] theorem momentWeight_apply (k : Fin d → ℕ) (x : Euc[d]) :
    momentWeight k x = ∏ i, (x i) ^ (k i) := by rfl
/-- Zeroth monomial weight equals $1$. -/
theorem momentWeight_zero (x : Euc[d]) : momentWeight 0 x = 1 := by simp

/-- Unit multi-index monomial weight equals `hypervolWeight`. -/
theorem momentWeight_ones (x : Euc[d]) :
    momentWeight (fun _ ↦ 1) x = hypervolWeight x := by simp

end DomainsAndWeights

/-! ### 2. Continuous Nonlinear Collisional Breakage Model and Moment Dynamics -/

section ContinuousModel
variable {d : ℕ}

/-- Continuous collisional breakage gain operator on $\mathbb{R}_+^d$. -/
def contGain (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ) (u : Euc[d] → ℝ)
    (x : Euc[d]) : ℝ := ∫ z in posOrthant d, ∫ y in upperRay x, β x y z * Γ y z * u y * u z

/-- Continuous collisional breakage loss operator on $\mathbb{R}_+^d$. -/
def contLoss (Γ : Euc[d] → Euc[d] → ℝ) (u : Euc[d] → ℝ) (x : Euc[d]) : ℝ :=
  ∫ y in posOrthant d, Γ x y * u x * u y

section ContOperatorAPI
variable (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ) (u : Euc[d] → ℝ)
theorem contGain_def : contGain β Γ u =
    fun x ↦ ∫ z in posOrthant d, ∫ y in upperRay x, β x y z * Γ y z * u y * u z := by rfl
@[simp, grind =] theorem contGain_apply (x : Euc[d]) :
    contGain β Γ u x = ∫ z in posOrthant d, ∫ y in upperRay x, β x y z * Γ y z * u y * u z := by
  rfl
theorem contLoss_def : contLoss Γ u = fun x ↦ ∫ y in posOrthant d, Γ x y * u x * u y := by rfl
@[simp, grind =] theorem contLoss_apply (x : Euc[d]) :
    contLoss Γ u x = ∫ y in posOrthant d, Γ x y * u x * u y := by rfl
end ContOperatorAPI

/-- Pointwise solution predicate on $[0, T] \times \mathbb{R}_+^d$ for the continuous model,
including local integrability of the collision-loss and breakage-gain integrals. -/
def IsContNCBESolution (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (u₀ : Euc[d] → ℝ) (u : ℝ → Euc[d] → ℝ) (T : ℝ) : Prop :=
  (∀ x ∈ posOrthant d, u 0 x = u₀ x) ∧ (∀ t ∈ Icc 0 T, ∀ x ∈ posOrthant d, 0 ≤ u t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ posOrthant d, ∀ z ∈ posOrthant d,
      IntegrableOn (fun y ↦ β x y z * Γ y z * u t y * u t z) (upperRay x)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ posOrthant d,
      IntegrableOn (fun z ↦ ∫ y in upperRay x, β x y z * Γ y z * u t y * u t z)
        (posOrthant d)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ posOrthant d,
      IntegrableOn (fun y ↦ Γ x y * u t x * u t y) (posOrthant d)) ∧
    ∀ t ∈ Icc 0 T, ∀ x ∈ posOrthant d,
      HasDerivAt (fun s ↦ u s x) (contGain β Γ (u t) x - contLoss Γ (u t) x) t
@[grind =] theorem isContNCBESolution_iff {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {u₀ : Euc[d] → ℝ} {u : ℝ → Euc[d] → ℝ} {T : ℝ} :
    IsContNCBESolution β Γ u₀ u T ↔
      (∀ x ∈ posOrthant d, u 0 x = u₀ x) ∧ (∀ t ∈ Icc 0 T, ∀ x ∈ posOrthant d, 0 ≤ u t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ posOrthant d, ∀ z ∈ posOrthant d,
          IntegrableOn (fun y ↦ β x y z * Γ y z * u t y * u t z) (upperRay x)) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ posOrthant d,
          IntegrableOn (fun z ↦ ∫ y in upperRay x, β x y z * Γ y z * u t y * u t z)
            (posOrthant d)) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ posOrthant d,
          IntegrableOn (fun y ↦ Γ x y * u t x * u t y) (posOrthant d)) ∧
        ∀ t ∈ Icc 0 T, ∀ x ∈ posOrthant d,
          HasDerivAt (fun s ↦ u s x) (contGain β Γ (u t) x - contLoss Γ (u t) x) t := by rfl

/-- Symmetry and nonnegativity $\Gamma(y, z) = \Gamma(z, y) \ge 0$ of the collision kernel on
$S \subseteq \mathbb{R}^d$. -/
def IsSymmetricCollisionKernel (S : Set Euc[d]) (Γ : Euc[d] → Euc[d] → ℝ) : Prop :=
  ∀ y ∈ S, ∀ z ∈ S, Γ y z = Γ z y ∧ 0 ≤ Γ y z
@[grind =] theorem isSymmetricCollisionKernel_iff {S : Set Euc[d]}
    {Γ : Euc[d] → Euc[d] → ℝ} :
    IsSymmetricCollisionKernel S Γ ↔ ∀ y ∈ S, ∀ z ∈ S, Γ y z = Γ z y ∧ 0 ≤ Γ y z := by rfl

/-- Absence of oversize fragments on $S$: $\beta(x, y, z) = 0$ when $\exists i,\, x_i > y_i$. -/
def HasNoOversizeFragments (S : Set Euc[d]) (β : Euc[d] → Euc[d] → Euc[d] → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (∃ i, y i < x i) → β x y z = 0
@[grind =] theorem hasNoOversizeFragments_iff {S : Set Euc[d]}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} :
    HasNoOversizeFragments S β ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (∃ i, y i < x i) → β x y z = 0 := by
  rfl

/-- Fragment multiplicity law $\int_{(0, y]} \beta(x, y, z) \, dx = \nu(y, z) \ge 2$ on $S$. -/
def HasFragmentMultiplicity (S : Set Euc[d]) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (ν : Euc[d] → Euc[d] → ℝ) : Prop :=
  ∀ y ∈ S, ∀ z ∈ S, IntegrableOn (fun x ↦ β x y z) (lowerBox y) ∧
    (∫ x in lowerBox y, β x y z) = ν y z ∧ 2 ≤ ν y z
@[grind =] theorem hasFragmentMultiplicity_iff {S : Set Euc[d]}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {ν : Euc[d] → Euc[d] → ℝ} :
    HasFragmentMultiplicity S β ν ↔ ∀ y ∈ S, ∀ z ∈ S,
      IntegrableOn (fun x ↦ β x y z) (lowerBox y) ∧
        (∫ x in lowerBox y, β x y z) = ν y z ∧ 2 ≤ ν y z := by rfl

/-- Local fragment hypervolume conservation on $S$. -/
def ConservesFragmentHypervolume (S : Set Euc[d]) (β : Euc[d] → Euc[d] → Euc[d] → ℝ) : Prop :=
  ∀ y ∈ S, ∀ z ∈ S, IntegrableOn (fun x ↦ hypervolWeight x * β x y z) (lowerBox y) ∧
    (∫ x in lowerBox y, hypervolWeight x * β x y z) = hypervolWeight y
@[grind =] theorem conservesFragmentHypervolume_iff {S : Set Euc[d]}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} : ConservesFragmentHypervolume S β ↔ ∀ y ∈ S, ∀ z ∈ S,
      IntegrableOn (fun x ↦ hypervolWeight x * β x y z) (lowerBox y) ∧
        (∫ x in lowerBox y, hypervolWeight x * β x y z) = hypervolWeight y := by rfl

/-- Multi-index moment functional $\mathcal{M}_k(u) = \int_{\mathbb{R}_+^d} x^k u(x) \, dx$. -/
def contMoment (k : Fin d → ℕ) (u : Euc[d] → ℝ) : ℝ := ∫ x in posOrthant d, momentWeight k x * u x
theorem contMoment_def (k : Fin d → ℕ) :
    contMoment k = fun u ↦ ∫ x in posOrthant d, momentWeight k x * u x := by rfl
@[simp, grind =] theorem contMoment_apply (k : Fin d → ℕ) (u : Euc[d] → ℝ) :
    contMoment k u = ∫ x in posOrthant d, momentWeight k x * u x := by rfl

/-- Total particle number functional $\int_{\mathbb{R}_+^d} u(x) \, dx$. -/
def totalNumber (u : Euc[d] → ℝ) : ℝ := contMoment 0 u
theorem totalNumber_def : (totalNumber : (Euc[d] → ℝ) → ℝ) = contMoment 0 := by rfl
@[simp, grind =] theorem totalNumber_apply (u : Euc[d] → ℝ) :
    totalNumber u = ∫ x in posOrthant d, u x := by simp [totalNumber_def]

/-- Total hypervolume functional $\int_{\mathbb{R}_+^d} (\prod_i x_i) u(x) \, dx$. -/
def totalHypervol (u : Euc[d] → ℝ) : ℝ := contMoment (fun _ ↦ 1) u
theorem totalHypervol_def : (totalHypervol : (Euc[d] → ℝ) → ℝ) = contMoment (fun _ ↦ 1) := by rfl
@[simp, grind =] theorem totalHypervol_apply (u : Euc[d] → ℝ) :
    totalHypervol u = ∫ x in posOrthant d, hypervolWeight x * u x := by simp [totalHypervol_def]

end ContinuousModel

section ContinuousMomentLaws
variable {d : ℕ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ ν : Euc[d] → Euc[d] → ℝ}

private lemma integral_weight_mul_contGain (w u : Euc[d] → ℝ)
    (hGain : IntegrableOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦
      w p.1 * (β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2 * u p.2.1 * u p.2.2)) (contGainDomain d)) :
    IntegrableOn (fun x ↦ w x * contGain β Γ u x) (posOrthant d) ∧
      IntegrableOn (fun q : Euc[d] × Euc[d] ↦
        (∫ x in lowerBox q.1, w x * β x q.1 q.2) * (Γ q.1 q.2 * u q.1 * u q.2))
        (posOrthant d ×ˢ posOrthant d) ∧
      (∫ x in posOrthant d, w x * contGain β Γ u x) =
        ∫ z in posOrthant d, ∫ y in posOrthant d,
          (∫ x in lowerBox y, w x * β x y z) * (Γ y z * u y * u z) := by
  let G := (contGainDomain d).indicator fun p : Euc[d] × Euc[d] × Euc[d] ↦
    w p.1 * (β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2 * u p.2.1 * u p.2.2)
  have hGi : Integrable G ((volume : Measure Euc[d]).prod (volume : Measure (Euc[d] × Euc[d]))) :=
    (integrable_indicator_iff (measurableSet_contGainDomain d)).mpr hGain
  have hSliceX : (fun x ↦ ∫ q, G (x, q)) =ᵐ[volume]
      (posOrthant d).indicator (fun x ↦ w x * contGain β Γ u x) := by
    filter_upwards [hGi.prod_right_ae] with x hxInt
    by_cases hx : x ∈ posOrthant d
    · rw [indicator_of_mem hx]
      trans (∫ z, ∫ y, G (x, (y, z)))
      · exact MeasureTheory.integral_prod_symm (fun q ↦ G (x, q)) hxInt
      have hInner : (fun z ↦ ∫ y, G (x, (y, z))) = (posOrthant d).indicator
          (fun z ↦ ∫ y in upperRay x, w x * (β x y z * Γ y z * u y * u z)) := by
        ext z; by_cases hz : z ∈ posOrthant d
        · rw [indicator_of_mem hz, ← integral_indicator (measurableSet_upperRay x)]
          congr 1; ext y; by_cases hy : y ∈ upperRay x <;> simp [G, hx, hy, hz]
        · simp [hz, show (fun y ↦ G (x, (y, z))) = 0 by ext; simp [G, hz]]
      rw [hInner, integral_indicator (measurableSet_posOrthant d)]
      simp_rw [integral_const_mul]; rfl
    · simp [hx, show (fun q ↦ G (x, q)) = 0 by ext; simp [G, hx]]
  have hIntX := (integrable_indicator_iff (measurableSet_posOrthant d)).mp
    (hGi.integral_prod_left.congr hSliceX)
  have hSliceYZ : (fun q : Euc[d] × Euc[d] ↦ ∫ x, G (x, q)) =
      (posOrthant d ×ˢ posOrthant d).indicator fun q ↦
        (∫ x in lowerBox q.1, w x * β x q.1 q.2) * (Γ q.1 q.2 * u q.1 * u q.2) := by
    ext ⟨y, z⟩; by_cases hyz : (y, z) ∈ posOrthant d ×ˢ posOrthant d
    · rw [indicator_of_mem hyz]; rcases hyz with ⟨hy, hz⟩
      have hInd : (fun x ↦ G (x, (y, z))) =
          (lowerBox y).indicator fun x ↦ (w x * β x y z) * (Γ y z * u y * u z) := by
        ext x
        have hiff : (x, (y, z)) ∈ contGainDomain d ↔ x ∈ lowerBox y :=
          ⟨fun ⟨hx, hxy, _⟩ ↦ (mem_posOrthant_and_mem_upperRay_iff.mp ⟨hx, hxy⟩).2,
            fun hx ↦ ⟨(mem_posOrthant_and_mem_upperRay_iff.mpr ⟨hy, hx⟩).1,
              (mem_posOrthant_and_mem_upperRay_iff.mpr ⟨hy, hx⟩).2, hz⟩⟩
        by_cases hx : x ∈ lowerBox y
        · simp only [G, hx, indicator_of_mem, indicator_of_mem (hiff.mpr hx)]; ring
        · simp [G, hx, indicator_of_notMem (fun h ↦ hx (hiff.mp h))]
      rw [hInd, integral_indicator (measurableSet_lowerBox y), integral_mul_const]
    · have h0 : (fun x ↦ G (x, (y, z))) = 0 := funext fun x ↦
        indicator_of_notMem (fun h : (x, (y, z)) ∈ contGainDomain d ↦
          hyz ⟨(mem_posOrthant_and_mem_upperRay_iff.mp ⟨h.1, h.2.1⟩).1, h.2.2⟩) _
      simp [hyz, h0]
  have hMeasYZ := (measurableSet_posOrthant d).prod (measurableSet_posOrthant d)
  have hIntYZ : IntegrableOn (fun q : Euc[d] × Euc[d] ↦
      (∫ x in lowerBox q.1, w x * β x q.1 q.2) * (Γ q.1 q.2 * u q.1 * u q.2))
      (posOrthant d ×ˢ posOrthant d) := by
    refine (integrable_indicator_iff hMeasYZ).mp ?_
    rw [← hSliceYZ]; exact hGi.integral_prod_right
  have hIntYZProd : Integrable (fun q : Euc[d] × Euc[d] ↦
      (∫ x in lowerBox q.1, w x * β x q.1 q.2) * (Γ q.1 q.2 * u q.1 * u q.2))
      ((volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d))) := by
    rwa [Measure.prod_restrict]
  have hMeasR : (volume : Measure (Euc[d] × Euc[d])).restrict (posOrthant d ×ˢ posOrthant d) =
      (volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d)) := by
    rw [Measure.prod_restrict]; rfl
  refine ⟨hIntX, hIntYZ, ?_⟩
  rw [← integral_indicator (measurableSet_posOrthant d), integral_congr_ae hSliceX.symm,
    ← MeasureTheory.integral_prod G hGi, MeasureTheory.integral_prod_symm G hGi, hSliceYZ,
    integral_indicator hMeasYZ, hMeasR]
  exact MeasureTheory.integral_prod_symm _ hIntYZProd

/-- Exact zeroth-moment rate identity on $\mathbb{R}_+^d$ under fragment multiplicity $\nu$. -/
theorem contGain_sub_contLoss_totalNumber_eq {u : Euc[d] → ℝ}
    (hMult : HasFragmentMultiplicity (posOrthant d) β ν)
    (hGain : IntegrableOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦
      β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2 * u p.2.1 * u p.2.2) (contGainDomain d))
    (hLoss : IntegrableOn (fun q : Euc[d] × Euc[d] ↦ Γ q.1 q.2 * u q.1 * u q.2)
      (posOrthant d ×ˢ posOrthant d)) :
    (∫ x in posOrthant d, (contGain β Γ u x - contLoss Γ u x)) =
      ∫ z in posOrthant d, ∫ y in posOrthant d, (ν y z - 1) * Γ y z * u y * u z := by
  have hGain1 : IntegrableOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦
      (1 : ℝ) * (β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2 * u p.2.1 * u p.2.2)) (contGainDomain d) := by
    simpa only [one_mul] using hGain
  obtain ⟨hIntGX, hIntGYZ, hEqG⟩ := integral_weight_mul_contGain (fun _ ↦ 1) u hGain1
  simp only [one_mul] at hIntGX hIntGYZ hEqG
  have hLossProd : Integrable (fun q : Euc[d] × Euc[d] ↦ Γ q.1 q.2 * u q.1 * u q.2)
      ((volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d))) := by
    rwa [Measure.prod_restrict]
  have hIntLX : IntegrableOn (contLoss Γ u) (posOrthant d) := hLossProd.integral_prod_left
  have hNuEq : ∀ q ∈ posOrthant d ×ˢ posOrthant d,
      (∫ x in lowerBox q.1, β x q.1 q.2) * (Γ q.1 q.2 * u q.1 * u q.2) =
        ν q.1 q.2 * Γ q.1 q.2 * u q.1 * u q.2 := by
    rintro ⟨y, z⟩ ⟨hy, hz⟩; rw [(hMult y hy z hz).2.1]; ring
  have hNuProd : Integrable (fun q : Euc[d] × Euc[d] ↦ ν q.1 q.2 * Γ q.1 q.2 * u q.1 * u q.2)
      ((volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d))) := by
    rw [Measure.prod_restrict]
    exact hIntGYZ.congr_fun hNuEq ((measurableSet_posOrthant d).prod (measurableSet_posOrthant d))
  have hEqGNu : (∫ x in posOrthant d, contGain β Γ u x) =
      ∫ q, ν q.1 q.2 * Γ q.1 q.2 * u q.1 * u q.2 ∂
        (volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d)) := by
    rw [hEqG, MeasureTheory.integral_prod_symm _ hNuProd]
    exact setIntegral_congr_fun (measurableSet_posOrthant d) fun z hz ↦
      setIntegral_congr_fun (measurableSet_posOrthant d) fun y hy ↦ hNuEq (y, z) ⟨hy, hz⟩
  have hEqL : (∫ x in posOrthant d, contLoss Γ u x) = ∫ q, Γ q.1 q.2 * u q.1 * u q.2 ∂
      (volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d)) := by
    simp_rw [contLoss_apply]; exact (MeasureTheory.integral_prod _ hLossProd).symm
  have hSubProd : Integrable (fun q : Euc[d] × Euc[d] ↦
      ν q.1 q.2 * Γ q.1 q.2 * u q.1 * u q.2 - Γ q.1 q.2 * u q.1 * u q.2)
      ((volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d))) :=
    hNuProd.sub hLossProd
  rw [integral_sub hIntGX hIntLX, hEqGNu, hEqL, ← integral_sub hNuProd hLossProd,
    MeasureTheory.integral_prod_symm _ hSubProd]
  exact setIntegral_congr_fun (measurableSet_posOrthant d) fun _ _ ↦
    setIntegral_congr_fun (measurableSet_posOrthant d) fun _ _ ↦ by ring

/-- Nonnegativity of the zeroth-moment net production rate for $u \ge 0$, $\Gamma \ge 0$. -/
theorem contGain_sub_contLoss_totalNumber_nonneg {u : Euc[d] → ℝ}
    (hΓ : IsSymmetricCollisionKernel (posOrthant d) Γ)
    (hMult : HasFragmentMultiplicity (posOrthant d) β ν)
    (hu : ∀ x ∈ posOrthant d, 0 ≤ u x)
    (hGain : IntegrableOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦
      β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2 * u p.2.1 * u p.2.2) (contGainDomain d))
    (hLoss : IntegrableOn (fun q : Euc[d] × Euc[d] ↦ Γ q.1 q.2 * u q.1 * u q.2)
      (posOrthant d ×ˢ posOrthant d)) :
    0 ≤ ∫ x in posOrthant d, (contGain β Γ u x - contLoss Γ u x) := by
  rw [contGain_sub_contLoss_totalNumber_eq hMult hGain hLoss]
  exact setIntegral_nonneg (measurableSet_posOrthant d) fun z hz ↦
    setIntegral_nonneg (measurableSet_posOrthant d) fun y hy ↦
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith [(hMult y hy z hz).2.2])
        (hΓ y hy z hz).2) (hu y hy)) (hu z hz)

/-- Exact hypervolume conservation identity on $\mathbb{R}_+^d$. -/
theorem contGain_sub_contLoss_totalHypervol_eq_zero {u : Euc[d] → ℝ}
    (hCons : ConservesFragmentHypervolume (posOrthant d) β)
    (hGain : IntegrableOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦
      hypervolWeight p.1 * (β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2 * u p.2.1 * u p.2.2))
      (contGainDomain d))
    (hLoss : IntegrableOn (fun q : Euc[d] × Euc[d] ↦
      hypervolWeight q.1 * (Γ q.1 q.2 * u q.1 * u q.2)) (posOrthant d ×ˢ posOrthant d)) :
    (∫ x in posOrthant d, hypervolWeight x * (contGain β Γ u x - contLoss Γ u x)) = 0 := by
  obtain ⟨hIntGX, _, hEqG⟩ := integral_weight_mul_contGain hypervolWeight u hGain
  have hLossProd : Integrable (fun q : Euc[d] × Euc[d] ↦
      hypervolWeight q.1 * (Γ q.1 q.2 * u q.1 * u q.2))
      ((volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d))) := by
    rwa [Measure.prod_restrict]
  have hIntLX : IntegrableOn (fun x ↦ hypervolWeight x * contLoss Γ u x) (posOrthant d) :=
    hLossProd.integral_prod_left.congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [contLoss_apply, integral_const_mul])
  rw [show (fun x ↦ hypervolWeight x * (contGain β Γ u x - contLoss Γ u x)) =
      fun x ↦ hypervolWeight x * contGain β Γ u x - hypervolWeight x * contLoss Γ u x
      from funext fun _ ↦ mul_sub _ _ _, integral_sub hIntGX hIntLX, hEqG]
  have hEqG' : (∫ z in posOrthant d, ∫ y in posOrthant d,
        (∫ x in lowerBox y, hypervolWeight x * β x y z) * (Γ y z * u y * u z)) =
      ∫ z in posOrthant d, ∫ y in posOrthant d, hypervolWeight y * (Γ y z * u y * u z) :=
    setIntegral_congr_fun (measurableSet_posOrthant d) fun z hz ↦
      setIntegral_congr_fun (measurableSet_posOrthant d) fun y hy ↦ by rw [(hCons y hy z hz).2]
  have hEqL' : (∫ x in posOrthant d, hypervolWeight x * contLoss Γ u x) =
      ∫ z in posOrthant d, ∫ y in posOrthant d, hypervolWeight y * (Γ y z * u y * u z) := by
    simp_rw [contLoss_apply, ← integral_const_mul]
    rw [← MeasureTheory.integral_prod _ hLossProd, MeasureTheory.integral_prod_symm _ hLossProd]
  rw [hEqG', hEqL', sub_self]

/-- Time derivative of total particle number along a continuous $\mathrm{NCBE}$ solution. -/
theorem IsContNCBESolution.hasDerivAt_totalNumber {u₀ : Euc[d] → ℝ} {u : ℝ → Euc[d] → ℝ}
    {bound : Euc[d] → ℝ} {T t : ℝ} (hSol : IsContNCBESolution β Γ u₀ u T) (ht : t ∈ Ioo 0 T)
    (hMult : HasFragmentMultiplicity (posOrthant d) β ν)
    (huMeas : ∀ᶠ s in nhds t, AEStronglyMeasurable (u s) (volume.restrict (posOrthant d)))
    (huInt : IntegrableOn (u t) (posOrthant d)) (hBoundInt : IntegrableOn bound (posOrthant d))
    (hDom : ∀ s ∈ Icc 0 T, ∀ x ∈ posOrthant d,
      |contGain β Γ (u s) x - contLoss Γ (u s) x| ≤ bound x)
    (hGain : IntegrableOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦
      β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2 * u t p.2.1 * u t p.2.2) (contGainDomain d))
    (hLoss : IntegrableOn (fun q : Euc[d] × Euc[d] ↦ Γ q.1 q.2 * u t q.1 * u t q.2)
      (posOrthant d ×ˢ posOrthant d)) :
    HasDerivAt (fun s ↦ totalNumber (u s))
      (∫ z in posOrthant d, ∫ y in posOrthant d, (ν y z - 1) * Γ y z * u t y * u t z) t := by
  have hGain1 : IntegrableOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦
      (1 : ℝ) * (β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2 * u t p.2.1 * u t p.2.2))
      (contGainDomain d) := by simpa only [one_mul] using hGain
  have hIntGX : IntegrableOn (contGain β Γ (u t)) (posOrthant d) := by
    simpa only [one_mul] using (integral_weight_mul_contGain (fun _ ↦ 1) (u t) hGain1).1
  have hLossProd : Integrable (fun q : Euc[d] × Euc[d] ↦ Γ q.1 q.2 * u t q.1 * u t q.2)
      ((volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d))) := by
    rwa [Measure.prod_restrict]
  have hLeib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds ht.1 ht.2)
    huMeas huInt (hIntGX.sub hLossProd.integral_prod_left).aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_posOrthant d)).mono fun x hx s hs ↦ by
      simpa only [Real.norm_eq_abs] using hDom s hs x hx)
    hBoundInt ((ae_restrict_mem (measurableSet_posOrthant d)).mono fun x hx s hs ↦
      hSol.2.2.2.2.2 s hs x hx)).2
  rw [contGain_sub_contLoss_totalNumber_eq hMult hGain hLoss] at hLeib
  simpa only [totalNumber_apply] using hLeib

/-- Zero time derivative of total hypervolume along a continuous $\mathrm{NCBE}$ solution. -/
theorem IsContNCBESolution.hasDerivAt_totalHypervol {u₀ : Euc[d] → ℝ} {u : ℝ → Euc[d] → ℝ}
    {bound : Euc[d] → ℝ} {T t : ℝ} (hSol : IsContNCBESolution β Γ u₀ u T) (ht : t ∈ Ioo 0 T)
    (hCons : ConservesFragmentHypervolume (posOrthant d) β)
    (huMeas : ∀ᶠ s in nhds t, AEStronglyMeasurable (fun x ↦ hypervolWeight x * u s x)
      (volume.restrict (posOrthant d)))
    (huInt : IntegrableOn (fun x ↦ hypervolWeight x * u t x) (posOrthant d))
    (hBoundInt : IntegrableOn bound (posOrthant d))
    (hDom : ∀ s ∈ Icc 0 T, ∀ x ∈ posOrthant d,
      |hypervolWeight x * (contGain β Γ (u s) x - contLoss Γ (u s) x)| ≤ bound x)
    (hGain : IntegrableOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦
      hypervolWeight p.1 * (β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2 * u t p.2.1 * u t p.2.2))
      (contGainDomain d))
    (hLoss : IntegrableOn (fun q : Euc[d] × Euc[d] ↦
      hypervolWeight q.1 * (Γ q.1 q.2 * u t q.1 * u t q.2)) (posOrthant d ×ˢ posOrthant d)) :
    HasDerivAt (fun s ↦ totalHypervol (u s)) 0 t := by
  have hIntGX := (integral_weight_mul_contGain hypervolWeight (u t) hGain).1
  have hLossProd : Integrable (fun q : Euc[d] × Euc[d] ↦
      hypervolWeight q.1 * (Γ q.1 q.2 * u t q.1 * u t q.2))
      ((volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d))) := by
    rwa [Measure.prod_restrict]
  have hIntLX : IntegrableOn (fun x ↦ hypervolWeight x * contLoss Γ (u t) x) (posOrthant d) :=
    hLossProd.integral_prod_left.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [contLoss_apply, integral_const_mul])
  have hF'Meas : AEStronglyMeasurable
      (fun x ↦ hypervolWeight x * (contGain β Γ (u t) x - contLoss Γ (u t) x))
      (volume.restrict (posOrthant d)) := by
    rw [show (fun x ↦ hypervolWeight x * (contGain β Γ (u t) x - contLoss Γ (u t) x)) =
        fun x ↦ hypervolWeight x * contGain β Γ (u t) x - hypervolWeight x * contLoss Γ (u t) x
      from funext fun _ ↦ mul_sub _ _ _]
    exact (hIntGX.sub hIntLX).aestronglyMeasurable
  have hLeib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds ht.1 ht.2)
    huMeas huInt hF'Meas
    ((ae_restrict_mem (measurableSet_posOrthant d)).mono fun x hx s hs ↦ by
      simpa only [Real.norm_eq_abs] using hDom s hs x hx)
    hBoundInt ((ae_restrict_mem (measurableSet_posOrthant d)).mono fun x hx s hs ↦
      (hSol.2.2.2.2.2 s hs x hx).const_mul (hypervolWeight x))).2
  rw [contGain_sub_contLoss_totalHypervol_eq_zero hCons hGain hLoss] at hLeib
  simpa only [totalHypervol_apply] using hLeib

end ContinuousMomentLaws

/-! ### 3. Truncated Operators, Multilinearity, $L^2(\mathcal{D})$ Bounds, and Weak Forms -/

section TruncatedDefs
variable {d : ℕ}

/-- Continuity, nonnegativity, and uniform bound $0 \le \Gamma(x, y) \le C_0$ on $\mathcal{D}$. -/
def IsBoundedCollisionKernel (xMax : Fin d → ℝ) (Γ : Euc[d] → Euc[d] → ℝ) (C₀ : ℝ) : Prop :=
  0 ≤ C₀ ∧ ContinuousOn (Function.uncurry Γ)
      ((truncDomain xMax : Set Euc[d]) ×ˢ (truncDomain xMax : Set Euc[d])) ∧
    ∀ x ∈ truncDomain xMax, ∀ y ∈ truncDomain xMax, 0 ≤ Γ x y ∧ Γ x y ≤ C₀
@[grind =] theorem isBoundedCollisionKernel_iff {xMax : Fin d → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {C₀ : ℝ} : IsBoundedCollisionKernel xMax Γ C₀ ↔
      0 ≤ C₀ ∧ ContinuousOn (Function.uncurry Γ)
          ((truncDomain xMax : Set Euc[d]) ×ˢ (truncDomain xMax : Set Euc[d])) ∧
        ∀ x ∈ truncDomain xMax, ∀ y ∈ truncDomain xMax, 0 ≤ Γ x y ∧ Γ x y ≤ C₀ := by rfl

/-- Continuity, nonnegativity, and bound $0 \le \beta(x, y, z) \le b_0$ on $\mathcal{D}$. -/
def IsBoundedBreakageKernel (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (b₀ : ℝ) :
    Prop :=
  0 ≤ b₀ ∧ ContinuousOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦ β p.1 p.2.1 p.2.2)
      ((truncDomain xMax : Set Euc[d]) ×ˢ (truncDomain xMax : Set Euc[d]) ×ˢ
        (truncDomain xMax : Set Euc[d])) ∧
    ∀ x ∈ truncDomain xMax, ∀ y ∈ truncDomain xMax, ∀ z ∈ truncDomain xMax,
      0 ≤ β x y z ∧ β x y z ≤ b₀
@[grind =] theorem isBoundedBreakageKernel_iff {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {b₀ : ℝ} : IsBoundedBreakageKernel xMax β b₀ ↔
      0 ≤ b₀ ∧ ContinuousOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦ β p.1 p.2.1 p.2.2)
          ((truncDomain xMax : Set Euc[d]) ×ˢ (truncDomain xMax : Set Euc[d]) ×ˢ
            (truncDomain xMax : Set Euc[d])) ∧
        ∀ x ∈ truncDomain xMax, ∀ y ∈ truncDomain xMax, ∀ z ∈ truncDomain xMax,
          0 ≤ β x y z ∧ β x y z ≤ b₀ := by rfl

/-- Collisional loss trilinear form $\mathcal{A}(u, v; \varphi)$ on $L^2(\mathcal{D})$. -/
def aggForm (xMax : Fin d → ℝ) (Γ : Euc[d] → Euc[d] → ℝ) (u v φ : TruncL2 xMax) : ℝ :=
  ∫ x, (φ : Euc[d] → ℝ) x * (u : Euc[d] → ℝ) x *
    (∫ y, Γ x y * (v : Euc[d] → ℝ) y ∂truncMeasure xMax) ∂truncMeasure xMax

/-- Truncated breakage gain trilinear form $\mathcal{B}(u, v; \varphi)$ on $L^2(\mathcal{D})$. -/
def breakForm (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (u v φ : TruncL2 xMax) : ℝ :=
  ∫ x, (φ : Euc[d] → ℝ) x * (∫ y in upperTruncBox xMax x,
    (∫ z, β x y z * Γ y z * (u : Euc[d] → ℝ) y * (v : Euc[d] → ℝ) z ∂truncMeasure xMax)
    ∂volume) ∂truncMeasure xMax

section TruncFormAPI
variable (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
theorem aggForm_def : aggForm xMax Γ = fun u v φ : TruncL2 xMax ↦
    ∫ x, (φ : Euc[d] → ℝ) x * (u : Euc[d] → ℝ) x *
      (∫ y, Γ x y * (v : Euc[d] → ℝ) y ∂truncMeasure xMax) ∂truncMeasure xMax := by rfl
@[grind =] theorem aggForm_apply (u v φ : TruncL2 xMax) : aggForm xMax Γ u v φ =
    ∫ x, (φ : Euc[d] → ℝ) x * (u : Euc[d] → ℝ) x *
      (∫ y, Γ x y * (v : Euc[d] → ℝ) y ∂truncMeasure xMax) ∂truncMeasure xMax := by rfl
theorem breakForm_def : breakForm xMax β Γ = fun u v φ : TruncL2 xMax ↦
    ∫ x, (φ : Euc[d] → ℝ) x * (∫ y in upperTruncBox xMax x,
      (∫ z, β x y z * Γ y z * (u : Euc[d] → ℝ) y * (v : Euc[d] → ℝ) z ∂truncMeasure xMax)
      ∂volume) ∂truncMeasure xMax := by rfl
@[grind =] theorem breakForm_apply (u v φ : TruncL2 xMax) : breakForm xMax β Γ u v φ =
    ∫ x, (φ : Euc[d] → ℝ) x * (∫ y in upperTruncBox xMax x,
      (∫ z, β x y z * Γ y z * (u : Euc[d] → ℝ) y * (v : Euc[d] → ℝ) z ∂truncMeasure xMax)
      ∂volume) ∂truncMeasure xMax := by rfl
end TruncFormAPI

end TruncatedDefs

section TruncatedAlgebraAndBounds
variable {d : ℕ}

section UnconditionalMultilinear
variable (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)

private lemma restrict_upperTruncBox_eq {x : Euc[d]} (hx : x ∈ truncDomain xMax) :
    volume.restrict (upperTruncBox xMax x) =
      (truncMeasure xMax).restrict (upperTruncBox xMax x) := by
  rw [truncMeasure_def, Measure.restrict_restrict (measurableSet_upperTruncBox xMax x),
    inter_eq_self_of_subset_left (upperTruncBox_subset_truncDomain hx)]

/-- Left scalar homogeneity of `aggForm`. -/
theorem aggForm_smul_left (c : ℝ) (u v φ : TruncL2 xMax) :
    aggForm xMax Γ (c • u) v φ = c * aggForm xMax Γ u v φ := by
  rw [aggForm_apply, aggForm_apply, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c u] with _ hx; simp only [hx, Pi.smul_apply, smul_eq_mul]; ring

/-- Middle scalar homogeneity of `aggForm`. -/
theorem aggForm_smul_middle (c : ℝ) (u v φ : TruncL2 xMax) :
    aggForm xMax Γ u (c • v) φ = c * aggForm xMax Γ u v φ := by
  rw [aggForm_apply, aggForm_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  have hI : (∫ y, Γ x y * ((c • v : TruncL2 xMax) : Euc[d] → ℝ) y ∂truncMeasure xMax) =
      c * ∫ y, Γ x y * (v : Euc[d] → ℝ) y ∂truncMeasure xMax := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c v] with _ hy; simp only [hy, Pi.smul_apply, smul_eq_mul]; ring
  rw [hI]; ring

/-- Right scalar homogeneity of `aggForm`. -/
theorem aggForm_smul_right (c : ℝ) (u v φ : TruncL2 xMax) :
    aggForm xMax Γ u v (c • φ) = c * aggForm xMax Γ u v φ := by
  rw [aggForm_apply, aggForm_apply, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c φ] with _ hx; simp only [hx, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem aggForm_zero_left (v φ : TruncL2 xMax) : aggForm xMax Γ 0 v φ = 0 := by
  rw [← zero_smul ℝ (0 : TruncL2 xMax), aggForm_smul_left, zero_mul]
@[simp] theorem aggForm_zero_middle (u φ : TruncL2 xMax) : aggForm xMax Γ u 0 φ = 0 := by
  rw [← zero_smul ℝ (0 : TruncL2 xMax), aggForm_smul_middle, zero_mul]
@[simp] theorem aggForm_zero_right (u v : TruncL2 xMax) : aggForm xMax Γ u v 0 = 0 := by
  rw [← zero_smul ℝ (0 : TruncL2 xMax), aggForm_smul_right, zero_mul]

/-- Left scalar homogeneity of `breakForm`. -/
theorem breakForm_smul_left (c : ℝ) (u v φ : TruncL2 xMax) :
    breakForm xMax β Γ (c • u) v φ = c * breakForm xMax β Γ u v φ := by
  rw [breakForm_apply, breakForm_apply, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_truncDomain xMax)] with x hx
  have hY : (∫ y in upperTruncBox xMax x, (∫ z, β x y z * Γ y z *
        ((c • u : TruncL2 xMax) : Euc[d] → ℝ) y *
          (v : Euc[d] → ℝ) z ∂truncMeasure xMax) ∂volume) =
      c * ∫ y in upperTruncBox xMax x, (∫ z, β x y z * Γ y z * (u : Euc[d] → ℝ) y *
        (v : Euc[d] → ℝ) z ∂truncMeasure xMax) ∂volume := by
    rw [← integral_const_mul, restrict_upperTruncBox_eq xMax hx]; refine integral_congr_ae ?_
    filter_upwards [ae_mono Measure.restrict_le_self (Lp.coeFn_smul c u)] with y hy
    rw [← integral_const_mul]; congr 1; ext z
    simp only [hy, Pi.smul_apply, smul_eq_mul]; ring
  rw [hY]; ring

/-- Middle scalar homogeneity of `breakForm`. -/
theorem breakForm_smul_middle (c : ℝ) (u v φ : TruncL2 xMax) :
    breakForm xMax β Γ u (c • v) φ = c * breakForm xMax β Γ u v φ := by
  rw [breakForm_apply, breakForm_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  have hY : (∫ y in upperTruncBox xMax x, (∫ z, β x y z * Γ y z * (u : Euc[d] → ℝ) y *
        ((c • v : TruncL2 xMax) : Euc[d] → ℝ) z ∂truncMeasure xMax) ∂volume) =
      c * ∫ y in upperTruncBox xMax x, (∫ z, β x y z * Γ y z * (u : Euc[d] → ℝ) y *
        (v : Euc[d] → ℝ) z ∂truncMeasure xMax) ∂volume := by
    rw [← integral_const_mul]; congr 1; ext y; rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c v] with _ hz; simp only [hz, Pi.smul_apply, smul_eq_mul]; ring
  rw [hY]; ring

/-- Right scalar homogeneity of `breakForm`. -/
theorem breakForm_smul_right (c : ℝ) (u v φ : TruncL2 xMax) :
    breakForm xMax β Γ u v (c • φ) = c * breakForm xMax β Γ u v φ := by
  rw [breakForm_apply, breakForm_apply, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c φ] with _ hx; simp only [hx, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem breakForm_zero_left (v φ : TruncL2 xMax) : breakForm xMax β Γ 0 v φ = 0 := by
  rw [← zero_smul ℝ (0 : TruncL2 xMax), breakForm_smul_left, zero_mul]
@[simp] theorem breakForm_zero_middle (u φ : TruncL2 xMax) : breakForm xMax β Γ u 0 φ = 0 := by
  rw [← zero_smul ℝ (0 : TruncL2 xMax), breakForm_smul_middle, zero_mul]
@[simp] theorem breakForm_zero_right (u v : TruncL2 xMax) : breakForm xMax β Γ u v 0 = 0 := by
  rw [← zero_smul ℝ (0 : TruncL2 xMax), breakForm_smul_right, zero_mul]

end UnconditionalMultilinear

section BoundedMultilinearAndEstimates
variable {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
  {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ}

private lemma integrable_truncL2 (w : TruncL2 xMax) :
    Integrable (w : Euc[d] → ℝ) (truncMeasure xMax) := by
  let oneLp : TruncL2 xMax :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (truncMeasure xMax) univ) (1 : ℝ)
  refine (L2.integrable_inner (𝕜 := ℝ) oneLp w).congr ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
    (hμs := measure_ne_top (truncMeasure xMax) univ) (c := (1 : ℝ))] with x hx
  change (w : Euc[d] → ℝ) x * (oneLp : Euc[d] → ℝ) x = (w : Euc[d] → ℝ) x
  rw [show (oneLp : Euc[d] → ℝ) x = 1 by simpa [oneLp] using hx, mul_one]

private lemma integrable_mul_truncL2 (f g : TruncL2 xMax) :
    Integrable (fun x ↦ (f : Euc[d] → ℝ) x * (g : Euc[d] → ℝ) x) (truncMeasure xMax) :=
  (L2.integrable_inner (𝕜 := ℝ) g f).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply])

private lemma integral_abs_le_truncVol_rpow_mul_norm (hx : ∀ i, 0 ≤ xMax i) (w : TruncL2 xMax) :
    (∫ x, |(w : Euc[d] → ℝ) x| ∂truncMeasure xMax) ≤ (truncVol xMax) ^ ((1 : ℝ) / 2) * ‖w‖ := by
  let oneLp : TruncL2 xMax :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (truncMeasure xMax) univ) (1 : ℝ)
  have hEq : (∫ x, |(w : Euc[d] → ℝ) x| ∂truncMeasure xMax) = inner ℝ oneLp |w| := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ
      (measure_ne_top (truncMeasure xMax) univ), Measure.restrict_univ]
    exact integral_congr_ae (Lp.coeFn_abs w).symm
  rw [hEq]; refine (real_inner_le_norm oneLp |w|).trans ?_; rw [norm_abs_eq_norm]; gcongr
  simpa [oneLp, truncMeasure_real_univ hx] using
    norm_indicatorConstLp_le (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top (truncMeasure xMax) univ) (c := (1 : ℝ))

private lemma integral_abs_mul_le_norm_mul_norm (f g : TruncL2 xMax) :
    (∫ x, |(f : Euc[d] → ℝ) x * (g : Euc[d] → ℝ) x| ∂truncMeasure xMax) ≤ ‖f‖ * ‖g‖ := by
  have hEq : (∫ x, |(f : Euc[d] → ℝ) x * (g : Euc[d] → ℝ) x| ∂truncMeasure xMax) =
      inner ℝ |g| |f| := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs f, Lp.coeFn_abs g] with _ hfx hgx; simp [hfx, hgx, abs_mul]
  rw [hEq]; exact (real_inner_le_norm |g| |f|).trans_eq
    (by rw [norm_abs_eq_norm, norm_abs_eq_norm, mul_comm])

private abbrev aggIntegrand (Γ : Euc[d] → Euc[d] → ℝ) (u v φ : Euc[d] → ℝ) (q : Euc[d] × Euc[d]) :
    ℝ := Γ q.1 q.2 * ((φ q.1 * u q.1) * v q.2)

private lemma collisionKernel_meas_and_bound (hΓ : IsBoundedCollisionKernel xMax Γ C₀) :
    AEStronglyMeasurable (Function.uncurry Γ) ((truncMeasure xMax).prod (truncMeasure xMax)) ∧
      ∀ᵐ q ∂(truncMeasure xMax).prod (truncMeasure xMax), ‖Function.uncurry Γ q‖ ≤ C₀ := by
  rw [truncMeasure_def, Measure.prod_restrict]
  have hMeasD := (measurableSet_truncDomain xMax).prod (measurableSet_truncDomain xMax)
  refine ⟨hΓ.2.1.aestronglyMeasurable hMeasD, ?_⟩
  filter_upwards [ae_restrict_mem hMeasD] with ⟨x, y⟩ ⟨hx, hy⟩
  simpa [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (hΓ.2.2 x hx y hy).1] using
    (hΓ.2.2 x hx y hy).2

private lemma aggIntegrand_integrable (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (u v φ : TruncL2 xMax) :
    Integrable (aggIntegrand Γ u v φ) ((truncMeasure xMax).prod (truncMeasure xMax)) :=
  let ⟨hM, hB⟩ := collisionKernel_meas_and_bound hΓ
  ((integrable_mul_truncL2 φ u).mul_prod (integrable_truncL2 v)).bdd_mul hM hB

private lemma aggForm_eq_prod_integral (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (u v φ : TruncL2 xMax) : aggForm xMax Γ u v φ =
      ∫ q, aggIntegrand Γ u v φ q ∂(truncMeasure xMax).prod (truncMeasure xMax) := by
  rw [MeasureTheory.integral_prod _ (aggIntegrand_integrable hΓ u v φ), aggForm_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only [aggIntegrand]
  simp_rw [show ∀ y, Γ x y * (((φ : Euc[d] → ℝ) x * (u : Euc[d] → ℝ) x) * (v : Euc[d] → ℝ) y) =
    ((φ : Euc[d] → ℝ) x * (u : Euc[d] → ℝ) x) * (Γ x y * (v : Euc[d] → ℝ) y) from fun _ ↦ by ring,
    integral_const_mul]

/-- Left additivity of `aggForm`. -/
theorem aggForm_add_left (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u₁ u₂ v φ : TruncL2 xMax) :
    aggForm xMax Γ (u₁ + u₂) v φ = aggForm xMax Γ u₁ v φ + aggForm xMax Γ u₂ v φ := by
  rw [aggForm_eq_prod_integral hΓ, aggForm_eq_prod_integral hΓ, aggForm_eq_prod_integral hΓ,
    ← integral_add (aggIntegrand_integrable hΓ u₁ v φ) (aggIntegrand_integrable hΓ u₂ v φ)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u₁ u₂)] with _ hq
  dsimp only [aggIntegrand]; simp only [hq, Pi.add_apply]; ring

/-- Middle additivity of `aggForm`. -/
theorem aggForm_add_middle (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v₁ v₂ φ : TruncL2 xMax) :
    aggForm xMax Γ u (v₁ + v₂) φ = aggForm xMax Γ u v₁ φ + aggForm xMax Γ u v₂ φ := by
  rw [aggForm_eq_prod_integral hΓ, aggForm_eq_prod_integral hΓ, aggForm_eq_prod_integral hΓ,
    ← integral_add (aggIntegrand_integrable hΓ u v₁ φ) (aggIntegrand_integrable hΓ u v₂ φ)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add v₁ v₂)] with _ hq
  dsimp only [aggIntegrand]; simp only [hq, Pi.add_apply]; ring

/-- Right additivity of `aggForm`. -/
theorem aggForm_add_right (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v φ₁ φ₂ : TruncL2 xMax) :
    aggForm xMax Γ u v (φ₁ + φ₂) = aggForm xMax Γ u v φ₁ + aggForm xMax Γ u v φ₂ := by
  rw [aggForm_eq_prod_integral hΓ, aggForm_eq_prod_integral hΓ, aggForm_eq_prod_integral hΓ,
    ← integral_add (aggIntegrand_integrable hΓ u v φ₁) (aggIntegrand_integrable hΓ u v φ₂)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add φ₁ φ₂)] with _ hq
  dsimp only [aggIntegrand]; simp only [hq, Pi.add_apply]; ring

/-- Left subtraction linearity of `aggForm`. -/
theorem aggForm_sub_left (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u₁ u₂ v φ : TruncL2 xMax) :
    aggForm xMax Γ (u₁ - u₂) v φ = aggForm xMax Γ u₁ v φ - aggForm xMax Γ u₂ v φ := by
  rw [sub_eq_add_neg, aggForm_add_left hΓ, ← neg_one_smul ℝ u₂, aggForm_smul_left]; ring

/-- Middle subtraction linearity of `aggForm`. -/
theorem aggForm_sub_middle (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v₁ v₂ φ : TruncL2 xMax) :
    aggForm xMax Γ u (v₁ - v₂) φ = aggForm xMax Γ u v₁ φ - aggForm xMax Γ u v₂ φ := by
  rw [sub_eq_add_neg, aggForm_add_middle hΓ, ← neg_one_smul ℝ v₂, aggForm_smul_middle]; ring

/-- Right subtraction linearity of `aggForm`. -/
theorem aggForm_sub_right (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v φ₁ φ₂ : TruncL2 xMax) :
    aggForm xMax Γ u v (φ₁ - φ₂) = aggForm xMax Γ u v φ₁ - aggForm xMax Γ u v φ₂ := by
  rw [sub_eq_add_neg, aggForm_add_right hΓ, ← neg_one_smul ℝ φ₂, aggForm_smul_right]; ring

/-- Quadratic difference decomposition for `aggForm`. -/
theorem aggForm_diag_sub_diag (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u w φ : TruncL2 xMax) :
    aggForm xMax Γ u u φ - aggForm xMax Γ w w φ =
      aggForm xMax Γ (u - w) u φ + aggForm xMax Γ w (u - w) φ := by
  rw [aggForm_sub_left hΓ, aggForm_sub_middle hΓ]; ring

/-- Cauchy–Schwarz $L^2(\mathcal{D})$ bound for `aggForm`. -/
theorem abs_aggForm_le (hx : ∀ i, 0 ≤ xMax i) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (u v φ : TruncL2 xMax) :
    |aggForm xMax Γ u v φ| ≤ C₀ * (truncVol xMax) ^ ((1 : ℝ) / 2) * ‖φ‖ * ‖u‖ * ‖v‖ := by
  rw [aggForm_eq_prod_integral hΓ, ← Real.norm_eq_abs]
  have hMajor : Integrable (fun q : Euc[d] × Euc[d] ↦
      C₀ * (‖(φ : Euc[d] → ℝ) q.1 * (u : Euc[d] → ℝ) q.1‖ * ‖(v : Euc[d] → ℝ) q.2‖))
      ((truncMeasure xMax).prod (truncMeasure xMax)) :=
    ((integrable_mul_truncL2 φ u).norm.mul_prod (integrable_truncL2 v).norm).const_mul C₀
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono_ae (aggIntegrand_integrable hΓ u v φ).norm hMajor ?_).trans ?_
  · filter_upwards [(collisionKernel_meas_and_bound hΓ).2] with q hq
    dsimp only [aggIntegrand]; rw [norm_mul (Γ q.1 q.2), norm_mul (_ * _)]
    exact mul_le_mul_of_nonneg_right hq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [integral_const_mul,
      integral_prod_mul (fun x ↦ ‖(φ : Euc[d] → ℝ) x * (u : Euc[d] → ℝ) x‖)
        (fun y ↦ ‖(v : Euc[d] → ℝ) y‖)]
    simp only [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (integral_abs_mul_le_norm_mul_norm φ u)
      (integral_abs_le_truncVol_rpow_mul_norm hx v) (integral_nonneg fun _ ↦ abs_nonneg _)
      (mul_nonneg (norm_nonneg φ) (norm_nonneg u))) hΓ.1).trans_eq (by ring)

private def breakTriSet (xMax : Fin d → ℝ) : Set (Euc[d] × Euc[d] × Euc[d]) :=
  {p | p.2.1 ∈ upperTruncBox xMax p.1}

private lemma measurableSet_breakTriSet (xMax : Fin d → ℝ) :
    MeasurableSet (breakTriSet xMax) := by
  rw [show breakTriSet xMax =
    ⋂ i : Fin d, {p | p.1 i ≤ p.2.1 i} ∩ {p | p.2.1 i < xMax i} by ext; simp [breakTriSet]]
  exact .iInter fun i ↦ (isClosed_le (by fun_prop) (by fun_prop)).measurableSet.inter
    (isOpen_lt (by fun_prop) continuous_const).measurableSet

private abbrev breakIntegrand (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (u v φ : Euc[d] → ℝ) : Euc[d] × Euc[d] × Euc[d] → ℝ :=
  (breakTriSet xMax).indicator fun p ↦
    (β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2) * (φ p.1 * (u p.2.1 * v p.2.2))

private lemma breakageKernel_meas_and_bound (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) :
    AEStronglyMeasurable (fun p : Euc[d] × Euc[d] × Euc[d] ↦ β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2)
      ((truncMeasure xMax).prod ((truncMeasure xMax).prod (truncMeasure xMax))) ∧
    ∀ᵐ p ∂(truncMeasure xMax).prod ((truncMeasure xMax).prod (truncMeasure xMax)),
      ‖β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2‖ ≤ C₀ * b₀ := by
  rw [truncMeasure_def, Measure.prod_restrict, Measure.prod_restrict]
  have hMeas3 := (measurableSet_truncDomain xMax).prod
    ((measurableSet_truncDomain xMax).prod (measurableSet_truncDomain xMax))
  have hCont := hβ.2.1.mul (hΓ.2.1.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
  refine ⟨hCont.aestronglyMeasurable hMeas3, ?_⟩
  filter_upwards [ae_restrict_mem hMeas3] with ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ.2.2 x hx y hy z hz).1,
    abs_of_nonneg (hΓ.2.2 y hy z hz).1, mul_comm C₀ b₀]
  exact mul_le_mul (hβ.2.2 x hx y hy z hz).2 (hΓ.2.2 y hy z hz).2 (hΓ.2.2 y hy z hz).1 hβ.1

private lemma breakIntegrand_integrable (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v φ : TruncL2 xMax) :
    Integrable (breakIntegrand xMax β Γ u v φ)
      ((truncMeasure xMax).prod ((truncMeasure xMax).prod (truncMeasure xMax))) :=
  let ⟨hM, hB⟩ := breakageKernel_meas_and_bound hβ hΓ
  (((integrable_truncL2 φ).mul_prod ((integrable_truncL2 u).mul_prod
    (integrable_truncL2 v))).bdd_mul hM hB).indicator (measurableSet_breakTriSet xMax)

private lemma breakForm_eq_prod_integral (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v φ : TruncL2 xMax) :
    breakForm xMax β Γ u v φ = ∫ p, breakIntegrand xMax β Γ u v φ p
      ∂(truncMeasure xMax).prod ((truncMeasure xMax).prod (truncMeasure xMax)) := by
  rw [MeasureTheory.integral_prod _ (breakIntegrand_integrable hβ hΓ u v φ), breakForm_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_truncDomain xMax),
    (breakIntegrand_integrable hβ hΓ u v φ).prod_right_ae] with x hx hxInt
  rw [MeasureTheory.integral_prod _ hxInt, restrict_upperTruncBox_eq xMax hx,
    ← integral_indicator (measurableSet_upperTruncBox xMax x), ← integral_const_mul]
  congr 1; ext y; by_cases hy : y ∈ upperTruncBox xMax x
  · rw [indicator_of_mem hy, ← integral_const_mul]; congr 1; ext z
    have hp : (x, y, z) ∈ breakTriSet xMax := hy
    simp only [breakIntegrand, indicator_of_mem hp]; ring
  · have h0 : (fun z ↦ breakIntegrand xMax β Γ u v φ (x, y, z)) = 0 :=
      funext fun z ↦ indicator_of_notMem (show (x, y, z) ∉ breakTriSet xMax from hy) _
    simp [hy, h0]

/-- Left additivity of `breakForm`. -/
theorem breakForm_add_left (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u₁ u₂ v φ : TruncL2 xMax) :
    breakForm xMax β Γ (u₁ + u₂) v φ =
      breakForm xMax β Γ u₁ v φ + breakForm xMax β Γ u₂ v φ := by
  rw [breakForm_eq_prod_integral hβ hΓ, breakForm_eq_prod_integral hβ hΓ,
    breakForm_eq_prod_integral hβ hΓ, ← integral_add (breakIntegrand_integrable hβ hΓ u₁ v φ)
      (breakIntegrand_integrable hβ hΓ u₂ v φ)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u₁ u₂))] with p hp
  by_cases hS : p ∈ breakTriSet xMax <;> simp only [breakIntegrand, hS, indicator_of_mem,
    indicator_of_notMem, not_false_eq_true, Pi.add_apply, hp] <;> ring

/-- Middle additivity of `breakForm`. -/
theorem breakForm_add_middle (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v₁ v₂ φ : TruncL2 xMax) :
    breakForm xMax β Γ u (v₁ + v₂) φ =
      breakForm xMax β Γ u v₁ φ + breakForm xMax β Γ u v₂ φ := by
  rw [breakForm_eq_prod_integral hβ hΓ, breakForm_eq_prod_integral hβ hΓ,
    breakForm_eq_prod_integral hβ hΓ, ← integral_add (breakIntegrand_integrable hβ hΓ u v₁ φ)
      (breakIntegrand_integrable hβ hΓ u v₂ φ)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add v₁ v₂))] with p hp
  by_cases hS : p ∈ breakTriSet xMax <;> simp only [breakIntegrand, hS, indicator_of_mem,
    indicator_of_notMem, not_false_eq_true, Pi.add_apply, hp] <;> ring

/-- Right additivity of `breakForm`. -/
theorem breakForm_add_right (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v φ₁ φ₂ : TruncL2 xMax) :
    breakForm xMax β Γ u v (φ₁ + φ₂) =
      breakForm xMax β Γ u v φ₁ + breakForm xMax β Γ u v φ₂ := by
  rw [breakForm_eq_prod_integral hβ hΓ, breakForm_eq_prod_integral hβ hΓ,
    breakForm_eq_prod_integral hβ hΓ, ← integral_add (breakIntegrand_integrable hβ hΓ u v φ₁)
      (breakIntegrand_integrable hβ hΓ u v φ₂)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add φ₁ φ₂)] with p hp
  by_cases hS : p ∈ breakTriSet xMax <;> simp only [breakIntegrand, hS, indicator_of_mem,
    indicator_of_notMem, not_false_eq_true, Pi.add_apply, hp] <;> ring

/-- Left subtraction linearity of `breakForm`. -/
theorem breakForm_sub_left (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u₁ u₂ v φ : TruncL2 xMax) :
    breakForm xMax β Γ (u₁ - u₂) v φ =
      breakForm xMax β Γ u₁ v φ - breakForm xMax β Γ u₂ v φ := by
  rw [sub_eq_add_neg, breakForm_add_left hβ hΓ, ← neg_one_smul ℝ u₂, breakForm_smul_left]; ring

/-- Middle subtraction linearity of `breakForm`. -/
theorem breakForm_sub_middle (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v₁ v₂ φ : TruncL2 xMax) :
    breakForm xMax β Γ u (v₁ - v₂) φ =
      breakForm xMax β Γ u v₁ φ - breakForm xMax β Γ u v₂ φ := by
  rw [sub_eq_add_neg, breakForm_add_middle hβ hΓ, ← neg_one_smul ℝ v₂, breakForm_smul_middle]
  ring

/-- Right subtraction linearity of `breakForm`. -/
theorem breakForm_sub_right (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v φ₁ φ₂ : TruncL2 xMax) :
    breakForm xMax β Γ u v (φ₁ - φ₂) =
      breakForm xMax β Γ u v φ₁ - breakForm xMax β Γ u v φ₂ := by
  rw [sub_eq_add_neg, breakForm_add_right hβ hΓ, ← neg_one_smul ℝ φ₂, breakForm_smul_right]; ring

/-- Quadratic difference decomposition for `breakForm`. -/
theorem breakForm_diag_sub_diag (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u w φ : TruncL2 xMax) :
    breakForm xMax β Γ u u φ - breakForm xMax β Γ w w φ =
      breakForm xMax β Γ (u - w) u φ + breakForm xMax β Γ w (u - w) φ := by
  rw [breakForm_sub_left hβ hΓ, breakForm_sub_middle hβ hΓ]; ring

/-- Cauchy–Schwarz $L^2(\mathcal{D})$ bound for `breakForm`. -/
theorem abs_breakForm_le (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v φ : TruncL2 xMax) :
    |breakForm xMax β Γ u v φ| ≤
      C₀ * b₀ * (truncVol xMax) ^ ((3 : ℝ) / 2) * ‖φ‖ * ‖u‖ * ‖v‖ := by
  rw [breakForm_eq_prod_integral hβ hΓ, ← Real.norm_eq_abs]
  have hMajor : Integrable (fun p : Euc[d] × Euc[d] × Euc[d] ↦ (C₀ * b₀) *
      (‖(φ : Euc[d] → ℝ) p.1‖ * (‖(u : Euc[d] → ℝ) p.2.1‖ * ‖(v : Euc[d] → ℝ) p.2.2‖)))
      ((truncMeasure xMax).prod ((truncMeasure xMax).prod (truncMeasure xMax))) :=
    (((integrable_truncL2 φ).norm.mul_prod ((integrable_truncL2 u).norm.mul_prod
      (integrable_truncL2 v).norm)).const_mul (C₀ * b₀))
  have hV : 0 ≤ truncVol xMax := truncVol_nonneg hx
  have hV12 : 0 ≤ (truncVol xMax) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hV _
  have hRpow : (truncVol xMax) ^ ((1 : ℝ) / 2) * (truncVol xMax) ^ ((1 : ℝ) / 2) *
      (truncVol xMax) ^ ((1 : ℝ) / 2) = (truncVol xMax) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add' hV (by norm_num), ← Real.rpow_add' hV (by norm_num)]; norm_num
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono_ae (breakIntegrand_integrable hβ hΓ u v φ).norm hMajor ?_).trans ?_
  · filter_upwards [(breakageKernel_meas_and_bound hβ hΓ).2] with p hp
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_mul (β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2), norm_mul ((φ : Euc[d] → ℝ) p.1),
      norm_mul ((u : Euc[d] → ℝ) p.2.1)]
    exact mul_le_mul_of_nonneg_right hp
      (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  · rw [integral_const_mul,
      integral_prod_mul (fun x ↦ ‖(φ : Euc[d] → ℝ) x‖)
        (fun q : Euc[d] × Euc[d] ↦ ‖(u : Euc[d] → ℝ) q.1‖ * ‖(v : Euc[d] → ℝ) q.2‖),
      integral_prod_mul (fun y ↦ ‖(u : Euc[d] → ℝ) y‖) (fun z ↦ ‖(v : Euc[d] → ℝ) z‖)]
    simp only [Real.norm_eq_abs]
    have hUV := mul_le_mul (integral_abs_le_truncVol_rpow_mul_norm hx u)
      (integral_abs_le_truncVol_rpow_mul_norm hx v) (integral_nonneg fun _ ↦ abs_nonneg _)
      (mul_nonneg hV12 (norm_nonneg u))
    have hPUV := mul_le_mul (integral_abs_le_truncVol_rpow_mul_norm hx φ) hUV
      (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _))
      (mul_nonneg hV12 (norm_nonneg φ))
    refine (mul_le_mul_of_nonneg_left hPUV (mul_nonneg hΓ.1 hβ.1)).trans_eq ?_
    rw [← hRpow]; ring

end BoundedMultilinearAndEstimates
end TruncatedAlgebraAndBounds

section WeakAndSemidiscrete
variable {d : ℕ}

/-- Nonlinear $L^2(\mathcal{D})$ stability constant $K$. -/
def stabilityConst (xMax : Fin d → ℝ) (C₀ b₀ : ℝ) : ℝ :=
  C₀ * b₀ * (truncVol xMax) ^ ((3 : ℝ) / 2) + C₀ * (truncVol xMax) ^ ((1 : ℝ) / 2)
theorem stabilityConst_def (xMax : Fin d → ℝ) : stabilityConst xMax = fun C₀ b₀ : ℝ ↦
    C₀ * b₀ * (truncVol xMax) ^ ((3 : ℝ) / 2) + C₀ * (truncVol xMax) ^ ((1 : ℝ) / 2) := by rfl
@[simp, grind =] theorem stabilityConst_apply (xMax : Fin d → ℝ) (C₀ b₀ : ℝ) :
    stabilityConst xMax C₀ b₀ =
      C₀ * b₀ * (truncVol xMax) ^ ((3 : ℝ) / 2) + C₀ * (truncVol xMax) ^ ((1 : ℝ) / 2) := by rfl

/-- Nonnegativity of `stabilityConst xMax C₀ b₀`. -/
theorem stabilityConst_nonneg {xMax : Fin d → ℝ} {C₀ b₀ : ℝ}
    (hx : ∀ i, 0 ≤ xMax i) (hC₀ : 0 ≤ C₀) (hb₀ : 0 ≤ b₀) : 0 ≤ stabilityConst xMax C₀ b₀ := by
  have := truncVol_nonneg hx; rw [stabilityConst_apply]; positivity

/-- Combined diagonal cubic bound on $\mathcal{B}(u, u; u) - \mathcal{A}(u, u; u)$. -/
theorem abs_breakForm_sub_aggForm_diag_le {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ} (hx : ∀ i, 0 ≤ xMax i)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (u : TruncL2 xMax) :
    |breakForm xMax β Γ u u u - aggForm xMax Γ u u u| ≤ stabilityConst xMax C₀ b₀ * ‖u‖ ^ 3 :=
  (abs_sub _ _).trans <| (add_le_add (abs_breakForm_le hx hβ hΓ u u u)
    (abs_aggForm_le hx hΓ u u u)).trans_eq (by rw [stabilityConst_apply]; ring)

/-- Continuous variational weak solution on $[0, T]$ tested on $W \subseteq L^2(\mathcal{D})$. -/
def IsWeakSolutionOn (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (W : Submodule ℝ (TruncL2 xMax)) (u u_t : ℝ → TruncL2 xMax)
    (u₀ : TruncL2 xMax) (T : ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ t ∈ Icc 0 T, ∀ φ ∈ W,
    inner ℝ (u_t t) φ + aggForm xMax Γ (u t) (u t) φ = breakForm xMax β Γ (u t) (u t) φ

/-- Semidiscrete conforming Galerkin solution on $V_h \subseteq L^2(\mathcal{D})$. -/
def IsSemidiscreteSolution (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax)) [CompleteSpace V_h]
    (u_h u_h_deriv : ℝ → TruncL2 xMax) (u₀ : TruncL2 xMax) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, u_h t ∈ V_h) ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt u_h (u_h_deriv t) (Icc 0 T) t) ∧
    u_h 0 = V_h.starProjection u₀ ∧ ∀ t ∈ Icc 0 T, ∀ φ_h ∈ V_h,
      inner ℝ (u_h_deriv t) φ_h + aggForm xMax Γ (u_h t) (u_h t) φ_h =
        breakForm xMax β Γ (u_h t) (u_h t) φ_h

section WeakPredAPI
variable {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}

@[grind =] theorem isWeakSolutionOn_iff {W : Submodule ℝ (TruncL2 xMax)}
    {u u_t : ℝ → TruncL2 xMax} {u₀ : TruncL2 xMax} {T : ℝ} :
    IsWeakSolutionOn xMax β Γ W u u_t u₀ T ↔ u 0 = u₀ ∧ ∀ t ∈ Icc 0 T, ∀ φ ∈ W,
      inner ℝ (u_t t) φ + aggForm xMax Γ (u t) (u t) φ =
        breakForm xMax β Γ (u t) (u t) φ := by rfl

/-- Restriction of `IsWeakSolutionOn` to a smaller test subspace $W_1 \le W_2$. -/
theorem IsWeakSolutionOn.mono_submodule {W₁ W₂ : Submodule ℝ (TruncL2 xMax)}
    {u u_t : ℝ → TruncL2 xMax} {u₀ : TruncL2 xMax} {T : ℝ}
    (hW : W₁ ≤ W₂) (hSol : IsWeakSolutionOn xMax β Γ W₂ u u_t u₀ T) :
    IsWeakSolutionOn xMax β Γ W₁ u u_t u₀ T :=
  ⟨hSol.1, fun t ht φ hφ ↦ hSol.2 t ht φ (hW hφ)⟩

@[grind =] theorem isSemidiscreteSolution_iff {V_h : Submodule ℝ (TruncL2 xMax)}
    [CompleteSpace V_h] {u_h u_h_deriv : ℝ → TruncL2 xMax} {u₀ : TruncL2 xMax} {T : ℝ} :
    IsSemidiscreteSolution xMax β Γ V_h u_h u_h_deriv u₀ T ↔
      (∀ t ∈ Icc 0 T, u_h t ∈ V_h) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt u_h (u_h_deriv t) (Icc 0 T) t) ∧
        u_h 0 = V_h.starProjection u₀ ∧ ∀ t ∈ Icc 0 T, ∀ φ_h ∈ V_h,
          inner ℝ (u_h_deriv t) φ_h + aggForm xMax Γ (u_h t) (u_h t) φ_h =
            breakForm xMax β Γ (u_h t) (u_h t) φ_h := by rfl

/-- Every semidiscrete Galerkin solution satisfies `IsWeakSolutionOn` on $V_h$. -/
theorem IsSemidiscreteSolution.isWeakSolutionOn {V_h : Submodule ℝ (TruncL2 xMax)}
    [CompleteSpace V_h] {u_h u_h_deriv : ℝ → TruncL2 xMax} {u₀ : TruncL2 xMax} {T : ℝ}
    (hSol : IsSemidiscreteSolution xMax β Γ V_h u_h u_h_deriv u₀ T) :
    IsWeakSolutionOn xMax β Γ V_h u_h u_h_deriv (V_h.starProjection u₀) T :=
  ⟨hSol.2.2.1, hSol.2.2.2⟩
end WeakPredAPI
end WeakAndSemidiscrete

/-! ### 4. Uniform Time Grid, $\mathrm{BDF}2$ Operators, Triple Norm, and Fully Discrete Scheme -/

section BDF2Discretization

/-- Uniform time step $\tau = T / N$. -/
def timeStep (T : ℝ) (N : ℕ) : ℝ := T / (N : ℝ)
theorem timeStep_def : timeStep = fun (T : ℝ) (N : ℕ) ↦ T / (N : ℝ) := by rfl
@[simp, grind =] theorem timeStep_apply (T : ℝ) (N : ℕ) : timeStep T N = T / (N : ℝ) := by rfl

/-- Nonnegativity of `timeStep T N` for $T \ge 0$. -/
theorem timeStep_nonneg {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : 0 ≤ timeStep T N :=
  div_nonneg hT (Nat.cast_nonneg N)

/-- Strict positivity of `timeStep T N` for $T > 0$ and $N > 0$. -/
theorem timeStep_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) : 0 < timeStep T N :=
  div_pos hT (Nat.cast_pos.mpr hN)

/-- Uniform discrete time node $t^n = n \tau$. -/
def timeNode (T : ℝ) (N n : ℕ) : ℝ := (n : ℝ) * timeStep T N
theorem timeNode_def : timeNode = fun (T : ℝ) (N n : ℕ) ↦ (n : ℝ) * timeStep T N := by rfl
@[simp, grind =] theorem timeNode_apply (T : ℝ) (N n : ℕ) :
    timeNode T N n = (n : ℝ) * timeStep T N := by rfl
/-- Initial discrete time node $t^0 = 0$. -/
theorem timeNode_zero (T : ℝ) (N : ℕ) : timeNode T N 0 = 0 := by simp

/-- Terminal time node $t^N = T$ when $N \ne 0$. -/
theorem timeNode_self {T : ℝ} {N : ℕ} (hN : N ≠ 0) : timeNode T N N = T := by
  rw [timeNode_apply, timeStep_apply, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN)]

/-- Uniform increment $t^{n+1} - t^n = \tau$. -/
theorem timeNode_succ_sub (T : ℝ) (N n : ℕ) :
    timeNode T N (n + 1) - timeNode T N n = timeStep T N := by
  simp only [timeNode_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Grid nodes $t^n$ for $n \le N$ lie in $[0, T]$ when $T \ge 0$ and $N > 0$. -/
theorem timeNode_mem_Icc {T : ℝ} {N n : ℕ} (hT : 0 ≤ T) (hN : 0 < N) (hn : n ≤ N) :
    timeNode T N n ∈ Icc 0 T :=
  ⟨mul_nonneg (Nat.cast_nonneg n) (timeStep_nonneg hT N),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (timeStep_nonneg hT N)).trans_eq
      (timeNode_self hN.ne')⟩

section TimeDiffAlgebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Backward Euler difference quotient $\delta_t w^n = \tau^{-1} (w^n - w^{n-1})$. -/
def backwardEulerDiff (τ : ℝ) (w : ℕ → E) (n : ℕ) : E := τ⁻¹ • (w n - w (n - 1))
theorem backwardEulerDiff_def (τ : ℝ) :
    (backwardEulerDiff τ : (ℕ → E) → ℕ → E) = fun w n ↦ τ⁻¹ • (w n - w (n - 1)) := by rfl
@[simp, grind =] theorem backwardEulerDiff_apply (τ : ℝ) (w : ℕ → E) (n : ℕ) :
    backwardEulerDiff τ w n = τ⁻¹ • (w n - w (n - 1)) := by rfl

/-- Additivity of `backwardEulerDiff`. -/
theorem backwardEulerDiff_add (τ : ℝ) (u v : ℕ → E) (n : ℕ) :
    backwardEulerDiff τ (u + v) n = backwardEulerDiff τ u n + backwardEulerDiff τ v n := by
  simp only [backwardEulerDiff_apply, Pi.add_apply, ← smul_add]; congr 1; abel

/-- Scalar homogeneity of `backwardEulerDiff`. -/
theorem backwardEulerDiff_smul (τ c : ℝ) (w : ℕ → E) (n : ℕ) :
    backwardEulerDiff τ (c • w) n = c • backwardEulerDiff τ w n := by
  simp only [backwardEulerDiff_apply, Pi.smul_apply, ← smul_sub, smul_comm τ⁻¹ c]

/-- Subtraction linearity of `backwardEulerDiff`. -/
theorem backwardEulerDiff_sub (τ : ℝ) (u v : ℕ → E) (n : ℕ) :
    backwardEulerDiff τ (u - v) n = backwardEulerDiff τ u n - backwardEulerDiff τ v n := by
  rw [sub_eq_add_neg, backwardEulerDiff_add, ← neg_one_smul ℝ v, backwardEulerDiff_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Second-order $\mathrm{BDF}2$ difference quotient $D_t^{(2)} w^n$. -/
def bdf2Diff (τ : ℝ) (w : ℕ → E) (n : ℕ) : E :=
  (2 * τ)⁻¹ • ((3 : ℝ) • w n - (4 : ℝ) • w (n - 1) + w (n - 2))
theorem bdf2Diff_def (τ : ℝ) : (bdf2Diff τ : (ℕ → E) → ℕ → E) =
    fun w n ↦ (2 * τ)⁻¹ • ((3 : ℝ) • w n - (4 : ℝ) • w (n - 1) + w (n - 2)) := by rfl
@[simp, grind =] theorem bdf2Diff_apply (τ : ℝ) (w : ℕ → E) (n : ℕ) :
    bdf2Diff τ w n = (2 * τ)⁻¹ • ((3 : ℝ) • w n - (4 : ℝ) • w (n - 1) + w (n - 2)) := by rfl

/-- Additivity of `bdf2Diff`. -/
theorem bdf2Diff_add (τ : ℝ) (u v : ℕ → E) (n : ℕ) :
    bdf2Diff τ (u + v) n = bdf2Diff τ u n + bdf2Diff τ v n := by
  simp only [bdf2Diff_apply, Pi.add_apply]; rw [← smul_add]; congr 1
  simp only [smul_add, sub_eq_add_neg, neg_add]; abel

/-- Scalar homogeneity of `bdf2Diff`. -/
theorem bdf2Diff_smul (τ c : ℝ) (w : ℕ → E) (n : ℕ) :
    bdf2Diff τ (c • w) n = c • bdf2Diff τ w n := by
  simp only [bdf2Diff_apply, Pi.smul_apply, smul_comm _ c, ← smul_sub, ← smul_add]

/-- Subtraction linearity of `bdf2Diff`. -/
theorem bdf2Diff_sub (τ : ℝ) (u v : ℕ → E) (n : ℕ) :
    bdf2Diff τ (u - v) n = bdf2Diff τ u n - bdf2Diff τ v n := by
  rw [sub_eq_add_neg, bdf2Diff_add, ← neg_one_smul ℝ v, bdf2Diff_smul, neg_one_smul,
    ← sub_eq_add_neg]
end TimeDiffAlgebra

/-- Squared $\mathrm{BDF}2$ discrete triple norm $|||u|||^2 := \|u\|^2 + \|2 u - v\|^2$. -/
def bdf2TripleNormSq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) : ℝ :=
  ‖u‖ ^ 2 + ‖(2 : ℝ) • u - v‖ ^ 2
theorem bdf2TripleNormSq_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (bdf2TripleNormSq : E → E → ℝ) = fun u v ↦ ‖u‖ ^ 2 + ‖(2 : ℝ) • u - v‖ ^ 2 := by rfl
@[simp, grind =] theorem bdf2TripleNormSq_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (u v : E) : bdf2TripleNormSq u v = ‖u‖ ^ 2 + ‖(2 : ℝ) • u - v‖ ^ 2 := by rfl

/-- Nonnegativity of `bdf2TripleNormSq u v`. -/
theorem bdf2TripleNormSq_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : 0 ≤ bdf2TripleNormSq u v := by rw [bdf2TripleNormSq_apply]; positivity

/-- Lower bound $\|u\|^2 \le |||u|||^2$. -/
theorem norm_sq_le_bdf2TripleNormSq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : ‖u‖ ^ 2 ≤ bdf2TripleNormSq u v := by
  rw [bdf2TripleNormSq_apply]; linarith [sq_nonneg ‖(2 : ℝ) • u - v‖]

/-- Scaling relation `bdf2TripleNormSq u v = 4 * LinearMultistep.bdf2GNorm u v`. -/
theorem bdf2TripleNormSq_eq_four_mul_bdf2GNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u v : E) : bdf2TripleNormSq u v = 4 * LinearMultistep.bdf2GNorm u v := by
  rw [bdf2TripleNormSq_apply, LinearMultistep.bdf2GNorm_def]; ring

/-- Backward Euler Hilbert-space telescoping identity. -/
theorem inner_backwardEulerDiff_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : ℝ) (w : ℕ → E) (n : ℕ) : inner ℝ (backwardEulerDiff τ w n) (w n) =
      (2 * τ)⁻¹ * (‖w n‖ ^ 2 - ‖w (n - 1)‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) := by
  rw [backwardEulerDiff_apply, inner_smul_left, RCLike.conj_to_real, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm (w (n - 1)) (w n), mul_inv]
  ring

/-- Exact Hilbert-space $\mathrm{BDF}2$ telescoping identity. -/
theorem inner_bdf2Diff_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : ℝ) (w : ℕ → E) (n : ℕ) : inner ℝ (bdf2Diff τ w n) (w n) =
      (4 * τ)⁻¹ * (bdf2TripleNormSq (w n) (w (n - 1)) -
        bdf2TripleNormSq (w (n - 1)) (w (n - 2)) +
        ‖w n - (2 : ℝ) • w (n - 1) + w (n - 2)‖ ^ 2) := by
  have hVec : (3 : ℝ) • w n - (4 : ℝ) • w (n - 1) + w (n - 2) =
      (2 : ℝ) • ((3 / 2 : ℝ) • w n - (2 : ℝ) • w (n - 1) + (1 / 2 : ℝ) • w (n - 2)) := by
    simp only [smul_add, smul_sub, smul_smul]; norm_num
  rw [bdf2Diff_apply, hVec, smul_smul, inner_smul_left, RCLike.conj_to_real,
    LinearMultistep.bdf2_g_identity (w n) (w (n - 1)) (w (n - 2)),
    bdf2TripleNormSq_eq_four_mul_bdf2GNorm, bdf2TripleNormSq_eq_four_mul_bdf2GNorm,
    mul_inv, mul_inv]
  ring

/-- Fully discrete $\mathrm{BDF}2$ Galerkin scheme on $V_h \subseteq L^2(\mathcal{D})$. -/
def IsBDF2Solution {d : ℕ} (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax)) [CompleteSpace V_h]
    (τ : ℝ) (N : ℕ) (u_in : TruncL2 xMax) (U_h : ℕ → TruncL2 xMax) : Prop :=
  (∀ n ≤ N, U_h n ∈ V_h) ∧ U_h 0 = V_h.starProjection u_in ∧
    (1 ≤ N → ∀ φ_h ∈ V_h,
      inner ℝ (backwardEulerDiff τ U_h 1) φ_h + aggForm xMax Γ (U_h 1) (U_h 1) φ_h =
        breakForm xMax β Γ (U_h 1) (U_h 1) φ_h) ∧
    ∀ n, 2 ≤ n → n ≤ N → ∀ φ_h ∈ V_h,
      inner ℝ (bdf2Diff τ U_h n) φ_h + aggForm xMax Γ (U_h n) (U_h n) φ_h =
        breakForm xMax β Γ (U_h n) (U_h n) φ_h

@[grind =] theorem isBDF2Solution_iff {d : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h]
    {τ : ℝ} {N : ℕ} {u_in : TruncL2 xMax} {U_h : ℕ → TruncL2 xMax} :
    IsBDF2Solution xMax β Γ V_h τ N u_in U_h ↔
      (∀ n ≤ N, U_h n ∈ V_h) ∧ U_h 0 = V_h.starProjection u_in ∧
        (1 ≤ N → ∀ φ_h ∈ V_h,
          inner ℝ (backwardEulerDiff τ U_h 1) φ_h + aggForm xMax Γ (U_h 1) (U_h 1) φ_h =
            breakForm xMax β Γ (U_h 1) (U_h 1) φ_h) ∧
        ∀ n, 2 ≤ n → n ≤ N → ∀ φ_h ∈ V_h,
          inner ℝ (bdf2Diff τ U_h n) φ_h + aggForm xMax Γ (U_h n) (U_h n) φ_h =
            breakForm xMax β Γ (U_h n) (U_h n) φ_h := by rfl

end BDF2Discretization

end

end Papers.arxiv_2604_10613
