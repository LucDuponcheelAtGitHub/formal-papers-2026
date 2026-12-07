module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rubén Aylwin and José Pinto,
"A Multilevel Interacting Particle System Method for the estimation of Failure Probabilities",
arXiv:2608.27275 (v1), https://arxiv.org/abs/2608.27275.
Original paper copyright (c) 2026 Rubén Aylwin and José Pinto, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_27275.MonteCarlo
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Parametric Elliptic Boundary Value Problem on the L-Shaped Domain

Applied parametric elliptic BVP from Rubén Aylwin and José Pinto, *A Multilevel Interacting
Particle System Method for the estimation of Failure Probabilities* (`arXiv:2608.27275v1`,
Section 5.2, lines 1065--1089, Eq. (27)), instantiating Section 2.1 (`ParametricQoI`) on
canonical Sobolev spaces (`TauCeti.W1p`, `TauCeti.W1p0`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- **Parameter cube & L-shaped domain**: `HypercubeParam`, `hypercubeMeasure`, `lShapedSet`,
  `mem_lShapedSet_iff`, `isOpen_lShapedSet`, `lShapedDomain`, `lShapedDomain_subset_ball`,
  `measure_lShapedDomain_lt_top`, `measure_lShapedDomain_pos`.
- **Diffusion, $m = 8$ negativity counterexample, and sharp ellipticity**: `scaledDiffusionCoeff`,
  `appliedDiffusionCoeff`, `appliedDiffusionCoeff_eight_neg_at_witness`,
  `exists_appliedDiffusionCoeff_eight_neg`, `exists_isOpen_appliedDiffusionCoeff_eight_neg`,
  `harmonicSum`, `two_mul_quarter_mul_harmonicSum_lt_one`, `scaledDiffusionCoeff_lower_bound`,
  `scaledDiffusionCoeff_upper_bound`, `appliedDiffusionCoeff_three_ge`.
- **Weak Dirichlet BVP & domain-integral QoI**: `appliedForcingFn`, `appliedForcingLp`,
  `scaledDiffusionMatrix`, `uniformlyEllipticOn_scaledDiffusionMatrix`,
  `appliedEllipticOperatorEq`, `isUniquelySolvable_appliedEllipticOperatorEq`,
  `norm_operatorSolutionMap_appliedElliptic_le`, `norm_operatorSolutionMap_appliedElliptic_sub_le`,
  `continuous_operatorSolutionMap_appliedElliptic`, `lShapedIntegralQoI`,
  `memLp_appliedElliptic_solution_and_qoI`, `memLp_appliedElliptic_three_quarter`.
- **Diffusion positivity discrepancy (lines 1075--1088)**: at $m = 8, \kappa = 1/4$,
  $y = (-1, \dots, -1)$ and $x_0 = (1/2, 1/6) \in \Omega$ give $d(y; x_0) < 0$; $0 \le \kappa$ and
  $2\kappa H_m < 1$ ($m \le 3$ at $\kappa = 1/4$) restores uniform ellipticity.
-/

public section
open Finset MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2608_27275
open ProbabilityTheory TauCeti TauCeti.PDE

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

/-! ### $m$-dimensional hypercube parameter space -/

/-- The $m$-dimensional compact hypercube parameter space $[-1, 1]^m$. -/
abbrev HypercubeParam (m : ℕ) : Type := Fin m → Set.Icc (-1 : ℝ) 1
/-- Normalized uniform product probability measure on `HypercubeParam m`. -/
noncomputable def hypercubeMeasure (m : ℕ) : Measure (HypercubeParam m) :=
  Measure.pi fun _ : Fin m ↦ symmetricUnitIntervalMeasure
/-- Unfolding formula for `hypercubeMeasure`. -/
lemma hypercubeMeasure_def (m : ℕ) :
    hypercubeMeasure m = Measure.pi fun _ : Fin m ↦ symmetricUnitIntervalMeasure := by rfl
/-- `hypercubeMeasure m` is a probability measure on `HypercubeParam m`. -/
instance instIsProbabilityMeasureHypercubeMeasure (m : ℕ) :
    IsProbabilityMeasure (hypercubeMeasure m) := by rw [hypercubeMeasure_def]; infer_instance
private lemma abs_hypercubeParam_le_one {m : ℕ} (y : HypercubeParam m) (i : Fin m) :
    |(y i : ℝ)| ≤ 1 := abs_le.mpr (y i).2
private lemma abs_hypercubeParam_sub_le_dist {m : ℕ} (y y' : HypercubeParam m) (i : Fin m) :
    |(y i : ℝ) - (y' i : ℝ)| ≤ dist y y' := by
  simpa [Subtype.dist_eq, Real.dist_eq] using dist_le_pi_dist y y' i

/-! ### L-shaped planar domain $\Omega = (0, 2)^2 \setminus [1, 2)^2$ -/

/-- Underlying planar set of the L-shaped domain $\Omega = (0, 2)^2 \setminus [1, 2)^2$. -/
def lShapedSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo 0 2 ∧ x 1 ∈ Set.Ioo 0 2 ∧ ¬ (1 ≤ x 0 ∧ 1 ≤ x 1)}
/-- Set-builder unfolding formula for `lShapedSet`. -/
lemma lShapedSet_def :
    lShapedSet = {x | x 0 ∈ Set.Ioo 0 2 ∧ x 1 ∈ Set.Ioo 0 2 ∧ ¬ (1 ≤ x 0 ∧ 1 ≤ x 1)} := by rfl
/-- Membership characterization for `lShapedSet`. -/
@[simp, grind =] lemma mem_lShapedSet {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lShapedSet ↔ x 0 ∈ Set.Ioo 0 2 ∧ x 1 ∈ Set.Ioo 0 2 ∧ ¬ (1 ≤ x 0 ∧ 1 ≤ x 1) := by rfl
/-- Equivalence between `lShapedSet` and the set difference $(0, 2)^2 \setminus [1, 2)^2$. -/
theorem mem_lShapedSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ lShapedSet ↔
      x 0 ∈ Set.Ioo 0 2 ∧ x 1 ∈ Set.Ioo 0 2 ∧ ¬ (x 0 ∈ Set.Ico 1 2 ∧ x 1 ∈ Set.Ico 1 2) := by
  rw [mem_lShapedSet]
  exact and_congr_right fun hx0 ↦ and_congr_right fun hx1 ↦
    not_congr (by simp [Set.mem_Ico, hx0.2, hx1.2])
/-- Openness of the L-shaped set $\Omega = (0, 2)^2 \setminus [1, 2)^2$ in $\mathbb{R}^2$. -/
theorem isOpen_lShapedSet : IsOpen lShapedSet := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  have heq : lShapedSet = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} ∩ {x | x 0 < 2} ∩
      {x | 0 < x 1} ∩ {x | x 1 < 2} ∩ ({x | x 0 < 1} ∪ {x | x 1 < 1}) := by
    ext x; simp only [mem_lShapedSet, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_union,
      Set.mem_ofPred_eq, not_and_or, not_le]; tauto
  exact heq ▸ ((((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)).inter
    (isOpen_lt continuous_const h1)).inter (isOpen_lt h1 continuous_const)).inter
    ((isOpen_lt h0 continuous_const).union (isOpen_lt h1 continuous_const))

/-- The L-shaped planar domain $\Omega = (0, 2)^2 \setminus [1, 2)^2$ as an open set. -/
def lShapedDomain : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨lShapedSet, isOpen_lShapedSet⟩
/-- Unfolding formula for `lShapedDomain`. -/
lemma lShapedDomain_def : lShapedDomain = ⟨lShapedSet, isOpen_lShapedSet⟩ := by rfl
/-- Underlying carrier set of `lShapedDomain`. -/
@[simp] lemma coe_lShapedDomain :
    (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) = lShapedSet := by rfl
/-- Membership characterization for `lShapedDomain`. -/
@[simp, grind =] lemma mem_lShapedDomain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lShapedDomain ↔ x 0 ∈ Set.Ioo 0 2 ∧ x 1 ∈ Set.Ioo 0 2 ∧ ¬ (1 ≤ x 0 ∧ 1 ≤ x 1) := by rfl
private lemma half_half_mem_lShapedDomain :
    WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] ∈ lShapedDomain := by rw [mem_lShapedDomain]; norm_num
/-- Nonemptiness of the L-shaped domain $\Omega$. -/
theorem nonempty_lShapedDomain : (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2], half_half_mem_lShapedDomain⟩
/-- Inclusion of $\Omega$ in the Euclidean ball $B(0, 3) \subset \mathbb{R}^2$. -/
theorem lShapedDomain_subset_ball :
    (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 3 := by
  intro x hx; rw [SetLike.mem_coe, mem_lShapedDomain] at hx
  rcases hx with ⟨⟨hx0_pos, hx0_lt⟩, ⟨hx1_pos, hx1_lt⟩, _⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  nlinarith [norm_nonneg x]
/-- Metric boundedness of `lShapedDomain`. -/
theorem isBounded_lShapedDomain :
    Bornology.IsBounded (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball.subset lShapedDomain_subset_ball
/-- The L-shaped domain $\Omega$ has finite two-dimensional Lebesgue measure. -/
theorem measure_lShapedDomain_lt_top :
    volume (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  (measure_mono lShapedDomain_subset_ball).trans_lt measure_ball_lt_top
/-- The L-shaped domain $\Omega$ has strictly positive two-dimensional Lebesgue measure. -/
theorem measure_lShapedDomain_pos :
    0 < volume (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  lShapedDomain.isOpen.measure_pos volume nonempty_lShapedDomain
local instance instIsFiniteMeasureRestrictLShapedDomain :
    IsFiniteMeasure (volume.restrict (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  isFiniteMeasure_restrict.mpr measure_lShapedDomain_lt_top.ne

/-! ### Parametric diffusion coefficient, $m = 8$ counterexample, and sharp ellipticity regime -/

/-- The $m$-th harmonic number $H_m = \sum_{i=1}^m \frac{1}{i}$. -/
noncomputable def harmonicSum (m : ℕ) : ℝ := ∑ i : Fin m, (1 / ((i : ℕ) + 1 : ℝ))
/-- Unfolding formula for `harmonicSum`. -/
lemma harmonicSum_def (m : ℕ) : harmonicSum m = ∑ i : Fin m, (1 / ((i : ℕ) + 1 : ℝ)) := by rfl
/-- Nonnegativity $0 \le H_m$ of `harmonicSum`. -/
lemma harmonicSum_nonneg (m : ℕ) : 0 ≤ harmonicSum m := by
  rw [harmonicSum_def]; exact sum_nonneg fun _ _ ↦ by positivity
/-- Monotonicity of `harmonicSum` with respect to parameter dimension $m$. -/
lemma harmonicSum_mono {m n : ℕ} (hmn : m ≤ n) : harmonicSum m ≤ harmonicSum n := by
  have hr (k : ℕ) : harmonicSum k = ∑ j ∈ range k, (1 / ((j : ℝ) + 1)) := by
    rw [harmonicSum_def]; exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) k
  rw [hr m, hr n]; exact sum_le_sum_of_subset_of_nonneg (range_mono hmn) fun _ _ _ ↦ by positivity
/-- Exact value $H_3 = 11 / 6$ of the third harmonic number. -/
lemma harmonicSum_three : harmonicSum 3 = 11 / 6 := by
  rw [harmonicSum_def, Fin.sum_univ_three]; norm_num
/-- At coupling $\kappa = 1/4$, the perturbation bound $2 \kappa H_m < 1$ holds for $m \le 3$. -/
lemma two_mul_quarter_mul_harmonicSum_lt_one {m : ℕ} (hm : m ≤ 3) :
    2 * (1 / 4 : ℝ) * harmonicSum m < 1 := by
  linarith [(harmonicSum_mono hm).trans_eq harmonicSum_three]

/-- Coupling-scaled parametric diffusion coefficient
$d_\kappa(y; x) = 1 + \kappa \sum_{i=1}^m \frac{y_i}{i}(1 + \sin(\pi i x_1))$. -/
noncomputable def scaledDiffusionCoeff (m : ℕ) (κ : ℝ) (y : HypercubeParam m)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + κ * ∑ i : Fin m, ((y i : ℝ) / ((i : ℕ) + 1 : ℝ)) *
    (1 + Real.sin (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1))
/-- Unapplied unfolding formula for `scaledDiffusionCoeff`. -/
lemma scaledDiffusionCoeff_def (m : ℕ) (κ : ℝ) :
    scaledDiffusionCoeff m κ = fun (y : HypercubeParam m) (x : EuclideanSpace ℝ (Fin 2)) ↦
      1 + κ * ∑ i : Fin m, ((y i : ℝ) / ((i : ℕ) + 1 : ℝ)) *
        (1 + Real.sin (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1)) := by rfl
/-- Pointwise evaluation formula for `scaledDiffusionCoeff`. -/
@[simp, grind =] lemma scaledDiffusionCoeff_apply (m : ℕ) (κ : ℝ) (y : HypercubeParam m)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scaledDiffusionCoeff m κ y x = 1 + κ * ∑ i : Fin m, ((y i : ℝ) / ((i : ℕ) + 1 : ℝ)) *
      (1 + Real.sin (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1)) := by rfl
/-- Applied parametric diffusion coefficient $d(y; x)$ with fixed coupling $\kappa = 1/4$. -/
noncomputable def appliedDiffusionCoeff (m : ℕ) : HypercubeParam m → EuclideanSpace ℝ (Fin 2) → ℝ :=
  scaledDiffusionCoeff m (1 / 4)
/-- Unapplied unfolding formula for `appliedDiffusionCoeff`. -/
lemma appliedDiffusionCoeff_def (m : ℕ) :
    appliedDiffusionCoeff m = scaledDiffusionCoeff m (1 / 4) := by rfl
/-- Pointwise evaluation formula for `appliedDiffusionCoeff`. -/
@[simp, grind =] lemma appliedDiffusionCoeff_apply (m : ℕ) (y : HypercubeParam m)
    (x : EuclideanSpace ℝ (Fin 2)) :
    appliedDiffusionCoeff m y x = scaledDiffusionCoeff m (1 / 4) y x := by rfl

private lemma continuous_sum_fin {m : ℕ} {α : Type} [TopologicalSpace α] {f : Fin m → α → ℝ}
    (hf : ∀ i : Fin m, Continuous (f i)) : Continuous (fun a ↦ ∑ i : Fin m, f i a) := by
  have h (s : Finset (Fin m)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j t hjt ih => simp_rw [Finset.sum_insert hjt]; exact (hf j).add ih
  exact h univ
/-- Joint continuity of `(y, x) ↦ scaledDiffusionCoeff m κ y x`. -/
theorem continuous_uncurry_scaledDiffusionCoeff (m : ℕ) (κ : ℝ) :
    Continuous (Function.uncurry (scaledDiffusionCoeff m κ)) := by
  have h1 : Continuous fun p : HypercubeParam m × EuclideanSpace ℝ (Fin 2) ↦ p.2 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_snd
  refine continuous_const.add (continuous_const.mul (continuous_sum_fin fun i ↦ ?_))
  exact ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).div_const _).mul
    (continuous_const.add (Real.continuous_sin.comp (continuous_const.mul h1)))
/-- Spatial continuity of `x ↦ scaledDiffusionCoeff m κ y x` for each parameter $y$. -/
theorem continuous_scaledDiffusionCoeff (m : ℕ) (κ : ℝ) (y : HypercubeParam m) :
    Continuous (scaledDiffusionCoeff m κ y) :=
  (continuous_uncurry_scaledDiffusionCoeff m κ).comp (continuous_const.prodMk continuous_id)

/-- Explicit witness refuting positivity of `appliedDiffusionCoeff 8` on $[-1, 1]^8 \times \Omega$:
at $y = (-1, \dots, -1)$ and $x_0 = (1/2, 1/6) \in \Omega$, $d(y; x_0) < 0$. -/
theorem appliedDiffusionCoeff_eight_neg_at_witness :
    let yNeg : HypercubeParam 8 := fun _ ↦ ⟨-1, by norm_num⟩
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 6]
    x₀ ∈ lShapedDomain ∧ appliedDiffusionCoeff 8 yNeg x₀ < 0 := by
  intro yNeg x₀; refine ⟨by rw [mem_lShapedDomain]; norm_num [x₀], ?_⟩
  rw [appliedDiffusionCoeff_apply, scaledDiffusionCoeff_apply, show x₀ 1 = 1 / 6 from rfl,
    Fin.sum_univ_eight]
  simp only [yNeg, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show ((3 : Fin 8) : ℕ) = 3 from rfl, show ((4 : Fin 8) : ℕ) = 4 from rfl,
    show ((5 : Fin 8) : ℕ) = 5 from rfl, show ((6 : Fin 8) : ℕ) = 6 from rfl,
    show ((7 : Fin 8) : ℕ) = 7 from rfl,
    show Real.pi * ((0 : ℕ) + 1 : ℝ) * (1 / 6) = Real.pi / 6 by ring,
    show Real.pi * ((1 : ℕ) + 1 : ℝ) * (1 / 6) = Real.pi / 3 by ring,
    show Real.pi * ((2 : ℕ) + 1 : ℝ) * (1 / 6) = Real.pi / 2 by ring,
    show Real.pi * ((3 : ℕ) + 1 : ℝ) * (1 / 6) = Real.pi - Real.pi / 3 by ring,
    show Real.pi * ((4 : ℕ) + 1 : ℝ) * (1 / 6) = Real.pi - Real.pi / 6 by ring,
    show Real.pi * ((5 : ℕ) + 1 : ℝ) * (1 / 6) = Real.pi by ring,
    show Real.pi * ((6 : ℕ) + 1 : ℝ) * (1 / 6) = Real.pi / 6 + Real.pi by ring,
    show Real.pi * ((7 : ℕ) + 1 : ℝ) * (1 / 6) = Real.pi / 3 + Real.pi by ring,
    Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_add_pi, Real.sin_add_pi,
    Real.sin_pi_div_six, Real.sin_pi_div_three, Real.sin_pi_div_two, Real.sin_pi]
  have hsqrt3 : (8 / 5 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  norm_num at hsqrt3 ⊢; linarith
/-- Existence of $y \in [-1, 1]^8$ and $x \in \Omega$ with `appliedDiffusionCoeff 8 y x < 0`. -/
theorem exists_appliedDiffusionCoeff_eight_neg :
    ∃ (y : HypercubeParam 8) (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ lShapedDomain ∧ appliedDiffusionCoeff 8 y x < 0 :=
  ⟨fun _ ↦ ⟨-1, by norm_num⟩, WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 6],
    appliedDiffusionCoeff_eight_neg_at_witness⟩
/-- `appliedDiffusionCoeff 8` is strictly negative on a nonempty open subset of
`HypercubeParam 8 × EuclideanSpace ℝ (Fin 2)` contained in `Set.univ ×ˢ lShapedDomain`. -/
theorem exists_isOpen_appliedDiffusionCoeff_eight_neg :
    ∃ U : Set (HypercubeParam 8 × EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, p.2 ∈ lShapedDomain ∧ appliedDiffusionCoeff 8 p.1 p.2 < 0 := by
  let U : Set (HypercubeParam 8 × EuclideanSpace ℝ (Fin 2)) :=
    {p | p.2 ∈ lShapedSet} ∩ {p | Function.uncurry (appliedDiffusionCoeff 8) p < 0}
  have hU : IsOpen U := (isOpen_lShapedSet.preimage continuous_snd).inter
    (isOpen_lt (by rw [appliedDiffusionCoeff_def]; exact
      continuous_uncurry_scaledDiffusionCoeff 8 (1 / 4)) continuous_const)
  obtain ⟨y, x, hx, hneg⟩ := exists_appliedDiffusionCoeff_eight_neg
  refine ⟨U, hU, ⟨(y, x), by rwa [← coe_lShapedDomain], hneg⟩, fun p hp ↦ ⟨?_, hp.2⟩⟩
  change p.2 ∈ (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))
  rw [coe_lShapedDomain]; exact hp.1

private lemma abs_weighted_fourier_sum_le {m : ℕ} (c : Fin m → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hc : ∀ i : Fin m, |c i| ≤ B) (x : EuclideanSpace ℝ (Fin 2)) :
    |∑ i : Fin m, (c i / ((i : ℕ) + 1 : ℝ)) *
        (1 + Real.sin (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1))| ≤ (2 * harmonicSum m) * B := by
  calc
    |∑ i : Fin m, (c i / ((i : ℕ) + 1 : ℝ)) * (1 + Real.sin (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1))|
      ≤ ∑ i : Fin m, |(c i / ((i : ℕ) + 1 : ℝ)) *
          (1 + Real.sin (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, (2 * (1 / ((i : ℕ) + 1 : ℝ))) * B := sum_le_sum fun i _ ↦ by
        have hsin0 : 0 ≤ 1 + Real.sin (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1) := by
          linarith [Real.neg_one_le_sin (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1)]
        have hsin2 : 1 + Real.sin (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1) ≤ 2 := by
          linarith [Real.sin_le_one (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1)]
        rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i : ℕ) + 1),
          abs_of_nonneg hsin0, div_eq_mul_one_div]
        calc
          (|c i| * (1 / ((i : ℕ) + 1 : ℝ))) * (1 + Real.sin (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1))
            ≤ (B * (1 / ((i : ℕ) + 1 : ℝ))) * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hc i) (by positivity)) hsin2 hsin0
                (by positivity)
          _ = (2 * (1 / ((i : ℕ) + 1 : ℝ))) * B := by ring
    _ = (2 * harmonicSum m) * B := by rw [harmonicSum_def, ← sum_mul, mul_sum]
/-- Uniform lower bound $1 - 2 \kappa H_m \le d_\kappa(y; x)$ for $\kappa \ge 0$. -/
theorem scaledDiffusionCoeff_lower_bound {m : ℕ} {κ : ℝ} (hκ0 : 0 ≤ κ)
    (y : HypercubeParam m) (x : EuclideanSpace ℝ (Fin 2)) :
    1 - 2 * κ * harmonicSum m ≤ scaledDiffusionCoeff m κ y x := by
  rw [scaledDiffusionCoeff_apply]
  linarith [mul_le_mul_of_nonneg_left ((abs_le.mp (abs_weighted_fourier_sum_le (fun i ↦ (y i : ℝ))
    zero_le_one (abs_hypercubeParam_le_one y) x)).1) hκ0]
/-- Uniform upper bound $d_\kappa(y; x) \le 1 + 2 \kappa H_m$ for $\kappa \ge 0$. -/
theorem scaledDiffusionCoeff_upper_bound {m : ℕ} {κ : ℝ} (hκ0 : 0 ≤ κ)
    (y : HypercubeParam m) (x : EuclideanSpace ℝ (Fin 2)) :
    scaledDiffusionCoeff m κ y x ≤ 1 + 2 * κ * harmonicSum m := by
  rw [scaledDiffusionCoeff_apply]
  linarith [mul_le_mul_of_nonneg_left ((abs_le.mp (abs_weighted_fourier_sum_le (fun i ↦ (y i : ℝ))
    zero_le_one (abs_hypercubeParam_le_one y) x)).2) hκ0]
/-- Uniform-in-$x$ Lipschitz bound on `scaledDiffusionCoeff` with respect to $y$. -/
theorem abs_scaledDiffusionCoeff_sub_le_dist (m : ℕ) (κ : ℝ)
    (y y' : HypercubeParam m) (x : EuclideanSpace ℝ (Fin 2)) :
    |scaledDiffusionCoeff m κ y x - scaledDiffusionCoeff m κ y' x| ≤
      (2 * |κ| * harmonicSum m) * dist y y' := by
  have hdiff : scaledDiffusionCoeff m κ y x - scaledDiffusionCoeff m κ y' x =
      κ * ∑ i : Fin m, (((y i : ℝ) - (y' i : ℝ)) / ((i : ℕ) + 1 : ℝ)) *
        (1 + Real.sin (Real.pi * ((i : ℕ) + 1 : ℝ) * x 1)) := by
    simp only [scaledDiffusionCoeff_apply, sub_div, sub_mul, sum_sub_distrib]; ring
  rw [hdiff, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_weighted_fourier_sum_le (fun i ↦ (y i : ℝ) - (y' i : ℝ))
    dist_nonneg (abs_hypercubeParam_sub_le_dist y y') x) (abs_nonneg κ)).trans_eq (by ring)
/-- At $\kappa = 1/4$ and $m = 3$, `appliedDiffusionCoeff 3` lies in $[1/12, 23/12]$ everywhere. -/
theorem appliedDiffusionCoeff_three_ge (y : HypercubeParam 3) (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 12 : ℝ) ≤ appliedDiffusionCoeff 3 y x ∧ appliedDiffusionCoeff 3 y x ≤ 23 / 12 := by
  rw [appliedDiffusionCoeff_apply]
  have hlo := scaledDiffusionCoeff_lower_bound (by norm_num : (0 : ℝ) ≤ 1 / 4) y x
  have hhi := scaledDiffusionCoeff_upper_bound (by norm_num : (0 : ℝ) ≤ 1 / 4) y x
  rw [harmonicSum_three] at hlo hhi; exact ⟨by linarith, by linarith⟩

/-! ### Weak Dirichlet problem on $H_0^1(\Omega)$ and domain-integral QoI -/

/-- Spatial right-hand side forcing $f(x) = x_0 x_1$ on $\mathbb{R}^2$. -/
def appliedForcingFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 * x 1
/-- Unapplied unfolding formula for `appliedForcingFn`. -/
lemma appliedForcingFn_def :
    appliedForcingFn = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1 := by rfl
/-- Pointwise evaluation formula for `appliedForcingFn`. -/
@[simp, grind =] lemma appliedForcingFn_apply (x : EuclideanSpace ℝ (Fin 2)) :
    appliedForcingFn x = x 0 * x 1 := by rfl
private lemma continuous_appliedForcingFn : Continuous appliedForcingFn := by
  rw [appliedForcingFn_def]; exact (PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1)
/-- Square-integrability $f \in L^2(\Omega)$ of `appliedForcingFn` on `lShapedDomain`. -/
theorem memLp_appliedForcingFn :
    MemLp appliedForcingFn 2
      (volume.restrict (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine MemLp.of_bound continuous_appliedForcingFn.aestronglyMeasurable 4 ?_
  filter_upwards [ae_restrict_mem lShapedDomain.isOpen.measurableSet] with x hx
  rw [SetLike.mem_coe, mem_lShapedDomain] at hx
  rcases hx with ⟨⟨hx0_pos, hx0_lt⟩, ⟨hx1_pos, hx1_lt⟩, _⟩
  rw [Real.norm_eq_abs, appliedForcingFn_apply, abs_of_pos (mul_pos hx0_pos hx1_pos)]; nlinarith
/-- The forcing $f(x) = x_0 x_1$ bundled as an element of $L^2(\Omega)$. -/
noncomputable def appliedForcingLp :
    Lp ℝ 2 (volume.restrict (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  memLp_appliedForcingFn.toLp appliedForcingFn
/-- Unfolding formula for `appliedForcingLp`. -/
lemma appliedForcingLp_def :
    appliedForcingLp = memLp_appliedForcingFn.toLp appliedForcingFn := by rfl

private lemma toLp_ne_zero_of_continuous {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g)
    (hm : MemLp g 2 (volume.restrict (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))))
    (hne : g (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) ≠ 0) : hm.toLp g ≠ 0 := by
  intro hzero
  have hae : g =ᵐ[volume.restrict (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))]
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := hm.coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero ℝ 2 _)
  have hpos : 0 < volume {z : EuclideanSpace ℝ (Fin 2) | z ∈ lShapedSet ∧ g z ≠ 0} :=
    (isOpen_lShapedSet.inter (isOpen_ne_fun hg continuous_const)).measure_pos volume
      ⟨_, by rw [← coe_lShapedDomain]; exact half_half_mem_lShapedDomain, hne⟩
  rw [Filter.EventuallyEq, ae_iff,
    Measure.restrict_apply' lShapedDomain.isOpen.measurableSet] at hae
  refine hpos.ne' (Eq.trans ?_ hae); congr 1; ext z
  simp only [coe_lShapedDomain, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.zero_apply, and_comm]
/-- The $L^2(\Omega)$ forcing `appliedForcingLp` is strictly nonzero. -/
theorem appliedForcingLp_ne_zero : appliedForcingLp ≠ 0 := by
  rw [appliedForcingLp_def]
  exact toLp_ne_zero_of_continuous continuous_appliedForcingFn memLp_appliedForcingFn
    (by norm_num [appliedForcingFn_apply])
private lemma eq_zero_of_dirichletForcing_eq_zero
    {g : Lp ℝ 2 (volume.restrict (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))))}
    (hg : dirichletForcing g = 0) : g = 0 := by
  have hclosed : IsClosed {h : Lp ℝ 2 (volume.restrict
      (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))) | ⟪g, h⟫_ℝ = 0} :=
    isClosed_eq (innerSL ℝ g).continuous continuous_const
  have hrange : Set.range (W1p0.valueL (mu := volume) (Omega := lShapedDomain) (p := 2)) ⊆
      {h | ⟪g, h⟫_ℝ = 0} := by
    rintro _ ⟨v, rfl⟩; rw [Set.mem_ofPred_eq, W1p0.valueL_apply, ← dirichletForcing_apply]
    exact DFunLike.congr_fun hg v
  exact inner_self_eq_zero.mp
    (((W1p0.denseRange_valueL_two (mu := volume) (Omega := lShapedDomain)).closure_eq ▸
      closure_minimal hrange hclosed) (Set.mem_univ g))

/-- Isotropic matrix diffusion field $a_y(x) = d_\kappa(y; x) I_2$ on $\mathbb{R}^2$. -/
noncomputable def scaledDiffusionMatrix (m : ℕ) (κ : ℝ) (y : HypercubeParam m)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  scaledDiffusionCoeff m κ y x • (1 : Matrix (Fin 2) (Fin 2) ℝ)
/-- Unapplied unfolding formula for `scaledDiffusionMatrix`. -/
lemma scaledDiffusionMatrix_def (m : ℕ) (κ : ℝ) :
    scaledDiffusionMatrix m κ = fun (y : HypercubeParam m) (x : EuclideanSpace ℝ (Fin 2)) ↦
      scaledDiffusionCoeff m κ y x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
/-- Pointwise evaluation formula for `scaledDiffusionMatrix`. -/
@[simp, grind =] lemma scaledDiffusionMatrix_apply (m : ℕ) (κ : ℝ) (y : HypercubeParam m)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scaledDiffusionMatrix m κ y x =
      scaledDiffusionCoeff m κ y x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
private lemma aestronglyMeasurable_scaledDiffusionMatrix (m : ℕ) (κ : ℝ) (y : HypercubeParam m)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} :
    AEStronglyMeasurable (scaledDiffusionMatrix m κ y) μ :=
  Continuous.aestronglyMeasurable (β := Fin 2 → Fin 2 → ℝ)
    (by rw [funext (scaledDiffusionMatrix_apply m κ y)]; exact
      (continuous_scaledDiffusionCoeff m κ y).smul continuous_const)
/-- Uniform ellipticity of `scaledDiffusionMatrix m κ y` on `lShapedDomain` when $0 \le \kappa$
and $2 \kappa H_m < 1$. -/
theorem uniformlyEllipticOn_scaledDiffusionMatrix {m : ℕ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1) (y : HypercubeParam m) :
    UniformlyEllipticOn (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))
      (scaledDiffusionMatrix m κ y) (1 - 2 * κ * harmonicSum m) (1 + 2 * κ * harmonicSum m) := by
  have hnonneg : 0 ≤ 2 * κ * harmonicSum m :=
    mul_nonneg (mul_nonneg zero_le_two hκ0) (harmonicSum_nonneg m)
  rw [funext (scaledDiffusionMatrix_apply m κ y)]
  exact uniformlyEllipticOn_smul_one _ (scaledDiffusionCoeff m κ y) (by linarith) (by linarith)
    fun x _ ↦ ⟨scaledDiffusionCoeff_lower_bound hκ0 y x, scaledDiffusionCoeff_upper_bound hκ0 y x⟩
/-- Essential boundedness in $L^\infty(\Omega)$ of the energy integrand of
`scaledDiffusionMatrix m κ y`. -/
theorem memLp_energyIntegrand_scaledDiffusionMatrix {m : ℕ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1) (y : HypercubeParam m) :
    MemLp (fun x ↦ energyIntegrand (scaledDiffusionMatrix m κ y x)
      ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤
      (volume.restrict (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have h := uniformlyEllipticOn_scaledDiffusionMatrix hκ0 hκ1 y
  exact memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) h.upper_nonneg
    (aestronglyMeasurable_scaledDiffusionMatrix m κ y)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx η ξ ↦ h.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Parametric elliptic operator equation
$\mathcal{N}(y, v) = a_y(v, \cdot) - \langle f, \cdot \rangle \in H_0^1(\Omega)'$. -/
noncomputable def appliedEllipticOperatorEq (m : ℕ) (κ : ℝ)
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1)
    (y : HypercubeParam m) (v : W1p0 volume lShapedDomain 2) :
    StrongDual ℝ (W1p0 volume lShapedDomain 2) :=
  energyFormH1L0 (memLp_energyIntegrand_scaledDiffusionMatrix hκ0 hκ1 y) v -
    dirichletForcing appliedForcingLp
/-- Unapplied unfolding formula for `appliedEllipticOperatorEq`. -/
lemma appliedEllipticOperatorEq_def (m : ℕ) (κ : ℝ)
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1) :
    appliedEllipticOperatorEq m κ hκ0 hκ1 =
      fun (y : HypercubeParam m) (v : W1p0 volume lShapedDomain 2) ↦
        energyFormH1L0 (memLp_energyIntegrand_scaledDiffusionMatrix hκ0 hκ1 y) v -
          dirichletForcing appliedForcingLp := by rfl
/-- Dual-pairing evaluation formula for `appliedEllipticOperatorEq`. -/
@[simp, grind =] lemma appliedEllipticOperatorEq_apply (m : ℕ) (κ : ℝ)
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1)
    (y : HypercubeParam m) (v w : W1p0 volume lShapedDomain 2) :
    appliedEllipticOperatorEq m κ hκ0 hκ1 y v w =
      energyFormH1 (scaledDiffusionMatrix m κ y) 0 0
        (v : W1p volume lShapedDomain 2) (w : W1p volume lShapedDomain 2) -
      dirichletForcing appliedForcingLp w := by
  rw [appliedEllipticOperatorEq_def]; simp only [sub_apply, energyFormH1L0_apply]
/-- Solving `appliedEllipticOperatorEq m κ hκ0 hκ1 y v = 0` in $H_0^1(\Omega)'$ is equivalent to
solving the weak homogeneous Dirichlet problem $-\nabla \cdot (d_\kappa(y; x) \nabla v) = f$. -/
theorem appliedEllipticOperatorEq_eq_zero_iff (m : ℕ) (κ : ℝ)
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1)
    (y : HypercubeParam m) (v : W1p0 volume lShapedDomain 2) :
    appliedEllipticOperatorEq m κ hκ0 hκ1 y v = 0 ↔
      IsWeakSolutionDirichlet (scaledDiffusionMatrix m κ y) 0 0 appliedForcingLp v := by
  constructor
  · intro h
    rw [isWeakSolutionDirichlet_iff (mu := volume) (Omega := lShapedDomain)
      (a := scaledDiffusionMatrix m κ y) (b := 0) (c := 0) appliedForcingLp v]
    intro w; have hw : appliedEllipticOperatorEq m κ hκ0 hκ1 y v w = 0 := by
      simpa using DFunLike.congr_fun h w
    rwa [appliedEllipticOperatorEq_apply, sub_eq_zero, dirichletForcing_apply_eq_setIntegral
      (mu := volume) (Omega := lShapedDomain) appliedForcingLp w] at hw
  · intro h; refine ContinuousLinearMap.ext fun w ↦ ?_
    change appliedEllipticOperatorEq m κ hκ0 hκ1 y v w = 0
    rw [appliedEllipticOperatorEq_apply]
    exact sub_eq_zero.mpr (h.energyFormH1_eq_dirichletForcing w)

private lemma existsUnique_isWeakSolutionDirichlet_scaledDiffusionMatrix {m : ℕ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1) (y : HypercubeParam m) :
    ∃! u : W1p0 volume lShapedDomain 2,
      IsWeakSolutionDirichlet (scaledDiffusionMatrix m κ y) 0 0 appliedForcingLp u := by
  have hell := uniformlyEllipticOn_scaledDiffusionMatrix hκ0 hκ1 y
  exact hell.existsUnique_isWeakSolutionDirichlet_of_subset_ball (n := 1)
    (Omega := lShapedDomain) (b := 0) (c := 0) (beta := 0) (gamma := 0) (z := 0) (R := 3)
    (aestronglyMeasurable_scaledDiffusionMatrix m κ y)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    lShapedDomain_subset_ball (by linarith only [hell.pos]) appliedForcingLp
/-- Unique solvability of `appliedEllipticOperatorEq` across all parameters $y \in [-1, 1]^m$. -/
theorem isUniquelySolvable_appliedEllipticOperatorEq {m : ℕ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1) :
    IsUniquelySolvableOperatorEq (appliedEllipticOperatorEq m κ hκ0 hκ1) :=
  isUniquelySolvableOperatorEq_iff.mpr fun y ↦
    (existsUnique_congr (appliedEllipticOperatorEq_eq_zero_iff m κ hκ0 hκ1 y)).mpr
      (existsUnique_isWeakSolutionDirichlet_scaledDiffusionMatrix hκ0 hκ1 y)

private lemma coercivity_lower_bound_scaledDiffusionMatrix {m : ℕ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1)
    (y : HypercubeParam m) (w : W1p0 volume lShapedDomain 2) :
    ((1 - 2 * κ * harmonicSum m) / 74) * ‖w‖ ^ 2 ≤
      energyFormH1 (scaledDiffusionMatrix m κ y) 0 0
        (w : W1p volume lShapedDomain 2) (w : W1p volume lShapedDomain 2) := by
  have hell := uniformlyEllipticOn_scaledDiffusionMatrix hκ0 hκ1 y
  have hraw := hell.mul_norm_sq_le_energyFormH1_self_of_subset_ball (n := 1)
    (b := 0) (c := 0) (beta := 0) (gamma := 0) (z := 0) (R := 3)
    (aestronglyMeasurable_scaledDiffusionMatrix m κ y)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) lShapedDomain_subset_ball w.2
  have hconst : ((1 - 2 * κ * harmonicSum m) ^ 2 - (0 : ℝ) ^ 2 * (2 * (3 : ℝ)) ^ 2) /
      (2 * (1 - 2 * κ * harmonicSum m) * ((2 * (3 : ℝ)) ^ 2 + 1)) =
      (1 - 2 * κ * harmonicSum m) / 74 := by field_simp [hell.pos.ne']; ring
  rwa [hconst] at hraw
/-- Explicit parameter-independent $H_0^1(\Omega)$ energy bound on the weak solution map:
$\|u(y)\|_{H_0^1(\Omega)} \le \frac{74 \|f\|_{L^2(\Omega)}}{1 - 2 \kappa H_m}$. -/
theorem norm_operatorSolutionMap_appliedElliptic_le {m : ℕ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1) (y : HypercubeParam m) :
    ‖operatorSolutionMap (isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1) y‖ ≤
      74 * ‖appliedForcingLp‖ / (1 - 2 * κ * harmonicSum m) := by
  let hop := isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1
  have hsol := (appliedEllipticOperatorEq_eq_zero_iff m κ hκ0 hκ1 y _).mp
    (operatorSolutionMap_spec hop y)
  have hpos : 0 < 1 - 2 * κ * harmonicSum m := by linarith
  refine (norm_le_of_isWeakSolutionDirichlet (div_pos hpos (by norm_num))
    (coercivity_lower_bound_scaledDiffusionMatrix hκ0 hκ1 y) hsol).trans_eq ?_
  field_simp [hpos.ne']
/-- Uniform positive $H_0^1(\Omega)$ bound $\exists C_u > 0, \forall y, \|u(y)\| \le C_u$ on the
parametric weak solution map. -/
theorem exists_norm_operatorSolutionMap_appliedElliptic_le {m : ℕ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1) :
    ∃ Cu > 0, ∀ y : HypercubeParam m,
      ‖operatorSolutionMap (isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1) y‖ ≤ Cu := by
  have hf_pos : 0 < ‖appliedForcingLp‖ := norm_pos_iff.mpr appliedForcingLp_ne_zero
  exact ⟨74 * ‖appliedForcingLp‖ / (1 - 2 * κ * harmonicSum m),
    div_pos (by positivity) (by linarith), norm_operatorSolutionMap_appliedElliptic_le hκ0 hκ1⟩
/-- For every parameter $y \in [-1, 1]^m$, the weak solution $u(y) \in H_0^1(\Omega)$ is nonzero. -/
theorem operatorSolutionMap_appliedElliptic_ne_zero {m : ℕ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1) (y : HypercubeParam m) :
    operatorSolutionMap (isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1) y ≠ 0 := by
  let hop := isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1; intro hu0
  have hsol := (appliedEllipticOperatorEq_eq_zero_iff m κ hκ0 hκ1 y _).mp
    (operatorSolutionMap_spec hop y)
  refine appliedForcingLp_ne_zero (eq_zero_of_dirichletForcing_eq_zero (ContinuousLinearMap.ext
    fun v ↦ ?_))
  have hv := (hsol.energyFormH1_eq_dirichletForcing v).symm
  rwa [hu0, ZeroMemClass.coe_zero, energyFormH1_zero_left] at hv

/-- Global Lipschitz stability of the weak solution map $y \mapsto u(y)$ from `HypercubeParam m`
into $H_0^1(\Omega)$. -/
theorem norm_operatorSolutionMap_appliedElliptic_sub_le {m : ℕ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1) (y y' : HypercubeParam m) :
    ‖operatorSolutionMap (isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1) y -
        operatorSolutionMap (isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1) y'‖ ≤
      ((74 : ℝ) ^ 2 * (2 * κ * harmonicSum m) * ‖appliedForcingLp‖ /
        (1 - 2 * κ * harmonicSum m) ^ 2) * dist y y' := by
  let hop := isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1
  let u := operatorSolutionMap hop
  let w : W1p0 volume lShapedDomain 2 := u y - u y'
  let uyW : W1p volume lShapedDomain 2 := u y
  let uy'W : W1p volume lShapedDomain 2 := u y'
  let wW : W1p volume lShapedDomain 2 := w
  have hsol_y := (appliedEllipticOperatorEq_eq_zero_iff m κ hκ0 hκ1 y _).mp
    (operatorSolutionMap_spec hop y)
  have hsol_y' := (appliedEllipticOperatorEq_eq_zero_iff m κ hκ0 hκ1 y' _).mp
    (operatorSolutionMap_spec hop y')
  have heq_rhs : energyFormH1 (scaledDiffusionMatrix m κ y) 0 0 uyW wW =
      energyFormH1 (scaledDiffusionMatrix m κ y') 0 0 uy'W wW :=
    (hsol_y.energyFormH1_eq_dirichletForcing w).trans
      (hsol_y'.energyFormH1_eq_dirichletForcing w).symm
  have hident : energyFormH1 (scaledDiffusionMatrix m κ y) 0 0 (w : W1p volume lShapedDomain 2)
      (w : W1p volume lShapedDomain 2) =
      energyFormH1 (scaledDiffusionMatrix m κ y' - scaledDiffusionMatrix m κ y) 0 0 uy'W wW :=
    (energyFormH1_sub_left (memLp_energyIntegrand_scaledDiffusionMatrix hκ0 hκ1 y) uyW wW
      uy'W).trans (by rw [heq_rhs, ← energyFormH1_sub
        (memLp_energyIntegrand_scaledDiffusionMatrix hκ0 hκ1 y')
        (memLp_energyIntegrand_scaledDiffusionMatrix hκ0 hκ1 y) uy'W wW]; simp)
  let L : ℝ := (2 * κ * harmonicSum m) * dist y y'
  have hhm := harmonicSum_nonneg m
  have hL_nonneg : 0 ≤ L := by positivity
  have hdiff_bound : ∀ᵐ x ∂volume.restrict (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ η ξ : EuclideanSpace ℝ (Fin 2),
        |dotProduct η (Matrix.mulVec
          ((scaledDiffusionMatrix m κ y' - scaledDiffusionMatrix m κ y) x) ξ)| ≤ L * ‖η‖ * ‖ξ‖ := by
    refine Filter.Eventually.of_forall fun x η ξ ↦ ?_
    simp only [Pi.sub_apply, scaledDiffusionMatrix_apply, ← sub_smul]
    refine abs_dotProduct_smul_one_mulVec_le_of_abs_le ?_ η ξ
    simpa [abs_of_nonneg hκ0, dist_comm] using abs_scaledDiffusionCoeff_sub_le_dist m κ y' y x
  have hupper : ‖energyFormH1 (scaledDiffusionMatrix m κ y' - scaledDiffusionMatrix m κ y)
      0 0 uy'W wW‖ ≤ L * (‖u y'‖ * ‖w‖) := by
    simpa [uy'W, wW] using norm_energyFormH1_le_of_bounds (beta := 0) (gamma := 0) hL_nonneg
      hdiff_bound (Filter.Eventually.of_forall fun _ ↦ by simp)
      (Filter.Eventually.of_forall fun _ ↦ by simp) uy'W wW
  have hcomb : ((1 - 2 * κ * harmonicSum m) / 74) * ‖w‖ ^ 2 ≤ L * (‖u y'‖ * ‖w‖) :=
    (coercivity_lower_bound_scaledDiffusionMatrix hκ0 hκ1 y w).trans
      ((le_abs_self _).trans (by rw [hident]; exact hupper))
  have hlam_pos : 0 < 1 - 2 * κ * harmonicSum m := by linarith
  have hcoer_pos : 0 < (1 - 2 * κ * harmonicSum m) / 74 := by positivity
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · change ‖w‖ ≤ _; rw [← hw0]; positivity
  · have hw_le : ‖w‖ ≤ (L * ‖u y'‖) / ((1 - 2 * κ * harmonicSum m) / 74) := by
      rw [le_div_iff₀ hcoer_pos]; nlinarith only [hcomb, hw_pos]
    have halg (a b F d : ℝ) (ha : a ≠ 0) :
        ((b * d) * (74 * F / a)) / (a / 74) = ((74 : ℝ) ^ 2 * b * F / a ^ 2) * d := by field_simp
    exact (hw_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (norm_operatorSolutionMap_appliedElliptic_le hκ0 hκ1 y') hL_nonneg) hcoer_pos.le)).trans_eq
      (halg _ _ _ _ hlam_pos.ne')
/-- Continuity of the parametric weak solution map $y \mapsto u(y)$ into $H_0^1(\Omega)$. -/
theorem continuous_operatorSolutionMap_appliedElliptic {m : ℕ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1) :
    Continuous (operatorSolutionMap (isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1)) := by
  rw [Metric.continuous_iff]; intro y ε hε
  let K : ℝ := (74 : ℝ) ^ 2 * (2 * κ * harmonicSum m) * ‖appliedForcingLp‖ /
    (1 - 2 * κ * harmonicSum m) ^ 2
  have hhm := harmonicSum_nonneg m
  have hK_nonneg : 0 ≤ K := by positivity
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun y' hy' ↦ ?_⟩
  rw [dist_eq_norm]
  exact (norm_operatorSolutionMap_appliedElliptic_sub_le hκ0 hκ1 y' y).trans_lt
    ((mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) dist_nonneg).trans_lt
      ((mul_lt_mul_of_pos_left hy' (by linarith)).trans_eq (mul_div_cancel₀ ε (by linarith))))

/-- Constant function $1$ bundled in $L^2(\Omega)$ on `lShapedDomain`. -/
noncomputable def lShapedConstOneLp :
    Lp ℝ 2 (volume.restrict (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_const (μ := volume.restrict (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))))
    (1 : ℝ)).toLp (fun _ ↦ 1)
/-- Unfolding formula for `lShapedConstOneLp`. -/
lemma lShapedConstOneLp_def :
    lShapedConstOneLp = (memLp_const (μ := volume.restrict
      (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)).toLp (fun _ ↦ 1) := by rfl
private lemma norm_lShapedConstOneLp_pos : 0 < ‖lShapedConstOneLp‖ :=
  norm_pos_iff.mpr (by
    rw [lShapedConstOneLp_def]
    exact toLp_ne_zero_of_continuous continuous_const (memLp_const (1 : ℝ)) one_ne_zero)
/-- Continuous linear domain-integral quantity of interest $g(v) = \int_\Omega v(x)\,\mathrm{d}x$
on $H_0^1(\Omega)$. -/
noncomputable def lShapedIntegralQoI : W1p0 volume lShapedDomain 2 →L[ℝ] ℝ :=
  dirichletForcing lShapedConstOneLp
/-- Unfolding formula for `lShapedIntegralQoI`. -/
lemma lShapedIntegralQoI_def : lShapedIntegralQoI = dirichletForcing lShapedConstOneLp := by rfl
/-- Integral representation $g(v) = \int_\Omega v(x)\,\mathrm{d}x$ of `lShapedIntegralQoI`. -/
@[simp, grind =] theorem lShapedIntegralQoI_eq_integral (v : W1p0 volume lShapedDomain 2) :
    lShapedIntegralQoI v =
      ∫ x in (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))),
        W1p.value (v : W1p volume lShapedDomain 2) x ∂volume := by
  rw [lShapedIntegralQoI_def,
    dirichletForcing_apply_eq_setIntegral (mu := volume) (Omega := lShapedDomain),
    lShapedConstOneLp_def]
  refine integral_congr_ae ((memLp_const (p := 2) (1 : ℝ)).coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢; rw [hx, one_mul]
/-- Linear boundedness $|g(v)| \le C_g \|v\|_{H_0^1(\Omega)}$ of `lShapedIntegralQoI`. -/
theorem abs_lShapedIntegralQoI_le (v : W1p0 volume lShapedDomain 2) :
    |lShapedIntegralQoI v| ≤ ‖lShapedConstOneLp‖ * ‖v‖ := by
  simpa [lShapedIntegralQoI_def, Real.norm_eq_abs] using
    norm_dirichletForcing_apply_le (mu := volume) (Omega := lShapedDomain) lShapedConstOneLp v
/-- Existential linear growth bound $\exists C_g > 0, \forall v, |g(v)| \le C_g \|v\|$ on
`lShapedIntegralQoI`. -/
theorem exists_abs_lShapedIntegralQoI_le :
    ∃ Cg > 0, ∀ v : W1p0 volume lShapedDomain 2, |lShapedIntegralQoI v| ≤ Cg * ‖v‖ :=
  ⟨‖lShapedConstOneLp‖, norm_lShapedConstOneLp_pos, abs_lShapedIntegralQoI_le⟩
/-- The domain-integral functional `lShapedIntegralQoI` is nonzero on $H_0^1(\Omega)$. -/
theorem lShapedIntegralQoI_ne_zero : lShapedIntegralQoI ≠ 0 := fun hzero ↦
  norm_lShapedConstOneLp_pos.ne'
    (norm_eq_zero.mpr (eq_zero_of_dirichletForcing_eq_zero (lShapedIntegralQoI_def ▸ hzero)))

/-- Bochner square-integrability on $([-1, 1]^m, \mu)$ of both the Sobolev solution map
$u : [-1, 1]^m \to H_0^1(\Omega)$ and the domain-integral composite QoI
$\mathcal{G}(y) = \int_\Omega u(y)(x)\,\mathrm{d}x$ whenever $0 \le \kappa$ and
$2 \kappa H_m < 1$. -/
theorem memLp_appliedElliptic_solution_and_qoI {m : ℕ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : 2 * κ * harmonicSum m < 1) :
    MemLp (operatorSolutionMap (isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1)) 2
        (hypercubeMeasure m) ∧
      MemLp (compositeQoI lShapedIntegralQoI
        (operatorSolutionMap (isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1))) 2
        (hypercubeMeasure m) := by
  have : SecondCountableTopology (W1p0 volume lShapedDomain 2) := by
    have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    have : SecondCountableTopology (W1p volume lShapedDomain 2) :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    exact Topology.IsInducing.subtypeVal.secondCountableTopology
  let Cu : ℝ := 74 * ‖appliedForcingLp‖ / (1 - 2 * κ * harmonicSum m)
  have hu_bound := norm_operatorSolutionMap_appliedElliptic_le hκ0 hκ1
  have hu_cont := continuous_operatorSolutionMap_appliedElliptic hκ0 hκ1
  refine ⟨MemLp.of_bound (E := W1p0 volume lShapedDomain 2) hu_cont.aestronglyMeasurable Cu
      (Filter.Eventually.of_forall hu_bound), ?_⟩
  refine MemLp.of_bound (E := ℝ)
    (continuous_compositeQoI (H := W1p0 volume lShapedDomain 2) lShapedIntegralQoI.continuous
      hu_cont).aestronglyMeasurable (‖lShapedConstOneLp‖ * Cu)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simpa [Real.norm_eq_abs] using
    abs_compositeQoI_le (H := W1p0 volume lShapedDomain 2) hu_bound norm_lShapedConstOneLp_pos.le
      abs_lShapedIntegralQoI_le y
/-- Concrete specialization at coupling $\kappa = 1/4$ and parameter dimension $m = 3$:
nontriviality, continuity, and Bochner $L^2([-1, 1]^3, \mu)$ integrability of both the weak
solution map and the domain-integral QoI. -/
theorem memLp_appliedElliptic_three_quarter :
    let hκ0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hκ1 : 2 * (1 / 4 : ℝ) * harmonicSum 3 < 1 := two_mul_quarter_mul_harmonicSum_lt_one le_rfl
    let hop := isUniquelySolvable_appliedEllipticOperatorEq hκ0 hκ1
    (∀ y : HypercubeParam 3, operatorSolutionMap hop y ≠ 0) ∧
      Continuous (operatorSolutionMap hop) ∧
      MemLp (operatorSolutionMap hop) 2 (hypercubeMeasure 3) ∧
      MemLp (compositeQoI lShapedIntegralQoI (operatorSolutionMap hop)) 2 (hypercubeMeasure 3) := by
  dsimp only
  have hκ0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hκ1 : 2 * (1 / 4 : ℝ) * harmonicSum 3 < 1 := two_mul_quarter_mul_harmonicSum_lt_one le_rfl
  exact ⟨operatorSolutionMap_appliedElliptic_ne_zero hκ0 hκ1,
    continuous_operatorSolutionMap_appliedElliptic hκ0 hκ1,
    memLp_appliedElliptic_solution_and_qoI hκ0 hκ1⟩

end Papers.arxiv_2608_27275
