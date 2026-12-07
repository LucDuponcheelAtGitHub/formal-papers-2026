module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Dai and Andriy Prymak,
   "Sampling discretization of the uniform norm for hyperbolic-cross trigonometric polynomials",
   arXiv:2610.07679v1 (Uniform_discretization_version2.tex), https://arxiv.org/abs/2610.07679v1.
   Original paper copyright (c) 2026 Feng Dai and Andriy Prymak, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Commuting Regular Partitions, Joint Orthogonal Decomposition, and Leverage Bounds

Abstract Hilbert-space and polynomial machinery on a finite uniform probability space equipped
with commuting regular partitions, establishing the joint orthogonal decomposition, the
annihilating polynomial for the averaged conditional expectation operator, and the reproducing
kernel / Nikolskii leverage bounds.

## Main declarations

- `uniformMeasure`, `RegularPartition`, `discrete`, `indiscrete`.
- `unifNorm`, `l2Inner`, `l2Norm`, `indicatorFun`, `deltaVec`, `partitionSpace`, `condExpOp`.
- `sumPartitionSpace`, `avgCondExpOp`, `maxPartitionCard`, `binWeight`, `jointProj`, `projSumSpace`.
- `centralBinomConst`, `polyPerturbConst`, `annihPoly`, `quotPoly`,
  `aeval_annihPoly_avgCondExpOp_eq_zero`.
- `reproducingKernel`, `exists_orthonormalBasis_sumPartitionSpace`, `finrank_sumPartitionSpace_le`,
  `unifNorm_le_sqrt_mul_l2Norm`.

## Source correspondence

`Uniform_discretization_version2.tex`:
- Section 6.1 (`\label{sec:abstract}`, `\label{eq:commute}`)
- Section 6.2 (`\label{eq:jointdiag}`, `\label{6-4}`, `\label{6-5-0}`, `\label{6-6-0}`,
  `\label{6-5}`, `\label{6-9}`)
- Section 6.3 (`\label{lem:annih}`, `\label{lem:leverage}`, `\label{6-10a}`, `\label{8-4-Nik}`,
  `\label{6-11a}`, `\label{6-12-a}`).
-/

namespace Papers.arxiv_2610_07679

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

/-! ### 1. Finite Uniform Probability Space and Regular Partitions -/

section UniformAndPartitions

/-- The normalized uniform counting probability measure on a finite nonempty type `Ω`. -/
def uniformMeasure (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] :
    MeasureTheory.Measure Ω :=
  MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Ω)

lemma uniformMeasure_def (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] :
    uniformMeasure Ω = MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Ω) := by rfl

/-- The uniform measure on a finite nonempty measurable space is a probability measure. -/
instance instIsProbabilityMeasureUniformMeasure (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] : MeasureTheory.IsProbabilityMeasure (uniformMeasure Ω) := by
  refine ⟨?_⟩
  have hsum : ∀ (s : Finset Ω) (c : ℝ≥0∞),
      (∑ a ∈ s, c • MeasureTheory.Measure.dirac a) Set.univ = s.card * c := fun s c ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, smul_apply,
        MeasureTheory.Measure.dirac_apply' _ .univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
        mul_one, ih, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm]
  rw [uniformMeasure_def, MeasureTheory.Measure.uniformOfFinset, hsum, Finset.card_univ]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (ENNReal.natCast_ne_top _)

@[simp, grind =] lemma uniformMeasure_singleton {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (x : Ω) :
    uniformMeasure Ω {x} = (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
  rw [uniformMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem
    (Finset.mem_univ x), Finset.card_univ]

@[simp, grind =] lemma uniformMeasure_real_singleton {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (x : Ω) :
    (uniformMeasure Ω).real {x} = (Fintype.card Ω : ℝ)⁻¹ := by
  rw [MeasureTheory.measureReal_def, uniformMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- The Bochner integral over a finite set `A` with respect to `uniformMeasure Ω`. -/
lemma setIntegral_uniformMeasure {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : Finset Ω) (f : Ω → E) :
    ∫ x in (A : Set Ω), f x ∂(uniformMeasure Ω) =
      (Fintype.card Ω : ℝ)⁻¹ • ∑ x ∈ A, f x := by
  rw [MeasureTheory.setIntegral_finset A (MeasureTheory.IntegrableOn.of_finite A.finite_toSet)]
  simp_rw [uniformMeasure_real_singleton]; rw [Finset.smul_sum]

/-- The Bochner integral with respect to `uniformMeasure Ω` is `|Ω|⁻¹ • ∑ x : Ω, f x`. -/
lemma integral_uniformMeasure {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Ω → E) :
    ∫ x, f x ∂(uniformMeasure Ω) = (Fintype.card Ω : ℝ)⁻¹ • ∑ x : Ω, f x := by
  rw [MeasureTheory.integral_fintype .of_finite]
  simp_rw [uniformMeasure_real_singleton]; rw [Finset.smul_sum]

/-- A regular partition of a finite set `Ω`: pairwise disjoint nonempty cells covering `Ω`
whose cells all share cardinality `|Ω| / |cells|`. -/
@[ext]
structure RegularPartition (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  /-- The finite collection of cells forming the partition. -/
  cells : Finset (Finset Ω)
  /-- Every cell of the partition is nonempty. -/
  cell_nonempty : ∀ A ∈ cells, A.Nonempty
  /-- Distinct cells of the partition are disjoint. -/
  pairwise_disjoint : (cells : Set (Finset Ω)).PairwiseDisjoint id
  /-- The union of all cells is the whole ground set `Ω`. -/
  biUnion_eq_univ : cells.biUnion id = Finset.univ
  /-- Regularity: every cell has cardinality `|Ω| / |cells|`. -/
  regular : ∀ A ∈ cells, cells.card * A.card = Fintype.card Ω

namespace RegularPartition
section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
lemma exists_mem_cell (P : RegularPartition Ω) (x : Ω) : ∃ A ∈ P.cells, x ∈ A := by
  have hx : x ∈ P.cells.biUnion id := P.biUnion_eq_univ.symm ▸ Finset.mem_univ x
  simpa only [Finset.mem_biUnion, id_eq] using hx
lemma card_pos [Nonempty Ω] (P : RegularPartition Ω) : 0 < P.cells.card := by
  obtain ⟨x⟩ := ‹Nonempty Ω›; obtain ⟨A, hA, _⟩ := P.exists_mem_cell x
  exact Finset.card_pos.mpr ⟨A, hA⟩
/-- The unique cell of a regular partition `P` containing `x : Ω`. -/
def cellOf (P : RegularPartition Ω) (x : Ω) : Finset Ω := (P.exists_mem_cell x).choose
lemma cellOf_mem (P : RegularPartition Ω) (x : Ω) : P.cellOf x ∈ P.cells :=
  (P.exists_mem_cell x).choose_spec.1
lemma mem_cellOf (P : RegularPartition Ω) (x : Ω) : x ∈ P.cellOf x :=
  (P.exists_mem_cell x).choose_spec.2
lemma cellOf_card_pos (P : RegularPartition Ω) (x : Ω) : 0 < (P.cellOf x).card :=
  Finset.card_pos.mpr ⟨x, P.mem_cellOf x⟩
lemma cellOf_eq_of_mem {P : RegularPartition Ω} {A : Finset Ω} {x : Ω}
    (hA : A ∈ P.cells) (hx : x ∈ A) : P.cellOf x = A := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwise_disjoint (P.cellOf_mem x) hA hne) (P.mem_cellOf x) hx
lemma cellOf_eq_iff {P : RegularPartition Ω} {x y : Ω} :
    P.cellOf x = P.cellOf y ↔ y ∈ P.cellOf x :=
  ⟨fun h ↦ h ▸ P.mem_cellOf y, fun hy ↦ (P.cellOf_eq_of_mem (P.cellOf_mem x) hy).symm⟩
lemma sum_biUnion_eq (P : RegularPartition Ω) {M : Type*} [AddCommMonoid M] (g : Ω → M) :
    ∑ A ∈ P.cells, ∑ x ∈ A, g x = ∑ x : Ω, g x := by
  have h := Finset.sum_biUnion (s := P.cells) (t := id) (f := g) P.pairwise_disjoint
  rw [P.biUnion_eq_univ] at h; exact h.symm
lemma card_cell_eq [Nonempty Ω] (P : RegularPartition Ω) {A : Finset Ω} (hA : A ∈ P.cells) :
    (A.card : ℝ) = (Fintype.card Ω : ℝ) / P.cells.card := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr P.card_pos.ne'), mul_comm]; exact_mod_cast P.regular A hA
end

/-- The discrete regular partition of `Ω` into singleton cells. -/
def discrete (Ω : Type*) [Fintype Ω] [DecidableEq Ω] : RegularPartition Ω where
  cells := Finset.univ.image fun x : Ω ↦ ({x} : Finset Ω)
  cell_nonempty A hA := by
    rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩; exact Finset.singleton_nonempty x
  pairwise_disjoint A hA B hB hne := by
    rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨y, _, rfl⟩
    exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)
  biUnion_eq_univ := by ext x; simp
  regular A hA := by
    rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
    rw [Finset.card_image_of_injective _ Finset.singleton_injective]; simp

@[simp, grind =] lemma card_cells_discrete (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    (discrete Ω).cells.card = Fintype.card Ω := by
  change (Finset.univ.image fun x : Ω ↦ ({x} : Finset Ω)).card = Fintype.card Ω
  rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

/-- The indiscrete regular partition of a nonempty finite type `Ω` with a single cell `univ`. -/
def indiscrete (Ω : Type*) [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] : RegularPartition Ω where
  cells := {Finset.univ}
  cell_nonempty A hA := (Finset.mem_singleton.mp hA) ▸ Finset.univ_nonempty
  pairwise_disjoint := by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
  biUnion_eq_univ := by simp
  regular A hA := by rw [Finset.mem_singleton.mp hA]; simp

@[simp, grind =] lemma card_cells_indiscrete (Ω : Type*) [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] :
    (indiscrete Ω).cells.card = 1 := Finset.card_singleton _

end RegularPartition
end UniformAndPartitions

/-! ### 2. Uniform Norm, Normalized $L^2$ Inner Product, and Conditional Expectations -/

section IndicatorSection
/-- Complex-valued indicator function of a finite subset `A ⊆ Ω`. -/
def indicatorFun {Ω : Type*} [DecidableEq Ω] (A : Finset Ω) : Ω → ℂ :=
  fun x ↦ if x ∈ A then 1 else 0
lemma indicatorFun_def {Ω : Type*} [DecidableEq Ω] (A : Finset Ω) :
    indicatorFun A = fun x ↦ if x ∈ A then 1 else 0 := by rfl
@[simp, grind =] lemma indicatorFun_apply {Ω : Type*} [DecidableEq Ω] (A : Finset Ω) (x : Ω) :
    indicatorFun A x = if x ∈ A then 1 else 0 := by rfl
end IndicatorSection

section NormsAndCondExp
variable {Ω : Type*} [Fintype Ω]

/-- The uniform norm `‖F‖_∞ = max_{x ∈ Ω} |F(x)|` on a finite domain `Ω`. -/
def unifNorm (F : Ω → ℂ) : ℝ := ((Finset.univ.sup (fun x : Ω ↦ ‖F x‖₊) : ℝ≥0) : ℝ)
lemma unifNorm_def (F : Ω → ℂ) :
    unifNorm F = ((Finset.univ.sup (fun x : Ω ↦ ‖F x‖₊) : ℝ≥0) : ℝ) := by rfl
lemma unifNorm_nonneg (F : Ω → ℂ) : 0 ≤ unifNorm F := NNReal.coe_nonneg _
lemma norm_apply_le_unifNorm (F : Ω → ℂ) (x : Ω) : ‖F x‖ ≤ unifNorm F := by
  rw [unifNorm_def]; exact_mod_cast Finset.le_sup (f := fun y : Ω ↦ ‖F y‖₊) (Finset.mem_univ x)

lemma unifNorm_le_iff {F : Ω → ℂ} {c : ℝ} (hc : 0 ≤ c) : unifNorm F ≤ c ↔ ∀ x : Ω, ‖F x‖ ≤ c := by
  refine ⟨fun h x ↦ (norm_apply_le_unifNorm F x).trans h, fun h ↦ ?_⟩
  rw [unifNorm_def]
  exact show (Finset.univ.sup (fun x : Ω ↦ ‖F x‖₊) : ℝ≥0) ≤ ⟨c, hc⟩ from
    Finset.sup_le fun x _ ↦ show (‖F x‖₊ : ℝ) ≤ c from h x

@[simp, grind =] lemma unifNorm_zero : unifNorm (0 : Ω → ℂ) = 0 :=
  le_antisymm ((unifNorm_le_iff le_rfl).mpr fun _ ↦ by simp) (unifNorm_nonneg _)
@[simp, grind =] lemma unifNorm_neg (F : Ω → ℂ) : unifNorm (-F) = unifNorm F := by
  simp [unifNorm_def]

lemma unifNorm_smul (c : ℂ) (F : Ω → ℂ) : unifNorm (c • F) = ‖c‖ * unifNorm F := by
  by_cases hc : c = 0
  · simp [hc]
  · refine le_antisymm
      ((unifNorm_le_iff (mul_nonneg (norm_nonneg c) (unifNorm_nonneg F))).mpr fun x ↦ ?_) ?_
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_unifNorm F x) (norm_nonneg c)
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hpos, unifNorm_le_iff (div_nonneg (unifNorm_nonneg _) hpos.le)]
      intro x; rw [le_div_iff₀' hpos, ← norm_mul]; exact norm_apply_le_unifNorm (c • F) x

lemma unifNorm_add_le (F G : Ω → ℂ) : unifNorm (F + G) ≤ unifNorm F + unifNorm G :=
  (unifNorm_le_iff (add_nonneg (unifNorm_nonneg F) (unifNorm_nonneg G))).mpr fun x ↦
    (norm_add_le (F x) (G x)).trans
      (add_le_add (norm_apply_le_unifNorm F x) (norm_apply_le_unifNorm G x))

lemma unifNorm_sub_le (F G : Ω → ℂ) : unifNorm (F - G) ≤ unifNorm F + unifNorm G := by
  rw [sub_eq_add_neg, ← unifNorm_neg G]; exact unifNorm_add_le F (-G)

lemma unifNorm_eq_zero_iff (F : Ω → ℂ) : unifNorm F = 0 ↔ F = 0 :=
  ⟨fun h ↦ funext fun x ↦ norm_eq_zero.mp (le_antisymm (h ▸ norm_apply_le_unifNorm F x)
    (norm_nonneg _)), fun h ↦ h ▸ unifNorm_zero⟩

/-- The normalized $L^2(\Omega, \mu)$ inner product
`⟨F, G⟩ = |Ω|⁻¹ ∑_{x ∈ Ω} F(x) * star (G(x))`, linear in the first argument and
conjugate-linear in the second. -/
def l2Inner (F G : Ω → ℂ) : ℂ := ((Fintype.card Ω : ℝ)⁻¹ : ℂ) * ∑ x : Ω, F x * star (G x)
lemma l2Inner_def (F G : Ω → ℂ) :
    l2Inner F G = ((Fintype.card Ω : ℝ)⁻¹ : ℂ) * ∑ x : Ω, F x * star (G x) := by rfl
@[simp, grind =] lemma l2Inner_zero_left (G : Ω → ℂ) : l2Inner (0 : Ω → ℂ) G = 0 := by
  simp [l2Inner_def]
@[simp, grind =] lemma l2Inner_zero_right (F : Ω → ℂ) : l2Inner F (0 : Ω → ℂ) = 0 := by
  simp [l2Inner_def]
lemma l2Inner_add_left (F₁ F₂ G : Ω → ℂ) : l2Inner (F₁ + F₂) G = l2Inner F₁ G + l2Inner F₂ G := by
  simp only [l2Inner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
lemma l2Inner_add_right (F G₁ G₂ : Ω → ℂ) : l2Inner F (G₁ + G₂) = l2Inner F G₁ + l2Inner F G₂ := by
  simp only [l2Inner_def, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]
lemma l2Inner_neg_left (F G : Ω → ℂ) : l2Inner (-F) G = -l2Inner F G := by
  simp [l2Inner_def, Finset.sum_neg_distrib]
lemma l2Inner_neg_right (F G : Ω → ℂ) : l2Inner F (-G) = -l2Inner F G := by
  simp [l2Inner_def, Finset.sum_neg_distrib]
lemma l2Inner_sub_left (F₁ F₂ G : Ω → ℂ) : l2Inner (F₁ - F₂) G = l2Inner F₁ G - l2Inner F₂ G := by
  rw [sub_eq_add_neg, l2Inner_add_left, l2Inner_neg_left, sub_eq_add_neg]
lemma l2Inner_sub_right (F G₁ G₂ : Ω → ℂ) : l2Inner F (G₁ - G₂) = l2Inner F G₁ - l2Inner F G₂ := by
  rw [sub_eq_add_neg, l2Inner_add_right, l2Inner_neg_right, sub_eq_add_neg]
lemma l2Inner_smul_left (c : ℂ) (F G : Ω → ℂ) : l2Inner (c • F) G = c * l2Inner F G := by
  simp only [l2Inner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

lemma l2Inner_smul_right (c : ℂ) (F G : Ω → ℂ) : l2Inner F (c • G) = star c * l2Inner F G := by
  simp only [l2Inner_def, Pi.smul_apply, smul_eq_mul, star_mul]
  have hsum : (∑ x : Ω, F x * (star (G x) * star c)) = star c * ∑ x : Ω, F x * star (G x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum]; ring

lemma l2Inner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Ω → ℂ) (G : Ω → ℂ) :
    l2Inner (∑ i ∈ s, f i) G = ∑ i ∈ s, l2Inner (f i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, l2Inner_add_left, ih]

lemma l2Inner_sum_right {ι : Type*} (s : Finset ι) (F : Ω → ℂ) (g : ι → Ω → ℂ) :
    l2Inner F (∑ i ∈ s, g i) = ∑ i ∈ s, l2Inner F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, l2Inner_add_right, ih]

lemma l2Inner_conj_symm (F G : Ω → ℂ) : star (l2Inner F G) = l2Inner G F := by
  rw [l2Inner_def, l2Inner_def, star_mul, star_sum, star_inv₀, Complex.ofReal_natCast,
    star_natCast, mul_comm]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [star_mul, star_star]

lemma l2Inner_self_eq_ofReal (F : Ω → ℂ) :
    l2Inner F F = (((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖F x‖ ^ 2 : ℝ) : ℂ) := by
  rw [l2Inner_def]; push_cast
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma l2Inner_self_re_nonneg (F : Ω → ℂ) : 0 ≤ (l2Inner F F).re := by
  rw [l2Inner_self_eq_ofReal, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma l2Inner_self_eq_zero_iff [Nonempty Ω] (F : Ω → ℂ) : l2Inner F F = 0 ↔ F = 0 := by
  rw [l2Inner_self_eq_ofReal, Complex.ofReal_eq_zero]
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ by simp [h]⟩
  have hsum : ∑ y : Ω, ‖F y‖ ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left hpos.ne'
  have hx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg ‖F y‖).mp hsum x
    (Finset.mem_univ x)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- The normalized $L^2(\Omega, \mu)$ norm `‖F‖_2 = √(|Ω|⁻¹ ∑_{x ∈ Ω} |F(x)|²)`. -/
def l2Norm (F : Ω → ℂ) : ℝ := Real.sqrt ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖F x‖ ^ 2)
lemma l2Norm_def (F : Ω → ℂ) :
    l2Norm F = Real.sqrt ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖F x‖ ^ 2) := by rfl
lemma l2Norm_nonneg (F : Ω → ℂ) : 0 ≤ l2Norm F := Real.sqrt_nonneg _
lemma l2Norm_sq (F : Ω → ℂ) : (l2Norm F) ^ 2 = (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖F x‖ ^ 2 :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
lemma l2Inner_self_eq_l2Norm_sq (F : Ω → ℂ) : l2Inner F F = ((l2Norm F ^ 2 : ℝ) : ℂ) := by
  rw [l2Inner_self_eq_ofReal, l2Norm_sq]
@[simp, grind =] lemma l2Norm_zero : l2Norm (0 : Ω → ℂ) = 0 := by simp [l2Norm_def]
@[simp, grind =] lemma l2Norm_neg (F : Ω → ℂ) : l2Norm (-F) = l2Norm F := by simp [l2Norm_def]
lemma l2Norm_eq_zero_iff [Nonempty Ω] (F : Ω → ℂ) : l2Norm F = 0 ↔ F = 0 := by
  rw [← l2Inner_self_eq_zero_iff, l2Inner_self_eq_l2Norm_sq, Complex.ofReal_eq_zero, sq_eq_zero_iff]
lemma l2Norm_smul (c : ℂ) (F : Ω → ℂ) : l2Norm (c • F) = ‖c‖ * l2Norm F := by
  rw [l2Norm_def, l2Norm_def, ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg ‖c‖)]
  congr 1; simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]; ring

/-- Cauchy–Schwarz inequality for `l2Inner` and `l2Norm`. -/
lemma norm_l2Inner_le (F G : Ω → ℂ) : ‖l2Inner F G‖ ≤ l2Norm F * l2Norm G := by
  have h1 : ‖l2Inner F G‖ ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖F x‖ * ‖G x‖ := by
    rw [l2Inner_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc ‖∑ x : Ω, F x * star (G x)‖
        ≤ ∑ x : Ω, ‖F x * star (G x)‖ := norm_sum_le _ _
      _ = ∑ x : Ω, ‖F x‖ * ‖G x‖ := Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun x ↦ ‖F x‖) (fun x ↦ ‖G x‖)
  have hsq : ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖F x‖ * ‖G x‖) ^ 2 ≤ (l2Norm F * l2Norm G) ^ 2 := by
    rw [mul_pow, mul_pow, l2Norm_sq, l2Norm_sq]
    calc ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * (∑ x : Ω, ‖F x‖ * ‖G x‖) ^ 2
        ≤ ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * ((∑ x : Ω, ‖F x‖ ^ 2) * ∑ x : Ω, ‖G x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖F x‖ ^ 2) *
            ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖G x‖ ^ 2) := by ring
  have hle : (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖F x‖ * ‖G x‖ ≤ l2Norm F * l2Norm G := by
    nlinarith [mul_nonneg (l2Norm_nonneg F) (l2Norm_nonneg G),
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card Ω)))
        (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) ↦
          mul_nonneg (norm_nonneg (F x)) (norm_nonneg (G x)))]
  exact h1.trans hle

lemma l2Norm_add_le (F G : Ω → ℂ) : l2Norm (F + G) ≤ l2Norm F + l2Norm G := by
  have hre : l2Norm (F + G) ^ 2 = l2Norm F ^ 2 + 2 * (l2Inner F G).re + l2Norm G ^ 2 := by
    have h1 := congrArg Complex.re (show l2Inner (F + G) (F + G) =
        l2Inner F F + l2Inner F G + l2Inner G F + l2Inner G G by
      rw [l2Inner_add_left, l2Inner_add_right, l2Inner_add_right]; ring)
    have hgf : (l2Inner G F).re = (l2Inner F G).re := by
      rw [← l2Inner_conj_symm, Complex.star_def, Complex.conj_re]
    simp only [l2Inner_self_eq_l2Norm_sq, Complex.add_re, Complex.ofReal_re, hgf] at h1
    linarith
  nlinarith [(Complex.re_le_norm _).trans (norm_l2Inner_le F G),
    l2Norm_nonneg (F + G), l2Norm_nonneg F, l2Norm_nonneg G]

lemma l2Norm_sub_le (F G : Ω → ℂ) : l2Norm (F - G) ≤ l2Norm F + l2Norm G := by
  rw [sub_eq_add_neg, ← l2Norm_neg G]; exact l2Norm_add_le F (-G)

lemma l2Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Ω → ℂ) :
    l2Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l2Norm_add_le _ _).trans (add_le_add_right ih _)

lemma l2Norm_le_unifNorm (F : Ω → ℂ) : l2Norm F ≤ unifNorm F := by
  by_cases hΩ : Fintype.card Ω = 0
  · simp [l2Norm_def, hΩ, unifNorm_nonneg]
  · have hsq : l2Norm F ^ 2 ≤ unifNorm F ^ 2 := by
      rw [l2Norm_sq]
      calc (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖F x‖ ^ 2
          ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ _x : Ω, unifNorm F ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_unifNorm F x) 2)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = unifNorm F ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hΩ), one_mul]
    nlinarith [l2Norm_nonneg F, unifNorm_nonneg F]

variable [DecidableEq Ω]

lemma l2Norm_sq_indicatorFun (A : Finset Ω) :
    l2Norm (indicatorFun A) ^ 2 = (A.card : ℝ) / Fintype.card Ω := by
  rw [l2Norm_sq, div_eq_inv_mul]; congr 1
  calc ∑ x : Ω, ‖indicatorFun A x‖ ^ 2
      = ∑ x : Ω, if x ∈ A then (1 : ℝ) else 0 := Finset.sum_congr rfl fun x _ ↦ by
        by_cases hx : x ∈ A <;> simp [indicatorFun_apply, hx]
    _ = (A.card : ℝ) := by simp

/-- Normalized Dirac delta vector `e_u = |Ω| · 1_{u}` representing point evaluation at `u`. -/
def deltaVec (u : Ω) : Ω → ℂ := fun x ↦ if x = u then (Fintype.card Ω : ℂ) else 0
lemma deltaVec_def (u : Ω) :
    deltaVec u = fun x ↦ if x = u then (Fintype.card Ω : ℂ) else 0 := by rfl
@[simp, grind =] lemma deltaVec_apply (u x : Ω) :
    deltaVec u x = if x = u then (Fintype.card Ω : ℂ) else 0 := by rfl

lemma l2Inner_deltaVec [Nonempty Ω] (F : Ω → ℂ) (u : Ω) : l2Inner F (deltaVec u) = F u := by
  rw [l2Inner_def]
  have hsum : ∑ x : Ω, F x * star (deltaVec u x) = F u * (Fintype.card Ω : ℂ) := by
    rw [Finset.sum_eq_single u]
    · simp [deltaVec_apply]
    · intro x _ hxu; simp [deltaVec_apply, hxu]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [hsum, Complex.ofReal_natCast, mul_left_comm,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), mul_one]

/-- The subspace `H_j = span {1_A : A ∈ P.cells}` of functions constant on each cell of `P`. -/
def partitionSpace (P : RegularPartition Ω) : Submodule ℂ (Ω → ℂ) :=
  Submodule.span ℂ ((fun A ↦ indicatorFun A) '' (P.cells : Set (Finset Ω)))
lemma partitionSpace_def (P : RegularPartition Ω) :
    partitionSpace P =
      Submodule.span ℂ ((fun A ↦ indicatorFun A) '' (P.cells : Set (Finset Ω))) := by rfl
lemma indicatorFun_mem_partitionSpace {P : RegularPartition Ω} {A : Finset Ω} (hA : A ∈ P.cells) :
    indicatorFun A ∈ partitionSpace P := Submodule.subset_span ⟨A, hA, rfl⟩

/-- A function belongs to `partitionSpace P` iff it is constant on each cell of `P`. -/
lemma mem_partitionSpace_iff (P : RegularPartition Ω) (F : Ω → ℂ) :
    F ∈ partitionSpace P ↔ ∀ A ∈ P.cells, ∀ x ∈ A, ∀ y ∈ A, F x = F y := by
  constructor
  · intro hF
    refine Submodule.span_induction ?_ (fun _ _ _ _ _ _ ↦ rfl) ?_ ?_ hF
    · rintro _ ⟨B, hB, rfl⟩ A hA x hx y hy
      by_cases hBA : B = A
      · subst hBA; simp [indicatorFun_apply, hx, hy]
      · have hdisj : Disjoint B A := P.pairwise_disjoint hB hA hBA
        have hxB : x ∉ B := Finset.disjoint_right.mp hdisj hx
        have hyB : y ∉ B := Finset.disjoint_right.mp hdisj hy
        simp [indicatorFun_apply, hxB, hyB]
    · intro G₁ G₂ _ _ h₁ h₂ A hA x hx y hy
      simp only [Pi.add_apply, h₁ A hA x hx y hy, h₂ A hA x hx y hy]
    · intro c G _ hG A hA x hx y hy
      simp only [Pi.smul_apply, smul_eq_mul, hG A hA x hx y hy]
  · intro hconst
    have hF_eq : F = ∑ A ∈ P.cells.attach,
        F (P.cell_nonempty A.1 A.2).choose • indicatorFun A.1 := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨P.cellOf x, P.cellOf_mem x⟩]
      · simp only [indicatorFun_apply, P.mem_cellOf x, ↓reduceIte, mul_one]
        exact hconst (P.cellOf x) (P.cellOf_mem x) x (P.mem_cellOf x) _
          (P.cell_nonempty _ (P.cellOf_mem x)).choose_spec
      · intro B _ hBne
        have hxB : x ∉ B.1 := fun hxB ↦ hBne (Subtype.ext (P.cellOf_eq_of_mem B.2 hxB).symm)
        simp [indicatorFun_apply, hxB]
      · intro hmem; exact absurd (Finset.mem_attach _ _) hmem
    rw [hF_eq]
    exact Submodule.sum_mem _ fun A _ ↦ Submodule.smul_mem _ _ (indicatorFun_mem_partitionSpace A.2)

/-- The conditional expectation (cell-averaging) operator `P_j = E[· | F_j]` associated to `P`. -/
def condExpOp (P : RegularPartition Ω) : (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) where
  toFun F x := ((P.cellOf x).card : ℂ)⁻¹ * ∑ y ∈ P.cellOf x, F y
  map_add' F G := by ext x; simp [Finset.sum_add_distrib, mul_add]
  map_smul' c F := by ext x; simp [Finset.mul_sum, mul_left_comm]

lemma condExpOp_def (P : RegularPartition Ω) (F : Ω → ℂ) :
    condExpOp P F = fun x ↦ ((P.cellOf x).card : ℂ)⁻¹ * ∑ y ∈ P.cellOf x, F y := by rfl
@[simp, grind =] lemma condExpOp_apply (P : RegularPartition Ω) (F : Ω → ℂ) (x : Ω) :
    condExpOp P F x = ((P.cellOf x).card : ℂ)⁻¹ * ∑ y ∈ P.cellOf x, F y := by rfl

/-- Explicit cell-integral expansion
`P_j F(x) = ∑_{A ∈ P_j} (|P_j| ∫_A F dμ) · 1_A(x)` matching the paper's formula. -/
lemma condExpOp_eq_sum_indicator [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : RegularPartition Ω) (F : Ω → ℂ) (x : Ω) :
    condExpOp P F x =
      ∑ A ∈ P.cells,
        ((P.cells.card : ℂ) * ∫ y in (A : Set Ω), F y ∂(uniformMeasure Ω)) *
          indicatorFun A x := by
  rw [Finset.sum_eq_single (P.cellOf x)]
  · simp only [indicatorFun_apply, P.mem_cellOf x, ↓reduceIte, mul_one, setIntegral_uniformMeasure,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, condExpOp_apply, ← mul_assoc]
    congr 1
    have hreg : (P.cells.card : ℂ) * ((P.cellOf x).card : ℂ) = (Fintype.card Ω : ℂ) := by
      exact_mod_cast P.regular (P.cellOf x) (P.cellOf_mem x)
    have hcard : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hcell : ((P.cellOf x).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (P.cellOf_card_pos x).ne'
    rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hcard, ← hreg, mul_left_comm,
      inv_mul_cancel₀ hcell, mul_one]
  · intro A hA hAne
    have hxA : x ∉ A := fun hxA ↦ hAne (P.cellOf_eq_of_mem hA hxA).symm
    simp [indicatorFun_apply, hxA]
  · intro hmem; exact absurd (P.cellOf_mem x) hmem

lemma condExpOp_mem_partitionSpace (P : RegularPartition Ω) (F : Ω → ℂ) :
    condExpOp P F ∈ partitionSpace P := by
  rw [mem_partitionSpace_iff]; intro A hA x hx y hy
  simp only [condExpOp_apply, P.cellOf_eq_of_mem hA hx, P.cellOf_eq_of_mem hA hy]

lemma condExpOp_of_mem {P : RegularPartition Ω} {F : Ω → ℂ} (hF : F ∈ partitionSpace P) :
    condExpOp P F = F := by
  rw [mem_partitionSpace_iff] at hF; ext x
  rw [condExpOp_apply, Finset.sum_congr rfl fun y hy ↦
    hF (P.cellOf x) (P.cellOf_mem x) y hy x (P.mem_cellOf x), Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (P.cellOf_card_pos x).ne'), one_mul]

lemma condExpOp_idempotent (P : RegularPartition Ω) : condExpOp P ∘ₗ condExpOp P = condExpOp P :=
  LinearMap.ext fun F ↦ condExpOp_of_mem (condExpOp_mem_partitionSpace P F)
@[simp, grind =] lemma condExpOp_condExpOp (P : RegularPartition Ω) (F : Ω → ℂ) :
    condExpOp P (condExpOp P F) = condExpOp P F :=
  condExpOp_of_mem (condExpOp_mem_partitionSpace P F)

lemma condExpOp_selfAdjoint (P : RegularPartition Ω) (F G : Ω → ℂ) :
    l2Inner (condExpOp P F) G = l2Inner F (condExpOp P G) := by
  rw [l2Inner_def, l2Inner_def]; congr 1
  rw [← P.sum_biUnion_eq, ← P.sum_biUnion_eq]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hL : ∑ x ∈ A, condExpOp P F x * star (G x) =
      ((A.card : ℂ)⁻¹ * ∑ y ∈ A, F y) * ∑ x ∈ A, star (G x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [condExpOp_apply, P.cellOf_eq_of_mem hA hx]
  have hR : ∑ x ∈ A, F x * star (condExpOp P G x) =
      ((A.card : ℂ)⁻¹ * ∑ x ∈ A, F x) * ∑ y ∈ A, star (G y) := by
    rw [mul_comm ((A.card : ℂ)⁻¹), mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [condExpOp_apply, P.cellOf_eq_of_mem hA hx, star_mul', star_inv₀, star_natCast, star_sum,
      mul_comm ((A.card : ℂ)⁻¹)]
  rw [hL, hR]

lemma l2Inner_sub_condExpOp_eq_zero {P : RegularPartition Ω} {G : Ω → ℂ}
    (hG : G ∈ partitionSpace P) (F : Ω → ℂ) : l2Inner (F - condExpOp P F) G = 0 := by
  rw [l2Inner_sub_left, condExpOp_selfAdjoint, condExpOp_of_mem hG, sub_self]

private lemma l2Norm_sq_pythag_condExpOp (P : RegularPartition Ω) (F : Ω → ℂ) :
    l2Norm F ^ 2 = l2Norm (F - condExpOp P F) ^ 2 + l2Norm (condExpOp P F) ^ 2 := by
  have horth : l2Inner (F - condExpOp P F) (condExpOp P F) = 0 :=
    l2Inner_sub_condExpOp_eq_zero (condExpOp_mem_partitionSpace P F) F
  have horth' : l2Inner (condExpOp P F) (F - condExpOp P F) = 0 := by
    rw [← l2Inner_conj_symm, horth, star_zero]
  have hpyth : l2Inner F F = l2Inner (F - condExpOp P F) (F - condExpOp P F) +
      l2Inner (condExpOp P F) (condExpOp P F) := by
    conv_lhs => rw [show F = (F - condExpOp P F) + condExpOp P F by abel]
    rw [l2Inner_add_left, l2Inner_add_right, l2Inner_add_right, horth, horth']; ring
  have hre := congrArg Complex.re hpyth
  simp only [l2Inner_self_eq_l2Norm_sq, Complex.add_re, Complex.ofReal_re] at hre
  exact hre

lemma l2Norm_condExpOp_le (P : RegularPartition Ω) (F : Ω → ℂ) :
    l2Norm (condExpOp P F) ≤ l2Norm F := by
  nlinarith [l2Norm_sq_pythag_condExpOp P F, l2Norm_nonneg (condExpOp P F), l2Norm_nonneg F]

lemma l2Norm_sub_condExpOp_le (P : RegularPartition Ω) (F : Ω → ℂ) :
    l2Norm (F - condExpOp P F) ≤ l2Norm F := by
  nlinarith [l2Norm_sq_pythag_condExpOp P F, l2Norm_nonneg (F - condExpOp P F), l2Norm_nonneg F]

lemma unifNorm_condExpOp_le (P : RegularPartition Ω) (F : Ω → ℂ) :
    unifNorm (condExpOp P F) ≤ unifNorm F := by
  rw [unifNorm_le_iff (unifNorm_nonneg F)]; intro x
  rw [condExpOp_apply, norm_mul, norm_inv, Complex.norm_natCast]
  calc ((P.cellOf x).card : ℝ)⁻¹ * ‖∑ y ∈ P.cellOf x, F y‖
      ≤ ((P.cellOf x).card : ℝ)⁻¹ * ∑ y ∈ P.cellOf x, ‖F y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ((P.cellOf x).card : ℝ)⁻¹ * ∑ _y ∈ P.cellOf x, unifNorm F :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ norm_apply_le_unifNorm F y)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = unifNorm F := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (P.cellOf_card_pos x).ne'), one_mul]

/-- The diagonal of the reproducing kernel of `partitionSpace P` equals `|P.cells|`. -/
lemma l2Inner_condExpOp_delta [Nonempty Ω] (P : RegularPartition Ω) (u : Ω) :
    l2Inner (condExpOp P (deltaVec u)) (deltaVec u) = (P.cells.card : ℂ) := by
  rw [l2Inner_deltaVec, condExpOp_apply]
  have hsum : ∑ y ∈ P.cellOf u, deltaVec u y = (Fintype.card Ω : ℂ) := by
    rw [Finset.sum_eq_single u]
    · simp [deltaVec_apply]
    · intro y _ hyu; simp [deltaVec_apply, hyu]
    · intro hu; exact absurd (P.mem_cellOf u) hu
  have hreg : (P.cells.card : ℂ) * ((P.cellOf u).card : ℂ) = (Fintype.card Ω : ℂ) := by
    exact_mod_cast P.regular (P.cellOf u) (P.cellOf_mem u)
  rw [hsum, ← hreg, mul_comm (P.cells.card : ℂ), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (P.cellOf_card_pos u).ne'), one_mul]

end NormsAndCondExp

/-! ### 3. Commuting Regular Partitions and Joint Orthogonal Decomposition -/

section JointDecomposition
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The sum `V = H_1 + ⋯ + H_K` of the cell-constant subspaces associated to `P`. -/
def sumPartitionSpace {K : ℕ} (P : Fin K → RegularPartition Ω) : Submodule ℂ (Ω → ℂ) :=
  ⨆ j : Fin K, partitionSpace (P j)
lemma sumPartitionSpace_def {K : ℕ} (P : Fin K → RegularPartition Ω) :
    sumPartitionSpace P = ⨆ j : Fin K, partitionSpace (P j) := by rfl
lemma partitionSpace_le_sumPartitionSpace {K : ℕ} (P : Fin K → RegularPartition Ω) (j : Fin K) :
    partitionSpace (P j) ≤ sumPartitionSpace P := le_iSup (fun i ↦ partitionSpace (P i)) j

/-- The averaged conditional expectation operator `S = K⁻¹ ∑_{j=1}^K P_j`. -/
def avgCondExpOp {K : ℕ} (P : Fin K → RegularPartition Ω) : (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
  ((K : ℂ)⁻¹) • ∑ j : Fin K, condExpOp (P j)
lemma avgCondExpOp_def {K : ℕ} (P : Fin K → RegularPartition Ω) :
    avgCondExpOp P = ((K : ℂ)⁻¹) • ∑ j : Fin K, condExpOp (P j) := by rfl
@[simp, grind =] lemma avgCondExpOp_apply {K : ℕ} (P : Fin K → RegularPartition Ω) (F : Ω → ℂ) :
    avgCondExpOp P F = ((K : ℂ)⁻¹) • ∑ j : Fin K, condExpOp (P j) F := by simp [avgCondExpOp_def]

/-- The maximum number of cells `r = max_{1 ≤ j ≤ K} |P_j|` across the partitions. -/
def maxPartitionCard {K : ℕ} (P : Fin K → RegularPartition Ω) : ℕ :=
  Finset.univ.sup fun j : Fin K ↦ (P j).cells.card
lemma maxPartitionCard_def {K : ℕ} (P : Fin K → RegularPartition Ω) :
    maxPartitionCard P = Finset.univ.sup fun j : Fin K ↦ (P j).cells.card := by rfl
lemma card_cells_le_maxPartitionCard {K : ℕ} (P : Fin K → RegularPartition Ω) (j : Fin K) :
    (P j).cells.card ≤ maxPartitionCard P :=
  Finset.le_sup (f := fun i : Fin K ↦ (P i).cells.card) (Finset.mem_univ j)

/-- The Hamming weight `|ω|_1` of a binary tuple `ω : Fin K → Bool`. -/
def binWeight {K : ℕ} (ω : Fin K → Bool) : ℕ := (Finset.univ.filter fun j ↦ ω j = true).card
lemma binWeight_def {K : ℕ} (ω : Fin K → Bool) :
    binWeight ω = (Finset.univ.filter fun j ↦ ω j = true).card := by rfl
lemma binWeight_le {K : ℕ} (ω : Fin K → Bool) : binWeight ω ≤ K :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin K)

lemma binWeight_pos_of_ne_false {K : ℕ} {ω : Fin K → Bool} (hω : ω ≠ fun _ ↦ false) :
    1 ≤ binWeight ω := by
  have hex : ∃ j : Fin K, ω j = true := by
    by_contra hall; push Not at hall
    exact hω (funext fun j ↦ by cases h : ω j <;> [rfl; exact absurd h (hall j)])
  obtain ⟨j, hj⟩ := hex
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

lemma binWeight_eq_zero_iff {K : ℕ} (ω : Fin K → Bool) :
    binWeight ω = 0 ↔ ω = fun _ ↦ false :=
  ⟨fun h ↦ by by_contra hne; have := binWeight_pos_of_ne_false hne; omega,
   fun h ↦ by subst h; simp [binWeight_def]⟩

private def projFactor {K : ℕ} (P : Fin K → RegularPartition Ω) (ω : Fin K → Bool) (j : Fin K) :
    Module.End ℂ (Ω → ℂ) :=
  if ω j then condExpOp (P j) else LinearMap.id - condExpOp (P j)
private def jointProjList {K : ℕ} (P : Fin K → RegularPartition Ω) (ω : Fin K → Bool)
    (l : List (Fin K)) : Module.End ℂ (Ω → ℂ) := (l.map (projFactor P ω)).prod

/-- The joint orthogonal projection `Π_ω = ∏_{j=1}^K (ω_j P_j + (1 - ω_j)(I - P_j))`. -/
def jointProj {K : ℕ} (P : Fin K → RegularPartition Ω) (ω : Fin K → Bool) :
    (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
  ((List.finRange K).map fun j ↦
    if ω j then condExpOp (P j) else LinearMap.id - condExpOp (P j)).prod
lemma jointProj_def {K : ℕ} (P : Fin K → RegularPartition Ω) (ω : Fin K → Bool) :
    jointProj P ω = ((List.finRange K).map fun j ↦
      if ω j then condExpOp (P j) else LinearMap.id - condExpOp (P j)).prod := by rfl

/-- The orthogonal projection `P_V = ∑_{ω ≠ 0} Π_ω` onto `sumPartitionSpace P`. -/
def projSumSpace {K : ℕ} (P : Fin K → RegularPartition Ω) : (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
  ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Bool ↦ ω ≠ fun _ ↦ false), jointProj P ω
lemma projSumSpace_def {K : ℕ} (P : Fin K → RegularPartition Ω) :
    projSumSpace P =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Bool ↦ ω ≠ fun _ ↦ false),
        jointProj P ω := by rfl

private lemma projFactor_comm {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    (ω₁ ω₂ : Fin K → Bool) (i j : Fin K) :
    Commute (projFactor P ω₁ i) (projFactor P ω₂ j) := by
  have hij : condExpOp (P i) * condExpOp (P j) = condExpOp (P j) * condExpOp (P i) := hcomm i j
  dsimp only [Commute, SemiconjBy, projFactor]
  change (if ω₁ i then condExpOp (P i) else 1 - condExpOp (P i)) *
      (if ω₂ j then condExpOp (P j) else 1 - condExpOp (P j)) =
    (if ω₂ j then condExpOp (P j) else 1 - condExpOp (P j)) *
      (if ω₁ i then condExpOp (P i) else 1 - condExpOp (P i))
  cases ω₁ i <;> cases ω₂ j <;>
    simp only [Bool.false_eq_true, ↓reduceIte, sub_mul, mul_sub, one_mul, mul_one, hij]
  abel

private lemma projFactor_mul_self {K : ℕ} (P : Fin K → RegularPartition Ω)
    (ω : Fin K → Bool) (j : Fin K) :
    projFactor P ω j * projFactor P ω j = projFactor P ω j := by
  have hidem : condExpOp (P j) * condExpOp (P j) = condExpOp (P j) := condExpOp_idempotent (P j)
  dsimp only [projFactor]
  change (if ω j then condExpOp (P j) else 1 - condExpOp (P j)) *
      (if ω j then condExpOp (P j) else 1 - condExpOp (P j)) =
    if ω j then condExpOp (P j) else 1 - condExpOp (P j)
  cases ω j <;> simp [sub_mul, mul_sub, hidem]

private lemma projFactor_mul_eq_zero {K : ℕ} (P : Fin K → RegularPartition Ω)
    {ω₁ ω₂ : Fin K → Bool} {j : Fin K} (hne : ω₁ j ≠ ω₂ j) :
    projFactor P ω₁ j * projFactor P ω₂ j = 0 := by
  have hidem : condExpOp (P j) * condExpOp (P j) = condExpOp (P j) := condExpOp_idempotent (P j)
  dsimp only [projFactor]
  change (if ω₁ j then condExpOp (P j) else 1 - condExpOp (P j)) *
      (if ω₂ j then condExpOp (P j) else 1 - condExpOp (P j)) = 0
  cases h1 : ω₁ j <;> cases h2 : ω₂ j
  · exact absurd (h1.trans h2.symm) hne
  · simp [sub_mul, hidem]
  · simp [mul_sub, hidem]
  · exact absurd (h1.trans h2.symm) hne

private lemma projFactor_selfAdjoint {K : ℕ} (P : Fin K → RegularPartition Ω)
    (ω : Fin K → Bool) (j : Fin K) (F G : Ω → ℂ) :
    l2Inner (projFactor P ω j F) G = l2Inner F (projFactor P ω j G) := by
  dsimp only [projFactor]
  cases ω j
  · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply, LinearMap.id_apply,
      l2Inner_sub_left, l2Inner_sub_right, condExpOp_selfAdjoint]
  · simp only [↓reduceIte, condExpOp_selfAdjoint]

private lemma condExpOp_mul_projFactor {K : ℕ} (P : Fin K → RegularPartition Ω)
    (ω : Fin K → Bool) (j : Fin K) :
    condExpOp (P j) * projFactor P ω j = if ω j then projFactor P ω j else 0 := by
  have hidem : condExpOp (P j) * condExpOp (P j) = condExpOp (P j) := condExpOp_idempotent (P j)
  dsimp only [projFactor]
  change condExpOp (P j) * (if ω j then condExpOp (P j) else 1 - condExpOp (P j)) =
    if ω j then (if ω j then condExpOp (P j) else 1 - condExpOp (P j)) else 0
  cases ω j <;> simp [mul_sub, hidem]

private lemma jointProjList_mul_self {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (ω : Fin K → Bool) (l : List (Fin K)) :
    jointProjList P ω l * jointProjList P ω l = jointProjList P ω l := by
  induction l with
  | nil => simp [jointProjList]
  | cons a ls ih =>
    simp only [jointProjList, List.map_cons, List.prod_cons] at ih ⊢
    have hca : Commute (projFactor P ω a) (ls.map (projFactor P ω)).prod :=
      Commute.list_prod_right _ _ fun _ hx ↦ by
        rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; exact projFactor_comm P hcomm ω ω a b
    calc (projFactor P ω a * (ls.map (projFactor P ω)).prod) *
          (projFactor P ω a * (ls.map (projFactor P ω)).prod)
        = (projFactor P ω a * projFactor P ω a) *
            ((ls.map (projFactor P ω)).prod * (ls.map (projFactor P ω)).prod) := by
          simp only [mul_assoc, ← mul_assoc (ls.map (projFactor P ω)).prod, ← hca.eq]
      _ = projFactor P ω a * (ls.map (projFactor P ω)).prod := by rw [projFactor_mul_self, ih]

private lemma jointProjList_selfAdjoint {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    (ω : Fin K → Bool) (l : List (Fin K)) (F G : Ω → ℂ) :
    l2Inner (jointProjList P ω l F) G = l2Inner F (jointProjList P ω l G) := by
  induction l generalizing F G with
  | nil => simp [jointProjList]
  | cons a ls ih =>
    have hca : Commute (projFactor P ω a) (jointProjList P ω ls) :=
      Commute.list_prod_right _ _ fun _ hx ↦ by
        rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; exact projFactor_comm P hcomm ω ω a b
    change l2Inner ((projFactor P ω a * jointProjList P ω ls) F) G =
      l2Inner F ((projFactor P ω a * jointProjList P ω ls) G)
    rw [mul_apply_eq_comp, projFactor_selfAdjoint, ih, ← mul_apply_eq_comp, ← hca.eq]

private lemma jointProjList_mul_eq_zero {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    {ω₁ ω₂ : Fin K → Bool} (l : List (Fin K)) (h : ∃ j ∈ l, ω₁ j ≠ ω₂ j) :
    jointProjList P ω₁ l * jointProjList P ω₂ l = 0 := by
  induction l with
  | nil => rcases h with ⟨_, hj, _⟩; exact absurd hj List.not_mem_nil
  | cons a ls ih =>
    have hca : Commute (jointProjList P ω₁ ls) (projFactor P ω₂ a) :=
      Commute.list_prod_left _ _ fun _ hx ↦ by
        rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; exact projFactor_comm P hcomm ω₁ ω₂ b a
    have hfact : jointProjList P ω₁ (a :: ls) * jointProjList P ω₂ (a :: ls) =
        (projFactor P ω₁ a * projFactor P ω₂ a) *
          (jointProjList P ω₁ ls * jointProjList P ω₂ ls) := by
      simp only [jointProjList, List.map_cons, List.prod_cons] at hca ⊢
      simp only [mul_assoc, ← mul_assoc (ls.map (projFactor P ω₁)).prod, hca.eq]
    rw [hfact]; rcases h with ⟨j, hj, hne⟩
    rcases List.mem_cons.mp hj with rfl | hjls
    · rw [projFactor_mul_eq_zero P hne, zero_mul]
    · rw [ih ⟨j, hjls, hne⟩, mul_zero]

private lemma condExpOp_mul_jointProjList {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    (ω : Fin K → Bool) {j : Fin K} (l : List (Fin K)) (hj : j ∈ l) :
    condExpOp (P j) * jointProjList P ω l = if ω j then jointProjList P ω l else 0 := by
  induction l with
  | nil => exact absurd hj List.not_mem_nil
  | cons a ls ih =>
    simp only [jointProjList, List.map_cons, List.prod_cons] at ih ⊢
    rcases List.mem_cons.mp hj with rfl | hjls
    · rw [← mul_assoc, condExpOp_mul_projFactor]; cases ω j <;> simp
    · have hcomm_ja : condExpOp (P j) * projFactor P ω a = projFactor P ω a * condExpOp (P j) := by
        simpa [Commute, SemiconjBy, projFactor] using projFactor_comm P hcomm (fun _ ↦ true) ω j a
      rw [← mul_assoc, hcomm_ja, mul_assoc, ih hjls]; cases ω j <;> simp

/-- Under commutativity, each joint projection `jointProj P ω` is idempotent. -/
lemma jointProj_idempotent {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (ω : Fin K → Bool) :
    jointProj P ω ∘ₗ jointProj P ω = jointProj P ω :=
  jointProjList_mul_self P hcomm ω (List.finRange K)

/-- Under commutativity, each joint projection `jointProj P ω` is self-adjoint for `l2Inner`. -/
lemma jointProj_selfAdjoint {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (ω : Fin K → Bool) (F G : Ω → ℂ) :
    l2Inner (jointProj P ω F) G = l2Inner F (jointProj P ω G) :=
  jointProjList_selfAdjoint P hcomm ω (List.finRange K) F G

/-- Under commutativity, distinct joint projections are mutually orthogonal (`Π_ω Π_{ω'} = 0`). -/
lemma jointProj_mul_eq_zero {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) {ω₁ ω₂ : Fin K → Bool} (hne : ω₁ ≠ ω₂) :
    jointProj P ω₁ ∘ₗ jointProj P ω₂ = 0 := by
  have hex : ∃ j : Fin K, ω₁ j ≠ ω₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨j, hj⟩
  exact jointProjList_mul_eq_zero P hcomm (List.finRange K) ⟨j, List.mem_finRange j, hj⟩

/-- Resolution of the identity: the joint projections sum to the identity operator. -/
lemma sum_jointProj {K : ℕ} (P : Fin K → RegularPartition Ω) :
    ∑ ω : Fin K → Bool, jointProj P ω = LinearMap.id := by
  induction K with
  | zero =>
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp [jointProj_def]; rfl
    · intro ω _ hne; exact absurd (Subsingleton.elim ω _) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ K ih =>
    have hsplit : ∀ (f : (Fin (K + 1) → Bool) → Module.End ℂ (Ω → ℂ)),
        ∑ ω : Fin (K + 1) → Bool, f ω =
          ∑ b : Bool, ∑ ω' : Fin K → Bool, f (Fin.cons b ω') := fun f ↦ by
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (Fin.consEquiv fun _ ↦ Bool)]; rfl
    change ∑ ω : Fin (K + 1) → Bool, jointProj P ω = 1
    rw [hsplit]
    have hstep : ∀ (b : Bool) (ω' : Fin K → Bool),
        jointProj P (Fin.cons b ω') =
          (if b then condExpOp (P 0) else 1 - condExpOp (P 0)) *
            jointProj (P ∘ Fin.succ) ω' := fun b ω' ↦ by
      simp only [jointProj_def, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
        Fin.cons_zero, Function.comp_def, Fin.cons_succ]; rfl
    simp_rw [hstep, ← Finset.mul_sum, ih (P ∘ Fin.succ)]
    change ∑ b : Bool, (if b then condExpOp (P 0) else 1 - condExpOp (P 0)) * 1 = 1
    simp

/-- Under commutativity, `P_j ∘ Π_ω = ω_j Π_ω`. -/
lemma condExpOp_comp_jointProj {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (j : Fin K) (ω : Fin K → Bool) :
    condExpOp (P j) ∘ₗ jointProj P ω = if ω j then jointProj P ω else 0 :=
  condExpOp_mul_jointProjList P hcomm ω (List.finRange K) (List.mem_finRange j)

/-- Under commutativity, each `P_j` decomposes as the sum of `Π_ω` over `ω_j = true`. -/
lemma condExpOp_eq_sum_jointProj {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (j : Fin K) :
    condExpOp (P j) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Bool ↦ ω j = true), jointProj P ω := by
  calc condExpOp (P j)
      = condExpOp (P j) * 1 := (mul_one _).symm
    _ = condExpOp (P j) * ∑ ω : Fin K → Bool, jointProj P ω := by rw [sum_jointProj]; rfl
    _ = ∑ ω : Fin K → Bool, condExpOp (P j) * jointProj P ω := Finset.mul_sum ..
    _ = ∑ ω : Fin K → Bool, if ω j = true then jointProj P ω else 0 :=
        Finset.sum_congr rfl fun ω _ ↦ condExpOp_comp_jointProj P hcomm j ω
    _ = ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Bool ↦ ω j = true), jointProj P ω := by
        rw [Finset.sum_filter]

/-- Under commutativity, `S = K⁻¹ ∑_j P_j` diagonalizes with eigenvalues `|ω|_1 / K`. -/
lemma avgCondExpOp_eq_sum_jointProj {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) :
    avgCondExpOp P =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Bool ↦ ω ≠ fun _ ↦ false),
        ((binWeight ω : ℝ) / (K : ℝ)) • jointProj P ω := by
  have hsum : ∑ j : Fin K, condExpOp (P j) =
      ∑ ω : Fin K → Bool, (binWeight ω : ℂ) • jointProj P ω := by
    calc ∑ j : Fin K, condExpOp (P j)
        = ∑ j : Fin K, ∑ ω : Fin K → Bool, if ω j = true then jointProj P ω else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [condExpOp_eq_sum_jointProj P hcomm j, Finset.sum_filter]
      _ = ∑ ω : Fin K → Bool, ∑ j : Fin K, if ω j = true then jointProj P ω else 0 :=
          Finset.sum_comm
      _ = ∑ ω : Fin K → Bool, (binWeight ω : ℂ) • jointProj P ω :=
          Finset.sum_congr rfl fun ω _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, binWeight_def]
  rw [avgCondExpOp_def, hsum, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω = fun _ ↦ false
  · subst hω; simp [binWeight_eq_zero_iff]
  · simp only [ne_eq, hω, not_false_eq_true, ↓reduceIte, smul_smul]
    refine LinearMap.ext fun F ↦ funext fun x ↦ ?_
    simp only [LinearMap.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, div_eq_inv_mul]

/-- Under commutativity, `projSumSpace P F` lies in `sumPartitionSpace P`. -/
lemma projSumSpace_mem {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (F : Ω → ℂ) :
    projSumSpace P F ∈ sumPartitionSpace P := by
  rw [projSumSpace_def, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun ω hω ↦ ?_
  obtain ⟨j, hj⟩ := Finset.card_pos.mp
    (Nat.succ_le_iff.mp (binWeight_pos_of_ne_false (Finset.mem_filter.mp hω).2))
  have hfix : condExpOp (P j) (jointProj P ω F) = jointProj P ω F := by
    simpa [(Finset.mem_filter.mp hj).2] using
      LinearMap.congr_fun (condExpOp_comp_jointProj P hcomm j ω) F
  rw [← hfix]
  exact partitionSpace_le_sumPartitionSpace P j (condExpOp_mem_partitionSpace (P j) _)

/-- Under commutativity, `projSumSpace P` fixes every element of `sumPartitionSpace P`. -/
lemma projSumSpace_of_mem {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) {F : Ω → ℂ} (hF : F ∈ sumPartitionSpace P) :
    projSumSpace P F = F := by
  have hle : sumPartitionSpace P ≤ LinearMap.eqLocus (projSumSpace P) LinearMap.id := by
    rw [sumPartitionSpace_def]
    refine iSup_le fun j G hG ↦ ?_
    change projSumSpace P G = G
    have hzero : jointProj P (fun _ ↦ false) G = 0 := by
      have hcomm_j : Commute (condExpOp (P j)) (jointProj P (fun _ ↦ false)) :=
        Commute.list_prod_right _ _ fun _ hx ↦ by
          rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
          simpa [Commute, SemiconjBy, projFactor] using
            projFactor_comm P hcomm (fun _ ↦ true) (fun _ ↦ false) j b
      have hcomp := condExpOp_comp_jointProj P hcomm j (fun _ ↦ false)
      simp only [Bool.false_eq_true, ↓reduceIte] at hcomp
      calc jointProj P (fun _ ↦ false) G
          = (jointProj P (fun _ ↦ false) ∘ₗ condExpOp (P j)) G := by
            rw [LinearMap.comp_apply, condExpOp_of_mem hG]
        _ = (condExpOp (P j) ∘ₗ jointProj P (fun _ ↦ false)) G :=
            LinearMap.congr_fun hcomm_j.eq.symm G
        _ = 0 := by rw [hcomp]; rfl
    have hsum := LinearMap.congr_fun (sum_jointProj P) G
    rw [LinearMap.id_apply, LinearMap.sum_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin K ↦ false)), hzero, zero_add] at hsum
    have hfilt : (Finset.univ.filter fun ω : Fin K → Bool ↦ ω ≠ fun _ ↦ false) =
        Finset.univ.erase (fun _ : Fin K ↦ false) := by ext ω; simp [and_comm]
    rw [projSumSpace_def, LinearMap.sum_apply, hfilt, hsum]
  exact hle hF

lemma projSumSpace_idempotent {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) :
    projSumSpace P ∘ₗ projSumSpace P = projSumSpace P :=
  LinearMap.ext fun F ↦ projSumSpace_of_mem P hcomm (projSumSpace_mem P hcomm F)

lemma projSumSpace_selfAdjoint {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (F G : Ω → ℂ) :
    l2Inner (projSumSpace P F) G = l2Inner F (projSumSpace P G) := by
  simp only [projSumSpace_def, LinearMap.sum_apply, l2Inner_sum_left, l2Inner_sum_right]
  exact Finset.sum_congr rfl fun ω _ ↦ jointProj_selfAdjoint P hcomm ω F G

lemma l2Norm_avgCondExpOp_le {K : ℕ} (P : Fin K → RegularPartition Ω) (F : Ω → ℂ) :
    l2Norm (avgCondExpOp P F) ≤ l2Norm F := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [l2Norm_nonneg]
  · rw [avgCondExpOp_apply, l2Norm_smul, norm_inv, Complex.norm_natCast]
    calc (K : ℝ)⁻¹ * l2Norm (∑ j : Fin K, condExpOp (P j) F)
        ≤ (K : ℝ)⁻¹ * ∑ j : Fin K, l2Norm (condExpOp (P j) F) :=
          mul_le_mul_of_nonneg_left (l2Norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (K : ℝ)⁻¹ * ∑ _j : Fin K, l2Norm F :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ l2Norm_condExpOp_le (P j) F)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = l2Norm F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul]

lemma unifNorm_avgCondExpOp_le {K : ℕ} (P : Fin K → RegularPartition Ω) (F : Ω → ℂ) :
    unifNorm (avgCondExpOp P F) ≤ unifNorm F := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [unifNorm_nonneg]
  · rw [unifNorm_le_iff (unifNorm_nonneg F)]; intro x
    rw [avgCondExpOp_apply, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast,
      Finset.sum_apply]
    calc (K : ℝ)⁻¹ * ‖∑ j : Fin K, condExpOp (P j) F x‖
        ≤ (K : ℝ)⁻¹ * ∑ j : Fin K, ‖condExpOp (P j) F x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (K : ℝ)⁻¹ * ∑ _j : Fin K, unifNorm F :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            (norm_apply_le_unifNorm _ x).trans (unifNorm_condExpOp_le (P j) F))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = unifNorm F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul]

lemma avgCondExpOp_mem_sumPartitionSpace {K : ℕ} (P : Fin K → RegularPartition Ω) (F : Ω → ℂ) :
    avgCondExpOp P F ∈ sumPartitionSpace P := by
  rw [avgCondExpOp_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
    partitionSpace_le_sumPartitionSpace P j (condExpOp_mem_partitionSpace (P j) F))

private lemma avgCondExpOp_pow_succ_eq_sum {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (n : ℕ) :
    (avgCondExpOp P) ^ (n + 1) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Bool ↦ ω ≠ fun _ ↦ false),
        (((binWeight ω : ℝ) / (K : ℝ)) ^ (n + 1)) • jointProj P ω := by
  induction n with
  | zero => simpa only [zero_add, pow_one] using avgCondExpOp_eq_sum_jointProj P hcomm
  | succ m ih =>
    rw [pow_succ, ih, avgCondExpOp_eq_sum_jointProj P hcomm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single ω]
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, pow_succ]
      exact congrArg _ (jointProj_idempotent P hcomm ω)
    · intro ω' _ hne
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        show jointProj P ω * jointProj P ω' = 0 from jointProj_mul_eq_zero P hcomm hne.symm,
        smul_zero, smul_zero]
    · intro hmem; exact absurd hω hmem

/-- Functional calculus for `S` on `sumPartitionSpace P`: for every real polynomial `U` and
`F ∈ V`, `U(S) F = ∑_{ω ≠ 0} U(|ω|_1 / K) Π_ω F`. -/
lemma aeval_avgCondExpOp_apply {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    (U : Polynomial ℝ) {F : Ω → ℂ} (hF : F ∈ sumPartitionSpace P) :
    Polynomial.aeval (avgCondExpOp P) U F =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Bool ↦ ω ≠ fun _ ↦ false),
        (U.eval ((binWeight ω : ℝ) / (K : ℝ))) • jointProj P ω F := by
  induction U using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul,
      Finset.sum_add_distrib, ihp, ihq]
  | monomial n a =>
    rcases n with _ | m
    · simp only [Polynomial.monomial_zero_left, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
        Polynomial.eval_C, ← Finset.smul_sum]
      rw [← LinearMap.sum_apply, ← projSumSpace_def, projSumSpace_of_mem P hcomm hF]
    · simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, LinearMap.smul_apply, avgCondExpOp_pow_succ_eq_sum P hcomm m, LinearMap.sum_apply,
        Polynomial.eval_monomial, Finset.smul_sum, smul_smul]

end JointDecomposition

/-! ### 4. Annihilating Polynomial -/

section AnnihilatingPolynomial

/-- The central binomial constant `M_K = C(2K, K)`. -/
def centralBinomConst (K : ℕ) : ℕ := Nat.choose (2 * K) K
lemma centralBinomConst_def (K : ℕ) : centralBinomConst K = Nat.choose (2 * K) K := by rfl
lemma centralBinomConst_pos (K : ℕ) : 0 < centralBinomConst K := Nat.choose_pos (by omega)

/-- The central binomial bound `M_K = C(2K, K) ≤ 4^K`. -/
lemma centralBinomConst_le_four_pow (K : ℕ) : (centralBinomConst K : ℝ) ≤ (4 : ℝ) ^ K := by
  have hnat : centralBinomConst K ≤ 4 ^ K := by
    rw [centralBinomConst_def]
    calc Nat.choose (2 * K) K
        ≤ ∑ i ∈ Finset.range (2 * K + 1), Nat.choose (2 * K) i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (2 * K) := Nat.sum_range_choose (2 * K)
      _ = 4 ^ K := by rw [pow_mul]; norm_num
  exact_mod_cast hnat

/-- The perturbation constant `C_K = 2^{K+1} M_K`. -/
def polyPerturbConst (K : ℕ) : ℕ := 2 ^ (K + 1) * centralBinomConst K
lemma polyPerturbConst_def (K : ℕ) :
    polyPerturbConst K = 2 ^ (K + 1) * centralBinomConst K := by rfl
lemma polyPerturbConst_pos (K : ℕ) : 0 < polyPerturbConst K :=
  Nat.mul_pos (pow_pos (by decide) _) (centralBinomConst_pos K)

/-- The annihilating polynomial `h_K(z) = ∏_{j=1}^K (1 - (K / j) z)`. -/
def annihPoly (K : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc 1 K, (1 - Polynomial.C ((K : ℝ) / (j : ℝ)) * Polynomial.X)
lemma annihPoly_def (K : ℕ) :
    annihPoly K =
      ∏ j ∈ Finset.Icc 1 K, (1 - Polynomial.C ((K : ℝ) / (j : ℝ)) * Polynomial.X) := by rfl

/-- The quotient polynomial `Q_K(z) = ∑_{j=0}^{K-1} (-b_{j+1}) z^j` satisfying
`1 - h_K(z) = z Q_K(z)`. -/
def quotPoly (K : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range K, Polynomial.C (-(annihPoly K).coeff (j + 1)) * Polynomial.X ^ j
lemma quotPoly_def (K : ℕ) :
    quotPoly K = ∑ j ∈ Finset.range K, Polynomial.C (-(annihPoly K).coeff (j + 1)) *
      Polynomial.X ^ j := by rfl

lemma annihPoly_natDegree_le (K : ℕ) : (annihPoly K).natDegree ≤ K := by
  rw [annihPoly_def]
  have hterm : ∀ j : ℕ, (1 - Polynomial.C ((K : ℝ) / (j : ℝ)) * Polynomial.X).natDegree ≤ 1 :=
    fun j ↦ by
      have h1 : (Polynomial.C ((K : ℝ) / (j : ℝ)) * Polynomial.X).natDegree ≤
          (Polynomial.C ((K : ℝ) / (j : ℝ))).natDegree + Polynomial.X.natDegree :=
        Polynomial.natDegree_mul_le
      have h2 : (Polynomial.C ((K : ℝ) / (j : ℝ)) * Polynomial.X).natDegree ≤ 1 := by
        simpa only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add] using h1
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) h2)
  have h1 : (∏ j ∈ Finset.Icc 1 K,
      (1 - Polynomial.C ((K : ℝ) / (j : ℝ)) * Polynomial.X)).natDegree ≤
      ∑ j ∈ Finset.Icc 1 K, (1 - Polynomial.C ((K : ℝ) / (j : ℝ)) * Polynomial.X).natDegree :=
    Polynomial.natDegree_prod_le _ _
  have h2 : ∑ j ∈ Finset.Icc 1 K,
      (1 - Polynomial.C ((K : ℝ) / (j : ℝ)) * Polynomial.X).natDegree ≤
      ∑ _j ∈ Finset.Icc 1 K, (1 : ℕ) :=
    Finset.sum_le_sum fun j _ ↦ hterm j
  simpa using h1.trans h2

lemma annihPoly_eval_zero (K : ℕ) : (annihPoly K).eval 0 = 1 := by
  simp [annihPoly_def, Polynomial.eval_prod]

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

lemma quotPoly_coeff {K j : ℕ} (hj : j < K) :
    (quotPoly K).coeff j = -(annihPoly K).coeff (j + 1) := by
  rw [quotPoly_def, coeff_finset_sum_poly]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem

/-- Algebraic factorization `1 - h_K(z) = z Q_K(z)`. -/
lemma one_sub_annihPoly_eq (K : ℕ) : 1 - annihPoly K = Polynomial.X * quotPoly K := by
  ext n; rcases n with _ | m
  · simp [Polynomial.coeff_zero_eq_eval_zero, annihPoly_eval_zero]
  · rw [Polynomial.coeff_sub, Polynomial.coeff_one,
      ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero m)), zero_sub, Polynomial.coeff_X_mul]
    by_cases hm : m < K
    · exact (quotPoly_coeff hm).symm
    · have hgt : (annihPoly K).natDegree < m + 1 :=
        lt_of_le_of_lt (annihPoly_natDegree_le K) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, neg_zero, quotPoly_def,
        coeff_finset_sum_poly]
      symm; refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      intro heq; have := Finset.mem_range.mp hi; omega

private lemma prod_one_sub_C_mul_X_coeff_sign (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∀ n : ℕ, 0 ≤ (-1 : ℝ) ^ n * (∏ i ∈ s, (1 - Polynomial.C (a i) * Polynomial.X)).coeff n := by
  induction s using Finset.induction_on with
  | empty => intro n; rcases n with _ | m <;> simp [Polynomial.coeff_one]
  | insert i s his ih =>
    intro n
    have ha_s : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert his, sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    rcases n with _ | m
    · simp only [Polynomial.coeff_X_mul_zero, mul_zero, sub_zero]; exact ih ha_s 0
    · rw [Polynomial.coeff_X_mul]
      have heq : (-1 : ℝ) ^ (m + 1) *
          ((∏ j ∈ s, (1 - Polynomial.C (a j) * Polynomial.X)).coeff (m + 1) -
            a i * (∏ j ∈ s, (1 - Polynomial.C (a j) * Polynomial.X)).coeff m) =
          (-1 : ℝ) ^ (m + 1) * (∏ j ∈ s, (1 - Polynomial.C (a j) * Polynomial.X)).coeff (m + 1) +
            a i * ((-1 : ℝ) ^ m * (∏ j ∈ s, (1 - Polynomial.C (a j) * Polynomial.X)).coeff m) := by
        rw [pow_succ]; ring
      rw [heq]; exact add_nonneg (ih ha_s (m + 1)) (mul_nonneg hai (ih ha_s m))

private lemma prod_Icc_eq_factorial (n : ℕ) : ∏ j ∈ Finset.Icc 1 n, j = n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private lemma choose_two_mul_mul_factorial (K : ℕ) :
    Nat.choose (2 * K) K * K.factorial = ∏ j ∈ Finset.Icc 1 K, (K + j) := by
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (2 * K)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Icc 1 K ∪ Finset.Icc (K + 1) (2 * K) = Finset.Icc 1 (2 * K) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hshift : ∏ j ∈ Finset.Icc 1 K, (K + j) = ∏ m ∈ Finset.Icc (K + 1) (2 * K), m :=
    Finset.prod_bij (fun j _ ↦ K + j)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega) (fun a _ b _ h ↦ by omega)
      (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm; exact ⟨m - K, Finset.mem_Icc.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  have hprod : K.factorial * ∏ j ∈ Finset.Icc 1 K, (K + j) = (2 * K).factorial := by
    rw [← prod_Icc_eq_factorial K, hshift, ← Finset.prod_union hdisj, hunion,
      prod_Icc_eq_factorial (2 * K)]
  have hch := Nat.choose_mul_factorial_mul_factorial (show K ≤ 2 * K by omega)
  rw [show 2 * K - K = K by omega] at hch
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos K) (by rw [hch, ← hprod, mul_comm])

/-- The $\ell^1$ norm of the coefficients of `annihPoly K` equals `M_K = C(2K, K)`. -/
lemma sum_abs_coeff_annihPoly (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), |(annihPoly K).coeff j| = (centralBinomConst K : ℝ) := by
  have hsign : ∀ j, |(annihPoly K).coeff j| = (annihPoly K).coeff j * (-1 : ℝ) ^ j := fun j ↦ by
    have hnn := prod_one_sub_C_mul_X_coeff_sign (Finset.Icc 1 K)
      (fun i ↦ (K : ℝ) / (i : ℝ))
      (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) j
    rw [← annihPoly_def] at hnn
    calc |(annihPoly K).coeff j|
        = |(-1 : ℝ) ^ j * (annihPoly K).coeff j| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ = (-1 : ℝ) ^ j * (annihPoly K).coeff j := abs_of_nonneg hnn
      _ = (annihPoly K).coeff j * (-1 : ℝ) ^ j := mul_comm _ _
  have heval : ∑ j ∈ Finset.range (K + 1), |(annihPoly K).coeff j| = (annihPoly K).eval (-1) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hsign j,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (annihPoly_natDegree_le K))]
  rw [heval, annihPoly_def, Polynomial.eval_prod]
  have hterm : ∀ j ∈ Finset.Icc 1 K,
      (1 - Polynomial.C ((K : ℝ) / (j : ℝ)) * Polynomial.X).eval (-1) =
        ((K + j : ℕ) : ℝ) / (j : ℝ) := fun j hj ↦ by
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_neg_one, sub_neg_eq_add, Nat.cast_add]
    field_simp [hj0]; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
  have hden : ∏ j ∈ Finset.Icc 1 K, (j : ℝ) = (K.factorial : ℝ) := by
    rw [← Nat.cast_prod, prod_Icc_eq_factorial]
  have hnum : ∏ j ∈ Finset.Icc 1 K, ((K + j : ℕ) : ℝ) =
      (centralBinomConst K : ℝ) * (K.factorial : ℝ) := by
    rw [← Nat.cast_prod, ← choose_two_mul_mul_factorial, Nat.cast_mul, centralBinomConst_def]
  rw [hnum, hden, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos K).ne')]

/-- The $\ell^1$ norm of the coefficients of `quotPoly K` is bounded by `M_K`. -/
lemma sum_abs_coeff_quotPoly_le (K : ℕ) :
    ∑ j ∈ Finset.range K, |(quotPoly K).coeff j| ≤ (centralBinomConst K : ℝ) := by
  have h1 : ∑ j ∈ Finset.range K, |(quotPoly K).coeff j| =
      ∑ j ∈ Finset.range K, |(annihPoly K).coeff (j + 1)| :=
    Finset.sum_congr rfl fun j hj ↦ by rw [quotPoly_coeff (Finset.mem_range.mp hj), abs_neg]
  have hsplit := Finset.sum_range_succ' (fun j ↦ |(annihPoly K).coeff j|) K
  rw [sum_abs_coeff_annihPoly] at hsplit; rw [h1]; linarith [abs_nonneg ((annihPoly K).coeff 0)]

/-- Annihilation property: for commuting regular partitions `P`, `h_K(S) F = 0` for every
`F ∈ sumPartitionSpace P`. -/
lemma aeval_annihPoly_avgCondExpOp_eq_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K : ℕ}
    (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    {F : Ω → ℂ} (hF : F ∈ sumPartitionSpace P) :
    Polynomial.aeval (avgCondExpOp P) (annihPoly K) F = 0 := by
  rw [aeval_avgCondExpOp_apply P hcomm (annihPoly K) hF]
  refine Finset.sum_eq_zero fun ω hω ↦ ?_
  have hlo : 1 ≤ binWeight ω := binWeight_pos_of_ne_false (Finset.mem_filter.mp hω).2
  have hhi : binWeight ω ≤ K := binWeight_le ω
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw0 : (binWeight ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heval : (annihPoly K).eval ((binWeight ω : ℝ) / (K : ℝ)) = 0 := by
    rw [annihPoly_def, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hlo, hhi⟩) ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp [hK0, hw0]; ring
  rw [heval, zero_smul]

end AnnihilatingPolynomial

/-! ### 5. Reproducing Kernel, Orthonormal Basis, and Nikolskii Inequality -/

section ReproducingKernelAndLeverage
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The reproducing kernel `K_V(x, y) = (P_V e_y)(x)` of `sumPartitionSpace P`. -/
def reproducingKernel {K : ℕ} (P : Fin K → RegularPartition Ω) (x y : Ω) : ℂ :=
  (projSumSpace P (deltaVec y)) x
lemma reproducingKernel_def {K : ℕ} (P : Fin K → RegularPartition Ω) (x y : Ω) :
    reproducingKernel P x y = (projSumSpace P (deltaVec y)) x := by rfl

/-- Energy domination: `⟨P_V F, F⟩ ≤ ∑_{j=1}^K ⟨P_j F, F⟩` for commuting partitions. -/
lemma l2Inner_projSumSpace_le_sum {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (F : Ω → ℂ) :
    (l2Inner (projSumSpace P F) F).re ≤ ∑ j : Fin K, (l2Inner (condExpOp (P j) F) F).re := by
  have hterm : ∀ ω : Fin K → Bool,
      (l2Inner (jointProj P ω F) F).re = l2Norm (jointProj P ω F) ^ 2 := fun ω ↦ by
    have h1 : l2Inner (jointProj P ω F) F = l2Inner (jointProj P ω F) (jointProj P ω F) := by
      conv_lhs => rw [← LinearMap.congr_fun (jointProj_idempotent P hcomm ω) F]
      exact jointProj_selfAdjoint P hcomm ω (jointProj P ω F) F
    rw [h1, l2Inner_self_eq_l2Norm_sq, Complex.ofReal_re]
  have hL : (l2Inner (projSumSpace P F) F).re =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Bool ↦ ω ≠ fun _ ↦ false),
        l2Norm (jointProj P ω F) ^ 2 := by
    rw [projSumSpace_def, LinearMap.sum_apply, l2Inner_sum_left, Complex.re_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ hterm ω
  have hR : ∑ j : Fin K, (l2Inner (condExpOp (P j) F) F).re =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Bool ↦ ω ≠ fun _ ↦ false),
        (binWeight ω : ℝ) * l2Norm (jointProj P ω F) ^ 2 := by
    calc ∑ j : Fin K, (l2Inner (condExpOp (P j) F) F).re
        = ∑ j : Fin K, ∑ ω : Fin K → Bool,
            if ω j = true then l2Norm (jointProj P ω F) ^ 2 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [condExpOp_eq_sum_jointProj P hcomm j, LinearMap.sum_apply, l2Inner_sum_left,
              Complex.re_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun ω _ ↦ by by_cases h : ω j = true <;> simp [h, hterm]
      _ = ∑ ω : Fin K → Bool, ∑ j : Fin K,
            if ω j = true then l2Norm (jointProj P ω F) ^ 2 else 0 := Finset.sum_comm
      _ = ∑ ω : Fin K → Bool, (binWeight ω : ℝ) * l2Norm (jointProj P ω F) ^ 2 :=
          Finset.sum_congr rfl fun ω _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, binWeight_def]
      _ = ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Bool ↦ ω ≠ fun _ ↦ false),
            (binWeight ω : ℝ) * l2Norm (jointProj P ω F) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hω : ω = fun _ ↦ false
          · subst hω; simp [binWeight_eq_zero_iff]
          · simp [hω]
  rw [hL, hR]
  refine Finset.sum_le_sum fun ω hω ↦ ?_
  have h1 : (1 : ℝ) ≤ (binWeight ω : ℝ) := by
    exact_mod_cast binWeight_pos_of_ne_false (Finset.mem_filter.mp hω).2
  nlinarith [sq_nonneg (l2Norm (jointProj P ω F))]

private lemma reproducingKernel_diag_eq_l2Norm_sq [Nonempty Ω] {K : ℕ}
    (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (x : Ω) :
    reproducingKernel P x x = ((l2Norm (projSumSpace P (deltaVec x)) ^ 2 : ℝ) : ℂ) := by
  have hidem : projSumSpace P (projSumSpace P (deltaVec x)) = projSumSpace P (deltaVec x) :=
    LinearMap.congr_fun (projSumSpace_idempotent P hcomm) (deltaVec x)
  rw [reproducingKernel_def, ← l2Inner_deltaVec (projSumSpace P (deltaVec x)) x, ← hidem,
    projSumSpace_selfAdjoint P hcomm, hidem, l2Inner_self_eq_l2Norm_sq]

lemma reproducingKernel_diag_nonneg [Nonempty Ω] {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (x : Ω) :
    0 ≤ (reproducingKernel P x x).re := by
  rw [reproducingKernel_diag_eq_l2Norm_sq P hcomm x, Complex.ofReal_re]; exact sq_nonneg _

lemma reproducingKernel_diag_im [Nonempty Ω] {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (x : Ω) :
    (reproducingKernel P x x).im = 0 := by
  rw [reproducingKernel_diag_eq_l2Norm_sq P hcomm x, Complex.ofReal_im]

/-- Diagonal reproducing-kernel bound: `K_V(x, x) ≤ K r` for every `x ∈ Ω`. -/
lemma reproducingKernel_diag_le [Nonempty Ω] {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) (x : Ω) :
    (reproducingKernel P x x).re ≤ (K : ℝ) * (maxPartitionCard P : ℝ) := by
  rw [reproducingKernel_def, ← l2Inner_deltaVec (projSumSpace P (deltaVec x)) x]
  calc (l2Inner (projSumSpace P (deltaVec x)) (deltaVec x)).re
      ≤ ∑ j : Fin K, (l2Inner (condExpOp (P j) (deltaVec x)) (deltaVec x)).re :=
        l2Inner_projSumSpace_le_sum P hcomm (deltaVec x)
    _ = ∑ j : Fin K, ((P j).cells.card : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [l2Inner_condExpOp_delta (P j) x, Complex.natCast_re]
    _ ≤ ∑ _j : Fin K, (maxPartitionCard P : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ Nat.cast_le.mpr (card_cells_le_maxPartitionCard P j)
    _ = (K : ℝ) * (maxPartitionCard P : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Existence of an `l2Inner`-orthonormal basis of `sumPartitionSpace P` whose pointwise squared
norms sum to the reproducing kernel diagonal `(reproducingKernel P x x).re`. -/
theorem exists_orthonormalBasis_sumPartitionSpace [Nonempty Ω] {K : ℕ}
    (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) :
    ∃ φ : Fin (Module.finrank ℂ (sumPartitionSpace P)) → (Ω → ℂ),
      (∀ a, φ a ∈ sumPartitionSpace P) ∧
      (∀ a b, l2Inner (φ a) (φ b) = if a = b then 1 else 0) ∧
      (∀ F ∈ sumPartitionSpace P, F = ∑ a, l2Inner F (φ a) • φ a) ∧
      (∀ x, ∑ a, ‖φ a x‖ ^ 2 = (reproducingKernel P x x).re) := by
  let e : (Ω → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ Ω := (WithLp.linearEquiv 2 ℂ (Ω → ℂ)).symm
  let W : Submodule ℂ (EuclideanSpace ℂ Ω) := (sumPartitionSpace P).map e.toLinearMap
  have hdim : Module.finrank ℂ (sumPartitionSpace P) = Module.finrank ℂ W :=
    (e.submoduleMap (sumPartitionSpace P)).finrank_eq
  let b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W := stdOrthonormalBasis ℂ W
  let s : ℝ := Real.sqrt (Fintype.card Ω)
  have hs_sq : (s : ℂ) * (s : ℂ) = (Fintype.card Ω : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hcard : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let ψ : Fin (Module.finrank ℂ (sumPartitionSpace P)) → (Ω → ℂ) :=
    fun a ↦ ((b (finCongr hdim a) : W) : EuclideanSpace ℂ Ω).ofLp
  let φ : Fin (Module.finrank ℂ (sumPartitionSpace P)) → (Ω → ℂ) := fun a ↦ (s : ℂ) • ψ a
  have hψ_mem : ∀ a, ψ a ∈ sumPartitionSpace P := fun a ↦ by
    rcases (b (finCongr hdim a)).2 with ⟨F, hF, hFeq⟩
    have hFeq' : F = ψ a := by
      simpa [e, ψ] using congrArg (WithLp.linearEquiv 2 ℂ (Ω → ℂ)) hFeq
    exact hFeq' ▸ hF
  have hl2_inner : ∀ u v : EuclideanSpace ℂ Ω,
      l2Inner u.ofLp v.ofLp = ((Fintype.card Ω : ℝ)⁻¹ : ℂ) * @inner ℂ _ _ v u := fun u v ↦ by
    rw [l2Inner_def, PiLp.inner_apply]; congr 1
  have hφ_mem : ∀ a, φ a ∈ sumPartitionSpace P := fun a ↦ Submodule.smul_mem _ _ (hψ_mem a)
  have hφ_orth : ∀ a c, l2Inner (φ a) (φ c) = if a = c then 1 else 0 := fun a c ↦ by
    dsimp only [φ, ψ]
    rw [l2Inner_smul_left, l2Inner_smul_right, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
      hs_sq, hl2_inner, ← mul_assoc, Complex.ofReal_natCast, mul_inv_cancel₀ hcard, one_mul]
    have horth := (orthonormal_iff_ite.mp b.orthonormal) (finCongr hdim c) (finCongr hdim a)
    change @inner ℂ _ _ (b (finCongr hdim c)) (b (finCongr hdim a)) = if a = c then 1 else 0
    rw [horth]; by_cases hac : a = c
    · subst hac; simp
    · simp [hac, Ne.symm hac]
  have hφ_repr : ∀ F ∈ sumPartitionSpace P, F = ∑ a, l2Inner F (φ a) • φ a := fun F hF ↦ by
    let w : W := ⟨e F, ⟨F, hF, rfl⟩⟩
    have hsum_ofLp : F = ∑ i : Fin (Module.finrank ℂ W),
        (@inner ℂ _ _ (b i) w) • ((b i : W) : EuclideanSpace ℂ Ω).ofLp := by
      have h1 := congrArg (fun z : W ↦ (z : EuclideanSpace ℂ Ω).ofLp) (b.sum_repr' w).symm
      have heF : (e F).ofLp = F := by rfl
      simpa only [w, heF, Submodule.coe_sum, SetLike.val_smul, WithLp.ofLp_sum,
        WithLp.ofLp_smul] using h1
    have hsum_idx : F = ∑ a : Fin (Module.finrank ℂ (sumPartitionSpace P)),
        (@inner ℂ _ _ (b (finCongr hdim a)) w) • ψ a := by
      rw [hsum_ofLp, ← Equiv.sum_comp (finCongr hdim)]
    conv_lhs => rw [hsum_idx]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hl2F : l2Inner F (ψ a) =
        ((Fintype.card Ω : ℝ)⁻¹ : ℂ) * @inner ℂ _ _ (b (finCongr hdim a)) w := by
      simpa [w, e, ψ] using hl2_inner (e F) ((b (finCongr hdim a) : W) : EuclideanSpace ℂ Ω)
    dsimp only [φ]
    rw [l2Inner_smul_right, Complex.star_def, Complex.conj_ofReal, smul_smul, hl2F]; congr 1
    calc @inner ℂ _ _ (b (finCongr hdim a)) w
        = ((s : ℂ) * (s : ℂ)) * ((Fintype.card Ω : ℂ)⁻¹ *
            @inner ℂ _ _ (b (finCongr hdim a)) w) := by
          rw [hs_sq, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
      _ = (s : ℂ) * (((Fintype.card Ω : ℝ)⁻¹ : ℂ) * @inner ℂ _ _ (b (finCongr hdim a)) w) *
            (s : ℂ) := by rw [Complex.ofReal_natCast]; ring
  refine ⟨φ, hφ_mem, hφ_orth, hφ_repr, fun x ↦ ?_⟩
  have hker : projSumSpace P (deltaVec x) = ∑ a, star (φ a x) • φ a := by
    rw [hφ_repr (projSumSpace P (deltaVec x)) (projSumSpace_mem P hcomm (deltaVec x))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [projSumSpace_selfAdjoint P hcomm, projSumSpace_of_mem P hcomm (hφ_mem a),
      ← l2Inner_conj_symm, l2Inner_deltaVec]
  have hval : reproducingKernel P x x = ∑ a, ((‖φ a x‖ ^ 2 : ℝ) : ℂ) := by
    rw [reproducingKernel_def, hker, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hval, Complex.re_sum]; simp only [Complex.ofReal_re]

/-- Dimension bound for the sum space: `dim V ≤ K r`. -/
lemma finrank_sumPartitionSpace_le [Nonempty Ω] {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i)) :
    Module.finrank ℂ (sumPartitionSpace P) ≤ K * maxPartitionCard P := by
  obtain ⟨φ, _, hφ_orth, _, hφ_ker⟩ := exists_orthonormalBasis_sumPartitionSpace P hcomm
  have hL : (Module.finrank ℂ (sumPartitionSpace P) : ℝ) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, (reproducingKernel P x x).re := by
    calc (Module.finrank ℂ (sumPartitionSpace P) : ℝ)
        = ∑ _a : Fin (Module.finrank ℂ (sumPartitionSpace P)), (1 : ℝ) := by simp
      _ = ∑ a, (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖φ a x‖ ^ 2 :=
          Finset.sum_congr rfl fun a _ ↦ by
            have ha := congrArg Complex.re (hφ_orth a a)
            simp only [↓reduceIte, l2Inner_self_eq_ofReal, Complex.ofReal_re, Complex.one_re] at ha
            exact ha.symm
      _ = (Fintype.card Ω : ℝ)⁻¹ * ∑ a, ∑ x : Ω, ‖φ a x‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ∑ a, ‖φ a x‖ ^ 2 := by rw [Finset.sum_comm]
      _ = (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, (reproducingKernel P x x).re := by
          congr 1; exact Finset.sum_congr rfl fun x _ ↦ hφ_ker x
  have hR : (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, (reproducingKernel P x x).re ≤
      (K : ℝ) * (maxPartitionCard P : ℝ) := by
    calc (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, (reproducingKernel P x x).re
        ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ _x : Ω, ((K : ℝ) * (maxPartitionCard P : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ ↦ reproducingKernel_diag_le P hcomm x)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (K : ℝ) * (maxPartitionCard P : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_mul]
  have hreal : (Module.finrank ℂ (sumPartitionSpace P) : ℝ) ≤
      ((K * maxPartitionCard P : ℕ) : ℝ) := by rw [Nat.cast_mul]; exact hL.le.trans hR
  exact_mod_cast hreal

/-- The $(2, \infty)$-Nikolskii inequality on `sumPartitionSpace P`:
`‖F‖_∞ ≤ √(K r) ‖F‖_2` for every `F ∈ V`. -/
lemma unifNorm_le_sqrt_mul_l2Norm [Nonempty Ω] {K : ℕ} (P : Fin K → RegularPartition Ω)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    {F : Ω → ℂ} (hF : F ∈ sumPartitionSpace P) :
    unifNorm F ≤ Real.sqrt ((K : ℝ) * (maxPartitionCard P : ℝ)) * l2Norm F := by
  rw [unifNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg F))]; intro x
  have hrep : F x = l2Inner F (projSumSpace P (deltaVec x)) := by
    rw [← projSumSpace_selfAdjoint P hcomm, projSumSpace_of_mem P hcomm hF, l2Inner_deltaVec]
  have hk : l2Norm (projSumSpace P (deltaVec x)) ≤
      Real.sqrt ((K : ℝ) * (maxPartitionCard P : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hdiag := congrArg Complex.re (reproducingKernel_diag_eq_l2Norm_sq P hcomm x)
    rw [Complex.ofReal_re] at hdiag
    exact hdiag ▸ reproducingKernel_diag_le P hcomm x
  calc ‖F x‖
      ≤ l2Norm F * l2Norm (projSumSpace P (deltaVec x)) := hrep ▸ norm_l2Inner_le F _
    _ ≤ l2Norm F * Real.sqrt ((K : ℝ) * (maxPartitionCard P : ℝ)) :=
        mul_le_mul_of_nonneg_left hk (l2Norm_nonneg F)
    _ = Real.sqrt ((K : ℝ) * (maxPartitionCard P : ℝ)) * l2Norm F := mul_comm _ _

end ReproducingKernelAndLeverage
end
end
end Papers.arxiv_2610_07679
