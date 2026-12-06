module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.InfinitelyDivisible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_10926.ConstCoeffGroup
public import Papers.arxiv_2602_10926.PositivityProperties

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2602_10926.MomentsBasic
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Moments.ConvolutionPower

/-!
# Generators of Positivity-Preserving Constant-Coefficient Semigroups

Formalization of Chapter 8 (Sections 8.1, 8.2a, and 8.3a, excluding
Theorem 108 and Theorem 115) of Philipp J. di Dio, *Linear
Operators on Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and
back* (`arXiv:2602.10926v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.10926».constCoeffPosGroup`, `Papers.«arxiv-2602.10926».constCoeffPosGenCone`,
  `Papers.«arxiv-2602.10926».IsConstCoeffKPosGenerator`: $\mathfrak{D}_{c,+}$, $\mathfrak{d}_{c,+}$,
  and $K$-positivity semigroup generators.
- `Papers.«arxiv-2602.10926».finite_order_le_two_of_mem_constCoeffPosGenCone_one`,
  `Papers.«arxiv-2602.10926».coeff_eq_zero_of_mem_constCoeffPosGenCone_of_finite_order`: degree
  $\le 2$ obstruction for finite-order generators.
- `Papers.«arxiv-2602.10926».isClosed_constCoeffPosGenCone`,
  `Papers.«arxiv-2602.10926».existsUnique_constCoeff_pde_solution`,
  `Papers.«arxiv-2602.10926».mem_constCoeffPosGenCone_iff_posPDE`: cone, closedness, and PDE
  evolution characterizations.
- `Papers.«arxiv-2602.10926».IsInfinitelyDivisibleMeasure`,
  `Papers.«arxiv-2602.10926».infinitelyDivisibleMeasure_tfae`,
  `Papers.«arxiv-2602.10926».isInfinitelyDivisibleMeasure_iff_exists_dirac_of_compactSupport`,
  `Papers.«arxiv-2602.10926».constCoeffPosGenCone_ssubset_image_constCoeffLog`: infinitely divisible
  representing measures, Klenke's theorem, $[0, 1]^n$ counterexample, and
  $\mathfrak{d}_{c,+} \subsetneq \log \mathfrak{D}_{c,+}$.

## Source correspondence

Chapter 8, lines 4050–4172 and 4194–4387 of `arXiv:2602.10926v1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10926

open Filter MeasureTheory MvPolynomial ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal MeasureTheory MvPowerSeries.WithPiTopology NNReal
  ProbabilityTheory

/-! ### 1. Constant-Coefficient Positivity Preservers and Moment Bridge -/

section DefinitionsAndMomentBridge
variable {n : ℕ}

/-- The set $\mathfrak{D}_{c,+}$ of constant-coefficient positivity preservers. -/
@[nolint defsWithUnderscore]
def constCoeffPosGroup (n : ℕ) : Set (ConstCoeffGroup n) :=
  {A | IsPositivityPreserver (constCoeffToPolyOp n A.val)}
theorem constCoeffPosGroup_def (n : ℕ) :
    constCoeffPosGroup n = {A | IsPositivityPreserver (constCoeffToPolyOp n A.val)} := by rfl
@[simp, grind =] theorem mem_constCoeffPosGroup_iff {A : ConstCoeffGroup n} :
    A ∈ constCoeffPosGroup n ↔ IsPositivityPreserver (constCoeffToPolyOp n A.val) := by rfl

/-- The cone $\mathfrak{d}_{c,+}$ of constant-coefficient generators of positivity-preserving
semigroups: $A \in \mathfrak{d}_c$ with $\exp(t A) \in \mathfrak{D}_{c,+}$ for all $t \ge 0$. -/
@[nolint defsWithUnderscore]
def constCoeffPosGenCone (n : ℕ) : Set (constCoeffLieAlg n) :=
  {A | ∀ t : ℝ, 0 ≤ t → constCoeffExp (t • A) ∈ constCoeffPosGroup n}
theorem constCoeffPosGenCone_def (n : ℕ) : constCoeffPosGenCone n =
    {A | ∀ t : ℝ, 0 ≤ t → constCoeffExp (t • A) ∈ constCoeffPosGroup n} := by rfl
@[simp, grind =] theorem mem_constCoeffPosGenCone_iff {A : constCoeffLieAlg n} :
    A ∈ constCoeffPosGenCone n ↔
      ∀ t : ℝ, 0 ≤ t → constCoeffExp (t • A) ∈ constCoeffPosGroup n := by rfl

/-- A constant-coefficient operator $A \in \mathfrak{d}_c$ generates a $K$-positivity-preserving
semigroup if $\exp(t A)$ is a $K$-positivity preserver for every $t \ge 0$. -/
@[nolint defsWithUnderscore]
def IsConstCoeffKPosGenerator {n : ℕ} (K : Set (Fin n → ℝ)) (A : constCoeffLieAlg n) : Prop :=
  ∀ t : ℝ, 0 ≤ t → IsKPositivityPreserver K (constCoeffToPolyOp n (constCoeffExp (t • A)).val)
theorem isConstCoeffKPosGenerator_def (K : Set (Fin n → ℝ)) (A : constCoeffLieAlg n) :
    IsConstCoeffKPosGenerator K A ↔ ∀ t : ℝ, 0 ≤ t →
      IsKPositivityPreserver K (constCoeffToPolyOp n (constCoeffExp (t • A)).val) := by rfl
@[simp, grind =] theorem isConstCoeffKPosGenerator_iff {K : Set (Fin n → ℝ)}
    {A : constCoeffLieAlg n} : IsConstCoeffKPosGenerator K A ↔ ∀ t : ℝ, 0 ≤ t →
      IsKPositivityPreserver K (constCoeffToPolyOp n (constCoeffExp (t • A)).val) := by rfl
theorem isConstCoeffKPosGenerator_univ_iff {A : constCoeffLieAlg n} :
    IsConstCoeffKPosGenerator Set.univ A ↔ A ∈ constCoeffPosGenCone n := by
  simp [isConstCoeffKPosGenerator_iff, mem_constCoeffPosGenCone_iff, mem_constCoeffPosGroup_iff]

/-- The moment sequence $s_\alpha = \alpha! \cdot q_\alpha$ of $q \in \mathbb{R}[[\partial]]$. -/
@[nolint defsWithUnderscore]
def constCoeffMomentSeq (q : ConstCoeffSeries n) (α : Fin n →₀ ℕ) : ℝ :=
  (multiFactorial α : ℝ) * MvPowerSeries.coeff α q
theorem constCoeffMomentSeq_def (q : ConstCoeffSeries n) :
    constCoeffMomentSeq q = fun α ↦ (multiFactorial α : ℝ) * MvPowerSeries.coeff α q := by rfl
@[simp, grind =] theorem constCoeffMomentSeq_apply (q : ConstCoeffSeries n) (α : Fin n →₀ ℕ) :
    constCoeffMomentSeq q α = (multiFactorial α : ℝ) * MvPowerSeries.coeff α q := by rfl
theorem constCoeffToPolyOp_eq_constDiffOp (q : ConstCoeffSeries n) :
    (constCoeffToPolyOp n q : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) =
      constDiffOp (constCoeffMomentSeq q) := LinearMap.ext fun p ↦ by
  change constCoeffToPolyOp n q p = constDiffOp (constCoeffMomentSeq q) p
  rw [constCoeffToPolyOp_apply, constDiffOp_def]; congr 2; funext α; congr 1
  exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))).symm
/-- $A \in \mathfrak{D}_{c,+}$ iff $(\alpha! A_\alpha)$ is an $\mathbb{R}^n$-moment sequence. -/
theorem mem_constCoeffPosGroup_iff_isMvMomentSeq {A : ConstCoeffGroup n} :
    A ∈ constCoeffPosGroup n ↔
      IsMvMomentSeq Set.univ (fun α ↦ (multiFactorial α : ℝ) * MvPowerSeries.coeff α A.val) := by
  rw [mem_constCoeffPosGroup_iff, constCoeffToPolyOp_eq_constDiffOp,
    isPositivityPreserver_constDiffOp_iff, constCoeffMomentSeq_def]
/-- Every representing measure $\mu$ of $A \in \mathfrak{D}_c$ is a probability measure. -/
theorem isProbabilityMeasure_of_isMvMomentMeasure_constCoeffGroup (A : ConstCoeffGroup n)
    {μ : Measure (Fin n → ℝ)} (hμ : ProbabilityTheory.IsMvMomentMeasure
      (mvRieszFunctional (fun α ↦ (multiFactorial α : ℝ) * MvPowerSeries.coeff α A.val))
      Set.univ μ) : IsProbabilityMeasure μ := by
  obtain ⟨_, _, _, _, hrep⟩ := (ProbabilityTheory.isMvMomentMeasure_iff _ Set.univ μ).mp hμ
  have h1 := (hrep 1).2
  rw [show (1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.monomial 0 1 by simp,
    mvRieszFunctional_monomial, one_mul, multiFactorial_zero, Nat.cast_one, one_mul,
    coeff_zero_eq_constantCoeff, A.constantCoeff_eq_one,
    show (∫ x : Fin n → ℝ, MvPolynomial.eval x (monomial 0 1) ∂μ) = μ.real Set.univ by simp,
    measureReal_def] at h1
  exact ⟨(ENNReal.toReal_eq_one_iff (μ Set.univ)).mp h1.symm⟩
theorem constCoeffMomentSeq_mul (q₁ q₂ : ConstCoeffSeries n) :
    constCoeffMomentSeq (q₁ * q₂) =
      seqBinomialConv (constCoeffMomentSeq q₁) (constCoeffMomentSeq q₂) := funext fun γ ↦ by
  rw [constCoeffMomentSeq_apply, constCoeffSeries_coeff_mul, Finset.mul_sum, seqBinomialConv_def]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hfac : (multiChoose γ α : ℝ) * (multiFactorial α : ℝ) * (multiFactorial (γ - α) : ℝ) =
      (multiFactorial γ : ℝ) := by
    exact_mod_cast multiChoose_mul_multiFactorial (Finset.mem_Iic.mp hα)
  simp only [constCoeffMomentSeq_apply]
  linear_combination MvPowerSeries.coeff α q₁ * MvPowerSeries.coeff (γ - α) q₂ * hfac.symm
theorem constCoeffMomentSeq_pow (A : ConstCoeffGroup n) (k : ℕ) :
    constCoeffMomentSeq (A ^ k).val = seqBinomialConvPow (constCoeffMomentSeq A.val) k := by
  induction k with
  | zero =>
    funext α; rw [pow_zero, constCoeffGroup_one_val, constCoeffMomentSeq_apply,
      MvPowerSeries.coeff_one, seqBinomialConvPow_zero]; split_ifs with h0 <;> simp_all
  | succ k ih =>
    rw [pow_succ, constCoeffGroup_mul_val, constCoeffMomentSeq_mul, ih, seqBinomialConvPow_succ]
@[simp, grind =] theorem constCoeffExp_zero : constCoeffExp (0 : constCoeffLieAlg n) = 1 :=
  ConstCoeffGroup.ext <| by simp [constCoeffExp_val, constCoeffGroup_one_val]
theorem constCoeffExp_nsmul (A : constCoeffLieAlg n) (k : ℕ) :
    constCoeffExp ((k : ℝ) • A) = (constCoeffExp A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, constCoeffExp_add, ih, pow_succ]
theorem constCoeffLog_pow (A : ConstCoeffGroup n) (k : ℕ) :
    constCoeffLog (A ^ k) = (k : ℝ) • constCoeffLog A := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_smul]; exact (constCoeffExp_bijective n).1 (by simp)
  | succ k ih =>
    rw [pow_succ, constCoeffLog_mul (A ^ k) A, ih, Nat.cast_succ, add_smul, one_smul]
/-- Constructing an element of `ConstCoeffGroup n` from a sequence $s$ normalized by $s_0 = 1$. -/
@[nolint defsWithUnderscore]
def constCoeffGroupOfMomentSeq {s : (Fin n →₀ ℕ) → ℝ} (hs0 : s 0 = 1) : ConstCoeffGroup n where
  val := seqEquivMvPowerSeries n ℝ (fun α ↦ s α / (multiFactorial α : ℝ))
  constantCoeff_eq_one := by
    rw [← coeff_zero_eq_constantCoeff, seqEquivMvPowerSeries_apply, hs0, multiFactorial_zero,
      Nat.cast_one, div_one]
@[simp, grind =] theorem coeff_constCoeffGroupOfMomentSeq {s : (Fin n →₀ ℕ) → ℝ} (hs0 : s 0 = 1)
    (α : Fin n →₀ ℕ) : MvPowerSeries.coeff α (constCoeffGroupOfMomentSeq hs0).val =
      s α / (multiFactorial α : ℝ) := by exact seqEquivMvPowerSeries_apply n ℝ _ α
@[simp, grind =] theorem constCoeffMomentSeq_constCoeffGroupOfMomentSeq {s : (Fin n →₀ ℕ) → ℝ}
    (hs0 : s 0 = 1) : constCoeffMomentSeq (constCoeffGroupOfMomentSeq hs0).val = s :=
  funext fun α ↦ by
    rw [constCoeffMomentSeq_apply, coeff_constCoeffGroupOfMomentSeq,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))]
end DefinitionsAndMomentBridge

/-! ### 2. Structural Properties of $\mathfrak{D}_{c,+}$ and $\mathfrak{d}_{c,+}$ -/

section ConeAndClosedness
variable {n : ℕ}

theorem one_mem_constCoeffPosGroup (n : ℕ) : (1 : ConstCoeffGroup n) ∈ constCoeffPosGroup n := by
  rw [mem_constCoeffPosGroup_iff, constCoeffGroup_one_val, map_one]
  exact isKPositivityPreserver_id Set.univ
theorem mul_mem_constCoeffPosGroup {A B : ConstCoeffGroup n}
    (hA : A ∈ constCoeffPosGroup n) (hB : B ∈ constCoeffPosGroup n) :
    A * B ∈ constCoeffPosGroup n := by
  rw [mem_constCoeffPosGroup_iff, constCoeffGroup_mul_val, map_mul]
  exact (mem_constCoeffPosGroup_iff.mp hA).comp (mem_constCoeffPosGroup_iff.mp hB)
/-- $\mathfrak{D}_{c,+}$ as a submonoid of `ConstCoeffGroup n`. -/
@[nolint defsWithUnderscore]
def constCoeffPosSubmonoid (n : ℕ) : Submonoid (ConstCoeffGroup n) :=
  ⟨⟨constCoeffPosGroup n, mul_mem_constCoeffPosGroup⟩, one_mem_constCoeffPosGroup n⟩
theorem pow_mem_constCoeffPosGroup {A : ConstCoeffGroup n} (hA : A ∈ constCoeffPosGroup n)
    (k : ℕ) : A ^ k ∈ constCoeffPosGroup n := by exact (constCoeffPosSubmonoid n).pow_mem hA k
/-- **Closedness of $\mathfrak{D}_{c,+}$** in `ConstCoeffGroup n`. -/
theorem isClosed_constCoeffPosGroup (n : ℕ) : IsClosed (constCoeffPosGroup n) := by
  have heq : constCoeffPosGroup n = (fun A : ConstCoeffGroup n ↦
      fun α : Fin n →₀ ℕ ↦ (multiFactorial α : ℝ) * MvPowerSeries.coeff α A.val) ⁻¹'
        mvMomentSeqCone Set.univ := by
    ext A; simp only [Set.mem_preimage, mem_mvMomentSeqCone_iff]
    exact mem_constCoeffPosGroup_iff_isMvMomentSeq
  rw [heq]; exact (isClosed_mvMomentSeqCone isClosed_univ).preimage <| continuous_pi fun α ↦
    continuous_const.mul ((MvPowerSeries.WithPiTopology.continuous_coeff ℝ α).comp
      continuous_induced_dom)
theorem isClosed_val_image_constCoeffPosGroup (n : ℕ) :
    IsClosed (ConstCoeffGroup.val '' constCoeffPosGroup n) := by
  have heq : ConstCoeffGroup.val '' constCoeffPosGroup n = constCoeffGroupSet n ∩
      (fun q : ConstCoeffSeries n ↦
        fun α : Fin n →₀ ℕ ↦ (multiFactorial α : ℝ) * MvPowerSeries.coeff α q) ⁻¹'
          mvMomentSeqCone Set.univ := by
    ext q; simp only [Set.mem_image, Set.mem_inter_iff, mem_constCoeffGroupSet_iff,
      Set.mem_preimage, mem_mvMomentSeqCone_iff]
    exact ⟨fun ⟨A, hA, hAq⟩ ↦ ⟨hAq ▸ A.constantCoeff_eq_one,
        hAq ▸ mem_constCoeffPosGroup_iff_isMvMomentSeq.mp hA⟩,
      fun ⟨hq1, hmom⟩ ↦ ⟨⟨q, hq1⟩, mem_constCoeffPosGroup_iff_isMvMomentSeq.mpr hmom, rfl⟩⟩
  rw [heq]; exact (isClosed_constCoeffGroupSet n).inter <|
    (isClosed_mvMomentSeqCone isClosed_univ).preimage <| continuous_pi fun α ↦
      continuous_const.mul (MvPowerSeries.WithPiTopology.continuous_coeff ℝ α)
theorem constCoeffPosGroup_convex_combo {A B : ConstCoeffGroup n}
    (hA : A ∈ constCoeffPosGroup n) (hB : B ∈ constCoeffPosGroup n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (⟨a • A.val + b • B.val, by
      rw [map_add, MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_smul,
        A.constantCoeff_eq_one, B.constantCoeff_eq_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        hab]⟩ : ConstCoeffGroup n) ∈ constCoeffPosGroup n := by
  rw [mem_constCoeffPosGroup_iff]; dsimp only; rw [map_add, map_smul, map_smul]
  exact ((mem_constCoeffPosGroup_iff.mp hA).smul ha).add
    ((mem_constCoeffPosGroup_iff.mp hB).smul hb)
/-- **Convexity of $\mathfrak{D}_{c,+}$** in `ConstCoeffSeries n`. -/
theorem convex_val_image_constCoeffPosGroup (n : ℕ) :
    Convex ℝ (ConstCoeffGroup.val '' constCoeffPosGroup n) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ a b ha hb hab
  exact ⟨_, constCoeffPosGroup_convex_combo hA hB ha hb hab, rfl⟩
theorem zero_mem_constCoeffPosGenCone (n : ℕ) :
    (0 : constCoeffLieAlg n) ∈ constCoeffPosGenCone n := by
  rw [mem_constCoeffPosGenCone_iff]; intro t _
  rw [smul_zero, constCoeffExp_zero]; exact one_mem_constCoeffPosGroup n
theorem smul_mem_constCoeffPosGenCone {A : constCoeffLieAlg n}
    (hA : A ∈ constCoeffPosGenCone n) {c : ℝ} (hc : 0 ≤ c) : c • A ∈ constCoeffPosGenCone n := by
  rw [mem_constCoeffPosGenCone_iff]; intro t ht
  rw [smul_smul]; exact mem_constCoeffPosGenCone_iff.mp hA (t * c) (mul_nonneg ht hc)
theorem add_mem_constCoeffPosGenCone {A B : constCoeffLieAlg n}
    (hA : A ∈ constCoeffPosGenCone n) (hB : B ∈ constCoeffPosGenCone n) :
    A + B ∈ constCoeffPosGenCone n := by
  rw [mem_constCoeffPosGenCone_iff]; intro t ht; rw [smul_add, constCoeffExp_add]
  exact mul_mem_constCoeffPosGroup (mem_constCoeffPosGenCone_iff.mp hA t ht)
    (mem_constCoeffPosGenCone_iff.mp hB t ht)
/-- **Convexity of $\mathfrak{d}_{c,+}$**. -/
theorem convex_constCoeffPosGenCone (n : ℕ) : Convex ℝ (constCoeffPosGenCone n) :=
  fun _ hA _ hB _ _ ha hb _ ↦ add_mem_constCoeffPosGenCone
    (smul_mem_constCoeffPosGenCone hA ha) (smul_mem_constCoeffPosGenCone hB hb)
/-- **Closedness of $\mathfrak{d}_{c,+}$** in `constCoeffLieAlg n`. -/
theorem isClosed_constCoeffPosGenCone (n : ℕ) : IsClosed (constCoeffPosGenCone n) := by
  rw [show constCoeffPosGenCone n = ⋂ (t : ℝ) (_ : 0 ≤ t),
      (fun A : constCoeffLieAlg n ↦ constCoeffExp (t • A)) ⁻¹' constCoeffPosGroup n by ext; simp]
  refine isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
    (isClosed_constCoeffPosGroup n).preimage <| (continuous_constCoeffExp n).comp <|
      continuous_iff_continuousAt.mpr fun A ↦ tendsto_subtype_rng.mpr ?_
  rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro α
  simpa using (((MvPowerSeries.WithPiTopology.continuous_coeff ℝ α).comp
    continuous_subtype_val).continuousAt (x := A)).tendsto.const_mul t
theorem constCoeffPosGenCone_subset_image_constCoeffLog (n : ℕ) :
    constCoeffPosGenCone n ⊆ constCoeffLog '' constCoeffPosGroup n := fun A hA ↦
  ⟨constCoeffExp A, by simpa using mem_constCoeffPosGenCone_iff.mp hA 1 zero_le_one,
    constCoeffLog_constCoeffExp A⟩
end ConeAndClosedness

/-! ### 3. Examples and Finite-Degree Obstruction -/

section ExamplesAndFiniteOrder
/-- Basis constant-coefficient derivation $\partial^\alpha \in \mathfrak{d}_c$ ($\alpha \ne 0$). -/
@[nolint defsWithUnderscore]
def constCoeffDerivLie {n : ℕ} (α : Fin n →₀ ℕ) (hα : α ≠ 0) : constCoeffLieAlg n :=
  ⟨MvPowerSeries.monomial α 1, by
    rw [mem_constCoeffLieAlg_iff, ← coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_monomial,
      ite_eq_right (Ne.symm hα)]⟩
@[simp, grind =] theorem coeff_constCoeffDerivLie {n : ℕ} (α : Fin n →₀ ℕ) (hα : α ≠ 0)
    (β : Fin n →₀ ℕ) : MvPowerSeries.coeff β (constCoeffDerivLie α hα).1 =
      if β = α then 1 else 0 := MvPowerSeries.coeff_monomial β α 1
/-- Univariate $k$-th derivative $\partial_x^k \in \mathfrak{d}_c$ (`n = 1`, `k > 0`). -/
@[nolint defsWithUnderscore]
def constCoeffDeriv1 (k : ℕ) (hk : 0 < k) : constCoeffLieAlg 1 :=
  constCoeffDerivLie (Finsupp.single (0 : Fin 1) k) (Finsupp.single_ne_zero.mpr (Nat.ne_of_gt hk))
@[simp, grind =] theorem coeff_constCoeffDeriv1 (k : ℕ) (hk : 0 < k) (β : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff β (constCoeffDeriv1 k hk).1 =
      if β = Finsupp.single (0 : Fin 1) k then 1 else 0 := by simp [constCoeffDeriv1]
private lemma coeff_exp_smul_derivLie {n : ℕ} (α : Fin n →₀ ℕ) (hα : α ≠ 0) (a : ℝ)
    (β : Fin n →₀ ℕ) : MvPowerSeries.coeff β (constCoeffExp (a • constCoeffDerivLie α hα)).val =
      ∑ m ∈ Finset.range (multiDeg β + 1),
        if β = m • α then (m.factorial : ℝ)⁻¹ * a ^ m else 0 := by
  rw [coeff_constCoeffExp]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  change (m.factorial : ℝ)⁻¹ * MvPowerSeries.coeff β ((a • MvPowerSeries.monomial α 1) ^ m) = _
  rw [smul_pow, map_smul, smul_eq_mul, MvPowerSeries.monomial_pow, one_pow,
    MvPowerSeries.coeff_monomial]; split_ifs <;> ring
/-- In $n$ variables, $\exp(a \partial_i)$ is represented by $\delta_{a e_i}$, hence lies in
$\mathfrak{D}_{c,+}$. -/
theorem constCoeffExp_smul_derivSingle_mem_posGroup {n : ℕ} (i : Fin n) (a : ℝ) :
    constCoeffExp (a • constCoeffDerivLie (Finsupp.single i 1)
      (Finsupp.single_ne_zero.mpr one_ne_zero)) ∈ constCoeffPosGroup n := by
  rw [mem_constCoeffPosGroup_iff_isMvMomentSeq]
  convert isMvMomentSeq_dirac (Pi.single i a : Fin n → ℝ) using 1
  funext β; rw [coeff_exp_smul_derivLie]
  by_cases hsupp : β = Finsupp.single i (β i)
  · have hmem : β i ∈ Finset.range (multiDeg β + 1) := by
      rw [Finset.mem_range]; nth_rw 2 [hsupp]; rw [multiDeg_single]; omega
    rw [Finset.sum_eq_single (β i), ite_eq_left (by nth_rw 1 [hsupp]; simp [Finsupp.smul_single]),
      show multiFactorial β = (β i).factorial by
        nth_rw 1 [hsupp]; exact multiFactorial_single i (β i),
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Pi.single_eq_same]
    · rw [Finset.prod_eq_one fun j hj ↦ by
        have hbj : β j = 0 := by nth_rw 1 [hsupp]; simp [(Finset.mem_erase.mp hj).1.symm]
        rw [hbj, pow_zero], mul_one]
    · exact fun m _ hm ↦ ite_eq_right fun h ↦
        hm (by simpa using (congrArg (fun f : Fin n →₀ ℕ ↦ f i) h).symm)
    · exact fun hnot ↦ absurd hmem hnot
  · have ⟨j, hji, hbj⟩ : ∃ j : Fin n, j ≠ i ∧ β j ≠ 0 := by
      by_contra hall; push Not at hall; refine hsupp (Finsupp.ext fun j ↦ ?_)
      by_cases hji : j = i
      · subst hji; simp
      · rw [hall j hji, Finsupp.single_eq_of_ne hji]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Pi.single_eq_of_ne hji, zero_pow hbj]),
      Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun h ↦
        hsupp (by rw [h]; simp [Finsupp.smul_single]), mul_zero]
/-- The polynomial action of $\exp(a \partial_x^k)$ coincides with `expPowDerivOp k a`. -/
theorem constCoeffToPolyOp_exp_smul_deriv1 {k : ℕ} (hk : 0 < k) (a : ℝ) :
    (constCoeffToPolyOp 1 (constCoeffExp (a • constCoeffDeriv1 k hk)).val :
        MvPolynomial (Fin 1) ℝ →ₗ[ℝ] MvPolynomial (Fin 1) ℝ) = expPowDerivOp k a := by
  refine LinearMap.ext fun p ↦ ?_
  change constCoeffToPolyOp 1 (constCoeffExp (a • constCoeffDeriv1 k hk)).val p =
    diffOpOfCoeffs (fun β ↦
      if k ∣ β 0 then MvPolynomial.C (a ^ (β 0 / k) / ((β 0 / k).factorial : ℝ)) else 0) p
  rw [constCoeffToPolyOp_apply, constCoeffDeriv1]; congr 2; funext β
  rw [coeff_exp_smul_derivLie]; by_cases hdiv : k ∣ β 0
  · obtain ⟨q, hq⟩ := hdiv
    have hq_mem : q ∈ Finset.range (multiDeg β + 1) := by
      rw [Finset.mem_range, multiDeg_eq_sum, Fin.sum_univ_one]
      have := Nat.le_mul_of_pos_left q hk; omega
    rw [ite_eq_left ⟨q, hq⟩, hq, Nat.mul_div_cancel_left q hk, Finset.sum_eq_single q,
      ite_eq_left (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; simp [hq, mul_comm]),
      div_eq_inv_mul, mul_comm]
    · intro m _ hmq; refine ite_eq_right fun h ↦ hmq <| Nat.mul_left_cancel hk ?_
      have h0 := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
      simp only [Finsupp.smul_single, smul_eq_mul, Finsupp.single_eq_same] at h0; linarith
    · exact fun hnot ↦ absurd hq_mem hnot
  · rw [ite_eq_right hdiv, Finset.sum_eq_zero, map_zero]
    exact fun m _ ↦ ite_eq_right fun h ↦ hdiv ⟨m, by simpa [mul_comm] using congrArg (· 0) h⟩
private lemma expPowDerivOp_two_eq_heatOp (a : ℝ) : expPowDerivOp 2 a = heatOp a := by
  change diffOpOfCoeffs (fun β ↦
      if 2 ∣ β 0 then MvPolynomial.C (a ^ (β 0 / 2) / ((β 0 / 2).factorial : ℝ)) else 0) =
    diffOpOfCoeffs (fun β ↦
      if Even (β 0) then MvPolynomial.C (a ^ (β 0 / 2) / ((β 0 / 2).factorial : ℝ)) else 0)
  congr 1; funext β; simp [even_iff_two_dvd]
theorem constCoeffDeriv1_one_mem_posGenCone :
    constCoeffDeriv1 1 Nat.one_pos ∈ constCoeffPosGenCone 1 :=
  mem_constCoeffPosGenCone_iff.mpr fun t _ ↦ constCoeffExp_smul_derivSingle_mem_posGroup 0 t
theorem neg_constCoeffDeriv1_one_mem_posGenCone :
    -constCoeffDeriv1 1 Nat.one_pos ∈ constCoeffPosGenCone 1 :=
  mem_constCoeffPosGenCone_iff.mpr fun t _ ↦ by
    rw [smul_neg, ← neg_smul]; exact constCoeffExp_smul_derivSingle_mem_posGroup 0 (-t)
theorem constCoeffDeriv1_two_mem_posGenCone :
    constCoeffDeriv1 2 Nat.two_pos ∈ constCoeffPosGenCone 1 := by
  rw [mem_constCoeffPosGenCone_iff]; intro t ht; rw [mem_constCoeffPosGroup_iff,
    show (constCoeffToPolyOp 1 (constCoeffExp (t • constCoeffDeriv1 2 Nat.two_pos)).val :
      MvPolynomial (Fin 1) ℝ →ₗ[ℝ] MvPolynomial (Fin 1) ℝ) = expPowDerivOp 2 t from
    constCoeffToPolyOp_exp_smul_deriv1 Nat.two_pos t, expPowDerivOp_two_eq_heatOp]
  exact isPositivityPreserver_heatOp ht
theorem neg_constCoeffDeriv1_two_notMem_posGenCone :
    -constCoeffDeriv1 2 Nat.two_pos ∉ constCoeffPosGenCone 1 := fun h ↦ by
  have h1 := mem_constCoeffPosGroup_iff.mp (mem_constCoeffPosGenCone_iff.mp h 1 zero_le_one)
  rw [one_smul, show -constCoeffDeriv1 2 Nat.two_pos = (-1 : ℝ) • constCoeffDeriv1 2 Nat.two_pos
    from (neg_one_smul ℝ _).symm,
    show (constCoeffToPolyOp 1 (constCoeffExp ((-1 : ℝ) • constCoeffDeriv1 2 Nat.two_pos)).val :
      MvPolynomial (Fin 1) ℝ →ₗ[ℝ] MvPolynomial (Fin 1) ℝ) = expPowDerivOp 2 (-1) from
    constCoeffToPolyOp_exp_smul_deriv1 Nat.two_pos (-1), expPowDerivOp_two_eq_heatOp] at h1
  exact not_isPositivityPreserver_heatOp_of_neg (by norm_num) h1
/-- For $k \ge 3$ and nonzero $a \in \mathbb{R}$, $a \partial_x^k \notin \mathfrak{d}_{c,+}$. -/
theorem smul_constCoeffDeriv1_notMem_posGenCone_of_three_le {k : ℕ} (hk : 3 ≤ k) {a : ℝ}
    (ha : a ≠ 0) : a • constCoeffDeriv1 k (by omega) ∉ constCoeffPosGenCone 1 := fun h ↦ by
  have h1 := mem_constCoeffPosGroup_iff.mp (mem_constCoeffPosGenCone_iff.mp h 1 zero_le_one)
  rw [one_smul, show (constCoeffToPolyOp 1 (constCoeffExp (a • constCoeffDeriv1 k (by omega))).val :
      MvPolynomial (Fin 1) ℝ →ₗ[ℝ] MvPolynomial (Fin 1) ℝ) = expPowDerivOp k a from
    constCoeffToPolyOp_exp_smul_deriv1 (by omega) a] at h1
  exact not_isPositivityPreserver_expPowDerivOp hk ha h1
theorem constCoeffDeriv1_notMem_posGenCone_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    constCoeffDeriv1 k (by omega) ∉ constCoeffPosGenCone 1 := by
  simpa using smul_constCoeffDeriv1_notMem_posGenCone_of_three_le hk one_ne_zero
/-- Degree-homogeneous scaling $(S_r q)_\alpha = r^{|\alpha|} q_\alpha$ on `ConstCoeffSeries n`. -/
@[nolint defsWithUnderscore]
def scaleConstCoeffSeries {n : ℕ} (r : ℝ) : ConstCoeffSeries n →ₐ[ℝ] ConstCoeffSeries n where
  toFun q := seqEquivMvPowerSeries n ℝ (fun α ↦ r ^ multiDeg α * MvPowerSeries.coeff α q)
  map_one' := by
    ext α; rw [seqEquivMvPowerSeries_apply, MvPowerSeries.coeff_one]; split_ifs with h0 <;> simp_all
  map_mul' q₁ q₂ := by
    ext γ; rw [seqEquivMvPowerSeries_apply, constCoeffSeries_coeff_mul,
      constCoeffSeries_coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    simp only [seqEquivMvPowerSeries_apply]
    have hdeg : multiDeg α + multiDeg (γ - α) = multiDeg γ := by
      rw [multiDeg_sub_of_le (Finset.mem_Iic.mp hα),
        Nat.add_sub_of_le (multiDeg_le_of_le (Finset.mem_Iic.mp hα))]
    rw [← hdeg, pow_add]; ring
  map_zero' := by ext α; simp
  map_add' q₁ q₂ := by ext α; simp [mul_add]
  commutes' c := by
    ext α; rw [seqEquivMvPowerSeries_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      MvPowerSeries.coeff_one, smul_eq_mul]; split_ifs with h0 <;> simp_all
@[simp, grind =] theorem coeff_scaleConstCoeffSeries {n : ℕ} (r : ℝ) (q : ConstCoeffSeries n)
    (α : Fin n →₀ ℕ) : MvPowerSeries.coeff α (scaleConstCoeffSeries r q) =
      r ^ multiDeg α * MvPowerSeries.coeff α q := by exact seqEquivMvPowerSeries_apply n ℝ _ α
private def scaleConstCoeffLie {n : ℕ} (r : ℝ) (A : constCoeffLieAlg n) : constCoeffLieAlg n :=
  ⟨scaleConstCoeffSeries r A.1, by
    rw [mem_constCoeffLieAlg_iff, ← coeff_zero_eq_constantCoeff, coeff_scaleConstCoeffSeries,
      multiDeg_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff,
      mem_constCoeffLieAlg_iff.mp A.2]⟩
@[simp] private lemma coeff_scaleConstCoeffLie {n : ℕ} (r : ℝ) (A : constCoeffLieAlg n)
    (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (scaleConstCoeffLie r A).1 = r ^ multiDeg α * MvPowerSeries.coeff α A.1 :=
  coeff_scaleConstCoeffSeries r A.1 α
private lemma constCoeffExp_scaleConstCoeffLie {n : ℕ} (r : ℝ) (A : constCoeffLieAlg n) :
    (constCoeffExp (scaleConstCoeffLie r A)).val = scaleConstCoeffSeries r (constCoeffExp A).val :=
  MvPowerSeries.ext fun γ ↦ by
    rw [coeff_constCoeffExp, coeff_scaleConstCoeffSeries, coeff_constCoeffExp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (k.factorial : ℝ)⁻¹ * MvPowerSeries.coeff γ ((scaleConstCoeffSeries r A.1) ^ k) = _
    rw [← map_pow, coeff_scaleConstCoeffSeries]; ring
private lemma scaleConstCoeffLie_mem_posGenCone {n : ℕ} (r : ℝ) {A : constCoeffLieAlg n}
    (hA : A ∈ constCoeffPosGenCone n) : scaleConstCoeffLie r A ∈ constCoeffPosGenCone n := by
  rw [mem_constCoeffPosGenCone_iff]; intro t ht
  have hcomm : t • scaleConstCoeffLie r A = scaleConstCoeffLie r (t • A) := by
    apply Subtype.ext; ext α; simp [mul_left_comm]
  rw [hcomm, mem_constCoeffPosGroup_iff_isMvMomentSeq, constCoeffExp_scaleConstCoeffLie]
  convert isMvMomentSeq_mul (isMvMomentSeq_dirac (fun _ : Fin n ↦ r))
    (mem_constCoeffPosGroup_iff_isMvMomentSeq.mp (mem_constCoeffPosGenCone_iff.mp hA t ht)) using 1
  ext α; rw [Finset.prod_pow_eq_pow_sum, ← multiDeg_eq_sum, coeff_scaleConstCoeffSeries]; ring
private def homogPartLie {n : ℕ} (k : ℕ) (hk : 0 < k) (A : constCoeffLieAlg n) :
    constCoeffLieAlg n :=
  ⟨seqEquivMvPowerSeries n ℝ (fun γ ↦ if multiDeg γ = k then MvPowerSeries.coeff γ A.1 else 0), by
    rw [mem_constCoeffLieAlg_iff, ← coeff_zero_eq_constantCoeff, seqEquivMvPowerSeries_apply]
    exact ite_eq_right (by rw [multiDeg_zero]; omega)⟩
@[simp] private lemma coeff_homogPartLie {n k : ℕ} (hk : 0 < k) (A : constCoeffLieAlg n)
    (γ : Fin n →₀ ℕ) : MvPowerSeries.coeff γ (homogPartLie k hk A).1 =
      if multiDeg γ = k then MvPowerSeries.coeff γ A.1 else 0 := seqEquivMvPowerSeries_apply n ℝ _ γ
private lemma tendsto_scaled_homogPartLie {n k : ℕ} (hk : 0 < k) {A : constCoeffLieAlg n}
    (hdeg : ∀ β : Fin n →₀ ℕ, k < multiDeg β → MvPowerSeries.coeff β A.1 = 0) :
    Tendsto (fun lam : ℝ ↦ (lam ^ k) • scaleConstCoeffLie lam⁻¹ A) (𝓝[>] 0)
      (𝓝 (homogPartLie k hk A)) := by
  rw [tendsto_subtype_rng, MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro α; rw [coeff_homogPartLie]; rcases lt_trichotomy (multiDeg α) k with hlt | heq | hgt
  · rw [ite_eq_right hlt.ne]
    have hcongr : (fun lam : ℝ ↦
        MvPowerSeries.coeff α (((lam ^ k) • scaleConstCoeffLie lam⁻¹ A).1)) =ᶠ[𝓝[>] 0]
        fun lam : ℝ ↦ lam ^ (k - multiDeg α) * MvPowerSeries.coeff α A.1 := by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      rw [SetLike.val_smul, map_smul, smul_eq_mul, coeff_scaleConstCoeffLie, inv_pow, ← mul_assoc]
      nth_rw 1 [show k = (k - multiDeg α) + multiDeg α from (Nat.sub_add_cancel hlt.le).symm]
      rw [pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hlam.ne')]
    refine Tendsto.congr' hcongr.symm ?_; have hpos : 0 < k - multiDeg α := by omega
    have hp0 : Tendsto (fun lam : ℝ ↦ lam ^ (k - multiDeg α)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow hpos.ne'] using
        ((continuous_pow (k - multiDeg α)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    simpa using hp0.mul_const (MvPowerSeries.coeff α A.1)
  · rw [ite_eq_left heq]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [SetLike.val_smul, map_smul, smul_eq_mul, coeff_scaleConstCoeffLie, heq, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hlam.ne'), one_mul]
  · rw [ite_eq_right hgt.ne']; exact tendsto_const_nhds.congr fun lam ↦ by
      rw [SetLike.val_smul, map_smul, smul_eq_mul, coeff_scaleConstCoeffLie, hdeg α hgt, mul_zero,
        mul_zero]
/-- **Finite-Order Generator Degree Bound (Univariate)**: if $A = \sum_{j=1}^k a_j \partial_x^j
\in \mathfrak{d}_{c,+}$ has top nonzero coefficient $a_k \ne 0$, then $k \le 2$. -/
theorem finite_order_le_two_of_mem_constCoeffPosGenCone_one {A : constCoeffLieAlg 1} {k : ℕ}
    (hdeg : ∀ α : Fin 1 →₀ ℕ, k < multiDeg α → MvPowerSeries.coeff α A.1 = 0)
    (htop : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) A.1 ≠ 0)
    (hA : A ∈ constCoeffPosGenCone 1) : k ≤ 2 := by
  by_contra hlt; push Not at hlt; have hk0 : 0 < k := by omega
  have hhom_eq : homogPartLie k hk0 A =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) A.1 • constCoeffDeriv1 k hk0 := by
    apply Subtype.ext; ext β
    rw [coeff_homogPartLie, SetLike.val_smul, map_smul, smul_eq_mul, coeff_constCoeffDeriv1]
    have hiff : multiDeg β = k ↔ β = Finsupp.single (0 : Fin 1) k :=
      ⟨fun h ↦ Finsupp.ext fun i ↦ by
        rw [Fin.eq_zero i]; rw [multiDeg_eq_sum, Fin.sum_univ_one] at h; simp [h],
       fun h ↦ by rw [h, multiDeg_single]⟩
    by_cases hb : β = Finsupp.single (0 : Fin 1) k
    · rw [ite_eq_left (hiff.mpr hb), ite_eq_left hb, mul_one, hb]
    · rw [ite_eq_right (mt hiff.mp hb), ite_eq_right hb, mul_zero]
  exact smul_constCoeffDeriv1_notMem_posGenCone_of_three_le hlt htop <|
    hhom_eq ▸ (isClosed_constCoeffPosGenCone 1).mem_of_tendsto
      (tendsto_scaled_homogPartLie hk0 hdeg)
      (Filter.Eventually.mono self_mem_nhdsWithin fun lam (hlam : 0 < lam) ↦
        smul_mem_constCoeffPosGenCone (scaleConstCoeffLie_mem_posGenCone lam⁻¹ hA)
          (pow_nonneg hlam.le k))
private lemma coeff_homogeneous_pow_eq_zero {n k : ℕ} {q : ConstCoeffSeries n}
    (hq : ∀ β : Fin n →₀ ℕ, multiDeg β ≠ k → MvPowerSeries.coeff β q = 0) :
    ∀ (m : ℕ) (γ : Fin n →₀ ℕ), multiDeg γ ≠ m * k → MvPowerSeries.coeff γ (q ^ m) = 0 := by
  intro m; induction m with
  | zero =>
    intro γ hγ; rw [pow_zero, MvPowerSeries.coeff_one]; exact ite_eq_right fun h ↦ hγ (by simp [h])
  | succ m ih =>
    intro γ hγ; rw [pow_succ', constCoeffSeries_coeff_mul]; refine Finset.sum_eq_zero fun α hα ↦ ?_
    by_cases hαk : multiDeg α = k
    · rw [ih (γ - α) (fun hmk ↦ hγ <| by
        have := multiDeg_le_of_le (Finset.mem_Iic.mp hα)
        have := multiDeg_sub_of_le (Finset.mem_Iic.mp hα); rw [Nat.succ_mul]; omega), mul_zero]
    · rw [hq α hαk, zero_mul]
private lemma coeff_homogeneous_exp_eq_zero {n k : ℕ} (hk : 3 ≤ k) {B : constCoeffLieAlg n}
    (hhom : ∀ β : Fin n →₀ ℕ, multiDeg β ≠ k → MvPowerSeries.coeff β B.1 = 0)
    (hexp : constCoeffExp B ∈ constCoeffPosGroup n) :
    ∀ α : Fin n →₀ ℕ, multiDeg α = k → MvPowerSeries.coeff α B.1 = 0 := by
  obtain ⟨μ, _, _, _, hmom⟩ := (isMvMomentSeq_iff_exists_monomial_measure Set.univ _).mp
    (mem_constCoeffPosGroup_iff_isMvMomentSeq.mp hexp)
  have hae_coord : ∀ i : Fin n, ∀ᵐ x ∂μ, x i = 0 := fun i ↦ by
    let γ : Fin n →₀ ℕ := Finsupp.single i (2 * k + 2)
    have hndiv : ∀ m : ℕ, multiDeg γ ≠ m * k := fun m hm ↦ by
      rw [multiDeg_single] at hm; have : 2 < m := by nlinarith
      have : m < 3 := by nlinarith
      omega
    have hexp_γ : MvPowerSeries.coeff γ (constCoeffExp B).val = 0 := by
      rw [coeff_constCoeffExp]; exact Finset.sum_eq_zero fun m _ ↦ by
        rw [coeff_homogeneous_pow_eq_zero hhom m γ (hndiv m), mul_zero]
    have hprod_eq : (fun x : Fin n → ℝ ↦ ∏ j : Fin n, x j ^ γ j) =
        fun x : Fin n → ℝ ↦ x i ^ (2 * k + 2) := funext fun x ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [γ, Finsupp.single_eq_same]
      rw [Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm], mul_one]
    obtain ⟨hint, heq⟩ := hmom γ; rw [hprod_eq] at hint; rw [hprod_eq, hexp_γ, mul_zero] at heq
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ by
      change 0 ≤ x i ^ (2 * k + 2); rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
      exact pow_nonneg (sq_nonneg _) _) hint).mp heq] with x hx using eq_zero_of_pow_eq_zero hx
  intro α hαk; have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0, multiDeg_zero] at hαk; omega
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, α i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hα0 (Finsupp.ext hall)
  have hint0 : ∫ x : Fin n → ℝ, (∏ j : Fin n, x j ^ α j) ∂μ = 0 := by
    rw [integral_congr_ae (f := fun x : Fin n → ℝ ↦ ∏ j : Fin n, x j ^ α j) (g := 0) (by
      filter_upwards [hae_coord i₀] with x hx
        using Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hx, zero_pow hi₀]))]; simp
  have hexp_α : MvPowerSeries.coeff α (constCoeffExp B).val = MvPowerSeries.coeff α B.1 := by
    rw [coeff_constCoeffExp, Finset.sum_eq_single 1]
    · simp
    · intro m _ hm1; rw [coeff_homogeneous_pow_eq_zero hhom m α (fun heq ↦ hm1 <| by
        rw [hαk] at heq
        exact (Nat.mul_right_cancel (by omega) (by linarith : 1 * k = m * k)).symm), mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  have hval := (hmom α).2; rw [hint0, hexp_α] at hval
  exact (mul_eq_zero.mp hval.symm).resolve_left (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))
/-- For $|\alpha| \ge 3$ and $c \ne 0$, $\exp(c \partial^\alpha) \notin \mathfrak{D}_{c,+}$. -/
theorem constCoeffExp_smul_derivLie_notMem_posGroup_of_three_le {n : ℕ} {α : Fin n →₀ ℕ}
    (hα : 3 ≤ multiDeg α) {c : ℝ} (hc : c ≠ 0) : constCoeffExp (c • constCoeffDerivLie α
      (by intro h0; rw [h0, multiDeg_zero] at hα; omega)) ∉ constCoeffPosGroup n := fun hmem ↦ by
  have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0, multiDeg_zero] at hα; omega
  have hzero := coeff_homogeneous_exp_eq_zero hα (B := c • constCoeffDerivLie α hα0)
    (fun β hβ ↦ by have hne : β ≠ α := fun h ↦ hβ (h ▸ rfl); simp [hne]) hmem α rfl
  simp only [SetLike.val_smul, map_smul, smul_eq_mul, coeff_constCoeffDerivLie, ite_true,
    mul_one] at hzero; exact hc hzero
theorem smul_constCoeffDerivLie_notMem_posGenCone_of_three_le {n : ℕ} {α : Fin n →₀ ℕ}
    (hα : 3 ≤ multiDeg α) {c : ℝ} (hc : c ≠ 0) :
    c • constCoeffDerivLie α (by intro h0; rw [h0, multiDeg_zero] at hα; omega) ∉
      constCoeffPosGenCone n := fun hmem ↦
  constCoeffExp_smul_derivLie_notMem_posGroup_of_three_le hα hc
    (by simpa using mem_constCoeffPosGenCone_iff.mp hmem 1 zero_le_one)
theorem constCoeffDerivLie_notMem_posGenCone_of_three_le {n : ℕ} {α : Fin n →₀ ℕ}
    (hα : 3 ≤ multiDeg α) :
    constCoeffDerivLie α (by intro h0; rw [h0, multiDeg_zero] at hα; omega) ∉
      constCoeffPosGenCone n := by
  simpa using smul_constCoeffDerivLie_notMem_posGenCone_of_three_le hα one_ne_zero
/-- **Finite-Order Generator Degree Bound (Multivariate)**: if $A \in \mathfrak{d}_{c,+}$ has
finite differential order, then every coefficient of total degree $|\alpha| \ge 3$ vanishes. -/
theorem coeff_eq_zero_of_mem_constCoeffPosGenCone_of_finite_order {n : ℕ}
    {A : constCoeffLieAlg n} {d : ℕ}
    (hdeg : ∀ β : Fin n →₀ ℕ, d < multiDeg β → MvPowerSeries.coeff β A.1 = 0)
    (hA : A ∈ constCoeffPosGenCone n) {α : Fin n →₀ ℕ} (hα : 3 ≤ multiDeg α) :
    MvPowerSeries.coeff α A.1 = 0 := by
  suffices hdesc : ∀ (r : ℕ) (β : Fin n →₀ ℕ), 3 ≤ multiDeg β → d - r < multiDeg β →
      MvPowerSeries.coeff β A.1 = 0 from hdesc d α hα (by omega)
  intro r; induction r with
  | zero => intro β _ hβ; exact hdeg β (by omega)
  | succ r ih =>
    intro β hβ3 hβ; by_cases htop : multiDeg β = d - r
    · have hk0 : 0 < multiDeg β := by omega
      have hmem : homogPartLie (multiDeg β) hk0 A ∈ constCoeffPosGenCone n :=
        (isClosed_constCoeffPosGenCone n).mem_of_tendsto
          (tendsto_scaled_homogPartLie hk0 fun γ hγ ↦ ih γ (by omega) (by omega))
          (Filter.Eventually.mono self_mem_nhdsWithin fun lam (hlam : 0 < lam) ↦
            smul_mem_constCoeffPosGenCone (scaleConstCoeffLie_mem_posGenCone lam⁻¹ hA)
              (pow_nonneg hlam.le _))
      have hz := coeff_homogeneous_exp_eq_zero hβ3 (B := homogPartLie (multiDeg β) hk0 A)
        (fun γ hγ ↦ by rw [coeff_homogPartLie, ite_eq_right hγ])
        (by simpa using mem_constCoeffPosGenCone_iff.mp hmem 1 zero_le_one) β rfl
      rwa [coeff_homogPartLie, ite_eq_left rfl] at hz
    · exact ih β hβ3 (by omega)
/-- For $n \ge 1$, the cone $\mathfrak{d}_{c,+}$ contains a nonzero generator. -/
theorem exists_ne_zero_mem_constCoeffPosGenCone (n : ℕ) [NeZero n] :
    ∃ A ∈ constCoeffPosGenCone n, A ≠ 0 := by
  let A := constCoeffDerivLie (Finsupp.single (0 : Fin n) 1)
    (Finsupp.single_ne_zero.mpr one_ne_zero)
  refine ⟨A, mem_constCoeffPosGenCone_iff.mpr fun t _ ↦
    constCoeffExp_smul_derivSingle_mem_posGroup 0 t, fun h0 ↦ ?_⟩
  have hc := congrArg (fun u : constCoeffLieAlg n ↦
    MvPowerSeries.coeff (Finsupp.single (0 : Fin n) 1) u.1) h0
  simp [A] at hc
/-- For $n \ge 1$, $\mathfrak{d}_{c,+}$ is a proper subset of $\mathfrak{d}_c$. -/
theorem exists_notMem_constCoeffPosGenCone (n : ℕ) [NeZero n] :
    ∃ B : constCoeffLieAlg n, B ∉ constCoeffPosGenCone n :=
  ⟨_, constCoeffDerivLie_notMem_posGenCone_of_three_le (α := Finsupp.single (0 : Fin n) 3)
    (by simp)⟩
end ExamplesAndFiniteOrder

/-! ### 4. Polynomial Time-Evolution PDE Characterization -/

section PosPDE
variable {n : ℕ}

private lemma coeff_constCoeffToPolyOp_eq_sum_le (q : ConstCoeffSeries n) {d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ d) (β : Fin n →₀ ℕ) :
    (constCoeffToPolyOp n q p).coeff β =
      ∑ γ ∈ multiIndexLe n d, MvPowerSeries.coeff γ q * (iterPDeriv γ p).coeff β := by
  rw [constCoeffToPolyOp_apply, diffOpOfCoeffs_eq_sum_le _ p hp, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [← smul_eq_C_mul, coeff_smul, smul_eq_mul]

/-- Coordinatewise derivative of $\exp(t A)$: $\frac{d}{dt}(\exp(t A))_\gamma|_{t = t_0} =
(A \exp(t_0 A))_\gamma$. -/
theorem hasDerivAt_coeff_constCoeffExp (A : constCoeffLieAlg n) (γ : Fin n →₀ ℕ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ MvPowerSeries.coeff γ (constCoeffExp (t • A)).val)
      (MvPowerSeries.coeff γ (A.1 * (constCoeffExp (t₀ • A)).val)) t₀ := by
  let g : ℝ → ℝ := fun h ↦ MvPowerSeries.coeff γ (constCoeffExp ((t₀ + h) • A)).val
  have hshift : g = fun h : ℝ ↦ ∑ α ∈ Finset.Iic γ,
      MvPowerSeries.coeff α (constCoeffExp (t₀ • A)).val *
        MvPowerSeries.coeff (γ - α) (constCoeffExp (h • A)).val := funext fun h ↦ by
    dsimp only [g]; rw [add_smul, constCoeffExp_add, constCoeffGroup_mul_val,
      constCoeffSeries_coeff_mul]
  have hderiv0 : HasDerivAt g (MvPowerSeries.coeff γ (A.1 * (constCoeffExp (t₀ • A)).val)) 0 := by
    rw [hshift]; have hd := HasDerivAt.fun_sum (u := Finset.Iic γ) fun α _ ↦
      (hasDerivAt_coeff_constCoeffExp_zero A (γ - α)).const_mul
        (MvPowerSeries.coeff α (constCoeffExp (t₀ • A)).val)
    rwa [← constCoeffSeries_coeff_mul, mul_comm] at hd
  let φ : ℝ → ℝ := fun t ↦ t - t₀
  have h0 : HasDerivAt g (MvPowerSeries.coeff γ (A.1 * (constCoeffExp (t₀ • A)).val)) (φ t₀) := by
    simpa [φ] using hderiv0
  have hc := h0.comp t₀ ((hasDerivAt_id t₀).sub_const t₀)
  rw [mul_one] at hc; simpa [g, φ, Function.comp_def] using hc

/-- Coordinatewise time derivative of $p_t = \exp(t A) p_0$:
$\partial_t (p_t)_\beta = (A p_t)_\beta$. -/
theorem hasDerivAt_constCoeffExp_poly (A : constCoeffLieAlg n) (p₀ : MvPolynomial (Fin n) ℝ)
    (β : Fin n →₀ ℕ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (constCoeffToPolyOp n (constCoeffExp (t • A)).val p₀).coeff β)
      ((constCoeffToPolyOp n A.1 (constCoeffToPolyOp n (constCoeffExp (t₀ • A)).val p₀)).coeff β)
      t₀ := by
  rw [show (fun t : ℝ ↦ (constCoeffToPolyOp n (constCoeffExp (t • A)).val p₀).coeff β) =
      fun t : ℝ ↦ ∑ γ ∈ multiIndexLe n p₀.totalDegree,
        MvPowerSeries.coeff γ (constCoeffExp (t • A)).val * (iterPDeriv γ p₀).coeff β from
    funext fun _ ↦ coeff_constCoeffToPolyOp_eq_sum_le _ le_rfl β]
  have hd := HasDerivAt.fun_sum (u := multiIndexLe n p₀.totalDegree) fun γ _ ↦
    (hasDerivAt_coeff_constCoeffExp A γ t₀).mul_const ((iterPDeriv γ p₀).coeff β)
  rwa [← coeff_constCoeffToPolyOp_eq_sum_le _ le_rfl β, map_mul, mul_apply_eq_comp] at hd

private lemma isSol_constCoeffExp_poly (A : constCoeffLieAlg n) {d : ℕ}
    {p₀ : MvPolynomial (Fin n) ℝ} (hp₀ : p₀.totalDegree ≤ d) :
    (∀ t : ℝ, (constCoeffToPolyOp n (constCoeffExp (t • A)).val p₀).totalDegree ≤ d) ∧
      constCoeffToPolyOp n (constCoeffExp ((0 : ℝ) • A)).val p₀ = p₀ ∧
      ∀ (t : ℝ) (β : Fin n →₀ ℕ),
        HasDerivAt (fun s : ℝ ↦ (constCoeffToPolyOp n (constCoeffExp (s • A)).val p₀).coeff β)
          ((constCoeffToPolyOp n A.1
            (constCoeffToPolyOp n (constCoeffExp (t • A)).val p₀)).coeff β) t :=
  ⟨fun _ ↦ constCoeffToPolyOp_preserves_totalDegree _ d p₀ hp₀,
    by rw [zero_smul, constCoeffExp_zero, constCoeffGroup_one_val, map_one, one_apply_eq_self],
    fun t β ↦ hasDerivAt_constCoeffExp_poly A p₀ β t⟩

/-- **Existence and Uniqueness of Bounded-Degree Solutions to $\partial_t p = A p$**: for $\deg p_0
\le d$, $t \mapsto \exp(t A) p_0$ is the unique curve of degree $\le d$ solving $p(0) = p_0$ and
$\partial_t p_t = A p_t$. -/
theorem existsUnique_constCoeff_pde_solution (A : constCoeffLieAlg n) {d : ℕ}
    {p₀ : MvPolynomial (Fin n) ℝ} (hp₀ : p₀.totalDegree ≤ d) :
    ∃! p : ℝ → MvPolynomial (Fin n) ℝ,
      (∀ t : ℝ, (p t).totalDegree ≤ d) ∧ p 0 = p₀ ∧
      ∀ (t : ℝ) (β : Fin n →₀ ℕ), HasDerivAt (fun s : ℝ ↦ (p s).coeff β)
        ((constCoeffToPolyOp n A.1 (p t)).coeff β) t := by
  refine ⟨fun t ↦ constCoeffToPolyOp n (constCoeffExp (t • A)).val p₀,
    isSol_constCoeffExp_poly A hp₀, ?_⟩
  rintro q ⟨hq_deg, hq0, hq_deriv⟩; funext t
  let v : ℝ → MvPolynomial (Fin n) ℝ :=
    fun s ↦ constCoeffToPolyOp n (constCoeffExp ((-s) • A)).val (q s)
  have hv_coeff_eq : ∀ β : Fin n →₀ ℕ, (v t).coeff β = (v 0).coeff β := fun β ↦ by
    have hiter_c : ∀ (γ : Fin n →₀ ℕ) (r : MvPolynomial (Fin n) ℝ), (iterPDeriv γ r).coeff β =
        ((multiFactorial γ : ℝ) * ((γ.prod fun j k ↦ (β j + k).choose k : ℕ) : ℝ)) *
          r.coeff (β + γ) := fun γ r ↦ by
      rw [iterPDeriv_def, LinearMap.smul_apply, coeff_smul, MvPolynomial.hasseDeriv_coeff,
        nsmul_eq_mul, mul_assoc]
    have hzero_deriv : ∀ s₀ : ℝ, HasDerivAt (fun s : ℝ ↦ (v s).coeff β) 0 s₀ := fun s₀ ↦ by
      rw [show (fun s : ℝ ↦ (v s).coeff β) = fun s : ℝ ↦ ∑ γ ∈ multiIndexLe n d,
          MvPowerSeries.coeff γ (constCoeffExp ((-s) • A)).val * (iterPDeriv γ (q s)).coeff β from
        funext fun s ↦ coeff_constCoeffToPolyOp_eq_sum_le _ (hq_deg s) β]
      have hd := HasDerivAt.fun_sum (u := multiIndexLe n d) fun γ _ ↦
        (show HasDerivAt (fun s : ℝ ↦ MvPowerSeries.coeff γ (constCoeffExp ((-s) • A)).val)
            (- MvPowerSeries.coeff γ (A.1 * (constCoeffExp ((-s₀) • A)).val)) s₀ by
          simpa [Function.comp_def] using
            (hasDerivAt_coeff_constCoeffExp A γ (-s₀)).comp s₀ (hasDerivAt_id s₀).neg).mul
        (show HasDerivAt (fun s : ℝ ↦ (iterPDeriv γ (q s)).coeff β)
            ((iterPDeriv γ (constCoeffToPolyOp n A.1 (q s₀))).coeff β) s₀ by
          simp_rw [hiter_c γ]; exact (hq_deriv s₀ (β + γ)).const_mul _)
      have hcancel : (∑ γ ∈ multiIndexLe n d,
          (- MvPowerSeries.coeff γ (A.1 * (constCoeffExp ((-s₀) • A)).val) *
              (iterPDeriv γ (q s₀)).coeff β +
            MvPowerSeries.coeff γ (constCoeffExp ((-s₀) • A)).val *
              (iterPDeriv γ (constCoeffToPolyOp n A.1 (q s₀))).coeff β)) = 0 := by
        simp_rw [neg_mul]; rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← coeff_constCoeffToPolyOp_eq_sum_le _ (hq_deg s₀) β,
          ← coeff_constCoeffToPolyOp_eq_sum_le _
            (constCoeffToPolyOp_preserves_totalDegree A.1 d (q s₀) (hq_deg s₀)) β,
          mul_comm A.1, map_mul, mul_apply_eq_comp, neg_add_cancel]
      rwa [hcancel] at hd
    exact is_const_of_deriv_eq_zero (fun s ↦ (hzero_deriv s).differentiableAt)
      (fun s ↦ (hzero_deriv s).deriv) t 0
  have hv_eq : v t = p₀ := by
    rw [MvPolynomial.ext _ _ hv_coeff_eq]; dsimp only [v]
    rw [neg_zero, zero_smul, constCoeffExp_zero, constCoeffGroup_one_val, map_one,
      one_apply_eq_self, hq0]
  calc q t
      = constCoeffToPolyOp n ((constCoeffExp (t • A) * constCoeffExp ((-t) • A)).val) (q t) := by
        rw [← constCoeffExp_add, ← add_smul, add_neg_cancel, zero_smul, constCoeffExp_zero,
          constCoeffGroup_one_val, map_one, one_apply_eq_self]
    _ = constCoeffToPolyOp n (constCoeffExp (t • A)).val (v t) := by
        rw [constCoeffGroup_mul_val, map_mul, mul_apply_eq_comp]
    _ = constCoeffToPolyOp n (constCoeffExp (t • A)).val p₀ := by rw [hv_eq]

/-- **Polynomial PDE Evolution Characterization (Corollary 110)**: $A \in \mathfrak{d}_{c,+}$
iff for every $p_0 \in \mathrm{Pos}(\mathbb{R}^n)$, the unique bounded-degree solution $p_t$ of
$\partial_t p = A p$, $p(0) = p_0$, satisfies $p_t \in \mathrm{Pos}(\mathbb{R}^n)$ for all
$t \ge 0$. -/
theorem mem_constCoeffPosGenCone_iff_posPDE {A : constCoeffLieAlg n} :
    A ∈ constCoeffPosGenCone n ↔
      ∀ p₀ ∈ MvPolynomial.posCone Set.univ, ∀ p : ℝ → MvPolynomial (Fin n) ℝ,
        (∀ t : ℝ, (p t).totalDegree ≤ p₀.totalDegree) → p 0 = p₀ →
        (∀ (t : ℝ) (β : Fin n →₀ ℕ), HasDerivAt (fun s : ℝ ↦ (p s).coeff β)
          ((constCoeffToPolyOp n A.1 (p t)).coeff β) t) →
        ∀ t : ℝ, 0 ≤ t → p t ∈ MvPolynomial.posCone Set.univ := by
  refine ⟨fun hA p₀ hp₀ p hdeg hp0 hderiv t ht ↦ ?_,
    fun h ↦ mem_constCoeffPosGenCone_iff.mpr fun t ht ↦ ?_⟩
  · obtain ⟨_, _, huniq⟩ := existsUnique_constCoeff_pde_solution A (p₀ := p₀) le_rfl
    rw [congrFun ((huniq p ⟨hdeg, hp0, hderiv⟩).trans
      (huniq _ (isSol_constCoeffExp_poly A le_rfl)).symm) t]
    exact (mem_constCoeffPosGroup_iff.mp (mem_constCoeffPosGenCone_iff.mp hA t ht)).apply_mem hp₀
  · rw [mem_constCoeffPosGroup_iff, isPositivityPreserver_def, isKPositivityPreserver_iff_mapsTo]
    intro p₀ hp₀; obtain ⟨hdeg, hp0, hderiv⟩ := isSol_constCoeffExp_poly A (p₀ := p₀) le_rfl
    exact h p₀ hp₀ _ hdeg hp0 hderiv t ht

end PosPDE

/-! ### 5. Divisible and Infinitely Divisible Measures -/

section InfinitelyDivisibleMeasures
variable {n : ℕ}

/-- A Borel measure $\mu$ on $\mathbb{R}^n$ is *divisible by $k \in \mathbb{N}$* if $\mu = \nu^{*k}$
for some Borel measure $\nu$ on $\mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
def IsDivisibleByMeasure (k : ℕ) (μ : Measure (Fin n → ℝ)) : Prop :=
  ∃ ν : Measure (Fin n → ℝ), ν.convolutionPower k = μ
theorem isDivisibleByMeasure_def (k : ℕ) (μ : Measure (Fin n → ℝ)) :
    IsDivisibleByMeasure k μ ↔ ∃ ν : Measure (Fin n → ℝ), ν.convolutionPower k = μ := by rfl
@[simp, grind =] theorem isDivisibleByMeasure_iff {k : ℕ} {μ : Measure (Fin n → ℝ)} :
    IsDivisibleByMeasure k μ ↔ ∃ ν : Measure (Fin n → ℝ), ν.convolutionPower k = μ := by rfl

/-- A Borel measure $\mu$ on $\mathbb{R}^n$ is *infinitely divisible* if it is divisible by every
positive integer $k \ge 1$. -/
@[nolint defsWithUnderscore]
def IsInfinitelyDivisibleMeasure (μ : Measure (Fin n → ℝ)) : Prop :=
  ∀ k : ℕ, 0 < k → IsDivisibleByMeasure k μ
theorem isInfinitelyDivisibleMeasure_def (μ : Measure (Fin n → ℝ)) :
    IsInfinitelyDivisibleMeasure μ ↔ ∀ k : ℕ, 0 < k → IsDivisibleByMeasure k μ := by rfl
@[simp, grind =] theorem isInfinitelyDivisibleMeasure_iff {μ : Measure (Fin n → ℝ)} :
    IsInfinitelyDivisibleMeasure μ ↔ ∀ k : ℕ, 0 < k → IsDivisibleByMeasure k μ := by rfl

private lemma convolutionPower_univ_of_sfinite (ν : Measure (Fin n → ℝ)) [SFinite ν] (k : ℕ) :
    ν.convolutionPower k Set.univ = (ν Set.univ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Measure.convolutionPower_succ, pow_succ, ← ih]
    change Measure.map (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 + p.2)
      ((ν.convolutionPower k).prod ν) Set.univ = _
    rw [Measure.map_apply (by fun_prop : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 + p.2)
      MeasurableSet.univ, show (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 + p.2) ⁻¹' Set.univ =
        Set.univ ×ˢ Set.univ by ext ⟨_, _⟩; simp, Measure.prod_prod]

/-- Any $k$-th convolution root ($k > 0$) of a probability measure on $\mathbb{R}^n$ is itself a
probability measure. -/
theorem isProbabilityMeasure_of_convolutionPower_eq {μ ν : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) (hpow : ν.convolutionPower k = μ) :
    IsProbabilityMeasure ν := by
  have hsfin : SFinite ν := by
    by_contra hns; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hzero : ν.convolutionPower (m + 1) = 0 := by
      rw [Measure.convolutionPower_succ]
      change Measure.map (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 + p.2)
        ((ν.convolutionPower m).prod ν) = 0
      rw [Measure.prod_eq_zero_of_not_sfinite hns, Measure.map_zero]
    have h1 : (0 : Measure (Fin n → ℝ)) Set.univ = 1 := by rw [← hzero, hpow, measure_univ]
    simp at h1
  have hu : (ν Set.univ) ^ k = 1 := by
    rw [← convolutionPower_univ_of_sfinite ν k, hpow, measure_univ]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; refine ⟨?_⟩
  rcases lt_trichotomy (ν Set.univ) 1 with hlt | heq | hgt
  · exact absurd (lt_of_le_of_lt (hu ▸ (pow_succ' (ν Set.univ) m ▸
      mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hlt.le))) hlt) (lt_irrefl _)
  · exact heq
  · exact absurd (lt_of_lt_of_le hgt (hu ▸ (pow_succ' (ν Set.univ) m ▸
      le_mul_of_one_le_right zero_le (one_le_pow₀ hgt.le)))) (lt_irrefl _)

theorem isInfinitelyDivisible_iff_prob_and_measure {μ : Measure (Fin n → ℝ)} :
    ProbabilityTheory.IsInfinitelyDivisible μ ↔
      IsProbabilityMeasure μ ∧ IsInfinitelyDivisibleMeasure μ := by
  rw [ProbabilityTheory.isInfinitelyDivisible_iff, isInfinitelyDivisibleMeasure_iff]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun k hk ↦ let ⟨ν, _, hν⟩ := h k hk; ⟨ν, hν⟩⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, fun k hk ↦ let ⟨ν, hν⟩ := h k hk
      ⟨ν, isProbabilityMeasure_of_convolutionPower_eq hk hν, hν⟩⟩⟩

/-- For any probability measure $\mu$ on $\mathbb{R}^n$, `IsInfinitelyDivisibleMeasure μ` is
equivalent to `ProbabilityTheory.IsInfinitelyDivisible` of its pushforward to
`EuclideanSpace ℝ (Fin n)`. -/
theorem isInfinitelyDivisibleMeasure_iff_map_euclideanSpace {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] : IsInfinitelyDivisibleMeasure μ ↔
      ProbabilityTheory.IsInfinitelyDivisible (μ.map (WithLp.equiv 2 (Fin n → ℝ)).symm) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  change IsInfinitelyDivisibleMeasure μ ↔ ProbabilityTheory.IsInfinitelyDivisible (μ.map e.symm)
  refine ⟨fun h ↦ (isInfinitelyDivisible_iff_prob_and_measure.mpr ⟨inferInstance, h⟩).map
    e.symm.toLinearMap.toAddMonoidHom e.symm.continuous.measurable, fun h ↦ ?_⟩
  have hid := h.map e.toLinearMap.toAddMonoidHom e.continuous.measurable
  change ProbabilityTheory.IsInfinitelyDivisible ((μ.map e.symm).map e) at hid
  rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
    show (e : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) ∘ e.symm = id from funext e.apply_symm_apply,
    Measure.map_id] at hid
  exact (isInfinitelyDivisible_iff_prob_and_measure.mp hid).2

end InfinitelyDivisibleMeasures

/-! ### 6. Infinitely Divisible Representing Measure Characterization -/

section InfinitelyDivisibleCharacterization
variable {n : ℕ}

private lemma isMvMomentMeasure_of_integrable_monomials {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ]
    (hmon : ∀ α : Fin n →₀ ℕ, Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μ) :
    ProbabilityTheory.IsMvMomentMeasure
      (mvRieszFunctional fun α ↦ ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂μ) Set.univ μ := by
  rw [ProbabilityTheory.isMvMomentMeasure_iff]
  refine ⟨inferInstance, inferInstance, inferInstance, by simp, fun p ↦ ?_⟩
  have hsum : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) =
      fun x ↦ ∑ α ∈ p.support, p.coeff α * ∏ i : Fin n, x i ^ α i :=
    funext fun x ↦ by rw [MvPolynomial.eval_eq']
  refine ⟨hsum ▸ integrable_finsetSum p.support fun α _ ↦ (hmon α).const_mul (p.coeff α), ?_⟩
  rw [hsum, integral_finsetSum p.support fun α _ ↦ (hmon α).const_mul (p.coeff α),
    mvRieszFunctional_def]; exact Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul]

private def radialWeightPoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  1 + ∑ i : Fin n, (MvPolynomial.X i) ^ 2
private lemma eval_radialWeightPoly (x : Fin n → ℝ) :
    MvPolynomial.eval x (radialWeightPoly n) = 1 + ∑ i : Fin n, (x i) ^ 2 := by
  simp [radialWeightPoly]
private lemma one_le_eval_radialWeightPoly (x : Fin n → ℝ) :
    1 ≤ MvPolynomial.eval x (radialWeightPoly n) := by
  rw [eval_radialWeightPoly]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (x i)]
private lemma abs_monomial_le_radialWeightPoly_pow (x : Fin n → ℝ) (α : Fin n →₀ ℕ) :
    |∏ i : Fin n, x i ^ α i| ≤ (MvPolynomial.eval x (radialWeightPoly n)) ^ multiDeg α := by
  rw [Finset.abs_prod, multiDeg_eq_sum, ← Finset.prod_pow_eq_pow_sum]; gcongr with i
  rw [abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ _; rw [eval_radialWeightPoly]
  linarith [sq_nonneg (|x i| - 1), abs_nonneg (x i), sq_abs (x i),
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)]
private lemma abs_sub_clamp_le_sq_div {y R : ℝ} (hR : 0 < R) :
    |y - max (-R) (min R y)| ≤ y ^ 2 / R := by
  rcases le_total y (-R) with h1 | h1
  · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1, abs_of_nonpos (by linarith),
      le_div_iff₀ hR]; nlinarith
  · rcases le_total R y with h2 | h2
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith), le_div_iff₀ hR]
      nlinarith
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; positivity
private lemma convolutionPower_mul (μ : Measure (Fin n → ℝ)) [SFinite μ] (a b : ℕ) :
    (μ.convolutionPower a).convolutionPower b = μ.convolutionPower (a * b) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Measure.convolutionPower_succ, ih, Nat.mul_succ, Measure.convolutionPower_add]
private lemma charFunDual_convolutionPower (ω : Measure (Fin n → ℝ)) [IsProbabilityMeasure ω]
    (l : ℕ) (u : StrongDual ℝ (Fin n → ℝ)) :
    charFunDual (ω.convolutionPower l) u = (charFunDual ω u) ^ l := by
  induction l with
  | zero => rw [Measure.convolutionPower_zero, pow_zero, charFunDual_apply, integral_dirac]; simp
  | succ l ih => rw [Measure.convolutionPower_succ, charFunDual_conv, ih, pow_succ]

private lemma extract_subseq_moment_and_charFunDual (B : ConstCoeffGroup n)
    {μ : ℕ → Measure (Fin n → ℝ)}
    (hμ : ∀ k, IsMvMomentMeasure (mvRieszFunctional (constCoeffMomentSeq B.val)) univ (μ k)) :
    ∃ (ν : Measure (Fin n → ℝ)) (φ : ℕ → ℕ), IsProbabilityMeasure ν ∧ StrictMono φ ∧
      IsMvMomentMeasure (mvRieszFunctional (constCoeffMomentSeq B.val)) univ ν ∧
      ∀ u : StrongDual ℝ (Fin n → ℝ),
        Tendsto (fun k ↦ charFunDual (μ (φ k)) u) atTop (𝓝 (charFunDual ν u)) := by
  have hprob : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ isProbabilityMeasure_of_isMvMomentMeasure_constCoeffGroup B (hμ k)
  let μP : ℕ → ProbabilityMeasure (Fin n → ℝ) := fun k ↦ ⟨μ k, hprob k⟩
  let S : Set (Measure (Fin n → ℝ)) :=
    {((η : ProbabilityMeasure (Fin n → ℝ)) : Measure (Fin n → ℝ)) | η ∈ range μP}
  let C₀ : ℝ := mvRieszFunctional (constCoeffMomentSeq B.val) (radialWeightPoly n)
  have htight : IsTightMeasureSet S := by
    rw [isTightMeasureSet_iff_tendsto_measure_compl_closedBall (0 : Fin n → ℝ)]
    have hupper : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C₀ / (1 + r ^ 2))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto).comp <|
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [mem_atTop (0 : ℝ)] with r hr
    refine iSup₂_le fun x ⟨_, ⟨k, rfl⟩, hx⟩ ↦ ?_; subst hx
    change (μ k) (Metric.closedBall 0 r)ᶜ ≤ ENNReal.ofReal (C₀ / (1 + r ^ 2))
    obtain ⟨_, _, _, _, hrep_k⟩ := (isMvMomentMeasure_iff _ univ (μ k)).mp (hμ k)
    let Er : Set (Fin n → ℝ) := (Metric.closedBall 0 r)ᶜ
    have hpt : ∀ z ∈ Er, 1 + r ^ 2 ≤ eval z (radialWeightPoly n) := fun z hz ↦ by
      obtain ⟨i, hi⟩ : ∃ i : Fin n, r < |z i| := by
        by_contra! hall
        exact hz (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hr).mpr hall))
      rw [eval_radialWeightPoly]; nlinarith [sq_abs (z i), abs_nonneg (z i),
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)]
    have hineq : (1 + r ^ 2) * (μ k).real Er ≤ C₀ :=
      calc (1 + r ^ 2) * (μ k).real Er
          = ∫ _ in Er, (1 + r ^ 2) ∂(μ k) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in Er, eval z (radialWeightPoly n) ∂(μ k) :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              (hrep_k (radialWeightPoly n)).1.integrableOn
              Metric.isClosed_closedBall.isOpen_compl.measurableSet hpt
        _ ≤ ∫ z, eval z (radialWeightPoly n) ∂(μ k) :=
            setIntegral_le_integral (hrep_k (radialWeightPoly n)).1
              (ae_of_all _ fun z ↦ zero_le_one.trans (one_le_eval_radialWeightPoly z))
        _ = C₀ := (hrep_k (radialWeightPoly n)).2.symm
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ k) Er)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by positivity)).mpr hineq)
  obtain ⟨νP, _, φ, hφ, hconv⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (fun k ↦ subset_closure (mem_range_self k))
  let ν : Measure (Fin n → ℝ) := (νP : Measure (Fin n → ℝ)); have _ : IsProbabilityMeasure ν := νP.2
  refine ⟨ν, φ, νP.prop, hφ, ?_, fun u ↦ ?_⟩
  · rw [isMvMomentMeasure_iff]
    refine ⟨inferInstance, inferInstance, inferInstance, by simp, fun p ↦ ?_⟩
    have hp_cont := p.continuous_eval
    let M₂ : ℝ := mvRieszFunctional (constCoeffMomentSeq B.val) (p ^ 2)
    let fm : ℕ → (Fin n → ℝ) →ᵇ ℝ := fun m ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ min (m : ℝ) ((eval x p) ^ 2)) (continuous_const.min (hp_cont.pow 2)) m fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg m) (sq_nonneg _))]
        exact min_le_left _ _
    have hfm : ∀ (m : ℕ) (x : Fin n → ℝ), fm m x = min (m : ℝ) ((eval x p) ^ 2) := fun _ _ ↦ rfl
    have hfm_le : ∀ m : ℕ, ∫ x, fm m x ∂ν ≤ M₂ := fun m ↦ le_of_tendsto'
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv (fm m)) fun k ↦ by
        obtain ⟨_, _, _, _, hrep_k⟩ := (isMvMomentMeasure_iff _ univ (μ (φ k))).mp (hμ (φ k))
        have _ : IsProbabilityMeasure (μ (φ k)) := hprob (φ k)
        exact (integral_mono ((fm m).integrable (μ (φ k))) (hrep_k (p ^ 2)).1 fun x ↦ by
          rw [hfm, map_pow]; exact min_le_right _ _).trans_eq (hrep_k (p ^ 2)).2.symm
    have hlint_sq : ∫⁻ x, ENNReal.ofReal ((eval x p) ^ 2) ∂ν ≤ ENNReal.ofReal M₂ :=
      calc ∫⁻ x, ENNReal.ofReal ((eval x p) ^ 2) ∂ν
          ≤ ∫⁻ x, (⨆ m : ℕ, ENNReal.ofReal (fm m x)) ∂ν := lintegral_mono fun x ↦
            le_iSup_of_le (Nat.ceil ((eval x p) ^ 2)) (by rw [hfm, min_eq_right (Nat.le_ceil _)])
        _ = ⨆ m : ℕ, ∫⁻ x, ENNReal.ofReal (fm m x) ∂ν :=
            lintegral_iSup (fun m ↦ (fm m).continuous.measurable.ennreal_ofReal)
              (fun _ _ hm _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hm)))
        _ ≤ ENNReal.ofReal M₂ := iSup_le fun m ↦ by
            rw [← ofReal_integral_eq_lintegral_ofReal ((fm m).integrable ν)
              (ae_of_all _ fun _ ↦ le_min (Nat.cast_nonneg m) (sq_nonneg _))]
            exact ENNReal.ofReal_le_ofReal (hfm_le m)
    have hp2_int : Integrable (fun x ↦ (eval x p) ^ 2) ν := ⟨(hp_cont.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr
        (lt_of_le_of_lt hlint_sq ENNReal.ofReal_lt_top)⟩
    have hp2_le : ∫ x, (eval x p) ^ 2 ∂ν ≤ M₂ := by
      have hM2_nn : 0 ≤ M₂ :=
        (integral_nonneg fun _ ↦ le_min (Nat.cast_nonneg 0) (sq_nonneg _)).trans (hfm_le 0)
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hp_cont.pow 2).aestronglyMeasurable, ← ENNReal.toReal_ofReal hM2_nn]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_sq
    have hp_int : Integrable (fun x ↦ eval x p) ν :=
      ((integrable_const (1 : ℝ)).add hp2_int).mono' hp_cont.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|eval x p| - 1), abs_nonneg (eval x p), sq_abs (eval x p)])
    refine ⟨hp_int, eq_of_forall_dist_le fun ε hε ↦ ?_⟩
    let R : ℝ := (2 * |M₂| + 1) / ε; have hR : 0 < R := div_pos (by positivity) hε
    let gR : (Fin n → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ max (-R) (min R (eval x p)))
      (continuous_const.max (continuous_const.min hp_cont)) R fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hgR : ∀ x, gR x = max (-R) (min R (eval x p)) := fun _ ↦ rfl
    have hclamp : ∀ (η : Measure (Fin n → ℝ)) [IsProbabilityMeasure η],
        Integrable (fun x ↦ eval x p) η → Integrable (fun x ↦ (eval x p) ^ 2) η →
        |∫ x, eval x p ∂η - ∫ x, gR x ∂η| ≤ (∫ x, (eval x p) ^ 2 ∂η) / R := fun η _ h1 h2 ↦ by
      rw [← integral_sub h1 (gR.integrable η), ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans <|
        (integral_mono (h1.sub (gR.integrable η)).norm (h2.div_const R) fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, Pi.sub_apply, hgR]
          exact abs_sub_clamp_le_sq_div hR).trans_eq (integral_div R _)
    have hdiff_ν : |∫ x, gR x ∂ν - ∫ x, eval x p ∂ν| ≤ M₂ / R := by
      rw [abs_sub_comm]
      exact (hclamp ν hp_int hp2_int).trans (div_le_div_of_nonneg_right hp2_le hR.le)
    have hdiff_lim : |mvRieszFunctional (constCoeffMomentSeq B.val) p - ∫ x, gR x ∂ν| ≤ M₂ / R := by
      refine le_of_tendsto' ((tendsto_const_nhds.sub
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv gR)).abs) fun k ↦ ?_
      obtain ⟨_, _, _, _, hrep_k⟩ := (isMvMomentMeasure_iff _ univ (μ (φ k))).mp (hμ (φ k))
      have _ : IsProbabilityMeasure (μ (φ k)) := hprob (φ k)
      change |mvRieszFunctional (constCoeffMomentSeq B.val) p - ∫ x, gR x ∂(μ (φ k))| ≤ M₂ / R
      have hp2k : Integrable (fun x ↦ (eval x p) ^ 2) (μ (φ k)) := by
        have h := (hrep_k (p ^ 2)).1; simp_rw [map_pow] at h; exact h
      rw [(hrep_k p).2]; exact (hclamp (μ (φ k)) (hrep_k p).1 hp2k).trans_eq (by
        simp_rw [← map_pow]; rw [← (hrep_k (p ^ 2)).2])
    rw [Real.dist_eq]; have h2M : 2 * (M₂ / R) ≤ ε :=
      calc 2 * (M₂ / R) = (2 * M₂) / R := (mul_div_assoc 2 M₂ R).symm
        _ ≤ (2 * |M₂| + 1) / R := div_le_div_of_nonneg_right (by linarith [le_abs_self M₂]) hR.le
        _ = ε := by dsimp only [R]; field_simp
    linarith [abs_sub_le (mvRieszFunctional (constCoeffMomentSeq B.val) p) (∫ x, gR x ∂ν)
      (∫ x, eval x p ∂ν)]
  · let eu : (Fin n → ℝ) →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ Complex.exp ((u x : ℂ) * Complex.I)) (by fun_prop) 1 fun _ ↦
        (Complex.norm_exp_ofReal_mul_I _).le
    simp_rw [charFunDual_apply,
      show ∀ x, Complex.exp ((u x : ℂ) * Complex.I) = eu x from fun _ ↦ rfl]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hconv eu

private lemma exists_infDiv_momentMeasure_of_mem_posGenCone {A : constCoeffLieAlg n}
    (hA : A ∈ constCoeffPosGenCone n) : ∃ μ : Measure (Fin n → ℝ),
      IsMvMomentMeasure (mvRieszFunctional (constCoeffMomentSeq (constCoeffExp A).val)) univ μ ∧
        IsInfinitelyDivisibleMeasure μ := by
  have hex : ∀ k : ℕ, ∃ ρ : Measure (Fin n → ℝ), IsMvMomentMeasure
      (mvRieszFunctional (constCoeffMomentSeq
        (constCoeffExp (((k.factorial : ℝ)⁻¹) • A)).val)) univ ρ := fun k ↦ by
    simpa [constCoeffMomentSeq_def] using mem_constCoeffPosGroup_iff_isMvMomentSeq.mp
      (mem_constCoeffPosGenCone_iff.mp hA _ (by positivity))
  choose ρ hρ using hex
  let μ : ℕ → Measure (Fin n → ℝ) := fun k ↦ (ρ k).convolutionPower k.factorial
  have hμ : ∀ k : ℕ, IsMvMomentMeasure
      (mvRieszFunctional (constCoeffMomentSeq (constCoeffExp A).val)) univ (μ k) := fun k ↦ by
    have hpow : (constCoeffExp (((k.factorial : ℝ)⁻¹) • A)) ^ k.factorial = constCoeffExp A := by
      rw [← constCoeffExp_nsmul, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]
    simpa [μ, ← constCoeffMomentSeq_pow, hpow] using
      isMvMomentMeasure_convolutionPower (hρ k) k.factorial
  obtain ⟨ν, φ, _, hφ, hν_mom, hν_char⟩ :=
    extract_subseq_moment_and_charFunDual (constCoeffExp A) hμ
  refine ⟨ν, hν_mom, isInfinitelyDivisibleMeasure_iff.mpr fun l hl ↦ ?_⟩
  let q : ℕ → ℕ := fun i ↦ (φ (l + i)).factorial / l
  have hql : ∀ i : ℕ, q i * l = (φ (l + i)).factorial := fun i ↦
    Nat.div_mul_cancel (Nat.dvd_factorial hl (le_trans (Nat.le_add_right l i) (hφ.id_le _)))
  let η : ℕ → Measure (Fin n → ℝ) := fun i ↦ (ρ (φ (l + i))).convolutionPower (q i)
  have hη : ∀ i : ℕ, IsMvMomentMeasure
      (mvRieszFunctional (constCoeffMomentSeq (constCoeffExp ((l : ℝ)⁻¹ • A)).val)) univ (η i) :=
    fun i ↦ by
      have hpow : (constCoeffExp ((((φ (l + i)).factorial : ℝ)⁻¹) • A)) ^ (q i) =
          constCoeffExp ((l : ℝ)⁻¹ • A) := by
        have h1 : (q i : ℝ) * (l : ℝ) = ((φ (l + i)).factorial : ℝ) := by exact_mod_cast hql i
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
        have hf0 : ((φ (l + i)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [← constCoeffExp_nsmul, smul_smul, show (q i : ℝ) * (((φ (l + i)).factorial : ℝ)⁻¹) =
          (l : ℝ)⁻¹ by field_simp; linarith]
      simpa [η, ← constCoeffMomentSeq_pow, hpow] using
        isMvMomentMeasure_convolutionPower (hρ (φ (l + i))) (q i)
  obtain ⟨ω, ψ, _, hψ, _, hω_char⟩ :=
    extract_subseq_moment_and_charFunDual (constCoeffExp ((l : ℝ)⁻¹ • A)) hη
  refine ⟨ω, Measure.ext_of_charFunDual (funext fun u ↦ ?_)⟩
  have h1 : Tendsto (fun j ↦ charFunDual (μ (φ (l + ψ j))) u) atTop
      (𝓝 (charFunDual (ω.convolutionPower l) u)) := by
    rw [show (fun j ↦ charFunDual (μ (φ (l + ψ j))) u) =
        fun j ↦ (charFunDual (η (ψ j)) u) ^ l from funext fun j ↦ by
      have _ : IsProbabilityMeasure (ρ (φ (l + ψ j))) :=
        isProbabilityMeasure_of_isMvMomentMeasure_constCoeffGroup _ (hρ _)
      rw [← show (η (ψ j)).convolutionPower l = μ (φ (l + ψ j)) by
        dsimp only [η, μ]; rw [convolutionPower_mul, hql], charFunDual_convolutionPower],
      charFunDual_convolutionPower]
    exact (hω_char u).pow l
  exact tendsto_nhds_unique h1 <|
    (hν_char u).comp (tendsto_atTop_mono (fun j ↦ Nat.le_add_left (ψ j) l) hψ.tendsto_atTop)

private lemma mem_posGenCone_of_exists_infDiv_momentMeasure {A : constCoeffLieAlg n}
    (hex : ∃ μ : Measure (Fin n → ℝ),
      IsMvMomentMeasure (mvRieszFunctional (constCoeffMomentSeq (constCoeffExp A).val)) univ μ ∧
      IsInfinitelyDivisibleMeasure μ) : A ∈ constCoeffPosGenCone n := by
  obtain ⟨μ₁, hμ₁_mom, hμ₁_div⟩ := hex
  have _ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_of_isMvMomentMeasure_constCoeffGroup (constCoeffExp A) hμ₁_mom
  obtain ⟨_, _, _, _, hrep₁⟩ := (isMvMomentMeasure_iff _ univ μ₁).mp hμ₁_mom
  have hw_cont := (radialWeightPoly n).continuous_eval
  have hunit : ∀ k : ℕ, 0 < k → constCoeffExp ((k : ℝ)⁻¹ • A) ∈ constCoeffPosGroup n :=
    fun k hk ↦ by
      obtain ⟨ν, hpow⟩ := isInfinitelyDivisibleMeasure_iff.mp hμ₁_div k hk
      have _ : IsProbabilityMeasure ν := isProbabilityMeasure_of_convolutionPower_eq hk hpow
      let ρ : Measure (Fin n → ℝ) := ν.convolutionPower (k - 1)
      obtain ⟨R, hR⟩ : ∃ R : ℕ, 0 < ρ (Metric.closedBall 0 (R : ℝ)) := by
        by_contra! hall
        have huniv : (⋃ R : ℕ, Metric.closedBall (0 : Fin n → ℝ) (R : ℝ)) = univ :=
          eq_univ_of_forall fun x ↦
            mem_iUnion.mpr ⟨Nat.ceil ‖x‖, mem_closedBall_zero_iff.mpr (Nat.le_ceil _)⟩
        exact zero_ne_one ((huniv ▸ measure_iUnion_null fun R ↦
          le_antisymm (hall R) zero_le).symm.trans measure_univ)
      let C : ℝ := 2 + 2 * (n : ℝ) * (R : ℝ) ^ 2; have hC_pos : 0 < C := by positivity
      have hdom_shift : ∀ x y : Fin n → ℝ, x ∈ Metric.closedBall 0 (R : ℝ) →
          eval y (radialWeightPoly n) ≤ C * eval (x + y) (radialWeightPoly n) := fun x y hx ↦ by
        have hsum : ∑ i : Fin n, (y i) ^ 2 ≤
            2 * (∑ i : Fin n, (x i + y i) ^ 2) + 2 * (n : ℝ) * (R : ℝ) ^ 2 :=
          calc ∑ i : Fin n, (y i) ^ 2
              ≤ ∑ i : Fin n, (2 * (x i + y i) ^ 2 + 2 * (R : ℝ) ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ by
                  have hxi : |x i| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm x i).trans
                    (mem_closedBall_zero_iff.mp hx)
                  nlinarith [sq_nonneg (x i + y i + x i), sq_abs (x i),
                    pow_le_pow_left₀ (abs_nonneg _) hxi 2]
            _ = _ := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]; ring
        rw [eval_radialWeightPoly, eval_radialWeightPoly]; simp only [Pi.add_apply]; dsimp only [C]
        nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (x i + y i),
          (by positivity : 0 ≤ (n : ℝ) * (R : ℝ) ^ 2)]
      have hν_w_int :
          ∀ d : ℕ, Integrable (fun y : Fin n → ℝ ↦ (eval y (radialWeightPoly n)) ^ d) ν :=
        fun d ↦ by
          have hwd_meas : Measurable (fun z : Fin n → ℝ ↦
              ENNReal.ofReal ((eval z (radialWeightPoly n)) ^ d)) :=
            (hw_cont.pow d).measurable.ennreal_ofReal
          have hconv_eq := Measure.lintegral_convolutionPower_succ ν (k - 1) _ hwd_meas
          rw [Nat.sub_add_cancel hk, hpow] at hconv_eq
          have hμ1_lt : (∫⁻ z, ENNReal.ofReal ((eval z (radialWeightPoly n)) ^ d) ∂μ₁) < ⊤ := by
            have hint_d := (hrep₁ (radialWeightPoly n ^ d)).1; simp only [map_pow] at hint_d
            exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦
              pow_nonneg (zero_le_one.trans (one_le_eval_radialWeightPoly z)) d)).mp hint_d.2
          let K₀ : ℝ≥0∞ := ENNReal.ofReal (C⁻¹ ^ d) *
            ∫⁻ y, ENNReal.ofReal ((eval y (radialWeightPoly n)) ^ d) ∂ν
          have hprod_le : K₀ * ρ (Metric.closedBall 0 (R : ℝ)) ≤
              ∫⁻ z, ENNReal.ofReal ((eval z (radialWeightPoly n)) ^ d) ∂μ₁ := by
            rw [hconv_eq, ← setLIntegral_const (Metric.closedBall 0 (R : ℝ)) K₀]
            refine (setLIntegral_mono' Metric.isClosed_closedBall.measurableSet
              fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
            dsimp only [K₀]; rw [← lintegral_const_mul _ hwd_meas]; refine lintegral_mono fun y ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
            have hpow_d := pow_le_pow_left₀ (zero_le_one.trans (one_le_eval_radialWeightPoly y))
              (hdom_shift x y hx) d
            rw [mul_pow] at hpow_d
            exact (mul_le_mul_of_nonneg_left hpow_d (by positivity)).trans_eq
              (by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hC_pos.ne', one_pow, one_mul])
          have hν_lt : (∫⁻ y, ENNReal.ofReal ((eval y (radialWeightPoly n)) ^ d) ∂ν) < ⊤ := by
            by_contra htop; rw [not_lt, top_le_iff] at htop
            have hK_top : K₀ = ⊤ := by
              dsimp only [K₀]
              rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
            rw [hK_top, ENNReal.top_mul hR.ne'] at hprod_le
            exact not_top_lt (lt_of_le_of_lt hprod_le hμ1_lt)
          exact ⟨(hw_cont.pow d).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _
            fun y ↦ pow_nonneg (zero_le_one.trans (one_le_eval_radialWeightPoly y)) d)).mpr hν_lt⟩
      have hν_mon_int :
          ∀ α : Fin n →₀ ℕ, Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i ^ α i) ν :=
        fun α ↦ (hν_w_int (multiDeg α)).mono'
          (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow (α i)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ abs_monomial_le_radialWeightPoly_pow y α)
      let sν : (Fin n →₀ ℕ) → ℝ := fun α ↦ ∫ y : Fin n → ℝ, (∏ i : Fin n, y i ^ α i) ∂ν
      have hsν0 : sν 0 = 1 := by simp [sν]
      have hν_mom : IsMvMomentMeasure (mvRieszFunctional sν) univ ν :=
        isMvMomentMeasure_of_integrable_monomials hν_mon_int
      let Bk : ConstCoeffGroup n := constCoeffGroupOfMomentSeq hsν0
      have hBk_pow_mom : IsMvMomentMeasure (mvRieszFunctional (constCoeffMomentSeq (Bk ^ k).val))
          univ μ₁ := by
        have hconv_mom := isMvMomentMeasure_convolutionPower hν_mom k
        rwa [hpow, ← constCoeffMomentSeq_constCoeffGroupOfMomentSeq hsν0,
          ← constCoeffMomentSeq_pow] at hconv_mom
      have hBk_pow_eq : Bk ^ k = constCoeffExp A := by
        apply ConstCoeffGroup.ext; ext α
        obtain ⟨_, _, _, _, hrep_Bk⟩ := (isMvMomentMeasure_iff _ univ μ₁).mp hBk_pow_mom
        have heq_p := (hrep_Bk (monomial α 1)).2.trans (hrep₁ (monomial α 1)).2.symm
        simp only [mvRieszFunctional_monomial, one_mul, constCoeffMomentSeq_apply] at heq_p
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)) heq_p
      have hlog : constCoeffLog Bk = (k : ℝ)⁻¹ • A := by
        have h1 := congrArg constCoeffLog hBk_pow_eq
        rw [constCoeffLog_pow, constCoeffLog_constCoeffExp] at h1
        rw [← h1, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), one_smul]
      rw [← hlog, constCoeffExp_constCoeffLog, mem_constCoeffPosGroup_iff_isMvMomentSeq,
        ← constCoeffMomentSeq_def, constCoeffMomentSeq_constCoeffGroupOfMomentSeq hsν0]
      exact ⟨ν, hν_mom⟩
  have hrat : ∀ (m k : ℕ), 0 < k →
      constCoeffExp (((m : ℝ) / (k : ℝ)) • A) ∈ constCoeffPosGroup n := fun m k hk ↦ by
    rw [div_eq_mul_inv, ← smul_smul, constCoeffExp_nsmul]
    exact pow_mem_constCoeffPosGroup (hunit k hk) m
  rw [mem_constCoeffPosGenCone_iff]; intro t ht
  let rm : ℕ → ℝ := fun m ↦ (Nat.floor (((m + 1 : ℕ) : ℝ) * t) : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hrm_tend : Tendsto rm atTop (𝓝 t) := by
    have hlo_t : Tendsto (fun m : ℕ ↦ t - 1 / ((m : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t tendsto_const_nhds
      (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun m ↦ ?_)
    · have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      dsimp only [rm]; rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl,
        le_div_iff₀ hm1, sub_mul, div_mul_cancel₀ _ hm1.ne', mul_comm t]
      linarith [Nat.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * t)]
    · have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      exact (div_le_iff₀' hm1).mpr (Nat.floor_le (mul_nonneg hm1.le ht))
  have hexp_tend :
      Tendsto (fun m ↦ constCoeffExp (rm m • A)) atTop (𝓝 (constCoeffExp (t • A))) := by
    refine (continuous_constCoeffExp n).continuousAt.tendsto.comp <| tendsto_subtype_rng.mpr ?_
    rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro α; simpa using hrm_tend.mul_const (MvPowerSeries.coeff α A.1)
  exact (isClosed_constCoeffPosGroup n).mem_of_tendsto hexp_tend
    (Eventually.of_forall fun m ↦ hrat _ (m + 1) (Nat.succ_pos m))

/-- Direct equivalence between $A \in \mathfrak{d}_{c,+}$ and existence of an infinitely divisible
representing measure for $\exp(A)$ (Theorem 111, `(i) ↔ (ii)`). -/
theorem mem_constCoeffPosGenCone_iff_exists_infinitelyDivisibleMeasure {A : constCoeffLieAlg n} :
    A ∈ constCoeffPosGenCone n ↔ ∃ μ : Measure (Fin n → ℝ), IsMvMomentMeasure
      (mvRieszFunctional (fun α ↦ (multiFactorial α : ℝ) *
        MvPowerSeries.coeff α (constCoeffExp A).val)) univ μ ∧ IsInfinitelyDivisibleMeasure μ := by
  simpa only [constCoeffMomentSeq_def] using
    ⟨exists_infDiv_momentMeasure_of_mem_posGenCone, mem_posGenCone_of_exists_infDiv_momentMeasure⟩

/-- **Infinitely Divisible Representing Measure Characterization
(Theorem 111)**: $A \in \mathfrak{d}_{c,+}$ iff $\exp(A)$, $\exp(t A)$
for some $t > 0$, or $\exp(t A)$ for all $t > 0$ has an infinitely divisible moment measure. -/
theorem infinitelyDivisibleMeasure_tfae (A : constCoeffLieAlg n) :
    List.TFAE
      [A ∈ constCoeffPosGenCone n,
       ∃ μ : Measure (Fin n → ℝ), IsMvMomentMeasure (mvRieszFunctional fun α ↦
         (multiFactorial α : ℝ) * MvPowerSeries.coeff α (constCoeffExp A).val) univ μ ∧
         IsInfinitelyDivisibleMeasure μ,
       ∃ t : ℝ, 0 < t ∧ ∃ μ : Measure (Fin n → ℝ), IsMvMomentMeasure (mvRieszFunctional fun α ↦
         (multiFactorial α : ℝ) * MvPowerSeries.coeff α (constCoeffExp (t • A)).val) univ μ ∧
         IsInfinitelyDivisibleMeasure μ,
       ∀ t : ℝ, 0 < t → ∃ μ : Measure (Fin n → ℝ), IsMvMomentMeasure (mvRieszFunctional fun α ↦
         (multiFactorial α : ℝ) * MvPowerSeries.coeff α (constCoeffExp (t • A)).val) univ μ ∧
         IsInfinitelyDivisibleMeasure μ] := by
  tfae_have 1 → 4 := fun hA t ht ↦ mem_constCoeffPosGenCone_iff_exists_infinitelyDivisibleMeasure.mp
    (smul_mem_constCoeffPosGenCone hA ht.le)
  tfae_have 4 → 2 := fun h4 ↦ by simpa using h4 1 zero_lt_one
  tfae_have 2 → 3 := fun h2 ↦ ⟨1, zero_lt_one, by simpa using h2⟩
  tfae_have 3 → 1 := fun ⟨t, ht, hμ⟩ ↦ by
    simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using smul_mem_constCoeffPosGenCone
      (mem_constCoeffPosGenCone_iff_exists_infinitelyDivisibleMeasure.mpr hμ) (inv_nonneg.mpr ht.le)
  tfae_finish

end InfinitelyDivisibleCharacterization

/-! ### 7. Compact-Support Obstruction, Uniform Cube Example, and Strict Log Inclusion -/

section CompactSupportAndCube
variable {n : ℕ}

/-- Every Dirac point measure $\delta_a$ on $\mathbb{R}^n$ is infinitely divisible. -/
theorem isInfinitelyDivisibleMeasure_dirac (a : Fin n → ℝ) :
    IsInfinitelyDivisibleMeasure (Measure.dirac a) :=
  isInfinitelyDivisibleMeasure_iff.mpr fun k hk ↦ ⟨Measure.dirac ((k : ℝ)⁻¹ • a), by
    rw [Measure.convolutionPower_dirac]; congr 1; funext i
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), one_mul]⟩

/-- **Compact-Support Infinite Divisibility Theorem (Klenke)**: a compactly supported probability
measure $\mu$ on $\mathbb{R}^n$ is infinitely divisible iff $\mu = \delta_a$ for some $a$. -/
theorem isInfinitelyDivisibleMeasure_iff_exists_dirac_of_compactSupport {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] (hsupp : ∃ K : Set (Fin n → ℝ), IsCompact K ∧ μ Kᶜ = 0) :
    IsInfinitelyDivisibleMeasure μ ↔ ∃ a : Fin n → ℝ, μ = Measure.dirac a := by
  refine ⟨fun hdiv ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ isInfinitelyDivisibleMeasure_dirac a⟩
  obtain ⟨K, hK, hμK⟩ := hsupp; obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : Fin n → ℝ)
  let R : ℝ := max R₀ 0
  have hμ_ball : μ (Metric.closedBall 0 R)ᶜ = 0 := measure_mono_null (compl_subset_compl.mpr
    (hKR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0)))) hμK
  have hae_coord : ∀ i : Fin n, ∀ᵐ x ∂μ, x i = ∫ y, y i ∂μ := fun i ↦ by
    let Li : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hLi_μ : MemLp Li 2 μ := MemLp.of_bound Li.continuous.aestronglyMeasurable R <|
      ae_iff.mpr <| measure_mono_null (show {a | ¬ ‖Li a‖ ≤ R} ⊆ (Metric.closedBall 0 R)ᶜ from
        fun x hx hx_ball ↦ hx ((norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp hx_ball)))
        hμ_ball
    have hvar_le : ∀ k : ℕ, 0 < k → Var[Li; μ] ≤ 4 * R ^ 2 / (k : ℝ) := fun k hk ↦ by
      obtain ⟨ν, hpow⟩ := isInfinitelyDivisibleMeasure_iff.mp hdiv k hk
      have _ : IsProbabilityMeasure ν := isProbabilityMeasure_of_convolutionPower_eq hk hpow
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hsum_law := Measure.map_sum_pi_eq_convolutionPower (ι := Fin k) ν
      rw [Fintype.card_fin, hpow] at hsum_law
      have hsum_compl : ((Measure.pi fun _ : Fin k ↦ ν)
          ((fun w : Fin k → (Fin n → ℝ) ↦ ∑ j : Fin k, w j) ⁻¹' (Metric.closedBall 0 R)ᶜ)) = 0 := by
        rw [← Measure.map_apply (by fun_prop) Metric.isClosed_closedBall.isOpen_compl.measurableSet,
          hsum_law, hμ_ball]
      have htail : ∀ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ z, L z ≤ ‖z‖) →
          ν {x : Fin n → ℝ | R / (k : ℝ) < L x} = 0 := fun L hL ↦ by
        have hpi : (Measure.pi fun _ : Fin k ↦ ν)
            (Set.pi univ fun _ : Fin k ↦ {x : Fin n → ℝ | R / (k : ℝ) < L x}) =
            (ν {x : Fin n → ℝ | R / (k : ℝ) < L x}) ^ k := by
          rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hp : (ν {x : Fin n → ℝ | R / (k : ℝ) < L x}) ^ k ≤ 0 := by
          rw [← hpi, ← hsum_compl]; refine measure_mono fun w hw ↦ ?_
          simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le]
          refine (?_ : R < L (∑ j : Fin k, w j)).trans_le (hL _); rw [map_sum]
          calc R = ∑ _ : Fin k, (R / (k : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  mul_div_cancel₀ _ hk_pos.ne']
            _ < ∑ j : Fin k, L (w j) := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩
                fun j _ ↦ hw j (mem_univ j)
        by_contra hne; exact pow_ne_zero k hne (le_antisymm hp zero_le)
      have hS₁ := htail (LinearMap.proj i) fun z ↦
        (le_abs_self (z i)).trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm z i)
      have hS₂ := htail (-LinearMap.proj i) fun z ↦
        (neg_le_abs (z i)).trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm z i)
      have hae_ν : ∀ᵐ x ∂ν, ‖Li x‖ ≤ R / (k : ℝ) := by
        rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hS₁ hS₂)
        exact lt_abs.mp (by simpa [Li, ContinuousLinearMap.proj_apply, Real.norm_eq_abs] using hx :
          R / (k : ℝ) < |x i|)
      have hLi_ν : MemLp Li 2 ν :=
        MemLp.of_bound Li.continuous.aestronglyMeasurable (R / (k : ℝ)) hae_ν
      have hmean_le : ‖∫ y, Li y ∂ν‖ ≤ R / (k : ℝ) :=
        (norm_integral_le_of_norm_le_const hae_ν).trans (by simp)
      have hvar_ν : Var[Li; ν] ≤ (2 * (R / (k : ℝ))) ^ 2 := by
        rw [variance_eq_integral hLi_ν.aemeasurable]
        refine (integral_mono_ae (hLi_ν.sub (memLp_const _)).integrable_sq
          (integrable_const ((2 * (R / (k : ℝ))) ^ 2)) ?_).trans_eq (by simp)
        filter_upwards [hae_ν] with x hx; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
          (Real.norm_eq_abs _ ▸ (norm_sub_le _ _).trans (by linarith)) 2
      have hcov := Measure.covariance_convolutionPower ν Li Li hLi_ν hLi_ν k
      rw [hpow, covariance_self hLi_μ.aemeasurable, covariance_self hLi_ν.aemeasurable] at hcov
      rw [hcov]; exact (mul_le_mul_of_nonneg_left hvar_ν hk_pos.le).trans_eq (by field_simp; ring)
    have ht0 : Tendsto (fun m : ℕ ↦ 4 * R ^ 2 * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * R ^ 2)
    have hvar0 : Var[Li; μ] = 0 := le_antisymm (ge_of_tendsto' ht0 fun m ↦ by
      simpa [div_eq_mul_inv] using hvar_le (m + 1) (Nat.succ_pos m)) (variance_nonneg Li μ)
    exact ae_eq_integral_of_variance_eq_zero hLi_μ hvar0
  let a : Fin n → ℝ := fun i ↦ ∫ y, y i ∂μ
  have hcompl : μ ({a} : Set (Fin n → ℝ))ᶜ = 0 := ae_iff.mp <| by
    rw [← ae_all_iff] at hae_coord; filter_upwards [hae_coord] with x hx using funext hx
  have hsing : μ {a} = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (s := ({a} : Set (Fin n → ℝ)))
      (measurableSet_singleton a)
    rwa [hcompl, add_zero, measure_univ] at h1
  refine ⟨a, Measure.ext fun E hE ↦ ?_⟩; by_cases ha : a ∈ E
  · simp [Measure.dirac_apply' a hE, ha, le_antisymm
      (measure_univ (μ := μ) ▸ measure_mono (subset_univ E))
      (hsing ▸ measure_mono (singleton_subset_iff.mpr ha))]
  · simp [Measure.dirac_apply' a hE, ha, measure_mono_null
      (show E ⊆ ({a} : Set (Fin n → ℝ))ᶜ from fun x hx hxa ↦
        ha (mem_singleton_iff.mp hxa ▸ hx)) hcompl]

/-- Specialization of Klenke's theorem to `IsCompact (Measure.support μ)`. -/
theorem isInfinitelyDivisibleMeasure_iff_exists_dirac_of_isCompact_support
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (hsupp : IsCompact (Measure.support μ)) :
    IsInfinitelyDivisibleMeasure μ ↔ ∃ a : Fin n → ℝ, μ = Measure.dirac a :=
  isInfinitelyDivisibleMeasure_iff_exists_dirac_of_compactSupport
    ⟨Measure.support μ, hsupp, μ.measure_compl_support⟩

/-- The unit cube $[0, 1]^n \subseteq \mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
def unitCube (n : ℕ) : Set (Fin n → ℝ) := Icc 0 1
/-- The uniform probability measure on $[0, 1]^n$. -/
@[nolint defsWithUnderscore]
def uniformCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  (volume : Measure (Fin n → ℝ)).restrict (unitCube n)
instance instIsProbabilityMeasureUniformCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure n) := by
  rw [isProbabilityMeasure_iff, uniformCubeMeasure, Measure.restrict_apply_univ, unitCube,
    Real.volume_Icc_pi]; simp
private lemma uniformCubeMeasure_compl_unitCube (n : ℕ) :
    uniformCubeMeasure n (unitCube n)ᶜ = 0 := by
  rw [uniformCubeMeasure, unitCube, Measure.restrict_apply measurableSet_Icc.compl,
    compl_inter_self, measure_empty]
/-- Moment sequence of the uniform measure on $[0, 1]^n$. -/
@[nolint defsWithUnderscore]
def uniformCubeMomentSeq (n : ℕ) (α : Fin n →₀ ℕ) : ℝ :=
  ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂(uniformCubeMeasure n)
/-- `uniformCubeMeasure n` is an $\mathbb{R}^n$-moment measure for `uniformCubeMomentSeq n`. -/
theorem isMvMomentMeasure_uniformCubeMeasure (n : ℕ) :
    IsMvMomentMeasure (mvRieszFunctional (uniformCubeMomentSeq n)) univ (uniformCubeMeasure n) :=
  isMvMomentMeasure_of_integrable_monomials fun α ↦ by
    refine (integrable_const (1 : ℝ)).mono'
      (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow (α i)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (unitCube n))] with x hx
    rw [Real.norm_eq_abs, Finset.abs_prod,
      ← Finset.prod_const_one (s := (Finset.univ : Finset (Fin n)))]
    gcongr with i; rw [abs_pow, abs_of_nonneg (hx.1 i)]; exact pow_le_one₀ (hx.1 i) (hx.2 i)

/-- The constant-coefficient operator $U_n \in \mathfrak{D}_c$ represented by the uniform measure on
$[0, 1]^n$ (Example 113). -/
@[nolint defsWithUnderscore]
def uniformCubeOp (n : ℕ) : ConstCoeffGroup n :=
  constCoeffGroupOfMomentSeq (s := uniformCubeMomentSeq n) (by simp [uniformCubeMomentSeq])
theorem uniformCubeOp_mem_constCoeffPosGroup (n : ℕ) : uniformCubeOp n ∈ constCoeffPosGroup n := by
  rw [mem_constCoeffPosGroup_iff_isMvMomentSeq, ← constCoeffMomentSeq_def, uniformCubeOp,
    constCoeffMomentSeq_constCoeffGroupOfMomentSeq]
  exact ⟨uniformCubeMeasure n, isMvMomentMeasure_uniformCubeMeasure n⟩

/-- Determinacy of `uniformCubeOp n`: `uniformCubeMeasure n` is the unique $\mathbb{R}^n$-moment
measure representing `uniformCubeOp n`. -/
theorem eq_uniformCubeMeasure_of_isMvMomentMeasure {ν : Measure (Fin n → ℝ)}
    (hν : IsMvMomentMeasure (mvRieszFunctional (fun α ↦ (multiFactorial α : ℝ) *
      MvPowerSeries.coeff α (uniformCubeOp n).val)) univ ν) : ν = uniformCubeMeasure n := by
  rw [show (fun α ↦ (multiFactorial α : ℝ) * MvPowerSeries.coeff α (uniformCubeOp n).val) =
      uniformCubeMomentSeq n by
    rw [← constCoeffMomentSeq_def, uniformCubeOp,
      constCoeffMomentSeq_constCoeffGroupOfMomentSeq]] at hν
  exact eq_of_isRepresentingMeasure_mvPolynomial_of_compactSupport
    (K := unitCube n) isCompact_Icc (uniformCubeMeasure_compl_unitCube n)
    (isMvPolynomialRepresentingMeasure_iff _ _ |>.mpr
      ((isMvMomentMeasure_iff _ univ _).mp (isMvMomentMeasure_uniformCubeMeasure n)).2.2.2.2)
    (isMvPolynomialRepresentingMeasure_iff _ _ |>.mpr
      ((isMvMomentMeasure_iff _ univ _).mp hν).2.2.2.2)

/-- For $n \ge 1$, the uniform measure on $[0, 1]^n$ is not infinitely divisible. -/
theorem not_isInfinitelyDivisibleMeasure_uniformCubeMeasure (n : ℕ) [NeZero n] :
    ¬ IsInfinitelyDivisibleMeasure (uniformCubeMeasure n) := fun hdiv ↦ by
  obtain ⟨a, ha⟩ := (isInfinitelyDivisibleMeasure_iff_exists_dirac_of_compactSupport
    ⟨unitCube n, isCompact_Icc, uniformCubeMeasure_compl_unitCube n⟩).mp hdiv
  have h1 : uniformCubeMeasure n {a} = 1 := by rw [ha]; simp
  have h0 : uniformCubeMeasure n {a} ≤ 0 :=
    calc uniformCubeMeasure n {a}
        ≤ volume (Icc a a) := (Measure.restrict_apply_le _ _).trans
          (measure_mono fun x hx ↦ by subst hx; exact ⟨le_rfl, le_rfl⟩)
      _ = ∏ i : Fin n, ENNReal.ofReal (a i - a i) := Real.volume_Icc_pi
      _ = 0 := Finset.prod_eq_zero (Finset.mem_univ (0 : Fin n)) (by simp)
  exact zero_ne_one (le_antisymm h0 zero_le ▸ h1)

/-- For $n \ge 1$, $\log U_n \notin \mathfrak{d}_{c,+}$ despite $U_n \in \mathfrak{D}_{c,+}$
(Example 113). -/
theorem constCoeffLog_uniformCubeOp_notMem_constCoeffPosGenCone (n : ℕ) [NeZero n] :
    constCoeffLog (uniformCubeOp n) ∉ constCoeffPosGenCone n := fun hmem ↦ by
  obtain ⟨ν, hν_mom, hν_div⟩ :=
    mem_constCoeffPosGenCone_iff_exists_infinitelyDivisibleMeasure.mp hmem
  rw [constCoeffExp_constCoeffLog] at hν_mom
  exact not_isInfinitelyDivisibleMeasure_uniformCubeMeasure n
    (eq_uniformCubeMeasure_of_isMvMomentMeasure hν_mom ▸ hν_div)

/-- **Strict Inclusion $\mathfrak{d}_{c,+} \subsetneq \log \mathfrak{D}_{c,+}$
(Corollary 114)**: for $n \ge 1$, the cone of semigroup generators is a strict
subset of $\log \mathfrak{D}_{c,+}$. -/
theorem constCoeffPosGenCone_ssubset_image_constCoeffLog (n : ℕ) [NeZero n] :
    constCoeffPosGenCone n ⊂ constCoeffLog '' constCoeffPosGroup n :=
  ssubset_iff_subset_not_subset.mpr
    ⟨constCoeffPosGenCone_subset_image_constCoeffLog n, fun hsub ↦
      constCoeffLog_uniformCubeOp_notMem_constCoeffPosGenCone n
        (hsub ⟨uniformCubeOp n, uniformCubeOp_mem_constCoeffPosGroup n, rfl⟩)⟩

end CompactSupportAndCube
end Papers.arxiv_2602_10926
end
