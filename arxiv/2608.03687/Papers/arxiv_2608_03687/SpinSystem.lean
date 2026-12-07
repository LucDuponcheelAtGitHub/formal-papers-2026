module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the dependence of
   the zero-free region of a partition function on the external field", arXiv:2608.03687 (v2),
   https://arxiv.org/abs/2608.03687v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2608_03687.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2608_03687.ZeroFree

/-!
# Statistical Physics Interpretation: Spin Systems and External Fields (Section 1.4)

Formalization of Section `(1.4)` (`(1.4.1)–(1.4.5)`) of
`fields.tex`: $\pm 1$ spin configurations via
`ProbabilityTheory.isingSpin`, multi-spin complex Hamiltonians, partition functions, Gibbs weights,
the change of variables `(1.4.3)` to biased Boolean cubes, complex-field absorption, bridges to
`ProbabilityTheory.isingPartition`, and logarithmic/linear external-field zero-free regimes.

## Main declarations

* `Papers.arxiv_2608_03687.spinVec`: spin vector in $\{-1, 1\}^\iota$ via
  `ProbabilityTheory.isingSpin`.
* `Papers.arxiv_2608_03687.spinHamiltonian`,
  `Papers.arxiv_2608_03687.spinPartitionFunction`,
  `Papers.arxiv_2608_03687.gibbsProb`, `Papers.arxiv_2608_03687.fieldProb`,
  `Papers.arxiv_2608_03687.hatInteraction`: spin Hamiltonian, partition function, Gibbs measure,
  field Bernoulli parameter `(1.4.3)`, and Boolean-cube transformed interactions.
* `Papers.arxiv_2608_03687.spinPartitionFunction_eq_mul_integral`: identity `(1.4.3)`.
* `Papers.arxiv_2608_03687.spinPartitionFunction_complexField_eq`: absorption of imaginary
  external-field parts into single-spin interaction potentials (`fields.tex:141`).
* `Papers.arxiv_2608_03687.spinPartitionFunction_eq_isingPartition`: specialization bridge to
  the canonical `ProbabilityTheory.isingPartition`.
* `Papers.arxiv_2608_03687.spinPartitionFunction_ne_zero_of_subgaussian`,
  `Papers.arxiv_2608_03687.spinPartitionFunction_ne_zero_of_subgaussian_logField`,
  `Papers.arxiv_2608_03687.spinPartitionFunction_ne_zero_of_sparse`,
  `Papers.arxiv_2608_03687.spinPartitionFunction_ne_zero_of_sparse_explicitField`: zero-free
  regimes in both the logarithmic and linear external-field scaling regimes.

## Source correspondence

* `fields.tex`, Section `(1.4)` (`(1.4.1)–(1.4.5)`),
  `arXiv:2608.03687v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03687

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

section SpinBasics

theorem isingSpin_eq_two_mul_toNat_sub_one (b : Bool) :
    isingSpin b = 2 * (b.toNat : ℝ) - 1 := by
  cases b <;> norm_num

theorem isingSpin_eq_one_or_neg_one (b : Bool) :
    isingSpin b = 1 ∨ isingSpin b = -1 := by
  cases b <;> simp

theorem isingSpin_injective : Function.Injective isingSpin := by
  intro a b hab
  cases a <;> cases b <;> simp only [isingSpin_true, isingSpin_false] at hab
  all_goals first | rfl | norm_num at hab

/-- Spin configuration vector in `{-1, 1}^ι` corresponding to `ξ : ι → Bool`. -/
def spinVec {ι : Type*} (ξ : ι → Bool) : ι → ℝ := fun j ↦ isingSpin (ξ j)

theorem spinVec_def {ι : Type*} (ξ : ι → Bool) :
    spinVec ξ = fun j ↦ isingSpin (ξ j) := by
  rfl

@[simp, grind =]
theorem spinVec_apply {ι : Type*} (ξ : ι → Bool) (j : ι) :
    spinVec ξ j = isingSpin (ξ j) := by
  rfl

theorem spinVec_eq_two_mul_toNat_sub_one {ι : Type*} (ξ : ι → Bool) :
    spinVec ξ = fun j ↦ 2 * ((ξ j).toNat : ℝ) - 1 :=
  funext fun j ↦ isingSpin_eq_two_mul_toNat_sub_one (ξ j)

theorem spinVec_injective {ι : Type*} : Function.Injective (spinVec (ι := ι)) :=
  fun _ _ h ↦ funext fun j ↦ isingSpin_injective (congrFun h j)

theorem hammingDist_spinVec {ι : Type*} [Fintype ι] (ξ η : ι → Bool) :
    hammingDist (spinVec ξ) (spinVec η) = hammingDist ξ η := by
  classical
  simp only [hammingDist]
  congr 1
  ext j
  simp [spinVec_apply, isingSpin_injective.eq_iff]

theorem spinConfig_eq_range_spinVec {ι : Type*} (x : ι → ℝ)
    (hx : ∀ j, x j = 1 ∨ x j = -1) :
    ∃ ξ : ι → Bool, spinVec ξ = x := by
  classical
  refine ⟨fun j ↦ decide (x j = 1), funext fun j ↦ ?_⟩
  rcases hx j with hj | hj
  · simp [hj]
  · simp [hj]
    norm_num

end SpinBasics

section HamiltonianAndPartition

/-- Hamiltonian `H(x) = -∑_i φ_i(x) + α ∑_j x_j` (`fields.tex:107`). -/
def spinHamiltonian {ι : Type*} [Fintype ι] {m : ℕ}
    (φ : Fin m → (ι → ℝ) → ℂ) (α : ℂ) (x : ι → ℝ) : ℂ :=
  -(∑ i : Fin m, φ i x) + α * ∑ j : ι, (x j : ℂ)

theorem spinHamiltonian_def {ι : Type*} [Fintype ι] {m : ℕ}
    (φ : Fin m → (ι → ℝ) → ℂ) (α : ℂ) (x : ι → ℝ) :
    spinHamiltonian φ α x = -(∑ i : Fin m, φ i x) + α * ∑ j : ι, (x j : ℂ) := by
  rfl

/-- Spin-system partition function `Z(H, β) = ∑_{x ∈ {-1, 1}^ι} exp(-β H(x))`
(`fields.tex:112`). -/
noncomputable def spinPartitionFunction {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (φ : Fin m → (ι → ℝ) → ℂ) (α β : ℂ) : ℂ :=
  ∑ ξ : ι → Bool, Complex.exp (-β * spinHamiltonian φ α (spinVec ξ))

theorem spinPartitionFunction_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (φ : Fin m → (ι → ℝ) → ℂ) (α β : ℂ) :
    spinPartitionFunction φ α β =
      ∑ ξ : ι → Bool, Complex.exp (-β * spinHamiltonian φ α (spinVec ξ)) := by
  rfl

theorem spinPartitionFunction_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (φ : Fin m → (ι → ℝ) → ℂ) (α β : ℂ) :
    spinPartitionFunction φ α β = ∑ ξ : ι → Bool,
      Complex.exp (β * ∑ i : Fin m, φ i (spinVec ξ) -
        β * α * ∑ j : ι, (isingSpin (ξ j) : ℂ)) := by
  rw [spinPartitionFunction_def]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  congr 1
  simp only [spinHamiltonian_def, spinVec_apply]
  ring

/-- Gibbs weight `P(x) = exp(-β H(x)) / Z(H, β)` (`fields.tex:114`). -/
noncomputable def gibbsProb {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (φ : Fin m → (ι → ℝ) → ℂ) (α β : ℂ) (x : ι → ℝ) : ℂ :=
  Complex.exp (-β * spinHamiltonian φ α x) / spinPartitionFunction φ α β

theorem gibbsProb_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (φ : Fin m → (ι → ℝ) → ℂ) (α β : ℂ) (x : ι → ℝ) :
    gibbsProb φ α β x =
      Complex.exp (-β * spinHamiltonian φ α x) / spinPartitionFunction φ α β := by
  rfl

/-- The Gibbs weights sum to `1` over `{-1, 1}^ι` whenever `Z(H, β) ≠ 0`. -/
theorem sum_gibbsProb_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (φ : Fin m → (ι → ℝ) → ℂ) (α β : ℂ) (hz : spinPartitionFunction φ α β ≠ 0) :
    ∑ ξ : ι → Bool, gibbsProb φ α β (spinVec ξ) = 1 := by
  simp only [gibbsProb_def, ← Finset.sum_div, ← spinPartitionFunction_def]
  exact div_self hz

/-- Absorbing the imaginary part of a complex external field `α` into `n` single-spin interaction
terms leaves `spinPartitionFunction` invariant (`fields.tex:141`). -/
theorem spinPartitionFunction_complexField_eq {n m : ℕ}
    (φ : Fin m → (Fin n → ℝ) → ℂ) (α β : ℂ) :
    let φ' : Fin (m + n) → (Fin n → ℝ) → ℂ :=
      Fin.append φ (fun j x ↦ -(Complex.I * (α.im : ℂ)) * (x j : ℂ))
    spinPartitionFunction φ α β = spinPartitionFunction φ' (α.re : ℂ) β := by
  intro φ'
  rw [spinPartitionFunction_eq_sum, spinPartitionFunction_eq_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  congr 1
  have hre_im : α = (α.re : ℂ) + Complex.I * (α.im : ℂ) := by
    rw [mul_comm, Complex.re_add_im α]
  have happ : ∑ k : Fin (m + n), φ' k (spinVec ξ) =
      (∑ i : Fin m, φ i (spinVec ξ)) +
        ∑ j : Fin n, -(Complex.I * (α.im : ℂ)) * (isingSpin (ξ j) : ℂ) := by
    simp only [φ', Fin.sum_univ_add, Fin.append_left, Fin.append_right, spinVec_apply]
  rw [happ, ← Finset.mul_sum]
  calc β * ∑ i : Fin m, φ i (spinVec ξ) - β * α * ∑ j : Fin n, (isingSpin (ξ j) : ℂ)
      = β * ∑ i : Fin m, φ i (spinVec ξ) -
          β * ((α.re : ℂ) + Complex.I * (α.im : ℂ)) *
            ∑ j : Fin n, (isingSpin (ξ j) : ℂ) := by
        rw [← hre_im]
    _ = β * (∑ i : Fin m, φ i (spinVec ξ) +
          -(Complex.I * (α.im : ℂ)) * ∑ j : Fin n, (isingSpin (ξ j) : ℂ)) -
          β * (α.re : ℂ) * ∑ j : Fin n, (isingSpin (ξ j) : ℂ) := by
        ring

/-- Specialization bridge connecting Barvinok's `spinHamiltonian` and `spinPartitionFunction` on
pair couplings `(1/2) J_{j₁, j₂} x_{j₁} x_{j₂}` to `ProbabilityTheory.isingHamiltonian` and
`ProbabilityTheory.isingPartition` (`fields.tex:124`). -/
theorem spinPartitionFunction_eq_isingPartition {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) :
    let e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
    let φ : Fin (n * n) → (Fin n → ℝ) → ℂ := fun k x ↦
      (((1 / 2 : ℝ) * J (e k).1 (e k).2 * x (e k).1 * x (e k).2 : ℝ) : ℂ)
    spinPartitionFunction φ (α : ℂ) (β : ℂ) =
      (isingPartition β J (fun _ ↦ -α) : ℂ) := by
  intro e φ
  rw [spinPartitionFunction_def, isingPartition_def, Complex.ofReal_sum]
  convert Fintype.sum_congr (f := fun ξ : Fin n → Bool ↦
      Complex.exp (-(β : ℂ) * spinHamiltonian φ (α : ℂ) (spinVec ξ)))
    (g := fun ξ : Fin n → Bool ↦ (isingBoltzmannWeight β J (fun _ ↦ -α) ξ : ℂ)) fun ξ ↦ ?_
  rw [isingBoltzmannWeight_def, Complex.ofReal_exp]
  congr 1
  rw [spinHamiltonian_def, isingHamiltonian_def]
  have hpair : ∑ k : Fin (n * n), φ k (spinVec ξ) =
      (((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        J i j * isingSpin (ξ i) * isingSpin (ξ j) : ℝ) : ℂ) := by
    have hsum : ∑ k : Fin (n * n), φ k (spinVec ξ) =
        ∑ p : Fin n × Fin n, (((1 / 2 : ℝ) * J p.1 p.2 *
          isingSpin (ξ p.1) * isingSpin (ξ p.2) : ℝ) : ℂ) := by
      refine Equiv.sum_comp e (fun p : Fin n × Fin n ↦
        (((1 / 2 : ℝ) * J p.1 p.2 * isingSpin (ξ p.1) * isingSpin (ξ p.2) : ℝ) : ℂ))
    rw [hsum, Fintype.sum_prod_type]
    push_cast
    simp only [Finset.mul_sum, mul_assoc]
  rw [hpair]
  simp only [spinVec_apply]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end HamiltonianAndPartition

section ExternalFieldTransform

/-- External-field Bernoulli probability `p = exp(-β α) / (exp(β α) + exp(-β α))`
(`fields.tex:133`). Note `fieldProb (-α) β = q`. -/
noncomputable def fieldProb (α β : ℝ) : ℝ :=
  Real.exp (-β * α) / (Real.exp (β * α) + Real.exp (-β * α))

theorem fieldProb_def (α β : ℝ) :
    fieldProb α β = Real.exp (-β * α) / (Real.exp (β * α) + Real.exp (-β * α)) := by
  rfl

theorem fieldProb_pos (α β : ℝ) : 0 < fieldProb α β := by
  rw [fieldProb_def]
  exact div_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))

theorem fieldProb_le_symm {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    fieldProb α β ≤ fieldProb (-α) β := by
  simp only [fieldProb_def, mul_neg, neg_mul, neg_neg]
  rw [add_comm (Real.exp (-(β * α))) (Real.exp (β * α))]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).le

theorem fieldProb_add_symm (α β : ℝ) : fieldProb α β + fieldProb (-α) β = 1 := by
  simp only [fieldProb_def, mul_neg, neg_mul, neg_neg]
  rw [add_comm (Real.exp (-(β * α))) (Real.exp (β * α)), ← add_div, add_comm]
  exact div_self (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

theorem fieldProb_le_one_sub {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    fieldProb α β ≤ 1 - fieldProb α β := by
  linarith [fieldProb_le_symm hα hβ, fieldProb_add_symm α β]

theorem fieldProb_eq_inv_exp_add_one (α β : ℝ) :
    fieldProb α β = (Real.exp (2 * β * α) + 1)⁻¹ := by
  rw [fieldProb_def]
  have h1 : Real.exp (β * α) = Real.exp (-β * α) * Real.exp (2 * β * α) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : Real.exp (-β * α) ≠ 0 := (Real.exp_pos _).ne'
  rw [h1, show Real.exp (-β * α) * Real.exp (2 * β * α) + Real.exp (-β * α) =
      Real.exp (-β * α) * (Real.exp (2 * β * α) + 1) by ring,
    div_mul_eq_div_div, div_self hpos, one_div]

theorem fieldProb_le_exp_neg_two_mul (α β : ℝ) :
    fieldProb α β ≤ Real.exp (-2 * β * α) := by
  rw [fieldProb_eq_inv_exp_add_one, show (-2 * β * α : ℝ) = -(2 * β * α) by ring, Real.exp_neg,
    inv_le_inv₀ (by positivity) (Real.exp_pos _)]
  linarith

theorem half_exp_neg_two_mul_le_fieldProb {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (1 / 2 : ℝ) * Real.exp (-2 * β * α) ≤ fieldProb α β := by
  rw [fieldProb_eq_inv_exp_add_one]
  have h1 : 1 ≤ Real.exp (2 * β * α) := Real.one_le_exp (by positivity)
  refine le_trans ?_ (inv_anti₀ (by positivity) (by linarith) :
    (2 * Real.exp (2 * β * α))⁻¹ ≤ (Real.exp (2 * β * α) + 1)⁻¹)
  rw [mul_inv, show (-2 * β * α : ℝ) = -(2 * β * α) by ring, Real.exp_neg, one_div]

/-- Transformed Boolean-cube interaction `φ̂_i(ξ) = β * φ_i(2ξ_1 - 1, ..., 2ξ_n - 1)`
(`fields.tex:131`). -/
def hatInteraction {ι : Type*} {m : ℕ} (β : ℂ) (φ : Fin m → (ι → ℝ) → ℂ)
    (i : Fin m) (ξ : ι → Bool) : ℂ :=
  β * φ i (fun j ↦ 2 * ((ξ j).toNat : ℝ) - 1)

theorem hatInteraction_def {ι : Type*} {m : ℕ} (β : ℂ) (φ : Fin m → (ι → ℝ) → ℂ)
    (i : Fin m) (ξ : ι → Bool) :
    hatInteraction β φ i ξ = β * φ i (fun j ↦ 2 * ((ξ j).toNat : ℝ) - 1) := by
  rfl

@[simp, grind =]
theorem hatInteraction_apply {ι : Type*} {m : ℕ} (β : ℂ) (φ : Fin m → (ι → ℝ) → ℂ)
    (i : Fin m) (ξ : ι → Bool) : hatInteraction β φ i ξ = β * φ i (spinVec ξ) := by
  rw [hatInteraction_def, spinVec_eq_two_mul_toNat_sub_one]

/-- `hatInteraction β φ i` is `‖β‖ * L_i`-Lipschitz on `(ι → Bool)` whenever `φ i` is
`L_i`-Lipschitz on `{-1, 1}^ι` in the Hamming metric. -/
theorem isHammingLipschitz_hatInteraction {ι : Type*} [Fintype ι] {m : ℕ} (β : ℂ)
    {φ : Fin m → (ι → ℝ) → ℂ} {L : Fin m → ℝ} (i : Fin m) (hL : 0 ≤ L i)
    (hlip : ∀ x y : ι → ℝ, (∀ j, x j = 1 ∨ x j = -1) → (∀ j, y j = 1 ∨ y j = -1) →
      ‖φ i x - φ i y‖ ≤ L i * (hammingDist x y : ℝ)) :
    IsHammingLipschitz (‖β‖ * L i) (hatInteraction β φ i) := by
  have hbase : IsHammingLipschitz (L i) (fun ξ : ι → Bool ↦ φ i (spinVec ξ)) := by
    rw [isHammingLipschitz_iff]
    refine ⟨hL, fun ξ η ↦ ?_⟩
    simpa only [hammingDist_spinVec] using hlip (spinVec ξ) (spinVec η)
      (fun j ↦ isingSpin_eq_one_or_neg_one (ξ j))
      (fun j ↦ isingSpin_eq_one_or_neg_one (η j))
  simpa only [show (fun x : ι → Bool ↦ β * φ i (spinVec x)) = hatInteraction β φ i from
    funext fun ξ ↦ (hatInteraction_apply β φ i ξ).symm] using hbase.const_mul_complex β

/-- Coordinate support of `φ i` on `{-1, 1}^ι` transfers unchanged to `hatInteraction β φ i`. -/
theorem dependsOnlyOn_hatInteraction {ι : Type*} {m : ℕ} (β : ℂ)
    {φ : Fin m → (ι → ℝ) → ℂ} {J : Fin m → Set ι} (i : Fin m)
    (hdep : ∀ x y : ι → ℝ, (∀ j, x j = 1 ∨ x j = -1) → (∀ j, y j = 1 ∨ y j = -1) →
      (∀ j ∈ J i, x j = y j) → φ i x = φ i y) :
    DependsOnlyOn (hatInteraction β φ i) (J i) := by
  rw [dependsOnlyOn_iff]
  intro ξ η hξη
  simp only [hatInteraction_apply]
  exact congrArg (β * ·) <| hdep (spinVec ξ) (spinVec η)
    (fun j ↦ isingSpin_eq_one_or_neg_one (ξ j))
    (fun j ↦ isingSpin_eq_one_or_neg_one (η j))
    fun j hj ↦ by simp only [spinVec_apply, hξη j hj]

/-- **Identity `(1.4.3)` (`fields.tex:135-136`)**: exact equality between the spin-system
partition function `Z(H, β)` and `(exp(-β α) + exp(β α))^n * E[exp(∑_i φ̂_i)]`. -/
theorem spinPartitionFunction_eq_mul_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (φ : Fin m → (ι → ℝ) → ℂ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    spinPartitionFunction φ (α : ℂ) (β : ℂ) =
      ((Real.exp (-β * α) + Real.exp (β * α) : ℝ) : ℂ) ^ Fintype.card ι *
        ∫ ξ : ι → Bool, Complex.exp (∑ i : Fin m, hatInteraction (β : ℂ) φ i ξ)
          ∂bernoulliHomMeasure ι
            (probParam (fieldProb_pos α β) (fieldProb_le_symm hα hβ)
              (fieldProb_add_symm α β)) := by
  let pI : unitInterval :=
    probParam (fieldProb_pos α β) (fieldProb_le_symm hα hβ) (fieldProb_add_symm α β)
  rw [integral_bernoulliHomMeasure_tsum pI, tsum_fintype, Finset.mul_sum,
    spinPartitionFunction_eq_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hp_val : (pI : ℝ) = fieldProb α β := coe_probParam _ _ _
  have hq_val : 1 - (pI : ℝ) = fieldProb (-α) β := by
    rw [hp_val]
    linarith [fieldProb_add_symm α β]
  have hpow : ((Real.exp (-β * α) + Real.exp (β * α) : ℝ) : ℂ) ^ Fintype.card ι =
      ∏ _j : ι, ((Real.exp (-β * α) + Real.exp (β * α) : ℝ) : ℂ) :=
    (Finset.prod_const _).symm
  rw [Complex.real_smul, ← mul_assoc, hpow, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  have hprod : (∏ j : ι, ((Real.exp (-β * α) + Real.exp (β * α) : ℝ) : ℂ) *
        (((pI : ℝ) ^ (ξ j).toNat * (1 - (pI : ℝ)) ^ (1 - (ξ j).toNat) : ℝ) : ℂ)) =
      Complex.exp (-((β : ℂ) * (α : ℂ) * ∑ j : ι, (isingSpin (ξ j) : ℂ))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases hj : ξ j
    · have hfalse : (Real.exp (-β * α) + Real.exp (β * α)) * fieldProb (-α) β =
          Real.exp (β * α) := by
        simp only [fieldProb_def, mul_neg, neg_mul, neg_neg]
        rw [add_comm (Real.exp (-(β * α))) (Real.exp (β * α)),
          mul_div_cancel₀ _ (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne']
      simp only [Bool.toNat_false, pow_zero, Nat.sub_zero, pow_one, one_mul, hq_val,
        isingSpin_false, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, neg_neg]
      rw [← Complex.ofReal_mul, hfalse, Complex.ofReal_exp, Complex.ofReal_mul]
    · have htrue : (Real.exp (-β * α) + Real.exp (β * α)) * fieldProb α β =
          Real.exp (-β * α) := by
        rw [fieldProb_def, add_comm (Real.exp (-β * α)) (Real.exp (β * α)),
          mul_div_cancel₀ _ (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne']
      simp only [Bool.toNat_true, Nat.sub_self, pow_zero, pow_one, mul_one, hp_val,
        isingSpin_true, Complex.ofReal_one, mul_one]
      rw [← Complex.ofReal_mul, htrue, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
      simp [neg_mul]
  rw [hprod, ← Complex.exp_add]
  congr 1
  simp only [hatInteraction_apply, ← Finset.mul_sum]
  ring

end ExternalFieldTransform

section SpinZeroFreeRegimes

/-- Sub-Gaussian zero-freeness of `spinPartitionFunction` deduced from `theorem_1_2`
(`fields.tex:145, 154`). -/
theorem spinPartitionFunction_ne_zero_of_subgaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m r : ℕ} {φ : Fin m → (ι → ℝ) → ℂ} {L : Fin m → ℝ} {J : Fin m → Finset ι}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hpr : 12 ≤ (r : ℝ) * fieldProb α β) (hL : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ (i : Fin m) (x y : ι → ℝ), (∀ j, x j = 1 ∨ x j = -1) →
      (∀ j, y j = 1 ∨ y j = -1) → ‖φ i x - φ i y‖ ≤ L i * (hammingDist x y : ℝ))
    (hdep : ∀ (i : Fin m) (x y : ι → ℝ), (∀ j, x j = 1 ∨ x j = -1) →
      (∀ j, y j = 1 ∨ y j = -1) → (∀ j ∈ J i, x j = y j) → φ i x = φ i y)
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : ι, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), β * L i ≤
      1 / (10 * Real.sqrt ((r : ℝ) * fieldProb α β))) :
    spinPartitionFunction φ (α : ℂ) (β : ℂ) ≠ 0 := by
  rw [spinPartitionFunction_eq_mul_integral φ hα hβ.le]
  refine mul_ne_zero
    (pow_ne_zero _ (by exact_mod_cast (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')) ?_
  have hnorm_b : ‖(β : ℂ)‖ = β := by rw [Complex.norm_real, Real.norm_of_nonneg hβ.le]
  have hlip' : ∀ i : Fin m, IsHammingLipschitz (β * L i) (hatInteraction (β : ℂ) φ i) :=
    fun i ↦ by
      have h := isHammingLipschitz_hatInteraction (β : ℂ) i (hL i) (hlip i)
      rwa [hnorm_b] at h
  exact theorem_1_2 (fieldProb_pos α β) (fieldProb_le_symm hα hβ.le) (fieldProb_add_symm α β)
    (φ := hatInteraction (β : ℂ) φ) (L := fun i ↦ β * L i) (J := J) hpr hlip'
    (fun i ↦ dependsOnlyOn_hatInteraction (β : ℂ) (J := fun k ↦ (J k : Set ι)) i (hdep i))
    hJ_card hinf

/-- **Logarithmic-field scaling regime (`fields.tex:154`)**: for fixed `r ≥ 1` and `β > 0`, while
`24 * exp(2 * β * α) ≤ r`, adding to `α` multiplies the allowed spin influence by `exp(β * α)`
while keeping `Z(H, β) ≠ 0`. -/
theorem spinPartitionFunction_ne_zero_of_subgaussian_logField {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m r : ℕ} {φ : Fin m → (ι → ℝ) → ℂ} {L : Fin m → ℝ}
    {J : Fin m → Finset ι} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hr : 1 ≤ r)
    (hr_exp : 24 * Real.exp (2 * β * α) ≤ (r : ℝ)) (hL : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ (i : Fin m) (x y : ι → ℝ), (∀ j, x j = 1 ∨ x j = -1) →
      (∀ j, y j = 1 ∨ y j = -1) → ‖φ i x - φ i y‖ ≤ L i * (hammingDist x y : ℝ))
    (hdep : ∀ (i : Fin m) (x y : ι → ℝ), (∀ j, x j = 1 ∨ x j = -1) →
      (∀ j, y j = 1 ∨ y j = -1) → (∀ j ∈ J i, x j = y j) → φ i x = φ i y)
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : ι, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), β * L i ≤
      Real.exp (β * α) / (10 * Real.sqrt (r : ℝ))) :
    spinPartitionFunction φ (α : ℂ) (β : ℂ) ≠ 0 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hpr : 12 ≤ (r : ℝ) * fieldProb α β := by
    have hmul : 24 ≤ (r : ℝ) * Real.exp (-2 * β * α) := by
      rw [neg_mul, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr hr_exp
    have h12 : 12 ≤ (r : ℝ) * ((1 / 2 : ℝ) * Real.exp (-2 * β * α)) := by linarith
    exact h12.trans <|
      mul_le_mul_of_nonneg_left (half_exp_neg_two_mul_le_fieldProb hα hβ.le) hrpos.le
  have hinf' : ∀ j : ι, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), β * L i ≤
      1 / (10 * Real.sqrt ((r : ℝ) * fieldProb α β)) := by
    intro j
    refine (hinf j).trans ?_
    have hrp_le : (r : ℝ) * fieldProb α β ≤ (r : ℝ) * (Real.exp (-β * α)) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ((fieldProb_le_exp_neg_two_mul α β).trans_eq ?_) hrpos.le
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hsqrt_le : Real.sqrt ((r : ℝ) * fieldProb α β) ≤
        Real.sqrt (r : ℝ) * Real.exp (-β * α) := by
      calc Real.sqrt ((r : ℝ) * fieldProb α β)
          ≤ Real.sqrt ((r : ℝ) * (Real.exp (-β * α)) ^ 2) := Real.sqrt_le_sqrt hrp_le
        _ = Real.sqrt (r : ℝ) * Real.exp (-β * α) := by
            rw [Real.sqrt_mul hrpos.le, Real.sqrt_sq (Real.exp_pos _).le]
    have hfp_pos : 0 < fieldProb α β := fieldProb_pos α β
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc Real.exp (β * α) * (10 * Real.sqrt ((r : ℝ) * fieldProb α β))
        ≤ Real.exp (β * α) * (10 * (Real.sqrt (r : ℝ) * Real.exp (-β * α))) := by gcongr
      _ = 10 * Real.sqrt (r : ℝ) * Real.exp (β * α + (-β * α)) := by rw [Real.exp_add]; ring
      _ = 10 * Real.sqrt (r : ℝ) := by
          rw [show β * α + -β * α = 0 by ring, Real.exp_zero, mul_one]
  exact spinPartitionFunction_ne_zero_of_subgaussian hα hβ hpr hL hlip hdep hJ_card hinf'

/-- Sparse-field zero-freeness of `spinPartitionFunction` deduced from `theorem_1_3`
(`fields.tex:161`). -/
theorem spinPartitionFunction_ne_zero_of_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m r : ℕ} {φ : Fin m → (ι → ℝ) → ℂ} {L_fn : Fin m → ℝ} {J : Fin m → Finset ι}
    {α β L : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hLpos : 0 < L) (hr : 1 ≤ r)
    (hp_eq : fieldProb α β = Real.exp (-6 * L) / (r : ℝ)) (hL : ∀ i : Fin m, 0 ≤ L_fn i)
    (hlip : ∀ (i : Fin m) (x y : ι → ℝ), (∀ j, x j = 1 ∨ x j = -1) →
      (∀ j, y j = 1 ∨ y j = -1) → ‖φ i x - φ i y‖ ≤ L_fn i * (hammingDist x y : ℝ))
    (hdep : ∀ (i : Fin m) (x y : ι → ℝ), (∀ j, x j = 1 ∨ x j = -1) →
      (∀ j, y j = 1 ∨ y j = -1) → (∀ j ∈ J i, x j = y j) → φ i x = φ i y)
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), β * L_fn i ≤ (1 / 5 : ℝ) * L) :
    spinPartitionFunction φ (α : ℂ) (β : ℂ) ≠ 0 := by
  rw [spinPartitionFunction_eq_mul_integral φ hα hβ.le]
  refine mul_ne_zero
    (pow_ne_zero _ (by exact_mod_cast (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')) ?_
  have hnorm_b : ‖(β : ℂ)‖ = β := by rw [Complex.norm_real, Real.norm_of_nonneg hβ.le]
  have hlip' : ∀ i : Fin m, IsHammingLipschitz (β * L_fn i) (hatInteraction (β : ℂ) φ i) :=
    fun i ↦ by
      have h := isHammingLipschitz_hatInteraction (β : ℂ) i (hL i) (hlip i)
      rwa [hnorm_b] at h
  exact theorem_1_3 (fieldProb_pos α β) (fieldProb_le_symm hα hβ.le) (fieldProb_add_symm α β)
    hLpos hr (φ := hatInteraction (β : ℂ) φ) (L_fn := fun i ↦ β * L_fn i) (J := J) hlip'
    (fun i ↦ dependsOnlyOn_hatInteraction (β : ℂ) (J := fun k ↦ (J k : Set ι)) i (hdep i))
    hJ_card hinf hp_eq

/-- Explicit linear-field sparse-regime corollary (`fields.tex:161`): choosing
`α = log (r * exp (6 * L) - 1) / (2 * β)` satisfies `fieldProb α β = exp (-6 * L) / r` and
keeps `Z(H, β) ≠ 0` under linear influence growth `≤ L / 5`. -/
theorem spinPartitionFunction_ne_zero_of_sparse_explicitField {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m r : ℕ} {φ : Fin m → (ι → ℝ) → ℂ} {L_fn : Fin m → ℝ}
    {J : Fin m → Finset ι} {β L : ℝ} (hβ : 0 < β) (hLpos : 0 < L) (hr : 1 ≤ r)
    (hre : 2 ≤ (r : ℝ) * Real.exp (6 * L)) (hL : ∀ i : Fin m, 0 ≤ L_fn i)
    (hlip : ∀ (i : Fin m) (x y : ι → ℝ), (∀ j, x j = 1 ∨ x j = -1) →
      (∀ j, y j = 1 ∨ y j = -1) → ‖φ i x - φ i y‖ ≤ L_fn i * (hammingDist x y : ℝ))
    (hdep : ∀ (i : Fin m) (x y : ι → ℝ), (∀ j, x j = 1 ∨ x j = -1) →
      (∀ j, y j = 1 ∨ y j = -1) → (∀ j ∈ J i, x j = y j) → φ i x = φ i y)
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), β * L_fn i ≤ (1 / 5 : ℝ) * L) :
    let α : ℝ := Real.log ((r : ℝ) * Real.exp (6 * L) - 1) / (2 * β)
    0 ≤ α ∧ fieldProb α β = Real.exp (-6 * L) / (r : ℝ) ∧
      spinPartitionFunction φ (α : ℂ) (β : ℂ) ≠ 0 := by
  intro α
  have h1 : 1 ≤ (r : ℝ) * Real.exp (6 * L) - 1 := by linarith
  have hα : 0 ≤ α := div_nonneg (Real.log_nonneg h1) (by positivity)
  have hexp : Real.exp (2 * β * α) = (r : ℝ) * Real.exp (6 * L) - 1 := by
    rw [show 2 * β * α = Real.log ((r : ℝ) * Real.exp (6 * L) - 1) by
      dsimp only [α]
      field_simp [hβ.ne'], Real.exp_log (lt_of_lt_of_le zero_lt_one h1)]
  have hp_eq : fieldProb α β = Real.exp (-6 * L) / (r : ℝ) := by
    rw [fieldProb_eq_inv_exp_add_one, hexp,
      show (r : ℝ) * Real.exp (6 * L) - 1 + 1 = (r : ℝ) * Real.exp (6 * L) by ring,
      mul_inv, show (-6 * L : ℝ) = -(6 * L) by ring, Real.exp_neg]
    ring
  exact ⟨hα, hp_eq,
    spinPartitionFunction_ne_zero_of_sparse hα hβ hLpos hr hp_eq hL hlip hdep hJ_card hinf⟩

end SpinZeroFreeRegimes

end Papers.arxiv_2608_03687
