module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Vocabulary-size-independent Convergence
   of Discrete Diffusion Models: adjoint equations induce the right space", arXiv:2605.17232
   (v5), https://arxiv.org/abs/2605.17232v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.Lumpability
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Foundational Generators, Scores, Losses, and IPMs for Discrete Diffusion

Core mathematical definitions and algebraic identities on product sequence spaces `Fin d → S`
and general finite state spaces formalizing `arXiv:2605.17232v5` under standard Lean axioms:
- Single-token absorbing (masked) and uniform CTMC generators (`maskedTokGenerator`,
  `uniformTokGenerator`), Kronecker-sum product generators (`productTokGenerator`), Hamming-1
  sparsity, and closed-form matrix-exponential transition kernels.
- Base prior distributions (`maskedBaseDist`, `uniformBaseDist`), rate-matrix integrability
  (`IsIntegrableRateMatrix`), exit and entrance rates (`exitRate`, `entranceRate`), discrete
  scores (`discreteScore`), reverse and approximate reverse rate matrices (`revRateMatrix`),
  Bregman divergence (`bregmanDiv`), full and early-stopped training objectives (`wsmLoss`,
  `wsmLossIcc`, `seLoss`, `seLossIcc`, `wrsmLoss`, `wrsmLossIcc`), successor sets
  (`successorSet`, `successorFinset`), cubic remainders (`cubicRemainderLoss`,
  `cubicRemainderLossIcc`, `cubicRemainderLossGeneralIcc`, `cubicRemainderLossExitIcc`,
  `cubicRemainderLossUniformIcc`), and integral probability metrics (`ipmDist`).

## Main definitions

* `Papers.arxiv_2605_17232.maskedTokGenerator`,
  `Papers.arxiv_2605_17232.uniformTokGenerator`,
  `Papers.arxiv_2605_17232.productTokGenerator`: single-token and factorized Kronecker-sum
  generators.
* `Papers.arxiv_2605_17232.exitRate`, `Papers.arxiv_2605_17232.entranceRate`,
  `Papers.arxiv_2605_17232.IsIntegrableRateMatrix`: exit/entrance rates and Assumption 1.
* `Papers.arxiv_2605_17232.discreteScore`, `Papers.arxiv_2605_17232.revRateMatrix`,
  `Papers.arxiv_2605_17232.wsmLoss`, `Papers.arxiv_2605_17232.wsmLossIcc`,
  `Papers.arxiv_2605_17232.bregmanDiv`, `Papers.arxiv_2605_17232.seLoss`,
  `Papers.arxiv_2605_17232.seLossIcc`, `Papers.arxiv_2605_17232.wrsmLoss`,
  `Papers.arxiv_2605_17232.wrsmLossIcc`, `Papers.arxiv_2605_17232.successorFinset`,
  `Papers.arxiv_2605_17232.cubicRemainderLoss`,
  `Papers.arxiv_2605_17232.cubicRemainderLossGeneralIcc`,
  `Papers.arxiv_2605_17232.cubicRemainderLossUniformIcc`, `Papers.arxiv_2605_17232.ipmDist`.

## Main results

* `Papers.arxiv_2605_17232.exp_smul_eq_of_mul_self_eq_neg`,
  `Papers.arxiv_2605_17232.exp_smul_productTokGenerator`: closed-form product semigroup
  factorization.

## References

* Kelvin Kan, Xingjian Li, Benjamin J. Zhang, Tuhin Sahai, Stanley Osher, and Markos A.
  Katsoulakis, *Vocabulary-size-independent Convergence of Discrete Diffusion Models: adjoint
  equations induce the right space*, `arXiv:2605.17232v5`, `main.tex`.
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

/-! ### 1. Single-token and Kronecker-sum product Markov generators -/

section TokenGenerators

/-- Single-token absorbing (masked) rate matrix with absorbing mask token `m` and unit base rate. -/
def maskedTokGenerator (S : Type*) [DecidableEq S] (m : S) : Matrix S S ℝ :=
  fun x y ↦ (if y = m then (1 : ℝ) else 0) - (if x = y then 1 else 0)

theorem maskedTokGenerator_def (S : Type*) [DecidableEq S] (m : S) :
    maskedTokGenerator S m =
      fun x y ↦ (if y = m then (1 : ℝ) else 0) - (if x = y then 1 else 0) := by
  rfl

@[simp, grind =]
theorem maskedTokGenerator_apply {S : Type*} [DecidableEq S] (m x y : S) :
    maskedTokGenerator S m x y = (if y = m then (1 : ℝ) else 0) - (if x = y then 1 else 0) := by
  rfl

/-- Single-token uniform rate matrix with unit base rate. -/
noncomputable def uniformTokGenerator (S : Type*) [Fintype S] [DecidableEq S] : Matrix S S ℝ :=
  fun x y ↦ (Fintype.card S : ℝ)⁻¹ - (if x = y then 1 else 0)

theorem uniformTokGenerator_def (S : Type*) [Fintype S] [DecidableEq S] :
    uniformTokGenerator S = fun x y ↦ (Fintype.card S : ℝ)⁻¹ - (if x = y then 1 else 0) := by
  rfl

@[simp, grind =]
theorem uniformTokGenerator_apply {S : Type*} [Fintype S] [DecidableEq S] (x y : S) :
    uniformTokGenerator S x y = (Fintype.card S : ℝ)⁻¹ - (if x = y then 1 else 0) := by
  rfl

/-- Every single-token masked generator is a conservative Markov generator. -/
theorem isMarkovGenerator_maskedTokGenerator {S : Type*} [Fintype S] [DecidableEq S] (m : S) :
    (maskedTokGenerator S m).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · simp [maskedTokGenerator_apply, hxy]; split_ifs <;> norm_num
  · simp [maskedTokGenerator_apply, Finset.sum_sub_distrib]

/-- The single-token masked generator satisfies `Q * Q = -Q`. -/
theorem maskedTokGenerator_mul_self {S : Type*} [Fintype S] [DecidableEq S] (m : S) :
    maskedTokGenerator S m * maskedTokGenerator S m = -maskedTokGenerator S m := by
  ext x z
  rw [Matrix.mul_apply, Matrix.neg_apply]
  have hterm (y : S) :
      maskedTokGenerator S m x y * maskedTokGenerator S m y z =
        (if y = m then maskedTokGenerator S m m z else 0) -
          (if x = y then maskedTokGenerator S m x z else 0) := by
    by_cases hym : y = m
    · subst hym
      by_cases hxy : x = y <;> simp [hxy]
    · by_cases hxy : x = y <;> simp [hym, hxy]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hmm : maskedTokGenerator S m m z = 0 := by simp [eq_comm]
  rw [hmm, zero_sub]

/-- Every single-token uniform generator on a nonempty vocabulary is a Markov generator. -/
theorem isMarkovGenerator_uniformTokGenerator {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] :
    (uniformTokGenerator S).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · simp [uniformTokGenerator_apply, hxy]
  · simp [uniformTokGenerator_apply, Finset.sum_sub_distrib]

/-- On a nonempty vocabulary, the single-token uniform generator satisfies `U * U = -U`. -/
theorem uniformTokGenerator_mul_self {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] :
    uniformTokGenerator S * uniformTokGenerator S = -uniformTokGenerator S := by
  ext x z
  rw [Matrix.mul_apply, Matrix.neg_apply]
  have hs : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm (y : S) :
      uniformTokGenerator S x y * uniformTokGenerator S y z =
        ((Fintype.card S : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ -
          (if y = z then (Fintype.card S : ℝ)⁻¹ else 0)) -
          (if x = y then uniformTokGenerator S x z else 0) := by
    by_cases hxy : x = y
    · subst hxy
      by_cases hyz : x = z <;> simp [hyz] <;> ring
    · by_cases hyz : y = z
      · subst hyz
        by_cases hxz : x = y <;> simp [hxy, hxz] <;> ring
      · simp [hxy, hyz]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul, sub_self, zero_sub]

end TokenGenerators

section ProductGenerator

open scoped Matrix.Norms.Operator

variable {S : Type*} [DecidableEq S]

/-- Kronecker-sum product generator on sequences `Fin d → S` induced by a single-token generator
`Q₀ : Matrix S S ℝ`. -/
def productTokGenerator (Q₀ : Matrix S S ℝ) (d : ℕ) : Matrix (Fin d → S) (Fin d → S) ℝ :=
  ProbabilityTheory.productGenerator (fun _ : Fin d ↦ Q₀)

theorem productTokGenerator_def (Q₀ : Matrix S S ℝ) (d : ℕ) :
    productTokGenerator Q₀ d = ProbabilityTheory.productGenerator (fun _ : Fin d ↦ Q₀) := by rfl

@[simp, grind =]
theorem productTokGenerator_apply (Q₀ : Matrix S S ℝ) (d : ℕ) (x y : Fin d → S) :
    productTokGenerator Q₀ d x y =
      ∑ i : Fin d, ProbabilityTheory.liftGenerator i Q₀ x y := by
  exact ProbabilityTheory.productGenerator_apply _ x y

/-- Single-coordinate update evaluation of `productTokGenerator`. -/
theorem productTokGenerator_update_ne (Q₀ : Matrix S S ℝ) (d : ℕ) (x : Fin d → S)
    (i : Fin d) {v : S} (hv : v ≠ x i) :
    productTokGenerator Q₀ d x (Function.update x i v) = Q₀ (x i) v := by
  rw [productTokGenerator_def]
  exact ProbabilityTheory.productGenerator_apply_update_ne (fun _ : Fin d ↦ Q₀) x i hv

/-- Lifting a conservative Markov generator yields a Markov generator on `Fin d → S`. -/
theorem isMarkovGenerator_productTokGenerator [Fintype S] {Q₀ : Matrix S S ℝ}
    (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ) :
    (productTokGenerator Q₀ d).IsMarkovGenerator := by
  exact ProbabilityTheory.isMarkovGenerator_productGenerator (fun _ ↦ hQ₀)

/-- Off-diagonal entries of `productTokGenerator Q₀ d` vanish whenever `hammingDist x y ≠ 1`. -/
theorem productTokGenerator_eq_zero_of_hammingDist_ne_one (Q₀ : Matrix S S ℝ) (d : ℕ)
    {x y : Fin d → S} (hxy : x ≠ y) (hd : hammingDist x y ≠ 1) :
    productTokGenerator Q₀ d x y = 0 := by
  have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
  have hgt : 1 < hammingDist x y := lt_of_le_of_ne hpos hd.symm
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
  rw [Finset.mem_filter] at hi hj
  exact ProbabilityTheory.productGenerator_apply_of_two_ne _ hij hi.2 hj.2

/-- When `hammingDist x y = 1`, `x` and `y` differ at a unique coordinate `i` and
`productTokGenerator Q₀ d x y = Q₀ (x i) (y i)`. -/
theorem productTokGenerator_eq_of_hammingDist_eq_one (Q₀ : Matrix S S ℝ) (d : ℕ)
    {x y : Fin d → S} (hd : hammingDist x y = 1) :
    ∃! i : Fin d, x i ≠ y i ∧ (∀ j, j ≠ i → x j = y j) ∧
      productTokGenerator Q₀ d x y = Q₀ (x i) (y i) := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hd
  have him : i ∈ Finset.univ.filter (fun k : Fin d ↦ x k ≠ y k) := by rw [hi]; simp
  have hxi : x i ≠ y i := (Finset.mem_filter.mp him).2
  have hother : ∀ j, j ≠ i → x j = y j := by
    intro j hji
    by_contra hne
    have hj : j ∈ ({i} : Finset (Fin d)) := by rw [← hi]; simp [hne]
    exact hji (Finset.mem_singleton.mp hj)
  have hy_upd : y = Function.update x i (y i) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, hother j hj]
  refine ⟨i, ⟨hxi, hother, ?_⟩, fun j ⟨hxj, _, _⟩ ↦ by
    by_contra hji
    exact hxj (hother j hji)⟩
  rw [productTokGenerator_def, hy_upd]
  simpa using ProbabilityTheory.productGenerator_apply_update_ne (fun _ : Fin d ↦ Q₀) x i hxi.symm

/-- Closed-form matrix exponential `exp (r • A) = 1 + (1 - exp (-r)) • A` for any finite square
matrix satisfying `A * A = -A`. -/
theorem exp_smul_eq_of_mul_self_eq_neg {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A * A = -A) (r : ℝ) :
    NormedSpace.exp (r • A) = 1 + (1 - Real.exp (-r)) • A := by
  let Y : ℝ → Matrix α α ℝ := fun t ↦ 1 + (1 - Real.exp (-t)) • A
  have hY0 : Y 0 = 1 := by simp [Y]
  have hderiv (t : ℝ) : HasDerivAt Y (Y t * A) t := by
    have hscalar : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t :=
      (HasDerivAt.fun_sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id t).neg.exp).congr_deriv
        (by simp)
    have hsmul : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-u)) • A) (Real.exp (-t) • A) t :=
      hscalar.smul_const A
    have hmul : Y t * A = Real.exp (-t) • A := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hA, smul_neg, ← sub_eq_add_neg]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    exact ((hasDerivAt_const t (1 : Matrix α α ℝ)).add hsmul).congr_deriv (by simp [hmul])
  have hconst : ∀ t, NormedSpace.exp ((-t) • A) * Y t = 1 := by
    intro t
    let Z : ℝ → Matrix α α ℝ := fun u ↦ NormedSpace.exp ((-u) • A) * Y u
    have hZ_deriv (u : ℝ) : HasDerivAt Z 0 u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))
          (-(NormedSpace.exp ((-u) • A) * A)) u :=
        ((Matrix.hasDerivAt_exp_smul A (-u)).scomp u (hasDerivAt_id u).neg).congr_deriv (by simp)
      have hcomm : Commute A (Y u) := by
        simp only [Commute, SemiconjBy, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hzero : -(NormedSpace.exp ((-u) • A) * A) * Y u +
          NormedSpace.exp ((-u) • A) * (Y u * A) = 0 := by
        rw [neg_mul, Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc, neg_add_cancel]
      convert h1.mul (hderiv u)
      · rfl
      · exact hzero.symm
    have hZ_const : Z t = Z 0 :=
      is_const_of_deriv_eq_zero (fun z ↦ (hZ_deriv z).differentiableAt)
        (fun z ↦ (hZ_deriv z).deriv) t 0
    simpa [Z, hY0] using hZ_const
  calc NormedSpace.exp (r • A)
      = NormedSpace.exp (r • A) * (NormedSpace.exp ((-r) • A) * Y r) := by
        rw [hconst r, Matrix.mul_one]
    _ = (NormedSpace.exp (r • A) * NormedSpace.exp ((-r) • A)) * Y r := by rw [← Matrix.mul_assoc]
    _ = NormedSpace.exp ((r + -r) • A) * Y r := by
        rw [Matrix.exp_add_smul A r (-r)]
    _ = Y r := by simp

/-- Product semigroup factorization for `productTokGenerator Q₀ d` when `Q₀ * Q₀ = -Q₀`. -/
theorem exp_smul_productTokGenerator [Fintype S] {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀ * Q₀ = -Q₀)
    (d : ℕ) (r : ℝ) (x y : Fin d → S) :
    NormedSpace.exp (r • productTokGenerator Q₀ d) x y =
      ∏ i : Fin d, (1 + (1 - Real.exp (-r)) • Q₀) (x i) (y i) := by
  rw [productTokGenerator_def, ProbabilityTheory.exp_smul_productGenerator]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [exp_smul_eq_of_mul_self_eq_neg hQ₀ r]

/-- Entrywise formula for `1 + c • maskedTokGenerator S m`. -/
theorem one_add_smul_maskedTokGenerator_apply (m : S) (c : ℝ) (u v : S) :
    (1 + c • maskedTokGenerator S m) u v =
      (if u = v then 1 - c else 0) + (if v = m then c else 0) := by
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    maskedTokGenerator_apply]
  by_cases huv : u = v <;> by_cases hvm : v = m <;> by_cases hum : u = m <;> simp_all; ring

/-- Entrywise formula for `1 + c • uniformTokGenerator S`. -/
theorem one_add_smul_uniformTokGenerator_apply [Fintype S] (c : ℝ) (u v : S) :
    (1 + c • uniformTokGenerator S) u v =
      (if u = v then 1 - c else 0) + c * (Fintype.card S : ℝ)⁻¹ := by
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    uniformTokGenerator_apply]
  by_cases huv : u = v <;> simp [huv]
  ring

end ProductGenerator

/-! ### 2. Base distributions, mask counts, and rate-matrix integrability -/

section BaseDistributionsAndRateAssumption

/-- The all-mask sequence `[m, ..., m]` in `Fin d → S`. -/
def allMaskSeq {S : Type*} (m : S) (d : ℕ) : Fin d → S := fun _ ↦ m

theorem allMaskSeq_def {S : Type*} (m : S) (d : ℕ) : allMaskSeq m d = fun _ ↦ m := by rfl

@[simp, grind =]
theorem allMaskSeq_apply {S : Type*} (m : S) (d : ℕ) (i : Fin d) : allMaskSeq m d i = m := by rfl

/-- Number of masked coordinates `#{i : Fin d | x i = m}` of a sequence `x`. -/
def maskCount {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (x : Fin d → S) : ℕ :=
  (Finset.univ.filter (fun i : Fin d ↦ x i = m)).card

theorem maskCount_def {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (x : Fin d → S) :
    maskCount m d x = (Finset.univ.filter (fun i : Fin d ↦ x i = m)).card := by rfl

/-- Every sequence in `Fin d → S` has at most `d` masked coordinates. -/
theorem maskCount_le {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (x : Fin d → S) :
    maskCount m d x ≤ d := by
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin d)

@[simp, grind =]
theorem maskCount_allMaskSeq {S : Type*} [DecidableEq S] (m : S) (d : ℕ) :
    maskCount m d (allMaskSeq m d) = d := by
  simp [maskCount]

/-- Singular Dirac prior distribution `δ_m` centered at the all-mask sequence `allMaskSeq m d`. -/
def maskedBaseDist {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (x : Fin d → S) : ℝ :=
  if x = allMaskSeq m d then 1 else 0

theorem maskedBaseDist_def {S : Type*} [DecidableEq S] (m : S) (d : ℕ) :
    maskedBaseDist m d = fun x ↦ if x = allMaskSeq m d then 1 else 0 := by rfl

@[simp, grind =]
theorem maskedBaseDist_apply {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (x : Fin d → S) :
    maskedBaseDist m d x = if x = allMaskSeq m d then 1 else 0 := by rfl

/-- `maskedBaseDist m d` is a probability distribution on `Fin d → S`. -/
theorem isProbDist_maskedBaseDist {S : Type*} [Fintype S] [DecidableEq S] (m : S) (d : ℕ) :
    ProbabilityTheory.IsProbDist (maskedBaseDist m d) := by
  exact ProbabilityTheory.isProbDist_ite_eq (allMaskSeq m d)

/-- Product uniform prior distribution `π^{⊗ d}` on `Fin d → S`. -/
noncomputable def uniformBaseDist (S : Type*) [Fintype S] (d : ℕ) (x : Fin d → S) : ℝ :=
  ProbabilityTheory.productDist (fun _ : Fin d ↦ fun _ : S ↦ (Fintype.card S : ℝ)⁻¹) x

theorem uniformBaseDist_def (S : Type*) [Fintype S] (d : ℕ) :
    uniformBaseDist S d =
      ProbabilityTheory.productDist (fun _ : Fin d ↦ fun _ : S ↦ (Fintype.card S : ℝ)⁻¹) := by rfl

@[simp, grind =]
theorem uniformBaseDist_apply (S : Type*) [Fintype S] (d : ℕ) (x : Fin d → S) :
    uniformBaseDist S d x = ((Fintype.card S : ℝ) ^ d)⁻¹ := by
  simp [uniformBaseDist, ProbabilityTheory.productDist_apply]

/-- On a nonempty vocabulary `S`, `uniformBaseDist S d` is a probability distribution on
`Fin d → S`. -/
theorem isProbDist_uniformBaseDist (S : Type*) [Fintype S] [Nonempty S] (d : ℕ) :
    ProbabilityTheory.IsProbDist (uniformBaseDist S d) := by
  rw [ProbabilityTheory.isProbDist_iff]
  have hs : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun x ↦ by simp [uniformBaseDist_apply], ?_⟩
  simp [uniformBaseDist_apply, hs]

/-- Entrywise integrability of a time-dependent rate matrix family `Q` on `[0, T]`. -/
def IsIntegrableRateMatrix {Ω : Type*} (Q : ℝ → Matrix Ω Ω ℝ) (T : ℝ) : Prop :=
  ∀ x y : Ω, IntegrableOn (fun t ↦ Q t x y) (Icc 0 T)

theorem isIntegrableRateMatrix_def {Ω : Type*} (Q : ℝ → Matrix Ω Ω ℝ) (T : ℝ) :
    IsIntegrableRateMatrix Q T = ∀ x y : Ω, IntegrableOn (fun t ↦ Q t x y) (Icc 0 T) := by rfl

@[simp, grind =]
theorem isIntegrableRateMatrix_iff {Ω : Type*} (Q : ℝ → Matrix Ω Ω ℝ) (T : ℝ) :
    IsIntegrableRateMatrix Q T ↔ ∀ x y : Ω, IntegrableOn (fun t ↦ Q t x y) (Icc 0 T) := by
  exact Iff.rfl

/-- Time-inhomogeneous factorized rate matrix `Q_t = β(t) • productTokGenerator Q₀ d`. -/
def scaledProdGen {S : Type*} [DecidableEq S] (Q₀ : Matrix S S ℝ) (d : ℕ)
    (β : ℝ → ℝ) (t : ℝ) : Matrix (Fin d → S) (Fin d → S) ℝ :=
  β t • productTokGenerator Q₀ d

theorem scaledProdGen_def {S : Type*} [DecidableEq S] (Q₀ : Matrix S S ℝ) (d : ℕ) (β : ℝ → ℝ) :
    scaledProdGen Q₀ d β = fun t ↦ β t • productTokGenerator Q₀ d := by rfl

@[simp, grind =]
theorem scaledProdGen_apply {S : Type*} [DecidableEq S] (Q₀ : Matrix S S ℝ) (d : ℕ)
    (β : ℝ → ℝ) (t : ℝ) (x y : Fin d → S) :
    scaledProdGen Q₀ d β t x y = β t * productTokGenerator Q₀ d x y := by rfl

/-- Time-inhomogeneous masked product rate matrix `Q_t^{\mathrm{masked}}` on `Fin d → S`. -/
def maskedRateMatrix {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (β : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin d → S) (Fin d → S) ℝ :=
  scaledProdGen (maskedTokGenerator S m) d β t

theorem maskedRateMatrix_def {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (β : ℝ → ℝ) :
    maskedRateMatrix m d β = scaledProdGen (maskedTokGenerator S m) d β := by rfl

@[simp, grind =]
theorem maskedRateMatrix_apply {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (β : ℝ → ℝ)
    (t : ℝ) (x y : Fin d → S) :
    maskedRateMatrix m d β t x y =
      β t * productTokGenerator (maskedTokGenerator S m) d x y := by rfl

/-- Time-inhomogeneous uniform product rate matrix `Q_t^{\mathrm{uniform}}` on `Fin d → S`. -/
noncomputable def uniformRateMatrix (S : Type*) [Fintype S] [DecidableEq S] (d : ℕ)
    (β : ℝ → ℝ) (t : ℝ) : Matrix (Fin d → S) (Fin d → S) ℝ :=
  scaledProdGen (uniformTokGenerator S) d β t

theorem uniformRateMatrix_def (S : Type*) [Fintype S] [DecidableEq S] (d : ℕ) (β : ℝ → ℝ) :
    uniformRateMatrix S d β = scaledProdGen (uniformTokGenerator S) d β := by rfl

@[simp, grind =]
theorem uniformRateMatrix_apply (S : Type*) [Fintype S] [DecidableEq S] (d : ℕ)
    (β : ℝ → ℝ) (t : ℝ) (x y : Fin d → S) :
    uniformRateMatrix S d β t x y =
      β t * productTokGenerator (uniformTokGenerator S) d x y := by rfl

end BaseDistributionsAndRateAssumption

/-! ### 3. Discrete scores, reverse rate matrices, training losses, and IPMs -/

section ScoresAndLosses

/-- Concrete/discrete score ratio `s(x)_y = p(y) / p(x)`. -/
noncomputable def discreteScore {Ω : Type*} (p : Ω → ℝ) (x y : Ω) : ℝ := p y / p x

theorem discreteScore_def {Ω : Type*} (p : Ω → ℝ) :
    discreteScore p = fun x y ↦ p y / p x := by rfl

@[simp, grind =]
theorem discreteScore_apply {Ω : Type*} (p : Ω → ℝ) (x y : Ω) :
    discreteScore p x y = p y / p x := by rfl

section ReverseRateMatrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Reverse or approximate reverse CTMC rate matrix induced by forward rate matrix `Q` and score
field `s`: off-diagonal `(x, y) ↦ s x y * Q y x` and zero row sums. -/
def revRateMatrix (Q : Matrix Ω Ω ℝ) (s : Ω → Ω → ℝ) : Matrix Ω Ω ℝ :=
  ProbabilityTheory.stdRateMatrix (fun x y ↦ if x = y then 0 else s x y * Q y x)

theorem revRateMatrix_def (Q : Matrix Ω Ω ℝ) (s : Ω → Ω → ℝ) :
    revRateMatrix Q s =
      ProbabilityTheory.stdRateMatrix (fun x y ↦ if x = y then 0 else s x y * Q y x) := by rfl

@[simp, grind =]
theorem revRateMatrix_of_ne (Q : Matrix Ω Ω ℝ) (s : Ω → Ω → ℝ) {x y : Ω} (hxy : x ≠ y) :
    revRateMatrix Q s x y = s x y * Q y x := by
  rw [revRateMatrix_def, ProbabilityTheory.stdRateMatrix_of_ne _ hxy,
    ite_eq_right_iff.mpr fun h ↦ (hxy h).elim]

@[simp, grind =]
theorem revRateMatrix_diag (Q : Matrix Ω Ω ℝ) (s : Ω → Ω → ℝ) (x : Ω) :
    revRateMatrix Q s x x = -∑ y ∈ Finset.univ.erase x, s x y * Q y x := by
  rw [revRateMatrix_def, ProbabilityTheory.stdRateMatrix_diag]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun y hy ↦ ?_)
  exact ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hy).symm h).elim

/-- Every row of `revRateMatrix Q s` sums to `0`. -/
theorem sum_revRateMatrix_row (Q : Matrix Ω Ω ℝ) (s : Ω → Ω → ℝ) (x : Ω) :
    ∑ y : Ω, revRateMatrix Q s x y = 0 := by
  exact ProbabilityTheory.sum_stdRateMatrix_row _ x

/-- `revRateMatrix Q s` is a Markov generator whenever off-diagonal `Q y x` and `s x y` are
nonnegative. -/
theorem isMarkovGenerator_revRateMatrix {Q : Matrix Ω Ω ℝ} {s : Ω → Ω → ℝ}
    (hQ : ∀ x y, x ≠ y → 0 ≤ Q y x) (hs : ∀ x y, x ≠ y → 0 ≤ s x y) :
    (revRateMatrix Q s).IsMarkovGenerator := by
  refine ProbabilityTheory.isMarkovGenerator_stdRateMatrix fun x y ↦ ?_
  split_ifs with hxy
  · exact le_rfl
  · exact mul_nonneg (hs x y hxy) (hQ x y hxy)

/-- Off-diagonal entries of `revRateMatrix` for `uniformRateMatrix` at single-token updates equal
`(β t / card S) * s x (update x i v)`. -/
theorem revRateMatrix_uniformRateMatrix_update {S : Type*} [Fintype S] [DecidableEq S]
    (d : ℕ) (β : ℝ → ℝ) (t : ℝ) (s : (Fin d → S) → (Fin d → S) → ℝ)
    (x : Fin d → S) (i : Fin d) {v : S} (hv : v ≠ x i) :
    revRateMatrix (uniformRateMatrix S d β t) s x (Function.update x i v) =
      (β t / (Fintype.card S : ℝ)) * s x (Function.update x i v) := by
  let y := Function.update x i v
  have hne : x ≠ y := fun h ↦ hv (by simpa [y] using (congrFun h i).symm)
  have hback : x = Function.update y i (x i) := by
    ext j; by_cases hj : j = i <;> simp [y, hj]
  have hxi : x i ≠ y i := by simp [y, hv.symm]
  have hprod : productTokGenerator (uniformTokGenerator S) d y x =
      uniformTokGenerator S v (x i) := by
    rw [hback, productTokGenerator_update_ne _ _ y i hxi]
    simp [y]
  change revRateMatrix (uniformRateMatrix S d β t) s x y = (β t / (Fintype.card S : ℝ)) * s x y
  rw [revRateMatrix_of_ne _ _ hne, uniformRateMatrix_apply, hprod]
  simp [uniformTokGenerator_apply, hv, div_eq_mul_inv]
  ring

/-- Off-diagonal entries of `revRateMatrix` for `maskedRateMatrix` at single-token unmaskings
(`x i = m` and `v ≠ m`) equal `β t * s x (update x i v)`. -/
theorem revRateMatrix_maskedRateMatrix_update {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) (β : ℝ → ℝ) (t : ℝ) (s : (Fin d → S) → (Fin d → S) → ℝ)
    (x : Fin d → S) (i : Fin d) (hxm : x i = m) {v : S} (hvm : v ≠ m) :
    revRateMatrix (maskedRateMatrix m d β t) s x (Function.update x i v) =
      β t * s x (Function.update x i v) := by
  have hv : v ≠ x i := by rwa [hxm]
  let y := Function.update x i v
  have hne : x ≠ y := fun h ↦ hv (by simpa [y] using (congrFun h i).symm)
  have hback : x = Function.update y i (x i) := by
    ext j; by_cases hj : j = i <;> simp [y, hj]
  have hxi : x i ≠ y i := by simp [y, hv.symm]
  have hprod : productTokGenerator (maskedTokGenerator S m) d y x =
      maskedTokGenerator S m v (x i) := by
    rw [hback, productTokGenerator_update_ne _ _ y i hxi]
    simp [y]
  change revRateMatrix (maskedRateMatrix m d β t) s x y = β t * s x y
  rw [revRateMatrix_of_ne _ _ hne, maskedRateMatrix_apply, hprod]
  simp [maskedTokGenerator_apply, hxm, hvm]
  ring

end ReverseRateMatrix

section LossFunctionals

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Weighted score-matching (WSM) training loss with general weights `w_t(x, y)`. -/
noncomputable def wsmLossWeighted (w : ℝ → Ω → Ω → ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) *
    ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x, w t x y * (s t x y - sTil t x y) ^ 2

theorem wsmLossWeighted_def (w : ℝ → Ω → Ω → ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) :
    wsmLossWeighted w p s sTil T = ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) *
      ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x, w t x y * (s t x y - sTil t x y) ^ 2 := by rfl

/-- Transition-weighted score-matching (WSM) training loss with `w_t(x, y) = Q_t(y, x)`. -/
noncomputable def wsmLoss (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) : ℝ :=
  wsmLossWeighted (fun t x y ↦ Q t y x) p s sTil T

theorem wsmLoss_def (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) :
    wsmLoss Q p s sTil T = ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) *
      ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x, Q t y x * (s t x y - sTil t x y) ^ 2 := by rfl

/-- `wsmLoss` is nonnegative whenever `T ≥ 0`, `p t` is nonnegative, and `Q t` has nonnegative
off-diagonal entries. -/
theorem wsmLoss_nonneg {Q : ℝ → Matrix Ω Ω ℝ} {p : ℝ → Ω → ℝ}
    (s sTil : ℝ → Ω → Ω → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ p t x)
    (hQ : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ Q t y x) :
    0 ≤ wsmLoss Q p s sTil T := by
  rw [wsmLoss_def]
  refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hp t ht x) (Finset.sum_nonneg fun y hy ↦
      mul_nonneg (hQ t ht x y (Finset.ne_of_mem_erase hy).symm) (sq_nonneg _)))

/-- Negative-entropy Bregman generator `φ(a) = a log a - a`. -/
noncomputable def bregmanGen (a : ℝ) : ℝ := a * Real.log a - a

theorem bregmanGen_def (a : ℝ) : bregmanGen a = a * Real.log a - a := by rfl

/-- Bregman divergence `D_φ(a, b) = a log(a / b) + b - a` generated by `φ(a) = a log a - a`. -/
noncomputable def bregmanDiv (a b : ℝ) : ℝ := a * Real.log (a / b) + b - a

theorem bregmanDiv_def (a b : ℝ) :
    bregmanDiv a b = a * Real.log (a / b) + b - a := by rfl

@[simp, grind =]
theorem bregmanDiv_self (a : ℝ) : bregmanDiv a a = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [bregmanDiv]
  · simp [bregmanDiv, div_self ha]

/-- Score entropy (SE) training loss with general weights `w_t(x, y)`. -/
noncomputable def seLossWeighted (w : ℝ → Ω → Ω → ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x, w t x y * bregmanDiv (s t x y) (sTil t x y)

theorem seLossWeighted_def (w : ℝ → Ω → Ω → ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) :
    seLossWeighted w p s sTil T = ∫ t in (0 : ℝ)..T,
      ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x, w t x y * bregmanDiv (s t x y) (sTil t x y) := by
  rfl

/-- Transition-weighted score entropy (SE) training loss with `w_t(x, y) = Q_t(y, x)`. -/
noncomputable def seLoss (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) : ℝ :=
  seLossWeighted (fun t x y ↦ Q t y x) p s sTil T

theorem seLoss_def (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) :
    seLoss Q p s sTil T = ∫ t in (0 : ℝ)..T,
      ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x, Q t y x * bregmanDiv (s t x y) (sTil t x y) := by
  rfl

/-- Weighted relative score-matching (WRSM) loss on `[0, T]`. -/
noncomputable def wrsmLoss (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
      Q t y x * s t x y * (1 - sTil t x y / s t x y) ^ 2

theorem wrsmLoss_def (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) :
    wrsmLoss Q p s sTil T = ∫ t in (0 : ℝ)..T,
      ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * s t x y * (1 - sTil t x y / s t x y) ^ 2 := by rfl

end LossFunctionals

section IPMDistance

variable {Ω : Type*} [Fintype Ω]

/-- Integral probability metric (IPM) discrepancy `γ_Ψ(p, q) = sup_{ψ ∈ Ψ} |E_p[ψ] - E_q[ψ]|`. -/
noncomputable def ipmDist (Psi : Set (Ω → ℝ)) (p q : Ω → ℝ) : ℝ :=
  sSup ((fun ψ : Ω → ℝ ↦ |∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x|) '' Psi)

theorem ipmDist_def (Psi : Set (Ω → ℝ)) (p q : Ω → ℝ) :
    ipmDist Psi p q =
      sSup ((fun ψ : Ω → ℝ ↦ |∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x|) '' Psi) := by rfl

/-- Upper bound for `ipmDist Psi p q` when `Psi` is nonempty and expectation discrepancies are
bounded by `M`. -/
theorem ipmDist_le {Psi : Set (Ω → ℝ)} (hne : Psi.Nonempty) (p q : Ω → ℝ) {M : ℝ}
    (hle : ∀ ψ ∈ Psi, |∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x| ≤ M) :
    ipmDist Psi p q ≤ M := by
  obtain ⟨ψ₀, hψ₀⟩ := hne
  refine Real.sSup_le (fun r ⟨ψ, hψ, hr⟩ ↦ hr ▸ hle ψ hψ) ?_
  exact (abs_nonneg _).trans (hle ψ₀ hψ₀)

/-- Pointwise evaluation lower bound for `ipmDist Psi p q` when `Psi` is uniformly bounded. -/
theorem abs_expectation_sub_le_ipmDist {Psi : Set (Ω → ℝ)} {p q : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    {C : ℝ} (hC : ∀ ψ ∈ Psi, ∀ x, |ψ x| ≤ C) {ψ : Ω → ℝ} (hψ : ψ ∈ Psi) :
    |∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x| ≤ ipmDist Psi p q := by
  refine le_csSup ⟨2 * max C 0, ?_⟩ ⟨ψ, hψ, rfl⟩
  rintro _ ⟨φ, hφ, rfl⟩
  calc |∑ x : Ω, p x * φ x - ∑ x : Ω, q x * φ x|
      ≤ |∑ x : Ω, p x * φ x| + |∑ x : Ω, q x * φ x| := abs_sub _ _
    _ ≤ (∑ x : Ω, |p x * φ x|) + ∑ x : Ω, |q x * φ x| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ x : Ω, p x * max C 0) + ∑ x : Ω, q x * max C 0 := by
        refine add_le_add (Finset.sum_le_sum fun x _ ↦ ?_) (Finset.sum_le_sum fun x _ ↦ ?_)
        · rw [abs_mul, abs_of_nonneg (hp.nonneg x)]
          exact mul_le_mul_of_nonneg_left ((hC φ hφ x).trans (le_max_left _ _)) (hp.nonneg x)
        · rw [abs_mul, abs_of_nonneg (hq.nonneg x)]
          exact mul_le_mul_of_nonneg_left ((hC φ hφ x).trans (le_max_left _ _)) (hq.nonneg x)
    _ = 2 * max C 0 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hp.sum_eq_one, hq.sum_eq_one, one_mul, two_mul]

end IPMDistance

end ScoresAndLosses

/-! ### 4. Successor sets and cubic remainder loss -/

section SuccessorAndCubicLoss

/-- Forward successor set `N^←(y)` of sequences obtained by masking a single non-mask coordinate
`i : Fin d` of `y`. -/
def successorSet {S : Type*} (m : S) (d : ℕ) (y : Fin d → S) : Set (Fin d → S) :=
  {x : Fin d → S | ∃ i : Fin d, (∀ j, j ≠ i → x j = y j) ∧ x i = m ∧ y i ≠ m}

theorem successorSet_def {S : Type*} (m : S) (d : ℕ) (y : Fin d → S) :
    successorSet m d y =
      {x : Fin d → S | ∃ i : Fin d, (∀ j, j ≠ i → x j = y j) ∧ x i = m ∧ y i ≠ m} := by rfl

@[simp, grind =]
theorem mem_successorSet_iff {S : Type*} (m : S) (d : ℕ) (y x : Fin d → S) :
    x ∈ successorSet m d y ↔ ∃ i : Fin d, (∀ j, j ≠ i → x j = y j) ∧ x i = m ∧ y i ≠ m := by
  exact Iff.rfl

/-- Finite successor set `N^←(y)` of sequences obtained by masking one non-mask coordinate of
`y`. -/
def successorFinset {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (y : Fin d → S) :
    Finset (Fin d → S) :=
  (Finset.univ.filter (fun i : Fin d ↦ y i ≠ m)).image (fun i ↦ Function.update y i m)

theorem successorFinset_def {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (y : Fin d → S) :
    successorFinset m d y =
      (Finset.univ.filter (fun i : Fin d ↦ y i ≠ m)).image (fun i ↦ Function.update y i m) := by rfl

@[simp, grind =]
theorem mem_successorFinset_iff {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (y x : Fin d → S) :
    x ∈ successorFinset m d y ↔ ∃ i : Fin d, (∀ j, j ≠ i → x j = y j) ∧ x i = m ∧ y i ≠ m := by
  simp only [successorFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hyi, hxi⟩ ↦ ⟨i, fun j hji ↦ by rw [← hxi, Function.update_of_ne hji],
    by rw [← hxi, Function.update_self], hyi⟩, fun ⟨i, hother, hxm, hym⟩ ↦ ⟨i, hym, ?_⟩⟩
  ext j
  by_cases hj : j = i
  · subst hj; simp [hxm]
  · rw [Function.update_of_ne hj, (hother j hj).symm]

@[simp]
theorem coe_successorFinset {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (y : Fin d → S) :
    (successorFinset m d y : Set (Fin d → S)) = successorSet m d y := by
  ext x; simp

/-- Every member of `successorFinset m d y` is distinct from `y`. -/
theorem ne_of_mem_successorFinset {S : Type*} [DecidableEq S] {m : S} {d : ℕ} {y x : Fin d → S}
    (hx : x ∈ successorFinset m d y) : x ≠ y := by
  obtain ⟨i, _, hxm, hym⟩ := (mem_successorFinset_iff m d y x).mp hx
  intro hxy
  exact hym (by rw [← hxy, hxm])

/-- The successor set `successorFinset m d y` has cardinality at most `d`. -/
theorem card_successorFinset_le {S : Type*} [DecidableEq S] (m : S) (d : ℕ) (y : Fin d → S) :
    (successorFinset m d y).card ≤ d := by
  calc (successorFinset m d y).card
      ≤ (Finset.univ.filter (fun i : Fin d ↦ y i ≠ m)).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
    _ = d := Fintype.card_fin d

@[simp, grind =]
theorem successorFinset_allMaskSeq {S : Type*} [DecidableEq S] (m : S) (d : ℕ) :
    successorFinset m d (allMaskSeq m d) = ∅ := by
  ext x; simp

/-- Conditional distribution `p(y | y ≠ mVec) = p(y) / (1 - p(mVec))` for `y ≠ mVec`, and `0` at
`mVec`. -/
noncomputable def condNonMaskDist {S : Type*} [DecidableEq S] {d : ℕ}
    (p : (Fin d → S) → ℝ) (m : S) (y : Fin d → S) : ℝ :=
  if y = allMaskSeq m d then 0 else p y / (1 - p (allMaskSeq m d))

theorem condNonMaskDist_def {S : Type*} [DecidableEq S] {d : ℕ}
    (p : (Fin d → S) → ℝ) (m : S) :
    condNonMaskDist p m =
      fun y ↦ if y = allMaskSeq m d then 0 else p y / (1 - p (allMaskSeq m d)) := by rfl

@[simp, grind =]
theorem condNonMaskDist_apply {S : Type*} [DecidableEq S] {d : ℕ}
    (p : (Fin d → S) → ℝ) (m : S) (y : Fin d → S) :
    condNonMaskDist p m y =
      if y = allMaskSeq m d then 0 else p y / (1 - p (allMaskSeq m d)) := by rfl

/-- Whenever `p` is a probability distribution with `p (allMaskSeq m d) < 1`,
`condNonMaskDist p m` is a probability distribution on `Fin d → S`. -/
theorem isProbDist_condNonMaskDist {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    {p : (Fin d → S) → ℝ} (hp : ProbabilityTheory.IsProbDist p) {m : S}
    (hm : p (allMaskSeq m d) < 1) :
    ProbabilityTheory.IsProbDist (condNonMaskDist p m) := by
  have hden : 0 < 1 - p (allMaskSeq m d) := sub_pos.mpr hm
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [condNonMaskDist_apply]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hp.nonneg y) hden.le
  · have hsum : ∑ y : Fin d → S, condNonMaskDist p m y =
        (∑ y ∈ Finset.univ.erase (allMaskSeq m d), p y) / (1 - p (allMaskSeq m d)) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (allMaskSeq m d))]
      simp only [condNonMaskDist_apply, ite_true, add_zero, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hy) h).elim
    have herase : ∑ y ∈ Finset.univ.erase (allMaskSeq m d), p y = 1 - p (allMaskSeq m d) := by
      have := Finset.sum_erase_add Finset.univ p (Finset.mem_univ (allMaskSeq m d))
      linarith [hp.sum_eq_one]
    rw [hsum, herase, div_self hden.ne']

/-- Cubic remainder term `L_3(s, \tilde{s})` in the masked diffusion convergence bound. -/
noncomputable def cubicRemainderLoss {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) (β : ℝ → ℝ) (p : ℝ → (Fin d → S) → ℝ)
    (s sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, β t * (1 - p t (allMaskSeq m d)) *
    ∑ y : Fin d → S, condNonMaskDist (p t) m y *
      ∑ x ∈ successorFinset m d y, |s t x y - sTil t x y| ^ 3 / (s t x y) ^ 3

theorem cubicRemainderLoss_def {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) (β : ℝ → ℝ) (p : ℝ → (Fin d → S) → ℝ)
    (s sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) (T : ℝ) :
    cubicRemainderLoss m d β p s sTil T =
      ∫ t in (0 : ℝ)..T, β t * (1 - p t (allMaskSeq m d)) *
        ∑ y : Fin d → S, condNonMaskDist (p t) m y *
          ∑ x ∈ successorFinset m d y, |s t x y - sTil t x y| ^ 3 / (s t x y) ^ 3 := by rfl

/-- Early-stopped masked cubic remainder term `L_3^δ(s, \tilde{s})` on `[t₀, T]`. -/
noncomputable def cubicRemainderLossIcc {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) (β : ℝ → ℝ) (p : ℝ → (Fin d → S) → ℝ)
    (s sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) (t₀ T : ℝ) : ℝ :=
  ∫ t in t₀..T, β t * (1 - p t (allMaskSeq m d)) *
    ∑ y : Fin d → S, condNonMaskDist (p t) m y *
      ∑ x ∈ successorFinset m d y, |s t x y - sTil t x y| ^ 3 / (s t x y) ^ 3

theorem cubicRemainderLossIcc_def {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) (β : ℝ → ℝ) (p : ℝ → (Fin d → S) → ℝ)
    (s sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) (t₀ T : ℝ) :
    cubicRemainderLossIcc m d β p s sTil t₀ T =
      ∫ t in t₀..T, β t * (1 - p t (allMaskSeq m d)) *
        ∑ y : Fin d → S, condNonMaskDist (p t) m y *
          ∑ x ∈ successorFinset m d y, |s t x y - sTil t x y| ^ 3 / (s t x y) ^ 3 := by rfl

@[simp]
theorem cubicRemainderLossIcc_zero {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) (β : ℝ → ℝ) (p : ℝ → (Fin d → S) → ℝ)
    (s sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) (T : ℝ) :
    cubicRemainderLossIcc m d β p s sTil 0 T = cubicRemainderLoss m d β p s sTil T := by rfl

end SuccessorAndCubicLoss

/-! ### 5. Exit/entrance rates and general/truncated losses (`v5`) -/

section GeneralRatesAndTruncatedLosses

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Exit rate `μ^out(x) = ∑_{y ≠ x} Q(x, y)` from state `x`. -/
def exitRate (Q : Matrix Ω Ω ℝ) (x : Ω) : ℝ :=
  ∑ y ∈ Finset.univ.erase x, Q x y

theorem exitRate_def (Q : Matrix Ω Ω ℝ) (x : Ω) :
    exitRate Q x = ∑ y ∈ Finset.univ.erase x, Q x y := by rfl

/-- For a Markov generator `Q`, the exit rate `exitRate Q x` equals `-Q x x`. -/
theorem exitRate_eq_neg_diag {Q : Matrix Ω Ω ℝ} (hQ : Q.IsMarkovGenerator) (x : Ω) :
    exitRate Q x = -Q x x :=
  hQ.departureRate_eq_neg_diag x

/-- Entrance rate `μ^in(x) = ∑_{y ≠ x} Q(y, x)` into state `x`. -/
def entranceRate (Q : Matrix Ω Ω ℝ) (x : Ω) : ℝ :=
  ∑ y ∈ Finset.univ.erase x, Q y x

theorem entranceRate_def (Q : Matrix Ω Ω ℝ) (x : Ω) :
    entranceRate Q x = ∑ y ∈ Finset.univ.erase x, Q y x := by rfl

/-- `t₀`-truncated weighted score-matching (WSM) loss `L_WSM^{t₀}` on `[t₀, T]`. -/
noncomputable def wsmLossIcc (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (t₀ T : ℝ) : ℝ :=
  ∫ t in t₀..T, (1 / 2 : ℝ) *
    ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x, Q t y x * (s t x y - sTil t x y) ^ 2

theorem wsmLossIcc_def (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (t₀ T : ℝ) :
    wsmLossIcc Q p s sTil t₀ T = ∫ t in t₀..T, (1 / 2 : ℝ) *
      ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x, Q t y x * (s t x y - sTil t x y) ^ 2 := by rfl

@[simp]
theorem wsmLossIcc_zero (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) :
    wsmLossIcc Q p s sTil 0 T = wsmLoss Q p s sTil T := by rfl

/-- `t₀`-truncated score entropy (SE) loss `L_SE^{t₀}` on `[t₀, T]`. -/
noncomputable def seLossIcc (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (t₀ T : ℝ) : ℝ :=
  ∫ t in t₀..T,
    ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x, Q t y x * bregmanDiv (s t x y) (sTil t x y)

theorem seLossIcc_def (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (t₀ T : ℝ) :
    seLossIcc Q p s sTil t₀ T = ∫ t in t₀..T,
      ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x, Q t y x * bregmanDiv (s t x y) (sTil t x y) := by
  rfl

@[simp]
theorem seLossIcc_zero (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) :
    seLossIcc Q p s sTil 0 T = seLoss Q p s sTil T := by rfl

/-- `t₀`-truncated weighted relative score-matching (WRSM) loss on `[t₀, T]`. -/
noncomputable def wrsmLossIcc (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (t₀ T : ℝ) : ℝ :=
  ∫ t in t₀..T,
    ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
      Q t y x * s t x y * (1 - sTil t x y / s t x y) ^ 2

theorem wrsmLossIcc_def (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (t₀ T : ℝ) :
    wrsmLossIcc Q p s sTil t₀ T = ∫ t in t₀..T,
      ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * s t x y * (1 - sTil t x y / s t x y) ^ 2 := by rfl

@[simp]
theorem wrsmLossIcc_zero (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) :
    wrsmLossIcc Q p s sTil 0 T = wrsmLoss Q p s sTil T := by rfl

/-- General-rate cubic remainder term `L_3` on `[t₀, T]` (`main.tex:775-777`, LHS). -/
noncomputable def cubicRemainderLossGeneralIcc (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (t₀ T : ℝ) : ℝ :=
  ∫ t in t₀..T,
    ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
      Q t y x * (|s t x y - sTil t x y| ^ 3 / (s t x y) ^ 2)

theorem cubicRemainderLossGeneralIcc_def (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (t₀ T : ℝ) :
    cubicRemainderLossGeneralIcc Q p s sTil t₀ T = ∫ t in t₀..T,
      ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (|s t x y - sTil t x y| ^ 3 / (s t x y) ^ 2) := by rfl

/-- General-rate cubic remainder term `L_3` on `[0, T]`. -/
noncomputable def cubicRemainderLossGeneral (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) : ℝ :=
  cubicRemainderLossGeneralIcc Q p s sTil 0 T

theorem cubicRemainderLossGeneral_def (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) :
    cubicRemainderLossGeneral Q p s sTil T = cubicRemainderLossGeneralIcc Q p s sTil 0 T := by rfl

/-- Exit-routed general-rate cubic remainder term on `[t₀, T]` (`main.tex:775-777`, RHS,
`Lemma E.13`, Case 3). -/
noncomputable def cubicRemainderLossExitIcc (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (t₀ T : ℝ) : ℝ :=
  ∫ t in t₀..T,
    ∑ y : Ω, p t y * ∑ x ∈ Finset.univ.erase y,
      Q t y x * (|s t x y - sTil t x y| ^ 3 / (s t x y) ^ 3)

theorem cubicRemainderLossExitIcc_def (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ)
    (s sTil : ℝ → Ω → Ω → ℝ) (t₀ T : ℝ) :
    cubicRemainderLossExitIcc Q p s sTil t₀ T = ∫ t in t₀..T,
      ∑ y : Ω, p t y * ∑ x ∈ Finset.univ.erase y,
        Q t y x * (|s t x y - sTil t x y| ^ 3 / (s t x y) ^ 3) := by rfl

/-- Uniform-rate cubic remainder term on `[t₀, T]` (`main.tex:774`,
`Lemma E.13`, Case 2). -/
noncomputable def cubicRemainderLossUniformIcc (S : Type*) [Fintype S] [DecidableEq S]
    (d : ℕ) (β : ℝ → ℝ) (p : ℝ → (Fin d → S) → ℝ)
    (s sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) (t₀ T : ℝ) : ℝ :=
  ∫ t in t₀..T,
    ∑ x : Fin d → S, p t x * ((β t / (Fintype.card S : ℝ)) *
      ∑ y ∈ Finset.univ.filter (fun y : Fin d → S ↦ hammingDist y x = 1),
        |s t x y - sTil t x y| ^ 3 / (s t x y) ^ 2)

theorem cubicRemainderLossUniformIcc_def (S : Type*) [Fintype S] [DecidableEq S]
    (d : ℕ) (β : ℝ → ℝ) (p : ℝ → (Fin d → S) → ℝ)
    (s sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) (t₀ T : ℝ) :
    cubicRemainderLossUniformIcc S d β p s sTil t₀ T = ∫ t in t₀..T,
      ∑ x : Fin d → S, p t x * ((β t / (Fintype.card S : ℝ)) *
        ∑ y ∈ Finset.univ.filter (fun y : Fin d → S ↦ hammingDist y x = 1),
          |s t x y - sTil t x y| ^ 3 / (s t x y) ^ 2) := by rfl

/-- Uniform-rate cubic remainder term on `[0, T]`. -/
noncomputable def cubicRemainderLossUniform (S : Type*) [Fintype S] [DecidableEq S]
    (d : ℕ) (β : ℝ → ℝ) (p : ℝ → (Fin d → S) → ℝ)
    (s sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) (T : ℝ) : ℝ :=
  cubicRemainderLossUniformIcc S d β p s sTil 0 T

theorem cubicRemainderLossUniform_def (S : Type*) [Fintype S] [DecidableEq S]
    (d : ℕ) (β : ℝ → ℝ) (p : ℝ → (Fin d → S) → ℝ)
    (s sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) (T : ℝ) :
    cubicRemainderLossUniform S d β p s sTil T =
      cubicRemainderLossUniformIcc S d β p s sTil 0 T := by rfl

end GeneralRatesAndTruncatedLosses

end Papers.arxiv_2605_17232
