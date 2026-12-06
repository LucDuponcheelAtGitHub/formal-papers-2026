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

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Interval
public import Papers.arxiv_2602_10926.MultiIndexCalculus
public import Papers.arxiv_2602_10926.OperatorRepresentations
public import Papers.arxiv_2602_10926.PolyLFSpace
public import Papers.arxiv_2602_10926.SequenceFrechet
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Chapter 3 and Chapter 4 Operator Exercises (`arXiv:2602.10926v1`)

This module formalizes the remaining formalizable operator exercises from Chapters 3 and 4 of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), under standard Lean axioms.

## Main declarations

- **Chapter 3 Problems (`L1736–1789`)**:
  - `Papers.«arxiv-2602.10926».not_finiteDimensional_range_of_finiteSupport_coeffs`,
    `Papers.«arxiv-2602.10926».infinite_support_canonicalCoeffs_of_finiteRank` (`L1736–1749`).
  - `Papers.«arxiv-2602.10926».scalingOp`,
    `Papers.«arxiv-2602.10926».isDiagonalOp_scalingOp`,
    `Papers.«arxiv-2602.10926».diagonalSeq_scalingOp`,
    `Papers.«arxiv-2602.10926».scalingOp_eq_diffOpOfCoeffs` (Ch. 3, Problem 3).
  - `Papers.«arxiv-2602.10926».charZeroCanonicalCoeffs`,
    `Papers.«arxiv-2602.10926».existsUnique_diffOpOfCoeffs_charZero`,
    `Papers.«arxiv-2602.10926».complexCanonicalReprEquiv`,
    `Papers.«arxiv-2602.10926».complex_isDiagonalOp_iff_existsUnique_diffOp` (`L1785(a)`).
  - `Papers.«arxiv-2602.10926».not_exists_diffOpOfCoeffs_of_char_pos`,
    `Papers.«arxiv-2602.10926».hasseOpOfCoeffs`,
    `Papers.«arxiv-2602.10926».hasseCanonicalCoeffs`,
    `Papers.«arxiv-2602.10926».hasseCanonicalCoeffs_explicit`,
    `Papers.«arxiv-2602.10926».existsUnique_hasseOpOfCoeffs`,
    `Papers.«arxiv-2602.10926».hasse_isDiagonalOp_iff_existsUnique_hasseOp` (`L1787(b)`).
- **Chapter 4 Problems (`L2124–2182`)**:
  - `Papers.«arxiv-2602.10926».not_firstCountableTopology_polyLF`,
    `Papers.«arxiv-2602.10926».not_firstCountableTopology_canonicalCoeffProductLF`,
    `Papers.«arxiv-2602.10926».isStrictLFSpace_of_isFrechetSpace`,
    `Papers.«arxiv-2602.10926».exists_isFrechetSpace_and_isStrictLFSpace_polyEnd` (`L2124–2137`).
  - `Papers.«arxiv-2602.10926».continuous_seqEnd_repr`,
    `Papers.«arxiv-2602.10926».continuous_seqEnd_matrix_finite_rows`,
    `Papers.«arxiv-2602.10926».rankOneConstSeqOp_infinite_column`,
    `Papers.«arxiv-2602.10926».exists_discontinuous_seqEnd_not_riesz`,
    `Papers.«arxiv-2602.10926».exists_discontinuous_seqEnd_no_adjoint` (`L2140–2162` + Hamel-basis
    counterexamples showing continuity is required).
  - `Papers.«arxiv-2602.10926».seqPolyPairing`,
    `Papers.«arxiv-2602.10926».seqDualOp`,
    `Papers.«arxiv-2602.10926».seqDualOp_continuous`,
    `Papers.«arxiv-2602.10926».seqDualOp_adjoint`,
    `Papers.«arxiv-2602.10926».polyDualOp`,
    `Papers.«arxiv-2602.10926».polyDualOp_adjoint`,
    `Papers.«arxiv-2602.10926».polyDualOp_seqDualOp`,
    `Papers.«arxiv-2602.10926».seqDualOp_polyDualOp` (`L2165–2182`).

## Formalization notes

None (in Ch. 4 `L2140` and `L2165`, continuity of $S : \mathbb{C}^{\mathbb{N}_0^n} \to
\mathbb{C}^{\mathbb{N}_0^n}$ is required for `(a)` and `$S^{**} = S$`, as witnessed by
`exists_discontinuous_seqEnd_not_riesz` and `exists_discontinuous_seqEnd_no_adjoint`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10926

open Filter Function MvPolynomial Set Topology
open scoped Uniformity

/-! ### 1. Chapter 3 Exercises (`L1736–1789`) -/

section Chapter3Exercises

/-- **Ch. 3 Problem (`L1736–1745(a)`) Disproof**: for `n ≥ 1`, finitely many nonzero `q_α`
do not force finite-dimensional range, witnessed by `T = LinearMap.id` (`q_0 = 1`, `q_α = 0` for
`α ≠ 0`). -/
theorem not_finiteDimensional_range_of_finiteSupport_coeffs (n : ℕ) [NeZero n] :
    let T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ := LinearMap.id
    Set.Finite {α : Fin n →₀ ℕ | canonicalCoeffs T α ≠ 0} ∧
      ¬ FiniteDimensional ℝ (LinearMap.range T) := by
  intro T
  refine ⟨(Set.finite_singleton (0 : Fin n →₀ ℕ)).subset fun α hα ↦ ?_, fun hfin ↦ ?_⟩
  · by_contra hne
    rw [Set.mem_singleton_iff] at hne
    apply hα
    simp [T, canonicalCoeffs_id, hne]
  · have htop : (⊤ : Submodule ℝ (MvPolynomial (Fin n) ℝ)) = LinearMap.range T := by
      simp [T]
    have : FiniteDimensional ℝ (⊤ : Submodule ℝ (MvPolynomial (Fin n) ℝ)) := htop ▸ hfin
    have : FiniteDimensional ℝ (MvPolynomial (Fin n) ℝ) :=
      (Submodule.topEquiv (R := ℝ) (M := MvPolynomial (Fin n) ℝ)).finiteDimensional
    let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hli : LinearIndependent ℝ (fun m : ℕ ↦ (monomial (Finsupp.single k0 m) (1 : ℝ))) := by
      have hinj : Injective (fun m : ℕ ↦ Finsupp.single k0 m) := fun a b h ↦ by
        simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f k0) h
      exact (MvPolynomial.basisMonomials (Fin n) ℝ).linearIndependent.comp _ hinj
    exact Infinite.not_finite hli.finite

/-- **Ch. 3 Problem (`L1736–1748(b)`) Disproof**: for `n ≥ 1`, a finite-rank operator need not
have finitely many nonzero `q_α`, witnessed by `T = evalZeroOp n` (`dim range = 1`, yet
`canonicalCoeffs T α ≠ 0` for all `α`). -/
theorem infinite_support_canonicalCoeffs_of_finiteRank (n : ℕ) [NeZero n] :
    FiniteDimensional ℝ (LinearMap.range (evalZeroOp n)) ∧
      Set.Infinite {α : Fin n →₀ ℕ | canonicalCoeffs (evalZeroOp n) α ≠ 0} := by
  have hle : LinearMap.range (evalZeroOp n) ≤ Submodule.span ℝ {(1 : MvPolynomial (Fin n) ℝ)} := by
    rintro _ ⟨f, rfl⟩
    rw [evalZeroOp_apply, ← mul_one (C (MvPolynomial.eval 0 f)), ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have : FiniteDimensional ℝ (Submodule.span ℝ {(1 : MvPolynomial (Fin n) ℝ)}) :=
    Module.Finite.span_singleton ℝ (1 : MvPolynomial (Fin n) ℝ)
  have hfin : FiniteDimensional ℝ (LinearMap.range (evalZeroOp n)) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hcoeff : ∀ α : Fin n →₀ ℕ,
      canonicalCoeffs (evalZeroOp n) α =
        ((-1 : ℝ) ^ multiDeg α / (multiFactorial α : ℝ)) • monomial α (1 : ℝ) := by
    have h := congrFun (congrArg (canonicalCoeffs) (evalZeroOp_eq_diffOpOfCoeffs n))
    intro α
    rw [h α, canonicalCoeffs_diffOpOfCoeffs]
  have huniv : {α : Fin n →₀ ℕ | canonicalCoeffs (evalZeroOp n) α ≠ 0} = Set.univ := by
    ext α
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    rw [Set.mem_ofPred_eq, hcoeff α]
    have hc : (-1 : ℝ) ^ multiDeg α / (multiFactorial α : ℝ) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))
    intro h0
    have hcoeff_α := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff α) h0
    simp only [coeff_smul, coeff_monomial, ↓reduceIte, smul_eq_mul, mul_one,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff_α
    exact hc hcoeff_α
  rw [huniv]
  refine ⟨hfin, Set.infinite_univ_iff.mpr ?_⟩
  let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  exact Infinite.of_injective (fun m : ℕ ↦ Finsupp.single k0 m) fun a b h ↦ by
    simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f k0) h

/-- **Ch. 3, Problem 3**: the scaling operator
`S_y f(x) = f(x_1 y_1,...,x_n y_n)` on `ℝ[x_1,...,x_n]`. -/
@[nolint defsWithUnderscore]
noncomputable def scalingOp {n : ℕ} (y : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (MvPolynomial.aeval (fun i : Fin n ↦ C (y i) * X i)).toLinearMap

@[simp, grind =]
theorem eval_scalingOp {n : ℕ} (y x : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (scalingOp y f) = MvPolynomial.eval (fun i ↦ x i * y i) f := by
  change MvPolynomial.eval x (MvPolynomial.aeval (fun i ↦ C (y i) * X i) f) = _
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_C, eval_X, hp]; ring

@[simp, grind =]
theorem scalingOp_monomial_one {n : ℕ} (y : Fin n → ℝ) (α : Fin n →₀ ℕ) :
    scalingOp y (monomial α (1 : ℝ)) = (∏ i : Fin n, (y i) ^ (α i)) • monomial α (1 : ℝ) := by
  change MvPolynomial.aeval (fun i ↦ C (y i) * X i) (monomial α 1) = _
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finset.prod_congr rfl (fun i _ ↦ mul_pow (C (y i)) (X i) (α i)), Finset.prod_mul_distrib]
  simp_rw [← map_pow]
  rw [← map_prod, ← smul_eq_C_mul, monomial_eq, C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- `scalingOp y` is a diagonal operator with diagonal sequence `t_α = ∏ i, (y i)^(α i)`. -/
theorem isDiagonalOp_scalingOp {n : ℕ} (y : Fin n → ℝ) : IsDiagonalOp (scalingOp y) :=
  fun α ↦ ⟨∏ i : Fin n, (y i) ^ (α i), scalingOp_monomial_one y α⟩

@[simp, grind =]
theorem diagonalSeq_scalingOp {n : ℕ} (y : Fin n → ℝ) (α : Fin n →₀ ℕ) :
    diagonalSeq (scalingOp y) α = ∏ i : Fin n, (y i) ^ (α i) := by
  rw [diagonalSeq_def, scalingOp_monomial_one, coeff_smul, coeff_monomial, ite_eq_left rfl,
    smul_eq_mul, mul_one]

/-- Explicit binomial product identity
`∏ i, (y i)^(α i) = ∑_{β ≤ α} \binom{α}{β} ∏ i, (y i - 1)^(β i)`. -/
private lemma prod_pow_eq_sum_multiChoose {n : ℕ} (y : Fin n → ℝ) (α : Fin n →₀ ℕ) :
    (∏ i : Fin n, (y i) ^ (α i)) =
      ∑ β ∈ Finset.Iic α, (multiChoose α β : ℝ) * (∏ i : Fin n, (y i - 1) ^ (β i)) := by
  have hdecomp : ∀ i : Fin n,
      (y i) ^ (α i) = ∑ k ∈ Finset.Iic (α i), (Nat.choose (α i) k : ℝ) * (y i - 1) ^ k := by
    intro i
    have hpow := add_pow (y i - 1) (1 : ℝ) (α i)
    rw [sub_add_cancel] at hpow
    rw [hpow, Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hdecomp]
  rw [Finset.prod_sum]
  let f : (∀ i ∈ (Finset.univ : Finset (Fin n)), ℕ) → Fin n →₀ ℕ :=
    fun g ↦ Finsupp.equivFunOnFinite.symm fun i ↦ g i (Finset.mem_univ i)
  refine Finset.sum_bij (fun g _ ↦ f g) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_Iic]
    intro i
    exact Finset.mem_Iic.mp (Finset.mem_pi.mp hg i (Finset.mem_univ i))
  · intro g₁ _ g₂ _ h
    funext i hi
    exact DFunLike.congr_fun h i
  · intro β hβ
    refine ⟨fun i _ ↦ β i,
      Finset.mem_pi.mpr fun i _ ↦ Finset.mem_Iic.mpr (Finset.mem_Iic.mp hβ i), ?_⟩
    ext i
    simp [f]
  · intro g _
    have hattach : (∏ i ∈ Finset.univ.attach,
          (Nat.choose (α i.1) (g i.1 i.2) : ℝ) * (y i.1 - 1) ^ (g i.1 i.2)) =
        ∏ i : Fin n, (Nat.choose (α i) (f g i) : ℝ) * (y i - 1) ^ (f g i) := by
      simp [f]
    rw [hattach, Finset.prod_mul_distrib, multiChoose_def, Nat.cast_prod]

/-- **Ch. 3, Problem 3 (b)**: canonical differential representation of
`scalingOp y`, with `c_α = ∏ i, (y i - 1)^(α i)`. -/
theorem scalingOp_eq_diffOpOfCoeffs {n : ℕ} (y : Fin n → ℝ) :
    scalingOp y =
      diffOpOfCoeffs (fun α ↦
        ((∏ i : Fin n, (y i - 1) ^ (α i)) / (multiFactorial α : ℝ)) • monomial α (1 : ℝ)) := by
  refine linearMap_ext_monomial_one fun α ↦ ?_
  rw [scalingOp_monomial_one, diffOpOfCoeffs_diagonal_monomial_one, ← prod_pow_eq_sum_multiChoose]

/-- Coefficient sequence `c_α = ∏ i, (y i - 1)^(α i)` extracted by `canonicalCoeffs`. -/
theorem canonicalCoeffs_scalingOp {n : ℕ} (y : Fin n → ℝ) (α : Fin n →₀ ℕ) :
    canonicalCoeffs (scalingOp y) α =
      ((∏ i : Fin n, (y i - 1) ^ (α i)) / (multiFactorial α : ℝ)) • monomial α (1 : ℝ) := by
  have h := congrFun (congrArg canonicalCoeffs (scalingOp_eq_diffOpOfCoeffs y)) α
  rwa [canonicalCoeffs_diffOpOfCoeffs] at h

/-! #### 1.2 Characteristic-Zero (`ℂ`) and Positive-Characteristic Hasse Representations
(`L1781–1789`) -/

/-- Recursive canonical differential operator coefficients over any characteristic-zero field `𝕜`
(in particular `𝕜 = ℂ` for `L1785(a)`). -/
@[nolint defsWithUnderscore]
noncomputable def charZeroCanonicalCoeffs {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (T : MvPolynomial (Fin n) 𝕜 →ₗ[𝕜] MvPolynomial (Fin n) 𝕜)
    (α : Fin n →₀ ℕ) : MvPolynomial (Fin n) 𝕜 :=
  ((multiFactorial α : 𝕜)⁻¹) •
    (T (monomial α 1) -
      (Finset.Iio α).attach.sum fun β ↦
        charZeroCanonicalCoeffs T β.1 * iterPDeriv β.1 (monomial α 1))
termination_by multiDeg α
decreasing_by
  exact multiDeg_lt_of_lt (Finset.mem_Iio.mp β.2)

theorem charZeroCanonicalCoeffs_eq {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (T : MvPolynomial (Fin n) 𝕜 →ₗ[𝕜] MvPolynomial (Fin n) 𝕜) (α : Fin n →₀ ℕ) :
    charZeroCanonicalCoeffs T α =
      ((multiFactorial α : 𝕜)⁻¹) •
        (T (monomial α 1) -
          ∑ β ∈ Finset.Iio α, charZeroCanonicalCoeffs T β * iterPDeriv β (monomial α 1)) := by
  rw [charZeroCanonicalCoeffs]
  congr 2
  exact Finset.sum_attach (Finset.Iio α)
    (fun β ↦ charZeroCanonicalCoeffs T β * iterPDeriv β (monomial α 1))

private lemma diffOpOfCoeffs_charZeroCanonicalCoeffs {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n : ℕ}
    (T : MvPolynomial (Fin n) 𝕜 →ₗ[𝕜] MvPolynomial (Fin n) 𝕜) :
    diffOpOfCoeffs (charZeroCanonicalCoeffs T) = T := by
  refine linearMap_ext_monomial_one fun α ↦ ?_
  rw [diffOpOfCoeffs_monomial_one]
  have hsplit : Finset.Iic α = insert α (Finset.Iio α) := by
    ext β; simp [le_iff_eq_or_lt]
  rw [hsplit, Finset.sum_insert (by simp), iterPDeriv_monomial_one_self,
    charZeroCanonicalCoeffs_eq T α]
  have hne : (multiFactorial α : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  rw [mul_comm _ (C _), ← smul_eq_C_mul, smul_smul, mul_inv_cancel₀ hne, one_smul,
    sub_add_cancel]

private lemma charZeroCanonicalCoeffs_diffOpOfCoeffs {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) 𝕜) :
    charZeroCanonicalCoeffs (diffOpOfCoeffs q) = q := by
  funext α
  suffices h : ∀ d (β : Fin n →₀ ℕ), multiDeg β ≤ d →
      charZeroCanonicalCoeffs (diffOpOfCoeffs q) β = q β from h (multiDeg α) α le_rfl
  intro d
  induction d with
  | zero =>
    intro β hβ
    have h0 : β = 0 := (multiDeg_eq_zero_iff β).mp (Nat.eq_zero_of_le_zero hβ)
    subst h0
    rw [charZeroCanonicalCoeffs_eq, diffOpOfCoeffs_monomial_one]
    have hIic : Finset.Iic (0 : Fin n →₀ ℕ) = {0} := by ext γ; simp
    have hIio : Finset.Iio (0 : Fin n →₀ ℕ) = ∅ := by ext γ; simp
    rw [hIic, hIio]
    simp
  | succ d ih =>
    intro β hβ
    rw [charZeroCanonicalCoeffs_eq, diffOpOfCoeffs_monomial_one]
    have hsplit : Finset.Iic β = insert β (Finset.Iio β) := by
      ext γ; simp [le_iff_eq_or_lt]
    rw [hsplit, Finset.sum_insert (by simp)]
    have hsum :
        (∑ γ ∈ Finset.Iio β,
            charZeroCanonicalCoeffs (diffOpOfCoeffs q) γ * iterPDeriv γ (monomial β 1)) =
          ∑ γ ∈ Finset.Iio β, q γ * iterPDeriv γ (monomial β 1) := by
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hlt : multiDeg γ < multiDeg β := multiDeg_lt_of_lt (Finset.mem_Iio.mp hγ)
      rw [ih γ (by omega)]
    rw [hsum, add_sub_cancel_right, iterPDeriv_monomial_one_self]
    have hne : (multiFactorial β : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multiFactorial_ne_zero β)
    rw [mul_comm, ← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **Ch. 3 Problem (`L1785(a)`)**: canonical differential representation holds identically over
any field `𝕜` of characteristic zero (in particular `𝕜 = ℂ`). -/
theorem existsUnique_diffOpOfCoeffs_charZero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n : ℕ}
    (T : MvPolynomial (Fin n) 𝕜 →ₗ[𝕜] MvPolynomial (Fin n) 𝕜) :
    ∃! q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) 𝕜, T = diffOpOfCoeffs q := by
  refine ⟨charZeroCanonicalCoeffs T, (diffOpOfCoeffs_charZeroCanonicalCoeffs T).symm, ?_⟩
  intro q hq
  rw [hq, charZeroCanonicalCoeffs_diffOpOfCoeffs]

/-- **Ch. 3 Problem (`L1785(a)` over `ℂ`)**: linear equivalence between `ℂ`-linear endomorphisms
of `ℂ[x_1,...,x_n]` and coefficient families `(q_α)`. -/
@[nolint defsWithUnderscore]
noncomputable def complexCanonicalReprEquiv (n : ℕ) :
    (MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ) ≃ₗ[ℂ]
      ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ) where
  toFun := charZeroCanonicalCoeffs
  map_add' T₁ T₂ := by
    have h := charZeroCanonicalCoeffs_diffOpOfCoeffs
      (charZeroCanonicalCoeffs T₁ + charZeroCanonicalCoeffs T₂)
    rw [diffOpOfCoeffs_add, diffOpOfCoeffs_charZeroCanonicalCoeffs,
      diffOpOfCoeffs_charZeroCanonicalCoeffs] at h
    exact h
  map_smul' r T := by
    have h := charZeroCanonicalCoeffs_diffOpOfCoeffs (r • charZeroCanonicalCoeffs T)
    rw [diffOpOfCoeffs_smul, diffOpOfCoeffs_charZeroCanonicalCoeffs] at h
    exact h
  invFun := diffOpOfCoeffs
  left_inv := diffOpOfCoeffs_charZeroCanonicalCoeffs
  right_inv := charZeroCanonicalCoeffs_diffOpOfCoeffs

/-- **Ch. 3 Problem (`L1785(a)` diagonal case over `ℂ`)**: diagonal `ℂ`-linear operators on
`ℂ[x_1,...,x_n]` have the exact same binomial differential representation. -/
theorem complex_isDiagonalOp_iff_existsUnique_diffOp {n : ℕ}
    (T : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ) :
    (∀ α, ∃ tα : ℂ, T (monomial α 1) = tα • monomial α 1) ↔
      ∃! c : (Fin n →₀ ℕ) → ℂ,
        T = diffOpOfCoeffs (fun α ↦ (c α / (multiFactorial α : ℂ)) • monomial α 1) := by
  have heval_diag : ∀ (c : (Fin n →₀ ℕ) → ℂ) (α : Fin n →₀ ℕ),
      diffOpOfCoeffs (fun β ↦ (c β / (multiFactorial β : ℂ)) • monomial β 1) (monomial α 1) =
        (∑ β ∈ Finset.Iic α, (multiChoose α β : ℂ) * c β) • monomial α (1 : ℂ) := by
    intro c α
    rw [diffOpOfCoeffs_monomial_one]
    have hterm : ∀ β ∈ Finset.Iic α,
        ((c β / (multiFactorial β : ℂ)) • monomial β (1 : ℂ)) * iterPDeriv β (monomial α 1) =
          ((multiChoose α β : ℂ) * c β) • monomial α (1 : ℂ) := by
      intro β hβ
      have hβα : β ≤ α := Finset.mem_Iic.mp hβ
      have hne : (multiFactorial β : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (multiFactorial_ne_zero β)
      rw [iterPDeriv_monomial, ite_eq_left hβα, smul_mul_assoc, mul_one, monomial_mul_monomial,
        add_tsub_cancel_of_le hβα, smul_monomial, smul_monomial]
      congr 1
      simp only [smul_eq_mul, one_mul, mul_one, Nat.cast_mul]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  constructor
  · intro hdiag
    choose t ht using hdiag
    let c : (Fin n →₀ ℕ) → ℂ := fun α ↦
      ∑ β ∈ Finset.Iic α, (-1 : ℂ) ^ (multiDeg α - multiDeg β) * (multiChoose α β : ℂ) * t β
    have hTeq : T = diffOpOfCoeffs (fun α ↦ (c α / (multiFactorial α : ℂ)) • monomial α 1) := by
      refine linearMap_ext_monomial_one fun α ↦ ?_
      rw [ht α, heval_diag, (multiChoose_inversion_symm (fun γ ↦ rfl) α : t α = _)]
    refine ⟨c, hTeq, ?_⟩
    · intro c' hc'
      have hinj : Function.Injective (fun (d : (Fin n →₀ ℕ) → ℂ) ↦
          diffOpOfCoeffs (fun α ↦ (d α / (multiFactorial α : ℂ)) • monomial α (1 : ℂ))) := by
        intro d₁ d₂ h12
        funext α
        have hq := congrFun (congrArg charZeroCanonicalCoeffs h12) α
        rw [charZeroCanonicalCoeffs_diffOpOfCoeffs, charZeroCanonicalCoeffs_diffOpOfCoeffs] at hq
        have hc_α := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff α) hq
        simp only [coeff_smul, coeff_monomial, ↓reduceIte, smul_eq_mul, mul_one] at hc_α
        have hne : (multiFactorial α : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
        exact (div_left_inj₀ hne).mp hc_α
      exact hinj (hc'.symm.trans hTeq)
  · rintro ⟨c, hT, -⟩ α
    exact ⟨∑ β ∈ Finset.Iic α, (multiChoose α β : ℂ) * c β, by rw [hT, heval_diag]⟩

/-- **Ch. 3 Problem (`L1787(b)` failure of naive `iterPDeriv`)**: in prime/positive characteristic
`p > 0`, `iterPDeriv` vanishes for orders divisible by `p`, so `diffOpOfCoeffs` fails to
represent all linear operators (witnessed by `MvPolynomial.hasseDeriv (Finsupp.single 0 p)`). -/
theorem not_exists_diffOpOfCoeffs_of_char_pos {𝕜 : Type*} [Field 𝕜] {p : ℕ} [CharP 𝕜 p]
    (hp : 0 < p) {n : ℕ} [NeZero n] :
    let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    let T : MvPolynomial (Fin n) 𝕜 →ₗ[𝕜] MvPolynomial (Fin n) 𝕜 :=
      MvPolynomial.hasseDeriv (Finsupp.single k0 p)
    ¬ ∃ q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) 𝕜, T = diffOpOfCoeffs q := by
  intro k0 T ⟨q, hq⟩
  let α₀ : Fin n →₀ ℕ := Finsupp.single k0 p
  have hT_one : MvPolynomial.eval (0 : Fin n → 𝕜) (T (monomial α₀ 1)) = 1 := by
    simp [T, α₀, MvPolynomial.hasseDeriv_monomial]
  have hdiff_zero : MvPolynomial.eval (0 : Fin n → 𝕜) (diffOpOfCoeffs q (monomial α₀ 1)) = 0 := by
    rw [diffOpOfCoeffs_monomial_one, map_sum]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [map_mul]
    have hβα : β ≤ α₀ := Finset.mem_Iic.mp hβ
    by_cases heq : β = α₀
    · subst heq
      rw [iterPDeriv_monomial_one_self, MvPolynomial.eval_C]
      have hdvd : p ∣ multiFactorial α₀ := by
        rw [multiFactorial_single]
        exact Nat.dvd_factorial hp le_rfl
      have hzero : (multiFactorial α₀ : 𝕜) = 0 := (CharP.cast_eq_zero_iff 𝕜 p _).mpr hdvd
      simp [hzero]
    · have hne_sub : α₀ - β ≠ 0 := by
        intro hz
        have hle' : α₀ ≤ β := tsub_eq_zero_iff_le.mp hz
        exact heq (le_antisymm hβα hle')
      have hex : ∃ i : Fin n, (α₀ - β) i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne_sub (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := hex
      rw [iterPDeriv_monomial, ite_eq_left hβα, eval_monomial]
      have hprod : ((α₀ - β).prod fun j k ↦ ((0 : Fin n → 𝕜) j) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
      rw [hprod]
      simp
  have hcongr := congrArg (fun L : MvPolynomial (Fin n) 𝕜 →ₗ[𝕜] MvPolynomial (Fin n) 𝕜 ↦
    MvPolynomial.eval (0 : Fin n → 𝕜) (L (monomial α₀ 1))) hq
  rw [hT_one, hdiff_zero] at hcongr
  exact one_ne_zero hcongr

/-- If `p.totalDegree < multiDeg α`, then `MvPolynomial.hasseDeriv α p = 0`. -/
theorem hasseDeriv_eq_zero_of_totalDegree_lt {R : Type*} [CommSemiring R] {n : ℕ}
    {α : Fin n →₀ ℕ} {p : MvPolynomial (Fin n) R} (h : p.totalDegree < multiDeg α) :
    MvPolynomial.hasseDeriv α p = 0 := by
  ext β
  rw [MvPolynomial.hasseDeriv_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hzero : p.coeff (β + α) = 0 := by
    by_contra hne
    have hmem : β + α ∈ p.support := mem_support_iff.mpr hne
    have hle : (β + α).sum (fun _ e ↦ e) ≤ p.totalDegree := by
      rw [totalDegree]
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
    have hdeg : multiDeg α ≤ (β + α).sum (fun _ e ↦ e) := by
      change multiDeg α ≤ multiDeg (β + α)
      rw [multiDeg_add]
      exact Nat.le_add_left _ _
    omega
  rw [hzero, mul_zero]

private lemma sum_hasseOpOfCoeffs_eq_of_le {R : Type*} [CommSemiring R] {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) (p : MvPolynomial (Fin n) R) {d : ℕ}
    (hd : p.totalDegree ≤ d) :
    (∑ α ∈ multiIndexLe n p.totalDegree, q α * MvPolynomial.hasseDeriv α p) =
      ∑ α ∈ multiIndexLe n d, q α * MvPolynomial.hasseDeriv α p := by
  refine Finset.sum_subset (multiIndexLe_mono hd) fun α _ hα ↦ ?_
  rw [mem_multiIndexLe, not_le] at hα
  rw [hasseDeriv_eq_zero_of_totalDegree_lt hα, mul_zero]

/-- Differential-type operator `∑ α, q_α • MvPolynomial.hasseDeriv α` using Hasse derivatives,
well-defined over any commutative ring (in particular every field of finite characteristic). -/
@[nolint defsWithUnderscore]
noncomputable def hasseOpOfCoeffs {R : Type*} [CommSemiring R] {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun p := ∑ α ∈ multiIndexLe n p.totalDegree, q α * MvPolynomial.hasseDeriv α p
  map_add' p₁ p₂ := by
    let d := max p₁.totalDegree p₂.totalDegree
    have h12 : (p₁ + p₂).totalDegree ≤ d := totalDegree_add p₁ p₂
    rw [sum_hasseOpOfCoeffs_eq_of_le q (p₁ + p₂) h12,
      sum_hasseOpOfCoeffs_eq_of_le q p₁ (le_max_left _ _),
      sum_hasseOpOfCoeffs_eq_of_le q p₂ (le_max_right _ _), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_add, mul_add]
  map_smul' r p := by
    rw [sum_hasseOpOfCoeffs_eq_of_le q (r • p) (totalDegree_smul_le r p),
      RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, mul_smul_comm]

theorem hasseOpOfCoeffs_def {R : Type*} [CommSemiring R] {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) (p : MvPolynomial (Fin n) R) :
    hasseOpOfCoeffs q p =
      ∑ α ∈ multiIndexLe n p.totalDegree, q α * MvPolynomial.hasseDeriv α p := by rfl

theorem hasseOpOfCoeffs_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) (p : MvPolynomial (Fin n) R) :
    hasseOpOfCoeffs q p =
      ∑ α ∈ multiIndexLe n p.totalDegree, q α * MvPolynomial.hasseDeriv α p := by rfl

theorem hasseOpOfCoeffs_eq_sum_le {R : Type*} [CommSemiring R] {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) (p : MvPolynomial (Fin n) R) {d : ℕ}
    (hd : p.totalDegree ≤ d) :
    hasseOpOfCoeffs q p = ∑ α ∈ multiIndexLe n d, q α * MvPolynomial.hasseDeriv α p :=
  sum_hasseOpOfCoeffs_eq_of_le q p hd

@[simp, grind =]
theorem hasseOpOfCoeffs_zero {R : Type*} [CommSemiring R] {n : ℕ} :
    hasseOpOfCoeffs (0 : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) = 0 := by
  refine LinearMap.ext fun p ↦ ?_
  simp [hasseOpOfCoeffs_apply]

@[simp, grind =]
theorem hasseOpOfCoeffs_add {R : Type*} [CommSemiring R] {n : ℕ}
    (q₁ q₂ : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) :
    hasseOpOfCoeffs (q₁ + q₂) = hasseOpOfCoeffs q₁ + hasseOpOfCoeffs q₂ := by
  refine LinearMap.ext fun p ↦ ?_
  simp [hasseOpOfCoeffs_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem hasseOpOfCoeffs_smul {R : Type*} [CommSemiring R] {n : ℕ} (r : R)
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) :
    hasseOpOfCoeffs (r • q) = r • hasseOpOfCoeffs q := by
  refine LinearMap.ext fun p ↦ ?_
  simp [hasseOpOfCoeffs_apply, Finset.smul_sum]

theorem hasseDeriv_monomial_one {R : Type*} [CommSemiring R] {n : ℕ} (α β : Fin n →₀ ℕ) :
    MvPolynomial.hasseDeriv α (monomial β (1 : R)) =
      if α ≤ β then monomial (β - α) (multiChoose β α : R) else 0 := by
  rw [MvPolynomial.hasseDeriv_monomial, mul_one, ← multiChoose_eq_finsupp_prod]
  by_cases h : α ≤ β
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, multiChoose_eq_zero_of_not_le h, Nat.cast_zero, monomial_zero]

theorem hasseDeriv_monomial_one_self {R : Type*} [CommSemiring R] {n : ℕ} (α : Fin n →₀ ℕ) :
    MvPolynomial.hasseDeriv α (monomial α (1 : R)) = 1 := by
  rw [hasseDeriv_monomial_one, ite_eq_left le_rfl, tsub_self, multiChoose_self, Nat.cast_one,
    monomial_zero', map_one]

theorem hasseOpOfCoeffs_monomial_one {R : Type*} [CommSemiring R] {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) (β : Fin n →₀ ℕ) :
    hasseOpOfCoeffs q (monomial β (1 : R)) =
      ∑ α ∈ Finset.Iic β, q α * MvPolynomial.hasseDeriv α (monomial β 1) := by
  have hdeg : (monomial β (1 : R)).totalDegree ≤ multiDeg β :=
    totalDegree_monomial_le β 1
  rw [hasseOpOfCoeffs_eq_sum_le q _ hdeg]
  symm
  refine Finset.sum_subset (Iic_subset_multiIndexLe le_rfl) fun α _ hα ↦ ?_
  rw [Finset.mem_Iic] at hα
  rw [hasseDeriv_monomial_one, ite_eq_right hα, mul_zero]

/-- Recursive Hasse canonical coefficients of any `R`-linear operator on `MvPolynomial (Fin n) R`
over an arbitrary commutative ring `R` (without factorial division, hence valid in positive
characteristic). -/
@[nolint defsWithUnderscore]
noncomputable def hasseCanonicalCoeffs {R : Type*} [CommRing R] {n : ℕ}
    (T : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R)
    (α : Fin n →₀ ℕ) : MvPolynomial (Fin n) R :=
  T (monomial α 1) -
    (Finset.Iio α).attach.sum fun β ↦
      hasseCanonicalCoeffs T β.1 * MvPolynomial.hasseDeriv β.1 (monomial α 1)
termination_by multiDeg α
decreasing_by
  exact multiDeg_lt_of_lt (Finset.mem_Iio.mp β.2)

theorem hasseCanonicalCoeffs_eq {R : Type*} [CommRing R] {n : ℕ}
    (T : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R) (α : Fin n →₀ ℕ) :
    hasseCanonicalCoeffs T α =
      T (monomial α 1) -
        ∑ β ∈ Finset.Iio α,
          hasseCanonicalCoeffs T β * MvPolynomial.hasseDeriv β (monomial α 1) := by
  rw [hasseCanonicalCoeffs]
  congr 1
  exact Finset.sum_attach (Finset.Iio α)
    (fun β ↦ hasseCanonicalCoeffs T β * MvPolynomial.hasseDeriv β (monomial α 1))

private lemma hasseOpOfCoeffs_hasseCanonicalCoeffs {R : Type*} [CommRing R] {n : ℕ}
    (T : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R) :
    hasseOpOfCoeffs (hasseCanonicalCoeffs T) = T := by
  refine linearMap_ext_monomial_one fun α ↦ ?_
  rw [hasseOpOfCoeffs_monomial_one]
  have hsplit : Finset.Iic α = insert α (Finset.Iio α) := by
    ext β; simp [le_iff_eq_or_lt]
  rw [hsplit, Finset.sum_insert (by simp), hasseDeriv_monomial_one_self, mul_one,
    hasseCanonicalCoeffs_eq T α, sub_add_cancel]

private lemma hasseCanonicalCoeffs_hasseOpOfCoeffs {R : Type*} [CommRing R] {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) :
    hasseCanonicalCoeffs (hasseOpOfCoeffs q) = q := by
  funext α
  suffices h : ∀ d (β : Fin n →₀ ℕ), multiDeg β ≤ d →
      hasseCanonicalCoeffs (hasseOpOfCoeffs q) β = q β from h (multiDeg α) α le_rfl
  intro d
  induction d with
  | zero =>
    intro β hβ
    have h0 : β = 0 := (multiDeg_eq_zero_iff β).mp (Nat.eq_zero_of_le_zero hβ)
    subst h0
    rw [hasseCanonicalCoeffs_eq, hasseOpOfCoeffs_monomial_one]
    have hIic : Finset.Iic (0 : Fin n →₀ ℕ) = {0} := by ext γ; simp
    have hIio : Finset.Iio (0 : Fin n →₀ ℕ) = ∅ := by ext γ; simp
    rw [hIic, hIio]
    simp
  | succ d ih =>
    intro β hβ
    rw [hasseCanonicalCoeffs_eq, hasseOpOfCoeffs_monomial_one]
    have hsplit : Finset.Iic β = insert β (Finset.Iio β) := by
      ext γ; simp [le_iff_eq_or_lt]
    rw [hsplit, Finset.sum_insert (by simp), hasseDeriv_monomial_one_self, mul_one]
    have hsum :
        (∑ γ ∈ Finset.Iio β,
            hasseCanonicalCoeffs (hasseOpOfCoeffs q) γ *
              MvPolynomial.hasseDeriv γ (monomial β 1)) =
          ∑ γ ∈ Finset.Iio β, q γ * MvPolynomial.hasseDeriv γ (monomial β 1) := by
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hlt : multiDeg γ < multiDeg β := multiDeg_lt_of_lt (Finset.mem_Iio.mp hγ)
      rw [ih γ (by omega)]
    rw [hsum, add_sub_cancel_right]

private lemma sum_Icc_alternating_multiChoose_mul {R : Type*} [CommRing R] {n : ℕ}
    {α γ : Fin n →₀ ℕ} (hγα : γ ≤ α) :
    (∑ β ∈ Finset.Icc γ α,
        (-1 : R) ^ (multiDeg α - multiDeg β) *
          (multiChoose α β : R) * (multiChoose β γ : R)) =
      if γ = α then 1 else 0 := by
  by_cases hga : γ = α
  · subst hga
    simp
  · rw [ite_eq_right hga]
    have hδne : α - γ ≠ 0 := by
      intro h0
      exact hga (le_antisymm hγα (tsub_eq_zero_iff_le.mp h0))
    have hinner :
        (∑ β ∈ Finset.Icc γ α,
            (-1 : R) ^ (multiDeg α - multiDeg β) *
              (multiChoose α β : R) * (multiChoose β γ : R)) =
          (multiChoose α γ : R) *
            ∑ η ∈ Finset.Iic (α - γ),
              (-1 : R) ^ multiDeg η * (multiChoose (α - γ) η : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun β _ ↦ α - β) ?_ ?_ ?_ ?_
      · intro β hβ
        rw [Finset.mem_Iic]
        have hγβ := (Finset.mem_Icc.mp hβ).1
        intro i
        simp only [Finsupp.tsub_apply]
        exact Nat.sub_le_sub_left (hγβ i) (α i)
      · intro β₁ hβ₁ β₂ hβ₂ h
        have h1 : β₁ ≤ α := (Finset.mem_Icc.mp hβ₁).2
        have h2 : β₂ ≤ α := (Finset.mem_Icc.mp hβ₂).2
        ext i
        have hi := DFunLike.congr_fun h i
        simp only [Finsupp.tsub_apply] at hi
        have h1i := h1 i
        have h2i := h2 i
        omega
      · intro η hη
        have hηle : η ≤ α - γ := Finset.mem_Iic.mp hη
        refine ⟨α - η, Finset.mem_Icc.mpr ⟨?_, tsub_le_self⟩, ?_⟩
        · intro i
          have h1 := hηle i
          have h2 := hγα i
          simp only [Finsupp.tsub_apply] at h1 ⊢
          omega
        · ext i
          have h1 := hηle i
          have h2 := hγα i
          simp only [Finsupp.tsub_apply] at h1 ⊢
          omega
      · intro β hβ
        obtain ⟨hγβ, hβα⟩ := Finset.mem_Icc.mp hβ
        have hsub : multiDeg (α - β) = multiDeg α - multiDeg β := multiDeg_sub_of_le hβα
        have hch : multiChoose α β * multiChoose β γ =
            multiChoose α γ * multiChoose (α - γ) (β - γ) := multiChoose_mul_multiChoose hγβ
        have hsym : multiChoose (α - γ) (α - β) = multiChoose (α - γ) (β - γ) := by
          have hβγ : β - γ ≤ α - γ := fun i ↦ by
            simp only [Finsupp.tsub_apply]; exact Nat.sub_le_sub_right (hβα i) (γ i)
          have hsubeq : (α - γ) - (β - γ) = α - β := by
            ext i
            have h1 := hγβ i
            have h2 := hβα i
            simp only [Finsupp.tsub_apply]
            omega
          rw [← hsubeq, multiChoose_sub_self hβγ]
        rw [hsub, hsym, mul_assoc, ← Nat.cast_mul, hch, Nat.cast_mul]
        ring
    rw [hinner, sum_Iic_alternating_multiChoose, ite_eq_right hδne, mul_zero]

private lemma sum_monomial_eq {R : Type*} [CommSemiring R] {n : ℕ} {ι : Type*}
    (δ : Fin n →₀ ℕ) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, monomial δ (f i)) = monomial δ (∑ i ∈ s, f i) := by
  classical
  ext μ
  rw [coeff_sum, coeff_monomial]
  simp only [coeff_monomial]
  by_cases h : μ = δ <;> simp [h]

/-- Explicit closed-form inversion formula for `hasseCanonicalCoeffs T α` valid over every
commutative ring (in particular every field of finite characteristic). -/
theorem hasseCanonicalCoeffs_explicit {R : Type*} [CommRing R] {n : ℕ}
    (T : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R) (α : Fin n →₀ ℕ) :
    hasseCanonicalCoeffs T α =
      ∑ β ∈ Finset.Iic α,
        ((-1 : R) ^ (multiDeg α - multiDeg β) • monomial (α - β) (multiChoose α β : R)) *
          T (monomial β 1) := by
  symm
  have hT : ∀ β : Fin n →₀ ℕ,
      T (monomial β 1) =
        ∑ γ ∈ Finset.Iic β,
          hasseCanonicalCoeffs T γ * MvPolynomial.hasseDeriv γ (monomial β 1) := fun β ↦ by
    conv_lhs => rw [← hasseOpOfCoeffs_hasseCanonicalCoeffs T]
    exact hasseOpOfCoeffs_monomial_one (hasseCanonicalCoeffs T) β
  simp_rw [hT, Finset.mul_sum]
  calc
    (∑ β ∈ Finset.Iic α, ∑ γ ∈ Finset.Iic β,
        ((-1 : R) ^ (multiDeg α - multiDeg β) • monomial (α - β) (multiChoose α β : R)) *
          (hasseCanonicalCoeffs T γ * MvPolynomial.hasseDeriv γ (monomial β 1)))
      = ∑ β ∈ Finset.Iic α, ∑ γ ∈ Finset.Iic α,
          if γ ≤ β then
            ((-1 : R) ^ (multiDeg α - multiDeg β) • monomial (α - β) (multiChoose α β : R)) *
              (hasseCanonicalCoeffs T γ * MvPolynomial.hasseDeriv γ (monomial β 1))
          else 0 := by
            refine Finset.sum_congr rfl fun β hβ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext γ
            simp only [Finset.mem_Iic, Finset.mem_filter]
            exact ⟨fun h ↦ ⟨h.trans (Finset.mem_Iic.mp hβ), h⟩, fun h ↦ h.2⟩
    _ = ∑ γ ∈ Finset.Iic α, ∑ β ∈ Finset.Iic α,
          if γ ≤ β then
            ((-1 : R) ^ (multiDeg α - multiDeg β) • monomial (α - β) (multiChoose α β : R)) *
              (hasseCanonicalCoeffs T γ * MvPolynomial.hasseDeriv γ (monomial β 1))
          else 0 := Finset.sum_comm
    _ = ∑ γ ∈ Finset.Iic α, hasseCanonicalCoeffs T γ *
          monomial (α - γ) (∑ β ∈ Finset.Icc γ α,
            (-1 : R) ^ (multiDeg α - multiDeg β) *
              (multiChoose α β : R) * (multiChoose β γ : R)) := by
          refine Finset.sum_congr rfl fun γ hγ ↦ ?_
          have hγα : γ ≤ α := Finset.mem_Iic.mp hγ
          rw [← Finset.sum_filter]
          have hset : (Finset.Iic α).filter (fun β ↦ γ ≤ β) = Finset.Icc γ α := by
            ext β; simp [Finset.mem_Icc, Finset.mem_Iic, and_comm]
          rw [hset, ← sum_monomial_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β hβ ↦ ?_
          obtain ⟨hγβ, hβα⟩ := Finset.mem_Icc.mp hβ
          have hadd_idx : (α - β) + (β - γ) = α - γ := by
            ext i
            have h1 := hγβ i
            have h2 := hβα i
            simp only [Finsupp.add_apply, Finsupp.tsub_apply]
            omega
          rw [hasseDeriv_monomial_one, ite_eq_left hγβ, smul_mul_assoc, mul_left_comm,
            ← mul_smul_comm, monomial_mul_monomial, hadd_idx, smul_monomial, smul_eq_mul, mul_assoc]
    _ = hasseCanonicalCoeffs T α := by
          rw [Finset.sum_eq_single α]
          · have hsum1 := sum_Icc_alternating_multiChoose_mul (R := R) (α := α) (γ := α) le_rfl
            rw [ite_eq_left rfl] at hsum1
            rw [hsum1, tsub_self, monomial_zero', map_one, mul_one]
          · intro γ hγ hγα
            have hsum0 :=
              sum_Icc_alternating_multiChoose_mul (R := R) (Finset.mem_Iic.mp hγ)
            rw [ite_eq_right hγα] at hsum0
            rw [hsum0, monomial_zero, mul_zero]
          · intro hα
            exact absurd (Finset.mem_Iic.mpr le_rfl) hα

/-- **Ch. 3 Problem (`L1787(b)`, general case)**: over any commutative ring `R` (in particular
any field of positive characteristic), every linear operator `T` on `R[x_1,...,x_n]` admits a
unique Hasse differential representation `T = ∑_α q_α · hasseDeriv α`. -/
theorem existsUnique_hasseOpOfCoeffs {R : Type*} [CommRing R] {n : ℕ}
    (T : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R) :
    ∃! q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R, T = hasseOpOfCoeffs q := by
  refine ⟨hasseCanonicalCoeffs T, (hasseOpOfCoeffs_hasseCanonicalCoeffs T).symm, ?_⟩
  intro q hq
  rw [hq, hasseCanonicalCoeffs_hasseOpOfCoeffs]

/-- **Ch. 3 Problem (`L1787(b)`, diagonal case)**: over any commutative ring `R` (in particular
any field of positive characteristic), `T` is diagonal if and only if `T` has a unique Hasse
representation `T = ∑_α c_α x^α hasseDeriv α`, with the exact same binomial/Möbius relations
between `t_α` and `c_α` without factorial division. -/
theorem hasse_isDiagonalOp_iff_existsUnique_hasseOp {R : Type*} [CommRing R] {n : ℕ}
    (T : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R) :
    (∀ α, ∃ tα : R, T (monomial α 1) = tα • monomial α 1) ↔
      ∃! c : (Fin n →₀ ℕ) → R, T = hasseOpOfCoeffs (fun α ↦ monomial α (c α)) := by
  have heval_diag : ∀ (c : (Fin n →₀ ℕ) → R) (α : Fin n →₀ ℕ),
      hasseOpOfCoeffs (fun β ↦ monomial β (c β)) (monomial α 1) =
        (∑ β ∈ Finset.Iic α, (multiChoose α β : R) * c β) • monomial α (1 : R) := by
    intro c α
    rw [hasseOpOfCoeffs_monomial_one, Finset.sum_smul]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβα : β ≤ α := Finset.mem_Iic.mp hβ
    rw [hasseDeriv_monomial_one, ite_eq_left hβα, monomial_mul_monomial, add_tsub_cancel_of_le hβα,
      smul_monomial, smul_eq_mul, mul_one, mul_comm]
  constructor
  · intro hdiag
    choose t ht using hdiag
    let c : (Fin n →₀ ℕ) → R := fun α ↦
      ∑ β ∈ Finset.Iic α, (-1 : R) ^ (multiDeg α - multiDeg β) * (multiChoose α β : R) * t β
    have hTeq : T = hasseOpOfCoeffs (fun α ↦ monomial α (c α)) := by
      refine linearMap_ext_monomial_one fun α ↦ ?_
      rw [ht α, heval_diag, (multiChoose_inversion_symm (fun _ ↦ rfl) α : t α = _)]
    refine ⟨c, hTeq, ?_⟩
    · intro c' hc'
      have hcan := congrArg hasseCanonicalCoeffs (hc'.symm.trans hTeq)
      rw [hasseCanonicalCoeffs_hasseOpOfCoeffs, hasseCanonicalCoeffs_hasseOpOfCoeffs] at hcan
      funext α
      have hα := congrArg (fun p : MvPolynomial (Fin n) R ↦ p.coeff α) (congrFun hcan α)
      simpa only [coeff_monomial, ↓reduceIte] using hα
  · rintro ⟨c, hT, -⟩ α
    exact ⟨∑ β ∈ Finset.Iic α, (multiChoose α β : R) * c β, by rw [hT, heval_diag]⟩

end Chapter3Exercises

/-! ### 2. Chapter 4 Exercises (`L2124–2182`) -/

section Chapter4Exercises

/-! #### 2.1 LF-Topology, Product Topology, and Fréchet/LF Realizability of `End(ℂ[x])`
(`L2124–2137`) -/

/-- **Ch. 4 Problem (`L2124–2137`, negative LF observation)**: for `n ≥ 1`, `polyLFTopology n ℂ`
is not first-countable (hence not metrizable / not Fréchet). -/
theorem not_firstCountableTopology_polyLF (n : ℕ) [NeZero n] :
    ¬ @FirstCountableTopology (MvPolynomial (Fin n) ℂ) (polyLFTopology n ℂ) := by
  intro hfc
  let _ : TopologicalSpace (MvPolynomial (Fin n) ℂ) := polyLFTopology n ℂ
  have _ : ContinuousSMul ℂ (MvPolynomial (Fin n) ℂ) :=
    IsStrictLFSpace.continuousSMul (𝕜 := ℂ) (E := MvPolynomial (Fin n) ℂ)
      (hLF := isStrictLFSpace_polyLF n ℂ)
  obtain ⟨U, hU⟩ := (𝓝 (0 : MvPolynomial (Fin n) ℂ)).exists_antitone_basis
  let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hex : ∀ m : ℕ, ∃ c : ℂ, c ≠ 0 ∧
      c • monomial (Finsupp.single k0 (m + 1)) (1 : ℂ) ∈ U m := by
    intro m
    have htend_c : Tendsto (fun j : ℕ ↦ ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat).congr fun j ↦ by simp
    have htend_smul : Tendsto
        (fun j : ℕ ↦
          ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) • monomial (Finsupp.single k0 (m + 1)) (1 : ℂ))
        atTop (𝓝 (0 : MvPolynomial (Fin n) ℂ)) := by
      simpa using htend_c.smul_const (monomial (Finsupp.single k0 (m + 1)) (1 : ℂ))
    obtain ⟨j, hj⟩ := ((htend_smul.eventually (hU.mem m)).and
      (Eventually.of_forall fun j : ℕ ↦ by
        exact (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)))).exists
    refine ⟨((1 / ((j : ℝ) + 1) : ℝ) : ℂ), ?_, hj.1⟩
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hj.2)
  choose c hc_ne hc_mem using hex
  let p : ℕ → MvPolynomial (Fin n) ℂ := fun m ↦
    c m • monomial (Finsupp.single k0 (m + 1)) (1 : ℂ)
  have hp_tend : Tendsto p atTop (𝓝 (0 : MvPolynomial (Fin n) ℂ)) :=
    hU.toHasBasis.tendsto_right_iff.mpr fun m _ ↦
      eventually_atTop.mpr ⟨m, fun k hk ↦ hU.antitone hk (hc_mem k)⟩
  obtain ⟨⟨D, hD⟩, -⟩ := tendsto_polyLF_iff_bddTotalDegree_and_coeff.mp hp_tend
  have hdeg : (p D).totalDegree = D + 1 := by
    change (c D • monomial (Finsupp.single k0 (D + 1)) (1 : ℂ)).totalDegree = D + 1
    rw [smul_monomial, smul_eq_mul, mul_one, totalDegree_monomial _ (hc_ne D)]
    exact multiDeg_single k0 (D + 1)
  have hle := hD D
  omega

/-- **Ch. 4 Problem (`L2124–2137`, negative product observation)**: for `n ≥ 1`, the canonical
coefficient space `(Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ` with factorwise `polyLFTopology` is
also not first-countable. -/
theorem not_firstCountableTopology_canonicalCoeffProductLF (n : ℕ) [NeZero n] :
    ¬ @FirstCountableTopology ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ)
      (@Pi.topologicalSpace _ _ fun _ ↦ polyLFTopology n ℂ) := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) ℂ) := polyLFTopology n ℂ
  intro hfc
  have _ : FirstCountableTopology ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ) := hfc
  let f : MvPolynomial (Fin n) ℂ → ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ) :=
    fun p α ↦ if α = 0 then p else 0
  have hf_cont : Continuous f := continuous_pi fun α ↦ by
    by_cases h : α = 0
    · rw [show (fun p : MvPolynomial (Fin n) ℂ ↦ f p α) = id from funext fun p ↦ by simp [f, h]]
      exact continuous_id
    · simpa [f, h] using continuous_const
  have hf_left : Function.LeftInverse (fun g : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ ↦ g 0) f :=
    fun p ↦ by simp [f]
  have hf_emb : Topology.IsEmbedding f := hf_left.isEmbedding (continuous_apply 0) hf_cont
  exact not_firstCountableTopology_polyLF n hf_emb.firstCountableTopology

private lemma isFrechetSpace_of_linearEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (u : UniformSpace F) (hF : @IsFrechetSpace 𝕜 F _ _ _ u) (e : E ≃ₗ[𝕜] F) :
    @IsFrechetSpace 𝕜 E _ _ _ (u.comap e) := by
  let _ : UniformSpace F := u
  have _ : PolynormableSpace 𝕜 F := hF.polynormableSpace
  have _ : IsUniformAddGroup F := hF.isUniformAddGroup
  have _ : FirstCountableTopology F := hF.firstCountableTopology
  have _ : T2Space F := hF.t2Space
  let _ : UniformSpace E := u.comap e
  have he_unif : IsUniformEmbedding e := ⟨⟨rfl⟩, e.injective⟩
  have he_equiv : E ≃ᵤ F :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := uniformContinuous_comap
      uniformContinuous_invFun := uniformContinuous_comap' (f := e) (g := e.symm) (by
        rw [show (e : E → F) ∘ e.symm = id from funext e.apply_symm_apply]
        exact uniformContinuous_id) }
  exact ⟨PolynormableSpace.induced e.toLinearMap, IsUniformAddGroup.comap e.toAddMonoidHom,
    he_unif.isEmbedding.firstCountableTopology, he_unif.isEmbedding.t2Space,
    (UniformEquiv.completeSpace_iff he_equiv).mpr hF.completeSpace⟩

/-- Every Fréchet space over `𝕜` (`RCLike 𝕜`) is also a strict LF-space via the constant
defining sequence `step m := ⊤`. -/
theorem isStrictLFSpace_of_isFrechetSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (u : UniformSpace E) (hF : @IsFrechetSpace 𝕜 E _ _ _ u) :
    @IsStrictLFSpace 𝕜 E _ _ _ _ _ u.toTopologicalSpace := by
  let _ : UniformSpace E := u
  let step : ℕ → Submodule 𝕜 E := fun _ ↦ ⊤
  let uSub : ∀ m, UniformSpace (step m) := fun _ ↦ u.comap Subtype.val
  have hSub_eq : ∀ m, uSub m = u.comap (Submodule.topEquiv (R := 𝕜) (M := E)) := fun _ ↦ rfl
  have hfrechet : ∀ m, @IsFrechetSpace 𝕜 (step m) _ _ _ (uSub m) := fun m ↦ by
    rw [hSub_eq m]
    exact isFrechetSpace_of_linearEquiv u hF (Submodule.topEquiv (R := 𝕜) (M := E))
  have ht_eq : u.toTopologicalSpace =
      @TauCeti.finalLocallyConvexTopology ℕ (fun m ↦ step m) E _ _
        (fun m ↦ (uSub m).toTopologicalSpace) _ _
        (fun m ↦ (step m).subtype.restrictScalars ℝ) := by
    let t₁ : TopologicalSpace E := u.toTopologicalSpace
    let t₂ : TopologicalSpace E :=
      @TauCeti.finalLocallyConvexTopology ℕ (fun m ↦ step m) E _ _
        (fun m ↦ (uSub m).toTopologicalSpace) _ _
        (fun m ↦ (step m).subtype.restrictScalars ℝ)
    have hAdd₁ : @IsTopologicalAddGroup E t₁ _ :=
      @PolynormableSpace.isTopologicalAddGroup 𝕜 E _ _ _ t₁ hF.polynormableSpace
    have hSmulK₁ : @ContinuousSMul 𝕜 E _ _ t₁ :=
      @PolynormableSpace.continuousSMul 𝕜 E _ _ _ t₁ hF.polynormableSpace
    have hSmulR₁ : @ContinuousSMul ℝ E _ _ t₁ := by
      let _ : TopologicalSpace E := t₁
      exact IsScalarTower.continuousSMul 𝕜
    have hLC₁ : @LocallyConvexSpace ℝ E _ _ _ _ t₁ := hF.locallyConvexSpace
    have h12 : t₁ ≤ t₂ := (@continuous_id_iff_le E t₁ t₂).mp <| by
      have hf0 : @Continuous (step 0) E (uSub 0).toTopologicalSpace t₂
          ((step 0).subtype.restrictScalars ℝ) :=
        @TauCeti.FinalLocallyConvexTopology.continuous ℕ (fun m ↦ step m) E _ _
          (fun m ↦ (uSub m).toTopologicalSpace) _ _
          (fun m ↦ (step m).subtype.restrictScalars ℝ) 0
      have hinv : @Continuous E (step 0) t₁ (uSub 0).toTopologicalSpace
          (fun x ↦ ⟨x, Submodule.mem_top⟩) :=
        (@continuous_induced_rng (step 0) E E Subtype.val
          (fun x ↦ ⟨x, Submodule.mem_top⟩) t₁ t₁).mpr (@continuous_id E t₁)
      exact @Continuous.comp E (step 0) E t₁ (uSub 0).toTopologicalSpace t₂
        (fun x ↦ ⟨x, Submodule.mem_top⟩) ((step 0).subtype.restrictScalars ℝ) hf0 hinv
    have h21 : t₂ ≤ t₁ := (@continuous_id_iff_le E t₂ t₁).mp <| by
      have hiff := @TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp ℕ
        (fun m ↦ step m) E _ _ (fun m ↦ (uSub m).toTopologicalSpace) _ _
        (fun m ↦ (step m).subtype.restrictScalars ℝ) E _ _ t₁ hAdd₁ hSmulR₁ hLC₁ ℝ _ _ _ _ _ _
        (LinearMap.id : E →ₗ[ℝ] E)
      exact hiff.mpr fun m ↦
        @continuous_induced_dom (step m) E Subtype.val t₁
    exact le_antisymm h12 h21
  exact ⟨⟨step, uSub, (isStrictLFDefiningSequence_def 𝕜 (tE := u.toTopologicalSpace) step uSub).mpr
    ⟨fun _ _ h ↦ h, fun x ↦ ⟨0, Submodule.mem_top⟩, hfrechet,
      fun _ h ↦ ⟨⟨induced_compose.symm⟩, Submodule.inclusion_injective h⟩, ht_eq⟩⟩⟩

private lemma rank_nat_seq_eq_continuum :
    Module.rank ℂ (ℕ → ℂ) = Cardinal.continuum := by
  have hcard : Cardinal.mk (ℕ → ℂ) = Cardinal.continuum := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_complex, Cardinal.mk_nat,
      ← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  have hle : Module.rank ℂ (ℕ → ℂ) ≤ Cardinal.continuum := by
    let b := Module.Basis.ofVectorSpace ℂ (ℕ → ℂ)
    rw [← b.mk_eq_rank'', ← hcard]
    exact Cardinal.mk_set_le _
  have hge : Cardinal.continuum ≤ Module.rank ℂ (ℕ → ℂ) := by
    let v : ℝ → (ℕ → ℂ) := fun r k ↦ (r : ℂ) ^ k
    have hli : LinearIndependent ℂ v := by
      rw [linearIndependent_iff']
      intro s c hc r hr
      let P : Polynomial ℂ := ∏ y ∈ s.erase r, (Polynomial.X - Polynomial.C (y : ℂ))
      have hpair : ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * (∑ y ∈ s, c y * v y k) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hck := congrFun hc k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck
        rw [hck, mul_zero]
      have hswap : (∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * (∑ y ∈ s, c y * v y k)) =
          ∑ y ∈ s, c y * P.eval (y : ℂ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hmul : (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (c y * v y k)) =
            c y * ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (y : ℂ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [v]
            ring
        rw [hmul, Polynomial.eval_eq_sum_range]
      rw [hswap] at hpair
      have heval_zero : ∀ y ∈ s, y ≠ r → P.eval (y : ℂ) = 0 := fun y hy hyr ↦ by
        simp only [P, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hyr, hy⟩) (by simp)
      rw [Finset.sum_eq_single r (fun y hy hyr ↦ by rw [heval_zero y hy hyr, mul_zero])
        (fun hnr ↦ absurd hr hnr)] at hpair
      have hne : P.eval (r : ℂ) ≠ 0 := by
        simp only [P, Polynomial.eval_prod]
        rw [Finset.prod_ne_zero_iff]
        intro y hy
        have hyr : y ≠ r := (Finset.mem_erase.mp hy).1
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr (Complex.ofReal_injective.ne hyr.symm)
      exact (mul_eq_zero.mp hpair).resolve_right hne
    rw [← Cardinal.mk_real]
    exact hli.cardinal_le_rank
  exact le_antisymm hle hge

/-- **Ch. 4 Problem (`L2124–2137`)**: for every `n : ℕ`, there exists a locally convex topology
(induced by a uniform structure) on `End_ℂ(ℂ[x_1,...,x_n])` making it BOTH a Fréchet space and
a strict LF-space (via Hamel isomorphism with `ℂ` for `n = 0` and with `ℕ → ℂ` for `n ≥ 1`). -/
theorem exists_isFrechetSpace_and_isStrictLFSpace_polyEnd (n : ℕ) :
    ∃ u : UniformSpace (MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ),
      @IsFrechetSpace ℂ _ _ _ _ u ∧ @IsStrictLFSpace ℂ _ _ _ _ _ _ u.toTopologicalSpace := by
  by_cases hn : n = 0
  · subst hn
    let e : (MvPolynomial (Fin 0) ℂ →ₗ[ℂ] MvPolynomial (Fin 0) ℂ) ≃ₗ[ℂ] ℂ :=
      { toFun := fun T ↦ (T 1).coeff 0
        invFun := fun c ↦ c • LinearMap.id
        map_add' := fun T₁ T₂ ↦ by simp
        map_smul' := fun r T ↦ by simp
        left_inv := fun T ↦ linearMap_ext_monomial_one fun α ↦ by
          have hα : α = 0 := Subsingleton.elim α 0
          subst hα
          ext β
          have hβ : β = 0 := Subsingleton.elim β 0
          subst hβ
          simp [monomial_zero']
        right_inv := fun c ↦ by simp [smul_eq_C_mul] }
    let u := (inferInstance : UniformSpace ℂ).comap e
    have hF : @IsFrechetSpace ℂ _ _ _ _ u :=
      isFrechetSpace_of_linearEquiv inferInstance IsFrechetSpace.of_normed e
    exact ⟨u, hF, isStrictLFSpace_of_isFrechetSpace u hF⟩
  · have : NeZero n := ⟨hn⟩
    have hrank_seq : Module.rank ℂ ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ) =
        Cardinal.continuum := by
      have hcard_poly : Cardinal.mk (MvPolynomial (Fin n) ℂ) ≤ Cardinal.continuum := by
        have hinj : Injective (fun p : MvPolynomial (Fin n) ℂ ↦ (p.coeff : (Fin n →₀ ℕ) → ℂ)) :=
          fun _ _ h ↦ MvPolynomial.ext _ _ (congrFun h)
        calc Cardinal.mk (MvPolynomial (Fin n) ℂ)
            ≤ Cardinal.mk ((Fin n →₀ ℕ) → ℂ) := Cardinal.mk_le_of_injective hinj
          _ = Cardinal.continuum ^ Cardinal.mk (Fin n →₀ ℕ) := by
              rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_complex]
          _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
              Cardinal.power_le_power_left Cardinal.continuum_pos.ne' Cardinal.mk_le_aleph0
          _ = Cardinal.continuum := by
              rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
      have hcard_prod :
          Cardinal.mk ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ) ≤ Cardinal.continuum := by
        calc Cardinal.mk ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ)
            = Cardinal.mk (MvPolynomial (Fin n) ℂ) ^ Cardinal.mk (Fin n →₀ ℕ) := by
                rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
          _ ≤ Cardinal.continuum ^ Cardinal.mk (Fin n →₀ ℕ) :=
              Cardinal.power_le_power_right hcard_poly
          _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
              Cardinal.power_le_power_left Cardinal.continuum_pos.ne' Cardinal.mk_le_aleph0
          _ = Cardinal.continuum := by
              rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
      have hle : Module.rank ℂ ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ) ≤ Cardinal.continuum := by
        let b := Module.Basis.ofVectorSpace ℂ ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ)
        rw [← b.mk_eq_rank'']
        exact (Cardinal.mk_set_le _).trans hcard_prod
      obtain ⟨eqv⟩ := nonempty_equiv_nat_multiIndex n
      let j : (ℕ → ℂ) →ₗ[ℂ] ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ) :=
        { toFun := fun s α ↦ C (s (eqv α))
          map_add' := fun _ _ ↦ funext fun _ ↦ map_add C _ _
          map_smul' := fun r s ↦ funext fun α ↦ by simp [smul_eq_C_mul] }
      have hj_inj : Injective j := fun s₁ s₂ h ↦ funext fun k ↦ by
        have hk := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff 0)
          (congrFun h (eqv.symm k))
        simpa [j] using hk
      have hge : Cardinal.continuum ≤ Module.rank ℂ ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ) :=
        rank_nat_seq_eq_continuum ▸ j.rank_le_of_injective hj_inj
      exact le_antisymm hle hge
    have hrank_end :
        Module.rank ℂ (MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ) =
          Module.rank ℂ (ℕ → ℂ) := by
      rw [(complexCanonicalReprEquiv n).rank_eq, hrank_seq, rank_nat_seq_eq_continuum]
    let e : (MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ) ≃ₗ[ℂ] (ℕ → ℂ) :=
      LinearEquiv.ofRankEq _ _ hrank_end
    let u := (inferInstance : UniformSpace (ℕ → ℂ)).comap e
    have hF : @IsFrechetSpace ℂ _ _ _ _ u :=
      isFrechetSpace_of_linearEquiv inferInstance
        (IsFrechetSpace.pi (𝕜 := ℂ) (E := fun _ : ℕ ↦ ℂ)
          (hE := fun _ ↦ IsFrechetSpace.of_normed)) e
    exact ⟨u, hF, isStrictLFSpace_of_isFrechetSpace u hF⟩

/-! #### 2.2 Continuous Sequence Endomorphisms, Matrix Rows/Columns, and Continuity Obstructions
(`L2140–2162`) -/

/-- Standard basis vector `δ_α : (Fin n →₀ ℕ) → ℂ` taking value `1` at `α` and `0` elsewhere. -/
@[nolint defsWithUnderscore]
def deltaSeq {n : ℕ} (α : Fin n →₀ ℕ) : (Fin n →₀ ℕ) → ℂ :=
  fun β ↦ if β = α then 1 else 0

@[simp, grind =]
theorem deltaSeq_apply {n : ℕ} (α β : Fin n →₀ ℕ) :
    deltaSeq α β = if β = α then 1 else 0 := by rfl

@[simp, grind =]
theorem polyRieszFunctional_deltaSeq {n : ℕ} (α : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) ℂ) :
    polyRieszFunctional ℂ (deltaSeq α) p = p.coeff α := by
  rw [polyRieszFunctional_def]
  by_cases hα : α ∈ p.support
  · rw [Finset.sum_eq_single α (fun β _ hne ↦ by simp [deltaSeq_apply, hne])
      (fun hnot ↦ absurd hα hnot)]
    simp [deltaSeq_apply]
  · rw [Finset.sum_eq_zero fun β hβ ↦ by
      have hne : β ≠ α := fun heq ↦ hα (heq ▸ hβ)
      simp [deltaSeq_apply, hne]]
    exact (MvPolynomial.notMem_support_iff.mp hα).symm

private lemma continuous_seqEnd_degree_bound {n : ℕ}
    (S : ((Fin n →₀ ℕ) → ℂ) →L[ℂ] ((Fin n →₀ ℕ) → ℂ)) (α : Fin n →₀ ℕ) :
    ∃ D : ℕ, ∀ s : (Fin n →₀ ℕ) → ℂ, (∀ β ∈ multiIndexLe n D, s β = 0) → S s α = 0 := by
  let l : ((Fin n →₀ ℕ) → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n →₀ ℕ ↦ ℂ) α).comp S
  let q : Seminorm ℂ ((Fin n →₀ ℕ) → ℂ) := (normSeminorm ℂ ℂ).comp l.toLinearMap
  have hq : Continuous q := continuous_norm.comp l.continuous
  obtain ⟨F, C, -, hbound⟩ := Seminorm.bound_of_continuous (withSeminorms_seqSeminorm n ℂ) q hq
  let D : ℕ := F.sup id
  refine ⟨D, fun s hs ↦ ?_⟩
  have hseq0 : seqSeminorm n ℂ D s = 0 := by
    refine le_antisymm (seqSeminorm_le_iff.mpr ⟨le_rfl, fun β hβ ↦ ?_⟩) (apply_nonneg _ _)
    have hmem : β ∈ multiIndexLe n D := by
      rw [mem_multiIndexLe, multiDeg_def]
      exact hβ
    rw [hs β hmem, norm_zero]
  have hsup0 : (F.sup (seqSeminorm n ℂ)) s ≤ seqSeminorm n ℂ D s :=
    Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun d hd ↦
      seqSeminorm_mono (Finset.le_sup (f := id) hd) s
  have hle : ‖S s α‖ ≤ (C : ℝ) * seqSeminorm n ℂ D s := by
    have hq_le := hbound s
    change ‖S s α‖ ≤ (C : ℝ) * (F.sup (seqSeminorm n ℂ)) s at hq_le
    exact hq_le.trans (mul_le_mul_of_nonneg_left hsup0 C.coe_nonneg)
  rw [hseq0, mul_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- **Ch. 4 Problem (`L2140–2150(a)`)**: for every continuous linear endomorphism
`S : ℂ^{ℕ₀^n} →L[ℂ] ℂ^{ℕ₀^n}` and every `α`, there is a unique polynomial `p_α ∈ ℂ[x₁,...,xₙ]`
representing coordinate `α` via `(S s) α = polyRieszFunctional ℂ s p_α`. -/
theorem continuous_seqEnd_repr {n : ℕ}
    (S : ((Fin n →₀ ℕ) → ℂ) →L[ℂ] ((Fin n →₀ ℕ) → ℂ)) (α : Fin n →₀ ℕ) :
    ∃! p : MvPolynomial (Fin n) ℂ,
      ∀ s : (Fin n →₀ ℕ) → ℂ, S s α = polyRieszFunctional ℂ s p := by
  obtain ⟨D, hD⟩ := continuous_seqEnd_degree_bound S α
  let p : MvPolynomial (Fin n) ℂ :=
    ∑ β ∈ multiIndexLe n D, monomial β (S (deltaSeq β) α)
  refine ⟨p, fun s ↦ ?_, fun p' hp' ↦ ?_⟩
  · let s_head : (Fin n →₀ ℕ) → ℂ := ∑ β ∈ multiIndexLe n D, s β • deltaSeq β
    let s_tail : (Fin n →₀ ℕ) → ℂ := s - s_head
    have htail_zero : ∀ β ∈ multiIndexLe n D, s_tail β = 0 := fun β hβ ↦ by
      simp only [s_tail, s_head, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        deltaSeq_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hβ, ↓reduceIte, sub_self]
    have hS_tail : S s_tail α = 0 := hD s_tail htail_zero
    have hs_eq : s = s_head + s_tail := (add_sub_cancel s_head s).symm
    have hS_eq : S s α = S s_head α := by
      conv_lhs => rw [hs_eq]
      rw [map_add, Pi.add_apply, hS_tail, add_zero]
    rw [hS_eq]
    dsimp only [s_head, p]
    rw [map_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, polyRieszFunctional_monomial, mul_comm]
  · ext β
    rw [← polyRieszFunctional_deltaSeq β p', ← hp' (deltaSeq β)]
    have h_orig : S (deltaSeq β) α = polyRieszFunctional ℂ (deltaSeq β) p := by
      let s_head : (Fin n →₀ ℕ) → ℂ := ∑ γ ∈ multiIndexLe n D, deltaSeq β γ • deltaSeq γ
      let s_tail : (Fin n →₀ ℕ) → ℂ := deltaSeq β - s_head
      have htail_zero : ∀ γ ∈ multiIndexLe n D, s_tail γ = 0 := fun γ hγ ↦ by
        simp only [s_tail, s_head, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          deltaSeq_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hγ, ↓reduceIte, sub_self]
      have hS_tail : S s_tail α = 0 := hD s_tail htail_zero
      have hs_eq : deltaSeq β = s_head + s_tail := (add_sub_cancel s_head (deltaSeq β)).symm
      have hS_eq : S (deltaSeq β) α = S s_head α := by
        conv_lhs => rw [hs_eq]
        rw [map_add, Pi.add_apply, hS_tail, add_zero]
      rw [hS_eq]
      dsimp only [s_head, p]
      rw [map_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, polyRieszFunctional_monomial, mul_comm]
    rw [h_orig, polyRieszFunctional_deltaSeq]

/-- **Ch. 4 Problem (`L2152–2156(b)`)**: with respect to `{δ_β}`, every row `α` of the matrix
`β ↦ S (deltaSeq β) α` of a continuous linear endomorphism `S` has finitely many nonzero entries,
and `S s α = ∑' β, ...` reduces to a finite sum over that row support. -/
theorem continuous_seqEnd_matrix_finite_rows {n : ℕ}
    (S : ((Fin n →₀ ℕ) → ℂ) →L[ℂ] ((Fin n →₀ ℕ) → ℂ)) (α : Fin n →₀ ℕ) :
    Set.Finite {β : Fin n →₀ ℕ | S (deltaSeq β) α ≠ 0} ∧
      ∀ s : (Fin n →₀ ℕ) → ℂ,
        S s α = ∑ β ∈ (Classical.choose (continuous_seqEnd_repr S α)).support,
          S (deltaSeq β) α * s β := by
  obtain ⟨D, hD⟩ := continuous_seqEnd_degree_bound S α
  refine ⟨(multiIndexLe n D).finite_toSet.subset fun β hβ ↦ ?_, fun s ↦ ?_⟩
  · by_contra hnot
    apply hβ
    refine hD (deltaSeq β) fun γ hγ ↦ ?_
    have hne : γ ≠ β := fun h ↦ hnot (h ▸ hγ)
    simp [deltaSeq_apply, hne]
  · have hspec := (Classical.choose_spec (continuous_seqEnd_repr S α)).1
    have hcoeff : ∀ β, S (deltaSeq β) α =
        (Classical.choose (continuous_seqEnd_repr S α)).coeff β := fun β ↦ by
      rw [hspec (deltaSeq β), polyRieszFunctional_deltaSeq]
    rw [hspec s, polyRieszFunctional_def]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hcoeff β]

/-- The rank-one continuous operator `s ↦ (fun _ ↦ s 0)` on `ℂ^{ℕ₀^n}` whose `0`-th matrix column
is identically `1`. -/
@[nolint defsWithUnderscore]
def rankOneConstSeqOp (n : ℕ) :
    ((Fin n →₀ ℕ) → ℂ) →L[ℂ] ((Fin n →₀ ℕ) → ℂ) where
  toFun s _ := s 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun _ ↦ continuous_apply 0

/-- **Ch. 4 Problem (`L2158(c)`)**: a column of the representing matrix `S (deltaSeq 0) α` can
have infinitely many (indeed all `ℕ₀^n`) nonzero entries when `n ≥ 1`. -/
theorem rankOneConstSeqOp_infinite_column (n : ℕ) [NeZero n] :
    (∀ α : Fin n →₀ ℕ, rankOneConstSeqOp n (deltaSeq 0) α = 1) ∧
      Set.Infinite {α : Fin n →₀ ℕ | rankOneConstSeqOp n (deltaSeq 0) α ≠ 0} := by
  have hall : ∀ α : Fin n →₀ ℕ, rankOneConstSeqOp n (deltaSeq 0) α = 1 := fun α ↦ by
    simp [rankOneConstSeqOp]
  refine ⟨hall, ?_⟩
  have huniv : {α : Fin n →₀ ℕ | rankOneConstSeqOp n (deltaSeq 0) α ≠ 0} = Set.univ := by
    ext α
    simp [hall α]
  rw [huniv]
  refine Set.infinite_univ_iff.mpr ?_
  let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  exact Infinite.of_injective (fun m : ℕ ↦ Finsupp.single k0 m) fun a b h ↦ by
    simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f k0) h

/-- **Continuity Necessity Counterexample (for `L2140(a)`)**: for `n ≥ 1`, there exists an
unbounded (discontinuous) `ℂ`-linear operator `S : ℂ^{ℕ₀^n} →ₗ[ℂ] ℂ^{ℕ₀^n}` whose `0`-th
coordinate functional is not represented by any polynomial `p ∈ ℂ[x₁,...,xₙ]`. -/
theorem exists_discontinuous_seqEnd_not_riesz (n : ℕ) [NeZero n] :
    ∃ S : ((Fin n →₀ ℕ) → ℂ) →ₗ[ℂ] ((Fin n →₀ ℕ) → ℂ),
      ¬ ∃ p : MvPolynomial (Fin n) ℂ,
        ∀ s : (Fin n →₀ ℕ) → ℂ, S s 0 = polyRieszFunctional ℂ s p := by
  let V : Submodule ℂ ((Fin n →₀ ℕ) → ℂ) :=
    Submodule.span ℂ (Set.range (deltaSeq (n := n)))
  let constOne : (Fin n →₀ ℕ) → ℂ := fun _ ↦ 1
  have hfin_supp : ∀ s ∈ V, Set.Finite (Function.support s) := by
    intro s hs
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ (hu.union hv).subset (Function.support_add u v))
      (fun c u _ hu ↦ hu.subset fun β hβ hu0 ↦ hβ (by simp [hu0])) hs
    rintro _ ⟨α, rfl⟩
    refine (Set.finite_singleton α).subset fun β hβ ↦ ?_
    rw [Function.mem_support, deltaSeq_apply] at hβ
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    simp [hne] at hβ
  have hnot_mem : constOne ∉ V := by
    intro hmem
    have hfin := hfin_supp constOne hmem
    have hsupp : Function.support constOne = Set.univ := by
      ext α; simp [constOne]
    rw [hsupp] at hfin
    let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hinf : Infinite (Fin n →₀ ℕ) :=
      Infinite.of_injective (fun m : ℕ ↦ Finsupp.single k0 m) fun a b h ↦ by
        simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f k0) h
    exact hinf.not_finite ((Equiv.Set.univ _).finite_iff.mp hfin.to_subtype)
  obtain ⟨φ, hφ_zero, hφ_one⟩ :=
    LinearMap.exists_extend_of_notMem (0 : V →ₗ[ℂ] ℂ) hnot_mem (1 : ℂ)
  let S : ((Fin n →₀ ℕ) → ℂ) →ₗ[ℂ] ((Fin n →₀ ℕ) → ℂ) :=
    { toFun := fun s _ ↦ φ s
      map_add' := fun s₁ s₂ ↦ funext fun _ ↦ map_add φ s₁ s₂
      map_smul' := fun r s ↦ funext fun _ ↦ map_smul φ r s }
  refine ⟨S, ?_⟩
  rintro ⟨p, hp⟩
  have hp0 : p = 0 := by
    ext α
    have hdelta : S (deltaSeq α) 0 = 0 := by
      change φ (deltaSeq α) = 0
      have hsub := LinearMap.congr_fun hφ_zero ⟨deltaSeq α, Submodule.subset_span ⟨α, rfl⟩⟩
      simpa using hsub
    rw [← polyRieszFunctional_deltaSeq α p, ← hp (deltaSeq α), hdelta,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hcontra := hp constOne
  rw [hp0, map_zero] at hcontra
  change φ constOne = 0 at hcontra
  rw [hφ_one] at hcontra
  exact one_ne_zero hcontra

/-- **Continuity Necessity Counterexample (for `L2165` `S*` and `S** = S`)**: for `n ≥ 1`,
there exists a discontinuous `ℂ`-linear operator `S : ℂ^{ℕ₀^n} →ₗ[ℂ] ℂ^{ℕ₀^n}` admitting no
algebraic adjoint `T : ℂ[x₁,...,xₙ] →ₗ[ℂ] ℂ[x₁,...,xₙ]` for the dual pairing. -/
theorem exists_discontinuous_seqEnd_no_adjoint (n : ℕ) [NeZero n] :
    ∃ S : ((Fin n →₀ ℕ) → ℂ) →ₗ[ℂ] ((Fin n →₀ ℕ) → ℂ),
      ¬ ∃ T : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ,
        ∀ (s : (Fin n →₀ ℕ) → ℂ) (p : MvPolynomial (Fin n) ℂ),
          polyRieszFunctional ℂ (S s) p = polyRieszFunctional ℂ s (T p) := by
  obtain ⟨S, hS⟩ := exists_discontinuous_seqEnd_not_riesz n
  refine ⟨S, ?_⟩
  rintro ⟨T, hT⟩
  apply hS
  refine ⟨T 1, fun s ↦ ?_⟩
  have h1 := hT s 1
  rw [show (1 : MvPolynomial (Fin n) ℂ) = monomial 0 1 from
      (congrFun (monomial_zero' (R := ℂ)) 1).symm,
    polyRieszFunctional_monomial, one_mul] at h1
  exact h1

/-! #### 2.3 Duality Pairing and Biduality `S** = S`, `T** = T` (`L2165–2182`) -/

/-- Dual pairing `⟨s, p⟩ := L_s(p)` between `ℂ^{ℕ₀^n}` and `ℂ[x₁,...,xₙ]`. -/
@[nolint defsWithUnderscore]
def seqPolyPairing (n : ℕ) (s : (Fin n →₀ ℕ) → ℂ) (p : MvPolynomial (Fin n) ℂ) : ℂ :=
  polyRieszFunctional ℂ s p

theorem seqPolyPairing_def (n : ℕ) (s : (Fin n →₀ ℕ) → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    seqPolyPairing n s p = polyRieszFunctional ℂ s p := by rfl

@[simp, grind =]
theorem seqPolyPairing_monomial (n : ℕ) (s : (Fin n →₀ ℕ) → ℂ) (α : Fin n →₀ ℕ) (c : ℂ) :
    seqPolyPairing n s (monomial α c) = c * s α :=
  polyRieszFunctional_monomial s α c

/-- **Ch. 4 Problem (`L2178(a)`)**: the adjoint (dual) operator
`S* : ℂ[x₁,...,xₙ] →ₗ[ℂ] ℂ[x₁,...,xₙ]` of a continuous linear endomorphism
`S : ℂ^{ℕ₀^n} →L[ℂ] ℂ^{ℕ₀^n}`, sending `monomial α 1` to the polynomial `p_α` representing
`s ↦ (S s) α`. -/
@[nolint defsWithUnderscore]
noncomputable def seqDualOp {n : ℕ}
    (S : ((Fin n →₀ ℕ) → ℂ) →L[ℂ] ((Fin n →₀ ℕ) → ℂ)) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  Finsupp.lsum ℂ (fun α ↦ LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    (Classical.choose (continuous_seqEnd_repr S α))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

@[simp, grind =]
theorem seqDualOp_monomial {n : ℕ}
    (S : ((Fin n →₀ ℕ) → ℂ) →L[ℂ] ((Fin n →₀ ℕ) → ℂ)) (α : Fin n →₀ ℕ) (c : ℂ) :
    seqDualOp S (monomial α c) = c • Classical.choose (continuous_seqEnd_repr S α) := by
  simp [seqDualOp]

/-- `seqDualOp S` is automatically continuous in the LF-topology `polyLFTopology n ℂ`. -/
theorem seqDualOp_continuous {n : ℕ}
    (S : ((Fin n →₀ ℕ) → ℂ) →L[ℂ] ((Fin n →₀ ℕ) → ℂ)) :
    let _ : TopologicalSpace (MvPolynomial (Fin n) ℂ) := polyLFTopology n ℂ
    Continuous (seqDualOp S) := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) ℂ) := polyLFTopology n ℂ
  have _ : IsTopologicalAddGroup (MvPolynomial (Fin n) ℂ) := isTopologicalAddGroup_polyLF n ℂ
  have _ : ContinuousSMul ℂ (MvPolynomial (Fin n) ℂ) :=
    IsStrictLFSpace.continuousSMul (𝕜 := ℂ) (E := MvPolynomial (Fin n) ℂ)
      (hLF := isStrictLFSpace_polyLF n ℂ)
  have _ : ContinuousSMul ℝ (MvPolynomial (Fin n) ℂ) := IsScalarTower.continuousSMul ℂ
  have _ : LocallyConvexSpace ℝ (MvPolynomial (Fin n) ℂ) := locallyConvexSpace_real_polyLF n ℂ
  exact continuous_linearMap_polyLF (seqDualOp S)

/-- Adjoint identity `⟨S s, p⟩ = ⟨s, S* p⟩` for `seqDualOp S`. -/
theorem seqDualOp_adjoint {n : ℕ}
    (S : ((Fin n →₀ ℕ) → ℂ) →L[ℂ] ((Fin n →₀ ℕ) → ℂ))
    (s : (Fin n →₀ ℕ) → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    seqPolyPairing n (S s) p = seqPolyPairing n s (seqDualOp S p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [seqPolyPairing_monomial, seqDualOp_monomial, seqPolyPairing_def, map_smul, smul_eq_mul,
      ← (Classical.choose_spec (continuous_seqEnd_repr S α)).1 s]
  | add p q hp hq =>
    simp only [seqPolyPairing_def, map_add] at hp hq ⊢
    rw [hp, hq]

/-- The dual operator `T* : ℂ^{ℕ₀^n} →L[ℂ] ℂ^{ℕ₀^n}` of any (automatically LF-continuous)
linear operator `T : ℂ[x₁,...,xₙ] →ₗ[ℂ] ℂ[x₁,...,xₙ]`, defined by
`(T* s)_α = ⟨s, T x^α⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def polyDualOp {n : ℕ}
    (T : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ) :
    ((Fin n →₀ ℕ) → ℂ) →L[ℂ] ((Fin n →₀ ℕ) → ℂ) where
  toFun s α := seqPolyPairing n s (T (monomial α 1))
  map_add' s₁ s₂ := funext fun α ↦ by
    simp [seqPolyPairing_def, polyRieszFunctional_def, mul_add, Finset.sum_add_distrib]
  map_smul' r s := funext fun α ↦ by
    simp [seqPolyPairing_def, polyRieszFunctional_def, Finset.mul_sum, mul_left_comm]
  cont := continuous_pi fun α ↦ continuous_polyRieszFunctional_eval (T (monomial α 1))

@[simp, grind =]
theorem polyDualOp_apply {n : ℕ}
    (T : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    (s : (Fin n →₀ ℕ) → ℂ) (α : Fin n →₀ ℕ) :
    polyDualOp T s α = seqPolyPairing n s (T (monomial α 1)) := by rfl

/-- Adjoint identity `⟨T* s, p⟩ = ⟨s, T p⟩` for `polyDualOp T`. -/
theorem polyDualOp_adjoint {n : ℕ}
    (T : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    (s : (Fin n →₀ ℕ) → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    seqPolyPairing n (polyDualOp T s) p = seqPolyPairing n s (T p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    have hsmul : monomial α c = c • monomial α (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [seqPolyPairing_monomial, polyDualOp_apply, seqPolyPairing_def]
    conv_rhs => rw [hsmul, seqPolyPairing_def, map_smul, map_smul, smul_eq_mul]
  | add p q hp hq =>
    simp only [seqPolyPairing_def, map_add] at hp hq ⊢
    rw [hp, hq]

/-- **Ch. 4 Problem (`L2180(b)`)**: reflexivity / biduality `S** = S` for every continuous linear
endomorphism `S : ℂ^{ℕ₀^n} →L[ℂ] ℂ^{ℕ₀^n}`. -/
@[simp]
theorem polyDualOp_seqDualOp {n : ℕ}
    (S : ((Fin n →₀ ℕ) → ℂ) →L[ℂ] ((Fin n →₀ ℕ) → ℂ)) :
    polyDualOp (seqDualOp S) = S := by
  ext s α
  rw [polyDualOp_apply, ← seqDualOp_adjoint, seqPolyPairing_def, polyRieszFunctional_monomial,
    one_mul]

/-- Companion biduality `T** = T` for every linear operator
`T : ℂ[x₁,...,xₙ] →ₗ[ℂ] ℂ[x₁,...,xₙ]`. -/
@[simp]
theorem seqDualOp_polyDualOp {n : ℕ}
    (T : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ) :
    seqDualOp (polyDualOp T) = T := by
  refine linearMap_ext_monomial_one fun α ↦ ?_
  ext β
  rw [← polyRieszFunctional_deltaSeq β (seqDualOp (polyDualOp T) (monomial α 1)),
    ← polyRieszFunctional_deltaSeq β (T (monomial α 1))]
  change seqPolyPairing n (deltaSeq β) (seqDualOp (polyDualOp T) (monomial α 1)) =
    seqPolyPairing n (deltaSeq β) (T (monomial α 1))
  rw [← seqDualOp_adjoint, polyDualOp_adjoint]

end Chapter4Exercises

end Papers.arxiv_2602_10926

end
