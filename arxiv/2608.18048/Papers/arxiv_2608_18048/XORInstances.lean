module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2608_18048.ApproxCauchySchwarz
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# $k$-XOR Instances, Probability Models, Walk Matrices, and Spectral Radius Bounds

This module formalizes the combinatorial, algebraic, probabilistic, and matrix-spectral foundations
for random and semirandom $k$-XOR refutation on the Boolean hypercube
$(\mathrm{Fin}\,n \to \mathrm{Bool})$ under standard Lean axioms. Kikuchi matrices, regular
partitions, induced $2$-XOR instances, and spectral certificates are built on top of these
foundations in `Papers.arxiv_2608_18048.KikuchiMatrices`.

## Main declarations

- **Clause tuples, parity sets, and XOR polynomials**:
  `tupleParitySet`, `tupleMonomial`, `listParitySet`, `listMonomial`, `listParityBool`,
  `xorPoly`, `satisfiedClauses`, `zeroExtendSigns`, `allOnesSigns`, `allOnesXorPoly`,
  `lastCoord`, `lastCoordSlice`, `PairIdx`, `joinOddTuple`, `joinOddTupleEquiv`,
  `pairIdxEquivLastCoord`, `pairIdxEquivTuple`, `joinEvenTuple`, `joinEvenTupleEquiv`.
- **Random and semirandom $k$-XOR probability models**:
  `IsRandomKXOR`, `RandomKXORSpace`, `randomKXORMeasure`, `randomKXORClauses`, `randomKXORSigns`,
  `isRandomKXOR_randomKXORMeasure`, `IsSemirandomKXOR`, `SemirandomKXORSpace`,
  `semirandomKXORMeasure`, `semirandomKXORSigns`, `isSemirandomKXOR_semirandomKXORMeasure`.
- **Tensor vectors, degree-normalized walk matrices, peeling, and spectral/trace bounds**:
  `tensorVec`, `matrixQuadForm`, `rowL1Norm`, `minRowL1Norm`, `matrixL1Norm`, `degMatrix`,
  `invDegMatrix`, `normWalkMatrix`, `zeroPadSubmatrix`, `exists_peel_keep_le`,
  `exists_peel_keep_lt`, `realMatrixSpectralRadius`, `realMatrixSpectralRadius_le_norm`,
  `realMatrixSpectralRadius_mul_comm`, `realMatrixSpectralRadius_conj`,
  `realMatrixSpectralRadius_normWalkMatrix_zeroPadSubmatrix_le`,
  `realMatrixSpectralRadius_normWalkMatrix_le_of_minRowL1Norm`,
  `realMatrixSpectralRadius_normWalkMatrix_zeroPadSubmatrix_le_norm`,
  `trace_symmDiag_pow_eq_trace_sqDiag_pow`, `trace_pow_two_mul_nonneg`,
  `norm_pow_two_mul_le_trace_pow`.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`):
  - Section 3 (`\section{Refuting Random $k$-XOR}`, lines 418–452, 461–469):
    Definitions of random $k$-XOR (`IsRandomKXOR`), satisfaction advantage remark
    (`xorPoly_eq_two_mul_satisfiedClauses_sub_card`, `xorPoly_eq_two_mul_gamma_mul_card`,
    `satisfiedClauses_card_le_iff_xorPoly_le`), zero-extended signs and last-coordinate slices
    (`zeroExtendSigns`, `lastCoordSlice`), odd-tuple decompositions (`PairIdx`, `joinOddTuple`,
    `joinOddTupleEquiv`, `pairIdxEquivTuple`), degree matrices, walk matrices, spectral radius,
    and the walk spectral-radius bound from minimum row $\ell_1$ norm (`degMatrix`,
    `normWalkMatrix`, `realMatrixSpectralRadius`,
    `realMatrixSpectralRadius_normWalkMatrix_le_of_minRowL1Norm`).
  - Section 4 & Appendix A (`\section{Refuting Semirandom $k$-XOR}`, lines 485–489, 521–523,
    607, 651–685, 758):
    Semirandom $k$-XOR (`IsSemirandomKXOR`), all-ones instance $\psi^{\mathbf{1}}$
    (`allOnesSigns`, `allOnesXorPoly`), even-tuple decompositions (`joinEvenTuple`,
    `joinEvenTupleEquiv`), iterative row-and-column peeling (`zeroPadSubmatrix`,
    `exists_peel_keep_le`, `exists_peel_keep_lt`), walk-matrix spectral-radius comparison via
    symmetric diagonal scaling (`realMatrixSpectralRadius_normWalkMatrix_zeroPadSubmatrix_le`,
    `realMatrixSpectralRadius_normWalkMatrix_zeroPadSubmatrix_le_norm`), and even-power trace
    identities and norm bounds (`trace_symmDiag_pow_eq_trace_sqDiag_pow`,
    `trace_pow_two_mul_nonneg`, `norm_pow_two_mul_le_trace_pow`).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset MeasureTheory ProbabilityTheory Cslib.BitString
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator unitInterval

local notation "σ" => Cslib.BitString.signVal
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Clause Tuples, Parity Sets, List Monomials, and XOR Polynomials -/

private lemma signVal_pow_eq_ite (b : Bool) (m : ℕ) :
    (σ b) ^ m = if Odd m then σ b else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    by_cases hm : Odd m <;> simp [hm, Nat.odd_add_one, signVal_mul_self]

private lemma signVal_xor_local (b₁ b₂ : Bool) : σ (xor b₁ b₂) = σ b₁ * σ b₂ :=
  signVal_xor b₁ b₂

/-- Set of coordinates appearing an odd number of times in an ordered $k$-tuple $U$. -/
def tupleParitySet {n k : ℕ} (U : Fin k → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ Odd (Finset.univ.filter fun j : Fin k ↦ U j = i).card

/-- Definitional unfolding of `tupleParitySet`. -/
lemma tupleParitySet_def {n k : ℕ} (U : Fin k → Fin n) :
    tupleParitySet U =
      Finset.univ.filter fun i ↦ Odd (Finset.univ.filter fun j : Fin k ↦ U j = i).card := by
  unfold tupleParitySet; rfl

@[simp, grind =]
lemma mem_tupleParitySet_iff {n k : ℕ} {U : Fin k → Fin n} {i : Fin n} :
    i ∈ tupleParitySet U ↔ Odd (Finset.univ.filter fun j : Fin k ↦ U j = i).card := by
  simp [tupleParitySet_def]

/-- Cardinality of `tupleParitySet U` is at most the tuple length $k$. -/
lemma card_tupleParitySet_le {n k : ℕ} (U : Fin k → Fin n) :
    (tupleParitySet U).card ≤ k := by
  have h1 : (tupleParitySet U).card ≤
      ∑ i ∈ tupleParitySet U, (Finset.univ.filter fun j : Fin k ↦ U j = i).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨m, hm⟩ := mem_tupleParitySet_iff.mp hi
    omega
  have h2 : (∑ i ∈ tupleParitySet U, (Finset.univ.filter fun j : Fin k ↦ U j = i).card) ≤
      ∑ i : Fin n, (Finset.univ.filter fun j : Fin k ↦ U j = i).card :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have h3 : (∑ i : Fin n, (Finset.univ.filter fun j : Fin k ↦ U j = i).card) = k := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := U) (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin n)))
      (fun j _ ↦ Finset.mem_univ (U j)) |>.symm
  omega

/-- Clause monomial $x^U := \prod_{j \in \mathrm{Fin}\,k} \sigma(x_{U_j})$ on the Boolean cube. -/
def tupleMonomial {n k : ℕ} (U : Fin k → Fin n) (x : Ω[Fin n]) : ℝ :=
  ∏ j : Fin k, σ (x (U j))

/-- Definitional unfolding of `tupleMonomial`. -/
lemma tupleMonomial_def {n k : ℕ} (U : Fin k → Fin n) (x : Ω[Fin n]) :
    tupleMonomial U x = ∏ j : Fin k, σ (x (U j)) := by unfold tupleMonomial; rfl

@[simp, grind =]
lemma tupleMonomial_zero_len {n : ℕ} (U : Fin 0 → Fin n) (x : Ω[Fin n]) :
    tupleMonomial U x = 1 := by simp [tupleMonomial_def]

@[simp, grind =]
lemma tupleMonomial_false {n k : ℕ} (U : Fin k → Fin n) :
    tupleMonomial U (fun _ ↦ false) = 1 := by
  simp [tupleMonomial_def, signVal_false]

@[simp, grind =]
lemma tupleMonomial_mul_self {n k : ℕ} (U : Fin k → Fin n) (x : Ω[Fin n]) :
    tupleMonomial U x * tupleMonomial U x = 1 := by
  simp [tupleMonomial_def, ← Finset.prod_mul_distrib, signVal_mul_self]

@[simp, grind =]
lemma tupleMonomial_sq {n k : ℕ} (U : Fin k → Fin n) (x : Ω[Fin n]) :
    tupleMonomial U x ^ 2 = 1 := by rw [sq, tupleMonomial_mul_self]

@[simp, grind =]
lemma abs_tupleMonomial {n k : ℕ} (U : Fin k → Fin n) (x : Ω[Fin n]) :
    |tupleMonomial U x| = 1 := by rw [tupleMonomial_def, Finset.abs_prod]; simp

/-- Every clause monomial takes values in $\{1, -1\}$. -/
lemma tupleMonomial_eq_one_or_neg_one {n k : ℕ} (U : Fin k → Fin n) (x : Ω[Fin n]) :
    tupleMonomial U x = 1 ∨ tupleMonomial U x = -1 :=
  sq_eq_one_iff.mp (tupleMonomial_sq U x)

/-- Clause monomial $x^U$ equals the Walsh character $\chi_{\mathrm{tupleParitySet}(U)}(x)$. -/
theorem tupleMonomial_eq_chi {n k : ℕ} (U : Fin k → Fin n) (x : Ω[Fin n]) :
    tupleMonomial U x = chi ℝ (tupleParitySet U) x := by
  rw [tupleMonomial_def,
    ← Finset.prod_fiberwise_of_maps_to (g := U) (fun j _ ↦ Finset.mem_univ (U j))]
  have hfib : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ U j = i), σ (x (U j))) =
        if i ∈ tupleParitySet U then σ (x i) else 1 := fun i ↦ by
    calc (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ U j = i), σ (x (U j)))
        = ∏ _j ∈ Finset.univ.filter (fun j : Fin k ↦ U j = i), σ (x i) :=
          Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      _ = (σ (x i)) ^ (Finset.univ.filter (fun j : Fin k ↦ U j = i)).card := Finset.prod_const _
      _ = if i ∈ tupleParitySet U then σ (x i) else 1 := by
          simp [signVal_pow_eq_ite, mem_tupleParitySet_iff]
  simp_rw [hfib, Finset.prod_ite_mem, Finset.univ_inter, chi_eq_prod_signVal]

/-- Walsh–Fourier coefficients of a single clause monomial `tupleMonomial U`. -/
theorem fourierCoeff_tupleMonomial {n k : ℕ} (U : Fin k → Fin n) (S : Finset (Fin n)) :
    fourierCoeff (tupleMonomial U) S =
      if tupleParitySet U = S then 1 else 0 := by
  rw [show tupleMonomial U = chi ℝ (tupleParitySet U) from
    funext (tupleMonomial_eq_chi U), fourierCoeff_chi]

/-- Every $k$-tuple monomial has Walsh–Fourier degree at most $k$. -/
theorem tupleMonomial_mem_lowDegree {n k : ℕ} (U : Fin k → Fin n) :
    tupleMonomial U ∈ lowDegree ℝ (Fin n) k := by
  rw [show tupleMonomial U = chi ℝ (tupleParitySet U) from
    funext (tupleMonomial_eq_chi U)]
  exact lowDegree_mono (card_tupleParitySet_le U) (chi_mem_lowDegree (tupleParitySet U))

/-- Spectral $L^1$ norm of a single clause monomial equals $1$. -/
theorem sum_abs_fourierCoeff_tupleMonomial {n k : ℕ} (U : Fin k → Fin n) :
    (∑ S : Finset (Fin n), |fourierCoeff (tupleMonomial U) S|) = 1 := by
  simp_rw [fourierCoeff_tupleMonomial]
  rw [Finset.sum_eq_single (tupleParitySet U)
    (fun S _ hS ↦ by simp [hS.symm]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp

/-- Set of coordinates appearing an odd number of times in a variable list $S$. -/
def listParitySet {n : ℕ} (S : List (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ Odd (S.count i)

/-- Product monomial $\prod_{i \in S} \mathrm{signVal}(x_i)$ indexed by a list of coordinates. -/
def listMonomial {n : ℕ} (S : List (Fin n)) (x : Ω[Fin n]) : ℝ :=
  (S.map fun i ↦ σ (x i)).prod

/-- Boolean parity $\bigoplus_{i \in S} x_i$ whose $\pm 1$ encoding equals `listMonomial S x`. -/
def listParityBool {n : ℕ} (S : List (Fin n)) (x : Ω[Fin n]) : Bool :=
  S.foldr (fun i acc ↦ xor (x i) acc) false

@[simp, grind =]
lemma listMonomial_nil {n : ℕ} (x : Ω[Fin n]) : listMonomial ([] : List (Fin n)) x = 1 := by
  unfold listMonomial; rfl

@[simp, grind =]
lemma listMonomial_cons {n : ℕ} (i : Fin n) (S : List (Fin n)) (x : Ω[Fin n]) :
    listMonomial (i :: S) x = σ (x i) * listMonomial S x := by unfold listMonomial; rfl

@[simp, grind =]
lemma listMonomial_append {n : ℕ} (S T : List (Fin n)) (x : Ω[Fin n]) :
    listMonomial (S ++ T) x = listMonomial S x * listMonomial T x := by
  simp [listMonomial, List.map_append, List.prod_append]

/-- `listMonomial` is invariant under list permutations. -/
lemma listMonomial_perm {n : ℕ} {S₁ S₂ : List (Fin n)} (h : S₁.Perm S₂) (x : Ω[Fin n]) :
    listMonomial S₁ x = listMonomial S₂ x :=
  (h.map fun i ↦ σ (x i)).prod_eq

/-- `listMonomial` on `List.ofFn U` agrees with `tupleMonomial U`. -/
@[simp, grind =]
lemma listMonomial_ofFn {n k : ℕ} (U : Fin k → Fin n) (x : Ω[Fin n]) :
    listMonomial (List.ofFn U) x = tupleMonomial U x := by
  simp [listMonomial, tupleMonomial_def, List.map_ofFn, Function.comp_def, List.prod_ofFn]

/-- The $\pm 1$ sign of `listParityBool S x` equals `listMonomial S x`. -/
@[simp, grind =]
lemma signVal_listParityBool {n : ℕ} (S : List (Fin n)) (x : Ω[Fin n]) :
    σ (listParityBool S x) = listMonomial S x := by
  induction S with
  | nil => simp [listParityBool, signVal_false]
  | cons i S ih =>
    rw [listParityBool, List.foldr_cons, signVal_xor_local, ← listParityBool, ih, listMonomial_cons]

/-- `listMonomial S` equals the Walsh character on `listParitySet S`. -/
lemma listMonomial_eq_chi {n : ℕ} (S : List (Fin n)) (x : Ω[Fin n]) :
    listMonomial S x = chi ℝ (listParitySet S) x := by
  induction S with
  | nil => simp [listParitySet]
  | cons i S ih =>
    rw [listMonomial_cons, ih]
    have hsymm : listParitySet (i :: S) = symmDiff ({i} : Finset (Fin n)) (listParitySet S) := by
      ext j
      simp only [listParitySet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hij : j = i
      · subst hij
        simp [List.count_cons_self, Nat.odd_add_one]
      · simp [hij, List.count_cons_of_ne (Ne.symm hij)]
    rw [hsymm, ← chi_mul_chi, chi_singleton]

/-- Cardinality of `listParitySet S` is at most `S.length`. -/
lemma card_listParitySet_le {n : ℕ} (S : List (Fin n)) :
    (listParitySet S).card ≤ S.length := by
  induction S with
  | nil => simp [listParitySet]
  | cons i S ih =>
    have hsub : listParitySet (i :: S) ⊆ insert i (listParitySet S) := fun j hj ↦ by
      simp only [listParitySet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_insert]
      by_cases hij : j = i
      · exact Or.inl hij
      · refine Or.inr ?_
        simpa [listParitySet, List.count_cons_of_ne (Ne.symm hij)] using hj
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simpa using ih))

/-- `listMonomial S` has Walsh–Fourier degree at most `S.length`. -/
theorem listMonomial_mem_lowDegree {n : ℕ} (S : List (Fin n)) :
    listMonomial S ∈ lowDegree ℝ (Fin n) S.length := by
  rw [show listMonomial S = chi ℝ (listParitySet S) from
    funext (listMonomial_eq_chi S)]
  exact lowDegree_mono (card_listParitySet_le S) (chi_mem_lowDegree (listParitySet S))

/-- Value polynomial $\psi(x) := \sum_{U \in \mathcal{H}} b_U\,x^U$ of a $k$-XOR instance. -/
def xorPoly {n k : ℕ} (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ)
    (x : Ω[Fin n]) : ℝ :=
  ∑ U ∈ H, b U * tupleMonomial U x

/-- Definitional unfolding of `xorPoly`. -/
lemma xorPoly_def {n k : ℕ} (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ)
    (x : Ω[Fin n]) :
    xorPoly H b x = ∑ U ∈ H, b U * tupleMonomial U x := by
  unfold xorPoly; rfl

@[simp, grind =]
lemma xorPoly_empty {n k : ℕ} (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    xorPoly (∅ : Finset (Fin k → Fin n)) b x = 0 := by
  simp [xorPoly_def]

lemma xorPoly_union_disjoint {n k : ℕ} {H₁ H₂ : Finset (Fin k → Fin n)}
    (hdisj : Disjoint H₁ H₂) (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    xorPoly (H₁ ∪ H₂) b x = xorPoly H₁ b x + xorPoly H₂ b x := by
  simp [xorPoly_def, Finset.sum_union hdisj]

lemma xorPoly_biUnion {ι : Type*} {n k : ℕ} (s : Finset ι)
    (f : ι → Finset (Fin k → Fin n))
    (hdisj : (s : Set ι).PairwiseDisjoint f) (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    xorPoly (s.biUnion f) b x = ∑ i ∈ s, xorPoly (f i) b x := by
  simp [xorPoly_def, Finset.sum_biUnion hdisj]

/-- Pointwise triangle inequality $|\psi(x)| \le \sum_{U \in \mathcal{H}} |b_U|$. -/
lemma abs_xorPoly_le_sum_abs {n k : ℕ} (H : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    |xorPoly H b x| ≤ ∑ U ∈ H, |b U| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun U _ ↦ ?_
  rw [abs_mul, abs_tupleMonomial, mul_one]

/-- When $|b_U| \le 1$ on $\mathcal{H}$, $|\psi(x)| \le |\mathcal{H}|$. -/
lemma abs_xorPoly_le_card {n k : ℕ} {H : Finset (Fin k → Fin n)}
    {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ H, |b U| ≤ 1) (x : Ω[Fin n]) :
    |xorPoly H b x| ≤ (H.card : ℝ) := by
  refine (abs_xorPoly_le_sum_abs H b x).trans ?_
  simpa using Finset.sum_le_sum hb

/-- Walsh–Fourier coefficient of `xorPoly H b` at $S \subseteq \mathrm{Fin}\,n$. -/
theorem fourierCoeff_xorPoly {n k : ℕ} (H : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (xorPoly H b) S =
      ∑ U ∈ H.filter (fun U ↦ tupleParitySet U = S), b U := by
  change fourierCoeff (fun x ↦ ∑ U ∈ H, b U * tupleMonomial U x) S = _
  rw [fourierCoeff_finset_sum]
  simp_rw [fourierCoeff_const_mul, fourierCoeff_tupleMonomial, mul_ite, mul_one,
    mul_zero, Finset.sum_ite]
  simp

/-- Every $k$-XOR polynomial has Walsh–Fourier degree at most $k$. -/
theorem xorPoly_mem_lowDegree {n k : ℕ} (H : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) :
    xorPoly H b ∈ lowDegree ℝ (Fin n) k := by
  rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
  intro S hS
  rw [fourierCoeff_xorPoly]
  refine Finset.sum_eq_zero fun U hU ↦ ?_
  have hpar := (Finset.mem_filter.mp hU).2
  exact absurd (hpar ▸ card_tupleParitySet_le U) (not_le_of_gt hS)

/-- Spectral $L^1$ norm of `xorPoly H b` is at most $\sum_{U \in \mathcal{H}} |b_U|$. -/
theorem sum_abs_fourierCoeff_xorPoly_le_sum_abs {n k : ℕ} (H : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) :
    (∑ S : Finset (Fin n), |fourierCoeff (xorPoly H b) S|) ≤
      ∑ U ∈ H, |b U| := by
  simp_rw [fourierCoeff_xorPoly]
  calc (∑ S : Finset (Fin n), |∑ U ∈ H.filter (fun U ↦ tupleParitySet U = S), b U|)
      ≤ ∑ S : Finset (Fin n), ∑ U ∈ H.filter (fun U ↦ tupleParitySet U = S), |b U| :=
        Finset.sum_le_sum fun S _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ U ∈ H, |b U| :=
        Finset.sum_fiberwise_of_maps_to (fun U _ ↦ Finset.mem_univ (tupleParitySet U)) _

/-- When $|b_U| \le 1$ on $\mathcal{H}$, the spectral $L^1$ norm of `xorPoly H b` is at most
$|\mathcal{H}|$. -/
theorem sum_abs_fourierCoeff_xorPoly_le_card {n k : ℕ} {H : Finset (Fin k → Fin n)}
    {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ H, |b U| ≤ 1) :
    (∑ S : Finset (Fin n), |fourierCoeff (xorPoly H b) S|) ≤ (H.card : ℝ) :=
  (sum_abs_fourierCoeff_xorPoly_le_sum_abs H b).trans (by simpa using Finset.sum_le_sum hb)

/-- Subset of clauses in $\mathcal{H}$ satisfied by $x$, i.e. $b_U\,x^U = 1$. -/
def satisfiedClauses {n k : ℕ} (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ)
    (x : Ω[Fin n]) : Finset (Fin k → Fin n) :=
  H.filter fun U ↦ b U * tupleMonomial U x = 1

/-- Definitional unfolding of `satisfiedClauses`. -/
lemma satisfiedClauses_def {n k : ℕ} (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ)
    (x : Ω[Fin n]) :
    satisfiedClauses H b x = H.filter fun U ↦ b U * tupleMonomial U x = 1 := by
  unfold satisfiedClauses; rfl

/-- For $\pm 1$ signs $b_U$, the XOR polynomial relates to satisfied clauses by
$\psi(x) = 2\,|\mathrm{satisfiedClauses}| - |\mathcal{H}|$. -/
theorem xorPoly_eq_two_mul_satisfiedClauses_sub_card {n k : ℕ}
    {H : Finset (Fin k → Fin n)} {b : (Fin k → Fin n) → ℝ}
    (hb : ∀ U ∈ H, b U = 1 ∨ b U = -1) (x : Ω[Fin n]) :
    xorPoly H b x = 2 * ((satisfiedClauses H b x).card : ℝ) - (H.card : ℝ) := by
  have hterm : ∀ U ∈ H,
      b U * tupleMonomial U x = (if U ∈ satisfiedClauses H b x then (2 : ℝ) else 0) - 1 :=
    fun U hU ↦ by
      simp only [satisfiedClauses_def, Finset.mem_filter, hU, true_and]
      split_ifs with hsat
      · linarith
      · rcases hb U hU with hb1 | hbn1 <;>
          rcases tupleMonomial_eq_one_or_neg_one U x with hx1 | hxn1
        · exfalso; apply hsat; rw [hb1, hx1, mul_one]
        · rw [hb1, hxn1]; norm_num
        · rw [hbn1, hx1]; norm_num
        · exfalso; apply hsat; rw [hbn1, hxn1]; ring
  rw [xorPoly_def, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (satisfiedClauses_def H b x ▸ Finset.filter_subset _ H)]
  simp; ring

/-- If a $(1/2 + \gamma)$ fraction of $\pm 1$-signed clauses in $\mathcal{H}$ are satisfied by
$x$, then $\psi(x) = 2\,\gamma\,|\mathcal{H}|$. -/
theorem xorPoly_eq_two_mul_gamma_mul_card {n k : ℕ} {H : Finset (Fin k → Fin n)}
    {b : (Fin k → Fin n) → ℝ} {x : Ω[Fin n]} {γ : ℝ}
    (hb : ∀ U ∈ H, b U = 1 ∨ b U = -1)
    (hfrac : ((satisfiedClauses H b x).card : ℝ) = (1 / 2 + γ) * (H.card : ℝ)) :
    xorPoly H b x = 2 * γ * (H.card : ℝ) := by
  rw [xorPoly_eq_two_mul_satisfiedClauses_sub_card hb x, hfrac]; ring

/-- Equivalence between upper bounding the fraction of satisfied clauses by $1/2 + \gamma$ and
upper bounding $\psi(x) \le 2\,\gamma\,|\mathcal{H}|$. -/
theorem satisfiedClauses_card_le_iff_xorPoly_le {n k : ℕ} {H : Finset (Fin k → Fin n)}
    {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ H, b U = 1 ∨ b U = -1)
    (x : Ω[Fin n]) (γ : ℝ) :
    ((satisfiedClauses H b x).card : ℝ) ≤ (1 / 2 + γ) * (H.card : ℝ) ↔
      xorPoly H b x ≤ 2 * γ * (H.card : ℝ) := by
  rw [xorPoly_eq_two_mul_satisfiedClauses_sub_card hb x]
  constructor <;> intro h <;> linarith

/-- Zero-extended sign function setting $b_U := 0$ outside $\mathcal{H}$. -/
def zeroExtendSigns {n k : ℕ} (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ)
    (U : Fin k → Fin n) : ℝ :=
  if U ∈ H then b U else 0

/-- Definitional unfolding of `zeroExtendSigns`. -/
lemma zeroExtendSigns_def {n k : ℕ} (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ)
    (U : Fin k → Fin n) :
    zeroExtendSigns H b U = if U ∈ H then b U else 0 := by unfold zeroExtendSigns; rfl

@[simp, grind =]
lemma zeroExtendSigns_of_mem {n k : ℕ} {H : Finset (Fin k → Fin n)} (b : (Fin k → Fin n) → ℝ)
    {U : Fin k → Fin n} (hU : U ∈ H) :
    zeroExtendSigns H b U = b U := by simp [zeroExtendSigns_def, hU]

@[simp, grind =]
lemma zeroExtendSigns_of_notMem {n k : ℕ} {H : Finset (Fin k → Fin n)} (b : (Fin k → Fin n) → ℝ)
    {U : Fin k → Fin n} (hU : U ∉ H) :
    zeroExtendSigns H b U = 0 := by simp [zeroExtendSigns_def, hU]

@[simp, grind =]
lemma xorPoly_zeroExtendSigns {n k : ℕ} (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ) :
    xorPoly H (zeroExtendSigns H b) = xorPoly H b := by
  ext x; exact Finset.sum_congr rfl fun U hU ↦ by rw [zeroExtendSigns_of_mem b hU]

lemma xorPoly_eq_sum_univ_zeroExtendSigns {n k : ℕ} (H : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    xorPoly H b x = ∑ U : Fin k → Fin n, zeroExtendSigns H b U * tupleMonomial U x := by
  simp_rw [zeroExtendSigns_def, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
    xorPoly_def]

/-- All-ones zero-extended sign indicator $\mathbf{1}_{U \in \mathcal{H}}$. -/
def allOnesSigns {n k : ℕ} (H : Finset (Fin k → Fin n)) : (Fin k → Fin n) → ℝ :=
  zeroExtendSigns H fun _ ↦ 1

@[simp, grind =]
lemma allOnesSigns_apply {n k : ℕ} (H : Finset (Fin k → Fin n)) (U : Fin k → Fin n) :
    allOnesSigns H U = if U ∈ H then 1 else 0 := by unfold allOnesSigns; rfl

/-- All-ones $k$-XOR polynomial $\psi^{\mathbf{1}}(x) := \sum_{U \in \mathcal{H}} x^U$. -/
def allOnesXorPoly {n k : ℕ} (H : Finset (Fin k → Fin n)) (x : Ω[Fin n]) : ℝ :=
  xorPoly H (fun _ ↦ 1) x

/-- Definitional unfolding of `allOnesXorPoly`. -/
lemma allOnesXorPoly_def {n k : ℕ} (H : Finset (Fin k → Fin n)) (x : Ω[Fin n]) :
    allOnesXorPoly H x = ∑ U ∈ H, tupleMonomial U x := by simp [allOnesXorPoly, xorPoly_def]

/-- Last coordinate $C_{k - 1} \in \mathrm{Fin}\,n$ of a nonempty $k$-tuple $C$. -/
def lastCoord {n k : ℕ} [NeZero k] (C : Fin k → Fin n) : Fin n :=
  C ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩

/-- Slice $\mathcal{H}_i := \{C \in \mathcal{H} : C_{k - 1} = i\}$ of clauses with last
coordinate $i$. -/
def lastCoordSlice {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n)) (i : Fin n) :
    Finset (Fin k → Fin n) :=
  H.filter fun C ↦ lastCoord C = i

/-- Definitional unfolding of `lastCoordSlice`. -/
lemma lastCoordSlice_def {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n)) (i : Fin n) :
    lastCoordSlice H i = H.filter fun C ↦ lastCoord C = i := by unfold lastCoordSlice; rfl

@[simp, grind =]
lemma mem_lastCoordSlice_iff {n k : ℕ} [NeZero k] {H : Finset (Fin k → Fin n)} {i : Fin n}
    {C : Fin k → Fin n} :
    C ∈ lastCoordSlice H i ↔ C ∈ H ∧ lastCoord C = i := Finset.mem_filter

lemma lastCoordSlice_subset {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n)) (i : Fin n) :
    lastCoordSlice H i ⊆ H := Finset.filter_subset _ H

lemma pairwiseDisjoint_lastCoordSlice {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n)) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (lastCoordSlice H) := fun _ _ _ _ hij ↦
  Finset.disjoint_left.mpr fun _ hCi hCj ↦
    hij ((mem_lastCoordSlice_iff.mp hCi).2.symm.trans (mem_lastCoordSlice_iff.mp hCj).2)

@[simp, grind =]
lemma biUnion_lastCoordSlice {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n)) :
    (Finset.univ : Finset (Fin n)).biUnion (lastCoordSlice H) = H := by ext C; simp

@[simp]
lemma sum_card_lastCoordSlice {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n)) :
    (∑ i : Fin n, (lastCoordSlice H i).card) = H.card := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦
    pairwiseDisjoint_lastCoordSlice H (Set.mem_univ i) (Set.mem_univ j) hij),
    biUnion_lastCoordSlice]

@[simp]
lemma sum_xorPoly_lastCoordSlice {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    (∑ i : Fin n, xorPoly (lastCoordSlice H i) b x) = xorPoly H b x := by
  rw [← xorPoly_biUnion Finset.univ (lastCoordSlice H)
    (fun i _ j _ hij ↦ pairwiseDisjoint_lastCoordSlice H (Set.mem_univ i) (Set.mem_univ j) hij),
    biUnion_lastCoordSlice]

/-! ### 2. Odd-Length and Even-Length Tuple Decompositions -/

/-- Index type $([n]^{(k-1)/2}) \times ([n]^{(k-1)/2})$ for Kikuchi matrix rows and columns. -/
abbrev PairIdx (n k : ℕ) : Type :=
  (Fin ((k - 1) / 2) → Fin n) × (Fin ((k - 1) / 2) → Fin n)

/-- Every odd natural number is nonzero. -/
lemma neZero_of_odd {k : ℕ} (hk : Odd k) : NeZero k :=
  ⟨by obtain ⟨m, rfl⟩ := hk; omega⟩

/-- Concatenation $S\,T\,i \in [n]^k$ of two $((k-1)/2)$-tuples $S, T$ and last coordinate $i$. -/
def joinOddTuple {n k : ℕ} (S T : Fin ((k - 1) / 2) → Fin n) (i : Fin n) (j : Fin k) : Fin n :=
  if h₁ : j.1 < (k - 1) / 2 then S ⟨j.1, h₁⟩
  else if h₂ : j.1 < 2 * ((k - 1) / 2) then T ⟨j.1 - (k - 1) / 2, by omega⟩
  else i

/-- Equivalence between $([n]^{(k-1)/2}) \times ([n]^{(k-1)/2}) \times [n]$ and $[n]^k$ for odd
$k$. -/
def joinOddTupleEquiv {n k : ℕ} (hk : Odd k) :
    ((Fin ((k - 1) / 2) → Fin n) × (Fin ((k - 1) / 2) → Fin n) × Fin n) ≃ (Fin k → Fin n) where
  toFun p := joinOddTuple p.1 p.2.1 p.2.2
  invFun U :=
    (fun r ↦ U ⟨r.1, by obtain ⟨m, rfl⟩ := hk; omega⟩,
     fun r ↦ U ⟨(k - 1) / 2 + r.1, by obtain ⟨m, rfl⟩ := hk; omega⟩,
     U ⟨k - 1, by obtain ⟨m, rfl⟩ := hk; omega⟩)
  left_inv := by
    rintro ⟨S, T, i⟩
    have hk2 : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨m, rfl⟩ := hk; omega
    have hkpos : 0 < k := by obtain ⟨m, rfl⟩ := hk; omega
    ext r
    · simp [joinOddTuple, r.2]
    · have hnot : ¬ (k - 1) / 2 + r.1 < (k - 1) / 2 := by omega
      have hlt : (k - 1) / 2 + r.1 < 2 * ((k - 1) / 2) := by omega
      simp [joinOddTuple, hnot, hlt]
    · have hnot1 : ¬ k - 1 < (k - 1) / 2 := by omega
      have hnot2 : ¬ k - 1 < 2 * ((k - 1) / 2) := by omega
      simp [joinOddTuple, hnot1, hnot2]
  right_inv U := by
    have hk2 : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨m, rfl⟩ := hk; omega
    ext j
    dsimp [joinOddTuple]
    split_ifs with h₁ h₂
    · rfl
    · exact congrArg (fun idx : Fin k ↦ (U idx).1) (Fin.ext (by dsimp; omega))
    · exact congrArg (fun idx : Fin k ↦ (U idx).1) (Fin.ext (by dsimp; omega))

@[simp, grind =]
lemma joinOddTupleEquiv_apply {n k : ℕ} (hk : Odd k)
    (S T : Fin ((k - 1) / 2) → Fin n) (i : Fin n) :
    joinOddTupleEquiv hk (S, T, i) = joinOddTuple S T i := by unfold joinOddTupleEquiv; rfl

lemma joinOddTuple_injective {n k : ℕ} (hk : Odd k) :
    Function.Injective
      (fun p : (Fin ((k - 1) / 2) → Fin n) × (Fin ((k - 1) / 2) → Fin n) × Fin n ↦
        joinOddTuple p.1 p.2.1 p.2.2) :=
  (joinOddTupleEquiv hk).injective

@[simp, grind =]
lemma lastCoord_joinOddTuple {n k : ℕ} [NeZero k] (hk : Odd k)
    (S T : Fin ((k - 1) / 2) → Fin n) (i : Fin n) :
    lastCoord (joinOddTuple S T i) = i := by
  have hk2 : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨m, rfl⟩ := hk; omega
  have h1 : ¬ k - 1 < (k - 1) / 2 := by omega
  have h2 : ¬ k - 1 < 2 * ((k - 1) / 2) := by omega
  simp [lastCoord, joinOddTuple, h1, h2]

/-- Equivalence between fixed-last-coordinate pairs $(S, T) \in \mathrm{PairIdx}\,n\,k$ and
clauses $U \in [n]^k$ satisfying $\mathrm{lastCoord}\,U = i$, for odd $k$. -/
def pairIdxEquivLastCoord {n k : ℕ} [NeZero k] (hk : Odd k) (i : Fin n) :
    PairIdx n k ≃ {U : Fin k → Fin n // lastCoord U = i} where
  toFun p := ⟨joinOddTuple p.1 p.2 i, lastCoord_joinOddTuple hk p.1 p.2 i⟩
  invFun u :=
    (fun r ↦ u.1 ⟨r.1, by obtain ⟨m, rfl⟩ := hk; omega⟩,
     fun r ↦ u.1 ⟨(k - 1) / 2 + r.1, by obtain ⟨m, rfl⟩ := hk; omega⟩)
  left_inv := by
    rintro ⟨S, T⟩
    have hk2 : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨m, rfl⟩ := hk; omega
    ext r
    · simp [joinOddTuple, r.2]
    · have hnot : ¬ (k - 1) / 2 + r.1 < (k - 1) / 2 := by omega
      have hlt : (k - 1) / 2 + r.1 < 2 * ((k - 1) / 2) := by omega
      simp [joinOddTuple, hnot, hlt]
  right_inv u := by
    apply Subtype.ext
    have hk2 : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨m, rfl⟩ := hk; omega
    ext j
    dsimp [joinOddTuple]
    split_ifs with h₁ h₂
    · rfl
    · exact congrArg (fun idx : Fin k ↦ (u.1 idx).1) (Fin.ext (by dsimp; omega))
    · have hj : j = ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      rw [hj]; exact congrArg Fin.val u.2.symm

@[simp, grind =]
lemma pairIdxEquivLastCoord_apply {n k : ℕ} [NeZero k] (hk : Odd k) (i : Fin n)
    (p : PairIdx n k) :
    (pairIdxEquivLastCoord hk i p).1 = joinOddTuple p.1 p.2 i := by
  unfold pairIdxEquivLastCoord; rfl

/-- List representation of `joinOddTuple S T i` for odd $k$. -/
lemma listOfFn_joinOddTuple {n k : ℕ} (hk : Odd k)
    (S T : Fin ((k - 1) / 2) → Fin n) (i : Fin n) :
    List.ofFn (joinOddTuple S T i) = List.ofFn S ++ List.ofFn T ++ [i] := by
  have hk2 : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨m, rfl⟩ := hk; omega
  have hkpos : 0 < k := by obtain ⟨m, rfl⟩ := hk; omega
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    rw [List.getElem_ofFn]
    by_cases ha : idx < (k - 1) / 2
    · simp [joinOddTuple, ha, List.getElem_append_left]
    · by_cases hb : idx < 2 * ((k - 1) / 2)
      · have hlen1 : (List.ofFn S).length = (k - 1) / 2 := List.length_ofFn
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp [joinOddTuple, ha, hb, hlen1]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [joinOddTuple, ha, hb, List.getElem_singleton]

/-- Multiplicativity of `tupleMonomial` across `joinOddTuple S T i` when $k$ is odd. -/
theorem tupleMonomial_joinOddTuple {n k : ℕ} (hk : Odd k)
    (S T : Fin ((k - 1) / 2) → Fin n) (i : Fin n) (x : Ω[Fin n]) :
    tupleMonomial (joinOddTuple S T i) x = tupleMonomial S x * tupleMonomial T x * σ (x i) := by
  rw [← listMonomial_ofFn, listOfFn_joinOddTuple hk]
  simp [listMonomial_append, listMonomial_cons, listMonomial_nil, listMonomial_ofFn]; ring

/-- Equivalence between `PairIdx n k` and $(k - 1)$-tuples `Fin (k - 1) → Fin n` for odd $k$. -/
def pairIdxEquivTuple {n k : ℕ} (hk : Odd k) :
    PairIdx n k ≃ (Fin (k - 1) → Fin n) where
  toFun p j :=
    if h : j.1 < (k - 1) / 2 then p.1 ⟨j.1, h⟩
    else p.2 ⟨j.1 - (k - 1) / 2, by obtain ⟨m, rfl⟩ := hk; omega⟩
  invFun V :=
    (fun r ↦ V ⟨r.1, by obtain ⟨m, rfl⟩ := hk; omega⟩,
     fun r ↦ V ⟨(k - 1) / 2 + r.1, by obtain ⟨m, rfl⟩ := hk; omega⟩)
  left_inv := by
    rintro ⟨S, T⟩
    ext r
    · simp [r.2]
    · have hnot : ¬ (k - 1) / 2 + r.1 < (k - 1) / 2 := by omega
      simp [hnot]
  right_inv V := by
    ext j
    dsimp
    split_ifs with h
    · rfl
    · exact congrArg (fun idx : Fin (k - 1) ↦ (V idx).1) (Fin.ext (by dsimp; omega))

private lemma listOfFn_pairIdxEquivTuple {n k : ℕ} (hk : Odd k) (u : PairIdx n k) :
    List.ofFn (pairIdxEquivTuple hk u) = List.ofFn u.1 ++ List.ofFn u.2 := by
  have hk2 : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨m, rfl⟩ := hk; omega
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    rw [List.getElem_ofFn]
    by_cases ha : idx < (k - 1) / 2
    · simp [pairIdxEquivTuple, ha, List.getElem_append_left]
    · have hlen1 : (List.ofFn u.1).length = (k - 1) / 2 := List.length_ofFn
      rw [List.getElem_append_right (by omega)]
      simp [pairIdxEquivTuple, ha, hlen1]

/-- Monomial product identity under `pairIdxEquivTuple` for odd $k$. -/
lemma tupleMonomial_pairIdxEquivTuple {n k : ℕ} (hk : Odd k) (u : PairIdx n k) (x : Ω[Fin n]) :
    tupleMonomial (pairIdxEquivTuple hk u) x = tupleMonomial u.1 x * tupleMonomial u.2 x := by
  rw [← listMonomial_ofFn, listOfFn_pairIdxEquivTuple hk, listMonomial_append,
    listMonomial_ofFn, listMonomial_ofFn]

/-- Concatenation $S\,T \in [n]^k$ of two $(k/2)$-tuples $S, T$ for even $k$. -/
def joinEvenTuple {n k : ℕ} (hk : Even k) (S T : Fin (k / 2) → Fin n) (j : Fin k) : Fin n :=
  if h : j.1 < k / 2 then S ⟨j.1, h⟩
  else T ⟨j.1 - k / 2, by obtain ⟨m, rfl⟩ := hk; omega⟩

/-- Equivalence between $([n]^{k/2}) \times ([n]^{k/2})$ and $[n]^k$ for even $k$. -/
def joinEvenTupleEquiv {n k : ℕ} (hk : Even k) :
    ((Fin (k / 2) → Fin n) × (Fin (k / 2) → Fin n)) ≃ (Fin k → Fin n) where
  toFun p := joinEvenTuple hk p.1 p.2
  invFun U :=
    (fun r ↦ U ⟨r.1, by obtain ⟨m, rfl⟩ := hk; omega⟩,
     fun r ↦ U ⟨k / 2 + r.1, by obtain ⟨m, rfl⟩ := hk; omega⟩)
  left_inv := by
    rintro ⟨S, T⟩
    ext r
    · simp [joinEvenTuple, r.2]
    · have hnot : ¬ k / 2 + r.1 < k / 2 := by omega
      simp [joinEvenTuple, hnot]
  right_inv U := by
    ext j
    dsimp [joinEvenTuple]
    split_ifs with h
    · rfl
    · exact congrArg (fun idx : Fin k ↦ (U idx).1) (Fin.ext (by dsimp; omega))

@[simp, grind =]
lemma joinEvenTupleEquiv_apply {n k : ℕ} (hk : Even k)
    (p : (Fin (k / 2) → Fin n) × (Fin (k / 2) → Fin n)) :
    joinEvenTupleEquiv hk p = joinEvenTuple hk p.1 p.2 := by
  unfold joinEvenTupleEquiv; rfl

/-- List representation of `joinEvenTuple hk S T` for even $k$. -/
lemma listOfFn_joinEvenTuple {n k : ℕ} (hk : Even k) (S T : Fin (k / 2) → Fin n) :
    List.ofFn (joinEvenTuple hk S T) = List.ofFn S ++ List.ofFn T := by
  have hk2 : 2 * (k / 2) = k := by obtain ⟨m, rfl⟩ := hk; omega
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    rw [List.getElem_ofFn]
    by_cases ha : idx < k / 2
    · simp [joinEvenTuple, ha, List.getElem_append_left]
    · have hlen1 : (List.ofFn S).length = k / 2 := List.length_ofFn
      rw [List.getElem_append_right (by omega)]
      simp [joinEvenTuple, ha, hlen1]

/-! ### 3. Random and Semirandom $k$-XOR Probability Models -/

/-- Random $k$-XOR model with inclusion parameter $p \in [0, 1]$: each clause $U \in [n]^k$ is
independently included in $\mathcal{H}$ with probability $p$ and assigned an independent
Rademacher sign $b_U \in \{\pm 1\}$ (zero-extended outside $\mathcal{H}$). -/
def IsRandomKXOR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n k : ℕ} (p : ℝ)
    (H : Ω → Finset (Fin k → Fin n)) (b : Ω → (Fin k → Fin n) → ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧
    ∃ (inc : (Fin k → Fin n) → Ω → Bool) (sgn : (Fin k → Fin n) → Ω → ℝ),
      iIndepFun (fun U ω ↦ (inc U ω, sgn U ω)) P ∧
      (∀ U, Measurable (inc U)) ∧
      (∀ U, Measurable (sgn U)) ∧
      (∀ U, IndepFun (inc U) (sgn U) P) ∧
      (∀ U, P.real {ω | inc U ω = true} = p) ∧
      (∀ U, HasLaw (sgn U) TauCeti.Probability.rademacherMeasure P) ∧
      (∀ ω, H ω = Finset.univ.filter fun U ↦ inc U ω = true) ∧
      (∀ ω U, b ω U = if inc U ω then sgn U ω else 0)

/-- Definitional unfolding of `IsRandomKXOR`. -/
lemma isRandomKXOR_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n k : ℕ} (p : ℝ)
    (H : Ω → Finset (Fin k → Fin n)) (b : Ω → (Fin k → Fin n) → ℝ) :
    IsRandomKXOR P p H b ↔
      0 ≤ p ∧ p ≤ 1 ∧
        ∃ (inc : (Fin k → Fin n) → Ω → Bool) (sgn : (Fin k → Fin n) → Ω → ℝ),
          iIndepFun (fun U ω ↦ (inc U ω, sgn U ω)) P ∧
          (∀ U, Measurable (inc U)) ∧
          (∀ U, Measurable (sgn U)) ∧
          (∀ U, IndepFun (inc U) (sgn U) P) ∧
          (∀ U, P.real {ω | inc U ω = true} = p) ∧
          (∀ U, HasLaw (sgn U) TauCeti.Probability.rademacherMeasure P) ∧
          (∀ ω, H ω = Finset.univ.filter fun U ↦ inc U ω = true) ∧
          (∀ ω U, b ω U = if inc U ω then sgn U ω else 0) :=
  Iff.rfl

/-- Canonical sample space $([n]^k \to \mathrm{Bool} \times \mathbb{R})$ for random $k$-XOR. -/
abbrev RandomKXORSpace (n k : ℕ) : Type :=
  (Fin k → Fin n) → Bool × ℝ

/-- Canonical product probability measure for random $k$-XOR with clause probability $p$. -/
def randomKXORMeasure (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (RandomKXORSpace n k) :=
  Measure.pi fun _ : Fin k → Fin n ↦
    (bernoulliMeasure true false ⟨p, hp0, hp1⟩).prod TauCeti.Probability.rademacherMeasure

/-- `randomKXORMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRandomKXORMeasure (n k : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (randomKXORMeasure n k p hp0 hp1) := by
  unfold randomKXORMeasure
  infer_instance

/-- Sampled clause set on `RandomKXORSpace n k`. -/
def randomKXORClauses {n k : ℕ} (ω : RandomKXORSpace n k) : Finset (Fin k → Fin n) :=
  Finset.univ.filter fun U ↦ (ω U).1 = true

/-- Sampled zero-extended clause signs on `RandomKXORSpace n k`. -/
def randomKXORSigns {n k : ℕ} (ω : RandomKXORSpace n k) (U : Fin k → Fin n) : ℝ :=
  if (ω U).1 then (ω U).2 else 0

/-- The canonical product construction `randomKXORMeasure` satisfies `IsRandomKXOR`. -/
theorem isRandomKXOR_randomKXORMeasure (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsRandomKXOR (randomKXORMeasure n k p hp0 hp1) p randomKXORClauses randomKXORSigns := by
  let μ₀ : Measure (Bool × ℝ) :=
    (bernoulliMeasure true false ⟨p, hp0, hp1⟩).prod TauCeti.Probability.rademacherMeasure
  let μ : (Fin k → Fin n) → Measure (Bool × ℝ) := fun _ ↦ μ₀
  refine ⟨hp0, hp1, (fun U ω ↦ (ω U).1), (fun U ω ↦ (ω U).2), ?_, ?_, ?_, ?_, ?_, ?_,
    (fun _ ↦ rfl), (fun _ _ ↦ rfl)⟩
  · simpa [randomKXORMeasure, μ, μ₀] using
      iIndepFun_pi (μ := μ) (X := fun _ (z : Bool × ℝ) ↦ z) (fun _ ↦ measurable_id.aemeasurable)
  · intro U; exact measurable_fst.comp (measurable_pi_apply U)
  · intro U; exact measurable_snd.comp (measurable_pi_apply U)
  · intro U
    have hmp : MeasurePreserving (fun ω : RandomKXORSpace n k ↦ ω U)
        (randomKXORMeasure n k p hp0 hp1) μ₀ :=
      measurePreserving_eval μ U
    have hind₀ : IndepFun Prod.fst Prod.snd μ₀ :=
      indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hpre_s : (fun ω : RandomKXORSpace n k ↦ (ω U).1) ⁻¹' s =
        (fun ω : RandomKXORSpace n k ↦ ω U) ⁻¹' (Prod.fst ⁻¹' s) := rfl
    have hpre_t : (fun ω : RandomKXORSpace n k ↦ (ω U).2) ⁻¹' t =
        (fun ω : RandomKXORSpace n k ↦ ω U) ⁻¹' (Prod.snd ⁻¹' t) := rfl
    rw [hpre_s, hpre_t, ← Set.preimage_inter,
      hmp.measure_preimage
        ((hs.preimage measurable_fst).inter (ht.preimage measurable_snd)).nullMeasurableSet,
      hmp.measure_preimage (hs.preimage measurable_fst).nullMeasurableSet,
      hmp.measure_preimage (ht.preimage measurable_snd).nullMeasurableSet]
    exact hind₀.measure_inter_preimage_eq_mul s t hs ht
  · intro U
    have hmp : MeasurePreserving (fun ω : RandomKXORSpace n k ↦ ω U)
        (randomKXORMeasure n k p hp0 hp1) μ₀ :=
      measurePreserving_eval μ U
    have hmp1 : MeasurePreserving (fun ω : RandomKXORSpace n k ↦ (ω U).1)
        (randomKXORMeasure n k p hp0 hp1) (bernoulliMeasure true false ⟨p, hp0, hp1⟩) :=
      measurePreserving_fst.comp hmp
    have hset : {ω : RandomKXORSpace n k | (ω U).1 = true} =
        (fun ω : RandomKXORSpace n k ↦ (ω U).1) ⁻¹' ({true} : Set Bool) := rfl
    rw [hset, measureReal_def,
      hmp1.measure_preimage (measurableSet_singleton true).nullMeasurableSet,
      ← measureReal_def]
    simp
  · intro U
    have hmp : MeasurePreserving (fun ω : RandomKXORSpace n k ↦ ω U)
        (randomKXORMeasure n k p hp0 hp1) μ₀ :=
      measurePreserving_eval μ U
    exact (measurePreserving_snd.comp hmp).hasLaw

/-- Semirandom $k$-XOR model on a fixed clause set $\mathcal{H} \subseteq [n]^k$: the signs
$(b_U)_{U \in \mathcal{H}}$ are mutually independent Rademacher random variables. -/
def IsSemirandomKXOR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n k : ℕ}
    (H : Finset (Fin k → Fin n)) (b : Ω → (Fin k → Fin n) → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    iIndepFun (fun (U : H) ω ↦ b ω U.1) P ∧
    ∀ U ∈ H, HasLaw (fun ω ↦ b ω U) TauCeti.Probability.rademacherMeasure P

/-- Definitional unfolding of `IsSemirandomKXOR`. -/
lemma isSemirandomKXOR_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n k : ℕ}
    (H : Finset (Fin k → Fin n)) (b : Ω → (Fin k → Fin n) → ℝ) :
    IsSemirandomKXOR P H b ↔
      IsProbabilityMeasure P ∧
        iIndepFun (fun (U : H) ω ↦ b ω U.1) P ∧
        ∀ U ∈ H, HasLaw (fun ω ↦ b ω U) TauCeti.Probability.rademacherMeasure P :=
  Iff.rfl

/-- Canonical sample space $\mathcal{H} \to \mathbb{R}$ for semirandom $k$-XOR. -/
abbrev SemirandomKXORSpace {n k : ℕ} (H : Finset (Fin k → Fin n)) : Type :=
  (U : H) → ℝ

/-- Canonical product Rademacher probability measure on `SemirandomKXORSpace H`. -/
def semirandomKXORMeasure {n k : ℕ} (H : Finset (Fin k → Fin n)) :
    Measure (SemirandomKXORSpace H) :=
  Measure.pi fun _ : H ↦ TauCeti.Probability.rademacherMeasure

/-- `semirandomKXORMeasure H` is a probability measure. -/
instance instIsProbabilityMeasureSemirandomKXORMeasure {n k : ℕ}
    (H : Finset (Fin k → Fin n)) :
    IsProbabilityMeasure (semirandomKXORMeasure H) := by
  unfold semirandomKXORMeasure
  infer_instance

/-- Zero-extended clause signs on `SemirandomKXORSpace H`. -/
def semirandomKXORSigns {n k : ℕ} (H : Finset (Fin k → Fin n))
    (ω : SemirandomKXORSpace H) (U : Fin k → Fin n) : ℝ :=
  if hU : U ∈ H then ω ⟨U, hU⟩ else 0

/-- The canonical Rademacher product space satisfies `IsSemirandomKXOR`. -/
theorem isSemirandomKXOR_semirandomKXORMeasure {n k : ℕ} (H : Finset (Fin k → Fin n)) :
    IsSemirandomKXOR (semirandomKXORMeasure H) H (semirandomKXORSigns H) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have heq : (fun (U : H) (ω : SemirandomKXORSpace H) ↦ semirandomKXORSigns H ω U.1) =
        fun (U : H) (ω : SemirandomKXORSpace H) ↦ ω U := by
      ext U ω; simp [semirandomKXORSigns, U.2]
    rw [heq]
    exact iIndepFun_pi (μ := fun _ : H ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  · intro U hU
    have heq : (fun ω : SemirandomKXORSpace H ↦ semirandomKXORSigns H ω U) =
        fun ω : SemirandomKXORSpace H ↦ ω ⟨U, hU⟩ := by
      ext ω; simp [semirandomKXORSigns, hU]
    rw [heq]
    exact (measurePreserving_eval
      (fun _ : H ↦ TauCeti.Probability.rademacherMeasure) ⟨U, hU⟩).hasLaw

/-- Almost-sure $\pm 1$ property of clause signs under `IsSemirandomKXOR`. -/
lemma IsSemirandomKXOR.ae_eq_one_or_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} {H : Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ}
    (h : IsSemirandomKXOR P H b) {U : Fin k → Fin n} (hU : U ∈ H) :
    ∀ᵐ ω ∂P, b ω U = 1 ∨ b ω U = -1 := by
  have hlaw := h.2.2 U hU
  have hcompl : P ((fun ω ↦ b ω U) ⁻¹' ({(-1 : ℝ), 1} : Set ℝ)ᶜ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
      ((Set.Finite.isClosed (by simp)).isOpen_compl.measurableSet),
      hlaw.map_eq, TauCeti.Probability.rademacherMeasure_eq]
    simp
  filter_upwards [ae_iff.mpr hcompl] with ω hω
  rcases (by simpa using hω : b ω U = -1 ∨ b ω U = 1) with h1 | h1 <;> simp [h1]

/-! ### 4. Tensor Vectors, Walk Matrices, Peeling, and Real Spectral Radius -/

/-- Tensor-power vector $x^{\odot t} \in \{\pm 1\}^{[n]^t}$ with entries $x^S$. -/
def tensorVec {n t : ℕ} (x : Ω[Fin n]) (S : Fin t → Fin n) : ℝ :=
  tupleMonomial S x

/-- Definitional unfolding of `tensorVec`. -/
lemma tensorVec_def {n t : ℕ} (x : Ω[Fin n]) (S : Fin t → Fin n) :
    tensorVec x S = tupleMonomial S x := by unfold tensorVec; rfl

@[simp, grind =]
lemma abs_tensorVec {n t : ℕ} (x : Ω[Fin n]) (S : Fin t → Fin n) :
    |tensorVec x S| = 1 := abs_tupleMonomial S x

@[simp, grind =]
lemma tensorVec_sq {n t : ℕ} (x : Ω[Fin n]) (S : Fin t → Fin n) :
    tensorVec x S ^ 2 = 1 := tupleMonomial_sq S x

/-- Bilinear quadratic form $v^\top M v = \sum_{a, b} v_a\,M_{a,b}\,v_b$. -/
def matrixQuadForm {α : Type*} [Fintype α] (M : Matrix α α ℝ) (v : α → ℝ) : ℝ :=
  ∑ a : α, ∑ b : α, v a * M a b * v b

/-- Definitional unfolding of `matrixQuadForm`. -/
lemma matrixQuadForm_def {α : Type*} [Fintype α] (M : Matrix α α ℝ) (v : α → ℝ) :
    matrixQuadForm M v = ∑ a : α, ∑ b : α, v a * M a b * v b := by unfold matrixQuadForm; rfl

lemma matrixQuadForm_sub {α : Type*} [Fintype α] (M₁ M₂ : Matrix α α ℝ) (v : α → ℝ) :
    matrixQuadForm (M₁ - M₂) v = matrixQuadForm M₁ v - matrixQuadForm M₂ v := by
  simp_rw [matrixQuadForm_def, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Row $\ell_1$ norm $\|M_u\|_1 := \sum_v |M_{u,v}|$. -/
def rowL1Norm {α : Type*} [Fintype α] (M : Matrix α α ℝ) (u : α) : ℝ :=
  ∑ v : α, |M u v|

/-- Definitional unfolding of `rowL1Norm`. -/
lemma rowL1Norm_def {α : Type*} [Fintype α] (M : Matrix α α ℝ) (u : α) :
    rowL1Norm M u = ∑ v : α, |M u v| := by unfold rowL1Norm; rfl

lemma rowL1Norm_nonneg {α : Type*} [Fintype α] (M : Matrix α α ℝ) (u : α) :
    0 ≤ rowL1Norm M u := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Minimum row $\ell_1$ norm $\min_u \|M_u\|_1$ (`0` on an empty index type). -/
def minRowL1Norm {α : Type*} [Fintype α] (M : Matrix α α ℝ) : ℝ :=
  if h : (Finset.univ : Finset α).Nonempty then Finset.univ.inf' h (rowL1Norm M) else 0

/-- Definitional unfolding of `minRowL1Norm`. -/
lemma minRowL1Norm_def {α : Type*} [Fintype α] (M : Matrix α α ℝ) :
    minRowL1Norm M =
      if h : (Finset.univ : Finset α).Nonempty then Finset.univ.inf' h (rowL1Norm M) else 0 := by
  unfold minRowL1Norm; rfl

lemma minRowL1Norm_le {α : Type*} [Fintype α] (M : Matrix α α ℝ) (u : α) :
    minRowL1Norm M ≤ rowL1Norm M u := by
  have hne : (Finset.univ : Finset α).Nonempty := ⟨u, Finset.mem_univ u⟩
  simp only [minRowL1Norm_def, hne, ↓reduceDIte]; exact Finset.inf'_le _ (Finset.mem_univ u)

lemma le_minRowL1Norm_iff {α : Type*} [Fintype α] [Nonempty α] {M : Matrix α α ℝ} {c : ℝ} :
    c ≤ minRowL1Norm M ↔ ∀ u : α, c ≤ rowL1Norm M u := by
  simp [minRowL1Norm_def, Finset.univ_nonempty]

lemma minRowL1Norm_nonneg {α : Type*} [Fintype α] (M : Matrix α α ℝ) :
    0 ≤ minRowL1Norm M := by
  by_cases h : (Finset.univ : Finset α).Nonempty
  · simp only [minRowL1Norm_def, h, ↓reduceDIte]
    exact Finset.le_inf' h _ fun u _ ↦ rowL1Norm_nonneg M u
  · simp [minRowL1Norm_def, h]

/-- Total entrywise $\ell_1$ norm $\sum_{u, v} |M_{u,v}|$. -/
def matrixL1Norm {α : Type*} [Fintype α] (M : Matrix α α ℝ) : ℝ :=
  ∑ u : α, ∑ v : α, |M u v|

/-- Definitional unfolding of `matrixL1Norm`. -/
lemma matrixL1Norm_def {α : Type*} [Fintype α] (M : Matrix α α ℝ) :
    matrixL1Norm M = ∑ u : α, ∑ v : α, |M u v| := by unfold matrixL1Norm; rfl

lemma matrixL1Norm_eq_sum_rowL1Norm {α : Type*} [Fintype α] (M : Matrix α α ℝ) :
    matrixL1Norm M = ∑ u : α, rowL1Norm M u := by unfold matrixL1Norm rowL1Norm; rfl

lemma matrixL1Norm_nonneg {α : Type*} [Fintype α] (M : Matrix α α ℝ) :
    0 ≤ matrixL1Norm M :=
  Finset.sum_nonneg fun u _ ↦ rowL1Norm_nonneg M u

/-- For bounded vectors $|v_u| \le 1$, $|v^\top M v| \le \sum_{u,v} |M_{u,v}|$. -/
lemma abs_matrixQuadForm_le_matrixL1Norm {α : Type*} [Fintype α] (M : Matrix α α ℝ)
    {v : α → ℝ} (hv : ∀ u, |v u| ≤ 1) :
    |matrixQuadForm M v| ≤ matrixL1Norm M := by
  rw [matrixQuadForm_def, matrixL1Norm_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [abs_mul, abs_mul]
  calc |v u| * |M u w| * |v w| ≤ 1 * |M u w| * 1 := by gcongr <;> exact hv _
    _ = |M u w| := by ring

/-- Diagonal degree matrix $D(M) := \mathrm{diag}(\{\|M_u\|_1\}_u)$. -/
def degMatrix {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) : Matrix α α ℝ :=
  Matrix.diagonal (rowL1Norm M)

/-- Inverse degree matrix $D(M)^{-1} := \mathrm{diag}(\{\|M_u\|_1^{-1}\}_u)$. -/
def invDegMatrix {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) : Matrix α α ℝ :=
  Matrix.diagonal fun u ↦ (rowL1Norm M u)⁻¹

/-- Degree-normalized walk matrix $D(M)^{-1} M$. -/
def normWalkMatrix {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) : Matrix α α ℝ :=
  invDegMatrix M * M

@[simp, grind =]
lemma normWalkMatrix_apply {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) (u v : α) :
    normWalkMatrix M u v = (rowL1Norm M u)⁻¹ * M u v := by
  simp [normWalkMatrix, invDegMatrix, Matrix.diagonal_mul]

@[simp, grind =]
lemma normWalkMatrix_zero {α : Type*} [Fintype α] [DecidableEq α] :
    normWalkMatrix (0 : Matrix α α ℝ) = 0 := by
  ext u v; simp [normWalkMatrix_apply, rowL1Norm_def]

/-- Zero-padded principal submatrix keeping entries in `keep × keep` and setting removed rows and
columns to zero. -/
def zeroPadSubmatrix {α : Type*} [DecidableEq α] (keep : Finset α) (M : Matrix α α ℝ) :
    Matrix α α ℝ :=
  Matrix.of fun u v ↦ if u ∈ keep ∧ v ∈ keep then M u v else 0

@[simp, grind =]
lemma zeroPadSubmatrix_apply {α : Type*} [DecidableEq α] (keep : Finset α) (M : Matrix α α ℝ)
    (u v : α) :
    zeroPadSubmatrix keep M u v = if u ∈ keep ∧ v ∈ keep then M u v else 0 := by
  unfold zeroPadSubmatrix; rfl

@[simp, grind =]
lemma zeroPadSubmatrix_empty {α : Type*} [DecidableEq α] (M : Matrix α α ℝ) :
    zeroPadSubmatrix (∅ : Finset α) M = 0 := by ext u v; simp

@[simp, grind =]
lemma zeroPadSubmatrix_univ {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) :
    zeroPadSubmatrix Finset.univ M = M := by ext u v; simp

lemma IsSymm_zeroPadSubmatrix {α : Type*} [DecidableEq α] (keep : Finset α) {M : Matrix α α ℝ}
    (hM : M.IsSymm) : (zeroPadSubmatrix keep M).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, zeroPadSubmatrix_apply]
  by_cases hu : u ∈ keep <;> by_cases hv : v ∈ keep <;> simp [hu, hv, hM.apply v u]

lemma matrixL1Norm_zeroPadSubmatrix_le {α : Type*} [Fintype α] [DecidableEq α]
    (keep : Finset α) (M : Matrix α α ℝ) :
    matrixL1Norm (zeroPadSubmatrix keep M) ≤ matrixL1Norm M := by
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  simp only [zeroPadSubmatrix_apply]; split_ifs <;> simp [abs_nonneg]

lemma matrixL1Norm_sub_zeroPadSubmatrix_eq {α : Type*} [Fintype α] [DecidableEq α]
    (keep : Finset α) (M : Matrix α α ℝ) :
    matrixL1Norm (M - zeroPadSubmatrix keep M) =
      ∑ u : α, ∑ v : α, if u ∈ keep ∧ v ∈ keep then 0 else |M u v| := by
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Matrix.sub_apply, zeroPadSubmatrix_apply]; split_ifs <;> simp

private lemma peel_erase_l1_le {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsSymm) {s keep : Finset α} {u₀ : α} (hu₀ : u₀ ∈ s) :
    matrixL1Norm (zeroPadSubmatrix s M - zeroPadSubmatrix keep M) ≤
      2 * rowL1Norm (zeroPadSubmatrix s M) u₀ +
        matrixL1Norm (zeroPadSubmatrix (s.erase u₀) M - zeroPadSubmatrix keep M) := by
  have hpt : ∀ a b : α,
      |zeroPadSubmatrix s M a b - zeroPadSubmatrix (s.erase u₀) M a b| ≤
        (if a = u₀ then |zeroPadSubmatrix s M u₀ b| else 0) +
        (if b = u₀ then |zeroPadSubmatrix s M u₀ a| else 0) := fun a b ↦ by
    by_cases ha : a = u₀ <;> by_cases hb : b = u₀
    · rw [ha, hb]; simp [hu₀]
    · rw [ha]; simp only [zeroPadSubmatrix_apply, Finset.mem_erase, ne_eq, not_true_eq_false,
        false_and, ↓reduceIte, sub_zero, hb]
      exact le_add_of_nonneg_right (by positivity)
    · rw [hb]
      have hsym : M a u₀ = M u₀ a := hM.apply u₀ a
      simp only [zeroPadSubmatrix_apply, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        and_false, ↓reduceIte, sub_zero, ha, hsym, zero_add]
      by_cases has : a ∈ s <;> simp [has, hu₀]
    · simp [zeroPadSubmatrix_apply, Finset.mem_erase, ha, hb]
  have hstep : matrixL1Norm (zeroPadSubmatrix s M - zeroPadSubmatrix (s.erase u₀) M) ≤
      2 * rowL1Norm (zeroPadSubmatrix s M) u₀ := by
    calc matrixL1Norm (zeroPadSubmatrix s M - zeroPadSubmatrix (s.erase u₀) M)
        ≤ ∑ a : α, ∑ b : α,
            ((if a = u₀ then |zeroPadSubmatrix s M u₀ b| else 0) +
             (if b = u₀ then |zeroPadSubmatrix s M u₀ a| else 0)) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpt a b
      _ = rowL1Norm (zeroPadSubmatrix s M) u₀ + rowL1Norm (zeroPadSubmatrix s M) u₀ := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · simp [rowL1Norm_def]
          · rw [Finset.sum_comm]; simp [rowL1Norm_def]
      _ = 2 * rowL1Norm (zeroPadSubmatrix s M) u₀ := by ring
  have htri : matrixL1Norm (zeroPadSubmatrix s M - zeroPadSubmatrix keep M) ≤
      matrixL1Norm (zeroPadSubmatrix s M - zeroPadSubmatrix (s.erase u₀) M) +
      matrixL1Norm (zeroPadSubmatrix (s.erase u₀) M - zeroPadSubmatrix keep M) := by
    simp_rw [matrixL1Norm_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
      simpa [Matrix.sub_apply] using
        abs_sub_le (zeroPadSubmatrix s M a b)
          (zeroPadSubmatrix (s.erase u₀) M a b) (zeroPadSubmatrix keep M a b)
  linarith

/-- Iterative row-and-column peeling (with `≤ τ` threshold): removing rows of current $\ell_1$
norm at most $\tau$ along with their symmetric columns yields a subset `keep` where every
surviving row has $\ell_1$ norm strictly greater than $\tau$ and the removed $\ell_1$ mass is at
most $2\,\tau\,(|s| - |\mathrm{keep}|)$. -/
theorem exists_peel_keep_le {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsSymm) (τ : ℝ) (s : Finset α) :
    ∃ keep ⊆ s,
      (∀ u ∈ keep, τ < rowL1Norm (zeroPadSubmatrix keep M) u) ∧
      matrixL1Norm (zeroPadSubmatrix s M - zeroPadSubmatrix keep M) ≤
        2 * τ * ((s.card - keep.card : ℕ) : ℝ) := by
  induction hn : s.card generalizing s with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    rw [Finset.card_eq_zero.mp hn]; simp [matrixL1Norm_def]
  | succ m ih =>
    by_cases hex : ∃ u ∈ s, rowL1Norm (zeroPadSubmatrix s M) u ≤ τ
    · obtain ⟨u₀, hu₀, hle⟩ := hex
      have hcard : (s.erase u₀).card = m := by rw [Finset.card_erase_of_mem hu₀, hn]; omega
      obtain ⟨keep, hsub, hsurv, hbound⟩ := ih (s.erase u₀) hcard
      have hkcard : keep.card ≤ m := hcard ▸ Finset.card_le_card hsub
      have hcast : ((m + 1 - keep.card : ℕ) : ℝ) = ((m - keep.card : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.succ_sub hkcard
      have hpeel := peel_erase_l1_le hM (keep := keep) hu₀
      refine ⟨keep, hsub.trans (Finset.erase_subset u₀ s), hsurv, ?_⟩
      rw [hcast]; linarith
    · push Not at hex
      refine ⟨s, Subset.rfl, hex, ?_⟩
      rw [← hn, Nat.sub_self]; simp [matrixL1Norm_def]

/-- Strict-threshold variant of `exists_peel_keep_le` removing rows of current $\ell_1$ norm
strictly less than $\tau$. -/
theorem exists_peel_keep_lt {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsSymm) (τ : ℝ) (s : Finset α) :
    ∃ keep ⊆ s,
      (∀ u ∈ keep, τ ≤ rowL1Norm (zeroPadSubmatrix keep M) u) ∧
      matrixL1Norm (zeroPadSubmatrix s M - zeroPadSubmatrix keep M) ≤
        2 * τ * ((s.card - keep.card : ℕ) : ℝ) := by
  induction hn : s.card generalizing s with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    rw [Finset.card_eq_zero.mp hn]; simp [matrixL1Norm_def]
  | succ m ih =>
    by_cases hex : ∃ u ∈ s, rowL1Norm (zeroPadSubmatrix s M) u < τ
    · obtain ⟨u₀, hu₀, hlt⟩ := hex
      have hcard : (s.erase u₀).card = m := by rw [Finset.card_erase_of_mem hu₀, hn]; omega
      obtain ⟨keep, hsub, hsurv, hbound⟩ := ih (s.erase u₀) hcard
      have hkcard : keep.card ≤ m := hcard ▸ Finset.card_le_card hsub
      have hcast : ((m + 1 - keep.card : ℕ) : ℝ) = ((m - keep.card : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.succ_sub hkcard
      have hpeel := peel_erase_l1_le hM (keep := keep) hu₀
      refine ⟨keep, hsub.trans (Finset.erase_subset u₀ s), hsurv, ?_⟩
      rw [hcast]; linarith
    · push Not at hex
      refine ⟨s, Subset.rfl, hex, ?_⟩
      rw [← hn, Nat.sub_self]; simp [matrixL1Norm_def]

/-- Real spectral radius $\rho(M) := \max_{\lambda \in \mathrm{Spec}_{\mathbb{C}}(M)} |\lambda|$
of a finite square real matrix. -/
def realMatrixSpectralRadius {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) : ℝ :=
  (spectralRadius ℂ (M.map (Complex.ofRealHom : ℝ →+* ℂ))).toReal

/-- Definitional unfolding of `realMatrixSpectralRadius`. -/
lemma realMatrixSpectralRadius_def {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) :
    realMatrixSpectralRadius M =
      (spectralRadius ℂ (M.map (Complex.ofRealHom : ℝ →+* ℂ))).toReal := by
  unfold realMatrixSpectralRadius; rfl

lemma realMatrixSpectralRadius_nonneg {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) :
    0 ≤ realMatrixSpectralRadius M :=
  ENNReal.toReal_nonneg

@[simp, grind =]
lemma realMatrixSpectralRadius_zero {α : Type*} [Fintype α] :
    realMatrixSpectralRadius (0 : Matrix α α ℝ) = 0 := by
  simp [realMatrixSpectralRadius_def]

@[simp, grind =]
lemma realMatrixSpectralRadius_empty {α : Type*} [Fintype α] [IsEmpty α]
    (M : Matrix α α ℝ) :
    realMatrixSpectralRadius M = 0 := by
  have h0 : M = 0 := Subsingleton.elim _ _
  subst h0; exact realMatrixSpectralRadius_zero

private lemma norm_complex_map_le_norm {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) :
    ‖M.map (Complex.ofRealHom : ℝ →+* ℂ)‖ ≤ ‖M‖ := by
  let MC : Matrix α α ℂ := M.map (Complex.ofRealHom : ℝ →+* ℂ)
  let TC := Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) MC
  let TR := Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) M
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine TC.opNorm_le_bound (norm_nonneg TR) fun v ↦ ?_
  let vre : EuclideanSpace ℝ α := WithLp.toLp 2 fun i ↦ (v.ofLp i).re
  let vim : EuclideanSpace ℝ α := WithLp.toLp 2 fun i ↦ (v.ofLp i).im
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hre : ∀ i, ((TC v).ofLp i).re = (TR vre).ofLp i := fun i ↦ by
    simp [TC, TR, MC, vre, Matrix.mulVec, dotProduct]
  have him : ∀ i, ((TC v).ofLp i).im = (TR vim).ofLp i := fun i ↦ by
    simp [TC, TR, MC, vim, Matrix.mulVec, dotProduct]
  have hnorm_z : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hTC : ‖TC v‖ ^ 2 = ‖TR vre‖ ^ 2 + ‖TR vim‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, hnorm_z, hre, him, Real.norm_eq_abs, sq_abs,
      Finset.sum_add_distrib]
  have hv : ‖v‖ ^ 2 = ‖vre‖ ^ 2 + ‖vim‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, hnorm_z, Real.norm_eq_abs, sq_abs,
      ← Finset.sum_add_distrib]
    rfl
  have h1 : ‖TR vre‖ ^ 2 ≤ ‖TR‖ ^ 2 * ‖vre‖ ^ 2 := by
    simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (TR.le_opNorm vre)
  have h2 : ‖TR vim‖ ^ 2 ≤ ‖TR‖ ^ 2 * ‖vim‖ ^ 2 := by
    simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (TR.le_opNorm vim)
  calc ‖TC v‖ ^ 2 = ‖TR vre‖ ^ 2 + ‖TR vim‖ ^ 2 := hTC
    _ ≤ ‖TR‖ ^ 2 * ‖vre‖ ^ 2 + ‖TR‖ ^ 2 * ‖vim‖ ^ 2 := add_le_add h1 h2
    _ = (‖TR‖ * ‖v‖) ^ 2 := by rw [mul_pow, hv]; ring

/-- Spectral radius of a real matrix is at most its Euclidean operator norm. -/
theorem realMatrixSpectralRadius_le_norm {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) :
    realMatrixSpectralRadius M ≤ ‖M‖ := by
  let MC : Matrix α α ℂ := M.map (Complex.ofRealHom : ℝ →+* ℂ)
  have hspec : spectralRadius ℂ MC ≤ (‖MC‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun k hk ↦ ?_
    have hk_le : ‖k‖ ≤ ‖MC‖ :=
      (spectrum.norm_le_norm_mul_of_mem hk).trans
        (mul_le_of_le_one_right (norm_nonneg MC) Matrix.l2_opNorm_one_le)
    exact ENNReal.coe_le_coe.mpr hk_le
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top hspec).trans (norm_complex_map_le_norm M)

/-- Commutativity $\rho(A B) = \rho(B A)$ of the real spectral radius. -/
theorem realMatrixSpectralRadius_mul_comm {α : Type*} [Fintype α]
    (A B : Matrix α α ℝ) :
    realMatrixSpectralRadius (A * B) = realMatrixSpectralRadius (B * A) := by
  classical
  have hle : ∀ X Y : Matrix α α ℂ, spectralRadius ℂ (X * Y) ≤ spectralRadius ℂ (Y * X) :=
    fun X Y ↦ by
      rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
      refine iSup₂_le fun k hk ↦ ?_
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hk' : k ∈ spectrum ℂ (Y * X) :=
          (spectrum.unit_mem_mul_comm (r := Units.mk0 k hk0)).mp (by simpa using hk)
        exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (Y * X)) ↦ (‖z‖₊ : ℝ≥0∞)) k hk'
  have hmap : ∀ X Y : Matrix α α ℝ,
      (X * Y).map (Complex.ofRealHom : ℝ →+* ℂ) =
        X.map (Complex.ofRealHom : ℝ →+* ℂ) * Y.map (Complex.ofRealHom : ℝ →+* ℂ) := fun X Y ↦ by
    ext i j; simp [Matrix.mul_apply]
  rw [realMatrixSpectralRadius_def, realMatrixSpectralRadius_def, hmap, hmap]
  exact congrArg ENNReal.toReal (le_antisymm (hle _ _) (hle _ _))

/-- Similarity invariance $\rho(S M S^{-1}) = \rho(M)$ of the real spectral radius. -/
theorem realMatrixSpectralRadius_conj {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) {S S_inv : Matrix α α ℝ} (h_inv : S_inv * S = 1) :
    realMatrixSpectralRadius (S * M * S_inv) = realMatrixSpectralRadius M := by
  rw [realMatrixSpectralRadius_mul_comm (S * M) S_inv, ← Matrix.mul_assoc, h_inv, Matrix.one_mul]

private lemma realMatrixSpectralRadius_normWalkMatrix_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) :
    realMatrixSpectralRadius (normWalkMatrix A) =
      realMatrixSpectralRadius
        (Matrix.diagonal (fun u ↦ (Real.sqrt (rowL1Norm A u))⁻¹) * A *
          Matrix.diagonal (fun u ↦ (Real.sqrt (rowL1Norm A u))⁻¹)) := by
  let S := Matrix.diagonal fun u ↦ (Real.sqrt (rowL1Norm A u))⁻¹
  have hSS : S * S = invDegMatrix A := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [S, invDegMatrix, ← mul_inv, Real.mul_self_sqrt (rowL1Norm_nonneg A u)]
    · simp [S, invDegMatrix, huv]
  have hwalk : normWalkMatrix A = S * (S * A) := by rw [normWalkMatrix, ← hSS, Matrix.mul_assoc]
  rw [hwalk, realMatrixSpectralRadius_mul_comm S (S * A), Matrix.mul_assoc]

/-- Spectral radius of the walk matrix of a zero-padded principal submatrix $A$ is bounded by the
operator norm of $D(A)^{-1/2} A D(A)^{-1/2}$. -/
theorem realMatrixSpectralRadius_normWalkMatrix_zeroPadSubmatrix_le_norm {α : Type*}
    [Fintype α] [DecidableEq α] (keep : Finset α) (M : Matrix α α ℝ) :
    realMatrixSpectralRadius (normWalkMatrix (zeroPadSubmatrix keep M)) ≤
      ‖Matrix.diagonal (fun u ↦
          if u ∈ keep then (Real.sqrt (rowL1Norm (zeroPadSubmatrix keep M) u))⁻¹ else 0) *
        zeroPadSubmatrix keep M *
        Matrix.diagonal (fun u ↦
          if u ∈ keep then (Real.sqrt (rowL1Norm (zeroPadSubmatrix keep M) u))⁻¹ else 0)‖ := by
  let A := zeroPadSubmatrix keep M
  have hdiag : (fun u ↦ if u ∈ keep then (Real.sqrt (rowL1Norm A u))⁻¹ else 0) =
      fun u ↦ (Real.sqrt (rowL1Norm A u))⁻¹ := by
    ext u; by_cases hu : u ∈ keep <;> simp [A, hu, rowL1Norm_def]
  rw [realMatrixSpectralRadius_normWalkMatrix_eq A, hdiag]
  exact realMatrixSpectralRadius_le_norm _

/-- Walk-matrix spectral radius comparison on a zero-padded submatrix $A$: if
$0 < m_u \le c\,\|A_u\|_1$ on `keep`, then
$\rho(D(A)^{-1} A) \le c\,\|D_m^{-1/2} A D_m^{-1/2}\|$. -/
theorem realMatrixSpectralRadius_normWalkMatrix_zeroPadSubmatrix_le {α : Type*}
    [Fintype α] [DecidableEq α] (keep : Finset α) (M : Matrix α α ℝ) {m : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hm : ∀ u ∈ keep, 0 < m u)
    (hmc : ∀ u ∈ keep, m u ≤ c * rowL1Norm (zeroPadSubmatrix keep M) u) :
    realMatrixSpectralRadius (normWalkMatrix (zeroPadSubmatrix keep M)) ≤
      c * ‖Matrix.diagonal (fun u ↦ if u ∈ keep then (Real.sqrt (m u))⁻¹ else 0) *
        zeroPadSubmatrix keep M *
        Matrix.diagonal (fun u ↦ if u ∈ keep then (Real.sqrt (m u))⁻¹ else 0)‖ := by
  let A := zeroPadSubmatrix keep M
  let D_inv := Matrix.diagonal fun u ↦ if u ∈ keep then (Real.sqrt (rowL1Norm A u))⁻¹ else 0
  let Dm_inv := Matrix.diagonal fun u ↦ if u ∈ keep then (Real.sqrt (m u))⁻¹ else 0
  let R := Matrix.diagonal fun u ↦ if u ∈ keep then Real.sqrt (m u / rowL1Norm A u) else 0
  have hRD : R * Dm_inv = D_inv := by
    ext u v
    by_cases huv : u = v
    · subst huv
      by_cases hu : u ∈ keep
      · have hmu : Real.sqrt (m u) ≠ 0 := (Real.sqrt_pos.mpr (hm u hu)).ne'
        simp only [R, Dm_inv, D_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, hu,
          ↓reduceIte, Real.sqrt_div (hm u hu).le]
        field_simp [hmu]
      · simp [R, Dm_inv, D_inv, hu]
    · simp [R, Dm_inv, D_inv, huv]
  have hDR : Dm_inv * R = D_inv :=
    (by ext u v; by_cases h : u = v <;> simp [Dm_inv, R, h, mul_comm] : Dm_inv * R = R * Dm_inv)
      |>.trans hRD
  have hfac : D_inv * A * D_inv = R * (Dm_inv * A * Dm_inv) * R := by
    calc D_inv * A * D_inv = (R * Dm_inv) * A * (Dm_inv * R) := by rw [hRD, hDR]
      _ = R * (Dm_inv * A * Dm_inv) * R := by simp only [Matrix.mul_assoc]
  have hR : ‖R‖ ≤ Real.sqrt c := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg c)).mpr fun u ↦ ?_
    by_cases hu : u ∈ keep
    · have hrow : 0 < rowL1Norm A u := by
        by_contra hle
        have h0 : rowL1Norm A u = 0 := le_antisymm (not_lt.mp hle) (rowL1Norm_nonneg A u)
        have hle0 : m u ≤ 0 := by simpa [A, h0] using hmc u hu
        linarith [hm u hu]
      simp only [hu, ↓reduceIte, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((div_le_iff₀ hrow).mpr (hmc u hu))
    · simp [hu, Real.sqrt_nonneg c]
  calc realMatrixSpectralRadius (normWalkMatrix A)
      ≤ ‖D_inv * A * D_inv‖ := realMatrixSpectralRadius_normWalkMatrix_zeroPadSubmatrix_le_norm _ _
    _ = ‖R * (Dm_inv * A * Dm_inv) * R‖ := by rw [hfac]
    _ ≤ ‖R‖ * ‖Dm_inv * A * Dm_inv‖ * ‖R‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ Real.sqrt c * ‖Dm_inv * A * Dm_inv‖ * Real.sqrt c := by gcongr
    _ = c * ‖Dm_inv * A * Dm_inv‖ := by rw [mul_right_comm, Real.mul_self_sqrt hc]

/-- If $\|M\| \le \rho_0 \min_u \|M_u\|_1$ with $\rho_0 \ge 0$, then
$\rho(D(M)^{-1} M) \le \rho_0$. -/
theorem realMatrixSpectralRadius_normWalkMatrix_le_of_minRowL1Norm {α : Type*}
    [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hM : ‖M‖ ≤ ρ₀ * minRowL1Norm M) :
    realMatrixSpectralRadius (normWalkMatrix M) ≤ ρ₀ := by
  by_cases hmin : 0 < minRowL1Norm M
  · let D_inv := Matrix.diagonal fun _ : α ↦ (Real.sqrt (minRowL1Norm M))⁻¹
    have hstep := realMatrixSpectralRadius_normWalkMatrix_zeroPadSubmatrix_le Finset.univ M
      zero_le_one (m := fun _ ↦ minRowL1Norm M) (fun _ _ ↦ hmin)
      (fun u _ ↦ by simpa using minRowL1Norm_le M u)
    simp only [zeroPadSubmatrix_univ, Finset.mem_univ, ↓reduceIte, one_mul] at hstep
    have hD : ‖D_inv‖ ≤ (Real.sqrt (minRowL1Norm M))⁻¹ := by
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦
        by rw [Real.norm_of_nonneg (by positivity)]
    calc realMatrixSpectralRadius (normWalkMatrix M)
        ≤ ‖D_inv * M * D_inv‖ := hstep
      _ ≤ ‖D_inv‖ * ‖M‖ * ‖D_inv‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (Real.sqrt (minRowL1Norm M))⁻¹ * ‖M‖ * (Real.sqrt (minRowL1Norm M))⁻¹ := by gcongr
      _ = ‖M‖ * (minRowL1Norm M)⁻¹ := by
          rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hmin.le, mul_comm]
      _ ≤ (ρ₀ * minRowL1Norm M) * (minRowL1Norm M)⁻¹ := by gcongr
      _ = ρ₀ := by field_simp [hmin.ne']
  · have h0 : minRowL1Norm M = 0 := le_antisymm (not_lt.mp hmin) (minRowL1Norm_nonneg M)
    have hM0 : M = 0 := norm_le_zero_iff.mp (hM.trans_eq (by rw [h0, mul_zero]))
    subst hM0; simpa using hρ₀

/-- Trace identity $\mathrm{tr}((S A S)^m) = \mathrm{tr}((S^2 A)^m)$ for symmetric diagonal
conjugation of powers $m \ge 1$. -/
theorem trace_symmDiag_pow_eq_trace_sqDiag_pow {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → ℝ) (A : Matrix α α ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ((Matrix.diagonal s * A * Matrix.diagonal s) ^ m).trace =
      ((Matrix.diagonal (fun u ↦ s u ^ 2) * A) ^ m).trace := by
  let S := Matrix.diagonal s
  let D := Matrix.diagonal fun u ↦ s u ^ 2
  have hSS : S * S = D := by ext u v; by_cases h : u = v <;> simp [S, D, h, sq]
  have hpow : ∀ k : ℕ, (S * A * S) ^ (k + 1) = S * A * (D * A) ^ k * S := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (S * A * S) ^ (k + 2) = (S * A * S) ^ (k + 1) * (S * A * S) := pow_succ _ _
        _ = (S * A * (D * A) ^ k * S) * (S * A * S) := by rw [ih]
        _ = S * A * (D * A) ^ k * (S * S) * A * S := by simp only [Matrix.mul_assoc]
        _ = S * A * ((D * A) ^ k * (D * A)) * S := by rw [hSS]; simp only [Matrix.mul_assoc]
        _ = S * A * (D * A) ^ (k + 1) * S := by rw [← pow_succ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  calc ((S * A * S) ^ (k + 1)).trace
      = ((S * (A * (D * A) ^ k)) * S).trace := by rw [hpow k]; simp only [Matrix.mul_assoc]
    _ = (S * (S * (A * (D * A) ^ k))).trace := Matrix.trace_mul_comm _ _
    _ = ((D * A) * (D * A) ^ k).trace := by
        rw [← Matrix.mul_assoc S S, hSS]; simp only [Matrix.mul_assoc]
    _ = ((D * A) ^ (k + 1)).trace := by rw [← pow_succ']

private lemma isHermitian_of_isSymm {α : Type*} {Γ : Matrix α α ℝ} (hΓ : Γ.IsSymm) :
    Γ.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrFun (congrFun hΓ i) j

private lemma trace_pow_eq_sum_eigenvalues_pow {α : Type*} [Fintype α] [DecidableEq α]
    {Γ : Matrix α α ℝ} (hΓ : Γ.IsSymm) (m : ℕ) :
    (Γ ^ m).trace = ∑ i : α, (isHermitian_of_isSymm hΓ).eigenvalues i ^ m := by
  let hH := isHermitian_of_isSymm hΓ
  let U := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  have hspec : Γ = Unitary.conjStarAlgAut ℝ (Matrix α α ℝ) U (Matrix.diagonal d) :=
    hH.spectral_theorem
  have hpow : Γ ^ m =
      Unitary.conjStarAlgAut ℝ (Matrix α α ℝ) U (Matrix.diagonal (d ^ m)) := by
    conv_lhs => rw [hspec]
    rw [← map_pow, Matrix.diagonal_pow]
  rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

/-- Even-power traces of real symmetric matrices are nonnegative. -/
theorem trace_pow_two_mul_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {Γ : Matrix α α ℝ} (hΓ : Γ.IsSymm) (r : ℕ) :
    0 ≤ (Γ ^ (2 * r)).trace := by
  rw [trace_pow_eq_sum_eigenvalues_pow hΓ (2 * r)]
  exact Finset.sum_nonneg fun i _ ↦ (even_two_mul r).pow_nonneg _

/-- Even-power trace bound $\|\Gamma\|^{2r} \le \mathrm{tr}(\Gamma^{2r})$ for symmetric matrices
and $r > 0$. -/
theorem norm_pow_two_mul_le_trace_pow {α : Type*} [Fintype α] [DecidableEq α]
    {Γ : Matrix α α ℝ} (hΓ : Γ.IsSymm) {r : ℕ} (hr : 0 < r) :
    ‖Γ‖ ^ (2 * r) ≤ (Γ ^ (2 * r)).trace := by
  by_cases hne : Nonempty α
  · have : Nonempty α := hne
    let hH := isHermitian_of_isSymm hΓ
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ |hH.eigenvalues i|) Finset.univ_nonempty
    have hnorm : ‖Γ‖ ≤ |hH.eigenvalues i₀| := by
      rw [hH.l2_opNorm_eq_norm_eigenvalues]
      exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
        simpa using hi₀ i (Finset.mem_univ i)
    calc ‖Γ‖ ^ (2 * r)
        ≤ |hH.eigenvalues i₀| ^ (2 * r) := pow_le_pow_left₀ (norm_nonneg _) hnorm _
      _ = hH.eigenvalues i₀ ^ (2 * r) := by rw [pow_mul, sq_abs, ← pow_mul]
      _ ≤ ∑ i : α, hH.eigenvalues i ^ (2 * r) :=
          Finset.single_le_sum (fun i _ ↦ (even_two_mul r).pow_nonneg _) (Finset.mem_univ i₀)
      _ = (Γ ^ (2 * r)).trace := (trace_pow_eq_sum_eigenvalues_pow hΓ (2 * r)).symm
  · have : IsEmpty α := not_nonempty_iff.mp hne
    have h0 : Γ = 0 := Subsingleton.elim _ _
    have hne0 : 2 * r ≠ 0 := by omega
    subst h0
    rw [norm_zero, zero_pow hne0, zero_pow hne0, Matrix.trace_zero]

end Papers.arxiv_2608_18048
