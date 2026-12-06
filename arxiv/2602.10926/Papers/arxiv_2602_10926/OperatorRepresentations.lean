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

public import Papers.arxiv_2602_10926.MultiIndexCalculus

import Mathlib.Data.Finsupp.Encodable

/-!
# Representations of Linear Operators on Multivariate Polynomials

This module formalizes Chapter 3 (*Representations of Linear Operators on Polynomials*) of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.10926».diffOpOfCoeffs`, `Papers.«arxiv-2602.10926».diffOpOfCoeffs_def`,
  `Papers.«arxiv-2602.10926».diffOpOfCoeffs_const_comp`,
  `Papers.«arxiv-2602.10926».diffOpOfCoeffs_const_comm`: differential operators associated to
  families of polynomial coefficients and Cauchy-product composition of constant-coefficient
  operators.
- `Papers.«arxiv-2602.10926».canonicalCoeffs`, `Papers.«arxiv-2602.10926».canonicalCoeffs_def`,
  `Papers.«arxiv-2602.10926».existsUnique_diffOpOfCoeffs`,
  `Papers.«arxiv-2602.10926».canonicalReprEquiv`: the canonical differential operator
  representation of every linear operator on $\mathbb{R}[x_1,\dots,x_n]$.
- `Papers.«arxiv-2602.10926».preserves_totalDegree_iff`,
  `Papers.«arxiv-2602.10926».exists_tensor_repr`: degree-preserving operator characterization and
  functional-polynomial tensor representation.
- `Papers.«arxiv-2602.10926».IsDiagonalOp`, `Papers.«arxiv-2602.10926».diagonalSeq`,
  `Papers.«arxiv-2602.10926».diagonalOp`, `Papers.«arxiv-2602.10926».diagonalDiffCoeff`,
  `Papers.«arxiv-2602.10926».isDiagonalOp_iff_existsUnique_diffOp`,
  `Papers.«arxiv-2602.10926».diagonalSeq_eq_sum_multiChoose`,
  `Papers.«arxiv-2602.10926».diagonalDiffCoeff_eq_sum_multiChoose`: diagonal operators and their
  binomial differential representation.
- `Papers.«arxiv-2602.10926».evalZeroOp`, `Papers.«arxiv-2602.10926».isDiagonalOp_evalZeroOp`,
  `Papers.«arxiv-2602.10926».evalZeroOp_eq_diffOpOfCoeffs`,
  `Papers.«arxiv-2602.10926».isDiagonalOp_id`, `Papers.«arxiv-2602.10926».id_eq_diffOpOfCoeffs`:
  diagonal operator examples (evaluation at zero and identity).

## Source correspondence

Corresponds to Chapter 3 of `arXiv:2602.10926v1`:
- Theorem 29 (Eq. (14)):
  `existsUnique_diffOpOfCoeffs`, `canonicalCoeffs`, `canonicalReprEquiv`.
- Proposition (degree-preserving characterization, lines 1519–1532):
  `preserves_totalDegree_iff`.
- Proposition (Eq. (15), lines 1554–1571):
  `exists_tensor_repr`.
- Section 3.2 Definition (diagonal operator, lines 1604–1616):
  `IsDiagonalOp`, `diagonalSeq`, `diagonalOp`.
- Theorem 33 (Eq. (16), Eq. (17)):
  `isDiagonalOp_iff_existsUnique_diffOp`, `diagonalSeq_eq_sum_multiChoose`,
  `diagonalDiffCoeff_eq_sum_multiChoose`.
- Examples (evaluation at `0` and identity, lines 1695–1728):
  `evalZeroOp`, `isDiagonalOp_evalZeroOp`, `evalZeroOp_eq_diffOpOfCoeffs`,
  `isDiagonalOp_id`, `id_eq_diffOpOfCoeffs`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_10926

open MvPolynomial

/-! ### 1. Differential Operators from Coefficient Families -/

section DiffOpOfCoeffs

variable {R : Type*} [CommSemiring R] {n : ℕ}

private lemma sum_diffOpOfCoeffs_eq_of_le (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R)
    (p : MvPolynomial (Fin n) R) {d : ℕ} (hd : p.totalDegree ≤ d) :
    (∑ α ∈ multiIndexLe n p.totalDegree, q α * iterPDeriv α p) =
      ∑ α ∈ multiIndexLe n d, q α * iterPDeriv α p := by
  refine Finset.sum_subset (multiIndexLe_mono hd) fun α _ hα ↦ ?_
  rw [mem_multiIndexLe, not_le] at hα
  rw [iterPDeriv_eq_zero_of_totalDegree_lt hα, mul_zero]

/-- The linear differential operator $p \mapsto \sum_{\alpha} q_\alpha \cdot \partial^\alpha p$
associated to a family of polynomial coefficients `q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def diffOpOfCoeffs (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun p := ∑ α ∈ multiIndexLe n p.totalDegree, q α * iterPDeriv α p
  map_add' p₁ p₂ := by
    let d := max p₁.totalDegree p₂.totalDegree
    have h12 : (p₁ + p₂).totalDegree ≤ d :=
      (totalDegree_add p₁ p₂).trans le_rfl
    rw [sum_diffOpOfCoeffs_eq_of_le q (p₁ + p₂) h12,
      sum_diffOpOfCoeffs_eq_of_le q p₁ (le_max_left _ _),
      sum_diffOpOfCoeffs_eq_of_le q p₂ (le_max_right _ _), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_add, mul_add]
  map_smul' r p := by
    rw [sum_diffOpOfCoeffs_eq_of_le q (r • p) (totalDegree_smul_le r p),
      RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, mul_smul_comm]

/-- Definitional formula for `diffOpOfCoeffs`. -/
theorem diffOpOfCoeffs_def (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R)
    (p : MvPolynomial (Fin n) R) :
    diffOpOfCoeffs q p = ∑ α ∈ multiIndexLe n p.totalDegree, q α * iterPDeriv α p := by rfl

/-- Application formula for `diffOpOfCoeffs`. -/
theorem diffOpOfCoeffs_apply (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R)
    (p : MvPolynomial (Fin n) R) :
    diffOpOfCoeffs q p = ∑ α ∈ multiIndexLe n p.totalDegree, q α * iterPDeriv α p := by rfl

/-- Evaluating `diffOpOfCoeffs q p` as a sum over `multiIndexLe n d` for any `d ≥ p.totalDegree`. -/
theorem diffOpOfCoeffs_eq_sum_le (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R)
    (p : MvPolynomial (Fin n) R) {d : ℕ} (hd : p.totalDegree ≤ d) :
    diffOpOfCoeffs q p = ∑ α ∈ multiIndexLe n d, q α * iterPDeriv α p :=
  sum_diffOpOfCoeffs_eq_of_le q p hd

@[simp, grind =]
theorem diffOpOfCoeffs_zero :
    diffOpOfCoeffs (0 : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) = 0 := by
  refine LinearMap.ext fun p ↦ ?_
  simp [diffOpOfCoeffs_apply]

@[simp, grind =]
theorem diffOpOfCoeffs_add (q₁ q₂ : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) :
    diffOpOfCoeffs (q₁ + q₂) = diffOpOfCoeffs q₁ + diffOpOfCoeffs q₂ := by
  refine LinearMap.ext fun p ↦ ?_
  simp [diffOpOfCoeffs_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem diffOpOfCoeffs_smul (r : R) (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R) :
    diffOpOfCoeffs (r • q) = r • diffOpOfCoeffs q := by
  refine LinearMap.ext fun p ↦ ?_
  simp [diffOpOfCoeffs_apply, Finset.smul_sum]

@[simp, grind =]
theorem diffOpOfCoeffs_single [DecidableEq (Fin n →₀ ℕ)]
    (α : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) R) (p : MvPolynomial (Fin n) R) :
    diffOpOfCoeffs (Pi.single α f) p = f * iterPDeriv α p := by
  rw [diffOpOfCoeffs_eq_sum_le _ p (le_max_left p.totalDegree (multiDeg α))]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    simp [Pi.single_eq_of_ne hβα]
  · intro hα
    exact absurd (mem_multiIndexLe.mpr (le_max_right _ _)) hα

/-- Evaluating `diffOpOfCoeffs q` on a monomial `monomial β 1` reduces to a sum over `Iic β`. -/
theorem diffOpOfCoeffs_monomial_one (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R)
    (β : Fin n →₀ ℕ) :
    diffOpOfCoeffs q (monomial β (1 : R)) =
      ∑ α ∈ Finset.Iic β, q α * iterPDeriv α (monomial β 1) := by
  have hdeg : (monomial β (1 : R)).totalDegree ≤ multiDeg β :=
    totalDegree_monomial_le β 1
  rw [diffOpOfCoeffs_eq_sum_le q _ hdeg]
  symm
  refine Finset.sum_subset (Iic_subset_multiIndexLe le_rfl) fun α _ hα ↦ ?_
  rw [Finset.mem_Iic] at hα
  rw [iterPDeriv_monomial_of_not_le hα, mul_zero]

/-- Composition of two constant-coefficient differential operators corresponds to the multi-index
Cauchy product of their scalar coefficient families. -/
theorem diffOpOfCoeffs_const_comp (c₁ c₂ : (Fin n →₀ ℕ) → R) :
    (diffOpOfCoeffs (fun α ↦ C (c₁ α))).comp (diffOpOfCoeffs (fun α ↦ C (c₂ α))) =
      diffOpOfCoeffs (fun γ ↦
        C (∑ α ∈ Finset.Iic γ, c₁ α * c₂ (γ - α))) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [LinearMap.comp_apply]
  set d := p.totalDegree
  have hdeg2 : (diffOpOfCoeffs (fun α ↦ C (c₂ α)) p).totalDegree ≤ d := by
    rw [diffOpOfCoeffs_apply]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β _ ↦ ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_iterPDeriv_le β p).trans (Nat.sub_le _ _)
  rw [diffOpOfCoeffs_eq_sum_le _ _ hdeg2, diffOpOfCoeffs_eq_sum_le _ p le_rfl,
    diffOpOfCoeffs_eq_sum_le _ p le_rfl]
  simp_rw [map_sum, Finset.mul_sum]
  have hC : ∀ (α β : Fin n →₀ ℕ),
      C (c₁ α) * iterPDeriv α (C (c₂ β) * iterPDeriv β p) =
        C (c₁ α * c₂ β) * iterPDeriv (α + β) p := fun α β ↦ by
    have hsmul : C (c₂ β) * iterPDeriv β p = c₂ β • iterPDeriv β p :=
      (smul_eq_C_mul _ _).symm
    rw [hsmul, map_smul, smul_eq_C_mul, ← mul_assoc, ← map_mul, iterPDeriv_add]
  simp_rw [hC]
  have hfilter :
      (∑ α ∈ multiIndexLe n d, ∑ β ∈ multiIndexLe n d,
          C (c₁ α * c₂ β) * iterPDeriv (α + β) p) =
        ∑ y ∈ (multiIndexLe n d ×ˢ multiIndexLe n d).filter
            (fun y ↦ multiDeg (y.1 + y.2) ≤ d),
          C (c₁ y.1 * c₂ y.2) * iterPDeriv (y.1 + y.2) p := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hyf ↦ ?_
    rw [Finset.mem_filter] at hyf
    have hlt : d < multiDeg (y.1 + y.2) := lt_of_not_ge fun hle ↦ hyf ⟨hy, hle⟩
    rw [iterPDeriv_eq_zero_of_totalDegree_lt hlt, mul_zero]
  rw [hfilter]
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, mem_multiIndexLe, Finset.mem_Iic] at hx
    simp only [Finset.mem_filter, Finset.mem_product, mem_multiIndexLe]
    refine ⟨⟨(multiDeg_le_of_le hx.2).trans hx.1,
      (multiDeg_le_of_le tsub_le_self).trans hx.1⟩, ?_⟩
    rw [add_tsub_cancel_of_le hx.2]
    exact hx.1
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_sigma, Finset.mem_Iic] at hx₁ hx₂
    have h2 : x₁.2 = x₂.2 := congrArg Prod.fst h
    have hsub : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd h
    have h1 : x₁.1 = x₂.1 := by
      have := congrArg (· + x₁.2) hsub
      rw [tsub_add_cancel_of_le hx₁.2, h2, tsub_add_cancel_of_le hx₂.2] at this
      exact this
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_product, mem_multiIndexLe] at hy
    refine ⟨⟨y.1 + y.2, y.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, mem_multiIndexLe, Finset.mem_Iic]
      exact ⟨hy.2, le_self_add⟩
    · exact Prod.ext rfl (add_tsub_cancel_left y.1 y.2)
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Iic] at hx
    rw [add_tsub_cancel_of_le hx.2]

/-- Any two constant-coefficient differential operators commute. -/
theorem diffOpOfCoeffs_const_comm (c₁ c₂ : (Fin n →₀ ℕ) → R) :
    (diffOpOfCoeffs (fun α ↦ C (c₁ α))).comp (diffOpOfCoeffs (fun α ↦ C (c₂ α))) =
      (diffOpOfCoeffs (fun α ↦ C (c₂ α))).comp (diffOpOfCoeffs (fun α ↦ C (c₁ α))) := by
  rw [diffOpOfCoeffs_const_comp, diffOpOfCoeffs_const_comp]
  congr 1
  funext γ
  congr 1
  refine Finset.sum_bij (fun α _ ↦ γ - α) ?_ ?_ ?_ ?_
  · intro α _
    exact Finset.mem_Iic.mpr tsub_le_self
  · intro α₁ hα₁ α₂ hα₂ h
    have h1 := Finset.mem_Iic.mp hα₁
    have h2 := Finset.mem_Iic.mp hα₂
    ext i
    have hi := DFunLike.congr_fun h i
    simp only [Finsupp.tsub_apply] at hi
    have h1i := h1 i
    have h2i := h2 i
    omega
  · intro β hβ
    have hle := Finset.mem_Iic.mp hβ
    refine ⟨γ - β, Finset.mem_Iic.mpr tsub_le_self, ?_⟩
    ext i
    have hi := hle i
    simp only [Finsupp.tsub_apply]
    omega
  · intro α hα
    have hle := Finset.mem_Iic.mp hα
    have hsub : γ - (γ - α) = α := by
      ext i
      have hi := hle i
      simp only [Finsupp.tsub_apply]
      omega
    rw [hsub, mul_comm]

end DiffOpOfCoeffs

/-! ### 2. Canonical Representation Theorem -/

section CanonicalRepresentation

variable {n : ℕ}

/-- Recursive construction of the canonical differential operator coefficients `q_α` of a linear
operator $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$, defined by well-founded
recursion on `multiDeg α`:
$$q_\alpha = \frac{1}{\alpha!} \left(T x^\alpha - \sum_{\beta < \alpha} q_\beta \cdot
\partial^\beta x^\alpha\right).$$ -/
@[nolint defsWithUnderscore]
noncomputable def canonicalCoeffs
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) : MvPolynomial (Fin n) ℝ :=
  ((multiFactorial α : ℝ)⁻¹) •
    (T (monomial α 1) -
      (Finset.Iio α).attach.sum fun β ↦
        canonicalCoeffs T β.1 * iterPDeriv β.1 (monomial α 1))
termination_by multiDeg α
decreasing_by
  exact multiDeg_lt_of_lt (Finset.mem_Iio.mp β.2)

/-- Definitional recursive formula for `canonicalCoeffs`. -/
theorem canonicalCoeffs_def (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) :
    canonicalCoeffs T α =
      ((multiFactorial α : ℝ)⁻¹) •
        (T (monomial α 1) -
          ∑ β ∈ Finset.Iio α, canonicalCoeffs T β * iterPDeriv β (monomial α 1)) := by
  rw [canonicalCoeffs]
  congr 2
  exact Finset.sum_attach (Finset.Iio α)
    (fun β ↦ canonicalCoeffs T β * iterPDeriv β (monomial α 1))

/-- Recursive defining equation for `canonicalCoeffs`. -/
theorem canonicalCoeffs_eq (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) :
    canonicalCoeffs T α =
      ((multiFactorial α : ℝ)⁻¹) •
        (T (monomial α 1) -
          ∑ β ∈ Finset.Iio α, canonicalCoeffs T β * iterPDeriv β (monomial α 1)) :=
  canonicalCoeffs_def T α

/-- `diffOpOfCoeffs (canonicalCoeffs T)` reproduces `T` on all polynomials. -/
@[simp, grind =]
theorem diffOpOfCoeffs_canonicalCoeffs
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    diffOpOfCoeffs (canonicalCoeffs T) = T := by
  refine linearMap_ext_monomial_one fun α ↦ ?_
  rw [diffOpOfCoeffs_monomial_one]
  have hsplit : Finset.Iic α = insert α (Finset.Iio α) := by
    ext β
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt]
  have hnotmem : α ∉ Finset.Iio α := by simp
  rw [hsplit, Finset.sum_insert hnotmem, iterPDeriv_monomial_one_self,
    canonicalCoeffs_eq T α]
  have hne : (multiFactorial α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  rw [mul_comm _ (C _), ← smul_eq_C_mul, smul_smul, mul_inv_cancel₀ hne, one_smul,
    sub_add_cancel]

/-- Uniqueness of the coefficient family in `diffOpOfCoeffs`: `canonicalCoeffs` is left-inverse to
`diffOpOfCoeffs`. -/
@[simp, grind =]
theorem canonicalCoeffs_diffOpOfCoeffs (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    canonicalCoeffs (diffOpOfCoeffs q) = q := by
  funext α
  suffices h : ∀ d (β : Fin n →₀ ℕ), multiDeg β ≤ d →
      canonicalCoeffs (diffOpOfCoeffs q) β = q β from h (multiDeg α) α le_rfl
  intro d
  induction d with
  | zero =>
    intro β hβ
    have h0 : β = 0 := (multiDeg_eq_zero_iff β).mp (Nat.eq_zero_of_le_zero hβ)
    subst h0
    rw [canonicalCoeffs_eq, diffOpOfCoeffs_monomial_one]
    have hIic : Finset.Iic (0 : Fin n →₀ ℕ) = {0} := by
      ext γ; simp
    have hIio : Finset.Iio (0 : Fin n →₀ ℕ) = ∅ := by
      ext γ; simp
    rw [hIic, hIio]
    simp
  | succ d ih =>
    intro β hβ
    rw [canonicalCoeffs_eq, diffOpOfCoeffs_monomial_one]
    have hsplit : Finset.Iic β = insert β (Finset.Iio β) := by
      ext γ
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt]
    have hnotmem : β ∉ Finset.Iio β := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hsum :
        (∑ γ ∈ Finset.Iio β, canonicalCoeffs (diffOpOfCoeffs q) γ * iterPDeriv γ (monomial β 1)) =
          ∑ γ ∈ Finset.Iio β, q γ * iterPDeriv γ (monomial β 1) := by
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hlt : multiDeg γ < multiDeg β := multiDeg_lt_of_lt (Finset.mem_Iio.mp hγ)
      rw [ih γ (by omega)]
    rw [hsum, add_sub_cancel_right, iterPDeriv_monomial_one_self]
    have hne : (multiFactorial β : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multiFactorial_ne_zero β)
    rw [mul_comm, ← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **Canonical Representation Theorem**: every linear operator
$T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ admits a unique representation
$T = \sum_{\alpha \in \mathbb{N}_0^n} q_\alpha \cdot \partial^\alpha$ with polynomial
coefficients $q_\alpha \in \mathbb{R}[x_1,\dots,x_n]$. -/
theorem existsUnique_diffOpOfCoeffs
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    ∃! q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ, T = diffOpOfCoeffs q := by
  refine ⟨canonicalCoeffs T, (diffOpOfCoeffs_canonicalCoeffs T).symm, ?_⟩
  intro q hq
  rw [hq, canonicalCoeffs_diffOpOfCoeffs]

/-- The linear equivalence between linear operators on $\mathbb{R}[x_1,\dots,x_n]$ and their
canonical differential operator coefficient families. -/
@[nolint defsWithUnderscore]
noncomputable def canonicalReprEquiv (n : ℕ) :
    (MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) ≃ₗ[ℝ]
      ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) where
  toFun := canonicalCoeffs
  map_add' T₁ T₂ := by
    have h := canonicalCoeffs_diffOpOfCoeffs (canonicalCoeffs T₁ + canonicalCoeffs T₂)
    rw [diffOpOfCoeffs_add, diffOpOfCoeffs_canonicalCoeffs,
      diffOpOfCoeffs_canonicalCoeffs] at h
    exact h
  map_smul' r T := by
    have h := canonicalCoeffs_diffOpOfCoeffs (r • canonicalCoeffs T)
    rw [diffOpOfCoeffs_smul, diffOpOfCoeffs_canonicalCoeffs] at h
    exact h
  invFun := diffOpOfCoeffs
  left_inv := diffOpOfCoeffs_canonicalCoeffs
  right_inv := canonicalCoeffs_diffOpOfCoeffs

/-- Definitional action of `canonicalReprEquiv`. -/
theorem canonicalReprEquiv_def
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    canonicalReprEquiv n T = canonicalCoeffs T := by rfl

@[simp, grind =]
theorem canonicalReprEquiv_apply
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    canonicalReprEquiv n T = canonicalCoeffs T := by rfl

@[simp, grind =]
theorem canonicalReprEquiv_symm_apply (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    (canonicalReprEquiv n).symm q = diffOpOfCoeffs q := by rfl

@[simp, grind =]
theorem canonicalCoeffs_zero_idx
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    canonicalCoeffs T 0 = T 1 := by
  rw [canonicalCoeffs_eq]
  have hIio : Finset.Iio (0 : Fin n →₀ ℕ) = ∅ := by
    ext γ; simp
  rw [hIio]
  simp [monomial_zero']

@[simp, grind =]
theorem canonicalCoeffs_id (α : Fin n →₀ ℕ) :
    canonicalCoeffs (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) α =
      if α = 0 then 1 else 0 := by
  let q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ := fun β ↦ if β = 0 then 1 else 0
  have hdiff : diffOpOfCoeffs q = LinearMap.id := by
    refine LinearMap.ext fun p ↦ ?_
    rw [diffOpOfCoeffs_apply, LinearMap.id_apply, Finset.sum_eq_single 0]
    · simp [q]
    · intro β _ hβ
      simp [q, hβ]
    · intro h0
      exact absurd (mem_multiIndexLe.mpr (by simp)) h0
  have h := congrFun (canonicalCoeffs_diffOpOfCoeffs q) α
  rwa [hdiff] at h

end CanonicalRepresentation

/-! ### 3. Degree-Preserving Characterization and Tensor Representation -/

section DegreePreservingAndTensor

variable {n : ℕ}

/-- **Degree-Preserving Operator Characterization**: a linear operator
$T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ preserves every bounded-degree
subspace ($\deg(Tp) \le d$ whenever $\deg p \le d$) if and only if its canonical coefficients
satisfy $\deg q_\alpha \le |\alpha|$ for all $\alpha \in \mathbb{N}_0^n$. -/
theorem preserves_totalDegree_iff
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    (∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ), p.totalDegree ≤ d → (T p).totalDegree ≤ d) ↔
      (∀ α : Fin n →₀ ℕ, (canonicalCoeffs T α).totalDegree ≤ multiDeg α) := by
  constructor
  · intro hpres α
    suffices h : ∀ d (β : Fin n →₀ ℕ), multiDeg β ≤ d →
        (canonicalCoeffs T β).totalDegree ≤ multiDeg β from h (multiDeg α) α le_rfl
    intro d
    induction d with
    | zero =>
      intro β hβ
      have h0 : β = 0 := (multiDeg_eq_zero_iff β).mp (Nat.eq_zero_of_le_zero hβ)
      subst h0
      rw [canonicalCoeffs_zero_idx, multiDeg_zero]
      exact hpres 0 1 (by simp)
    | succ d ih =>
      intro β hβ
      rw [canonicalCoeffs_eq]
      refine (totalDegree_smul_le _ _).trans ?_
      rw [sub_eq_add_neg]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact hpres (multiDeg β) (monomial β 1) (totalDegree_monomial_le β 1)
      · have hneg : ∀ f : MvPolynomial (Fin n) ℝ, (-f).totalDegree ≤ f.totalDegree := fun f ↦ by
          rw [show -f = (-1 : ℝ) • f by simp]
          exact totalDegree_smul_le (-1 : ℝ) f
        refine (hneg _).trans ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun γ hγ ↦ ?_))
        have hlt : multiDeg γ < multiDeg β := multiDeg_lt_of_lt (Finset.mem_Iio.mp hγ)
        have hqγ : (canonicalCoeffs T γ).totalDegree ≤ multiDeg γ := ih γ (by omega)
        have hder : (iterPDeriv γ (monomial β (1 : ℝ))).totalDegree ≤
            multiDeg β - multiDeg γ := by
          refine (totalDegree_iterPDeriv_le γ (monomial β 1)).trans ?_
          exact Nat.sub_le_sub_right (totalDegree_monomial_le β 1) (multiDeg γ)
        refine (totalDegree_mul _ _).trans ?_
        omega
  · intro hdeg d p hp
    rw [← diffOpOfCoeffs_canonicalCoeffs T, diffOpOfCoeffs_apply]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_)
    have hαle : multiDeg α ≤ p.totalDegree := mem_multiIndexLe.mp hα
    have hqα : (canonicalCoeffs T α).totalDegree ≤ multiDeg α := hdeg α
    have hder : (iterPDeriv α p).totalDegree ≤ p.totalDegree - multiDeg α :=
      totalDegree_iterPDeriv_le α p
    refine (totalDegree_mul _ _).trans ?_
    omega

/-- **Functional-Polynomial Tensor Representation**: every linear operator
$T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ admits a countable sequence of linear
functionals $l_i : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}$ and polynomials $p_i$ such that
for every $f$, only finitely many terms $l_i(f) p_i$ are nonzero and
$Tf = \sum_{i=0}^\infty l_i(f) p_i$. -/
theorem exists_tensor_repr (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    ∃ (l : ℕ → MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (p : ℕ → MvPolynomial (Fin n) ℝ),
      ∀ f : MvPolynomial (Fin n) ℝ,
        Function.HasFiniteSupport (fun i ↦ l i f • p i) ∧
        T f = ∑ᶠ i : ℕ, l i f • p i := by
  let enc : (Fin n →₀ ℕ) ↪ ℕ :=
    ⟨Encodable.encode, Encodable.encode_injective⟩
  let l : ℕ → MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ := fun i ↦
    match Encodable.decode₂ (Fin n →₀ ℕ) i with
    | some α => (lcoeff ℝ α).comp T
    | none => 0
  let p : ℕ → MvPolynomial (Fin n) ℝ := fun i ↦
    match Encodable.decode₂ (Fin n →₀ ℕ) i with
    | some α => monomial α 1
    | none => 0
  refine ⟨l, p, fun f ↦ ?_⟩
  let s : Finset ℕ := (T f).support.map enc
  have hsub : Function.support (fun i ↦ l i f • p i) ⊆ (s : Set ℕ) := by
    intro i hi
    rw [Function.mem_support] at hi
    cases hdec : Encodable.decode₂ (Fin n →₀ ℕ) i with
    | none =>
      simp [l, p, hdec] at hi
    | some α =>
      have henc : enc α = i := Encodable.decode₂_eq_some.mp hdec
      have hcoeff : (T f).coeff α ≠ 0 := by
        intro hc
        apply hi
        simp [l, p, hdec, hc]
      rw [Finset.mem_coe, Finset.mem_map]
      exact ⟨α, mem_support_iff.mpr hcoeff, henc⟩
  refine ⟨s.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_map]
  have hsum :
      (∑ α ∈ (T f).support, l (enc α) f • p (enc α)) =
        ∑ α ∈ (T f).support, monomial α ((T f).coeff α) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [l, p, enc, smul_monomial]
  rw [hsum, ← as_sum (T f)]

end DegreePreservingAndTensor

/-! ### 4. Diagonal Operators and Their Differential Representation -/

section DiagonalOperators

variable {n : ℕ}

/-- A linear operator $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ is *diagonal*
if every monomial $x^\alpha$ is an eigenvector of $T$, i.e., $T x^\alpha = t_\alpha x^\alpha$ for
some scalar $t_\alpha \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsDiagonalOp (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ α : Fin n →₀ ℕ, ∃ t : ℝ, T (monomial α 1) = t • monomial α 1

/-- Definitional expansion of `IsDiagonalOp`. -/
theorem isDiagonalOp_def (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsDiagonalOp T = ∀ α : Fin n →₀ ℕ, ∃ t : ℝ, T (monomial α 1) = t • monomial α 1 := by rfl

@[simp, grind =]
theorem isDiagonalOp_iff (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsDiagonalOp T ↔ ∀ α : Fin n →₀ ℕ, ∃ t : ℝ, T (monomial α 1) = t • monomial α 1 :=
      by exact Iff.rfl

/-- The diagonal sequence $t_\alpha = [x^\alpha](T x^\alpha)$ of a linear operator $T$. -/
@[nolint defsWithUnderscore]
noncomputable def diagonalSeq (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) : ℝ :=
  (T (monomial α 1)).coeff α

/-- Definitional expansion of `diagonalSeq`. -/
theorem diagonalSeq_def (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) :
    diagonalSeq T α = (T (monomial α 1)).coeff α := by rfl

/-- On a diagonal operator $T$, $T x^\alpha = (\mathrm{diagonalSeq}\,T\,\alpha) \cdot x^\alpha$. -/
theorem IsDiagonalOp.apply_monomial_one
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT : IsDiagonalOp T) (α : Fin n →₀ ℕ) :
    T (monomial α 1) = diagonalSeq T α • monomial α 1 := by
  obtain ⟨t, ht⟩ := hT α
  have hcoeff : diagonalSeq T α = t := by
    rw [diagonalSeq_def, ht, coeff_smul, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
  rw [hcoeff, ht]

/-- On a diagonal operator $T$,
$T(a x^\alpha) = (\mathrm{diagonalSeq}\,T\,\alpha \cdot a) x^\alpha$. -/
theorem IsDiagonalOp.apply_monomial
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT : IsDiagonalOp T) (α : Fin n →₀ ℕ) (a : ℝ) :
    T (monomial α a) = monomial α (diagonalSeq T α * a) := by
  have hsmul : monomial α a = a • monomial α (1 : ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, hT.apply_monomial_one, smul_smul, smul_monomial, smul_eq_mul, mul_one,
    mul_comm]

/-- The diagonal linear operator associated to a scalar sequence
$t : \mathbb{N}_0^n \to \mathbb{R}$, sending $a x^\alpha$ to $(t_\alpha a) x^\alpha$. -/
@[nolint defsWithUnderscore]
noncomputable def diagonalOp (t : (Fin n →₀ ℕ) → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  Finsupp.lsum ℝ (fun α ↦ LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (t α • monomial α (1 : ℝ))) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

/-- Definitional formula for `diagonalOp`. -/
theorem diagonalOp_def (t : (Fin n →₀ ℕ) → ℝ) :
    diagonalOp t =
      Finsupp.lsum ℝ (fun α ↦ LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
          (t α • monomial α (1 : ℝ))) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap :=
  by rfl

/-- Definitional expansion of `diagonalOp` on a monomial. -/
@[simp, grind =]
theorem diagonalOp_monomial (t : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) (a : ℝ) :
    diagonalOp t (monomial α a) = monomial α (t α * a) := by
  simp [diagonalOp, smul_monomial, mul_comm]

/-- Action of `diagonalOp t` on the unit monomial `monomial α 1`. -/
@[grind =]
theorem diagonalOp_monomial_one (t : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) :
    diagonalOp t (monomial α 1) = t α • monomial α 1 := by
  rw [diagonalOp_monomial, smul_monomial, smul_eq_mul, mul_one]

@[simp, grind =]
theorem coeff_diagonalOp (t : (Fin n →₀ ℕ) → ℝ) (p : MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) :
    (diagonalOp t p).coeff α = t α * p.coeff α := by
  induction p using MvPolynomial.induction_on' with
  | monomial β a =>
    rw [diagonalOp_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]

/-- Every `diagonalOp t` is a diagonal operator. -/
theorem isDiagonalOp_diagonalOp (t : (Fin n →₀ ℕ) → ℝ) : IsDiagonalOp (diagonalOp t) :=
  fun α ↦ ⟨t α, diagonalOp_monomial_one t α⟩

@[simp, grind =]
theorem diagonalSeq_diagonalOp (t : (Fin n →₀ ℕ) → ℝ) :
    diagonalSeq (diagonalOp t) = t := by
  funext α
  rw [diagonalSeq_def, coeff_diagonalOp, coeff_monomial, ite_eq_left rfl, mul_one]

/-- A diagonal operator is uniquely reconstructed from its `diagonalSeq`. -/
theorem IsDiagonalOp.diagonalOp_diagonalSeq
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ} (hT : IsDiagonalOp T) :
    diagonalOp (diagonalSeq T) = T :=
  linearMap_ext_monomial_one fun α ↦ by
    rw [diagonalOp_monomial_one, hT.apply_monomial_one]

/-- The differential-representation coefficient sequence $c_\alpha$ of a diagonal sequence $t$:
$c_\alpha = \sum_{\beta \le \alpha} (-1)^{|\alpha| - |\beta|} \binom{\alpha}{\beta} t_\beta$. -/
@[nolint defsWithUnderscore]
noncomputable def diagonalDiffCoeff (t : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) : ℝ :=
  ∑ β ∈ Finset.Iic α, (-1 : ℝ) ^ (multiDeg α - multiDeg β) * (multiChoose α β : ℝ) * t β

/-- Definitional expansion of `diagonalDiffCoeff`. -/
theorem diagonalDiffCoeff_def (t : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) :
    diagonalDiffCoeff t α =
      ∑ β ∈ Finset.Iic α, (-1 : ℝ) ^ (multiDeg α - multiDeg β) * (multiChoose α β : ℝ) * t β :=
  by rfl

/-- Action of a diagonal-form differential operator
$\sum_\alpha \frac{c_\alpha}{\alpha!} x^\alpha \partial^\alpha$ on a monomial $x^\beta$. -/
theorem diffOpOfCoeffs_diagonal_monomial_one (c : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) :
    diffOpOfCoeffs (fun β ↦ (c β / (multiFactorial β : ℝ)) • monomial β (1 : ℝ))
        (monomial α (1 : ℝ)) =
      (∑ β ∈ Finset.Iic α, (multiChoose α β : ℝ) * c β) • monomial α 1 := by
  rw [diffOpOfCoeffs_monomial_one, Finset.sum_smul]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hβα : β ≤ α := Finset.mem_Iic.mp hβ
  rw [iterPDeriv_monomial, ite_eq_left hβα, smul_mul_assoc, monomial_mul_monomial, one_mul,
    mul_one, add_tsub_cancel_of_le hβα, Nat.cast_mul, smul_monomial, smul_eq_mul, smul_monomial,
    smul_eq_mul, mul_one]
  congr 1
  have hne : (multiFactorial β : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_ne_zero β)
  rw [mul_comm (multiChoose α β : ℝ), ← mul_assoc, div_mul_cancel₀ _ hne, mul_comm]

/-- **Diagonal Operator Representation Theorem**: a linear operator $T$ on
$\mathbb{R}[x_1,\dots,x_n]$ is diagonal if and only if there exists a unique real sequence
$c : \mathbb{N}_0^n \to \mathbb{R}$ such that
$T = \sum_{\alpha \in \mathbb{N}_0^n} \frac{c_\alpha}{\alpha!} x^\alpha \partial^\alpha$. -/
theorem isDiagonalOp_iff_existsUnique_diffOp
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsDiagonalOp T ↔
      ∃! c : (Fin n →₀ ℕ) → ℝ,
        T = diffOpOfCoeffs (fun α ↦ (c α / (multiFactorial α : ℝ)) • monomial α (1 : ℝ)) := by
  constructor
  · intro hT
    let c := diagonalDiffCoeff (diagonalSeq T)
    have hTeq :
        T = diffOpOfCoeffs (fun α ↦ (c α / (multiFactorial α : ℝ)) • monomial α (1 : ℝ)) := by
      refine linearMap_ext_monomial_one fun α ↦ ?_
      rw [hT.apply_monomial_one, diffOpOfCoeffs_diagonal_monomial_one]
      have hinv := multiChoose_inversion_symm (t := diagonalSeq T) (c := c) (fun _ ↦ rfl) α
      rw [← hinv]
    refine ⟨c, hTeq, ?_⟩
    intro c' hc'
    have hcanon :
        (fun α ↦ (c' α / (multiFactorial α : ℝ)) • monomial α (1 : ℝ)) =
          (fun α ↦ (c α / (multiFactorial α : ℝ)) • monomial α (1 : ℝ)) := by
      have h1 := canonicalCoeffs_diffOpOfCoeffs
        (fun α ↦ (c' α / (multiFactorial α : ℝ)) • monomial α (1 : ℝ))
      have h2 := canonicalCoeffs_diffOpOfCoeffs
        (fun α ↦ (c α / (multiFactorial α : ℝ)) • monomial α (1 : ℝ))
      rw [← hc', hTeq] at h1
      rw [← h1, h2]
    funext α
    have hα := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff α) (congrFun hcanon α)
    simp only [coeff_smul, coeff_monomial, ↓reduceIte, smul_eq_mul, mul_one] at hα
    have hne : (multiFactorial α : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
    exact (div_left_inj₀ hne).mp hα
  · rintro ⟨c, hT, -⟩
    intro α
    refine ⟨∑ β ∈ Finset.Iic α, (multiChoose α β : ℝ) * c β, ?_⟩
    rw [hT, diffOpOfCoeffs_diagonal_monomial_one]

/-- First binomial relation between the diagonal sequence $t_\alpha$ and the differential
coefficients $c_\alpha$: $t_\alpha = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} c_\beta$. -/
theorem diagonalSeq_eq_sum_multiChoose
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    {c : (Fin n →₀ ℕ) → ℝ}
    (hT : T = diffOpOfCoeffs (fun α ↦ (c α / (multiFactorial α : ℝ)) • monomial α (1 : ℝ)))
    (α : Fin n →₀ ℕ) :
    diagonalSeq T α = ∑ β ∈ Finset.Iic α, (multiChoose α β : ℝ) * c β := by
  rw [diagonalSeq_def, hT, diffOpOfCoeffs_diagonal_monomial_one, coeff_smul, coeff_monomial,
    ite_eq_left rfl, smul_eq_mul, mul_one]

/-- Second binomial relation (Möbius inversion) between the differential coefficients $c_\alpha$
and the diagonal sequence $t_\alpha$:
$c_\alpha = \sum_{\beta \le \alpha} (-1)^{|\alpha| - |\beta|} \binom{\alpha}{\beta} t_\beta$. -/
theorem diagonalDiffCoeff_eq_sum_multiChoose
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    {c : (Fin n →₀ ℕ) → ℝ}
    (hT : T = diffOpOfCoeffs (fun α ↦ (c α / (multiFactorial α : ℝ)) • monomial α (1 : ℝ)))
    (α : Fin n →₀ ℕ) :
    c α = ∑ β ∈ Finset.Iic α,
      (-1 : ℝ) ^ (multiDeg α - multiDeg β) * (multiChoose α β : ℝ) * diagonalSeq T β :=
  multiChoose_inversion (diagonalSeq_eq_sum_multiChoose hT) α

/-! ### 5. Examples: Evaluation at Zero and the Identity Operator -/

/-- The evaluation-at-zero linear operator $f \mapsto C(f(0))$ on $\mathbb{R}[x_1,\dots,x_n]$. -/
@[nolint defsWithUnderscore]
noncomputable def evalZeroOp (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun f := C (eval (0 : Fin n → ℝ) f)
  map_add' f g := by simp
  map_smul' r f := by simp [smul_eq_C_mul]

/-- Definitional formula for `evalZeroOp`. -/
theorem evalZeroOp_def (n : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    evalZeroOp n f = C (eval (0 : Fin n → ℝ) f) := by rfl

/-- Application formula for `evalZeroOp`. -/
@[simp, grind =]
theorem evalZeroOp_apply (f : MvPolynomial (Fin n) ℝ) :
    evalZeroOp n f = C (eval (0 : Fin n → ℝ) f) := by rfl

/-- Evaluation at zero on a monomial `monomial α 1` yields `1` if `α = 0` and `0` otherwise. -/
@[grind =]
theorem evalZeroOp_monomial_one (α : Fin n →₀ ℕ) :
    evalZeroOp n (monomial α (1 : ℝ)) = (if α = 0 then (1 : ℝ) else 0) • monomial α 1 := by
  rw [evalZeroOp_apply, eval_monomial]
  by_cases h : α = 0
  · subst h
    simp [monomial_zero']
  · rw [ite_eq_right h, zero_smul]
    have hex : ∃ i : Fin n, α i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hex
    have hprod : (α.prod fun j k ↦ ((0 : Fin n → ℝ) j) ^ k) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
    rw [hprod, mul_zero, map_zero]

/-- Evaluation at zero is a diagonal operator with diagonal sequence $\delta_{0,\alpha}$. -/
theorem isDiagonalOp_evalZeroOp (n : ℕ) : IsDiagonalOp (evalZeroOp n) :=
  fun α ↦ ⟨if α = 0 then 1 else 0, evalZeroOp_monomial_one α⟩

@[simp, grind =]
theorem diagonalSeq_evalZeroOp (α : Fin n →₀ ℕ) :
    diagonalSeq (evalZeroOp n) α = if α = 0 then 1 else 0 := by
  rw [diagonalSeq_def, evalZeroOp_monomial_one, coeff_smul, coeff_monomial, ite_eq_left rfl,
    smul_eq_mul, mul_one]

/-- The canonical differential representation of evaluation at zero is
$f \mapsto f(0) = \sum_{\alpha} \frac{(-1)^{|\alpha|}}{\alpha!} x^\alpha \partial^\alpha f$. -/
theorem evalZeroOp_eq_diffOpOfCoeffs (n : ℕ) :
    evalZeroOp n =
      diffOpOfCoeffs (fun α ↦
        ((-1 : ℝ) ^ multiDeg α / (multiFactorial α : ℝ)) • monomial α (1 : ℝ)) := by
  refine linearMap_ext_monomial_one fun α ↦ ?_
  rw [evalZeroOp_monomial_one, diffOpOfCoeffs_diagonal_monomial_one]
  have hsum : (∑ β ∈ Finset.Iic α, (multiChoose α β : ℝ) * (-1 : ℝ) ^ multiDeg β) =
      if α = 0 then (1 : ℝ) else 0 := by
    rw [← sum_Iic_alternating_multiChoose (R := ℝ) α]
    exact Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
  rw [hsum]

/-- The identity operator is a diagonal operator with diagonal sequence $(1)_\alpha$. -/
theorem isDiagonalOp_id (n : ℕ) :
    IsDiagonalOp (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :=
  fun α ↦ ⟨1, by simp⟩

@[simp, grind =]
theorem diagonalSeq_id (α : Fin n →₀ ℕ) :
    diagonalSeq (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) α = 1 := by
  rw [diagonalSeq_def, LinearMap.id_apply, coeff_monomial, ite_eq_left rfl]

/-- The canonical differential representation of the identity operator is
$\mathrm{id} = \sum_{\alpha} \frac{\delta_{0,\alpha}}{\alpha!} x^\alpha \partial^\alpha$. -/
theorem id_eq_diffOpOfCoeffs (n : ℕ) :
    (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) =
      diffOpOfCoeffs (fun α ↦
        ((if α = 0 then (1 : ℝ) else 0) / (multiFactorial α : ℝ)) • monomial α (1 : ℝ)) := by
  refine linearMap_ext_monomial_one fun α ↦ ?_
  rw [LinearMap.id_apply, diffOpOfCoeffs_diagonal_monomial_one, Finset.sum_eq_single 0]
  · simp
  · intro β _ hβ
    simp [hβ]
  · intro h0
    exact absurd (Finset.mem_Iic.mpr (bot_le : (0 : Fin n →₀ ℕ) ≤ α)) h0

end DiagonalOperators

end Papers.arxiv_2602_10926
