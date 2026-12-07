module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki,
   "Diagonal Hessian Approximation Based on Conjugacy Condition for Noisy Derivative-Free
   Optimization Problems in High Dimensions", arXiv:2606.20304,
   https://arxiv.org/abs/2606.20304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed

/-!
# Diagonal Hessian Conjugacy Definitions and MAES State

Foundational parameter structures, diagonal conjugacy forms, Frobenius least-change and
conditioning measures, penalized estimation objectives, safeguarding operators, and `MAES`
configuration and iteration state for derivative-free diagonal Hessian approximation
(`arXiv:2606.20304`, Sections 2–3).

## Main declarations

* `Papers.arxiv_2606_20304.PenaltyParams`, `Papers.arxiv_2606_20304.PenaltyParams.order`,
  `Papers.arxiv_2606_20304.PenaltyParams.IsAdmissible`, `Papers.arxiv_2606_20304.ConjugacyRule`,
  `ConjugacyRule.toPenaltyParams`: general odd- and even-order penalty parameters
  `(rho, mu, p, z)` and rule selection.
* `hadamardProd`, `invVec`: coordinatewise Hadamard product and
  entrywise reciprocal on `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2606_20304.matConjugacy`, `Papers.arxiv_2606_20304.conjugacyVal`,
  `matConjugacy_diagonal_eq`: bilinear matrix conjugacy form and its diagonal
  reduction via `hadamardProd`.
* `phiFrob`, `psiFrob`, `phiFrob_eq_norm_sq`,
  `psiFrob_eq_norm_sq`, `phiFrob_eq_frobenius_norm_sq`,
  `psiFrob_eq_frobenius_norm_sq`: Frobenius least-change and conditioning measures
  using `Matrix.Norms.Frobenius`, bridged to `EuclideanSpace`.
* `bVec`, `bDiag`, `tDiag`, `bVec_rho_zero`:
  auxiliary target vector and diagonal matrices.
* `Papers.arxiv_2606_20304.penaltyObj`, `Papers.arxiv_2606_20304.matrixPenaltyObj`,
  `matrixPenaltyObj_diagonal_eq`: vector and matrix penalized conjugacy objectives and
  their equivalence on diagonal matrices.
* `safeguardEntry`, `componentwiseSafeguard`, `MaesParams`,
  `Papers.arxiv_2606_20304.MaesParams.IsAdmissible`, `Papers.arxiv_2606_20304.MaesState`,
  `MaesState.IsInvariant`: componentwise diagonal safeguard, admissible `MAES`
  hyperparameters, and algorithm state invariants.
* `finTwoMaesParamsWitness`, `finTwoMaesStateWitness`,
  `finTwo_matrixPenaltyObj_diagonal_witness`: non-degenerate `Fin 2` witnesses.

## Source correspondence

* `DMADFO.tex`, Sections 2–3 (lines 470–1065):
  - Eq. (2.1) -> diagonal Hessian surrogate `\mathrm{diag}(p_1, \dots, p_n)`
  - Eq. (2.2), Eq. (2.3), Eq. (2.4) -> `hadamardProd`,
    `Papers.arxiv_2606_20304.matConjugacy`, `Papers.arxiv_2606_20304.conjugacyVal`
  - Eq. (2.5), Eq. (2.6) -> `phiFrob`, `psiFrob`,
    `Papers.arxiv_2606_20304.invVec`
  - Eq. (2.7) -> `PenaltyParams`, `PenaltyParams.order`,
    `Papers.arxiv_2606_20304.PenaltyParams.IsAdmissible`, `Papers.arxiv_2606_20304.penaltyObj`,
    `Papers.arxiv_2606_20304.matrixPenaltyObj`
  - Eq. (2.8), Eq. (2.9), Eq. (2.10), Eq. (2.11) ->
    `hadamardProd`, `bVec`, `bDiag`, `tDiag`
  - Eq. (3.7), Eq. (3.11), Eq. (3.12), Algorithm 1 -> `ConjugacyRule`, `safeguardEntry`,
    `Papers.arxiv_2606_20304.componentwiseSafeguard`, `Papers.arxiv_2606_20304.MaesParams`,
    `Papers.arxiv_2606_20304.MaesParams.IsAdmissible`, `Papers.arxiv_2606_20304.MaesState`,
    `Papers.arxiv_2606_20304.MaesState.IsInvariant`
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_20304

/-! ### Penalty parameters and conjugacy rule selection -/

/-- Penalty parameters `(rho, mu, p, z)` governing the general odd- and even-order conjugacy
estimation model of order `2 * p + z`. -/
@[ext]
structure PenaltyParams where
  /-- Weight `ρ ≥ 0` on the inverse conditioning penalty `ψ_k`. -/
  rho : ℝ
  /-- Weight `μ > 0` on the conjugacy violation penalty. -/
  mu : ℝ
  /-- Integer parameter `p ≥ 1` controlling the even half-exponent. -/
  p : ℕ
  /-- Parity flag `z ∈ {0, 1}` (`0` for even-order, `1` for odd-order). -/
  z : ℕ

/-- Total penalty exponent `2 * prm.p + prm.z`. -/
@[expose] def PenaltyParams.order (prm : PenaltyParams) : ℕ :=
  2 * prm.p + prm.z

/-- Definitional unfolding of `PenaltyParams.order`. -/
theorem PenaltyParams.order_def (prm : PenaltyParams) :
    prm.order = 2 * prm.p + prm.z :=
  rfl

/-- Admissibility predicate for penalty parameters:
`0 ≤ rho`, `0 < mu`, `1 ≤ p`, and `z = 0 ∨ z = 1`. -/
@[expose] def PenaltyParams.IsAdmissible (prm : PenaltyParams) : Prop :=
  0 ≤ prm.rho ∧ 0 < prm.mu ∧ 1 ≤ prm.p ∧ (prm.z = 0 ∨ prm.z = 1)

/-- Characterization of `PenaltyParams.IsAdmissible`. -/
@[simp, grind =]
theorem PenaltyParams.isAdmissible_iff (prm : PenaltyParams) :
    prm.IsAdmissible ↔ 0 ≤ prm.rho ∧ 0 < prm.mu ∧ 1 ≤ prm.p ∧ (prm.z = 0 ∨ prm.z = 1) := by
  cases prm
  exact Iff.rfl

namespace PenaltyParams

/-- Nonnegativity of `rho` for admissible penalty parameters. -/
theorem IsAdmissible.rho_nonneg {prm : PenaltyParams} (h : prm.IsAdmissible) : 0 ≤ prm.rho :=
  h.1

/-- Strict positivity of `mu` for admissible penalty parameters. -/
theorem IsAdmissible.mu_pos {prm : PenaltyParams} (h : prm.IsAdmissible) : 0 < prm.mu :=
  h.2.1

/-- Lower bound `1 ≤ p` for admissible penalty parameters. -/
theorem IsAdmissible.one_le_p {prm : PenaltyParams} (h : prm.IsAdmissible) : 1 ≤ prm.p :=
  h.2.2.1

/-- Parity condition `z = 0 ∨ z = 1` for admissible penalty parameters. -/
theorem IsAdmissible.z_eq_zero_or_one {prm : PenaltyParams} (h : prm.IsAdmissible) :
    prm.z = 0 ∨ prm.z = 1 :=
  h.2.2.2

/-- For admissible penalty parameters, the total exponent satisfies `2 ≤ prm.order`. -/
theorem two_le_order {prm : PenaltyParams} (h : prm.IsAdmissible) : 2 ≤ prm.order := by
  rw [order_def]
  have hp : 1 ≤ prm.p := h.one_le_p
  omega

/-- For admissible penalty parameters, the total exponent satisfies `1 ≤ prm.order`. -/
theorem one_le_order {prm : PenaltyParams} (h : prm.IsAdmissible) : 1 ≤ prm.order :=
  le_trans (by decide) (two_le_order h)

/-- For admissible penalty parameters, the total exponent is strictly positive. -/
theorem order_pos {prm : PenaltyParams} (h : prm.IsAdmissible) : 0 < prm.order :=
  Nat.lt_of_lt_of_le (by decide) (two_le_order h)

/-- For admissible penalty parameters, `0 < 1 + prm.rho`. -/
theorem one_add_rho_pos {prm : PenaltyParams} (h : prm.IsAdmissible) : 0 < 1 + prm.rho := by
  linarith [h.rho_nonneg]

/-- For admissible penalty parameters, `1 + prm.rho ≠ 0`. -/
theorem one_add_rho_ne_zero {prm : PenaltyParams} (h : prm.IsAdmissible) : 1 + prm.rho ≠ 0 :=
  (one_add_rho_pos h).ne'

/-- For admissible penalty parameters, `0 ≤ prm.rho / (1 + prm.rho)`. -/
theorem rho_div_one_add_rho_nonneg {prm : PenaltyParams} (h : prm.IsAdmissible) :
    0 ≤ prm.rho / (1 + prm.rho) :=
  div_nonneg h.rho_nonneg (one_add_rho_pos h).le

/-- Quadratic conjugacy penalty parameters `(rho, mu, 1, 0)` are admissible whenever `0 ≤ rho`
and `0 < mu`. -/
theorem isAdmissible_quad {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 < mu) :
    IsAdmissible ⟨rho, mu, 1, 0⟩ :=
  ⟨hrho, hmu, le_rfl, Or.inl rfl⟩

/-- Cubic conjugacy penalty parameters `(rho, mu, 1, 1)` are admissible whenever `0 ≤ rho`
and `0 < mu`. -/
theorem isAdmissible_cubic {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 < mu) :
    IsAdmissible ⟨rho, mu, 1, 1⟩ :=
  ⟨hrho, hmu, le_rfl, Or.inr rfl⟩

end PenaltyParams

/-- Choice of diagonal conjugacy penalty update: quadratic `(p, z) = (1, 0)`,
cubic `(p, z) = (1, 1)`, or general `(p, z)`. -/
inductive ConjugacyRule where
  /-- Quadratic penalty model `(p, z) = (1, 0)`. -/
  | quad
  /-- Cubic penalty model `(p, z) = (1, 1)`. -/
  | cubic
  /-- General odd- or even-order penalty model `(p, z)`. -/
  | general (p z : ℕ)
  deriving DecidableEq

/-- Converts a `ConjugacyRule` together with penalty weights `(rho, mu)` into `PenaltyParams`. -/
@[expose] def ConjugacyRule.toPenaltyParams (rho mu : ℝ) : ConjugacyRule → PenaltyParams
  | .quad => ⟨rho, mu, 1, 0⟩
  | .cubic => ⟨rho, mu, 1, 1⟩
  | .general p z => ⟨rho, mu, p, z⟩

/-- Evaluates `ConjugacyRule.toPenaltyParams` on the quadratic rule. -/
@[simp, grind =]
theorem ConjugacyRule.toPenaltyParams_quad (rho mu : ℝ) :
    ConjugacyRule.quad.toPenaltyParams rho mu = ⟨rho, mu, 1, 0⟩ :=
  rfl

/-- Evaluates `ConjugacyRule.toPenaltyParams` on the cubic rule. -/
@[simp, grind =]
theorem ConjugacyRule.toPenaltyParams_cubic (rho mu : ℝ) :
    ConjugacyRule.cubic.toPenaltyParams rho mu = ⟨rho, mu, 1, 1⟩ :=
  rfl

/-- Evaluates `ConjugacyRule.toPenaltyParams` on a general `(p, z)` rule. -/
@[simp, grind =]
theorem ConjugacyRule.toPenaltyParams_general (rho mu : ℝ) (p z : ℕ) :
    (ConjugacyRule.general p z).toPenaltyParams rho mu = ⟨rho, mu, p, z⟩ :=
  rfl

/-- The `rho` field of `rule.toPenaltyParams rho mu` equals `rho`. -/
@[simp, grind =]
theorem ConjugacyRule.toPenaltyParams_rho (rho mu : ℝ) (rule : ConjugacyRule) :
    (rule.toPenaltyParams rho mu).rho = rho := by
  cases rule <;> rfl

/-- The `mu` field of `rule.toPenaltyParams rho mu` equals `mu`. -/
@[simp, grind =]
theorem ConjugacyRule.toPenaltyParams_mu (rho mu : ℝ) (rule : ConjugacyRule) :
    (rule.toPenaltyParams rho mu).mu = mu := by
  cases rule <;> rfl

/-- The `p` field of `rule.toPenaltyParams rho mu` depends only on `rule`. -/
theorem ConjugacyRule.toPenaltyParams_p (rho mu : ℝ) (rule : ConjugacyRule) :
    (rule.toPenaltyParams rho mu).p = match rule with
      | .quad => 1
      | .cubic => 1
      | .general p _ => p := by
  cases rule <;> rfl

/-- The `z` field of `rule.toPenaltyParams rho mu` depends only on `rule`. -/
theorem ConjugacyRule.toPenaltyParams_z (rho mu : ℝ) (rule : ConjugacyRule) :
    (rule.toPenaltyParams rho mu).z = match rule with
      | .quad => 0
      | .cubic => 1
      | .general _ z => z := by
  cases rule <;> rfl

/-- Evaluates `(rule.toPenaltyParams rho mu).order`. -/
@[simp, grind =]
theorem ConjugacyRule.toPenaltyParams_order (rho mu : ℝ) (rule : ConjugacyRule) :
    (rule.toPenaltyParams rho mu).order = match rule with
      | .quad => 2
      | .cubic => 3
      | .general p z => 2 * p + z := by
  cases rule <;> simp [PenaltyParams.order_def]

/-- Admissibility characterization for `rule.toPenaltyParams rho mu`. -/
theorem ConjugacyRule.isAdmissible_toPenaltyParams_iff (rho mu : ℝ) (rule : ConjugacyRule) :
    (rule.toPenaltyParams rho mu).IsAdmissible ↔
      0 ≤ rho ∧ 0 < mu ∧
        match rule with
        | .quad => True
        | .cubic => True
        | .general p z => 1 ≤ p ∧ (z = 0 ∨ z = 1) := by
  cases rule <;> simp [PenaltyParams.isAdmissible_iff]

/-- The quadratic penalty parameters produced by `ConjugacyRule.quad` are admissible for
`0 ≤ rho` and `0 < mu`. -/
theorem ConjugacyRule.isAdmissible_toPenaltyParams_quad {rho mu : ℝ} (hrho : 0 ≤ rho)
    (hmu : 0 < mu) : (ConjugacyRule.quad.toPenaltyParams rho mu).IsAdmissible :=
  PenaltyParams.isAdmissible_quad hrho hmu

/-- The cubic penalty parameters produced by `ConjugacyRule.cubic` are admissible for
`0 ≤ rho` and `0 < mu`. -/
theorem ConjugacyRule.isAdmissible_toPenaltyParams_cubic {rho mu : ℝ} (hrho : 0 ≤ rho)
    (hmu : 0 < mu) : (ConjugacyRule.cubic.toPenaltyParams rho mu).IsAdmissible :=
  PenaltyParams.isAdmissible_cubic hrho hmu

/-! ### Coordinatewise Hadamard product and entrywise reciprocal -/

section VectorOps

variable {ι : Type*}

/-- Coordinatewise Hadamard product `u ⊙ v` on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def hadamardProd (u v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ u i * v i

/-- Definitional unfolding of `hadamardProd`. -/
theorem hadamardProd_def (u v : EuclideanSpace ℝ ι) :
    hadamardProd u v = WithLp.toLp 2 fun i ↦ u i * v i :=
  rfl

/-- Evaluates the `i`-th coordinate of `hadamardProd u v`. -/
@[simp, grind =]
theorem hadamardProd_apply (u v : EuclideanSpace ℝ ι) (i : ι) :
    hadamardProd u v i = u i * v i :=
  rfl

/-- Commutativity of `hadamardProd`. -/
theorem hadamardProd_comm (u v : EuclideanSpace ℝ ι) :
    hadamardProd u v = hadamardProd v u := by
  ext i
  exact mul_comm (u i) (v i)

/-- Associativity of `hadamardProd`. -/
theorem hadamardProd_assoc (u v w : EuclideanSpace ℝ ι) :
    hadamardProd (hadamardProd u v) w = hadamardProd u (hadamardProd v w) := by
  ext i
  exact mul_assoc (u i) (v i) (w i)

/-- Left distributivity of `hadamardProd` over addition. -/
theorem hadamardProd_add_left (u₁ u₂ v : EuclideanSpace ℝ ι) :
    hadamardProd (u₁ + u₂) v = hadamardProd u₁ v + hadamardProd u₂ v := by
  ext i
  exact add_mul (u₁ i) (u₂ i) (v i)

/-- Right distributivity of `hadamardProd` over addition. -/
theorem hadamardProd_add_right (u v₁ v₂ : EuclideanSpace ℝ ι) :
    hadamardProd u (v₁ + v₂) = hadamardProd u v₁ + hadamardProd u v₂ := by
  ext i
  exact mul_add (u i) (v₁ i) (v₂ i)

/-- Left scalar compatibility of `hadamardProd`. -/
theorem hadamardProd_smul_left (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    hadamardProd (c • u) v = c • hadamardProd u v := by
  ext i
  exact mul_assoc c (u i) (v i)

/-- Right scalar compatibility of `hadamardProd`. -/
theorem hadamardProd_smul_right (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    hadamardProd u (c • v) = c • hadamardProd u v := by
  ext i
  change u i * (c * v i) = c * (u i * v i)
  ring

/-- Left zero absorption of `hadamardProd`. -/
@[simp]
theorem hadamardProd_zero_left (v : EuclideanSpace ℝ ι) :
    hadamardProd 0 v = 0 := by
  ext i
  exact zero_mul (v i)

/-- Right zero absorption of `hadamardProd`. -/
@[simp]
theorem hadamardProd_zero_right (u : EuclideanSpace ℝ ι) :
    hadamardProd u 0 = 0 := by
  ext i
  exact mul_zero (u i)

/-- Entrywise reciprocal vector `(p i)⁻¹` on `EuclideanSpace ℝ ι`. Guarded at `p i ≠ 0` when
bridged to matrix inversion, since Lean assigns `0⁻¹ = 0` entrywise while singular diagonal
matrices have zero matrix inverse. -/
@[expose] noncomputable def invVec (p : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (p i)⁻¹

/-- Definitional unfolding of `invVec`. -/
theorem invVec_def (p : EuclideanSpace ℝ ι) :
    invVec p = WithLp.toLp 2 fun i ↦ (p i)⁻¹ :=
  rfl

/-- Evaluates the `i`-th coordinate of `invVec p`. -/
@[simp, grind =]
theorem invVec_apply (p : EuclideanSpace ℝ ι) (i : ι) :
    invVec p i = (p i)⁻¹ :=
  rfl

/-- Involution property `invVec (invVec p) = p`. -/
@[simp]
theorem invVec_invVec (p : EuclideanSpace ℝ ι) : invVec (invVec p) = p := by
  ext i
  exact inv_inv (p i)

/-- When every entry of `p` is nonzero, the diagonal matrix of `invVec p` equals the matrix
inverse of `Matrix.diagonal (fun i ↦ p i)`. -/
theorem diagonal_invVec_eq_inv [Fintype ι] [DecidableEq ι] {p : EuclideanSpace ℝ ι}
    (hp : ∀ i, p i ≠ 0) :
    Matrix.diagonal (fun i ↦ invVec p i) = (Matrix.diagonal (fun i ↦ p i))⁻¹ := by
  symm
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [inv_mul_cancel₀ (hp i)]
  · simp [hij]

end VectorOps

/-! ### Conjugacy forms -/

section Conjugacy

variable {ι : Type*} [Fintype ι]

/-- Bilinear matrix conjugacy pairing `d₁ᵀ P d₂` between directions `d₁, d₂ : EuclideanSpace ℝ ι`
and a matrix `P : Matrix ι ι ℝ`. -/
@[expose] noncomputable def matConjugacy (d₁ d₂ : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) : ℝ :=
  d₁.ofLp ⬝ᵥ (P *ᵥ d₂.ofLp)

/-- Definitional unfolding of `matConjugacy`. -/
theorem matConjugacy_def (d₁ d₂ : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    matConjugacy d₁ d₂ P = d₁.ofLp ⬝ᵥ (P *ᵥ d₂.ofLp) :=
  rfl

/-- Equivalence between `matConjugacy d₁ d₂ P` and the Euclidean inner product
`⟪d₁, P.toEuclideanLin d₂⟫_ℝ`. -/
theorem matConjugacy_eq_inner_toEuclideanLin [DecidableEq ι] (d₁ d₂ : EuclideanSpace ℝ ι)
    (P : Matrix ι ι ℝ) :
    matConjugacy d₁ d₂ P = ⟪d₁, P.toEuclideanLin d₂⟫_ℝ := by
  rw [matConjugacy_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Double-sum expansion of `matConjugacy d₁ d₂ P`. -/
theorem matConjugacy_eq_sum (d₁ d₂ : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    matConjugacy d₁ d₂ P = ∑ i, ∑ j, d₁ i * (P i j * d₂ j) := by
  rw [matConjugacy_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- Symmetry of `matConjugacy` in the direction arguments when `P` is symmetric. -/
theorem matConjugacy_comm_of_isSymm {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (d₁ d₂ : EuclideanSpace ℝ ι) :
    matConjugacy d₁ d₂ P = matConjugacy d₂ d₁ P := by
  rw [matConjugacy_eq_sum, matConjugacy_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hP.apply j i]
  ring

/-- Left-additivity of `matConjugacy` in the matrix argument. -/
theorem matConjugacy_add_matrix (d₁ d₂ : EuclideanSpace ℝ ι) (P Q : Matrix ι ι ℝ) :
    matConjugacy d₁ d₂ (P + Q) = matConjugacy d₁ d₂ P + matConjugacy d₁ d₂ Q := by
  rw [matConjugacy_def, matConjugacy_def, matConjugacy_def, Matrix.add_mulVec,
    dotProduct_add]

/-- Matrix subtraction compatibility of `matConjugacy`. -/
theorem matConjugacy_sub_matrix (d₁ d₂ : EuclideanSpace ℝ ι) (P Q : Matrix ι ι ℝ) :
    matConjugacy d₁ d₂ (P - Q) = matConjugacy d₁ d₂ P - matConjugacy d₁ d₂ Q := by
  rw [matConjugacy_def, matConjugacy_def, matConjugacy_def, Matrix.sub_mulVec,
    dotProduct_sub]

/-- Scalar multiplication compatibility of `matConjugacy` in the matrix argument. -/
theorem matConjugacy_smul_matrix (d₁ d₂ : EuclideanSpace ℝ ι) (c : ℝ) (P : Matrix ι ι ℝ) :
    matConjugacy d₁ d₂ (c • P) = c * matConjugacy d₁ d₂ P := by
  rw [matConjugacy_def, matConjugacy_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- Coordinatewise conjugacy pairing `⟪d₁ ⊙ d₂, pNext⟫_ℝ`. -/
@[expose] noncomputable def conjugacyVal (d₁ d₂ pNext : EuclideanSpace ℝ ι) : ℝ :=
  ⟪hadamardProd d₁ d₂, pNext⟫_ℝ

/-- Definitional unfolding of `conjugacyVal`. -/
theorem conjugacyVal_def (d₁ d₂ pNext : EuclideanSpace ℝ ι) :
    conjugacyVal d₁ d₂ pNext = ⟪hadamardProd d₁ d₂, pNext⟫_ℝ :=
  rfl

/-- Explicit sum expansion `conjugacyVal d₁ d₂ pNext = ∑ i, (d₁ i * d₂ i) * pNext i`. -/
theorem conjugacyVal_eq_sum (d₁ d₂ pNext : EuclideanSpace ℝ ι) :
    conjugacyVal d₁ d₂ pNext = ∑ i, (d₁ i * d₂ i) * pNext i := by
  rw [conjugacyVal_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply', conj_trivial, hadamardProd_apply, mul_comm]

/-- Symmetry of `conjugacyVal` in the two direction vectors `d₁` and `d₂`. -/
theorem conjugacyVal_comm_dir (d₁ d₂ pNext : EuclideanSpace ℝ ι) :
    conjugacyVal d₁ d₂ pNext = conjugacyVal d₂ d₁ pNext := by
  rw [conjugacyVal_def, conjugacyVal_def, hadamardProd_comm]

/-- On a diagonal matrix `Matrix.diagonal (fun i ↦ pNext i)`, `matConjugacy` reduces to
`conjugacyVal`. -/
theorem matConjugacy_diagonal_eq [DecidableEq ι] (d₁ d₂ pNext : EuclideanSpace ℝ ι) :
    matConjugacy d₁ d₂ (Matrix.diagonal (fun i ↦ pNext i)) = conjugacyVal d₁ d₂ pNext := by
  rw [matConjugacy_def, conjugacyVal_eq_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  change d₁ i * (pNext i * d₂ i) = (d₁ i * d₂ i) * pNext i
  ring

end Conjugacy

/-! ### Least-change and conditioning Frobenius measures -/

section FrobeniusMeasures

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Frobenius in
/-- Least-change Frobenius squared distance
`ϕ_k(P_{k+1}) = ‖diag(pNext) - diag(pCurr)‖_F ^ 2`. -/
@[expose] noncomputable def phiFrob (pCurr pNext : EuclideanSpace ℝ ι) : ℝ :=
  ‖Matrix.diagonal (fun i ↦ pNext i) - Matrix.diagonal (fun i ↦ pCurr i)‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional unfolding of `phiFrob`. -/
theorem phiFrob_def (pCurr pNext : EuclideanSpace ℝ ι) :
    phiFrob pCurr pNext =
      ‖Matrix.diagonal (fun i ↦ pNext i) - Matrix.diagonal (fun i ↦ pCurr i)‖ ^ 2 :=
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Conditioning Frobenius squared distance
`ψ_k(P_{k+1}) = ‖diag(pNext) - diag(pCurr)⁻¹‖_F ^ 2`. -/
@[expose] noncomputable def psiFrob (pCurr pNext : EuclideanSpace ℝ ι) : ℝ :=
  ‖Matrix.diagonal (fun i ↦ pNext i) - (Matrix.diagonal (fun i ↦ pCurr i))⁻¹‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional unfolding of `psiFrob`. -/
theorem psiFrob_def (pCurr pNext : EuclideanSpace ℝ ι) :
    psiFrob pCurr pNext =
      ‖Matrix.diagonal (fun i ↦ pNext i) - (Matrix.diagonal (fun i ↦ pCurr i))⁻¹‖ ^ 2 :=
  rfl

/-- Nonnegativity of `phiFrob`. -/
theorem phiFrob_nonneg (pCurr pNext : EuclideanSpace ℝ ι) : 0 ≤ phiFrob pCurr pNext :=
  sq_nonneg _

/-- Nonnegativity of `psiFrob`. -/
theorem psiFrob_nonneg (pCurr pNext : EuclideanSpace ℝ ι) : 0 ≤ psiFrob pCurr pNext :=
  sq_nonneg _

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Coordinatewise sum-of-squares formula for `phiFrob`. -/
theorem phiFrob_eq_sum_sq (pCurr pNext : EuclideanSpace ℝ ι) :
    phiFrob pCurr pNext = ∑ i, (pNext i - pCurr i) ^ 2 := by
  rw [phiFrob_def, frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (Finset.sum_eq_single i (fun j _ hij ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans
    ?_
  · simp [hij.symm]
  · simp

/-- Euclidean norm-squared formula `phiFrob pCurr pNext = ‖pNext - pCurr‖ ^ 2`. -/
theorem phiFrob_eq_norm_sq (pCurr pNext : EuclideanSpace ℝ ι) :
    phiFrob pCurr pNext = ‖pNext - pCurr‖ ^ 2 := by
  rw [phiFrob_eq_sum_sq, EuclideanSpace.real_norm_sq_eq]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Bridge identifying `phiFrob` with Mathlib's scoped `Matrix.Norms.Frobenius` norm squared. -/
theorem phiFrob_eq_frobenius_norm_sq (pCurr pNext : EuclideanSpace ℝ ι) :
    phiFrob pCurr pNext =
      ‖Matrix.diagonal (fun i ↦ pNext i) - Matrix.diagonal (fun i ↦ pCurr i)‖ ^ 2 := by
  rw [phiFrob_def]

/-- Reduction of `psiFrob` to `phiFrob (invVec pCurr) pNext` when `pCurr` has nonzero entries. -/
theorem psiFrob_eq_phiFrob_invVec {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (pNext : EuclideanSpace ℝ ι) :
    psiFrob pCurr pNext = phiFrob (invVec pCurr) pNext := by
  rw [psiFrob_def, ← diagonal_invVec_eq_inv hp, phiFrob_def]

/-- Coordinatewise sum-of-squares formula for `psiFrob` when `pCurr` has nonzero entries. -/
theorem psiFrob_eq_sum_sq {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (pNext : EuclideanSpace ℝ ι) :
    psiFrob pCurr pNext = ∑ i, (pNext i - 1 / pCurr i) ^ 2 := by
  rw [psiFrob_eq_phiFrob_invVec hp, phiFrob_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [invVec_apply, one_div]

/-- Euclidean norm-squared formula `psiFrob pCurr pNext = ‖pNext - invVec pCurr‖ ^ 2` when `pCurr`
has nonzero entries. -/
theorem psiFrob_eq_norm_sq {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (pNext : EuclideanSpace ℝ ι) :
    psiFrob pCurr pNext = ‖pNext - invVec pCurr‖ ^ 2 := by
  rw [psiFrob_eq_phiFrob_invVec hp, phiFrob_eq_norm_sq]

open scoped Matrix.Norms.Frobenius in
/-- Bridge identifying `psiFrob` with Mathlib's scoped `Matrix.Norms.Frobenius` norm squared. -/
theorem psiFrob_eq_frobenius_norm_sq (pCurr pNext : EuclideanSpace ℝ ι) :
    psiFrob pCurr pNext =
      ‖Matrix.diagonal (fun i ↦ pNext i) - (Matrix.diagonal (fun i ↦ pCurr i))⁻¹‖ ^ 2 := by
  rw [psiFrob_def]

end FrobeniusMeasures

/-! ### Auxiliary target vector and diagonal matrices -/

section AuxMatrices

variable {ι : Type*}

/-- Auxiliary target vector `b_k` with entries `(pCurr i + rho / pCurr i) / (1 + rho)`. -/
@[expose] noncomputable def bVec (rho : ℝ) (pCurr : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (pCurr i + rho / pCurr i) / (1 + rho)

/-- Definitional unfolding of `bVec`. -/
theorem bVec_def (rho : ℝ) (pCurr : EuclideanSpace ℝ ι) :
    bVec rho pCurr = WithLp.toLp 2 fun i ↦ (pCurr i + rho / pCurr i) / (1 + rho) :=
  rfl

/-- Evaluates the `i`-th coordinate of `bVec rho pCurr`. -/
@[simp, grind =]
theorem bVec_apply (rho : ℝ) (pCurr : EuclideanSpace ℝ ι) (i : ι) :
    bVec rho pCurr i = (pCurr i + rho / pCurr i) / (1 + rho) :=
  rfl

/-- When `rho = 0`, `bVec 0 pCurr` reduces to `pCurr`. -/
@[simp]
theorem bVec_rho_zero (pCurr : EuclideanSpace ℝ ι) : bVec 0 pCurr = pCurr := by
  ext i
  simp

/-- Positivity of every coordinate of `bVec rho pCurr` when `0 ≤ rho` and `0 < pCurr i`. -/
theorem bVec_pos {rho : ℝ} (hrho : 0 ≤ rho) {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, 0 < pCurr i)
    (i : ι) :
    0 < bVec rho pCurr i := by
  rw [bVec_apply]
  exact div_pos (add_pos_of_pos_of_nonneg (hp i) (div_nonneg hrho (hp i).le)) (by linarith)

/-- Nonvanishing of every coordinate of `bVec rho pCurr` when `0 ≤ rho` and `0 < pCurr i`. -/
theorem bVec_ne_zero {rho : ℝ} (hrho : 0 ≤ rho) {pCurr : EuclideanSpace ℝ ι}
    (hp : ∀ i, 0 < pCurr i) (i : ι) :
    bVec rho pCurr i ≠ 0 :=
  (bVec_pos hrho hp i).ne'

/-- Clearing the denominator `1 + rho` in `bVec rho pCurr i` whenever `1 + rho ≠ 0`. -/
theorem one_add_rho_mul_bVec_apply {rho : ℝ} (hrho : 1 + rho ≠ 0) (pCurr : EuclideanSpace ℝ ι)
    (i : ι) :
    (1 + rho) * bVec rho pCurr i = pCurr i + rho / pCurr i := by
  rw [bVec_apply, mul_div_cancel₀ _ hrho]

variable [DecidableEq ι]

/-- Diagonal matrix `B_k = diag(bVec rho pCurr)`. -/
@[expose] noncomputable def bDiag (rho : ℝ) (pCurr : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ bVec rho pCurr i)

/-- Definitional unfolding of `bDiag`. -/
theorem bDiag_def (rho : ℝ) (pCurr : EuclideanSpace ℝ ι) :
    bDiag rho pCurr = Matrix.diagonal (fun i ↦ bVec rho pCurr i) :=
  rfl

/-- Evaluates the `(i, j)`-entry of `bDiag rho pCurr`. -/
@[simp, grind =]
theorem bDiag_apply (rho : ℝ) (pCurr : EuclideanSpace ℝ ι) (i j : ι) :
    bDiag rho pCurr i j = if i = j then bVec rho pCurr i else 0 :=
  Matrix.diagonal_apply (fun k ↦ bVec rho pCurr k) i j

/-- Evaluates the diagonal entry `(i, i)` of `bDiag rho pCurr`. -/
theorem bDiag_apply_diag (rho : ℝ) (pCurr : EuclideanSpace ℝ ι) (i : ι) :
    bDiag rho pCurr i i = bVec rho pCurr i := by
  simp

/-- Off-diagonal entries of `bDiag rho pCurr` vanish. -/
theorem bDiag_apply_ne (rho : ℝ) (pCurr : EuclideanSpace ℝ ι) {i j : ι} (hij : i ≠ j) :
    bDiag rho pCurr i j = 0 := by
  simp [hij]

/-- When `rho = 0`, `bDiag 0 pCurr` reduces to `Matrix.diagonal (fun i ↦ pCurr i)`. -/
@[simp]
theorem bDiag_rho_zero (pCurr : EuclideanSpace ℝ ι) :
    bDiag 0 pCurr = Matrix.diagonal (fun i ↦ pCurr i) := by
  rw [bDiag_def, bVec_rho_zero]

/-- Diagonal direction-product matrix `T_k = diag(tau)`. -/
@[expose] noncomputable def tDiag (tau : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ tau i)

/-- Definitional unfolding of `tDiag`. -/
theorem tDiag_def (tau : EuclideanSpace ℝ ι) :
    tDiag tau = Matrix.diagonal (fun i ↦ tau i) :=
  rfl

/-- Evaluates the `(i, j)`-entry of `tDiag tau`. -/
@[simp, grind =]
theorem tDiag_apply (tau : EuclideanSpace ℝ ι) (i j : ι) :
    tDiag tau i j = if i = j then tau i else 0 :=
  Matrix.diagonal_apply (fun k ↦ tau k) i j

/-- Evaluates the diagonal entry `(i, i)` of `tDiag tau`. -/
theorem tDiag_apply_diag (tau : EuclideanSpace ℝ ι) (i : ι) :
    tDiag tau i i = tau i := by
  simp

/-- Off-diagonal entries of `tDiag tau` vanish. -/
theorem tDiag_apply_ne (tau : EuclideanSpace ℝ ι) {i j : ι} (hij : i ≠ j) :
    tDiag tau i j = 0 := by
  simp [hij]

/-- Action of `tDiag tau` on a vector `v` equals the Hadamard product `tau ⊙ v`. -/
theorem tDiag_mulVec [Fintype ι] (tau v : EuclideanSpace ℝ ι) :
    tDiag tau *ᵥ v.ofLp = (hadamardProd tau v).ofLp := by
  ext i
  rw [tDiag_def, Matrix.mulVec_diagonal]
  rfl

/-- Evaluating `matConjugacy` on `bDiag rho pCurr` gives `conjugacyVal d₁ d₂ (bVec rho pCurr)`. -/
theorem matConjugacy_bDiag [Fintype ι] (d₁ d₂ : EuclideanSpace ℝ ι) (rho : ℝ)
    (pCurr : EuclideanSpace ℝ ι) :
    matConjugacy d₁ d₂ (bDiag rho pCurr) = conjugacyVal d₁ d₂ (bVec rho pCurr) := by
  rw [bDiag_def, matConjugacy_diagonal_eq]

/-- Evaluating `matConjugacy` on `tDiag tau` gives `conjugacyVal d₁ d₂ tau`. -/
theorem matConjugacy_tDiag [Fintype ι] (d₁ d₂ tau : EuclideanSpace ℝ ι) :
    matConjugacy d₁ d₂ (tDiag tau) = conjugacyVal d₁ d₂ tau := by
  rw [tDiag_def, matConjugacy_diagonal_eq]

end AuxMatrices

/-! ### General penalized conjugacy objective -/

section PenaltyObjectives

variable {ι : Type*} [Fintype ι]

/-- Vectorized penalized conjugacy objective
`(1 / 2) * ‖pNext - pCurr‖^2 + (rho / 2) * ‖pNext - invVec pCurr‖^2 +`
`(mu / order) * |⟪tau, pNext⟫_ℝ| ^ order`. -/
@[expose]
noncomputable def penaltyObj (prm : PenaltyParams) (pCurr tau pNext : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖pNext - pCurr‖ ^ 2 + (prm.rho / 2) * ‖pNext - invVec pCurr‖ ^ 2 +
    (prm.mu / (prm.order : ℝ)) * |⟪tau, pNext⟫_ℝ| ^ prm.order

/-- Definitional unfolding of `penaltyObj`. -/
theorem penaltyObj_def (prm : PenaltyParams) (pCurr tau pNext : EuclideanSpace ℝ ι) :
    penaltyObj prm pCurr tau pNext =
      (1 / 2 : ℝ) * ‖pNext - pCurr‖ ^ 2 + (prm.rho / 2) * ‖pNext - invVec pCurr‖ ^ 2 +
        (prm.mu / (prm.order : ℝ)) * |⟪tau, pNext⟫_ℝ| ^ prm.order :=
  rfl

/-- Nonnegativity of `penaltyObj` for admissible penalty parameters. -/
theorem penaltyObj_nonneg {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau pNext : EuclideanSpace ℝ ι) :
    0 ≤ penaltyObj prm pCurr tau pNext := by
  rw [penaltyObj_def]
  have hrho : 0 ≤ prm.rho := h.rho_nonneg
  have hmu : 0 < prm.mu := h.mu_pos
  positivity

open scoped Matrix.Norms.Frobenius in
/-- Matrix penalized conjugacy objective
`(1 / 2) * ‖P - diag(pCurr)‖_F^2 + (rho / 2) * ‖P - diag(pCurr)⁻¹‖_F^2 +`
`(mu / order) * |matConjugacy dPrev dCurr P| ^ order`. -/
@[expose] noncomputable def matrixPenaltyObj [DecidableEq ι] (prm : PenaltyParams)
    (pCurr dPrev dCurr : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖P - Matrix.diagonal (fun i ↦ pCurr i)‖ ^ 2 +
    (prm.rho / 2) * ‖P - (Matrix.diagonal (fun i ↦ pCurr i))⁻¹‖ ^ 2 +
    (prm.mu / (prm.order : ℝ)) * |matConjugacy dPrev dCurr P| ^ prm.order

open scoped Matrix.Norms.Frobenius in
/-- Definitional unfolding of `matrixPenaltyObj`. -/
theorem matrixPenaltyObj_def [DecidableEq ι] (prm : PenaltyParams)
    (pCurr dPrev dCurr : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    matrixPenaltyObj prm pCurr dPrev dCurr P =
      (1 / 2 : ℝ) * ‖P - Matrix.diagonal (fun i ↦ pCurr i)‖ ^ 2 +
        (prm.rho / 2) * ‖P - (Matrix.diagonal (fun i ↦ pCurr i))⁻¹‖ ^ 2 +
        (prm.mu / (prm.order : ℝ)) * |matConjugacy dPrev dCurr P| ^ prm.order :=
  rfl

/-- Nonnegativity of `matrixPenaltyObj` for admissible penalty parameters. -/
theorem matrixPenaltyObj_nonneg [DecidableEq ι] {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr dPrev dCurr : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    0 ≤ matrixPenaltyObj prm pCurr dPrev dCurr P := by
  rw [matrixPenaltyObj_def]
  have hrho : 0 ≤ prm.rho := h.rho_nonneg
  have hmu : 0 < prm.mu := h.mu_pos
  positivity

/-- Expansion of `matrixPenaltyObj` on a diagonal matrix `Matrix.diagonal (fun i ↦ pNext i)` in
terms of `phiFrob`, `psiFrob`, and `conjugacyVal`. -/
theorem matrixPenaltyObj_eq_phi_psi [DecidableEq ι] (prm : PenaltyParams)
    (pCurr dPrev dCurr pNext : EuclideanSpace ℝ ι) :
    matrixPenaltyObj prm pCurr dPrev dCurr (Matrix.diagonal (fun i ↦ pNext i)) =
      (1 / 2 : ℝ) * phiFrob pCurr pNext + (prm.rho / 2) * psiFrob pCurr pNext +
        (prm.mu / (prm.order : ℝ)) * |conjugacyVal dPrev dCurr pNext| ^ prm.order := by
  rw [matrixPenaltyObj_def, phiFrob_def, psiFrob_def, matConjugacy_diagonal_eq]

/-- When every entry of `pCurr` is nonzero, evaluating `matrixPenaltyObj` at a diagonal matrix
`Matrix.diagonal (fun i ↦ pNext i)` matches `penaltyObj` at `tau = hadamardProd dPrev dCurr`. -/
theorem matrixPenaltyObj_diagonal_eq [DecidableEq ι] (prm : PenaltyParams)
    {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (dPrev dCurr pNext : EuclideanSpace ℝ ι) :
    matrixPenaltyObj prm pCurr dPrev dCurr (Matrix.diagonal (fun i ↦ pNext i)) =
      penaltyObj prm pCurr (hadamardProd dPrev dCurr) pNext := by
  rw [matrixPenaltyObj_eq_phi_psi, phiFrob_eq_norm_sq, psiFrob_eq_norm_sq hp, conjugacyVal_def,
    penaltyObj_def]

end PenaltyObjectives

/-! ### Componentwise safeguard, MAES parameters, and algorithm state -/

section SafeguardAndMaes

/-- Scalar safeguard clipping `val` to `[pMin, pMax]` via `min pMax (max pMin val)`. -/
@[expose] noncomputable def safeguardEntry (pMin pMax val : ℝ) : ℝ :=
  min pMax (max pMin val)

/-- Definitional unfolding of `safeguardEntry`. -/
theorem safeguardEntry_def (pMin pMax val : ℝ) :
    safeguardEntry pMin pMax val = min pMax (max pMin val) :=
  rfl

/-- Lower bound `pMin ≤ safeguardEntry pMin pMax val` when `pMin ≤ pMax`. -/
theorem le_safeguardEntry {pMin pMax : ℝ} (h : pMin ≤ pMax) (val : ℝ) :
    pMin ≤ safeguardEntry pMin pMax val := by
  rw [safeguardEntry_def]
  exact le_min h (le_max_left pMin val)

/-- Upper bound `safeguardEntry pMin pMax val ≤ pMax`. -/
theorem safeguardEntry_le (pMin pMax val : ℝ) :
    safeguardEntry pMin pMax val ≤ pMax := by
  rw [safeguardEntry_def]
  exact min_le_left pMax _

/-- Interval membership `safeguardEntry pMin pMax val ∈ Set.Icc pMin pMax` when `pMin ≤ pMax`. -/
theorem safeguardEntry_mem_Icc {pMin pMax : ℝ} (h : pMin ≤ pMax) (val : ℝ) :
    safeguardEntry pMin pMax val ∈ Set.Icc pMin pMax :=
  ⟨le_safeguardEntry h val, safeguardEntry_le pMin pMax val⟩

/-- Identity property of `safeguardEntry` on `[pMin, pMax]`. -/
theorem safeguardEntry_eq_self {pMin pMax val : ℝ} (hMin : pMin ≤ val) (hMax : val ≤ pMax) :
    safeguardEntry pMin pMax val = val := by
  rw [safeguardEntry_def, max_eq_right hMin, min_eq_right hMax]

/-- Strict positivity of `safeguardEntry` when `0 < pMin ≤ pMax`. -/
theorem safeguardEntry_pos {pMin pMax : ℝ} (hpMin : 0 < pMin) (h : pMin ≤ pMax) (val : ℝ) :
    0 < safeguardEntry pMin pMax val :=
  hpMin.trans_le (le_safeguardEntry h val)

/-- Componentwise safeguard on `EuclideanSpace ℝ ι` clamping each entry into `[pMin, pMax]`. -/
@[expose] noncomputable def componentwiseSafeguard {ι : Type*} (pMin pMax : ℝ)
    (pHat : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ safeguardEntry pMin pMax (pHat i)

/-- Definitional unfolding of `componentwiseSafeguard`. -/
theorem componentwiseSafeguard_def {ι : Type*} (pMin pMax : ℝ)
    (pHat : EuclideanSpace ℝ ι) :
    componentwiseSafeguard pMin pMax pHat =
      WithLp.toLp 2 fun i ↦ safeguardEntry pMin pMax (pHat i) :=
  rfl

/-- Evaluates the `i`-th coordinate of `componentwiseSafeguard pMin pMax pHat`. -/
@[simp, grind =]
theorem componentwiseSafeguard_apply {ι : Type*} (pMin pMax : ℝ)
    (pHat : EuclideanSpace ℝ ι) (i : ι) :
    componentwiseSafeguard pMin pMax pHat i = safeguardEntry pMin pMax (pHat i) :=
  rfl

/-- Coordinatewise bounds `pMin ≤ ... ≤ pMax` for `componentwiseSafeguard` when `pMin ≤ pMax`. -/
theorem componentwiseSafeguard_bounds {ι : Type*} {pMin pMax : ℝ} (h : pMin ≤ pMax)
    (pHat : EuclideanSpace ℝ ι) (i : ι) :
    pMin ≤ componentwiseSafeguard pMin pMax pHat i ∧
      componentwiseSafeguard pMin pMax pHat i ≤ pMax :=
  safeguardEntry_mem_Icc h (pHat i)

/-- Strict coordinatewise positivity of `componentwiseSafeguard` when `0 < pMin ≤ pMax`. -/
theorem componentwiseSafeguard_pos {ι : Type*} {pMin pMax : ℝ} (hpMin : 0 < pMin)
    (h : pMin ≤ pMax) (pHat : EuclideanSpace ℝ ι) (i : ι) :
    0 < componentwiseSafeguard pMin pMax pHat i :=
  safeguardEntry_pos hpMin h (pHat i)

/-- Identity property of `componentwiseSafeguard` when all coordinates already lie in
`[pMin, pMax]`. -/
theorem componentwiseSafeguard_eq_self {ι : Type*} {pMin pMax : ℝ}
    {pHat : EuclideanSpace ℝ ι} (h : ∀ i, pMin ≤ pHat i ∧ pHat i ≤ pMax) :
    componentwiseSafeguard pMin pMax pHat = pHat := by
  ext i
  exact safeguardEntry_eq_self (h i).1 (h i).2

/-- Configuration parameters for `MAES` with diagonal conjugacy-based scaling, selection count
`mSel` (`μ_sel`), and population size `lam` (`λ`). -/
@[ext]
structure MaesParams (mSel lam : ℕ) where
  /-- Conjugacy penalty rule (`quad`, `cubic`, or `general p z`). -/
  rule : ConjugacyRule
  /-- Conditioning penalty parameter `ρ ≥ 0`. -/
  rho : ℝ
  /-- Conjugacy penalty parameter `μ > 0`. -/
  mu : ℝ
  /-- Lower safeguard bound `p_min > 0` for diagonal entries. -/
  pMin : ℝ
  /-- Upper safeguard bound `p_max > p_min` for diagonal entries. -/
  pMax : ℝ
  /-- Evolution-path cumulation rate `c_σ ∈ (0, 1]`. -/
  cSigma : ℝ
  /-- Step-size damping parameter `d_σ > 0`. -/
  dSigma : ℝ
  /-- Reference expected Euclidean norm `e_σ > 0` of a standard Gaussian vector. -/
  eSigma : ℝ
  /-- Lower safeguard bound `σ_min > 0` for the global step size. -/
  sigmaMin : ℝ
  /-- Upper safeguard bound `σ_max > σ_min` for the global step size. -/
  sigmaMax : ℝ
  /-- Positive recombination weights `w_r > 0` summing to `1`. -/
  weights : Fin mSel → ℝ

/-- Penalty parameters induced by a `MaesParams` configuration. -/
@[expose] def MaesParams.penaltyParams {mSel lam : ℕ} (cfg : MaesParams mSel lam) : PenaltyParams :=
  cfg.rule.toPenaltyParams cfg.rho cfg.mu

/-- Definitional unfolding of `MaesParams.penaltyParams`. -/
theorem MaesParams.penaltyParams_def {mSel lam : ℕ} (cfg : MaesParams mSel lam) :
    cfg.penaltyParams = cfg.rule.toPenaltyParams cfg.rho cfg.mu :=
  rfl

/-- Admissibility predicate for diagonal conjugacy-based `MAES` hyperparameters:
`1 ≤ mSel ≤ lam`, admissible penalty parameters, `0 < pMin < pMax`, `cSigma ∈ (0, 1]`,
`0 < dSigma`, `0 < eSigma`, `0 < sigmaMin < sigmaMax`, and positive weights summing to `1`. -/
@[expose] def MaesParams.IsAdmissible {mSel lam : ℕ} (cfg : MaesParams mSel lam) : Prop :=
  1 ≤ mSel ∧ mSel ≤ lam ∧ cfg.penaltyParams.IsAdmissible ∧
    0 < cfg.pMin ∧ cfg.pMin < cfg.pMax ∧
    0 < cfg.cSigma ∧ cfg.cSigma ≤ 1 ∧ 0 < cfg.dSigma ∧ 0 < cfg.eSigma ∧
    0 < cfg.sigmaMin ∧ cfg.sigmaMin < cfg.sigmaMax ∧
    (∀ r : Fin mSel, 0 < cfg.weights r) ∧ (∑ r : Fin mSel, cfg.weights r = 1)

/-- Characterization of `MaesParams.IsAdmissible`. -/
@[simp, grind =]
theorem MaesParams.isAdmissible_iff {mSel lam : ℕ} (cfg : MaesParams mSel lam) :
    cfg.IsAdmissible ↔
      1 ≤ mSel ∧ mSel ≤ lam ∧ cfg.penaltyParams.IsAdmissible ∧
        0 < cfg.pMin ∧ cfg.pMin < cfg.pMax ∧
        0 < cfg.cSigma ∧ cfg.cSigma ≤ 1 ∧ 0 < cfg.dSigma ∧ 0 < cfg.eSigma ∧
        0 < cfg.sigmaMin ∧ cfg.sigmaMin < cfg.sigmaMax ∧
        (∀ r : Fin mSel, 0 < cfg.weights r) ∧ (∑ r : Fin mSel, cfg.weights r = 1) := by
  cases cfg
  exact Iff.rfl

namespace MaesParams

variable {mSel lam : ℕ} {cfg : MaesParams mSel lam}

/-- Lower bound `1 ≤ mSel` from admissible `MAES` parameters. -/
theorem IsAdmissible.one_le_mSel (h : cfg.IsAdmissible) : 1 ≤ mSel := h.1

/-- Selection bound `mSel ≤ lam` from admissible `MAES` parameters. -/
theorem IsAdmissible.mSel_le_lam (h : cfg.IsAdmissible) : mSel ≤ lam := h.2.1

/-- Penalty parameter admissibility from admissible `MAES` parameters. -/
theorem IsAdmissible.penaltyParams_isAdmissible (h : cfg.IsAdmissible) :
    cfg.penaltyParams.IsAdmissible := h.2.2.1

/-- Strict positivity of `pMin` from admissible `MAES` parameters. -/
theorem IsAdmissible.pMin_pos (h : cfg.IsAdmissible) : 0 < cfg.pMin := h.2.2.2.1

/-- Strict ordering `pMin < pMax` from admissible `MAES` parameters. -/
theorem IsAdmissible.pMin_lt_pMax (h : cfg.IsAdmissible) : cfg.pMin < cfg.pMax := h.2.2.2.2.1

/-- Non-strict ordering `pMin ≤ pMax` from admissible `MAES` parameters. -/
theorem IsAdmissible.pMin_le_pMax (h : cfg.IsAdmissible) : cfg.pMin ≤ cfg.pMax :=
  h.pMin_lt_pMax.le

/-- Strict positivity of `cSigma` from admissible `MAES` parameters. -/
theorem IsAdmissible.cSigma_pos (h : cfg.IsAdmissible) : 0 < cfg.cSigma := h.2.2.2.2.2.1

/-- Upper bound `cSigma ≤ 1` from admissible `MAES` parameters. -/
theorem IsAdmissible.cSigma_le_one (h : cfg.IsAdmissible) : cfg.cSigma ≤ 1 := h.2.2.2.2.2.2.1

/-- Strict positivity of `dSigma` from admissible `MAES` parameters. -/
theorem IsAdmissible.dSigma_pos (h : cfg.IsAdmissible) : 0 < cfg.dSigma := h.2.2.2.2.2.2.2.1

/-- Strict positivity of `eSigma` from admissible `MAES` parameters. -/
theorem IsAdmissible.eSigma_pos (h : cfg.IsAdmissible) : 0 < cfg.eSigma :=
  h.2.2.2.2.2.2.2.2.1

/-- Strict positivity of `sigmaMin` from admissible `MAES` parameters. -/
theorem IsAdmissible.sigmaMin_pos (h : cfg.IsAdmissible) : 0 < cfg.sigmaMin :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Strict ordering `sigmaMin < sigmaMax` from admissible `MAES` parameters. -/
theorem IsAdmissible.sigmaMin_lt_sigmaMax (h : cfg.IsAdmissible) : cfg.sigmaMin < cfg.sigmaMax :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- Non-strict ordering `sigmaMin ≤ sigmaMax` from admissible `MAES` parameters. -/
theorem IsAdmissible.sigmaMin_le_sigmaMax (h : cfg.IsAdmissible) : cfg.sigmaMin ≤ cfg.sigmaMax :=
  h.sigmaMin_lt_sigmaMax.le

/-- Strict positivity of recombination weights from admissible `MAES` parameters. -/
theorem IsAdmissible.weights_pos (h : cfg.IsAdmissible) (r : Fin mSel) : 0 < cfg.weights r :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 r

/-- Unit sum of recombination weights from admissible `MAES` parameters. -/
theorem IsAdmissible.sum_weights_eq_one (h : cfg.IsAdmissible) :
    ∑ r : Fin mSel, cfg.weights r = 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

end MaesParams

/-- Iteration state of `MAES` with diagonal conjugacy-based scaling over index type `ι`. -/
@[ext]
structure MaesState (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Current recombination mean vector `x_k^{rec}`. -/
  xRec : EuclideanSpace ℝ ι
  /-- Current global mutation step size `σ_k`. -/
  sigma : ℝ
  /-- Safeguarded diagonal Hessian approximation entries `p_k`. -/
  pVec : EuclideanSpace ℝ ι
  /-- Previous normalized recombination displacement direction `d_{k-1}`. -/
  dPrev : EuclideanSpace ℝ ι
  /-- Cumulative step-size evolution path `p_{σ,k}`. -/
  pSigma : EuclideanSpace ℝ ι

/-- State invariant predicate asserting that `st.sigma` lies in `[cfg.sigmaMin, cfg.sigmaMax]` and
every entry of `st.pVec` lies in `[cfg.pMin, cfg.pMax]`. -/
@[expose] def MaesState.IsInvariant {ι : Type*} [Fintype ι] [DecidableEq ι] {mSel lam : ℕ}
    (st : MaesState ι) (cfg : MaesParams mSel lam) : Prop :=
  (cfg.sigmaMin ≤ st.sigma ∧ st.sigma ≤ cfg.sigmaMax) ∧
    (∀ i : ι, cfg.pMin ≤ st.pVec i ∧ st.pVec i ≤ cfg.pMax)

/-- Definitional unfolding of `MaesState.IsInvariant`. -/
theorem MaesState.isInvariant_def {ι : Type*} [Fintype ι] [DecidableEq ι] {mSel lam : ℕ}
    (st : MaesState ι) (cfg : MaesParams mSel lam) :
    st.IsInvariant cfg ↔
      (cfg.sigmaMin ≤ st.sigma ∧ st.sigma ≤ cfg.sigmaMax) ∧
        (∀ i : ι, cfg.pMin ≤ st.pVec i ∧ st.pVec i ≤ cfg.pMax) := by
  cases st
  cases cfg
  exact Iff.rfl

/-- Characterization of `MaesState.IsInvariant`. -/
@[simp, grind =]
theorem MaesState.isInvariant_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {mSel lam : ℕ}
    (st : MaesState ι) (cfg : MaesParams mSel lam) :
    st.IsInvariant cfg ↔
      (cfg.sigmaMin ≤ st.sigma ∧ st.sigma ≤ cfg.sigmaMax) ∧
        (∀ i : ι, cfg.pMin ≤ st.pVec i ∧ st.pVec i ≤ cfg.pMax) := by
  cases st
  cases cfg
  exact Iff.rfl

namespace MaesState

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mSel lam : ℕ}
  {st : MaesState ι} {cfg : MaesParams mSel lam}

/-- Step-size safeguard bounds from `st.IsInvariant cfg`. -/
theorem IsInvariant.sigma_bounds (hst : st.IsInvariant cfg) :
    cfg.sigmaMin ≤ st.sigma ∧ st.sigma ≤ cfg.sigmaMax :=
  hst.1

/-- Coordinatewise diagonal entry safeguard bounds from `st.IsInvariant cfg`. -/
theorem IsInvariant.pVec_bounds (hst : st.IsInvariant cfg) (i : ι) :
    cfg.pMin ≤ st.pVec i ∧ st.pVec i ≤ cfg.pMax :=
  hst.2 i

/-- Strict positivity of every diagonal entry `st.pVec i` under admissible `cfg` and invariant
`st`. -/
theorem IsInvariant.pVec_pos (hst : st.IsInvariant cfg) (hcfg : cfg.IsAdmissible) (i : ι) :
    0 < st.pVec i :=
  hcfg.pMin_pos.trans_le (hst.pVec_bounds i).1

/-- Nonvanishing of every diagonal entry `st.pVec i` under admissible `cfg` and invariant `st`. -/
theorem IsInvariant.pVec_ne_zero (hst : st.IsInvariant cfg) (hcfg : cfg.IsAdmissible) (i : ι) :
    st.pVec i ≠ 0 :=
  (hst.pVec_pos hcfg i).ne'

/-- Strict positivity of `st.sigma` under admissible `cfg` and invariant `st`. -/
theorem IsInvariant.sigma_pos (hst : st.IsInvariant cfg) (hcfg : cfg.IsAdmissible) :
    0 < st.sigma :=
  hcfg.sigmaMin_pos.trans_le hst.sigma_bounds.1

/-- Nonvanishing of `st.sigma` under admissible `cfg` and invariant `st`. -/
theorem IsInvariant.sigma_ne_zero (hst : st.IsInvariant cfg) (hcfg : cfg.IsAdmissible) :
    st.sigma ≠ 0 :=
  (hst.sigma_pos hcfg).ne'

/-- Safeguarding a candidate step size `sigmaHat` and candidate diagonal vector `pHat` yields an
invariant `MaesState` whenever `cfg` is admissible. -/
theorem isInvariant_mk_of_safeguard (hcfg : cfg.IsAdmissible)
    (xRec dPrev pSigma pHat : EuclideanSpace ℝ ι) (sigmaHat : ℝ) :
    MaesState.IsInvariant
      { xRec := xRec
        sigma := safeguardEntry cfg.sigmaMin cfg.sigmaMax sigmaHat
        pVec := componentwiseSafeguard cfg.pMin cfg.pMax pHat
        dPrev := dPrev
        pSigma := pSigma }
      cfg := by
  rw [MaesState.isInvariant_iff]
  exact ⟨safeguardEntry_mem_Icc hcfg.sigmaMin_le_sigmaMax sigmaHat,
    fun i ↦ componentwiseSafeguard_bounds hcfg.pMin_le_pMax pHat i⟩

end MaesState

end SafeguardAndMaes

/-! ### Non-degenerate `Fin 2` witnesses -/

section Witnesses

/-- Concrete non-degenerate `MAES` configuration on `mSel = 2`, `lam = 4` using the cubic rule
`(p, z) = (1, 1)` with `rho = 1 / 2`, `mu = 2`, and non-uniform weights `(2 / 3, 1 / 3)`. -/
@[expose] noncomputable def finTwoMaesParamsWitness : MaesParams 2 4 where
  rule := .cubic
  rho := 1 / 2
  mu := 2
  pMin := 1 / 4
  pMax := 8
  cSigma := 1 / 2
  dSigma := 2
  eSigma := 1
  sigmaMin := 1 / 10
  sigmaMax := 10
  weights := ![2 / 3, 1 / 3]

/-- Concrete non-degenerate `MAES` state on `Fin 2` with non-identity diagonal vector
`pVec = ![2, 4]` and step size `sigma = 3 / 2`. -/
@[expose] noncomputable def finTwoMaesStateWitness : MaesState (Fin 2) where
  xRec := WithLp.toLp 2 ![1, -2]
  sigma := 3 / 2
  pVec := WithLp.toLp 2 ![2, 4]
  dPrev := WithLp.toLp 2 ![1, -1]
  pSigma := WithLp.toLp 2 ![1 / 2, 1 / 4]

/-- The penalty parameters induced by `finTwoMaesParamsWitness` satisfy
`PenaltyParams.IsAdmissible`. -/
theorem finTwoMaesParamsWitness_penalty_isAdmissible :
    finTwoMaesParamsWitness.penaltyParams.IsAdmissible := by
  rw [MaesParams.penaltyParams_def, finTwoMaesParamsWitness]
  exact ConjugacyRule.isAdmissible_toPenaltyParams_cubic (by norm_num) (by norm_num)

/-- The `Fin 2` configuration `finTwoMaesParamsWitness` satisfies `MaesParams.IsAdmissible`. -/
theorem finTwoMaesParamsWitness_isAdmissible :
    finTwoMaesParamsWitness.IsAdmissible := by
  rw [MaesParams.isAdmissible_iff]
  refine ⟨by decide, by decide, finTwoMaesParamsWitness_penalty_isAdmissible, ?_⟩
  simp only [finTwoMaesParamsWitness, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun r ↦ ?_, by norm_num⟩
  fin_cases r <;> norm_num

/-- The `Fin 2` state `finTwoMaesStateWitness` satisfies `MaesState.IsInvariant` relative to
`finTwoMaesParamsWitness`. -/
theorem finTwoMaesStateWitness_isInvariant :
    finTwoMaesStateWitness.IsInvariant finTwoMaesParamsWitness := by
  rw [MaesState.isInvariant_iff]
  simp only [finTwoMaesStateWitness, finTwoMaesParamsWitness]
  refine ⟨by norm_num, fun i ↦ ?_⟩
  fin_cases i <;> norm_num

/-- Non-trivial evaluation of `matrixPenaltyObj_diagonal_eq` on `finTwoMaesParamsWitness` and
`finTwoMaesStateWitness` with `dCurr = ![2, 3]` and `pNext = ![3, 1]`, yielding the exact
nonzero objective value `1581 / 64`. -/
theorem finTwo_matrixPenaltyObj_diagonal_witness :
    let dCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let pNext : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
    matrixPenaltyObj finTwoMaesParamsWitness.penaltyParams finTwoMaesStateWitness.pVec
        finTwoMaesStateWitness.dPrev dCurr (Matrix.diagonal (fun i ↦ pNext i)) =
      penaltyObj finTwoMaesParamsWitness.penaltyParams finTwoMaesStateWitness.pVec
        (hadamardProd finTwoMaesStateWitness.dPrev dCurr) pNext ∧
    penaltyObj finTwoMaesParamsWitness.penaltyParams finTwoMaesStateWitness.pVec
        (hadamardProd finTwoMaesStateWitness.dPrev dCurr) pNext = 1581 / 64 := by
  intro dCurr pNext
  have hp : ∀ i : Fin 2, finTwoMaesStateWitness.pVec i ≠ 0 :=
    fun i ↦ finTwoMaesStateWitness_isInvariant.pVec_ne_zero finTwoMaesParamsWitness_isAdmissible i
  refine ⟨matrixPenaltyObj_diagonal_eq finTwoMaesParamsWitness.penaltyParams hp
    finTwoMaesStateWitness.dPrev dCurr pNext, ?_⟩
  rw [penaltyObj_def, ← phiFrob_eq_norm_sq, phiFrob_eq_sum_sq]
  have hinvNorm : ‖pNext - invVec finTwoMaesStateWitness.pVec‖ ^ 2 =
      ∑ i : Fin 2, (pNext i - (finTwoMaesStateWitness.pVec i)⁻¹) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hinvNorm, ← conjugacyVal_def, conjugacyVal_eq_sum]
  simp only [MaesParams.penaltyParams_def, PenaltyParams.order_def, finTwoMaesParamsWitness,
    ConjugacyRule.toPenaltyParams_cubic, finTwoMaesStateWitness, dCurr, pNext,
    Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Witnesses

end Papers.arxiv_2606_20304
