module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain-Sol Sznitman, Klaus Widmayer, "On
   Large Drift Enhancement for the Relaxation Time of Averages", arXiv:2610.12425,
   https://arxiv.org/abs/2610.12425v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Monoid

/-!
# Abstract Spectral and Antisymmetric Drift Setup

Formalizes the abstract Hilbert-space framework of Section 1 of Alain-Sol Sznitman and
Klaus Widmayer, *On Large Drift Enhancement for the Relaxation Time of Averages*
(`arXiv:2610.12425`, 2026): a separable real Hilbert space `H`, an orthonormal eigenbasis
`(φ_k)_{k ≥ 1}` with non-decreasing positive eigenvalues `λ_k → ∞`, the associated Sobolev
subspaces `H¹` and `H²`, the negative self-adjoint operator `D`, an antisymmetric drift
operator `B : H¹ →ₗ[ℝ] H` satisfying the first-order and commutator bounds, and the squared
singular value gap `γ_a = inf {‖(D + a B) f‖² : f ∈ H², ‖f‖ = 1}`.

## Main declarations

- `Papers.arxiv_2610_12425.memH1`, `Papers.arxiv_2610_12425.memH2`: spectral `H¹` and `H²`
  membership predicates.
- `Papers.arxiv_2610_12425.h1Submodule`, `Papers.arxiv_2610_12425.h2Submodule`: the Sobolev
  subspaces `H¹` and `H²` as `Submodule ℝ H`.
- `Papers.arxiv_2610_12425.normSqH1`, `Papers.arxiv_2610_12425.normH1`,
  `Papers.arxiv_2610_12425.normSqH2`, `Papers.arxiv_2610_12425.normH2`: `H¹` and `H²` norms.
- `Papers.arxiv_2610_12425.diffusionOp`: the self-adjoint negative operator `D : H² →ₗ[ℝ] H`.
- `Papers.arxiv_2610_12425.AbstractSetup`: the full abstract analytic setup of Section 1.
- `Papers.arxiv_2610_12425.AbstractSetup.singularValueGapSq`: the squared singular value gap
  `γ_a` of `L_a = D + a B`.
- `Papers.arxiv_2610_12425.AbstractSetup.lowestSingularValue`: `s(L_a) = √γ_a`.

## Source correspondence

- Equations `(1.1)`–`(1.3)`: `AbstractSetup.normSqH2_eq_norm_D_sq`,
  `AbstractSetup.normSqH1_eq_neg_inner_D`, `AbstractSetup.B_bound_H1`,
  `AbstractSetup.DB_bound`.
- Equations `(1.5)` and `(1.32)`: `AbstractSetup.singularValueGapSq`,
  `AbstractSetup.lowestSingularValue`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2610_12425

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A vector `f : H` lies in `H¹` when `∑' k, λ_k * (⟪φ_k, f⟫)² < ∞`. -/
@[expose] def memH1 (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) : Prop :=
  Summable fun k ↦ eigenval k * (basis.repr f k) ^ 2

theorem memH1_iff (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) :
    memH1 eigenval basis f ↔ Summable fun k ↦ eigenval k * (basis.repr f k) ^ 2 :=
  Iff.rfl

/-- A vector `f : H` lies in `H²` when `∑' k, λ_k² * (⟪φ_k, f⟫)² < ∞`. -/
@[expose] def memH2 (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) : Prop :=
  Summable fun k ↦ (eigenval k) ^ 2 * (basis.repr f k) ^ 2

/-- Squared `H¹` norm `‖f‖₁² = ∑' k, λ_k * (⟪φ_k, f⟫)²`. -/
@[expose] def normSqH1 (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) : ℝ :=
  ∑' k, eigenval k * (basis.repr f k) ^ 2

theorem normSqH1_def (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) :
    normSqH1 eigenval basis f = ∑' k, eigenval k * (basis.repr f k) ^ 2 :=
  rfl

/-- `H¹` norm `‖f‖₁ = √(‖f‖₁²)`. -/
def normH1 (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) : ℝ :=
  Real.sqrt (normSqH1 eigenval basis f)

/-- `H¹` inner product `⟪f, g⟫₁ = ∑' k, λ_k * ⟪φ_k, f⟫ * ⟪φ_k, g⟫`. -/
def innerH1 (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f g : H) : ℝ :=
  ∑' k, eigenval k * basis.repr f k * basis.repr g k

/-- Squared `H²` norm `‖f‖₂² = ∑' k, λ_k² * (⟪φ_k, f⟫)²`. -/
@[expose] def normSqH2 (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) : ℝ :=
  ∑' k, (eigenval k) ^ 2 * (basis.repr f k) ^ 2

theorem normSqH2_def (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) :
    normSqH2 eigenval basis f = ∑' k, (eigenval k) ^ 2 * (basis.repr f k) ^ 2 :=
  rfl

/-- `H²` norm `‖f‖₂ = √(‖f‖₂²)`. -/
def normH2 (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) : ℝ :=
  Real.sqrt (normSqH2 eigenval basis f)

/-- `H²` inner product `⟪f, g⟫₂ = ∑' k, λ_k² * ⟪φ_k, f⟫ * ⟪φ_k, g⟫`. -/
def innerH2 (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f g : H) : ℝ :=
  ∑' k, (eigenval k) ^ 2 * basis.repr f k * basis.repr g k

/-- Positivity of every eigenvalue `λ_k` from `0 < λ_0` and monotonicity. -/
theorem eigenval_pos {eigenval : ℕ → ℝ} (h0 : 0 < eigenval 0) (hmono : Monotone eigenval)
    (k : ℕ) : 0 < eigenval k :=
  lt_of_lt_of_le h0 (hmono (Nat.zero_le k))

/-- Lower bound `λ_0 ≤ λ_k` from monotonicity. -/
theorem eigenval_zero_le {eigenval : ℕ → ℝ} (hmono : Monotone eigenval) (k : ℕ) :
    eigenval 0 ≤ eigenval k :=
  hmono (Nat.zero_le k)

/-- Nonnegativity of `normSqH1` when eigenvalues are nonnegative. -/
theorem normSqH1_nonneg {eigenval : ℕ → ℝ} (h0 : 0 < eigenval 0) (hmono : Monotone eigenval)
    (basis : HilbertBasis ℕ ℝ H) (f : H) : 0 ≤ normSqH1 eigenval basis f :=
  tsum_nonneg fun k ↦ mul_nonneg (eigenval_pos h0 hmono k).le (sq_nonneg _)

/-- Nonnegativity of `normSqH2` when eigenvalues are nonnegative. -/
theorem normSqH2_nonneg (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) :
    0 ≤ normSqH2 eigenval basis f :=
  tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp]
theorem normH1_sq {eigenval : ℕ → ℝ} (h0 : 0 < eigenval 0) (hmono : Monotone eigenval)
    (basis : HilbertBasis ℕ ℝ H) (f : H) :
    (normH1 eigenval basis f) ^ 2 = normSqH1 eigenval basis f :=
  Real.sq_sqrt (normSqH1_nonneg h0 hmono basis f)

@[simp]
theorem normH2_sq (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) :
    (normH2 eigenval basis f) ^ 2 = normSqH2 eigenval basis f :=
  Real.sq_sqrt (normSqH2_nonneg eigenval basis f)

theorem normH1_nonneg (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) :
    0 ≤ normH1 eigenval basis f :=
  Real.sqrt_nonneg _

theorem normH2_nonneg (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (f : H) :
    0 ≤ normH2 eigenval basis f :=
  Real.sqrt_nonneg _

/-- The subspace `H¹` of `H` formed by vectors with finite `H¹` norm. -/
@[expose] def h1Submodule {eigenval : ℕ → ℝ} (h0 : 0 < eigenval 0) (hmono : Monotone eigenval)
    (basis : HilbertBasis ℕ ℝ H) : Submodule ℝ H where
  carrier := {f | memH1 eigenval basis f}
  zero_mem' := by
    simp [memH1, summable_zero]
  add_mem' {f g} hf hg := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (eigenval_pos h0 hmono k).le (sq_nonneg _))
      (fun k ↦ ?_) ((hf.add hg).mul_left 2)
    have hsq : (basis.repr (f + g) k) ^ 2 ≤ 2 * ((basis.repr f k) ^ 2 + (basis.repr g k) ^ 2) := by
      rw [map_add, lp.coeFn_add, Pi.add_apply]
      nlinarith [sq_nonneg (basis.repr f k - basis.repr g k)]
    calc eigenval k * (basis.repr (f + g) k) ^ 2
        ≤ eigenval k * (2 * ((basis.repr f k) ^ 2 + (basis.repr g k) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (eigenval_pos h0 hmono k).le
      _ = 2 * (eigenval k * (basis.repr f k) ^ 2 + eigenval k * (basis.repr g k) ^ 2) := by ring
  smul_mem' c {f} hf := by
    change Summable fun k ↦ eigenval k * (basis.repr (c • f) k) ^ 2
    have heq : (fun k ↦ eigenval k * (basis.repr (c • f) k) ^ 2) =
        fun k ↦ c ^ 2 * (eigenval k * (basis.repr f k) ^ 2) := by
      ext k
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hf.mul_left (c ^ 2)

/-- The subspace `H²` of `H` formed by vectors with finite `H²` norm. -/
@[expose] def h2Submodule (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) : Submodule ℝ H where
  carrier := {f | memH2 eigenval basis f}
  zero_mem' := by
    simp [memH2, summable_zero]
  add_mem' {f g} hf hg := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k ↦ ?_) ((hf.add hg).mul_left 2)
    have hsq : (basis.repr (f + g) k) ^ 2 ≤ 2 * ((basis.repr f k) ^ 2 + (basis.repr g k) ^ 2) := by
      rw [map_add, lp.coeFn_add, Pi.add_apply]
      nlinarith [sq_nonneg (basis.repr f k - basis.repr g k)]
    calc (eigenval k) ^ 2 * (basis.repr (f + g) k) ^ 2
        ≤ (eigenval k) ^ 2 * (2 * ((basis.repr f k) ^ 2 + (basis.repr g k) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = 2 * ((eigenval k) ^ 2 * (basis.repr f k) ^ 2 +
            (eigenval k) ^ 2 * (basis.repr g k) ^ 2) := by ring
  smul_mem' c {f} hf := by
    change Summable fun k ↦ (eigenval k) ^ 2 * (basis.repr (c • f) k) ^ 2
    have heq : (fun k ↦ (eigenval k) ^ 2 * (basis.repr (c • f) k) ^ 2) =
        fun k ↦ c ^ 2 * ((eigenval k) ^ 2 * (basis.repr f k) ^ 2) := by
      ext k
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hf.mul_left (c ^ 2)

/-- Every `f ∈ H²` belongs to `H¹`, since `λ_k ≤ λ_0⁻¹ * λ_k²`. -/
theorem memH1_of_memH2 {eigenval : ℕ → ℝ} (h0 : 0 < eigenval 0) (hmono : Monotone eigenval)
    {basis : HilbertBasis ℕ ℝ H} {f : H} (hf : memH2 eigenval basis f) :
    memH1 eigenval basis f := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (eigenval_pos h0 hmono k).le (sq_nonneg _))
    (fun k ↦ ?_) (hf.mul_left (eigenval 0)⁻¹)
  have hk : eigenval 0 ≤ eigenval k := eigenval_zero_le hmono k
  have hk_pos : 0 < eigenval k := eigenval_pos h0 hmono k
  have hle : eigenval k ≤ (eigenval 0)⁻¹ * (eigenval k) ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ h0]
    nlinarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Inclusion `H² ≤ H¹`. -/
theorem h2Submodule_le_h1Submodule {eigenval : ℕ → ℝ} (h0 : 0 < eigenval 0)
    (hmono : Monotone eigenval) (basis : HilbertBasis ℕ ℝ H) :
    h2Submodule eigenval basis ≤ h1Submodule h0 hmono basis :=
  fun _ hf ↦ memH1_of_memH2 h0 hmono hf

/-- Coercion from `H²` to `H¹`. -/
@[expose] def h2ToH1 {eigenval : ℕ → ℝ} (h0 : 0 < eigenval 0) (hmono : Monotone eigenval)
    (basis : HilbertBasis ℕ ℝ H) :
    h2Submodule eigenval basis →ₗ[ℝ] h1Submodule h0 hmono basis :=
  Submodule.inclusion (h2Submodule_le_h1Submodule h0 hmono basis)

@[simp]
theorem coe_h2ToH1 {eigenval : ℕ → ℝ} (h0 : 0 < eigenval 0) (hmono : Monotone eigenval)
    (basis : HilbertBasis ℕ ℝ H) (f : h2Submodule eigenval basis) :
    ((h2ToH1 h0 hmono basis f : h1Submodule h0 hmono basis) : H) = (f : H) :=
  rfl

/-- Parseval identity `‖f‖² = ∑' k, (⟪φ_k, f⟫)²` in `H`. -/
theorem norm_sq_eq_tsum_repr (basis : HilbertBasis ℕ ℝ H) (f : H) :
    ‖f‖ ^ 2 = ∑' k, (basis.repr f k) ^ 2 := by
  have h1 : ‖f‖ ^ 2 = ⟪f, f⟫_ℝ := (real_inner_self_eq_norm_sq f).symm
  rw [h1, ← basis.tsum_inner_mul_inner f f]
  refine tsum_congr fun k ↦ ?_
  rw [basis.repr_apply_apply, real_inner_comm]
  ring

/-- Inner product identity `⟪f, g⟫ = ∑' k, ⟪φ_k, f⟫ * ⟪φ_k, g⟫` in `H`. -/
theorem inner_eq_tsum_repr (basis : HilbertBasis ℕ ℝ H) (f g : H) :
    ⟪f, g⟫_ℝ = ∑' k, basis.repr f k * basis.repr g k := by
  rw [← basis.tsum_inner_mul_inner f g]
  refine tsum_congr fun k ↦ ?_
  rw [basis.repr_apply_apply, basis.repr_apply_apply, real_inner_comm f (basis k)]

/-- Square-summability of Fourier coefficients `⟪φ_k, f⟫`. -/
theorem summable_repr_sq (basis : HilbertBasis ℕ ℝ H) (f : H) :
    Summable fun k ↦ (basis.repr f k) ^ 2 := by
  have hmem := (lp.memℓp (basis.repr f)).summable
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using hmem

/-- Poincaré-type bound `λ_0 * ‖f‖² ≤ ‖f‖₁²` for `f ∈ H¹`. -/
theorem eigenval_zero_mul_norm_sq_le_normSqH1 {eigenval : ℕ → ℝ} (hmono : Monotone eigenval)
    {basis : HilbertBasis ℕ ℝ H} {f : H} (hf : memH1 eigenval basis f) :
    eigenval 0 * ‖f‖ ^ 2 ≤ normSqH1 eigenval basis f := by
  rw [norm_sq_eq_tsum_repr basis f, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_repr_sq basis f).mul_left _) hf
  exact mul_le_mul_of_nonneg_right (eigenval_zero_le hmono k) (sq_nonneg _)

/-- Poincaré-type bound `λ_0 * ‖f‖₁² ≤ ‖f‖₂²` for `f ∈ H²`. -/
theorem eigenval_zero_mul_normSqH1_le_normSqH2 {eigenval : ℕ → ℝ} (h0 : 0 < eigenval 0)
    (hmono : Monotone eigenval) {basis : HilbertBasis ℕ ℝ H} {f : H}
    (hf : memH2 eigenval basis f) :
    eigenval 0 * normSqH1 eigenval basis f ≤ normSqH2 eigenval basis f := by
  rw [normSqH1, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) ((memH1_of_memH2 h0 hmono hf).mul_left _) hf
  have hk := eigenval_zero_le hmono k
  have hsq := sq_nonneg (basis.repr f k)
  calc eigenval 0 * (eigenval k * (basis.repr f k) ^ 2)
      = (eigenval 0 * eigenval k) * (basis.repr f k) ^ 2 := by ring
    _ ≤ (eigenval k) ^ 2 * (basis.repr f k) ^ 2 := by
      gcongr
      nlinarith

/-- Spectral sequence `k ↦ -λ_k * ⟪φ_k, f⟫` in `ℓ²(ℕ, ℝ)` for `f ∈ H²`. -/
@[expose] def diffusionSeq (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H)
    (f : h2Submodule eigenval basis) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k ↦ -eigenval k * basis.repr f k, by
    change Memℓp (fun k ↦ -eigenval k * basis.repr f k) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine f.2.congr fun k ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    ring⟩

@[simp]
theorem diffusionSeq_apply (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H)
    (f : h2Submodule eigenval basis) (k : ℕ) :
    diffusionSeq eigenval basis f k = -eigenval k * basis.repr f k :=
  rfl

/-- The self-adjoint negative operator `D : H² →ₗ[ℝ] H` defined by `D φ_k = -λ_k φ_k`. -/
def diffusionOp (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) :
    h2Submodule eigenval basis →ₗ[ℝ] H where
  toFun f := basis.repr.symm (diffusionSeq eigenval basis f)
  map_add' f g := by
    rw [← map_add]
    congr 1
    ext k
    simp only [diffusionSeq, lp.coeFn_add, Pi.add_apply, Submodule.coe_add, map_add]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext k
    simp only [diffusionSeq, lp.coeFn_smul, Pi.smul_apply, Submodule.coe_smul, map_smul,
      smul_eq_mul]
    ring

@[simp]
theorem repr_diffusionOp (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H)
    (f : h2Submodule eigenval basis) (k : ℕ) :
    basis.repr (diffusionOp eigenval basis f) k = -eigenval k * basis.repr f k := by
  simp [diffusionOp, diffusionSeq]

/-- First identity in `(1.1)`: `‖f‖₂² = ‖D f‖²` for `f ∈ H²`. -/
theorem normSqH2_eq_norm_diffusionOp_sq (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H)
    (f : h2Submodule eigenval basis) :
    normSqH2 eigenval basis f = ‖diffusionOp eigenval basis f‖ ^ 2 := by
  rw [norm_sq_eq_tsum_repr basis]
  refine tsum_congr fun k ↦ ?_
  rw [repr_diffusionOp]
  ring

/-- Second identity in `(1.1)`: `‖f‖₁² = -⟪D f, f⟫` for `f ∈ H²`. -/
theorem normSqH1_eq_neg_inner_diffusionOp (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H)
    (f : h2Submodule eigenval basis) :
    normSqH1 eigenval basis f = -⟪diffusionOp eigenval basis f, (f : H)⟫_ℝ := by
  rw [inner_eq_tsum_repr basis, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rw [repr_diffusionOp]
  ring

/-- Finite Fourier truncation of `f : H` onto modes `< N`. -/
def fourierTrunc (basis : HilbertBasis ℕ ℝ H) (N : ℕ) (f : H) : H :=
  ∑ k ∈ Finset.range N, basis.repr f k • basis k

@[simp]
theorem repr_fourierTrunc (basis : HilbertBasis ℕ ℝ H) (N : ℕ) (f : H) (k : ℕ) :
    basis.repr (fourierTrunc basis N f) k = if k < N then basis.repr f k else 0 := by
  classical
  simp only [fourierTrunc, map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis.repr_self, lp.single_apply]
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk]
    · intro hkN
      exact absurd (Finset.mem_range.mpr hk) hkN
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro b hb
    have hbk : b ≠ k := by
      intro h
      subst h
      exact hk (Finset.mem_range.mp hb)
    simp [hbk]

/-- Every finite Fourier truncation belongs to `H²`. -/
theorem fourierTrunc_memH2 (eigenval : ℕ → ℝ) (basis : HilbertBasis ℕ ℝ H) (N : ℕ) (f : H) :
    memH2 eigenval basis (fourierTrunc basis N f) := by
  refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [repr_fourierTrunc]
  simp [hk]

/-! ## The Abstract Drift-Diffusion Setup -/

/-- The abstract Hilbert-space framework of Section 1 of Sznitman–Widmayer (`arXiv:2610.12425`):
a separable real Hilbert space `H`, an orthonormal eigenbasis `(φ_k)` with positive
non-decreasing eigenvalues `λ_k → ∞`, and an antisymmetric operator `B : H¹ →ₗ[ℝ] H`
satisfying `(1.2)` and `(1.3)`. -/
structure AbstractSetup where
  /-- Ambient separable real Hilbert space (playing the role of `L²₀(μ)`). -/
  H : Type*
  /-- Normed additive commutative group structure on `H`. -/
  [normedAddCommGroup : NormedAddCommGroup H]
  /-- Real inner product space structure on `H`. -/
  [innerProductSpace : InnerProductSpace ℝ H]
  /-- Completeness of `H`. -/
  [completeSpace : CompleteSpace H]
  /-- Non-decreasing sequence of positive eigenvalues `λ_k → ∞` of `-D`. -/
  eigenval : ℕ → ℝ
  /-- Strict positivity of the lowest eigenvalue `λ_0 > 0`. -/
  eigenval_zero_pos : 0 < eigenval 0
  /-- Monotonicity `λ_k ≤ λ_{k+1}`. -/
  eigenval_monotone : Monotone eigenval
  /-- Divergence `λ_k → ∞` as `k → ∞`. -/
  eigenval_tendsto : Tendsto eigenval atTop atTop
  /-- Orthonormal eigenbasis `(φ_k)` of `H`. -/
  basis : HilbertBasis ℕ ℝ H
  /-- Antisymmetric drift operator `B : H¹ →ₗ[ℝ] H`. -/
  B : h1Submodule eigenval_zero_pos eigenval_monotone basis →ₗ[ℝ] H
  /-- Antisymmetry `⟪B f, g⟫ = -⟪f, B g⟫` for all `f, g ∈ H¹`. -/
  B_antisymm : ∀ f g : h1Submodule eigenval_zero_pos eigenval_monotone basis,
    ⟪B f, (g : H)⟫_ℝ = -⟪(f : H), B g⟫_ℝ
  /-- Constant `c_* > 0` in `(1.2)`. -/
  c₁ : ℝ
  c₁_pos : 0 < c₁
  /-- First-order domination `(1.2)`: `‖B f‖ ≤ c_* ‖f‖₁` for all `f ∈ H¹`. -/
  B_bound_H1 : ∀ f : h1Submodule eigenval_zero_pos eigenval_monotone basis,
    ‖B f‖ ≤ c₁ * normH1 eigenval basis f
  /-- Constant `c_{**} > 0` in `(1.3)`. -/
  c₂ : ℝ
  c₂_pos : 0 < c₂
  /-- Commutator-type bound `(1.3)`: `|⟪D f, B f⟫| ≤ c_{**} ‖f‖₁²` for all `f ∈ H²`. -/
  DB_bound : ∀ f : h2Submodule eigenval basis,
    |⟪diffusionOp eigenval basis f,
      B (h2ToH1 eigenval_zero_pos eigenval_monotone basis f)⟫_ℝ| ≤
        c₂ * normSqH1 eigenval basis f

attribute [scoped instance] AbstractSetup.normedAddCommGroup AbstractSetup.innerProductSpace
  AbstractSetup.completeSpace

namespace AbstractSetup

variable (S : AbstractSetup)

/-- The first-order Sobolev space `H¹` attached to `S`. -/
abbrev H1 : Submodule ℝ S.H :=
  h1Submodule S.eigenval_zero_pos S.eigenval_monotone S.basis

/-- The second-order Sobolev space `H²` attached to `S`. -/
abbrev H2 : Submodule ℝ S.H :=
  h2Submodule S.eigenval S.basis

/-- Canonical inclusion `H² →ₗ[ℝ] H¹`. -/
@[expose] def toH1 : S.H2 →ₗ[ℝ] S.H1 :=
  h2ToH1 S.eigenval_zero_pos S.eigenval_monotone S.basis

/-- Every `f ∈ H²` belongs to `H¹`. -/
theorem memH1_of_H2 (f : S.H2) : memH1 S.eigenval S.basis (f : S.H) :=
  memH1_of_memH2 S.eigenval_zero_pos S.eigenval_monotone f.2

/-- Finite Fourier truncation `fourierTrunc S.basis N f` viewed as an element of `S.H2`. -/
@[expose] def fourierTruncH2 (N : ℕ) (f : S.H) : S.H2 :=
  ⟨fourierTrunc S.basis N f, fourierTrunc_memH2 S.eigenval S.basis N f⟩

@[simp]
theorem coe_fourierTruncH2 (N : ℕ) (f : S.H) :
    ((S.fourierTruncH2 N f : S.H2) : S.H) = fourierTrunc S.basis N f :=
  rfl

/-- The self-adjoint negative operator `D : H² →ₗ[ℝ] H`. -/
@[expose] def D : S.H2 →ₗ[ℝ] S.H :=
  diffusionOp S.eigenval S.basis

theorem D_apply (f : S.H2) : S.D f = diffusionOp S.eigenval S.basis f :=
  rfl

/-- The operator `L_a = D + a B : H² →ₗ[ℝ] H` from `(1.4)`. -/
@[expose] def L (a : ℝ) : S.H2 →ₗ[ℝ] S.H where
  toFun f := S.D f + a • S.B (S.toH1 f)
  map_add' f g := by
    simp only [map_add, smul_add]
    abel
  map_smul' c f := by
    simp only [RingHom.id_apply, map_smul, smul_add, smul_smul]
    ring_nf

theorem L_apply (a : ℝ) (f : S.H2) : S.L a f = S.D f + a • S.B (S.toH1 f) :=
  rfl

/-- Antisymmetry diagonal identity `⟪f, B f⟫ = 0` for `f ∈ H¹`. -/
theorem inner_B_self (f : S.H1) : ⟪(f : S.H), S.B f⟫_ℝ = 0 := by
  have h1 := S.B_antisymm f f
  rw [real_inner_comm] at h1
  linarith

/-- Antisymmetry diagonal identity `⟪B f, f⟫ = 0` for `f ∈ H¹`. -/
theorem inner_B_self_left (f : S.H1) : ⟪S.B f, (f : S.H)⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact S.inner_B_self f

/-- Equation `(1.1)` first part: `‖f‖₂² = ‖D f‖²` for `f ∈ H²`. -/
theorem normSqH2_eq_norm_D_sq (f : S.H2) :
    normSqH2 S.eigenval S.basis f = ‖S.D f‖ ^ 2 :=
  normSqH2_eq_norm_diffusionOp_sq S.eigenval S.basis f

/-- Equation `(1.1)` second part: `‖f‖₁² = -⟪D f, f⟫` for `f ∈ H²`. -/
theorem normSqH1_eq_neg_inner_D (f : S.H2) :
    normSqH1 S.eigenval S.basis f = -⟪S.D f, (f : S.H)⟫_ℝ :=
  normSqH1_eq_neg_inner_diffusionOp S.eigenval S.basis f

/-- Dissipativity inner-product identity `⟪L_a f, f⟫ = -‖f‖₁²` for `f ∈ H²`. -/
theorem inner_L_self (a : ℝ) (f : S.H2) :
    ⟪S.L a f, (f : S.H)⟫_ℝ = -normSqH1 S.eigenval S.basis f := by
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, real_inner_smul_left]
  have hB : ⟪S.B (S.toH1 f), (f : S.H)⟫_ℝ = 0 := S.inner_B_self_left (S.toH1 f)
  have hD := S.normSqH1_eq_neg_inner_D f
  rw [hB, mul_zero, add_zero]
  linarith

/-- Squared singular value gap `γ_a = inf {‖L_a f‖² : f ∈ H², ‖f‖ = 1}` from `(1.5)`. -/
@[expose] def singularValueGapSq (a : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ f : S.H2, ‖(f : S.H)‖ = 1 ∧ x = ‖S.L a f‖ ^ 2}

/-- Lowest singular value `s(L_a) = √γ_a` from `(1.32)`. -/
@[expose] def lowestSingularValue (a : ℝ) : ℝ :=
  Real.sqrt (S.singularValueGapSq a)

theorem lowestSingularValue_def (a : ℝ) :
    S.lowestSingularValue a = Real.sqrt (S.singularValueGapSq a) :=
  rfl

/-- The set of squared norms `{‖L_a f‖² : f ∈ H², ‖f‖ = 1}` is nonempty (e.g. via `φ_0`). -/
theorem singularValueSet_nonempty (a : ℝ) :
    {x : ℝ | ∃ f : S.H2, ‖(f : S.H)‖ = 1 ∧ x = ‖S.L a f‖ ^ 2}.Nonempty := by
  have h0_mem : S.basis 0 ∈ S.H2 := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    classical
    rw [S.basis.repr_self, lp.single_apply]
    simp [Ne.symm hk]
  have h0_norm : ‖S.basis 0‖ = 1 := by
    have hinner : ⟪S.basis 0, S.basis 0⟫_ℝ = 1 := by
      simpa using orthonormal_iff_ite.mp S.basis.orthonormal 0 0
    rw [real_inner_self_eq_norm_sq] at hinner
    nlinarith [norm_nonneg (S.basis 0)]
  exact ⟨‖S.L a ⟨S.basis 0, h0_mem⟩‖ ^ 2, ⟨S.basis 0, h0_mem⟩, h0_norm, rfl⟩

/-- The set `{‖L_a f‖² : f ∈ H², ‖f‖ = 1}` is bounded below by `0`. -/
theorem singularValueSet_bddBelow (a : ℝ) :
    BddBelow {x : ℝ | ∃ f : S.H2, ‖(f : S.H)‖ = 1 ∧ x = ‖S.L a f‖ ^ 2} :=
  ⟨0, by rintro x ⟨f, _, rfl⟩; exact sq_nonneg _⟩

/-- Nonnegativity `0 ≤ γ_a`. -/
theorem singularValueGapSq_nonneg (a : ℝ) : 0 ≤ S.singularValueGapSq a :=
  le_csInf (S.singularValueSet_nonempty a) (by rintro x ⟨f, _, rfl⟩; exact sq_nonneg _)

/-- Variational bound `γ_a ≤ ‖L_a f‖²` for unit vectors `f ∈ H²`. -/
theorem singularValueGapSq_le_norm_sq (a : ℝ) {f : S.H2} (hf : ‖(f : S.H)‖ = 1) :
    S.singularValueGapSq a ≤ ‖S.L a f‖ ^ 2 :=
  csInf_le (S.singularValueSet_bddBelow a) ⟨f, hf, rfl⟩

/-- Homogeneous lower bound `γ_a * ‖f‖² ≤ ‖L_a f‖²` for all `f ∈ H²`. -/
theorem singularValueGapSq_mul_norm_sq_le (a : ℝ) (f : S.H2) :
    S.singularValueGapSq a * ‖(f : S.H)‖ ^ 2 ≤ ‖S.L a f‖ ^ 2 := by
  by_cases hf : (f : S.H) = 0
  · have hf0 : f = 0 := Subtype.ext hf
    simp [hf0]
  · have hn : 0 < ‖(f : S.H)‖ := norm_pos_iff.mpr hf
    let g : S.H2 := ‖(f : S.H)‖⁻¹ • f
    have hg : ‖(g : S.H)‖ = 1 := by
      simp [g, norm_smul, inv_mul_cancel₀ hn.ne']
    have hle := S.singularValueGapSq_le_norm_sq a hg
    have hLg : ‖S.L a g‖ ^ 2 = (‖(f : S.H)‖ ^ 2)⁻¹ * ‖S.L a f‖ ^ 2 := by
      simp only [g, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
      ring
    rw [hLg, le_inv_mul_iff₀ (sq_pos_of_pos hn)] at hle
    linarith

/-- Nonnegativity `0 ≤ s(L_a)`. -/
theorem lowestSingularValue_nonneg (a : ℝ) : 0 ≤ S.lowestSingularValue a :=
  Real.sqrt_nonneg _

/-- Lower bound characterization of `γ_a` via `sInf`. -/
theorem le_singularValueGapSq (a : ℝ) {c : ℝ}
    (hc : ∀ f : S.H2, ‖(f : S.H)‖ = 1 → c ≤ ‖S.L a f‖ ^ 2) :
    c ≤ S.singularValueGapSq a :=
  le_csInf (S.singularValueSet_nonempty a) (by rintro x ⟨f, hf, rfl⟩; exact hc f hf)

/-- Lower bound `c ≤ s(L_a)` from `c ^ 2 ≤ γ_a`. -/
theorem le_lowestSingularValue_of_sq_le (a : ℝ) {c : ℝ} (h : c ^ 2 ≤ S.singularValueGapSq a) :
    c ≤ S.lowestSingularValue a :=
  Real.le_sqrt_of_sq_le h

/-- Homogeneous singular-value bound `s(L_a) * ‖f‖ ≤ ‖L_a f‖` for all `f ∈ H²`. -/
theorem lowestSingularValue_mul_norm_le (a : ℝ) (f : S.H2) :
    S.lowestSingularValue a * ‖(f : S.H)‖ ≤ ‖S.L a f‖ := by
  have hsq : (S.lowestSingularValue a * ‖(f : S.H)‖) ^ 2 ≤ ‖S.L a f‖ ^ 2 := by
    rw [mul_pow, lowestSingularValue, Real.sq_sqrt (S.singularValueGapSq_nonneg a)]
    exact S.singularValueGapSq_mul_norm_sq_le a f
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Diagonal coordinate subsequence extraction for a norm-bounded sequence in `H`. -/
theorem exists_subseq_tendsto_repr {u : ℕ → S.H} {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ), StrictMono φ ∧
      ∀ k, Tendsto (fun n ↦ S.basis.repr (u (φ n)) k) atTop (𝓝 (c k)) := by
  let x : ℕ → ℕ → ℝ := fun n k ↦ S.basis.repr (u n) k
  have hx_mem : ∀ n, x n ∈ Set.pi Set.univ (fun _ : ℕ ↦ Set.Icc (-M) M) := by
    intro n k _
    have hk : |S.basis.repr (u n) k| ≤ M := by
      rw [S.basis.repr_apply_apply]
      calc |⟪S.basis k, u n⟫_ℝ| ≤ ‖S.basis k‖ * ‖u n‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖u n‖ := by
          have hn : ‖S.basis k‖ = 1 := by
            have h1 : ⟪S.basis k, S.basis k⟫_ℝ = 1 := by
              simpa using orthonormal_iff_ite.mp S.basis.orthonormal k k
            rw [real_inner_self_eq_norm_sq] at h1
            nlinarith [norm_nonneg (S.basis k)]
          rw [hn]
        _ ≤ M := by linarith [hu n]
    exact abs_le.mp hk
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : ℕ ↦ Set.Icc (-M) M)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨c, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hx_mem
  refine ⟨φ, c, hφ_mono, fun k ↦ ?_⟩
  exact (tendsto_pi_nhds.mp hφ_lim) k

private theorem tendsto_sum_range {α : Type*} {f : ℕ → α → ℝ} {c : ℕ → ℝ} {l : Filter α}
    (hf : ∀ k, Tendsto (fun n ↦ f k n) l (𝓝 (c k))) (K : ℕ) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range K, f k n) l (𝓝 (∑ k ∈ Finset.range K, c k)) := by
  induction K with
  | zero => simp [tendsto_const_nhds]
  | succ K ih =>
    simpa [Finset.sum_range_succ] using ih.add (hf K)

/-- Fatou-type bound for weighted spectral sums along a coordinatewise convergent sequence. -/
theorem summable_weighted_sq_of_tendsto {u : ℕ → S.H} {w : ℕ → ℝ} {c : ℕ → ℝ} {B : ℝ}
    (hw : ∀ k, 0 ≤ w k)
    (hsum : ∀ n, Summable fun k ↦ w k * (S.basis.repr (u n) k) ^ 2)
    (hbound : ∀ n, ∑' k, w k * (S.basis.repr (u n) k) ^ 2 ≤ B)
    (hlim : ∀ k, Tendsto (fun n ↦ S.basis.repr (u n) k) atTop (𝓝 (c k))) :
    Summable (fun k ↦ w k * (c k) ^ 2) ∧ ∑' k, w k * (c k) ^ 2 ≤ B := by
  have hpartial : ∀ K, ∑ k ∈ Finset.range K, w k * (c k) ^ 2 ≤ B := by
    intro K
    have ht := tendsto_sum_range (fun k ↦ ((hlim k).pow 2).const_mul (w k)) K
    refine le_of_tendsto' ht fun n ↦ ?_
    exact (Summable.sum_le_tsum (Finset.range K)
      (fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)) (hsum n)).trans (hbound n)
  have hcsum : Summable (fun k ↦ w k * (c k) ^ 2) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (hw k) (sq_nonneg _)) hpartial
  exact ⟨hcsum, hcsum.tsum_le_of_sum_range_le hpartial⟩

/-- Rellich-type compactness for `H²`-bounded sequences: weak convergence in `H²` and strong
convergence in `H¹` and `H`. -/
theorem exists_subseq_weakH2_strongH1 {u : ℕ → S.H2} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ n, normH2 S.eigenval S.basis (u n) ≤ M) :
    ∃ (φ : ℕ → ℕ) (u_star : S.H2), StrictMono φ ∧
      normSqH2 S.eigenval S.basis u_star ≤ M ^ 2 ∧
      (∀ k, Tendsto (fun n ↦ S.basis.repr (u (φ n)) k) atTop (𝓝 (S.basis.repr u_star k))) ∧
      Tendsto (fun n ↦ normSqH1 S.eigenval S.basis ((u (φ n) : S.H) - (u_star : S.H)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(u (φ n) : S.H) - (u_star : S.H)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ S.B (S.toH1 (u (φ n)))) atTop (𝓝 (S.B (S.toH1 u_star))) ∧
      (∀ w : S.H, Tendsto (fun n ↦ ⟪S.D (u (φ n)), w⟫_ℝ) atTop (𝓝 ⟪S.D u_star, w⟫_ℝ)) := by
  have h2_sq : ∀ n, normSqH2 S.eigenval S.basis (u n) ≤ M ^ 2 := fun n ↦ by
    rw [← normH2_sq]
    exact pow_le_pow_left₀ (normH2_nonneg _ _ _) (hu n) 2
  have hH_bound : ∀ n, ‖(u n : S.H)‖ ≤ M / S.eigenval 0 := by
    intro n
    have h1 := eigenval_zero_mul_norm_sq_le_normSqH1 S.eigenval_monotone
      (memH1_of_memH2 S.eigenval_zero_pos S.eigenval_monotone (u n).2)
    have h2 := eigenval_zero_mul_normSqH1_le_normSqH2 S.eigenval_zero_pos S.eigenval_monotone
      (u n).2
    have hpos := S.eigenval_zero_pos
    have h1_scaled : S.eigenval 0 ^ 2 * ‖(u n : S.H)‖ ^ 2 ≤
        S.eigenval 0 * normSqH1 S.eigenval S.basis (u n) := by
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      linarith [sq (S.eigenval 0)]
    have hsq : ‖(u n : S.H)‖ ^ 2 ≤ (M / S.eigenval 0) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hpos)]
      nlinarith [h2_sq n]
    exact le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg hM hpos.le) hsq
  obtain ⟨φ, c, hφ_mono, hφ_lim⟩ := S.exists_subseq_tendsto_repr hH_bound
  obtain ⟨hc_H2, hc_bound⟩ := S.summable_weighted_sq_of_tendsto
    (fun k ↦ sq_nonneg _)
    (fun n ↦ (u (φ n)).2) (fun n ↦ h2_sq (φ n)) hφ_lim
  have hc_l2 : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hc_H2.mul_left ((S.eigenval 0) ^ 2)⁻¹)
    have hpos := S.eigenval_zero_pos
    have hle := eigenval_zero_le S.eigenval_monotone k
    have hsq := pow_le_pow_left₀ hpos.le hle 2
    rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hpos), mul_comm (c k ^ 2)]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  let x_star : S.H := S.basis.repr.symm ⟨c, hc_l2⟩
  have hx_repr : ∀ k, S.basis.repr x_star k = c k := fun k ↦ by
    simp [x_star]
  have hx_H2 : memH2 S.eigenval S.basis x_star := by
    refine hc_H2.congr fun k ↦ ?_
    rw [hx_repr]
  let u_star : S.H2 := ⟨x_star, hx_H2⟩
  have hu_star_bound : normSqH2 S.eigenval S.basis u_star ≤ M ^ 2 := by
    have heq : normSqH2 S.eigenval S.basis u_star = ∑' k, (S.eigenval k) ^ 2 * (c k) ^ 2 :=
      tsum_congr fun k ↦ by rw [hx_repr]
    rwa [heq]
  have hlim_repr : ∀ k, Tendsto (fun n ↦ S.basis.repr (u (φ n)) k) atTop
      (𝓝 (S.basis.repr u_star k)) := fun k ↦ by
    simpa [u_star, hx_repr] using hφ_lim k
  have hH1_tendsto :
      Tendsto (fun n ↦ normSqH1 S.eigenval S.basis ((u (φ n) : S.H) - (u_star : S.H)))
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := 8 * (M ^ 2 + 1) / ε
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (S.eigenval_tendsto.eventually (Filter.eventually_gt_atTop C))
    have hK_bound : C < S.eigenval K := hK K le_rfl
    have h_head : Tendsto (fun n ↦ ∑ k ∈ Finset.range K,
        S.eigenval k * (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) k) ^ 2) atTop (𝓝 0) := by
      have h0_sum : (∑ _k ∈ Finset.range K, (0 : ℝ)) = 0 := Finset.sum_const_zero
      rw [← h0_sum]
      refine tendsto_sum_range (fun k ↦ ?_) K
      have hd : Tendsto (fun n ↦ S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) k) atTop
          (𝓝 (S.basis.repr u_star k - S.basis.repr u_star k)) := by
        simpa [map_sub] using (hlim_repr k).sub (tendsto_const_nhds (x := S.basis.repr u_star k))
      rw [sub_self] at hd
      simpa using (hd.pow 2).const_mul (S.eigenval k)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_head (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff_H2 : memH2 S.eigenval S.basis ((u (φ n) : S.H) - (u_star : S.H)) :=
      (S.H2).sub_mem (u (φ n)).2 u_star.2
    have hdiff_H1 : memH1 S.eigenval S.basis ((u (φ n) : S.H) - (u_star : S.H)) :=
      memH1_of_memH2 S.eigenval_zero_pos S.eigenval_monotone hdiff_H2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (normSqH1_nonneg S.eigenval_zero_pos S.eigenval_monotone S.basis _)]
    have hsplit := (hdiff_H1.sum_add_tsum_nat_add K).symm
    have hhead_lt : ∑ k ∈ Finset.range K,
        S.eigenval k * (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) k) ^ 2 < ε / 2 := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (eigenval_pos S.eigenval_zero_pos S.eigenval_monotone k).le (sq_nonneg _))] at h1
      exact h1
    have htail_le : ∑' m, S.eigenval (m + K) *
        (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2 ≤ ε / 2 := by
      have hsum_tail : Summable fun m ↦ S.eigenval (m + K) *
          (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2 :=
        (summable_nat_add_iff K).mpr hdiff_H1
      have hsum_maj : Summable fun m ↦ (2 * (ε / (8 * (M ^ 2 + 1)))) *
          ((S.eigenval (m + K)) ^ 2 * (S.basis.repr (u (φ n)) (m + K)) ^ 2 +
           (S.eigenval (m + K)) ^ 2 * (S.basis.repr u_star (m + K)) ^ 2) :=
        (((summable_nat_add_iff K).mpr (u (φ n)).2).add
          ((summable_nat_add_iff K).mpr u_star.2)).mul_left _
      have hterm : ∀ m, S.eigenval (m + K) *
          (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2 ≤
          (2 * (ε / (8 * (M ^ 2 + 1)))) *
            ((S.eigenval (m + K)) ^ 2 * (S.basis.repr (u (φ n)) (m + K)) ^ 2 +
             (S.eigenval (m + K)) ^ 2 * (S.basis.repr u_star (m + K)) ^ 2) := by
        intro m
        have hev_ge : C < S.eigenval (m + K) :=
          lt_of_lt_of_le hK_bound (S.eigenval_monotone (Nat.le_add_left K m))
        have hev_pos : 0 < S.eigenval (m + K) :=
          eigenval_pos S.eigenval_zero_pos S.eigenval_monotone (m + K)
        have hM1 : 0 < 8 * (M ^ 2 + 1) := by positivity
        have h1 : 1 ≤ (ε / (8 * (M ^ 2 + 1))) * S.eigenval (m + K) := by
          have : 8 * (M ^ 2 + 1) < ε * S.eigenval (m + K) := by
            have := (div_lt_iff₀ hε).mp hev_ge
            linarith
          rw [div_mul_eq_mul_div, one_le_div hM1]
          linarith
        have hsq : (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2 ≤
            2 * ((S.basis.repr (u (φ n)) (m + K)) ^ 2 + (S.basis.repr u_star (m + K)) ^ 2) := by
          rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
          nlinarith [sq_nonneg (S.basis.repr (u (φ n)) (m + K) + S.basis.repr u_star (m + K))]
        calc S.eigenval (m + K) *
              (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2
            ≤ S.eigenval (m + K) * (2 * ((S.basis.repr (u (φ n)) (m + K)) ^ 2 +
                (S.basis.repr u_star (m + K)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq hev_pos.le
          _ ≤ ((ε / (8 * (M ^ 2 + 1))) * S.eigenval (m + K)) *
                (S.eigenval (m + K) * (2 * ((S.basis.repr (u (φ n)) (m + K)) ^ 2 +
                  (S.basis.repr u_star (m + K)) ^ 2))) := by
              have hnonneg : 0 ≤ S.eigenval (m + K) * (2 * ((S.basis.repr (u (φ n)) (m + K)) ^ 2 +
                  (S.basis.repr u_star (m + K)) ^ 2)) := by positivity
              nlinarith
          _ = (2 * (ε / (8 * (M ^ 2 + 1)))) *
                ((S.eigenval (m + K)) ^ 2 * (S.basis.repr (u (φ n)) (m + K)) ^ 2 +
                 (S.eigenval (m + K)) ^ 2 * (S.basis.repr u_star (m + K)) ^ 2) := by ring
      calc ∑' m, S.eigenval (m + K) *
            (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2
          ≤ ∑' m, (2 * (ε / (8 * (M ^ 2 + 1)))) *
              ((S.eigenval (m + K)) ^ 2 * (S.basis.repr (u (φ n)) (m + K)) ^ 2 +
               (S.eigenval (m + K)) ^ 2 * (S.basis.repr u_star (m + K)) ^ 2) :=
            Summable.tsum_le_tsum hterm hsum_tail hsum_maj
        _ = (2 * (ε / (8 * (M ^ 2 + 1)))) *
              ∑' m, ((S.eigenval (m + K)) ^ 2 * (S.basis.repr (u (φ n)) (m + K)) ^ 2 +
               (S.eigenval (m + K)) ^ 2 * (S.basis.repr u_star (m + K)) ^ 2) :=
            tsum_mul_left
        _ ≤ (2 * (ε / (8 * (M ^ 2 + 1)))) * (M ^ 2 + M ^ 2) := by
          gcongr
          have hsub_le : ∑' m, ((S.eigenval (m + K)) ^ 2 * (S.basis.repr (u (φ n)) (m + K)) ^ 2 +
              (S.eigenval (m + K)) ^ 2 * (S.basis.repr u_star (m + K)) ^ 2) ≤
              normSqH2 S.eigenval S.basis (u (φ n)) + normSqH2 S.eigenval S.basis u_star := by
            rw [(((summable_nat_add_iff K).mpr (u (φ n)).2).tsum_add
              ((summable_nat_add_iff K).mpr u_star.2))]
            refine add_le_add ?_ ?_
            · exact ((summable_nat_add_iff K).mpr (u (φ n)).2).tsum_le_tsum_of_inj
                (fun m ↦ m + K) (add_left_injective K)
                (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) (u (φ n)).2
            · exact ((summable_nat_add_iff K).mpr u_star.2).tsum_le_tsum_of_inj
                (fun m ↦ m + K) (add_left_injective K)
                (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) u_star.2
          linarith [h2_sq (φ n), hu_star_bound]
        _ ≤ ε / 2 := by
          have hM1 : 0 < 8 * (M ^ 2 + 1) := by positivity
          rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hM1 two_pos]
          have hnum : 2 * ε * (M ^ 2 + M ^ 2) * 2 ≤ ε * (8 * (M ^ 2 + 1)) := by
            have h1 : 8 * M ^ 2 ≤ 8 * (M ^ 2 + 1) := by linarith
            calc 2 * ε * (M ^ 2 + M ^ 2) * 2 = ε * (8 * M ^ 2) := by ring
              _ ≤ ε * (8 * (M ^ 2 + 1)) := mul_le_mul_of_nonneg_left h1 hε.le
          exact hnum
    dsimp only [normSqH1]
    linarith
  have hH_tendsto : Tendsto (fun n ↦ ‖(u (φ n) : S.H) - (u_star : S.H)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hH1_tendsto ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hH1_tendsto (S.eigenval 0 * ε ^ 2)
      (mul_pos S.eigenval_zero_pos (sq_pos_of_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (normSqH1_nonneg S.eigenval_zero_pos S.eigenval_monotone S.basis _)] at h1
    rw [Real.dist_eq, sub_zero, abs_norm]
    have hpoinc := eigenval_zero_mul_norm_sq_le_normSqH1 S.eigenval_monotone
      (memH1_of_memH2 S.eigenval_zero_pos S.eigenval_monotone
        ((S.H2).sub_mem (u (φ n)).2 u_star.2))
    have hsq : ‖(u (φ n) : S.H) - (u_star : S.H)‖ ^ 2 < ε ^ 2 := by
      nlinarith [S.eigenval_zero_pos]
    nlinarith [norm_nonneg ((u (φ n) : S.H) - (u_star : S.H))]
  have hB_tendsto :
      Tendsto (fun n ↦ S.B (S.toH1 (u (φ n)))) atTop (𝓝 (S.B (S.toH1 u_star))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    rw [Metric.tendsto_atTop] at hH1_tendsto ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hH1_tendsto ((ε / S.c₁) ^ 2) (sq_pos_of_pos (div_pos hε S.c₁_pos))
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (normSqH1_nonneg S.eigenval_zero_pos S.eigenval_monotone S.basis _)] at h1
    rw [Real.dist_eq, sub_zero, abs_norm]
    have hsub : S.B (S.toH1 (u (φ n))) - S.B (S.toH1 u_star) =
        S.B (S.toH1 (u (φ n) - u_star)) := by
      rw [map_sub, map_sub]
    rw [hsub]
    have hB_le := S.B_bound_H1 (S.toH1 (u (φ n) - u_star))
    have hnorm1_lt :
        normH1 S.eigenval S.basis ((u (φ n) : S.H) - (u_star : S.H)) < ε / S.c₁ := by
      have hsq :
          (normH1 S.eigenval S.basis ((u (φ n) : S.H) - (u_star : S.H))) ^ 2 <
            (ε / S.c₁) ^ 2 := by
        rw [normH1_sq S.eigenval_zero_pos S.eigenval_monotone]
        exact h1
      nlinarith [normH1_nonneg S.eigenval S.basis ((u (φ n) : S.H) - (u_star : S.H)),
        div_pos hε S.c₁_pos]
    calc ‖S.B (S.toH1 (u (φ n) - u_star))‖
        ≤ S.c₁ * normH1 S.eigenval S.basis ((u (φ n) : S.H) - (u_star : S.H)) := hB_le
      _ < S.c₁ * (ε / S.c₁) := mul_lt_mul_of_pos_left hnorm1_lt S.c₁_pos
      _ = ε := mul_div_cancel₀ _ S.c₁_pos.ne'
  have hD_weak :
      ∀ w : S.H, Tendsto (fun n ↦ ⟪S.D (u (φ n)), w⟫_ℝ) atTop (𝓝 ⟪S.D u_star, w⟫_ℝ) := by
    intro w
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail_w : Tendsto (fun K ↦ ∑' m, (S.basis.repr w (m + K)) ^ 2) atTop (𝓝 0) := by
      have hsum_w := summable_repr_sq S.basis w
      have h_eq : (fun K ↦ ∑' m, (S.basis.repr w (m + K)) ^ 2) =
          fun K ↦ (∑' k, (S.basis.repr w k) ^ 2) -
            ∑ k ∈ Finset.range K, (S.basis.repr w k) ^ 2 := by
        ext K
        linarith [hsum_w.sum_add_tsum_nat_add K]
      rw [h_eq]
      have hsub : Tendsto
          (fun K ↦ (∑' k, (S.basis.repr w k) ^ 2) - ∑ k ∈ Finset.range K, (S.basis.repr w k) ^ 2)
          atTop (𝓝 ((∑' k, (S.basis.repr w k) ^ 2) - ∑' k, (S.basis.repr w k) ^ 2)) :=
        tendsto_const_nhds.sub hsum_w.hasSum.tendsto_sum_nat
      rwa [sub_self] at hsub
    obtain ⟨K, hK_w⟩ := Metric.tendsto_atTop.mp htail_w ((ε / (4 * (M + 1))) ^ 2)
      (sq_pos_of_pos (div_pos hε (by positivity)))
    have hK_w0 := hK_w K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hK_w0
    let wK := fourierTrunc S.basis K w
    have hw_rem_norm : ‖w - wK‖ < ε / (4 * (M + 1)) := by
      have hsq : ‖w - wK‖ ^ 2 < (ε / (4 * (M + 1))) ^ 2 := by
        rw [norm_sq_eq_tsum_repr S.basis]
        have hsum_rem : Summable fun k ↦ (S.basis.repr (w - wK) k) ^ 2 :=
          summable_repr_sq S.basis _
        rw [← hsum_rem.sum_add_tsum_nat_add K]
        have hhead0 : ∑ k ∈ Finset.range K, (S.basis.repr (w - wK) k) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          simp [wK, map_sub, hk]
        have htail_eq : ∑' m, (S.basis.repr (w - wK) (m + K)) ^ 2 =
            ∑' m, (S.basis.repr w (m + K)) ^ 2 := by
          refine tsum_congr fun m ↦ ?_
          have hge : ¬ m + K < K := by omega
          simp [wK, map_sub, hge]
        rw [hhead0, zero_add, htail_eq]
        exact hK_w0
      nlinarith [norm_nonneg (w - wK), div_pos hε (by positivity : (0 : ℝ) < 4 * (M + 1))]
    have h_trunc_lim : Tendsto (fun n ↦ ⟪S.D (u (φ n)) - S.D u_star, wK⟫_ℝ) atTop (𝓝 0) := by
      have h0_sum : (∑ _k ∈ Finset.range K, (0 : ℝ)) = 0 := Finset.sum_const_zero
      have heq : (fun n ↦ ⟪S.D (u (φ n)) - S.D u_star, wK⟫_ℝ) =
          fun n ↦ ∑ k ∈ Finset.range K,
            S.basis.repr w k *
              (-S.eigenval k * (S.basis.repr (u (φ n)) k - S.basis.repr u_star k)) := by
        ext n
        simp only [wK, fourierTrunc, inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_comm, ← S.basis.repr_apply_apply, map_sub, lp.coeFn_sub, Pi.sub_apply]
        dsimp only [D]
        rw [repr_diffusionOp, repr_diffusionOp]
        ring
      rw [heq, ← h0_sum]
      refine tendsto_sum_range (fun k ↦ ?_) K
      have hd := (hlim_repr k).sub (tendsto_const_nhds (x := S.basis.repr u_star k))
      rw [sub_self] at hd
      simpa using (hd.const_mul (-S.eigenval k)).const_mul (S.basis.repr w k)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_trunc_lim (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, ← inner_sub_left]
    have hsplit_inner : ⟪S.D (u (φ n)) - S.D u_star, w⟫_ℝ =
        ⟪S.D (u (φ n)) - S.D u_star, wK⟫_ℝ + ⟪S.D (u (φ n)) - S.D u_star, w - wK⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hsplit_inner]
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero] at h1
    have hD_un : ‖S.D (u (φ n))‖ ≤ M := by
      have hsq : ‖S.D (u (φ n))‖ ^ 2 ≤ M ^ 2 := by
        rw [← S.normSqH2_eq_norm_D_sq]
        exact h2_sq (φ n)
      nlinarith [norm_nonneg (S.D (u (φ n)))]
    have hD_us : ‖S.D u_star‖ ≤ M := by
      have hsq : ‖S.D u_star‖ ^ 2 ≤ M ^ 2 := by
        rw [← S.normSqH2_eq_norm_D_sq]
        exact hu_star_bound
      nlinarith [norm_nonneg (S.D u_star)]
    have h2 : |⟪S.D (u (φ n)) - S.D u_star, w - wK⟫_ℝ| ≤ ε / 2 := by
      calc |⟪S.D (u (φ n)) - S.D u_star, w - wK⟫_ℝ|
          ≤ ‖S.D (u (φ n)) - S.D u_star‖ * ‖w - wK‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖S.D (u (φ n))‖ + ‖S.D u_star‖) * ‖w - wK‖ := by
          gcongr
          exact norm_sub_le _ _
        _ ≤ (2 * (M + 1)) * (ε / (4 * (M + 1))) := by
          gcongr
          linarith
        _ = ε / 2 := by
          have hM1 : (M + 1 : ℝ) ≠ 0 := by linarith
          field_simp
          norm_num
    exact (abs_add_le _ _).trans_lt (by linarith)
  exact ⟨φ, u_star, hφ_mono, hu_star_bound, hlim_repr, hH1_tendsto, hH_tendsto, hB_tendsto, hD_weak⟩

end AbstractSetup

end Papers.arxiv_2610_12425

end
