module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Betteti, Giacomo Baggio, Sandro
   Zampieri, "A Dynamical Theory of Sequential Retrieval in Input-Driven Hopfield Networks",
   arXiv:2603.03201 (v2), https://arxiv.org/abs/2603.03201v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for the Two-Timescale Input-Driven Plasticity Hopfield Model

Core mathematical definitions and API lemmas for *A Dynamical Theory of Sequential Retrieval in
Input-Driven Hopfield Networks* (`arXiv:2603.03201v2`), built on Mathlib's `EuclideanSpace`,
`Matrix`, `Matrix.circulant`, and `intervalIntegral` carriers.

## Main declarations

* `hardTanh`, `diagApply`, `hardTanhVec`: the scalar HardTanh activation
  `ψ(s) = max (-1) (min 1 s)` and diagonal coordinatewise application `Ψ(x) = (ψ(xᵢ))ᵢ`.
* `IsOrthogonalBipolarMemories`: Assumption `ass: W` on orthogonal bipolar memories
  `ξ^1, ..., ξ^P ∈ {-1, 1}^N` with `⟪ξ^μ, ξ^ν⟫ = N δ_{μ,ν}`.
* `memoryMatrix`, `synapticMatrix`, `cyclicShiftMatrix`, `transitionMatrix`: the normalized
  memory matrix `M`, input-modulated synaptic matrix `W(α)`, cyclic shift reasoning matrix `A`,
  and Kleinfeld sequential transition matrix `Q`.
* `idpField`, `idpEnergy`, `convexPotentialEnergy`: the IDP Hopfield vector field
  `-x + W Ψ(x)` and quasi-gradient energy functions.
* `saliencyRatio`, `saliencyStep`, `saliencyOrbit`, `saliencyFixedMinus`,
  `saliencyFixedPlus`: the discrete-time saliency map `P(Z) = 1 - 1/Z`, `F_κ(Z) = κ P(Z)`,
  its iterates `Z_t`, and its fixed-point branches `Z_±`.

## Source correspondence

* Source file (`arXiv:2603.03201`):
  `A_dynamical_theory_of_sequential_retrieval_in_input-driven_Hopfield_networks.tex`.

## Formalization Notes

None in the definitions here; see `README.md#formalization-notes` for compiled source typos
in the cyclic index formula for `A` and footnote asymptotic notation.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_03201

open scoped InnerProductSpace

/-! ### 1. HardTanh and Diagonal Activation Maps -/

section Activation

/-- Scalar HardTanh activation function `ψ(s) = max (-1) (min 1 s)`. -/
def hardTanh (s : ℝ) : ℝ := max (-1) (min 1 s)

/-- Definitional equation for `hardTanh`. -/
theorem hardTanh_def : hardTanh = fun s : ℝ ↦ max (-1) (min 1 s) := by rfl

theorem hardTanh_apply (s : ℝ) : hardTanh s = max (-1) (min 1 s) := by rfl

@[simp]
theorem hardTanh_zero : hardTanh 0 = 0 := by norm_num [hardTanh_apply]

@[simp]
theorem hardTanh_one : hardTanh 1 = 1 := by norm_num [hardTanh_apply]

theorem hardTanh_neg_one : hardTanh (-1) = -1 := by norm_num [hardTanh_apply]

/-- `hardTanh` is an odd function: `hardTanh (-s) = -hardTanh s`. -/
@[simp]
theorem hardTanh_neg (s : ℝ) : hardTanh (-s) = -hardTanh s := by
  rw [hardTanh_apply, hardTanh_apply]
  rcases le_total s (-1) with hs1 | hs1
  · have hL : max (-1) (min 1 (-s)) = 1 := by
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    have hR : max (-1) (min 1 s) = -1 := by
      rw [min_eq_right (by linarith), max_eq_left hs1]
    rw [hL, hR]; norm_num
  · rcases le_total s 1 with hs2 | hs2
    · have hL : max (-1) (min 1 (-s)) = -s := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hR : max (-1) (min 1 s) = s := by
        rw [min_eq_right hs2, max_eq_right hs1]
      rw [hL, hR]
    · have hL : max (-1) (min 1 (-s)) = -1 := by
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      have hR : max (-1) (min 1 s) = 1 := by
        rw [min_eq_left hs2, max_eq_right (by norm_num)]
      rw [hL, hR]

theorem hardTanh_eq_one {s : ℝ} (hs : 1 ≤ s) : hardTanh s = 1 := by
  simp [hardTanh_apply, min_eq_left hs]

theorem hardTanh_eq_neg_one {s : ℝ} (hs : s ≤ -1) : hardTanh s = -1 := by
  simp [hardTanh_apply, min_eq_right (by linarith : s ≤ 1), max_eq_left hs]

theorem hardTanh_eq_self {s : ℝ} (hs₁ : -1 ≤ s) (hs₂ : s ≤ 1) : hardTanh s = s := by
  simp [hardTanh_apply, min_eq_right hs₂, max_eq_right hs₁]

theorem abs_hardTanh_le_one (s : ℝ) : |hardTanh s| ≤ 1 := by
  rw [abs_le, hardTanh_apply]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem hardTanh_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < hardTanh s := by
  rcases le_total s 1 with hs1 | hs1
  · rw [hardTanh_eq_self (by linarith) hs1]; exact hs
  · rw [hardTanh_eq_one hs1]; norm_num

theorem monotone_hardTanh : Monotone hardTanh := by
  intro a b hab
  simp only [hardTanh_apply]
  exact max_le_max le_rfl (min_le_min le_rfl hab)

theorem lipschitzWith_hardTanh : LipschitzWith 1 hardTanh := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, hardTanh_apply]
  have hmin : ∀ a b : ℝ, min 1 a ≤ min 1 b + |a - b| := fun a b ↦ by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · simp [min_eq_left ha, min_eq_left hb, abs_nonneg]
    · simp only [min_eq_left ha, min_eq_right hb]
      linarith [le_abs_self (a - b)]
    · simp only [min_eq_right ha, min_eq_left hb]
      linarith [abs_nonneg (a - b)]
    · simp only [min_eq_right ha, min_eq_right hb]
      linarith [le_abs_self (a - b)]
  have h2 : max (-1) (min 1 x) ≤ max (-1) (min 1 y) + |x - y| := by
    refine max_le ?_ ?_
    · exact le_add_of_le_of_nonneg (le_max_left _ _) (abs_nonneg _)
    · exact le_trans (hmin x y) (add_le_add (le_max_right _ _) le_rfl)
  have h3 : max (-1) (min 1 y) ≤ max (-1) (min 1 x) + |x - y| := by
    rw [abs_sub_comm]
    refine max_le ?_ ?_
    · exact le_add_of_le_of_nonneg (le_max_left _ _) (abs_nonneg _)
    · exact le_trans (hmin y x) (add_le_add (le_max_right _ _) le_rfl)
  rw [abs_le]
  constructor <;> linarith

theorem continuous_hardTanh : Continuous hardTanh := lipschitzWith_hardTanh.continuous

theorem hasDerivAt_hardTanh_of_abs_lt_one {s : ℝ} (hs : |s| < 1) :
    HasDerivAt hardTanh 1 s := by
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds s := isOpen_Ioo.mem_nhds (abs_lt.mp hs)
  refine (hasDerivAt_id' s).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with t ht
  exact hardTanh_eq_self ht.1.le ht.2.le

theorem hasDerivAt_hardTanh_of_one_lt {s : ℝ} (hs : 1 < s) :
    HasDerivAt hardTanh 0 s := by
  have hmem : Set.Ioi (1 : ℝ) ∈ nhds s := isOpen_Ioi.mem_nhds hs
  refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with t ht
  exact hardTanh_eq_one ht.le

theorem hasDerivAt_hardTanh_of_lt_neg_one {s : ℝ} (hs : s < -1) :
    HasDerivAt hardTanh 0 s := by
  have hmem : Set.Iio (-1 : ℝ) ∈ nhds s := isOpen_Iio.mem_nhds hs
  refine (hasDerivAt_const s (-1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with t ht
  exact hardTanh_eq_neg_one ht.le

theorem hasDerivAt_hardTanh_of_one_lt_abs {s : ℝ} (hs : 1 < |s|) :
    HasDerivAt hardTanh 0 s := by
  rcases lt_abs.mp hs with h | h
  · exact hasDerivAt_hardTanh_of_one_lt h
  · exact hasDerivAt_hardTanh_of_lt_neg_one (by linarith)

/-- Diagonal coordinatewise application `Ψ(x) = (ψ(xᵢ))ᵢ` on `EuclideanSpace ℝ (Fin N)`. -/
def diagApply {N : ℕ} (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ ψ (x i))

/-- Definitional equation for `diagApply`. -/
theorem diagApply_def {N : ℕ} (ψ : ℝ → ℝ) :
    diagApply (N := N) ψ = fun x ↦ WithLp.toLp 2 (fun i ↦ ψ (x i)) := by rfl

@[simp]
theorem diagApply_apply {N : ℕ} (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    diagApply ψ x i = ψ (x i) := by rfl

theorem lipschitzWith_diagApply {N : ℕ} {ψ : ℝ → ℝ} {K : NNReal}
    (hψ : LipschitzWith K ψ) : LipschitzWith K (diagApply (N := N) ψ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin N, dist (diagApply ψ x i) (diagApply ψ y i) ^ 2 ≤
      ∑ i : Fin N, ((K : ℝ) * dist (x i) (y i)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : dist (ψ (x i)) (ψ (y i)) ≤ (K : ℝ) * dist (x i) (y i) := hψ.dist_le_mul _ _
    have hnn : 0 ≤ (K : ℝ) * dist (x i) (y i) := mul_nonneg K.coe_nonneg dist_nonneg
    simpa only [diagApply_apply] using
      sq_le_sq' (by linarith [dist_nonneg (x := ψ (x i)) (y := ψ (y i))]) hi
  have hfactor : ∑ i : Fin N, ((K : ℝ) * dist (x i) (y i)) ^ 2 =
      (K : ℝ) ^ 2 * ∑ i : Fin N, dist (x i) (y i) ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]
  rw [hfactor] at hsum
  calc
    Real.sqrt (∑ i : Fin N, dist (diagApply ψ x i) (diagApply ψ y i) ^ 2)
        ≤ Real.sqrt ((K : ℝ) ^ 2 * ∑ i : Fin N, dist (x i) (y i) ^ 2) :=
          Real.sqrt_le_sqrt hsum
    _ = (K : ℝ) * Real.sqrt (∑ i : Fin N, dist (x i) (y i) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq K.coe_nonneg]

/-- Vector HardTanh activation `Ψ : ℝ^N → ℝ^N` applied componentwise. -/
def hardTanhVec {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  diagApply hardTanh x

/-- Definitional equation for `hardTanhVec`. -/
theorem hardTanhVec_def {N : ℕ} :
    hardTanhVec (N := N) = diagApply hardTanh := by rfl

@[simp]
theorem hardTanhVec_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    hardTanhVec x i = hardTanh (x i) := by rfl

theorem lipschitzWith_hardTanhVec {N : ℕ} :
    LipschitzWith 1 (hardTanhVec (N := N)) :=
  lipschitzWith_diagApply lipschitzWith_hardTanh

theorem continuous_hardTanhVec {N : ℕ} : Continuous (hardTanhVec (N := N)) :=
  lipschitzWith_hardTanhVec.continuous

end Activation

/-! ### 2. Orthogonal Bipolar Memories, Matrices, and IDP Vector Fields -/

section MatricesAndFields

/-- Assumption `ass: W`: `ξ^1, ..., ξ^P ∈ {-1, 1}^N` are pairwise orthogonal bipolar memories
with `(ξ^μ)ᵀ ξ^ν = N δ_{μ,ν}`. -/
def IsOrthogonalBipolarMemories {N P : ℕ} (ξ : Fin P → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ μ i, ξ μ i = 1 ∨ ξ μ i = -1) ∧
    ∀ μ ν, ⟪ξ μ, ξ ν⟫_ℝ = if μ = ν then (N : ℝ) else 0

theorem isOrthogonalBipolarMemories_iff {N P : ℕ}
    (ξ : Fin P → EuclideanSpace ℝ (Fin N)) :
    IsOrthogonalBipolarMemories ξ ↔
      (∀ μ i, ξ μ i = 1 ∨ ξ μ i = -1) ∧
        ∀ μ ν, ⟪ξ μ, ξ ν⟫_ℝ = if μ = ν then (N : ℝ) else 0 := by
  rfl

namespace IsOrthogonalBipolarMemories

theorem bipolar {N P : ℕ} {ξ : Fin P → EuclideanSpace ℝ (Fin N)}
    (h : IsOrthogonalBipolarMemories ξ) (μ : Fin P) (i : Fin N) :
    ξ μ i = 1 ∨ ξ μ i = -1 := by
  rw [isOrthogonalBipolarMemories_iff] at h
  exact h.1 μ i

theorem sq_eq_one {N P : ℕ} {ξ : Fin P → EuclideanSpace ℝ (Fin N)}
    (h : IsOrthogonalBipolarMemories ξ) (μ : Fin P) (i : Fin N) :
    ξ μ i ^ 2 = 1 := by
  rcases h.bipolar μ i with h1 | h1 <;> simp [h1]

theorem abs_eq_one {N P : ℕ} {ξ : Fin P → EuclideanSpace ℝ (Fin N)}
    (h : IsOrthogonalBipolarMemories ξ) (μ : Fin P) (i : Fin N) :
    |ξ μ i| = 1 := by
  rcases h.bipolar μ i with h1 | h1 <;> simp [h1]

theorem inner_eq {N P : ℕ} {ξ : Fin P → EuclideanSpace ℝ (Fin N)}
    (h : IsOrthogonalBipolarMemories ξ) (μ ν : Fin P) :
    ⟪ξ μ, ξ ν⟫_ℝ = if μ = ν then (N : ℝ) else 0 := by
  rw [isOrthogonalBipolarMemories_iff] at h
  exact h.2 μ ν

theorem inner_self {N P : ℕ} {ξ : Fin P → EuclideanSpace ℝ (Fin N)}
    (h : IsOrthogonalBipolarMemories ξ) (μ : Fin P) :
    ⟪ξ μ, ξ μ⟫_ℝ = N := by
  simpa using h.inner_eq μ μ

theorem inner_ne {N P : ℕ} {ξ : Fin P → EuclideanSpace ℝ (Fin N)}
    (h : IsOrthogonalBipolarMemories ξ) {μ ν : Fin P} (hne : μ ≠ ν) :
    ⟪ξ μ, ξ ν⟫_ℝ = 0 := by
  simp [h.inner_eq, hne]

end IsOrthogonalBipolarMemories

/-- Normalized memory matrix `M = N^{-1/2} [ξ^1, ..., ξ^P] ∈ ℝ^{N × P}`. -/
def memoryMatrix {N P : ℕ} (ξ : Fin P → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin P) ℝ :=
  (1 / Real.sqrt N) • Matrix.of (fun i μ ↦ ξ μ i)

theorem memoryMatrix_def {N P : ℕ} (ξ : Fin P → EuclideanSpace ℝ (Fin N)) :
    memoryMatrix ξ = (1 / Real.sqrt N) • Matrix.of (fun i μ ↦ ξ μ i) := by rfl

@[simp]
theorem memoryMatrix_apply {N P : ℕ} (ξ : Fin P → EuclideanSpace ℝ (Fin N))
    (i : Fin N) (μ : Fin P) :
    memoryMatrix ξ i μ = (1 / Real.sqrt N) * ξ μ i := by rfl

/-- Input-modulated synaptic matrix `W(α) = (1 / N) ∑_μ α_μ ξ^μ (ξ^μ)ᵀ`. -/
def synapticMatrix {N P : ℕ} (ξ : Fin P → EuclideanSpace ℝ (Fin N)) (α : Fin P → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 / (N : ℝ)) • ∑ μ : Fin P, α μ • Matrix.vecMulVec (ξ μ).ofLp (ξ μ).ofLp

theorem synapticMatrix_def {N P : ℕ} (ξ : Fin P → EuclideanSpace ℝ (Fin N)) (α : Fin P → ℝ) :
    synapticMatrix ξ α =
      (1 / (N : ℝ)) • ∑ μ : Fin P, α μ • Matrix.vecMulVec (ξ μ).ofLp (ξ μ).ofLp := by rfl

@[simp]
theorem synapticMatrix_apply {N P : ℕ} (ξ : Fin P → EuclideanSpace ℝ (Fin N)) (α : Fin P → ℝ)
    (i j : Fin N) :
    synapticMatrix ξ α i j = (1 / (N : ℝ)) * ∑ μ : Fin P, α μ * (ξ μ i * ξ μ j) := by
  simp [synapticMatrix_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- Cyclic shift reasoning matrix `A ∈ ℝ^{P × P}` with `A_{i,j} = δ_{i, j + 1}`,
represented via Mathlib's `Matrix.circulant`. -/
def cyclicShiftMatrix (P : ℕ) [NeZero P] : Matrix (Fin P) (Fin P) ℝ :=
  Matrix.circulant (Pi.single (1 : Fin P) (1 : ℝ))

theorem cyclicShiftMatrix_def (P : ℕ) [NeZero P] :
    cyclicShiftMatrix P = Matrix.circulant (Pi.single (1 : Fin P) (1 : ℝ)) := by rfl

@[simp]
theorem cyclicShiftMatrix_apply (P : ℕ) [NeZero P] (i j : Fin P) :
    cyclicShiftMatrix P i j = if i = j + 1 then 1 else 0 := by
  rw [cyclicShiftMatrix_def, Matrix.circulant_apply, Pi.single_apply]
  refine if_congr ?_ rfl rfl
  exact ⟨fun h ↦ eq_add_of_sub_eq' h, fun h ↦ sub_eq_of_eq_add' h⟩

/-- Kleinfeld cyclic transition matrix `Q = (1 / N) ∑_μ ξ^{μ+1} (ξ^μ)ᵀ`. -/
def transitionMatrix {N P : ℕ} [NeZero P] (ξ : Fin P → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 / (N : ℝ)) • ∑ μ : Fin P, Matrix.vecMulVec (ξ (μ + 1)).ofLp (ξ μ).ofLp

theorem transitionMatrix_def {N P : ℕ} [NeZero P]
    (ξ : Fin P → EuclideanSpace ℝ (Fin N)) :
    transitionMatrix ξ =
      (1 / (N : ℝ)) • ∑ μ : Fin P, Matrix.vecMulVec (ξ (μ + 1)).ofLp (ξ μ).ofLp := by rfl

@[simp]
theorem transitionMatrix_apply {N P : ℕ} [NeZero P]
    (ξ : Fin P → EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    transitionMatrix ξ i j = (1 / (N : ℝ)) * ∑ μ : Fin P, ξ (μ + 1) i * ξ μ j := by
  simp [transitionMatrix_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- IDP Hopfield vector field `f(x) = -x + W Ψ(x)` on `EuclideanSpace ℝ (Fin N)`. -/
def idpField {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  -x + W.toEuclideanLin (Ψ x)

theorem idpField_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    idpField W Ψ = fun x ↦ -x + W.toEuclideanLin (Ψ x) := by rfl

@[simp]
theorem idpField_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    idpField W Ψ x = -x + W.toEuclideanLin (Ψ x) := by rfl

/-- General quasi-gradient energy function for `Ψ = ∇Φ`:
`E(x) = -(1/2) ⟪Ψ(x), W Ψ(x)⟫ + ⟪x, Ψ(x)⟫ - Φ(x)`. -/
def convexPotentialEnergy {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(1 / 2) * ⟪Ψ x, W.toEuclideanLin (Ψ x)⟫_ℝ + ⟪x, Ψ x⟫_ℝ - Φ x

theorem convexPotentialEnergy_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    convexPotentialEnergy W Ψ Φ =
      fun x ↦ -(1 / 2) * ⟪Ψ x, W.toEuclideanLin (Ψ x)⟫_ℝ + ⟪x, Ψ x⟫_ℝ - Φ x := by rfl

@[simp]
theorem convexPotentialEnergy_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    convexPotentialEnergy W Ψ Φ x =
      -(1 / 2) * ⟪Ψ x, W.toEuclideanLin (Ψ x)⟫_ℝ + ⟪x, Ψ x⟫_ℝ - Φ x := by rfl

/-- Diagonal IDP Hopfield energy function (`eq: ener`):
`E(x) = -(1/2) ⟪Ψ(x), W Ψ(x)⟫ + ⟪x, Ψ(x)⟫ - ∑ i, ∫ s in 0..xᵢ, ψ(s)`. -/
def idpEnergy {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  convexPotentialEnergy W (diagApply ψ) (fun y ↦ ∑ i : Fin N, ∫ s in (0 : ℝ)..y i, ψ s) x

theorem idpEnergy_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (ψ : ℝ → ℝ) :
    idpEnergy W ψ = fun x ↦
      -(1 / 2) * ⟪diagApply ψ x, W.toEuclideanLin (diagApply ψ x)⟫_ℝ +
        ⟪x, diagApply ψ x⟫_ℝ - ∑ i : Fin N, ∫ s in (0 : ℝ)..x i, ψ s := by rfl

@[simp]
theorem idpEnergy_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    idpEnergy W ψ x =
      -(1 / 2) * ⟪diagApply ψ x, W.toEuclideanLin (diagApply ψ x)⟫_ℝ +
        ⟪x, diagApply ψ x⟫_ℝ - ∑ i : Fin N, ∫ s in (0 : ℝ)..x i, ψ s := by rfl

end MatricesAndFields

/-! ### 3. Discrete-Time Saliency Iteration and Fixed Points -/

section DiscreteMap

/-- Normalized return ratio `P(Z) = 1 - 1 / Z` from `eq:tmap`. -/
def saliencyRatio (Z : ℝ) : ℝ := 1 - 1 / Z

theorem saliencyRatio_def : saliencyRatio = fun Z : ℝ ↦ 1 - 1 / Z := by rfl

@[simp]
theorem saliencyRatio_apply (Z : ℝ) : saliencyRatio Z = 1 - 1 / Z := by rfl

/-- Discrete-time saliency map `F_κ(Z) = κ * (1 - 1 / Z)`. -/
def saliencyStep (κ Z : ℝ) : ℝ := κ * saliencyRatio Z

theorem saliencyStep_def (κ : ℝ) : saliencyStep κ = fun Z : ℝ ↦ κ * (1 - 1 / Z) := by rfl

@[simp]
theorem saliencyStep_apply (κ Z : ℝ) : saliencyStep κ Z = κ * (1 - 1 / Z) := by rfl

/-- Discrete-time saliency trajectory `Z_t = F_κ^[t](Z_0)`. -/
def saliencyOrbit (κ Z₀ : ℝ) (t : ℕ) : ℝ := (saliencyStep κ)^[t] Z₀

theorem saliencyOrbit_def (κ Z₀ : ℝ) :
    saliencyOrbit κ Z₀ = fun t ↦ (saliencyStep κ)^[t] Z₀ := by rfl

@[simp]
theorem saliencyOrbit_zero (κ Z₀ : ℝ) : saliencyOrbit κ Z₀ 0 = Z₀ := by rfl

@[simp]
theorem saliencyOrbit_succ (κ Z₀ : ℝ) (t : ℕ) :
    saliencyOrbit κ Z₀ (t + 1) = saliencyStep κ (saliencyOrbit κ Z₀ t) := by
  rw [saliencyOrbit_def]
  exact Function.iterate_succ_apply' (saliencyStep κ) t Z₀

/-- Lower fixed-point branch `Z_- = (κ - √(κ² - 4κ)) / 2`. -/
def saliencyFixedMinus (κ : ℝ) : ℝ :=
  (κ - Real.sqrt (κ ^ 2 - 4 * κ)) / 2

theorem saliencyFixedMinus_def :
    saliencyFixedMinus = fun κ : ℝ ↦ (κ - Real.sqrt (κ ^ 2 - 4 * κ)) / 2 := by rfl

@[simp]
theorem saliencyFixedMinus_apply (κ : ℝ) :
    saliencyFixedMinus κ = (κ - Real.sqrt (κ ^ 2 - 4 * κ)) / 2 := by rfl

/-- Upper fixed-point branch `Z_+ = (κ + √(κ² - 4κ)) / 2`. -/
def saliencyFixedPlus (κ : ℝ) : ℝ :=
  (κ + Real.sqrt (κ ^ 2 - 4 * κ)) / 2

theorem saliencyFixedPlus_def :
    saliencyFixedPlus = fun κ : ℝ ↦ (κ + Real.sqrt (κ ^ 2 - 4 * κ)) / 2 := by rfl

@[simp]
theorem saliencyFixedPlus_apply (κ : ℝ) :
    saliencyFixedPlus κ = (κ + Real.sqrt (κ ^ 2 - 4 * κ)) / 2 := by rfl

end DiscreteMap

end Papers.arxiv_2603_03201
