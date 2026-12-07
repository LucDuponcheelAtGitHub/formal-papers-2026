module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "Analytical
   and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation", arXiv:2607.15802v1,
   https://arxiv.org/abs/2607.15802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BarycentricRational
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2607_15802.StaticResponse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix

/-!
# Loewner Matrix Reduced-Order Modeling and Interpolation

Formalization of Section 3 of Alexander Zuyev and Julia Kalosha,
*Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation*
(`arXiv:2607.15802v1`, `Preprint.tex`).

## Main declarations

- `uniformGridNode`, `leftNode`, `rightNode`: uniform `2P`-point sampling grid on
  `[-2π i ν_max, 2π i ν_max] \ {0}` and its alternate splitting into left nodes `μᵢ = ω_{2i-1}`
  and right nodes `λⱼ = ω_{2j}`, with proofs that every node is nonzero and `μᵢ ≠ λⱼ`.
- `loewnerMat`, `shiftedLoewnerMat`: Loewner matrix `\mathbb{L}` and shifted Loewner matrix
  `\mathbb{M}` built on canonical `Complex.loewnerMatrix`, together with the fundamental Sylvester
  identities `\mathbb{M}_{ij} - λⱼ \mathbb{L}_{ij} = vᵢ` and
  `\mathbb{M}_{ij} - μᵢ \mathbb{L}_{ij} = wⱼ`.
- `loewnerHorizPencil`, `loewnerVertPencil`, `exists_loewner_pencil_svd`, `leftTruncProj`,
  `rightTruncProj`: singular value decompositions of `[\mathbb{L}, \mathbb{M}]` and
  `[\mathbb{L}; \mathbb{M}]` (`Preprint.tex:397-408`) and truncation submatrices
  `\mathbf{X}_r, \mathbf{Y}_r`.
- `romE`, `romA`, `romB`, `romC`, `romTransferFunction`: projected reduced-order realization
  `(\mathbf{E}, \mathbf{A}, \mathbf{B}, \mathbf{C})` given by
  `(-\mathbf{X}_r \mathbb{L} \mathbf{Y}_r, -\mathbf{X}_r \mathbb{M} \mathbf{Y}_r,
  \mathbf{X}_r \mathbb{V}, \mathbb{W} \mathbf{Y}_r)` and rational transfer function
  `\tilde{H}(s) = \mathbf{C}(s\mathbf{E} - \mathbf{A})^{-1}\mathbf{B}`.
- `romTransferFunction_interp_right`, `romTransferFunction_interp_left`,
  `svdFullOrderLoewner_interp_right`, `svdFullOrderLoewner_interp_left`,
  `fullOrderLoewner_interp_right`, `fullOrderLoewner_interp_left`: exact frequency-domain
  interpolation theorems `\tilde{H}(λⱼ) = wⱼ` and `\tilde{H}(μᵢ) = vᵢ`.
- `transferFunction₁_imag_freq_im_eq`, `exists_imag_freq_transferFunction₁_im_ne_zero`,
  `exists_benchmark_imag_freq_nonreal`: collocated dissipation identity
  `\mathrm{Im} H₁(iω) = -d ω |H₁(iω)|²` and non-realness witness refuting the
  real-valuedness description of `\mathbb{V}, \mathbb{W}` in `Preprint.tex:396`.
- `maxGridError`: discrete maximal approximation error `E_{\max} = \max |H(s) - \tilde{H}(s)|`
  over the sampled frequency grid.

## Source correspondence

- `Preprint.tex:384-390`: `uniformGridNode`, `leftNode`, `rightNode`, `uniformGridNode_ne_zero`,
  `leftNode_ne_rightNode`.
- `Preprint.tex:392-400`: `loewnerMat`, `shiftedLoewnerMat`, `shiftedLoewnerMat_sub_smul_right`,
  `shiftedLoewnerMat_sub_smul_left`, `loewnerHorizPencil`, `loewnerVertPencil`,
  `exists_loewner_pencil_svd`.
- `Preprint.tex:408-410`: `leftTruncProj`, `rightTruncProj`, `romE`, `romA`, `romB`, `romC`,
  `romTransferFunction`, and the interpolation theorems (`romTransferFunction_interp_right`,
  `romTransferFunction_interp_left`, `svdFullOrderLoewner_interp_right`,
  `svdFullOrderLoewner_interp_left`, `fullOrderLoewner_interp_right`,
  `fullOrderLoewner_interp_left`).
- `Preprint.tex:428`: `maxGridError`.

## Formalization Notes

In `Preprint.tex:396`, the data vectors `\mathbb{V} = (v_i)_{i=1}^P` and
`\mathbb{W} = (w_j)_{j=1}^P` sampled at nodes
`s = \pm i \omega \in [-2\pi i \nu_{\max}, 2\pi i \nu_{\max}] \setminus \{0\}` are described as
real-valued, whereas for `d > 0` the transfer functions `H_1(s), H_2(s)` take
genuinely complex (non-real) values on the imaginary axis (proved in
`transferFunction₁_imag_freq_im_eq` and `exists_imag_freq_transferFunction₁_im_ne_zero`); we type
`v, w : Fin P → ℂ` accordingly. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_15802

open Matrix Complex

/-- Uniformly spaced frequency node `ω_l` (`l ∈ Fin (2 * P)`) on `[-2π i ν_max, 2π i ν_max]`
avoiding the origin (`Preprint.tex:384`). Indexing `l` from `0` to `2P - 1` maps `l` to
`2π i ν_max * (2l + 1 - 2P) / (2P - 1)`. -/
@[expose] noncomputable def uniformGridNode (P : ℕ) (νMax : ℝ) (l : Fin (2 * P)) : ℂ :=
  ((2 * Real.pi * νMax * ((2 * (l.val : ℝ) + 1 - 2 * (P : ℝ)) / (2 * (P : ℝ) - 1)) : ℝ) : ℂ) * I

theorem uniformGridNode_def (P : ℕ) (νMax : ℝ) (l : Fin (2 * P)) :
    uniformGridNode P νMax l =
      ((2 * Real.pi * νMax * ((2 * (l.val : ℝ) + 1 - 2 * (P : ℝ)) / (2 * (P : ℝ) - 1)) : ℝ) : ℂ) *
        I :=
  rfl

/-- Every node of the uniform `2P`-point sampling grid is nonzero for `P ≥ 1` and `ν_max > 0`
(`Preprint.tex:384`). -/
theorem uniformGridNode_ne_zero {P : ℕ} (hP : 1 ≤ P) {νMax : ℝ} (hν : 0 < νMax)
    (l : Fin (2 * P)) :
    uniformGridNode P νMax l ≠ 0 := by
  rw [uniformGridNode_def]
  refine mul_ne_zero ?_ I_ne_zero
  rw [ofReal_ne_zero]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (ne_of_gt hν)) ?_
  have hden : (2 * (P : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
    linarith
  refine div_ne_zero ?_ hden
  intro hnum
  have hint : ((2 * (l.val : ℤ) + 1 - 2 * (P : ℤ) : ℤ) : ℝ) = 0 := by
    push_cast
    exact hnum
  have hzero : (2 * (l.val : ℤ) + 1 - 2 * (P : ℤ)) = 0 := Int.cast_eq_zero.mp hint
  omega

/-- Each grid node lies in the closed imaginary interval `[-2π i ν_max, 2π i ν_max]`. -/
theorem norm_uniformGridNode_le {P : ℕ} (hP : 1 ≤ P) {νMax : ℝ} (hν : 0 < νMax)
    (l : Fin (2 * P)) :
    ‖uniformGridNode P νMax l‖ ≤ 2 * Real.pi * νMax := by
  rw [uniformGridNode_def, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hν)]
  have hP' : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hden : 0 < 2 * (P : ℝ) - 1 := by linarith
  have hl0 : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
  have hl1 : (l.val : ℝ) ≤ 2 * (P : ℝ) - 1 := by
    have : l.val + 1 ≤ 2 * P := l.isLt
    have hcast : ((l.val + 1 : ℕ) : ℝ) ≤ ((2 * P : ℕ) : ℝ) := Nat.cast_le.mpr this
    push_cast at hcast
    linarith
  have habs : |(2 * (l.val : ℝ) + 1 - 2 * (P : ℝ)) / (2 * (P : ℝ) - 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
    constructor <;> linarith
  nlinarith [mul_pos (mul_pos two_pos Real.pi_pos) hν]

/-- Distinct indices yield distinct grid nodes when `P ≥ 1` and `ν_max > 0`. -/
theorem uniformGridNode_injective {P : ℕ} (hP : 1 ≤ P) {νMax : ℝ} (hν : 0 < νMax) :
    Function.Injective (uniformGridNode P νMax) := by
  intro l₁ l₂ h
  simp only [uniformGridNode_def, mul_eq_mul_right_iff, I_ne_zero, or_false, ofReal_inj] at h
  have hpre : 2 * Real.pi * νMax ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (ne_of_gt hν)
  have hdiv := mul_left_cancel₀ hpre h
  have hden : (2 * (P : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
    linarith
  have hcross := (div_eq_div_iff hden hden).mp hdiv
  have hnum := mul_right_cancel₀ hden hcross
  have hl : (l₁.val : ℝ) = (l₂.val : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hl)

/-- Left interpolation nodes `μᵢ = ω_{2i-1}` (0-based index `2i`) in alternate splitting
(`Preprint.tex:386`). -/
noncomputable def leftNode (P : ℕ) (νMax : ℝ) (i : Fin P) : ℂ :=
  uniformGridNode P νMax ⟨2 * i.val, by omega⟩

/-- Right interpolation nodes `λⱼ = ω_{2j}` (0-based index `2j + 1`) in alternate splitting
(`Preprint.tex:386`). -/
noncomputable def rightNode (P : ℕ) (νMax : ℝ) (j : Fin P) : ℂ :=
  uniformGridNode P νMax ⟨2 * j.val + 1, by omega⟩

/-- Left and right nodes in alternate splitting are mutually disjoint (`Preprint.tex:386-389`). -/
theorem leftNode_ne_rightNode {P : ℕ} (hP : 1 ≤ P) {νMax : ℝ} (hν : 0 < νMax) (i j : Fin P) :
    leftNode P νMax i ≠ rightNode P νMax j := by
  intro h
  have hinj := uniformGridNode_injective hP hν h
  have hval := congrArg Fin.val hinj
  dsimp at hval
  omega

/-- Loewner matrix `\mathbb{L}_{ij} = (vᵢ - wⱼ) / (μᵢ - λⱼ)` (`Preprint.tex:394`), defined via
the canonical `Complex.loewnerMatrix`. -/
noncomputable def loewnerMat {P : ℕ} (μ v lam w : Fin P → ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  Complex.loewnerMatrix μ v lam w

@[simp]
theorem loewnerMat_apply {P : ℕ} (μ v lam w : Fin P → ℂ) (i j : Fin P) :
    loewnerMat μ v lam w i j = (v i - w j) / (μ i - lam j) :=
  Complex.loewnerMatrix_apply μ v lam w i j

/-- Shifted Loewner matrix `\mathbb{M}_{ij} = (μᵢ vᵢ - λⱼ wⱼ) / (μᵢ - λⱼ)`
(`Preprint.tex:394`), expressed via `Complex.loewnerMatrix`. -/
noncomputable def shiftedLoewnerMat {P : ℕ} (μ v lam w : Fin P → ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  Complex.loewnerMatrix μ (fun i ↦ μ i * v i) lam (fun j ↦ lam j * w j)

@[simp]
theorem shiftedLoewnerMat_apply {P : ℕ} (μ v lam w : Fin P → ℂ) (i j : Fin P) :
    shiftedLoewnerMat μ v lam w i j = (μ i * v i - lam j * w j) / (μ i - lam j) :=
  Complex.loewnerMatrix_apply μ (fun i ↦ μ i * v i) lam (fun j ↦ lam j * w j) i j

/-- Right Sylvester identity for the Loewner pencil: `\mathbb{M}_{ij} - λⱼ \mathbb{L}_{ij} = vᵢ`
whenever `μᵢ ≠ λⱼ`. -/
theorem shiftedLoewnerMat_sub_smul_right {P : ℕ} {μ lam : Fin P → ℂ}
    (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (i j : Fin P) :
    shiftedLoewnerMat μ v lam w i j - lam j * loewnerMat μ v lam w i j = v i := by
  rw [shiftedLoewnerMat_apply, loewnerMat_apply]
  have hne : μ i - lam j ≠ 0 := sub_ne_zero.mpr (hsep i j)
  field_simp [hne]
  ring

/-- Left Sylvester identity for the Loewner pencil: `\mathbb{M}_{ij} - μᵢ \mathbb{L}_{ij} = wⱼ`
whenever `μᵢ ≠ λⱼ`. -/
theorem shiftedLoewnerMat_sub_smul_left {P : ℕ} {μ lam : Fin P → ℂ}
    (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (i j : Fin P) :
    shiftedLoewnerMat μ v lam w i j - μ i * loewnerMat μ v lam w i j = w j := by
  rw [shiftedLoewnerMat_apply, loewnerMat_apply]
  have hne : μ i - lam j ≠ 0 := sub_ne_zero.mpr (hsep i j)
  field_simp [hne]
  ring

/-- Column-action form of the right Sylvester identity:
`(\mathbb{M} - λⱼ \mathbb{L}) eⱼ = \mathbb{V}`. -/
theorem shiftedLoewnerMat_sub_smul_mulVec_single {P : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (j : Fin P) :
    (shiftedLoewnerMat μ v lam w - lam j • loewnerMat μ v lam w).mulVec (Pi.single j 1) = v := by
  ext i
  simp only [mulVec_single, MulOpposite.op_one, one_smul]
  exact shiftedLoewnerMat_sub_smul_right hsep v w i j

/-- Row-action form of the left Sylvester identity:
`eᵢᵀ (\mathbb{M} - μᵢ \mathbb{L}) = \mathbb{W}`. -/
theorem vecMul_single_shiftedLoewnerMat_sub_smul {P : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (i : Fin P) :
    Pi.single i 1 ᵥ* (shiftedLoewnerMat μ v lam w - μ i • loewnerMat μ v lam w) = w := by
  ext j
  simp only [single_vecMul, one_smul]
  exact shiftedLoewnerMat_sub_smul_left hsep v w i j

/-- Horizontal Loewner matrix pencil `[\mathbb{L}, \mathbb{M}] ∈ ℂ^{P × 2P}`
(`Preprint.tex:398`). -/
def loewnerHorizPencil {P : ℕ} (L M : Matrix (Fin P) (Fin P) ℂ) :
    Matrix (Fin P) (Fin (P + P)) ℂ :=
  Matrix.of fun i k ↦ if h : k.val < P then L i ⟨k.val, h⟩ else M i ⟨k.val - P, by omega⟩

/-- Vertical Loewner matrix pencil `[\mathbb{L}; \mathbb{M}] ∈ ℂ^{2P × P}` (`Preprint.tex:399`). -/
def loewnerVertPencil {P : ℕ} (L M : Matrix (Fin P) (Fin P) ℂ) :
    Matrix (Fin (P + P)) (Fin P) ℂ :=
  Matrix.of fun k j ↦ if h : k.val < P then L ⟨k.val, h⟩ j else M ⟨k.val - P, by omega⟩ j

/-- Ordered singular value decompositions of the horizontal and vertical Loewner pencils
(`Preprint.tex:397-400`):
`[\mathbb{L}, \mathbb{M}] = \mathbf{Y} \Sigma_1 \bar{\mathbf{X}}` and
`[\mathbb{L}; \mathbb{M}] = \bar{\mathbf{Y}} \Sigma_2 \mathbf{X}`,
with unitary factors `\mathbf{Y}, \mathbf{X} ∈ U(P)`, `\bar{\mathbf{X}}, \bar{\mathbf{Y}} ∈ U(2P)`
and nonincreasing nonnegative singular values `Matrix.OrderedSVD.singVal`. -/
theorem exists_loewner_pencil_svd {P : ℕ} (L M : Matrix (Fin P) (Fin P) ℂ) :
    ∃ (Y : Matrix.unitaryGroup (Fin P) ℂ) (Xbar : Matrix.unitaryGroup (Fin (P + P)) ℂ)
      (Ybar : Matrix.unitaryGroup (Fin (P + P)) ℂ) (X : Matrix.unitaryGroup (Fin P) ℂ),
      loewnerHorizPencil L M = (Y : Matrix (Fin P) (Fin P) ℂ) *
        Matrix.OrderedSVD.rectDiag P (P + P)
          (fun k ↦ (Matrix.OrderedSVD.singVal (loewnerHorizPencil L M) k : ℂ)) *
        (Xbar : Matrix (Fin (P + P)) (Fin (P + P)) ℂ) ∧
      loewnerVertPencil L M = (Ybar : Matrix (Fin (P + P)) (Fin (P + P)) ℂ) *
        Matrix.OrderedSVD.rectDiag (P + P) P
          (fun k ↦ (Matrix.OrderedSVD.singVal (loewnerVertPencil L M) k : ℂ)) *
        (X : Matrix (Fin P) (Fin P) ℂ) := by
  obtain ⟨Y, Vbar, hH⟩ := Matrix.OrderedSVD.exists_svd_factorization (loewnerHorizPencil L M)
  obtain ⟨Ybar, V, hV⟩ := Matrix.OrderedSVD.exists_svd_factorization (loewnerVertPencil L M)
  exact ⟨Y, star Vbar, Ybar, star V, hH, hV⟩

/-- Left truncation submatrix `\mathbf{X}_r ∈ ℂ^{r × P}` retaining the leading `r` rows of
`\mathbf{X} ∈ ℂ^{P × P}` (`Preprint.tex:408`). -/
def leftTruncProj {P r : ℕ} (hr : r ≤ P) (X : Matrix (Fin P) (Fin P) ℂ) :
    Matrix (Fin r) (Fin P) ℂ :=
  Matrix.of fun i j ↦ X ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ j

/-- Right truncation submatrix `\mathbf{Y}_r ∈ ℂ^{P × r}` retaining the leading `r` columns of
`\mathbf{Y} ∈ ℂ^{P × P}` (`Preprint.tex:408`). -/
def rightTruncProj {P r : ℕ} (hr : r ≤ P) (Y : Matrix (Fin P) (Fin P) ℂ) :
    Matrix (Fin P) (Fin r) ℂ :=
  Matrix.of fun i j ↦ Y i ⟨j.val, lt_of_lt_of_le j.isLt hr⟩

/-- Reduced-order descriptor matrix `\mathbf{E} = -\mathbf{X}_r \mathbb{L} \mathbf{Y}_r`
(`Preprint.tex:409`). -/
def romE {P r : ℕ} (Xr : Matrix (Fin r) (Fin P) ℂ) (Yr : Matrix (Fin P) (Fin r) ℂ)
    (L : Matrix (Fin P) (Fin P) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  -(Xr * L * Yr)

/-- Reduced-order state matrix `\mathbf{A} = -\mathbf{X}_r \mathbb{M} \mathbf{Y}_r`
(`Preprint.tex:409`). -/
def romA {P r : ℕ} (Xr : Matrix (Fin r) (Fin P) ℂ) (Yr : Matrix (Fin P) (Fin r) ℂ)
    (M : Matrix (Fin P) (Fin P) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  -(Xr * M * Yr)

/-- Reduced-order input vector `\mathbf{B} = \mathbf{X}_r \mathbb{V}` (`Preprint.tex:409`). -/
def romB {P r : ℕ} (Xr : Matrix (Fin r) (Fin P) ℂ) (v : Fin P → ℂ) : Fin r → ℂ :=
  Xr.mulVec v

/-- Reduced-order output covector `\mathbf{C} = \mathbb{W} \mathbf{Y}_r` (`Preprint.tex:409`). -/
def romC {P r : ℕ} (Yr : Matrix (Fin P) (Fin r) ℂ) (w : Fin P → ℂ) : Fin r → ℂ :=
  w ᵥ* Yr

/-- Reduced-order transfer function `\tilde{H}(s) = \mathbf{C}(s\mathbf{E} - \mathbf{A})^{-1}`
`\mathbf{B}` (`Preprint.tex:410`). -/
@[expose] noncomputable def romTransferFunction {r : ℕ} (E A : Matrix (Fin r) (Fin r) ℂ)
    (B C : Fin r → ℂ) (s : ℂ) : ℂ :=
  dotProduct C ((s • E - A)⁻¹.mulVec B)

theorem romTransferFunction_def {r : ℕ} (E A : Matrix (Fin r) (Fin r) ℂ)
    (B C : Fin r → ℂ) (s : ℂ) :
    romTransferFunction E A B C s = dotProduct C ((s • E - A)⁻¹.mulVec B) :=
  rfl

/-- Right tangential/projected Loewner interpolation (`Preprint.tex:392, 408-410`): whenever the
right standard basis vector `eⱼ` lies in `range(\mathbf{Y}_r)` and `λⱼ \mathbf{E} - \mathbf{A}`
is nonsingular, `\tilde{H}(λⱼ) = wⱼ`. -/
theorem romTransferFunction_interp_right {P r : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ)
    (Xr : Matrix (Fin r) (Fin P) ℂ) (Yr : Matrix (Fin P) (Fin r) ℂ)
    {j : Fin P} {u : Fin r → ℂ} (hu : Yr.mulVec u = Pi.single j 1)
    (hdet : (lam j • romE Xr Yr (loewnerMat μ v lam w) -
      romA Xr Yr (shiftedLoewnerMat μ v lam w)).det ≠ 0) :
    romTransferFunction
      (romE Xr Yr (loewnerMat μ v lam w))
      (romA Xr Yr (shiftedLoewnerMat μ v lam w))
      (romB Xr v) (romC Yr w) (lam j) = w j := by
  let L := loewnerMat μ v lam w
  let M := shiftedLoewnerMat μ v lam w
  let E := romE Xr Yr L
  let A := romA Xr Yr M
  have hpencil : lam j • E - A = Xr * (M - lam j • L) * Yr := by
    simp only [E, A, romE, romA, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg, sub_neg_eq_add]
    abel
  have hmul : (lam j • E - A).mulVec u = romB Xr v := by
    rw [hpencil, ← mulVec_mulVec, ← mulVec_mulVec, hu,
      shiftedLoewnerMat_sub_smul_mulVec_single hsep]
    rfl
  have hinv : (lam j • E - A)⁻¹.mulVec (romB Xr v) = u := by
    rw [← hmul, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  rw [romTransferFunction_def, hinv, romC, ← dotProduct_mulVec, hu, dotProduct_single, mul_one]

/-- Left tangential/projected Loewner interpolation (`Preprint.tex:392, 408-410`): whenever the
left standard basis covector `eᵢᵀ` lies in `range(\mathbf{X}_rᵀ)` and
`μᵢ \mathbf{E} - \mathbf{A}` is nonsingular, `\tilde{H}(μᵢ) = vᵢ`. -/
theorem romTransferFunction_interp_left {P r : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ)
    (Xr : Matrix (Fin r) (Fin P) ℂ) (Yr : Matrix (Fin P) (Fin r) ℂ)
    {i : Fin P} {z : Fin r → ℂ} (hz : z ᵥ* Xr = Pi.single i 1)
    (hdet : (μ i • romE Xr Yr (loewnerMat μ v lam w) -
      romA Xr Yr (shiftedLoewnerMat μ v lam w)).det ≠ 0) :
    romTransferFunction
      (romE Xr Yr (loewnerMat μ v lam w))
      (romA Xr Yr (shiftedLoewnerMat μ v lam w))
      (romB Xr v) (romC Yr w) (μ i) = v i := by
  let L := loewnerMat μ v lam w
  let M := shiftedLoewnerMat μ v lam w
  let E := romE Xr Yr L
  let A := romA Xr Yr M
  have hpencil : μ i • E - A = Xr * (M - μ i • L) * Yr := by
    simp only [E, A, romE, romA, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg, sub_neg_eq_add]
    abel
  have hmul : z ᵥ* (μ i • E - A) = romC Yr w := by
    rw [hpencil, ← vecMul_vecMul, ← vecMul_vecMul, hz,
      vecMul_single_shiftedLoewnerMat_sub_smul hsep]
    rfl
  change dotProduct (romC Yr w) ((μ i • E - A)⁻¹.mulVec (romB Xr v)) = v i
  rw [← hmul, dotProduct_mulVec, vecMul_vecMul,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), vecMul_one, romB, dotProduct_mulVec,
    hz, single_dotProduct, one_mul]

/-- Truncated SVD-projected right Loewner interpolation (`Preprint.tex:397-410`): for any
reduction order `r ≤ P` and unitary factors `X, Y ∈ U(P)` from `exists_loewner_pencil_svd`,
with `\mathbf{X}_r = leftTruncProj hr X` and `\mathbf{Y}_r = rightTruncProj hr Y`, if
`eⱼ ∈ range(\mathbf{Y}_r)` and `λⱼ \mathbf{E} - \mathbf{A}` is nonsingular, then
`\tilde{H}(λⱼ) = wⱼ`. -/
theorem svdRomTransferFunction_interp_right {P r : ℕ} (hr : r ≤ P)
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ)
    (X Y : Matrix.unitaryGroup (Fin P) ℂ)
    {j : Fin P} {u : Fin r → ℂ}
    (hu : (rightTruncProj hr (Y : Matrix (Fin P) (Fin P) ℂ)).mulVec u = Pi.single j 1)
    (hdet : (lam j • romE (leftTruncProj hr (X : Matrix (Fin P) (Fin P) ℂ))
        (rightTruncProj hr (Y : Matrix (Fin P) (Fin P) ℂ)) (loewnerMat μ v lam w) -
      romA (leftTruncProj hr (X : Matrix (Fin P) (Fin P) ℂ))
        (rightTruncProj hr (Y : Matrix (Fin P) (Fin P) ℂ))
        (shiftedLoewnerMat μ v lam w)).det ≠ 0) :
    romTransferFunction
      (romE (leftTruncProj hr (X : Matrix (Fin P) (Fin P) ℂ))
        (rightTruncProj hr (Y : Matrix (Fin P) (Fin P) ℂ)) (loewnerMat μ v lam w))
      (romA (leftTruncProj hr (X : Matrix (Fin P) (Fin P) ℂ))
        (rightTruncProj hr (Y : Matrix (Fin P) (Fin P) ℂ)) (shiftedLoewnerMat μ v lam w))
      (romB (leftTruncProj hr (X : Matrix (Fin P) (Fin P) ℂ)) v)
      (romC (rightTruncProj hr (Y : Matrix (Fin P) (Fin P) ℂ)) w) (lam j) = w j :=
  romTransferFunction_interp_right hsep v w _ _ hu hdet

/-- Truncated SVD-projected left Loewner interpolation (`Preprint.tex:397-410`): for any
reduction order `r ≤ P` and unitary factors `X, Y ∈ U(P)` from `exists_loewner_pencil_svd`,
if `eᵢᵀ ∈ range(\mathbf{X}_rᵀ)` and `μᵢ \mathbf{E} - \mathbf{A}` is nonsingular, then
`\tilde{H}(μᵢ) = vᵢ`. -/
theorem svdRomTransferFunction_interp_left {P r : ℕ} (hr : r ≤ P)
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ)
    (X Y : Matrix.unitaryGroup (Fin P) ℂ)
    {i : Fin P} {z : Fin r → ℂ}
    (hz : z ᵥ* leftTruncProj hr (X : Matrix (Fin P) (Fin P) ℂ) = Pi.single i 1)
    (hdet : (μ i • romE (leftTruncProj hr (X : Matrix (Fin P) (Fin P) ℂ))
        (rightTruncProj hr (Y : Matrix (Fin P) (Fin P) ℂ)) (loewnerMat μ v lam w) -
      romA (leftTruncProj hr (X : Matrix (Fin P) (Fin P) ℂ))
        (rightTruncProj hr (Y : Matrix (Fin P) (Fin P) ℂ))
        (shiftedLoewnerMat μ v lam w)).det ≠ 0) :
    romTransferFunction
      (romE (leftTruncProj hr (X : Matrix (Fin P) (Fin P) ℂ))
        (rightTruncProj hr (Y : Matrix (Fin P) (Fin P) ℂ)) (loewnerMat μ v lam w))
      (romA (leftTruncProj hr (X : Matrix (Fin P) (Fin P) ℂ))
        (rightTruncProj hr (Y : Matrix (Fin P) (Fin P) ℂ)) (shiftedLoewnerMat μ v lam w))
      (romB (leftTruncProj hr (X : Matrix (Fin P) (Fin P) ℂ)) v)
      (romC (rightTruncProj hr (Y : Matrix (Fin P) (Fin P) ℂ)) w) (μ i) = v i :=
  romTransferFunction_interp_left hsep v w _ _ hz hdet

private lemma unitary_det_ne_zero {P : ℕ} (U : Matrix.unitaryGroup (Fin P) ℂ) :
    (U : Matrix (Fin P) (Fin P) ℂ).det ≠ 0 := by
  have hmul : (U : Matrix (Fin P) (Fin P) ℂ) * (U : Matrix (Fin P) (Fin P) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.prop
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul (hdet ▸ one_ne_zero)

private lemma leftTruncProj_le_rfl {P : ℕ} (X : Matrix (Fin P) (Fin P) ℂ) :
    leftTruncProj le_rfl X = X := by
  ext i j; rfl

private lemma rightTruncProj_le_rfl {P : ℕ} (Y : Matrix (Fin P) (Fin P) ℂ) :
    rightTruncProj le_rfl Y = Y := by
  ext i j; rfl

/-- Full-order (`r = P`) SVD-projected right Loewner interpolation (`Preprint.tex:397-410`): for
any unitary SVD factors `X, Y ∈ U(P)` (such as those produced by `exists_loewner_pencil_svd`),
with `X_P = leftTruncProj le_rfl X` and `Y_P = rightTruncProj le_rfl Y`, whenever
`\det(\mathbb{M} - λⱼ \mathbb{L}) ≠ 0`, `\tilde{H}(λⱼ) = wⱼ`. -/
theorem svdFullOrderLoewner_interp_right {P : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ)
    (X Y : Matrix.unitaryGroup (Fin P) ℂ) (j : Fin P)
    (hdet : (shiftedLoewnerMat μ v lam w - lam j • loewnerMat μ v lam w).det ≠ 0) :
    let Xr := leftTruncProj le_rfl (X : Matrix (Fin P) (Fin P) ℂ)
    let Yr := rightTruncProj le_rfl (Y : Matrix (Fin P) (Fin P) ℂ)
    romTransferFunction
      (romE Xr Yr (loewnerMat μ v lam w))
      (romA Xr Yr (shiftedLoewnerMat μ v lam w))
      (romB Xr v) (romC Yr w) (lam j) = w j := by
  intro Xr Yr
  have hYr : Yr = (Y : Matrix (Fin P) (Fin P) ℂ) := rightTruncProj_le_rfl _
  have hXr : Xr = (X : Matrix (Fin P) (Fin P) ℂ) := leftTruncProj_le_rfl _
  have hYY : (Y : Matrix (Fin P) (Fin P) ℂ) * (Y : Matrix (Fin P) (Fin P) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp Y.prop
  have hu : Yr.mulVec ((Y : Matrix (Fin P) (Fin P) ℂ)ᴴ.mulVec (Pi.single j 1)) = Pi.single j 1 := by
    rw [hYr, mulVec_mulVec, hYY, one_mulVec]
  have hdet' : (lam j • romE Xr Yr (loewnerMat μ v lam w) -
      romA Xr Yr (shiftedLoewnerMat μ v lam w)).det ≠ 0 := by
    have hpencil : lam j • romE Xr Yr (loewnerMat μ v lam w) -
        romA Xr Yr (shiftedLoewnerMat μ v lam w) =
        Xr * (shiftedLoewnerMat μ v lam w - lam j • loewnerMat μ v lam w) * Yr := by
      simp only [romE, romA, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_neg, sub_neg_eq_add]
      abel
    rw [hpencil, hXr, hYr, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (unitary_det_ne_zero X) hdet) (unitary_det_ne_zero Y)
  exact svdRomTransferFunction_interp_right le_rfl hsep v w X Y hu hdet'

/-- Full-order (`r = P`) SVD-projected left Loewner interpolation (`Preprint.tex:397-410`): for
any unitary SVD factors `X, Y ∈ U(P)` (such as those produced by `exists_loewner_pencil_svd`),
with `X_P = leftTruncProj le_rfl X` and `Y_P = rightTruncProj le_rfl Y`, whenever
`\det(\mathbb{M} - μᵢ \mathbb{L}) ≠ 0`, `\tilde{H}(μᵢ) = vᵢ`. -/
theorem svdFullOrderLoewner_interp_left {P : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ)
    (X Y : Matrix.unitaryGroup (Fin P) ℂ) (i : Fin P)
    (hdet : (shiftedLoewnerMat μ v lam w - μ i • loewnerMat μ v lam w).det ≠ 0) :
    let Xr := leftTruncProj le_rfl (X : Matrix (Fin P) (Fin P) ℂ)
    let Yr := rightTruncProj le_rfl (Y : Matrix (Fin P) (Fin P) ℂ)
    romTransferFunction
      (romE Xr Yr (loewnerMat μ v lam w))
      (romA Xr Yr (shiftedLoewnerMat μ v lam w))
      (romB Xr v) (romC Yr w) (μ i) = v i := by
  intro Xr Yr
  have hYr : Yr = (Y : Matrix (Fin P) (Fin P) ℂ) := rightTruncProj_le_rfl _
  have hXr : Xr = (X : Matrix (Fin P) (Fin P) ℂ) := leftTruncProj_le_rfl _
  have hXX : (X : Matrix (Fin P) (Fin P) ℂ)ᴴ * (X : Matrix (Fin P) (Fin P) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp X.prop
  have hz : (Pi.single i 1 ᵥ* (X : Matrix (Fin P) (Fin P) ℂ)ᴴ) ᵥ* Xr = Pi.single i 1 := by
    rw [hXr, vecMul_vecMul, hXX, vecMul_one]
  have hdet' : (μ i • romE Xr Yr (loewnerMat μ v lam w) -
      romA Xr Yr (shiftedLoewnerMat μ v lam w)).det ≠ 0 := by
    have hpencil : μ i • romE Xr Yr (loewnerMat μ v lam w) -
        romA Xr Yr (shiftedLoewnerMat μ v lam w) =
        Xr * (shiftedLoewnerMat μ v lam w - μ i • loewnerMat μ v lam w) * Yr := by
      simp only [romE, romA, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_neg, sub_neg_eq_add]
      abel
    rw [hpencil, hXr, hYr, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (unitary_det_ne_zero X) hdet) (unitary_det_ne_zero Y)
  exact svdRomTransferFunction_interp_left le_rfl hsep v w X Y hz hdet'

/-- Full-order (`r = P`, `\mathbf{X}_r = \mathbf{Y}_r = I_P`) right interpolation:
`\tilde{H}(λⱼ) = wⱼ`. -/
theorem fullOrderLoewner_interp_right {P : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (j : Fin P)
    (hdet : (lam j • romE (1 : Matrix (Fin P) (Fin P) ℂ) 1 (loewnerMat μ v lam w) -
      romA 1 1 (shiftedLoewnerMat μ v lam w)).det ≠ 0) :
    romTransferFunction
      (romE (1 : Matrix (Fin P) (Fin P) ℂ) 1 (loewnerMat μ v lam w))
      (romA 1 1 (shiftedLoewnerMat μ v lam w))
      (romB 1 v) (romC 1 w) (lam j) = w j :=
  romTransferFunction_interp_right hsep v w 1 1 (u := Pi.single j 1) (one_mulVec _) hdet

/-- Full-order (`r = P`, `\mathbf{X}_r = \mathbf{Y}_r = I_P`) left interpolation:
`\tilde{H}(μᵢ) = vᵢ`. -/
theorem fullOrderLoewner_interp_left {P : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (i : Fin P)
    (hdet : (μ i • romE (1 : Matrix (Fin P) (Fin P) ℂ) 1 (loewnerMat μ v lam w) -
      romA 1 1 (shiftedLoewnerMat μ v lam w)).det ≠ 0) :
    romTransferFunction
      (romE (1 : Matrix (Fin P) (Fin P) ℂ) 1 (loewnerMat μ v lam w))
      (romA 1 1 (shiftedLoewnerMat μ v lam w))
      (romB 1 v) (romC 1 w) (μ i) = v i :=
  romTransferFunction_interp_left hsep v w 1 1 (z := Pi.single i 1) (vecMul_one _) hdet

/-- Discrete maximal approximation error `E_{\max} = \max_k |H(ω_k) - \tilde{H}(ω_k)|`
(`Preprint.tex:428`) over a nonempty sampled frequency grid `ω : Fin N → ℂ`. -/
noncomputable def maxGridError {N : ℕ} (hN : 0 < N) (ω : Fin N → ℂ) (H Htilde : ℂ → ℂ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun k ↦ ‖H (ω k) - Htilde (ω k)‖)

theorem maxGridError_nonneg {N : ℕ} (hN : 0 < N) (ω : Fin N → ℂ) (H Htilde : ℂ → ℂ) :
    0 ≤ maxGridError hN ω H Htilde :=
  le_trans (norm_nonneg _)
    (Finset.le_sup' (fun k ↦ ‖H (ω k) - Htilde (ω k)‖) (Finset.mem_univ ⟨0, hN⟩))

theorem norm_sub_le_maxGridError {N : ℕ} (hN : 0 < N) (ω : Fin N → ℂ) (H Htilde : ℂ → ℂ)
    (k : Fin N) :
    ‖H (ω k) - Htilde (ω k)‖ ≤ maxGridError hN ω H Htilde :=
  Finset.le_sup' (fun j ↦ ‖H (ω j) - Htilde (ω j)‖) (Finset.mem_univ k)

theorem maxGridError_eq_zero_of_eqOn {N : ℕ} (hN : 0 < N) (ω : Fin N → ℂ) (H Htilde : ℂ → ℂ)
    (hinterp : ∀ k, Htilde (ω k) = H (ω k)) :
    maxGridError hN ω H Htilde = 0 := by
  apply le_antisymm _ (maxGridError_nonneg hN ω H Htilde)
  exact Finset.sup'_le _ _ fun k _ ↦ by simp [hinterp k]

section ImaginaryAxisNonRealness

open scoped ComplexConjugate

private lemma flux_hasDerivAt {P : TimoshenkoBeamParams} {s : ℂ}
    (w wx wxx ψ ψx ψxx : ℝ → ℂ)
    {a b : ℝ} (x : ℝ) (hx : x ∈ Set.Icc a b)
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (wx t) t)
    (hwx : ∀ t ∈ Set.Icc a b, HasDerivAt wx (wxx t) t)
    (hψ : ∀ t ∈ Set.Icc a b, HasDerivAt ψ (ψx t) t)
    (hψx : ∀ t ∈ Set.Icc a b, HasDerivAt ψx (ψxx t) t)
    (hode_w : ∀ t ∈ Set.Icc a b,
      (P.shearStiffness : ℂ) * (wxx t - ψx t) - (P.linearDensity : ℂ) * s ^ 2 * w t = 0)
    (hode_ψ : ∀ t ∈ Set.Icc a b,
      (P.bendingStiffness : ℂ) * ψxx t + (P.shearStiffness : ℂ) * (wx t - ψ t) -
        (P.rotaryInertia : ℂ) * s ^ 2 * ψ t = 0) :
    HasDerivAt
      (fun t ↦ (P.shearStiffness : ℂ) * (wx t - ψ t) * star (w t) +
        (P.bendingStiffness : ℂ) * ψx t * star (ψ t))
      ((P.linearDensity : ℂ) * s ^ 2 * (w x * star (w x)) +
        (P.rotaryInertia : ℂ) * s ^ 2 * (ψ x * star (ψ x)) +
        (P.shearStiffness : ℂ) * ((wx x - ψ x) * star (wx x - ψ x)) +
        (P.bendingStiffness : ℂ) * (ψx x * star (ψx x))) x := by
  have hd1 := ((hwx x hx).sub (hψ x hx)).const_mul (P.shearStiffness : ℂ)
  have hd1_mul := hd1.mul (hw x hx).star
  have hd2 := (hψx x hx).const_mul (P.bendingStiffness : ℂ)
  have hd2_mul := hd2.mul (hψ x hx).star
  refine (hd1_mul.add hd2_mul).congr_deriv ?_
  have hw_eq : (P.shearStiffness : ℂ) * (wxx x - ψx x) =
      (P.linearDensity : ℂ) * s ^ 2 * w x := sub_eq_zero.mp (hode_w x hx)
  have hψ_eq : (P.bendingStiffness : ℂ) * ψxx x =
      (P.rotaryInertia : ℂ) * s ^ 2 * ψ x - (P.shearStiffness : ℂ) * (wx x - ψ x) := by
    linear_combination hode_ψ x hx
  calc
    (P.shearStiffness : ℂ) * (wxx x - ψx x) * star (w x) +
        (P.shearStiffness : ℂ) * (wx x - ψ x) * star (wx x) +
        ((P.bendingStiffness : ℂ) * ψxx x * star (ψ x) +
          (P.bendingStiffness : ℂ) * ψx x * star (ψx x))
      = ((P.linearDensity : ℂ) * s ^ 2 * w x) * star (w x) +
          (P.shearStiffness : ℂ) * (wx x - ψ x) * star (wx x) +
          (((P.rotaryInertia : ℂ) * s ^ 2 * ψ x - (P.shearStiffness : ℂ) * (wx x - ψ x)) *
            star (ψ x) + (P.bendingStiffness : ℂ) * ψx x * star (ψx x)) := by
          rw [hw_eq, hψ_eq]
    _ = (P.linearDensity : ℂ) * s ^ 2 * (w x * star (w x)) +
          (P.rotaryInertia : ℂ) * s ^ 2 * (ψ x * star (ψ x)) +
          (P.shearStiffness : ℂ) * ((wx x - ψ x) * (star (wx x) - star (ψ x))) +
          (P.bendingStiffness : ℂ) * (ψx x * star (ψx x)) := by ring
    _ = _ := by rw [star_sub]

/-- Collocated frequency-domain dissipation identity (`Preprint.tex:188, 313, 396`): whenever
`\ell_k = \ell_0` (`P.sensorPos = P.shakerPos`) and `i ω ∈ S`, the imaginary part of `H₁(i ω)`
satisfies `\mathrm{Im} H₁(i ω) = -d ω ‖H₁(i ω)‖²`. -/
theorem transferFunction₁_imag_freq_im_eq (P : TimoshenkoBeamParams)
    (hcol : P.sensorPos = P.shakerPos) {ω : ℝ}
    (hreg : ((ω : ℂ) * I) ∈ regularFreqSet P) :
    (transferFunction₁ P ((ω : ℂ) * I)).im =
      -(P.dampingCoeff * ω * ‖transferFunction₁ P ((ω : ℂ) * I)‖ ^ 2) := by
  let s : ℂ := (ω : ℂ) * I
  obtain ⟨sol, -⟩ := existsUnique_laplaceBVP_of_mem_regularFreqSet P hreg 1
  have hout := laplaceBVP_output₁_eq P hreg 1 sol
  rw [mul_one, LaplaceBVP.output₁_def, hcol] at hout
  simp only [le_rfl, ↓reduceIte] at hout
  let ΦL : ℝ → ℂ := fun x ↦
    (P.shearStiffness : ℂ) * (sol.wxL x - sol.ψL x) * star (sol.wL x) +
      (P.bendingStiffness : ℂ) * sol.ψxL x * star (sol.ψL x)
  let ΦR : ℝ → ℂ := fun x ↦
    (P.shearStiffness : ℂ) * (sol.wxR x - sol.ψR x) * star (sol.wR x) +
      (P.bendingStiffness : ℂ) * sol.ψxR x * star (sol.ψR x)
  have hs_sq : s ^ 2 = ((-(ω ^ 2) : ℝ) : ℂ) := by
    simp only [s, mul_pow, I_sq]
    push_cast; ring
  have hz : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj]
  have hΦL_im : ∀ x ∈ Set.Icc 0 P.shakerPos, HasDerivAt (fun t ↦ (ΦL t).im) 0 x := by
    intro x hx
    have hd := flux_hasDerivAt sol.wL sol.wxL sol.wxxL sol.ψL sol.ψxL sol.ψxxL x hx
      sol.hasDerivAt_wL sol.hasDerivAt_wxL sol.hasDerivAt_ψL sol.hasDerivAt_ψxL
      sol.ode_wL sol.ode_ψL
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
    refine him.congr_deriv ?_
    change (((P.linearDensity : ℂ) * s ^ 2 * (sol.wL x * star (sol.wL x)) +
      (P.rotaryInertia : ℂ) * s ^ 2 * (sol.ψL x * star (sol.ψL x)) +
      (P.shearStiffness : ℂ) * ((sol.wxL x - sol.ψL x) * star (sol.wxL x - sol.ψL x)) +
      (P.bendingStiffness : ℂ) * (sol.ψxL x * star (sol.ψxL x)))).im = 0
    rw [hs_sq, hz, hz, hz, hz]
    norm_cast
  have hΦR_im : ∀ x ∈ Set.Icc P.shakerPos P.length, HasDerivAt (fun t ↦ (ΦR t).im) 0 x := by
    intro x hx
    have hd := flux_hasDerivAt sol.wR sol.wxR sol.wxxR sol.ψR sol.ψxR sol.ψxxR x hx
      sol.hasDerivAt_wR sol.hasDerivAt_wxR sol.hasDerivAt_ψR sol.hasDerivAt_ψxR
      sol.ode_wR sol.ode_ψR
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
    refine him.congr_deriv ?_
    change (((P.linearDensity : ℂ) * s ^ 2 * (sol.wR x * star (sol.wR x)) +
      (P.rotaryInertia : ℂ) * s ^ 2 * (sol.ψR x * star (sol.ψR x)) +
      (P.shearStiffness : ℂ) * ((sol.wxR x - sol.ψR x) * star (sol.wxR x - sol.ψR x)) +
      (P.bendingStiffness : ℂ) * (sol.ψxR x * star (sol.ψxR x)))).im = 0
    rw [hs_sq, hz, hz, hz, hz]
    norm_cast
  have hL_const : (ΦL P.shakerPos).im = (ΦL 0).im := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hΦL_im t (Set.uIcc_of_le (le_of_lt P.shakerPos_pos) ▸ ht))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hR_const : (ΦR P.length).im = (ΦR P.shakerPos).im := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hΦR_im t (Set.uIcc_of_le (le_of_lt P.shakerPos_lt_length) ▸ ht))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hΦL0 : (ΦL 0).im = 0 := by simp [ΦL, sol.bc_w_zero, sol.bc_ψx_zero]
  have hΦRℓ : (ΦR P.length).im = 0 := by simp [ΦR, sol.bc_w_length, sol.bc_ψx_length]
  have hdiff_im : (ΦL P.shakerPos - ΦR P.shakerPos).im = 0 := by
    rw [Complex.sub_im, hL_const, ← hR_const, hΦL0, hΦRℓ, sub_zero]
  have hdiff_eq : ΦL P.shakerPos - ΦR P.shakerPos =
      (P.shearStiffness : ℂ) * (sol.wxL P.shakerPos - sol.wxR P.shakerPos) *
        star (sol.wL P.shakerPos) := by
    simp only [ΦL, ΦR]
    rw [sol.ifc_w, sol.ifc_ψ, sol.ifc_ψx]
    ring
  have hifc : (P.shearStiffness : ℂ) * (sol.wxL P.shakerPos - sol.wxR P.shakerPos) =
      1 - ((P.shakerMass : ℂ) * s ^ 2 + P.springStiffness + P.dampingCoeff * s) *
        sol.wL P.shakerPos := by
    linear_combination sol.ifc_force
  have hnorm : sol.wL P.shakerPos * star (sol.wL P.shakerPos) =
      ((‖sol.wL P.shakerPos‖ ^ 2 : ℝ) : ℂ) := by
    rw [hz, Complex.normSq_eq_norm_sq]
  rw [hdiff_eq, hifc, sub_mul, one_mul, mul_assoc, hnorm] at hdiff_im
  have hs_expr : (P.shakerMass : ℂ) * s ^ 2 + P.springStiffness + P.dampingCoeff * s =
      ((-(P.shakerMass * ω ^ 2) + P.springStiffness : ℝ) : ℂ) +
        ((P.dampingCoeff * ω : ℝ) : ℂ) * I := by
    rw [hs_sq]; push_cast; ring
  rw [hs_expr] at hdiff_im
  have him_calc :
      (star (sol.wL P.shakerPos) -
        (((-(P.shakerMass * ω ^ 2) + P.springStiffness : ℝ) : ℂ) +
          ((P.dampingCoeff * ω : ℝ) : ℂ) * I) * ((‖sol.wL P.shakerPos‖ ^ 2 : ℝ) : ℂ)).im =
        -(sol.wL P.shakerPos).im - P.dampingCoeff * ω * ‖sol.wL P.shakerPos‖ ^ 2 := by
    rw [Complex.star_def]
    simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_im]
    ring
  rw [him_calc] at hdiff_im
  rw [← hout]
  linarith

/-- For a collocated actuator-sensor pair (`\ell_k = \ell_0`), the static DC gain `H₁(0)` is
nonzero. -/
theorem transferFunction₁_zero_ne_zero (P : TimoshenkoBeamParams)
    (hcol : P.sensorPos = P.shakerPos) :
    transferFunction₁ P 0 ≠ 0 := by
  intro hzero
  have hreg := zero_mem_regularFreqSet P
  let sol := laplaceBVPSolution P 0 1 hreg
  have hout := laplaceBVP_output₁_eq P hreg 1 sol
  rw [hzero, zero_mul, LaplaceBVP.output₁_def, hcol] at hout
  simp only [le_rfl, ↓reduceIte] at hout
  have hw0 : sol.wL P.shakerPos = 0 := hout
  let ΦL : ℝ → ℂ := fun x ↦
    (P.shearStiffness : ℂ) * (sol.wxL x - sol.ψL x) * star (sol.wL x) +
      (P.bendingStiffness : ℂ) * sol.ψxL x * star (sol.ψL x)
  let ΦR : ℝ → ℂ := fun x ↦
    (P.shearStiffness : ℂ) * (sol.wxR x - sol.ψR x) * star (sol.wR x) +
      (P.bendingStiffness : ℂ) * sol.ψxR x * star (sol.ψR x)
  have hz : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj]
  have hΦL_re : ∀ x ∈ Set.Icc 0 P.shakerPos,
      HasDerivAt (fun t ↦ (ΦL t).re)
        (P.shearStiffness * Complex.normSq (sol.wxL x - sol.ψL x) +
          P.bendingStiffness * Complex.normSq (sol.ψxL x)) x := by
    intro x hx
    have hd := flux_hasDerivAt sol.wL sol.wxL sol.wxxL sol.ψL sol.ψxL sol.ψxxL x hx
      sol.hasDerivAt_wL sol.hasDerivAt_wxL sol.hasDerivAt_ψL sol.hasDerivAt_ψxL
      sol.ode_wL sol.ode_ψL
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
    refine hre.congr_deriv ?_
    change (((P.linearDensity : ℂ) * (0 : ℂ) ^ 2 * (sol.wL x * star (sol.wL x)) +
      (P.rotaryInertia : ℂ) * (0 : ℂ) ^ 2 * (sol.ψL x * star (sol.ψL x)) +
      (P.shearStiffness : ℂ) * ((sol.wxL x - sol.ψL x) * star (sol.wxL x - sol.ψL x)) +
      (P.bendingStiffness : ℂ) * (sol.ψxL x * star (sol.ψxL x)))).re = _
    rw [hz, hz, hz, hz]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add]
    norm_cast
  have hΦR_re : ∀ x ∈ Set.Icc P.shakerPos P.length,
      HasDerivAt (fun t ↦ (ΦR t).re)
        (P.shearStiffness * Complex.normSq (sol.wxR x - sol.ψR x) +
          P.bendingStiffness * Complex.normSq (sol.ψxR x)) x := by
    intro x hx
    have hd := flux_hasDerivAt sol.wR sol.wxR sol.wxxR sol.ψR sol.ψxR sol.ψxxR x hx
      sol.hasDerivAt_wR sol.hasDerivAt_wxR sol.hasDerivAt_ψR sol.hasDerivAt_ψxR
      sol.ode_wR sol.ode_ψR
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
    refine hre.congr_deriv ?_
    change (((P.linearDensity : ℂ) * (0 : ℂ) ^ 2 * (sol.wR x * star (sol.wR x)) +
      (P.rotaryInertia : ℂ) * (0 : ℂ) ^ 2 * (sol.ψR x * star (sol.ψR x)) +
      (P.shearStiffness : ℂ) * ((sol.wxR x - sol.ψR x) * star (sol.wxR x - sol.ψR x)) +
      (P.bendingStiffness : ℂ) * (sol.ψxR x * star (sol.ψxR x)))).re = _
    rw [hz, hz, hz, hz]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add]
    norm_cast
  have hL_mono : MonotoneOn (fun t ↦ (ΦL t).re) (Set.Icc 0 P.shakerPos) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 P.shakerPos) ?_ ?_ ?_
    · exact fun x hx ↦ (hΦL_re x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hΦL_re x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hΦL_re x (interior_subset hx)).deriv]
      have hK := P.shearStiffness_pos
      have hEI := P.bendingStiffness_pos
      have hn1 := Complex.normSq_nonneg (sol.wxL x - sol.ψL x)
      have hn2 := Complex.normSq_nonneg (sol.ψxL x)
      positivity
  have hR_mono : MonotoneOn (fun t ↦ (ΦR t).re) (Set.Icc P.shakerPos P.length) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc P.shakerPos P.length) ?_ ?_ ?_
    · exact fun x hx ↦ (hΦR_re x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hΦR_re x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hΦR_re x (interior_subset hx)).deriv]
      have hK := P.shearStiffness_pos
      have hEI := P.bendingStiffness_pos
      have hn1 := Complex.normSq_nonneg (sol.wxR x - sol.ψR x)
      have hn2 := Complex.normSq_nonneg (sol.ψxR x)
      positivity
  have hΦL0 : (ΦL 0).re = 0 := by simp [ΦL, sol.bc_w_zero, sol.bc_ψx_zero]
  have hΦRℓ : (ΦR P.length).re = 0 := by simp [ΦR, sol.bc_w_length, sol.bc_ψx_length]
  have h0_le : (0 : ℝ) ≤ (ΦL P.shakerPos).re := by
    rw [← hΦL0]
    exact hL_mono ⟨le_rfl, le_of_lt P.shakerPos_pos⟩ ⟨le_of_lt P.shakerPos_pos, le_rfl⟩
      (le_of_lt P.shakerPos_pos)
  have hR_le_0 : (ΦR P.shakerPos).re ≤ 0 := by
    rw [← hΦRℓ]
    exact hR_mono ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩
      ⟨le_of_lt P.shakerPos_lt_length, le_rfl⟩ (le_of_lt P.shakerPos_lt_length)
  have hmatch : ΦL P.shakerPos = ΦR P.shakerPos := by
    simp only [ΦL, ΦR]
    rw [← sol.ifc_w, hw0, star_zero, mul_zero, zero_add, mul_zero, zero_add,
      sol.ifc_ψ, sol.ifc_ψx]
  have hL_zero_at : (ΦL P.shakerPos).re = 0 := by linarith [congrArg Complex.re hmatch]
  have hR_zero_at : (ΦR P.shakerPos).re = 0 := by linarith [congrArg Complex.re hmatch]
  have hL_ident : Set.EqOn (fun t ↦ (ΦL t).re) (fun _ ↦ 0) (Set.Icc 0 P.shakerPos) := by
    intro x hx
    apply le_antisymm
    · rw [← hL_zero_at]
      exact hL_mono hx ⟨le_of_lt P.shakerPos_pos, le_rfl⟩ hx.2
    · rw [← hΦL0]
      exact hL_mono ⟨le_rfl, le_of_lt P.shakerPos_pos⟩ hx hx.1
  have hR_ident : Set.EqOn (fun t ↦ (ΦR t).re) (fun _ ↦ 0) (Set.Icc P.shakerPos P.length) := by
    intro x hx
    apply le_antisymm
    · rw [← hΦRℓ]
      exact hR_mono hx ⟨le_of_lt P.shakerPos_lt_length, le_rfl⟩ hx.2
    · rw [← hR_zero_at]
      exact hR_mono ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩ hx hx.1
  have hL_flat : ∀ x ∈ Set.Icc 0 P.shakerPos, sol.wxL x = sol.ψL x ∧ sol.ψxL x = 0 := by
    intro x hx
    have hd1 := (hΦL_re x hx).hasDerivWithinAt (s := Set.Icc 0 P.shakerPos)
    have hd2 : HasDerivWithinAt (fun t ↦ (ΦL t).re) 0 (Set.Icc 0 P.shakerPos) x :=
      (hasDerivWithinAt_const x (Set.Icc 0 P.shakerPos) 0).congr hL_ident (hL_ident hx)
    have hsum := (uniqueDiffOn_Icc P.shakerPos_pos x hx).eq_deriv _ hd1 hd2
    have hK := P.shearStiffness_pos
    have hEI := P.bendingStiffness_pos
    have hn1 := Complex.normSq_nonneg (sol.wxL x - sol.ψL x)
    have hn2 := Complex.normSq_nonneg (sol.ψxL x)
    have ht1 : P.shearStiffness * Complex.normSq (sol.wxL x - sol.ψL x) = 0 := by nlinarith
    have ht2 : P.bendingStiffness * Complex.normSq (sol.ψxL x) = 0 := by nlinarith
    rw [mul_eq_zero] at ht1 ht2
    have hwx_eq := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (ht1.resolve_left (ne_of_gt hK)))
    have hψx_eq := Complex.normSq_eq_zero.mp (ht2.resolve_left (ne_of_gt hEI))
    exact ⟨hwx_eq, hψx_eq⟩
  have hR_flat : ∀ x ∈ Set.Icc P.shakerPos P.length, sol.wxR x = sol.ψR x ∧ sol.ψxR x = 0 := by
    intro x hx
    have hd1 := (hΦR_re x hx).hasDerivWithinAt (s := Set.Icc P.shakerPos P.length)
    have hd2 : HasDerivWithinAt (fun t ↦ (ΦR t).re) 0 (Set.Icc P.shakerPos P.length) x :=
      (hasDerivWithinAt_const x (Set.Icc P.shakerPos P.length) 0).congr hR_ident (hR_ident hx)
    have hsum := (uniqueDiffOn_Icc P.shakerPos_lt_length x hx).eq_deriv _ hd1 hd2
    have hK := P.shearStiffness_pos
    have hEI := P.bendingStiffness_pos
    have hn1 := Complex.normSq_nonneg (sol.wxR x - sol.ψR x)
    have hn2 := Complex.normSq_nonneg (sol.ψxR x)
    have ht1 : P.shearStiffness * Complex.normSq (sol.wxR x - sol.ψR x) = 0 := by nlinarith
    have ht2 : P.bendingStiffness * Complex.normSq (sol.ψxR x) = 0 := by nlinarith
    rw [mul_eq_zero] at ht1 ht2
    have hwx_eq := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (ht1.resolve_left (ne_of_gt hK)))
    have hψx_eq := Complex.normSq_eq_zero.mp (ht2.resolve_left (ne_of_gt hEI))
    exact ⟨hwx_eq, hψx_eq⟩
  have hψL_const : ∀ x ∈ Set.Icc 0 P.shakerPos, sol.ψL x = sol.ψL 0 := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (sol.hasDerivAt_ψL t (Set.Icc_subset_Icc_right hx.2
        (Set.uIcc_of_le hx.1 ▸ ht))).congr_deriv
        (hL_flat t (Set.Icc_subset_Icc_right hx.2 (Set.uIcc_of_le hx.1 ▸ ht))).2)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hwL_lin : ∀ x ∈ Set.Icc 0 P.shakerPos, sol.wL x = sol.ψL 0 * (x : ℂ) := by
    intro x hx
    have hd : ∀ y ∈ Set.Icc 0 P.shakerPos,
        HasDerivAt (fun t ↦ sol.wL t - sol.ψL 0 * (t : ℂ)) 0 y := by
      intro y hy
      have h1 := sol.hasDerivAt_wL y hy
      have h2 : HasDerivAt (fun t : ℝ ↦ sol.ψL 0 * (t : ℂ)) (sol.ψL 0 * 1) y :=
        (Complex.ofRealCLM.hasDerivAt).const_mul (sol.ψL 0)
      refine (h1.sub h2).congr_deriv ?_
      rw [(hL_flat y hy).1, hψL_const y hy]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hd t (Set.Icc_subset_Icc_right hx.2 (Set.uIcc_of_le hx.1 ▸ ht)))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero, sol.bc_w_zero, Complex.ofReal_zero, mul_zero,
      sub_self, sub_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hψL0_eq : sol.ψL 0 = 0 := by
    have h0 := hwL_lin P.shakerPos ⟨le_of_lt P.shakerPos_pos, le_rfl⟩
    rw [hw0] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_right
      (Complex.ofReal_ne_zero.mpr (ne_of_gt P.shakerPos_pos))
  have hwxL0 : sol.wxL P.shakerPos = 0 := by
    rw [(hL_flat P.shakerPos ⟨le_of_lt P.shakerPos_pos, le_rfl⟩).1,
      hψL_const P.shakerPos ⟨le_of_lt P.shakerPos_pos, le_rfl⟩, hψL0_eq]
  have hψR_const : ∀ x ∈ Set.Icc P.shakerPos P.length, sol.ψR x = sol.ψR P.length := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (sol.hasDerivAt_ψR t (Set.Icc_subset_Icc_left hx.1
        (Set.uIcc_of_le hx.2 ▸ ht))).congr_deriv
        (hR_flat t (Set.Icc_subset_Icc_left hx.1 (Set.uIcc_of_le hx.2 ▸ ht))).2)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.mp hftc.symm).symm
  have hwR_lin : ∀ x ∈ Set.Icc P.shakerPos P.length,
      sol.wR x = sol.ψR P.length * ((x - P.length : ℝ) : ℂ) := by
    intro x hx
    have hd : ∀ y ∈ Set.Icc P.shakerPos P.length,
        HasDerivAt (fun t ↦ sol.wR t - sol.ψR P.length * ((t - P.length : ℝ) : ℂ)) 0 y := by
      intro y hy
      have h1 := sol.hasDerivAt_wR y hy
      have hsub : HasDerivAt (fun t : ℝ ↦ ((t - P.length : ℝ) : ℂ)) 1 y := by
        simpa [Complex.ofReal_sub] using
          (Complex.ofRealCLM.hasDerivAt (x := y)).sub_const (P.length : ℂ)
      have h2 := hsub.const_mul (sol.ψR P.length)
      refine (h1.sub h2).congr_deriv ?_
      rw [(hR_flat y hy).1, hψR_const y hy]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hd t (Set.Icc_subset_Icc_left hx.1 (Set.uIcc_of_le hx.2 ▸ ht)))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero, sub_self, sol.bc_w_length, Complex.ofReal_zero,
      mul_zero, sub_self, zero_sub] at hftc
    exact sub_eq_zero.mp (neg_eq_zero.mp hftc.symm)
  have hψRℓ_eq : sol.ψR P.length = 0 := by
    have h0 := hwR_lin P.shakerPos ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩
    rw [← sol.ifc_w, hw0] at h0
    have hne : ((P.shakerPos - P.length : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt P.shakerPos_lt_length))
    exact (mul_eq_zero.mp h0.symm).resolve_right hne
  have hwxR0 : sol.wxR P.shakerPos = 0 := by
    rw [(hR_flat P.shakerPos ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩).1,
      hψR_const P.shakerPos ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩, hψRℓ_eq]
  have hifc := sol.ifc_force
  rw [hw0, hwxL0, hwxR0] at hifc
  simp only [sub_self, mul_zero, add_zero] at hifc
  norm_num at hifc

private lemma continuous_stateTransition (P : TimoshenkoBeamParams) (x : ℝ) :
    Continuous (fun s : ℂ ↦ stateTransition P s x) := by
  open scoped Norms.Operator in
  have hexp : Continuous (NormedSpace.exp : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ) :=
    NormedSpace.exp_continuous
  have hA : Continuous (fun s : ℂ ↦ systemMatrix P s) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [systemMatrix_def, coeffA_def, coeffB_def, coeffC_def,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
        Matrix.vecHead, Matrix.vecTail] <;>
      fun_prop
  have hsmul : Continuous (fun s : ℂ ↦ (x : ℂ) • systemMatrix P s) :=
    (continuous_const : Continuous (fun _ : ℂ ↦ (x : ℂ))).smul hA
  simpa only [Function.comp_def, ← stateTransition_def] using hexp.comp hsmul

private lemma continuous_boundaryMatrix (P : TimoshenkoBeamParams) :
    Continuous (fun s : ℂ ↦ boundaryMatrix P s) := by
  have hEL := continuous_stateTransition P P.shakerPos
  have hER := continuous_stateTransition P (P.shakerPos - P.length)
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [boundaryMatrix_def, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] <;>
    fun_prop

/-- Counterexample refuting the real-valuedness claim in `Preprint.tex:396`: for every collocated
configuration (`P.sensorPos = P.shakerPos`), there exists an open interval `(0, δ)` of positive
frequencies `ω` where `i ω ∈ S` and `H₁(i ω)` has strictly negative imaginary part
`\mathrm{Im} H₁(i ω) < 0` (so the sampled Loewner data vectors `\mathbb{V}, \mathbb{W}` are
genuinely complex rather than real-valued). -/
theorem exists_imag_freq_transferFunction₁_im_ne_zero (P : TimoshenkoBeamParams)
    (hcol : P.sensorPos = P.shakerPos) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω ∈ Set.Ioo (0 : ℝ) δ,
      ((ω : ℂ) * I) ∈ regularFreqSet P ∧
      (transferFunction₁ P ((ω : ℂ) * I)).im < 0 := by
  have hMcont := continuous_boundaryMatrix P
  have hdet0 : (boundaryMatrix P 0).det ≠ 0 :=
    (mem_regularFreqSet_iff P 0).mp (zero_mem_regularFreqSet P)
  have hcontInv : ContinuousAt (fun s ↦ (boundaryMatrix P s)⁻¹) 0 := by
    have hring : ContinuousAt Ring.inverse (boundaryMatrix P 0).det :=
      (continuousAt_inv₀ hdet0).congr
        (Filter.Eventually.of_forall fun z ↦ (Ring.inverse_eq_inv z).symm)
    exact (continuousAt_matrix_inv _ hring).comp hMcont.continuousAt
  have hcont_H₁ : ContinuousAt (fun s ↦ transferFunction₁ P s) 0 := by
    have hE := continuous_stateTransition P P.sensorPos
    have hev : ∀ s, transferFunction₁ P s =
        stateTransition P s P.sensorPos 0 1 * (boundaryMatrix P s)⁻¹ 0 3 +
          stateTransition P s P.sensorPos 0 2 * (boundaryMatrix P s)⁻¹ 1 3 := fun s ↦ by
      rw [transferFunction₁_def]
      simp only [le_of_eq hcol, ↓reduceIte]
    simp_rw [hev]
    exact ((hE.matrix_elem 0 1).continuousAt.mul
      ((continuous_apply_apply 0 3).continuousAt.comp hcontInv)).add
      ((hE.matrix_elem 0 2).continuousAt.mul
        ((continuous_apply_apply 1 3).continuousAt.comp hcontInv))
  have himg_cont : Continuous (fun ω : ℝ ↦ (ω : ℂ) * I) :=
    Complex.continuous_ofReal.mul continuous_const
  have hev_det : ∀ᶠ (ω : ℝ) in nhds (0 : ℝ), ((ω : ℂ) * I) ∈ regularFreqSet P := by
    have h1 : ContinuousAt (fun ω : ℝ ↦ (boundaryMatrix P ((ω : ℂ) * I)).det) (0 : ℝ) :=
      hMcont.matrix_det.continuousAt.comp (by simpa using himg_cont.continuousAt (x := (0 : ℝ)))
    simpa [mem_regularFreqSet_iff] using h1.eventually_ne (by simpa using hdet0)
  have hev_H : ∀ᶠ (ω : ℝ) in nhds (0 : ℝ), transferFunction₁ P ((ω : ℂ) * I) ≠ 0 := by
    have h1 : ContinuousAt (fun ω : ℝ ↦ transferFunction₁ P ((ω : ℂ) * I)) (0 : ℝ) :=
      hcont_H₁.comp_of_eq (himg_cont.continuousAt (x := (0 : ℝ))) (by simp)
    exact h1.eventually_ne (by simpa using transferFunction₁_zero_ne_zero P hcol)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_det.and hev_H)
  refine ⟨δ, hδ_pos, fun ω hω ↦ ?_⟩
  have hdist : dist ω 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hω.1]
    exact hω.2
  obtain ⟨hreg, hne⟩ := hδ hdist
  refine ⟨hreg, ?_⟩
  rw [transferFunction₁_imag_freq_im_eq P hcol hreg]
  have hd := P.dampingCoeff_pos
  have hωpos := hω.1
  have hnorm_pos : 0 < ‖transferFunction₁ P ((ω : ℂ) * I)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  linarith [mul_pos (mul_pos hd hωpos) hnorm_pos]

/-- Explicit benchmark counterexample (`Preprint.tex:396, 413-421`): on the collocated benchmark
beam `TimoshenkoBeamParams.benchmark`, there exists `ω > 0` with `i ω ∈ S` and
`Im H₁(i ω) < 0` (so `H₁(i ω) ∉ ℝ`), refuting the description of `\mathbb{V}, \mathbb{W}` as
real-valued. -/
theorem exists_benchmark_imag_freq_nonreal :
    ∃ ω : ℝ, 0 < ω ∧ ((ω : ℂ) * I) ∈ regularFreqSet TimoshenkoBeamParams.benchmark ∧
      (transferFunction₁ TimoshenkoBeamParams.benchmark ((ω : ℂ) * I)).im ≠ 0 := by
  have hcol : TimoshenkoBeamParams.benchmark.sensorPos = TimoshenkoBeamParams.benchmark.shakerPos :=
    by simp
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_imag_freq_transferFunction₁_im_ne_zero _ hcol
  have hω : δ / 2 ∈ Set.Ioo (0 : ℝ) δ := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  obtain ⟨hreg, him⟩ := hδ (δ / 2) hω
  exact ⟨δ / 2, hω.1, hreg, ne_of_lt him⟩

end ImaginaryAxisNonRealness

end Papers.arxiv_2607_15802

end
