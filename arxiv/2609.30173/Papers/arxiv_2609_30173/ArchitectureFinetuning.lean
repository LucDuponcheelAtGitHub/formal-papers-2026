module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Weiwei Yang, Margaret Capetz,
   Baosen Zhang, "GridSFM: A Foundation Model for Solving AC Optimal Power Flow",
   arXiv:2609.30173 (v1), https://arxiv.org/abs/2609.30173. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.PowerFlow
public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_30173.Formulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Star

/-!
# GridSFM Topology Laplacians, Linear Self-Attention, Clamped Heads, and Adjoint Fine-Tuning

Architectural operators and physics-informed fine-tuning calculus for `arXiv:2609.30173v2`:

1. **Topology-encoded Laplacians and diffusion positional encoding**: `GridIncidence`, the four
   node-type Laplacians (`busLaplacian`, `acLineLaplacian`, `transformerLaplacian`,
   `cycleLaplacian`), symmetry and positive semidefiniteness, canonical `ACOPFGrid` instantiation,
   and channel-wise diffusion steps `diffusionStep` / `diffusionState`.
2. **Normalized linear self-attention and box-clamped output heads**: `eluPlusOne` (positivity,
   continuity, and differentiability on `ℝ`), single-head linear self-attention
   `linearSelfAttention` (strictly positive denominator and convex-combination weights), and
   clamped heads `intervalClamp`, `activeGenHead`, and `voltageHead`.
3. **Physics-informed fine-tuning calculus**: two-route gradient decomposition
   `gradient_two_routes`, local implicit state sensitivity `implicit_state_fderiv_eq`, adjoint
   gradient identity `implicit_adjoint_gradient_eq`, stalled merit gradient decomposition
   `gradient_half_norm_sq_merit` / `gradient_norm_sq_merit` and stationary-point exactness, and
   Newton line-search descent `eventually_norm_sq_newton_step_lt`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):

- `\label{sec:graph-encoding}`, `\label{eq:diffusion-pe}`:
  `GridIncidence`, `busLaplacian`, `acLineLaplacian`, `transformerLaplacian`, `cycleLaplacian`,
  `diffusionStep`, `diffusionState`.
- `\label{sec:nn-design}`, `\label{eq:heads}`: `eluPlusOne`, `linearAttnKeySum`, `linearAttnDenom`,
  `linearAttnWeight`, `linearSelfAttention`, `intervalClamp`, `activeGenHead`, `voltageHead`.
- `\label{eq:grad-routes}`, `\label{eq:merit-grad}`: `gradient_two_routes`,
  `implicit_state_fderiv_eq`, `implicit_adjoint_gradient_eq`, `gradient_half_norm_sq_merit`,
  `gradient_norm_sq_merit`, `gradient_half_norm_sq_merit_of_stationary`,
  `gradient_norm_sq_merit_of_stationary`, `eventually_norm_sq_newton_step_lt`.

## Formalization Notes

In `\eqref{eq:merit-grad}` (`main.tex:1238-1245`), `∇ ‖r‖_2^2` omits the factor `2` (matching
`∇ ((1/2) ‖r‖_2^2)`); both normalizations are proved below. See `Papers/arxiv_2609_30173/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_30173

open Filter InnerProductSpace
open scoped BigOperators Gradient Matrix RealInnerProductSpace Topology

/-! ### 1. Topology-Encoded Laplacians and Diffusion Positional Encoding -/

/-- Signed bus-branch and branch-cycle incidence matrices encoding the heterogeneous grid graph
topology across buses, AC lines, transformers, and fundamental cycles. -/
structure GridIncidence (nBus nAc nTr nCyc : ℕ) where
  /-- Signed bus-to-AC-line incidence matrix `A_ac`. -/
  A_ac : Matrix (Fin nBus) (Fin nAc) ℝ
  /-- Signed bus-to-transformer incidence matrix `A_tr`. -/
  A_tr : Matrix (Fin nBus) (Fin nTr) ℝ
  /-- Signed AC-line-to-cycle incidence matrix `A_ac^cycle`. -/
  A_cyc_ac : Matrix (Fin nAc) (Fin nCyc) ℝ
  /-- Signed transformer-to-cycle incidence matrix `A_tr^cycle`. -/
  A_cyc_tr : Matrix (Fin nTr) (Fin nCyc) ℝ

namespace GridIncidence

section Laplacians
variable {nBus nAc nTr nCyc : ℕ} (inc : GridIncidence nBus nAc nTr nCyc)

/-- Bus-node topology Laplacian `L_bus = A_ac A_acᵀ + A_tr A_trᵀ`. -/
def busLaplacian : Matrix (Fin nBus) (Fin nBus) ℝ :=
  inc.A_ac * inc.A_ac.transpose + inc.A_tr * inc.A_tr.transpose

theorem busLaplacian_def :
    inc.busLaplacian = inc.A_ac * inc.A_ac.transpose + inc.A_tr * inc.A_tr.transpose := by rfl

/-- AC-line topology Laplacian `L_ac = A_acᵀ A_ac + A_ac^cycle (A_ac^cycle)ᵀ`. -/
def acLineLaplacian : Matrix (Fin nAc) (Fin nAc) ℝ :=
  inc.A_ac.transpose * inc.A_ac + inc.A_cyc_ac * inc.A_cyc_ac.transpose

theorem acLineLaplacian_def :
    inc.acLineLaplacian =
      inc.A_ac.transpose * inc.A_ac + inc.A_cyc_ac * inc.A_cyc_ac.transpose := by rfl

/-- Transformer topology Laplacian `L_tr = A_trᵀ A_tr + A_tr^cycle (A_tr^cycle)ᵀ`. -/
def transformerLaplacian : Matrix (Fin nTr) (Fin nTr) ℝ :=
  inc.A_tr.transpose * inc.A_tr + inc.A_cyc_tr * inc.A_cyc_tr.transpose

theorem transformerLaplacian_def :
    inc.transformerLaplacian =
      inc.A_tr.transpose * inc.A_tr + inc.A_cyc_tr * inc.A_cyc_tr.transpose := by rfl

/-- Cycle-node topology Laplacian
`L_cycle = (A_ac^cycle)ᵀ A_ac^cycle + (A_tr^cycle)ᵀ A_tr^cycle`. -/
def cycleLaplacian : Matrix (Fin nCyc) (Fin nCyc) ℝ :=
  inc.A_cyc_ac.transpose * inc.A_cyc_ac + inc.A_cyc_tr.transpose * inc.A_cyc_tr

theorem cycleLaplacian_def :
    inc.cycleLaplacian =
      inc.A_cyc_ac.transpose * inc.A_cyc_ac + inc.A_cyc_tr.transpose * inc.A_cyc_tr := by rfl

private theorem posSemidef_mul_transpose {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) : (A * A.transpose).PosSemidef := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.mul_apply, mul_comm]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

private theorem posSemidef_transpose_mul {m n : Type*} [Fintype m] [Finite n]
    (A : Matrix m n ℝ) : (A.transpose * A).PosSemidef := by
  let _ : Fintype n := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.mul_apply, mul_comm]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Positive semidefiniteness of `busLaplacian`. -/
theorem posSemidef_busLaplacian : inc.busLaplacian.PosSemidef := by
  rw [busLaplacian_def]
  exact (posSemidef_mul_transpose inc.A_ac).add (posSemidef_mul_transpose inc.A_tr)

/-- Symmetry of `busLaplacian`. -/
theorem isSymm_busLaplacian : inc.busLaplacian.IsSymm := by
  exact Matrix.isHermitian_iff_isSymm.mp inc.posSemidef_busLaplacian.isHermitian

/-- Positive semidefiniteness of `acLineLaplacian`. -/
theorem posSemidef_acLineLaplacian : inc.acLineLaplacian.PosSemidef := by
  rw [acLineLaplacian_def]
  exact (posSemidef_transpose_mul inc.A_ac).add (posSemidef_mul_transpose inc.A_cyc_ac)

/-- Symmetry of `acLineLaplacian`. -/
theorem isSymm_acLineLaplacian : inc.acLineLaplacian.IsSymm := by
  exact Matrix.isHermitian_iff_isSymm.mp inc.posSemidef_acLineLaplacian.isHermitian

/-- Positive semidefiniteness of `transformerLaplacian`. -/
theorem posSemidef_transformerLaplacian : inc.transformerLaplacian.PosSemidef := by
  rw [transformerLaplacian_def]
  exact (posSemidef_transpose_mul inc.A_tr).add (posSemidef_mul_transpose inc.A_cyc_tr)

/-- Symmetry of `transformerLaplacian`. -/
theorem isSymm_transformerLaplacian : inc.transformerLaplacian.IsSymm := by
  exact Matrix.isHermitian_iff_isSymm.mp inc.posSemidef_transformerLaplacian.isHermitian

/-- Positive semidefiniteness of `cycleLaplacian`. -/
theorem posSemidef_cycleLaplacian : inc.cycleLaplacian.PosSemidef := by
  rw [cycleLaplacian_def]
  exact (posSemidef_transpose_mul inc.A_cyc_ac).add (posSemidef_transpose_mul inc.A_cyc_tr)

/-- Symmetry of `cycleLaplacian`. -/
theorem isSymm_cycleLaplacian : inc.cycleLaplacian.IsSymm := by
  exact Matrix.isHermitian_iff_isSymm.mp inc.posSemidef_cycleLaplacian.isHermitian

end Laplacians

end GridIncidence

namespace ACOPFGrid

section Incidence
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Signed bus-branch incidence matrix of an `ACOPFGrid`, assigning `+1` at `branchSrc ℓ`, `-1`
at `branchDst ℓ`, and `0` at non-incident buses. -/
def signedBranchIncidence : Matrix (Fin (n_b + 1)) (Fin n_ℓ) ℝ :=
  Matrix.of fun i ℓ ↦
    if grid.branchSrc ℓ = i then 1 else if grid.branchDst ℓ = i then -1 else 0

@[simp]
theorem signedBranchIncidence_apply (i : Fin (n_b + 1)) (ℓ : Fin n_ℓ) :
    grid.signedBranchIncidence i ℓ =
      if grid.branchSrc ℓ = i then 1 else if grid.branchDst ℓ = i then -1 else 0 := by rfl

/-- Every branch column of `signedBranchIncidence` sums to zero across all buses. -/
theorem sum_signedBranchIncidence_col (ℓ : Fin n_ℓ) :
    ∑ i : Fin (n_b + 1), grid.signedBranchIncidence i ℓ = 0 := by
  have hne : grid.branchSrc ℓ ≠ grid.branchDst ℓ := grid.branch_ne ℓ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (grid.branchSrc ℓ))]
  have hdst : grid.branchDst ℓ ∈ Finset.univ.erase (grid.branchSrc ℓ) :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hdst]
  have hrest : ∑ i ∈ (Finset.univ.erase (grid.branchSrc ℓ)).erase (grid.branchDst ℓ),
      grid.signedBranchIncidence i ℓ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi₁ : i ≠ grid.branchDst ℓ := (Finset.mem_erase.mp hi).1
    have hi₂ : i ≠ grid.branchSrc ℓ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [hi₁.symm, hi₂.symm]
  rw [hrest]
  simp [hne]

/-- Canonical bus-line `GridIncidence` induced by the oriented branches of an `ACOPFGrid`. -/
def toGridIncidence : GridIncidence (n_b + 1) n_ℓ 0 0 where
  A_ac := grid.signedBranchIncidence
  A_tr := 0
  A_cyc_ac := 0
  A_cyc_tr := 0

/-- Spatially constant bus potentials lie in the kernel of `toGridIncidence.busLaplacian`. -/
theorem toGridIncidence_busLaplacian_mulVec_ones :
    grid.toGridIncidence.busLaplacian *ᵥ (fun _ : Fin (n_b + 1) ↦ (1 : ℝ)) = 0 := by
  have hAt : grid.signedBranchIncidence.transpose *ᵥ (fun _ : Fin (n_b + 1) ↦ (1 : ℝ)) = 0 := by
    ext ℓ
    simpa [Matrix.mulVec, dotProduct] using grid.sum_signedBranchIncidence_col ℓ
  have hL : grid.toGridIncidence.busLaplacian =
      grid.signedBranchIncidence * grid.signedBranchIncidence.transpose := by
    simp [GridIncidence.busLaplacian_def, toGridIncidence]
  rw [hL, ← Matrix.mulVec_mulVec, hAt, Matrix.mulVec_zero]

/-- Exact bridge between `grid.signedBranchIncidence` and `-directedIncidenceMatrix` from
`PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF`. -/
theorem signedBranchIncidence_eq_neg_directedIncidenceMatrix :
    grid.signedBranchIncidence =
      -ElectricalNetwork.directedIncidenceMatrix grid.branchSrc grid.branchDst := by
  ext i ℓ
  rw [signedBranchIncidence_apply, Matrix.neg_apply,
    ElectricalNetwork.directedIncidenceMatrix_apply]
  rcases eq_or_ne (grid.branchSrc ℓ) i with hsi | hs <;>
    rcases eq_or_ne (grid.branchDst ℓ) i with hdi | hd
  · exact absurd (hsi.trans hdi.symm) (grid.branch_ne ℓ)
  · simp only [hsi, hd.symm, ↓reduceIte]
    norm_num
  · simp only [hs, hdi, hs.symm, ↓reduceIte]
    norm_num
  · simp only [hs, hd, hs.symm, hd.symm, ↓reduceIte, sub_self, neg_zero]

private theorem polarVoltage_mul_star_admittance (v θ : Fin (n_b + 1) → ℝ)
    (i k : Fin (n_b + 1)) :
    ElectricalNetwork.linePowerFlow
        (ElectricalNetwork.polarVoltage v θ i)
        (ElectricalNetwork.polarVoltage v θ i - ElectricalNetwork.polarVoltage v θ k)
        ((grid.G i k : ℂ) + Complex.I * (grid.B i k : ℂ)) =
      ((v i * v k : ℝ) : ℂ) *
        (((grid.G i k : ℂ) - Complex.I * (grid.B i k : ℂ)) *
          (↑(Real.cos (θ i - θ k)) + ↑(Real.sin (θ i - θ k)) * Complex.I)) := by
  rw [ElectricalNetwork.linePowerFlow_apply, ElectricalNetwork.polarVoltage_apply,
    ElectricalNetwork.polarVoltage_apply, sub_sub_cancel]
  have hstar : star (((grid.G i k : ℂ) + Complex.I * (grid.B i k : ℂ)) *
      ((v k : ℂ) * Complex.exp (Complex.I * ↑(θ k)))) =
      ((grid.G i k : ℂ) - Complex.I * (grid.B i k : ℂ)) *
        ((v k : ℂ) * Complex.exp (-(Complex.I * ↑(θ k)))) := by
    change (starRingEnd ℂ) (((grid.G i k : ℂ) + Complex.I * (grid.B i k : ℂ)) *
        ((v k : ℂ) * Complex.exp (Complex.I * ↑(θ k)))) = _
    rw [map_mul, map_mul, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]
    ring
  have hexp : Complex.exp (Complex.I * ↑(θ i)) * Complex.exp (-(Complex.I * ↑(θ k))) =
      ↑(Real.cos (θ i - θ k)) + ↑(Real.sin (θ i - θ k)) * Complex.I := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ↑(θ i) + -(Complex.I * ↑(θ k)) = ↑(θ i - θ k) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I]
  rw [hstar]
  calc
    (v i : ℂ) * Complex.exp (Complex.I * ↑(θ i)) *
        (((grid.G i k : ℂ) - Complex.I * (grid.B i k : ℂ)) *
          ((v k : ℂ) * Complex.exp (-(Complex.I * ↑(θ k)))))
      = ((v i : ℂ) * (v k : ℂ)) * (((grid.G i k : ℂ) - Complex.I * (grid.B i k : ℂ)) *
          (Complex.exp (Complex.I * ↑(θ i)) * Complex.exp (-(Complex.I * ↑(θ k))))) := by ring
    _ = ((v i * v k : ℝ) : ℂ) * (((grid.G i k : ℂ) - Complex.I * (grid.B i k : ℂ)) *
          (↑(Real.cos (θ i - θ k)) + ↑(Real.sin (θ i - θ k)) * Complex.I)) := by
          rw [hexp]
          push_cast
          rfl

/-- Exact bridge between `grid.pairActiveFlow v θ i k` and the real part of complex polar
`ElectricalNetwork.linePowerFlow` from `PaperLib.Combinatorics.ElectricalNetwork.PowerFlow`. -/
theorem pairActiveFlow_eq_linePowerFlow_re (v θ : Fin (n_b + 1) → ℝ) (i k : Fin (n_b + 1)) :
    grid.pairActiveFlow v θ i k =
      (ElectricalNetwork.linePowerFlow
        (ElectricalNetwork.polarVoltage v θ i)
        (ElectricalNetwork.polarVoltage v θ i - ElectricalNetwork.polarVoltage v θ k)
        ((grid.G i k : ℂ) + Complex.I * (grid.B i k : ℂ))).re := by
  rw [pairActiveFlow_def, grid.polarVoltage_mul_star_admittance v θ i k]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Exact bridge between `grid.pairReactiveFlow v θ i k` and the imaginary part of complex polar
`ElectricalNetwork.linePowerFlow` from `PaperLib.Combinatorics.ElectricalNetwork.PowerFlow`. -/
theorem pairReactiveFlow_eq_linePowerFlow_im (v θ : Fin (n_b + 1) → ℝ) (i k : Fin (n_b + 1)) :
    grid.pairReactiveFlow v θ i k =
      (ElectricalNetwork.linePowerFlow
        (ElectricalNetwork.polarVoltage v θ i)
        (ElectricalNetwork.polarVoltage v θ i - ElectricalNetwork.polarVoltage v θ k)
        ((grid.G i k : ℂ) + Complex.I * (grid.B i k : ℂ))).im := by
  rw [pairReactiveFlow_def, grid.polarVoltage_mul_star_admittance v θ i k]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

end Incidence

end ACOPFGrid

/-- Single channel-wise Laplacian diffusion step `E - L * E * diag(α)` for positional encoding. -/
def diffusionStep {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (L : Matrix V V ℝ) (E : Matrix V C ℝ) (α : C → ℝ) : Matrix V C ℝ :=
  E - L * E * Matrix.diagonal α

theorem diffusionStep_def {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (L : Matrix V V ℝ) (E : Matrix V C ℝ) (α : C → ℝ) :
    diffusionStep L E α = E - L * E * Matrix.diagonal α := by rfl

@[simp]
theorem diffusionStep_apply {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (L : Matrix V V ℝ) (E : Matrix V C ℝ) (α : C → ℝ) (i : V) (c : C) :
    diffusionStep L E α i c = E i c - (L * E) i c * α c := by
  simp [diffusionStep_def, Matrix.mul_diagonal]

/-- Iterated `t`-step positional-encoding diffusion state initialized at `E₀` with per-step
channel step sizes `α : ℕ → C → ℝ`. -/
def diffusionState {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (L : Matrix V V ℝ) (E₀ : Matrix V C ℝ) (α : ℕ → C → ℝ) : ℕ → Matrix V C ℝ
  | 0 => E₀
  | t + 1 => diffusionStep L (diffusionState L E₀ α t) (α t)

@[simp]
theorem diffusionState_zero {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (L : Matrix V V ℝ) (E₀ : Matrix V C ℝ) (α : ℕ → C → ℝ) :
    diffusionState L E₀ α 0 = E₀ := by rfl

@[simp]
theorem diffusionState_succ {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (L : Matrix V V ℝ) (E₀ : Matrix V C ℝ) (α : ℕ → C → ℝ) (t : ℕ) :
    diffusionState L E₀ α (t + 1) = diffusionStep L (diffusionState L E₀ α t) (α t) := by rfl

/-- Initial encodings in the kernel of `L` are stationary under all diffusion steps. -/
theorem diffusionState_of_mul_eq_zero {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (L : Matrix V V ℝ) (E₀ : Matrix V C ℝ) (α : ℕ → C → ℝ) (hker : L * E₀ = 0) (t : ℕ) :
    diffusionState L E₀ α t = E₀ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, diffusionStep_def, hker]

/-! ### 2. Normalized Linear Self-Attention and Operational Box-Clamped Heads -/

/-- Elementwise `ELU + 1` feature map `φ(x) = x + 1` for `x > 0` and `e^x` for `x ≤ 0`. -/
noncomputable def eluPlusOne (x : ℝ) : ℝ := if 0 < x then x + 1 else Real.exp x

theorem eluPlusOne_def (x : ℝ) : eluPlusOne x = if 0 < x then x + 1 else Real.exp x := by rfl

theorem eluPlusOne_of_pos {x : ℝ} (hx : 0 < x) : eluPlusOne x = x + 1 := by
  rw [eluPlusOne_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem eluPlusOne_of_nonpos {x : ℝ} (hx : x ≤ 0) : eluPlusOne x = Real.exp x := by
  rw [eluPlusOne_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

@[simp]
theorem eluPlusOne_zero : eluPlusOne 0 = 1 := by simp [eluPlusOne_def]

/-- Strict positivity of `eluPlusOne` across all real inputs. -/
theorem eluPlusOne_pos (x : ℝ) : 0 < eluPlusOne x := by
  rw [eluPlusOne_def]
  split_ifs with hx
  · linarith
  · exact Real.exp_pos x

/-- Everywhere differentiability of `eluPlusOne` with continuous derivative `1` on `(0, ∞)` and
`e^x` on `(-∞, 0]`. -/
theorem hasDerivAt_eluPlusOne (x : ℝ) :
    HasDerivAt eluPlusOne (if 0 < x then 1 else Real.exp x) x := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    have hlin : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := by
      simpa using (hasDerivAt_id x).add_const (1 : ℝ)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact eluPlusOne_of_pos hy
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), Real.exp_zero,
      ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · have hexp : HasDerivWithinAt Real.exp 1 (Set.Iic 0) 0 := by
        simpa using (Real.hasDerivAt_exp 0).hasDerivWithinAt
      exact hexp.congr (fun y hy ↦ eluPlusOne_of_nonpos hy) (eluPlusOne_of_nonpos le_rfl)
    · have hlin : HasDerivWithinAt (fun y : ℝ ↦ y + 1) 1 (Set.Ici 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).hasDerivWithinAt
      refine hlin.congr (fun y hy ↦ ?_) (by simp)
      rcases lt_or_eq_of_le hy with hy_pos | rfl
      · exact eluPlusOne_of_pos hy_pos
      · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.le)]
    refine (Real.hasDerivAt_exp x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact eluPlusOne_of_nonpos hy.le

/-- Continuity of `eluPlusOne` on `ℝ`. -/
theorem continuous_eluPlusOne : Continuous eluPlusOne := by
  exact continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_eluPlusOne x).continuousAt

/-- Key-normalization vector `κ_τ = ∑_j φ(k_j)` of normalized linear self-attention. -/
noncomputable def linearAttnKeySum {m d : ℕ}
    (k : Fin (m + 1) → Fin (d + 1) → ℝ) (r : Fin (d + 1)) : ℝ :=
  ∑ j : Fin (m + 1), eluPlusOne (k j r)

theorem linearAttnKeySum_def {m d : ℕ} (k : Fin (m + 1) → Fin (d + 1) → ℝ) :
    linearAttnKeySum k = fun r ↦ ∑ j : Fin (m + 1), eluPlusOne (k j r) := by rfl

@[simp]
theorem linearAttnKeySum_apply {m d : ℕ}
    (k : Fin (m + 1) → Fin (d + 1) → ℝ) (r : Fin (d + 1)) :
    linearAttnKeySum k r = ∑ j : Fin (m + 1), eluPlusOne (k j r) := by rfl

/-- Normalization denominator `φ(q)ᵀ κ_τ` of single-head linear self-attention. -/
noncomputable def linearAttnDenom {m d : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ) : ℝ :=
  ∑ r : Fin (d + 1), eluPlusOne (q r) * linearAttnKeySum k r

theorem linearAttnDenom_def {m d : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ) :
    linearAttnDenom q k = ∑ r : Fin (d + 1), eluPlusOne (q r) * linearAttnKeySum k r := by rfl

/-- Expansion of `linearAttnDenom` as the double sum over nodes `j` and head features `r`. -/
theorem linearAttnDenom_eq_double_sum {m d : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ) :
    linearAttnDenom q k =
      ∑ j : Fin (m + 1), ∑ r : Fin (d + 1), eluPlusOne (q r) * eluPlusOne (k j r) := by
  rw [linearAttnDenom_def]
  simp_rw [linearAttnKeySum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Strict positivity of the double-sum linear self-attention denominator, guarding division. -/
theorem linearAttn_double_sum_pos {m d : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ) :
    0 < ∑ j : Fin (m + 1), ∑ r : Fin (d + 1), eluPlusOne (q r) * eluPlusOne (k j r) := by
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  exact Finset.sum_pos (fun r _ ↦ mul_pos (eluPlusOne_pos _) (eluPlusOne_pos _))
    Finset.univ_nonempty

/-- Strict positivity of `linearAttnDenom`. -/
theorem linearAttnDenom_pos {m d : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ) :
    0 < linearAttnDenom q k := by
  rw [linearAttnDenom_eq_double_sum]
  exact linearAttn_double_sum_pos q k

/-- Normalized attention weight `w_j = (φ(q)ᵀ φ(k_j)) / (φ(q)ᵀ κ_τ)` assigned to node `j`. -/
noncomputable def linearAttnWeight {m d : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  (∑ r : Fin (d + 1), eluPlusOne (q r) * eluPlusOne (k j r)) / linearAttnDenom q k

theorem linearAttnWeight_def {m d : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ) (j : Fin (m + 1)) :
    linearAttnWeight q k j =
      (∑ r : Fin (d + 1), eluPlusOne (q r) * eluPlusOne (k j r)) / linearAttnDenom q k := by rfl

/-- Strict positivity of each attention weight `linearAttnWeight q k j`. -/
theorem linearAttnWeight_pos {m d : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ) (j : Fin (m + 1)) :
    0 < linearAttnWeight q k j := by
  rw [linearAttnWeight_def]
  refine div_pos ?_ (linearAttnDenom_pos q k)
  exact Finset.sum_pos (fun r _ ↦ mul_pos (eluPlusOne_pos _) (eluPlusOne_pos _))
    Finset.univ_nonempty

/-- Nonnegativity of each attention weight `linearAttnWeight q k j`. -/
theorem linearAttnWeight_nonneg {m d : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ) (j : Fin (m + 1)) :
    0 ≤ linearAttnWeight q k j := by
  exact (linearAttnWeight_pos q k j).le

/-- Unit-simplex normalization `∑_j w_j = 1` of the linear self-attention weights. -/
@[simp]
theorem sum_linearAttnWeight {m d : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ) :
    ∑ j : Fin (m + 1), linearAttnWeight q k j = 1 := by
  simp_rw [linearAttnWeight_def]
  rw [← Finset.sum_div, ← linearAttnDenom_eq_double_sum]
  exact div_self (linearAttnDenom_pos q k).ne'

/-- Shared key-value summary matrix `S_τ = ∑_j φ(k_j) v_jᵀ` reused across queries of type `τ`. -/
noncomputable def linearAttnKeyValueMatrix {m d d_v : ℕ}
    (k : Fin (m + 1) → Fin (d + 1) → ℝ) (v : Fin (m + 1) → Fin d_v → ℝ) :
    Matrix (Fin (d + 1)) (Fin d_v) ℝ :=
  Matrix.of fun r s ↦ ∑ j : Fin (m + 1), eluPlusOne (k j r) * v j s

@[simp]
theorem linearAttnKeyValueMatrix_apply {m d d_v : ℕ}
    (k : Fin (m + 1) → Fin (d + 1) → ℝ) (v : Fin (m + 1) → Fin d_v → ℝ)
    (r : Fin (d + 1)) (s : Fin d_v) :
    linearAttnKeyValueMatrix k v r s = ∑ j : Fin (m + 1), eluPlusOne (k j r) * v j s := by rfl

/-- Single-head normalized linear self-attention output `(S_τᵀ φ(q)) / (φ(q)ᵀ κ_τ)`. -/
noncomputable def linearSelfAttention {m d d_v : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ)
    (v : Fin (m + 1) → Fin d_v → ℝ) (s : Fin d_v) : ℝ :=
  (∑ r : Fin (d + 1), linearAttnKeyValueMatrix k v r s * eluPlusOne (q r)) / linearAttnDenom q k

theorem linearSelfAttention_def {m d d_v : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ)
    (v : Fin (m + 1) → Fin d_v → ℝ) (s : Fin d_v) :
    linearSelfAttention q k v s =
      (∑ r : Fin (d + 1), linearAttnKeyValueMatrix k v r s * eluPlusOne (q r)) /
        linearAttnDenom q k := by rfl

/-- Associative factorization showing `linearSelfAttention` is a convex combination of node value
embeddings with weights `linearAttnWeight`. -/
theorem linearSelfAttention_eq_sum_weight {m d d_v : ℕ}
    (q : Fin (d + 1) → ℝ) (k : Fin (m + 1) → Fin (d + 1) → ℝ)
    (v : Fin (m + 1) → Fin d_v → ℝ) (s : Fin d_v) :
    linearSelfAttention q k v s = ∑ j : Fin (m + 1), linearAttnWeight q k j * v j s := by
  rw [linearSelfAttention_def]
  have hnum :
      (∑ r : Fin (d + 1), linearAttnKeyValueMatrix k v r s * eluPlusOne (q r)) =
        ∑ j : Fin (m + 1), (∑ r : Fin (d + 1), eluPlusOne (q r) * eluPlusOne (k j r)) * v j s := by
    simp_rw [linearAttnKeyValueMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hnum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [linearAttnWeight_def, mul_div_right_comm]

/-- Scalar box projection `Π_{[lo, hi]}(x) := max(lo, min(hi, x))`. -/
def intervalClamp (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem intervalClamp_def (lo hi x : ℝ) : intervalClamp lo hi x = max lo (min hi x) := by rfl

theorem le_intervalClamp (lo hi x : ℝ) : lo ≤ intervalClamp lo hi x := by
  exact le_max_left lo (min hi x)

theorem intervalClamp_le {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : intervalClamp lo hi x ≤ hi := by
  exact max_le h (min_le_left hi x)

/-- Whenever `lo ≤ hi`, `intervalClamp lo hi x` lies in `[lo, hi]`. -/
theorem intervalClamp_mem_bounds {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    lo ≤ intervalClamp lo hi x ∧ intervalClamp lo hi x ≤ hi := by
  exact ⟨le_intervalClamp lo hi x, intervalClamp_le h x⟩

/-- Fixed-point characterization: `intervalClamp lo hi x = x` iff `x ∈ [lo, hi]` (for `lo ≤ hi`). -/
theorem intervalClamp_eq_self_iff {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    intervalClamp lo hi x = x ↔ lo ≤ x ∧ x ≤ hi := by
  constructor
  · intro hx
    have hb := intervalClamp_mem_bounds h x
    rwa [hx] at hb
  · rintro ⟨hlo, hhi⟩
    rw [intervalClamp_def, min_eq_right hhi, max_eq_right hlo]

/-- Nonexpansiveness (1-Lipschitz property) of `intervalClamp lo hi`. -/
theorem abs_intervalClamp_sub_le (lo hi x y : ℝ) :
    |intervalClamp lo hi x - intervalClamp lo hi y| ≤ |x - y| := by
  have hmin : |min hi x - min hi y| ≤ |x - y| := by
    have h1 := le_abs_self (x - y)
    have h2 := neg_abs_le (x - y)
    rcases le_total hi x with hx | hx <;> rcases le_total hi y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_le]; constructor <;> linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_le]; constructor <;> linarith
    · simp [min_eq_right hx, min_eq_right hy]
  rw [intervalClamp_def, intervalClamp_def]
  refine le_trans ?_ hmin
  have h1 := le_abs_self (min hi x - min hi y)
  have h2 := neg_abs_le (min hi x - min hi y)
  rcases le_total lo (min hi x) with hux | hux <;> rcases le_total lo (min hi y) with huy | huy
  · simp [max_eq_right hux, max_eq_right huy]
  · rw [max_eq_right hux, max_eq_left huy, abs_le]; constructor <;> linarith
  · rw [max_eq_left hux, max_eq_right huy, abs_le]; constructor <;> linarith
  · simp [max_eq_left hux, max_eq_left huy]

namespace ACOPFGrid

section OutputHeads
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Midpoint-centered active generation output head
`Π_{[p̲_g^g, p̄_g^g]}(p̌_g^g + (1/2)(p̲_g^g + p̄_g^g))`. -/
noncomputable def activeGenHead (g : Fin n_g) (pCheck : ℝ) : ℝ :=
  intervalClamp (grid.pGenMin g) (grid.pGenMax g)
    (pCheck + (1 / 2 : ℝ) * (grid.pGenMin g + grid.pGenMax g))

theorem activeGenHead_def (g : Fin n_g) (pCheck : ℝ) :
    grid.activeGenHead g pCheck =
      intervalClamp (grid.pGenMin g) (grid.pGenMax g)
        (pCheck + (1 / 2 : ℝ) * (grid.pGenMin g + grid.pGenMax g)) := by rfl

/-- Voltage-magnitude output head `Π_{[v̲_i, v̄_i]}(v̌_i)`. -/
def voltageHead (i : Fin (n_b + 1)) (vCheck : ℝ) : ℝ :=
  intervalClamp (grid.vMin i) (grid.vMax i) vCheck

theorem voltageHead_def (i : Fin (n_b + 1)) (vCheck : ℝ) :
    grid.voltageHead i vCheck = intervalClamp (grid.vMin i) (grid.vMax i) vCheck := by rfl

/-- Every output of `activeGenHead` satisfies the generator active-power bounds. -/
theorem activeGenHead_mem_bounds (g : Fin n_g) (pCheck : ℝ) :
    grid.pGenMin g ≤ grid.activeGenHead g pCheck ∧
      grid.activeGenHead g pCheck ≤ grid.pGenMax g := by
  exact intervalClamp_mem_bounds (grid.pGenMin_le g) _

/-- Zero pre-activation output maps to the midpoint `(1/2)(p̲_g^g + p̄_g^g)` of the active band. -/
@[simp]
theorem activeGenHead_zero (g : Fin n_g) :
    grid.activeGenHead g 0 = (1 / 2 : ℝ) * (grid.pGenMin g + grid.pGenMax g) := by
  have hg := grid.pGenMin_le g
  rw [activeGenHead_def, zero_add]
  exact (intervalClamp_eq_self_iff hg _).mpr ⟨by linarith, by linarith⟩

/-- Every output of `voltageHead` satisfies the bus voltage-magnitude bounds. -/
theorem voltageHead_mem_bounds (i : Fin (n_b + 1)) (vCheck : ℝ) :
    grid.vMin i ≤ grid.voltageHead i vCheck ∧ grid.voltageHead i vCheck ≤ grid.vMax i := by
  exact intervalClamp_mem_bounds (grid.vMin_le i) vCheck

end OutputHeads

end ACOPFGrid

/-! ### 3. Physics-Informed Fine-Tuning: Adjoint Gradient and Stalled-Solve Merit Descent -/

private theorem hasFDerivAt_comp₂ {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : F → G → H} {g : E → F} {h : E → G} {x₀ : E}
    {Df : F × G →L[ℝ] H} {Dg : E →L[ℝ] F} {Dh : E →L[ℝ] G}
    (hf : HasFDerivAt (fun p : F × G ↦ f p.1 p.2) Df (g x₀, h x₀))
    (hg : HasFDerivAt g Dg x₀) (hh : HasFDerivAt h Dh x₀) :
    HasFDerivAt (fun x ↦ f (g x) (h x)) (Df.comp (Dg.prod Dh)) x₀ := by
  exact hf.comp x₀ (hg.prodMk hh)

/-- Two-route chain-rule decomposition of the gradient of a composite objective `u ↦ Φ u (y u)`
into explicit control gradient plus state-restoration sensitivity pullback. -/
theorem gradient_two_routes {ιU ιY : Type*} [Fintype ιU] [Fintype ιY]
    (Φ : EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY → ℝ)
    (y : EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY) (u₀ : EuclideanSpace ℝ ιU)
    (hΦ : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ ιU × EuclideanSpace ℝ ιY ↦ Φ p.1 p.2) (u₀, y u₀))
    (hy : DifferentiableAt ℝ y u₀) :
    ∇ (fun u ↦ Φ u (y u)) u₀ =
      ∇ (fun u ↦ Φ u (y u₀)) u₀ + (fderiv ℝ y u₀).adjoint (∇ (fun y' ↦ Φ u₀ y') (y u₀)) := by
  have hΦ_u : HasFDerivAt (fun u ↦ Φ u (y u₀))
      ((fderiv ℝ (fun p : EuclideanSpace ℝ ιU × EuclideanSpace ℝ ιY ↦ Φ p.1 p.2) (u₀, y u₀)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ιU)).prod 0)) u₀ :=
    hasFDerivAt_comp₂ (f := Φ) hΦ.hasFDerivAt (hasFDerivAt_id u₀) (hasFDerivAt_const (y u₀) u₀)
  have hΦ_y : HasFDerivAt (fun y' ↦ Φ u₀ y')
      ((fderiv ℝ (fun p : EuclideanSpace ℝ ιU × EuclideanSpace ℝ ιY ↦ Φ p.1 p.2) (u₀, y u₀)).comp
        ((0 : EuclideanSpace ℝ ιY →L[ℝ] EuclideanSpace ℝ ιU).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ιY)))) (y u₀) :=
    hasFDerivAt_comp₂ (f := Φ) hΦ.hasFDerivAt
      (hasFDerivAt_const u₀ (y u₀)) (hasFDerivAt_id (y u₀))
  have hΦ_tot : HasFDerivAt (fun u ↦ Φ u (y u))
      ((fderiv ℝ (fun p : EuclideanSpace ℝ ιU × EuclideanSpace ℝ ιY ↦ Φ p.1 p.2) (u₀, y u₀)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ιU)).prod (fderiv ℝ y u₀))) u₀ :=
    hasFDerivAt_comp₂ (f := Φ) hΦ.hasFDerivAt (hasFDerivAt_id u₀) hy.hasFDerivAt
  refine ext_inner_right ℝ fun du ↦ ?_
  rw [inner_gradient_left, inner_add_left, inner_gradient_left,
    ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
    hΦ_tot.fderiv, hΦ_u.fderiv, hΦ_y.fderiv]
  have hsplit : (du, fderiv ℝ y u₀ du) = (du, (0 : EuclideanSpace ℝ ιY)) +
      ((0 : EuclideanSpace ℝ ιU), fderiv ℝ y u₀ du) := by ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  rw [hsplit, map_add]

/-- Implicit-function Jacobian formula `∂y/∂u = -J⁻¹ (∂r/∂u)` along a locally convergent
power-flow solution branch `∀ᶠ u in 𝓝 u₀, r (ySol u) u = 0`. -/
theorem implicit_state_fderiv_eq {U Y : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : Y → U → Y) (ySol : U → Y) (u₀ : U) (J : Y ≃L[ℝ] Y)
    (hr_sol : ∀ᶠ u in 𝓝 u₀, r (ySol u) u = 0)
    (hr_diff : DifferentiableAt ℝ (fun p : Y × U ↦ r p.1 p.2) (ySol u₀, u₀))
    (hy_diff : DifferentiableAt ℝ ySol u₀)
    (hJ : J.toContinuousLinearMap = fderiv ℝ (fun y ↦ r y u₀) (ySol u₀)) :
    fderiv ℝ ySol u₀ =
      -J.symm.toContinuousLinearMap.comp (fderiv ℝ (fun u ↦ r (ySol u₀) u) u₀) := by
  let Dr := fderiv ℝ (fun p : Y × U ↦ r p.1 p.2) (ySol u₀, u₀)
  have hr_y := hasFDerivAt_comp₂ (f := r) hr_diff.hasFDerivAt
    (hasFDerivAt_id (ySol u₀)) (hasFDerivAt_const u₀ (ySol u₀))
  have hr_u := hasFDerivAt_comp₂ (f := r) hr_diff.hasFDerivAt
    (hasFDerivAt_const (ySol u₀) u₀) (hasFDerivAt_id u₀)
  have htot₁ := hasFDerivAt_comp₂ (f := r) hr_diff.hasFDerivAt
    hy_diff.hasFDerivAt (hasFDerivAt_id u₀)
  have htot₂ : HasFDerivAt (fun u ↦ r (ySol u) u) (0 : U →L[ℝ] Y) u₀ :=
    (hasFDerivAt_const (0 : Y) u₀).congr_of_eventuallyEq hr_sol
  have hzero := htot₁.unique htot₂
  ext du
  have hdu : Dr (fderiv ℝ ySol u₀ du, du) = 0 := by
    simpa [Dr] using DFunLike.congr_fun hzero du
  have hsplit : (fderiv ℝ ySol u₀ du, du) =
      (fderiv ℝ ySol u₀ du, (0 : U)) + ((0 : Y), du) := by ext <;> simp
  rw [hsplit, map_add] at hdu
  have hJy : J (fderiv ℝ ySol u₀ du) = Dr (fderiv ℝ ySol u₀ du, 0) := by
    simpa [Dr] using DFunLike.congr_fun (hJ.trans hr_y.fderiv) (fderiv ℝ ySol u₀ du)
  have hRu : fderiv ℝ (fun u ↦ r (ySol u₀) u) u₀ du = Dr (0, du) := by
    simpa [Dr] using DFunLike.congr_fun hr_u.fderiv du
  have hJeq : J (fderiv ℝ ySol u₀ du) = -(fderiv ℝ (fun u ↦ r (ySol u₀) u) u₀ du) :=
    eq_neg_of_add_eq_zero_left (by rwa [hJy, hRu])
  simpa [map_neg] using congrArg J.symm hJeq

/-- Adjoint fine-tuning gradient identity along a locally convergent power-flow branch: when
`Jᵀ μ = ∇_y Φ`, the total control gradient equals `∇_u Φ - (∂r/∂u)ᵀ μ`. -/
theorem implicit_adjoint_gradient_eq {ιU ιY : Type*} [Fintype ιU] [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (Φ : EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY → ℝ)
    (ySol : EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY) (u₀ : EuclideanSpace ℝ ιU)
    (J : EuclideanSpace ℝ ιY ≃L[ℝ] EuclideanSpace ℝ ιY) (μ : EuclideanSpace ℝ ιY)
    (hr_sol : ∀ᶠ u in 𝓝 u₀, r (ySol u) u = 0)
    (hr_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιU ↦ r p.1 p.2) (ySol u₀, u₀))
    (hΦ_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ ιU × EuclideanSpace ℝ ιY ↦ Φ p.1 p.2) (u₀, ySol u₀))
    (hy_diff : DifferentiableAt ℝ ySol u₀)
    (hJ : J.toContinuousLinearMap = fderiv ℝ (fun y ↦ r y u₀) (ySol u₀))
    (hμ : J.toContinuousLinearMap.adjoint μ = ∇ (fun y ↦ Φ u₀ y) (ySol u₀)) :
    ∇ (fun u ↦ Φ u (ySol u)) u₀ =
      ∇ (fun u ↦ Φ u (ySol u₀)) u₀ - (fderiv ℝ (fun u ↦ r (ySol u₀) u) u₀).adjoint μ := by
  rw [gradient_two_routes Φ ySol u₀ hΦ_diff hy_diff,
    implicit_state_fderiv_eq r ySol u₀ J hr_sol hr_diff hy_diff hJ, ← hμ, sub_eq_add_neg]
  congr 1
  refine ext_inner_right ℝ fun du ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, ContinuousLinearMap.comp_apply,
    inner_neg_right, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, J.apply_symm_apply, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- Gradient of the half-squared Euclidean norm `(1 / 2) ‖F x‖^2` of a differentiable vector map. -/
theorem gradient_half_norm_sq_comp {ιE ιY : Type*} [Fintype ιE] [Fintype ιY]
    (F : EuclideanSpace ℝ ιE → EuclideanSpace ℝ ιY) (x₀ : EuclideanSpace ℝ ιE)
    (hF : DifferentiableAt ℝ F x₀) :
    ∇ (fun x ↦ (1 / 2 : ℝ) * ‖F x‖ ^ 2) x₀ = (fderiv ℝ F x₀).adjoint (F x₀) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hF.hasFDerivAt.norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext dx
  rw [ContinuousLinearMap.innerSL_apply_comp]
  simp only [smul_apply, innerSL_apply_apply, toDual_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul]
  ring

/-- Gradient of the unscaled squared Euclidean norm `‖F x‖^2` of a differentiable vector map. -/
theorem gradient_norm_sq_comp {ιE ιY : Type*} [Fintype ιE] [Fintype ιY]
    (F : EuclideanSpace ℝ ιE → EuclideanSpace ℝ ιY) (x₀ : EuclideanSpace ℝ ιE)
    (hF : DifferentiableAt ℝ F x₀) :
    ∇ (fun x ↦ ‖F x‖ ^ 2) x₀ = (2 : ℝ) • (fderiv ℝ F x₀).adjoint (F x₀) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hF.hasFDerivAt.norm_sq.congr_fderiv ?_
  ext dx
  rw [ContinuousLinearMap.innerSL_apply_comp]
  simp [two_smul]

/-- Chain-rule decomposition of the half-squared residual merit gradient `(1 / 2) ‖r (y u) u‖^2`
into the retained explicit term `(∂r/∂u)ᵀ r` and the state-stationarity term `(∂y/∂u)ᵀ (Jᵀ r)`. -/
theorem gradient_half_norm_sq_merit {ιU ιY : Type*} [Fintype ιU] [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (y : EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY) (u₀ : EuclideanSpace ℝ ιU)
    (hr_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιU ↦ r p.1 p.2) (y u₀, u₀))
    (hy_diff : DifferentiableAt ℝ y u₀) :
    ∇ (fun u ↦ (1 / 2 : ℝ) * ‖r (y u) u‖ ^ 2) u₀ =
      (fderiv ℝ (fun u ↦ r (y u₀) u) u₀).adjoint (r (y u₀) u₀) +
        (fderiv ℝ y u₀).adjoint
          ((fderiv ℝ (fun y' ↦ r y' u₀) (y u₀)).adjoint (r (y u₀) u₀)) := by
  let Φ : EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY → ℝ := fun u y' ↦ (1 / 2 : ℝ) * ‖r y' u‖ ^ 2
  have hr_swap : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ ιU × EuclideanSpace ℝ ιY ↦ r p.2 p.1) (u₀, y u₀) :=
    (hasFDerivAt_comp₂ (f := r) (x₀ := (u₀, y u₀)) hr_diff.hasFDerivAt
      hasFDerivAt_snd hasFDerivAt_fst).differentiableAt
  have hΦ_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ ιU × EuclideanSpace ℝ ιY ↦ Φ p.1 p.2) (u₀, y u₀) :=
    (hr_swap.norm_sq ℝ).const_mul (1 / 2 : ℝ)
  have hru_diff : DifferentiableAt ℝ (fun u ↦ r (y u₀) u) u₀ :=
    (hasFDerivAt_comp₂ (f := r) hr_diff.hasFDerivAt
      (hasFDerivAt_const (y u₀) u₀) (hasFDerivAt_id u₀)).differentiableAt
  have hry_diff : DifferentiableAt ℝ (fun y' ↦ r y' u₀) (y u₀) :=
    (hasFDerivAt_comp₂ (f := r) hr_diff.hasFDerivAt
      (hasFDerivAt_id (y u₀)) (hasFDerivAt_const u₀ (y u₀))).differentiableAt
  simpa only [Φ, gradient_half_norm_sq_comp _ u₀ hru_diff,
    gradient_half_norm_sq_comp _ (y u₀) hry_diff] using gradient_two_routes Φ y u₀ hΦ_diff hy_diff

/-- Chain-rule decomposition of the unscaled squared residual merit gradient `‖r (y u) u‖^2`. -/
theorem gradient_norm_sq_merit {ιU ιY : Type*} [Fintype ιU] [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (y : EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY) (u₀ : EuclideanSpace ℝ ιU)
    (hr_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιU ↦ r p.1 p.2) (y u₀, u₀))
    (hy_diff : DifferentiableAt ℝ y u₀) :
    ∇ (fun u ↦ ‖r (y u) u‖ ^ 2) u₀ =
      (2 : ℝ) • (fderiv ℝ (fun u ↦ r (y u₀) u) u₀).adjoint (r (y u₀) u₀) +
        (2 : ℝ) • (fderiv ℝ y u₀).adjoint
          ((fderiv ℝ (fun y' ↦ r y' u₀) (y u₀)).adjoint (r (y u₀) u₀)) := by
  have hr_tot : DifferentiableAt ℝ (fun u ↦ r (y u) u) u₀ :=
    (hasFDerivAt_comp₂ (f := r) hr_diff.hasFDerivAt
      hy_diff.hasFDerivAt (hasFDerivAt_id u₀)).differentiableAt
  have hscale : (fun u ↦ ‖r (y u) u‖ ^ 2) = fun u ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖r (y u) u‖ ^ 2) := by
    ext u; ring
  rw [hscale]
  have hgrad : HasGradientAt (fun u ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖r (y u) u‖ ^ 2))
      ((2 : ℝ) • ∇ (fun u ↦ (1 / 2 : ℝ) * ‖r (y u) u‖ ^ 2) u₀) u₀ := by
    have hhalf : DifferentiableAt ℝ (fun u ↦ (1 / 2 : ℝ) * ‖r (y u) u‖ ^ 2) u₀ :=
      (hr_tot.norm_sq ℝ).const_mul (1 / 2 : ℝ)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hhalf.hasGradientAt.hasFDerivAt.const_mul (2 : ℝ)).congr_fderiv ?_
    ext du
    simp [smul_eq_mul]
  rw [hgrad.gradient, gradient_half_norm_sq_merit r y u₀ hr_diff hy_diff, smul_add]

/-- At any stationary point `y u₀` of the state residual merit `y' ↦ (1 / 2) ‖r y' u₀‖^2`, the
neglected state-sensitivity term vanishes and the retained explicit gradient `(∂r/∂u)ᵀ r` is
exact. -/
theorem gradient_half_norm_sq_merit_of_stationary {ιU ιY : Type*} [Fintype ιU] [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (y : EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY) (u₀ : EuclideanSpace ℝ ιU)
    (hr_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιU ↦ r p.1 p.2) (y u₀, u₀))
    (hy_diff : DifferentiableAt ℝ y u₀)
    (hstat : ∇ (fun y' ↦ (1 / 2 : ℝ) * ‖r y' u₀‖ ^ 2) (y u₀) = 0) :
    ∇ (fun u ↦ (1 / 2 : ℝ) * ‖r (y u) u‖ ^ 2) u₀ =
      (fderiv ℝ (fun u ↦ r (y u₀) u) u₀).adjoint (r (y u₀) u₀) := by
  have hry_diff : DifferentiableAt ℝ (fun y' ↦ r y' u₀) (y u₀) :=
    (hasFDerivAt_comp₂ (f := r) hr_diff.hasFDerivAt
      (hasFDerivAt_id (y u₀)) (hasFDerivAt_const u₀ (y u₀))).differentiableAt
  rw [gradient_half_norm_sq_comp _ (y u₀) hry_diff] at hstat
  rw [gradient_half_norm_sq_merit r y u₀ hr_diff hy_diff, hstat, map_zero, add_zero]

/-- At any stationary point `y u₀` of the unscaled squared residual merit `y' ↦ ‖r y' u₀‖^2`, the
neglected state-sensitivity term vanishes and the retained explicit gradient `2 (∂r/∂u)ᵀ r` is
exact. -/
theorem gradient_norm_sq_merit_of_stationary {ιU ιY : Type*} [Fintype ιU] [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (y : EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY) (u₀ : EuclideanSpace ℝ ιU)
    (hr_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιU ↦ r p.1 p.2) (y u₀, u₀))
    (hy_diff : DifferentiableAt ℝ y u₀)
    (hstat : ∇ (fun y' ↦ ‖r y' u₀‖ ^ 2) (y u₀) = 0) :
    ∇ (fun u ↦ ‖r (y u) u‖ ^ 2) u₀ =
      (2 : ℝ) • (fderiv ℝ (fun u ↦ r (y u₀) u) u₀).adjoint (r (y u₀) u₀) := by
  have hry_diff : DifferentiableAt ℝ (fun y' ↦ r y' u₀) (y u₀) :=
    (hasFDerivAt_comp₂ (f := r) hr_diff.hasFDerivAt
      (hasFDerivAt_id (y u₀)) (hasFDerivAt_const u₀ (y u₀))).differentiableAt
  rw [gradient_norm_sq_comp _ (y u₀) hry_diff] at hstat
  have hhalf_stat : (fderiv ℝ (fun y' ↦ r y' u₀) (y u₀)).adjoint (r (y u₀) u₀) = 0 := by
    have hs := congrArg (fun v : EuclideanSpace ℝ ιY ↦ ((1 / 2 : ℝ) • v)) hstat
    simpa [smul_smul] using hs
  rw [gradient_norm_sq_merit r y u₀ hr_diff hy_diff, hhalf_stat, map_zero, smul_zero, add_zero]

/-- Directional derivative identity `⟪Jᵀ r, -J⁻¹ r⟫ = -‖r‖^2` along the Newton direction
`d = -J⁻¹ r`. -/
theorem inner_adjoint_residual_newton {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (y₀ : EuclideanSpace ℝ ιY) (u₀ : EuclideanSpace ℝ ιU)
    (J : EuclideanSpace ℝ ιY ≃L[ℝ] EuclideanSpace ℝ ιY) :
    ⟪J.toContinuousLinearMap.adjoint (r y₀ u₀), -J.symm (r y₀ u₀)⟫_ℝ = -‖r y₀ u₀‖ ^ 2 := by
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe,
    J.apply_symm_apply, real_inner_self_eq_norm_sq]

/-- Strict descent directional derivative `⟪Jᵀ r, -J⁻¹ r⟫ < 0` whenever `r y₀ u₀ ≠ 0`. -/
theorem inner_adjoint_residual_newton_neg {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (y₀ : EuclideanSpace ℝ ιY) (u₀ : EuclideanSpace ℝ ιU)
    (J : EuclideanSpace ℝ ιY ≃L[ℝ] EuclideanSpace ℝ ιY) (hr_ne : r y₀ u₀ ≠ 0) :
    ⟪J.toContinuousLinearMap.adjoint (r y₀ u₀), -J.symm (r y₀ u₀)⟫_ℝ < 0 := by
  rw [inner_adjoint_residual_newton]
  have hpos : 0 < ‖r y₀ u₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hr_ne) 2
  linarith

/-- **Newton Line-Search Descent Theorem**: at any non-converged state `r y₀ u₀ ≠ 0` with
invertible state Jacobian `J`, sufficiently small positive steps `β > 0` along the Newton
direction `d = -J⁻¹ (r y₀ u₀)` strictly reduce `‖r y u₀‖^2`. -/
theorem eventually_norm_sq_newton_step_lt {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (y₀ : EuclideanSpace ℝ ιY) (u₀ : EuclideanSpace ℝ ιU)
    (J : EuclideanSpace ℝ ιY ≃L[ℝ] EuclideanSpace ℝ ιY)
    (hr_ne : r y₀ u₀ ≠ 0)
    (hr_fderiv : HasFDerivAt (fun y ↦ r y u₀) J.toContinuousLinearMap y₀) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ‖r (y₀ + β • (-J.symm (r y₀ u₀))) u₀‖ ^ 2 < ‖r y₀ u₀‖ ^ 2 := by
  let d : EuclideanSpace ℝ ιY := -J.symm (r y₀ u₀)
  let φ : ℝ → ℝ := fun β ↦ ‖r (y₀ + β • d) u₀‖ ^ 2
  have hline : HasDerivAt (fun β : ℝ ↦ y₀ + β • d) d (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y₀
  have hr_at_zero : y₀ + (0 : ℝ) • d = y₀ := by simp
  have hr_fderiv₀ : HasFDerivAt (fun y ↦ r y u₀) J.toContinuousLinearMap (y₀ + (0 : ℝ) • d) := by
    simpa only [hr_at_zero] using hr_fderiv
  have hr_curve : HasDerivAt (fun β : ℝ ↦ r (y₀ + β • d) u₀)
      (J.toContinuousLinearMap d) (0 : ℝ) := by
    simpa only [Function.comp_def] using hr_fderiv₀.comp_hasDerivAt (0 : ℝ) hline
  have hJd : J.toContinuousLinearMap d = -r y₀ u₀ := by simp [d]
  have hφ_deriv : HasDerivAt φ (-2 * ‖r y₀ u₀‖ ^ 2) (0 : ℝ) := by
    refine hr_curve.norm_sq.congr_deriv ?_
    simp only [hr_at_zero, hJd, inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  have hslope_tendsto : Tendsto (slope φ 0) (𝓝[>] (0 : ℝ)) (𝓝 (-2 * ‖r y₀ u₀‖ ^ 2)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hφ_deriv).2
  have hneg : -2 * ‖r y₀ u₀‖ ^ 2 < 0 := by
    have hpos : 0 < ‖r y₀ u₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hr_ne) 2
    linarith
  have hslope_lt : ∀ᶠ β in 𝓝[>] (0 : ℝ), slope φ 0 β < 0 :=
    hslope_tendsto.eventually (Iio_mem_nhds hneg)
  filter_upwards [hslope_lt, self_mem_nhdsWithin] with β hβ_slope hβ_pos
  have hβ_pos' : 0 < β := hβ_pos
  rw [slope_def_field, sub_zero] at hβ_slope
  have hlt : φ β - φ 0 < 0 := by
    simpa using (div_lt_iff₀ hβ_pos').mp hβ_slope
  have hφ0 : φ 0 = ‖r y₀ u₀‖ ^ 2 := by simp [φ]
  linarith

end Papers.arxiv_2609_30173
