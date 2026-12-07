module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Nat.Log

/-!
# Tanh Neural Network Emulation of Tensor Legendre Polynomials (`arXiv:2609.36709v2`)

Formalizes the finite-difference `tanh` squaring network, binary multiplication tree, and
architecture-uniform emulation of multivariate tensor Legendre polynomials on arbitrary
hyperrectangles $D_{\bm{\omega}}$ under standard Lean axioms.

## Main declarations

- Architecture and evaluation bridges on `NeuralNetwork.ANN`: `annDepth`, `annWidth`,
  `truncCoords`, `annRealizeScalar`, together with single-layer, parallelization, and
  matrix/affine composition invariants.
- Finite-difference `tanh` squaring, pairwise multiplication, and binary product trees:
  `sqNet`, `mulNet`, `pairMulLayer`, `prodTree`, with exact dimension tuples and uniform
  approximation on bounded hypercubes.
- `exists_tanh_ann_family_approx_tensorLegPoly`: fixed-architecture `tanh` neural network
  family approximating every $\Psi_{\bm{n}}$ ($\bm{n} \in \Gamma$) uniformly to tolerance
  $\delta > 0$ on any hyperrectangle $D_{\bm{\omega}}$ ($\bm{\omega} \ge \bm{1}$), with
  depth $O(\log m(\Gamma))$ and width $O(m(\Gamma))$ independent of $\delta$ and $\bm{\omega}$.

## Source correspondence

Corresponds to `arXiv_main_renamed.tex` (`§4.2`,
`eq:Phi_NN_layers`) and `arXiv_supplement_renamed.tex` (`§A.5.1`) in `arXiv:2609.36709v2`.
-/

namespace Papers.arxiv_2609_36709

open scoped BigOperators Nat
open Filter Set NeuralNetwork

public section

/-! ### 1. Architecture Invariants and Scalar Realization on `NeuralNetwork.ANN` -/

section ArchitectureBridges

/-- Number of hidden layers `M` of a feedforward neural network `Φ` (`= Φ.length - 1`). -/
def annDepth (Φ : NeuralNetwork.ANN) : ℕ := Φ.hiddenLength

theorem annDepth_def (Φ : NeuralNetwork.ANN) : annDepth Φ = Φ.hiddenLength := by rfl

/-- Maximum hidden-layer width `max {n₁, ..., n_M}` of `Φ` (`0` if `Φ` has no hidden layers). -/
def annWidth (Φ : NeuralNetwork.ANN) : ℕ := Φ.hiddenDim.foldr max 0

theorem annWidth_def (Φ : NeuralNetwork.ANN) : annWidth Φ = Φ.hiddenDim.foldr max 0 := by rfl

/-- Projection from `ℕ → ℝ` onto the first `d` coordinates `Fin d → ℝ`. -/
@[expose] def truncCoords (d : ℕ) (x : ℕ → ℝ) : Fin d → ℝ := fun i : Fin d ↦ x i

theorem truncCoords_def (d : ℕ) (x : ℕ → ℝ) :
    truncCoords d x = fun i : Fin d ↦ x i := by rfl

@[simp]
theorem truncCoords_apply (d : ℕ) (x : ℕ → ℝ) (i : Fin d) : truncCoords d x i = x i := by rfl

/-- Scalar `tanh`-activated realization of a neural network `Φ` on `ℕ → ℝ` via `truncCoords`. -/
@[expose] noncomputable def annRealizeScalar (Φ : NeuralNetwork.ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : ℕ → ℝ) : ℝ :=
  Φ.realizeAt Real.tanh hin hout (truncCoords d x) 0

theorem annRealizeScalar_def (Φ : NeuralNetwork.ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : ℕ → ℝ) :
    annRealizeScalar Φ hin hout x = Φ.realizeAt Real.tanh hin hout (truncCoords d x) 0 := by rfl

private lemma foldr_max_append (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr max 0 = max (l₁.foldr max 0) (l₂.foldr max 0) := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih, max_assoc]

private lemma foldr_max_map_mul (n : ℕ) (l : List ℕ) :
    (l.map (fun x ↦ n * x)).foldr max 0 = n * l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    rcases le_total a (t.foldr max 0) with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left n h)]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left n h)]

private lemma hiddenDim_eq_ofFn_dimAt (Φ : NeuralNetwork.ANN) :
    Φ.hiddenDim = List.ofFn (fun k : Fin Φ.hiddenLength ↦ Φ.dimAt (k.val + 1)) := by
  have hlen : Φ.hiddenDim.length = Φ.hiddenLength := Φ.length_hiddenDim
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  have hidim : Φ.hiddenLength = Φ.length - 1 := Φ.hiddenLength_def
  have htail_len : Φ.dims.tail.length = Φ.length := by
    rw [List.length_tail, Φ.length_dims]; omega
  have hlt_drop : i < Φ.dims.tail.dropLast.length := by
    rw [← ANN.hiddenDim_def]; exact hi₁
  have hlt_tail : i < Φ.dims.tail.length := by
    rw [List.length_dropLast] at hlt_drop; omega
  have hlt_dims : i + 1 < Φ.dims.length := by
    rw [Φ.length_dims]; omega
  rw [List.getElem_ofFn]
  have h1 : Φ.hiddenDim[i] = Φ.dims.tail[i] := by
    change Φ.dims.tail.dropLast[i]'hlt_drop = Φ.dims.tail[i]'hlt_tail
    exact List.getElem_dropLast hlt_drop
  have h2 : Φ.dims.tail[i]'hlt_tail = Φ.dims[i + 1]'hlt_dims := List.getElem_tail hlt_tail
  have h3 : Φ.dims[i + 1]'hlt_dims = Φ.dimAt (i + 1) := by
    rw [Φ.dimAt_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_dims]
    rfl
  exact h1.trans (h2.trans h3)

/-- Equal dimension tuples imply equal `annDepth`. -/
theorem annDepth_eq_of_dims_eq {Φ₁ Φ₂ : NeuralNetwork.ANN} (h : Φ₁.dims = Φ₂.dims) :
    annDepth Φ₁ = annDepth Φ₂ := by
  simp only [annDepth_def, ANN.hiddenLength_def, ANN.length_eq_of_dims_eq h]

/-- Equal dimension tuples imply equal `annWidth`. -/
theorem annWidth_eq_of_dims_eq {Φ₁ Φ₂ : NeuralNetwork.ANN} (h : Φ₁.dims = Φ₂.dims) :
    annWidth Φ₁ = annWidth Φ₂ := by
  simp only [annWidth_def, ANN.hiddenDim_def, h]

/-- Equal dimension tuples preserve `HasPosDims`. -/
private lemma hasPosDims_eq_of_dims_eq {Φ₁ Φ₂ : NeuralNetwork.ANN} (h : Φ₁.dims = Φ₂.dims) :
    Φ₁.HasPosDims ↔ Φ₂.HasPosDims := by
  simp only [ANN.hasPosDims_def, h]

/-- Hidden-layer depth of a single affine layer is `0`. -/
@[simp]
theorem annDepth_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    annDepth (NeuralNetwork.ANN.single L) = 0 := by rfl

/-- Hidden-layer width of a single affine layer is `0`. -/
@[simp]
theorem annWidth_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    annWidth (NeuralNetwork.ANN.single L) = 0 := by rfl

/-- Hidden-layer depth of a serial composition is the sum of hidden depths. -/
@[simp]
theorem annDepth_comp (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    annDepth (Φ₁.comp Φ₂ h) = annDepth Φ₁ + annDepth Φ₂ :=
  Φ₁.hiddenLength_comp Φ₂ h

/-- Hidden-layer width of a serial composition is the maximum of the two widths. -/
@[simp]
theorem annWidth_comp (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    annWidth (Φ₁.comp Φ₂ h) = max (annWidth Φ₁) (annWidth Φ₂) := by
  simp only [annWidth_def, ANN.hiddenDim_comp, foldr_max_append, max_comm]

/-- Parallelizing `n` networks with uniform hidden widths multiplies `annWidth` by `n`. -/
theorem annWidth_parallelizeConstInOut {n L m p : ℕ} (hLpos : 1 ≤ L)
    (Φ : Fin n → NeuralNetwork.ANN) (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = m) (hout : ∀ k, (Φ k).outDim = p)
    (Ψ : NeuralNetwork.ANN) (hΨL : Ψ.length = L)
    (hdim : ∀ k j, 1 ≤ j → j < L → (Φ k).dimAt j = Ψ.dimAt j) :
    annWidth (NeuralNetwork.ANN.parallelizeConstInOut L m p Φ hL hin hout) =
      n * annWidth Ψ := by
  let P := NeuralNetwork.ANN.parallelizeConstInOut L m p Φ hL hin hout
  have hPL : P.length = L := ANN.length_parallelizeConstInOut hLpos m p Φ hL hin hout
  have hPhlen : P.hiddenLength = Ψ.hiddenLength := by
    simp only [ANN.hiddenLength_def, hPL, hΨL]
  have hPdim : P.hiddenDim = Ψ.hiddenDim.map (fun x ↦ n * x) := by
    rw [hiddenDim_eq_ofFn_dimAt P, hiddenDim_eq_ofFn_dimAt Ψ, List.map_ofFn]
    refine List.ext_getElem (by simp [hPhlen]) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_ofFn, Function.comp_apply]
    have hi_lt : i + 1 < L := by
      have : i < P.hiddenLength := by simpa using hi₁
      have : P.hiddenLength = L - 1 := by simp [ANN.hiddenLength_def, hPL]
      omega
    rw [ANN.dimAt_parallelizeConstInOut hLpos m p Φ hL hin hout hi_lt.le]
    simp [hdim _ (i + 1) (by omega) hi_lt]
  rw [annWidth_def, hPdim, foldr_max_map_mul, ← annWidth_def]

/-- Hidden-layer depth of `ANN.parallelizeConstInOut` equals `L - 1` when `1 ≤ L`. -/
@[simp]
theorem annDepth_parallelizeConstInOut {n L m p : ℕ} (hLpos : 1 ≤ L)
    (Φ : Fin n → NeuralNetwork.ANN) (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = m) (hout : ∀ k, (Φ k).outDim = p) :
    annDepth (NeuralNetwork.ANN.parallelizeConstInOut L m p Φ hL hin hout) = L - 1 := by
  simp only [annDepth_def, ANN.hiddenLength_def,
    ANN.length_parallelizeConstInOut hLpos m p Φ hL hin hout]

/-- Precomposing with a matrix layer preserves `annWidth`. -/
theorem annWidth_comp_matrixANN (Φ : NeuralNetwork.ANN) {m k : ℕ}
    (W : Matrix (Fin m) (Fin k) ℝ) (h : Φ.inDim = (ANN.matrixANN W).outDim) :
    annWidth (Φ.comp (ANN.matrixANN W) h) = annWidth Φ := by
  rw [annWidth_comp, ANN.matrixANN_def, ANN.affineANN_def, annWidth_single, Nat.max_zero]

/-- Precomposing with a matrix layer preserves `annDepth`. -/
theorem annDepth_comp_matrixANN (Φ : NeuralNetwork.ANN) {m k : ℕ}
    (W : Matrix (Fin m) (Fin k) ℝ) (h : Φ.inDim = (ANN.matrixANN W).outDim) :
    annDepth (Φ.comp (ANN.matrixANN W) h) = annDepth Φ := by
  rw [annDepth_comp, ANN.matrixANN_def, ANN.affineANN_def, annDepth_single, add_zero]

/-- Postcomposing with a matrix layer preserves `annWidth`. -/
theorem annWidth_matrixANN_comp {m k : ℕ} (W : Matrix (Fin m) (Fin k) ℝ)
    (Φ : NeuralNetwork.ANN) (h : (ANN.matrixANN W).inDim = Φ.outDim) :
    annWidth ((ANN.matrixANN W).comp Φ h) = annWidth Φ := by
  rw [annWidth_comp, ANN.matrixANN_def, ANN.affineANN_def, annWidth_single, Nat.zero_max]

/-- Postcomposing with a matrix layer preserves `annDepth`. -/
theorem annDepth_matrixANN_comp {m k : ℕ} (W : Matrix (Fin m) (Fin k) ℝ)
    (Φ : NeuralNetwork.ANN) (h : (ANN.matrixANN W).inDim = Φ.outDim) :
    annDepth ((ANN.matrixANN W).comp Φ h) = annDepth Φ := by
  rw [annDepth_comp, ANN.matrixANN_def, ANN.affineANN_def, annDepth_single, zero_add]

/-- Scalar multiplication preserves `annWidth`. -/
@[simp]
theorem annWidth_scalarMul (r : ℝ) (Φ : NeuralNetwork.ANN) :
    annWidth (ANN.scalarMul r Φ) = annWidth Φ :=
  annWidth_eq_of_dims_eq (ANN.dims_scalarMul r Φ)

/-- Scalar multiplication preserves `annDepth`. -/
@[simp]
theorem annDepth_scalarMul (r : ℝ) (Φ : NeuralNetwork.ANN) :
    annDepth (ANN.scalarMul r Φ) = annDepth Φ :=
  annDepth_eq_of_dims_eq (ANN.dims_scalarMul r Φ)

end ArchitectureBridges

/-! ### 2. Finite-Difference Tanh Squaring, Multiplication, and Product Tree -/

section TanhSquaringAndProdTree

/-- Second derivative of `Real.tanh` at `1`: `-2 * tanh 1 * (1 - tanh 1 ^ 2)`. -/
noncomputable def tanhD2AtOne : ℝ := -2 * Real.tanh 1 * (1 - Real.tanh 1 ^ 2)

theorem tanhD2AtOne_def : tanhD2AtOne = -2 * Real.tanh 1 * (1 - Real.tanh 1 ^ 2) := by rfl

private lemma tanhD2AtOne_lt_zero : tanhD2AtOne < 0 := by
  have ht1 : 0 < Real.tanh 1 := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono zero_lt_one
  have hsq : 0 < 1 - Real.tanh 1 ^ 2 := sub_pos.mpr (Real.tanh_sq_lt_one 1)
  rw [tanhD2AtOne_def]
  nlinarith

private lemma tanhD2AtOne_ne_zero : tanhD2AtOne ≠ 0 := tanhD2AtOne_lt_zero.ne

private lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  simpa only [← Real.one_sub_tanh_sq] using Real.hasDerivAt_tanh x

private lemma hasDerivAt_tanh_d1 (x : ℝ) :
    HasDerivAt (fun t ↦ 1 - Real.tanh t ^ 2) (-2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
  have hsq_raw := (hasDerivAt_tanh' x).mul (hasDerivAt_tanh' x)
  have hsq : HasDerivAt (fun t ↦ Real.tanh t ^ 2) (2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x :=
    (hsq_raw.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp [sq])).congr_deriv (by ring)
  exact hsq.const_sub 1 |>.congr_deriv (by ring)

private lemma hasDerivAt_tanh_d2 (x : ℝ) :
    HasDerivAt (fun t ↦ -2 * Real.tanh t * (1 - Real.tanh t ^ 2))
      (-2 * (1 - Real.tanh x ^ 2) * (1 - 3 * Real.tanh x ^ 2)) x := by
  have h1 := (hasDerivAt_tanh' x).const_mul (-2 : ℝ)
  have h2 := hasDerivAt_tanh_d1 x
  exact ((h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp [mul_assoc])).congr_deriv (by ring)

private lemma abs_tanh_d3_le_four (s : ℝ) :
    |-2 * (1 - Real.tanh s ^ 2) * (1 - 3 * Real.tanh s ^ 2)| ≤ 4 := by
  have h0 : 0 ≤ Real.tanh s ^ 2 := sq_nonneg _
  have h1 : Real.tanh s ^ 2 < 1 := Real.tanh_sq_lt_one s
  have ha : |1 - Real.tanh s ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |1 - 3 * Real.tanh s ^ 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [abs_nonneg (1 - Real.tanh s ^ 2), abs_nonneg (1 - 3 * Real.tanh s ^ 2)]

private lemma abs_tanh_symm_second_diff_sub_le (u : ℝ) :
    |Real.tanh (1 + u) + Real.tanh (1 - u) - 2 * Real.tanh 1 - tanhD2AtOne * u ^ 2| ≤
      4 * |u| ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ Real.tanh (1 + t) + Real.tanh (1 - t) - 2 * Real.tanh 1
  let g₁ : ℝ → ℝ := fun t ↦ (1 - Real.tanh (1 + t) ^ 2) - (1 - Real.tanh (1 - t) ^ 2)
  let g₂ : ℝ → ℝ := fun t ↦
    -2 * Real.tanh (1 + t) * (1 - Real.tanh (1 + t) ^ 2) +
      -2 * Real.tanh (1 - t) * (1 - Real.tanh (1 - t) ^ 2)
  let g₃ : ℝ → ℝ := fun t ↦
    -2 * (1 - Real.tanh (1 + t) ^ 2) * (1 - 3 * Real.tanh (1 + t) ^ 2) -
      -2 * (1 - Real.tanh (1 - t) ^ 2) * (1 - 3 * Real.tanh (1 - t) ^ 2)
  have hg_cont : ContDiff ℝ ⊤ g :=
    ((Real.contDiff_tanh.comp (contDiff_const.add contDiff_id)).add
      (Real.contDiff_tanh.comp (contDiff_const.sub contDiff_id))).sub contDiff_const
  have hg1 : ∀ t, HasDerivAt g (g₁ t) t := fun t ↦ by
    have ha := (hasDerivAt_tanh' (1 + t)).comp t ((hasDerivAt_id t).const_add 1)
    have hb := (hasDerivAt_tanh' (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
    exact (((ha.add hb).sub_const (2 * Real.tanh 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [g])).congr_deriv (by simp [g₁, sub_eq_add_neg])
  have hg2 : ∀ t, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    have ha := (hasDerivAt_tanh_d1 (1 + t)).comp t ((hasDerivAt_id t).const_add 1)
    have hb := (hasDerivAt_tanh_d1 (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
    exact ((ha.sub hb).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [g₁])).congr_deriv (by
        simp only [g₂]; ring)
  have hg3 : ∀ t, HasDerivAt g₂ (g₃ t) t := fun t ↦ by
    have ha := (hasDerivAt_tanh_d2 (1 + t)).comp t ((hasDerivAt_id t).const_add 1)
    have hb := (hasDerivAt_tanh_d2 (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
    exact ((ha.add hb).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [g₂])).congr_deriv (by
        simp only [g₃]; ring)
  have hd1 : iteratedDeriv 1 g = g₁ := by
    rw [iteratedDeriv_one]; ext t; exact (hg1 t).deriv
  have hd2 : iteratedDeriv 2 g = g₂ := by
    rw [iteratedDeriv_succ, hd1]; ext t; exact (hg2 t).deriv
  have hd3 : iteratedDeriv 3 g = g₃ := by
    rw [iteratedDeriv_succ, hd2]; ext t; exact (hg3 t).deriv
  have hnonneg : ∀ v : ℝ, 0 ≤ v → |g v - tanhD2AtOne * v ^ 2| ≤ 4 * v ^ 3 := by
    intro v hv
    rcases eq_or_lt_of_le hv with rfl | hvpos
    · simp only [g, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]
      have hz : Real.tanh 1 + Real.tanh 1 - 2 * Real.tanh 1 = 0 := by ring
      rw [hz, abs_zero]
    · have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) v) := uniqueDiffOn_Icc hvpos
      have hcd : ContDiffOn ℝ ((2 : ℕ) + 1) g (Set.Icc (0 : ℝ) v) :=
        (hg_cont.of_le le_top).contDiffOn
      have hC : ∀ y ∈ Set.Icc (0 : ℝ) v,
          ‖iteratedDerivWithin (2 + 1) g (Set.Icc (0 : ℝ) v) y‖ ≤ (8 : ℝ) := by
        intro y hy
        rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hg_cont.of_le le_top).contDiffAt) hy,
          show (2 + 1 : ℕ) = 3 from rfl, hd3, Real.norm_eq_abs]
        have htri : |g₃ y| ≤
            |-2 * (1 - Real.tanh (1 + y) ^ 2) * (1 - 3 * Real.tanh (1 + y) ^ 2)| +
              |-2 * (1 - Real.tanh (1 - y) ^ 2) * (1 - 3 * Real.tanh (1 - y) ^ 2)| :=
          abs_sub _ _
        have hb1 := abs_tanh_d3_le_four (1 + y)
        have hb2 := abs_tanh_d3_le_four (1 - y)
        linarith
      have hrem := taylor_mean_remainder_bound hcd (right_mem_Icc.mpr hvpos.le) hC
      have htaylor : taylorWithinEval g 2 (Set.Icc (0 : ℝ) v) 0 v = tanhD2AtOne * v ^ 2 := by
        rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        have h0 : iteratedDerivWithin 0 g (Set.Icc (0 : ℝ) v) 0 = 0 := by
          rw [iteratedDerivWithin_zero]
          simp only [g, add_zero, sub_zero]
          ring
        have h1 : iteratedDerivWithin 1 g (Set.Icc (0 : ℝ) v) 0 = 0 := by
          rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hg_cont.of_le le_top).contDiffAt)
            (left_mem_Icc.mpr hvpos.le), hd1]
          simp [g₁]
        have h2 : iteratedDerivWithin 2 g (Set.Icc (0 : ℝ) v) 0 = 2 * tanhD2AtOne := by
          rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hg_cont.of_le le_top).contDiffAt)
            (left_mem_Icc.mpr hvpos.le), hd2]
          simp [g₂, tanhD2AtOne]; ring
        rw [h0, h1, h2]
        simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
          Nat.cast_ofNat, sub_zero, pow_zero, pow_one, inv_one, mul_one, smul_eq_mul, mul_zero,
          add_zero, zero_add]
        ring
      rw [htaylor, Real.norm_eq_abs, sub_zero, show (2 : ℕ) ! = 2 by decide,
        Nat.cast_ofNat] at hrem
      linarith
  rcases le_total 0 u with hu | hu
  · simpa only [abs_of_nonneg hu, g] using hnonneg u hu
  · have hsym : g u = g (-u) := by simp only [g, sub_eq_add_neg, neg_neg]; ring
    have hsq : u ^ 2 = (-u) ^ 2 := by ring
    simpa only [g, ← hsym, hsq, abs_of_nonpos hu] using hnonneg (-u) (neg_nonneg.mpr hu)

/-- First affine layer of `sqNet h`: maps `t ↦ (1 + h * t, 1 - h * t)`. -/
noncomputable def sqNetLayer₁ (h : ℝ) : NeuralNetwork.AffineLayer 1 2 where
  weight := Matrix.of fun i _ ↦ if i = (0 : Fin 2) then h else -h
  bias := fun _ ↦ 1

/-- Second affine layer of `sqNet h`: maps `(u, v) ↦ (u + v - 2 * tanh 1) / (h^2 * φ''₁)`. -/
noncomputable def sqNetLayer₂ (h : ℝ) : NeuralNetwork.AffineLayer 2 1 where
  weight := Matrix.of fun _ _ ↦ (h ^ 2 * tanhD2AtOne)⁻¹
  bias := fun _ ↦ -2 * Real.tanh 1 / (h ^ 2 * tanhD2AtOne)

/-- Depth-2 `tanh` squaring network with dimensions `[1, 2, 1]`. -/
noncomputable def sqNet (h : ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 1 1
    (NeuralNetwork.ANNChain.cons (sqNetLayer₁ h) (NeuralNetwork.ANNChain.single (sqNetLayer₂ h)))

@[simp] theorem inDim_sqNet (h : ℝ) : (sqNet h).inDim = 1 := by rfl
@[simp] theorem outDim_sqNet (h : ℝ) : (sqNet h).outDim = 1 := by rfl
@[simp] theorem length_sqNet (h : ℝ) : (sqNet h).length = 2 := by rfl
@[simp] theorem dims_sqNet (h : ℝ) : (sqNet h).dims = [1, 2, 1] := by rfl
@[simp] theorem annDepth_sqNet (h : ℝ) : annDepth (sqNet h) = 1 := by rfl
@[simp] theorem annWidth_sqNet (h : ℝ) : annWidth (sqNet h) = 2 := by rfl

theorem hasPosDims_sqNet (h : ℝ) : (sqNet h).HasPosDims := by
  rw [ANN.hasPosDims_def, dims_sqNet]; decide

/-- Pointwise realization formula for `sqNet h`. -/
theorem realize_sqNet_apply (h : ℝ) (x : Fin 1 → ℝ) :
    (sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h) x 0 =
      (Real.tanh (1 + h * x 0) + Real.tanh (1 - h * x 0) - 2 * Real.tanh 1) /
        (h ^ 2 * tanhD2AtOne) := by
  let c : NeuralNetwork.ANNChain 1 1 :=
    NeuralNetwork.ANNChain.cons (sqNetLayer₁ h) (NeuralNetwork.ANNChain.single (sqNetLayer₂ h))
  have h0 : (sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h) x 0 =
      c.realize Real.tanh x 0 := rfl
  rw [h0]
  simp only [c, ANNChain.realize_cons, ANNChain.realize_single,
    sqNetLayer₁, sqNetLayer₂, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply, Pi.add_apply,
    multidimAct_apply, Fin.isValue]
  change (h ^ 2 * tanhD2AtOne)⁻¹ * Real.tanh (h * x 0 + 1) +
      (h ^ 2 * tanhD2AtOne)⁻¹ * Real.tanh (-h * x 0 + 1) +
      -2 * Real.tanh 1 / (h ^ 2 * tanhD2AtOne) = _
  rw [show h * x 0 + 1 = 1 + h * x 0 by ring, show -h * x 0 + 1 = 1 - h * x 0 by ring]
  ring

/-- Uniform approximation error constant `C_sq = 4 / |φ''₁|` for `sqNet`. -/
noncomputable def sqErrConst : ℝ := 4 / |tanhD2AtOne|

theorem sqErrConst_pos : 0 < sqErrConst :=
  div_pos (by norm_num) (abs_pos.mpr tanhD2AtOne_ne_zero)

/-- Cubic error bound for `sqNet h`: `|(sqNet h)(t) - t^2| ≤ C_sq * h * |t|^3` for `h > 0`. -/
theorem abs_realize_sqNet_sub_sq_le {h : ℝ} (hh : 0 < h) (t : ℝ) :
    |(sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h) ![t] 0 - t ^ 2| ≤
      sqErrConst * h * |t| ^ 3 := by
  rw [realize_sqNet_apply]
  have heq : (Real.tanh (1 + h * ![t] 0) + Real.tanh (1 - h * ![t] 0) - 2 * Real.tanh 1) /
        (h ^ 2 * tanhD2AtOne) - t ^ 2 =
      (Real.tanh (1 + h * t) + Real.tanh (1 - h * t) - 2 * Real.tanh 1 -
        tanhD2AtOne * (h * t) ^ 2) / (h ^ 2 * tanhD2AtOne) := by
    simp only [Matrix.cons_val_zero]
    field_simp [hh.ne', tanhD2AtOne_ne_zero]
  rw [heq, abs_div, abs_mul, abs_pow, abs_of_pos hh]
  have hbd := abs_tanh_symm_second_diff_sub_le (h * t)
  calc |Real.tanh (1 + h * t) + Real.tanh (1 - h * t) - 2 * Real.tanh 1 -
          tanhD2AtOne * (h * t) ^ 2| / (h ^ 2 * |tanhD2AtOne|)
      ≤ (4 * |h * t| ^ 3) / (h ^ 2 * |tanhD2AtOne|) := by
        exact div_le_div_of_nonneg_right hbd (by positivity)
    _ = sqErrConst * h * |t| ^ 3 := by
        rw [abs_mul, abs_of_pos hh, mul_pow, sqErrConst]
        have hdabs : |tanhD2AtOne| ≠ 0 := abs_ne_zero.mpr tanhD2AtOne_ne_zero
        field_simp [hh.ne', hdabs]

/-- `2 × 2` linear pre-layer mapping `(x, y) ↦ (x + y, x - y)`. -/
noncomputable def mulSumDiffMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]

/-- `1 × 2` linear post-layer mapping `(u, v) ↦ (u - v) / 4`. -/
noncomputable def mulQuarterMat : Matrix (Fin 1) (Fin 2) ℝ := !![(1 / 4 : ℝ), -(1 / 4)]

/-- Input-dimension compatibility between `(sqNet h).parallel₂ (sqNet h)` and `mulSumDiffMat`. -/
theorem mulNet_in_eq (h : ℝ) :
    ((sqNet h).parallel₂ (sqNet h) rfl).inDim = (ANN.matrixANN mulSumDiffMat).outDim := by
  rw [ANN.inDim_parallel₂, inDim_sqNet, ANN.outDim_matrixANN]

/-- Output-dimension compatibility between `mulQuarterMat` and the precomposed squaring pair. -/
theorem mulNet_out_eq (h : ℝ) :
    (ANN.matrixANN mulQuarterMat).inDim =
      (((sqNet h).parallel₂ (sqNet h) rfl).comp
        (ANN.matrixANN mulSumDiffMat) (mulNet_in_eq h)).outDim := by
  rw [ANN.inDim_matrixANN, ANN.outDim_comp, ANN.outDim_parallel₂, outDim_sqNet]

/-- Depth-2 `tanh` multiplication network with dimensions `[2, 4, 1]` realizing
`(sqNet h (x + y) - sqNet h (x - y)) / 4`. -/
noncomputable def mulNet (h : ℝ) : NeuralNetwork.ANN :=
  (NeuralNetwork.ANN.matrixANN mulQuarterMat).comp
    (((sqNet h).parallel₂ (sqNet h) rfl).comp
      (NeuralNetwork.ANN.matrixANN mulSumDiffMat) (mulNet_in_eq h)) (mulNet_out_eq h)

@[simp]
theorem inDim_mulNet (h : ℝ) : (mulNet h).inDim = 2 := by
  rw [mulNet, ANN.inDim_comp, ANN.inDim_comp, ANN.inDim_matrixANN]

@[simp]
theorem outDim_mulNet (h : ℝ) : (mulNet h).outDim = 1 := by
  rw [mulNet, ANN.outDim_comp, ANN.outDim_matrixANN]

@[simp]
theorem length_mulNet (h : ℝ) : (mulNet h).length = 2 := by
  rw [mulNet, ANN.length_comp, ANN.length_comp, ANN.length_matrixANN, ANN.length_matrixANN,
    ANN.length_parallel₂, length_sqNet]

@[simp]
theorem dims_mulNet (h : ℝ) : (mulNet h).dims = [2, 4, 1] := by
  have hpar : ((sqNet h).parallel₂ (sqNet h) rfl).dims = [2, 4, 2] := by
    rw [ANN.dims_of_length_eq_two (by rw [ANN.length_parallel₂, length_sqNet])]
    have h1 : ((sqNet h).parallel₂ (sqNet h) rfl).dimAt 1 = 4 := by
      rw [ANN.dimAt_parallel₂]
      change (sqNet h).dims.getD 1 0 + (sqNet h).dims.getD 1 0 = 4
      simp [dims_sqNet]
    rw [ANN.inDim_parallel₂, ANN.outDim_parallel₂, inDim_sqNet, outDim_sqNet, h1]
  rw [mulNet, ANN.dims_matrixANN_comp, ANN.dims_comp_matrixANN, hpar]
  rfl

@[simp]
theorem annDepth_mulNet (h : ℝ) : annDepth (mulNet h) = 1 := by
  simp [annDepth_def, ANN.hiddenLength_def]

@[simp]
theorem annWidth_mulNet (h : ℝ) : annWidth (mulNet h) = 4 := by
  simp [annWidth_def, ANN.hiddenDim_def, dims_mulNet]

theorem hasPosDims_mulNet (h : ℝ) : (mulNet h).HasPosDims := by
  rw [ANN.hasPosDims_def, dims_mulNet]; decide

private lemma realizeAt_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (a : ℝ → ℝ)
    (x : Fin n → ℝ) :
    (ANN.matrixANN W).realizeAt a (ANN.inDim_matrixANN W) (ANN.outDim_matrixANN W) x =
      W.mulVec x := by
  have heq : (ANN.matrixANN W).realizeAt a (ANN.inDim_matrixANN W) (ANN.outDim_matrixANN W) x =
      (ANN.matrixANN W).realize a x := rfl
  rw [heq]
  exact ANN.realize_matrixANN W a x

/-- Pointwise realization formula for `mulNet h`. -/
theorem realize_mulNet_apply (h : ℝ) (z : Fin 2 → ℝ) :
    (mulNet h).realizeAt Real.tanh (inDim_mulNet h) (outDim_mulNet h) z 0 =
      ((sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h) ![z 0 + z 1] 0 -
        (sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h) ![z 0 - z 1] 0) / 4 := by
  let M_par := (sqNet h).parallel₂ (sqNet h) rfl
  let M_mid := M_par.comp (ANN.matrixANN mulSumDiffMat) (mulNet_in_eq h)
  have hpar_in : M_par.inDim = 2 := by rw [ANN.inDim_parallel₂, inDim_sqNet]
  have hpar_out : M_par.outDim = 2 := by rw [ANN.outDim_parallel₂, outDim_sqNet]
  have hmid_out : M_mid.outDim = 2 := by rw [ANN.outDim_comp]; exact hpar_out
  have hcomp₁ : (mulNet h).realizeAt Real.tanh (inDim_mulNet h) (outDim_mulNet h) z =
      (ANN.matrixANN mulQuarterMat).realizeAt Real.tanh (ANN.inDim_matrixANN _)
        (ANN.outDim_matrixANN _) (M_mid.realizeAt Real.tanh (inDim_mulNet h) hmid_out z) :=
    ANN.realizeAt_comp (ANN.matrixANN mulQuarterMat) M_mid (mulNet_out_eq h) Real.tanh
      (inDim_mulNet h) hmid_out (ANN.inDim_matrixANN _) (ANN.outDim_matrixANN _) z
  have hcomp₂ : M_mid.realizeAt Real.tanh (inDim_mulNet h) hmid_out z =
      M_par.realizeAt Real.tanh hpar_in hpar_out
        ((ANN.matrixANN mulSumDiffMat).realizeAt Real.tanh (ANN.inDim_matrixANN _)
          (ANN.outDim_matrixANN _) z) :=
    ANN.realizeAt_comp M_par (ANN.matrixANN mulSumDiffMat) (mulNet_in_eq h) Real.tanh
      (ANN.inDim_matrixANN _) (ANN.outDim_matrixANN _) hpar_in hpar_out z
  have hmat : mulSumDiffMat.mulVec z = Fin.append ![z 0 + z 1] ![z 0 - z 1] := by
    ext i
    fin_cases i
    · change mulSumDiffMat.mulVec z 0 = Fin.append ![z 0 + z 1] ![z 0 - z 1] (Fin.castAdd 1 0)
      rw [Fin.append_left]
      simp [mulSumDiffMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change mulSumDiffMat.mulVec z 1 = Fin.append ![z 0 + z 1] ![z 0 - z 1] (Fin.natAdd 1 0)
      rw [Fin.append_right]
      simp [mulSumDiffMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hpar_eval : M_par.realizeAt Real.tanh hpar_in hpar_out
        (Fin.append ![z 0 + z 1] ![z 0 - z 1]) =
      Fin.append ((sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h) ![z 0 + z 1])
        ((sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h) ![z 0 - z 1]) := by
    rw [ANN.realizeAt_def]
    have hcast_in : castVec hpar_in (Fin.append ![z 0 + z 1] ![z 0 - z 1]) =
        Fin.append (castVec (inDim_sqNet h) ![z 0 + z 1])
          (castVec (inDim_sqNet h) ![z 0 - z 1]) := rfl
    rw [hcast_in, ANN.realize_parallel₂]
    rfl
  rw [hcomp₁, realizeAt_matrixANN, hcomp₂, realizeAt_matrixANN, hmat, hpar_eval]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mulQuarterMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
    show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_left, Fin.append_right]
  ring

/-- Uniform approximation error constant `C_mul = C_sq / 2` for `mulNet`. -/
noncomputable def mulErrConst : ℝ := sqErrConst / 2

theorem mulErrConst_pos : 0 < mulErrConst := half_pos sqErrConst_pos

/-- Cubic error bound for `mulNet h`: `|(mulNet h)(x, y) - x * y| ≤ C_mul * h * (|x| + |y|)^3`
for `h > 0`. -/
theorem abs_realize_mulNet_sub_mul_le {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    |(mulNet h).realizeAt Real.tanh (inDim_mulNet h) (outDim_mulNet h) ![x, y] 0 - x * y| ≤
      mulErrConst * h * (|x| + |y|) ^ 3 := by
  rw [realize_mulNet_apply]
  have hid : x * y = ((x + y) ^ 2 - (x - y) ^ 2) / 4 := by ring
  have hdiff : ((sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h)
          ![![x, y] 0 + ![x, y] 1] 0 -
        (sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h)
          ![![x, y] 0 - ![x, y] 1] 0) / 4 - x * y =
      (((sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h) ![x + y] 0 - (x + y) ^ 2) -
        ((sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h) ![x - y] 0 -
          (x - y) ^ 2)) / 4 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hid]
    ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h1 := abs_realize_sqNet_sub_sq_le hh (x + y)
  have h2 := abs_realize_sqNet_sub_sq_le hh (x - y)
  have hpow1 : |x + y| ^ 3 ≤ (|x| + |y|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x y) 3
  have hpow2 : |x - y| ^ 3 ≤ (|x| + |y|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_sub x y) 3
  have htri : |((sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h)
          ![x + y] 0 - (x + y) ^ 2) -
      ((sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h)
          ![x - y] 0 - (x - y) ^ 2)| ≤
      sqErrConst * h * (|x| + |y|) ^ 3 + sqErrConst * h * (|x| + |y|) ^ 3 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact h1.trans (mul_le_mul_of_nonneg_left hpow1 (mul_nonneg sqErrConst_pos.le hh.le))
    · exact h2.trans (mul_le_mul_of_nonneg_left hpow2 (mul_nonneg sqErrConst_pos.le hh.le))
  calc |((sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h) ![x + y] 0 -
            (x + y) ^ 2) -
          ((sqNet h).realizeAt Real.tanh (inDim_sqNet h) (outDim_sqNet h)
            ![x - y] 0 - (x - y) ^ 2)| / 4
      ≤ (sqErrConst * h * (|x| + |y|) ^ 3 + sqErrConst * h * (|x| + |y|) ^ 3) / 4 := by
        exact div_le_div_of_nonneg_right htri (by norm_num)
    _ = mulErrConst * h * (|x| + |y|) ^ 3 := by rw [mulErrConst]; ring

/-- Parallel layer of `m` independent copies of `mulNet h`, with dimensions `[2m, 4m, m]`. -/
noncomputable def pairMulLayer (m : ℕ) (h : ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.parallelizeConstInOut 2 2 1 (fun _ : Fin m ↦ mulNet h)
    (fun _ ↦ length_mulNet h) (fun _ ↦ inDim_mulNet h) (fun _ ↦ outDim_mulNet h)

@[simp] theorem inDim_pairMulLayer (m : ℕ) (h : ℝ) : (pairMulLayer m h).inDim = m * 2 := by rfl
@[simp] theorem outDim_pairMulLayer (m : ℕ) (h : ℝ) : (pairMulLayer m h).outDim = m * 1 := by rfl

@[simp]
theorem length_pairMulLayer (m : ℕ) (h : ℝ) : (pairMulLayer m h).length = 2 :=
  ANN.length_parallelizeConstInOut (by decide : 1 ≤ 2) 2 1 _ _ _ _

@[simp]
theorem dims_pairMulLayer (m : ℕ) (h : ℝ) : (pairMulLayer m h).dims = [m * 2, m * 4, m] := by
  rw [ANN.dims_of_length_eq_two (length_pairMulLayer m h), inDim_pairMulLayer,
    outDim_pairMulLayer, Nat.mul_one]
  congr 2
  refine ANN.dimAt_parallelizeConstInOut_of_eq (by decide : 1 ≤ 2) 2 1 4 _ _ _ _
    (by decide : 1 ≤ 2) fun _ ↦ ?_
  have hdims := dims_mulNet h
  have h1 : (mulNet h).dimAt 1 = (mulNet h).dims.getD 1 0 := (mulNet h).dimAt_def 1
  rw [hdims] at h1
  exact h1

@[simp]
theorem annDepth_pairMulLayer (m : ℕ) (h : ℝ) : annDepth (pairMulLayer m h) = 1 := by
  simp [annDepth_def, ANN.hiddenLength_def]

@[simp]
theorem annWidth_pairMulLayer (m : ℕ) (h : ℝ) : annWidth (pairMulLayer m h) = m * 4 := by
  simp [annWidth_def, ANN.hiddenDim_def, dims_pairMulLayer]

theorem hasPosDims_pairMulLayer {m : ℕ} (hm : 0 < m) (h : ℝ) : (pairMulLayer m h).HasPosDims := by
  rw [ANN.hasPosDims_def, dims_pairMulLayer]
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> omega

private lemma realizeAt_pairMulLayer_apply (m : ℕ) (h : ℝ) (u : Fin (m * 2) → ℝ) (k : Fin m) :
    (pairMulLayer m h).realizeAt Real.tanh (inDim_pairMulLayer m h)
        (by rw [outDim_pairMulLayer, Nat.mul_one]) u k =
      (mulNet h).realizeAt Real.tanh (inDim_mulNet h) (outDim_mulNet h) (blockVec u k) 0 := by
  have hpar := ANN.realize_parallelizeConstInOut 2 2 1 (fun _ : Fin m ↦ mulNet h)
    (fun _ ↦ length_mulNet h) (fun _ ↦ inDim_mulNet h) (fun _ ↦ outDim_mulNet h)
    Real.tanh (blockVec u)
  have hu : u = concatVec (blockVec u) := (concatVec_blockVec u).symm
  have hidx : k.cast (Nat.mul_one m).symm = finProdFinEquiv (k, (0 : Fin 1)) := by
    ext; simp [finProdFinEquiv_apply_val]
  let F : Fin (m * 1) → ℝ := (pairMulLayer m h).realize Real.tanh u
  have hlhs : (pairMulLayer m h).realizeAt Real.tanh (inDim_pairMulLayer m h)
      (by rw [outDim_pairMulLayer, Nat.mul_one]) u k = F (k.cast (Nat.mul_one m).symm) := rfl
  have hF : F = concatVec (fun k ↦ (mulNet h).realizeAt Real.tanh (inDim_mulNet h)
      (outDim_mulNet h) (blockVec u k)) := by
    dsimp only [F]
    conv_lhs => rw [hu]
    exact hpar
  rw [hlhs, hF, hidx, concatVec_apply]

/-- Recursive `ANNChain` builder for the binary `tanh` product tree of depth `D`. -/
noncomputable def prodTreeChain : (D : ℕ) → ℝ → NeuralNetwork.ANNChain (2 ^ D) 1
  | 0, _ => NeuralNetwork.ANNChain.single ⟨1, 0⟩
  | 1, h =>
    (pairMulLayer 1 h).chain.cast
      ((inDim_pairMulLayer 1 h).trans (by norm_num))
      ((outDim_pairMulLayer 1 h).trans (Nat.mul_one 1))
  | D + 2, h =>
    (prodTreeChain (D + 1) h).comp
      ((pairMulLayer (2 ^ (D + 1)) h).chain.cast
        ((inDim_pairMulLayer (2 ^ (D + 1)) h).trans (by ring))
        ((outDim_pairMulLayer (2 ^ (D + 1)) h).trans (Nat.mul_one _)))

/-- Binary `tanh` product tree of depth `D` (`D ≥ 1`) with input dimension `2 ^ D`, output
dimension `1`, hidden depth `D`, and hidden width `2 ^ (D + 1)`. -/
noncomputable def prodTree (D : ℕ) (h : ℝ) : NeuralNetwork.ANN :=
  ⟨2 ^ D, 1, prodTreeChain D h⟩

@[simp] theorem inDim_prodTree (D : ℕ) (h : ℝ) : (prodTree D h).inDim = 2 ^ D := by rfl
@[simp] theorem outDim_prodTree (D : ℕ) (h : ℝ) : (prodTree D h).outDim = 1 := by rfl

/-- Hidden-layer count of `prodTree D h` equals `D` for `D ≥ 1`. -/
theorem length_prodTree {D : ℕ} (hD : 1 ≤ D) (h : ℝ) : (prodTree D h).length = D + 1 := by
  induction D with
  | zero => omega
  | succ D ih =>
    cases D with
    | zero =>
      rw [prodTree, prodTreeChain, ANN.length_mk, ANNChain.length_cast]
      exact length_pairMulLayer 1 h
    | succ D' =>
      have hsub := ih (by omega)
      simp only [prodTree, prodTreeChain, ANN.length_mk, ANNChain.length_comp,
        ANNChain.length_cast]
      have hlen1 : (prodTreeChain (D' + 1) h).length = D' + 2 := hsub
      have hlen2 : (pairMulLayer (2 ^ (D' + 1)) h).chain.length = 2 := length_pairMulLayer _ h
      omega

@[simp]
theorem annDepth_prodTree {D : ℕ} (hD : 1 ≤ D) (h : ℝ) : annDepth (prodTree D h) = D := by
  simp [annDepth_def, ANN.hiddenLength_def, length_prodTree hD h]

private lemma hiddenDim_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : NeuralNetwork.ANNChain m n) :
    (c.cast hm hn).hiddenDim = c.hiddenDim := by
  subst hm; subst hn; rfl

/-- Hidden-layer width of `prodTree D h` equals `2 ^ (D + 1)` (`= 4 * 2 ^ (D - 1)`) for
`D ≥ 1`. -/
theorem annWidth_prodTree {D : ℕ} (hD : 1 ≤ D) (h : ℝ) :
    annWidth (prodTree D h) = 2 ^ (D + 1) := by
  induction D with
  | zero => omega
  | succ D ih =>
    cases D with
    | zero =>
      have hd : (prodTree 1 h).hiddenDim = (pairMulLayer 1 h).hiddenDim := by
        rw [prodTree, prodTreeChain, ANN.hiddenDim_mk, hiddenDim_cast]
        rfl
      rw [annWidth_def, hd, ← annWidth_def, annWidth_pairMulLayer]
      norm_num
    | succ D' =>
      have ih' := ih (by omega)
      have hd : (prodTree (D' + 2) h).hiddenDim =
          (pairMulLayer (2 ^ (D' + 1)) h).hiddenDim ++ (prodTree (D' + 1) h).hiddenDim := by
        rw [prodTree, prodTreeChain, ANN.hiddenDim_mk, ANNChain.hiddenDim_comp, hiddenDim_cast]
        rfl
      rw [annWidth_def, hd, foldr_max_append, ← annWidth_def, ← annWidth_def,
        annWidth_pairMulLayer, ih']
      have hpow : 2 ^ (D' + 1) * 4 = 2 ^ (D' + 3) := by ring
      have hle : 2 ^ (D' + 2) ≤ 2 ^ (D' + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hpow, max_eq_left hle]

/-- Dimension tuple of `prodTree D h` is independent of the finite-difference step `h`. -/
theorem dims_prodTree_eq (D : ℕ) (h : ℝ) : (prodTree D h).dims = (prodTree D 1).dims := by
  induction D with
  | zero => rfl
  | succ D ih =>
    cases D with
    | zero =>
      rw [prodTree, prodTree, prodTreeChain, prodTreeChain, ANN.dims_mk, ANN.dims_mk,
        ANNChain.dims_cast, ANNChain.dims_cast]
      change (pairMulLayer 1 h).dims = (pairMulLayer 1 1).dims
      simp [dims_pairMulLayer]
    | succ D' =>
      rw [prodTree, prodTree, prodTreeChain, prodTreeChain, ANN.dims_mk, ANN.dims_mk,
        ANNChain.dims_comp, ANNChain.dims_comp, ANNChain.dims_cast, ANNChain.dims_cast]
      have hpair : (pairMulLayer (2 ^ (D' + 1)) h).chain.dims =
          (pairMulLayer (2 ^ (D' + 1)) 1).chain.dims := by
        change (pairMulLayer (2 ^ (D' + 1)) h).dims = (pairMulLayer (2 ^ (D' + 1)) 1).dims
        simp [dims_pairMulLayer]
      have h1 : (prodTreeChain (D' + 1) h).dims = (prodTreeChain (D' + 1) 1).dims := ih
      rw [hpair, h1]

theorem hasPosDims_prodTree (D : ℕ) (h : ℝ) : (prodTree D h).HasPosDims := by
  induction D with
  | zero =>
    simp [prodTree, prodTreeChain]
  | succ D ih =>
    cases D with
    | zero =>
      simp only [prodTree, prodTreeChain, ANN.hasPosDims_mk, ANNChain.hasPosDims_cast]
      exact hasPosDims_pairMulLayer Nat.zero_lt_one h
    | succ D' =>
      simp only [prodTree, prodTreeChain, ANN.hasPosDims_mk]
      refine ANNChain.hasPosDims_comp ih ?_
      rw [ANNChain.hasPosDims_cast]
      exact hasPosDims_pairMulLayer (pow_pos (by decide) (D' + 1)) h

private lemma prod_sub_prod_le {n : ℕ} {a b : Fin n → ℝ} {M η : ℝ}
    (hM : 1 ≤ M) (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M) (hη : ∀ i, |a i - b i| ≤ η) :
    |∏ i : Fin n, a i - ∏ i : Fin n, b i| ≤ (n : ℝ) * M ^ n * η := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have ha_prod : |∏ i : Fin n, a i.castSucc| ≤ M ^ n := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin n, |a i.castSucc| ≤ ∏ _ : Fin n, M :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ha i.castSucc
        _ = M ^ n := by simp
    have ih_prod :
        |∏ i : Fin n, a i.castSucc - ∏ i : Fin n, b i.castSucc| ≤ (n : ℝ) * M ^ n * η :=
      ih (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc) (fun i ↦ hη i.castSucc)
    have hsplit : (∏ i : Fin n, a i.castSucc) * a (Fin.last n) -
          (∏ i : Fin n, b i.castSucc) * b (Fin.last n) =
        (∏ i : Fin n, a i.castSucc) * (a (Fin.last n) - b (Fin.last n)) +
          (∏ i : Fin n, a i.castSucc - ∏ i : Fin n, b i.castSucc) * b (Fin.last n) := by ring
    rw [hsplit]
    have hη_nn : 0 ≤ η := (abs_nonneg _).trans (hη (Fin.last n))
    have hpow_le : M ^ n ≤ M ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hM) n) hM
    have htri := abs_add_le
      ((∏ i : Fin n, a i.castSucc) * (a (Fin.last n) - b (Fin.last n)))
      ((∏ i : Fin n, a i.castSucc - ∏ i : Fin n, b i.castSucc) * b (Fin.last n))
    rw [abs_mul, abs_mul] at htri
    calc |(∏ i : Fin n, a i.castSucc) * (a (Fin.last n) - b (Fin.last n)) +
            (∏ i : Fin n, a i.castSucc - ∏ i : Fin n, b i.castSucc) * b (Fin.last n)|
        ≤ |∏ i : Fin n, a i.castSucc| * |a (Fin.last n) - b (Fin.last n)| +
            |∏ i : Fin n, a i.castSucc - ∏ i : Fin n, b i.castSucc| * |b (Fin.last n)| := htri
      _ ≤ M ^ n * η + ((n : ℝ) * M ^ n * η) * M := by
          gcongr
          · exact hη (Fin.last n)
          · exact hb (Fin.last n)
      _ = M ^ n * η + (n : ℝ) * M ^ (n + 1) * η := by rw [pow_succ]; ring
      _ ≤ M ^ (n + 1) * η + (n : ℝ) * M ^ (n + 1) * η := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * η := by push_cast; ring

private lemma prod_fin_mul_two {m : ℕ} (u : Fin (m * 2) → ℝ) :
    ∏ i : Fin (m * 2), u i = ∏ k : Fin m, (blockVec u k 0 * blockVec u k 1) := by
  rw [(Fintype.prod_equiv finProdFinEquiv (fun p ↦ u (finProdFinEquiv p)) u fun _ ↦ rfl).symm,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_two]
  rfl

/-- Uniform product approximation theorem for `prodTree D h` (`D ≥ 1`) on bounded hypercubes:
for every `R > 0`, `δ > 0`, there exists `h₀ > 0` such that for `0 < h < h₀` and `|u i| ≤ R`,
`|(prodTree D h)(u) - ∏ i, u i| ≤ δ`. -/
theorem prodTree_approx {D : ℕ} (hD : 1 ≤ D) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ h₀ > 0, ∀ (h : ℝ), 0 < h → h < h₀ → ∀ u : Fin (2 ^ D) → ℝ, (∀ i, |u i| ≤ R) →
      |(prodTree D h).realizeAt Real.tanh (inDim_prodTree D h) (outDim_prodTree D h) u 0 -
        ∏ i : Fin (2 ^ D), u i| ≤ δ := by
  have hmulConst : 0 < mulErrConst := mulErrConst_pos
  induction D generalizing R δ with
  | zero => omega
  | succ D ih =>
    cases D with
    | zero =>
      have hden_pos : 0 < 8 * mulErrConst * R ^ 3 := by positivity
      refine ⟨δ / (8 * mulErrConst * R ^ 3), div_pos hδ hden_pos, fun h hh hh0 u hu ↦ ?_⟩
      let u' : Fin (1 * 2) → ℝ := castVec (by decide : 1 * 2 = 2 ^ 1) u
      have hreal : (prodTree 1 h).realizeAt Real.tanh (inDim_prodTree 1 h)
            (outDim_prodTree 1 h) u 0 =
          (mulNet h).realizeAt Real.tanh (inDim_mulNet h) (outDim_mulNet h)
            (blockVec u' 0) 0 := by
        have hlhs : (prodTree 1 h).realizeAt Real.tanh (inDim_prodTree 1 h)
              (outDim_prodTree 1 h) u 0 =
            (prodTreeChain 1 h).realize Real.tanh u 0 := rfl
        rw [hlhs, prodTreeChain, ANNChain.realize_cast]
        have hcast : ∀ hm : (pairMulLayer 1 h).inDim = 2 ^ 1, castVec hm u = u' := fun hm ↦ by
          ext i; rfl
        rw [hcast]
        have h1 := realizeAt_pairMulLayer_apply 1 h u' 0
        have hrhs : (pairMulLayer 1 h).realizeAt Real.tanh (inDim_pairMulLayer 1 h)
              (by rw [outDim_pairMulLayer, Nat.mul_one]) u' 0 =
            (pairMulLayer 1 h).realize Real.tanh u' (Fin.cast (Nat.mul_one 1).symm 0) := rfl
        rw [hrhs] at h1
        have hcast_out : ∀ (hn : 1 = (pairMulLayer 1 h).outDim)
            (v : Fin (pairMulLayer 1 h).outDim → ℝ),
            (castVec hn v : Fin 1 → ℝ) 0 = v (Fin.cast (Nat.mul_one 1).symm 0) := fun hn v ↦ by
          rfl
        rw [hcast_out _ _]
        exact h1
      have hprod : ∏ i : Fin (2 ^ 1), u i = blockVec u' 0 0 * blockVec u' 0 1 := by
        rw [← Fintype.prod_equiv (finCongr (by decide : 1 * 2 = 2 ^ 1)) u' u fun i ↦ rfl]
        rw [prod_fin_mul_two u', Fintype.prod_unique, Fin.default_eq_zero]
      have hv_eq : blockVec u' 0 = ![blockVec u' 0 0, blockVec u' 0 1] := by
        ext i; fin_cases i <;> rfl
      rw [hreal, hprod, hv_eq]
      have hmul := abs_realize_mulNet_sub_mul_le hh (blockVec u' 0 0) (blockVec u' 0 1)
      have hb0 : |blockVec u' 0 0| ≤ R := hu _
      have hb1 : |blockVec u' 0 1| ≤ R := hu _
      have hsum : (|blockVec u' 0 0| + |blockVec u' 0 1|) ^ 3 ≤ (2 * R) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      calc |(mulNet h).realizeAt Real.tanh (inDim_mulNet h) (outDim_mulNet h)
              ![blockVec u' 0 0, blockVec u' 0 1] 0 - blockVec u' 0 0 * blockVec u' 0 1|
          ≤ mulErrConst * h * (|blockVec u' 0 0| + |blockVec u' 0 1|) ^ 3 := hmul
        _ ≤ mulErrConst * h * (2 * R) ^ 3 := by gcongr
        _ = (8 * mulErrConst * R ^ 3) * h := by ring
        _ ≤ (8 * mulErrConst * R ^ 3) * (δ / (8 * mulErrConst * R ^ 3)) := by gcongr
        _ = δ := mul_div_cancel₀ δ hden_pos.ne'
    | succ D' =>
      set R' : ℝ := R ^ 2 + 1
      have hR' : 0 < R' := by positivity
      have hR'_one : 1 ≤ R' := by linarith [sq_nonneg R]
      obtain ⟨h₁, hh₁, hih⟩ := ih (by omega) hR' (half_pos hδ)
      let ηFactor : ℝ := 8 * mulErrConst * R ^ 3
      let prodFactor : ℝ := ((2 ^ (D' + 1) : ℕ) : ℝ) * R' ^ (2 ^ (D' + 1)) * ηFactor
      have hη_pos : 0 < ηFactor := by positivity
      have hprod_pos : 0 < prodFactor := by positivity
      let h₀ : ℝ := min h₁ (min (1 / ηFactor) ((δ / 2) / prodFactor))
      refine ⟨h₀, lt_min hh₁ (lt_min (div_pos one_pos hη_pos) (div_pos (half_pos hδ) hprod_pos)),
        fun h hh hh0 u hu ↦ ?_⟩
      have hh_lt_1 : h < h₁ := lt_of_lt_of_le hh0 (min_le_left _ _)
      have hh_lt_2 : h < 1 / ηFactor :=
        lt_of_lt_of_le hh0 ((min_le_right _ _).trans (min_le_left _ _))
      have hh_lt_3 : h < (δ / 2) / prodFactor :=
        lt_of_lt_of_le hh0 ((min_le_right _ _).trans (min_le_right _ _))
      let m : ℕ := 2 ^ (D' + 1)
      have hm_eq : m * 2 = 2 ^ (D' + 2) := by simp [m]; ring
      let u' : Fin (m * 2) → ℝ := castVec hm_eq u
      let w : Fin m → ℝ := fun k ↦
        (pairMulLayer m h).realizeAt Real.tanh (inDim_pairMulLayer m h)
          (by rw [outDim_pairMulLayer, Nat.mul_one]) u' k
      let p : Fin m → ℝ := fun k ↦ blockVec u' k 0 * blockVec u' k 1
      have hstep : (prodTree (D' + 2) h).realizeAt Real.tanh (inDim_prodTree (D' + 2) h)
            (outDim_prodTree (D' + 2) h) u 0 =
          (prodTree (D' + 1) h).realizeAt Real.tanh (inDim_prodTree (D' + 1) h)
            (outDim_prodTree (D' + 1) h) w 0 := by
        have hlhs : (prodTree (D' + 2) h).realizeAt Real.tanh (inDim_prodTree (D' + 2) h)
              (outDim_prodTree (D' + 2) h) u 0 =
            (prodTreeChain (D' + 2) h).realize Real.tanh u 0 := rfl
        have hrhs : (prodTree (D' + 1) h).realizeAt Real.tanh (inDim_prodTree (D' + 1) h)
              (outDim_prodTree (D' + 1) h) w 0 =
            (prodTreeChain (D' + 1) h).realize Real.tanh w 0 := rfl
        rw [hlhs, hrhs, prodTreeChain, ANNChain.realize_comp, ANNChain.realize_cast]
        refine congrArg (fun v ↦ (prodTreeChain (D' + 1) h).realize Real.tanh v 0) ?_
        have hcast_u : ∀ hm : (pairMulLayer m h).inDim = 2 ^ (D' + 2),
            castVec hm u = u' := fun hm ↦ by ext i; rfl
        have hcast_out : ∀ (hn : m = (pairMulLayer m h).outDim)
            (v : Fin (pairMulLayer m h).outDim → ℝ),
            castVec hn v = fun k : Fin m ↦ v (k.cast (Nat.mul_one m).symm) := fun hn v ↦ by
          ext k; rfl
        rw [hcast_u _, hcast_out _ _]
        ext k
        rfl
      have hw_err : ∀ k : Fin m, |w k - p k| ≤ ηFactor * h := fun k ↦ by
        have hv_eq : blockVec u' k = ![blockVec u' k 0, blockVec u' k 1] := by
          ext i; fin_cases i <;> rfl
        have hmul : |w k - p k| ≤
            mulErrConst * h * (|blockVec u' k 0| + |blockVec u' k 1|) ^ 3 := by
          dsimp only [w, p]
          rw [realizeAt_pairMulLayer_apply, hv_eq]
          exact abs_realize_mulNet_sub_mul_le hh (blockVec u' k 0) (blockVec u' k 1)
        have hb0 : |blockVec u' k 0| ≤ R := hu _
        have hb1 : |blockVec u' k 1| ≤ R := hu _
        have hsum : (|blockVec u' k 0| + |blockVec u' k 1|) ^ 3 ≤ (2 * R) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        calc |w k - p k|
            ≤ mulErrConst * h * (2 * R) ^ 3 := hmul.trans (by gcongr)
          _ = ηFactor * h := by dsimp only [ηFactor]; ring
      have hw_eta_le_one : ηFactor * h ≤ 1 := by
        calc ηFactor * h ≤ ηFactor * (1 / ηFactor) := by gcongr
          _ = 1 := mul_div_cancel₀ 1 hη_pos.ne'
      have hp_bd : ∀ k : Fin m, |p k| ≤ R' := fun k ↦ by
        dsimp only [p, R']
        rw [abs_mul]
        have hsq : |blockVec u' k 0| * |blockVec u' k 1| ≤ R * R :=
          mul_le_mul (hu _) (hu _) (abs_nonneg _) hR.le
        linarith [show R * R = R ^ 2 by ring]
      have hw_bd : ∀ k : Fin m, |w k| ≤ R' := fun k ↦ by
        have hp_sq : |p k| ≤ R ^ 2 := by
          dsimp only [p]; rw [abs_mul]
          calc |blockVec u' k 0| * |blockVec u' k 1| ≤ R * R :=
                mul_le_mul (hu _) (hu _) (abs_nonneg _) hR.le
            _ = R ^ 2 := by ring
        calc |w k| = |(w k - p k) + p k| := by ring_nf
          _ ≤ |w k - p k| + |p k| := abs_add_le _ _
          _ ≤ ηFactor * h + R ^ 2 := add_le_add (hw_err k) hp_sq
          _ ≤ 1 + R ^ 2 := by linarith
          _ = R' := by ring
      have h1 : |(prodTree (D' + 1) h).realizeAt Real.tanh (inDim_prodTree (D' + 1) h)
            (outDim_prodTree (D' + 1) h) w 0 - ∏ k : Fin m, w k| ≤ δ / 2 :=
        hih h hh hh_lt_1 w hw_bd
      have h2 : |∏ k : Fin m, w k - ∏ k : Fin m, p k| ≤ δ / 2 := by
        have hprod_err := prod_sub_prod_le hR'_one hw_bd hp_bd hw_err
        calc |∏ k : Fin m, w k - ∏ k : Fin m, p k|
            ≤ (m : ℝ) * R' ^ m * (ηFactor * h) := hprod_err
          _ = prodFactor * h := by dsimp only [prodFactor, m]; ring
          _ ≤ prodFactor * ((δ / 2) / prodFactor) := by gcongr
          _ = δ / 2 := mul_div_cancel₀ (δ / 2) hprod_pos.ne'
      have hprod_eq : ∏ i : Fin (2 ^ (D' + 2)), u i = ∏ k : Fin m, p k := by
        rw [← Fintype.prod_equiv (finCongr hm_eq) u' u fun i ↦ rfl]
        exact prod_fin_mul_two u'
      rw [hstep, hprod_eq]
      calc |(prodTree (D' + 1) h).realizeAt Real.tanh (inDim_prodTree (D' + 1) h)
              (outDim_prodTree (D' + 1) h) w 0 - ∏ k : Fin m, p k|
          = |((prodTree (D' + 1) h).realizeAt Real.tanh (inDim_prodTree (D' + 1) h)
                (outDim_prodTree (D' + 1) h) w 0 - ∏ k : Fin m, w k) +
              (∏ k : Fin m, w k - ∏ k : Fin m, p k)| := by ring_nf
        _ ≤ |(prodTree (D' + 1) h).realizeAt Real.tanh (inDim_prodTree (D' + 1) h)
                (outDim_prodTree (D' + 1) h) w 0 - ∏ k : Fin m, w k| +
              |∏ k : Fin m, w k - ∏ k : Fin m, p k| := abs_add_le _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
        _ = δ := add_halves δ

end TanhSquaringAndProdTree

/-! ### 3. Legendre Root Splitting and Fixed-Architecture Polynomial Emulation -/

section LegendreEmulation

private lemma aeval_legendre_eq_prod_jacobiZero (l : ℕ) (x : ℝ) :
    Polynomial.aeval x (PaperLib.Polynomial.legendre l) =
      (Polynomial.jacobiPoly ℝ 0 0 l).leadingCoeff *
        ∏ k : Fin l, (x - Polynomial.jacobiZero 0 0 l k) := by
  rw [Polynomial.aeval_legendre_eq_eval_jacobiPoly]
  let P := Polynomial.jacobiPoly ℝ 0 0 l
  have hsplits : P.Splits := Polynomial.splits_jacobiPoly (by norm_num) (by norm_num) l
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots_jacobiPoly (by norm_num) (by norm_num) l
  have hcard : P.roots.toFinset.card = l :=
    Polynomial.card_roots_toFinset_jacobiPoly (by norm_num) (by norm_num) l
  have hinj : Function.Injective (Polynomial.jacobiZero 0 0 l) :=
    (Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) l).injective
  have himg : Finset.univ.image (Polynomial.jacobiZero 0 0 l) = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      exact Multiset.mem_toFinset.mpr
        (Polynomial.jacobiZero_mem_roots (by norm_num) (by norm_num) l k)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
  have hfac := hsplits.eq_prod_roots
  have hev := congrArg (Polynomial.eval x) hfac
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map, Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X] at hev
  rw [hev]
  congr 1
  have hroots : P.roots = (Finset.univ.image (Polynomial.jacobiZero 0 0 l)).val := by
    rw [himg]
    exact (Multiset.dedup_eq_self.mpr hnodup).symm
  rw [hroots]
  change ∏ r ∈ Finset.univ.image (Polynomial.jacobiZero 0 0 l), (x - r) = _
  exact Finset.prod_image fun a _ b _ hab ↦ hinj hab

private noncomputable def legLeadCoeff (d₀ : ℕ) (n : ℕ →₀ ℕ) : ℝ :=
  ∏ j : Fin d₀, Real.sqrt (2 * (n j : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 0 0 (n j)).leadingCoeff

private noncomputable def legFactorCoord {d₀ : ℕ} (n : ℕ →₀ ℕ)
    (t : Fin (∑ j : Fin d₀, n j)) : Fin d₀ :=
  (finSigmaFinEquiv.symm t).1

private noncomputable def legFactorRoot {d₀ : ℕ} (n : ℕ →₀ ℕ)
    (t : Fin (∑ j : Fin d₀, n j)) : ℝ :=
  Polynomial.jacobiZero 0 0 (n (finSigmaFinEquiv.symm t).1) (finSigmaFinEquiv.symm t).2

private lemma abs_legFactorRoot_lt_one {d₀ : ℕ} (n : ℕ →₀ ℕ)
    (t : Fin (∑ j : Fin d₀, n j)) : |legFactorRoot n t| < 1 := by
  have hmem : legFactorRoot n t ∈ Set.Ioo (-1 : ℝ) 1 :=
    Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num)
      (n (finSigmaFinEquiv.symm t).1) (finSigmaFinEquiv.symm t).2
  exact abs_lt.mpr hmem

private lemma tensorLegPoly_eq_lead_mul_prod {d₀ : ℕ} {n : ℕ →₀ ℕ}
    (hn : n.support ⊆ Finset.range d₀) (x : ℕ → ℝ) :
    tensorLegPoly n x =
      legLeadCoeff d₀ n *
        ∏ t : Fin (∑ j : Fin d₀, n j), (x (legFactorCoord n t : ℕ) - legFactorRoot n t) := by
  rw [tensorLegPoly_eq_prod_of_subset n hn, ← Fin.prod_univ_eq_prod_range]
  simp only [univLegPoly_def, aeval_legendre_eq_prod_jacobiZero, ← mul_assoc]
  rw [Finset.prod_mul_distrib, legLeadCoeff]
  congr 1
  rw [← Fintype.prod_sigma (fun p : Σ j : Fin d₀, Fin (n j) ↦
    x (p.1 : ℕ) - Polynomial.jacobiZero 0 0 (n p.1) p.2)]
  exact (Fintype.prod_equiv finSigmaFinEquiv.symm _ _ fun _ ↦ rfl).symm

private lemma sum_fin_eq_sum_support {d₀ : ℕ} {n : ℕ →₀ ℕ}
    (hn : n.support ⊆ Finset.range d₀) :
    ∑ j : Fin d₀, n j = ∑ j ∈ n.support, n j := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_subset hn fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj).symm

private noncomputable def legFactorLayer (d₀ D : ℕ) (n : ℕ →₀ ℕ) :
    NeuralNetwork.AffineLayer d₀ (2 ^ D) where
  weight := Matrix.of fun i j ↦
    if hi : (i : ℕ) < ∑ k : Fin d₀, n k then
      if j = legFactorCoord n ⟨i, hi⟩ then 1 else 0
    else 0
  bias := fun i ↦
    if hi : (i : ℕ) < ∑ k : Fin d₀, n k then -legFactorRoot n ⟨i, hi⟩ else 1

private lemma legFactorLayer_eval_of_lt {d₀ D : ℕ} {n : ℕ →₀ ℕ} (x : ℕ → ℝ)
    {i : Fin (2 ^ D)} (hi : (i : ℕ) < ∑ k : Fin d₀, n k) :
    (legFactorLayer d₀ D n).eval (truncCoords d₀ x) i =
      x (legFactorCoord n ⟨i, hi⟩ : ℕ) - legFactorRoot n ⟨i, hi⟩ := by
  simp only [legFactorLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    truncCoords_apply, hi, ↓reduceDIte]
  rw [Finset.sum_eq_single (legFactorCoord n ⟨i, hi⟩)]
  · simp [sub_eq_add_neg]
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma legFactorLayer_eval_of_ge {d₀ D : ℕ} {n : ℕ →₀ ℕ} (x : ℕ → ℝ)
    {i : Fin (2 ^ D)} (hi : ¬ (i : ℕ) < ∑ k : Fin d₀, n k) :
    (legFactorLayer d₀ D n).eval (truncCoords d₀ x) i = 1 := by
  simp [legFactorLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hi]

private lemma prod_legFactorLayer_eval {d₀ D : ℕ} {n : ℕ →₀ ℕ}
    (hs : ∑ j : Fin d₀, n j ≤ 2 ^ D) (x : ℕ → ℝ) :
    ∏ i : Fin (2 ^ D), (legFactorLayer d₀ D n).eval (truncCoords d₀ x) i =
      ∏ t : Fin (∑ j : Fin d₀, n j), (x (legFactorCoord n t : ℕ) - legFactorRoot n t) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin (2 ^ D) ↦ (i : ℕ) < ∑ j : Fin d₀, n j)]
  have hones : ∏ i ∈ Finset.univ.filter
      (fun i : Fin (2 ^ D) ↦ ¬ (i : ℕ) < ∑ j : Fin d₀, n j),
      (legFactorLayer d₀ D n).eval (truncCoords d₀ x) i = 1 :=
    Finset.prod_eq_one fun i hi ↦
      legFactorLayer_eval_of_ge x (Finset.mem_filter.mp hi).2
  rw [hones, mul_one]
  refine (Finset.prod_bij
    (fun (t : Fin (∑ j : Fin d₀, n j)) _ ↦ (⟨t.1, lt_of_lt_of_le t.2 hs⟩ : Fin (2 ^ D)))
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
    (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun t _ ↦ ?_).symm
  exact (legFactorLayer_eval_of_lt x (i := ⟨t.1, lt_of_lt_of_le t.2 hs⟩) t.2).symm

private lemma annDepth_clog_le {mΓ : ℕ} (hm : 2 ≤ mΓ) :
    ((Nat.clog 2 mΓ : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log (mΓ : ℝ) := by
  let D : ℕ := Nat.clog 2 mΓ
  change (D : ℝ) ≤ _
  have hDpos : 1 ≤ D := Nat.clog_pos (by decide) (by omega)
  have hpow_lt : 2 ^ (D - 1) < mΓ := by
    by_contra hle
    push Not at hle
    have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
    change D ≤ D - 1 at hclog
    omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le hDpos with hD1 | hD2
  · have hm2 : (2 : ℝ) ≤ mΓ := by exact_mod_cast hm
    have hlog_ge : Real.log 2 ≤ Real.log (mΓ : ℝ) := Real.log_le_log (by norm_num) hm2
    have h2 : (1 : ℝ) ≤ (2 / Real.log 2) * Real.log 2 := by
      rw [div_mul_cancel₀ _ hlog2_pos.ne']
      norm_num
    rw [← hD1, Nat.cast_one]
    exact h2.trans (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
  · have hDle : (D : ℝ) ≤ 2 * ((D - 1 : ℕ) : ℝ) := by
      have : D ≤ 2 * (D - 1) := by omega
      exact_mod_cast this
    have hpow_real : ((2 : ℝ) ^ (D - 1)) ≤ (mΓ : ℝ) := by exact_mod_cast hpow_lt.le
    have hlog_pow : ((D - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (mΓ : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by norm_num) (D - 1)) hpow_real
    have hdiv : ((D - 1 : ℕ) : ℝ) ≤ Real.log (mΓ : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog_pow
    calc (D : ℝ) ≤ 2 * ((D - 1 : ℕ) : ℝ) := hDle
      _ ≤ 2 * (Real.log (mΓ : ℝ) / Real.log 2) := by gcongr
      _ = (2 / Real.log 2) * Real.log (mΓ : ℝ) := by ring

private lemma realizeAt_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ)
    (a : ℝ → ℝ) (x : Fin n → ℝ) :
    (ANN.affineANN W B).realizeAt a (ANN.inDim_affineANN W B)
      (ANN.outDim_affineANN W B) x = W.mulVec x + B := by
  have heq : (ANN.affineANN W B).realizeAt a (ANN.inDim_affineANN W B)
      (ANN.outDim_affineANN W B) x = (ANN.affineANN W B).realize a x := rfl
  rw [heq]
  exact ANN.realize_affineANN W B a x

private lemma annRealizeScalar_affineANN {d₀ : ℕ} (W : Matrix (Fin 1) (Fin d₀) ℝ)
    (B : Fin 1 → ℝ) (x : ℕ → ℝ) :
    annRealizeScalar (ANN.affineANN W B) (ANN.inDim_affineANN W B)
      (ANN.outDim_affineANN W B) x =
      (∑ j : Fin d₀, W 0 j * x j) + B 0 := by
  rw [annRealizeScalar_def, realizeAt_affineANN, Pi.add_apply, Matrix.mulVec, dotProduct]
  simp [truncCoords_apply]

private noncomputable def prepProdTree {d₀ D : ℕ} (c : ℝ)
    (L : NeuralNetwork.AffineLayer d₀ (2 ^ D)) (h : ℝ) : NeuralNetwork.ANN :=
  (NeuralNetwork.ANN.scalarMul c (prodTree D h)).comp
    (NeuralNetwork.ANN.single L)
    (by rw [ANN.inDim_scalarMul, inDim_prodTree, ANN.outDim_single])

private lemma inDim_prepProdTree {d₀ D : ℕ} (c : ℝ)
    (L : NeuralNetwork.AffineLayer d₀ (2 ^ D)) (h : ℝ) :
    (prepProdTree c L h).inDim = d₀ := by
  rw [prepProdTree, ANN.inDim_comp, ANN.inDim_single]

private lemma outDim_prepProdTree {d₀ D : ℕ} (c : ℝ)
    (L : NeuralNetwork.AffineLayer d₀ (2 ^ D)) (h : ℝ) :
    (prepProdTree c L h).outDim = 1 := by
  rw [prepProdTree, ANN.outDim_comp, ANN.outDim_scalarMul, outDim_prodTree]

private lemma dims_prepProdTree {d₀ D : ℕ} (c : ℝ)
    (L : NeuralNetwork.AffineLayer d₀ (2 ^ D)) (h : ℝ) :
    (prepProdTree c L h).dims = d₀ :: (prodTree D 1).dims.tail := by
  rw [prepProdTree, ANN.dims_comp, ANN.dims_single, ANN.dims_scalarMul, dims_prodTree_eq D h]
  rfl

private lemma hasPosDims_prepProdTree {d₀ D : ℕ} (hd : 0 < d₀) (c : ℝ)
    (L : NeuralNetwork.AffineLayer d₀ (2 ^ D)) (h : ℝ) :
    (prepProdTree c L h).HasPosDims := by
  rw [prepProdTree]
  refine ANN.hasPosDims_comp _ ?_ ?_
  · rw [ANN.hasPosDims_scalarMul]
    exact hasPosDims_prodTree D h
  · rw [ANN.hasPosDims_single]
    exact ⟨hd, pow_pos (by decide) D⟩

private lemma annWidth_prepProdTree {d₀ D : ℕ} (hD : 1 ≤ D) (c : ℝ)
    (L : NeuralNetwork.AffineLayer d₀ (2 ^ D)) (h : ℝ) :
    annWidth (prepProdTree c L h) = 2 ^ (D + 1) := by
  rw [prepProdTree, annWidth_comp, annWidth_scalarMul, annWidth_single, Nat.max_zero,
    annWidth_prodTree hD h]

private lemma annDepth_prepProdTree {d₀ D : ℕ} (hD : 1 ≤ D) (c : ℝ)
    (L : NeuralNetwork.AffineLayer d₀ (2 ^ D)) (h : ℝ) :
    annDepth (prepProdTree c L h) = D := by
  rw [prepProdTree, annDepth_comp, annDepth_scalarMul, annDepth_single, add_zero,
    annDepth_prodTree hD h]

private lemma annRealizeScalar_prepProdTree {d₀ D : ℕ} (c : ℝ)
    (L : NeuralNetwork.AffineLayer d₀ (2 ^ D)) (h : ℝ) (x : ℕ → ℝ) :
    annRealizeScalar (prepProdTree c L h) (inDim_prepProdTree c L h)
      (outDim_prepProdTree c L h) x =
      c * (prodTree D h).realizeAt Real.tanh (inDim_prodTree D h)
        (outDim_prodTree D h) (L.eval (truncCoords d₀ x)) 0 := by
  rw [annRealizeScalar_def]
  let Φ₁ := NeuralNetwork.ANN.scalarMul c (prodTree D h)
  let Φ₂ := NeuralNetwork.ANN.single L
  have hconn : Φ₁.inDim = Φ₂.outDim := by
    rw [ANN.inDim_scalarMul, inDim_prodTree, ANN.outDim_single]
  have hcomp := ANN.realizeAt_comp Φ₁ Φ₂ hconn Real.tanh
    (ANN.inDim_single L) (ANN.outDim_single L)
    (inDim_prodTree D h) (outDim_prodTree D h) (truncCoords d₀ x)
  have hsingle : Φ₂.realizeAt Real.tanh (ANN.inDim_single L) (ANN.outDim_single L)
      (truncCoords d₀ x) = L.eval (truncCoords d₀ x) := rfl
  have hsmul := ANN.realizeAt_scalarMul c (prodTree D h) Real.tanh
    (inDim_prodTree D h) (outDim_prodTree D h) (L.eval (truncCoords d₀ x))
  have hΦ : (prepProdTree c L h).realizeAt Real.tanh (inDim_prepProdTree c L h)
      (outDim_prepProdTree c L h) (truncCoords d₀ x) =
      (Φ₁.comp Φ₂ hconn).realizeAt Real.tanh (ANN.inDim_single L)
        (outDim_prodTree D h) (truncCoords d₀ x) := rfl
  rw [hΦ, hcomp, hsingle, hsmul, Pi.smul_apply, smul_eq_mul]

/-- **Legendre Polynomial Emulation Lemma** (`arXiv_supplement_renamed.tex`, Supplement §A.5.1):
given coordinate bound `d₀ : ℕ` and multi-index set `Γ : Finset (ℕ →₀ ℕ)` supported inside
`Finset.range d₀`, letting `mΓ := Γ.sup (fun n ↦ ∑ j ∈ n.support, n j)`, there exists a fixed
`tanh` neural-network architecture `arch : List ℕ` (depending only on `d₀` and `mΓ`, independent
of `δ` and `ω`) with width at most `4 * mΓ` and depth at most `(2 / log 2) * max 0 (log mΓ)` (`0` if
`mΓ ≤ 1`), containing both the zero network `x ↦ 0` and, for any `δ > 0`, `ω ≥ 1`, and `n ∈ Γ`,
a network approximating `tensorLegPoly n` within `δ` uniformly on `hyperrectBox ω`. -/
theorem exists_tanh_ann_family_approx_tensorLegPoly (d₀ : ℕ) (Γ : Finset (ℕ →₀ ℕ))
    (hΓ : ∀ n ∈ Γ, n.support ⊆ Finset.range d₀) :
    let mΓ := Γ.sup (fun n ↦ ∑ j ∈ n.support, n j)
    ∃ arch : List ℕ,
      (∀ Φ : NeuralNetwork.ANN, Φ.dims = arch →
        Φ.inDim = d₀ ∧ Φ.outDim = 1 ∧ (0 < d₀ → Φ.HasPosDims) ∧
        annWidth Φ ≤ 4 * mΓ ∧
        (annDepth Φ : ℝ) ≤ (2 / Real.log 2) * max 0 (Real.log (mΓ : ℝ)) ∧
        (mΓ ≤ 1 → annDepth Φ = 0)) ∧
      (∃ Z : NeuralNetwork.ANN, ∃ (hin : Z.inDim = d₀) (hout : Z.outDim = 1),
        Z.dims = arch ∧ ∀ x : ℕ → ℝ, annRealizeScalar Z hin hout x = 0) ∧
      (∀ (δ : ℝ), 0 < δ → ∀ (ω : ℕ → ℝ), (∀ j, 1 ≤ ω j) →
        ∀ n ∈ Γ, ∃ N : NeuralNetwork.ANN, ∃ (hin : N.inDim = d₀) (hout : N.outDim = 1),
          N.dims = arch ∧
          ∀ x ∈ hyperrectBox ω, |annRealizeScalar N hin hout x - tensorLegPoly n x| ≤ δ) := by
  intro mΓ
  by_cases hm1 : mΓ ≤ 1
  · let Z : NeuralNetwork.ANN := ANN.affineANN (0 : Matrix (Fin 1) (Fin d₀) ℝ) 0
    refine ⟨Z.dims, fun Φ hΦ ↦ ?_,
      ⟨Z, ANN.inDim_affineANN _ _, ANN.outDim_affineANN _ _, rfl, fun x ↦ by
        rw [annRealizeScalar_affineANN]; simp⟩,
      fun δ hδ ω _ n hn ↦ ?_⟩
    · have hin : Φ.inDim = d₀ := (ANN.inDim_eq_of_dims_eq hΦ).trans (ANN.inDim_affineANN _ _)
      have hout : Φ.outDim = 1 := (ANN.outDim_eq_of_dims_eq hΦ).trans (ANN.outDim_affineANN _ _)
      have hpos : 0 < d₀ → Φ.HasPosDims := fun hd ↦ by
        rw [hasPosDims_eq_of_dims_eq hΦ]
        exact (ANN.hasPosDims_affineANN _ _).mpr ⟨hd, Nat.zero_lt_one⟩
      have hw : annWidth Φ ≤ 4 * mΓ := by
        rw [annWidth_eq_of_dims_eq hΦ]
        change annWidth (ANN.single _) ≤ _
        rw [annWidth_single]
        exact Nat.zero_le _
      have hd_zero : annDepth Φ = 0 := by
        rw [annDepth_eq_of_dims_eq hΦ]
        exact annDepth_single _
      have hd_le : (annDepth Φ : ℝ) ≤ (2 / Real.log 2) * max 0 (Real.log (mΓ : ℝ)) := by
        rw [hd_zero, Nat.cast_zero]
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        exact mul_nonneg (by positivity) (le_max_left 0 _)
      exact ⟨hin, hout, hpos, hw, hd_le, fun _ ↦ hd_zero⟩
    · have hsum_le : ∑ j ∈ n.support, n j ≤ 1 :=
        (Finset.le_sup (f := fun m ↦ ∑ j ∈ m.support, m j) hn).trans hm1
      by_cases hsupp : n.support = ∅
      · have hn0 : n = 0 := Finsupp.support_eq_empty.mp hsupp
        subst hn0
        let N : NeuralNetwork.ANN := ANN.affineANN (0 : Matrix (Fin 1) (Fin d₀) ℝ) (fun _ ↦ 1)
        refine ⟨N, ANN.inDim_affineANN _ _, ANN.outDim_affineANN _ _, rfl, fun x _ ↦ ?_⟩
        rw [annRealizeScalar_affineANN]
        simp [hδ.le]
      · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hsupp
        have hj₀_lt : j₀ < d₀ := Finset.mem_range.mp (hΓ n hn hj₀)
        have hnj₀_pos : 0 < n j₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₀)
        have hnj₀_le : n j₀ ≤ 1 :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀).trans hsum_le
        have hnj₀_eq : n j₀ = 1 := le_antisymm hnj₀_le hnj₀_pos
        have hother : ∀ j ∈ n.support, j = j₀ := fun j hj ↦ by
          by_contra hne
          have h2 : n j + n j₀ ≤ ∑ i ∈ n.support, n i := by
            have := Finset.sum_le_sum_of_subset (f := n)
              (show ({j, j₀} : Finset ℕ) ⊆ n.support from fun k hk ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl <;> assumption)
            rwa [Finset.sum_pair hne] at this
          have hnj_pos : 0 < n j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
          omega
        have hn_eq : n = Finsupp.single j₀ 1 := by
          ext j
          by_cases hj : j = j₀
          · subst hj; simp [hnj₀_eq]
          · have hnot : j ∉ n.support := fun hmem ↦ hj (hother j hmem)
            simp [Finsupp.notMem_support_iff.mp hnot, hj]
        let jFin : Fin d₀ := ⟨j₀, hj₀_lt⟩
        let W : Matrix (Fin 1) (Fin d₀) ℝ :=
          Matrix.of fun _ j ↦ if j = jFin then Real.sqrt 3 else 0
        let N : NeuralNetwork.ANN := ANN.affineANN W 0
        refine ⟨N, ANN.inDim_affineANN _ _, ANN.outDim_affineANN _ _, rfl, fun x _ ↦ ?_⟩
        have hNval : annRealizeScalar N (ANN.inDim_affineANN _ _) (ANN.outDim_affineANN _ _) x =
            Real.sqrt 3 * x j₀ := by
          rw [annRealizeScalar_affineANN]
          simp only [Pi.zero_apply, add_zero, W, Matrix.of_apply]
          rw [Finset.sum_eq_single jFin (fun j _ hj ↦ by simp [hj])
            (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
          simp [jFin]
        have hPval : tensorLegPoly n x = Real.sqrt 3 * x j₀ := by
          rw [hn_eq, tensorLegPoly_def]
          have hsp : (Finsupp.single j₀ 1 : ℕ →₀ ℕ).support = {j₀} := by ext i; simp
          rw [hsp, Finset.prod_singleton, Finsupp.single_eq_same, univLegPoly_one]
        rw [hNval, hPval, sub_self, abs_zero]
        exact hδ.le
  · have hm2 : 2 ≤ mΓ := by omega
    let D : ℕ := Nat.clog 2 mΓ
    have hD_pos : 1 ≤ D := Nat.clog_pos (by decide) (by omega)
    let L₀ : NeuralNetwork.AffineLayer d₀ (2 ^ D) := ⟨0, 0⟩
    let Z : NeuralNetwork.ANN := prepProdTree 0 L₀ 1
    refine ⟨Z.dims, fun Φ hΦ ↦ ?_,
      ⟨Z, inDim_prepProdTree 0 L₀ 1, outDim_prepProdTree 0 L₀ 1, rfl, fun x ↦ by
        rw [annRealizeScalar_prepProdTree, zero_mul]⟩,
      fun δ hδ ω hω n hn ↦ ?_⟩
    · have hin : Φ.inDim = d₀ := (ANN.inDim_eq_of_dims_eq hΦ).trans (inDim_prepProdTree 0 L₀ 1)
      have hout : Φ.outDim = 1 := (ANN.outDim_eq_of_dims_eq hΦ).trans (outDim_prepProdTree 0 L₀ 1)
      have hpos : 0 < d₀ → Φ.HasPosDims := fun hd ↦
        (hasPosDims_eq_of_dims_eq hΦ).mpr (hasPosDims_prepProdTree hd 0 L₀ 1)
      have hw_Z : annWidth Z = 2 ^ (D + 1) := annWidth_prepProdTree hD_pos 0 L₀ 1
      have hw : annWidth Φ ≤ 4 * mΓ := by
        rw [annWidth_eq_of_dims_eq hΦ, hw_Z]
        have hpow_lt : 2 ^ (D - 1) < mΓ := by
          by_contra hle
          push Not at hle
          have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
          change D ≤ D - 1 at hclog
          omega
        calc 2 ^ (D + 1) = 4 * 2 ^ (D - 1) := by
              rw [show D + 1 = 2 + (D - 1) by omega, pow_add]; norm_num
          _ ≤ 4 * mΓ := Nat.mul_le_mul_left 4 hpow_lt.le
      have hd_Z : annDepth Z = D := annDepth_prepProdTree hD_pos 0 L₀ 1
      have hd_le : (annDepth Φ : ℝ) ≤ (2 / Real.log 2) * max 0 (Real.log (mΓ : ℝ)) := by
        rw [annDepth_eq_of_dims_eq hΦ, hd_Z]
        have hm1_real : (1 : ℝ) ≤ mΓ := by exact_mod_cast (by omega : 1 ≤ mΓ)
        rw [max_eq_right (Real.log_nonneg hm1_real)]
        exact annDepth_clog_le hm2
      exact ⟨hin, hout, hpos, hw, hd_le, fun hle ↦ absurd hle (by omega)⟩
    · have hs_le : ∑ j : Fin d₀, n j ≤ 2 ^ D := by
        rw [sum_fin_eq_sum_support (hΓ n hn)]
        exact (Finset.le_sup (f := fun m ↦ ∑ j ∈ m.support, m j) hn).trans
          ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl)
      let c_n : ℝ := legLeadCoeff d₀ n
      let R : ℝ := 1 + ∑ j ∈ Finset.range d₀, ω j
      have hR : 0 < R := by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range d₀, ω j :=
          Finset.sum_nonneg fun j _ ↦ zero_le_one.trans (hω j)
        linarith
      let δ' : ℝ := δ / (|c_n| + 1)
      have hδ' : 0 < δ' := div_pos hδ (by positivity)
      obtain ⟨h₀, hh₀, happrox⟩ := prodTree_approx hD_pos hR hδ'
      let h : ℝ := h₀ / 2
      have hh : 0 < h := half_pos hh₀
      have hh_lt : h < h₀ := half_lt_self hh₀
      let L := legFactorLayer d₀ D n
      let N : NeuralNetwork.ANN := prepProdTree c_n L h
      have hN_dims : N.dims = Z.dims :=
        (dims_prepProdTree c_n L h).trans (dims_prepProdTree 0 L₀ 1).symm
      refine ⟨N, inDim_prepProdTree c_n L h, outDim_prepProdTree c_n L h, hN_dims,
        fun x hx ↦ ?_⟩
      let u : Fin (2 ^ D) → ℝ := L.eval (truncCoords d₀ x)
      have hu_bd : ∀ i : Fin (2 ^ D), |u i| ≤ R := fun i ↦ by
        by_cases hi : (i : ℕ) < ∑ k : Fin d₀, n k
        · rw [show u i = L.eval (truncCoords d₀ x) i from rfl, legFactorLayer_eval_of_lt x hi]
          let j : Fin d₀ := legFactorCoord n ⟨i, hi⟩
          have hj_mem : (j : ℕ) ∈ Finset.range d₀ := Finset.mem_range.mpr j.2
          have hωj : ω j ≤ ∑ k ∈ Finset.range d₀, ω k :=
            Finset.single_le_sum (fun k _ ↦ zero_le_one.trans (hω k)) hj_mem
          have hxj : |x j| ≤ ω j := hx j
          have hrt : |legFactorRoot n ⟨i, hi⟩| < 1 := abs_legFactorRoot_lt_one n ⟨i, hi⟩
          calc |x j - legFactorRoot n ⟨i, hi⟩|
              ≤ |x j| + |legFactorRoot n ⟨i, hi⟩| := abs_sub _ _
            _ ≤ ω j + 1 := by linarith
            _ ≤ R := by dsimp only [R]; linarith
        · rw [show u i = L.eval (truncCoords d₀ x) i from rfl, legFactorLayer_eval_of_ge x hi,
            abs_one]
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.range d₀, ω j :=
            Finset.sum_nonneg fun j _ ↦ zero_le_one.trans (hω j)
          dsimp only [R]; linarith
      have htree := happrox h hh hh_lt u hu_bd
      have hN_eval : annRealizeScalar N (inDim_prepProdTree c_n L h)
            (outDim_prepProdTree c_n L h) x =
          c_n * (prodTree D h).realizeAt Real.tanh (inDim_prodTree D h)
            (outDim_prodTree D h) u 0 :=
        annRealizeScalar_prepProdTree c_n L h x
      have hpoly_eval : tensorLegPoly n x = c_n * ∏ i : Fin (2 ^ D), u i := by
        rw [tensorLegPoly_eq_lead_mul_prod (hΓ n hn) x, prod_legFactorLayer_eval hs_le x]
      rw [hN_eval, hpoly_eval, ← mul_sub, abs_mul]
      calc |c_n| * |(prodTree D h).realizeAt Real.tanh (inDim_prodTree D h)
              (outDim_prodTree D h) u 0 - ∏ i : Fin (2 ^ D), u i|
          ≤ |c_n| * δ' := mul_le_mul_of_nonneg_left htree (abs_nonneg _)
        _ = (|c_n| / (|c_n| + 1)) * δ := by dsimp only [δ']; ring
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
              ((div_le_one (by positivity)).mpr (by linarith)) hδ.le
        _ = δ := one_mul δ

end LegendreEmulation

end

end Papers.arxiv_2609_36709
