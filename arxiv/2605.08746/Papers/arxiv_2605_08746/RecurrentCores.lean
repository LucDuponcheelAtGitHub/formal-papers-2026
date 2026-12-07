module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hazelden, Laura Driscoll, Eli
   Shlizerman, Eric Shea-Brown, "The Global Empirical NTK: Self-Referential Bias and
   Dimensionality of Gradient Descent Learning", arXiv:2605.08746 (v2),
   https://arxiv.org/abs/2605.08746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2605_08746.KroneckerCore
public import Papers.arxiv_2605_08746.Recurrent
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Nested MLP, Vanilla RNN, and GRU Weight-Site Cores and Parameter Freezing

This module formalizes the neural-architecture weight-site derivations, joint hidden-input
covariance, parameter-freezing decomposition, two-channel Loewner domination, Vanilla RNN exact
Kronecker core, and GRU lifted dynamics of `arXiv:2605.08746v2` under standard Lean axioms:

1. **Nested 2-Layer MLP**: `nestedMLP`, `nestedMLPBlockWeight`, `nestedMLPWeightSite`,
   `nestedMLPG_h`, `nestedMLPG_V`, `augmentedConstraint` equivalence, and $2 \times 2$ Gram formula.
2. **Joint Hidden-Input Weight-Site Matrix & Readout**: `recurrentMatrix`, `preHiddenTrajectory`,
   `jointWeightSiteMatrix`, `readoutWeightSiteMatrix`, Gram sums, and `kroneckerCoreCLM` additivity.
3. **Parameter Freezing & Two-Channel Domination**: `freezeRight`, `freezeLeft`, `twoChannelNTK`,
   Loewner bound by `concatChannelPropagator`, kernel filter, and universal rank bounds.
4. **Vanilla RNN Exact Kronecker Core & Parameter Freezing**: unconditional `stateJacobian`
   invertibility, exact single-core `globalNTK`, and `vanillaRNN_parameter_freezing`.
5. **GRU Lifted Dynamics, Two-Channel Core & Witness**: `gruStep`, `gruPhiStep`, equivalence,
   smoothness, two-channel NTK, rank bounds, and `gru_two_channel_vs_merged_core_witness`.

## Main declarations

- `Papers.arxiv_2605_08746.nestedMLP`, `Papers.arxiv_2605_08746.nestedMLPWeightSite`,
  `Papers.arxiv_2605_08746.augmentedConstraint_nestedMLP_eq_zero_iff`,
  `Papers.arxiv_2605_08746.nestedMLPWeightSite_mul_transpose`.
- `Papers.arxiv_2605_08746.recurrentMatrix`, `Papers.arxiv_2605_08746.preHiddenTrajectory`,
  `Papers.arxiv_2605_08746.jointWeightSiteMatrix`,
  `Papers.arxiv_2605_08746.kroneckerCoreCLM_jointWeightSiteMatrix`,
  `Papers.arxiv_2605_08746.readoutWeightSiteMatrix`.
- `Papers.arxiv_2605_08746.freezeRight`, `Papers.arxiv_2605_08746.freezeLeft`,
  `Papers.arxiv_2605_08746.globalNTK_withLp_prod`, `Papers.arxiv_2605_08746.twoChannelNTK`,
  `Papers.arxiv_2605_08746.inner_twoChannelNTK_le_concatChannel`,
  `Papers.arxiv_2605_08746.finrank_range_twoChannelNTK_le_fromCols`.
- `Papers.arxiv_2605_08746.vanillaRNNConstraint`,
  `Papers.arxiv_2605_08746.globalNTK_vanillaRNNConstraint_eq_kroneckerCore`,
  `Papers.arxiv_2605_08746.vanillaRNN_parameter_freezing`.
- `Papers.arxiv_2605_08746.gruStep`, `Papers.arxiv_2605_08746.gruPhiStep`,
  `Papers.arxiv_2605_08746.gruPhiStep_eq_gruStep`, `Papers.arxiv_2605_08746.gruConstraint`,
  `Papers.arxiv_2605_08746.globalNTK_gruConstraint_eq_twoChannelNTK`,
  `Papers.arxiv_2605_08746.gru_two_channel_vs_merged_core_witness`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2605.08746v2`),
Section 4.1, Appendix A.3.1, and Appendix A.5.1--A.5.2:
- Nested 2-layer MLP (`main_arxiv.tex:966-981`): `nestedMLP`, `nestedMLPBlockWeight`,
  `nestedMLPWeightSite`, `augmentedConstraint_nestedMLP_eq_zero_iff`,
  `nestedMLPWeightSite_mul_transpose`.
- `\label{subsec:core_rnn_example}`, `\label{subsec:rnncore}` (`main_arxiv.tex:420-453,1224-1261`):
  `jointWeightSiteMatrix`, `jointWeightSiteMatrix_gram_apply`, `readoutWeightSiteMatrix`,
  `kroneckerCoreCLM_jointWeightSiteMatrix`, `vanillaRNNConstraint`, `vanillaRNN_parameter_freezing`,
  `globalNTK_vanillaRNNConstraint_eq_kroneckerCore`, `twoChannelNTK`,
  `inner_twoChannelNTK_le_concatChannel`, `finrank_range_twoChannelNTK_le_fromCols`.
- `\label{subsec:grucorederive}`, `\label{eqn:weightsitegru}` (`main_arxiv.tex:1263-1323`):
  `gruStep`, `recurrentMatrix_gruStep_eq_hadamard`, `gruPhiStep`, `gruPhiStep_eq_gruStep`,
  `contDiff_gruPhiStep`, `gruConstraint`, `globalNTK_gruConstraint_eq_twoChannelNTK`,
  `inner_globalNTK_gruConstraint_le_concatChannel`, `finrank_range_globalNTK_gruConstraint_le_sum`,
  `finrank_range_globalNTK_gruConstraint_le_joint`, `gru_two_channel_vs_merged_core_witness`.

## Formalization Notes

In Section 4.1 (`\label{subsec:core_rnn_example}`, `main_arxiv.tex:432-444`) and Appendix A.5.2
(`\label{subsec:grucorederive}`, `main_arxiv.tex:1311-1323`), stacking separate recurrent and input
weights into $W = \mathrm{blockdiag}(W_{\mathrm{rec}}, W_{\mathrm{in}})$ writes the global NTK as a
single merged Kronecker core $(H_- H_-^\top + X X^\top) \otimes I_n$. In the Vanilla RNN, both
blocks sum into one channel $\mathbb{R}^{n_h}$ with no frozen blocks, so the single Kronecker core
holds with equality (`globalNTK_vanillaRNNConstraint_eq_kroneckerCore`). When $W_{\mathrm{rec}}$
and $W_{\mathrm{in}}$ feed distinct channels $(q, p)$ with $\mathcal{P}_q \ne \mathcal{P}_p$ — as
in the GRU, where $\tanh(p_\ell + r \odot q_\ell)$ scales $q_\ell$ by the reset gate $r$ while
leaving $p_\ell$ unscaled — the off-diagonal blocks of $\mathrm{blockdiag}(W, W_{\mathrm{in}})$ are
fixed at zero rather than trained. The exact global NTK is the two-channel sum
(`globalNTK_gruConstraint_eq_twoChannelNTK`), which is Loewner-dominated by the concatenated core
(`inner_globalNTK_gruConstraint_le_concatChannel`) and preserves all rank and kernel-filter
corollaries, while differing numerically (`gru_two_channel_vs_merged_core_witness` exhibits
$\frac{1}{4}\mathrm{id}$ versus $\frac{5}{16}\mathrm{id}$ at $n_x = n_t = n_h = n_{\mathrm{in}} =
1$, $h_0 = 0$, $x = 1$, $W = W_{\mathrm{in}} = 0$).
-/

@[expose] public section

namespace Papers.arxiv_2605_08746

open InnerProductSpace Matrix WithLp
open scoped BigOperators ContDiff Kronecker Matrix RealInnerProductSpace

/-! ### 1. Nested 2-Layer MLP Lifted Weight-Based Formulation -/

section NestedMLP

variable {n₀ n₁ n₂ : ℕ}

/-- Two-layer nested feedforward map $y = W_2 \sigma(W_1 x)$ in `EuclideanSpace ℝ (Fin n₂)`. -/
def nestedMLP (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (x : Fin n₀ → ℝ) : EuclideanSpace ℝ (Fin n₂) :=
  toLp 2 (W₂ *ᵥ fun i₁ ↦ σ ((W₁ *ᵥ x) i₁))

@[simp, grind =] theorem nestedMLP_apply (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (x : Fin n₀ → ℝ) (i₂ : Fin n₂) :
    nestedMLP σ W₁ W₂ x i₂ = (W₂ *ᵥ fun i₁ ↦ σ ((W₁ *ᵥ x) i₁)) i₂ := rfl

/-- Stacked block-diagonal weight matrix $\mathrm{blockdiag}(W_1, W_2)$ for the nested MLP. -/
def nestedMLPBlockWeight (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₀ ⊕ Fin n₁) ℝ :=
  Matrix.fromBlocks W₁ 0 0 W₂

/-- Explicit $2 \times (n_0 + n_1)$ weight-site matrix of the nested 2-layer MLP with row
`0 = (x, 0)` and row `1 = (0, σ(W₁ x))`. -/
def nestedMLPWeightSite (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (x : Fin n₀ → ℝ) :
    Matrix (Fin 2) (Fin n₀ ⊕ Fin n₁) ℝ :=
  Matrix.of fun r ↦ if r = 0 then Sum.elim x 0 else Sum.elim 0 (fun i₁ ↦ σ ((W₁ *ᵥ x) i₁))

@[simp, grind =] theorem nestedMLPWeightSite_zero_inl (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (x : Fin n₀ → ℝ) (j₀ : Fin n₀) : nestedMLPWeightSite σ W₁ x 0 (Sum.inl j₀) = x j₀ := rfl
@[simp, grind =] theorem nestedMLPWeightSite_zero_inr (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (x : Fin n₀ → ℝ) (i₁ : Fin n₁) : nestedMLPWeightSite σ W₁ x 0 (Sum.inr i₁) = 0 := rfl
@[simp, grind =] theorem nestedMLPWeightSite_one_inl (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (x : Fin n₀ → ℝ) (j₀ : Fin n₀) : nestedMLPWeightSite σ W₁ x 1 (Sum.inl j₀) = 0 := rfl
@[simp, grind =] theorem nestedMLPWeightSite_one_inr (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (x : Fin n₀ → ℝ) (i₁ : Fin n₁) :
    nestedMLPWeightSite σ W₁ x 1 (Sum.inr i₁) = σ ((W₁ *ᵥ x) i₁) := rfl

/-- State-block residual $\mathcal{G}_h(y, V, Q, x) := y - q_2$ with $q_2 = Q_{1, \mathrm{inr}}$. -/
def nestedMLPG_h : EuclideanSpace ℝ (Fin n₂) → Matrix (Fin 2) (Fin n₀ ⊕ Fin n₁) ℝ →
    Matrix (Fin 2) (Fin n₁ ⊕ Fin n₂) ℝ → (Fin n₀ → ℝ) → EuclideanSpace ℝ (Fin n₂) :=
  fun y _ Q _ ↦ y - toLp 2 (fun i₂ ↦ Q 1 (Sum.inr i₂))

/-- Weight-site residual $\mathcal{G}_V(y, V, Q, x)$ enforcing row `0 = (x, 0)` and row
`1 = (0, σ(Q 0 inl))` in the lifted 2-layer MLP. -/
def nestedMLPG_V (σ : ℝ → ℝ) : EuclideanSpace ℝ (Fin n₂) →
    Matrix (Fin 2) (Fin n₀ ⊕ Fin n₁) ℝ → Matrix (Fin 2) (Fin n₁ ⊕ Fin n₂) ℝ →
      (Fin n₀ → ℝ) → Matrix (Fin 2) (Fin n₀ ⊕ Fin n₁) ℝ :=
  fun _ V Q x ↦ V - Matrix.of fun r ↦
    if r = 0 then Sum.elim x 0 else Sum.elim 0 (fun i₁ ↦ σ (Q 0 (Sum.inl i₁)))

private theorem mul_nestedMLPBlockWeight_transpose_zero_inl
    (V : Matrix (Fin 2) (Fin n₀ ⊕ Fin n₁) ℝ) (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (i₁ : Fin n₁) :
    (V * (nestedMLPBlockWeight W₁ W₂)ᵀ) 0 (Sum.inl i₁) =
      (W₁ *ᵥ fun j₀ ↦ V 0 (Sum.inl j₀)) i₁ := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [nestedMLPBlockWeight, mulVec, dotProduct, mul_comm]
private theorem mul_nestedMLPBlockWeight_transpose_one_inr
    (V : Matrix (Fin 2) (Fin n₀ ⊕ Fin n₁) ℝ) (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (i₂ : Fin n₂) :
    (V * (nestedMLPBlockWeight W₁ W₂)ᵀ) 1 (Sum.inr i₂) =
      (W₂ *ᵥ fun i₁ ↦ V 1 (Sum.inr i₁)) i₂ := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [nestedMLPBlockWeight, mulVec, dotProduct, mul_comm]

/-- **Lifted 2-Layer MLP Equivalence**: `augmentedConstraint` vanishes if and only if
$V = \mathrm{nestedMLPWeightSite}\,\sigma\,W_1\,x$, $Q = V W^\top$, and $y = W_2 \sigma(W_1 x)$. -/
theorem augmentedConstraint_nestedMLP_eq_zero_iff (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (y : EuclideanSpace ℝ (Fin n₂)) (V : Matrix (Fin 2) (Fin n₀ ⊕ Fin n₁) ℝ)
    (Q : Matrix (Fin 2) (Fin n₁ ⊕ Fin n₂) ℝ) (x : Fin n₀ → ℝ) :
    augmentedConstraint nestedMLPG_h (nestedMLPG_V σ) (mkAugmentedState y V Q) x
        (nestedMLPBlockWeight W₁ W₂) = 0 ↔
      V = nestedMLPWeightSite σ W₁ x ∧
        Q = V * (nestedMLPBlockWeight W₁ W₂)ᵀ ∧ y = nestedMLP σ W₁ W₂ x := by
  rw [augmentedConstraint_eq_zero_iff]; refine ⟨fun ⟨hy, hV, hQ⟩ ↦ ?_, ?_⟩
  · have hV' := sub_eq_zero.mp hV
    have hV0 : ∀ j₀ : Fin n₀, V 0 (Sum.inl j₀) = x j₀ := fun j₀ ↦ by
      simpa using congr_fun (congr_fun hV' 0) (Sum.inl j₀)
    have hQ0 : ∀ i₁ : Fin n₁, Q 0 (Sum.inl i₁) = (W₁ *ᵥ x) i₁ := fun i₁ ↦ by
      rw [hQ, mul_nestedMLPBlockWeight_transpose_zero_inl, funext hV0]
    have hV_eq : V = nestedMLPWeightSite σ W₁ x := by
      ext r c; rw [hV']; fin_cases r <;> cases c <;> simp [nestedMLPWeightSite, hQ0]
    refine ⟨hV_eq, hQ, ?_⟩; rw [sub_eq_zero.mp hy, hQ, hV_eq]; ext i₂
    simpa [nestedMLP] using
      mul_nestedMLPBlockWeight_transpose_one_inr (nestedMLPWeightSite σ W₁ x) W₁ W₂ i₂
  · rintro ⟨rfl, rfl, rfl⟩; refine ⟨?_, ?_, rfl⟩
    · rw [nestedMLPG_h, sub_eq_zero]; ext i₂; simpa [nestedMLP] using
        (mul_nestedMLPBlockWeight_transpose_one_inr (nestedMLPWeightSite σ W₁ x) W₁ W₂ i₂).symm
    · rw [nestedMLPG_V, sub_eq_zero]; ext r c; fin_cases r <;> cases c <;>
        simp [nestedMLPWeightSite, mul_nestedMLPBlockWeight_transpose_zero_inl]

@[simp, grind =] theorem nestedMLPWeightSite_gram_zero_zero (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (x : Fin n₀ → ℝ) :
    (nestedMLPWeightSite σ W₁ x * (nestedMLPWeightSite σ W₁ x)ᵀ) 0 0 = ∑ j, (x j) ^ 2 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [sq]
@[simp, grind =] theorem nestedMLPWeightSite_gram_zero_one (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (x : Fin n₀ → ℝ) :
    (nestedMLPWeightSite σ W₁ x * (nestedMLPWeightSite σ W₁ x)ᵀ) 0 1 = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp
@[simp, grind =] theorem nestedMLPWeightSite_gram_one_zero (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (x : Fin n₀ → ℝ) :
    (nestedMLPWeightSite σ W₁ x * (nestedMLPWeightSite σ W₁ x)ᵀ) 1 0 = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp
@[simp, grind =] theorem nestedMLPWeightSite_gram_one_one (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (x : Fin n₀ → ℝ) :
    (nestedMLPWeightSite σ W₁ x * (nestedMLPWeightSite σ W₁ x)ᵀ) 1 1 =
      ∑ i₁, (σ ((W₁ *ᵥ x) i₁)) ^ 2 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [sq]

/-- Explicit $2 \times 2$ diagonal Gram formula for `nestedMLPWeightSite`. -/
theorem nestedMLPWeightSite_mul_transpose (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (x : Fin n₀ → ℝ) : nestedMLPWeightSite σ W₁ x * (nestedMLPWeightSite σ W₁ x)ᵀ =
      Matrix.diagonal fun r : Fin 2 ↦
        if r = 0 then ∑ j, (x j) ^ 2 else ∑ i₁, (σ ((W₁ *ᵥ x) i₁)) ^ 2 := by
  ext r s; fin_cases r <;> fin_cases s <;> simp

end NestedMLP

/-! ### 2. Joint Hidden-Input Weight-Site Matrix, Covariance, and Readout Extension -/

section JointWeightSite

variable {n_x n_t d n_h n_in : ℕ}

/-- Flatten $z \in \mathrm{RecurrentSpace}\,n_x\,n_t\,d$ into an $(n_x \times n_t) \times d$
activity matrix with row $(j, t)$ equal to $z_j(t)$. -/
def recurrentMatrix (z : RecurrentSpace n_x n_t d) : Matrix (Fin n_x × Fin n_t) (Fin d) ℝ :=
  Matrix.of fun jt i ↦ (z jt.1 jt.2).ofLp i

@[simp, grind =] theorem recurrentMatrix_apply (z : RecurrentSpace n_x n_t d)
    (jt : Fin n_x × Fin n_t) (i : Fin d) : recurrentMatrix z jt i = (z jt.1 jt.2).ofLp i := rfl

/-- Entries of `recurrentMatrix z * (recurrentMatrix w)ᵀ` equal slice inner products. -/
theorem recurrentMatrix_mul_transpose_apply (z w : RecurrentSpace n_x n_t d)
    (jt jt' : Fin n_x × Fin n_t) :
    (recurrentMatrix z * (recurrentMatrix w)ᵀ) jt jt' = ⟪z jt.1 jt.2, w jt'.1 jt'.2⟫ := by
  rw [Matrix.mul_apply, PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Pre-update hidden trajectory setting $t = 0$ to $h_{\mathrm{init}, j}$ and $t + 1$ to
$h_j(t)$. -/
def preHiddenTrajectory (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) : RecurrentSpace n_x n_t n_h :=
  RecurrentSpace.ofFn fun j t ↦ if ht : 0 < t.val then h j ⟨t.val - 1, by omega⟩ else hInit j

@[simp, grind =] theorem preHiddenTrajectory_apply (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (j : Fin n_x) (t : Fin n_t) :
    preHiddenTrajectory hInit h j t =
      if ht : 0 < t.val then h j ⟨t.val - 1, by omega⟩ else hInit j := rfl
@[grind =] theorem preHiddenTrajectory_apply_succ
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (j : Fin n_x) (t : ℕ) (ht : t + 1 < n_t) :
    preHiddenTrajectory hInit h j ⟨t + 1, ht⟩ = h j ⟨t, Nat.lt_of_succ_lt ht⟩ := by
  simp [preHiddenTrajectory_apply]

/-- Zero initialization reduces `preHiddenTrajectory` to `timeShiftDown`. -/
@[simp, grind =] theorem preHiddenTrajectory_zero (h : RecurrentSpace n_x n_t n_h) :
    preHiddenTrajectory 0 h = timeShiftDown n_x n_t n_h h :=
  RecurrentSpace.ext fun j t ↦ by simp [preHiddenTrajectory_apply, timeShiftDown_apply]

/-- Affine decomposition `preHiddenTrajectory hInit h = preHiddenTrajectory hInit 0 +
timeShiftDown h`. -/
theorem preHiddenTrajectory_eq_add_timeShiftDown (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) :
    preHiddenTrajectory hInit h = preHiddenTrajectory hInit 0 + timeShiftDown n_x n_t n_h h :=
  RecurrentSpace.ext fun j t ↦ by
    rw [PiLp.add_apply, PiLp.add_apply, preHiddenTrajectory_apply, preHiddenTrajectory_apply,
      timeShiftDown_apply]; split_ifs <;> simp

/-- Joint hidden-input weight-site matrix $V = \mathrm{cat}(H_-, X)$ formed via `fromCols`. -/
def jointWeightSiteMatrix (hPrev : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) :
    Matrix (Fin n_x × Fin n_t) (Fin n_h ⊕ Fin n_in) ℝ :=
  Matrix.fromCols (recurrentMatrix hPrev) (recurrentMatrix x)
theorem jointWeightSiteMatrix_def (hPrev : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) : jointWeightSiteMatrix hPrev x =
      Matrix.fromCols (recurrentMatrix hPrev) (recurrentMatrix x) := rfl

/-- Gram sum identity $V V^\top = H_- H_-^\top + X X^\top$. -/
theorem jointWeightSiteMatrix_mul_transpose (hPrev : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) :
    jointWeightSiteMatrix hPrev x * (jointWeightSiteMatrix hPrev x)ᵀ =
      recurrentMatrix hPrev * (recurrentMatrix hPrev)ᵀ +
        recurrentMatrix x * (recurrentMatrix x)ᵀ := by
  rw [jointWeightSiteMatrix_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]

/-- Uncentered joint hidden-input covariance entry formula. -/
theorem jointWeightSiteMatrix_gram_apply (hPrev : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (j j' : Fin n_x) (t t' : Fin n_t) :
    (jointWeightSiteMatrix hPrev x * (jointWeightSiteMatrix hPrev x)ᵀ) (j, t) (j', t') =
      ⟪hPrev j t, hPrev j' t'⟫ + ⟪x j t, x j' t'⟫ := by
  rw [jointWeightSiteMatrix_mul_transpose, Matrix.add_apply,
    recurrentMatrix_mul_transpose_apply, recurrentMatrix_mul_transpose_apply]

/-- Additivity of `kroneckerCoreCLM` on `jointWeightSiteMatrix`. -/
theorem kroneckerCoreCLM_jointWeightSiteMatrix {ν : Type*} [Fintype ν]
    (hPrev : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) :
    kroneckerCoreCLM (ν := ν) (jointWeightSiteMatrix hPrev x) =
      kroneckerCoreCLM (recurrentMatrix hPrev) + kroneckerCoreCLM (recurrentMatrix x) := by
  ext Z jt a; simp only [add_apply, Matrix.add_apply, kroneckerCoreCLM_apply,
    jointWeightSiteMatrix_mul_transpose, Matrix.add_mul]

/-- Readout-extended weight-site matrix $V_{\mathrm{readout}} = \mathrm{cat}(H_-, X, H)$. -/
def readoutWeightSiteMatrix (hPrev : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in)
    (h : RecurrentSpace n_x n_t n_h) :
    Matrix (Fin n_x × Fin n_t) ((Fin n_h ⊕ Fin n_in) ⊕ Fin n_h) ℝ :=
  Matrix.fromCols (jointWeightSiteMatrix hPrev x) (recurrentMatrix h)

/-- Gram decomposition $V_{\mathrm{readout}} V_{\mathrm{readout}}^\top =
H_- H_-^\top + X X^\top + H H^\top$. -/
theorem readoutWeightSiteMatrix_mul_transpose (hPrev : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (h : RecurrentSpace n_x n_t n_h) :
    readoutWeightSiteMatrix hPrev x h * (readoutWeightSiteMatrix hPrev x h)ᵀ =
      recurrentMatrix hPrev * (recurrentMatrix hPrev)ᵀ +
        recurrentMatrix x * (recurrentMatrix x)ᵀ + recurrentMatrix h * (recurrentMatrix h)ᵀ := by
  rw [readoutWeightSiteMatrix, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    jointWeightSiteMatrix_mul_transpose]

/-- Entrywise covariance formula for `readoutWeightSiteMatrix`. -/
theorem readoutWeightSiteMatrix_gram_apply (hPrev : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (h : RecurrentSpace n_x n_t n_h)
    (j j' : Fin n_x) (t t' : Fin n_t) :
    (readoutWeightSiteMatrix hPrev x h * (readoutWeightSiteMatrix hPrev x h)ᵀ) (j, t) (j', t') =
      ⟪hPrev j t, hPrev j' t'⟫ + ⟪x j t, x j' t'⟫ + ⟪h j t, h j' t'⟫ := by
  rw [readoutWeightSiteMatrix_mul_transpose, Matrix.add_apply, Matrix.add_apply,
    recurrentMatrix_mul_transpose_apply, recurrentMatrix_mul_transpose_apply,
    recurrentMatrix_mul_transpose_apply]

/-- Additivity of `kroneckerCoreCLM` on `readoutWeightSiteMatrix`. -/
theorem kroneckerCoreCLM_readoutWeightSiteMatrix {ν : Type*} [Fintype ν]
    (hPrev : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in)
    (h : RecurrentSpace n_x n_t n_h) :
    kroneckerCoreCLM (ν := ν) (readoutWeightSiteMatrix hPrev x h) =
      kroneckerCoreCLM (recurrentMatrix hPrev) + kroneckerCoreCLM (recurrentMatrix x) +
        kroneckerCoreCLM (recurrentMatrix h) := by
  ext Z jt a; simp only [add_apply, Matrix.add_apply, kroneckerCoreCLM_apply,
    readoutWeightSiteMatrix_mul_transpose, Matrix.add_mul]

end JointWeightSite

/-! ### 3. Parameter Freezing and Two-Block Separate-Channel Loewner Domination -/

section ParameterFreezing

/-- Freeze the right parameter block $\theta_2 \in P_2$, training only $\theta_1 \in P_1$. -/
def freezeRight {S X P₁ P₂ : Type*} (F : S → X → WithLp 2 (P₁ × P₂) → S) (θ₂ : P₂)
    (h : S) (x : X) (θ₁ : P₁) : S := F h x (toLp 2 (θ₁, θ₂))

/-- Freeze the left parameter block $\theta_1 \in P_1$, training only $\theta_2 \in P_2$. -/
def freezeLeft {S X P₁ P₂ : Type*} (F : S → X → WithLp 2 (P₁ × P₂) → S) (θ₁ : P₁)
    (h : S) (x : X) (θ₂ : P₂) : S := F h x (toLp 2 (θ₁, θ₂))

section FreezeNormed
variable {S X P₁ P₂ : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

@[simp, grind =] theorem stateJacobian_freezeRight (F : S → X → WithLp 2 (P₁ × P₂) → S)
    (h : S) (x : X) (θ₁ : P₁) (θ₂ : P₂) :
    stateJacobian (freezeRight F θ₂) h x θ₁ = stateJacobian F h x (toLp 2 (θ₁, θ₂)) := rfl
@[simp, grind =] theorem propagator_freezeRight (F : S → X → WithLp 2 (P₁ × P₂) → S)
    (h : S) (x : X) (θ₁ : P₁) (θ₂ : P₂) :
    propagator (freezeRight F θ₂) h x θ₁ = propagator F h x (toLp 2 (θ₁, θ₂)) := rfl
@[simp, grind =] theorem stateJacobian_freezeLeft (F : S → X → WithLp 2 (P₁ × P₂) → S)
    (h : S) (x : X) (θ₁ : P₁) (θ₂ : P₂) :
    stateJacobian (freezeLeft F θ₁) h x θ₂ = stateJacobian F h x (toLp 2 (θ₁, θ₂)) := rfl
@[simp, grind =] theorem propagator_freezeLeft (F : S → X → WithLp 2 (P₁ × P₂) → S)
    (h : S) (x : X) (θ₁ : P₁) (θ₂ : P₂) :
    propagator (freezeLeft F θ₁) h x θ₂ = propagator F h x (toLp 2 (θ₁, θ₂)) := rfl

/-- Decomposition of `paramJacobian` on `WithLp 2 (P₁ × P₂)` into frozen-block partials. -/
theorem paramJacobian_withLp_prod [NormedAddCommGroup P₁] [NormedSpace ℝ P₁]
    [NormedAddCommGroup P₂] [NormedSpace ℝ P₂] {F : S → X → WithLp 2 (P₁ × P₂) → S}
    {h : S} {x : X} {θ₁ : P₁} {θ₂ : P₂}
    (hDiff : DifferentiableAt ℝ (fun θ ↦ F h x θ) (toLp 2 (θ₁, θ₂))) :
    paramJacobian F h x (toLp 2 (θ₁, θ₂)) =
      (paramJacobian (freezeRight F θ₂) h x θ₁).comp (WithLp.fstL 2 ℝ P₁ P₂) +
        (paramJacobian (freezeLeft F θ₁) h x θ₂).comp (WithLp.sndL 2 ℝ P₁ P₂) := by
  let θ₀ : WithLp 2 (P₁ × P₂) := toLp 2 (θ₁, θ₂)
  have hi₁ : HasFDerivAt (fun p₁ : P₁ ↦ toLp 2 (p₁, θ₂)) (WithLp.inlL 2 ℝ P₁ P₂) θ₁ := by
    rw [show (fun p₁ : P₁ ↦ toLp 2 (p₁, θ₂)) =
        fun p₁ ↦ WithLp.inlL 2 ℝ P₁ P₂ p₁ + WithLp.inrL 2 ℝ P₁ P₂ θ₂ by
      ext p₁; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)]
    exact (WithLp.inlL 2 ℝ P₁ P₂).hasFDerivAt.add_const _
  have hi₂ : HasFDerivAt (fun p₂ : P₂ ↦ toLp 2 (θ₁, p₂)) (WithLp.inrL 2 ℝ P₁ P₂) θ₂ := by
    rw [show (fun p₂ : P₂ ↦ toLp 2 (θ₁, p₂)) =
        fun p₂ ↦ WithLp.inlL 2 ℝ P₁ P₂ θ₁ + WithLp.inrL 2 ℝ P₁ P₂ p₂ by
      ext p₂; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)]
    exact (WithLp.inrL 2 ℝ P₁ P₂).hasFDerivAt.const_add _
  have hp₁ : (fderiv ℝ (fun θ ↦ F h x θ) θ₀).comp (WithLp.inlL 2 ℝ P₁ P₂) =
      paramJacobian (freezeRight F θ₂) h x θ₁ := by
    rw [paramJacobian_def]; exact ((hDiff.hasFDerivAt.comp θ₁ hi₁).fderiv).symm
  have hp₂ : (fderiv ℝ (fun θ ↦ F h x θ) θ₀).comp (WithLp.inrL 2 ℝ P₁ P₂) =
      paramJacobian (freezeLeft F θ₁) h x θ₂ := by
    rw [paramJacobian_def]; exact ((hDiff.hasFDerivAt.comp θ₂ hi₂).fderiv).symm
  have hpart : (WithLp.inlL 2 ℝ P₁ P₂).comp (WithLp.fstL 2 ℝ P₁ P₂) +
      (WithLp.inrL 2 ℝ P₁ P₂).comp (WithLp.sndL 2 ℝ P₁ P₂) =
      ContinuousLinearMap.id ℝ (WithLp 2 (P₁ × P₂)) := by
    ext p; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  rw [paramJacobian_def, ← (fderiv ℝ (fun θ ↦ F h x θ) θ₀).comp_id, ← hpart,
    ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc, hp₁, hp₂]

end FreezeNormed

section FreezeHilbert
variable {S X P₁ P₂ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup P₁] [InnerProductSpace ℝ P₁] [CompleteSpace P₁]
  [NormedAddCommGroup P₂] [InnerProductSpace ℝ P₂] [CompleteSpace P₂]

/-- Additivity of `paramKernel` across orthogonal $\ell^2$ parameter blocks. -/
theorem paramKernel_withLp_prod {F : S → X → WithLp 2 (P₁ × P₂) → S} {h : S} {x : X}
    {θ₁ : P₁} {θ₂ : P₂} (hDiff : DifferentiableAt ℝ (fun θ ↦ F h x θ) (toLp 2 (θ₁, θ₂))) :
    paramKernel F h x (toLp 2 (θ₁, θ₂)) =
      paramKernel (freezeRight F θ₂) h x θ₁ + paramKernel (freezeLeft F θ₁) h x θ₂ := by
  rw [paramKernel_def, paramJacobian_withLp_prod hDiff, map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, WithLp.adjoint_fstL, WithLp.adjoint_sndL]
  ext u; simp [paramKernel_apply]

/-- Additivity of `globalNTK` across orthogonal $\ell^2$ parameter blocks. -/
theorem globalNTK_withLp_prod {F : S → X → WithLp 2 (P₁ × P₂) → S} {h : S} {x : X}
    {θ₁ : P₁} {θ₂ : P₂} (hDiff : DifferentiableAt ℝ (fun θ ↦ F h x θ) (toLp 2 (θ₁, θ₂))) :
    globalNTK F h x (toLp 2 (θ₁, θ₂)) =
      globalNTK (freezeRight F θ₂) h x θ₁ + globalNTK (freezeLeft F θ₁) h x θ₂ := by
  rw [globalNTK_def, paramKernel_withLp_prod hDiff]; ext u; simp [globalNTK_apply]

end FreezeHilbert

/-- Frobenius linear isometry identifying `WithLp 2 (Matrix ν μ₁ ℝ × Matrix ν μ₂ ℝ)` with
`Matrix ν (μ₁ ⊕ μ₂) ℝ` via `Matrix.fromCols`. -/
noncomputable def fromColsLinearIsometry {ν μ₁ μ₂ : Type*} [Fintype ν] [Fintype μ₁] [Fintype μ₂] :
    WithLp 2 (Matrix ν μ₁ ℝ × Matrix ν μ₂ ℝ) ≃ₗᵢ[ℝ] Matrix ν (μ₁ ⊕ μ₂) ℝ where
  toFun p := Matrix.fromCols p.fst p.snd
  invFun M := toLp 2 (M.toCols₁, M.toCols₂)
  map_add' _ _ := by ext _ c; cases c <;> rfl
  map_smul' _ _ := by ext _ c; cases c <;> rfl
  left_inv _ := WithLp.ofLp_injective 2 <|
    Prod.ext (Matrix.toCols₁_fromCols _ _) (Matrix.toCols₂_fromCols _ _)
  right_inv := Matrix.fromCols_toCols
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
      frobenius_norm_sq_eq_sum_sq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_sum_type]; rfl

@[simp, grind =] theorem fromColsLinearIsometry_apply {ν μ₁ μ₂ : Type*}
    [Fintype ν] [Fintype μ₁] [Fintype μ₂] (p : WithLp 2 (Matrix ν μ₁ ℝ × Matrix ν μ₂ ℝ)) :
    fromColsLinearIsometry p = Matrix.fromCols p.fst p.snd := rfl

end ParameterFreezing

section ConcatPropagator

variable {S κ ν₁ ν₂ : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [Fintype κ] [Fintype ν₁] [Fintype ν₂]

/-- Concatenated two-channel propagator $\mathcal{P}_{\mathrm{cat}}(Z) =
\mathcal{P}_1(Z_{\cdot, \mathrm{inl}}) + \mathcal{P}_2(Z_{\cdot, \mathrm{inr}})$. -/
noncomputable def concatChannelPropagator
    (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) : Matrix κ (ν₁ ⊕ ν₂) ℝ →L[ℝ] S :=
  LinearMap.mkContinuous
    { toFun := fun Z ↦ P₁ (Z.submatrix id Sum.inl) + P₂ (Z.submatrix id Sum.inr)
      map_add' := fun A B ↦ by
        change P₁ (A.submatrix id Sum.inl + B.submatrix id Sum.inl) +
          P₂ (A.submatrix id Sum.inr + B.submatrix id Sum.inr) = _
        rw [map_add, map_add]; abel_nf
      map_smul' := fun c A ↦ by
        change P₁ (c • A.submatrix id Sum.inl) + P₂ (c • A.submatrix id Sum.inr) = _
        rw [map_smul, map_smul, RingHom.id_apply, smul_add] }
    (‖P₁‖ + ‖P₂‖) fun Z ↦ by
      have h₁ : ‖Z.submatrix id Sum.inl‖ ≤ ‖Z‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
          exact Finset.sum_le_sum fun _ _ ↦ by
            rw [Fintype.sum_sum_type]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h₂ : ‖Z.submatrix id Sum.inr‖ ≤ ‖Z‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
          exact Finset.sum_le_sum fun _ _ ↦ by
            rw [Fintype.sum_sum_type]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      calc ‖P₁ (Z.submatrix id Sum.inl) + P₂ (Z.submatrix id Sum.inr)‖
          ≤ ‖P₁‖ * ‖Z.submatrix id Sum.inl‖ + ‖P₂‖ * ‖Z.submatrix id Sum.inr‖ :=
            (norm_add_le _ _).trans (add_le_add (P₁.le_opNorm _) (P₂.le_opNorm _))
        _ ≤ (‖P₁‖ + ‖P₂‖) * ‖Z‖ := by
            rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
              (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))

@[simp, grind =] theorem concatChannelPropagator_apply
    (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (Z : Matrix κ (ν₁ ⊕ ν₂) ℝ) :
    concatChannelPropagator P₁ P₂ Z = P₁ (Z.submatrix id Sum.inl) + P₂ (Z.submatrix id Sum.inr) :=
  rfl

end ConcatPropagator

section TwoChannelDomination

variable {S κ μ₁ ν₁ μ₂ ν₂ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [Fintype κ] [Fintype μ₁] [Fintype ν₁] [Fintype μ₂] [Fintype ν₂]

private theorem globalNTK_of_propagator_comp_paramJacobian {X : Type*}
    {F : S → X → Matrix ν₁ μ₁ ℝ → S} {h : S} {x : X} {W : Matrix ν₁ μ₁ ℝ}
    {P_core : Matrix κ ν₁ ℝ →L[ℝ] S} {V : Matrix κ μ₁ ℝ}
    (hCh : (propagator F h x W).comp (paramJacobian F h x W) = P_core.comp (weightActionCLM V)) :
    globalNTK F h x W =
      P_core.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_core)) := by
  have hadj := congr_arg ContinuousLinearMap.adjoint hCh
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at hadj
  rw [show globalNTK F h x W = ((propagator F h x W).comp (paramJacobian F h x W)).comp
      ((ContinuousLinearMap.adjoint (paramJacobian F h x W)).comp
        (ContinuousLinearMap.adjoint (propagator F h x W))) by
      ext u; simp [globalNTK_apply, paramKernel_apply],
    hCh, hadj, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (weightActionCLM V), weightActionCLM_comp_adjoint]

/-- Two-channel Global NTK operator $\mathcal{P}_1 (V_1 V_1^\top \otimes I_{\nu_1}) \mathcal{P}_1^*
+ \mathcal{P}_2 (V_2 V_2^\top \otimes I_{\nu_2}) \mathcal{P}_2^*$. -/
noncomputable def twoChannelNTK (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (V₁ : Matrix κ μ₁ ℝ)
    (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (V₂ : Matrix κ μ₂ ℝ) : S →L[ℝ] S :=
  P₁.comp ((kroneckerCoreCLM V₁).comp (ContinuousLinearMap.adjoint P₁)) +
    P₂.comp ((kroneckerCoreCLM V₂).comp (ContinuousLinearMap.adjoint P₂))

theorem twoChannelNTK_def (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (V₁ : Matrix κ μ₁ ℝ)
    (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (V₂ : Matrix κ μ₂ ℝ) : twoChannelNTK P₁ V₁ P₂ V₂ =
    P₁.comp ((kroneckerCoreCLM V₁).comp (ContinuousLinearMap.adjoint P₁)) +
      P₂.comp ((kroneckerCoreCLM V₂).comp (ContinuousLinearMap.adjoint P₂)) := rfl

/-- Exact two-channel decomposition of `globalNTK` on a product matrix parameter space. -/
theorem globalNTK_eq_twoChannelNTK {X : Type*}
    {F : S → X → WithLp 2 (Matrix ν₁ μ₁ ℝ × Matrix ν₂ μ₂ ℝ) → S} {h : S} {x : X}
    {W₁ : Matrix ν₁ μ₁ ℝ} {W₂ : Matrix ν₂ μ₂ ℝ} {P₁ : Matrix κ ν₁ ℝ →L[ℝ] S} {V₁ : Matrix κ μ₁ ℝ}
    {P₂ : Matrix κ ν₂ ℝ →L[ℝ] S} {V₂ : Matrix κ μ₂ ℝ}
    (hDiff : DifferentiableAt ℝ (fun θ ↦ F h x θ) (toLp 2 (W₁, W₂)))
    (hCh₁ : (propagator F h x (toLp 2 (W₁, W₂))).comp
      (paramJacobian (freezeRight F W₂) h x W₁) = P₁.comp (weightActionCLM V₁))
    (hCh₂ : (propagator F h x (toLp 2 (W₁, W₂))).comp
      (paramJacobian (freezeLeft F W₁) h x W₂) = P₂.comp (weightActionCLM V₂)) :
    globalNTK F h x (toLp 2 (W₁, W₂)) = twoChannelNTK P₁ V₁ P₂ V₂ := by
  rw [globalNTK_withLp_prod hDiff, globalNTK_of_propagator_comp_paramJacobian hCh₁,
    globalNTK_of_propagator_comp_paramJacobian hCh₂, twoChannelNTK_def]

/-- Adjoint of `concatChannelPropagator P₁ P₂`: $\mathcal{P}_{\mathrm{cat}}^*(e) =
\mathrm{fromCols}(\mathcal{P}_1^* e, \mathcal{P}_2^* e)$. -/
@[simp, grind =] theorem adjoint_concatChannelPropagator_apply (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S)
    (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (e : S) :
    ContinuousLinearMap.adjoint (concatChannelPropagator P₁ P₂) e =
      Matrix.fromCols (ContinuousLinearMap.adjoint P₁ e) (ContinuousLinearMap.adjoint P₂ e) := by
  refine ext_inner_left ℝ fun Z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, concatChannelPropagator_apply, inner_add_left,
    ← ContinuousLinearMap.adjoint_inner_right P₁, ← ContinuousLinearMap.adjoint_inner_right P₂,
    frobenius_inner_apply, frobenius_inner_apply, frobenius_inner_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_sum_type]; rfl

/-- The concatenated Kronecker-core sandwich equals the merged core summed over both channels. -/
theorem concatChannel_kroneckerCore_eq_sum (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (V₁ : Matrix κ μ₁ ℝ)
    (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (V₂ : Matrix κ μ₂ ℝ) :
    (concatChannelPropagator P₁ P₂).comp
        ((kroneckerCoreCLM (Matrix.fromCols V₁ V₂)).comp
          (ContinuousLinearMap.adjoint (concatChannelPropagator P₁ P₂))) =
      P₁.comp ((kroneckerCoreCLM (Matrix.fromCols V₁ V₂)).comp (ContinuousLinearMap.adjoint P₁)) +
        P₂.comp ((kroneckerCoreCLM (Matrix.fromCols V₁ V₂)).comp
          (ContinuousLinearMap.adjoint P₂)) := by
  ext e
  simp only [ContinuousLinearMap.comp_apply, add_apply, adjoint_concatChannelPropagator_apply,
    kroneckerCoreCLM_apply, Matrix.mul_fromCols, concatChannelPropagator_apply]; rfl

/-- Quadratic form of `twoChannelNTK`: $\langle e, \mathrm{NTK}\,e \rangle =
\|V_1^\top \mathcal{P}_1^* e\|_F^2 + \|V_2^\top \mathcal{P}_2^* e\|_F^2$. -/
theorem inner_twoChannelNTK_self (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (V₁ : Matrix κ μ₁ ℝ)
    (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (V₂ : Matrix κ μ₂ ℝ) (e : S) :
    ⟪e, twoChannelNTK P₁ V₁ P₂ V₂ e⟫ = ‖V₁ᵀ * ContinuousLinearMap.adjoint P₁ e‖ ^ 2 +
      ‖V₂ᵀ * ContinuousLinearMap.adjoint P₂ e‖ ^ 2 := by
  rw [real_inner_comm, twoChannelNTK_def, add_apply, inner_add_left,
    inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint,
    inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint, coreAdjointState_def, coreAdjointState_def]

/-- Cross-channel Frobenius norm expansion of $V_{\mathrm{cat}}^\top \mathcal{P}_{\mathrm{cat}}^*
e$. -/
theorem frobenius_norm_sq_fromCols_transpose_mul_concatAdjoint
    (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (V₁ : Matrix κ μ₁ ℝ)
    (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (V₂ : Matrix κ μ₂ ℝ) (e : S) :
    ‖(Matrix.fromCols V₁ V₂)ᵀ *
        ContinuousLinearMap.adjoint (concatChannelPropagator P₁ P₂) e‖ ^ 2 =
      ‖V₁ᵀ * ContinuousLinearMap.adjoint P₁ e‖ ^ 2 + ‖V₂ᵀ * ContinuousLinearMap.adjoint P₂ e‖ ^ 2 +
        ‖V₂ᵀ * ContinuousLinearMap.adjoint P₁ e‖ ^ 2 +
        ‖V₁ᵀ * ContinuousLinearMap.adjoint P₂ e‖ ^ 2 := by
  rw [Matrix.transpose_fromCols, adjoint_concatChannelPropagator_apply,
    Matrix.fromRows_mul_fromCols]
  simp only [frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Finset.sum_add_distrib]; ring

/-- **Loewner Domination of `twoChannelNTK` by the Concatenated Weight-Site Core**. -/
theorem inner_twoChannelNTK_le_concatChannel (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (V₁ : Matrix κ μ₁ ℝ)
    (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (V₂ : Matrix κ μ₂ ℝ) (e : S) :
    ⟪e, twoChannelNTK P₁ V₁ P₂ V₂ e⟫ ≤ ⟪e, (concatChannelPropagator P₁ P₂).comp
      ((kroneckerCoreCLM (Matrix.fromCols V₁ V₂)).comp
        (ContinuousLinearMap.adjoint (concatChannelPropagator P₁ P₂))) e⟫ := by
  rw [inner_twoChannelNTK_self, real_inner_comm _ e,
    inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint, coreAdjointState_def,
    frobenius_norm_sq_fromCols_transpose_mul_concatAdjoint]
  linarith [sq_nonneg ‖V₂ᵀ * ContinuousLinearMap.adjoint P₁ e‖,
    sq_nonneg ‖V₁ᵀ * ContinuousLinearMap.adjoint P₂ e‖]

/-- **Concatenated Kernel Filter**: $V_{\mathrm{cat}}^\top (\mathcal{P}_{\mathrm{cat}}^* e) = 0$
annihilates `twoChannelNTK P₁ V₁ P₂ V₂ e`. -/
theorem twoChannelNTK_apply_eq_zero_of_transpose_mul_eq_zero
    {P₁ : Matrix κ ν₁ ℝ →L[ℝ] S} {V₁ : Matrix κ μ₁ ℝ}
    {P₂ : Matrix κ ν₂ ℝ →L[ℝ] S} {V₂ : Matrix κ μ₂ ℝ} {e : S}
    (hZero : (Matrix.fromCols V₁ V₂)ᵀ *
      ContinuousLinearMap.adjoint (concatChannelPropagator P₁ P₂) e = 0) :
    twoChannelNTK P₁ V₁ P₂ V₂ e = 0 := by
  rw [Matrix.transpose_fromCols, adjoint_concatChannelPropagator_apply,
    Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj] at hZero
  rcases hZero with ⟨h₁₁, -, -, h₂₂⟩
  rw [twoChannelNTK_def, add_apply,
    (ntk_apply_eq_zero_iff_transpose_mul_coreAdjointState_eq_zero P₁ V₁ e).mpr h₁₁,
    (ntk_apply_eq_zero_iff_transpose_mul_coreAdjointState_eq_zero P₂ V₂ e).mpr h₂₂, add_zero]

/-- Separate-channel sum rank bound: $\mathrm{rank}(\mathrm{twoChannelNTK}) \le
|\nu_1| \mathrm{rank}(V_1) + |\nu_2| \mathrm{rank}(V_2)$. -/
theorem finrank_range_twoChannelNTK_le_add (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (V₁ : Matrix κ μ₁ ℝ)
    (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (V₂ : Matrix κ μ₂ ℝ) :
    Module.finrank ℝ (LinearMap.range (twoChannelNTK P₁ V₁ P₂ V₂).toLinearMap) ≤
      Fintype.card ν₁ * V₁.rank + Fintype.card ν₂ * V₂.rank := by
  let K₁ := LinearMap.range (kroneckerCoreCLM (ν := ν₁) V₁).toLinearMap
  let K₂ := LinearMap.range (kroneckerCoreCLM (ν := ν₂) V₂).toLinearMap
  let Ψ : ↥K₁ × ↥K₂ →ₗ[ℝ] S :=
    (P₁.toLinearMap.comp K₁.subtype).comp (LinearMap.fst ℝ ↥K₁ ↥K₂) +
      (P₂.toLinearMap.comp K₂.subtype).comp (LinearMap.snd ℝ ↥K₁ ↥K₂)
  have hle : LinearMap.range (twoChannelNTK P₁ V₁ P₂ V₂).toLinearMap ≤ LinearMap.range Ψ := by
    rintro _ ⟨e, rfl⟩; exact ⟨(⟨kroneckerCoreCLM V₁ (ContinuousLinearMap.adjoint P₁ e), ⟨_, rfl⟩⟩,
      ⟨kroneckerCoreCLM V₂ (ContinuousLinearMap.adjoint P₂ e), ⟨_, rfl⟩⟩), rfl⟩
  exact (Submodule.finrank_mono hle).trans <| (LinearMap.finrank_range_le Ψ).trans_eq <| by
    rw [Module.finrank_prod, finrank_range_kroneckerCoreCLM V₁, finrank_range_kroneckerCoreCLM V₂]

private def leftMulLM {κ' μ' ν' : Type*} [Fintype μ'] (V : Matrix κ' μ' ℝ) :
    Matrix μ' ν' ℝ →ₗ[ℝ] Matrix κ' ν' ℝ where
  toFun U := V * U
  map_add' A B := Matrix.mul_add V A B
  map_smul' c A := by simp [Matrix.mul_smul]

private theorem finrank_range_leftMul_eq_card_mul_rank {κ' μ' ν' : Type*}
    [Finite κ'] [Fintype μ'] [Fintype ν'] (V : Matrix κ' μ' ℝ) :
    Module.finrank ℝ (LinearMap.range (leftMulLM (ν' := ν') V)) = Fintype.card ν' * V.rank := by
  classical
  let _ : Fintype κ' := Fintype.ofFinite κ'
  have hcoe : ⇑(Matrix.vecLinearEquiv ℝ κ' ν') = Matrix.vec := Matrix.coe_vecLinearEquiv
  have hmap : (LinearMap.range (leftMulLM (ν' := ν') V)).map
      (Matrix.vecLinearEquiv ℝ κ' ν' : Matrix κ' ν' ℝ →ₗ[ℝ] (ν' × κ' → ℝ)) =
      LinearMap.range ((1 : Matrix ν' ν' ℝ) ⊗ₖ V).mulVecLin := by
    ext w; simp only [Submodule.mem_map, LinearMap.mem_range]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨U, rfl⟩, rfl⟩; refine ⟨U.vec, ?_⟩
      change ((1 : Matrix ν' ν' ℝ) ⊗ₖ V) *ᵥ U.vec = Matrix.vecLinearEquiv ℝ κ' ν' (V * U)
      rw [congr_fun hcoe (V * U)]; exact (Matrix.vec_mul_eq_mulVec V U).symm
    · rintro ⟨u, rfl⟩; let U : Matrix μ' ν' ℝ := (Matrix.vecLinearEquiv ℝ μ' ν').symm u
      have hUvec : U.vec = u := by
        rw [← congr_fun (Matrix.coe_vecLinearEquiv (R := ℝ) (m := μ') (n := ν')) U]
        exact (Matrix.vecLinearEquiv ℝ μ' ν').apply_symm_apply u
      refine ⟨leftMulLM V U, ⟨U, rfl⟩, ?_⟩
      change Matrix.vecLinearEquiv ℝ κ' ν' (V * U) = ((1 : Matrix ν' ν' ℝ) ⊗ₖ V) *ᵥ u
      rw [congr_fun hcoe (V * U), ← hUvec]; exact Matrix.vec_mul_eq_mulVec V U
  rw [← LinearEquiv.finrank_map_eq (Matrix.vecLinearEquiv ℝ κ' ν'), hmap, ← Matrix.rank,
    Matrix.rank_kronecker, Matrix.rank_one]

/-- **Joint Weight-Site Rank Bottleneck for Separate Channels**:
$\mathrm{rank}(\mathrm{twoChannelNTK}) \le (|\nu_1| + |\nu_2|) \cdot
\mathrm{rank}(\mathrm{fromCols}(V_1, V_2))$. -/
theorem finrank_range_twoChannelNTK_le_fromCols (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (V₁ : Matrix κ μ₁ ℝ)
    (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (V₂ : Matrix κ μ₂ ℝ) :
    Module.finrank ℝ (LinearMap.range (twoChannelNTK P₁ V₁ P₂ V₂).toLinearMap) ≤
      (Fintype.card ν₁ + Fintype.card ν₂) * (Matrix.fromCols V₁ V₂).rank := by
  classical
  let Vcat := Matrix.fromCols V₁ V₂
  let leftMul := leftMulLM (ν' := ν₁ ⊕ ν₂) Vcat
  let Pcat := (concatChannelPropagator P₁ P₂).toLinearMap
  have hle : LinearMap.range (twoChannelNTK P₁ V₁ P₂ V₂).toLinearMap ≤
      Submodule.map Pcat (LinearMap.range leftMul) := by
    rintro _ ⟨e, rfl⟩
    let U₁ := Matrix.fromRows (1 : Matrix μ₁ μ₁ ℝ) (0 : Matrix μ₂ μ₁ ℝ) *
      (V₁ᵀ * ContinuousLinearMap.adjoint P₁ e)
    let U₂ := Matrix.fromRows (0 : Matrix μ₁ μ₂ ℝ) (1 : Matrix μ₂ μ₂ ℝ) *
      (V₂ᵀ * ContinuousLinearMap.adjoint P₂ e)
    refine ⟨Vcat * Matrix.fromCols U₁ U₂, ⟨Matrix.fromCols U₁ U₂, rfl⟩, ?_⟩
    have hV₁ : Vcat * U₁ = (V₁ * V₁ᵀ) * ContinuousLinearMap.adjoint P₁ e := by
      dsimp only [Vcat, U₁]; rw [← Matrix.mul_assoc, Matrix.fromCols_mul_fromRows, Matrix.mul_one,
        Matrix.mul_zero, add_zero, Matrix.mul_assoc]
    have hV₂ : Vcat * U₂ = (V₂ * V₂ᵀ) * ContinuousLinearMap.adjoint P₂ e := by
      dsimp only [Vcat, U₂]; rw [← Matrix.mul_assoc, Matrix.fromCols_mul_fromRows, Matrix.mul_zero,
        Matrix.mul_one, zero_add, Matrix.mul_assoc]
    change concatChannelPropagator P₁ P₂ (Vcat * Matrix.fromCols U₁ U₂) =
      twoChannelNTK P₁ V₁ P₂ V₂ e
    rw [concatChannelPropagator_apply, Matrix.mul_fromCols]
    change P₁ (Matrix.fromCols (Vcat * U₁) (Vcat * U₂)).toCols₁ +
      P₂ (Matrix.fromCols (Vcat * U₁) (Vcat * U₂)).toCols₂ = twoChannelNTK P₁ V₁ P₂ V₂ e
    rw [Matrix.toCols₁_fromCols, Matrix.toCols₂_fromCols, hV₁, hV₂]; rfl
  exact (Submodule.finrank_mono hle).trans <|
    (Submodule.finrank_map_le Pcat (LinearMap.range leftMul)).trans_eq <| by
      rw [finrank_range_leftMul_eq_card_mul_rank Vcat, Fintype.card_sum]

end TwoChannelDomination

/-! ### 4. Vanilla RNN Exact Kronecker Core and Parameter Freezing -/

section RecurrentCalculusHelpers

private noncomputable def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ := (PiLp.proj (p := 2) (β := fun _ : m × n ↦ ℝ) (i, j)).comp
  rowMajorLinearIsometry.toContinuousLinearEquiv.toContinuousLinearMap
private theorem contDiff_withLp_fst {P₁ P₂ : Type*}
    [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂] [NormedSpace ℝ P₂]
    {k : WithTop ℕ∞} : ContDiff ℝ k (fun p : WithLp 2 (P₁ × P₂) ↦ p.fst) :=
  IsBoundedLinearMap.contDiff
    { map_add := fun _ _ ↦ rfl, map_smul := fun _ _ ↦ rfl
      bound := ⟨1, zero_lt_one, fun p ↦ by
        rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.snd‖]⟩ }
private theorem contDiff_withLp_snd {P₁ P₂ : Type*}
    [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂] [NormedSpace ℝ P₂]
    {k : WithTop ℕ∞} : ContDiff ℝ k (fun p : WithLp 2 (P₁ × P₂) ↦ p.snd) :=
  IsBoundedLinearMap.contDiff
    { map_add := fun _ _ ↦ rfl, map_smul := fun _ _ ↦ rfl
      bound := ⟨1, zero_lt_one, fun p ↦ by
        rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.fst‖]⟩ }
private theorem contDiff_recurrentSpace {n_x n_t d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : WithTop ℕ∞} {Φ : Y → RecurrentSpace n_x n_t d}
    (hΦ : ∀ (j : Fin n_x) (t : Fin n_t) (i : Fin d), ContDiff ℝ k (fun y ↦ Φ y j t i)) :
    ContDiff ℝ k Φ :=
  contDiff_piLp' 2 fun j ↦ contDiff_piLp' 2 fun t ↦ contDiff_piLp' 2 fun i ↦ hΦ j t i
private theorem contDiff_const_mul_transpose {Y κ μ ν : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype κ] [Fintype μ] [Fintype ν]
    {k : WithTop ℕ∞} (V : Matrix κ μ ℝ) {g : Y → Matrix ν μ ℝ} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y ↦ V * (g y)ᵀ) :=
  (isBoundedBilinearMap_mul_transpose (κ := κ) (μ := μ) (ν := ν)).contDiff.comp
    (contDiff_const.prodMk hg)
private theorem hasFDerivAt_mul_transpose_right {κ μ ν : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] (V : Matrix κ μ ℝ) (W : Matrix ν μ ℝ) :
    HasFDerivAt (fun W' : Matrix ν μ ℝ ↦ V * W'ᵀ) (-weightActionCLM V) W :=
  ((hasFDerivAt_sub_mul_transpose_right 0 V W).neg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)
private theorem fderiv_sub_comp_mul_transpose_add {S κ μ ν : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [Fintype κ] [Fintype μ] [Fintype ν]
    (h : S) {Φ : Matrix κ ν ℝ → S} {V : Matrix κ μ ℝ} {W : Matrix ν μ ℝ} {C : Matrix κ ν ℝ}
    (hΦ : DifferentiableAt ℝ Φ (V * Wᵀ + C)) :
    fderiv ℝ (fun W' : Matrix ν μ ℝ ↦ h - Φ (V * W'ᵀ + C)) W =
      (fderiv ℝ Φ (V * Wᵀ + C)).comp (weightActionCLM V) := by
  have hd := (hΦ.hasFDerivAt.comp W
    ((hasFDerivAt_mul_transpose_right V W).add_const C)).const_sub h
  rw [show (fun W' : Matrix ν μ ℝ ↦ h - Φ (V * W'ᵀ + C)) =
      fun W' ↦ h - (Φ ∘ fun W'' ↦ V * W''ᵀ + C) W' from rfl, hd.fderiv]; ext ΔW; simp

variable {n_x n_t n_h n_in : ℕ} {P : Type*}

/-- Global implicit recurrent constraint with initial hidden states $h_{\mathrm{init}}$. -/
noncomputable def recurrentInitConstraint
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)) (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    RecurrentSpace n_x n_t n_h := h - liftStepDynamics fStep (preHiddenTrajectory hInit h) x θ

@[simp, grind =] theorem recurrentInitConstraint_apply
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)) (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P)
    (j : Fin n_x) (t : Fin n_t) : recurrentInitConstraint fStep hInit h x θ j t =
      h j t - fStep (preHiddenTrajectory hInit h j t) (x j t) θ := rfl

/-- Zero initialization reduces `recurrentInitConstraint` to `recurrentConstraint`. -/
@[simp, grind =] theorem recurrentInitConstraint_zero
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    recurrentInitConstraint fStep 0 h x θ = recurrentConstraint fStep h x θ := by
  rw [recurrentInitConstraint, recurrentConstraint_def, preHiddenTrajectory_zero]

/-- Sequential recurrence characterization of `recurrentInitConstraint fStep hInit h x θ = 0`. -/
theorem recurrentInitConstraint_eq_zero_iff
    (fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)) (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    recurrentInitConstraint fStep hInit h x θ = 0 ↔
      (∀ (j : Fin n_x) (ht₀ : 0 < n_t), h j ⟨0, ht₀⟩ = fStep (hInit j) (x j ⟨0, ht₀⟩) θ) ∧
      (∀ (j : Fin n_x) (t : ℕ) (ht : t + 1 < n_t),
        h j ⟨t + 1, ht⟩ = fStep (h j ⟨t, Nat.lt_of_succ_lt ht⟩) (x j ⟨t + 1, ht⟩) θ) := by
  refine ⟨fun hZero ↦ ⟨fun j ht₀ ↦ ?_, fun j t ht ↦ ?_⟩, fun ⟨h0, hSucc⟩ ↦ ?_⟩
  · simpa [recurrentInitConstraint_apply, preHiddenTrajectory_apply, sub_eq_zero] using
      congr_arg (fun q : RecurrentSpace n_x n_t n_h ↦ q j ⟨0, ht₀⟩) hZero
  · simpa [recurrentInitConstraint_apply, sub_eq_zero] using
      congr_arg (fun q : RecurrentSpace n_x n_t n_h ↦ q j ⟨t + 1, ht⟩) hZero
  · refine RecurrentSpace.ext fun j ⟨t, ht⟩ ↦ ?_; cases t with
    | zero => simp [recurrentInitConstraint_apply, preHiddenTrajectory_apply, h0 j ht]
    | succ s => simp [recurrentInitConstraint_apply, hSucc j s ht]

/-- Unconditional invertibility of `stateJacobian (recurrentInitConstraint fStep hInit)` for any
state-differentiable one-step map $f_{\mathrm{step}}$. -/
theorem isInvertible_stateJacobian_recurrentInitConstraint
    {fStep : EuclideanSpace ℝ (Fin n_h) → EuclideanSpace ℝ (Fin n_in) → P →
      EuclideanSpace ℝ (Fin n_h)}
    (hDiff : ∀ (z : EuclideanSpace ℝ (Fin n_h)) (u : EuclideanSpace ℝ (Fin n_in)) (θ : P),
      DifferentiableAt ℝ (fun z' ↦ fStep z' u θ) z)
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : P) :
    (stateJacobian (recurrentInitConstraint fStep hInit) h x θ).IsInvertible := by
  let hPrev := preHiddenTrajectory hInit h
  let L := fun (j : Fin n_x) (t : Fin n_t) ↦ fderiv ℝ (fun z' ↦ fStep z' (x j t) θ) (hPrev j t)
  let N : RecurrentSpace n_x n_t n_h →L[ℝ] RecurrentSpace n_x n_t n_h :=
    (RecurrentSpace.piCLM fun j t ↦
      (L j t).comp (RecurrentSpace.evalCLM n_x n_t n_h j t)).comp (timeShiftDown n_x n_t n_h)
  have hPreFD : HasFDerivAt (preHiddenTrajectory hInit) (timeShiftDown n_x n_t n_h) h := by
    rw [show preHiddenTrajectory hInit =
        fun h' ↦ preHiddenTrajectory hInit 0 + timeShiftDown n_x n_t n_h h' from
      funext (preHiddenTrajectory_eq_add_timeShiftDown hInit)]
    exact (timeShiftDown n_x n_t n_h).hasFDerivAt.const_add _
  have hZ : HasFDerivAt (fun z ↦ liftStepDynamics fStep z x θ)
      (RecurrentSpace.piCLM fun j t ↦ (L j t).comp (RecurrentSpace.evalCLM n_x n_t n_h j t))
      hPrev := hasFDerivAt_recurrentSpace fun j t ↦
    ((hDiff (hPrev j t) (x j t) θ).hasFDerivAt.comp hPrev
      (RecurrentSpace.evalCLM n_x n_t n_h j t).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [show stateJacobian (recurrentInitConstraint fStep hInit) h x θ = 1 - N by
    rw [stateJacobian_def]; exact ((hasFDerivAt_id h).sub (hZ.comp h hPreFD)).fderiv]
  have hvanish : ∀ (k : ℕ) (u : RecurrentSpace n_x n_t n_h) (j : Fin n_x) (t : Fin n_t),
      t.val < k → (N ^ k) u j t = 0 := by
    intro k; induction k with
    | zero => intro _ _ _ hk; omega
    | succ k ih =>
      intro u j t hk; rw [pow_succ']; change N ((N ^ k) u) j t = 0; dsimp only [N]
      rw [ContinuousLinearMap.comp_apply, RecurrentSpace.piCLM_apply,
        ContinuousLinearMap.comp_apply, RecurrentSpace.evalCLM_apply, timeShiftDown_apply]
      split_ifs with ht
      · rw [ih u j ⟨t.val - 1, by omega⟩ (by dsimp; omega), map_zero]
      · exact map_zero _
  have hpow : N ^ n_t = 0 :=
    ContinuousLinearMap.ext fun u ↦ RecurrentSpace.ext fun j t ↦ hvanish n_t u j t t.isLt
  let S_inv := ∑ k ∈ Finset.range n_t, N ^ k
  have hright : (1 - N) * S_inv = 1 := by
    have htel : N * S_inv - S_inv = N ^ n_t - 1 := by
      dsimp only [S_inv]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      simpa only [← pow_succ', pow_zero] using Finset.sum_range_sub (fun k ↦ N ^ k) n_t
    rw [hpow, zero_sub] at htel; rw [sub_mul, one_mul, ← neg_sub, htel, neg_neg]
  have hleft : S_inv * (1 - N) = 1 := by
    have htel : S_inv * N - S_inv = N ^ n_t - 1 := by
      dsimp only [S_inv]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      simpa only [← pow_succ, pow_zero] using Finset.sum_range_sub (fun k ↦ N ^ k) n_t
    rw [hpow, zero_sub] at htel; rw [mul_sub, mul_one, ← neg_sub, htel, neg_neg]
  exact ContinuousLinearMap.IsInvertible.of_inverse hright hleft

end RecurrentCalculusHelpers

section VanillaRNN

/-- Joint $\ell^2$ Frobenius parameter space $(W, W_{\mathrm{in}})$ of a bias-free Vanilla RNN. -/
abbrev VanillaRNNParams (n_h n_in : ℕ) : Type :=
  WithLp 2 (Matrix (Fin n_h) (Fin n_h) ℝ × Matrix (Fin n_h) (Fin n_in) ℝ)

variable {n_x n_t n_h n_in : ℕ}

/-- One-step Vanilla RNN transition $\phi(W z + W_{\mathrm{in}} u)$. -/
def vanillaRNNStep (φ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n_h)) (u : EuclideanSpace ℝ (Fin n_in))
    (θ : VanillaRNNParams n_h n_in) : EuclideanSpace ℝ (Fin n_h) :=
  coordwiseActivation φ (toLp 2 (θ.fst *ᵥ z.ofLp + θ.snd *ᵥ u.ofLp))

/-- Single-channel matrix-vector identity $W z + W_{\mathrm{in}} u =
\mathrm{fromCols}(W, W_{\mathrm{in}})\,\mathrm{Sum.elim}(z, u)$. -/
theorem vanillaRNN_preactivation_eq_fromCols_mulVec
    (W : Matrix (Fin n_h) (Fin n_h) ℝ) (W_in : Matrix (Fin n_h) (Fin n_in) ℝ)
    (z : EuclideanSpace ℝ (Fin n_h)) (u : EuclideanSpace ℝ (Fin n_in)) :
    W *ᵥ z.ofLp + W_in *ᵥ u.ofLp = Matrix.fromCols W W_in *ᵥ Sum.elim z.ofLp u.ofLp :=
  (Matrix.fromCols_mulVec_sumElim W W_in z.ofLp u.ofLp).symm

/-- Global implicit Vanilla RNN constraint with initial condition $h_{\mathrm{init}}$. -/
noncomputable def vanillaRNNConstraint (φ : ℝ → ℝ) (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) :
    RecurrentSpace n_x n_t n_h → RecurrentSpace n_x n_t n_in →
      VanillaRNNParams n_h n_in → RecurrentSpace n_x n_t n_h :=
  recurrentInitConstraint (vanillaRNNStep φ) hInit

/-- Coordinatewise activation map lifting $Q \in \mathbb{R}^{(n_x n_t) \times n_h}$ into
`RecurrentSpace n_x n_t n_h`. -/
def recurrentActivationMap (φ : ℝ → ℝ)
    (Q : Matrix (Fin n_x × Fin n_t) (Fin n_h) ℝ) : RecurrentSpace n_x n_t n_h :=
  RecurrentSpace.ofFn fun j t ↦ coordwiseActivation φ (toLp 2 (Q (j, t)))

private theorem jointWeightSiteMatrix_mul_fromCols_transpose
    (hPrev : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in)
    (W : Matrix (Fin n_h) (Fin n_h) ℝ) (W_in : Matrix (Fin n_h) (Fin n_in) ℝ) :
    jointWeightSiteMatrix hPrev x * (Matrix.fromCols W W_in)ᵀ =
      recurrentMatrix hPrev * Wᵀ + recurrentMatrix x * W_inᵀ := by
  rw [jointWeightSiteMatrix_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
private theorem vanillaRNNConstraint_eq_sub_recurrentActivationMap (φ : ℝ → ℝ)
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (θ : VanillaRNNParams n_h n_in) :
    vanillaRNNConstraint φ hInit h x θ = h - recurrentActivationMap φ
      (jointWeightSiteMatrix (preHiddenTrajectory hInit h) x * (fromColsLinearIsometry θ)ᵀ) := by
  refine RecurrentSpace.ext fun j t ↦ ?_; ext i
  have hmul : (jointWeightSiteMatrix (preHiddenTrajectory hInit h) x *
      (Matrix.fromCols θ.fst θ.snd)ᵀ) (j, t) i =
      (θ.fst *ᵥ (preHiddenTrajectory hInit h j t).ofLp + θ.snd *ᵥ (x j t).ofLp) i := by
    rw [jointWeightSiteMatrix_mul_fromCols_transpose, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  simp [vanillaRNNConstraint, vanillaRNNStep, recurrentActivationMap, hmul]
private theorem contDiff_recurrentActivationMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (recurrentActivationMap (n_x := n_x) (n_t := n_t) (n_h := n_h) φ) :=
  contDiff_recurrentSpace fun j t i ↦ hφ.comp (matrixEntryCLM (j, t) i).contDiff

/-- Unconditional invertibility of `stateJacobian (vanillaRNNConstraint φ hInit)` for $C^1$ `φ`. -/
theorem isInvertible_stateJacobian_vanillaRNNConstraint {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (θ : VanillaRNNParams n_h n_in) :
    (stateJacobian (vanillaRNNConstraint φ hInit) h x θ).IsInvertible := by
  refine isInvertible_stateJacobian_recurrentInitConstraint (fun z u θ' ↦ ?_) hInit h x θ
  have hc : ContDiff ℝ 1 (fun z' : EuclideanSpace ℝ (Fin n_h) ↦ vanillaRNNStep φ z' u θ') := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    rw [show (fun z' : EuclideanSpace ℝ (Fin n_h) ↦ vanillaRNNStep φ z' u θ' i) =
        fun z' ↦ φ ((∑ k : Fin n_h, θ'.fst i k * z' k) + (θ'.snd *ᵥ u.ofLp) i) by
      ext z'; simp [vanillaRNNStep, Matrix.mulVec, dotProduct]]
    exact hφ.comp ((ContDiff.sum fun _ _ ↦ contDiff_const.mul (contDiff_piLp_apply 2)).add
      contDiff_const)
  exact hc.differentiable one_ne_zero z

/-- Core propagator $\mathcal{P}_{\mathrm{core}} = \mathcal{P} \circ D_Q \Phi_{\mathrm{act}}(Q_0)$
of the Vanilla RNN. -/
noncomputable def vanillaRNNCorePropagator (φ : ℝ → ℝ)
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (θ : VanillaRNNParams n_h n_in) :
    Matrix (Fin n_x × Fin n_t) (Fin n_h) ℝ →L[ℝ] RecurrentSpace n_x n_t n_h :=
  (propagator (vanillaRNNConstraint φ hInit) h x θ).comp (fderiv ℝ (recurrentActivationMap φ)
    (jointWeightSiteMatrix (preHiddenTrajectory hInit h) x * (fromColsLinearIsometry θ)ᵀ))

private theorem paramJacobian_freeze_vanillaRNN {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in)
    (W : Matrix (Fin n_h) (Fin n_h) ℝ) (W_in : Matrix (Fin n_h) (Fin n_in) ℝ) :
    let hPrev := preHiddenTrajectory hInit h
    let D_act := fderiv ℝ (recurrentActivationMap φ)
      (jointWeightSiteMatrix hPrev x * (Matrix.fromCols W W_in)ᵀ)
    DifferentiableAt ℝ (fun θ' ↦ vanillaRNNConstraint φ hInit h x θ') (toLp 2 (W, W_in)) ∧
      paramJacobian (freezeRight (vanillaRNNConstraint φ hInit) W_in) h x W =
        D_act.comp (weightActionCLM (recurrentMatrix hPrev)) ∧
      paramJacobian (freezeLeft (vanillaRNNConstraint φ hInit) W) h x W_in =
        D_act.comp (weightActionCLM (recurrentMatrix x)) := by
  dsimp only
  let hPrev := preHiddenTrajectory hInit h
  let H_prev := recurrentMatrix hPrev; let X_mat := recurrentMatrix x
  have hQ₀ := jointWeightSiteMatrix_mul_fromCols_transpose hPrev x W W_in
  have hActC := contDiff_recurrentActivationMap (n_x := n_x) (n_t := n_t) (n_h := n_h) hφ
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun θ' : VanillaRNNParams n_h n_in ↦ vanillaRNNConstraint φ hInit h x θ') =
        fun θ' ↦ h - recurrentActivationMap φ (H_prev * θ'.fstᵀ + X_mat * θ'.sndᵀ) by
      ext θ' j t i; rw [vanillaRNNConstraint_eq_sub_recurrentActivationMap]
      simp [jointWeightSiteMatrix_mul_fromCols_transpose, H_prev, X_mat, hPrev]]
    exact (contDiff_const.sub (hActC.comp ((contDiff_const_mul_transpose H_prev contDiff_withLp_fst
      ).add (contDiff_const_mul_transpose X_mat contDiff_withLp_snd)))).differentiable one_ne_zero _
  · rw [paramJacobian_def, show (fun W' ↦ freezeRight (vanillaRNNConstraint φ hInit) W_in h x W') =
        fun W' ↦ h - recurrentActivationMap φ (H_prev * W'ᵀ + X_mat * W_inᵀ) by
      ext W' j t i; rw [freezeRight, vanillaRNNConstraint_eq_sub_recurrentActivationMap]
      simp [jointWeightSiteMatrix_mul_fromCols_transpose, H_prev, X_mat, hPrev],
      fderiv_sub_comp_mul_transpose_add h (hActC.differentiable one_ne_zero _), hQ₀]
  · rw [paramJacobian_def, show (fun U ↦ freezeLeft (vanillaRNNConstraint φ hInit) W h x U) =
        fun U ↦ h - recurrentActivationMap φ (X_mat * Uᵀ + H_prev * Wᵀ) by
      ext U j t i; rw [freezeLeft, vanillaRNNConstraint_eq_sub_recurrentActivationMap]
      simp [jointWeightSiteMatrix_mul_fromCols_transpose, H_prev, X_mat, hPrev, add_comm],
      fderiv_sub_comp_mul_transpose_add h (hActC.differentiable one_ne_zero _),
      add_comm (X_mat * W_inᵀ), hQ₀]

/-- **Vanilla RNN Exact Kronecker Core**: the global empirical NTK equals
$\mathcal{P}_{\mathrm{core}} \circ \mathrm{kroneckerCoreCLM}(\mathrm{cat}(H_-, X)) \circ
\mathcal{P}_{\mathrm{core}}^*$. -/
theorem globalNTK_vanillaRNNConstraint_eq_kroneckerCore {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (θ : VanillaRNNParams n_h n_in) :
    globalNTK (vanillaRNNConstraint φ hInit) h x θ = (vanillaRNNCorePropagator φ hInit h x θ).comp
      ((kroneckerCoreCLM (jointWeightSiteMatrix (preHiddenTrajectory hInit h) x)).comp
        (ContinuousLinearMap.adjoint (vanillaRNNCorePropagator φ hInit h x θ))) := by
  rcases paramJacobian_freeze_vanillaRNN hφ hInit h x θ.fst θ.snd with ⟨hDiff, hPJ₁, hPJ₂⟩
  let P_core := vanillaRNNCorePropagator φ hInit h x θ
  have hCh₁ : (propagator (vanillaRNNConstraint φ hInit) h x (toLp 2 (θ.fst, θ.snd))).comp
      (paramJacobian (freezeRight (vanillaRNNConstraint φ hInit) θ.snd) h x θ.fst) =
      P_core.comp (weightActionCLM (recurrentMatrix (preHiddenTrajectory hInit h))) := by
    rw [hPJ₁, ← ContinuousLinearMap.comp_assoc]; rfl
  have hCh₂ : (propagator (vanillaRNNConstraint φ hInit) h x (toLp 2 (θ.fst, θ.snd))).comp
      (paramJacobian (freezeLeft (vanillaRNNConstraint φ hInit) θ.fst) h x θ.snd) =
      P_core.comp (weightActionCLM (recurrentMatrix x)) := by
    rw [hPJ₂, ← ContinuousLinearMap.comp_assoc]; rfl
  change globalNTK (vanillaRNNConstraint φ hInit) h x (toLp 2 (θ.fst, θ.snd)) = P_core.comp
    ((kroneckerCoreCLM (jointWeightSiteMatrix (preHiddenTrajectory hInit h) x)).comp
      (ContinuousLinearMap.adjoint P_core))
  rw [globalNTK_eq_twoChannelNTK hDiff hCh₁ hCh₂, twoChannelNTK_def,
    kroneckerCoreCLM_jointWeightSiteMatrix]; ext e; simp

/-- Expanded hidden-plus-input Kronecker-core sum for the Vanilla RNN global NTK. -/
theorem globalNTK_vanillaRNNConstraint_eq_add_cores {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (θ : VanillaRNNParams n_h n_in) :
    globalNTK (vanillaRNNConstraint φ hInit) h x θ = (vanillaRNNCorePropagator φ hInit h x θ).comp
      ((kroneckerCoreCLM (recurrentMatrix (preHiddenTrajectory hInit h)) +
          kroneckerCoreCLM (recurrentMatrix x)).comp
        (ContinuousLinearMap.adjoint (vanillaRNNCorePropagator φ hInit h x θ))) := by
  rw [globalNTK_vanillaRNNConstraint_eq_kroneckerCore hφ, kroneckerCoreCLM_jointWeightSiteMatrix]

/-- **Vanilla RNN Parameter Freezing Theorem**: fixing either $W_{\mathrm{in}}$ or $W$ leaves
`stateJacobian` and `propagator` identical while reducing the core to $H_-$ or $X$, and their sum
recovers the joint global NTK. -/
theorem vanillaRNN_parameter_freezing {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in)
    (W : Matrix (Fin n_h) (Fin n_h) ℝ) (W_in : Matrix (Fin n_h) (Fin n_in) ℝ) :
    let θ := toLp 2 (W, W_in); let P_core := vanillaRNNCorePropagator φ hInit h x θ
    stateJacobian (freezeRight (vanillaRNNConstraint φ hInit) W_in) h x W =
        stateJacobian (vanillaRNNConstraint φ hInit) h x θ ∧
      propagator (freezeRight (vanillaRNNConstraint φ hInit) W_in) h x W =
        propagator (vanillaRNNConstraint φ hInit) h x θ ∧
      globalNTK (freezeRight (vanillaRNNConstraint φ hInit) W_in) h x W =
        P_core.comp ((kroneckerCoreCLM (recurrentMatrix (preHiddenTrajectory hInit h))).comp
          (ContinuousLinearMap.adjoint P_core)) ∧
      stateJacobian (freezeLeft (vanillaRNNConstraint φ hInit) W) h x W_in =
        stateJacobian (vanillaRNNConstraint φ hInit) h x θ ∧
      propagator (freezeLeft (vanillaRNNConstraint φ hInit) W) h x W_in =
        propagator (vanillaRNNConstraint φ hInit) h x θ ∧
      globalNTK (freezeLeft (vanillaRNNConstraint φ hInit) W) h x W_in =
        P_core.comp ((kroneckerCoreCLM (recurrentMatrix x)).comp
          (ContinuousLinearMap.adjoint P_core)) ∧
      globalNTK (vanillaRNNConstraint φ hInit) h x θ =
        globalNTK (freezeRight (vanillaRNNConstraint φ hInit) W_in) h x W +
          globalNTK (freezeLeft (vanillaRNNConstraint φ hInit) W) h x W_in := by
  dsimp only
  rcases paramJacobian_freeze_vanillaRNN hφ hInit h x W W_in with ⟨hDiff, hPJ₁, hPJ₂⟩
  have hCh₁ : (propagator (freezeRight (vanillaRNNConstraint φ hInit) W_in) h x W).comp
      (paramJacobian (freezeRight (vanillaRNNConstraint φ hInit) W_in) h x W) =
      (vanillaRNNCorePropagator φ hInit h x (toLp 2 (W, W_in))).comp
        (weightActionCLM (recurrentMatrix (preHiddenTrajectory hInit h))) := by
    rw [propagator_freezeRight, hPJ₁, ← ContinuousLinearMap.comp_assoc]; rfl
  have hCh₂ : (propagator (freezeLeft (vanillaRNNConstraint φ hInit) W) h x W_in).comp
      (paramJacobian (freezeLeft (vanillaRNNConstraint φ hInit) W) h x W_in) =
      (vanillaRNNCorePropagator φ hInit h x (toLp 2 (W, W_in))).comp
        (weightActionCLM (recurrentMatrix x)) := by
    rw [propagator_freezeLeft, hPJ₂, ← ContinuousLinearMap.comp_assoc]; rfl
  exact ⟨rfl, rfl, globalNTK_of_propagator_comp_paramJacobian hCh₁, rfl, rfl,
    globalNTK_of_propagator_comp_paramJacobian hCh₂, globalNTK_withLp_prod hDiff⟩

end VanillaRNN

/-! ### 5. Gated Recurrent Unit (GRU) Lifted Dynamics, Two-Channel Core, and Witness -/

section GRU

/-- Joint $\ell^2$ Frobenius parameter space $(W, W_{\mathrm{in}})$ of the stacked bias-free GRU. -/
abbrev GRUParams (n_h n_in : ℕ) : Type :=
  WithLp 2 (Matrix (Fin 3 × Fin n_h) (Fin n_h) ℝ × Matrix (Fin 3 × Fin n_h) (Fin n_in) ℝ)

variable {n_x n_t n_h n_in m : ℕ}

/-- Bias-free GRU reset gate $r = \sigma(W_{ir} u + W_{hr} z)$. -/
noncomputable def gruResetGate (W_ir : Matrix (Fin n_h) (Fin n_in) ℝ)
    (W_hr : Matrix (Fin n_h) (Fin n_h) ℝ) (z : EuclideanSpace ℝ (Fin n_h))
    (u : EuclideanSpace ℝ (Fin n_in)) : EuclideanSpace ℝ (Fin n_h) :=
  toLp 2 fun i ↦ Real.sigmoid ((W_ir *ᵥ u.ofLp) i + (W_hr *ᵥ z.ofLp) i)

/-- Bias-free GRU update gate $z_{\mathrm{gate}} = \sigma(W_{iz} u + W_{hz} z)$. -/
noncomputable def gruUpdateGate (W_iz : Matrix (Fin n_h) (Fin n_in) ℝ)
    (W_hz : Matrix (Fin n_h) (Fin n_h) ℝ) (z : EuclideanSpace ℝ (Fin n_h))
    (u : EuclideanSpace ℝ (Fin n_in)) : EuclideanSpace ℝ (Fin n_h) :=
  toLp 2 fun i ↦ Real.sigmoid ((W_iz *ᵥ u.ofLp) i + (W_hz *ᵥ z.ofLp) i)

/-- Bias-free GRU candidate activation $\ell = \tanh(W_{i\ell} u + r \odot (W_{h\ell} z))$. -/
noncomputable def gruCandidate (W_il : Matrix (Fin n_h) (Fin n_in) ℝ)
    (W_hl : Matrix (Fin n_h) (Fin n_h) ℝ) (r z : EuclideanSpace ℝ (Fin n_h))
    (u : EuclideanSpace ℝ (Fin n_in)) : EuclideanSpace ℝ (Fin n_h) :=
  toLp 2 fun i ↦ Real.tanh ((W_il *ᵥ u.ofLp) i + r i * (W_hl *ᵥ z.ofLp) i)

/-- One-step bias-free GRU update $h' = (1 - z_{\mathrm{gate}}) \odot \ell +
z_{\mathrm{gate}} \odot h$. -/
noncomputable def gruStep (W_hr W_hz W_hl : Matrix (Fin n_h) (Fin n_h) ℝ)
    (W_ir W_iz W_il : Matrix (Fin n_h) (Fin n_in) ℝ) (h : EuclideanSpace ℝ (Fin n_h))
    (x : EuclideanSpace ℝ (Fin n_in)) : EuclideanSpace ℝ (Fin n_h) :=
  let r := gruResetGate W_ir W_hr h x; let z := gruUpdateGate W_iz W_hz h x
  toLp 2 fun i ↦ (1 - z i) * gruCandidate W_il W_hl r h x i + z i * h i

/-- Matrix Hadamard representation of the bias-free GRU state update across batches and steps. -/
theorem recurrentMatrix_gruStep_eq_hadamard (W_hr W_hz W_hl : Matrix (Fin n_h) (Fin n_h) ℝ)
    (W_ir W_iz W_il : Matrix (Fin n_h) (Fin n_in) ℝ)
    (hPrev : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) :
    let Z := recurrentMatrix (RecurrentSpace.ofFn fun j t ↦
      gruUpdateGate W_iz W_hz (hPrev j t) (x j t))
    let L := recurrentMatrix (RecurrentSpace.ofFn fun j t ↦
      gruCandidate W_il W_hl (gruResetGate W_ir W_hr (hPrev j t) (x j t)) (hPrev j t) (x j t))
    recurrentMatrix (RecurrentSpace.ofFn fun j t ↦
        gruStep W_hr W_hz W_hl W_ir W_iz W_il (hPrev j t) (x j t)) =
      (Matrix.of 1 - Z) ⊙ L + Z ⊙ recurrentMatrix hPrev := by
  ext ⟨j, t⟩ i; simp [gruStep, Matrix.hadamard_apply]

/-- Stack three gate weight matrices $(W_r, W_z, W_\ell)$ into `Matrix (Fin 3 × Fin n_h) (Fin m) ℝ`.
-/
def stackGRUGateWeights (W_r W_z W_l : Matrix (Fin n_h) (Fin m) ℝ) :
    Matrix (Fin 3 × Fin n_h) (Fin m) ℝ :=
  Matrix.of fun gi k ↦ match gi.1 with | 0 => W_r gi.2 k | 1 => W_z gi.2 k | 2 => W_l gi.2 k

/-- Extract the three gate blocks `(0 = r, 1 = z, 2 = ℓ)` from `Fin 3 × Fin n_h → ℝ`. -/
def gruGateBlocks (v : Fin 3 × Fin n_h → ℝ) : Fin 3 → EuclideanSpace ℝ (Fin n_h) :=
  fun g ↦ toLp 2 fun i ↦ v (g, i)

@[simp, grind =] theorem gruGateBlocks_apply (v : Fin 3 × Fin n_h → ℝ) (g : Fin 3) (i : Fin n_h) :
    gruGateBlocks v g i = v (g, i) := rfl

/-- Weight-free lifted GRU gating step $\phi_{\mathrm{step}}(q, p, h)$ with `0 = r, 1 = z, 2 = ℓ`.
-/
noncomputable def gruPhiStep (q p : Fin 3 → EuclideanSpace ℝ (Fin n_h))
    (h : EuclideanSpace ℝ (Fin n_h)) : EuclideanSpace ℝ (Fin n_h) :=
  toLp 2 fun i ↦ (1 - Real.sigmoid (p 1 i + q 1 i)) *
    Real.tanh (p 2 i + Real.sigmoid (p 0 i + q 0 i) * q 2 i) + Real.sigmoid (p 1 i + q 1 i) * h i

@[simp, grind =] theorem gruPhiStep_apply (q p : Fin 3 → EuclideanSpace ℝ (Fin n_h))
    (h : EuclideanSpace ℝ (Fin n_h)) (i : Fin n_h) : gruPhiStep q p h i =
      (1 - Real.sigmoid (p 1 i + q 1 i)) *
        Real.tanh (p 2 i + Real.sigmoid (p 0 i + q 0 i) * q 2 i) +
        Real.sigmoid (p 1 i + q 1 i) * h i := rfl

/-- **Exact Lifted GRU Algebraic Equivalence** between `gruPhiStep` and `gruStep`. -/
theorem gruPhiStep_eq_gruStep (W_hr W_hz W_hl : Matrix (Fin n_h) (Fin n_h) ℝ)
    (W_ir W_iz W_il : Matrix (Fin n_h) (Fin n_in) ℝ) (h : EuclideanSpace ℝ (Fin n_h))
    (x : EuclideanSpace ℝ (Fin n_in)) :
    gruPhiStep (gruGateBlocks (stackGRUGateWeights W_hr W_hz W_hl *ᵥ h.ofLp))
        (gruGateBlocks (stackGRUGateWeights W_ir W_iz W_il *ᵥ x.ofLp)) h =
      gruStep W_hr W_hz W_hl W_ir W_iz W_il h x := by
  ext i; simp [gruPhiStep, gruStep, gruResetGate, gruUpdateGate, gruCandidate,
    stackGRUGateWeights, Matrix.mulVec]

private theorem contDiff_gruGateScalar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ∞} {p₀ q₀ p₁ q₁ p₂ q₂ h : Y → ℝ} (hp₀ : ContDiff ℝ n p₀) (hq₀ : ContDiff ℝ n q₀)
    (hp₁ : ContDiff ℝ n p₁) (hq₁ : ContDiff ℝ n q₁) (hp₂ : ContDiff ℝ n p₂)
    (hq₂ : ContDiff ℝ n q₂) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n fun y ↦ (1 - Real.sigmoid (p₁ y + q₁ y)) *
      Real.tanh (p₂ y + Real.sigmoid (p₀ y + q₀ y) * q₂ y) + Real.sigmoid (p₁ y + q₁ y) * h y := by
  have hz := (contDiff_sigmoid.of_le le_top).comp (hp₁.add hq₁)
  have hr := (contDiff_sigmoid.of_le le_top).comp (hp₀.add hq₀)
  exact ((contDiff_const.sub hz).mul (Real.contDiff_tanh.comp (hp₂.add (hr.mul hq₂)))).add
    (hz.mul hh)

/-- $C^\infty$ smoothness of the weight-free lifted GRU transition `gruPhiStep`. -/
theorem contDiff_gruPhiStep : ContDiff ℝ (⊤ : ℕ∞)
    (fun u : (Fin 3 → EuclideanSpace ℝ (Fin n_h)) ×
        (Fin 3 → EuclideanSpace ℝ (Fin n_h)) × EuclideanSpace ℝ (Fin n_h) ↦
      gruPhiStep u.1 u.2.1 u.2.2) := by
  have projG (g : Fin 3) : ContDiff ℝ (⊤ : ℕ∞)
      (fun f : Fin 3 → EuclideanSpace ℝ (Fin n_h) ↦ f g) :=
    contDiff_apply ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n_h)) g
  refine contDiff_piLp' 2 fun i ↦ contDiff_gruGateScalar
    ((contDiff_piLp_apply 2).comp ((projG 0).comp (contDiff_fst.comp contDiff_snd)))
    ((contDiff_piLp_apply 2).comp ((projG 0).comp contDiff_fst))
    ((contDiff_piLp_apply 2).comp ((projG 1).comp (contDiff_fst.comp contDiff_snd)))
    ((contDiff_piLp_apply 2).comp ((projG 1).comp contDiff_fst))
    ((contDiff_piLp_apply 2).comp ((projG 2).comp (contDiff_fst.comp contDiff_snd)))
    ((contDiff_piLp_apply 2).comp ((projG 2).comp contDiff_fst))
    ((contDiff_piLp_apply 2).comp (contDiff_snd.comp contDiff_snd))

/-- Stacked one-step GRU transition $h_{t+1} = \phi_{\mathrm{step}}(W h_t, W_{\mathrm{in}} x_{t+1},
h_t)$. -/
noncomputable def gruStackedStep (h : EuclideanSpace ℝ (Fin n_h)) (x : EuclideanSpace ℝ (Fin n_in))
    (θ : GRUParams n_h n_in) : EuclideanSpace ℝ (Fin n_h) :=
  gruPhiStep (gruGateBlocks (θ.fst *ᵥ h.ofLp)) (gruGateBlocks (θ.snd *ᵥ x.ofLp)) h

/-- Global implicit GRU constraint with initial hidden state $h_{\mathrm{init}}$. -/
noncomputable def gruConstraint (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) :
    RecurrentSpace n_x n_t n_h → RecurrentSpace n_x n_t n_in →
      GRUParams n_h n_in → RecurrentSpace n_x n_t n_h :=
  recurrentInitConstraint gruStackedStep hInit

/-- Weight-free trajectory gating map across pre-activation matrices $Q, P$. -/
noncomputable def gruTrajectoryMap (hPrev : RecurrentSpace n_x n_t n_h)
    (Q P : Matrix (Fin n_x × Fin n_t) (Fin 3 × Fin n_h) ℝ) : RecurrentSpace n_x n_t n_h :=
  RecurrentSpace.ofFn fun j t ↦
    gruPhiStep (gruGateBlocks (Q (j, t))) (gruGateBlocks (P (j, t))) (hPrev j t)

private theorem gruConstraint_eq_sub_gruTrajectoryMap
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (θ : GRUParams n_h n_in) :
    gruConstraint hInit h x θ = h - gruTrajectoryMap (preHiddenTrajectory hInit h)
      (recurrentMatrix (preHiddenTrajectory hInit h) * θ.fstᵀ) (recurrentMatrix x * θ.sndᵀ) := by
  refine RecurrentSpace.ext fun j t ↦ ?_
  have hQ : (recurrentMatrix (preHiddenTrajectory hInit h) * θ.fstᵀ) (j, t) =
      θ.fst *ᵥ (preHiddenTrajectory hInit h j t).ofLp := by
    ext gi; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hP : (recurrentMatrix x * θ.sndᵀ) (j, t) = θ.snd *ᵥ (x j t).ofLp := by
    ext gi; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  simp [gruConstraint, gruStackedStep, gruTrajectoryMap, hQ, hP]

private theorem contDiff_gruTrajectoryMap {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ∞) (hPrev : RecurrentSpace n_x n_t n_h)
    {gQ gP : Y → Matrix (Fin n_x × Fin n_t) (Fin 3 × Fin n_h) ℝ}
    (hQ : ContDiff ℝ n gQ) (hP : ContDiff ℝ n gP) :
    ContDiff ℝ n (fun y ↦ gruTrajectoryMap hPrev (gQ y) (gP y)) :=
  contDiff_recurrentSpace fun j t i ↦ contDiff_gruGateScalar
    ((matrixEntryCLM (j, t) ((0 : Fin 3), i)).contDiff.comp hP)
    ((matrixEntryCLM (j, t) ((0 : Fin 3), i)).contDiff.comp hQ)
    ((matrixEntryCLM (j, t) ((1 : Fin 3), i)).contDiff.comp hP)
    ((matrixEntryCLM (j, t) ((1 : Fin 3), i)).contDiff.comp hQ)
    ((matrixEntryCLM (j, t) ((2 : Fin 3), i)).contDiff.comp hP)
    ((matrixEntryCLM (j, t) ((2 : Fin 3), i)).contDiff.comp hQ)
    (contDiff_const (c := hPrev j t i))

/-- Unconditional invertibility of `stateJacobian (gruConstraint hInit)`. -/
theorem isInvertible_stateJacobian_gruConstraint (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : GRUParams n_h n_in) :
    (stateJacobian (gruConstraint hInit) h x θ).IsInvertible := by
  refine isInvertible_stateJacobian_recurrentInitConstraint (fun z u θ' ↦ ?_) hInit h x θ
  have hc : ContDiff ℝ (1 : ℕ∞)
      (fun z' : EuclideanSpace ℝ (Fin n_h) ↦ gruStackedStep z' u θ') := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    have hq : ∀ g : Fin 3, ContDiff ℝ (1 : ℕ∞)
        (fun z' : EuclideanSpace ℝ (Fin n_h) ↦ (θ'.fst *ᵥ z'.ofLp) (g, i)) := fun g ↦ by
      rw [show (fun z' : EuclideanSpace ℝ (Fin n_h) ↦ (θ'.fst *ᵥ z'.ofLp) (g, i)) =
          fun z' ↦ ∑ k : Fin n_h, θ'.fst (g, i) k * z' k by
        ext z'; simp [Matrix.mulVec, dotProduct]]
      exact ContDiff.sum fun _ _ ↦ contDiff_const.mul (contDiff_piLp_apply 2)
    exact contDiff_gruGateScalar contDiff_const (hq 0) contDiff_const (hq 1) contDiff_const (hq 2)
      (contDiff_piLp_apply 2)
  exact hc.differentiable one_ne_zero z

/-- Recurrent-weight channel propagator
$\mathcal{P}_q := \mathcal{P} \circ D_Q \Phi_{\mathrm{GRU}}$. -/
noncomputable def gruRecChannelPropagator (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : GRUParams n_h n_in) :
    Matrix (Fin n_x × Fin n_t) (Fin 3 × Fin n_h) ℝ →L[ℝ] RecurrentSpace n_x n_t n_h :=
  let hPrev := preHiddenTrajectory hInit h
  (propagator (gruConstraint hInit) h x θ).comp (fderiv ℝ
    (fun Q ↦ gruTrajectoryMap hPrev Q (recurrentMatrix x * θ.sndᵀ))
    (recurrentMatrix hPrev * θ.fstᵀ))

/-- Input-weight channel propagator $\mathcal{P}_p := \mathcal{P} \circ D_P \Phi_{\mathrm{GRU}}$. -/
noncomputable def gruInChannelPropagator (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : GRUParams n_h n_in) :
    Matrix (Fin n_x × Fin n_t) (Fin 3 × Fin n_h) ℝ →L[ℝ] RecurrentSpace n_x n_t n_h :=
  let hPrev := preHiddenTrajectory hInit h
  (propagator (gruConstraint hInit) h x θ).comp (fderiv ℝ
    (fun P ↦ gruTrajectoryMap hPrev (recurrentMatrix hPrev * θ.fstᵀ) P)
    (recurrentMatrix x * θ.sndᵀ))

/-- **Exact Two-Channel GRU Global NTK Formula**:
$\mathrm{NTK}_{\mathrm{GRU}} = \mathcal{P}_q (H_- H_-^\top \otimes I_{3 n_h}) \mathcal{P}_q^* +
\mathcal{P}_p (X X^\top \otimes I_{3 n_h}) \mathcal{P}_p^*$. -/
theorem globalNTK_gruConstraint_eq_twoChannelNTK (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h))
    (h : RecurrentSpace n_x n_t n_h) (x : RecurrentSpace n_x n_t n_in) (θ : GRUParams n_h n_in) :
    globalNTK (gruConstraint hInit) h x θ = twoChannelNTK
      (gruRecChannelPropagator hInit h x θ) (recurrentMatrix (preHiddenTrajectory hInit h))
      (gruInChannelPropagator hInit h x θ) (recurrentMatrix x) := by
  let hPrev := preHiddenTrajectory hInit h
  let H_prev := recurrentMatrix hPrev; let X_mat := recurrentMatrix x
  have hDiff : DifferentiableAt ℝ (fun θ' ↦ gruConstraint hInit h x θ')
      (toLp 2 (θ.fst, θ.snd)) := by
    rw [show (fun θ' ↦ gruConstraint hInit h x θ') = fun θ' : GRUParams n_h n_in ↦
        h - gruTrajectoryMap hPrev (H_prev * θ'.fstᵀ) (X_mat * θ'.sndᵀ)
      from funext (gruConstraint_eq_sub_gruTrajectoryMap hInit h x)]
    exact (contDiff_const.sub (contDiff_gruTrajectoryMap 1 hPrev
      (contDiff_const_mul_transpose H_prev contDiff_withLp_fst)
      (contDiff_const_mul_transpose X_mat contDiff_withLp_snd))).differentiable one_ne_zero _
  have hCh₁ : (propagator (gruConstraint hInit) h x (toLp 2 (θ.fst, θ.snd))).comp
      (paramJacobian (freezeRight (gruConstraint hInit) θ.snd) h x θ.fst) =
      (gruRecChannelPropagator hInit h x θ).comp (weightActionCLM H_prev) := by
    have hQDiff : DifferentiableAt ℝ (fun Q ↦ gruTrajectoryMap hPrev Q (X_mat * θ.sndᵀ))
        (H_prev * θ.fstᵀ + 0) := by
      rw [add_zero]; exact (contDiff_gruTrajectoryMap 1 hPrev contDiff_id
        (contDiff_const (c := X_mat * θ.sndᵀ))).differentiable one_ne_zero _
    rw [paramJacobian_def, show (fun W' ↦ freezeRight (gruConstraint hInit) θ.snd h x W') =
        fun W' ↦ h - gruTrajectoryMap hPrev (H_prev * W'ᵀ + 0) (X_mat * θ.sndᵀ) by
      ext W' j t i; rw [add_zero]; exact congr_arg (fun z ↦ z j t i)
        (gruConstraint_eq_sub_gruTrajectoryMap hInit h x (toLp 2 (W', θ.snd))),
      fderiv_sub_comp_mul_transpose_add h hQDiff, add_zero, ← ContinuousLinearMap.comp_assoc]; rfl
  have hCh₂ : (propagator (gruConstraint hInit) h x (toLp 2 (θ.fst, θ.snd))).comp
      (paramJacobian (freezeLeft (gruConstraint hInit) θ.fst) h x θ.snd) =
      (gruInChannelPropagator hInit h x θ).comp (weightActionCLM X_mat) := by
    have hPDiff : DifferentiableAt ℝ (fun P ↦ gruTrajectoryMap hPrev (H_prev * θ.fstᵀ) P)
        (X_mat * θ.sndᵀ + 0) := by
      rw [add_zero]; exact (contDiff_gruTrajectoryMap 1 hPrev
        (contDiff_const (c := H_prev * θ.fstᵀ)) contDiff_id).differentiable one_ne_zero _
    rw [paramJacobian_def, show (fun U ↦ freezeLeft (gruConstraint hInit) θ.fst h x U) =
        fun U ↦ h - gruTrajectoryMap hPrev (H_prev * θ.fstᵀ) (X_mat * Uᵀ + 0) by
      ext U j t i; rw [add_zero]; exact congr_arg (fun z ↦ z j t i)
        (gruConstraint_eq_sub_gruTrajectoryMap hInit h x (toLp 2 (θ.fst, U))),
      fderiv_sub_comp_mul_transpose_add h hPDiff, add_zero, ← ContinuousLinearMap.comp_assoc]; rfl
  exact globalNTK_eq_twoChannelNTK hDiff hCh₁ hCh₂

/-- **Loewner Bound for the GRU Global NTK** by the concatenated Kronecker core. -/
theorem inner_globalNTK_gruConstraint_le_concatChannel
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (θ : GRUParams n_h n_in) (e : RecurrentSpace n_x n_t n_h) :
    let P_cat := concatChannelPropagator
      (gruRecChannelPropagator hInit h x θ) (gruInChannelPropagator hInit h x θ)
    let V := jointWeightSiteMatrix (preHiddenTrajectory hInit h) x
    ⟪e, globalNTK (gruConstraint hInit) h x θ e⟫ ≤
      ⟪e, P_cat.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_cat)) e⟫ := by
  dsimp only; rw [globalNTK_gruConstraint_eq_twoChannelNTK, jointWeightSiteMatrix_def]
  exact inner_twoChannelNTK_le_concatChannel _ _ _ _ e

/-- **Universal Joint Weight-Site Rank Bound for the GRU Global NTK**:
$\mathrm{rank}(\mathrm{NTK}_{\mathrm{GRU}}) \le 6 n_h \cdot \mathrm{rank}(V)$. -/
theorem finrank_range_globalNTK_gruConstraint_le_joint
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (θ : GRUParams n_h n_in) :
    Module.finrank ℝ (LinearMap.range (globalNTK (gruConstraint hInit) h x θ).toLinearMap) ≤
      6 * n_h * (jointWeightSiteMatrix (preHiddenTrajectory hInit h) x).rank := by
  rw [globalNTK_gruConstraint_eq_twoChannelNTK]
  refine (finrank_range_twoChannelNTK_le_fromCols _ _ _ _).trans_eq ?_
  rw [← jointWeightSiteMatrix_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring

/-- **Separate-Channel Rank Bound for the GRU Global NTK**:
$\mathrm{rank}(\mathrm{NTK}_{\mathrm{GRU}}) \le 3 n_h \cdot \mathrm{rank}(H_-) +
3 n_h \cdot \mathrm{rank}(X)$. -/
theorem finrank_range_globalNTK_gruConstraint_le_sum
    (hInit : Fin n_x → EuclideanSpace ℝ (Fin n_h)) (h : RecurrentSpace n_x n_t n_h)
    (x : RecurrentSpace n_x n_t n_in) (θ : GRUParams n_h n_in) :
    Module.finrank ℝ (LinearMap.range (globalNTK (gruConstraint hInit) h x θ).toLinearMap) ≤
      3 * n_h * (recurrentMatrix (preHiddenTrajectory hInit h)).rank +
        3 * n_h * (recurrentMatrix x).rank := by
  rw [globalNTK_gruConstraint_eq_twoChannelNTK]
  refine (finrank_range_twoChannelNTK_le_add _ _ _ _).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **Concrete GRU Two-Channel vs. Merged-Core Witness (`1/4` vs. `5/16`)**: at
$n_x = n_t = n_h = n_{\mathrm{in}} = 1$, $h_{\mathrm{init}} = 0$, $x = 1$, $W = W_{\mathrm{in}} =
0$, `globalNTK = (1 / 4) • id` whereas the merged-core sum equals `(5 / 16) • id ≠ (1 / 4) • id`.
-/
theorem gru_two_channel_vs_merged_core_witness :
    let hInit : Fin 1 → EuclideanSpace ℝ (Fin 1) := 0; let h₀ : RecurrentSpace 1 1 1 := 0
    let x₀ : RecurrentSpace 1 1 1 := RecurrentSpace.ofFn fun _ _ ↦ toLp 2 fun _ ↦ (1 : ℝ)
    let θ₀ : GRUParams 1 1 := 0; let V := jointWeightSiteMatrix (preHiddenTrajectory hInit h₀) x₀
    let P_q := gruRecChannelPropagator hInit h₀ x₀ θ₀
    let P_p := gruInChannelPropagator hInit h₀ x₀ θ₀
    let mergedNTK := P_q.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_q)) +
      P_p.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_p))
    gruConstraint hInit h₀ x₀ θ₀ = 0 ∧
      ContDiffAt ℝ 1 (uncurriedConstraint (gruConstraint hInit) x₀) (θ₀, h₀) ∧
      (stateJacobian (gruConstraint hInit) h₀ x₀ θ₀).IsInvertible ∧
      (∀ Z : Matrix (Fin 1 × Fin 1) (Fin 3 × Fin 1) ℝ,
        P_q Z 0 0 0 = (1 / 4 : ℝ) * Z (0, 0) (2, 0)) ∧
      (∀ Z : Matrix (Fin 1 × Fin 1) (Fin 3 × Fin 1) ℝ,
        P_p Z 0 0 0 = (1 / 2 : ℝ) * Z (0, 0) (2, 0)) ∧
      globalNTK (gruConstraint hInit) h₀ x₀ θ₀ =
        (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (RecurrentSpace 1 1 1) ∧
      mergedNTK = (5 / 16 : ℝ) • ContinuousLinearMap.id ℝ (RecurrentSpace 1 1 1) ∧
      mergedNTK ≠ globalNTK (gruConstraint hInit) h₀ x₀ θ₀ := by
  intro hInit h₀ x₀ θ₀ V P_q P_p mergedNTK
  have hPre : ∀ h : RecurrentSpace 1 1 1, preHiddenTrajectory hInit h = 0 := fun h ↦
    RecurrentSpace.ext fun j t ↦ by rw [Subsingleton.elim j 0, Subsingleton.elim t 0]; simp [hInit]
  have hH0 : recurrentMatrix (0 : RecurrentSpace 1 1 1) = 0 := by ext ⟨_, _⟩ _; rfl
  have hEq0 : gruConstraint hInit h₀ x₀ θ₀ = 0 := by
    refine RecurrentSpace.ext fun j t ↦ ?_; ext i
    rw [Subsingleton.elim j 0, Subsingleton.elim t 0, Subsingleton.elim i 0]
    simp [gruConstraint, gruStackedStep, gruPhiStep, hInit, h₀, θ₀, Real.tanh_zero]
  have hUnc : ContDiff ℝ (1 : ℕ∞) (uncurriedConstraint (gruConstraint hInit) x₀) := by
    rw [show uncurriedConstraint (gruConstraint hInit) x₀ =
        fun p : GRUParams 1 1 × RecurrentSpace 1 1 1 ↦
          p.2 - gruTrajectoryMap 0 0 (recurrentMatrix x₀ * p.1.sndᵀ) by
      ext ⟨θ, h⟩ j t i; rw [uncurriedConstraint_apply, gruConstraint_eq_sub_gruTrajectoryMap, hPre,
        hH0, Matrix.zero_mul]]
    exact contDiff_snd.sub (contDiff_gruTrajectoryMap 1 0 (contDiff_const (c := 0))
      (contDiff_const_mul_transpose (recurrentMatrix x₀) (contDiff_withLp_snd.comp contDiff_fst)))
  have hProp : propagator (gruConstraint hInit) h₀ x₀ θ₀ =
      ContinuousLinearMap.id ℝ (RecurrentSpace 1 1 1) := by
    rw [propagator_def, show stateJacobian (gruConstraint hInit) h₀ x₀ θ₀ =
        ContinuousLinearMap.id ℝ (RecurrentSpace 1 1 1) by
      rw [stateJacobian_def, show (fun h ↦ gruConstraint hInit h x₀ θ₀) =
          fun h : RecurrentSpace 1 1 1 ↦ h - gruTrajectoryMap 0 0 0 by
        ext h j t i; rw [gruConstraint_eq_sub_gruTrajectoryMap, hPre]; simp [θ₀]]
      exact ((hasFDerivAt_id h₀).sub_const _).fderiv, ContinuousLinearMap.inverse_id]
  let ev := (PiLp.proj (p := 2) (β := fun _ : Fin 1 ↦ ℝ) 0).comp (RecurrentSpace.evalCLM 1 1 1 0 0)
  have hd_lin (a : ℝ) : HasDerivAt (fun t : ℝ ↦ t * a) a 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const a).congr_deriv (one_mul a)
  have hsig_lin (a : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.sigmoid (t * a)) ((1 / 4 : ℝ) * a) 0 := by
    rw [show (fun t : ℝ ↦ Real.sigmoid (t * a)) = Real.sigmoid ∘ fun t ↦ t * a from rfl]
    exact ((Real.hasDerivAt_sigmoid 0).comp_of_eq (0 : ℝ) (hd_lin a)
      (zero_mul a).symm).congr_deriv (by rw [Real.sigmoid_zero]; ring)
  have htanh_lin (a : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.tanh (t * a)) a 0 := by
    rw [show (fun t : ℝ ↦ Real.tanh (t * a)) = Real.tanh ∘ fun t ↦ t * a from rfl]
    exact ((Real.hasDerivAt_tanh 0).comp_of_eq (0 : ℝ) (hd_lin a)
      (zero_mul a).symm).congr_deriv (by rw [Real.cosh_zero]; ring)
  have h1msig (a : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - Real.sigmoid (t * a)) (-((1 / 4 : ℝ) * a)) 0 :=
    (hsig_lin a).const_sub 1
  have h1D_q (z₀ z₁ z₂ : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 - Real.sigmoid (t * z₁)) *
      Real.tanh (Real.sigmoid (t * z₀) * (t * z₂))) ((1 / 4 : ℝ) * z₂) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ Real.sigmoid (t * z₀) * (t * z₂)) ((1 / 2 : ℝ) * z₂) 0 :=
      ((hsig_lin z₀).fun_mul (hd_lin z₂)).congr_deriv
        (by simp only [zero_mul, Real.sigmoid_zero]; ring)
    have htanh : HasDerivAt (fun t : ℝ ↦ Real.tanh (Real.sigmoid (t * z₀) * (t * z₂)))
        ((1 / 2 : ℝ) * z₂) 0 := by
      rw [show (fun t : ℝ ↦ Real.tanh (Real.sigmoid (t * z₀) * (t * z₂))) =
          Real.tanh ∘ fun t ↦ Real.sigmoid (t * z₀) * (t * z₂) from rfl]
      exact ((Real.hasDerivAt_tanh 0).comp_of_eq (0 : ℝ) hinner
        (by simp only [zero_mul, mul_zero])).congr_deriv (by rw [Real.cosh_zero]; ring)
    exact ((h1msig z₁).fun_mul htanh).congr_deriv
      (by simp only [zero_mul, mul_zero, Real.tanh_zero, Real.sigmoid_zero]; ring)
  have h1D_p (z₁ z₂ : ℝ) : HasDerivAt
      (fun t : ℝ ↦ (1 - Real.sigmoid (t * z₁)) * Real.tanh (t * z₂)) ((1 / 2 : ℝ) * z₂) 0 :=
    ((h1msig z₁).fun_mul (htanh_lin z₂)).congr_deriv
      (by simp only [zero_mul, Real.tanh_zero, Real.sigmoid_zero]; ring)
  have hdir {Φ : Matrix (Fin 1 × Fin 1) (Fin 3 × Fin 1) ℝ → RecurrentSpace 1 1 1}
      {Z : Matrix (Fin 1 × Fin 1) (Fin 3 × Fin 1) ℝ} {c : ℝ}
      (hΦ : DifferentiableAt ℝ Φ 0) (h1D : HasDerivAt (fun t : ℝ ↦ Φ (t • Z) 0 0 0) c 0) :
      fderiv ℝ Φ 0 Z 0 0 0 = c :=
    ((ev.hasFDerivAt.comp 0 hΦ.hasFDerivAt).comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id (0 : ℝ)).smul_const _).congr_deriv (one_smul ℝ _))
      (zero_smul ℝ _).symm).unique h1D
  have hPq_val (Z : Matrix (Fin 1 × Fin 1) (Fin 3 × Fin 1) ℝ) :
      P_q Z 0 0 0 = (1 / 4 : ℝ) * Z (0, 0) (2, 0) := by
    dsimp only [P_q, gruRecChannelPropagator]
    rw [hProp, ContinuousLinearMap.id_comp, show recurrentMatrix x₀ * θ₀.sndᵀ = 0 by simp [θ₀],
      show recurrentMatrix (preHiddenTrajectory hInit h₀) * θ₀.fstᵀ = 0 by simp [θ₀], hPre h₀]
    refine hdir ((contDiff_gruTrajectoryMap 1 0 contDiff_id
      (contDiff_const (c := 0))).differentiable one_ne_zero 0) ?_
    rw [show (fun t : ℝ ↦ gruTrajectoryMap (0 : RecurrentSpace 1 1 1) (t • Z) 0 0 0 0) =
        fun t ↦ (1 - Real.sigmoid (t * Z (0, 0) (1, 0))) *
          Real.tanh (Real.sigmoid (t * Z (0, 0) (0, 0)) * (t * Z (0, 0) (2, 0))) by
      ext t; simp [gruTrajectoryMap, gruPhiStep]]
    exact h1D_q (Z (0, 0) (0, 0)) (Z (0, 0) (1, 0)) (Z (0, 0) (2, 0))
  have hPp_val (Z : Matrix (Fin 1 × Fin 1) (Fin 3 × Fin 1) ℝ) :
      P_p Z 0 0 0 = (1 / 2 : ℝ) * Z (0, 0) (2, 0) := by
    dsimp only [P_p, gruInChannelPropagator]
    rw [hProp, ContinuousLinearMap.id_comp, show recurrentMatrix x₀ * θ₀.sndᵀ = 0 by simp [θ₀],
      show recurrentMatrix (preHiddenTrajectory hInit h₀) * θ₀.fstᵀ = 0 by simp [θ₀], hPre h₀]
    refine hdir ((contDiff_gruTrajectoryMap 1 0 (contDiff_const (c := 0))
      contDiff_id).differentiable one_ne_zero 0) ?_
    rw [show (fun t : ℝ ↦ gruTrajectoryMap (0 : RecurrentSpace 1 1 1) 0 (t • Z) 0 0 0) =
        fun t ↦ (1 - Real.sigmoid (t * Z (0, 0) (1, 0))) * Real.tanh (t * Z (0, 0) (2, 0)) by
      ext t; simp [gruTrajectoryMap, gruPhiStep]]
    exact h1D_p (Z (0, 0) (1, 0)) (Z (0, 0) (2, 0))
  have hadj_of_scale (P_ch : Matrix (Fin 1 × Fin 1) (Fin 3 × Fin 1) ℝ →L[ℝ] RecurrentSpace 1 1 1)
      (c : ℝ) (hP : ∀ Z, P_ch Z 0 0 0 = c * Z (0, 0) (2, 0))
      (e : RecurrentSpace 1 1 1) (jt : Fin 1 × Fin 1) (gi : Fin 3 × Fin 1) :
      ContinuousLinearMap.adjoint P_ch e jt gi = if gi.1 = 2 then c * e 0 0 0 else 0 := by
    let M : Matrix (Fin 1 × Fin 1) (Fin 3 × Fin 1) ℝ :=
      Matrix.of fun _ gi' ↦ if gi'.1 = 2 then c * e 0 0 0 else 0
    have hM0 : M (0, 0) (0, 0) = 0 := (by simp [M]); have hM1 : M (0, 0) (1, 0) = 0 := by simp [M]
    have hM2 : M (0, 0) (2, 0) = c * e 0 0 0 := by simp [M]
    suffices ContinuousLinearMap.adjoint P_ch e = M by rw [this]; rfl
    refine ext_inner_left ℝ fun Z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, RecurrentSpace.inner_eq_sum, frobenius_inner_apply]
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three,
      Fin.isValue, RCLike.inner_apply, conj_trivial, hP, hM0, hM1, hM2]; ring
  have hKH : kroneckerCoreCLM (ν := Fin 3 × Fin 1)
      (recurrentMatrix (preHiddenTrajectory hInit h₀)) = 0 := by
    ext Z jt _; simp [hPre h₀, hH0, kroneckerCoreCLM_apply]
  have hKX : kroneckerCoreCLM (ν := Fin 3 × Fin 1) (recurrentMatrix x₀) =
      ContinuousLinearMap.id ℝ _ := by
    have hX1 : recurrentMatrix x₀ * (recurrentMatrix x₀)ᵀ = 1 := by
      ext ⟨j₁, t₁⟩ ⟨j₂, t₂⟩; rw [Subsingleton.elim j₁ 0, Subsingleton.elim t₁ 0,
        Subsingleton.elim j₂ 0, Subsingleton.elim t₂ 0]; simp [x₀, Matrix.mul_apply]
    ext Z _ _; simp [kroneckerCoreCLM_apply, hX1]
  have hNTK_true : globalNTK (gruConstraint hInit) h₀ x₀ θ₀ =
      (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (RecurrentSpace 1 1 1) := by
    rw [globalNTK_gruConstraint_eq_twoChannelNTK, twoChannelNTK_def, hKH, hKX]
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, zero_add,
      ContinuousLinearMap.id_comp]
    refine ContinuousLinearMap.ext fun e ↦ RecurrentSpace.ext fun j t ↦ ?_; ext i
    rw [Subsingleton.elim j 0, Subsingleton.elim t 0, Subsingleton.elim i 0]
    change P_p (ContinuousLinearMap.adjoint P_p e) 0 0 0 = (1 / 4 : ℝ) * e 0 0 0
    rw [hPp_val, hadj_of_scale P_p (1 / 2) hPp_val]; simp only [Fin.isValue, ↓reduceIte]; ring
  have hMerged : mergedNTK = (5 / 16 : ℝ) • ContinuousLinearMap.id ℝ (RecurrentSpace 1 1 1) := by
    dsimp only [mergedNTK, V]; rw [kroneckerCoreCLM_jointWeightSiteMatrix, hKH, hKX, zero_add]
    simp only [ContinuousLinearMap.id_comp]
    refine ContinuousLinearMap.ext fun e ↦ RecurrentSpace.ext fun j t ↦ ?_; ext i
    rw [Subsingleton.elim j 0, Subsingleton.elim t 0, Subsingleton.elim i 0]
    change P_q (ContinuousLinearMap.adjoint P_q e) 0 0 0 +
      P_p (ContinuousLinearMap.adjoint P_p e) 0 0 0 = (5 / 16 : ℝ) * e 0 0 0
    rw [hPq_val, hadj_of_scale P_q (1 / 4) hPq_val, hPp_val, hadj_of_scale P_p (1 / 2) hPp_val]
    simp only [Fin.isValue, ↓reduceIte]; ring
  have hNe : mergedNTK ≠ globalNTK (gruConstraint hInit) h₀ x₀ θ₀ := by
    rw [hMerged, hNTK_true]; intro heq
    have hx := congr_arg (fun T : RecurrentSpace 1 1 1 →L[ℝ] RecurrentSpace 1 1 1 ↦ T x₀ 0 0 0) heq
    change (5 / 16 : ℝ) * 1 = (1 / 4 : ℝ) * 1 at hx; norm_num at hx
  exact ⟨hEq0, hUnc.contDiffAt, isInvertible_stateJacobian_gruConstraint hInit h₀ x₀ θ₀,
    hPq_val, hPp_val, hNTK_true, hMerged, hNe⟩

end GRU

end Papers.arxiv_2605_08746
