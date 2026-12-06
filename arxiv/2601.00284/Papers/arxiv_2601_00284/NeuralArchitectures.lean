module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neda Mohammadi, Soham Sarkar, Piotr
   Kokoszka, "Deep learning estimation of the spectral density of functional time series on
   large domains", arXiv:2601.00284 (v1), https://arxiv.org/abs/2601.00284. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Papers.arxiv_2601_00284.Preliminaries

/-!
# Neural Network Architectures in $L^2(\mathcal{Q})$

This module formalizes the complex-valued shallow, deep shared, and general deep neural network
classes $\mathcal{C}^{\mathrm{sh}}$, $\mathcal{C}^{\mathrm{ds}}$, $\mathcal{C}^{\mathrm{d}}$, and
$\mathcal{C}^{\mathrm{nn}}$ (together with the real-readout subclass `InRealNNClass`), depth
lifting from shallow to deep shared networks when $\sigma$ fixes an interval, and shared-bottleneck
separation between $\mathcal{C}^{\mathrm{sh}}$ and bottleneck-1 shared networks from Section 3 of
Neda Mohammadi, Soham Sarkar, and Piotr Kokoszka, *"Deep learning estimation of the spectral
density of functional time series on large domains"* (`arXiv:2601.00284v1`).

## Main declarations

* `ShallowNetwork`, `HiddenLayers`, `DeepSharedNetwork`, `DeepNetwork`: parameterizations and
  evaluations of complex-readout shallow, deep shared, and general deep multilayer perceptrons
  connected to `NeuralNetwork.ANN`, `NeuralNetwork.ANN.singleHiddenLayer`, and
  `NeuralNetwork.ANNChain`.
* `InShallowClass`, `InDeepSharedClassAt`, `InDeepSharedClass`, `InDeepClassAt`, `InDeepClass`,
  `ArchKind`, `InNNClass`, `InRealNNClass`: the $L^2(\mathcal{Q})$ network classes
  $\mathcal{C}^{\mathrm{sh}}$, $\mathcal{C}^{\mathrm{ds}}$, $\mathcal{C}^{\mathrm{d}}$, and
  $\mathcal{C}^{\mathrm{nn}}$, together with depth-1 equivalences and zero/scalar closure lemmas.
* `inDeepSharedClass_of_inShallowClass_of_id_fixed`,
  `exists_inShallowClass_not_deepShared_bottleneck_one`: depth-lifting and shared-bottleneck
  separation on $\overline{B(0, 2)} \subseteq \mathbb{R}^2$.

## Source correspondence

* `spectral_NN.tex` (Section 3, lines 466–514; Remark 3.1, lines 616–627; proof of Proposition A.1,
  lines 1226–1227):
  Eq. (3.1), Eq. (3.2), `InShallowClass`, `InDeepSharedClass`, `InDeepClass`, `InNNClass`,
  `InRealNNClass`.

## Formalization Notes

* **Deep network depth indexing (Eqs. (3.1)–(3.2) vs. prose and Proposition A.1)**: Eqs. (3.1)–(3.2)
  write $J \ge 1$ hidden layers $u_1, \dots, u_J$ plus an output layer ($J + 1$ total layers),
  whereas line 489 describes depth $J$ with $J - 1$ shared hidden layers and lines 1226–1227 assert
  $\mathcal{C}^{\mathrm{sh}} \subseteq \mathcal{C}^{\mathrm{nn}}$ for any activation $\sigma$
  (requiring $0$ hidden layers when $J = 1$). `DeepSharedNetwork` and `DeepNetwork` use the
  total-depth convention `hidden.numHidden + 1 = J`, so `J = 1` recovers
  $\mathcal{C}^{\mathrm{sh}}$ while `J + 1` ($J \ge 1$) matches literal Eqs. (3.1)–(3.2).
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### Section 1: Neural Network Architectures $\mathcal{C}^{\mathrm{sh}}$,
$\mathcal{C}^{\mathrm{ds}}$, $\mathcal{C}^{\mathrm{d}}$, and $\mathcal{C}^{\mathrm{nn}}$ -/

section Architectures

private def castEuclid {m n : ℕ} (h : m = n) (v : EuclideanDomain m) : EuclideanDomain n :=
  WithLp.toLp 2 (NeuralNetwork.castVec h.symm v.ofLp)

private theorem inner_castEuclid_symm {m n : ℕ} (h : m = n) (w : EuclideanDomain m)
    (u : EuclideanDomain n) : ⟪castEuclid h w, u⟫_ℝ = ⟪w, castEuclid h.symm u⟫_ℝ := by
  subst h; rfl

/-- Complex-readout shallow neural network on $\mathbb{R}^d$ with $R$ branches:
$\mathfrak{g}(u) = \sum_{r=1}^R c_r \sigma(\langle w_r, u \rangle_{\mathbb{R}} + b_r)$. -/
@[ext]
structure ShallowNetwork (d R : ℕ) where
  /-- Input weight vectors $w_r \in \mathbb{R}^d$. -/
  w : Fin R → EuclideanDomain d
  /-- Output-layer scalar biases $b_r \in \mathbb{R}$. -/
  b : Fin R → ℝ
  /-- Complex output coefficients $c_r \in \mathbb{C}$. -/
  c : Fin R → ℂ

/-- Pointwise evaluation of a complex-readout shallow network on $\mathbb{R}^d$. -/
noncomputable def ShallowNetwork.eval {d R : ℕ} (P : ShallowNetwork d R) (σ : ℝ → ℝ)
    (u : EuclideanDomain d) : ℂ :=
  ∑ r : Fin R, P.c r * (σ (⟪P.w r, u⟫_ℝ + P.b r) : ℂ)

theorem ShallowNetwork.eval_def {d R : ℕ} (P : ShallowNetwork d R) (σ : ℝ → ℝ) :
    P.eval σ = fun u ↦ ∑ r : Fin R, P.c r * (σ (⟪P.w r, u⟫_ℝ + P.b r) : ℂ) := by rfl
@[simp] theorem ShallowNetwork.eval_apply {d R : ℕ} (P : ShallowNetwork d R)
    (σ : ℝ → ℝ) (u : EuclideanDomain d) :
    P.eval σ u = ∑ r : Fin R, P.c r * (σ (⟪P.w r, u⟫_ℝ + P.b r) : ℂ) := by rfl

/-- Canonical real-part `NeuralNetwork.ANN` (`ANN.singleHiddenLayer` with zero outer bias). -/
@[expose] def ShallowNetwork.toRealANN {d R : ℕ} (P : ShallowNetwork d R) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.singleHiddenLayer (Matrix.of fun r j ↦ (P.w r).ofLp j) P.b
    (fun r ↦ (P.c r).re) 0

theorem ShallowNetwork.toRealANN_def {d R : ℕ} (P : ShallowNetwork d R) :
    P.toRealANN = NeuralNetwork.ANN.singleHiddenLayer (Matrix.of fun r j ↦ (P.w r).ofLp j) P.b
      (fun r ↦ (P.c r).re) 0 := by rfl

/-- Canonical imaginary-part `NeuralNetwork.ANN` (`ANN.singleHiddenLayer` with zero outer bias). -/
@[expose] def ShallowNetwork.toImagANN {d R : ℕ} (P : ShallowNetwork d R) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.singleHiddenLayer (Matrix.of fun r j ↦ (P.w r).ofLp j) P.b
    (fun r ↦ (P.c r).im) 0

theorem ShallowNetwork.toImagANN_def {d R : ℕ} (P : ShallowNetwork d R) :
    P.toImagANN = NeuralNetwork.ANN.singleHiddenLayer (Matrix.of fun r j ↦ (P.w r).ofLp j) P.b
      (fun r ↦ (P.c r).im) 0 := by rfl

private theorem mulVec_ofLp_eq_inner {d R : ℕ} (w : Fin R → EuclideanDomain d)
    (u : EuclideanDomain d) (r : Fin R) :
    ((Matrix.of fun r' j ↦ (w r').ofLp j).mulVec u.ofLp) r = ⟪w r, u⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Decomposition of `ShallowNetwork.eval` into real and imaginary `ANN.singleHiddenLayer`
scalar realizations. -/
theorem ShallowNetwork.eval_eq_singleHiddenLayer_re_im {d R : ℕ}
    (P : ShallowNetwork d R) (σ : ℝ → ℝ) (u : EuclideanDomain d) :
    P.eval σ u = ((P.toRealANN.realizeEuclidScalar σ rfl rfl u : ℝ) : ℂ) +
      ((P.toImagANN.realizeEuclidScalar σ rfl rfl u : ℝ) : ℂ) * Complex.I := by
  dsimp only [ShallowNetwork.toRealANN, ShallowNetwork.toImagANN]
  rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer,
    NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer, add_zero, add_zero]
  simp only [eval_apply, mulVec_ofLp_eq_inner, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  conv_lhs => rw [← Complex.re_add_im (P.c r)]
  ring

/-- When all `P.c r` are real, `ShallowNetwork.eval` agrees with `ANN.singleHiddenLayer`. -/
theorem ShallowNetwork.eval_eq_realizeEuclidScalar_of_im_eq_zero {d R : ℕ}
    (P : ShallowNetwork d R) (hc : ∀ r, (P.c r).im = 0) (σ : ℝ → ℝ) (u : EuclideanDomain d) :
    P.eval σ u = ((P.toRealANN.realizeEuclidScalar σ rfl rfl u : ℝ) : ℂ) := by
  rw [P.eval_eq_singleHiddenLayer_re_im]
  dsimp only [ShallowNetwork.toImagANN]
  rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer]; simp [hc]

/-- Embed `ANN.singleHiddenLayer W₁ b₁ w₂ b₂` into `ShallowNetwork d (N + 1)` via a
zero-weight unit at `x₀` where `σ x₀ ≠ 0`. -/
noncomputable def ShallowNetwork.ofSingleHiddenLayer {d N : ℕ}
    (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ x₀ : ℝ) (σ : ℝ → ℝ) :
    ShallowNetwork d (N + 1) :=
  ⟨Fin.snoc (fun r ↦ WithLp.toLp 2 (W₁ r)) 0, Fin.snoc b₁ x₀,
    Fin.snoc (fun r ↦ (w₂ r : ℂ)) (((b₂ / σ x₀ : ℝ) : ℂ))⟩

theorem ShallowNetwork.ofSingleHiddenLayer_def {d N : ℕ}
    (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ x₀ : ℝ) (σ : ℝ → ℝ) :
    ofSingleHiddenLayer W₁ b₁ w₂ b₂ x₀ σ =
      ⟨Fin.snoc (fun r ↦ WithLp.toLp 2 (W₁ r)) 0, Fin.snoc b₁ x₀,
        Fin.snoc (fun r ↦ (w₂ r : ℂ)) (((b₂ / σ x₀ : ℝ) : ℂ))⟩ := by rfl

theorem ShallowNetwork.eval_ofSingleHiddenLayer {d N : ℕ}
    (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) {x₀ : ℝ} {σ : ℝ → ℝ}
    (hσ : σ x₀ ≠ 0) (u : EuclideanDomain d) :
    (ofSingleHiddenLayer W₁ b₁ w₂ b₂ x₀ σ).eval σ u =
      (((NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ rfl rfl u :
        ℝ) : ℂ) := by
  rw [eval_apply, Fin.sum_univ_castSucc, NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer]
  simp only [ofSingleHiddenLayer, Fin.snoc_castSucc, Fin.snoc_last, inner_zero_left, zero_add,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ congrArg ((w₂ r : ℂ) * ·) (congrArg Complex.ofReal
      (congrArg σ (congrArg (· + b₁ r) ?_)))
    simp only [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (u.ofLp j) (W₁ r j)
  · rw [← Complex.ofReal_mul, div_mul_cancel₀ b₂ hσ]

theorem ShallowNetwork.continuous_eval {d R : ℕ} (P : ShallowNetwork d R)
    {σ : ℝ → ℝ} (hσ : Continuous σ) : Continuous (P.eval σ) := by
  have hterm : ∀ r : Fin R,
      Continuous fun u : EuclideanDomain d ↦ P.c r * (σ (⟪P.w r, u⟫_ℝ + P.b r) : ℂ) := fun r ↦
    continuous_const.mul (Complex.continuous_ofReal.comp
      (hσ.comp ((continuous_const.inner (𝕜 := ℝ) continuous_id).add continuous_const)))
  rw [P.eval_def]; fun_prop

/-- Inductively chained affine hidden layers mapping $\mathbb{R}^d$ to $\mathbb{R}^m$. -/
inductive HiddenLayers : ℕ → ℕ → Type
  | nil (d : ℕ) : HiddenLayers d d
  | cons {d k m : ℕ} (head : NeuralNetwork.AffineLayer d k)
      (tail : HiddenLayers k m) : HiddenLayers d m

/-- Number of hidden affine layers in a `HiddenLayers` trunk. -/
def HiddenLayers.numHidden : {d m : ℕ} → HiddenLayers d m → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ tail => tail.numHidden + 1

@[simp] theorem HiddenLayers.numHidden_nil (d : ℕ) : (HiddenLayers.nil d).numHidden = 0 := by rfl
@[simp] theorem HiddenLayers.numHidden_cons {d k m : ℕ} (head : NeuralNetwork.AffineLayer d k)
    (tail : HiddenLayers k m) :
    (HiddenLayers.cons head tail).numHidden = tail.numHidden + 1 := by rfl

/-- Positivity of every hidden layer width $d_1, \dots, d_K \ge 1$. -/
def HiddenLayers.HasPosWidths : {d m : ℕ} → HiddenLayers d m → Prop
  | _, _, .nil _ => True
  | _, _, @cons _ k _ _ tail => 0 < k ∧ tail.HasPosWidths

@[simp] theorem HiddenLayers.hasPosWidths_nil (d : ℕ) : (HiddenLayers.nil d).HasPosWidths := by
  trivial
@[simp] theorem HiddenLayers.hasPosWidths_cons {d k m : ℕ} (head : NeuralNetwork.AffineLayer d k)
    (tail : HiddenLayers k m) :
    (HiddenLayers.cons head tail).HasPosWidths ↔ 0 < k ∧ tail.HasPosWidths := by rfl

/-- Recursive feature evaluation $u_1 = \sigma(W_1 u + B_1)$,
$u_{j+1} = \sigma(W_{j+1} u_j + B_{j+1})$. -/
def HiddenLayers.eval : {d m : ℕ} → HiddenLayers d m → (ℝ → ℝ) →
    EuclideanDomain d → EuclideanDomain m
  | _, _, .nil _, _, u => u
  | _, _, .cons head tail, σ, u =>
    tail.eval σ (WithLp.toLp 2 (NeuralNetwork.multidimAct σ (head.eval u.ofLp)))

@[simp] theorem HiddenLayers.eval_nil (d : ℕ) (σ : ℝ → ℝ) (u : EuclideanDomain d) :
    (HiddenLayers.nil d).eval σ u = u := by rfl
@[simp] theorem HiddenLayers.eval_cons {d k m : ℕ} (head : NeuralNetwork.AffineLayer d k)
    (tail : HiddenLayers k m) (σ : ℝ → ℝ) (u : EuclideanDomain d) :
    (HiddenLayers.cons head tail).eval σ u =
      tail.eval σ (WithLp.toLp 2 (NeuralNetwork.multidimAct σ (head.eval u.ofLp))) := by rfl

theorem HiddenLayers.dim_eq_of_numHidden_eq_zero : {d m : ℕ} → (H : HiddenLayers d m) →
    H.numHidden = 0 → d = m
  | _, _, .nil _, _ => rfl
  | _, _, .cons _ _, h => absurd h (Nat.succ_ne_zero _)

private theorem HiddenLayers.eval_eq_castEuclid : {d m : ℕ} → (H : HiddenLayers d m) →
    (h : H.numHidden = 0) → (σ : ℝ → ℝ) → (u : EuclideanDomain d) →
    H.eval σ u = castEuclid (H.dim_eq_of_numHidden_eq_zero h) u
  | _, _, .nil _, _, _, _ => rfl
  | _, _, .cons _ _, h, _, _ => absurd h (Nat.succ_ne_zero _)

/-- Canonical `NeuralNetwork.ANNChain d 1` formed by attaching output `(w, b)` to `H`. -/
def HiddenLayers.toANNChain : {d m : ℕ} → HiddenLayers d m → EuclideanDomain m → ℝ →
    NeuralNetwork.ANNChain d 1
  | _, _, .nil _, w, b => .single ⟨Matrix.of fun _ j ↦ w.ofLp j, fun _ ↦ b⟩
  | _, _, .cons head tail, w, b => .cons head (tail.toANNChain w b)

@[simp] theorem HiddenLayers.toANNChain_nil (d : ℕ) (w : EuclideanDomain d) (b : ℝ) :
    (HiddenLayers.nil d).toANNChain w b =
      .single ⟨Matrix.of fun _ j ↦ w.ofLp j, fun _ ↦ b⟩ := by rfl
@[simp] theorem HiddenLayers.toANNChain_cons {d k m : ℕ} (head : NeuralNetwork.AffineLayer d k)
    (tail : HiddenLayers k m) (w : EuclideanDomain m) (b : ℝ) :
    (HiddenLayers.cons head tail).toANNChain w b = .cons head (tail.toANNChain w b) := by rfl

theorem HiddenLayers.realize_toANNChain : {d m : ℕ} → (H : HiddenLayers d m) →
    (w : EuclideanDomain m) → (b : ℝ) → (σ : ℝ → ℝ) → (u : EuclideanDomain d) →
    (H.toANNChain w b).realize σ u.ofLp 0 = ⟪w, H.eval σ u⟫_ℝ + b
  | _, _, .nil _, w, b, σ, u => by
    simp only [toANNChain_nil, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, eval_nil]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (w.ofLp j) (u.ofLp j)
  | _, _, .cons head tail, w, b, σ, u => by
    simp only [toANNChain_cons, NeuralNetwork.ANNChain.realize_cons, eval_cons]
    exact realize_toANNChain tail w b σ
      (WithLp.toLp 2 (NeuralNetwork.multidimAct σ (head.eval u.ofLp)))

/-- Deep shared neural network (Eq. (3.1)) of total depth $J \ge 1$ ($J - 1$ shared hidden layers
plus the final layer). -/
structure DeepSharedNetwork (d J R : ℕ) where
  /-- Output width $d_J$ of the shared hidden trunk. -/
  lastDim : ℕ
  /-- Shared hidden trunk of $J - 1$ affine layers mapping $\mathbb{R}^d \to \mathbb{R}^{d_J}$. -/
  hidden : HiddenLayers d lastDim
  depth_eq : hidden.numHidden + 1 = J
  pos_widths : hidden.HasPosWidths
  /-- Output-layer weight vectors $w_r \in \mathbb{R}^{d_J}$. -/
  w : Fin R → EuclideanDomain lastDim
  /-- Output-layer biases $b_r \in \mathbb{R}$. -/
  b : Fin R → ℝ
  /-- Complex output coefficients $c_r \in \mathbb{C}$. -/
  c : Fin R → ℂ

/-- Pointwise evaluation of a deep shared neural network (Eq. (3.1)). -/
noncomputable def DeepSharedNetwork.eval {d J R : ℕ} (P : DeepSharedNetwork d J R)
    (σ : ℝ → ℝ) (u : EuclideanDomain d) : ℂ :=
  ∑ r : Fin R, P.c r * (σ (⟪P.w r, P.hidden.eval σ u⟫_ℝ + P.b r) : ℂ)

theorem DeepSharedNetwork.eval_def {d J R : ℕ} (P : DeepSharedNetwork d J R) (σ : ℝ → ℝ) :
    P.eval σ = fun u ↦ ∑ r : Fin R, P.c r * (σ (⟪P.w r, P.hidden.eval σ u⟫_ℝ + P.b r) : ℂ) := by
  rfl
@[simp] theorem DeepSharedNetwork.eval_apply {d J R : ℕ} (P : DeepSharedNetwork d J R)
    (σ : ℝ → ℝ) (u : EuclideanDomain d) :
    P.eval σ u = ∑ r : Fin R, P.c r * (σ (⟪P.w r, P.hidden.eval σ u⟫_ℝ + P.b r) : ℂ) := by rfl

/-- General deep neural network (Eq. (3.2)) of total depth $J \ge 1$ ($J - 1$ branch hidden layers
plus the final layer). -/
structure DeepNetwork (d J R : ℕ) where
  /-- Branch-specific final hidden width $d_{J, r}$. -/
  lastDim : Fin R → ℕ
  /-- Branch-specific hidden trunks mapping $\mathbb{R}^d \to \mathbb{R}^{d_{J, r}}$. -/
  hidden : ∀ r : Fin R, HiddenLayers d (lastDim r)
  depth_eq : ∀ r : Fin R, (hidden r).numHidden + 1 = J
  pos_widths : ∀ r : Fin R, (hidden r).HasPosWidths
  /-- Branch-specific output weight vectors $w_r \in \mathbb{R}^{d_{J, r}}$. -/
  w : ∀ r : Fin R, EuclideanDomain (lastDim r)
  /-- Output-layer biases $b_r \in \mathbb{R}$. -/
  b : Fin R → ℝ
  /-- Complex output coefficients $c_r \in \mathbb{C}$. -/
  c : Fin R → ℂ

/-- Pointwise evaluation of a general deep neural network (Eq. (3.2)). -/
noncomputable def DeepNetwork.eval {d J R : ℕ} (P : DeepNetwork d J R) (σ : ℝ → ℝ)
    (u : EuclideanDomain d) : ℂ :=
  ∑ r : Fin R, P.c r * (σ (⟪P.w r, (P.hidden r).eval σ u⟫_ℝ + P.b r) : ℂ)

theorem DeepNetwork.eval_def {d J R : ℕ} (P : DeepNetwork d J R) (σ : ℝ → ℝ) :
    P.eval σ =
      fun u ↦ ∑ r : Fin R, P.c r * (σ (⟪P.w r, (P.hidden r).eval σ u⟫_ℝ + P.b r) : ℂ) := by rfl
@[simp] theorem DeepNetwork.eval_apply {d J R : ℕ} (P : DeepNetwork d J R)
    (σ : ℝ → ℝ) (u : EuclideanDomain d) :
    P.eval σ u = ∑ r : Fin R, P.c r * (σ (⟪P.w r, (P.hidden r).eval σ u⟫_ℝ + P.b r) : ℂ) := by rfl

/-- Canonical embedding of a deep shared network into general deep networks. -/
def DeepSharedNetwork.toDeepNetwork {d J R : ℕ}
    (P : DeepSharedNetwork d J R) : DeepNetwork d J R :=
  ⟨fun _ ↦ P.lastDim, fun _ ↦ P.hidden, fun _ ↦ P.depth_eq, fun _ ↦ P.pos_widths, P.w, P.b, P.c⟩

theorem DeepSharedNetwork.toDeepNetwork_def {d J R : ℕ} (P : DeepSharedNetwork d J R) :
    P.toDeepNetwork =
      ⟨fun _ ↦ P.lastDim, fun _ ↦ P.hidden, fun _ ↦ P.depth_eq, fun _ ↦ P.pos_widths,
        P.w, P.b, P.c⟩ := by rfl
theorem DeepSharedNetwork.eval_toDeepNetwork {d J R : ℕ}
    (P : DeepSharedNetwork d J R) (σ : ℝ → ℝ) (u : EuclideanDomain d) :
    P.toDeepNetwork.eval σ u = P.eval σ u := by rfl

theorem DeepNetwork.continuous_eval {d J R : ℕ} (P : DeepNetwork d J R)
    {σ : ℝ → ℝ} (hσ : Continuous σ) : Continuous (P.eval σ) := by
  have hterm : ∀ r : Fin R, Continuous fun u : EuclideanDomain d ↦
      P.c r * (σ (⟪P.w r, (P.hidden r).eval σ u⟫_ℝ + P.b r) : ℂ) := fun r ↦ by
    have hchain := ((P.hidden r).toANNChain (P.w r) (P.b r)).continuous_realize hσ
    have hpre : Continuous fun u : EuclideanDomain d ↦
        ⟪P.w r, (P.hidden r).eval σ u⟫_ℝ + P.b r := by
      simp_rw [← HiddenLayers.realize_toANNChain]
      exact (continuous_apply (0 : Fin 1)).comp (hchain.comp (PiLp.continuous_ofLp 2 _))
    exact continuous_const.mul (Complex.continuous_ofReal.comp (hσ.comp hpre))
  rw [P.eval_def]; fun_prop

theorem DeepSharedNetwork.continuous_eval {d J R : ℕ} (P : DeepSharedNetwork d J R)
    {σ : ℝ → ℝ} (hσ : Continuous σ) : Continuous (P.eval σ) :=
  P.toDeepNetwork.continuous_eval hσ

variable {d : ℕ} {Q : Set (EuclideanDomain d)}

/-- Membership in the shallow network class $\mathcal{C}^{\mathrm{sh}} \subseteq
L^2(\mathcal{Q})$. -/
def InShallowClass (σ : ℝ → ℝ) (g : L2Q Q) : Prop :=
  ∃ (R : ℕ) (P : ShallowNetwork d R) (hP : MemLp (P.eval σ) 2 (qMeasure Q)),
    g = hP.toLp (P.eval σ)

theorem inShallowClass_iff {σ : ℝ → ℝ} {g : L2Q Q} :
    InShallowClass σ g ↔
      ∃ (R : ℕ) (P : ShallowNetwork d R) (hP : MemLp (P.eval σ) 2 (qMeasure Q)),
        g = hP.toLp (P.eval σ) := by rfl

/-- Membership in the depth-$J$ deep shared network class $\mathcal{C}^{\mathrm{ds}}_J$. -/
def InDeepSharedClassAt (J : ℕ) (σ : ℝ → ℝ) (g : L2Q Q) : Prop :=
  1 ≤ J ∧ ∃ (R : ℕ) (P : DeepSharedNetwork d J R) (hP : MemLp (P.eval σ) 2 (qMeasure Q)),
    g = hP.toLp (P.eval σ)

theorem inDeepSharedClassAt_iff {J : ℕ} {σ : ℝ → ℝ} {g : L2Q Q} :
    InDeepSharedClassAt J σ g ↔
      1 ≤ J ∧ ∃ (R : ℕ) (P : DeepSharedNetwork d J R) (hP : MemLp (P.eval σ) 2 (qMeasure Q)),
        g = hP.toLp (P.eval σ) := by rfl

/-- Membership in the deep shared network class $\mathcal{C}^{\mathrm{ds}}$ (Eq. (3.1)). -/
def InDeepSharedClass (σ : ℝ → ℝ) (g : L2Q Q) : Prop :=
  ∃ J : ℕ, InDeepSharedClassAt J σ g

theorem inDeepSharedClass_iff {σ : ℝ → ℝ} {g : L2Q Q} :
    InDeepSharedClass σ g ↔ ∃ J : ℕ, InDeepSharedClassAt J σ g := by rfl

/-- Membership in the depth-$J$ general deep network class $\mathcal{C}^{\mathrm{d}}_J$. -/
def InDeepClassAt (J : ℕ) (σ : ℝ → ℝ) (g : L2Q Q) : Prop :=
  1 ≤ J ∧ ∃ (R : ℕ) (P : DeepNetwork d J R) (hP : MemLp (P.eval σ) 2 (qMeasure Q)),
    g = hP.toLp (P.eval σ)

theorem inDeepClassAt_iff {J : ℕ} {σ : ℝ → ℝ} {g : L2Q Q} :
    InDeepClassAt J σ g ↔
      1 ≤ J ∧ ∃ (R : ℕ) (P : DeepNetwork d J R) (hP : MemLp (P.eval σ) 2 (qMeasure Q)),
        g = hP.toLp (P.eval σ) := by rfl

/-- Membership in the general deep network class $\mathcal{C}^{\mathrm{d}}$ (Eq. (3.2)). -/
def InDeepClass (σ : ℝ → ℝ) (g : L2Q Q) : Prop :=
  ∃ J : ℕ, InDeepClassAt J σ g

theorem inDeepClass_iff {σ : ℝ → ℝ} {g : L2Q Q} :
    InDeepClass σ g ↔ ∃ J : ℕ, InDeepClassAt J σ g := by rfl

/-- Selector tag for $\mathcal{C}^{\mathrm{sh}}$, $\mathcal{C}^{\mathrm{ds}}$, and
$\mathcal{C}^{\mathrm{d}}$ ($\mathcal{C}^{\mathrm{nn}}$). -/
inductive ArchKind : Type
  | sh | ds | d
  deriving DecidableEq

/-- Unified neural network class predicate $\mathcal{C}^{\mathrm{nn}} \subseteq
L^2(\mathcal{Q})$. -/
def InNNClass (kind : ArchKind) (σ : ℝ → ℝ) (g : L2Q Q) : Prop :=
  match kind with
  | .sh => InShallowClass σ g
  | .ds => InDeepSharedClass σ g
  | .d => InDeepClass σ g

theorem inNNClass_def (kind : ArchKind) (σ : ℝ → ℝ) (g : L2Q Q) :
    InNNClass kind σ g =
      match kind with
      | .sh => InShallowClass σ g
      | .ds => InDeepSharedClass σ g
      | .d => InDeepClass σ g := by rfl
@[simp] theorem inNNClass_sh_iff (σ : ℝ → ℝ) (g : L2Q Q) :
    InNNClass .sh σ g ↔ InShallowClass σ g := by rfl
@[simp] theorem inNNClass_ds_iff (σ : ℝ → ℝ) (g : L2Q Q) :
    InNNClass .ds σ g ↔ InDeepSharedClass σ g := by rfl
@[simp] theorem inNNClass_d_iff (σ : ℝ → ℝ) (g : L2Q Q) :
    InNNClass .d σ g ↔ InDeepClass σ g := by rfl

theorem inDeepClassAt_of_inDeepSharedClassAt {J : ℕ} {σ : ℝ → ℝ} {g : L2Q Q}
    (h : InDeepSharedClassAt J σ g) : InDeepClassAt J σ g := by
  rcases h with ⟨hJ, R, P, hP, rfl⟩; exact ⟨hJ, R, P.toDeepNetwork, hP, rfl⟩

/-- Inclusion $\mathcal{C}^{\mathrm{ds}} \subseteq \mathcal{C}^{\mathrm{d}}$. -/
theorem inDeepClass_of_inDeepSharedClass {σ : ℝ → ℝ} {g : L2Q Q}
    (h : InDeepSharedClass σ g) : InDeepClass σ g := by
  rcases h with ⟨J, hJ⟩; exact ⟨J, inDeepClassAt_of_inDeepSharedClassAt hJ⟩

/-- At depth $J = 1$, $\mathcal{C}^{\mathrm{ds}}_{J=1} = \mathcal{C}^{\mathrm{sh}}$. -/
theorem inDeepSharedClass_one_iff_inShallowClass {σ : ℝ → ℝ} {g : L2Q Q} :
    InDeepSharedClassAt 1 σ g ↔ InShallowClass σ g := by
  constructor
  · rintro ⟨-, R, ⟨lastDim, hidden, hdepth, _, w, b, c⟩, hP, rfl⟩
    cases hidden with
    | nil _ => exact ⟨R, ⟨w, b, c⟩, hP, rfl⟩
    | cons _ _ => simp at hdepth
  · rintro ⟨R, P, hP, rfl⟩
    exact ⟨le_rfl, R, ⟨d, .nil d, rfl, trivial, P.w, P.b, P.c⟩, hP, rfl⟩

/-- At depth $J = 1$, $\mathcal{C}^{\mathrm{d}}_{J=1} = \mathcal{C}^{\mathrm{sh}}$. -/
theorem inDeepClass_one_iff_inShallowClass {σ : ℝ → ℝ} {g : L2Q Q} :
    InDeepClassAt 1 σ g ↔ InShallowClass σ g := by
  constructor
  · rintro ⟨-, R, P, hP, rfl⟩
    have h0 : ∀ r : Fin R, (P.hidden r).numHidden = 0 := fun r ↦ Nat.succ.inj (P.depth_eq r)
    let w' : Fin R → EuclideanDomain d := fun r ↦
      castEuclid (HiddenLayers.dim_eq_of_numHidden_eq_zero (P.hidden r) (h0 r)).symm (P.w r)
    let Psh : ShallowNetwork d R := ⟨w', P.b, P.c⟩
    have heval : Psh.eval σ = P.eval σ := funext fun u ↦ by
      rw [ShallowNetwork.eval_apply, DeepNetwork.eval_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hev := HiddenLayers.eval_eq_castEuclid (P.hidden r) (h0 r) σ u
      have hinner : ⟪w' r, u⟫_ℝ = ⟪P.w r, (P.hidden r).eval σ u⟫_ℝ := by
        dsimp only [w']; rw [hev, inner_castEuclid_symm]
      simp only [Psh, hinner]
    have hPsh : MemLp (Psh.eval σ) 2 (qMeasure Q) :=
      hP.ae_eq (Filter.EventuallyEq.of_eq heval.symm)
    exact ⟨R, Psh, hPsh, MemLp.toLp_congr hP hPsh (Filter.EventuallyEq.of_eq heval.symm)⟩
  · exact fun h ↦
      inDeepClassAt_of_inDeepSharedClassAt (inDeepSharedClass_one_iff_inShallowClass.mpr h)

theorem inDeepSharedClass_of_inShallowClass {σ : ℝ → ℝ} {g : L2Q Q}
    (h : InShallowClass σ g) : InDeepSharedClass σ g :=
  ⟨1, inDeepSharedClass_one_iff_inShallowClass.mpr h⟩

/-- Depth-$(J+1)$ shared networks $\mathcal{C}^{\mathrm{ds}}_{J+1}$ consist precisely of
`DeepSharedNetwork`s whose shared hidden trunk has `P.hidden.numHidden = J` hidden layers (plus
the final layer), matching literal Eq. (3.1) for $J \ge 1$. -/
theorem inDeepSharedClassAt_succ_iff {J : ℕ} {σ : ℝ → ℝ} {g : L2Q Q} :
    InDeepSharedClassAt (J + 1) σ g ↔
      ∃ (R : ℕ) (P : DeepSharedNetwork d (J + 1) R)
        (hP : MemLp (P.eval σ) 2 (qMeasure Q)),
        P.hidden.numHidden = J ∧ g = hP.toLp (P.eval σ) := by
  constructor
  · rintro ⟨-, R, P, hP, rfl⟩
    exact ⟨R, P, hP, Nat.succ.inj P.depth_eq, rfl⟩
  · rintro ⟨R, P, hP, -, rfl⟩
    exact ⟨Nat.succ_pos J, R, P, hP, rfl⟩

/-- Depth-$(J+1)$ general deep networks $\mathcal{C}^{\mathrm{d}}_{J+1}$ consist precisely of
`DeepNetwork`s where each branch has `(P.hidden r).numHidden = J` hidden layers (plus the final
layer), matching literal Eq. (3.2) for $J \ge 1$. -/
theorem inDeepClassAt_succ_iff {J : ℕ} {σ : ℝ → ℝ} {g : L2Q Q} :
    InDeepClassAt (J + 1) σ g ↔
      ∃ (R : ℕ) (P : DeepNetwork d (J + 1) R)
        (hP : MemLp (P.eval σ) 2 (qMeasure Q)),
        (∀ r, (P.hidden r).numHidden = J) ∧ g = hP.toLp (P.eval σ) := by
  constructor
  · rintro ⟨-, R, P, hP, rfl⟩
    exact ⟨R, P, hP, fun r ↦ Nat.succ.inj (P.depth_eq r), rfl⟩
  · rintro ⟨R, P, hP, -, rfl⟩
    exact ⟨Nat.succ_pos J, R, P, hP, rfl⟩

/-- Characterization of $\mathcal{C}^{\mathrm{ds}}$ uniting depth $1$ ($\mathcal{C}^{\mathrm{sh}}$)
and depths $J + 1$ with $J \ge 1$ hidden layers (literal Eq. (3.1)). -/
theorem inDeepSharedClass_iff_shallow_or_pos_hidden {σ : ℝ → ℝ} {g : L2Q Q} :
    InDeepSharedClass σ g ↔
      InShallowClass σ g ∨ ∃ J : ℕ, 1 ≤ J ∧ InDeepSharedClassAt (J + 1) σ g := by
  constructor
  · rintro ⟨J, hJ⟩
    rcases eq_or_lt_of_le hJ.1 with rfl | hgt
    · exact Or.inl (inDeepSharedClass_one_iff_inShallowClass.mp hJ)
    · obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
      exact Or.inr ⟨K, by omega, hJ⟩
  · rintro (hsh | ⟨J, -, hJ⟩)
    · exact inDeepSharedClass_of_inShallowClass hsh
    · exact ⟨J + 1, hJ⟩

/-- Characterization of $\mathcal{C}^{\mathrm{d}}$ uniting depth $1$ ($\mathcal{C}^{\mathrm{sh}}$)
and depths $J + 1$ with $J \ge 1$ hidden layers per branch (literal Eq. (3.2)). -/
theorem inDeepClass_iff_shallow_or_pos_hidden {σ : ℝ → ℝ} {g : L2Q Q} :
    InDeepClass σ g ↔
      InShallowClass σ g ∨ ∃ J : ℕ, 1 ≤ J ∧ InDeepClassAt (J + 1) σ g := by
  constructor
  · rintro ⟨J, hJ⟩
    rcases eq_or_lt_of_le hJ.1 with rfl | hgt
    · exact Or.inl (inDeepClass_one_iff_inShallowClass.mp hJ)
    · obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
      exact Or.inr ⟨K, by omega, hJ⟩
  · rintro (hsh | ⟨J, -, hJ⟩)
    · exact inDeepClass_of_inDeepSharedClass (inDeepSharedClass_of_inShallowClass hsh)
    · exact ⟨J + 1, hJ⟩

theorem inNNClass_of_inShallowClass (kind : ArchKind) {σ : ℝ → ℝ} {g : L2Q Q}
    (h : InShallowClass σ g) : InNNClass kind σ g := by
  cases kind with
  | sh => exact h
  | ds => exact inDeepSharedClass_of_inShallowClass h
  | d => exact inDeepClass_of_inDeepSharedClass (inDeepSharedClass_of_inShallowClass h)

theorem InShallowClass.zero (σ : ℝ → ℝ) : InShallowClass σ (0 : L2Q Q) := by
  let P : ShallowNetwork d 0 := ⟨0, 0, 0⟩
  have heval : P.eval σ = 0 := funext fun _ ↦ by simp [P]
  have h0 : MemLp (0 : EuclideanDomain d → ℂ) 2 (qMeasure Q) := MemLp.zero
  have hP : MemLp (P.eval σ) 2 (qMeasure Q) := h0.ae_eq (Filter.EventuallyEq.of_eq heval.symm)
  exact ⟨0, P, hP, (MemLp.toLp_zero h0).symm.trans
    (MemLp.toLp_congr h0 hP (Filter.EventuallyEq.of_eq heval.symm))⟩

/-- Zero-function membership $0 \in \mathcal{C}^{\mathrm{nn}}$ via $R = 0$ branches. -/
theorem InNNClass.zero (kind : ArchKind) (σ : ℝ → ℝ) : InNNClass kind σ (0 : L2Q Q) :=
  inNNClass_of_inShallowClass kind (InShallowClass.zero σ)

private theorem smul_memLp_toLp {f f' : EuclideanDomain d → ℂ} (c₀ : ℂ)
    (hf : MemLp f 2 (qMeasure Q)) (heq : f' = c₀ • f) :
    ∃ hf' : MemLp f' 2 (qMeasure Q), c₀ • hf.toLp f = hf'.toLp f' :=
  let hf' := (hf.const_smul c₀).ae_eq (Filter.EventuallyEq.of_eq heq.symm)
  ⟨hf', (MemLp.toLp_const_smul c₀ hf).symm.trans
    (MemLp.toLp_congr (hf.const_smul c₀) hf' (Filter.EventuallyEq.of_eq heq.symm))⟩

theorem InShallowClass.smul {σ : ℝ → ℝ} (c₀ : ℂ) {g : L2Q Q} (hg : InShallowClass σ g) :
    InShallowClass σ (c₀ • g) := by
  rcases hg with ⟨R, P, hP, rfl⟩
  let P' : ShallowNetwork d R := ⟨P.w, P.b, fun r ↦ c₀ * P.c r⟩
  obtain ⟨hP', heq⟩ := smul_memLp_toLp c₀ hP (f' := P'.eval σ)
    (funext fun u ↦ by simp [P', Pi.smul_apply, Finset.mul_sum, mul_assoc])
  exact ⟨R, P', hP', heq⟩

theorem InDeepSharedClassAt.smul {J : ℕ} {σ : ℝ → ℝ} (c₀ : ℂ) {g : L2Q Q}
    (hg : InDeepSharedClassAt J σ g) : InDeepSharedClassAt J σ (c₀ • g) := by
  rcases hg with ⟨hJ, R, P, hP, rfl⟩
  let P' : DeepSharedNetwork d J R :=
    ⟨P.lastDim, P.hidden, P.depth_eq, P.pos_widths, P.w, P.b, fun r ↦ c₀ * P.c r⟩
  obtain ⟨hP', heq⟩ := smul_memLp_toLp c₀ hP (f' := P'.eval σ)
    (funext fun u ↦ by simp [P', Pi.smul_apply, Finset.mul_sum, mul_assoc])
  exact ⟨hJ, R, P', hP', heq⟩

theorem InDeepSharedClass.smul {σ : ℝ → ℝ} (c₀ : ℂ) {g : L2Q Q} (hg : InDeepSharedClass σ g) :
    InDeepSharedClass σ (c₀ • g) := by rcases hg with ⟨J, hJ⟩; exact ⟨J, hJ.smul c₀⟩

theorem InDeepClassAt.smul {J : ℕ} {σ : ℝ → ℝ} (c₀ : ℂ) {g : L2Q Q}
    (hg : InDeepClassAt J σ g) : InDeepClassAt J σ (c₀ • g) := by
  rcases hg with ⟨hJ, R, P, hP, rfl⟩
  let P' : DeepNetwork d J R :=
    ⟨P.lastDim, P.hidden, P.depth_eq, P.pos_widths, P.w, P.b, fun r ↦ c₀ * P.c r⟩
  obtain ⟨hP', heq⟩ := smul_memLp_toLp c₀ hP (f' := P'.eval σ)
    (funext fun u ↦ by simp [P', Pi.smul_apply, Finset.mul_sum, mul_assoc])
  exact ⟨hJ, R, P', hP', heq⟩

theorem InDeepClass.smul {σ : ℝ → ℝ} (c₀ : ℂ) {g : L2Q Q} (hg : InDeepClass σ g) :
    InDeepClass σ (c₀ • g) := by rcases hg with ⟨J, hJ⟩; exact ⟨J, hJ.smul c₀⟩

/-- Closure of $\mathcal{C}^{\mathrm{nn}}$ under complex scalar multiplication $c_0 \cdot g$. -/
theorem InNNClass.smul (kind : ArchKind) {σ : ℝ → ℝ} (c₀ : ℂ) {g : L2Q Q}
    (hg : InNNClass kind σ g) : InNNClass kind σ (c₀ • g) := by
  cases kind with
  | sh => exact InShallowClass.smul c₀ hg
  | ds => exact InDeepSharedClass.smul c₀ hg
  | d => exact InDeepClass.smul c₀ hg

/-- Real-valued neural network class predicate (`g ∈ \mathcal{C}^{\mathrm{nn}}` with `star g = g`,
Remark 3.1). -/
def InRealNNClass (kind : ArchKind) (σ : ℝ → ℝ) (g : L2Q Q) : Prop :=
  InNNClass kind σ g ∧ star g = g

theorem inRealNNClass_iff {kind : ArchKind} {σ : ℝ → ℝ} {g : L2Q Q} :
    InRealNNClass kind σ g ↔ InNNClass kind σ g ∧ star g = g := by rfl

theorem InRealNNClass.zero (kind : ArchKind) (σ : ℝ → ℝ) :
    InRealNNClass kind σ (0 : L2Q Q) :=
  ⟨InNNClass.zero kind σ, star_zero _⟩

theorem InRealNNClass.smul_real (kind : ArchKind) {σ : ℝ → ℝ} (c₀ : ℝ) {g : L2Q Q}
    (hg : InRealNNClass kind σ g) : InRealNNClass kind σ ((c₀ : ℂ) • g) := by
  refine ⟨InNNClass.smul kind (c₀ : ℂ) hg.1, ?_⟩
  rw [star_smul, RCLike.star_def, Complex.conj_ofReal, hg.2]

private def idHiddenChain (m : ℕ) : ℕ → HiddenLayers m m
  | 0 => .nil m
  | k + 1 => .cons ⟨1, 0⟩ (idHiddenChain m k)

private theorem numHidden_idHiddenChain (m k : ℕ) : (idHiddenChain m k).numHidden = k := by
  induction k with | zero => rfl | succ k ih => simp [idHiddenChain, ih]

private theorem hasPosWidths_idHiddenChain {m : ℕ} (hm : 0 < m) :
    ∀ k : ℕ, (idHiddenChain m k).HasPosWidths
  | 0 => trivial
  | k + 1 => ⟨hm, hasPosWidths_idHiddenChain hm k⟩

private theorem eval_idHiddenChain_of_fixed {m : ℕ} {σ : ℝ → ℝ} {s : Set ℝ}
    (hfix : ∀ x ∈ s, σ x = x) :
    ∀ (k : ℕ) {v : EuclideanDomain m}, (∀ i, v.ofLp i ∈ s) → (idHiddenChain m k).eval σ v = v
  | 0, _, _ => rfl
  | k + 1, v, hv => by
    have hstep : WithLp.toLp 2 (NeuralNetwork.multidimAct σ
        ((⟨1, 0⟩ : NeuralNetwork.AffineLayer m m).eval v.ofLp)) = v := by
      ext i; simp [NeuralNetwork.AffineLayer.eval_apply, hfix (v.ofLp i) (hv i)]
    simp only [idHiddenChain, HiddenLayers.eval_cons, hstep]
    exact eval_idHiddenChain_of_fixed hfix k hv

/-- Depth-lifting inclusion $\mathcal{C}^{\mathrm{sh}} \subseteq \mathcal{C}^{\mathrm{ds}}_J$ at
every depth $J \ge 1$ on any bounded measurable domain $\mathcal{Q} \subseteq \mathbb{R}^d$
whenever $\sigma(x) = x$ on some nonempty open interval $(a, b)$. -/
theorem inDeepSharedClass_of_inShallowClass_of_id_fixed {a b : ℝ} {σ : ℝ → ℝ} {J : ℕ}
    {g : L2Q Q} (hQ_meas : MeasurableSet Q) (hQ_bdd : Bornology.IsBounded Q) (hab : a < b)
    (hid : ∀ x ∈ Set.Ioo a b, σ x = x) (hJ : 1 ≤ J) (hg : InShallowClass σ g) :
    InDeepSharedClassAt J σ g := by
  rcases eq_or_lt_of_le hJ with rfl | hJ_gt
  · exact inDeepSharedClass_one_iff_inShallowClass.mpr hg
  · rcases hg with ⟨R, P, hP, rfl⟩
    obtain ⟨B₀, hB₀⟩ := hQ_bdd.subset_closedBall 0
    let M : ℝ := max B₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
    let x₀ : ℝ := (a + b) / 2
    let rad : ℝ := (b - a) / 4
    have hrad_pos : 0 < rad := by dsimp [rad]; linarith
    let δ : ℝ := rad / M
    have hδ_pos : 0 < δ := div_pos hrad_pos hM_pos
    let enc : NeuralNetwork.AffineLayer d (d + 1) :=
      ⟨Matrix.of fun i j ↦ if i.1 < d ∧ i.1 = j.1 then δ else 0, fun _ ↦ x₀⟩
    let H : HiddenLayers d (d + 1) := .cons enc (idHiddenChain (d + 1) (J - 2))
    have hH_num : H.numHidden + 1 = J := by
      simp only [H, HiddenLayers.numHidden_cons, numHidden_idHiddenChain]; omega
    let Pds : DeepSharedNetwork d J R :=
      ⟨d + 1, H, hH_num, ⟨Nat.succ_pos d, hasPosWidths_idHiddenChain (Nat.succ_pos d) _⟩,
        fun r ↦ WithLp.toLp 2 (Fin.snoc (fun j ↦ δ⁻¹ * (P.w r).ofLp j) 0),
        fun r ↦ P.b r - ∑ j : Fin d, δ⁻¹ * (P.w r).ofLp j * x₀, P.c⟩
    have heq_on : ∀ u ∈ Q, Pds.eval σ u = P.eval σ u := fun u hu ↦ by
      have hu_norm : ‖u‖ ≤ M := by
        have hb := hB₀ hu; rw [Metric.mem_closedBall, dist_zero_right] at hb
        exact hb.trans (le_max_left B₀ 1)
      let v : EuclideanDomain (d + 1) :=
        WithLp.toLp 2 (Fin.snoc (fun j : Fin d ↦ δ * u.ofLp j + x₀) x₀)
      have hv_mem : ∀ i : Fin (d + 1), v.ofLp i ∈ Set.Ioo a b := Fin.lastCases
        (by simp only [v, Fin.snoc_last, x₀, Set.mem_Ioo]; constructor <;> linarith) fun j ↦ by
          simp only [v, Fin.snoc_castSucc, Set.mem_Ioo]
          have hij : |u.ofLp j| ≤ M := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u j).trans hu_norm
          have hδu : |δ * u.ofLp j| ≤ rad := by
            rw [abs_mul, abs_of_pos hδ_pos]
            exact (mul_le_mul_of_nonneg_left hij hδ_pos.le).trans_eq
              (div_mul_cancel₀ rad hM_pos.ne')
          obtain ⟨hlo, hhi⟩ := abs_le.mp hδu
          dsimp only [x₀, rad] at hlo hhi ⊢; constructor <;> linarith
      have henc : WithLp.toLp 2 (NeuralNetwork.multidimAct σ (enc.eval u.ofLp)) = v := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [enc, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, v,
            hid x₀ ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩]
        · have heval_j : (enc.eval u.ofLp) (Fin.castSucc j) = δ * u.ofLp j + x₀ := by
            simp only [enc, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
              Matrix.of_apply, Fin.val_castSucc, j.isLt, true_and]
            congr 1; rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [Fin.ext_iff.not.mp hkj.symm]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          have hv_j : v.ofLp (Fin.castSucc j) = δ * u.ofLp j + x₀ := by simp [v]
          simp only [NeuralNetwork.multidimAct_apply, heval_j, ← hv_j]
          exact hid _ (hv_mem (Fin.castSucc j))
      have hH_eval : H.eval σ u = v := by
        simp only [H, HiddenLayers.eval_cons, henc]
        exact eval_idHiddenChain_of_fixed hid (J - 2) hv_mem
      simp only [Pds, DeepSharedNetwork.eval_apply, ShallowNetwork.eval_apply, hH_eval]
      refine Finset.sum_congr rfl fun r _ ↦ congrArg (P.c r * ·) (congrArg Complex.ofReal
        (congrArg σ ?_))
      simp only [v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
      have hsum : ∑ j : Fin d, (δ * u.ofLp j + x₀) * (δ⁻¹ * (P.w r).ofLp j) =
          (∑ j : Fin d, u.ofLp j * (P.w r).ofLp j) + ∑ j : Fin d, δ⁻¹ * (P.w r).ofLp j * x₀ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by have hne := hδ_pos.ne'; field_simp [hne]
      linarith
    have hae : Pds.eval σ =ᵐ[qMeasure Q] P.eval σ := (ae_restrict_mem hQ_meas).mono heq_on
    have hPds : MemLp (Pds.eval σ) 2 (qMeasure Q) := hP.ae_eq hae.symm
    exact ⟨hJ, R, Pds, hPds, (MemLp.toLp_congr hPds hP hae).symm⟩

/-- **Shared-Bottleneck Separation**: on $\overline{B(0, 2)} \subseteq \mathbb{R}^2$ with ReLU
activation, $G(u) = \mathrm{relu}(u_0) + \mathrm{relu}(u_1)$ lies in $\mathcal{C}^{\mathrm{sh}}$,
yet no depth-$2$ shared network with bottleneck width `lastDim = 1` agrees with $G$ in
$L^2(\overline{B(0, 2)})$. -/
theorem exists_inShallowClass_not_deepShared_bottleneck_one :
    let Q₂ : Set (EuclideanDomain 2) := Metric.closedBall 0 2
    ∃ g : L2Q Q₂, InShallowClass NeuralNetwork.relu g ∧
      ¬ ∃ (R : ℕ) (P : DeepSharedNetwork 2 2 R)
          (hP : MemLp (P.eval NeuralNetwork.relu) 2 (qMeasure Q₂)),
        P.lastDim = 1 ∧ g = hP.toLp (P.eval NeuralNetwork.relu) := by
  intro Q₂
  let P₀ : ShallowNetwork 2 2 :=
    ⟨![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]], ![0, 0], ![1, 1]⟩
  have hQ₂_comp : IsCompact Q₂ := isCompact_closedBall 0 2
  have : IsFiniteMeasure (qMeasure Q₂) :=
    ⟨by rw [qMeasure_def, Measure.restrict_apply_univ]; exact hQ₂_comp.measure_lt_top⟩
  have hrelu_cont : Continuous NeuralNetwork.relu := by
    change Continuous fun x : ℝ ↦ max x 0; fun_prop
  have hcont₀ : Continuous (P₀.eval NeuralNetwork.relu) := P₀.continuous_eval hrelu_cont
  obtain ⟨C₀, hC₀⟩ := hQ₂_comp.exists_bound_of_continuousOn hcont₀.continuousOn
  have hP₀ : MemLp (P₀.eval NeuralNetwork.relu) 2 (qMeasure Q₂) :=
    MemLp.of_bound hcont₀.aestronglyMeasurable C₀
      ((ae_restrict_mem hQ₂_comp.isClosed.measurableSet).mono fun u hu ↦ hC₀ u hu)
  refine ⟨hP₀.toLp (P₀.eval NeuralNetwork.relu), ⟨2, P₀, hP₀, rfl⟩, ?_⟩
  rintro ⟨R, P, hP, hlast, heq_lp⟩
  have hcontP : Continuous (P.eval NeuralNetwork.relu) := P.continuous_eval hrelu_cont
  have hae : P₀.eval NeuralNetwork.relu =ᵐ[qMeasure Q₂] P.eval NeuralNetwork.relu := by
    have h1 := hP₀.coeFn_toLp; rw [heq_lp] at h1; exact h1.symm.trans hP.coeFn_toLp
  let U : Set (EuclideanDomain 2) := Metric.ball 0 2
  have heq_U : ∀ u ∈ U, P₀.eval NeuralNetwork.relu u = P.eval NeuralNetwork.relu u := by
    intro u₀ hu₀; by_contra hne
    let V := U ∩ {u | P₀.eval NeuralNetwork.relu u ≠ P.eval NeuralNetwork.relu u}
    have hV_open : IsOpen V := Metric.isOpen_ball.inter (isOpen_ne_fun hcont₀ hcontP)
    have hV_pos : 0 < qMeasure Q₂ V := by
      rw [qMeasure_def, Measure.restrict_apply hV_open.measurableSet,
        Set.inter_eq_left.mpr (Set.inter_subset_left.trans Metric.ball_subset_closedBall)]
      exact hV_open.measure_pos volume ⟨u₀, hu₀, hne⟩
    exact hV_pos.ne' (measure_mono_null (fun _ hu ↦ hu.2) (ae_iff.mp hae))
  have hfactor : ∃ (a₀ a₁ : ℝ) (Φ : ℝ → ℂ),
      ∀ x y : ℝ, P.eval NeuralNetwork.relu (WithLp.toLp 2 ![x, y]) = Φ (a₀ * x + a₁ * y) := by
    rcases P with ⟨lastDim, hidden, hdepth, _, w, b, c⟩
    subst hlast
    cases hidden with
    | cons head tail =>
      have h0 : tail.numHidden = 0 := by simp at hdepth; omega
      cases HiddenLayers.dim_eq_of_numHidden_eq_zero tail h0
      refine ⟨head.weight 0 0, head.weight 0 1, fun s ↦ ∑ r : Fin R, c r *
        (NeuralNetwork.relu (w r 0 * NeuralNetwork.relu (s + head.bias 0) + b r) : ℂ),
        fun x y ↦ ?_⟩
      have htail := HiddenLayers.eval_eq_castEuclid tail h0 NeuralNetwork.relu
        (WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval ![x, y])))
      simp only [DeepSharedNetwork.eval_apply, HiddenLayers.eval_cons, htail, castEuclid,
        NeuralNetwork.castVec_rfl]
      exact Finset.sum_congr rfl fun r _ ↦ by
        congr 3; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, mul_comm]
  obtain ⟨a₀, a₁, Φ, hΦ⟩ := hfactor
  have hpt : ∀ x y : ℝ, x ^ 2 + y ^ 2 < 4 →
      NeuralNetwork.relu x + NeuralNetwork.relu y = (Φ (a₀ * x + a₁ * y)).re := fun x y hxy ↦ by
    have hu : WithLp.toLp 2 ![x, y] ∈ U := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 ![x, y] : EuclideanDomain 2)‖ ^ 2 = x ^ 2 + y ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y] : EuclideanDomain 2)]
    have he := congrArg Complex.re (heq_U _ hu)
    have hP₀_val : P₀.eval NeuralNetwork.relu (WithLp.toLp 2 ![x, y]) =
        ((NeuralNetwork.relu x + NeuralNetwork.relu y : ℝ) : ℂ) := by
      simp [P₀, ShallowNetwork.eval_apply, Fin.sum_univ_two,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rwa [hP₀_val, hΦ, Complex.ofReal_re] at he
  have h00 := hpt 0 0 (by norm_num)
  simp only [NeuralNetwork.relu_zero, add_zero, mul_zero] at h00
  rcases eq_or_ne a₀ 0 with rfl | ha₀
  · have h10 := hpt 1 0 (by norm_num)
    simp only [zero_mul, mul_zero, add_zero, NeuralNetwork.relu_zero,
      NeuralNetwork.relu_eq_self_of_nonneg zero_le_one] at h10
    linarith
  · rcases eq_or_ne a₁ 0 with rfl | ha₁
    · have h01 := hpt 0 1 (by norm_num)
      simp only [zero_mul, mul_zero, zero_add, NeuralNetwork.relu_zero,
        NeuralNetwork.relu_eq_self_of_nonneg zero_le_one] at h01
      linarith
    · rcases le_total |a₀| |a₁| with hle | hle
      · let δ : ℝ := a₀ / a₁
        have hδ_sq : δ ^ 2 ≤ 1 := by
          have : |δ| ≤ 1 := (abs_div a₀ a₁).trans_le ((div_le_one (abs_pos.mpr ha₁)).mpr hle)
          nlinarith [sq_abs δ, abs_nonneg δ]
        have hp := hpt 1 (-δ) (by nlinarith)
        have hlin : a₀ * 1 + a₁ * (-δ) = 0 := by dsimp [δ]; field_simp [ha₁]; ring
        rw [hlin, ← h00, NeuralNetwork.relu_eq_self_of_nonneg zero_le_one] at hp
        linarith [NeuralNetwork.relu_nonneg (-δ)]
      · let δ : ℝ := a₁ / a₀
        have hδ_sq : δ ^ 2 ≤ 1 := by
          have : |δ| ≤ 1 := (abs_div a₁ a₀).trans_le ((div_le_one (abs_pos.mpr ha₀)).mpr hle)
          nlinarith [sq_abs δ, abs_nonneg δ]
        have hp := hpt (-δ) 1 (by nlinarith)
        have hlin : a₀ * (-δ) + a₁ * 1 = 0 := by dsimp [δ]; field_simp [ha₀]; ring
        rw [hlin, ← h00, NeuralNetwork.relu_eq_self_of_nonneg zero_le_one] at hp
        linarith [NeuralNetwork.relu_nonneg (-δ)]

end Architectures

end Papers.arxiv_2601_00284
