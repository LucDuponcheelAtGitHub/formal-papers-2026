module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Fekete, Ferenc Izsák, Vendel P.
   Kupás, "Neural Network-Assisted Refinement of Traditional Schemes for One-Dimensional Scalar
   Conservation Laws", arXiv:2609.32887v1, https://arxiv.org/abs/2609.32887v1, DOI:
   https://doi.org/10.1007/s10444-026-10357-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2609_32887.GodunovClosedForm

/-!
# Neural ReLU Representations of Godunov Fluxes, Matrix Identifiability, and Concave Traffic Models

Formalization of the neural-network representations of Godunov's numerical flux for convex,
symmetric convex, and concave scalar conservation laws, together with sharpness counterexamples,
exact `2 × 2` matrix identifiability for inviscid Burgers learning, the initial Frobenius norm
error `3 / 5`, and Lighthill–Whitham–Richards (LWR) / Greenshields traffic-flow fluxes from
Sections 2.2.1, 2.4.1, 2.4.4, and 2.4.5 of Fekete, Izsák, and Kupás (`arXiv:2609.32887`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2609_32887`:

- **General convex ReLU Godunov representation and `12`-parameter pre-flux `ANN`**:
  `neuralGodunovFluxGen`, `neuralGodunovFluxGen_def`, `neuralGodunovFluxGen_self_min`,
  `godunovFlux_eq_neuralGodunovFluxGen`, `godunovGenLayer₁`, `godunovGenLayer₂`,
  `godunovGenPreFluxANN`, `instNeZeroOutDimGodunovGenPreFluxANN`, `inDim_godunovGenPreFluxANN`,
  `outDim_godunovGenPreFluxANN`, `length_godunovGenPreFluxANN`, `dims_godunovGenPreFluxANN`,
  `paramCount_godunovGenPreFluxANN`, `hasPosDims_godunovGenPreFluxANN`,
  `realize_godunovGenPreFluxANN`, `max_map_realize_godunovGenPreFluxANN_eq_neuralGodunovFluxGen`,
  `exp_strictConvex_no_minimizer_counterexample`.
- **Symmetric convex `4`-parameter ReLU matrix flux, quadrant formulas, and evenness sharpness**:
  `godunovSignMatrix`, `godunovSignMatrix_def`, `mulVec_godunovSignMatrix`,
  `godunovSignMatrixSwap`, `godunovSignMatrixSwap_def`, `mulVec_godunovSignMatrixSwap`,
  `finrank_matrix_fin_two_real`, `neuralMatrixFlux`, `neuralMatrixFlux_def`,
  `neuralMatrixFlux_godunovSignMatrix`, `neuralMatrixFlux_godunovSignMatrixSwap`,
  `neuralMatrixFlux_eq_max_realize_matrixANN`, `godunovFlux_eq_neuralMatrixFlux_godunovSignMatrix`,
  `nonneg_of_convexOn_even_map_zero`, `neuralMatrixFlux_godunovSignMatrix_of_nonneg_of_nonneg`,
  `neuralMatrixFlux_godunovSignMatrix_of_nonpos_of_nonneg`,
  `godunovFlux_eq_zero_of_convexOn_even_map_zero`,
  `neuralMatrixFlux_godunovSignMatrix_of_nonpos_of_nonpos`,
  `neuralMatrixFlux_godunovSignMatrix_of_nonneg_of_nonpos`,
  `asymmetricQuadFlux`, `asymmetricQuadFlux_def`, `strictConvexOn_asymmetricQuadFlux`,
  `asymmetricQuadFlux_nonneg`, `asymmetricQuadFlux_zero`, `not_even_asymmetricQuadFlux`,
  `asymmetricQuadFlux_counterexample`.
- **Learning Godunov's scheme for inviscid Burgers (`TauCeti.PDE.burgersFlux`)**:
  `even_burgersFlux`, `burgersFlux_zero`, `burgersFlux_nonneg`, `lipschitzOnWith_burgersFlux_Icc`,
  `godunovFlux_burgersFlux_eq_neuralMatrixFlux`, `neuralMatrixFlux_burgersFlux_eq_godunovFlux_iff`,
  `eq_godunovSignMatrix_of_burgersFlux`, `paperInitMatrixA₀`, `paperInitMatrixA₀_def`,
  `frobenius_norm_paperInitMatrixA₀_sub_godunovSignMatrix`,
  `neuralMatrixFlux_burgersFlux_paperInitMatrixA₀_ne`.
- **Concave traffic-flow neural Godunov fluxes (LWR and Greenshields)**:
  `neuralGodunovFluxConcave`, `neuralGodunovFluxConcave_def`,
  `godunovFlux_eq_neuralGodunovFluxConcave`, `lwrSignMatrix`, `lwrSignMatrix_def`,
  `mulVec_lwrSignMatrix`, `neuralGodunovFluxConcave_eq_lwrSignMatrix`, `concaveGenLayer₁`,
  `concaveGenLayer₂`, `concavePreFluxANN`, `instNeZeroOutDimConcavePreFluxANN`,
  `inDim_concavePreFluxANN`, `outDim_concavePreFluxANN`, `length_concavePreFluxANN`,
  `dims_concavePreFluxANN`, `paramCount_concavePreFluxANN`, `hasPosDims_concavePreFluxANN`,
  `realize_concavePreFluxANN`, `min_map_realize_concavePreFluxANN_eq_neuralGodunovFluxConcave`,
  `lwrFlux`, `lwrFlux_def`, `lwrFlux_zero`, `lwrFlux_one`, `strictConcaveOn_lwrFlux`,
  `isMaxOn_lwrFlux_half`, `lipschitzOnWith_lwrFlux_Icc_zero_one`, `godunovFlux_lwrFlux_eq`,
  `greenshieldsFlux`, `greenshieldsFlux_def`, `greenshieldsFlux_zero`, `greenshieldsFlux_four`,
  `strictConcaveOn_greenshieldsFlux`, `isMaxOn_greenshieldsFlux_two`,
  `lipschitzOnWith_greenshieldsFlux_Icc_zero_four`, `godunovFlux_greenshieldsFlux_eq`.

## Source correspondence

- Source file: `main.tex`.
- `\label{sec221}`, `\label{basic_prop_strict}` (lines 380–458, 1239–1250):
  `neuralGodunovFluxGen`, `godunovFlux_eq_neuralGodunovFluxGen`, `godunovGenLayer₁`,
  `godunovGenLayer₂`, `godunovGenPreFluxANN`, `paramCount_godunovGenPreFluxANN`,
  `realize_godunovGenPreFluxANN`, `max_map_realize_godunovGenPreFluxANN_eq_neuralGodunovFluxGen`,
  `exp_strictConvex_no_minimizer_counterexample`.
- `\label{basic_prop}`, `\eqref{G_NN1}`, `\label{table_gr}` (lines 367–375, 463–608, 1260–1280):
  `godunovSignMatrix`, `godunovSignMatrixSwap`, `finrank_matrix_fin_two_real`, `neuralMatrixFlux`,
  `neuralMatrixFlux_godunovSignMatrix`, `neuralMatrixFlux_eq_max_realize_matrixANN`,
  `godunovFlux_eq_neuralMatrixFlux_godunovSignMatrix`, `nonneg_of_convexOn_even_map_zero`,
  `neuralMatrixFlux_godunovSignMatrix_of_nonneg_of_nonneg`,
  `neuralMatrixFlux_godunovSignMatrix_of_nonpos_of_nonneg`,
  `godunovFlux_eq_zero_of_convexOn_even_map_zero`,
  `neuralMatrixFlux_godunovSignMatrix_of_nonpos_of_nonpos`,
  `neuralMatrixFlux_godunovSignMatrix_of_nonneg_of_nonpos`, `asymmetricQuadFlux_counterexample`.
- `\label{disc_par_sect}`, `\label{learning_G_sect}`, `\label{learn_G_method}` (lines 1089–1090,
  1199–1226): `even_burgersFlux`, `burgersFlux_zero`, `burgersFlux_nonneg`,
  `lipschitzOnWith_burgersFlux_Icc`, `godunovFlux_burgersFlux_eq_neuralMatrixFlux`,
  `neuralMatrixFlux_burgersFlux_eq_godunovFlux_iff`, `eq_godunovSignMatrix_of_burgersFlux`,
  `paperInitMatrixA₀`, `frobenius_norm_paperInitMatrixA₀_sub_godunovSignMatrix`,
  `neuralMatrixFlux_burgersFlux_paperInitMatrixA₀_ne`.
- `\eqref{LWR_flux}`, `\label{learning_G_sect}`, `\label{table:NN}` (lines 1100–1118, 1228–1251,
  1458–1464): `neuralGodunovFluxConcave`, `godunovFlux_eq_neuralGodunovFluxConcave`,
  `lwrSignMatrix`, `neuralGodunovFluxConcave_eq_lwrSignMatrix`, `concavePreFluxANN`,
  `paramCount_concavePreFluxANN`, `realize_concavePreFluxANN`,
  `min_map_realize_concavePreFluxANN_eq_neuralGodunovFluxConcave`, `lwrFlux`,
  `strictConcaveOn_lwrFlux`, `isMaxOn_lwrFlux_half`, `lipschitzOnWith_lwrFlux_Icc_zero_one`,
  `godunovFlux_lwrFlux_eq`, `greenshieldsFlux`, `strictConcaveOn_greenshieldsFlux`,
  `isMaxOn_greenshieldsFlux_two`, `lipschitzOnWith_greenshieldsFlux_Icc_zero_four`,
  `godunovFlux_greenshieldsFlux_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2609_32887

open NumericalAnalysis.FiniteVolume

private lemma relu_sub_add (a b : ℝ) : NeuralNetwork.relu (a - b) + b = max a b := by
  rw [NeuralNetwork.relu_def]
  rcases le_total b a with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), sub_add_cancel, max_eq_left h]
  · rw [max_eq_right (sub_nonpos.mpr h), zero_add, max_eq_right h]

private lemma neg_relu_sub_add (a b : ℝ) : -NeuralNetwork.relu (b - a) + b = min a b := by
  rw [NeuralNetwork.relu_def]
  rcases le_total a b with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), neg_sub, sub_add_cancel, min_eq_left h]
  · rw [max_eq_right (sub_nonpos.mpr h), neg_zero, zero_add, min_eq_right h]

/-! ### 1. General Convex ReLU Godunov Representation and `12`-Parameter Pre-Flux `ANN` -/

section GeneralConvex

/-- General ReLU numerical flux
$\hat f_{\mathrm{NN}}(u_L, u_R) = \max(f(\mathrm{ReLU}(u_L - u_{\min}) + u_{\min}),
f(-\mathrm{ReLU}(u_{\min} - u_R) + u_{\min}))$ centered at a global minimizer $u_{\min} \in
\mathbb{R}$ of a convex physical flux $f \colon \mathbb{R} \to \mathbb{R}$. -/
def neuralGodunovFluxGen (f : ℝ → ℝ) (uMin uL uR : ℝ) : ℝ :=
  max (f (NeuralNetwork.relu (uL - uMin) + uMin))
    (f (-NeuralNetwork.relu (uMin - uR) + uMin))

/-- Definitional unfolding of `neuralGodunovFluxGen`. -/
theorem neuralGodunovFluxGen_def (f : ℝ → ℝ) (uMin uL uR : ℝ) :
    neuralGodunovFluxGen f uMin uL uR =
      max (f (NeuralNetwork.relu (uL - uMin) + uMin))
        (f (-NeuralNetwork.relu (uMin - uR) + uMin)) := rfl

@[simp, grind =]
theorem neuralGodunovFluxGen_self_min (f : ℝ → ℝ) (uMin : ℝ) :
    neuralGodunovFluxGen f uMin uMin uMin = f uMin := by
  rw [neuralGodunovFluxGen_def, sub_self, NeuralNetwork.relu_zero, zero_add, neg_zero, zero_add,
    max_self]

/-- **General Convex ReLU Godunov Representation**: if $f \colon \mathbb{R} \to \mathbb{R}$ is
convex on $\mathbb{R}$ and attains a global minimum at $u_{\min} \in \mathbb{R}$, then Godunov's
numerical flux coincides with `neuralGodunovFluxGen f uMin` across all interface states
$u_L, u_R \in \mathbb{R}$. -/
theorem godunovFlux_eq_neuralGodunovFluxGen {f : ℝ → ℝ} {uMin : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ uMin) (uL uR : ℝ) :
    godunovFlux f uL uR = neuralGodunovFluxGen f uMin uL uR := by
  rw [godunovFlux_eq_max_of_convexOn_isMinOn hconv hmin, neuralGodunovFluxGen_def,
    relu_sub_add, neg_relu_sub_add]

/-- First affine layer $(u_L, u_R) \mapsto (u_L - u_{\min}, u_{\min} - u_R)$ of the general convex
Godunov pre-flux block. -/
def godunovGenLayer₁ (uMin : ℝ) : NeuralNetwork.AffineLayer 2 2 where
  weight := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then 0 else -1)
  bias := ![-uMin, uMin]

/-- Second affine layer $(z_0, z_1) \mapsto (z_0 + u_{\min}, -z_1 + u_{\min})$ of the general
convex Godunov pre-flux block. -/
def godunovGenLayer₂ (uMin : ℝ) : NeuralNetwork.AffineLayer 2 2 where
  weight := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then 0 else -1)
  bias := ![uMin, uMin]

/-- Depth-2, `12`-parameter ReLU `NeuralNetwork.ANN` (`[2, 2, 2]`) realizing the pre-flux block
$(u_L, u_R) \mapsto (\mathrm{ReLU}(u_L - u_{\min}) + u_{\min},
-\mathrm{ReLU}(u_{\min} - u_R) + u_{\min})$. -/
def godunovGenPreFluxANN (uMin : ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 2 2
    (NeuralNetwork.ANNChain.cons (godunovGenLayer₁ uMin) (.single (godunovGenLayer₂ uMin)))

/-- Output dimension `2` of `godunovGenPreFluxANN` is nonzero, enabling `0` and `1` indexing. -/
instance instNeZeroOutDimGodunovGenPreFluxANN (uMin : ℝ) :
    NeZero (godunovGenPreFluxANN uMin).outDim := ⟨Nat.succ_ne_zero 1⟩

@[simp, grind =]
theorem inDim_godunovGenPreFluxANN (uMin : ℝ) : (godunovGenPreFluxANN uMin).inDim = 2 := rfl

@[simp, grind =]
theorem outDim_godunovGenPreFluxANN (uMin : ℝ) : (godunovGenPreFluxANN uMin).outDim = 2 := rfl

@[simp, grind =]
theorem length_godunovGenPreFluxANN (uMin : ℝ) : (godunovGenPreFluxANN uMin).length = 2 := rfl

@[simp, grind =]
theorem dims_godunovGenPreFluxANN (uMin : ℝ) : (godunovGenPreFluxANN uMin).dims = [2, 2, 2] := rfl

/-- The general convex pre-flux `ANN` has `6 + 6 = 12` scalar parameters across its two `2 × 2`
affine layers. -/
@[simp, grind =]
theorem paramCount_godunovGenPreFluxANN (uMin : ℝ) :
    (godunovGenPreFluxANN uMin).paramCount = 12 := rfl

/-- Every layer of `godunovGenPreFluxANN uMin` has strictly positive width (`[2, 2, 2]`). -/
theorem hasPosDims_godunovGenPreFluxANN (uMin : ℝ) :
    (godunovGenPreFluxANN uMin).HasPosDims := by
  simp only [godunovGenPreFluxANN, NeuralNetwork.ANN.hasPosDims_mk,
    NeuralNetwork.ANNChain.hasPosDims_cons, NeuralNetwork.ANNChain.hasPosDims_single]
  omega

/-- Under `NeuralNetwork.relu`, `godunovGenPreFluxANN uMin` maps `![uL, uR]` to
`![relu (uL - uMin) + uMin, -relu (uMin - uR) + uMin]`. -/
@[simp, grind =]
theorem realize_godunovGenPreFluxANN (uMin uL uR : ℝ) :
    (godunovGenPreFluxANN uMin).realize NeuralNetwork.relu ![uL, uR] =
      ![NeuralNetwork.relu (uL - uMin) + uMin, -NeuralNetwork.relu (uMin - uR) + uMin] := by
  ext i
  fin_cases i <;>
    simp only [godunovGenPreFluxANN, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      godunovGenLayer₁, godunovGenLayer₂, NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.add_apply, NeuralNetwork.multidimAct_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring_nf

/-- Applying $f$ coordinatewise and taking the `1D` max-pool of the output of
`godunovGenPreFluxANN uMin` recovers `neuralGodunovFluxGen f uMin uL uR`. -/
theorem max_map_realize_godunovGenPreFluxANN_eq_neuralGodunovFluxGen
    (f : ℝ → ℝ) (uMin uL uR : ℝ) :
    let y : Fin 2 → ℝ := (godunovGenPreFluxANN uMin).realize NeuralNetwork.relu ![uL, uR]
    max (f (y 0)) (f (y 1)) = neuralGodunovFluxGen f uMin uL uR := by
  dsimp only
  rw [realize_godunovGenPreFluxANN, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neuralGodunovFluxGen_def]

/-- **Sharpness of Finite Minimizer Existence**: `Real.exp` is strictly convex on $\mathbb{R}$,
admits no global minimizer in $\mathbb{R}$, and for every candidate parameter $u_{\min} \in
\mathbb{R}$ there exist interface states $(u_L, u_R)$ (specifically $(u_{\min} - 1, u_{\min} - 1)$)
at which `godunovFlux Real.exp uL uR ≠ neuralGodunovFluxGen Real.exp uMin uL uR`. -/
theorem exp_strictConvex_no_minimizer_counterexample :
    StrictConvexOn ℝ Set.univ Real.exp ∧
      (¬ ∃ uMin : ℝ, IsMinOn Real.exp Set.univ uMin) ∧
      ∀ uMin : ℝ, ∃ uL uR : ℝ,
        godunovFlux Real.exp uL uR ≠ neuralGodunovFluxGen Real.exp uMin uL uR := by
  refine ⟨strictConvexOn_exp, ?_, fun uMin ↦ ⟨uMin - 1, uMin - 1, ?_⟩⟩
  · rintro ⟨uMin, hmin⟩
    have hle : Real.exp uMin ≤ Real.exp (uMin - 1) := hmin (Set.mem_univ (uMin - 1))
    have hlt : Real.exp (uMin - 1) < Real.exp uMin := Real.exp_strictMono (by linarith)
    linarith
  · rw [godunovFlux_self, neuralGodunovFluxGen_def, relu_sub_add, neg_relu_sub_add]
    have hlt : uMin - 1 < uMin := by linarith
    have hexp : Real.exp (uMin - 1) < Real.exp uMin := Real.exp_strictMono hlt
    rw [max_eq_right hlt.le, min_eq_left hlt.le, max_eq_left hexp.le]
    exact hexp.ne

end GeneralConvex

/-! ### 2. Symmetric Convex ReLU Matrix Representation, Quadrant Evaluation, and Sharpness -/

section SymmetricConvex

/-- Canonical `2 × 2` diagonal sign matrix $\mathrm{diag}(1, -1)$ mapping $(u_L, u_R) \mapsto
(u_L, -u_R)$ in the symmetric ReLU Godunov flux representation. -/
def godunovSignMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then 0 else -1)

/-- Definitional unfolding of `godunovSignMatrix`. -/
theorem godunovSignMatrix_def :
    godunovSignMatrix = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then 0 else -1) := rfl

@[simp, grind =]
theorem mulVec_godunovSignMatrix (uL uR : ℝ) :
    godunovSignMatrix.mulVec ![uL, uR] = ![uL, -uR] := by
  ext i
  fin_cases i <;>
    simp only [godunovSignMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring

/-- Row-permuted sign matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ mapping
$(u_L, u_R) \mapsto (-u_R, u_L)$, inducing the identical post-`max` numerical flux. -/
def godunovSignMatrixSwap : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -1)
    else (if j = 0 then 1 else 0)

/-- Definitional unfolding of `godunovSignMatrixSwap`. -/
theorem godunovSignMatrixSwap_def :
    godunovSignMatrixSwap = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else -1)
      else (if j = 0 then 1 else 0) := rfl

@[simp, grind =]
theorem mulVec_godunovSignMatrixSwap (uL uR : ℝ) :
    godunovSignMatrixSwap.mulVec ![uL, uR] = ![-uR, uL] := by
  ext i
  fin_cases i <;>
    simp only [godunovSignMatrixSwap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring

/-- The real vector space `Matrix (Fin 2) (Fin 2) ℝ` of single-layer linear multiplier weights has
dimension `4`. -/
theorem finrank_matrix_fin_two_real : Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
  rw [Module.finrank_matrix]
  norm_num

/-- Parameterized ReLU matrix numerical flux mapping $(u_L, u_R)$ through $y = \mathrm{ReLU}(A
(u_L, u_R)^\top)$ to $\max(f(y_0), f(y_1))$. -/
def neuralMatrixFlux (f : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (uL uR : ℝ) : ℝ :=
  let y := NeuralNetwork.multidimAct NeuralNetwork.relu (A.mulVec ![uL, uR])
  max (f (y 0)) (f (y 1))

/-- Definitional unfolding of `neuralMatrixFlux`. -/
theorem neuralMatrixFlux_def (f : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (uL uR : ℝ) :
    neuralMatrixFlux f A uL uR =
      let y := NeuralNetwork.multidimAct NeuralNetwork.relu (A.mulVec ![uL, uR])
      max (f (y 0)) (f (y 1)) := rfl

/-- Evaluation of `neuralMatrixFlux` at `godunovSignMatrix` yields
`max (f (relu uL)) (f (relu (-uR)))`. -/
@[simp, grind =]
theorem neuralMatrixFlux_godunovSignMatrix (f : ℝ → ℝ) (uL uR : ℝ) :
    neuralMatrixFlux f godunovSignMatrix uL uR =
      max (f (NeuralNetwork.relu uL)) (f (NeuralNetwork.relu (-uR))) := by
  rw [neuralMatrixFlux_def]
  dsimp only
  rw [mulVec_godunovSignMatrix, NeuralNetwork.multidimAct_apply, NeuralNetwork.multidimAct_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Evaluation of `neuralMatrixFlux` at the row-swapped matrix `godunovSignMatrixSwap` coincides
with `neuralMatrixFlux f godunovSignMatrix` for every flux $f$. -/
@[simp, grind =]
theorem neuralMatrixFlux_godunovSignMatrixSwap (f : ℝ → ℝ) (uL uR : ℝ) :
    neuralMatrixFlux f godunovSignMatrixSwap uL uR =
      neuralMatrixFlux f godunovSignMatrix uL uR := by
  rw [neuralMatrixFlux_def, neuralMatrixFlux_godunovSignMatrix]
  dsimp only
  rw [mulVec_godunovSignMatrixSwap, NeuralNetwork.multidimAct_apply,
    NeuralNetwork.multidimAct_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, max_comm]

/-- `neuralMatrixFlux f A` factors directly through the single-layer linear network
`NeuralNetwork.ANN.matrixANN A` followed by coordinatewise `relu`, $f$, and `max`. -/
theorem neuralMatrixFlux_eq_max_realize_matrixANN (f : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (uL uR : ℝ) :
    neuralMatrixFlux f A uL uR =
      let y : Fin 2 → ℝ := NeuralNetwork.multidimAct NeuralNetwork.relu
        ((NeuralNetwork.ANN.matrixANN A).realize NeuralNetwork.relu ![uL, uR])
      max (f (y 0)) (f (y 1)) := by
  dsimp only
  rw [NeuralNetwork.ANN.realize_matrixANN, neuralMatrixFlux_def]

/-- **Symmetric Convex ReLU Matrix Representation**: for every convex even flux
$f \colon \mathbb{R} \to \mathbb{R}$ and all $u_L, u_R \in \mathbb{R}$,
`godunovFlux f uL uR = neuralMatrixFlux f godunovSignMatrix uL uR`. -/
theorem godunovFlux_eq_neuralMatrixFlux_godunovSignMatrix {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (heven : Function.Even f) (uL uR : ℝ) :
    godunovFlux f uL uR = neuralMatrixFlux f godunovSignMatrix uL uR := by
  rw [godunovFlux_eq_max_of_convexOn_even hconv heven, neuralMatrixFlux_godunovSignMatrix,
    NeuralNetwork.relu_def, NeuralNetwork.relu_def]

/-- Every convex even function $f \colon \mathbb{R} \to \mathbb{R}$ satisfying $f(0) = 0$ is
globally nonnegative on $\mathbb{R}$. -/
theorem nonneg_of_convexOn_even_map_zero {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (heven : Function.Even f) (hf0 : f 0 = 0) (u : ℝ) : 0 ≤ f u := by
  have hmin : f 0 ≤ f u := isMinOn_zero_of_convexOn_even hconv heven (Set.mem_univ u)
  linarith

/-- First-quadrant evaluation ($0 \le u_L, 0 \le u_R$): for a convex even flux $f$,
`neuralMatrixFlux f godunovSignMatrix uL uR = f uL`. -/
theorem neuralMatrixFlux_godunovSignMatrix_of_nonneg_of_nonneg {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (heven : Function.Even f) {uL uR : ℝ}
    (huL : 0 ≤ uL) (huR : 0 ≤ uR) :
    neuralMatrixFlux f godunovSignMatrix uL uR = f uL := by
  rw [neuralMatrixFlux_godunovSignMatrix, NeuralNetwork.relu_eq_self_of_nonneg huL,
    NeuralNetwork.relu_eq_zero_of_nonpos (neg_nonpos.mpr huR)]
  exact max_eq_left (isMinOn_zero_of_convexOn_even hconv heven (Set.mem_univ uL))

/-- Second-quadrant evaluation ($u_L \le 0 \le u_R$): whenever $f(0) = 0$,
`neuralMatrixFlux f godunovSignMatrix uL uR = 0`. -/
theorem neuralMatrixFlux_godunovSignMatrix_of_nonpos_of_nonneg {f : ℝ → ℝ}
    (hf0 : f 0 = 0) {uL uR : ℝ} (huL : uL ≤ 0) (huR : 0 ≤ uR) :
    neuralMatrixFlux f godunovSignMatrix uL uR = 0 := by
  rw [neuralMatrixFlux_godunovSignMatrix, NeuralNetwork.relu_eq_zero_of_nonpos huL,
    NeuralNetwork.relu_eq_zero_of_nonpos (neg_nonpos.mpr huR), hf0, max_self]

/-- Second-quadrant transonic rarefaction vanishing ($u_L \le 0 \le u_R$): for a convex even flux
$f$ with $f(0) = 0$, `godunovFlux f uL uR = 0`. -/
theorem godunovFlux_eq_zero_of_convexOn_even_map_zero {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (heven : Function.Even f) (hf0 : f 0 = 0)
    {uL uR : ℝ} (huL : uL ≤ 0) (huR : 0 ≤ uR) :
    godunovFlux f uL uR = 0 := by
  rw [godunovFlux_eq_neuralMatrixFlux_godunovSignMatrix hconv heven,
    neuralMatrixFlux_godunovSignMatrix_of_nonpos_of_nonneg hf0 huL huR]

/-- Third-quadrant evaluation ($u_L \le 0, u_R \le 0$): for a convex even flux $f$,
`neuralMatrixFlux f godunovSignMatrix uL uR = f uR`. -/
theorem neuralMatrixFlux_godunovSignMatrix_of_nonpos_of_nonpos {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (heven : Function.Even f) {uL uR : ℝ}
    (huL : uL ≤ 0) (huR : uR ≤ 0) :
    neuralMatrixFlux f godunovSignMatrix uL uR = f uR := by
  rw [neuralMatrixFlux_godunovSignMatrix, NeuralNetwork.relu_eq_zero_of_nonpos huL,
    NeuralNetwork.relu_eq_self_of_nonneg (neg_nonneg.mpr huR), heven uR]
  exact max_eq_right (isMinOn_zero_of_convexOn_even hconv heven (Set.mem_univ uR))

/-- Fourth-quadrant evaluation ($0 \le u_L, u_R \le 0$): for an even flux $f$,
`neuralMatrixFlux f godunovSignMatrix uL uR = max (f uL) (f uR)`. -/
theorem neuralMatrixFlux_godunovSignMatrix_of_nonneg_of_nonpos {f : ℝ → ℝ}
    (heven : Function.Even f) {uL uR : ℝ} (huL : 0 ≤ uL) (huR : uR ≤ 0) :
    neuralMatrixFlux f godunovSignMatrix uL uR = max (f uL) (f uR) := by
  rw [neuralMatrixFlux_godunovSignMatrix, NeuralNetwork.relu_eq_self_of_nonneg huL,
    NeuralNetwork.relu_eq_self_of_nonneg (neg_nonneg.mpr huR), heven uR]

/-- Asymmetric piecewise-quadratic flux equal to $u^2$ for $u \ge 0$ and $2 u^2$ for $u < 0$,
separating evenness from strict convexity and nonnegativity at $0$. -/
noncomputable def asymmetricQuadFlux (u : ℝ) : ℝ :=
  if 0 ≤ u then u ^ 2 else 2 * u ^ 2

/-- Definitional unfolding of `asymmetricQuadFlux`. -/
theorem asymmetricQuadFlux_def (u : ℝ) :
    asymmetricQuadFlux u = if 0 ≤ u then u ^ 2 else 2 * u ^ 2 := rfl

private lemma asymmetricQuadFlux_eq_add_max_sq (u : ℝ) :
    asymmetricQuadFlux u = u ^ 2 + max (-u) 0 ^ 2 := by
  rw [asymmetricQuadFlux_def]
  split_ifs with h
  · rw [max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
    ring

/-- `asymmetricQuadFlux` is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_asymmetricQuadFlux : StrictConvexOn ℝ Set.univ asymmetricQuadFlux := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [asymmetricQuadFlux_eq_add_max_sq, smul_eq_mul]
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  have hsq_strict : (a * x + b * y) ^ 2 < a * x ^ 2 + b * y ^ 2 := by
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      subst hb_eq; ring
    have hpos : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    linarith
  set p := max (-x) 0
  set q := max (-y) 0
  set r := max (-(a * x + b * y)) 0
  have hp0 : 0 ≤ p := le_max_right _ _
  have hq0 : 0 ≤ q := le_max_right _ _
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr_le : r ≤ a * p + b * q := by
    refine max_le ?_ (by positivity)
    have hxp : -x ≤ p := le_max_left _ _
    have hyq : -y ≤ q := le_max_left _ _
    nlinarith
  have hr_sq : r ^ 2 ≤ (a * p + b * q) ^ 2 := by nlinarith
  have hpq_sq : (a * p + b * q) ^ 2 ≤ a * p ^ 2 + b * q ^ 2 := by
    have hdiff : a * p ^ 2 + b * q ^ 2 - (a * p + b * q) ^ 2 = a * b * (p - q) ^ 2 := by
      subst hb_eq; ring
    nlinarith [sq_nonneg (p - q), mul_pos ha hb]
  linarith

/-- `asymmetricQuadFlux` is globally nonnegative on $\mathbb{R}$. -/
theorem asymmetricQuadFlux_nonneg (u : ℝ) : 0 ≤ asymmetricQuadFlux u := by
  rw [asymmetricQuadFlux_def]
  split_ifs <;> positivity

@[simp, grind =]
theorem asymmetricQuadFlux_zero : asymmetricQuadFlux 0 = 0 := by
  norm_num [asymmetricQuadFlux_def]

/-- `asymmetricQuadFlux` is not an even function (`asymmetricQuadFlux (-1) = 2 ≠ 1`). -/
theorem not_even_asymmetricQuadFlux : ¬ Function.Even asymmetricQuadFlux := by
  intro heven
  have h1 := heven 1
  norm_num [asymmetricQuadFlux_def] at h1

/-- **Sharpness of Evenness**: `asymmetricQuadFlux` is strictly convex on $\mathbb{R}$ and
satisfies `∀ u, 0 ≤ asymmetricQuadFlux u` and `asymmetricQuadFlux 0 = 0`, yet fails evenness and
satisfies `godunovFlux asymmetricQuadFlux (-1) (-1) ≠
neuralMatrixFlux asymmetricQuadFlux godunovSignMatrix (-1) (-1)` (`2 ≠ 1`). -/
theorem asymmetricQuadFlux_counterexample :
    StrictConvexOn ℝ Set.univ asymmetricQuadFlux ∧
      (∀ u, 0 ≤ asymmetricQuadFlux u) ∧
      asymmetricQuadFlux 0 = 0 ∧
      ¬ Function.Even asymmetricQuadFlux ∧
      godunovFlux asymmetricQuadFlux (-1) (-1) ≠
        neuralMatrixFlux asymmetricQuadFlux godunovSignMatrix (-1) (-1) := by
  refine ⟨strictConvexOn_asymmetricQuadFlux, asymmetricQuadFlux_nonneg, asymmetricQuadFlux_zero,
    not_even_asymmetricQuadFlux, ?_⟩
  rw [godunovFlux_self, neuralMatrixFlux_godunovSignMatrix, NeuralNetwork.relu_def,
    NeuralNetwork.relu_def]
  norm_num [asymmetricQuadFlux_def]

end SymmetricConvex

/-! ### 3. Learning Godunov's Scheme for Inviscid Burgers: Matrix Identifiability and `A₀` Error -/

section BurgersIdentifiability

/-- The inviscid Burgers flux `TauCeti.PDE.burgersFlux` ($v \mapsto \frac{1}{2} v^2$) is even. -/
theorem even_burgersFlux : Function.Even TauCeti.PDE.burgersFlux := fun v ↦ by
  rw [TauCeti.PDE.burgersFlux_apply, TauCeti.PDE.burgersFlux_apply]
  ring

@[grind =]
theorem burgersFlux_zero : TauCeti.PDE.burgersFlux 0 = 0 := by
  rw [TauCeti.PDE.burgersFlux_apply]
  ring

/-- The inviscid Burgers flux `TauCeti.PDE.burgersFlux` is globally nonnegative on $\mathbb{R}$. -/
theorem burgersFlux_nonneg (v : ℝ) : 0 ≤ TauCeti.PDE.burgersFlux v := by
  rw [TauCeti.PDE.burgersFlux_apply]
  positivity

/-- On $[-M, M]$, `TauCeti.PDE.burgersFlux` is `M`-Lipschitz (`LipschitzOnWith M`). -/
theorem lipschitzOnWith_burgersFlux_Icc (M : NNReal) :
    LipschitzOnWith M TauCeti.PDE.burgersFlux (Set.Icc (-(M : ℝ)) (M : ℝ)) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, TauCeti.PDE.burgersFlux_apply, TauCeti.PDE.burgersFlux_apply,
    show (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * y ^ 2 = (x + y) / 2 * (x - y) by ring, abs_mul]
  have hmid : |(x + y) / 2| ≤ (M : ℝ) :=
    abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  exact mul_le_mul_of_nonneg_right hmid (abs_nonneg (x - y))

/-- Exact ReLU matrix Godunov representation for `TauCeti.PDE.burgersFlux`. -/
theorem godunovFlux_burgersFlux_eq_neuralMatrixFlux (uL uR : ℝ) :
    godunovFlux TauCeti.PDE.burgersFlux uL uR =
      neuralMatrixFlux TauCeti.PDE.burgersFlux godunovSignMatrix uL uR :=
  godunovFlux_eq_neuralMatrixFlux_godunovSignMatrix
    TauCeti.PDE.strictConvexOn_burgersFlux.convexOn even_burgersFlux uL uR

private lemma max_burgersFlux_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    max (TauCeti.PDE.burgersFlux p) (TauCeti.PDE.burgersFlux q) =
      TauCeti.PDE.burgersFlux (max p q) := by
  rw [TauCeti.PDE.burgersFlux_apply, TauCeti.PDE.burgersFlux_apply, TauCeti.PDE.burgersFlux_apply]
  rcases le_total p q with h | h
  · rw [max_eq_right h, max_eq_right (by nlinarith : (1 / 2 : ℝ) * p ^ 2 ≤ (1 / 2 : ℝ) * q ^ 2)]
  · rw [max_eq_left h, max_eq_left (by nlinarith : (1 / 2 : ℝ) * q ^ 2 ≤ (1 / 2 : ℝ) * p ^ 2)]

private lemma eq_of_burgersFlux_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (heq : TauCeti.PDE.burgersFlux x = TauCeti.PDE.burgersFlux y) : x = y := by
  rw [TauCeti.PDE.burgersFlux_apply, TauCeti.PDE.burgersFlux_apply] at heq
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exfalso; nlinarith
  · rfl
  · exfalso; nlinarith

private lemma neuralMatrixFlux_burgersFlux_eq_max_relu (A : Matrix (Fin 2) (Fin 2) ℝ)
    (uL uR : ℝ) :
    neuralMatrixFlux TauCeti.PDE.burgersFlux A uL uR =
      TauCeti.PDE.burgersFlux
        (max (NeuralNetwork.relu (A 0 0 * uL + A 0 1 * uR))
          (NeuralNetwork.relu (A 1 0 * uL + A 1 1 * uR))) := by
  rw [neuralMatrixFlux_def]
  dsimp only
  have h0 : (A.mulVec ![uL, uR]) 0 = A 0 0 * uL + A 0 1 * uR := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (A.mulVec ![uL, uR]) 1 = A 1 0 * uL + A 1 1 * uR := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.multidimAct_apply, h0, h1]
  exact max_burgersFlux_eq (NeuralNetwork.relu_nonneg _) (NeuralNetwork.relu_nonneg _)

/-- **Exact `2 × 2` Matrix Identifiability for Burgers Godunov Learning**: a `2 × 2` weight matrix
`A` reproduces Godunov's numerical flux for `TauCeti.PDE.burgersFlux` across all interface states
$(u_L, u_R) \in \mathbb{R}^2$ if and only if `A = godunovSignMatrix` (`[[1, 0], [0, -1]]`) or its
row swap `A = godunovSignMatrixSwap` (`[[0, -1], [1, 0]]`). -/
theorem neuralMatrixFlux_burgersFlux_eq_godunovFlux_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ uL uR : ℝ,
        neuralMatrixFlux TauCeti.PDE.burgersFlux A uL uR =
          godunovFlux TauCeti.PDE.burgersFlux uL uR) ↔
      A = godunovSignMatrix ∨ A = godunovSignMatrixSwap := by
  constructor
  · intro hA
    have hlin : ∀ uL uR : ℝ,
        max (NeuralNetwork.relu (A 0 0 * uL + A 0 1 * uR))
            (NeuralNetwork.relu (A 1 0 * uL + A 1 1 * uR)) =
          max (NeuralNetwork.relu uL) (NeuralNetwork.relu (-uR)) := by
      intro uL uR
      have h := hA uL uR
      rw [neuralMatrixFlux_burgersFlux_eq_max_relu, godunovFlux_burgersFlux_eq_neuralMatrixFlux,
        neuralMatrixFlux_godunovSignMatrix,
        max_burgersFlux_eq (NeuralNetwork.relu_nonneg _) (NeuralNetwork.relu_nonneg _)] at h
      exact eq_of_burgersFlux_eq_of_nonneg
        (le_max_of_le_left (NeuralNetwork.relu_nonneg _))
        (le_max_of_le_left (NeuralNetwork.relu_nonneg _)) h
    have hm10 := hlin (-1) 0
    simp only [mul_neg, mul_one, mul_zero, add_zero, neg_zero, NeuralNetwork.relu_def,
      show max (-1 : ℝ) 0 = 0 by norm_num, max_self] at hm10
    have ha00 : 0 ≤ A 0 0 := by
      have hle : max (-A 0 0) 0 ≤ 0 := (max_le_iff.mp hm10.le).1
      linarith [le_max_left (-A 0 0) 0]
    have ha10 : 0 ≤ A 1 0 := by
      have hle : max (-A 1 0) 0 ≤ 0 := (max_le_iff.mp hm10.le).2
      linarith [le_max_left (-A 1 0) 0]
    have h10 := hlin 1 0
    simp only [mul_one, mul_zero, add_zero, neg_zero, NeuralNetwork.relu_zero,
      NeuralNetwork.relu_eq_self_of_nonneg ha00, NeuralNetwork.relu_eq_self_of_nonneg ha10,
      NeuralNetwork.relu_eq_self_of_nonneg (zero_le_one' ℝ), max_eq_left (zero_le_one' ℝ)] at h10
    have ha00_or_ha10 : A 0 0 = 1 ∨ A 1 0 = 1 := by
      rcases le_total (A 0 0) (A 1 0) with hle | hle
      · exact Or.inr ((max_eq_right hle).symm.trans h10)
      · exact Or.inl ((max_eq_left hle).symm.trans h10)
    have h01 := hlin 0 1
    simp only [mul_zero, zero_add, mul_one, NeuralNetwork.relu_def,
      show max (-1 : ℝ) 0 = 0 by norm_num, max_self] at h01
    have ha01 : A 0 1 ≤ 0 := by
      have hle : max (A 0 1) 0 ≤ 0 := (max_le_iff.mp h01.le).1
      linarith [le_max_left (A 0 1) 0]
    have ha11 : A 1 1 ≤ 0 := by
      have hle : max (A 1 1) 0 ≤ 0 := (max_le_iff.mp h01.le).2
      linarith [le_max_left (A 1 1) 0]
    have h0m1 := hlin 0 (-1)
    simp only [mul_zero, zero_add, mul_neg, mul_one, neg_neg, NeuralNetwork.relu_zero,
      NeuralNetwork.relu_eq_self_of_nonneg (neg_nonneg.mpr ha01),
      NeuralNetwork.relu_eq_self_of_nonneg (neg_nonneg.mpr ha11),
      NeuralNetwork.relu_eq_self_of_nonneg (zero_le_one' ℝ), max_eq_right (zero_le_one' ℝ)] at h0m1
    have ha01_or_ha11 : A 0 1 = -1 ∨ A 1 1 = -1 := by
      rcases le_total (-A 0 1) (-A 1 1) with hle | hle
      · exact Or.inr (by linarith [(max_eq_right hle).symm.trans h0m1])
      · exact Or.inl (by linarith [(max_eq_left hle).symm.trans h0m1])
    have h1m1 := hlin 1 (-1)
    simp only [mul_one, mul_neg, neg_neg, NeuralNetwork.relu_def,
      show max (1 : ℝ) 0 = 1 by norm_num, max_self] at h1m1
    have hdiff0 : A 0 0 - A 0 1 ≤ 1 := by
      have hle : max (A 0 0 + -A 0 1) 0 ≤ 1 := (max_le_iff.mp h1m1.le).1
      linarith [le_max_left (A 0 0 + -A 0 1) 0]
    have hdiff1 : A 1 0 - A 1 1 ≤ 1 := by
      have hle : max (A 1 0 + -A 1 1) 0 ≤ 1 := (max_le_iff.mp h1m1.le).2
      linarith [le_max_left (A 1 0 + -A 1 1) 0]
    rcases ha00_or_ha10 with h00 | h10'
    · left
      have h01' : A 0 1 = 0 := by linarith
      have h11' : A 1 1 = -1 := ha01_or_ha11.resolve_left (by linarith)
      have h10'' : A 1 0 = 0 := by linarith
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [godunovSignMatrix_def, h00, h01', h10'', h11']
    · right
      have h11' : A 1 1 = 0 := by linarith
      have h01' : A 0 1 = -1 := ha01_or_ha11.resolve_right (by linarith)
      have h00' : A 0 0 = 0 := by linarith
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [godunovSignMatrixSwap_def, h00', h01', h10', h11']
  · rintro (rfl | rfl) uL uR
    · exact (godunovFlux_burgersFlux_eq_neuralMatrixFlux uL uR).symm
    · rw [neuralMatrixFlux_godunovSignMatrixSwap, godunovFlux_burgersFlux_eq_neuralMatrixFlux]

/-- Unique matrix recovery under positive top-left orientation `0 < A 0 0`: if `A` reproduces
Godunov's flux for `TauCeti.PDE.burgersFlux` and `0 < A 0 0`, then `A = godunovSignMatrix`. -/
theorem eq_godunovSignMatrix_of_burgersFlux {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ uL uR : ℝ,
      neuralMatrixFlux TauCeti.PDE.burgersFlux A uL uR =
        godunovFlux TauCeti.PDE.burgersFlux uL uR)
    (hpos : 0 < A 0 0) : A = godunovSignMatrix := by
  rcases (neuralMatrixFlux_burgersFlux_eq_godunovFlux_iff A).mp hA with rfl | rfl
  · rfl
  · simp [godunovSignMatrixSwap_def] at hpos

section InitialMatrix

open scoped Matrix.Norms.Frobenius

/-- Initial `2 × 2` weight matrix $A_0 = \begin{pmatrix} 7/10 & 3/10 \\ -3/10 & -7/10 \end{pmatrix}$
used to initialize Adam optimization when learning Godunov's scheme for Burgers' equation. -/
noncomputable def paperInitMatrixA₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 7 / 10 else 3 / 10)
    else (if j = 0 then -(3 / 10) else -(7 / 10))

/-- Definitional unfolding of `paperInitMatrixA₀`. -/
theorem paperInitMatrixA₀_def :
    paperInitMatrixA₀ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 7 / 10 else 3 / 10)
      else (if j = 0 then -(3 / 10) else -(7 / 10)) := rfl

/-- Exact initial Frobenius norm error `‖paperInitMatrixA₀ - godunovSignMatrix‖ = 3 / 5` (`0.6`) at
epoch `0`. -/
theorem frobenius_norm_paperInitMatrixA₀_sub_godunovSignMatrix :
    ‖paperInitMatrixA₀ - godunovSignMatrix‖ = 3 / 5 := by
  rw [Matrix.frobenius_norm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hsum :
      ‖(paperInitMatrixA₀ - godunovSignMatrix) 0 0‖ ^ (2 : ℝ) +
          ‖(paperInitMatrixA₀ - godunovSignMatrix) 0 1‖ ^ (2 : ℝ) +
          (‖(paperInitMatrixA₀ - godunovSignMatrix) 1 0‖ ^ (2 : ℝ) +
            ‖(paperInitMatrixA₀ - godunovSignMatrix) 1 1‖ ^ (2 : ℝ)) =
        (3 / 5 : ℝ) ^ 2 := by
    simp only [Matrix.sub_apply, paperInitMatrixA₀_def, godunovSignMatrix_def, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Real.norm_eq_abs,
      Real.rpow_two]
    norm_num
  rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]

/-- At interface states $(u_L, u_R) = (1, 0)$, the untrained initial matrix `paperInitMatrixA₀`
does not reproduce Godunov's flux for `TauCeti.PDE.burgersFlux` (`49 / 200 ≠ 1 / 2`). -/
theorem neuralMatrixFlux_burgersFlux_paperInitMatrixA₀_ne :
    neuralMatrixFlux TauCeti.PDE.burgersFlux paperInitMatrixA₀ 1 0 ≠
      godunovFlux TauCeti.PDE.burgersFlux 1 0 := by
  rw [neuralMatrixFlux_burgersFlux_eq_max_relu, godunovFlux_burgersFlux_eq_neuralMatrixFlux,
    neuralMatrixFlux_godunovSignMatrix, paperInitMatrixA₀_def]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
    NeuralNetwork.relu_def, TauCeti.PDE.burgersFlux_apply]
  norm_num

end InitialMatrix

end BurgersIdentifiability

/-! ### 4. Concave Traffic-Flow Fluxes: LWR and Greenshields Neural Representations -/

section ConcaveTraffic

/-- Concave ReLU numerical flux
$\min(f(-\mathrm{ReLU}(u_{\max} - u_L) + u_{\max}), f(\mathrm{ReLU}(u_R - u_{\max}) + u_{\max}))$
centered at a global capacity maximizer $u_{\max} \in \mathbb{R}$ of a concave flux $f$. -/
def neuralGodunovFluxConcave (f : ℝ → ℝ) (uMax uL uR : ℝ) : ℝ :=
  min (f (-NeuralNetwork.relu (uMax - uL) + uMax))
    (f (NeuralNetwork.relu (uR - uMax) + uMax))

/-- Definitional unfolding of `neuralGodunovFluxConcave`. -/
theorem neuralGodunovFluxConcave_def (f : ℝ → ℝ) (uMax uL uR : ℝ) :
    neuralGodunovFluxConcave f uMax uL uR =
      min (f (-NeuralNetwork.relu (uMax - uL) + uMax))
        (f (NeuralNetwork.relu (uR - uMax) + uMax)) := rfl

/-- **Concave ReLU Godunov Representation**: if $f \colon \mathbb{R} \to \mathbb{R}$ is concave on
$\mathbb{R}$ and attains a global maximum at $u_{\max} \in \mathbb{R}$, then Godunov's numerical
flux equals `neuralGodunovFluxConcave f uMax` for all $u_L, u_R \in \mathbb{R}$. -/
theorem godunovFlux_eq_neuralGodunovFluxConcave {f : ℝ → ℝ} {uMax : ℝ}
    (hconc : ConcaveOn ℝ Set.univ f) (hmax : IsMaxOn f Set.univ uMax) (uL uR : ℝ) :
    godunovFlux f uL uR = neuralGodunovFluxConcave f uMax uL uR := by
  rw [godunovFlux_eq_min_of_concaveOn_isMaxOn hconc hmax, neuralGodunovFluxConcave_def,
    neg_relu_sub_add, relu_sub_add]

/-- Canonical `2 × 2` sign matrix $\mathrm{diag}(-1, 1)$ mapping $(u_L, u_R) \mapsto (-u_L, u_R)$
in the known-bias 4-parameter concave traffic-flow architecture. -/
def lwrSignMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 else 0)
    else (if j = 0 then 0 else 1)

/-- Definitional unfolding of `lwrSignMatrix`. -/
theorem lwrSignMatrix_def :
    lwrSignMatrix = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -1 else 0)
      else (if j = 0 then 0 else 1) := rfl

@[simp, grind =]
theorem mulVec_lwrSignMatrix (uL uR : ℝ) :
    lwrSignMatrix.mulVec ![uL, uR] = ![-uL, uR] := by
  ext i
  fin_cases i <;>
    simp only [lwrSignMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring

/-- With fixed capacity critical point $u_{\max}$, `neuralGodunovFluxConcave f uMax` factors
through the 4-parameter linear map `lwrSignMatrix.mulVec ![uL, uR]`. -/
theorem neuralGodunovFluxConcave_eq_lwrSignMatrix (f : ℝ → ℝ) (uMax uL uR : ℝ) :
    neuralGodunovFluxConcave f uMax uL uR =
      let v := lwrSignMatrix.mulVec ![uL, uR]
      min (f (-NeuralNetwork.relu (v 0 + uMax) + uMax))
        (f (NeuralNetwork.relu (v 1 - uMax) + uMax)) := by
  dsimp only
  rw [mulVec_lwrSignMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    show -uL + uMax = uMax - uL by ring, neuralGodunovFluxConcave_def]

/-- First affine layer $(u_L, u_R) \mapsto (u_{\max} - u_L, u_R - u_{\max})$ of the `12`-parameter
concave pre-flux block. -/
def concaveGenLayer₁ (uMax : ℝ) : NeuralNetwork.AffineLayer 2 2 where
  weight := lwrSignMatrix
  bias := ![uMax, -uMax]

/-- Second affine layer $(z_0, z_1) \mapsto (-z_0 + u_{\max}, z_1 + u_{\max})$ of the
`12`-parameter concave pre-flux block. -/
def concaveGenLayer₂ (uMax : ℝ) : NeuralNetwork.AffineLayer 2 2 where
  weight := lwrSignMatrix
  bias := ![uMax, uMax]

/-- Depth-2, `12`-parameter ReLU `NeuralNetwork.ANN` (`[2, 2, 2]`) realizing the concave pre-flux
block $(u_L, u_R) \mapsto (-\mathrm{ReLU}(u_{\max} - u_L) + u_{\max},
\mathrm{ReLU}(u_R - u_{\max}) + u_{\max})$. -/
def concavePreFluxANN (uMax : ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 2 2
    (NeuralNetwork.ANNChain.cons (concaveGenLayer₁ uMax) (.single (concaveGenLayer₂ uMax)))

/-- Output dimension `2` of `concavePreFluxANN` is nonzero, enabling `0` and `1` indexing. -/
instance instNeZeroOutDimConcavePreFluxANN (uMax : ℝ) :
    NeZero (concavePreFluxANN uMax).outDim := ⟨Nat.succ_ne_zero 1⟩

@[simp, grind =]
theorem inDim_concavePreFluxANN (uMax : ℝ) : (concavePreFluxANN uMax).inDim = 2 := rfl

@[simp, grind =]
theorem outDim_concavePreFluxANN (uMax : ℝ) : (concavePreFluxANN uMax).outDim = 2 := rfl

@[simp, grind =]
theorem length_concavePreFluxANN (uMax : ℝ) : (concavePreFluxANN uMax).length = 2 := rfl

@[simp, grind =]
theorem dims_concavePreFluxANN (uMax : ℝ) : (concavePreFluxANN uMax).dims = [2, 2, 2] := rfl

/-- The full concave pre-flux `ANN` has `6 + 6 = 12` scalar parameters across its two `2 × 2`
affine layers. -/
@[simp, grind =]
theorem paramCount_concavePreFluxANN (uMax : ℝ) : (concavePreFluxANN uMax).paramCount = 12 := rfl

/-- Every layer of `concavePreFluxANN uMax` has strictly positive width (`[2, 2, 2]`). -/
theorem hasPosDims_concavePreFluxANN (uMax : ℝ) : (concavePreFluxANN uMax).HasPosDims := by
  simp only [concavePreFluxANN, NeuralNetwork.ANN.hasPosDims_mk,
    NeuralNetwork.ANNChain.hasPosDims_cons, NeuralNetwork.ANNChain.hasPosDims_single]
  omega

/-- Under `NeuralNetwork.relu`, `concavePreFluxANN uMax` maps `![uL, uR]` to
`![-relu (uMax - uL) + uMax, relu (uR - uMax) + uMax]`. -/
@[simp, grind =]
theorem realize_concavePreFluxANN (uMax uL uR : ℝ) :
    (concavePreFluxANN uMax).realize NeuralNetwork.relu ![uL, uR] =
      ![-NeuralNetwork.relu (uMax - uL) + uMax, NeuralNetwork.relu (uR - uMax) + uMax] := by
  ext i
  fin_cases i <;>
    simp only [concavePreFluxANN, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      concaveGenLayer₁, concaveGenLayer₂, lwrSignMatrix_def, NeuralNetwork.AffineLayer.eval_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.add_apply,
      NeuralNetwork.multidimAct_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    ring_nf

/-- Applying $f$ coordinatewise and taking `min` of the output of `concavePreFluxANN uMax`
recovers `neuralGodunovFluxConcave f uMax uL uR`. -/
theorem min_map_realize_concavePreFluxANN_eq_neuralGodunovFluxConcave
    (f : ℝ → ℝ) (uMax uL uR : ℝ) :
    let y : Fin 2 → ℝ := (concavePreFluxANN uMax).realize NeuralNetwork.relu ![uL, uR]
    min (f (y 0)) (f (y 1)) = neuralGodunovFluxConcave f uMax uL uR := by
  dsimp only
  rw [realize_concavePreFluxANN, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neuralGodunovFluxConcave_def]

/-- Lighthill–Whitham–Richards (LWR) normalized traffic-flow flux $f(u) = u - u^2$. -/
def lwrFlux (u : ℝ) : ℝ := u - u ^ 2

/-- Definitional unfolding of `lwrFlux`. -/
theorem lwrFlux_def (u : ℝ) : lwrFlux u = u - u ^ 2 := rfl

@[simp, grind =]
theorem lwrFlux_zero : lwrFlux 0 = 0 := by norm_num [lwrFlux_def]

@[simp, grind =]
theorem lwrFlux_one : lwrFlux 1 = 0 := by norm_num [lwrFlux_def]

/-- Strict concavity of `lwrFlux` ($u \mapsto u - u^2$) on $\mathbb{R}$. -/
theorem strictConcaveOn_lwrFlux : StrictConcaveOn ℝ Set.univ lwrFlux := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [lwrFlux_def, smul_eq_mul]
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  have hdiff :
      (a * x + b * y - (a * x + b * y) ^ 2) - (a * (x - x ^ 2) + b * (y - y ^ 2)) =
        a * b * (x - y) ^ 2 := by
    subst hb_eq; ring
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith

/-- `lwrFlux` attains its unique global maximum on $\mathbb{R}$ at $u_{\max} = 1 / 2$. -/
theorem isMaxOn_lwrFlux_half : IsMaxOn lwrFlux Set.univ (1 / 2) := by
  intro u _
  change lwrFlux u ≤ lwrFlux (1 / 2)
  rw [lwrFlux_def, lwrFlux_def]
  nlinarith [sq_nonneg (u - 1 / 2)]

/-- On the normalized density interval $[0, 1]$, `lwrFlux` is `1`-Lipschitz (`LipschitzOnWith 1`).
-/
theorem lipschitzOnWith_lwrFlux_Icc_zero_one : LipschitzOnWith 1 lwrFlux (Set.Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, lwrFlux_def, lwrFlux_def,
    show x - x ^ 2 - (y - y ^ 2) = (1 - (x + y)) * (x - y) by ring, abs_mul]
  have hcoef : |1 - (x + y)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx.2, hy.2], by linarith [hx.1, hy.1]⟩
  exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg (x - y))).trans_eq (one_mul _)

/-- Exact concave ReLU Godunov flux representation for the LWR traffic model (`uMax = 1 / 2`). -/
theorem godunovFlux_lwrFlux_eq (uL uR : ℝ) :
    godunovFlux lwrFlux uL uR = neuralGodunovFluxConcave lwrFlux (1 / 2) uL uR :=
  godunovFlux_eq_neuralGodunovFluxConcave strictConcaveOn_lwrFlux.concaveOn
    isMaxOn_lwrFlux_half uL uR

/-- Greenshields traffic-flow flux $f(u) = u - u^2 / 4$ on $[0, 4]$. -/
noncomputable def greenshieldsFlux (u : ℝ) : ℝ := u - u ^ 2 / 4

/-- Definitional unfolding of `greenshieldsFlux`. -/
theorem greenshieldsFlux_def (u : ℝ) : greenshieldsFlux u = u - u ^ 2 / 4 := rfl

@[simp, grind =]
theorem greenshieldsFlux_zero : greenshieldsFlux 0 = 0 := by norm_num [greenshieldsFlux_def]

@[simp, grind =]
theorem greenshieldsFlux_four : greenshieldsFlux 4 = 0 := by norm_num [greenshieldsFlux_def]

/-- Strict concavity of `greenshieldsFlux` ($u \mapsto u - u^2 / 4$) on $\mathbb{R}$. -/
theorem strictConcaveOn_greenshieldsFlux : StrictConcaveOn ℝ Set.univ greenshieldsFlux := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [greenshieldsFlux_def, smul_eq_mul]
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  have hdiff :
      (a * x + b * y - (a * x + b * y) ^ 2 / 4) -
          (a * (x - x ^ 2 / 4) + b * (y - y ^ 2 / 4)) =
        a * b * (x - y) ^ 2 / 4 := by
    subst hb_eq; ring
  have hpos : 0 < a * b * (x - y) ^ 2 / 4 :=
    div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) (by norm_num)
  linarith

/-- `greenshieldsFlux` attains its unique global maximum on $\mathbb{R}$ at $u_{\max} = 2$. -/
theorem isMaxOn_greenshieldsFlux_two : IsMaxOn greenshieldsFlux Set.univ 2 := by
  intro u _
  change greenshieldsFlux u ≤ greenshieldsFlux 2
  rw [greenshieldsFlux_def, greenshieldsFlux_def]
  nlinarith [sq_nonneg (u - 2)]

/-- On the Greenshields density interval $[0, 4]$, `greenshieldsFlux` is `1`-Lipschitz
(`LipschitzOnWith 1`). -/
theorem lipschitzOnWith_greenshieldsFlux_Icc_zero_four :
    LipschitzOnWith 1 greenshieldsFlux (Set.Icc 0 4) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, greenshieldsFlux_def,
    greenshieldsFlux_def,
    show x - x ^ 2 / 4 - (y - y ^ 2 / 4) = (1 - (x + y) / 4) * (x - y) by ring, abs_mul]
  have hcoef : |1 - (x + y) / 4| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx.2, hy.2], by linarith [hx.1, hy.1]⟩
  exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg (x - y))).trans_eq (one_mul _)

/-- Exact concave ReLU Godunov flux representation for the Greenshields traffic model
(`uMax = 2`). -/
theorem godunovFlux_greenshieldsFlux_eq (uL uR : ℝ) :
    godunovFlux greenshieldsFlux uL uR =
      neuralGodunovFluxConcave greenshieldsFlux 2 uL uR :=
  godunovFlux_eq_neuralGodunovFluxConcave strictConcaveOn_greenshieldsFlux.concaveOn
    isMaxOn_greenshieldsFlux_two uL uR

end ConcaveTraffic

end Papers.arxiv_2609_32887
