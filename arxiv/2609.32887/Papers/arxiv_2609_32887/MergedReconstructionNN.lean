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

public import Papers.arxiv_2609_32887.CharacteristicsNewton
public import Papers.arxiv_2609_32887.ConservativeSchemeLoss
public import Papers.arxiv_2609_32887.NeuralGodunovFlux

/-!
# Merged Neural Reconstruction Networks, Zhang–Shu Stability, and End-to-End Synthesis

Formalization of the single-cell and four-cell interface reconstruction artificial neural networks
(`NeuralNetwork.ANN`), the merged reconstruction-plus-Godunov pre-flux networks for symmetric
convex, general convex, and concave conservation laws, their exact equivalence to second-order
MUSCL-Godunov finite-volume schemes across deep $N$-step residual time marching, the Zhang–Shu
convex-decomposition invariant-domain theorem under the half-CFL condition $\lambda K \le 1/2$,
and unconditional end-to-end synthesis theorems for the inviscid Burgers and
Lighthill–Whitham–Richards / Greenshields traffic-flow benchmarks from Fekete, Izsák, and Kupás
(`arXiv:2609.32887`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2609_32887`:

- **Single-cell and 4-cell interface reconstruction `ANN`s**:
  `cellEdgeInputMatrix`, `cellEdgeInputMatrix_def`, `mulVec_cellEdgeInputMatrix`,
  `cellEdgeOutputMatrix`, `cellEdgeOutputMatrix_def`, `mulVec_cellEdgeOutputMatrix`,
  `cellEdgeReconANN`, `cellEdgeReconANN_def`, `inDim_cellEdgeReconANN`, `outDim_cellEdgeReconANN`,
  `length_cellEdgeReconANN`, `hasPosDims_cellEdgeReconANN`, `realize_cellEdgeReconANN`,
  `realize_cellEdgeReconANN_eq`, `realize_cellEdgeReconANN_zero`, `interfaceStencilMatrix`,
  `interfaceStencilMatrix_def`, `mulVec_interfaceStencilMatrix`, `interfaceSelectMatrix`,
  `interfaceSelectMatrix_def`, `mulVec_interfaceSelectMatrix`, `interfaceReconANN`,
  `interfaceReconANN_def`, `inDim_interfaceReconANN`, `outDim_interfaceReconANN`,
  `length_interfaceReconANN`, `hasPosDims_interfaceReconANN`, `realize_interfaceReconANN`,
  `realize_interfaceReconANN_eq`, `realize_interfaceReconANN_zero`.
- **Merged pre-flux `ANN`s, interface fluxes, and exact equivalence to MUSCL-Godunov**:
  `musclGodunovInterfaceFlux`, `musclGodunovInterfaceFlux_def`, `musclGodunovInterfaceFlux_apply`,
  `musclGodunovInterfaceFlux_zero`, `periodic_musclGodunovInterfaceFlux`,
  `mergedReconMatrixPreFluxANN`, `mergedReconMatrixPreFluxANN_def`,
  `inDim_mergedReconMatrixPreFluxANN`, `outDim_mergedReconMatrixPreFluxANN`,
  `length_mergedReconMatrixPreFluxANN`, `hasPosDims_mergedReconMatrixPreFluxANN`,
  `realize_mergedReconMatrixPreFluxANN`, `mergedReconGenPreFluxANN`, `mergedReconGenPreFluxANN_def`,
  `inDim_mergedReconGenPreFluxANN`, `outDim_mergedReconGenPreFluxANN`,
  `length_mergedReconGenPreFluxANN`, `hasPosDims_mergedReconGenPreFluxANN`,
  `realize_mergedReconGenPreFluxANN`, `mergedReconConcavePreFluxANN`,
  `mergedReconConcavePreFluxANN_def`, `inDim_mergedReconConcavePreFluxANN`,
  `outDim_mergedReconConcavePreFluxANN`, `length_mergedReconConcavePreFluxANN`,
  `hasPosDims_mergedReconConcavePreFluxANN`, `realize_mergedReconConcavePreFluxANN`,
  `neuralMergedMatrixInterfaceFlux`, `neuralMergedMatrixInterfaceFlux_def`,
  `neuralMergedMatrixInterfaceFlux_apply`, `neuralMergedMatrixInterfaceFlux_eq_neuralMatrixFlux`,
  `periodic_neuralMergedMatrixInterfaceFlux`,
  `sum_Icc_fvDeepMarch_neuralMergedMatrixInterfaceFlux_periodic`,
  `neuralMergedGenInterfaceFlux`, `neuralMergedGenInterfaceFlux_def`,
  `neuralMergedGenInterfaceFlux_apply`, `neuralMergedGenInterfaceFlux_eq_neuralGodunovFluxGen`,
  `periodic_neuralMergedGenInterfaceFlux`,
  `sum_Icc_fvDeepMarch_neuralMergedGenInterfaceFlux_periodic`,
  `neuralMergedConcaveInterfaceFlux`, `neuralMergedConcaveInterfaceFlux_def`,
  `neuralMergedConcaveInterfaceFlux_apply`,
  `neuralMergedConcaveInterfaceFlux_eq_neuralGodunovFluxConcave`,
  `periodic_neuralMergedConcaveInterfaceFlux`,
  `sum_Icc_fvDeepMarch_neuralMergedConcaveInterfaceFlux_periodic`,
  `neuralMergedMatrixInterfaceFlux_eq_musclGodunovInterfaceFlux`,
  `fvDeepMarch_neuralMergedMatrixInterfaceFlux_eq`,
  `neuralMergedMatrixInterfaceFlux_zero_slopes`,
  `fvDeepMarch_neuralMergedMatrixInterfaceFlux_zero_slopes_eq_godunov`,
  `neuralMergedGenInterfaceFlux_eq_musclGodunovInterfaceFlux`,
  `fvDeepMarch_neuralMergedGenInterfaceFlux_eq`,
  `neuralMergedConcaveInterfaceFlux_eq_musclGodunovInterfaceFlux`,
  `fvDeepMarch_neuralMergedConcaveInterfaceFlux_eq`,
  `neuralMergedConcaveInterfaceFlux_lwrFlux_eq`,
  `fvDeepMarch_neuralMergedConcaveInterfaceFlux_lwrFlux_eq`,
  `neuralMergedConcaveInterfaceFlux_greenshieldsFlux_eq`,
  `fvDeepMarch_neuralMergedConcaveInterfaceFlux_greenshieldsFlux_eq`.
- **Zhang–Shu convex-decomposition invariant-domain theorem (`lam * K ≤ 1 / 2`)**:
  `continuous_piecewiseLinearLimiter_of_isSwebyTVDLimiter`,
  `generalFVStep_musclGodunov_zhangShu_decomp`, `generalFVStep_musclGodunovInterfaceFlux_mem_Icc`,
  `fvDeepMarch_musclGodunovInterfaceFlux_mem_Icc`,
  `fvDeepMarch_neuralMergedMatrixInterfaceFlux_mem_Icc`,
  `fvDeepMarch_neuralMergedGenInterfaceFlux_mem_Icc`,
  `fvDeepMarch_neuralMergedConcaveInterfaceFlux_mem_Icc`.
- **Assumption-free end-to-end synthesis theorems**:
  `burgers_neural_conservation_end_to_end_synthesis`,
  `traffic_flow_neural_end_to_end_synthesis`.

## Source correspondence

- Source file: `main.tex`.
- Section 2.3 complete reconstruction-plus-Godunov architecture (lines 1012–1055):
  `cellEdgeReconANN`, `realize_cellEdgeReconANN_eq`, `interfaceReconANN`,
  `realize_interfaceReconANN_eq`, `realize_interfaceReconANN_zero`, `musclGodunovInterfaceFlux`,
  `mergedReconMatrixPreFluxANN`, `mergedReconGenPreFluxANN`, `neuralMergedMatrixInterfaceFlux`,
  `neuralMergedGenInterfaceFlux`, `neuralMergedMatrixInterfaceFlux_eq_musclGodunovInterfaceFlux`,
  `fvDeepMarch_neuralMergedMatrixInterfaceFlux_eq`,
  `fvDeepMarch_neuralMergedMatrixInterfaceFlux_zero_slopes_eq_godunov`,
  `neuralMergedGenInterfaceFlux_eq_musclGodunovInterfaceFlux`.
- Concave traffic-flow architecture `\eqref{LWR_flux}` and Greenshields comparison
  `\label{table:NN}` (lines 1100–1118, 1228–1251, 1458–1495): `mergedReconConcavePreFluxANN`,
  `neuralMergedConcaveInterfaceFlux`,
  `neuralMergedConcaveInterfaceFlux_eq_musclGodunovInterfaceFlux`,
  `fvDeepMarch_neuralMergedConcaveInterfaceFlux_eq`,
  `fvDeepMarch_neuralMergedConcaveInterfaceFlux_lwrFlux_eq`,
  `fvDeepMarch_neuralMergedConcaveInterfaceFlux_greenshieldsFlux_eq`,
  `traffic_flow_neural_end_to_end_synthesis`.
- Experimental CFL regimes `{0.5, 0.25, 0.125}` and classical vs. learned limiter benchmarks
  `\label{disc_par_sect}`, `\label{learning_G_sect}`, `\label{learning_R_sect}`,
  `\label{tab:cfl_limiters}` (lines 1087–1126, 1199–1455):
  `generalFVStep_musclGodunov_zhangShu_decomp`, `fvDeepMarch_musclGodunovInterfaceFlux_mem_Icc`,
  `fvDeepMarch_neuralMergedMatrixInterfaceFlux_mem_Icc`,
  `fvDeepMarch_neuralMergedConcaveInterfaceFlux_mem_Icc`,
  `burgers_neural_conservation_end_to_end_synthesis`.
-/

@[expose] public section

namespace Papers.arxiv_2609_32887

open NumericalAnalysis.FiniteVolume

/-! ### 1. Single-Cell and Four-Cell Interface Reconstruction `ANN`s -/

section ReconstructionANN

/-- Linear input-duplication matrix $W_{\mathrm{in}} \in \mathbb{R}^{4 \times 3}$ mapping a 3-cell
stencil $(u_L, u_C, u_R)$ to $(u_L, u_C, u_R, u_C)$ so that the central cell average is preserved
in parallel with slope reconstruction. -/
def cellEdgeInputMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j.val = ![0, 1, 2, 1] i then 1 else 0

theorem cellEdgeInputMatrix_def :
    cellEdgeInputMatrix = Matrix.of fun i j ↦ if j.val = ![0, 1, 2, 1] i then 1 else 0 := rfl

/-- Action of `cellEdgeInputMatrix` on `![uL, uC, uR]` appends a copy of `uC`. -/
@[simp, grind =] theorem mulVec_cellEdgeInputMatrix (uL uC uR : ℝ) :
    cellEdgeInputMatrix.mulVec ![uL, uC, uR] = Fin.append ![uL, uC, uR] ![uC] := by
  have h0 : Fin.append ![uL, uC, uR] ![uC] 0 = uL := Fin.append_left ![uL, uC, uR] ![uC] 0
  have h1 : Fin.append ![uL, uC, uR] ![uC] 1 = uC := Fin.append_left ![uL, uC, uR] ![uC] 1
  have h2 : Fin.append ![uL, uC, uR] ![uC] 2 = uR := Fin.append_left ![uL, uC, uR] ![uC] 2
  have h3 : Fin.append ![uL, uC, uR] ![uC] 3 = uC := Fin.append_right ![uL, uC, uR] ![uC] 0
  ext i; fin_cases i <;>
    simp [cellEdgeInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2, h3]

/-- Linear output-combination matrix $W_{\mathrm{out}} \in \mathbb{R}^{2 \times 2}$ mapping
$(s, u_C)$ to the left and right cell-edge states $(u_C - s/2, u_C + s/2)$. -/
noncomputable def cellEdgeOutputMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -(1 / 2) else 1) else (if j = 0 then 1 / 2 else 1)

theorem cellEdgeOutputMatrix_def :
    cellEdgeOutputMatrix = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -(1 / 2) else 1) else (if j = 0 then 1 / 2 else 1) := rfl

/-- Action of `cellEdgeOutputMatrix` on `![s, uC]` produces `![uC - s / 2, uC + s / 2]`. -/
@[simp, grind =] theorem mulVec_cellEdgeOutputMatrix (s uC : ℝ) :
    cellEdgeOutputMatrix.mulVec ![s, uC] = ![uC - s / 2, uC + s / 2] := by
  ext i; fin_cases i <;>
    simp only [cellEdgeOutputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring

/-- Depth-3 ReLU `NeuralNetwork.ANN` (`3 → 2`) mapping a 3-cell stencil `![uL, uC, uR]` to the
reconstructed left and right cell-edge states `![uC - s / 2, uC + s / 2]`, assembled by composing
stencil duplication, parallel slope-limiter and depth-extended ReLU identity blocks, and edge
combination. -/
noncomputable def cellEdgeReconANN {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) :
    NeuralNetwork.ANN :=
  NeuralNetwork.ANN.comp₃
    (NeuralNetwork.ANN.matrixANN cellEdgeOutputMatrix)
    ((limiterSlopeANN x m).parallel₂ ((NeuralNetwork.ANN.idRelu 1).extendDepth 3)
      (by rw [length_limiterSlopeANN,
            NeuralNetwork.ANN.length_extendDepth (NeuralNetwork.ANN.idRelu 1) (by simp)]))
    (NeuralNetwork.ANN.matrixANN cellEdgeInputMatrix) (by simp) (by simp)

theorem cellEdgeReconANN_def {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) :
    cellEdgeReconANN x m =
      NeuralNetwork.ANN.comp₃
        (NeuralNetwork.ANN.matrixANN cellEdgeOutputMatrix)
        ((limiterSlopeANN x m).parallel₂ ((NeuralNetwork.ANN.idRelu 1).extendDepth 3)
          (by rw [length_limiterSlopeANN,
                NeuralNetwork.ANN.length_extendDepth (NeuralNetwork.ANN.idRelu 1) (by simp)]))
        (NeuralNetwork.ANN.matrixANN cellEdgeInputMatrix) (by simp) (by simp) := rfl

@[simp, grind =] theorem inDim_cellEdgeReconANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) : (cellEdgeReconANN x m).inDim = 3 := rfl
@[simp, grind =] theorem outDim_cellEdgeReconANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) : (cellEdgeReconANN x m).outDim = 2 := rfl
@[simp, grind =] theorem length_cellEdgeReconANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) : (cellEdgeReconANN x m).length = 3 := by
  rw [cellEdgeReconANN_def, NeuralNetwork.ANN.length_comp₃, NeuralNetwork.ANN.length_matrixANN,
    NeuralNetwork.ANN.length_parallel₂, length_limiterSlopeANN, NeuralNetwork.ANN.length_matrixANN]

/-- Every layer of `cellEdgeReconANN x m` has strictly positive width. -/
theorem hasPosDims_cellEdgeReconANN {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) :
    (cellEdgeReconANN x m).HasPosDims := by
  rw [cellEdgeReconANN_def, NeuralNetwork.ANN.comp₃_def]
  exact NeuralNetwork.ANN.hasPosDims_comp _
    (NeuralNetwork.ANN.hasPosDims_comp _
      ((NeuralNetwork.ANN.hasPosDims_matrixANN _).mpr ⟨by omega, by omega⟩)
      (NeuralNetwork.ANN.hasPosDims_parallel₂ _ (hasPosDims_limiterSlopeANN x m)))
    ((NeuralNetwork.ANN.hasPosDims_matrixANN _).mpr ⟨by omega, by omega⟩)

private lemma fin_append_one_one (a b : Fin 1 → ℝ) : Fin.append a b = ![a 0, b 0] := by
  have h0 : Fin.append a b 0 = a 0 := Fin.append_left a b 0
  have h1 : Fin.append a b 1 = b 0 := Fin.append_right a b 0
  ext i; fin_cases i <;> simp [h0, h1]

/-- General ReLU realization of `cellEdgeReconANN x m` in terms of `limiterSubNetPos +
limiterSubNetNeg`. -/
theorem realize_cellEdgeReconANN {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ)
    (uL uC uR : ℝ) :
    (cellEdgeReconANN x m).realize NeuralNetwork.relu ![uL, uC, uR] =
      let s := limiterSubNetPos x m (uC - uL) (uR - uC) +
        limiterSubNetNeg x m (uC - uL) (uR - uC)
      ![uC - s / 2, uC + s / 2] := by
  have hlen : (limiterSlopeANN x m).length =
      ((NeuralNetwork.ANN.idRelu 1).extendDepth 3).length := by
    rw [length_limiterSlopeANN,
      NeuralNetwork.ANN.length_extendDepth (NeuralNetwork.ANN.idRelu 1) (by simp)]
  have hc := (NeuralNetwork.ANN.realize_comp₃
    (NeuralNetwork.ANN.matrixANN cellEdgeOutputMatrix)
    ((limiterSlopeANN x m).parallel₂ ((NeuralNetwork.ANN.idRelu 1).extendDepth 3) hlen)
    (NeuralNetwork.ANN.matrixANN cellEdgeInputMatrix)
    (by simp) (by simp) NeuralNetwork.relu ![uL, uC, uR]).trans
    (NeuralNetwork.ANN.realize_matrixANN cellEdgeOutputMatrix NeuralNetwork.relu _)
  have hin : (NeuralNetwork.ANN.matrixANN cellEdgeInputMatrix).realize
      NeuralNetwork.relu ![uL, uC, uR] = Fin.append ![uL, uC, uR] ![uC] := by
    rw [NeuralNetwork.ANN.realize_matrixANN, mulVec_cellEdgeInputMatrix]
  have hstep₁ := (congrArg (fun w : Fin 4 → ℝ ↦ cellEdgeOutputMatrix.mulVec
      (((limiterSlopeANN x m).parallel₂ ((NeuralNetwork.ANN.idRelu 1).extendDepth 3) hlen).realize
        NeuralNetwork.relu w)) hin).trans
      (congrArg cellEdgeOutputMatrix.mulVec
        (NeuralNetwork.ANN.realize_parallel₂ (limiterSlopeANN x m)
          ((NeuralNetwork.ANN.idRelu 1).extendDepth 3) hlen NeuralNetwork.relu ![uL, uC, uR] ![uC]))
  have hid : ((NeuralNetwork.ANN.idRelu 1).extendDepth 3).realize NeuralNetwork.relu ![uC] =
      ![uC] := (NeuralNetwork.ANN.realize_extendDepth (NeuralNetwork.ANN.idRelu 1) 3 ![uC]).trans
    (NeuralNetwork.ANN.realize_idRelu 1 ![uC])
  let s := limiterSubNetPos x m (uC - uL) (uR - uC) + limiterSubNetNeg x m (uC - uL) (uR - uC)
  have happ : Fin.append ((limiterSlopeANN x m).realize NeuralNetwork.relu ![uL, uC, uR])
      (((NeuralNetwork.ANN.idRelu 1).extendDepth 3).realize NeuralNetwork.relu ![uC]) = ![s, uC] :=
    (congrArg (Fin.append ((limiterSlopeANN x m).realize NeuralNetwork.relu ![uL, uC, uR]))
      hid).trans ((fin_append_one_one _ ![uC]).trans
      (congrArg (fun z : ℝ ↦ ![z, uC]) (realize_limiterSlopeANN x m uL uC uR)))
  exact ((hc.trans hstep₁).trans (congrArg cellEdgeOutputMatrix.mulVec happ)).trans
    (mulVec_cellEdgeOutputMatrix s uC)

/-- For strictly increasing breakpoints with $x_0 = 0$, $x_{n+1} = 1$, and continuous
`piecewiseLinearLimiter x m`, `cellEdgeReconANN x m` realizes the exact MUSCL left and right cell
edges. -/
theorem realize_cellEdgeReconANN_eq {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    {m : Fin (n + 1) → ℝ} (hcont : Continuous (piecewiseLinearLimiter x m)) (uL uC uR : ℝ) :
    (cellEdgeReconANN x m).realize NeuralNetwork.relu ![uL, uC, uR] =
      ![limiterLeftEdge (piecewiseLinearLimiter x m) uL uC uR,
        limiterRightEdge (piecewiseLinearLimiter x m) uL uC uR] := by
  rw [realize_cellEdgeReconANN]; dsimp only
  rw [limiterSubNetPos_add_limiterSubNetNeg_eq_reconstructedSlope hx0 hxn hmono hcont,
    limiterLeftEdge_def, limiterRightEdge_def]

/-- Zero-slope collapse (`m = 0`) of `cellEdgeReconANN`: for every breakpoint vector `x`,
`(cellEdgeReconANN x 0).realize NeuralNetwork.relu ![uL, uC, uR] = ![uC, uC]`. -/
@[simp, grind =] theorem realize_cellEdgeReconANN_zero {n : ℕ} (x : Fin (n + 2) → ℝ)
    (uL uC uR : ℝ) :
    (cellEdgeReconANN x 0).realize NeuralNetwork.relu ![uL, uC, uR] = ![uC, uC] := by
  rw [realize_cellEdgeReconANN]; dsimp only
  rw [limiterSubNetNeg_def, limiterSubNetPos_def, limiterSubNetPos_def]; simp

/-- Stencil-duplication matrix $W_{\mathrm{stencil}} \in \mathbb{R}^{6 \times 4}$ mapping a 4-cell
interface stencil $(u_0, u_1, u_2, u_3)$ across interface $j + 1/2$ to the concatenated 3-cell
stencils $(u_0, u_1, u_2, u_1, u_2, u_3)$ for cells $j$ and $j + 1$. -/
def interfaceStencilMatrix : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if j.val = ![0, 1, 2, 1, 2, 3] i then 1 else 0

theorem interfaceStencilMatrix_def :
    interfaceStencilMatrix =
      Matrix.of fun i j ↦ if j.val = ![0, 1, 2, 1, 2, 3] i then 1 else 0 := rfl

/-- Action of `interfaceStencilMatrix` splits `![u₀, u₁, u₂, u₃]` into the adjacent 3-cell stencils
`![u₀, u₁, u₂]` and `![u₁, u₂, u₃]`. -/
@[simp, grind =] theorem mulVec_interfaceStencilMatrix (u₀ u₁ u₂ u₃ : ℝ) :
    interfaceStencilMatrix.mulVec ![u₀, u₁, u₂, u₃] = Fin.append ![u₀, u₁, u₂] ![u₁, u₂, u₃] := by
  have h0 := Fin.append_left ![u₀, u₁, u₂] ![u₁, u₂, u₃] 0
  have h1 := Fin.append_left ![u₀, u₁, u₂] ![u₁, u₂, u₃] 1
  have h2 := Fin.append_left ![u₀, u₁, u₂] ![u₁, u₂, u₃] 2
  have h3 := Fin.append_right ![u₀, u₁, u₂] ![u₁, u₂, u₃] 0
  have h4 := Fin.append_right ![u₀, u₁, u₂] ![u₁, u₂, u₃] 1
  have h5 := Fin.append_right ![u₀, u₁, u₂] ![u₁, u₂, u₃] 2
  change Fin.append _ _ 0 = _ at h0; change Fin.append _ _ 1 = _ at h1
  change Fin.append _ _ 2 = _ at h2; change Fin.append _ _ 3 = _ at h3
  change Fin.append _ _ 4 = _ at h4; change Fin.append _ _ 5 = _ at h5
  ext i; fin_cases i <;>
    simp [interfaceStencilMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      h0, h1, h2, h3, h4, h5]

/-- Interface-selection matrix $W_{\mathrm{sel}} \in \mathbb{R}^{2 \times 4}$ extracting
$(u_j^R, u_{j+1}^L) = (v_1, v_2)$ from $(u_j^L, u_j^R, u_{j+1}^L, u_{j+1}^R)$. -/
def interfaceSelectMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j.val = 1 then 1 else 0) else (if j.val = 2 then 1 else 0)

theorem interfaceSelectMatrix_def :
    interfaceSelectMatrix = Matrix.of fun i j ↦
      if i = 0 then (if j.val = 1 then 1 else 0) else (if j.val = 2 then 1 else 0) := rfl

/-- Action of `interfaceSelectMatrix` on `Fin.append vL vR` selects `![vL 1, vR 0]`. -/
@[simp, grind =] theorem mulVec_interfaceSelectMatrix (vL vR : Fin 2 → ℝ) :
    interfaceSelectMatrix.mulVec (Fin.append vL vR) = ![vL 1, vR 0] := by
  have h1 : Fin.append vL vR 1 = vL 1 := Fin.append_left vL vR 1
  have h2 : Fin.append vL vR 2 = vR 0 := Fin.append_right vL vR 0
  ext i; fin_cases i <;>
    simp [interfaceSelectMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h1, h2]

/-- Depth-3 ReLU `NeuralNetwork.ANN` (`4 → 2`) mapping a 4-cell stencil `![u₀, u₁, u₂, u₃]` across
interface $j + 1/2$ to the reconstructed interface pair `![u_{j+1/2}^L, u_{j+1/2}^R] =
![u_j^R, u_{j+1}^L]`. -/
noncomputable def interfaceReconANN {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) :
    NeuralNetwork.ANN :=
  NeuralNetwork.ANN.comp₃
    (NeuralNetwork.ANN.matrixANN interfaceSelectMatrix)
    ((cellEdgeReconANN x m).parallel₂ (cellEdgeReconANN x m) rfl)
    (NeuralNetwork.ANN.matrixANN interfaceStencilMatrix) (by simp) (by simp)

theorem interfaceReconANN_def {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) :
    interfaceReconANN x m =
      NeuralNetwork.ANN.comp₃
        (NeuralNetwork.ANN.matrixANN interfaceSelectMatrix)
        ((cellEdgeReconANN x m).parallel₂ (cellEdgeReconANN x m) rfl)
        (NeuralNetwork.ANN.matrixANN interfaceStencilMatrix) (by simp) (by simp) := rfl

@[simp, grind =] theorem inDim_interfaceReconANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) : (interfaceReconANN x m).inDim = 4 := rfl
@[simp, grind =] theorem outDim_interfaceReconANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) : (interfaceReconANN x m).outDim = 2 := rfl
@[simp, grind =] theorem length_interfaceReconANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) : (interfaceReconANN x m).length = 3 := by
  rw [interfaceReconANN_def, NeuralNetwork.ANN.length_comp₃, NeuralNetwork.ANN.length_matrixANN,
    NeuralNetwork.ANN.length_parallel₂, length_cellEdgeReconANN, NeuralNetwork.ANN.length_matrixANN]

/-- Every layer of `interfaceReconANN x m` has strictly positive width. -/
theorem hasPosDims_interfaceReconANN {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) :
    (interfaceReconANN x m).HasPosDims := by
  rw [interfaceReconANN_def, NeuralNetwork.ANN.comp₃_def]
  exact NeuralNetwork.ANN.hasPosDims_comp _
    (NeuralNetwork.ANN.hasPosDims_comp _
      ((NeuralNetwork.ANN.hasPosDims_matrixANN _).mpr ⟨by omega, by omega⟩)
      (NeuralNetwork.ANN.hasPosDims_parallel₂ rfl (hasPosDims_cellEdgeReconANN x m)))
    ((NeuralNetwork.ANN.hasPosDims_matrixANN _).mpr ⟨by omega, by omega⟩)

/-- Realization of `interfaceReconANN x m` in terms of the two adjacent `cellEdgeReconANN`
realizations. -/
theorem realize_interfaceReconANN {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ)
    (u₀ u₁ u₂ u₃ : ℝ) :
    (interfaceReconANN x m).realize NeuralNetwork.relu ![u₀, u₁, u₂, u₃] =
      let eL : Fin 2 → ℝ := (cellEdgeReconANN x m).realize NeuralNetwork.relu ![u₀, u₁, u₂]
      let eR : Fin 2 → ℝ := (cellEdgeReconANN x m).realize NeuralNetwork.relu ![u₁, u₂, u₃]
      ![eL 1, eR 0] := by
  have hc := (NeuralNetwork.ANN.realize_comp₃
    (NeuralNetwork.ANN.matrixANN interfaceSelectMatrix)
    ((cellEdgeReconANN x m).parallel₂ (cellEdgeReconANN x m) rfl)
    (NeuralNetwork.ANN.matrixANN interfaceStencilMatrix)
    (by simp) (by simp) NeuralNetwork.relu ![u₀, u₁, u₂, u₃]).trans
    (NeuralNetwork.ANN.realize_matrixANN interfaceSelectMatrix NeuralNetwork.relu _)
  have hin : (NeuralNetwork.ANN.matrixANN interfaceStencilMatrix).realize
      NeuralNetwork.relu ![u₀, u₁, u₂, u₃] = Fin.append ![u₀, u₁, u₂] ![u₁, u₂, u₃] := by
    rw [NeuralNetwork.ANN.realize_matrixANN, mulVec_interfaceStencilMatrix]
  have hstep₁ := (congrArg (fun w : Fin 6 → ℝ ↦ interfaceSelectMatrix.mulVec
      (((cellEdgeReconANN x m).parallel₂ (cellEdgeReconANN x m) rfl).realize
        NeuralNetwork.relu w)) hin).trans
      (congrArg interfaceSelectMatrix.mulVec
        (NeuralNetwork.ANN.realize_parallel₂ (cellEdgeReconANN x m) (cellEdgeReconANN x m) rfl
          NeuralNetwork.relu ![u₀, u₁, u₂] ![u₁, u₂, u₃]))
  exact (hc.trans hstep₁).trans (mulVec_interfaceSelectMatrix _ _)

/-- For strictly increasing breakpoints with $x_0 = 0$, $x_{n+1} = 1$, and continuous
`piecewiseLinearLimiter x m`, `interfaceReconANN x m` maps `![u₀, u₁, u₂, u₃]` to the exact MUSCL
interface states `![limiterRightEdge Φ u₀ u₁ u₂, limiterLeftEdge Φ u₁ u₂ u₃]`. -/
theorem realize_interfaceReconANN_eq {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    {m : Fin (n + 1) → ℝ} (hcont : Continuous (piecewiseLinearLimiter x m)) (u₀ u₁ u₂ u₃ : ℝ) :
    (interfaceReconANN x m).realize NeuralNetwork.relu ![u₀, u₁, u₂, u₃] =
      ![limiterRightEdge (piecewiseLinearLimiter x m) u₀ u₁ u₂,
        limiterLeftEdge (piecewiseLinearLimiter x m) u₁ u₂ u₃] := by
  rw [realize_interfaceReconANN]; dsimp only
  rw [realize_cellEdgeReconANN_eq hx0 hxn hmono hcont u₀ u₁ u₂,
    realize_cellEdgeReconANN_eq hx0 hxn hmono hcont u₁ u₂ u₃, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val_zero]

/-- Zero-slope reduction (`m = 0`): for any breakpoint vector `x`, `interfaceReconANN x 0` reduces
to the first-order interface projection `![u₀, u₁, u₂, u₃] ↦ ![u₁, u₂]`. -/
@[simp, grind =] theorem realize_interfaceReconANN_zero {n : ℕ} (x : Fin (n + 2) → ℝ)
    (u₀ u₁ u₂ u₃ : ℝ) :
    (interfaceReconANN x 0).realize NeuralNetwork.relu ![u₀, u₁, u₂, u₃] = ![u₁, u₂] := by
  rw [realize_interfaceReconANN]; dsimp only
  rw [realize_cellEdgeReconANN_zero, realize_cellEdgeReconANN_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]

end ReconstructionANN

/-! ### 2. Merged Reconstruction + Godunov Pre-Flux `ANN`s and MUSCL-Godunov Equivalence -/

section MergedPreFluxAndEquivalence

/-- Second-order MUSCL-Godunov numerical interface flux $\hat f_{j+1/2}(u) =
\hat f_{\mathrm{God}}(u_j^R, u_{j+1}^L)$ evaluating Godunov's flux on the reconstructed interface
states from the 4-cell stencil $(u_{j-1}, u_j, u_{j+1}, u_{j+2})$. -/
noncomputable def musclGodunovInterfaceFlux (f Φ : ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  godunovFlux f (limiterRightEdge Φ (u (j - 1)) (u j) (u (j + 1)))
    (limiterLeftEdge Φ (u j) (u (j + 1)) (u (j + 2)))

theorem musclGodunovInterfaceFlux_def (f Φ : ℝ → ℝ) (u : ℤ → ℝ) :
    musclGodunovInterfaceFlux f Φ u = fun j ↦
      godunovFlux f (limiterRightEdge Φ (u (j - 1)) (u j) (u (j + 1)))
        (limiterLeftEdge Φ (u j) (u (j + 1)) (u (j + 2))) := rfl

@[simp, grind =] theorem musclGodunovInterfaceFlux_apply (f Φ : ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) :
    musclGodunovInterfaceFlux f Φ u j =
      godunovFlux f (limiterRightEdge Φ (u (j - 1)) (u j) (u (j + 1)))
        (limiterLeftEdge Φ (u j) (u (j + 1)) (u (j + 2))) := rfl

/-- Zero-limiter reduction of `musclGodunovInterfaceFlux` to first-order `godunovFlux`. -/
@[grind =] theorem musclGodunovInterfaceFlux_zero (f : ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) :
    musclGodunovInterfaceFlux f 0 u j = godunovFlux f (u j) (u (j + 1)) := by
  rw [musclGodunovInterfaceFlux_apply, limiterRightEdge_def, limiterLeftEdge_def,
    reconstructedSlope_def, reconstructedSlope_def]; simp

private lemma stencil4_periodic {u : ℤ → ℝ} {P : ℤ} (hu : Function.Periodic u P) (j : ℤ) :
    ![u (j + P - 1), u (j + P), u (j + P + 1), u (j + P + 2)] =
      ![u (j - 1), u j, u (j + 1), u (j + 2)] := by
  rw [show j + P - 1 = j - 1 + P by omega, show j + P + 1 = j + 1 + P by omega,
    show j + P + 2 = j + 2 + P by omega, hu (j - 1), hu j, hu (j + 1), hu (j + 2)]

private lemma periodic_of_stencil4 (g : (Fin 4 → ℝ) → ℝ) {u : ℤ → ℝ} {P : ℤ}
    (hu : Function.Periodic u P) :
    Function.Periodic (fun j ↦ g ![u (j - 1), u j, u (j + 1), u (j + 2)]) P :=
  fun j ↦ congrArg g (stencil4_periodic hu j)

/-- `musclGodunovInterfaceFlux f Φ` preserves spatial $P$-periodicity. -/
theorem periodic_musclGodunovInterfaceFlux (f Φ : ℝ → ℝ) {u : ℤ → ℝ} {P : ℤ}
    (hu : Function.Periodic u P) : Function.Periodic (musclGodunovInterfaceFlux f Φ u) P :=
  periodic_of_stencil4 (fun v ↦ godunovFlux f (limiterRightEdge Φ (v 0) (v 1) (v 2))
    (limiterLeftEdge Φ (v 1) (v 2) (v 3))) hu

/-- Merged depth-3 pre-flux `NeuralNetwork.ANN` (`4 → 2`) composing the single-layer sign/weight
matrix `matrixANN A` with `interfaceReconANN x m` for symmetric convex conservation laws. -/
noncomputable def mergedReconMatrixPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : NeuralNetwork.ANN :=
  (NeuralNetwork.ANN.matrixANN A).comp (interfaceReconANN x m) (by simp)

theorem mergedReconMatrixPreFluxANN_def {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    mergedReconMatrixPreFluxANN x m A =
      (NeuralNetwork.ANN.matrixANN A).comp (interfaceReconANN x m) (by simp) := rfl

@[simp, grind =] theorem inDim_mergedReconMatrixPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (mergedReconMatrixPreFluxANN x m A).inDim = 4 := rfl
@[simp, grind =] theorem outDim_mergedReconMatrixPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (mergedReconMatrixPreFluxANN x m A).outDim = 2 := rfl
@[simp, grind =] theorem length_mergedReconMatrixPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (mergedReconMatrixPreFluxANN x m A).length = 3 := by
  rw [mergedReconMatrixPreFluxANN_def, NeuralNetwork.ANN.length_comp,
    NeuralNetwork.ANN.length_matrixANN, length_interfaceReconANN]

/-- Every layer of `mergedReconMatrixPreFluxANN x m A` has strictly positive width. -/
theorem hasPosDims_mergedReconMatrixPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (mergedReconMatrixPreFluxANN x m A).HasPosDims :=
  NeuralNetwork.ANN.hasPosDims_comp _
    ((NeuralNetwork.ANN.hasPosDims_matrixANN A).mpr ⟨by omega, by omega⟩)
    (hasPosDims_interfaceReconANN x m)

@[simp, grind =] theorem realize_mergedReconMatrixPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 4 → ℝ) :
    (mergedReconMatrixPreFluxANN x m A).realize NeuralNetwork.relu v =
      A.mulVec ((interfaceReconANN x m).realize NeuralNetwork.relu v) :=
  (NeuralNetwork.ANN.realize_comp (NeuralNetwork.ANN.matrixANN A) (interfaceReconANN x m)
    (by simp) NeuralNetwork.relu v).trans (NeuralNetwork.ANN.realize_matrixANN A _ _)

/-- Merged depth-4 pre-flux `NeuralNetwork.ANN` (`4 → 2`) composing `godunovGenPreFluxANN uMin`
with `interfaceReconANN x m` for general convex conservation laws with minimizer $u_{\min}$. -/
noncomputable def mergedReconGenPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMin : ℝ) : NeuralNetwork.ANN :=
  (godunovGenPreFluxANN uMin).comp (interfaceReconANN x m) (by simp)

theorem mergedReconGenPreFluxANN_def {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMin : ℝ) :
    mergedReconGenPreFluxANN x m uMin =
      (godunovGenPreFluxANN uMin).comp (interfaceReconANN x m) (by simp) := rfl

@[simp, grind =] theorem inDim_mergedReconGenPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMin : ℝ) : (mergedReconGenPreFluxANN x m uMin).inDim = 4 := rfl
@[simp, grind =] theorem outDim_mergedReconGenPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMin : ℝ) : (mergedReconGenPreFluxANN x m uMin).outDim = 2 := rfl
@[simp, grind =] theorem length_mergedReconGenPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMin : ℝ) : (mergedReconGenPreFluxANN x m uMin).length = 4 := by
  rw [mergedReconGenPreFluxANN_def, NeuralNetwork.ANN.length_comp, length_godunovGenPreFluxANN,
    length_interfaceReconANN]

/-- Every layer of `mergedReconGenPreFluxANN x m uMin` has strictly positive width. -/
theorem hasPosDims_mergedReconGenPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMin : ℝ) : (mergedReconGenPreFluxANN x m uMin).HasPosDims :=
  NeuralNetwork.ANN.hasPosDims_comp _
    (hasPosDims_godunovGenPreFluxANN uMin) (hasPosDims_interfaceReconANN x m)

@[simp, grind =] theorem realize_mergedReconGenPreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMin : ℝ) (v : Fin 4 → ℝ) :
    (mergedReconGenPreFluxANN x m uMin).realize NeuralNetwork.relu v =
      (godunovGenPreFluxANN uMin).realize NeuralNetwork.relu
        ((interfaceReconANN x m).realize NeuralNetwork.relu v) :=
  NeuralNetwork.ANN.realize_comp (godunovGenPreFluxANN uMin) (interfaceReconANN x m)
    (by simp) NeuralNetwork.relu v

/-- Merged depth-4 pre-flux `NeuralNetwork.ANN` (`4 → 2`) composing `concavePreFluxANN uMax`
with `interfaceReconANN x m` for concave conservation laws with maximizer $u_{\max}$. -/
noncomputable def mergedReconConcavePreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMax : ℝ) : NeuralNetwork.ANN :=
  (concavePreFluxANN uMax).comp (interfaceReconANN x m) (by simp)

theorem mergedReconConcavePreFluxANN_def {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMax : ℝ) :
    mergedReconConcavePreFluxANN x m uMax =
      (concavePreFluxANN uMax).comp (interfaceReconANN x m) (by simp) := rfl

@[simp, grind =] theorem inDim_mergedReconConcavePreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMax : ℝ) : (mergedReconConcavePreFluxANN x m uMax).inDim = 4 := rfl
@[simp, grind =] theorem outDim_mergedReconConcavePreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMax : ℝ) : (mergedReconConcavePreFluxANN x m uMax).outDim = 2 := rfl
@[simp, grind =] theorem length_mergedReconConcavePreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMax : ℝ) : (mergedReconConcavePreFluxANN x m uMax).length = 4 := by
  rw [mergedReconConcavePreFluxANN_def, NeuralNetwork.ANN.length_comp, length_concavePreFluxANN,
    length_interfaceReconANN]

/-- Every layer of `mergedReconConcavePreFluxANN x m uMax` has strictly positive width. -/
theorem hasPosDims_mergedReconConcavePreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMax : ℝ) : (mergedReconConcavePreFluxANN x m uMax).HasPosDims :=
  NeuralNetwork.ANN.hasPosDims_comp _
    (hasPosDims_concavePreFluxANN uMax) (hasPosDims_interfaceReconANN x m)

@[simp, grind =] theorem realize_mergedReconConcavePreFluxANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMax : ℝ) (v : Fin 4 → ℝ) :
    (mergedReconConcavePreFluxANN x m uMax).realize NeuralNetwork.relu v =
      (concavePreFluxANN uMax).realize NeuralNetwork.relu
        ((interfaceReconANN x m).realize NeuralNetwork.relu v) :=
  NeuralNetwork.ANN.realize_comp (concavePreFluxANN uMax) (interfaceReconANN x m)
    (by simp) NeuralNetwork.relu v

private lemma fin_two_eta (w : Fin 2 → ℝ) : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl

/-- Complete neural interface numerical flux operator for symmetric convex conservation laws,
applying coordinatewise `relu`, physical flux `f`, and `max` to the output of
`mergedReconMatrixPreFluxANN x m A` on the 4-cell stencil. -/
noncomputable def neuralMergedMatrixInterfaceFlux (f : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  let y : Fin 2 → ℝ := NeuralNetwork.multidimAct NeuralNetwork.relu
    ((mergedReconMatrixPreFluxANN x m A).realize NeuralNetwork.relu
      ![u (j - 1), u j, u (j + 1), u (j + 2)])
  max (f (y 0)) (f (y 1))

theorem neuralMergedMatrixInterfaceFlux_def (f : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℤ → ℝ) :
    neuralMergedMatrixInterfaceFlux f x m A u = fun j ↦
      let y : Fin 2 → ℝ := NeuralNetwork.multidimAct NeuralNetwork.relu
        ((mergedReconMatrixPreFluxANN x m A).realize NeuralNetwork.relu
          ![u (j - 1), u j, u (j + 1), u (j + 2)])
      max (f (y 0)) (f (y 1)) := rfl

@[simp, grind =] theorem neuralMergedMatrixInterfaceFlux_apply (f : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (u : ℤ → ℝ) (j : ℤ) :
    neuralMergedMatrixInterfaceFlux f x m A u j =
      let y : Fin 2 → ℝ := NeuralNetwork.multidimAct NeuralNetwork.relu
        ((mergedReconMatrixPreFluxANN x m A).realize NeuralNetwork.relu
          ![u (j - 1), u j, u (j + 1), u (j + 2)])
      max (f (y 0)) (f (y 1)) := rfl

/-- Factorization of `neuralMergedMatrixInterfaceFlux` as `neuralMatrixFlux f A` applied to the
output pair of `interfaceReconANN x m`. -/
theorem neuralMergedMatrixInterfaceFlux_eq_neuralMatrixFlux (f : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (u : ℤ → ℝ) (j : ℤ) :
    neuralMergedMatrixInterfaceFlux f x m A u j =
      let w : Fin 2 → ℝ :=
        (interfaceReconANN x m).realize NeuralNetwork.relu ![u (j - 1), u j, u (j + 1), u (j + 2)]
      neuralMatrixFlux f A (w 0) (w 1) := by
  rw [neuralMergedMatrixInterfaceFlux_apply, neuralMatrixFlux_def]; dsimp only
  set w : Fin 2 → ℝ :=
    (interfaceReconANN x m).realize NeuralNetwork.relu ![u (j - 1), u j, u (j + 1), u (j + 2)]
  rw [fin_two_eta w]
  exact congrArg (fun v : Fin 2 → ℝ ↦
    max (f (NeuralNetwork.multidimAct NeuralNetwork.relu v 0))
      (f (NeuralNetwork.multidimAct NeuralNetwork.relu v 1)))
    (realize_mergedReconMatrixPreFluxANN x m A ![u (j - 1), u j, u (j + 1), u (j + 2)])

/-- `neuralMergedMatrixInterfaceFlux` preserves spatial $P$-periodicity for all parameters
`x, m, A`. -/
theorem periodic_neuralMergedMatrixInterfaceFlux (f : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) {u : ℤ → ℝ} {P : ℤ}
    (hu : Function.Periodic u P) :
    Function.Periodic (neuralMergedMatrixInterfaceFlux f x m A u) P :=
  periodic_of_stencil4 (fun v ↦
    let y : Fin 2 → ℝ := NeuralNetwork.multidimAct NeuralNetwork.relu
      ((mergedReconMatrixPreFluxANN x m A).realize NeuralNetwork.relu v)
    max (f (y 0)) (f (y 1))) hu

/-- Architectural periodic conservation for `neuralMergedMatrixInterfaceFlux`: for EVERY choice of
network parameters `x, m, A` (trained or untrained), $N$-step `fvDeepMarch` conserves discrete mass
over any period window `[j₀, j₀ + P - 1]` of positive integer period `0 < P`. -/
theorem sum_Icc_fvDeepMarch_neuralMergedMatrixInterfaceFlux_periodic (lam : ℝ) (f : ℝ → ℝ)
    {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    {P : ℕ} (hP : 0 < P) {u₀ : ℤ → ℝ} (hu₀ : Function.Periodic u₀ (P : ℤ)) (N : ℕ) (j₀ : ℤ) :
    ∑ j ∈ Finset.Icc j₀ (j₀ + (P : ℤ) - 1),
        fvDeepMarch lam (neuralMergedMatrixInterfaceFlux f x m A) N u₀ j =
      ∑ j ∈ Finset.Icc j₀ (j₀ + (P : ℤ) - 1), u₀ j :=
  sum_Icc_fvDeepMarch_periodic lam hP
    (fun _ hv ↦ periodic_neuralMergedMatrixInterfaceFlux f x m A hv) hu₀ N j₀

/-- Complete neural interface numerical flux operator for general convex conservation laws with
minimizer $u_{\min}$, applying `max ∘ f` to the output of `mergedReconGenPreFluxANN x m uMin`. -/
noncomputable def neuralMergedGenInterfaceFlux (f : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMin : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  let y : Fin 2 → ℝ := (mergedReconGenPreFluxANN x m uMin).realize NeuralNetwork.relu
    ![u (j - 1), u j, u (j + 1), u (j + 2)]
  max (f (y 0)) (f (y 1))

theorem neuralMergedGenInterfaceFlux_def (f : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMin : ℝ) (u : ℤ → ℝ) :
    neuralMergedGenInterfaceFlux f x m uMin u = fun j ↦
      let y : Fin 2 → ℝ := (mergedReconGenPreFluxANN x m uMin).realize NeuralNetwork.relu
        ![u (j - 1), u j, u (j + 1), u (j + 2)]
      max (f (y 0)) (f (y 1)) := rfl

@[simp, grind =] theorem neuralMergedGenInterfaceFlux_apply (f : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (uMin : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    neuralMergedGenInterfaceFlux f x m uMin u j =
      let y : Fin 2 → ℝ := (mergedReconGenPreFluxANN x m uMin).realize NeuralNetwork.relu
        ![u (j - 1), u j, u (j + 1), u (j + 2)]
      max (f (y 0)) (f (y 1)) := rfl

/-- Factorization of `neuralMergedGenInterfaceFlux` as `neuralGodunovFluxGen f uMin` applied to the
output pair of `interfaceReconANN x m`. -/
theorem neuralMergedGenInterfaceFlux_eq_neuralGodunovFluxGen (f : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (uMin : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    neuralMergedGenInterfaceFlux f x m uMin u j =
      let w : Fin 2 → ℝ :=
        (interfaceReconANN x m).realize NeuralNetwork.relu ![u (j - 1), u j, u (j + 1), u (j + 2)]
      neuralGodunovFluxGen f uMin (w 0) (w 1) := by
  rw [neuralMergedGenInterfaceFlux_apply]; dsimp only
  set w : Fin 2 → ℝ :=
    (interfaceReconANN x m).realize NeuralNetwork.relu ![u (j - 1), u j, u (j + 1), u (j + 2)]
  refine (congrArg (fun v : Fin 2 → ℝ ↦ max (f (v 0)) (f (v 1)))
    ((realize_mergedReconGenPreFluxANN x m uMin ![u (j - 1), u j, u (j + 1), u (j + 2)]).trans
      (congrArg ((godunovGenPreFluxANN uMin).realize NeuralNetwork.relu)
        (fin_two_eta w).symm))).trans
    (max_map_realize_godunovGenPreFluxANN_eq_neuralGodunovFluxGen f uMin (w 0) (w 1))

/-- `neuralMergedGenInterfaceFlux` preserves spatial $P$-periodicity for all parameters
`x, m, uMin`. -/
theorem periodic_neuralMergedGenInterfaceFlux (f : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMin : ℝ) {u : ℤ → ℝ} {P : ℤ} (hu : Function.Periodic u P) :
    Function.Periodic (neuralMergedGenInterfaceFlux f x m uMin u) P :=
  periodic_of_stencil4 (fun v ↦
    let y : Fin 2 → ℝ := (mergedReconGenPreFluxANN x m uMin).realize NeuralNetwork.relu v
    max (f (y 0)) (f (y 1))) hu

/-- Architectural periodic conservation for `neuralMergedGenInterfaceFlux` across $N$ steps of
`fvDeepMarch`. -/
theorem sum_Icc_fvDeepMarch_neuralMergedGenInterfaceFlux_periodic (lam : ℝ) (f : ℝ → ℝ)
    {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (uMin : ℝ)
    {P : ℕ} (hP : 0 < P) {u₀ : ℤ → ℝ} (hu₀ : Function.Periodic u₀ (P : ℤ)) (N : ℕ) (j₀ : ℤ) :
    ∑ j ∈ Finset.Icc j₀ (j₀ + (P : ℤ) - 1),
        fvDeepMarch lam (neuralMergedGenInterfaceFlux f x m uMin) N u₀ j =
      ∑ j ∈ Finset.Icc j₀ (j₀ + (P : ℤ) - 1), u₀ j :=
  sum_Icc_fvDeepMarch_periodic lam hP
    (fun _ hv ↦ periodic_neuralMergedGenInterfaceFlux f x m uMin hv) hu₀ N j₀

/-- Complete neural interface numerical flux operator for concave conservation laws with capacity
maximizer $u_{\max}$, applying `min ∘ f` to the output of `mergedReconConcavePreFluxANN x m uMax`.
-/
noncomputable def neuralMergedConcaveInterfaceFlux (f : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMax : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  let y : Fin 2 → ℝ := (mergedReconConcavePreFluxANN x m uMax).realize NeuralNetwork.relu
    ![u (j - 1), u j, u (j + 1), u (j + 2)]
  min (f (y 0)) (f (y 1))

theorem neuralMergedConcaveInterfaceFlux_def (f : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMax : ℝ) (u : ℤ → ℝ) :
    neuralMergedConcaveInterfaceFlux f x m uMax u = fun j ↦
      let y : Fin 2 → ℝ := (mergedReconConcavePreFluxANN x m uMax).realize NeuralNetwork.relu
        ![u (j - 1), u j, u (j + 1), u (j + 2)]
      min (f (y 0)) (f (y 1)) := rfl

@[simp, grind =] theorem neuralMergedConcaveInterfaceFlux_apply (f : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (uMax : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    neuralMergedConcaveInterfaceFlux f x m uMax u j =
      let y : Fin 2 → ℝ := (mergedReconConcavePreFluxANN x m uMax).realize NeuralNetwork.relu
        ![u (j - 1), u j, u (j + 1), u (j + 2)]
      min (f (y 0)) (f (y 1)) := rfl

/-- Factorization of `neuralMergedConcaveInterfaceFlux` as `neuralGodunovFluxConcave f uMax`
applied to the output pair of `interfaceReconANN x m`. -/
theorem neuralMergedConcaveInterfaceFlux_eq_neuralGodunovFluxConcave (f : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (uMax : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    neuralMergedConcaveInterfaceFlux f x m uMax u j =
      let w : Fin 2 → ℝ :=
        (interfaceReconANN x m).realize NeuralNetwork.relu ![u (j - 1), u j, u (j + 1), u (j + 2)]
      neuralGodunovFluxConcave f uMax (w 0) (w 1) := by
  rw [neuralMergedConcaveInterfaceFlux_apply]; dsimp only
  set w : Fin 2 → ℝ :=
    (interfaceReconANN x m).realize NeuralNetwork.relu ![u (j - 1), u j, u (j + 1), u (j + 2)]
  refine (congrArg (fun v : Fin 2 → ℝ ↦ min (f (v 0)) (f (v 1)))
    ((realize_mergedReconConcavePreFluxANN x m uMax ![u (j - 1), u j, u (j + 1), u (j + 2)]).trans
      (congrArg ((concavePreFluxANN uMax).realize NeuralNetwork.relu)
        (fin_two_eta w).symm))).trans
    (min_map_realize_concavePreFluxANN_eq_neuralGodunovFluxConcave f uMax (w 0) (w 1))

/-- `neuralMergedConcaveInterfaceFlux` preserves spatial $P$-periodicity for all parameters
`x, m, uMax`. -/
theorem periodic_neuralMergedConcaveInterfaceFlux (f : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) (uMax : ℝ) {u : ℤ → ℝ} {P : ℤ} (hu : Function.Periodic u P) :
    Function.Periodic (neuralMergedConcaveInterfaceFlux f x m uMax u) P :=
  periodic_of_stencil4 (fun v ↦
    let y : Fin 2 → ℝ := (mergedReconConcavePreFluxANN x m uMax).realize NeuralNetwork.relu v
    min (f (y 0)) (f (y 1))) hu

/-- Architectural periodic conservation for `neuralMergedConcaveInterfaceFlux` across $N$ steps of
`fvDeepMarch`. -/
theorem sum_Icc_fvDeepMarch_neuralMergedConcaveInterfaceFlux_periodic (lam : ℝ) (f : ℝ → ℝ)
    {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (uMax : ℝ)
    {P : ℕ} (hP : 0 < P) {u₀ : ℤ → ℝ} (hu₀ : Function.Periodic u₀ (P : ℤ)) (N : ℕ) (j₀ : ℤ) :
    ∑ j ∈ Finset.Icc j₀ (j₀ + (P : ℤ) - 1),
        fvDeepMarch lam (neuralMergedConcaveInterfaceFlux f x m uMax) N u₀ j =
      ∑ j ∈ Finset.Icc j₀ (j₀ + (P : ℤ) - 1), u₀ j :=
  sum_Icc_fvDeepMarch_periodic lam hP
    (fun _ hv ↦ periodic_neuralMergedConcaveInterfaceFlux f x m uMax hv) hu₀ N j₀

/-- **Exact Equivalence (Symmetric Convex)**: for every convex even flux $f$ and continuous
`piecewiseLinearLimiter x m` on $0 = x_0 < \dots < x_{n+1} = 1$,
`neuralMergedMatrixInterfaceFlux f x m godunovSignMatrix` equals
`musclGodunovInterfaceFlux f (piecewiseLinearLimiter x m)` identically as an operator on grid
profiles. -/
theorem neuralMergedMatrixInterfaceFlux_eq_musclGodunovInterfaceFlux {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (heven : Function.Even f)
    {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1)
    (hmono : StrictMono x) {m : Fin (n + 1) → ℝ}
    (hcont : Continuous (piecewiseLinearLimiter x m)) :
    neuralMergedMatrixInterfaceFlux f x m godunovSignMatrix =
      musclGodunovInterfaceFlux f (piecewiseLinearLimiter x m) := by
  ext u j; rw [neuralMergedMatrixInterfaceFlux_eq_neuralMatrixFlux]; dsimp only
  rw [realize_interfaceReconANN_eq hx0 hxn hmono hcont, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ← godunovFlux_eq_neuralMatrixFlux_godunovSignMatrix hconv heven,
    musclGodunovInterfaceFlux_apply]

/-- **$N$-Step Deep-March Equivalence (Symmetric Convex)**: iterating the neural merged matrix
interface scheme for $N$ steps reproduces $N$-step second-order MUSCL-Godunov time marching. -/
theorem fvDeepMarch_neuralMergedMatrixInterfaceFlux_eq {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (heven : Function.Even f)
    {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1)
    (hmono : StrictMono x) {m : Fin (n + 1) → ℝ}
    (hcont : Continuous (piecewiseLinearLimiter x m)) (lam : ℝ) (N : ℕ) (u₀ : ℤ → ℝ) :
    fvDeepMarch lam (neuralMergedMatrixInterfaceFlux f x m godunovSignMatrix) N u₀ =
      fvDeepMarch lam (musclGodunovInterfaceFlux f (piecewiseLinearLimiter x m)) N u₀ := by
  rw [neuralMergedMatrixInterfaceFlux_eq_musclGodunovInterfaceFlux hconv heven hx0 hxn hmono hcont]

/-- At zero slope parameters (`m = 0`), `neuralMergedMatrixInterfaceFlux f x 0 A` collapses
unconditionally to the two-point neural matrix flux `neuralMatrixFlux f A (u j) (u (j + 1))`. -/
@[grind =] theorem neuralMergedMatrixInterfaceFlux_zero_slopes (f : ℝ → ℝ) {n : ℕ}
    (x : Fin (n + 2) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℤ → ℝ) (j : ℤ) :
    neuralMergedMatrixInterfaceFlux f x 0 A u j = neuralMatrixFlux f A (u j) (u (j + 1)) := by
  rw [neuralMergedMatrixInterfaceFlux_eq_neuralMatrixFlux]; dsimp only
  rw [realize_interfaceReconANN_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

/-- **Zero-Slope Collapse (`m = 0`)**: for any convex even flux $f$ and any breakpoint vector `x`,
$N$-step `fvDeepMarch` with `neuralMergedMatrixInterfaceFlux f x 0 godunovSignMatrix` collapses
identically to the first-order Godunov scheme `(conservativeFVStep lam (godunovFlux f))^[N] u₀`. -/
theorem fvDeepMarch_neuralMergedMatrixInterfaceFlux_zero_slopes_eq_godunov {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (heven : Function.Even f)
    {n : ℕ} (x : Fin (n + 2) → ℝ) (lam : ℝ) (N : ℕ) (u₀ : ℤ → ℝ) :
    fvDeepMarch lam (neuralMergedMatrixInterfaceFlux f x 0 godunovSignMatrix) N u₀ =
      (conservativeFVStep lam (godunovFlux f))^[N] u₀ := by
  have hflux : neuralMergedMatrixInterfaceFlux f x 0 godunovSignMatrix =
      fun v j ↦ godunovFlux f (v j) (v (j + 1)) := by
    ext v j
    rw [neuralMergedMatrixInterfaceFlux_zero_slopes,
      godunovFlux_eq_neuralMatrixFlux_godunovSignMatrix hconv heven]
  rw [hflux, fvDeepMarch_twoPoint_eq_iterate_conservativeFVStep]

/-- **Exact Equivalence (General Convex)**: for every convex flux $f$ with global minimizer
`uMin` and continuous `piecewiseLinearLimiter x m` on $0 = x_0 < \dots < x_{n+1} = 1$,
`neuralMergedGenInterfaceFlux f x m uMin` equals
`musclGodunovInterfaceFlux f (piecewiseLinearLimiter x m)`. -/
theorem neuralMergedGenInterfaceFlux_eq_musclGodunovInterfaceFlux {f : ℝ → ℝ} {uMin : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ uMin)
    {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1)
    (hmono : StrictMono x) {m : Fin (n + 1) → ℝ}
    (hcont : Continuous (piecewiseLinearLimiter x m)) :
    neuralMergedGenInterfaceFlux f x m uMin =
      musclGodunovInterfaceFlux f (piecewiseLinearLimiter x m) := by
  ext u j; rw [neuralMergedGenInterfaceFlux_eq_neuralGodunovFluxGen]; dsimp only
  rw [realize_interfaceReconANN_eq hx0 hxn hmono hcont, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ← godunovFlux_eq_neuralGodunovFluxGen hconv hmin,
    musclGodunovInterfaceFlux_apply]

/-- **$N$-Step Deep-March Equivalence (General Convex)**: iterating `neuralMergedGenInterfaceFlux`
for $N$ steps reproduces $N$-step second-order MUSCL-Godunov time marching. -/
theorem fvDeepMarch_neuralMergedGenInterfaceFlux_eq {f : ℝ → ℝ} {uMin : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ uMin)
    {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1)
    (hmono : StrictMono x) {m : Fin (n + 1) → ℝ}
    (hcont : Continuous (piecewiseLinearLimiter x m)) (lam : ℝ) (N : ℕ) (u₀ : ℤ → ℝ) :
    fvDeepMarch lam (neuralMergedGenInterfaceFlux f x m uMin) N u₀ =
      fvDeepMarch lam (musclGodunovInterfaceFlux f (piecewiseLinearLimiter x m)) N u₀ := by
  rw [neuralMergedGenInterfaceFlux_eq_musclGodunovInterfaceFlux hconv hmin hx0 hxn hmono hcont]

/-- **Exact Equivalence (Concave)**: for every concave flux $f$ with global maximizer `uMax` and
continuous `piecewiseLinearLimiter x m` on $0 = x_0 < \dots < x_{n+1} = 1$,
`neuralMergedConcaveInterfaceFlux f x m uMax` equals
`musclGodunovInterfaceFlux f (piecewiseLinearLimiter x m)`. -/
theorem neuralMergedConcaveInterfaceFlux_eq_musclGodunovInterfaceFlux {f : ℝ → ℝ} {uMax : ℝ}
    (hconc : ConcaveOn ℝ Set.univ f) (hmax : IsMaxOn f Set.univ uMax)
    {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1)
    (hmono : StrictMono x) {m : Fin (n + 1) → ℝ}
    (hcont : Continuous (piecewiseLinearLimiter x m)) :
    neuralMergedConcaveInterfaceFlux f x m uMax =
      musclGodunovInterfaceFlux f (piecewiseLinearLimiter x m) := by
  ext u j; rw [neuralMergedConcaveInterfaceFlux_eq_neuralGodunovFluxConcave]; dsimp only
  rw [realize_interfaceReconANN_eq hx0 hxn hmono hcont, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ← godunovFlux_eq_neuralGodunovFluxConcave hconc hmax,
    musclGodunovInterfaceFlux_apply]

/-- **$N$-Step Deep-March Equivalence (Concave)**: iterating `neuralMergedConcaveInterfaceFlux` for
$N$ steps reproduces $N$-step second-order MUSCL-Godunov time marching. -/
theorem fvDeepMarch_neuralMergedConcaveInterfaceFlux_eq {f : ℝ → ℝ} {uMax : ℝ}
    (hconc : ConcaveOn ℝ Set.univ f) (hmax : IsMaxOn f Set.univ uMax)
    {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1)
    (hmono : StrictMono x) {m : Fin (n + 1) → ℝ}
    (hcont : Continuous (piecewiseLinearLimiter x m)) (lam : ℝ) (N : ℕ) (u₀ : ℤ → ℝ) :
    fvDeepMarch lam (neuralMergedConcaveInterfaceFlux f x m uMax) N u₀ =
      fvDeepMarch lam (musclGodunovInterfaceFlux f (piecewiseLinearLimiter x m)) N u₀ := by
  rw [neuralMergedConcaveInterfaceFlux_eq_musclGodunovInterfaceFlux hconc hmax hx0 hxn hmono hcont]

/-- Exact operator equivalence between `neuralMergedConcaveInterfaceFlux lwrFlux x m (1 / 2)` and
second-order MUSCL-Godunov for the Lighthill–Whitham–Richards traffic model ($u_{\max} = 1/2$). -/
theorem neuralMergedConcaveInterfaceFlux_lwrFlux_eq {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    {m : Fin (n + 1) → ℝ} (hcont : Continuous (piecewiseLinearLimiter x m)) :
    neuralMergedConcaveInterfaceFlux lwrFlux x m (1 / 2) =
      musclGodunovInterfaceFlux lwrFlux (piecewiseLinearLimiter x m) :=
  neuralMergedConcaveInterfaceFlux_eq_musclGodunovInterfaceFlux strictConcaveOn_lwrFlux.concaveOn
    isMaxOn_lwrFlux_half hx0 hxn hmono hcont

/-- Exact $N$-step `fvDeepMarch` equivalence for the Lighthill–Whitham–Richards traffic model
(`lwrFlux`, $u_{\max} = 1/2$). -/
theorem fvDeepMarch_neuralMergedConcaveInterfaceFlux_lwrFlux_eq {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    {m : Fin (n + 1) → ℝ} (hcont : Continuous (piecewiseLinearLimiter x m))
    (lam : ℝ) (N : ℕ) (u₀ : ℤ → ℝ) :
    fvDeepMarch lam (neuralMergedConcaveInterfaceFlux lwrFlux x m (1 / 2)) N u₀ =
      fvDeepMarch lam (musclGodunovInterfaceFlux lwrFlux (piecewiseLinearLimiter x m)) N u₀ :=
  fvDeepMarch_neuralMergedConcaveInterfaceFlux_eq strictConcaveOn_lwrFlux.concaveOn
    isMaxOn_lwrFlux_half hx0 hxn hmono hcont lam N u₀

/-- Exact operator equivalence between `neuralMergedConcaveInterfaceFlux greenshieldsFlux x m 2`
and second-order MUSCL-Godunov for the Greenshields traffic model ($u_{\max} = 2$). -/
theorem neuralMergedConcaveInterfaceFlux_greenshieldsFlux_eq {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    {m : Fin (n + 1) → ℝ} (hcont : Continuous (piecewiseLinearLimiter x m)) :
    neuralMergedConcaveInterfaceFlux greenshieldsFlux x m 2 =
      musclGodunovInterfaceFlux greenshieldsFlux (piecewiseLinearLimiter x m) :=
  neuralMergedConcaveInterfaceFlux_eq_musclGodunovInterfaceFlux
    strictConcaveOn_greenshieldsFlux.concaveOn isMaxOn_greenshieldsFlux_two hx0 hxn hmono hcont

/-- Exact $N$-step `fvDeepMarch` equivalence for the Greenshields traffic model
(`greenshieldsFlux`, $u_{\max} = 2$). -/
theorem fvDeepMarch_neuralMergedConcaveInterfaceFlux_greenshieldsFlux_eq {n : ℕ}
    {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    {m : Fin (n + 1) → ℝ} (hcont : Continuous (piecewiseLinearLimiter x m))
    (lam : ℝ) (N : ℕ) (u₀ : ℤ → ℝ) :
    fvDeepMarch lam (neuralMergedConcaveInterfaceFlux greenshieldsFlux x m 2) N u₀ =
      fvDeepMarch lam
        (musclGodunovInterfaceFlux greenshieldsFlux (piecewiseLinearLimiter x m)) N u₀ :=
  fvDeepMarch_neuralMergedConcaveInterfaceFlux_eq strictConcaveOn_greenshieldsFlux.concaveOn
    isMaxOn_greenshieldsFlux_two hx0 hxn hmono hcont lam N u₀

end MergedPreFluxAndEquivalence

/-! ### 3. Zhang–Shu Convex-Decomposition Invariant-Domain Theorem (`lam * K ≤ 1 / 2`) -/

section ZhangShuInvariantDomain

/-- Every piecewise-linear limiter on $0 = x_0 < \dots < x_{n+1} = 1$ satisfying
`IsSwebyTVDLimiter` automatically vanishes at $r = 1$ and is therefore globally continuous on
$\mathbb{R}$. -/
theorem continuous_piecewiseLinearLimiter_of_isSwebyTVDLimiter {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    {m : Fin (n + 1) → ℝ} (hΦ : IsSwebyTVDLimiter (piecewiseLinearLimiter x m)) :
    Continuous (piecewiseLinearLimiter x m) := by
  rw [continuous_piecewiseLinearLimiter_iff hx0 hxn hmono,
    ← piecewiseLinearLimiter_node hmono m (Fin.last (n + 1)), hxn]
  have h1 := hΦ 1; rw [swebyUpperEnvelope_one] at h1; linarith

/-- Zhang–Shu convex-decomposition identity: one step of second-order MUSCL-Godunov with mesh ratio
`lam` equals the exact arithmetic average of two first-order Godunov updates with doubled mesh
ratio `2 * lam` evaluated on the reconstructed cell-edge states. -/
theorem generalFVStep_musclGodunov_zhangShu_decomp (lam : ℝ) (f Φ : ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) :
    let uLj := limiterLeftEdge Φ (u (j - 1)) (u j) (u (j + 1))
    let uRj := limiterRightEdge Φ (u (j - 1)) (u j) (u (j + 1))
    let uLnext := limiterLeftEdge Φ (u j) (u (j + 1)) (u (j + 2))
    let uRprev := limiterRightEdge Φ (u (j - 2)) (u (j - 1)) (u j)
    generalFVStep lam (musclGodunovInterfaceFlux f Φ) u j =
      1 / 2 * (uRj - (2 * lam) * (godunovFlux f uRj uLnext - godunovFlux f uLj uRj)) +
        1 / 2 * (uLj - (2 * lam) * (godunovFlux f uLj uRj - godunovFlux f uRprev uLj)) := by
  dsimp only
  rw [generalFVStep_apply, musclGodunovInterfaceFlux_apply, musclGodunovInterfaceFlux_apply,
    show j - 1 - 1 = j - 2 by omega, show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]
  linear_combination -limiterLeftEdge_add_limiterRightEdge_div_two Φ (u (j - 1)) (u j) (u (j + 1))

private lemma threePoint_godunov_step_mem_Icc {f : ℝ → ℝ} {K : NNReal} {a b μ : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hμ : 0 ≤ μ) (hcfl : μ * (K : ℝ) ≤ 1)
    {p q r : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hr : r ∈ Set.Icc a b) :
    q - μ * (godunovFlux f q r - godunovFlux f p q) ∈ Set.Icc a b := by
  let v : ℤ → ℝ := fun k ↦ if k < 0 then p else if k = 0 then q else r
  have hv : ∀ k : ℤ, v k ∈ Set.Icc a b := fun k ↦ by dsimp only [v]; split_ifs <;> assumption
  simpa [v, conservativeFVStep_apply] using conservativeFVStep_godunovFlux_mem_Icc hf hμ hcfl hv 0

/-- Single-step invariant-domain preservation on `[a, b]` for second-order MUSCL-Godunov under
`LipschitzOnWith K f (Set.Icc a b)`, `IsSwebyTVDLimiter Φ`, `0 ≤ lam`, and half-CFL
`lam * (K : ℝ) ≤ 1 / 2`. -/
theorem generalFVStep_musclGodunovInterfaceFlux_mem_Icc {f : ℝ → ℝ} {K : NNReal} {a b lam : ℝ}
    {Φ : ℝ → ℝ} (hf : LipschitzOnWith K f (Set.Icc a b)) (hΦ : IsSwebyTVDLimiter Φ)
    (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1 / 2)
    {u : ℤ → ℝ} (hu : ∀ j : ℤ, u j ∈ Set.Icc a b) (j : ℤ) :
    generalFVStep lam (musclGodunovInterfaceFlux f Φ) u j ∈ Set.Icc a b := by
  rw [generalFVStep_musclGodunov_zhangShu_decomp]
  have h2lam : 0 ≤ 2 * lam := by linarith
  have h2cfl : (2 * lam) * (K : ℝ) ≤ 1 := by linarith
  have huLj := limiterLeftEdge_mem_Icc hΦ (hu (j - 1)) (hu j) (u (j + 1))
  have huRj := limiterRightEdge_mem_Icc hΦ (u (j - 1)) (hu j) (hu (j + 1))
  have hw₁ := threePoint_godunov_step_mem_Icc hf h2lam h2cfl huLj huRj
    (limiterLeftEdge_mem_Icc hΦ (hu j) (hu (j + 1)) (u (j + 2)))
  have hw₂ := threePoint_godunov_step_mem_Icc hf h2lam h2cfl
    (limiterRightEdge_mem_Icc hΦ (u (j - 2)) (hu (j - 1)) (hu j)) huLj huRj
  exact ⟨by linarith [hw₁.1, hw₂.1], by linarith [hw₁.2, hw₂.2]⟩

/-- **Zhang–Shu Invariant-Domain Theorem for Deep $N$-Step Second-Order MUSCL-Godunov**: for any
physical flux `f` that is `K`-Lipschitz on `[a, b]`, any Sweby TVD limiter `Φ`, and any time-step
ratio `0 ≤ lam` satisfying the half-CFL bound `lam * K ≤ 1 / 2`, if `u₀` takes values in `[a, b]`
then `fvDeepMarch lam (musclGodunovInterfaceFlux f Φ) N u₀` remains in `[a, b]` for all $N \in
\mathbb{N}$ and all cells $j \in \mathbb{Z}$. -/
theorem fvDeepMarch_musclGodunovInterfaceFlux_mem_Icc {f : ℝ → ℝ} {K : NNReal} {a b lam : ℝ}
    {Φ : ℝ → ℝ} (hf : LipschitzOnWith K f (Set.Icc a b)) (hΦ : IsSwebyTVDLimiter Φ)
    (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1 / 2)
    {u₀ : ℤ → ℝ} (hu₀ : ∀ j : ℤ, u₀ j ∈ Set.Icc a b) (N : ℕ) (j : ℤ) :
    fvDeepMarch lam (musclGodunovInterfaceFlux f Φ) N u₀ j ∈ Set.Icc a b := by
  induction N generalizing j with
  | zero => exact hu₀ j
  | succ k ih =>
    rw [fvDeepMarch_succ]
    exact generalFVStep_musclGodunovInterfaceFlux_mem_Icc hf hΦ hlam hcfl ih j

/-- Deep $N$-step invariant-domain corollary for the neural merged symmetric-convex scheme
`fvDeepMarch lam (neuralMergedMatrixInterfaceFlux f x m godunovSignMatrix) N u₀` under half-CFL
`lam * K ≤ 1 / 2`. -/
theorem fvDeepMarch_neuralMergedMatrixInterfaceFlux_mem_Icc {f : ℝ → ℝ} {K : NNReal}
    {a b lam : ℝ} (hconv : ConvexOn ℝ Set.univ f) (heven : Function.Even f)
    (hf : LipschitzOnWith K f (Set.Icc a b))
    {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1)
    (hmono : StrictMono x) {m : Fin (n + 1) → ℝ}
    (hΦ : IsSwebyTVDLimiter (piecewiseLinearLimiter x m))
    (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1 / 2)
    {u₀ : ℤ → ℝ} (hu₀ : ∀ j : ℤ, u₀ j ∈ Set.Icc a b) (N : ℕ) (j : ℤ) :
    fvDeepMarch lam (neuralMergedMatrixInterfaceFlux f x m godunovSignMatrix) N u₀ j ∈
      Set.Icc a b := by
  rw [fvDeepMarch_neuralMergedMatrixInterfaceFlux_eq hconv heven hx0 hxn hmono
    (continuous_piecewiseLinearLimiter_of_isSwebyTVDLimiter hx0 hxn hmono hΦ)]
  exact fvDeepMarch_musclGodunovInterfaceFlux_mem_Icc hf hΦ hlam hcfl hu₀ N j

/-- Deep $N$-step invariant-domain corollary for the neural merged general-convex scheme
`fvDeepMarch lam (neuralMergedGenInterfaceFlux f x m uMin) N u₀` under half-CFL `lam * K ≤ 1 / 2`.
-/
theorem fvDeepMarch_neuralMergedGenInterfaceFlux_mem_Icc {f : ℝ → ℝ} {K : NNReal}
    {a b lam uMin : ℝ} (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ uMin)
    (hf : LipschitzOnWith K f (Set.Icc a b))
    {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1)
    (hmono : StrictMono x) {m : Fin (n + 1) → ℝ}
    (hΦ : IsSwebyTVDLimiter (piecewiseLinearLimiter x m))
    (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1 / 2)
    {u₀ : ℤ → ℝ} (hu₀ : ∀ j : ℤ, u₀ j ∈ Set.Icc a b) (N : ℕ) (j : ℤ) :
    fvDeepMarch lam (neuralMergedGenInterfaceFlux f x m uMin) N u₀ j ∈ Set.Icc a b := by
  rw [fvDeepMarch_neuralMergedGenInterfaceFlux_eq hconv hmin hx0 hxn hmono
    (continuous_piecewiseLinearLimiter_of_isSwebyTVDLimiter hx0 hxn hmono hΦ)]
  exact fvDeepMarch_musclGodunovInterfaceFlux_mem_Icc hf hΦ hlam hcfl hu₀ N j

/-- Deep $N$-step invariant-domain corollary for the neural merged concave scheme
`fvDeepMarch lam (neuralMergedConcaveInterfaceFlux f x m uMax) N u₀` under half-CFL
`lam * K ≤ 1 / 2`. -/
theorem fvDeepMarch_neuralMergedConcaveInterfaceFlux_mem_Icc {f : ℝ → ℝ} {K : NNReal}
    {a b lam uMax : ℝ} (hconc : ConcaveOn ℝ Set.univ f) (hmax : IsMaxOn f Set.univ uMax)
    (hf : LipschitzOnWith K f (Set.Icc a b))
    {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1)
    (hmono : StrictMono x) {m : Fin (n + 1) → ℝ}
    (hΦ : IsSwebyTVDLimiter (piecewiseLinearLimiter x m))
    (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1 / 2)
    {u₀ : ℤ → ℝ} (hu₀ : ∀ j : ℤ, u₀ j ∈ Set.Icc a b) (N : ℕ) (j : ℤ) :
    fvDeepMarch lam (neuralMergedConcaveInterfaceFlux f x m uMax) N u₀ j ∈ Set.Icc a b := by
  rw [fvDeepMarch_neuralMergedConcaveInterfaceFlux_eq hconc hmax hx0 hxn hmono
    (continuous_piecewiseLinearLimiter_of_isSwebyTVDLimiter hx0 hxn hmono hΦ)]
  exact fvDeepMarch_musclGodunovInterfaceFlux_mem_Icc hf hΦ hlam hcfl hu₀ N j

end ZhangShuInvariantDomain

/-! ### 4. Assumption-Free Intended-Domain End-to-End Synthesis Theorems -/

section EndToEndSynthesis

open scoped Matrix.Norms.Frobenius

private lemma isSwebyTVDLimiter_of_mem_paperClassical {m : Fin 6 → ℝ}
    (hm : m ∈ ({paperMinmodSlopes, paperMCSlopes, paperSuperbeeSlopes} : Set (Fin 6 → ℝ))) :
    IsSwebyTVDLimiter (piecewiseLinearLimiter paperLimiterNodes m) := by
  rcases hm with rfl | rfl | rfl
  · exact isSwebyTVDLimiter_paperMinmod
  · exact isSwebyTVDLimiter_paperMC
  · exact isSwebyTVDLimiter_paperSuperbee

/-- **Unconditional Inviscid Burgers End-to-End Neural Conservation Synthesis**: on the benchmark
discretization (`128` cells on `[-1, 1]`, cell width `h = 1 / 64`, time step `δ = 1 / 256`,
mesh ratio `lam = 1 / 4`, `N = 64` steps to `t_end = 1 / 4`, `paperLimiterNodes`) initialized with
the non-constant `128`-periodic sampled trigonometric profile
$u_0(j) = 0.62 \sin(\pi x_j + 2.27)$, the following hold unconditionally and simultaneously:
1. **Non-degeneracy, periodicity, and amplitude bounds**: `u₀` is non-constant, `128`-periodic, and
   valued in `[-1, 1]`;
2. **Characteristic & stationary Lax shock structure**: pre-breaking characteristic bijectivity at
   $t = 7/16$, post-breaking characteristic crossing at $t = 11/16$, odd pre-shock reflection
   symmetry about `trigShockCenter (227 / 100)`, and stationary strict Lax shock structure;
3. **Exact `2 × 2` matrix identifiability and initial Frobenius error**: Godunov's Burgers flux is
   realized by `neuralMatrixFlux` iff `A = godunovSignMatrix ∨ A = godunovSignMatrixSwap`, with
   epoch-0 Frobenius distance `‖paperInitMatrixA₀ - godunovSignMatrix‖ = 3 / 5`;
4. **64-step neural-to-MUSCL equivalence, mass conservation, and `[-1, 1]` stability**: for all
   three classical limiters `m ∈ {paperMinmodSlopes, paperMCSlopes, paperSuperbeeSlopes}`, the
   64-step neural merged scheme equals 64-step second-order MUSCL-Godunov, conserves `128`-cell
   periodic discrete mass, and preserves `[-1, 1]` across all cells;
5. **TV-regularized Euclidean loss identifiability**: on `EuclideanSpace ℝ (Fin 128)` with positive
   penalty `w = 1`, `tvRegularizedLoss 1` is nonnegative and vanishes iff prediction equals target.
-/
theorem burgers_neural_conservation_end_to_end_synthesis :
    let u₀ : ℤ → ℝ := fun j ↦ trigInitProfile (227 / 100) (62 / 100) (cellCenter (1 / 64) j)
    ((∃ i j : ℤ, u₀ i ≠ u₀ j) ∧ Function.Periodic u₀ 128 ∧
        ∀ j : ℤ, u₀ j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (Function.Bijective
          (TauCeti.PDE.charMap (trigInitProfile (227 / 100) (62 / 100)) (7 / 16)) ∧
        ¬ Function.Injective
          (TauCeti.PDE.charMap (trigInitProfile (227 / 100) (62 / 100)) (11 / 16)) ∧
        (∀ y : ℝ,
          TauCeti.PDE.burgersClassicalSol (trigInitProfile (227 / 100) (62 / 100)) (7 / 16)
              (trigShockCenter (227 / 100) + y) =
            -TauCeti.PDE.burgersClassicalSol (trigInitProfile (227 / 100) (62 / 100)) (7 / 16)
              (trigShockCenter (227 / 100) - y)) ∧
        ∀ uL : ℝ, 0 < uL →
          TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux uL (-uL) = 0 ∧
            TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux uL (-uL)) ∧
      ((∀ A : Matrix (Fin 2) (Fin 2) ℝ,
          (∀ uL uR : ℝ,
              neuralMatrixFlux TauCeti.PDE.burgersFlux A uL uR =
                godunovFlux TauCeti.PDE.burgersFlux uL uR) ↔
            A = godunovSignMatrix ∨ A = godunovSignMatrixSwap) ∧
        ‖paperInitMatrixA₀ - godunovSignMatrix‖ = 3 / 5) ∧
      (∀ m ∈ ({paperMinmodSlopes, paperMCSlopes, paperSuperbeeSlopes} : Set (Fin 6 → ℝ)),
        let u₆₄ := fvDeepMarch (1 / 4)
          (neuralMergedMatrixInterfaceFlux TauCeti.PDE.burgersFlux paperLimiterNodes m
            godunovSignMatrix) 64 u₀
        u₆₄ = fvDeepMarch (1 / 4)
            (musclGodunovInterfaceFlux TauCeti.PDE.burgersFlux
              (piecewiseLinearLimiter paperLimiterNodes m)) 64 u₀ ∧
          (∑ j ∈ Finset.Icc 0 127, u₆₄ j) = (∑ j ∈ Finset.Icc 0 127, u₀ j) ∧
          ∀ j : ℤ, u₆₄ j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ uTarget uPred : EuclideanSpace ℝ (Fin 128),
        0 ≤ tvRegularizedLoss 1 uTarget uPred ∧
          (tvRegularizedLoss 1 uTarget uPred = 0 ↔ uPred = uTarget)) := by
  intro u₀
  have hnonconst : ∃ i j : ℤ, u₀ i ≠ u₀ j := by
    by_contra! hall
    have hanti : ∀ k : ℤ, u₀ (k + 64) = -u₀ k := fun k ↦ by
      dsimp only [u₀]
      rw [cellCenter_def, cellCenter_def, trigInitProfile_def, trigInitProfile_def,
        show Real.pi * (((k + 64 : ℤ) : ℝ) * (1 / 64 : ℝ)) + 227 / 100 =
          (Real.pi * ((k : ℝ) * (1 / 64 : ℝ)) + 227 / 100) + Real.pi by push_cast; ring,
        Real.sin_add_pi]; ring
    have hanti0 : u₀ 64 = -u₀ 0 := by simpa using hanti 0
    have hanti32 : u₀ 96 = -u₀ 32 := by simpa using hanti 32
    have h0 : u₀ 0 = 0 := by linarith [hall 0 64, hanti0]
    have h32 : u₀ 32 = 0 := by linarith [hall 32 96, hanti32]
    have hsin0 : (62 / 100 : ℝ) * Real.sin (227 / 100) = 0 := by
      simpa [u₀, cellCenter_zero, trigInitProfile_def] using h0
    have hcos0 : (62 / 100 : ℝ) * Real.cos (227 / 100) = 0 := by
      have h32' : (62 / 100 : ℝ) *
          Real.sin (Real.pi * ((32 : ℤ) * (1 / 64 : ℝ)) + 227 / 100) = 0 := by
        simpa [u₀, cellCenter_def, trigInitProfile_def] using h32
      rwa [show Real.pi * ((32 : ℤ) * (1 / 64 : ℝ)) + 227 / 100 =
          (227 / 100 : ℝ) + Real.pi / 2 by push_cast; ring, Real.sin_add_pi_div_two] at h32'
    have hs : Real.sin (227 / 100) = 0 := by linarith
    have hc : Real.cos (227 / 100) = 0 := by linarith
    have hsq := Real.sin_sq_add_cos_sq (227 / 100); rw [hs, hc] at hsq; norm_num at hsq
  have hper : Function.Periodic u₀ 128 := fun j ↦ by
    dsimp only [u₀]; rw [cellCenter_def, Int.cast_add,
      show ((j : ℝ) + (128 : ℤ)) * (1 / 64) = cellCenter (1 / 64) j + 2 by
        rw [cellCenter_def]; push_cast; ring]
    exact periodic_trigInitProfile (227 / 100) (62 / 100) (cellCenter (1 / 64) j)
  have hmem : ∀ j : ℤ, u₀ j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
    have hr : u₀ j ∈ Set.range (trigInitProfile (227 / 100) (62 / 100)) := ⟨_, rfl⟩
    rw [range_trigInitProfile (by norm_num : (0 : ℝ) ≤ 62 / 100)] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hbij : Function.Bijective
      (TauCeti.PDE.charMap (trigInitProfile (227 / 100) (62 / 100)) (7 / 16)) := by
    simpa [show (227 / 100 : ℝ) = 2.27 by norm_num, show (62 / 100 : ℝ) = 0.62 by norm_num,
      show (7 / 16 : ℝ) = 0.4375 by norm_num] using
      bijective_charMap_trigInitProfile_experiment_init
  have hnotinj : ¬ Function.Injective
      (TauCeti.PDE.charMap (trigInitProfile (227 / 100) (62 / 100)) (11 / 16)) := by
    simpa [show (227 / 100 : ℝ) = 2.27 by norm_num, show (62 / 100 : ℝ) = 0.62 by norm_num,
      show (11 / 16 : ℝ) = 0.6875 by norm_num] using
      not_injective_charMap_trigInitProfile_experiment_final
  refine ⟨⟨hnonconst, hper, hmem⟩,
    ⟨hbij, hnotinj, burgersClassicalSol_trigInitProfile_symm hbij,
      fun uL huL ↦ ⟨rankineHugoniotSpeed_burgersFlux_neg uL,
        isStrictLaxShock_burgersFlux_stationary huL⟩⟩,
    ⟨neuralMatrixFlux_burgersFlux_eq_godunovFlux_iff,
      frobenius_norm_paperInitMatrixA₀_sub_godunovSignMatrix⟩,
    fun m hm ↦ ?_,
    fun uTarget uPred ↦ ⟨tvRegularizedLoss_nonneg zero_le_one uTarget uPred,
      tvRegularizedLoss_eq_zero_iff zero_le_one uTarget uPred⟩⟩
  have hΦ := isSwebyTVDLimiter_of_mem_paperClassical hm
  have hcont := continuous_piecewiseLinearLimiter_of_isSwebyTVDLimiter paperLimiterNodes_zero
    paperLimiterNodes_last strictMono_paperLimiterNodes hΦ
  have hlip : LipschitzOnWith 1 TauCeti.PDE.burgersFlux (Set.Icc (-1 : ℝ) 1) := by
    simpa using lipschitzOnWith_burgersFlux_Icc 1
  have hmass : (∑ j ∈ Finset.Icc 0 127,
      fvDeepMarch (1 / 4) (neuralMergedMatrixInterfaceFlux TauCeti.PDE.burgersFlux
        paperLimiterNodes m godunovSignMatrix) 64 u₀ j) = ∑ j ∈ Finset.Icc 0 127, u₀ j := by
    simpa using sum_Icc_fvDeepMarch_neuralMergedMatrixInterfaceFlux_periodic (1 / 4)
      TauCeti.PDE.burgersFlux paperLimiterNodes m godunovSignMatrix (P := 128) (by omega) hper 64 0
  exact ⟨fvDeepMarch_neuralMergedMatrixInterfaceFlux_eq
      TauCeti.PDE.strictConvexOn_burgersFlux.convexOn even_burgersFlux paperLimiterNodes_zero
      paperLimiterNodes_last strictMono_paperLimiterNodes hcont (1 / 4) 64 u₀,
    hmass,
    fvDeepMarch_neuralMergedMatrixInterfaceFlux_mem_Icc
      TauCeti.PDE.strictConvexOn_burgersFlux.convexOn even_burgersFlux hlip paperLimiterNodes_zero
      paperLimiterNodes_last strictMono_paperLimiterNodes hΦ (by norm_num) (by norm_num) hmem 64⟩

/-- **Unconditional Concave Traffic-Flow End-to-End Neural Conservation Synthesis**: for the
non-constant `128`-periodic traffic density profile $u_0(j) = 1/4$ on $j \bmod 128 < 64$ and $3/4$
otherwise, evolved at the sharp boundary half-CFL number `lam = 1 / 2` (`0.5`), and for all three
classical limiters `m ∈ {paperMinmodSlopes, paperMCSlopes, paperSuperbeeSlopes}` on
`paperLimiterNodes`, both the Lighthill–Whitham–Richards model (`lwrFlux` on `[0, 1]`, capacity
`1 / 2`) and the Greenshields model (`greenshieldsFlux` on `[0, 4]`, capacity `2`) simultaneously
satisfy exact 64-step neural-to-MUSCL-Godunov equivalence, exact `128`-cell periodic mass
conservation, and invariant-domain preservation (`[0, 1]` and `[0, 4]`) across all time steps. -/
theorem traffic_flow_neural_end_to_end_synthesis :
    let u₀ : ℤ → ℝ := fun j ↦ if j % 128 < 64 then 1 / 4 else 3 / 4
    ((∃ i j : ℤ, u₀ i ≠ u₀ j) ∧ Function.Periodic u₀ 128 ∧
        (∀ j : ℤ, u₀ j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j : ℤ, u₀ j ∈ Set.Icc (0 : ℝ) 4)) ∧
      ∀ m ∈ ({paperMinmodSlopes, paperMCSlopes, paperSuperbeeSlopes} : Set (Fin 6 → ℝ)),
        (fvDeepMarch (1 / 2)
            (neuralMergedConcaveInterfaceFlux lwrFlux paperLimiterNodes m (1 / 2)) 64 u₀ =
          fvDeepMarch (1 / 2)
            (musclGodunovInterfaceFlux lwrFlux
              (piecewiseLinearLimiter paperLimiterNodes m)) 64 u₀ ∧
          (∑ j ∈ Finset.Icc 0 127,
              fvDeepMarch (1 / 2)
                (neuralMergedConcaveInterfaceFlux lwrFlux paperLimiterNodes m (1 / 2)) 64 u₀ j) =
            (∑ j ∈ Finset.Icc 0 127, u₀ j) ∧
          ∀ N : ℕ, ∀ j : ℤ,
            fvDeepMarch (1 / 2)
              (neuralMergedConcaveInterfaceFlux lwrFlux paperLimiterNodes m (1 / 2)) N u₀ j ∈
              Set.Icc (0 : ℝ) 1) ∧
        (fvDeepMarch (1 / 2)
            (neuralMergedConcaveInterfaceFlux greenshieldsFlux paperLimiterNodes m 2) 64 u₀ =
          fvDeepMarch (1 / 2)
            (musclGodunovInterfaceFlux greenshieldsFlux
              (piecewiseLinearLimiter paperLimiterNodes m)) 64 u₀ ∧
          (∑ j ∈ Finset.Icc 0 127,
              fvDeepMarch (1 / 2)
                (neuralMergedConcaveInterfaceFlux greenshieldsFlux paperLimiterNodes m 2) 64 u₀ j) =
            (∑ j ∈ Finset.Icc 0 127, u₀ j) ∧
          ∀ N : ℕ, ∀ j : ℤ,
            fvDeepMarch (1 / 2)
              (neuralMergedConcaveInterfaceFlux greenshieldsFlux paperLimiterNodes m 2) N u₀ j ∈
              Set.Icc (0 : ℝ) 4) := by
  intro u₀
  have hnonconst : ∃ i j : ℤ, u₀ i ≠ u₀ j := ⟨0, 64, by norm_num [u₀]⟩
  have hper : Function.Periodic u₀ 128 := fun j ↦ by dsimp only [u₀]; rw [Int.add_emod_right]
  have hmem01 : ∀ j : ℤ, u₀ j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    dsimp only [u₀]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hmem04 : ∀ j : ℤ, u₀ j ∈ Set.Icc (0 : ℝ) 4 := fun j ↦
    ⟨(hmem01 j).1, (hmem01 j).2.trans (by norm_num)⟩
  refine ⟨⟨hnonconst, hper, hmem01, hmem04⟩, fun m hm ↦ ?_⟩
  have hΦ := isSwebyTVDLimiter_of_mem_paperClassical hm
  have hcont := continuous_piecewiseLinearLimiter_of_isSwebyTVDLimiter paperLimiterNodes_zero
    paperLimiterNodes_last strictMono_paperLimiterNodes hΦ
  have hmass_lwr : (∑ j ∈ Finset.Icc 0 127, fvDeepMarch (1 / 2)
      (neuralMergedConcaveInterfaceFlux lwrFlux paperLimiterNodes m (1 / 2)) 64 u₀ j) =
      ∑ j ∈ Finset.Icc 0 127, u₀ j := by
    simpa using sum_Icc_fvDeepMarch_neuralMergedConcaveInterfaceFlux_periodic (1 / 2)
      lwrFlux paperLimiterNodes m (1 / 2) (P := 128) (by omega) hper 64 0
  have hmass_gs : (∑ j ∈ Finset.Icc 0 127, fvDeepMarch (1 / 2)
      (neuralMergedConcaveInterfaceFlux greenshieldsFlux paperLimiterNodes m 2) 64 u₀ j) =
      ∑ j ∈ Finset.Icc 0 127, u₀ j := by
    simpa using sum_Icc_fvDeepMarch_neuralMergedConcaveInterfaceFlux_periodic (1 / 2)
      greenshieldsFlux paperLimiterNodes m 2 (P := 128) (by omega) hper 64 0
  exact ⟨⟨fvDeepMarch_neuralMergedConcaveInterfaceFlux_lwrFlux_eq paperLimiterNodes_zero
      paperLimiterNodes_last strictMono_paperLimiterNodes hcont (1 / 2) 64 u₀,
    hmass_lwr,
    fvDeepMarch_neuralMergedConcaveInterfaceFlux_mem_Icc strictConcaveOn_lwrFlux.concaveOn
      isMaxOn_lwrFlux_half lipschitzOnWith_lwrFlux_Icc_zero_one paperLimiterNodes_zero
      paperLimiterNodes_last strictMono_paperLimiterNodes hΦ (by norm_num) (by norm_num) hmem01⟩,
    ⟨fvDeepMarch_neuralMergedConcaveInterfaceFlux_greenshieldsFlux_eq paperLimiterNodes_zero
      paperLimiterNodes_last strictMono_paperLimiterNodes hcont (1 / 2) 64 u₀,
    hmass_gs,
    fvDeepMarch_neuralMergedConcaveInterfaceFlux_mem_Icc
      strictConcaveOn_greenshieldsFlux.concaveOn isMaxOn_greenshieldsFlux_two
      lipschitzOnWith_greenshieldsFlux_Icc_zero_four paperLimiterNodes_zero paperLimiterNodes_last
      strictMono_paperLimiterNodes hΦ (by norm_num) (by norm_num) hmem04⟩⟩

end EndToEndSynthesis

end Papers.arxiv_2609_32887
