module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Smoothstep
public import Papers.arxiv_2606_18221.Defs

/-!
# Learned Ghost-Cell Outflow Padding and Stride-1 Valid Local Convolutions

Mathematical formalization of the learned ghost-cell boundary padding operator
$\mathrm{Pad}_{\mathrm{out}}$ and the stride-1 unpadded valid 2D local convolution in Section 3.3
of Hao Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global Neural Operator for Hyperbolic
Conservation Laws* (`arXiv:2606.18221v2`), verified under standard Lean axioms:

1. **Boundary-adjacent interior strips and three-block concatenations**: horizontal and vertical
   context-strip extractors (`leftStrip`, `rightStrip`, `topStrip`, `bottomStrip`) with endpoint
   characterizations (`_first`, `_last`), and three-block horizontal/vertical concatenations
   (`concatWidth`, `concatHeight`) with block projection lemmas and constant-field preservation.
2. **Two-stage learned ghost-cell padding (`padHoriz`, `padOut`)**: horizontal ghost extension
   $\mathbf{x}_{LR} = [\mathbf{g}_L, \mathbf{x}, \mathbf{g}_R]$ and full outflow padding
   $\mathrm{Pad}_{\mathrm{out}}(\mathbf{x}) = [\mathbf{g}_T;\, \mathbf{x}_{LR};\, \mathbf{g}_B]$
   built on `GhostPadNetwork`, with interior exactness, edge and $g_w \times g_w$ corner ghost
   formulas, and constant-state exactness under `GhostPadNetwork.PreservesConst`.
3. **Ghost-predictor instantiations and zero-padding contrast**: homogeneous-Neumann ghost
   predictor `neumannPadNet`, standard zero-padding `zeroPadOut` with nonzero boundary-jump
   contrast `zeroPadOut_left_jump_ne_zero`, and shallow two-layer local convolutional predictors
   `convGhostPadNet`, `convGhostPadNet256`, and `convGhostPadNet128` using `Real.scaledSoftplus 1`.
4. **Stride-1 unpadded valid convolution (`validConv2D`, `outflowConv2D`)**: $(2g_w + 1)^2$ valid
   convolution preserving spatial resolution $H \times W$ after `padOut`, complete boundary stencil
   evaluation at `(0, 0)` and `(H - 1, W - 1)`, parameter linearity, and constant reproduction.

## Main declarations

- `Papers.arxiv_2606_18221.Outflow.leftStrip`, `Papers.arxiv_2606_18221.Outflow.rightStrip`,
  `Papers.arxiv_2606_18221.Outflow.concatWidth`, `Papers.arxiv_2606_18221.Outflow.topStrip`,
  `Papers.arxiv_2606_18221.Outflow.bottomStrip`, `Papers.arxiv_2606_18221.Outflow.concatHeight`.
- `Papers.arxiv_2606_18221.Outflow.padHoriz`, `Papers.arxiv_2606_18221.Outflow.padOut`,
  `Papers.arxiv_2606_18221.Outflow.padOut_interior`,
  `Papers.arxiv_2606_18221.Outflow.strips_padHoriz_ghost_cols`,
  `Papers.arxiv_2606_18221.Outflow.padOut_topLeft_corner`,
  `Papers.arxiv_2606_18221.Outflow.padOut_topRight_corner`,
  `Papers.arxiv_2606_18221.Outflow.padOut_bottomLeft_corner`,
  `Papers.arxiv_2606_18221.Outflow.padOut_bottomRight_corner`,
  `Papers.arxiv_2606_18221.Outflow.padOut_const_of_preservesConst`.
- `Papers.arxiv_2606_18221.Outflow.neumannPadNet`,
  `Papers.arxiv_2606_18221.Outflow.preservesConst_neumannPadNet`,
  `Papers.arxiv_2606_18221.Outflow.padOut_neumannPadNet_const`,
  `Papers.arxiv_2606_18221.Outflow.zeroPadOut`,
  `Papers.arxiv_2606_18221.Outflow.zeroPadOut_left_jump_ne_zero`,
  `Papers.arxiv_2606_18221.Outflow.convGhostPadNet`,
  `Papers.arxiv_2606_18221.Outflow.convGhostPadNet256`,
  `Papers.arxiv_2606_18221.Outflow.convGhostPadNet128`.
- `Papers.arxiv_2606_18221.Outflow.validConv2D`,
  `Papers.arxiv_2606_18221.Outflow.outflowConv2D`,
  `Papers.arxiv_2606_18221.Outflow.outflowConv2D_topLeft_pixel`,
  `Papers.arxiv_2606_18221.Outflow.outflowConv2D_bottomRight_pixel`,
  `Papers.arxiv_2606_18221.Outflow.validConv2D_add_params`,
  `Papers.arxiv_2606_18221.Outflow.validConv2D_smul_params`,
  `Papers.arxiv_2606_18221.Outflow.outflowConv2D_linear_params`,
  `Papers.arxiv_2606_18221.Outflow.outflowConv2D_const_of_preservesConst`,
  `Papers.arxiv_2606_18221.Outflow.outflowConv2D_reproduces_const`.

## Source correspondence

- `secs/methods.tex`, Section 3.3 (`\label{sec:outflow_padding}`,
  lines 222–292): `leftStrip`, `rightStrip`, `concatWidth`, `topStrip`, `bottomStrip`,
  `concatHeight`, `padHoriz`, `padOut`, `neumannPadNet`, `zeroPadOut`, `convGhostPadNet`,
  `validConv2D`, `outflowConv2D`.
- `secs/appendix.tex`, Table B.1
  (`\label{tab:implementation_model_sizes}`, lines 249–267) and Section B.3.6 (lines 472–504):
  `convGhostPadNet256`, `convGhostPadNet128`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

namespace Outflow

open scoped Matrix

/-! ### 1. Boundary-Adjacent Context Strips and Three-Block Concatenations -/

section StripsAndConcat

variable {B dH H W W' c gw : ℕ}

/-- Left boundary-adjacent interior strip $\mathbf{x}_{:, :, :, 1:c}$ of width `c ≤ W`. -/
def leftStrip (hcW : c ≤ W) (x : FeatureMap4D B dH H W) : FeatureMap4D B dH H c :=
  fun b ch i j ↦ x b ch i ⟨j.val, lt_of_lt_of_le j.isLt hcW⟩

theorem leftStrip_def (hcW : c ≤ W) (x : FeatureMap4D B dH H W) :
    leftStrip hcW x = fun b ch i j ↦ x b ch i ⟨j.val, lt_of_lt_of_le j.isLt hcW⟩ := by rfl

@[simp, grind =] theorem leftStrip_apply (hcW : c ≤ W) (x : FeatureMap4D B dH H W)
    (b : Fin B) (ch : Fin dH) (i : Fin H) (j : Fin c) :
    leftStrip hcW x b ch i j = x b ch i ⟨j.val, lt_of_lt_of_le j.isLt hcW⟩ := by rfl

/-- For `0 < c`, column `0` of `leftStrip hcW x` is column `0` of `x`. -/
theorem leftStrip_first (hc : 0 < c) (hcW : c ≤ W) (x : FeatureMap4D B dH H W)
    (b : Fin B) (ch : Fin dH) (i : Fin H) :
    leftStrip hcW x b ch i ⟨0, hc⟩ = x b ch i ⟨0, lt_of_lt_of_le hc hcW⟩ := by simp

/-- For `0 < c`, column `c - 1` of `leftStrip hcW x` is column `c - 1` of `x`. -/
theorem leftStrip_last (hc : 0 < c) (hcW : c ≤ W) (x : FeatureMap4D B dH H W)
    (b : Fin B) (ch : Fin dH) (i : Fin H) :
    leftStrip hcW x b ch i ⟨c - 1, by omega⟩ = x b ch i ⟨c - 1, by omega⟩ := by simp

/-- Right boundary-adjacent interior strip $\mathbf{x}_{:, :, :, W - c + 1 : W}$ of width
`c ≤ W`. -/
def rightStrip (hcW : c ≤ W) (x : FeatureMap4D B dH H W) : FeatureMap4D B dH H c :=
  fun b ch i j ↦ x b ch i ⟨W - c + j.val, by omega⟩

theorem rightStrip_def (hcW : c ≤ W) (x : FeatureMap4D B dH H W) :
    rightStrip hcW x = fun b ch i j ↦ x b ch i ⟨W - c + j.val, by omega⟩ := by rfl

@[simp, grind =] theorem rightStrip_apply (hcW : c ≤ W) (x : FeatureMap4D B dH H W)
    (b : Fin B) (ch : Fin dH) (i : Fin H) (j : Fin c) :
    rightStrip hcW x b ch i j = x b ch i ⟨W - c + j.val, by omega⟩ := by rfl

/-- For `0 < c`, column `0` of `rightStrip hcW x` reads column `W - c` of `x`. -/
theorem rightStrip_first (hc : 0 < c) (hcW : c ≤ W) (x : FeatureMap4D B dH H W)
    (b : Fin B) (ch : Fin dH) (i : Fin H) :
    rightStrip hcW x b ch i ⟨0, hc⟩ = x b ch i ⟨W - c, by omega⟩ := by simp

/-- For `0 < c`, column `c - 1` of `rightStrip hcW x` reads column `W - 1` of `x`. -/
theorem rightStrip_last (hc : 0 < c) (hcW : c ≤ W) (x : FeatureMap4D B dH H W)
    (b : Fin B) (ch : Fin dH) (i : Fin H) :
    rightStrip hcW x b ch i ⟨c - 1, by omega⟩ = x b ch i ⟨W - 1, by omega⟩ := by
  rw [rightStrip_apply]; congr 1; ext; dsimp only; omega

/-- Horizontal three-block concatenation $[\mathbf{g}_L, \mathbf{x}, \mathbf{g}_R]$ placing `gL` on
`[0, gw)`, `x` on `[gw, gw + W)`, and `gR` on `[gw + W, W + 2 * gw)`. -/
def concatWidth (gL : FeatureMap4D B dH H gw) (x : FeatureMap4D B dH H W)
    (gR : FeatureMap4D B dH H gw) : FeatureMap4D B dH H (W + 2 * gw) :=
  fun b ch i j ↦
    if hjL : j.val < gw then gL b ch i ⟨j.val, hjL⟩
    else if hjM : j.val < gw + W then x b ch i ⟨j.val - gw, by omega⟩
    else gR b ch i ⟨j.val - (gw + W), by omega⟩

theorem concatWidth_def (gL : FeatureMap4D B dH H gw) (x : FeatureMap4D B dH H W)
    (gR : FeatureMap4D B dH H gw) :
    concatWidth gL x gR = fun b ch i j ↦
      if hjL : j.val < gw then gL b ch i ⟨j.val, hjL⟩
      else if hjM : j.val < gw + W then x b ch i ⟨j.val - gw, by omega⟩
      else gR b ch i ⟨j.val - (gw + W), by omega⟩ := by rfl

@[simp, grind =] theorem concatWidth_left (gL : FeatureMap4D B dH H gw) (x : FeatureMap4D B dH H W)
    (gR : FeatureMap4D B dH H gw) (b : Fin B) (ch : Fin dH) (i : Fin H) (j : Fin gw)
    {hj : j.val < W + 2 * gw} :
    concatWidth gL x gR b ch i ⟨j.val, hj⟩ = gL b ch i j := by simp [concatWidth_def, j.isLt]

@[simp, grind =] theorem concatWidth_mid (gL : FeatureMap4D B dH H gw) (x : FeatureMap4D B dH H W)
    (gR : FeatureMap4D B dH H gw) (b : Fin B) (ch : Fin dH) (i : Fin H) (j : Fin W)
    {hj : gw + j.val < W + 2 * gw} :
    concatWidth gL x gR b ch i ⟨gw + j.val, hj⟩ = x b ch i j := by
  have h1 : ¬ gw + j.val < gw := by omega
  have h2 : gw + j.val < gw + W := by omega
  simp [concatWidth_def, h1, h2]

@[simp, grind =] theorem concatWidth_right (gL : FeatureMap4D B dH H gw) (x : FeatureMap4D B dH H W)
    (gR : FeatureMap4D B dH H gw) (b : Fin B) (ch : Fin dH) (i : Fin H) (j : Fin gw)
    {hj : gw + W + j.val < W + 2 * gw} :
    concatWidth gL x gR b ch i ⟨gw + W + j.val, hj⟩ = gR b ch i j := by
  have h1 : ¬ gw + W + j.val < gw := by omega
  have h2 : ¬ gw + W + j.val < gw + W := by omega
  have hsub : gw + W + j.val - (gw + W) = j.val := by omega
  simp [concatWidth_def, h1, h2, hsub]

/-- `concatWidth` preserves spatially constant feature maps when all three blocks carry `v`. -/
theorem concatWidth_const (v : Fin B → Fin dH → ℝ) :
    concatWidth (gw := gw) (W := W) (H := H)
      (fun b ch _ _ ↦ v b ch) (fun b ch _ _ ↦ v b ch) (fun b ch _ _ ↦ v b ch) =
      fun b ch _ _ ↦ v b ch := by
  ext b ch i j; rw [concatWidth_def]; dsimp only; split_ifs <;> rfl

/-- Top boundary-adjacent interior strip $(\mathbf{x}_{LR})_{:, :, 1:c, :}$ of height `c ≤ H`. -/
def topStrip (hcH : c ≤ H) (xLR : FeatureMap4D B dH H W') : FeatureMap4D B dH c W' :=
  fun b ch i j ↦ xLR b ch ⟨i.val, lt_of_lt_of_le i.isLt hcH⟩ j

theorem topStrip_def (hcH : c ≤ H) (xLR : FeatureMap4D B dH H W') :
    topStrip hcH xLR = fun b ch i j ↦ xLR b ch ⟨i.val, lt_of_lt_of_le i.isLt hcH⟩ j := by rfl

@[simp, grind =] theorem topStrip_apply (hcH : c ≤ H) (xLR : FeatureMap4D B dH H W')
    (b : Fin B) (ch : Fin dH) (i : Fin c) (j : Fin W') :
    topStrip hcH xLR b ch i j = xLR b ch ⟨i.val, lt_of_lt_of_le i.isLt hcH⟩ j := by rfl

/-- For `0 < c`, row `0` of `topStrip hcH xLR` is row `0` of `xLR`. -/
theorem topStrip_first (hc : 0 < c) (hcH : c ≤ H) (xLR : FeatureMap4D B dH H W')
    (b : Fin B) (ch : Fin dH) (j : Fin W') :
    topStrip hcH xLR b ch ⟨0, hc⟩ j = xLR b ch ⟨0, lt_of_lt_of_le hc hcH⟩ j := by simp

/-- For `0 < c`, row `c - 1` of `topStrip hcH xLR` is row `c - 1` of `xLR`. -/
theorem topStrip_last (hc : 0 < c) (hcH : c ≤ H) (xLR : FeatureMap4D B dH H W')
    (b : Fin B) (ch : Fin dH) (j : Fin W') :
    topStrip hcH xLR b ch ⟨c - 1, by omega⟩ j = xLR b ch ⟨c - 1, by omega⟩ j := by simp

/-- Bottom boundary-adjacent interior strip $(\mathbf{x}_{LR})_{:, :, H - c + 1 : H, :}$ of height
`c ≤ H`. -/
def bottomStrip (hcH : c ≤ H) (xLR : FeatureMap4D B dH H W') : FeatureMap4D B dH c W' :=
  fun b ch i j ↦ xLR b ch ⟨H - c + i.val, by omega⟩ j

theorem bottomStrip_def (hcH : c ≤ H) (xLR : FeatureMap4D B dH H W') :
    bottomStrip hcH xLR = fun b ch i j ↦ xLR b ch ⟨H - c + i.val, by omega⟩ j := by rfl

@[simp, grind =] theorem bottomStrip_apply (hcH : c ≤ H) (xLR : FeatureMap4D B dH H W')
    (b : Fin B) (ch : Fin dH) (i : Fin c) (j : Fin W') :
    bottomStrip hcH xLR b ch i j = xLR b ch ⟨H - c + i.val, by omega⟩ j := by rfl

/-- For `0 < c`, row `0` of `bottomStrip hcH xLR` reads row `H - c` of `xLR`. -/
theorem bottomStrip_first (hc : 0 < c) (hcH : c ≤ H) (xLR : FeatureMap4D B dH H W')
    (b : Fin B) (ch : Fin dH) (j : Fin W') :
    bottomStrip hcH xLR b ch ⟨0, hc⟩ j = xLR b ch ⟨H - c, by omega⟩ j := by simp

/-- For `0 < c`, row `c - 1` of `bottomStrip hcH xLR` reads row `H - 1` of `xLR`. -/
theorem bottomStrip_last (hc : 0 < c) (hcH : c ≤ H) (xLR : FeatureMap4D B dH H W')
    (b : Fin B) (ch : Fin dH) (j : Fin W') :
    bottomStrip hcH xLR b ch ⟨c - 1, by omega⟩ j = xLR b ch ⟨H - 1, by omega⟩ j := by
  rw [bottomStrip_apply]; congr 1; ext; dsimp only; omega

/-- Vertical three-block concatenation $[\mathbf{g}_T;\, \mathbf{x}_{LR};\, \mathbf{g}_B]$ placing
`gT` on `[0, gw)`, `xLR` on `[gw, gw + H)`, and `gB` on `[gw + H, H + 2 * gw)`. -/
def concatHeight (gT : FeatureMap4D B dH gw W') (xLR : FeatureMap4D B dH H W')
    (gB : FeatureMap4D B dH gw W') : FeatureMap4D B dH (H + 2 * gw) W' :=
  fun b ch i j ↦
    if hiT : i.val < gw then gT b ch ⟨i.val, hiT⟩ j
    else if hiM : i.val < gw + H then xLR b ch ⟨i.val - gw, by omega⟩ j
    else gB b ch ⟨i.val - (gw + H), by omega⟩ j

theorem concatHeight_def (gT : FeatureMap4D B dH gw W') (xLR : FeatureMap4D B dH H W')
    (gB : FeatureMap4D B dH gw W') :
    concatHeight gT xLR gB = fun b ch i j ↦
      if hiT : i.val < gw then gT b ch ⟨i.val, hiT⟩ j
      else if hiM : i.val < gw + H then xLR b ch ⟨i.val - gw, by omega⟩ j
      else gB b ch ⟨i.val - (gw + H), by omega⟩ j := by rfl

@[simp, grind =] theorem concatHeight_top (gT : FeatureMap4D B dH gw W')
    (xLR : FeatureMap4D B dH H W') (gB : FeatureMap4D B dH gw W') (b : Fin B) (ch : Fin dH)
    (i : Fin gw) {hi : i.val < H + 2 * gw} (j : Fin W') :
    concatHeight gT xLR gB b ch ⟨i.val, hi⟩ j = gT b ch i j := by simp [concatHeight_def, i.isLt]

@[simp, grind =] theorem concatHeight_mid (gT : FeatureMap4D B dH gw W')
    (xLR : FeatureMap4D B dH H W') (gB : FeatureMap4D B dH gw W') (b : Fin B) (ch : Fin dH)
    (i : Fin H) {hi : gw + i.val < H + 2 * gw} (j : Fin W') :
    concatHeight gT xLR gB b ch ⟨gw + i.val, hi⟩ j = xLR b ch i j := by
  have h1 : ¬ gw + i.val < gw := by omega
  have h2 : gw + i.val < gw + H := by omega
  simp [concatHeight_def, h1, h2]

@[simp, grind =] theorem concatHeight_bottom (gT : FeatureMap4D B dH gw W')
    (xLR : FeatureMap4D B dH H W') (gB : FeatureMap4D B dH gw W') (b : Fin B) (ch : Fin dH)
    (i : Fin gw) {hi : gw + H + i.val < H + 2 * gw} (j : Fin W') :
    concatHeight gT xLR gB b ch ⟨gw + H + i.val, hi⟩ j = gB b ch i j := by
  have h1 : ¬ gw + H + i.val < gw := by omega
  have h2 : ¬ gw + H + i.val < gw + H := by omega
  have hsub : gw + H + i.val - (gw + H) = i.val := by omega
  simp [concatHeight_def, h1, h2, hsub]

/-- `concatHeight` preserves spatially constant feature maps when all three blocks carry `v`. -/
theorem concatHeight_const (v : Fin B → Fin dH → ℝ) :
    concatHeight (gw := gw) (H := H) (W' := W')
      (fun b ch _ _ ↦ v b ch) (fun b ch _ _ ↦ v b ch) (fun b ch _ _ ↦ v b ch) =
      fun b ch _ _ ↦ v b ch := by
  ext b ch i j; rw [concatHeight_def]; dsimp only; split_ifs <;> rfl

end StripsAndConcat

/-! ### 2. Two-Stage Learned Ghost-Cell Outflow Padding (`padHoriz`, `padOut`) -/

section OutflowPadOperator

variable {B dH H W c gw : ℕ}

/-- Horizontally ghost-padded feature map
$\mathbf{x}_{LR} = [\mathbf{g}_L, \mathbf{x}, \mathbf{g}_R] \in
\mathbb{R}^{B \times d_h \times H \times (W + 2g_w)}$. -/
def padHoriz (hcW : c ≤ W) (net : GhostPadNetwork B dH H W c gw)
    (x : FeatureMap4D B dH H W) : FeatureMap4D B dH H (W + 2 * gw) :=
  concatWidth (net.predictLeft (leftStrip hcW x)) x (net.predictRight (rightStrip hcW x))

theorem padHoriz_def (hcW : c ≤ W) (net : GhostPadNetwork B dH H W c gw)
    (x : FeatureMap4D B dH H W) :
    padHoriz hcW net x =
      concatWidth (net.predictLeft (leftStrip hcW x)) x (net.predictRight (rightStrip hcW x)) := by
  rfl

@[simp, grind =] theorem padHoriz_left (hcW : c ≤ W) (net : GhostPadNetwork B dH H W c gw)
    (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH) (i : Fin H) (j : Fin gw)
    {hj : j.val < W + 2 * gw} :
    padHoriz hcW net x b ch i ⟨j.val, hj⟩ = net.predictLeft (leftStrip hcW x) b ch i j := by
  rw [padHoriz_def, concatWidth_left]

@[simp, grind =] theorem padHoriz_mid (hcW : c ≤ W) (net : GhostPadNetwork B dH H W c gw)
    (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH) (i : Fin H) (j : Fin W)
    {hj : gw + j.val < W + 2 * gw} :
    padHoriz hcW net x b ch i ⟨gw + j.val, hj⟩ = x b ch i j := by
  rw [padHoriz_def, concatWidth_mid]

@[simp, grind =] theorem padHoriz_right (hcW : c ≤ W) (net : GhostPadNetwork B dH H W c gw)
    (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH) (i : Fin H) (j : Fin gw)
    {hj : gw + W + j.val < W + 2 * gw} :
    padHoriz hcW net x b ch i ⟨gw + W + j.val, hj⟩ =
      net.predictRight (rightStrip hcW x) b ch i j := by
  rw [padHoriz_def, concatWidth_right]

/-- Two-stage learned ghost-cell outflow padding operator
$\mathrm{Pad}_{\mathrm{out}}(\mathbf{x}) = [\mathbf{g}_T;\, \mathbf{x}_{LR};\, \mathbf{g}_B] \in
\mathbb{R}^{B \times d_h \times (H + 2g_w) \times (W + 2g_w)}$. -/
def padOut (hcH : c ≤ H) (hcW : c ≤ W) (net : GhostPadNetwork B dH H W c gw)
    (x : FeatureMap4D B dH H W) : FeatureMap4D B dH (H + 2 * gw) (W + 2 * gw) :=
  let xLR := padHoriz hcW net x
  concatHeight (net.predictTop (topStrip hcH xLR)) xLR (net.predictBottom (bottomStrip hcH xLR))

theorem padOut_def (hcH : c ≤ H) (hcW : c ≤ W) (net : GhostPadNetwork B dH H W c gw)
    (x : FeatureMap4D B dH H W) : padOut hcH hcW net x =
      concatHeight (net.predictTop (topStrip hcH (padHoriz hcW net x))) (padHoriz hcW net x)
        (net.predictBottom (bottomStrip hcH (padHoriz hcW net x))) := by rfl

/-- Exact interior preservation: on `[gw, gw + H) × [gw, gw + W)`, `padOut` reproduces `x`. -/
@[simp, grind =] theorem padOut_interior (hcH : c ≤ H) (hcW : c ≤ W)
    (net : GhostPadNetwork B dH H W c gw) (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH)
    (i : Fin H) (j : Fin W) {hi : gw + i.val < H + 2 * gw} {hj : gw + j.val < W + 2 * gw} :
    padOut hcH hcW net x b ch ⟨gw + i.val, hi⟩ ⟨gw + j.val, hj⟩ = x b ch i j := by
  rw [padOut_def, concatHeight_mid, padHoriz_mid]

@[simp, grind =] theorem padOut_left (hcH : c ≤ H) (hcW : c ≤ W)
    (net : GhostPadNetwork B dH H W c gw) (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH)
    (i : Fin H) (j : Fin gw) {hi : gw + i.val < H + 2 * gw} {hj : j.val < W + 2 * gw} :
    padOut hcH hcW net x b ch ⟨gw + i.val, hi⟩ ⟨j.val, hj⟩ =
      net.predictLeft (leftStrip hcW x) b ch i j := by
  rw [padOut_def, concatHeight_mid, padHoriz_left]

@[simp, grind =] theorem padOut_right (hcH : c ≤ H) (hcW : c ≤ W)
    (net : GhostPadNetwork B dH H W c gw) (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH)
    (i : Fin H) (j : Fin gw) {hi : gw + i.val < H + 2 * gw} {hj : gw + W + j.val < W + 2 * gw} :
    padOut hcH hcW net x b ch ⟨gw + i.val, hi⟩ ⟨gw + W + j.val, hj⟩ =
      net.predictRight (rightStrip hcW x) b ch i j := by
  rw [padOut_def, concatHeight_mid, padHoriz_right]

@[simp, grind =] theorem padOut_top (hcH : c ≤ H) (hcW : c ≤ W)
    (net : GhostPadNetwork B dH H W c gw) (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH)
    (i : Fin gw) {hi : i.val < H + 2 * gw} (j : Fin (W + 2 * gw)) :
    padOut hcH hcW net x b ch ⟨i.val, hi⟩ j =
      net.predictTop (topStrip hcH (padHoriz hcW net x)) b ch i j := by
  rw [padOut_def, concatHeight_top]

@[simp, grind =] theorem padOut_bottom (hcH : c ≤ H) (hcW : c ≤ W)
    (net : GhostPadNetwork B dH H W c gw) (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH)
    (i : Fin gw) {hi : gw + H + i.val < H + 2 * gw} (j : Fin (W + 2 * gw)) :
    padOut hcH hcW net x b ch ⟨gw + H + i.val, hi⟩ j =
      net.predictBottom (bottomStrip hcH (padHoriz hcW net x)) b ch i j := by
  rw [padOut_def, concatHeight_bottom]

/-- The top and bottom strips of `padHoriz` already carry the predicted horizontal ghost blocks
$\mathbf{g}_L, \mathbf{g}_R$ on columns `[0, gw)` and `[gw + W, W + 2 * gw)`. -/
theorem strips_padHoriz_ghost_cols (hcH : c ≤ H) (hcW : c ≤ W)
    (net : GhostPadNetwork B dH H W c gw) (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH)
    (i : Fin c) (j : Fin gw) {hjL : j.val < W + 2 * gw} {hjR : gw + W + j.val < W + 2 * gw} :
    topStrip hcH (padHoriz hcW net x) b ch i ⟨j.val, hjL⟩ =
        net.predictLeft (leftStrip hcW x) b ch ⟨i.val, lt_of_lt_of_le i.isLt hcH⟩ j ∧
      topStrip hcH (padHoriz hcW net x) b ch i ⟨gw + W + j.val, hjR⟩ =
        net.predictRight (rightStrip hcW x) b ch ⟨i.val, lt_of_lt_of_le i.isLt hcH⟩ j ∧
      bottomStrip hcH (padHoriz hcW net x) b ch i ⟨j.val, hjL⟩ =
        net.predictLeft (leftStrip hcW x) b ch ⟨H - c + i.val, by omega⟩ j ∧
      bottomStrip hcH (padHoriz hcW net x) b ch i ⟨gw + W + j.val, hjR⟩ =
        net.predictRight (rightStrip hcW x) b ch ⟨H - c + i.val, by omega⟩ j :=
  ⟨by simp, by simp, by simp, by simp⟩

/-- Top-left $g_w \times g_w$ corner ghost formula via `net.predictTop` on `padHoriz`. -/
theorem padOut_topLeft_corner (hcH : c ≤ H) (hcW : c ≤ W) (net : GhostPadNetwork B dH H W c gw)
    (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH) (i j : Fin gw)
    {hi : i.val < H + 2 * gw} {hj : j.val < W + 2 * gw} :
    padOut hcH hcW net x b ch ⟨i.val, hi⟩ ⟨j.val, hj⟩ =
      net.predictTop (topStrip hcH (concatWidth (net.predictLeft (leftStrip hcW x)) x
        (net.predictRight (rightStrip hcW x)))) b ch i ⟨j.val, hj⟩ := by
  rw [padOut_top, padHoriz_def]

/-- Top-right $g_w \times g_w$ corner ghost formula via `net.predictTop` on `padHoriz`. -/
theorem padOut_topRight_corner (hcH : c ≤ H) (hcW : c ≤ W) (net : GhostPadNetwork B dH H W c gw)
    (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH) (i j : Fin gw)
    {hi : i.val < H + 2 * gw} {hj : gw + W + j.val < W + 2 * gw} :
    padOut hcH hcW net x b ch ⟨i.val, hi⟩ ⟨gw + W + j.val, hj⟩ =
      net.predictTop (topStrip hcH (concatWidth (net.predictLeft (leftStrip hcW x)) x
        (net.predictRight (rightStrip hcW x)))) b ch i ⟨gw + W + j.val, hj⟩ := by
  rw [padOut_top, padHoriz_def]

/-- Bottom-left $g_w \times g_w$ corner ghost formula via `net.predictBottom` on `padHoriz`. -/
theorem padOut_bottomLeft_corner (hcH : c ≤ H) (hcW : c ≤ W) (net : GhostPadNetwork B dH H W c gw)
    (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH) (i j : Fin gw)
    {hi : gw + H + i.val < H + 2 * gw} {hj : j.val < W + 2 * gw} :
    padOut hcH hcW net x b ch ⟨gw + H + i.val, hi⟩ ⟨j.val, hj⟩ =
      net.predictBottom (bottomStrip hcH (concatWidth (net.predictLeft (leftStrip hcW x)) x
        (net.predictRight (rightStrip hcW x)))) b ch i ⟨j.val, hj⟩ := by
  rw [padOut_bottom, padHoriz_def]

/-- Bottom-right $g_w \times g_w$ corner ghost formula via `net.predictBottom` on `padHoriz`. -/
theorem padOut_bottomRight_corner (hcH : c ≤ H) (hcW : c ≤ W) (net : GhostPadNetwork B dH H W c gw)
    (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH) (i j : Fin gw)
    {hi : gw + H + i.val < H + 2 * gw} {hj : gw + W + j.val < W + 2 * gw} :
    padOut hcH hcW net x b ch ⟨gw + H + i.val, hi⟩ ⟨gw + W + j.val, hj⟩ =
      net.predictBottom (bottomStrip hcH (concatWidth (net.predictLeft (leftStrip hcW x)) x
        (net.predictRight (rightStrip hcW x)))) b ch i ⟨gw + W + j.val, hj⟩ := by
  rw [padOut_bottom, padHoriz_def]

/-- Constant-state exactness of `padHoriz` for any constant-preserving `GhostPadNetwork`. -/
theorem padHoriz_const_of_preservesConst (hcW : c ≤ W) {net : GhostPadNetwork B dH H W c gw}
    (hnet : net.PreservesConst) (v : Fin B → Fin dH → ℝ) :
    padHoriz hcW net (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch := by
  rw [GhostPadNetwork.preservesConst_iff] at hnet
  have hL : leftStrip hcW (H := H) (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch := by rfl
  have hR : rightStrip hcW (H := H) (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch := by rfl
  rw [padHoriz_def, hL, hR, hnet.1 v, hnet.2.1 v, concatWidth_const]

/-- Constant-state exactness of `padOut`: whenever `net.PreservesConst`, `padOut` maps a spatially
constant feature map on `H × W` to the exact spatially constant feature map on
`(H + 2 * gw) × (W + 2 * gw)` with zero boundary jump. -/
theorem padOut_const_of_preservesConst (hcH : c ≤ H) (hcW : c ≤ W)
    {net : GhostPadNetwork B dH H W c gw} (hnet : net.PreservesConst) (v : Fin B → Fin dH → ℝ) :
    padOut hcH hcW net (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch := by
  have hxLR := padHoriz_const_of_preservesConst hcW hnet v
  rw [GhostPadNetwork.preservesConst_iff] at hnet
  have hT : topStrip hcH (W' := W + 2 * gw) (fun b ch _ _ ↦ v b ch) =
      fun b ch _ _ ↦ v b ch := by rfl
  have hB : bottomStrip hcH (W' := W + 2 * gw) (fun b ch _ _ ↦ v b ch) =
      fun b ch _ _ ↦ v b ch := by rfl
  rw [padOut_def, hxLR, hT, hB, hnet.2.2.1 v, hnet.2.2.2 v, concatHeight_const]

/-! ### 3. Neumann & Shallow Convolutional Ghost Predictors and Zero-Padding Contrast -/

/-- Homogeneous-Neumann (nearest-boundary extrapolation) `GhostPadNetwork` for `0 < c`, copying the
outermost interior value into each ghost strip. -/
def neumannPadNet (hc : 0 < c) : GhostPadNetwork B dH H W c gw where
  predictLeft sL := fun b ch i _ ↦ sL b ch i ⟨0, hc⟩
  predictRight sR := fun b ch i _ ↦ sR b ch i ⟨c - 1, by omega⟩
  predictTop sT := fun b ch _ j ↦ sT b ch ⟨0, hc⟩ j
  predictBottom sB := fun b ch _ j ↦ sB b ch ⟨c - 1, by omega⟩ j

theorem neumannPadNet_def (hc : 0 < c) :
    neumannPadNet (B := B) (dH := dH) (H := H) (W := W) (gw := gw) hc =
      { predictLeft := fun sL b ch i _ ↦ sL b ch i ⟨0, hc⟩
        predictRight := fun sR b ch i _ ↦ sR b ch i ⟨c - 1, by omega⟩
        predictTop := fun sT b ch _ j ↦ sT b ch ⟨0, hc⟩ j
        predictBottom := fun sB b ch _ j ↦ sB b ch ⟨c - 1, by omega⟩ j } := by rfl

@[simp, grind =] theorem neumannPadNet_predictLeft (hc : 0 < c) (sL : FeatureMap4D B dH H c)
    (b : Fin B) (ch : Fin dH) (i : Fin H) (g : Fin gw) :
    (neumannPadNet (W := W) hc).predictLeft sL b ch i g = sL b ch i ⟨0, hc⟩ := by rfl
@[simp, grind =] theorem neumannPadNet_predictRight (hc : 0 < c) (sR : FeatureMap4D B dH H c)
    (b : Fin B) (ch : Fin dH) (i : Fin H) (g : Fin gw) :
    (neumannPadNet (W := W) hc).predictRight sR b ch i g = sR b ch i ⟨c - 1, by omega⟩ := by rfl
@[simp, grind =] theorem neumannPadNet_predictTop (hc : 0 < c)
    (sT : FeatureMap4D B dH c (W + 2 * gw)) (b : Fin B) (ch : Fin dH) (g : Fin gw)
    (j : Fin (W + 2 * gw)) :
    (neumannPadNet (H := H) hc).predictTop sT b ch g j = sT b ch ⟨0, hc⟩ j := by rfl
@[simp, grind =] theorem neumannPadNet_predictBottom (hc : 0 < c)
    (sB : FeatureMap4D B dH c (W + 2 * gw)) (b : Fin B) (ch : Fin dH) (g : Fin gw)
    (j : Fin (W + 2 * gw)) :
    (neumannPadNet (H := H) hc).predictBottom sB b ch g j = sB b ch ⟨c - 1, by omega⟩ j := by rfl

/-- `neumannPadNet hc` satisfies `GhostPadNetwork.PreservesConst`. -/
theorem preservesConst_neumannPadNet (hc : 0 < c) :
    (neumannPadNet (B := B) (dH := dH) (H := H) (W := W) (gw := gw) hc).PreservesConst := by
  rw [GhostPadNetwork.preservesConst_iff]
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `padOut` with `neumannPadNet hc` reproduces every spatially constant feature map. -/
theorem padOut_neumannPadNet_const (gw : ℕ) (hc : 0 < c) (hcH : c ≤ H) (hcW : c ≤ W)
    (v : Fin B → Fin dH → ℝ) :
    padOut hcH hcW (neumannPadNet (gw := gw) hc) (fun b ch _ _ ↦ v b ch) =
      fun b ch _ _ ↦ v b ch :=
  padOut_const_of_preservesConst hcH hcW (preservesConst_neumannPadNet hc) v

/-- Standard zero-padding operator extending `x` by zeros across a `gw`-cell border. -/
def zeroPadOut (x : FeatureMap4D B dH H W) : FeatureMap4D B dH (H + 2 * gw) (W + 2 * gw) :=
  concatHeight 0 (concatWidth 0 x 0) 0

theorem zeroPadOut_def (x : FeatureMap4D B dH H W) :
    zeroPadOut (gw := gw) x = concatHeight 0 (concatWidth 0 x 0) 0 := by rfl

@[simp, grind =] theorem zeroPadOut_interior (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH)
    (i : Fin H) (j : Fin W) {hi : gw + i.val < H + 2 * gw} {hj : gw + j.val < W + 2 * gw} :
    zeroPadOut (gw := gw) x b ch ⟨gw + i.val, hi⟩ ⟨gw + j.val, hj⟩ = x b ch i j := by
  simp [zeroPadOut_def]

@[simp, grind =] theorem zeroPadOut_left (x : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH)
    (i : Fin H) (j : Fin gw) {hi : gw + i.val < H + 2 * gw} {hj : j.val < W + 2 * gw} :
    zeroPadOut (gw := gw) x b ch ⟨gw + i.val, hi⟩ ⟨j.val, hj⟩ = 0 := by simp [zeroPadOut_def]

/-- Contrast between `padOut` and zero padding on a nonzero constant feature map: for `0 < gw`,
`0 < H`, and `0 < W`, `zeroPadOut` introduces a nonzero jump `-v b ch ≠ 0` across the left
ghost-interior interface, whereas any constant-preserving `padOut` has zero jump. -/
theorem zeroPadOut_left_jump_ne_zero (hgw : 0 < gw) (hH : 0 < H) (hW : 0 < W)
    (hcH : c ≤ H) (hcW : c ≤ W) {net : GhostPadNetwork B dH H W c gw} (hnet : net.PreservesConst)
    {v : Fin B → Fin dH → ℝ} {b : Fin B} {ch : Fin dH} (hv : v b ch ≠ 0) :
    (zeroPadOut (gw := gw) (fun b' ch' (_ : Fin H) (_ : Fin W) ↦ v b' ch')
        b ch ⟨gw, by omega⟩ ⟨gw - 1, by omega⟩ -
      zeroPadOut (gw := gw) (fun b' ch' (_ : Fin H) (_ : Fin W) ↦ v b' ch')
        b ch ⟨gw, by omega⟩ ⟨gw, by omega⟩ = -v b ch) ∧
    -v b ch ≠ 0 ∧
    (padOut hcH hcW net (fun b' ch' (_ : Fin H) (_ : Fin W) ↦ v b' ch')
        b ch ⟨gw, by omega⟩ ⟨gw - 1, by omega⟩ -
      padOut hcH hcW net (fun b' ch' (_ : Fin H) (_ : Fin W) ↦ v b' ch')
        b ch ⟨gw, by omega⟩ ⟨gw, by omega⟩ = 0) := by
  have hzL := zeroPadOut_left (gw := gw) (fun b' ch' (_ : Fin H) (_ : Fin W) ↦ v b' ch')
    b ch ⟨0, hH⟩ ⟨gw - 1, by omega⟩ (hi := by omega) (hj := by omega)
  have hzI := zeroPadOut_interior (gw := gw) (fun b' ch' (_ : Fin H) (_ : Fin W) ↦ v b' ch')
    b ch ⟨0, hH⟩ ⟨0, hW⟩ (hi := by omega) (hj := by omega)
  simp only [Nat.add_zero] at hzL hzI
  refine ⟨by rw [hzL, hzI, zero_sub], neg_ne_zero.mpr hv, ?_⟩
  rw [padOut_const_of_preservesConst hcH hcW hnet v, sub_self]

end OutflowPadOperator

/-- Clamped three-point stencil index `clamp(idx + δ - 1, 0, len - 1)` in `Fin len`. -/
def clampedStencilIdx {len : ℕ} (i : Fin len) (δ : Fin 3) : Fin len :=
  ⟨min (len - 1) (i.val + δ.val - 1), by omega⟩

theorem clampedStencilIdx_def {len : ℕ} (i : Fin len) (δ : Fin 3) :
    clampedStencilIdx i δ = ⟨min (len - 1) (i.val + δ.val - 1), by omega⟩ := by rfl

/-- Concrete `GhostPadNetwork` assembled from four shallow two-layer local convolutional ghost
predictors $(\mathcal{G}_L, \mathcal{G}_R, \mathcal{G}_T, \mathcal{G}_B)$ using $3 \times c$ and
$c \times 3$ local convolutions, `NeuralNetwork.multidimAct σ`, and `AffineLayer dMid dH` heads. -/
def convGhostPadNet {B dH dMid H W c gw : ℕ} (σ : ℝ → ℝ)
    (WL : Fin gw → Fin 3 → Fin c → Matrix (Fin dMid) (Fin dH) ℝ) (bL : Fin gw → Fin dMid → ℝ)
    (outL : NeuralNetwork.AffineLayer dMid dH)
    (WR : Fin gw → Fin 3 → Fin c → Matrix (Fin dMid) (Fin dH) ℝ) (bR : Fin gw → Fin dMid → ℝ)
    (outR : NeuralNetwork.AffineLayer dMid dH)
    (WT : Fin gw → Fin c → Fin 3 → Matrix (Fin dMid) (Fin dH) ℝ) (bT : Fin gw → Fin dMid → ℝ)
    (outT : NeuralNetwork.AffineLayer dMid dH)
    (WB : Fin gw → Fin c → Fin 3 → Matrix (Fin dMid) (Fin dH) ℝ) (bB : Fin gw → Fin dMid → ℝ)
    (outB : NeuralNetwork.AffineLayer dMid dH) : GhostPadNetwork B dH H W c gw where
  predictLeft s b ch i g := outL.eval (NeuralNetwork.multidimAct σ
    (bL g + ∑ δ : Fin 3, ∑ m : Fin c,
      WL g δ m *ᵥ (fun chIn ↦ s b chIn (clampedStencilIdx i δ) m))) ch
  predictRight s b ch i g := outR.eval (NeuralNetwork.multidimAct σ
    (bR g + ∑ δ : Fin 3, ∑ m : Fin c,
      WR g δ m *ᵥ (fun chIn ↦ s b chIn (clampedStencilIdx i δ) m))) ch
  predictTop s b ch g j := outT.eval (NeuralNetwork.multidimAct σ
    (bT g + ∑ m : Fin c, ∑ δ : Fin 3,
      WT g m δ *ᵥ (fun chIn ↦ s b chIn m (clampedStencilIdx j δ)))) ch
  predictBottom s b ch g j := outB.eval (NeuralNetwork.multidimAct σ
    (bB g + ∑ m : Fin c, ∑ δ : Fin 3,
      WB g m δ *ᵥ (fun chIn ↦ s b chIn m (clampedStencilIdx j δ)))) ch

section ConvGhostPadNetAPI

variable {B dH dMid H W c gw : ℕ} (σ : ℝ → ℝ)
  (WL : Fin gw → Fin 3 → Fin c → Matrix (Fin dMid) (Fin dH) ℝ) (bL : Fin gw → Fin dMid → ℝ)
  (outL : NeuralNetwork.AffineLayer dMid dH)
  (WR : Fin gw → Fin 3 → Fin c → Matrix (Fin dMid) (Fin dH) ℝ) (bR : Fin gw → Fin dMid → ℝ)
  (outR : NeuralNetwork.AffineLayer dMid dH)
  (WT : Fin gw → Fin c → Fin 3 → Matrix (Fin dMid) (Fin dH) ℝ) (bT : Fin gw → Fin dMid → ℝ)
  (outT : NeuralNetwork.AffineLayer dMid dH)
  (WB : Fin gw → Fin c → Fin 3 → Matrix (Fin dMid) (Fin dH) ℝ) (bB : Fin gw → Fin dMid → ℝ)
  (outB : NeuralNetwork.AffineLayer dMid dH)

@[simp, grind =] theorem convGhostPadNet_predictLeft (s : FeatureMap4D B dH H c)
    (b : Fin B) (ch : Fin dH) (i : Fin H) (g : Fin gw) :
    (convGhostPadNet (W := W) σ WL bL outL WR bR outR WT bT outT WB bB outB).predictLeft
        s b ch i g = outL.eval (NeuralNetwork.multidimAct σ (bL g + ∑ δ : Fin 3, ∑ m : Fin c,
      WL g δ m *ᵥ (fun chIn ↦ s b chIn (clampedStencilIdx i δ) m))) ch := by rfl

@[simp, grind =] theorem convGhostPadNet_predictRight (s : FeatureMap4D B dH H c)
    (b : Fin B) (ch : Fin dH) (i : Fin H) (g : Fin gw) :
    (convGhostPadNet (W := W) σ WL bL outL WR bR outR WT bT outT WB bB outB).predictRight
        s b ch i g = outR.eval (NeuralNetwork.multidimAct σ (bR g + ∑ δ : Fin 3, ∑ m : Fin c,
      WR g δ m *ᵥ (fun chIn ↦ s b chIn (clampedStencilIdx i δ) m))) ch := by rfl

@[simp, grind =] theorem convGhostPadNet_predictTop (s : FeatureMap4D B dH c (W + 2 * gw))
    (b : Fin B) (ch : Fin dH) (g : Fin gw) (j : Fin (W + 2 * gw)) :
    (convGhostPadNet (H := H) σ WL bL outL WR bR outR WT bT outT WB bB outB).predictTop
        s b ch g j = outT.eval (NeuralNetwork.multidimAct σ (bT g + ∑ m : Fin c, ∑ δ : Fin 3,
      WT g m δ *ᵥ (fun chIn ↦ s b chIn m (clampedStencilIdx j δ)))) ch := by rfl

@[simp, grind =] theorem convGhostPadNet_predictBottom (s : FeatureMap4D B dH c (W + 2 * gw))
    (b : Fin B) (ch : Fin dH) (g : Fin gw) (j : Fin (W + 2 * gw)) :
    (convGhostPadNet (H := H) σ WL bL outL WR bR outR WT bT outT WB bB outB).predictBottom
        s b ch g j = outB.eval (NeuralNetwork.multidimAct σ (bB g + ∑ m : Fin c, ∑ δ : Fin 3,
      WB g m δ *ᵥ (fun chIn ↦ s b chIn m (clampedStencilIdx j δ)))) ch := by rfl

end ConvGhostPadNetAPI

/-- Shallow local convolutional `GhostPadNetwork` on the fine $256 \times 256$ outflow grid
(`B = 16`, `dH = 64`, `H = W = 256`, `c = 6`, `gw = ghostWidth 7 = 3`). -/
noncomputable def convGhostPadNet256 : GhostPadNetwork 16 64 256 256 6 (ghostWidth 7) :=
  convGhostPadNet (dMid := 64) (Real.scaledSoftplus 1)
    (fun _ δ m ↦ if δ.val = 1 ∧ m.val = 0 then 1 else 0) 0 ⟨1, 0⟩
    (fun _ δ m ↦ if δ.val = 1 ∧ m.val = 5 then 1 else 0) 0 ⟨1, 0⟩
    (fun _ m δ ↦ if m.val = 0 ∧ δ.val = 1 then 1 else 0) 0 ⟨1, 0⟩
    (fun _ m δ ↦ if m.val = 5 ∧ δ.val = 1 then 1 else 0) 0 ⟨1, 0⟩

/-- Shallow local convolutional `GhostPadNetwork` on the pooled coarse $128 \times 128$ outflow
grid (`B = 16`, `dH = 64`, `H = W = 128`, `c = 6`, `gw = ghostWidth 7 = 3`). -/
noncomputable def convGhostPadNet128 : GhostPadNetwork 16 64 128 128 6 (ghostWidth 7) :=
  convGhostPadNet (dMid := 64) (Real.scaledSoftplus 1)
    (fun _ δ m ↦ if δ.val = 1 ∧ m.val = 0 then 1 else 0) 0 ⟨1, 0⟩
    (fun _ δ m ↦ if δ.val = 1 ∧ m.val = 5 then 1 else 0) 0 ⟨1, 0⟩
    (fun _ m δ ↦ if m.val = 0 ∧ δ.val = 1 then 1 else 0) 0 ⟨1, 0⟩
    (fun _ m δ ↦ if m.val = 5 ∧ δ.val = 1 then 1 else 0) 0 ⟨1, 0⟩

/-! ### 4. Stride-1 Unpadded Valid Convolution and Outflow-Padded Convolution -/

section ValidConv

variable {B dIn dOut H W c gw : ℕ}

/-- Stride-1 unpadded $(2g_w + 1) \times (2g_w + 1)$ valid two-dimensional convolution preserving
output resolution $H \times W$ from input resolution $(H + 2g_w) \times (W + 2g_w)$. -/
def validConv2D (K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ)
    (bias : Fin dOut → ℝ) (zPad : FeatureMap4D B dIn (H + 2 * gw) (W + 2 * gw)) :
    FeatureMap4D B dOut H W :=
  fun b cOut i j ↦
    (bias + ∑ si : Fin (2 * gw + 1), ∑ sj : Fin (2 * gw + 1),
      K si sj *ᵥ (fun cIn ↦ zPad b cIn ⟨i.val + si.val, by omega⟩
        ⟨j.val + sj.val, by omega⟩)) cOut

theorem validConv2D_def (K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ)
    (bias : Fin dOut → ℝ) (zPad : FeatureMap4D B dIn (H + 2 * gw) (W + 2 * gw)) :
    validConv2D K bias zPad = fun b cOut i j ↦ (bias + ∑ si : Fin (2 * gw + 1),
      ∑ sj : Fin (2 * gw + 1), K si sj *ᵥ (fun cIn ↦ zPad b cIn ⟨i.val + si.val, by omega⟩
        ⟨j.val + sj.val, by omega⟩)) cOut := by rfl

@[simp, grind =] theorem validConv2D_apply
    (K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ) (bias : Fin dOut → ℝ)
    (zPad : FeatureMap4D B dIn (H + 2 * gw) (W + 2 * gw)) (b : Fin B) (cOut : Fin dOut) (i : Fin H)
    (j : Fin W) : validConv2D K bias zPad b cOut i j = bias cOut + ∑ si : Fin (2 * gw + 1),
      ∑ sj : Fin (2 * gw + 1), (K si sj *ᵥ (fun cIn ↦ zPad b cIn ⟨i.val + si.val, by omega⟩
        ⟨j.val + sj.val, by omega⟩)) cOut := by simp [validConv2D_def, Finset.sum_apply]

@[simp, grind =] theorem validConv2D_zero_params
    (zPad : FeatureMap4D B dIn (H + 2 * gw) (W + 2 * gw)) :
    validConv2D (0 : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ) 0 zPad =
      0 := by ext b cOut i j; simp

/-- Parameter additivity of `validConv2D` in `(K, bias)`. -/
theorem validConv2D_add_params
    (K₁ K₂ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ)
    (bias₁ bias₂ : Fin dOut → ℝ) (zPad : FeatureMap4D B dIn (H + 2 * gw) (W + 2 * gw)) :
    validConv2D (K₁ + K₂) (bias₁ + bias₂) zPad =
      validConv2D K₁ bias₁ zPad + validConv2D K₂ bias₂ zPad := by
  ext b cOut i j
  simp only [validConv2D_apply, Pi.add_apply, Matrix.add_mulVec, Finset.sum_add_distrib]; ring

/-- Parameter scalar homogeneity of `validConv2D` in `(K, bias)`. -/
theorem validConv2D_smul_params (r : ℝ)
    (K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ) (bias : Fin dOut → ℝ)
    (zPad : FeatureMap4D B dIn (H + 2 * gw) (W + 2 * gw)) :
    validConv2D (r • K) (r • bias) zPad = r • validConv2D K bias zPad := by
  ext b cOut i j
  simp only [validConv2D_apply, Pi.smul_apply, Matrix.smul_mulVec, smul_eq_mul, ← Finset.mul_sum,
    mul_add]

/-- On a spatially constant padded feature map, `validConv2D` produces a spatially constant feature
map determined by $\sum_{s_i, s_j} K_{s_i, s_j}$ and `bias`. -/
theorem validConv2D_const (K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ)
    (bias : Fin dOut → ℝ) (v : Fin B → Fin dIn → ℝ) :
    validConv2D (H := H) (W := W) K bias (fun b cIn _ _ ↦ v b cIn) = fun b cOut _ _ ↦
      (bias + (∑ si : Fin (2 * gw + 1), ∑ sj : Fin (2 * gw + 1), K si sj) *ᵥ v b) cOut := by
  ext b cOut i j; simp only [validConv2D_apply, Pi.add_apply, Matrix.sum_mulVec, Finset.sum_apply]

/-- Outflow-padded stride-1 local 2D convolution applying `padOut` before `validConv2D`, preserving
spatial resolution $H \times W$ with full $(2g_w + 1)^2$ boundary stencils. -/
def outflowConv2D (hcH : c ≤ H) (hcW : c ≤ W) (net : GhostPadNetwork B dIn H W c gw)
    (K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ)
    (bias : Fin dOut → ℝ) (x : FeatureMap4D B dIn H W) : FeatureMap4D B dOut H W :=
  validConv2D K bias (padOut hcH hcW net x)

theorem outflowConv2D_def (hcH : c ≤ H) (hcW : c ≤ W) (net : GhostPadNetwork B dIn H W c gw)
    (K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ)
    (bias : Fin dOut → ℝ) (x : FeatureMap4D B dIn H W) :
    outflowConv2D hcH hcW net K bias x = validConv2D K bias (padOut hcH hcW net x) := by rfl

@[simp, grind =] theorem outflowConv2D_apply (hcH : c ≤ H) (hcW : c ≤ W)
    (net : GhostPadNetwork B dIn H W c gw)
    (K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ)
    (bias : Fin dOut → ℝ) (x : FeatureMap4D B dIn H W) (b : Fin B) (cOut : Fin dOut)
    (i : Fin H) (j : Fin W) :
    outflowConv2D hcH hcW net K bias x b cOut i j = bias cOut + ∑ si : Fin (2 * gw + 1),
      ∑ sj : Fin (2 * gw + 1), (K si sj *ᵥ (fun cIn ↦ padOut hcH hcW net x b cIn
        ⟨i.val + si.val, by omega⟩ ⟨j.val + sj.val, by omega⟩)) cOut := by
  rw [outflowConv2D_def, validConv2D_apply]

/-- Complete $(2g_w + 1)^2$ stencil evaluation of `outflowConv2D` at top-left pixel `(0, 0)`. -/
theorem outflowConv2D_topLeft_pixel (hH : 0 < H) (hW : 0 < W) (hcH : c ≤ H) (hcW : c ≤ W)
    (net : GhostPadNetwork B dIn H W c gw)
    (K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ) (bias : Fin dOut → ℝ)
    (x : FeatureMap4D B dIn H W) (b : Fin B) (cOut : Fin dOut) :
    outflowConv2D hcH hcW net K bias x b cOut ⟨0, hH⟩ ⟨0, hW⟩ =
      bias cOut + ∑ si : Fin (2 * gw + 1), ∑ sj : Fin (2 * gw + 1),
        (K si sj *ᵥ (fun cIn ↦ padOut hcH hcW net x b cIn
          ⟨si.val, by omega⟩ ⟨sj.val, by omega⟩)) cOut := by simp

/-- Complete $(2g_w + 1)^2$ stencil evaluation of `outflowConv2D` at bottom-right pixel
`(H - 1, W - 1)`, reaching ghost cell `(H + 2 * gw - 1, W + 2 * gw - 1)` at `si = sj = 2 * gw`. -/
theorem outflowConv2D_bottomRight_pixel (hH : 0 < H) (hW : 0 < W) (hcH : c ≤ H) (hcW : c ≤ W)
    (net : GhostPadNetwork B dIn H W c gw)
    (K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ) (bias : Fin dOut → ℝ)
    (x : FeatureMap4D B dIn H W) (b : Fin B) (cOut : Fin dOut) :
    outflowConv2D hcH hcW net K bias x b cOut ⟨H - 1, by omega⟩ ⟨W - 1, by omega⟩ =
      bias cOut + ∑ si : Fin (2 * gw + 1), ∑ sj : Fin (2 * gw + 1),
        (K si sj *ᵥ (fun cIn ↦ padOut hcH hcW net x b cIn
          ⟨H - 1 + si.val, by omega⟩ ⟨W - 1 + sj.val, by omega⟩)) cOut := by
  rw [outflowConv2D_apply]

/-- Parameter linearity of `outflowConv2D` in `(K, bias)`. -/
theorem outflowConv2D_linear_params (hcH : c ≤ H) (hcW : c ≤ W)
    (net : GhostPadNetwork B dIn H W c gw) (r₁ r₂ : ℝ)
    (K₁ K₂ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ)
    (bias₁ bias₂ : Fin dOut → ℝ) (x : FeatureMap4D B dIn H W) :
    outflowConv2D hcH hcW net (r₁ • K₁ + r₂ • K₂) (r₁ • bias₁ + r₂ • bias₂) x =
      r₁ • outflowConv2D hcH hcW net K₁ bias₁ x + r₂ • outflowConv2D hcH hcW net K₂ bias₂ x := by
  rw [outflowConv2D_def, validConv2D_add_params, validConv2D_smul_params, validConv2D_smul_params,
    ← outflowConv2D_def, ← outflowConv2D_def]

/-- Constant-state preservation of `outflowConv2D` whenever `net.PreservesConst`. -/
theorem outflowConv2D_const_of_preservesConst (hcH : c ≤ H) (hcW : c ≤ W)
    {net : GhostPadNetwork B dIn H W c gw} (hnet : net.PreservesConst)
    (K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dOut) (Fin dIn) ℝ)
    (bias : Fin dOut → ℝ) (v : Fin B → Fin dIn → ℝ) :
    outflowConv2D hcH hcW net K bias (fun b cIn _ _ ↦ v b cIn) = fun b cOut _ _ ↦
      (bias + (∑ si : Fin (2 * gw + 1), ∑ sj : Fin (2 * gw + 1), K si sj) *ᵥ v b) cOut := by
  rw [outflowConv2D_def, padOut_const_of_preservesConst hcH hcW hnet v, validConv2D_const]

/-- Exact constant-field reproduction by `outflowConv2D` when `net.PreservesConst`, `bias = 0`, and
`∑ si, ∑ sj, K si sj = 1`. -/
theorem outflowConv2D_reproduces_const {dH : ℕ} (hcH : c ≤ H) (hcW : c ≤ W)
    {net : GhostPadNetwork B dH H W c gw} (hnet : net.PreservesConst)
    {K : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dH) (Fin dH) ℝ}
    (hK : (∑ si : Fin (2 * gw + 1), ∑ sj : Fin (2 * gw + 1), K si sj) = 1)
    (v : Fin B → Fin dH → ℝ) :
    outflowConv2D hcH hcW net K 0 (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch := by
  rw [outflowConv2D_const_of_preservesConst hcH hcW hnet K 0 v, hK]; ext b ch _ _; simp

end ValidConv

end Outflow

end Papers.arxiv_2606_18221
