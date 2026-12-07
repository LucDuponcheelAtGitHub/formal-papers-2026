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
public import Papers.arxiv_2606_18221.SpectralBranch
public import Papers.arxiv_2606_18221.LocalMultiresolution
public import Papers.arxiv_2606_18221.SpectralLoss

/-!
# Multiplicative Coupling, LGNO Layers, FNO Embedding, and Conservative Rollouts

Mathematical formalization of the coupled Local--Global Neural Operator (LGNO) layer, output
projection head, exact Fourier Neural Operator (FNO) embedding, Table B.1 benchmark instantiations,
and end-to-end integration with global conservation and supervised training losses in Section 3.2,
Algorithm 3.1, and Appendix B.1 of Hao Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global
Neural Operator for Hyperbolic Conservation Laws* (`arXiv:2606.18221v2`), verified under standard
Lean axioms:

1. **Multiplicative coupling and 4-branch residual LGNO layers**: `multCoupling`, `blockIdx4`,
   `concatChannels4`, `lgnoLayer1D`, `lgnoLayer2D`, and two-layer pointwise projection `outputHead`
   matching `\eqref{eq:multiplicative_coupling}`--`\eqref{eq:hybrid_head}` and Algorithm 3.1.
2. **Exact FNO embedding**: residual FNO layers `fnoResidualLayer1D`/`fnoResidualLayer2D`, block
   selector `fnoMixingMatrix`, and exact operator-equality theorems `lgnoLayer1D_fnoMixingMatrix`
   and `lgnoLayer2D_fnoMixingMatrix`.
3. **End-to-end conservative rollouts and training-loss integration**: `LGNO1D.evalIncrement`,
   `LGNO1D.conservativeStep`, `LGNO2D.evalIncrement`, and `LGNO2D.conservativeStep`, with single-
   and $n$-step `gridAvg`/total-sum conservation and exact `totalLoss`, `physLoss`, Parseval, and
   `empiricalFlowLoss` characterizations.
4. **Non-degenerate Table B.1 benchmark instantiations**: conjugate-symmetric low-pass multipliers
   `lowPassModes1D/2D` and `lowPassMultiplier1D/2D`, hidden layers `benchmarkLayer1D/2D`, and full
   models `benchmarkLGNO1D : LGNO1D 128 3 64 128 2` ($N = 256, d = 3, d_h = 64$, kernel $5$, $4$
   layers, $16$ Fourier modes) and `benchmarkLGNO2D : LGNO2D 128 128 4 64 128 2`
   ($256 \times 256, d = 4, d_h = 64$, kernel $5$, $4$ layers, $24 \times 24$ modes) with nonzero
   lifting, spectral, local, coupling, mixing, and output-head weights and non-degeneracy theorems
   `benchmarkLGNO1D_evalIncrement_ne_zero` and `benchmarkLGNO2D_evalIncrement_ne_zero`.

## Main declarations

- `Papers.arxiv_2606_18221.multCoupling`, `Papers.arxiv_2606_18221.blockIdx4`,
  `Papers.arxiv_2606_18221.concatChannels4`, `Papers.arxiv_2606_18221.lgnoLayer1D`,
  `Papers.arxiv_2606_18221.lgnoLayer2D`, `Papers.arxiv_2606_18221.outputHead`,
  `Papers.arxiv_2606_18221.outputHead_const`.
- `Papers.arxiv_2606_18221.fnoResidualLayer1D`, `Papers.arxiv_2606_18221.fnoResidualLayer2D`,
  `Papers.arxiv_2606_18221.fnoMixingMatrix`,
  `Papers.arxiv_2606_18221.fnoMixingMatrix_mulVec_concatChannels4`,
  `Papers.arxiv_2606_18221.lgnoLayer1D_fnoMixingMatrix`,
  `Papers.arxiv_2606_18221.lgnoLayer2D_fnoMixingMatrix`.
- `Papers.arxiv_2606_18221.LGNO1D.evalIncrement`,
  `Papers.arxiv_2606_18221.LGNO1D.conservativeStep`,
  `Papers.arxiv_2606_18221.LGNO1D.gridAvg_conservativeStep`,
  `Papers.arxiv_2606_18221.LGNO1D.gridAvg_iterate_conservativeStep`,
  `Papers.arxiv_2606_18221.LGNO1D.sum_iterate_conservativeStep`,
  `Papers.arxiv_2606_18221.LGNO1D.totalLoss_conservativeStep_nonneg`,
  `Papers.arxiv_2606_18221.LGNO1D.totalLoss_conservativeStep_eq_zero_iff`,
  `Papers.arxiv_2606_18221.LGNO1D.totalLoss_conservativeStep_spec`,
  `Papers.arxiv_2606_18221.LGNO1D.empiricalFlowLoss_totalLoss_conservativeStep_eq_zero_iff`,
  `Papers.arxiv_2606_18221.LGNO2D.evalIncrement`,
  `Papers.arxiv_2606_18221.LGNO2D.conservativeStep`,
  `Papers.arxiv_2606_18221.LGNO2D.gridAvg_conservativeStep`,
  `Papers.arxiv_2606_18221.LGNO2D.gridAvg_iterate_conservativeStep`,
  `Papers.arxiv_2606_18221.LGNO2D.sum_iterate_conservativeStep`,
  `Papers.arxiv_2606_18221.LGNO2D.physLoss_conservativeStep_nonneg`,
  `Papers.arxiv_2606_18221.LGNO2D.physLoss_conservativeStep_eq_zero_iff`,
  `Papers.arxiv_2606_18221.LGNO2D.empiricalFlowLoss_physLoss_conservativeStep_eq_zero_iff`.
- `Papers.arxiv_2606_18221.lowPassModes1D`, `Papers.arxiv_2606_18221.lowPassMultiplier1D`,
  `Papers.arxiv_2606_18221.lowPassModes2D`, `Papers.arxiv_2606_18221.lowPassMultiplier2D`,
  `Papers.arxiv_2606_18221.benchmarkLayer1D`, `Papers.arxiv_2606_18221.benchmarkLayer2D`,
  `Papers.arxiv_2606_18221.benchmarkLGNO1D`, `Papers.arxiv_2606_18221.benchmarkLGNO2D`,
  `Papers.arxiv_2606_18221.benchmarkLGNO1D_evalIncrement_ne_zero`,
  `Papers.arxiv_2606_18221.benchmarkLGNO2D_evalIncrement_ne_zero`,
  `Papers.arxiv_2606_18221.gridAvg_iterate_benchmarkLGNO1D`,
  `Papers.arxiv_2606_18221.gridAvg_iterate_benchmarkLGNO2D`.

## Source correspondence

- `secs/methods.tex`, Section 3.2 (`\label{subsec:hybrid_backbone}`,
  `\eqref{eq:multiplicative_coupling}`, `\eqref{eq:hybrid_layer}`, `\eqref{eq:hybrid_head}`, and
  Algorithm 3.1 `\label{alg:hybrid_layer}`, lines 122–220): `multCoupling`, `blockIdx4`,
  `concatChannels4`, `lgnoLayer1D`, `lgnoLayer2D`, `outputHead`, `fnoResidualLayer1D`,
  `fnoResidualLayer2D`, `fnoMixingMatrix`, `lgnoLayer1D_fnoMixingMatrix`,
  `lgnoLayer2D_fnoMixingMatrix`, `LGNO1D.evalIncrement`, `LGNO1D.conservativeStep`,
  `LGNO2D.evalIncrement`, `LGNO2D.conservativeStep`.
- `secs/appendix.tex`, Section B.1
  (`\label{apx:implementation_details}` and Table B.1 `\label{tab:implementation_model_sizes}`,
  lines 238–267): `lowPassModes1D`, `lowPassMultiplier1D`, `lowPassModes2D`, `lowPassMultiplier2D`,
  `benchmarkLayer1D`, `benchmarkLayer2D`, `benchmarkLGNO1D`, `benchmarkLGNO2D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

open scoped Matrix

/-! ### 1. Multiplicative Coupling, 4-Branch Mixing, LGNO Layers, and Output Head -/

section CouplingAndLayer

/-- Multiplicative global--local interaction $\mathbf{c}(x) = (A^g \mathbf{g}(x)) \odot
(A^l \mathbf{l}(x))$. -/
def multCoupling {ι : Type*} {dH : ℕ} (Ag Al : Matrix (Fin dH) (Fin dH) ℝ)
    (g l : ι → Fin dH → ℝ) (x : ι) (i : Fin dH) : ℝ :=
  (Ag *ᵥ g x) i * (Al *ᵥ l x) i

theorem multCoupling_def {ι : Type*} {dH : ℕ} (Ag Al : Matrix (Fin dH) (Fin dH) ℝ)
    (g l : ι → Fin dH → ℝ) :
    multCoupling Ag Al g l = fun x i ↦ (Ag *ᵥ g x) i * (Al *ᵥ l x) i := by rfl

@[simp, grind =] theorem multCoupling_apply {ι : Type*} {dH : ℕ}
    (Ag Al : Matrix (Fin dH) (Fin dH) ℝ) (g l : ι → Fin dH → ℝ) (x : ι) (i : Fin dH) :
    multCoupling Ag Al g l x i = (Ag *ᵥ g x) i * (Al *ᵥ l x) i := by rfl

/-- Canonical index embedding placing channel `i : Fin dH` into block `b : Fin 4` of
`Fin (4 * dH)`. -/
def blockIdx4 {dH : ℕ} (b : Fin 4) (i : Fin dH) : Fin (4 * dH) :=
  ⟨b.val * dH + i.val, by
    have hb : b.val ≤ 3 := Nat.lt_succ_iff.mp b.isLt
    have hi : i.val < dH := i.isLt; nlinarith⟩

theorem blockIdx4_def {dH : ℕ} (b : Fin 4) (i : Fin dH) :
    (blockIdx4 b i).val = b.val * dH + i.val := by rfl

@[simp, grind =] theorem blockIdx4_val {dH : ℕ} (b : Fin 4) (i : Fin dH) :
    (blockIdx4 b i).val = b.val * dH + i.val := by rfl

/-- Four-way channel concatenation $[h, g, l, c] \in \mathbb{R}^{4 d_h}$. -/
def concatChannels4 {dH : ℕ} (h g l c : Fin dH → ℝ) (k : Fin (4 * dH)) : ℝ :=
  if hk : 0 < dH then
    let q := k.val / dH; let r : Fin dH := ⟨k.val % dH, Nat.mod_lt _ hk⟩
    if q = 0 then h r else if q = 1 then g r else if q = 2 then l r else c r
  else 0

theorem concatChannels4_def {dH : ℕ} (h g l c : Fin dH → ℝ) (k : Fin (4 * dH)) :
    concatChannels4 h g l c k = if hk : 0 < dH then
      let q := k.val / dH; let r : Fin dH := ⟨k.val % dH, Nat.mod_lt _ hk⟩
      if q = 0 then h r else if q = 1 then g r else if q = 2 then l r else c r
    else 0 := by rfl

private lemma concatChannels4_block {dH : ℕ} (h g l c : Fin dH → ℝ) (b : Fin 4) (i : Fin dH) :
    concatChannels4 h g l c (blockIdx4 b i) =
      if b.val = 0 then h i else if b.val = 1 then g i else if b.val = 2 then l i else c i := by
  have hi : i.val < dH := i.isLt
  have hpos : 0 < dH := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have hq : (blockIdx4 b i).val / dH = b.val := by
    rw [blockIdx4_val, show b.val * dH + i.val = i.val + dH * b.val by ring,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hi, zero_add]
  have hr : (blockIdx4 b i).val % dH = i.val := by
    rw [blockIdx4_val, show b.val * dH + i.val = i.val + dH * b.val by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  rw [concatChannels4_def, dite_eq_left_of_eq_true (eq_true hpos)]
  dsimp only; rw [hq]
  have hrfin : (⟨(blockIdx4 b i).val % dH, Nat.mod_lt _ hpos⟩ : Fin dH) = i := Fin.ext hr
  rw [hrfin]

@[simp, grind =] theorem concatChannels4_block0 {dH : ℕ} (h g l c : Fin dH → ℝ) (i : Fin dH) :
    concatChannels4 h g l c (blockIdx4 0 i) = h i := by simp [concatChannels4_block]
@[simp, grind =] theorem concatChannels4_block1 {dH : ℕ} (h g l c : Fin dH → ℝ) (i : Fin dH) :
    concatChannels4 h g l c (blockIdx4 1 i) = g i := by simp [concatChannels4_block]
@[simp, grind =] theorem concatChannels4_block2 {dH : ℕ} (h g l c : Fin dH → ℝ) (i : Fin dH) :
    concatChannels4 h g l c (blockIdx4 2 i) = l i := by simp [concatChannels4_block]
@[simp, grind =] theorem concatChannels4_block3 {dH : ℕ} (h g l c : Fin dH → ℝ) (i : Fin dH) :
    concatChannels4 h g l c (blockIdx4 3 i) = c i := by simp [concatChannels4_block]

/-- One-dimensional LGNO hidden layer $\mathcal{L}_\ell$ combining identity, spectral, local
multiresolution, and multiplicative coupling features via channel mixing. -/
noncomputable def lgnoLayer1D {M dH r : ℕ} [NeZero M] (σ : ℝ → ℝ) (L : LGNOLayer1D M dH r)
    (h : ZMod (2 * M) → Fin dH → ℝ) (j : ZMod (2 * M)) : Fin dH → ℝ :=
  let g := spectralBranch1D σ L.Ws L.R h
  let l := localBranch1D σ L.Wc L.K₁ L.b₁ L.K₂ L.b₂ h
  h j + L.mix *ᵥ concatChannels4 (h j) (g j) (l j) (multCoupling L.Ag L.Al g l j)

theorem lgnoLayer1D_def {M dH r : ℕ} [NeZero M] (σ : ℝ → ℝ) (L : LGNOLayer1D M dH r)
    (h : ZMod (2 * M) → Fin dH → ℝ) (j : ZMod (2 * M)) :
    lgnoLayer1D σ L h j =
      let g := spectralBranch1D σ L.Ws L.R h
      let l := localBranch1D σ L.Wc L.K₁ L.b₁ L.K₂ L.b₂ h
      h j + L.mix *ᵥ concatChannels4 (h j) (g j) (l j) (multCoupling L.Ag L.Al g l j) := by rfl

@[simp, grind =] theorem lgnoLayer1D_apply {M dH r : ℕ} [NeZero M] (σ : ℝ → ℝ)
    (L : LGNOLayer1D M dH r) (h : ZMod (2 * M) → Fin dH → ℝ) (j : ZMod (2 * M)) (i : Fin dH) :
    lgnoLayer1D σ L h j i =
      let g := spectralBranch1D σ L.Ws L.R h
      let l := localBranch1D σ L.Wc L.K₁ L.b₁ L.K₂ L.b₂ h
      h j i + (L.mix *ᵥ concatChannels4 (h j) (g j) (l j) (multCoupling L.Ag L.Al g l j)) i := by
  rw [lgnoLayer1D_def, Pi.add_apply]

/-- Two-dimensional LGNO hidden layer $\mathcal{L}_\ell$ combining identity, spectral, local
multiresolution, and multiplicative coupling features via channel mixing. -/
noncomputable def lgnoLayer2D {H W dH r : ℕ} [NeZero H] [NeZero W] (σ : ℝ → ℝ)
    (L : LGNOLayer2D H W dH r) (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ)
    (p : ZMod (2 * H) × ZMod (2 * W)) : Fin dH → ℝ :=
  let g := spectralBranch2D σ L.Ws L.R h
  let l := localBranch2D σ L.Wc L.K₁ L.b₁ L.K₂ L.b₂ h
  h p + L.mix *ᵥ concatChannels4 (h p) (g p) (l p) (multCoupling L.Ag L.Al g l p)

theorem lgnoLayer2D_def {H W dH r : ℕ} [NeZero H] [NeZero W] (σ : ℝ → ℝ)
    (L : LGNOLayer2D H W dH r) (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ)
    (p : ZMod (2 * H) × ZMod (2 * W)) :
    lgnoLayer2D σ L h p =
      let g := spectralBranch2D σ L.Ws L.R h
      let l := localBranch2D σ L.Wc L.K₁ L.b₁ L.K₂ L.b₂ h
      h p + L.mix *ᵥ concatChannels4 (h p) (g p) (l p) (multCoupling L.Ag L.Al g l p) := by rfl

@[simp, grind =] theorem lgnoLayer2D_apply {H W dH r : ℕ} [NeZero H] [NeZero W] (σ : ℝ → ℝ)
    (L : LGNOLayer2D H W dH r) (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ)
    (p : ZMod (2 * H) × ZMod (2 * W)) (i : Fin dH) :
    lgnoLayer2D σ L h p i =
      let g := spectralBranch2D σ L.Ws L.R h
      let l := localBranch2D σ L.Wc L.K₁ L.b₁ L.K₂ L.b₂ h
      h p i + (L.mix *ᵥ concatChannels4 (h p) (g p) (l p) (multCoupling L.Ag L.Al g l p)) i := by
  rw [lgnoLayer2D_def, Pi.add_apply]

/-- Two-layer pointwise output projection network $Q_\theta(h(x)) = Q_2(\sigma(Q_1(h(x))))$. -/
def outputHead {ι : Type*} {dH dMid dOut : ℕ} (σ : ℝ → ℝ)
    (Q₁ : NeuralNetwork.AffineLayer dH dMid) (Q₂ : NeuralNetwork.AffineLayer dMid dOut)
    (h : ι → Fin dH → ℝ) (x : ι) : Fin dOut → ℝ :=
  Q₂.eval (NeuralNetwork.multidimAct σ (Q₁.eval (h x)))

theorem outputHead_def {ι : Type*} {dH dMid dOut : ℕ} (σ : ℝ → ℝ)
    (Q₁ : NeuralNetwork.AffineLayer dH dMid) (Q₂ : NeuralNetwork.AffineLayer dMid dOut)
    (h : ι → Fin dH → ℝ) :
    outputHead σ Q₁ Q₂ h = fun x ↦ Q₂.eval (NeuralNetwork.multidimAct σ (Q₁.eval (h x))) := by rfl

@[simp, grind =] theorem outputHead_apply {ι : Type*} {dH dMid dOut : ℕ} (σ : ℝ → ℝ)
    (Q₁ : NeuralNetwork.AffineLayer dH dMid) (Q₂ : NeuralNetwork.AffineLayer dMid dOut)
    (h : ι → Fin dH → ℝ) (x : ι) (i : Fin dOut) :
    outputHead σ Q₁ Q₂ h x i =
      (Q₂.weight *ᵥ NeuralNetwork.multidimAct σ (Q₁.eval (h x))) i + Q₂.bias i := by
  change Q₂.eval (NeuralNetwork.multidimAct σ (Q₁.eval (h x))) i = _
  rw [NeuralNetwork.AffineLayer.eval_apply]

/-- Output head preserves spatially constant fields. -/
@[simp] theorem outputHead_const {ι : Type*} {dH dMid dOut : ℕ} (σ : ℝ → ℝ)
    (Q₁ : NeuralNetwork.AffineLayer dH dMid) (Q₂ : NeuralNetwork.AffineLayer dMid dOut)
    (c : Fin dH → ℝ) :
    outputHead σ Q₁ Q₂ (fun _ : ι ↦ c) =
      fun _ : ι ↦ Q₂.eval (NeuralNetwork.multidimAct σ (Q₁.eval c)) := by rfl

end CouplingAndLayer

/-! ### 2. Residual FNO Baseline Layers and Exact FNO Embedding Theorems -/

section FNOEmbedding

/-- Residual 1D FNO layer updating $h(j) \mapsto h(j) + \mathbf{g}(j)$. -/
noncomputable def fnoResidualLayer1D {N dH : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ)
    (h : ZMod N → Fin dH → ℝ) (j : ZMod N) : Fin dH → ℝ :=
  h j + spectralBranch1D σ Ws R h j

theorem fnoResidualLayer1D_def {N dH : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ)
    (h : ZMod N → Fin dH → ℝ) (j : ZMod N) :
    fnoResidualLayer1D σ Ws R h j = h j + spectralBranch1D σ Ws R h j := by rfl

@[simp, grind =] theorem fnoResidualLayer1D_apply {N dH : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : ZMod N → Matrix (Fin dH) (Fin dH) ℂ)
    (h : ZMod N → Fin dH → ℝ) (j : ZMod N) (i : Fin dH) :
    fnoResidualLayer1D σ Ws R h j i = h j i + spectralBranch1D σ Ws R h j i := by
  rw [fnoResidualLayer1D_def, Pi.add_apply]

/-- Residual 2D FNO layer updating $h(p) \mapsto h(p) + \mathbf{g}(p)$. -/
noncomputable def fnoResidualLayer2D {H W dH : ℕ} [NeZero H] [NeZero W] (σ : ℝ → ℝ)
    (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) (p : ZMod H × ZMod W) : Fin dH → ℝ :=
  h p + spectralBranch2D σ Ws R h p

theorem fnoResidualLayer2D_def {H W dH : ℕ} [NeZero H] [NeZero W] (σ : ℝ → ℝ)
    (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) (p : ZMod H × ZMod W) :
    fnoResidualLayer2D σ Ws R h p = h p + spectralBranch2D σ Ws R h p := by rfl

@[simp, grind =] theorem fnoResidualLayer2D_apply {H W dH : ℕ} [NeZero H] [NeZero W] (σ : ℝ → ℝ)
    (Ws : Matrix (Fin dH) (Fin dH) ℝ) (R : (ZMod H × ZMod W) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (ZMod H × ZMod W) → Fin dH → ℝ) (p : ZMod H × ZMod W) (i : Fin dH) :
    fnoResidualLayer2D σ Ws R h p i = h p i + spectralBranch2D σ Ws R h p i := by
  rw [fnoResidualLayer2D_def, Pi.add_apply]

/-- Block-selector matrix $[0, I_{d_h}, 0, 0] \in \mathbb{R}^{d_h \times 4 d_h}$. -/
def fnoMixingMatrix (dH : ℕ) : Matrix (Fin dH) (Fin (4 * dH)) ℝ :=
  Matrix.of fun i k ↦ if k = blockIdx4 1 i then 1 else 0

theorem fnoMixingMatrix_def (dH : ℕ) :
    fnoMixingMatrix dH = Matrix.of fun i k ↦ if k = blockIdx4 1 i then 1 else 0 := by rfl

@[simp, grind =] theorem fnoMixingMatrix_apply (dH : ℕ) (i : Fin dH) (k : Fin (4 * dH)) :
    fnoMixingMatrix dH i k = if k = blockIdx4 1 i then 1 else 0 := by rfl

/-- `fnoMixingMatrix dH *ᵥ concatChannels4 h g l c = g` identically. -/
@[simp, grind =] theorem fnoMixingMatrix_mulVec_concatChannels4 {dH : ℕ} (h g l c : Fin dH → ℝ) :
    fnoMixingMatrix dH *ᵥ concatChannels4 h g l c = g := by
  ext i; rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin (4 * dH), fnoMixingMatrix dH i k * concatChannels4 h g l c k =
      if k = blockIdx4 1 i then g i else 0 := fun k ↦ by
    rw [fnoMixingMatrix_apply]; split_ifs with hk
    · subst hk; rw [one_mul, concatChannels4_block1]
    · rw [zero_mul]
  simp_rw [hterm]; simp

/-- FNO Embedding Theorem (1D): `lgnoLayer1D` with `fnoMixingMatrix dH` equals
`fnoResidualLayer1D` identically, independent of the local and coupling weights. -/
theorem lgnoLayer1D_fnoMixingMatrix {M dH r : ℕ} [NeZero M] (σ : ℝ → ℝ)
    (L : LGNOLayer1D M dH r) (hmix : L.mix = fnoMixingMatrix dH) :
    lgnoLayer1D σ L = fnoResidualLayer1D σ L.Ws L.R := by
  funext h j; rw [lgnoLayer1D_def, fnoResidualLayer1D_def]; dsimp only
  rw [hmix, fnoMixingMatrix_mulVec_concatChannels4]

/-- FNO Embedding Theorem (2D): `lgnoLayer2D` with `fnoMixingMatrix dH` equals
`fnoResidualLayer2D` identically, independent of the local and coupling weights. -/
theorem lgnoLayer2D_fnoMixingMatrix {H W dH r : ℕ} [NeZero H] [NeZero W] (σ : ℝ → ℝ)
    (L : LGNOLayer2D H W dH r) (hmix : L.mix = fnoMixingMatrix dH) :
    lgnoLayer2D σ L = fnoResidualLayer2D σ L.Ws L.R := by
  funext h p; rw [lgnoLayer2D_def, fnoResidualLayer2D_def]; dsimp only
  rw [hmix, fnoMixingMatrix_mulVec_concatChannels4]

end FNOEmbedding

/-! ### 3. End-to-End Integration of `LGNO1D` and `LGNO2D` with Conservation and Losses -/

section EndToEndIntegration

namespace LGNO1D

/-- Forward evaluation of a 1D LGNO producing $\Phi_\theta(u)$ on `ZMod (2 * M)`. -/
@[irreducible] noncomputable def evalIncrement {M d dH dMid r : ℕ} [NeZero M]
    (model : LGNO1D M d dH dMid r) (u : ZMod (2 * M) → Fin d → ℝ) :
    ZMod (2 * M) → Fin d → ℝ :=
  composeOperatorLayers (fun v ↦ liftField model.act model.lift (appendPeriodicCoords1D v))
    (model.layers.map (lgnoLayer1D model.act)) (outputHead model.act model.head₁ model.head₂) u

theorem evalIncrement_def {M d dH dMid r : ℕ} [NeZero M]
    (model : LGNO1D M d dH dMid r) (u : ZMod (2 * M) → Fin d → ℝ) :
    model.evalIncrement u =
      composeOperatorLayers (fun v ↦ liftField model.act model.lift (appendPeriodicCoords1D v))
        (model.layers.map (lgnoLayer1D model.act))
        (outputHead model.act model.head₁ model.head₂) u := by unfold evalIncrement; rfl

/-- Projected conservative one-step 1D LGNO flow map on `ZMod (2 * M)`. -/
noncomputable def conservativeStep {M d dH dMid r : ℕ} [NeZero M]
    (model : LGNO1D M d dH dMid r) (dt : ℝ) (u : ZMod (2 * M) → Fin d → ℝ) :
    ZMod (2 * M) → Fin d → ℝ := conservativeFlowMap dt model.evalIncrement u

theorem conservativeStep_def {M d dH dMid r : ℕ} [NeZero M]
    (model : LGNO1D M d dH dMid r) (dt : ℝ) (u : ZMod (2 * M) → Fin d → ℝ) :
    model.conservativeStep dt u = conservativeFlowMap dt model.evalIncrement u := by rfl

@[grind =] theorem conservativeStep_apply {M d dH dMid r : ℕ} [NeZero M]
    (model : LGNO1D M d dH dMid r) (dt : ℝ) (u : ZMod (2 * M) → Fin d → ℝ) (j : ZMod (2 * M)) :
    model.conservativeStep dt u j = u j + dt • projMeanZero (model.evalIncrement u) j := by
  rw [conservativeStep_def, conservativeFlowMap_apply]

/-- Exact single-step global conservation for any 1D LGNO model. -/
@[simp, grind =] theorem gridAvg_conservativeStep {M d dH dMid r : ℕ} [NeZero M]
    (model : LGNO1D M d dH dMid r) (dt : ℝ) (u : ZMod (2 * M) → Fin d → ℝ) :
    gridAvg (model.conservativeStep dt u) = gridAvg u :=
  gridAvg_conservativeFlowMap dt model.evalIncrement u

/-- Exact $n$-step rollout conservation for any 1D LGNO model. -/
@[simp, grind =] theorem gridAvg_iterate_conservativeStep {M d dH dMid r : ℕ} [NeZero M]
    (model : LGNO1D M d dH dMid r) (dt : ℝ) (n : ℕ) (u : ZMod (2 * M) → Fin d → ℝ) :
    gridAvg ((model.conservativeStep dt)^[n] u) = gridAvg u :=
  gridAvg_iterate_conservativeFlowMap dt model.evalIncrement n u

/-- Exact $n$-step componentwise total-sum conservation for any 1D LGNO model. -/
theorem sum_iterate_conservativeStep {M d dH dMid r : ℕ} [NeZero M]
    (model : LGNO1D M d dH dMid r) (dt : ℝ) (n : ℕ) (u : ZMod (2 * M) → Fin d → ℝ) (c : Fin d) :
    ∑ x : ZMod (2 * M), ((model.conservativeStep dt)^[n] u) x c = ∑ x : ZMod (2 * M), u x c :=
  sum_iterate_conservativeFlowMap dt model.evalIncrement n u c

/-- Non-negativity of `totalLoss` evaluated on `model.conservativeStep dt u`. -/
theorem totalLoss_conservativeStep_nonneg {M d dH dMid r : ℕ} [NeZero M]
    (model : LGNO1D M d dH dMid r) (dt : ℝ) (K : ℕ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) {lamHf : ℝ}
    (hlam : 0 ≤ lamHf) (u uRef : ZMod (2 * M) → Fin d → ℝ) :
    0 ≤ totalLoss K ε κ lamHf (model.conservativeStep dt u) uRef :=
  totalLoss_nonneg K hε κ hlam (model.conservativeStep dt u) uRef

/-- `totalLoss` on `model.conservativeStep dt u` vanishes iff exact match holds. -/
theorem totalLoss_conservativeStep_eq_zero_iff {M d dH dMid r : ℕ} [NeZero M]
    (model : LGNO1D M d dH dMid r) (dt : ℝ) (K : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (κ : ℝ) {lamHf : ℝ} (hlam : 0 ≤ lamHf) (u uRef : ZMod (2 * M) → Fin d → ℝ) :
    totalLoss K ε κ lamHf (model.conservativeStep dt u) uRef = 0 ↔
      model.conservativeStep dt u = uRef :=
  totalLoss_eq_zero_iff K hd hε κ hlam (model.conservativeStep dt u) uRef

/-- Non-negativity, exact-zero characterization, and discrete Parseval bound for `totalLoss` on
`model.conservativeStep dt u`. -/
theorem totalLoss_conservativeStep_spec {M d dH dMid r : ℕ} [NeZero M]
    (model : LGNO1D M d dH dMid r) (dt : ℝ) {K : ℕ} (hK : 0 < K) (hKM : K ≤ 2 * M)
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) {lamHf : ℝ}
    (hlam : 0 ≤ lamHf) (u uRef : ZMod (2 * M) → Fin d → ℝ) :
    0 ≤ totalLoss K ε κ lamHf (model.conservativeStep dt u) uRef ∧
      (totalLoss K ε κ lamHf (model.conservativeStep dt u) uRef = 0 ↔
        model.conservativeStep dt u = uRef) ∧
      highFreqLoss K κ (model.conservativeStep dt u) uRef ≤
        (((2 * M : ℕ) : ℝ) / ((K - highFreqCutoff κ K : ℕ) : ℝ)) *
          ∑ j : ZMod (2 * M), ∑ m : Fin d, (model.conservativeStep dt u j m - uRef j m) ^ 2 :=
  ⟨totalLoss_nonneg K hε κ hlam _ _, totalLoss_eq_zero_iff K hd hε κ hlam _ _,
   highFreqLoss_le_mul_sum_sq hK hKM hκ0 hκ1 _ _⟩

/-- Empirical flow loss with `totalLoss` vanishes iff `model.conservativeStep dt` interpolates
every training pair `(uData i, vData i)`. -/
theorem empiricalFlowLoss_totalLoss_conservativeStep_eq_zero_iff
    {M d dH dMid r NData : ℕ} [NeZero M] [NeZero NData] (model : LGNO1D M d dH dMid r)
    (dt : ℝ) (K : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) {lamHf : ℝ} (hlam : 0 ≤ lamHf)
    (uData vData : Fin NData → (ZMod (2 * M) → Fin d → ℝ)) :
    empiricalFlowLoss (totalLoss K ε κ lamHf) (model.conservativeStep dt) uData vData = 0 ↔
      ∀ i : Fin NData, model.conservativeStep dt (uData i) = vData i :=
  empiricalFlowLoss_eq_zero_iff_eq (fun x y ↦ totalLoss_nonneg K hε κ hlam x y)
    (fun x y ↦ totalLoss_eq_zero_iff K hd hε κ hlam x y) (model.conservativeStep dt) uData vData

end LGNO1D

namespace LGNO2D

/-- Forward evaluation of a 2D LGNO producing $\Phi_\theta(u)$ on `ZMod (2 * H) × ZMod (2 * W)`. -/
@[irreducible] noncomputable def evalIncrement {H W d dH dMid r : ℕ} [NeZero H] [NeZero W]
    (model : LGNO2D H W d dH dMid r) (u : (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ) :
    (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ :=
  composeOperatorLayers (fun v ↦ liftField model.act model.lift (appendPeriodicCoords2D v))
    (model.layers.map (lgnoLayer2D model.act)) (outputHead model.act model.head₁ model.head₂) u

theorem evalIncrement_def {H W d dH dMid r : ℕ} [NeZero H] [NeZero W]
    (model : LGNO2D H W d dH dMid r) (u : (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ) :
    model.evalIncrement u =
      composeOperatorLayers (fun v ↦ liftField model.act model.lift (appendPeriodicCoords2D v))
        (model.layers.map (lgnoLayer2D model.act))
        (outputHead model.act model.head₁ model.head₂) u := by unfold evalIncrement; rfl

/-- Projected conservative one-step 2D LGNO flow map on `ZMod (2 * H) × ZMod (2 * W)`. -/
noncomputable def conservativeStep {H W d dH dMid r : ℕ} [NeZero H] [NeZero W]
    (model : LGNO2D H W d dH dMid r) (dt : ℝ)
    (u : (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ) :
    (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ := conservativeFlowMap dt model.evalIncrement u

theorem conservativeStep_def {H W d dH dMid r : ℕ} [NeZero H] [NeZero W]
    (model : LGNO2D H W d dH dMid r) (dt : ℝ)
    (u : (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ) :
    model.conservativeStep dt u = conservativeFlowMap dt model.evalIncrement u := by rfl

@[grind =] theorem conservativeStep_apply {H W d dH dMid r : ℕ} [NeZero H] [NeZero W]
    (model : LGNO2D H W d dH dMid r) (dt : ℝ)
    (u : (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ) (p : ZMod (2 * H) × ZMod (2 * W)) :
    model.conservativeStep dt u p = u p + dt • projMeanZero (model.evalIncrement u) p := by
  rw [conservativeStep_def, conservativeFlowMap_apply]

/-- Exact single-step global conservation for any 2D LGNO model. -/
@[simp, grind =] theorem gridAvg_conservativeStep {H W d dH dMid r : ℕ} [NeZero H] [NeZero W]
    (model : LGNO2D H W d dH dMid r) (dt : ℝ)
    (u : (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ) :
    gridAvg (model.conservativeStep dt u) = gridAvg u :=
  gridAvg_conservativeFlowMap dt model.evalIncrement u

/-- Exact $n$-step rollout conservation for any 2D LGNO model. -/
@[simp, grind =] theorem gridAvg_iterate_conservativeStep {H W d dH dMid r : ℕ}
    [NeZero H] [NeZero W] (model : LGNO2D H W d dH dMid r) (dt : ℝ) (n : ℕ)
    (u : (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ) :
    gridAvg ((model.conservativeStep dt)^[n] u) = gridAvg u :=
  gridAvg_iterate_conservativeFlowMap dt model.evalIncrement n u

/-- Exact $n$-step componentwise total-sum conservation for any 2D LGNO model. -/
theorem sum_iterate_conservativeStep {H W d dH dMid r : ℕ} [NeZero H] [NeZero W]
    (model : LGNO2D H W d dH dMid r) (dt : ℝ) (n : ℕ)
    (u : (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ) (c : Fin d) :
    ∑ p : ZMod (2 * H) × ZMod (2 * W), ((model.conservativeStep dt)^[n] u) p c =
      ∑ p : ZMod (2 * H) × ZMod (2 * W), u p c :=
  sum_iterate_conservativeFlowMap dt model.evalIncrement n u c

/-- Non-negativity of `physLoss` evaluated on `model.conservativeStep dt u` in 2D. -/
theorem physLoss_conservativeStep_nonneg {H W d dH dMid r : ℕ} [NeZero H] [NeZero W]
    (model : LGNO2D H W d dH dMid r) (dt : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u uRef : (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ) :
    0 ≤ physLoss ε (model.conservativeStep dt u) uRef :=
  physLoss_nonneg hε (model.conservativeStep dt u) uRef

/-- `physLoss` on `model.conservativeStep dt u` in 2D vanishes iff exact match holds. -/
theorem physLoss_conservativeStep_eq_zero_iff {H W d dH dMid r : ℕ} [NeZero H] [NeZero W]
    (model : LGNO2D H W d dH dMid r) (dt : ℝ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (u uRef : (ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ) :
    physLoss ε (model.conservativeStep dt u) uRef = 0 ↔
      model.conservativeStep dt u = uRef :=
  physLoss_eq_zero_iff hd hε (model.conservativeStep dt u) uRef

/-- Empirical flow loss with `physLoss` vanishes iff `model.conservativeStep dt` interpolates
every 2D training pair `(uData i, vData i)`. -/
theorem empiricalFlowLoss_physLoss_conservativeStep_eq_zero_iff
    {H W d dH dMid r NData : ℕ} [NeZero H] [NeZero W] [NeZero NData]
    (model : LGNO2D H W d dH dMid r) (dt : ℝ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (uData vData : Fin NData → ((ZMod (2 * H) × ZMod (2 * W)) → Fin d → ℝ)) :
    empiricalFlowLoss (physLoss ε) (model.conservativeStep dt) uData vData = 0 ↔
      ∀ i : Fin NData, model.conservativeStep dt (uData i) = vData i :=
  empiricalFlowLoss_eq_zero_iff_eq (fun x y ↦ physLoss_nonneg hε x y)
    (fun x y ↦ physLoss_eq_zero_iff hd hε x y) (model.conservativeStep dt) uData vData

end LGNO2D

end EndToEndIntegration

/-! ### 4. Non-Degenerate Table B.1 Benchmark Instantiations (`benchmarkLGNO1D/2D`) -/

section BenchmarkInstantiations

/-- Symmetric 1D low-pass wavenumber band `{k : ZMod N | k.val < K ∨ N - k.val < K}`. -/
def lowPassModes1D (N K : ℕ) [NeZero N] : Finset (ZMod N) :=
  Finset.univ.filter fun k : ZMod N ↦ k.val < K ∨ N - k.val < K

theorem lowPassModes1D_def (N K : ℕ) [NeZero N] :
    lowPassModes1D N K = Finset.univ.filter fun k : ZMod N ↦ k.val < K ∨ N - k.val < K := by rfl

@[simp, grind =] theorem mem_lowPassModes1D_iff {N K : ℕ} [NeZero N] {k : ZMod N} :
    k ∈ lowPassModes1D N K ↔ k.val < K ∨ N - k.val < K := by simp [lowPassModes1D_def]

/-- Conjugate-symmetric 1D low-pass Fourier multiplier equal to $I_{d_h}$ on `lowPassModes1D`. -/
def lowPassMultiplier1D (M dH K : ℕ) [NeZero M] : ZMod (2 * M) → Matrix (Fin dH) (Fin dH) ℂ :=
  fun k ↦ if k ∈ lowPassModes1D (2 * M) K then 1 else 0

theorem lowPassMultiplier1D_def (M dH K : ℕ) [NeZero M] :
    lowPassMultiplier1D M dH K = fun k ↦ if k ∈ lowPassModes1D (2 * M) K then 1 else 0 := by rfl

/-- `lowPassMultiplier1D M dH K` is band-limited to `lowPassModes1D (2 * M) K`. -/
theorem isBandLimited1D_lowPassMultiplier1D (M dH K : ℕ) [NeZero M] :
    IsBandLimited1D (lowPassModes1D (2 * M) K) (lowPassMultiplier1D M dH K) := by
  rw [isBandLimited1D_iff]; intro k hk; rw [lowPassMultiplier1D_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- `lowPassMultiplier1D M dH K` satisfies `IsConjSymmetric1D`. -/
theorem isConjSymmetric1D_lowPassMultiplier1D {M : ℕ} [NeZero M] (dH K : ℕ) :
    IsConjSymmetric1D (lowPassMultiplier1D M dH K) := by
  rw [isConjSymmetric1D_iff]; intro k
  have hneg : (-k ∈ lowPassModes1D (2 * M) K) ↔ (k ∈ lowPassModes1D (2 * M) K) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [mem_lowPassModes1D_iff, mem_lowPassModes1D_iff, ZMod.neg_val,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
      have hlt : k.val < 2 * M := ZMod.val_lt k; omega
  rw [lowPassMultiplier1D_def]; ext i j
  by_cases hm : k ∈ lowPassModes1D (2 * M) K
  · have hmn : -k ∈ lowPassModes1D (2 * M) K := hneg.mpr hm
    simp only [hm, hmn, ↓reduceIte, Matrix.map_apply]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · simp [hm, mt hneg.mp hm]

/-- Separable 2D low-pass wavenumber band `lowPassModes1D H K₁ ×ˢ lowPassModes1D W K₂`. -/
def lowPassModes2D (H W K₁ K₂ : ℕ) [NeZero H] [NeZero W] : Finset (ZMod H × ZMod W) :=
  lowPassModes1D H K₁ ×ˢ lowPassModes1D W K₂

theorem lowPassModes2D_def (H W K₁ K₂ : ℕ) [NeZero H] [NeZero W] :
    lowPassModes2D H W K₁ K₂ = lowPassModes1D H K₁ ×ˢ lowPassModes1D W K₂ := by rfl

/-- Low-pass 2D Fourier multiplier equal to $I_{d_h}$ on `lowPassModes2D` and `0` outside. -/
def lowPassMultiplier2D (H W dH K₁ K₂ : ℕ) [NeZero H] [NeZero W] :
    (ZMod (2 * H) × ZMod (2 * W)) → Matrix (Fin dH) (Fin dH) ℂ :=
  fun k ↦ if k ∈ lowPassModes2D (2 * H) (2 * W) K₁ K₂ then 1 else 0

theorem lowPassMultiplier2D_def (H W dH K₁ K₂ : ℕ) [NeZero H] [NeZero W] :
    lowPassMultiplier2D H W dH K₁ K₂ =
      fun k ↦ if k ∈ lowPassModes2D (2 * H) (2 * W) K₁ K₂ then 1 else 0 := by rfl

/-- `lowPassMultiplier2D` is band-limited to `lowPassModes2D (2 * H) (2 * W) K₁ K₂`. -/
theorem isBandLimited2D_lowPassMultiplier2D (H W dH K₁ K₂ : ℕ) [NeZero H] [NeZero W] :
    IsBandLimited2D (lowPassModes2D (2 * H) (2 * W) K₁ K₂) (lowPassMultiplier2D H W dH K₁ K₂) := by
  rw [isBandLimited2D_iff]; intro k hk; rw [lowPassMultiplier2D_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- Concrete 1D LGNO hidden layer with nonzero spectral, local, coupling, and mixing weights. -/
def benchmarkLayer1D (M dH r K : ℕ) [NeZero M] : LGNOLayer1D M dH r where
  Ws := 1; R := lowPassMultiplier1D M dH K; Wc := Matrix.of fun _ _ ↦ 1
  K₁ := fun _ ↦ 1; b₁ := fun _ ↦ 1; K₂ := fun _ ↦ 1; b₂ := fun _ ↦ 1
  Ag := 1; Al := 1; mix := Matrix.of fun _ _ ↦ 1

/-- Concrete 2D LGNO hidden layer with nonzero spectral, local, coupling, and mixing weights. -/
def benchmarkLayer2D (H W dH r K₁ K₂ : ℕ) [NeZero H] [NeZero W] : LGNOLayer2D H W dH r where
  Ws := 1; R := lowPassMultiplier2D H W dH K₁ K₂; Wc := Matrix.of fun _ _ ↦ 1
  K₁ := fun _ _ ↦ 1; b₁ := fun _ ↦ 1; K₂ := fun _ _ ↦ 1; b₂ := fun _ ↦ 1
  Ag := 1; Al := 1; mix := Matrix.of fun _ _ ↦ 1

/-- Benchmark 1D Euler LGNO instantiation ($N = 256$, $d = 3$, width $d_h = 64$, head hidden
width $128$, kernel size $5$, $4$ layers, $16$ retained Fourier modes) with nonzero lifting,
spectral, local, coupling, mixing, and output-head weights. -/
noncomputable def benchmarkLGNO1D : LGNO1D 128 3 64 128 2 where
  act := Real.scaledSoftplus 1
  lift := { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 1 }
  layers := List.replicate 4 (benchmarkLayer1D 128 64 2 16)
  head₁ := { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 1 }
  head₂ := { weight := Matrix.of fun _ _ ↦ 1, bias := 0 }

/-- Benchmark 2D periodic Euler LGNO instantiation ($256 \times 256$, $d = 4$, width $d_h = 64$,
head hidden width $128$, kernel size $5$, $4$ layers, $24 \times 24$ retained Fourier modes) with
nonzero lifting, spectral, local, coupling, mixing, and output-head weights. -/
noncomputable def benchmarkLGNO2D : LGNO2D 128 128 4 64 128 2 where
  act := Real.scaledSoftplus 1
  lift := { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 1 }
  layers := List.replicate 4 (benchmarkLayer2D 128 128 64 2 24 24)
  head₁ := { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 1 }
  head₂ := { weight := Matrix.of fun _ _ ↦ 1, bias := 0 }

private lemma concatChannels4_pos {dH : ℕ} {h g l c : Fin dH → ℝ}
    (hh : ∀ i, 0 < h i) (hg : ∀ i, 0 < g i) (hl : ∀ i, 0 < l i) (hc : ∀ i, 0 < c i)
    (k : Fin (4 * dH)) : 0 < concatChannels4 h g l c k := by
  have hdH : 0 < dH := by
    by_contra h0; have hz : dH = 0 := Nat.eq_zero_of_not_pos h0; subst hz; exact Fin.elim0 k
  rw [concatChannels4_def, dite_eq_left_of_eq_true (eq_true hdH)]; dsimp only
  split_ifs <;> [exact hh _; exact hg _; exact hl _; exact hc _]

private lemma foldl_replicate_pos {ι : Type*} {dH : ℕ}
    (F : (ι → Fin dH → ℝ) → (ι → Fin dH → ℝ))
    (hF : ∀ z, (∀ x i, 0 < z x i) → ∀ x i, 0 < F z x i) (n : ℕ)
    {z : ι → Fin dH → ℝ} (hz : ∀ x i, 0 < z x i) :
    ∀ x i, 0 < ((List.replicate n F).foldl (fun w L ↦ L w) z) x i := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih => rw [List.replicate_succ, List.foldl_cons]; exact ih (hF z hz)

private lemma outputHead_allOnes_gt {ι : Type*} {dH dOut : ℕ} (dMid : ℕ) [NeZero dH]
    [NeZero dMid] {h : ι → Fin dH → ℝ} (x : ι) (hh : ∀ i, 0 < h x i) (c : Fin dOut) :
    (dMid : ℝ) * Real.scaledSoftplus 1 1 <
      outputHead (Real.scaledSoftplus 1)
        ({ weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 1 } :
          NeuralNetwork.AffineLayer dH dMid)
        ({ weight := Matrix.of fun _ _ ↦ 1, bias := 0 } :
          NeuralNetwork.AffineLayer dMid dOut) h x c := by
  rw [outputHead_apply]; dsimp only
  rw [Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
  have i₀ : Fin dH := ⟨0, Nat.pos_of_ne_zero (NeZero.ne dH)⟩
  have hterm : ∀ m : Fin dMid, Real.scaledSoftplus 1 1 <
      (Matrix.of fun (_ : Fin dOut) (_ : Fin dMid) ↦ (1 : ℝ)) c m *
        NeuralNetwork.multidimAct (Real.scaledSoftplus 1)
          (({ weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 1 } :
            NeuralNetwork.AffineLayer dH dMid).eval (h x)) m := fun m ↦ by
    simp only [Matrix.of_apply, one_mul, NeuralNetwork.multidimAct_apply,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    refine Real.strictMono_scaledSoftplus one_pos ?_
    have hsum_pos : 0 < ∑ k : Fin dH, h x k :=
      Finset.sum_pos (fun k _ ↦ hh k) ⟨i₀, Finset.mem_univ _⟩
    linarith
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin dMid)))
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne dMid)⟩, Finset.mem_univ _⟩ fun m _ ↦ hterm m
  simpa [Finset.sum_const, nsmul_eq_mul] using hlt

private lemma lgnoLayer1D_benchmarkLayer1D_pos {M dH r K : ℕ} [NeZero M]
    (h : ZMod (2 * M) → Fin dH → ℝ) (hh : ∀ j i, 0 < h j i) :
    ∀ j i, 0 < lgnoLayer1D (Real.scaledSoftplus 1) (benchmarkLayer1D M dH r K) h j i := by
  intro j i; rw [lgnoLayer1D_apply]; dsimp only
  set g := spectralBranch1D (Real.scaledSoftplus 1) (benchmarkLayer1D M dH r K).Ws
    (benchmarkLayer1D M dH r K).R h
  set l := localBranch1D (Real.scaledSoftplus 1) (benchmarkLayer1D M dH r K).Wc
    (benchmarkLayer1D M dH r K).K₁ (benchmarkLayer1D M dH r K).b₁
    (benchmarkLayer1D M dH r K).K₂ (benchmarkLayer1D M dH r K).b₂ h
  have hg : ∀ m, 0 < g j m := fun m ↦ by
    dsimp only [g]; rw [spectralBranch1D_apply]; exact Real.scaledSoftplus_pos one_pos _
  have hl : ∀ m, 0 < l j m := fun m ↦ by
    dsimp only [l]; rw [localBranch1D_apply]; exact Real.scaledSoftplus_pos one_pos _
  have hc : ∀ m,
      0 < multCoupling (benchmarkLayer1D M dH r K).Ag (benchmarkLayer1D M dH r K).Al g l j m :=
    fun m ↦ by
      rw [multCoupling_apply]
      change 0 < ((1 : Matrix (Fin dH) (Fin dH) ℝ) *ᵥ g j) m *
        ((1 : Matrix (Fin dH) (Fin dH) ℝ) *ᵥ l j) m
      rw [Matrix.one_mulVec, Matrix.one_mulVec]; exact mul_pos (hg m) (hl m)
  have hmix_nn : 0 ≤ ((benchmarkLayer1D M dH r K).mix *ᵥ
      concatChannels4 (h j) (g j) (l j)
        (multCoupling (benchmarkLayer1D M dH r K).Ag (benchmarkLayer1D M dH r K).Al g l j)) i := by
    rw [Matrix.mulVec, dotProduct]; refine Finset.sum_nonneg fun k _ ↦ ?_
    change 0 ≤ (1 : ℝ) * concatChannels4 (h j) (g j) (l j) _ k
    rw [one_mul]; exact (concatChannels4_pos (hh j) hg hl hc k).le
  linarith [hh j i]

private lemma lgnoLayer2D_benchmarkLayer2D_pos {H W dH r K₁ K₂ : ℕ} [NeZero H] [NeZero W]
    (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) (hh : ∀ p i, 0 < h p i) :
    ∀ p i, 0 < lgnoLayer2D (Real.scaledSoftplus 1) (benchmarkLayer2D H W dH r K₁ K₂) h p i := by
  intro p i; rw [lgnoLayer2D_apply]; dsimp only
  set g := spectralBranch2D (Real.scaledSoftplus 1) (benchmarkLayer2D H W dH r K₁ K₂).Ws
    (benchmarkLayer2D H W dH r K₁ K₂).R h
  set l := localBranch2D (Real.scaledSoftplus 1) (benchmarkLayer2D H W dH r K₁ K₂).Wc
    (benchmarkLayer2D H W dH r K₁ K₂).K₁ (benchmarkLayer2D H W dH r K₁ K₂).b₁
    (benchmarkLayer2D H W dH r K₁ K₂).K₂ (benchmarkLayer2D H W dH r K₁ K₂).b₂ h
  have hg : ∀ m, 0 < g p m := fun m ↦ by
    dsimp only [g]; rw [spectralBranch2D_apply]; exact Real.scaledSoftplus_pos one_pos _
  have hl : ∀ m, 0 < l p m := fun m ↦ by
    dsimp only [l]; rw [localBranch2D_apply]; exact Real.scaledSoftplus_pos one_pos _
  have hc : ∀ m, 0 < multCoupling (benchmarkLayer2D H W dH r K₁ K₂).Ag
      (benchmarkLayer2D H W dH r K₁ K₂).Al g l p m := fun m ↦ by
    rw [multCoupling_apply]
    change 0 < ((1 : Matrix (Fin dH) (Fin dH) ℝ) *ᵥ g p) m *
      ((1 : Matrix (Fin dH) (Fin dH) ℝ) *ᵥ l p) m
    rw [Matrix.one_mulVec, Matrix.one_mulVec]; exact mul_pos (hg m) (hl m)
  have hmix_nn : 0 ≤ ((benchmarkLayer2D H W dH r K₁ K₂).mix *ᵥ concatChannels4 (h p) (g p) (l p)
      (multCoupling (benchmarkLayer2D H W dH r K₁ K₂).Ag
        (benchmarkLayer2D H W dH r K₁ K₂).Al g l p)) i := by
    rw [Matrix.mulVec, dotProduct]; refine Finset.sum_nonneg fun k _ ↦ ?_
    change 0 ≤ (1 : ℝ) * concatChannels4 (h p) (g p) (l p) _ k
    rw [one_mul]; exact (concatChannels4_pos (hh p) hg hl hc k).le
  linarith [hh p i]

/-- Strict componentwise positivity of `benchmarkLGNO1D.evalIncrement u` across all 4 hidden
LGNO layers and the two-layer output head. -/
theorem benchmarkLGNO1D_evalIncrement_pos (u : ZMod (2 * 128) → Fin 3 → ℝ)
    (j : ZMod (2 * 128)) (c : Fin 3) :
    0 < benchmarkLGNO1D.evalIncrement u j c := by
  rw [LGNO1D.evalIncrement_def, composeOperatorLayers_def]
  have h0 : ∀ x i,
      0 < liftField benchmarkLGNO1D.act benchmarkLGNO1D.lift (appendPeriodicCoords1D u) x i :=
    fun x i ↦ by rw [liftField_apply]; exact Real.scaledSoftplus_pos one_pos _
  have hfinal : ∀ x i, 0 < ((benchmarkLGNO1D.layers.map (lgnoLayer1D benchmarkLGNO1D.act)).foldl
      (fun w L ↦ L w)
      (liftField benchmarkLGNO1D.act benchmarkLGNO1D.lift (appendPeriodicCoords1D u))) x i := by
    change ∀ x i, 0 < ((List.replicate 4 (benchmarkLayer1D 128 64 2 16)).map
      (lgnoLayer1D (Real.scaledSoftplus 1))).foldl (fun w L ↦ L w) _ x i
    rw [List.map_replicate]; exact foldl_replicate_pos _ lgnoLayer1D_benchmarkLayer1D_pos 4 h0
  exact (mul_pos (by norm_num) (Real.scaledSoftplus_pos one_pos 1)).trans
    (outputHead_allOnes_gt 128 j (hfinal j) c)

/-- Non-degeneracy of `benchmarkLGNO1D`: for every input state `u`, the forward increment
`benchmarkLGNO1D.evalIncrement u` is strictly nonzero. -/
theorem benchmarkLGNO1D_evalIncrement_ne_zero (u : ZMod (2 * 128) → Fin 3 → ℝ) :
    benchmarkLGNO1D.evalIncrement u ≠ 0 := by
  intro h; have hp := benchmarkLGNO1D_evalIncrement_pos u 0 0; rw [h] at hp; norm_num at hp

/-- Strict componentwise positivity of `benchmarkLGNO2D.evalIncrement u` across all 4 hidden
2D LGNO layers and the two-layer output head. -/
theorem benchmarkLGNO2D_evalIncrement_pos
    (u : (ZMod (2 * 128) × ZMod (2 * 128)) → Fin 4 → ℝ)
    (p : ZMod (2 * 128) × ZMod (2 * 128)) (c : Fin 4) :
    0 < benchmarkLGNO2D.evalIncrement u p c := by
  rw [LGNO2D.evalIncrement_def, composeOperatorLayers_def]
  have h0 : ∀ x i,
      0 < liftField benchmarkLGNO2D.act benchmarkLGNO2D.lift (appendPeriodicCoords2D u) x i :=
    fun x i ↦ by rw [liftField_apply]; exact Real.scaledSoftplus_pos one_pos _
  have hfinal : ∀ x i, 0 < ((benchmarkLGNO2D.layers.map (lgnoLayer2D benchmarkLGNO2D.act)).foldl
      (fun w L ↦ L w)
      (liftField benchmarkLGNO2D.act benchmarkLGNO2D.lift (appendPeriodicCoords2D u))) x i := by
    change ∀ x i, 0 < ((List.replicate 4 (benchmarkLayer2D 128 128 64 2 24 24)).map
      (lgnoLayer2D (Real.scaledSoftplus 1))).foldl (fun w L ↦ L w) _ x i
    rw [List.map_replicate]; exact foldl_replicate_pos _ lgnoLayer2D_benchmarkLayer2D_pos 4 h0
  exact (mul_pos (by norm_num) (Real.scaledSoftplus_pos one_pos 1)).trans
    (outputHead_allOnes_gt 128 p (hfinal p) c)

/-- Non-degeneracy of `benchmarkLGNO2D`: for every input state `u`, the forward increment
`benchmarkLGNO2D.evalIncrement u` is strictly nonzero. -/
theorem benchmarkLGNO2D_evalIncrement_ne_zero
    (u : (ZMod (2 * 128) × ZMod (2 * 128)) → Fin 4 → ℝ) :
    benchmarkLGNO2D.evalIncrement u ≠ 0 := by
  intro h; have hp := benchmarkLGNO2D_evalIncrement_pos u (0, 0) 0; rw [h] at hp; norm_num at hp

/-- End-to-end $n$-step conservation theorem specialized to `benchmarkLGNO1D` on `ZMod 256`. -/
theorem gridAvg_iterate_benchmarkLGNO1D (dt : ℝ) (n : ℕ) (u : ZMod 256 → Fin 3 → ℝ) :
    gridAvg ((benchmarkLGNO1D.conservativeStep dt)^[n] u) = gridAvg u :=
  benchmarkLGNO1D.gridAvg_iterate_conservativeStep dt n u

/-- End-to-end $n$-step conservation theorem specialized to `benchmarkLGNO2D` on
`ZMod 256 × ZMod 256`. -/
theorem gridAvg_iterate_benchmarkLGNO2D (dt : ℝ) (n : ℕ)
    (u : (ZMod 256 × ZMod 256) → Fin 4 → ℝ) :
    gridAvg ((benchmarkLGNO2D.conservativeStep dt)^[n] u) = gridAvg u :=
  benchmarkLGNO2D.gridAvg_iterate_conservativeStep dt n u

end BenchmarkInstantiations

end Papers.arxiv_2606_18221
