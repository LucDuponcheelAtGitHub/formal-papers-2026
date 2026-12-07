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

public import Papers.arxiv_2606_18221.Defs
public import Papers.arxiv_2606_18221.ConservativeFlow

/-!
# Local Multiresolution Branch, Pooling, Upsampling, and Receptive-Field Enlargement

Mathematical formalization of the local multiresolution branch in Section 3.2
(`\eqref{eq:local_feature}`, `\eqref{eq:local_multiresolution}`, `\eqref{eq:coarse_local_network}`)
of Hao Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global Neural Operator for Hyperbolic
Conservation Laws* (`arXiv:2606.18221v2`), verified under standard Lean axioms:

1. **Factor-of-2 average pooling (`avgPool1D`, `avgPool2D`)**: stride-2 cell averaging on
   `ZMod (2 * M)` and `ZMod (2 * H) × ZMod (2 * W)`, reproducing spatially constant fields and
   preserving `gridAvg` identically.
2. **Coarse-grid periodic convolutions and two-layer networks**: periodic 1D/2D convolutions
   `conv1DPeriodic`/`conv2DPeriodic` of kernel size $2r + 1$ and two-layer coarse CNNs
   `coarseLocalNet1D`/`coarseLocalNet2D`.
3. **Linear and bilinear periodic upsampling (`interpLinear1D`, `interpBilinear2D`)**: even/odd
   nodal formulas, constant reproduction, and exact preservation of `gridAvg`.
4. **Receptive-field enlargement**: fine-grid stencil `fineStencil1D` ($\le 2r + 1$ cells) versus
   pooled coarse-convolution stencil `pooledStencil1D` ($4r + 2$ cells when $2r + 1 \le M$),
   locality theorem `conv1DPeriodic_avgPool1D_congr`, strict inequality
   `card_fineStencil1D_lt_card_pooledStencil1D`, and non-degeneracy witness
   `exists_perturbation_pooledStencil1D`.
5. **Multiresolution fusion and local branches**: channel concatenation `concatChannels2`,
   multiresolution operators `localMultiresOp1D/2D`, and activated local branches
   `localBranch1D/2D`.

## Main declarations

- `Papers.arxiv_2606_18221.coarseFineEquiv1D`,
  `Papers.arxiv_2606_18221.avgPool1D`,
  `Papers.arxiv_2606_18221.avgPool1D_const`,
  `Papers.arxiv_2606_18221.gridAvg_avgPool1D`,
  `Papers.arxiv_2606_18221.avgPool2D`,
  `Papers.arxiv_2606_18221.avgPool2D_const`,
  `Papers.arxiv_2606_18221.gridAvg_avgPool2D`.
- `Papers.arxiv_2606_18221.conv1DPeriodic`,
  `Papers.arxiv_2606_18221.conv2DPeriodic`,
  `Papers.arxiv_2606_18221.coarseLocalNet1D`,
  `Papers.arxiv_2606_18221.coarseLocalNet2D`.
- `Papers.arxiv_2606_18221.interpLinear1D`,
  `Papers.arxiv_2606_18221.interpLinear1D_const`,
  `Papers.arxiv_2606_18221.gridAvg_interpLinear1D`,
  `Papers.arxiv_2606_18221.interpBilinear2D`,
  `Papers.arxiv_2606_18221.interpBilinear2D_const`,
  `Papers.arxiv_2606_18221.gridAvg_interpBilinear2D`.
- `Papers.arxiv_2606_18221.fineStencil1D`,
  `Papers.arxiv_2606_18221.pooledStencil1D`,
  `Papers.arxiv_2606_18221.conv1DPeriodic_avgPool1D_congr`,
  `Papers.arxiv_2606_18221.card_fineStencil1D`,
  `Papers.arxiv_2606_18221.card_pooledStencil1D`,
  `Papers.arxiv_2606_18221.card_fineStencil1D_lt_card_pooledStencil1D`,
  `Papers.arxiv_2606_18221.exists_perturbation_pooledStencil1D`.
- `Papers.arxiv_2606_18221.concatChannels2`,
  `Papers.arxiv_2606_18221.localMultiresOp1D`,
  `Papers.arxiv_2606_18221.localMultiresOp2D`,
  `Papers.arxiv_2606_18221.localBranch1D`,
  `Papers.arxiv_2606_18221.localBranch2D`.

## Source correspondence

- `secs/methods.tex`, Section 3.2 (`\label{subsec:hybrid_backbone}`,
  `\eqref{eq:local_feature}`, `\eqref{eq:local_multiresolution}`,
  `\eqref{eq:coarse_local_network}`, lines 76–121): `avgPool1D`, `avgPool2D`, `conv1DPeriodic`,
  `conv2DPeriodic`, `coarseLocalNet1D`,
  `coarseLocalNet2D`, `interpLinear1D`, `interpBilinear2D`, `fineStencil1D`, `pooledStencil1D`,
  `conv1DPeriodic_avgPool1D_congr`, `card_pooledStencil1D`,
  `card_fineStencil1D_lt_card_pooledStencil1D`, `exists_perturbation_pooledStencil1D`,
  `concatChannels2`, `localMultiresOp1D`, `localMultiresOp2D`, `localBranch1D`, `localBranch2D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

open scoped Matrix

/-! ### 1. Factor-of-2 Average Pooling in 1D and 2D -/

section AveragePooling

/-- Canonical bijection `ZMod M × Fin 2 ≃ ZMod (2 * M)`. -/
def coarseFineEquiv1D (M : ℕ) [NeZero M] : ZMod M × Fin 2 ≃ ZMod (2 * M) where
  toFun p := ((2 * p.1.val + p.2.val : ℕ) : ZMod (2 * M))
  invFun j := (((j.val / 2 : ℕ) : ZMod M), ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    rcases p with ⟨m, δ⟩; have hm : m.val < M := ZMod.val_lt m; have hδ : δ.val < 2 := δ.isLt
    have hval : (((2 * m.val + δ.val : ℕ) : ZMod (2 * M))).val = 2 * m.val + δ.val :=
      ZMod.val_natCast_of_lt (by omega)
    ext1
    · dsimp; rw [hval, show (2 * m.val + δ.val) / 2 = m.val by omega, ZMod.natCast_zmod_val]
    · apply Fin.ext; dsimp; rw [hval]; omega
  right_inv j := by
    have hj : j.val < 2 * M := ZMod.val_lt j
    dsimp; rw [ZMod.val_natCast_of_lt (by omega)]
    rw [show 2 * (j.val / 2) + j.val % 2 = j.val by omega, ZMod.natCast_zmod_val]

@[simp, grind =]
theorem coarseFineEquiv1D_apply {M : ℕ} [NeZero M] (m : ZMod M) (δ : Fin 2) :
    coarseFineEquiv1D M (m, δ) = ((2 * m.val + δ.val : ℕ) : ZMod (2 * M)) := by rfl

/-- Factor-of-2 1D average pooling $\mathcal{P}_\ell$ averaging fine cells $2m$ and $2m + 1$. -/
noncomputable def avgPool1D {M dH : ℕ} (h : ZMod (2 * M) → Fin dH → ℝ) (m : ZMod M) :
    Fin dH → ℝ :=
  (1 / 2 : ℝ) •
    (h ((2 * m.val : ℕ) : ZMod (2 * M)) + h ((2 * m.val + 1 : ℕ) : ZMod (2 * M)))

theorem avgPool1D_def {M dH : ℕ} (h : ZMod (2 * M) → Fin dH → ℝ) (m : ZMod M) :
    avgPool1D h m = (1 / 2 : ℝ) •
      (h ((2 * m.val : ℕ) : ZMod (2 * M)) + h ((2 * m.val + 1 : ℕ) : ZMod (2 * M))) := by rfl

@[simp, grind =]
theorem avgPool1D_apply {M dH : ℕ} (h : ZMod (2 * M) → Fin dH → ℝ) (m : ZMod M) (i : Fin dH) :
    avgPool1D h m i =
      (h ((2 * m.val : ℕ) : ZMod (2 * M)) i + h ((2 * m.val + 1 : ℕ) : ZMod (2 * M)) i) / 2 := by
  rw [avgPool1D_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-- Constant reproduction of 1D factor-of-2 average pooling. -/
@[simp]
theorem avgPool1D_const {M dH : ℕ} (c : Fin dH → ℝ) :
    avgPool1D (fun _ : ZMod (2 * M) ↦ c) = fun _ : ZMod M ↦ c := by
  ext m i; rw [avgPool1D_apply]; ring

/-- Exact spatial-average preservation of `avgPool1D`: `gridAvg (avgPool1D h) = gridAvg h`. -/
@[simp, grind =]
theorem gridAvg_avgPool1D {M dH : ℕ} [NeZero M] (h : ZMod (2 * M) → Fin dH → ℝ) :
    gridAvg (avgPool1D h) = gridAvg h := by
  ext i; rw [gridAvg_apply, gridAvg_apply]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsum : 2 * ∑ m : ZMod M, avgPool1D h m i = ∑ j : ZMod (2 * M), h j i := by
    have h1 : 2 * ∑ m : ZMod M, avgPool1D h m i =
        ∑ p : ZMod M × Fin 2, h (coarseFineEquiv1D M p) i := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [avgPool1D_apply, Fin.sum_univ_two, coarseFineEquiv1D_apply, coarseFineEquiv1D_apply]
      simp only [Fin.val_zero, add_zero, Fin.val_one]; ring
    rw [h1]; exact Fintype.sum_equiv (coarseFineEquiv1D M) _ _ fun _ ↦ rfl
  rw [ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_ofNat, ← hsum]; field_simp [hM]

/-- Factor-of-2 2D average pooling $\mathcal{P}_\ell$ averaging each $2 \times 2$ fine block. -/
noncomputable def avgPool2D {H W dH : ℕ}
    (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) (p : ZMod H × ZMod W) : Fin dH → ℝ :=
  (1 / 4 : ℝ) • ∑ δ : Fin 2 × Fin 2,
    h (((2 * p.1.val + δ.1.val : ℕ) : ZMod (2 * H)),
       ((2 * p.2.val + δ.2.val : ℕ) : ZMod (2 * W)))

theorem avgPool2D_def {H W dH : ℕ}
    (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) (p : ZMod H × ZMod W) :
    avgPool2D h p = (1 / 4 : ℝ) • ∑ δ : Fin 2 × Fin 2,
      h (((2 * p.1.val + δ.1.val : ℕ) : ZMod (2 * H)),
         ((2 * p.2.val + δ.2.val : ℕ) : ZMod (2 * W))) := by rfl

@[simp, grind =]
theorem avgPool2D_apply {H W dH : ℕ}
    (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) (p : ZMod H × ZMod W) (c : Fin dH) :
    avgPool2D h p c =
      (1 / 4 : ℝ) * ∑ δ : Fin 2 × Fin 2,
        h (((2 * p.1.val + δ.1.val : ℕ) : ZMod (2 * H)),
           ((2 * p.2.val + δ.2.val : ℕ) : ZMod (2 * W))) c := by
  rw [avgPool2D_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

/-- Constant reproduction of 2D factor-of-2 average pooling. -/
@[simp]
theorem avgPool2D_const {H W dH : ℕ} (a : Fin dH → ℝ) :
    avgPool2D (fun _ : ZMod (2 * H) × ZMod (2 * W) ↦ a) = fun _ : ZMod H × ZMod W ↦ a := by
  ext p c; rw [avgPool2D_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact spatial-average preservation of `avgPool2D`: `gridAvg (avgPool2D h) = gridAvg h`. -/
@[simp, grind =]
theorem gridAvg_avgPool2D {H W dH : ℕ} [NeZero H] [NeZero W]
    (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) :
    gridAvg (avgPool2D h) = gridAvg h := by
  ext c; rw [gridAvg_apply, gridAvg_apply]
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  have hW : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  have hsum : 4 * ∑ p : ZMod H × ZMod W, avgPool2D h p c =
      ∑ q : ZMod (2 * H) × ZMod (2 * W), h q c := by
    have h1 : 4 * ∑ p : ZMod H × ZMod W, avgPool2D h p c =
        ∑ p : (ZMod H × ZMod W) × (Fin 2 × Fin 2),
          h (coarseFineEquiv1D H (p.1.1, p.2.1), coarseFineEquiv1D W (p.1.2, p.2.2)) c := by
      have hlhs : 4 * ∑ p : ZMod H × ZMod W, avgPool2D h p c =
          ∑ p : ZMod H × ZMod W, ∑ δ : Fin 2 × Fin 2,
            h (coarseFineEquiv1D H (p.1, δ.1), coarseFineEquiv1D W (p.2, δ.2)) c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [avgPool2D_apply, ← mul_assoc, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_mul]; rfl
      rw [hlhs, ← Fintype.sum_prod_type']
    rw [h1]
    let e : (ZMod H × ZMod W) × (Fin 2 × Fin 2) ≃ (ZMod (2 * H) × ZMod (2 * W)) :=
      Equiv.trans (Equiv.prodProdProdComm _ _ _ _)
        (Equiv.prodCongr (coarseFineEquiv1D H) (coarseFineEquiv1D W))
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat]
  rw [← hsum]; field_simp [hH, hW]; ring

end AveragePooling

/-! ### 2. Coarse-Grid Periodic Convolutions and Two-Layer Networks -/

section CoarseConvolutions

/-- Periodic 1D local convolution with kernel radius $r$ (kernel size $2r + 1$) on `ZMod M`. -/
def conv1DPeriodic {M dIn dOut r : ℕ}
    (K : Fin (2 * r + 1) → Matrix (Fin dOut) (Fin dIn) ℝ) (bias : Fin dOut → ℝ)
    (z : ZMod M → Fin dIn → ℝ) (m : ZMod M) : Fin dOut → ℝ :=
  bias + ∑ s : Fin (2 * r + 1), K s *ᵥ z (m + (((s.val : ℤ) - (r : ℤ)) : ZMod M))

theorem conv1DPeriodic_def {M dIn dOut r : ℕ}
    (K : Fin (2 * r + 1) → Matrix (Fin dOut) (Fin dIn) ℝ) (bias : Fin dOut → ℝ)
    (z : ZMod M → Fin dIn → ℝ) (m : ZMod M) :
    conv1DPeriodic K bias z m =
      bias + ∑ s : Fin (2 * r + 1), K s *ᵥ z (m + (((s.val : ℤ) - (r : ℤ)) : ZMod M)) := by rfl

@[simp, grind =]
theorem conv1DPeriodic_apply {M dIn dOut r : ℕ}
    (K : Fin (2 * r + 1) → Matrix (Fin dOut) (Fin dIn) ℝ) (bias : Fin dOut → ℝ)
    (z : ZMod M → Fin dIn → ℝ) (m : ZMod M) (i : Fin dOut) :
    conv1DPeriodic K bias z m i =
      bias i + ∑ s : Fin (2 * r + 1), (K s *ᵥ z (m + (((s.val : ℤ) - (r : ℤ)) : ZMod M))) i := by
  rw [conv1DPeriodic_def, Pi.add_apply, Finset.sum_apply]

/-- Periodic 2D local convolution with kernel radius $r$ on `ZMod H × ZMod W`. -/
def conv2DPeriodic {H W dIn dOut r : ℕ}
    (K : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dOut) (Fin dIn) ℝ) (bias : Fin dOut → ℝ)
    (z : (ZMod H × ZMod W) → Fin dIn → ℝ) (p : ZMod H × ZMod W) : Fin dOut → ℝ :=
  bias + ∑ s₁ : Fin (2 * r + 1), ∑ s₂ : Fin (2 * r + 1),
    K s₁ s₂ *ᵥ z (p.1 + (((s₁.val : ℤ) - (r : ℤ)) : ZMod H),
      p.2 + (((s₂.val : ℤ) - (r : ℤ)) : ZMod W))

theorem conv2DPeriodic_def {H W dIn dOut r : ℕ}
    (K : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dOut) (Fin dIn) ℝ) (bias : Fin dOut → ℝ)
    (z : (ZMod H × ZMod W) → Fin dIn → ℝ) (p : ZMod H × ZMod W) :
    conv2DPeriodic K bias z p = bias + ∑ s₁ : Fin (2 * r + 1), ∑ s₂ : Fin (2 * r + 1),
      K s₁ s₂ *ᵥ z (p.1 + (((s₁.val : ℤ) - (r : ℤ)) : ZMod H),
        p.2 + (((s₂.val : ℤ) - (r : ℤ)) : ZMod W)) := by rfl

@[simp, grind =]
theorem conv2DPeriodic_apply {H W dIn dOut r : ℕ}
    (K : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dOut) (Fin dIn) ℝ) (bias : Fin dOut → ℝ)
    (z : (ZMod H × ZMod W) → Fin dIn → ℝ) (p : ZMod H × ZMod W) (i : Fin dOut) :
    conv2DPeriodic K bias z p i =
      bias i + ∑ s₁ : Fin (2 * r + 1), ∑ s₂ : Fin (2 * r + 1),
        (K s₁ s₂ *ᵥ z (p.1 + (((s₁.val : ℤ) - (r : ℤ)) : ZMod H),
          p.2 + (((s₂.val : ℤ) - (r : ℤ)) : ZMod W))) i := by
  rw [conv2DPeriodic_def, Pi.add_apply, Finset.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; rw [Finset.sum_apply]

/-- Coarse-grid two-layer periodic 1D convolutional network $\mathcal{K}_\ell$. -/
def coarseLocalNet1D {M dH r : ℕ} (σ : ℝ → ℝ)
    (K₁ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (z : ZMod M → Fin dH → ℝ) (m : ZMod M) : Fin dH → ℝ :=
  NeuralNetwork.multidimAct σ
    (conv1DPeriodic K₂ b₂ (fun q ↦ NeuralNetwork.multidimAct σ (conv1DPeriodic K₁ b₁ z q)) m)

theorem coarseLocalNet1D_def {M dH r : ℕ} (σ : ℝ → ℝ)
    (K₁ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (z : ZMod M → Fin dH → ℝ) (m : ZMod M) :
    coarseLocalNet1D σ K₁ b₁ K₂ b₂ z m = NeuralNetwork.multidimAct σ
      (conv1DPeriodic K₂ b₂ (fun q ↦ NeuralNetwork.multidimAct σ (conv1DPeriodic K₁ b₁ z q)) m) :=
  by rfl

@[simp, grind =]
theorem coarseLocalNet1D_apply {M dH r : ℕ} (σ : ℝ → ℝ)
    (K₁ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (z : ZMod M → Fin dH → ℝ) (m : ZMod M) (i : Fin dH) :
    coarseLocalNet1D σ K₁ b₁ K₂ b₂ z m i =
      σ (conv1DPeriodic K₂ b₂
        (fun q ↦ NeuralNetwork.multidimAct σ (conv1DPeriodic K₁ b₁ z q)) m i) := by
  rw [coarseLocalNet1D_def, NeuralNetwork.multidimAct_apply]

/-- Coarse-grid two-layer periodic 2D convolutional network $\mathcal{K}_\ell$. -/
def coarseLocalNet2D {H W dH r : ℕ} (σ : ℝ → ℝ)
    (K₁ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (z : (ZMod H × ZMod W) → Fin dH → ℝ) (p : ZMod H × ZMod W) : Fin dH → ℝ :=
  NeuralNetwork.multidimAct σ
    (conv2DPeriodic K₂ b₂ (fun q ↦ NeuralNetwork.multidimAct σ (conv2DPeriodic K₁ b₁ z q)) p)

theorem coarseLocalNet2D_def {H W dH r : ℕ} (σ : ℝ → ℝ)
    (K₁ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (z : (ZMod H × ZMod W) → Fin dH → ℝ) (p : ZMod H × ZMod W) :
    coarseLocalNet2D σ K₁ b₁ K₂ b₂ z p = NeuralNetwork.multidimAct σ
      (conv2DPeriodic K₂ b₂ (fun q ↦ NeuralNetwork.multidimAct σ (conv2DPeriodic K₁ b₁ z q)) p) :=
  by rfl

@[simp, grind =]
theorem coarseLocalNet2D_apply {H W dH r : ℕ} (σ : ℝ → ℝ)
    (K₁ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (z : (ZMod H × ZMod W) → Fin dH → ℝ) (p : ZMod H × ZMod W) (i : Fin dH) :
    coarseLocalNet2D σ K₁ b₁ K₂ b₂ z p i =
      σ (conv2DPeriodic K₂ b₂
        (fun q ↦ NeuralNetwork.multidimAct σ (conv2DPeriodic K₁ b₁ z q)) p i) := by
  rw [coarseLocalNet2D_def, NeuralNetwork.multidimAct_apply]

end CoarseConvolutions

/-! ### 3. Periodic Linear and Bilinear Upsampling -/

section Upsampling

/-- Periodic 1D linear upsampling operator $\mathcal{I}_\ell$ from `ZMod M` to `ZMod (2 * M)`. -/
noncomputable def interpLinear1D {M dH : ℕ} (z : ZMod M → Fin dH → ℝ)
    (j : ZMod (2 * M)) : Fin dH → ℝ :=
  let m : ZMod M := ((j.val / 2 : ℕ) : ZMod M)
  if j.val % 2 = 0 then z m else (1 / 2 : ℝ) • (z m + z (m + 1))

theorem interpLinear1D_def {M dH : ℕ} (z : ZMod M → Fin dH → ℝ) (j : ZMod (2 * M)) :
    interpLinear1D z j =
      if j.val % 2 = 0 then z ((j.val / 2 : ℕ) : ZMod M)
      else (1 / 2 : ℝ) • (z ((j.val / 2 : ℕ) : ZMod M) + z (((j.val / 2 : ℕ) : ZMod M) + 1)) :=
  by rfl

@[grind =]
theorem interpLinear1D_apply {M dH : ℕ} (z : ZMod M → Fin dH → ℝ) (j : ZMod (2 * M))
    (i : Fin dH) :
    interpLinear1D z j i =
      if j.val % 2 = 0 then z ((j.val / 2 : ℕ) : ZMod M) i
      else (z ((j.val / 2 : ℕ) : ZMod M) i + z (((j.val / 2 : ℕ) : ZMod M) + 1) i) / 2 := by
  rw [interpLinear1D_def]; split_ifs
  · rfl
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

private lemma interpLinear1D_even {M dH : ℕ} [NeZero M] (z : ZMod M → Fin dH → ℝ) (m : ZMod M) :
    interpLinear1D z ((2 * m.val : ℕ) : ZMod (2 * M)) = z m := by
  have hm : m.val < M := ZMod.val_lt m
  rw [interpLinear1D_def, ZMod.val_natCast_of_lt (by omega)]
  simp [show (2 * m.val) % 2 = 0 by omega, show (2 * m.val) / 2 = m.val by omega]

private lemma interpLinear1D_odd {M dH : ℕ} [NeZero M] (z : ZMod M → Fin dH → ℝ) (m : ZMod M) :
    interpLinear1D z ((2 * m.val + 1 : ℕ) : ZMod (2 * M)) = (1 / 2 : ℝ) • (z m + z (m + 1)) := by
  have hm : m.val < M := ZMod.val_lt m
  rw [interpLinear1D_def, ZMod.val_natCast_of_lt (by omega)]
  simp [show (2 * m.val + 1) % 2 = 1 by omega, show (2 * m.val + 1) / 2 = m.val by omega]

/-- Constant reproduction of `interpLinear1D`. -/
@[simp]
theorem interpLinear1D_const {M dH : ℕ} (c : Fin dH → ℝ) :
    interpLinear1D (fun _ : ZMod M ↦ c) = fun _ : ZMod (2 * M) ↦ c := by
  ext j i; rw [interpLinear1D_apply]; split_ifs <;> ring

private lemma sum_interpLinear1D_comp {M dH : ℕ} [NeZero M]
    (z : ZMod M → Fin dH → ℝ) (c : Fin dH) :
    ∑ j : ZMod (2 * M), interpLinear1D z j c = 2 * ∑ m : ZMod M, z m c := by
  rw [← Fintype.sum_equiv (coarseFineEquiv1D M)
    (fun p : ZMod M × Fin 2 ↦ interpLinear1D z (coarseFineEquiv1D M p) c)
    (fun j : ZMod (2 * M) ↦ interpLinear1D z j c) fun _ ↦ rfl, Fintype.sum_prod_type]
  have heach : ∀ m : ZMod M, (∑ δ : Fin 2, interpLinear1D z (coarseFineEquiv1D M (m, δ)) c) =
      z m c + (1 / 2 : ℝ) * (z m c + z (m + 1) c) := fun m ↦ by
    rw [Fin.sum_univ_two, coarseFineEquiv1D_apply, coarseFineEquiv1D_apply]
    simp only [Fin.val_zero, add_zero, Fin.val_one]
    rw [interpLinear1D_even, interpLinear1D_odd, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  simp_rw [heach, Finset.sum_add_distrib]
  have hshift : (∑ m : ZMod M, z (m + 1) c) = ∑ m : ZMod M, z m c :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun m ↦ z m c)
  rw [show (∑ m : ZMod M, (1 / 2 : ℝ) * (z m c + z (m + 1) c)) = ∑ m : ZMod M, z m c by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift]; ring]; ring

/-- Exact spatial-average preservation of `interpLinear1D`:
`gridAvg (interpLinear1D z) = gridAvg z`. -/
@[simp, grind =]
theorem gridAvg_interpLinear1D {M dH : ℕ} [NeZero M] (z : ZMod M → Fin dH → ℝ) :
    gridAvg (interpLinear1D z) = gridAvg z := by
  ext c; rw [gridAvg_apply, gridAvg_apply]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_ofNat, sum_interpLinear1D_comp]; field_simp [hM]

/-- Separable periodic 2D bilinear upsampling operator $\mathcal{I}_\ell$. -/
noncomputable def interpBilinear2D {H W dH : ℕ} (z : (ZMod H × ZMod W) → Fin dH → ℝ)
    (q : ZMod (2 * H) × ZMod (2 * W)) : Fin dH → ℝ :=
  interpLinear1D (fun m₁ : ZMod H ↦ interpLinear1D (fun m₂ : ZMod W ↦ z (m₁, m₂)) q.2) q.1

theorem interpBilinear2D_def {H W dH : ℕ} (z : (ZMod H × ZMod W) → Fin dH → ℝ)
    (q : ZMod (2 * H) × ZMod (2 * W)) : interpBilinear2D z q =
      interpLinear1D (fun m₁ : ZMod H ↦ interpLinear1D (fun m₂ : ZMod W ↦ z (m₁, m₂)) q.2) q.1 :=
  by rfl

@[grind =]
theorem interpBilinear2D_apply {H W dH : ℕ} (z : (ZMod H × ZMod W) → Fin dH → ℝ)
    (q : ZMod (2 * H) × ZMod (2 * W)) (i : Fin dH) :
    interpBilinear2D z q i =
      interpLinear1D (fun m₁ : ZMod H ↦ interpLinear1D (fun m₂ : ZMod W ↦ z (m₁, m₂)) q.2) q.1 i :=
  by rfl

/-- Constant reproduction of `interpBilinear2D`. -/
@[simp]
theorem interpBilinear2D_const {H W dH : ℕ} (c : Fin dH → ℝ) :
    interpBilinear2D (fun _ : ZMod H × ZMod W ↦ c) =
      fun _ : ZMod (2 * H) × ZMod (2 * W) ↦ c := by
  ext q i; rw [interpBilinear2D_def, interpLinear1D_const, interpLinear1D_const]

/-- Exact spatial-average preservation of `interpBilinear2D`:
`gridAvg (interpBilinear2D z) = gridAvg z`. -/
@[simp, grind =]
theorem gridAvg_interpBilinear2D {H W dH : ℕ} [NeZero H] [NeZero W]
    (z : (ZMod H × ZMod W) → Fin dH → ℝ) :
    gridAvg (interpBilinear2D z) = gridAvg z := by
  ext c; rw [gridAvg_apply, gridAvg_apply]
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  have hW : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  have hx : ∀ j₁ : ZMod (2 * H),
      (∑ j₂ : ZMod (2 * W), interpBilinear2D z (j₁, j₂) c) =
        interpLinear1D (fun m₁ : ZMod H ↦ fun _ : Fin 1 ↦
          ∑ j₂ : ZMod (2 * W), interpLinear1D (fun m₂ : ZMod W ↦ z (m₁, m₂)) j₂ c) j₁ 0 := by
    intro j₁; simp only [interpBilinear2D_def, interpLinear1D_def]; split_ifs
    · rfl
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib]
  have hsum : ∑ q : ZMod (2 * H) × ZMod (2 * W), interpBilinear2D z q c =
      4 * ∑ p : ZMod H × ZMod W, z p c := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j₁ : ZMod (2 * H),
        (∑ j₂ : ZMod (2 * W), interpBilinear2D z (j₁, j₂) c) =
          interpLinear1D (fun m₁ : ZMod H ↦ fun _ : Fin 1 ↦
            2 * ∑ m₂ : ZMod W, z (m₁, m₂) c) j₁ 0 := fun j₁ ↦ by
      rw [hx j₁]; congr 1; ext m₁ _; exact sum_interpLinear1D_comp (fun m₂ ↦ z (m₁, m₂)) c
    simp_rw [hinner, sum_interpLinear1D_comp, ← Finset.mul_sum, Fintype.sum_prod_type]; ring
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat]
  rw [hsum]; field_simp [hH, hW]; ring

end Upsampling

/-! ### 4. Receptive-Field Enlargement on Pooled Stencils -/

section ReceptiveField

/-- Fine-grid stencil of a 1D radius-$r$ convolution centered at `j : ZMod (2 * M)`. -/
def fineStencil1D (M r : ℕ) (j : ZMod (2 * M)) : Finset (ZMod (2 * M)) :=
  Finset.univ.image fun s : Fin (2 * r + 1) ↦ j + (((s.val : ℤ) - (r : ℤ)) : ZMod (2 * M))

theorem fineStencil1D_def (M r : ℕ) (j : ZMod (2 * M)) :
    fineStencil1D M r j =
      Finset.univ.image fun s : Fin (2 * r + 1) ↦ j + (((s.val : ℤ) - (r : ℤ)) : ZMod (2 * M)) :=
  by rfl

/-- Fine-grid receptive-field stencil of a radius-$r$ coarse convolution composed with `avgPool1D`
at coarse cell `m : ZMod M`. -/
def pooledStencil1D (M r : ℕ) (m : ZMod M) : Finset (ZMod (2 * M)) :=
  (Finset.univ ×ˢ ({0, 1} : Finset ℤ)).image fun p : Fin (2 * r + 1) × ℤ ↦
    ((2 * (m.val : ℤ) + 2 * ((p.1.val : ℤ) - (r : ℤ)) + p.2 : ℤ) : ZMod (2 * M))

theorem pooledStencil1D_def (M r : ℕ) (m : ZMod M) :
    pooledStencil1D M r m =
      (Finset.univ ×ˢ ({0, 1} : Finset ℤ)).image fun p : Fin (2 * r + 1) × ℤ ↦
        ((2 * (m.val : ℤ) + 2 * ((p.1.val : ℤ) - (r : ℤ)) + p.2 : ℤ) : ZMod (2 * M)) := by rfl

private lemma pooledStencil_cell_eq {M : ℕ} [NeZero M] (m : ZMod M) (k : ℤ) (δ : Fin 2) :
    ((2 * ((m + (k : ZMod M)).val : ℕ) + δ.val : ℕ) : ZMod (2 * M)) =
      ((2 * (m.val : ℤ) + 2 * k + (δ.val : ℤ) : ℤ) : ZMod (2 * M)) := by
  have hmod : (((m.val : ℤ) + k : ℤ) : ZMod M) = m + (k : ZMod M) := by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hcast : ((((m + (k : ZMod M)).val : ℕ) : ℤ) : ZMod M) = ((m.val : ℤ) + k : ℤ) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hmod]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp hcast
  have h2 : ((2 * M : ℕ) : ℤ) ∣ ((2 * ((m + (k : ZMod M)).val : ℕ) + δ.val : ℕ) : ℤ) -
      (2 * (m.val : ℤ) + 2 * k + (δ.val : ℤ)) := by refine ⟨-q, ?_⟩; push_cast; linarith
  have hZ := ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * M)).mpr h2).symm
  rwa [Int.cast_natCast] at hZ

/-- Receptive-field locality theorem: `(conv1DPeriodic K bias (avgPool1D h)) m` depends solely on
the values of `h` on `pooledStencil1D M r m`. -/
theorem conv1DPeriodic_avgPool1D_congr {M dH r : ℕ} [NeZero M]
    (K : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (bias : Fin dH → ℝ)
    {h₁ h₂ : ZMod (2 * M) → Fin dH → ℝ} (m : ZMod M)
    (hagree : ∀ x ∈ pooledStencil1D M r m, h₁ x = h₂ x) :
    conv1DPeriodic K bias (avgPool1D h₁) m = conv1DPeriodic K bias (avgPool1D h₂) m := by
  ext i; rw [conv1DPeriodic_apply, conv1DPeriodic_apply]; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpool : avgPool1D h₁ (m + (((s.val : ℤ) - (r : ℤ)) : ZMod M)) =
      avgPool1D h₂ (m + (((s.val : ℤ) - (r : ℤ)) : ZMod M)) := by
    ext c; rw [avgPool1D_apply, avgPool1D_apply]
    have hx0 : ((2 * (m + (((s.val : ℤ) - (r : ℤ)) : ZMod M)).val : ℕ) : ZMod (2 * M)) ∈
        pooledStencil1D M r m := by
      rw [pooledStencil1D_def]
      refine Finset.mem_image.mpr
        ⟨(s, (0 : ℤ)), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
      simpa using (pooledStencil_cell_eq (M := M) m ((s.val : ℤ) - (r : ℤ)) 0).symm
    have hx1 : ((2 * (m + (((s.val : ℤ) - (r : ℤ)) : ZMod M)).val + 1 : ℕ) : ZMod (2 * M)) ∈
        pooledStencil1D M r m := by
      rw [pooledStencil1D_def]
      refine Finset.mem_image.mpr ⟨(s, (1 : ℤ)), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, ?_⟩
      simpa using (pooledStencil_cell_eq (M := M) m ((s.val : ℤ) - (r : ℤ)) 1).symm
    rw [hagree _ hx0, hagree _ hx1]
  rw [hpool]

/-- Cardinality bound on the fine-grid stencil: `(fineStencil1D M r j).card ≤ 2 * r + 1`. -/
theorem card_fineStencil1D (M r : ℕ) (j : ZMod (2 * M)) :
    (fineStencil1D M r j).card ≤ 2 * r + 1 := by
  rw [fineStencil1D_def]; exact (Finset.card_image_le).trans (by simp)

/-- Exact receptive-field size of `pooledStencil1D`: when $2r + 1 \le M$, `pooledStencil1D M r m`
has cardinality $4r + 2$. -/
theorem card_pooledStencil1D {M r : ℕ} (hmr : 2 * r + 1 ≤ M) (m : ZMod M) :
    (pooledStencil1D M r m).card = 4 * r + 2 := by
  rw [pooledStencil1D_def, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
      show ({0, 1} : Finset ℤ).card = 2 by decide]
    omega
  · rintro ⟨s₁, δ₁⟩ h₁ ⟨s₂, δ₂⟩ h₂ heq
    have hδ₁ : δ₁ = 0 ∨ δ₁ = 1 := by simpa using (Finset.mem_product.mp h₁).2
    have hδ₂ : δ₂ = 0 ∨ δ₂ = 1 := by simpa using (Finset.mem_product.mp h₂).2
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * M)).mp heq
    have hdiff_eq : (2 : ℤ) * ((s₂.val : ℤ) - (s₁.val : ℤ)) + (δ₂ - δ₁) =
        ((2 * M : ℕ) : ℤ) * q := by linarith
    have hparity : (2 : ℤ) ∣ δ₂ - δ₁ :=
      ⟨(M : ℤ) * q - ((s₂.val : ℤ) - (s₁.val : ℤ)), by push_cast at hdiff_eq; linarith⟩
    have hδ : δ₁ = δ₂ := by rcases hδ₁ with rfl | rfl <;> rcases hδ₂ with rfl | rfl <;> omega
    subst hδ
    have hs1 : (s₁.val : ℤ) < 2 * (r : ℤ) + 1 := by exact_mod_cast s₁.isLt
    have hs2 : (s₂.val : ℤ) < 2 * (r : ℤ) + 1 := by exact_mod_cast s₂.isLt
    have hM : (2 * (r : ℤ) + 1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hmr
    have hs_sub : (s₂.val : ℤ) - (s₁.val : ℤ) = (M : ℤ) * q := by push_cast at hdiff_eq; linarith
    have hs_eq : (s₁.val : ℤ) = (s₂.val : ℤ) := by
      rcases eq_or_ne q 0 with rfl | hq0
      · linarith
      · have habs : |(s₂.val : ℤ) - (s₁.val : ℤ)| < (M : ℤ) := by
          rw [abs_lt]; constructor <;> linarith
        have hmul : (M : ℤ) ≤ |(M : ℤ) * q| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          nlinarith [Int.one_le_abs hq0]
        rw [hs_sub] at habs; linarith
    have hs_fin : s₁ = s₂ := Fin.ext (by exact_mod_cast hs_eq)
    subst hs_fin; rfl

/-- Strict receptive-field enlargement: when $2r + 1 \le M$, the pooled coarse convolution stencil
has strictly more fine cells ($4r + 2$) than the fine-grid stencil ($2r + 1$). -/
theorem card_fineStencil1D_lt_card_pooledStencil1D {M r : ℕ} (hmr : 2 * r + 1 ≤ M)
    (j : ZMod (2 * M)) (m : ZMod M) :
    (fineStencil1D M r j).card < (pooledStencil1D M r m).card := by
  have hle := card_fineStencil1D M r j
  have heq := card_pooledStencil1D hmr m
  omega

/-- Non-degeneracy witness for receptive-field enlargement: when $0 < d_h$, perturbing `h` at any
cell $x \in \mathrm{pooledStencil1D}\,M\,r\,0$ strictly changes
`(conv1DPeriodic K 0 (avgPool1D h)) 0` for the all-ones kernel. -/
theorem exists_perturbation_pooledStencil1D {M dH r : ℕ} [NeZero M] (hdH : 0 < dH)
    (x : ZMod (2 * M)) (hx : x ∈ pooledStencil1D M r 0) :
    let K : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ := fun _ _ _ ↦ 1
    let h₁ : ZMod (2 * M) → Fin dH → ℝ := fun y _ ↦ if y = x then 1 else 0
    conv1DPeriodic K 0 (avgPool1D h₁) 0 ⟨0, hdH⟩ ≠
      conv1DPeriodic K 0 (avgPool1D (0 : ZMod (2 * M) → Fin dH → ℝ)) 0 ⟨0, hdH⟩ := by
  intro K h₁
  have hzero : conv1DPeriodic K 0 (avgPool1D (0 : ZMod (2 * M) → Fin dH → ℝ)) 0 ⟨0, hdH⟩ = 0 := by
    rw [conv1DPeriodic_apply, Pi.zero_apply, zero_add]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [avgPool1D_apply]
  rw [hzero]
  have hpos : 0 < conv1DPeriodic K 0 (avgPool1D h₁) 0 ⟨0, hdH⟩ := by
    rw [conv1DPeriodic_apply, Pi.zero_apply, zero_add]
    rw [pooledStencil1D_def] at hx
    obtain ⟨⟨s₀, δ₀⟩, hp₀, hxeq⟩ := Finset.mem_image.mp hx
    have hδ₀ : δ₀ = 0 ∨ δ₀ = 1 := by simpa using (Finset.mem_product.mp hp₀).2
    have hcell_nn : ∀ (s : Fin (2 * r + 1)) (c : Fin dH),
        0 ≤ avgPool1D h₁ (0 + (((s.val : ℤ) - (r : ℤ)) : ZMod M)) c := fun s c ↦ by
      rw [avgPool1D_apply]
      have hh : ∀ y : ZMod (2 * M), 0 ≤ h₁ y c := fun y ↦ by dsimp [h₁]; split_ifs <;> norm_num
      linarith [hh ((2 * (0 + (((s.val : ℤ) - (r : ℤ)) : ZMod M)).val : ℕ) : ZMod (2 * M)),
        hh ((2 * (0 + (((s.val : ℤ) - (r : ℤ)) : ZMod M)).val + 1 : ℕ) : ZMod (2 * M))]
    have hs₀_pos : 0 < (K s₀ *ᵥ avgPool1D h₁ (0 + (((s₀.val : ℤ) - (r : ℤ)) : ZMod M)))
        ⟨0, hdH⟩ := by
      rw [Matrix.mulVec, dotProduct]
      have h0_pos : 0 < K s₀ ⟨0, hdH⟩ ⟨0, hdH⟩ *
          avgPool1D h₁ (0 + (((s₀.val : ℤ) - (r : ℤ)) : ZMod M)) ⟨0, hdH⟩ := by
        rw [show K s₀ ⟨0, hdH⟩ ⟨0, hdH⟩ = 1 from rfl, one_mul, avgPool1D_apply]
        have hxcell : ((2 * (0 + (((s₀.val : ℤ) - (r : ℤ)) : ZMod M)).val : ℕ) :
              ZMod (2 * M)) = x ∨
            ((2 * (0 + (((s₀.val : ℤ) - (r : ℤ)) : ZMod M)).val + 1 : ℕ) :
              ZMod (2 * M)) = x := by
          rcases hδ₀ with rfl | rfl
          · left; rw [← hxeq]
            simpa only [Fin.val_zero, add_zero, ZMod.val_zero, Nat.cast_zero, mul_zero,
              zero_add, Int.cast_sub, Int.cast_natCast] using
              pooledStencil_cell_eq (M := M) (0 : ZMod M) ((s₀.val : ℤ) - (r : ℤ)) 0
          · right; rw [← hxeq]
            simpa only [Fin.val_one, Nat.cast_one, ZMod.val_zero, Nat.cast_zero, mul_zero,
              zero_add, Int.cast_sub, Int.cast_natCast] using
              pooledStencil_cell_eq (M := M) (0 : ZMod M) ((s₀.val : ℤ) - (r : ℤ)) 1
        have hpos_of : ∀ (a b : ZMod (2 * M)), a = x ∨ b = x → 0 < h₁ a ⟨0, hdH⟩ + h₁ b ⟨0, hdH⟩ :=
          fun a b hab ↦ by
            have ha : 0 ≤ h₁ a ⟨0, hdH⟩ := by dsimp [h₁]; split_ifs <;> norm_num
            have hb : 0 ≤ h₁ b ⟨0, hdH⟩ := by dsimp [h₁]; split_ifs <;> norm_num
            rcases hab with rfl | rfl
            · rw [show h₁ a ⟨0, hdH⟩ = 1 by simp [h₁]]; linarith
            · rw [show h₁ b ⟨0, hdH⟩ = 1 by simp [h₁]]; linarith
        have := hpos_of _ _ hxcell; linarith
      exact Finset.sum_pos' (fun c _ ↦ mul_nonneg zero_le_one (hcell_nn s₀ c))
        ⟨⟨0, hdH⟩, Finset.mem_univ _, h0_pos⟩
    exact Finset.sum_pos' (fun s _ ↦ by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun c _ ↦ mul_nonneg zero_le_one (hcell_nn s c))
      ⟨s₀, Finset.mem_univ _, hs₀_pos⟩
  exact hpos.ne'

end ReceptiveField

/-! ### 5. Multiresolution Channel Fusion and Local Branches -/

section LocalBranches

/-- Two-way channel concatenation `[u, v] ∈ ℝ^{d₁ + d₂}` at a grid cell. -/
def concatChannels2 {d₁ d₂ : ℕ} (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) : Fin (d₁ + d₂) → ℝ :=
  Fin.append u v

theorem concatChannels2_def {d₁ d₂ : ℕ} (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) :
    concatChannels2 u v = Fin.append u v := by rfl

@[simp, grind =]
theorem concatChannels2_castAdd {d₁ d₂ : ℕ} (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) (i : Fin d₁) :
    concatChannels2 u v (Fin.castAdd d₂ i) = u i := by rw [concatChannels2_def, Fin.append_left]

@[simp, grind =]
theorem concatChannels2_natAdd {d₁ d₂ : ℕ} (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) (j : Fin d₂) :
    concatChannels2 u v (Fin.natAdd d₁ j) = v j := by rw [concatChannels2_def, Fin.append_right]

/-- Local multiresolution operator $\mathcal{C}_\ell(h)$ in 1D. -/
def localMultiresOp1D {M dH : ℕ} (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (poolOp : (ZMod (2 * M) → Fin dH → ℝ) → (ZMod M → Fin dH → ℝ))
    (coarseOp : (ZMod M → Fin dH → ℝ) → (ZMod M → Fin dH → ℝ))
    (interpOp : (ZMod M → Fin dH → ℝ) → (ZMod (2 * M) → Fin dH → ℝ))
    (h : ZMod (2 * M) → Fin dH → ℝ) (j : ZMod (2 * M)) : Fin dH → ℝ :=
  Wc *ᵥ concatChannels2 (h j) (interpOp (coarseOp (poolOp h)) j)

theorem localMultiresOp1D_def {M dH : ℕ} (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (poolOp : (ZMod (2 * M) → Fin dH → ℝ) → (ZMod M → Fin dH → ℝ))
    (coarseOp : (ZMod M → Fin dH → ℝ) → (ZMod M → Fin dH → ℝ))
    (interpOp : (ZMod M → Fin dH → ℝ) → (ZMod (2 * M) → Fin dH → ℝ))
    (h : ZMod (2 * M) → Fin dH → ℝ) (j : ZMod (2 * M)) :
    localMultiresOp1D Wc poolOp coarseOp interpOp h j =
      Wc *ᵥ concatChannels2 (h j) (interpOp (coarseOp (poolOp h)) j) := by rfl

@[simp, grind =]
theorem localMultiresOp1D_apply {M dH : ℕ} (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (poolOp : (ZMod (2 * M) → Fin dH → ℝ) → (ZMod M → Fin dH → ℝ))
    (coarseOp : (ZMod M → Fin dH → ℝ) → (ZMod M → Fin dH → ℝ))
    (interpOp : (ZMod M → Fin dH → ℝ) → (ZMod (2 * M) → Fin dH → ℝ))
    (h : ZMod (2 * M) → Fin dH → ℝ) (j : ZMod (2 * M)) (i : Fin dH) :
    localMultiresOp1D Wc poolOp coarseOp interpOp h j i =
      (Wc *ᵥ concatChannels2 (h j) (interpOp (coarseOp (poolOp h)) j)) i := by rfl

/-- Local multiresolution operator $\mathcal{C}_\ell(h)$ in 2D. -/
def localMultiresOp2D {H W dH : ℕ} (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (poolOp : ((ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) → ((ZMod H × ZMod W) → Fin dH → ℝ))
    (coarseOp : ((ZMod H × ZMod W) → Fin dH → ℝ) → ((ZMod H × ZMod W) → Fin dH → ℝ))
    (interpOp : ((ZMod H × ZMod W) → Fin dH → ℝ) → ((ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ))
    (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) (p : ZMod (2 * H) × ZMod (2 * W)) :
    Fin dH → ℝ :=
  Wc *ᵥ concatChannels2 (h p) (interpOp (coarseOp (poolOp h)) p)

theorem localMultiresOp2D_def {H W dH : ℕ} (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (poolOp : ((ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) → ((ZMod H × ZMod W) → Fin dH → ℝ))
    (coarseOp : ((ZMod H × ZMod W) → Fin dH → ℝ) → ((ZMod H × ZMod W) → Fin dH → ℝ))
    (interpOp : ((ZMod H × ZMod W) → Fin dH → ℝ) → ((ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ))
    (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) (p : ZMod (2 * H) × ZMod (2 * W)) :
    localMultiresOp2D Wc poolOp coarseOp interpOp h p =
      Wc *ᵥ concatChannels2 (h p) (interpOp (coarseOp (poolOp h)) p) := by rfl

@[simp, grind =]
theorem localMultiresOp2D_apply {H W dH : ℕ} (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (poolOp : ((ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) → ((ZMod H × ZMod W) → Fin dH → ℝ))
    (coarseOp : ((ZMod H × ZMod W) → Fin dH → ℝ) → ((ZMod H × ZMod W) → Fin dH → ℝ))
    (interpOp : ((ZMod H × ZMod W) → Fin dH → ℝ) → ((ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ))
    (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) (p : ZMod (2 * H) × ZMod (2 * W))
    (i : Fin dH) :
    localMultiresOp2D Wc poolOp coarseOp interpOp h p i =
      (Wc *ᵥ concatChannels2 (h p) (interpOp (coarseOp (poolOp h)) p)) i := by rfl

/-- One-dimensional local multiresolution branch $\mathbf{l}(j) = \sigma(\mathcal{C}_\ell(h)(j))$.
-/
noncomputable def localBranch1D {M dH r : ℕ} (σ : ℝ → ℝ)
    (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (K₁ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (h : ZMod (2 * M) → Fin dH → ℝ) (j : ZMod (2 * M)) : Fin dH → ℝ :=
  NeuralNetwork.multidimAct σ
    (localMultiresOp1D Wc avgPool1D (coarseLocalNet1D σ K₁ b₁ K₂ b₂) interpLinear1D h j)

theorem localBranch1D_def {M dH r : ℕ} (σ : ℝ → ℝ)
    (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (K₁ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (h : ZMod (2 * M) → Fin dH → ℝ) (j : ZMod (2 * M)) :
    localBranch1D σ Wc K₁ b₁ K₂ b₂ h j = NeuralNetwork.multidimAct σ
      (localMultiresOp1D Wc avgPool1D (coarseLocalNet1D σ K₁ b₁ K₂ b₂) interpLinear1D h j) := by
  rfl

@[simp, grind =]
theorem localBranch1D_apply {M dH r : ℕ} (σ : ℝ → ℝ)
    (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (K₁ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (h : ZMod (2 * M) → Fin dH → ℝ) (j : ZMod (2 * M)) (i : Fin dH) :
    localBranch1D σ Wc K₁ b₁ K₂ b₂ h j i =
      σ ((Wc *ᵥ concatChannels2 (h j)
        (interpLinear1D (coarseLocalNet1D σ K₁ b₁ K₂ b₂ (avgPool1D h)) j)) i) := by
  rw [localBranch1D_def, NeuralNetwork.multidimAct_apply, localMultiresOp1D_apply]

/-- Two-dimensional local multiresolution branch $\mathbf{l}(p) = \sigma(\mathcal{C}_\ell(h)(p))$.
-/
noncomputable def localBranch2D {H W dH r : ℕ} (σ : ℝ → ℝ)
    (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (K₁ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) (p : ZMod (2 * H) × ZMod (2 * W)) :
    Fin dH → ℝ :=
  NeuralNetwork.multidimAct σ
    (localMultiresOp2D Wc avgPool2D (coarseLocalNet2D σ K₁ b₁ K₂ b₂) interpBilinear2D h p)

theorem localBranch2D_def {H W dH r : ℕ} (σ : ℝ → ℝ)
    (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (K₁ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) (p : ZMod (2 * H) × ZMod (2 * W)) :
    localBranch2D σ Wc K₁ b₁ K₂ b₂ h p = NeuralNetwork.multidimAct σ
      (localMultiresOp2D Wc avgPool2D (coarseLocalNet2D σ K₁ b₁ K₂ b₂) interpBilinear2D h p) := by
  rfl

@[simp, grind =]
theorem localBranch2D_apply {H W dH r : ℕ} (σ : ℝ → ℝ)
    (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
    (K₁ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₁ : Fin dH → ℝ)
    (K₂ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ) (b₂ : Fin dH → ℝ)
    (h : (ZMod (2 * H) × ZMod (2 * W)) → Fin dH → ℝ) (p : ZMod (2 * H) × ZMod (2 * W))
    (i : Fin dH) :
    localBranch2D σ Wc K₁ b₁ K₂ b₂ h p i =
      σ ((Wc *ᵥ concatChannels2 (h p)
        (interpBilinear2D (coarseLocalNet2D σ K₁ b₁ K₂ b₂ (avgPool2D h)) p)) i) := by
  rw [localBranch2D_def, NeuralNetwork.multidimAct_apply, localMultiresOp2D_apply]

end LocalBranches

end Papers.arxiv_2606_18221
