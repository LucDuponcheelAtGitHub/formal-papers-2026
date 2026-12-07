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

public import Papers.arxiv_2606_18221.OutflowPadding
public import Papers.arxiv_2606_18221.Architecture
public import Papers.arxiv_2606_18221.EulerBenchmarks

/-!
# Non-Periodic Multiresolution Branch, Outflow LGNO Layers, and 2D Euler Rollouts

Mathematical formalization of raw spatial coordinate augmentation for non-periodic domains
(Appendix B.1), the outflow multiresolution local branch and coupled global-local 2D outflow LGNO
operator (Sections 3.2–3.3), and the positivity-preserving primitive-variable 2D compressible Euler
rollout on quadrant shock benchmarks `S1`–`S4` (Section 4.7, Appendix A, and Appendix B.3.6) of Hao
Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global Neural Operator for Hyperbolic Conservation
Laws* (`arXiv:2606.18221v2`), verified under standard Lean axioms:

1. **Cell-centered raw spatial coordinates**: `gridCellCenter2D` with strict `(0, 1)` bounds and
   `appendRawCoords2D` appending raw `(x, y)` coordinates on `Fin (2 * H) × Fin (2 * W)`.
2. **Outflow multiresolution local branch**: `avgPoolOutflow2D`, `upsample1D`, `upsampleOutflow2D`
   (linearity, constant reproduction, interior bilinear exactness, and `gridAvg` preservation),
   `activateFeatureMap4D`, `outflowCoarseNet2D`, `outflowMultiresOp2D`, and `outflowLocalBranch2D`.
3. **Padded non-periodic spectral branch & coupled 2D outflow LGNO operator**:
   `zeroPadSpectral2D`, `paddedSpectralConv2D`, `paddedSpectralBranch2D` (padding the spatial
   feature map before `ZMod.dft2D` per Section 3.2), `outflowLGNOLayer2D`, and multi-layer
   `outflowLGNOIncrement2D`.
4. **Positivity-preserving 2D Euler outflow rollout**: `outflowRawUpdate2D`, `outflowEulerStep2D`,
   multi-step positivity, non-degenerate 4-layer width-64 kernel-7 ($g_w = 3$) positively padded
   ($\mathrm{pad}_H = \mathrm{pad}_W = 16$) benchmark operator `outflowLGNOIncrement256`,
   `discreteQuadrantShock2D`, and `S1`–`S4` rollout admissibility.

## Main declarations

- `Papers.arxiv_2606_18221.Outflow`: `gridCellCenter2D`, `gridCellCenter2D_mem_Ioo`,
  `appendRawCoords2D`, `avgPoolOutflow2D`, `gridAvg_avgPoolOutflow2D`, `upsample1D`,
  `upsampleOutflow2D`, `upsampleOutflow2D_bilinear_interior`, `gridAvg_upsampleOutflow2D`,
  `activateFeatureMap4D`, `outflowCoarseNet2D`, `outflowMultiresOp2D`, `outflowLocalBranch2D`,
  `outflowLocalBranch2D_const_of_preservesConst`, `zeroPadSpectral2D`, `paddedSpectralConv2D`,
  `paddedSpectralBranch2D`, `outflowLGNOLayer2D`, `outflowLGNOIncrement2D`, `outflowRawUpdate2D`,
  `outflowEulerStep2D`, `isPhysical_outflowEulerStep2D`, `isPhysical_iterate_outflowEulerStep2D`,
  `lt_iterate_outflowEulerStep2D_of_one_le`, `outflowLGNOIncrement256`,
  `outflowLGNOIncrement256_pos_zero`, `outflowLGNOIncrement256_ne_zero`, `discreteQuadrantShock2D`,
  `outflowLGNOIncrement256_shockTestS1_ne_zero`,
  `isPhysical_rollout_benchmark256_shockTestS1`–`S4`.

## Source correspondence

- `secs/methods.tex`, Sections 3.2–3.3 (lines 79–292).
- `secs/results.tex`, Section 4.7 (lines 553–559).
- `secs/appendix.tex`, Appendix A, B.1, and B.3.6 (lines 84–504).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221
namespace Outflow

open scoped Matrix

/-! ### 1. Cell-Centered Raw Spatial Coordinates for Non-Periodic Domains -/
section RawCoordinates
/-- Cell-centered coordinate $((i + 1/2)/(2H),\, (j + 1/2)/(2W))$ on a $2H \times 2W$ grid. -/
noncomputable def gridCellCenter2D {H W : ℕ} (p : Fin (2 * H) × Fin (2 * W)) : Fin 2 → ℝ :=
  ![((p.1.val : ℝ) + 1 / 2) / (2 * (H : ℝ)), ((p.2.val : ℝ) + 1 / 2) / (2 * (W : ℝ))]
theorem gridCellCenter2D_def {H W : ℕ} (p : Fin (2 * H) × Fin (2 * W)) : gridCellCenter2D p =
    ![((p.1.val : ℝ) + 1 / 2) / (2 * (H : ℝ)), ((p.2.val : ℝ) + 1 / 2) / (2 * (W : ℝ))] := by rfl
@[simp, grind =] theorem gridCellCenter2D_zero {H W : ℕ} (p : Fin (2 * H) × Fin (2 * W)) :
    gridCellCenter2D p 0 = ((p.1.val : ℝ) + 1 / 2) / (2 * (H : ℝ)) := by rfl
@[simp, grind =] theorem gridCellCenter2D_one {H W : ℕ} (p : Fin (2 * H) × Fin (2 * W)) :
    gridCellCenter2D p 1 = ((p.2.val : ℝ) + 1 / 2) / (2 * (W : ℝ)) := by rfl
/-- Strict positivity of `gridCellCenter2D p 0` when `0 < H`. -/
theorem gridCellCenter2D_zero_pos {H W : ℕ} (hH : 0 < H) (p : Fin (2 * H) × Fin (2 * W)) :
    0 < gridCellCenter2D p 0 := by rw [gridCellCenter2D_zero]; positivity
/-- Strict upper bound `gridCellCenter2D p 0 < 1` when `0 < H`. -/
theorem gridCellCenter2D_zero_lt_one {H W : ℕ} (hH : 0 < H) (p : Fin (2 * H) × Fin (2 * W)) :
    gridCellCenter2D p 0 < 1 := by
  rw [gridCellCenter2D_zero]; refine (div_lt_one (by positivity)).mpr ?_
  linarith [show (p.1.val : ℝ) + 1 ≤ 2 * (H : ℝ) by exact_mod_cast Nat.succ_le_of_lt p.1.isLt]
/-- Strict positivity of `gridCellCenter2D p 1` when `0 < W`. -/
theorem gridCellCenter2D_one_pos {H W : ℕ} (hW : 0 < W) (p : Fin (2 * H) × Fin (2 * W)) :
    0 < gridCellCenter2D p 1 := by rw [gridCellCenter2D_one]; positivity
/-- Strict upper bound `gridCellCenter2D p 1 < 1` when `0 < W`. -/
theorem gridCellCenter2D_one_lt_one {H W : ℕ} (hW : 0 < W) (p : Fin (2 * H) × Fin (2 * W)) :
    gridCellCenter2D p 1 < 1 := by
  rw [gridCellCenter2D_one]; refine (div_lt_one (by positivity)).mpr ?_
  linarith [show (p.2.val : ℝ) + 1 ≤ 2 * (W : ℝ) by exact_mod_cast Nat.succ_le_of_lt p.2.isLt]
/-- Every coordinate of `gridCellCenter2D p` lies strictly in `(0, 1)` when `0 < H` and `0 < W`. -/
theorem gridCellCenter2D_mem_Ioo {H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (p : Fin (2 * H) × Fin (2 * W)) (s : Fin 2) : gridCellCenter2D p s ∈ Set.Ioo 0 1 := by
  fin_cases s <;>
    [exact ⟨gridCellCenter2D_zero_pos hH p, gridCellCenter2D_zero_lt_one hH p⟩;
     exact ⟨gridCellCenter2D_one_pos hW p, gridCellCenter2D_one_lt_one hW p⟩]
/-- Appends raw cell-center spatial coordinates $(x_i, y_j)$ to `u p : Fin d → ℝ`. -/
noncomputable def appendRawCoords2D {H W d : ℕ}
    (u : (Fin (2 * H) × Fin (2 * W)) → Fin d → ℝ) (p : Fin (2 * H) × Fin (2 * W)) :
    Fin (d + 2) → ℝ := Fin.append (u p) (gridCellCenter2D p)
theorem appendRawCoords2D_def {H W d : ℕ} (u : (Fin (2 * H) × Fin (2 * W)) → Fin d → ℝ)
    (p : Fin (2 * H) × Fin (2 * W)) :
    appendRawCoords2D u p = Fin.append (u p) (gridCellCenter2D p) := by rfl
@[simp, grind =] theorem appendRawCoords2D_castAdd {H W d : ℕ}
    (u : (Fin (2 * H) × Fin (2 * W)) → Fin d → ℝ) (p : Fin (2 * H) × Fin (2 * W)) (c : Fin d) :
    appendRawCoords2D u p (Fin.castAdd 2 c) = u p c := by
  rw [appendRawCoords2D_def, Fin.append_left]
@[simp, grind =] theorem appendRawCoords2D_natAdd {H W d : ℕ}
    (u : (Fin (2 * H) × Fin (2 * W)) → Fin d → ℝ) (p : Fin (2 * H) × Fin (2 * W)) (s : Fin 2) :
    appendRawCoords2D u p (Fin.natAdd d s) = gridCellCenter2D p s := by
  rw [appendRawCoords2D_def, Fin.append_right]
/-- Horizontal raw coordinate channel `d` of `appendRawCoords2D`. -/
theorem appendRawCoords2D_coord_x {H W d : ℕ}
    (u : (Fin (2 * H) × Fin (2 * W)) → Fin d → ℝ) (p : Fin (2 * H) × Fin (2 * W)) :
    appendRawCoords2D u p (Fin.natAdd d 0) = ((p.1.val : ℝ) + 1 / 2) / (2 * (H : ℝ)) := by simp
/-- Vertical raw coordinate channel `d + 1` of `appendRawCoords2D`. -/
theorem appendRawCoords2D_coord_y {H W d : ℕ}
    (u : (Fin (2 * H) × Fin (2 * W)) → Fin d → ℝ) (p : Fin (2 * H) × Fin (2 * W)) :
    appendRawCoords2D u p (Fin.natAdd d 1) = ((p.2.val : ℝ) + 1 / 2) / (2 * (W : ℝ)) := by simp
end RawCoordinates

/-! ### 2. Non-Periodic Pooling, Clamped Bilinear Upsampling, and Outflow Local Branch -/

section PoolingAndUpsampling
private def finTwoMulEquiv (n : ℕ) : (Fin n × Fin 2) ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv p := by ext <;> dsimp only <;> omega
  right_inv k := by ext; dsimp only; omega
private lemma sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℝ) :
    (∑ k : Fin (2 * n), f k) =
      ∑ i : Fin n, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  rw [← Equiv.sum_comp (finTwoMulEquiv n) f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.sum_univ_two]; rfl
variable {B dH H W : ℕ}

/-- Non-periodic factor-of-2 2D cell-average pooling $\mathcal{P}_\ell$ on `FeatureMap4D`. -/
noncomputable def avgPoolOutflow2D (h : FeatureMap4D B dH (2 * H) (2 * W)) :
    FeatureMap4D B dH H W := fun b ch i j ↦ (4 : ℝ)⁻¹ *
  (h b ch ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
    h b ch ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ +
    h b ch ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ +
    h b ch ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩)
theorem avgPoolOutflow2D_def (h : FeatureMap4D B dH (2 * H) (2 * W)) :
    avgPoolOutflow2D h = fun b ch i j ↦ (4 : ℝ)⁻¹ *
      (h b ch ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
        h b ch ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ +
        h b ch ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ +
        h b ch ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩) := by rfl
@[simp, grind =] theorem avgPoolOutflow2D_apply (h : FeatureMap4D B dH (2 * H) (2 * W))
    (b : Fin B) (ch : Fin dH) (i : Fin H) (j : Fin W) : avgPoolOutflow2D h b ch i j = (4 : ℝ)⁻¹ *
      (h b ch ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
        h b ch ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ +
        h b ch ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ +
        h b ch ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩) := by rfl
/-- Linearity of `avgPoolOutflow2D`. -/
theorem avgPoolOutflow2D_linear (r₁ r₂ : ℝ) (h₁ h₂ : FeatureMap4D B dH (2 * H) (2 * W)) :
    avgPoolOutflow2D (r₁ • h₁ + r₂ • h₂) = r₁ • avgPoolOutflow2D h₁ + r₂ • avgPoolOutflow2D h₂ := by
  ext b ch i j; simp only [avgPoolOutflow2D_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Exact constant-state reproduction by `avgPoolOutflow2D`. -/
theorem avgPoolOutflow2D_const (v : Fin B → Fin dH → ℝ) :
    avgPoolOutflow2D (H := H) (W := W) (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch := by
  ext b ch i j; rw [avgPoolOutflow2D_apply]; ring
/-- Exact discrete cell-sum identity for `avgPoolOutflow2D`. -/
theorem four_mul_sum_avgPoolOutflow2D (h : FeatureMap4D B dH (2 * H) (2 * W))
    (b : Fin B) (ch : Fin dH) :
    4 * (∑ i : Fin H, ∑ j : Fin W, avgPoolOutflow2D h b ch i j) =
      ∑ i : Fin (2 * H), ∑ j : Fin (2 * W), h b ch i j := by
  rw [sum_fin_two_mul]; simp_rw [sum_fin_two_mul, Finset.mul_sum, avgPoolOutflow2D_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
/-- `avgPoolOutflow2D` preserves `gridAvg` for nonempty grids (`[NeZero H]`, `[NeZero W]`). -/
theorem gridAvg_avgPoolOutflow2D [NeZero H] [NeZero W]
    (h : FeatureMap4D B dH (2 * H) (2 * W)) (b : Fin B) :
    gridAvg (fun p : Fin H × Fin W ↦ fun ch ↦ avgPoolOutflow2D h b ch p.1 p.2) =
      gridAvg (fun p : Fin (2 * H) × Fin (2 * W) ↦ fun ch ↦ h b ch p.1 p.2) := by
  ext ch; rw [gridAvg_apply, gridAvg_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← four_mul_sum_avgPoolOutflow2D]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  field_simp [hH0, hW0]; ring

/-- Clamped coarse neighbor index in `Fin n` for cell-centered factor-of-2 linear interpolation. -/
def upsampleNeighborIdx {n : ℕ} (i : Fin (2 * n)) : Fin n :=
  if i.val % 2 = 0 then ⟨i.val / 2 - 1, by omega⟩ else ⟨min (n - 1) (i.val / 2 + 1), by omega⟩
theorem upsampleNeighborIdx_def {n : ℕ} (i : Fin (2 * n)) : upsampleNeighborIdx i =
    if i.val % 2 = 0 then ⟨i.val / 2 - 1, by omega⟩
    else ⟨min (n - 1) (i.val / 2 + 1), by omega⟩ := by rfl

/-- One-dimensional clamped cell-centered linear interpolation from `Fin n` to `Fin (2 * n)`. -/
noncomputable def upsample1D {n : ℕ} (f : Fin n → ℝ) (i : Fin (2 * n)) : ℝ :=
  (3 / 4 : ℝ) * f ⟨i.val / 2, by omega⟩ + (1 / 4 : ℝ) * f (upsampleNeighborIdx i)
theorem upsample1D_def {n : ℕ} (f : Fin n → ℝ) : upsample1D f = fun i : Fin (2 * n) ↦
    (3 / 4 : ℝ) * f ⟨i.val / 2, by omega⟩ + (1 / 4 : ℝ) * f (upsampleNeighborIdx i) := by rfl
@[simp, grind =] theorem upsample1D_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin (2 * n)) :
    upsample1D f i =
      (3 / 4 : ℝ) * f ⟨i.val / 2, by omega⟩ + (1 / 4 : ℝ) * f (upsampleNeighborIdx i) := by rfl
private lemma upsample1D_const {n : ℕ} (c : ℝ) (i : Fin (2 * n)) :
    upsample1D (fun _ : Fin n ↦ c) i = c := by rw [upsample1D_apply]; ring
private lemma upsample1D_linear {n : ℕ} (r₁ r₂ : ℝ) (f g : Fin n → ℝ) (i : Fin (2 * n)) :
    upsample1D (r₁ • f + r₂ • g) i = r₁ * upsample1D f i + r₂ * upsample1D g i := by
  simp only [upsample1D_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma upsample1D_affine_interior {n : ℕ} (α β : ℝ) {i : Fin (2 * n)}
    (hi₀ : 1 ≤ i.val) (hi₁ : i.val + 1 < 2 * n) :
    upsample1D (fun I : Fin n ↦ α * ((I.val : ℝ) + 1 / 2) + β) i =
      α * (((i.val : ℝ) + 1 / 2) / 2) + β := by
  rw [upsample1D_apply, upsampleNeighborIdx_def]
  by_cases heven : i.val % 2 = 0
  · have hq1 : 1 ≤ i.val / 2 := by omega
    have hi_eq : (i.val : ℝ) = 2 * ((i.val / 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)).symm
    have hsub : (((i.val / 2 - 1 : ℕ) : ℝ)) = ((i.val / 2 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub hq1, Nat.cast_one]
    simp only [heven, ↓reduceIte, hsub, hi_eq]; ring
  · have hmin : min (n - 1) (i.val / 2 + 1) = i.val / 2 + 1 := by omega
    have hi_eq : (i.val : ℝ) = 2 * ((i.val / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show i.val = 2 * (i.val / 2) + 1 by omega)
    simp only [heven, ↓reduceIte, hmin, Nat.cast_add, Nat.cast_one, hi_eq]; ring

private lemma sum_upsample1D {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin (2 * n), upsample1D f i) = 2 * ∑ I : Fin n, f I := by
  rw [sum_fin_two_mul]
  have hpair : ∀ I : Fin n,
      upsample1D f ⟨2 * I.val, by omega⟩ + upsample1D f ⟨2 * I.val + 1, by omega⟩ =
        (3 / 2 : ℝ) * f I + (1 / 4 : ℝ) *
          (f ⟨I.val - 1, by omega⟩ + f ⟨min (n - 1) (I.val + 1), by omega⟩) := fun I ↦ by
    have hdiv0 : (2 * I.val) / 2 = I.val := by omega
    have hdiv1 : (2 * I.val + 1) / 2 = I.val := by omega
    have hmod0 : (2 * I.val) % 2 = 0 := by omega
    have hmod1 : ¬ (2 * I.val + 1) % 2 = 0 := by omega
    simp only [upsample1D_apply, upsampleNeighborIdx_def, hmod0, hmod1, ↓reduceIte, hdiv0, hdiv1,
      Fin.eta]; ring
  simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift : (∑ I : Fin n, (f ⟨I.val - 1, by omega⟩ + f ⟨min (n - 1) (I.val + 1), by omega⟩)) =
      2 * ∑ I : Fin n, f I := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_add_distrib]
      have hleft : (∑ I : Fin (m + 1), f ⟨I.val - 1, by omega⟩) =
          f 0 + ∑ k : Fin m, f k.castSucc := by rw [Fin.sum_univ_succ]; congr 1
      have hright : (∑ I : Fin (m + 1), f ⟨min (m + 1 - 1) (I.val + 1), by omega⟩) =
          (∑ k : Fin m, f k.succ) + f (Fin.last m) := by
        rw [Fin.sum_univ_castSucc]; congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1; ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
        · congr 1; ext; simp only [Fin.val_last]; omega
      have hs1 : f 0 + ∑ k : Fin m, f k.castSucc + ((∑ k : Fin m, f k.succ) + f (Fin.last m)) =
          (f 0 + ∑ k : Fin m, f k.succ) + ((∑ k : Fin m, f k.castSucc) + f (Fin.last m)) := by ring
      rw [hleft, hright, hs1, ← Fin.sum_univ_succ, ← Fin.sum_univ_castSucc, two_mul]
  rw [hshift]; ring

/-- Non-periodic 2D clamped cell-centered bilinear upsampling $\mathcal{I}_\ell$. -/
noncomputable def upsampleOutflow2D (z : FeatureMap4D B dH H W) :
    FeatureMap4D B dH (2 * H) (2 * W) :=
  fun b ch i j ↦ upsample1D (fun I ↦ upsample1D (fun J ↦ z b ch I J) j) i
theorem upsampleOutflow2D_def (z : FeatureMap4D B dH H W) : upsampleOutflow2D z =
    fun b ch i j ↦ upsample1D (fun I ↦ upsample1D (fun J ↦ z b ch I J) j) i := by rfl
@[simp, grind =] theorem upsampleOutflow2D_apply (z : FeatureMap4D B dH H W)
    (b : Fin B) (ch : Fin dH) (i : Fin (2 * H)) (j : Fin (2 * W)) :
    upsampleOutflow2D z b ch i j = upsample1D (fun I ↦ upsample1D (fun J ↦ z b ch I J) j) i := by
  rfl
/-- Exact constant-state reproduction by `upsampleOutflow2D`. -/
theorem upsampleOutflow2D_const (v : Fin B → Fin dH → ℝ) :
    upsampleOutflow2D (H := H) (W := W) (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch := by
  ext b ch i j; simp only [upsampleOutflow2D_apply, upsample1D_const]
/-- Linearity of `upsampleOutflow2D`. -/
theorem upsampleOutflow2D_linear (r₁ r₂ : ℝ) (z₁ z₂ : FeatureMap4D B dH H W) :
    upsampleOutflow2D (r₁ • z₁ + r₂ • z₂) =
      r₁ • upsampleOutflow2D z₁ + r₂ • upsampleOutflow2D z₂ := by
  ext b ch i j; simp only [upsampleOutflow2D_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (fun I : Fin H ↦ upsample1D (fun J ↦ r₁ * z₁ b ch I J + r₂ * z₂ b ch I J) j) =
      r₁ • (fun I ↦ upsample1D (fun J ↦ z₁ b ch I J) j) +
        r₂ • (fun I ↦ upsample1D (fun J ↦ z₂ b ch I J) j) :=
    funext fun I ↦ upsample1D_linear r₁ r₂ (fun J ↦ z₁ b ch I J) (fun J ↦ z₂ b ch I J) j
  rw [h1, upsample1D_linear]
/-- Exact interior reproduction of cell-centered bilinear profiles at $1 \le i < 2H - 1$,
$1 \le j < 2W - 1$. -/
theorem upsampleOutflow2D_bilinear_interior (α β γ : ℝ) (b : Fin B) (ch : Fin dH)
    {i : Fin (2 * H)} {j : Fin (2 * W)}
    (hi₀ : 1 ≤ i.val) (hi₁ : i.val + 1 < 2 * H) (hj₀ : 1 ≤ j.val) (hj₁ : j.val + 1 < 2 * W) :
    upsampleOutflow2D (fun _ _ (I : Fin H) (J : Fin W) ↦
      α * ((I.val : ℝ) + 1 / 2) + β * ((J.val : ℝ) + 1 / 2) + γ) b ch i j =
      α * (((i.val : ℝ) + 1 / 2) / 2) + β * (((j.val : ℝ) + 1 / 2) / 2) + γ := by
  rw [upsampleOutflow2D_apply]
  have hj_row : ∀ I : Fin H, upsample1D (fun J : Fin W ↦
      β * ((J.val : ℝ) + 1 / 2) + (α * ((I.val : ℝ) + 1 / 2) + γ)) j =
      α * ((I.val : ℝ) + 1 / 2) + (β * (((j.val : ℝ) + 1 / 2) / 2) + γ) := fun I ↦ by
    rw [upsample1D_affine_interior β (α * ((I.val : ℝ) + 1 / 2) + γ) hj₀ hj₁]; ring
  have hfun : (fun I : Fin H ↦ upsample1D
      (fun J : Fin W ↦ α * ((I.val : ℝ) + 1 / 2) + β * ((J.val : ℝ) + 1 / 2) + γ) j) =
      fun I : Fin H ↦ α * ((I.val : ℝ) + 1 / 2) + (β * (((j.val : ℝ) + 1 / 2) / 2) + γ) := by
    funext I; convert hj_row I using 2; funext J; ring
  rw [hfun, upsample1D_affine_interior α _ hi₀ hi₁]; ring
/-- Exact fine-to-coarse cell-sum identity for `upsampleOutflow2D`. -/
theorem sum_upsampleOutflow2D (z : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH) :
    (∑ i : Fin (2 * H), ∑ j : Fin (2 * W), upsampleOutflow2D z b ch i j) =
      4 * ∑ I : Fin H, ∑ J : Fin W, z b ch I J := by
  rw [Finset.sum_comm]; simp_rw [upsampleOutflow2D_apply, sum_upsample1D, ← Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [sum_upsample1D, ← Finset.mul_sum]; ring
/-- `upsampleOutflow2D` preserves `gridAvg` for nonempty grids (`[NeZero H]`, `[NeZero W]`). -/
theorem gridAvg_upsampleOutflow2D [NeZero H] [NeZero W]
    (z : FeatureMap4D B dH H W) (b : Fin B) :
    gridAvg (fun p : Fin (2 * H) × Fin (2 * W) ↦ fun ch ↦ upsampleOutflow2D z b ch p.1 p.2) =
      gridAvg (fun p : Fin H × Fin W ↦ fun ch ↦ z b ch p.1 p.2) := by
  ext ch; rw [gridAvg_apply, gridAvg_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_upsampleOutflow2D]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  field_simp [hH0, hW0]; ring

end PoolingAndUpsampling

section CoarseAndLocalBranch

/-- Pointwise channel activation on `FeatureMap4D` via `NeuralNetwork.multidimAct σ`. -/
def activateFeatureMap4D (σ : ℝ → ℝ) {B dH H W : ℕ}
    (z : FeatureMap4D B dH H W) : FeatureMap4D B dH H W :=
  fun b ch i j ↦ NeuralNetwork.multidimAct σ (fun c ↦ z b c i j) ch
theorem activateFeatureMap4D_def (σ : ℝ → ℝ) {B dH H W : ℕ} (z : FeatureMap4D B dH H W) :
    activateFeatureMap4D σ z =
      fun b ch i j ↦ NeuralNetwork.multidimAct σ (fun c ↦ z b c i j) ch := by rfl
@[simp, grind =] theorem activateFeatureMap4D_apply (σ : ℝ → ℝ) {B dH H W : ℕ}
    (z : FeatureMap4D B dH H W) (b : Fin B) (ch : Fin dH) (i : Fin H) (j : Fin W) :
    activateFeatureMap4D σ z b ch i j = σ (z b ch i j) :=
  NeuralNetwork.multidimAct_apply σ (fun c ↦ z b c i j) ch

variable {B dH dMid H W c gw : ℕ}

section CoarseNetDefs
variable (σ : ℝ → ℝ) (hcH : c ≤ H) (hcW : c ≤ W) (net₁ : GhostPadNetwork B dH H W c gw)
  (K₁ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dMid) (Fin dH) ℝ) (bias₁ : Fin dMid → ℝ)
  (net₂ : GhostPadNetwork B dMid H W c gw)
  (K₂ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dH) (Fin dMid) ℝ) (bias₂ : Fin dH → ℝ)
/-- Two-layer coarse-grid outflow CNN $\mathcal{K}_\ell$ applying `padOut` before each local
convolution. -/
def outflowCoarseNet2D (z : FeatureMap4D B dH H W) : FeatureMap4D B dH H W :=
  activateFeatureMap4D σ (outflowConv2D hcH hcW net₂ K₂ bias₂
    (activateFeatureMap4D σ (outflowConv2D hcH hcW net₁ K₁ bias₁ z)))
theorem outflowCoarseNet2D_def (z : FeatureMap4D B dH H W) :
    outflowCoarseNet2D σ hcH hcW net₁ K₁ bias₁ net₂ K₂ bias₂ z =
      activateFeatureMap4D σ (outflowConv2D hcH hcW net₂ K₂ bias₂
        (activateFeatureMap4D σ (outflowConv2D hcH hcW net₁ K₁ bias₁ z))) := by rfl
end CoarseNetDefs

/-- Constant-state preservation of `outflowCoarseNet2D` when `net₁, net₂` preserve constants. -/
theorem outflowCoarseNet2D_const_of_preservesConst (σ : ℝ → ℝ) (hcH : c ≤ H) (hcW : c ≤ W)
    {net₁ : GhostPadNetwork B dH H W c gw} (hnet₁ : net₁.PreservesConst)
    (K₁ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dMid) (Fin dH) ℝ) (bias₁ : Fin dMid → ℝ)
    {net₂ : GhostPadNetwork B dMid H W c gw} (hnet₂ : net₂.PreservesConst)
    (K₂ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dH) (Fin dMid) ℝ) (bias₂ : Fin dH → ℝ)
    (v : Fin B → Fin dH → ℝ) : ∃ w : Fin B → Fin dH → ℝ,
      outflowCoarseNet2D σ hcH hcW net₁ K₁ bias₁ net₂ K₂ bias₂ (fun b ch _ _ ↦ v b ch) =
        fun b ch _ _ ↦ w b ch := by
  let v₁ : Fin B → Fin dMid → ℝ := fun b cMid ↦
    σ ((bias₁ + (∑ si : Fin (2 * gw + 1), ∑ sj : Fin (2 * gw + 1), K₁ si sj) *ᵥ v b) cMid)
  refine ⟨fun b ch ↦
    σ ((bias₂ + (∑ si : Fin (2 * gw + 1), ∑ sj : Fin (2 * gw + 1), K₂ si sj) *ᵥ v₁ b) ch), ?_⟩
  rw [outflowCoarseNet2D_def, outflowConv2D_const_of_preservesConst hcH hcW hnet₁ K₁ bias₁ v]
  have hact₁ : activateFeatureMap4D σ (fun (b : Fin B) (cOut : Fin dMid) (_ : Fin H) (_ : Fin W) ↦
      (bias₁ + (∑ si, ∑ sj, K₁ si sj) *ᵥ v b) cOut) = fun b cMid _ _ ↦ v₁ b cMid := by
    ext b cMid i j; rw [activateFeatureMap4D_apply]
  rw [hact₁, outflowConv2D_const_of_preservesConst hcH hcW hnet₂ K₂ bias₂ v₁]
  ext b ch i j; rw [activateFeatureMap4D_apply]

section MultiresDefs
variable (σ : ℝ → ℝ) (hcH : c ≤ H) (hcW : c ≤ W) (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ)
  (net₁ : GhostPadNetwork B dH H W c gw)
  (K₁ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dMid) (Fin dH) ℝ) (bias₁ : Fin dMid → ℝ)
  (net₂ : GhostPadNetwork B dMid H W c gw)
  (K₂ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dH) (Fin dMid) ℝ) (bias₂ : Fin dH → ℝ)
/-- Unactivated outflow local multiresolution operator $\mathcal{C}_\ell(\mathbf{h})$ on
$2H \times 2W$. -/
noncomputable def outflowMultiresOp2D (h : FeatureMap4D B dH (2 * H) (2 * W)) :
    FeatureMap4D B dH (2 * H) (2 * W) :=
  let uCoarse := upsampleOutflow2D
    (outflowCoarseNet2D σ hcH hcW net₁ K₁ bias₁ net₂ K₂ bias₂ (avgPoolOutflow2D h))
  fun b ch i j ↦ (Wc *ᵥ concatChannels2 (fun c₁ ↦ h b c₁ i j) (fun c₂ ↦ uCoarse b c₂ i j)) ch
theorem outflowMultiresOp2D_def (h : FeatureMap4D B dH (2 * H) (2 * W)) :
    outflowMultiresOp2D σ hcH hcW Wc net₁ K₁ bias₁ net₂ K₂ bias₂ h = fun b ch i j ↦
      (Wc *ᵥ concatChannels2 (fun c₁ ↦ h b c₁ i j) (fun c₂ ↦ upsampleOutflow2D
        (outflowCoarseNet2D σ hcH hcW net₁ K₁ bias₁ net₂ K₂ bias₂ (avgPoolOutflow2D h))
        b c₂ i j)) ch := by rfl
@[simp, grind =] theorem outflowMultiresOp2D_apply (h : FeatureMap4D B dH (2 * H) (2 * W))
    (b : Fin B) (ch : Fin dH) (i : Fin (2 * H)) (j : Fin (2 * W)) :
    outflowMultiresOp2D σ hcH hcW Wc net₁ K₁ bias₁ net₂ K₂ bias₂ h b ch i j =
      (Wc *ᵥ concatChannels2 (fun c₁ ↦ h b c₁ i j) (fun c₂ ↦ upsampleOutflow2D
        (outflowCoarseNet2D σ hcH hcW net₁ K₁ bias₁ net₂ K₂ bias₂ (avgPoolOutflow2D h))
        b c₂ i j)) ch := by rfl
/-- Full outflow local multiresolution branch $\mathbf{l}^\ell = \sigma(\mathcal{C}_\ell(h))$. -/
noncomputable def outflowLocalBranch2D (h : FeatureMap4D B dH (2 * H) (2 * W)) :
    FeatureMap4D B dH (2 * H) (2 * W) :=
  activateFeatureMap4D σ (outflowMultiresOp2D σ hcH hcW Wc net₁ K₁ bias₁ net₂ K₂ bias₂ h)
theorem outflowLocalBranch2D_def (h : FeatureMap4D B dH (2 * H) (2 * W)) :
    outflowLocalBranch2D σ hcH hcW Wc net₁ K₁ bias₁ net₂ K₂ bias₂ h =
      activateFeatureMap4D σ (outflowMultiresOp2D σ hcH hcW Wc net₁ K₁ bias₁ net₂ K₂ bias₂ h) := by
  rfl
@[simp, grind =] theorem outflowLocalBranch2D_apply (h : FeatureMap4D B dH (2 * H) (2 * W))
    (b : Fin B) (ch : Fin dH) (i : Fin (2 * H)) (j : Fin (2 * W)) :
    outflowLocalBranch2D σ hcH hcW Wc net₁ K₁ bias₁ net₂ K₂ bias₂ h b ch i j =
      σ ((Wc *ᵥ concatChannels2 (fun c₁ ↦ h b c₁ i j) (fun c₂ ↦ upsampleOutflow2D
        (outflowCoarseNet2D σ hcH hcW net₁ K₁ bias₁ net₂ K₂ bias₂ (avgPoolOutflow2D h))
        b c₂ i j)) ch) := by
  rw [outflowLocalBranch2D_def, activateFeatureMap4D_apply, outflowMultiresOp2D_apply]
end MultiresDefs

/-- Constant-state preservation of `outflowLocalBranch2D` when `net₁, net₂` preserve constants. -/
theorem outflowLocalBranch2D_const_of_preservesConst (σ : ℝ → ℝ) (hcH : c ≤ H) (hcW : c ≤ W)
    (Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ) {net₁ : GhostPadNetwork B dH H W c gw}
    (hnet₁ : net₁.PreservesConst)
    (K₁ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dMid) (Fin dH) ℝ) (bias₁ : Fin dMid → ℝ)
    {net₂ : GhostPadNetwork B dMid H W c gw} (hnet₂ : net₂.PreservesConst)
    (K₂ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dH) (Fin dMid) ℝ) (bias₂ : Fin dH → ℝ)
    (v : Fin B → Fin dH → ℝ) : ∃ w : Fin B → Fin dH → ℝ,
      outflowLocalBranch2D σ hcH hcW Wc net₁ K₁ bias₁ net₂ K₂ bias₂ (fun b ch _ _ ↦ v b ch) =
        fun b ch _ _ ↦ w b ch := by
  obtain ⟨u, hu⟩ := outflowCoarseNet2D_const_of_preservesConst σ hcH hcW hnet₁ K₁ bias₁ hnet₂ K₂
    bias₂ v
  refine ⟨fun b ch ↦ σ ((Wc *ᵥ concatChannels2 (v b) (u b)) ch), ?_⟩; ext b ch i j
  simp only [outflowLocalBranch2D_apply, avgPoolOutflow2D_const, hu, upsampleOutflow2D_const]

end CoarseAndLocalBranch

/-! ### 3. Padded Non-Periodic Spectral Branch and Coupled 2D Outflow LGNO Operator -/

section CoupledOutflowLGNO

/-- Spatial zero-padding of a non-periodic 2D feature map on `Fin H₀ × Fin W₀` to the extended
periodic grid `ZMod (H₀ + padH) × ZMod (W₀ + padW)` prior to the 2D discrete Fourier transform
(Section 3.2: *"for nonperiodic settings, the feature is padded before the transform"*). -/
def zeroPadSpectral2D {H₀ W₀ dH : ℕ} (padH padW : ℕ)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ)
    (q : ZMod (H₀ + padH) × ZMod (W₀ + padW)) : Fin dH → ℝ :=
  if hq : q.1.val < H₀ ∧ q.2.val < W₀ then h (⟨q.1.val, hq.1⟩, ⟨q.2.val, hq.2⟩) else 0

theorem zeroPadSpectral2D_def {H₀ W₀ dH : ℕ} (padH padW : ℕ)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ)
    (q : ZMod (H₀ + padH) × ZMod (W₀ + padW)) :
    zeroPadSpectral2D padH padW h q =
      if hq : q.1.val < H₀ ∧ q.2.val < W₀ then h (⟨q.1.val, hq.1⟩, ⟨q.2.val, hq.2⟩) else 0 := by
  rfl

/-- `zeroPadSpectral2D` reproduces `h` identically on every unpadded interior cell `p`. -/
@[simp, grind =] theorem zeroPadSpectral2D_coe {H₀ W₀ dH : ℕ} (padH padW : ℕ)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) (p : Fin H₀ × Fin W₀) :
    zeroPadSpectral2D padH padW h
      ((p.1.val : ZMod (H₀ + padH)), (p.2.val : ZMod (W₀ + padW))) = h p := by
  have : NeZero (H₀ + padH) := ⟨by have := p.1.isLt; omega⟩
  have : NeZero (W₀ + padW) := ⟨by have := p.2.isLt; omega⟩
  have h1 : ((p.1.val : ZMod (H₀ + padH))).val = p.1.val :=
    ZMod.val_natCast_of_lt (by have := p.1.isLt; omega)
  have h2 : ((p.2.val : ZMod (W₀ + padW))).val = p.2.val :=
    ZMod.val_natCast_of_lt (by have := p.2.isLt; omega)
  simp only [zeroPadSpectral2D_def, h1, h2, p.1.isLt, p.2.isLt, and_self, ↓reduceDIte, Fin.eta,
    Prod.mk.eta]

/-- `zeroPadSpectral2D` vanishes outside the unpadded `H₀ × W₀` interior block. -/
theorem zeroPadSpectral2D_of_not_interior {H₀ W₀ dH : ℕ} (padH padW : ℕ)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) {q : ZMod (H₀ + padH) × ZMod (W₀ + padW)}
    (hq : ¬ (q.1.val < H₀ ∧ q.2.val < W₀)) :
    zeroPadSpectral2D padH padW h q = 0 := by
  rw [zeroPadSpectral2D_def]; exact dite_eq_right_iff.mpr fun hc ↦ absurd hc hq

/-- Positive vertical padding (`0 < padH`) inserts a zero buffer row at index `H₀`, separating the
bottom and top outflow boundaries before the periodic 2D DFT. -/
theorem zeroPadSpectral2D_pad_row {H₀ W₀ padH padW dH : ℕ} (hpadH : 0 < padH)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) (j : ZMod (W₀ + padW)) :
    zeroPadSpectral2D padH padW h ((H₀ : ZMod (H₀ + padH)), j) = 0 := by
  have : NeZero (H₀ + padH) := ⟨by omega⟩
  have hv : ((H₀ : ZMod (H₀ + padH))).val = H₀ := ZMod.val_natCast_of_lt (by omega)
  exact zeroPadSpectral2D_of_not_interior padH padW h fun hi ↦ by
    dsimp only at hi; omega

/-- Positive horizontal padding (`0 < padW`) inserts a zero buffer column at index `W₀`, separating
the right and left outflow boundaries before the periodic 2D DFT. -/
theorem zeroPadSpectral2D_pad_col {H₀ W₀ padH padW dH : ℕ} (hpadW : 0 < padW)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) (i : ZMod (H₀ + padH)) :
    zeroPadSpectral2D padH padW h (i, (W₀ : ZMod (W₀ + padW))) = 0 := by
  have : NeZero (W₀ + padW) := ⟨by omega⟩
  have hv : ((W₀ : ZMod (W₀ + padW))).val = W₀ := ZMod.val_natCast_of_lt (by omega)
  exact zeroPadSpectral2D_of_not_interior padH padW h fun hj ↦ by
    dsimp only at hj; omega

/-- Additivity of `zeroPadSpectral2D`. -/
theorem zeroPadSpectral2D_add {H₀ W₀ dH : ℕ} (padH padW : ℕ)
    (h₁ h₂ : (Fin H₀ × Fin W₀) → Fin dH → ℝ) :
    zeroPadSpectral2D padH padW (h₁ + h₂) =
      zeroPadSpectral2D padH padW h₁ + zeroPadSpectral2D padH padW h₂ := by
  ext q i; simp only [zeroPadSpectral2D_def, Pi.add_apply]; split_ifs <;> simp

/-- Scalar homogeneity of `zeroPadSpectral2D`. -/
theorem zeroPadSpectral2D_smul {H₀ W₀ dH : ℕ} (padH padW : ℕ) (r : ℝ)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) :
    zeroPadSpectral2D padH padW (r • h) = r • zeroPadSpectral2D padH padW h := by
  ext q i; simp only [zeroPadSpectral2D_def, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Padded 2D non-periodic spectral convolution: zero-pads `h : (Fin H₀ × Fin W₀) → Fin dH → ℝ`
to `ZMod (H₀ + padH) × ZMod (W₀ + padW)`, applies `spectralConv2D R` (built on canonical
`ZMod.dft2D`), and crops back to `Fin H₀ × Fin W₀`. -/
noncomputable def paddedSpectralConv2D {H₀ W₀ padH padW dH : ℕ} [NeZero H₀] [NeZero W₀]
    (R : (ZMod (H₀ + padH) × ZMod (W₀ + padW)) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) (p : Fin H₀ × Fin W₀) : Fin dH → ℝ :=
  @spectralConv2D (H₀ + padH) (W₀ + padW) dH
    ⟨by have := NeZero.ne H₀; omega⟩ ⟨by have := NeZero.ne W₀; omega⟩
    R (zeroPadSpectral2D padH padW h)
    ((p.1.val : ZMod (H₀ + padH)), (p.2.val : ZMod (W₀ + padW)))

theorem paddedSpectralConv2D_def {H₀ W₀ padH padW dH : ℕ} [NeZero H₀] [NeZero W₀]
    (R : (ZMod (H₀ + padH) × ZMod (W₀ + padW)) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) (p : Fin H₀ × Fin W₀) :
    paddedSpectralConv2D R h p =
      @spectralConv2D (H₀ + padH) (W₀ + padW) dH
        ⟨by have := NeZero.ne H₀; omega⟩ ⟨by have := NeZero.ne W₀; omega⟩
        R (zeroPadSpectral2D padH padW h)
        ((p.1.val : ZMod (H₀ + padH)), (p.2.val : ZMod (W₀ + padW))) := by rfl

/-- Exact identity multiplier recovery on `Fin H₀ × Fin W₀` for any padding `(padH, padW)`. -/
@[simp] theorem paddedSpectralConv2D_one {H₀ W₀ padH padW dH : ℕ} [NeZero H₀] [NeZero W₀]
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) :
    paddedSpectralConv2D
      (fun _ : ZMod (H₀ + padH) × ZMod (W₀ + padW) ↦ (1 : Matrix (Fin dH) (Fin dH) ℂ)) h = h := by
  ext p i; rw [paddedSpectralConv2D_def, spectralConv2D_one, zeroPadSpectral2D_coe]

/-- Linearity (additivity) of `paddedSpectralConv2D`. -/
theorem paddedSpectralConv2D_add {H₀ W₀ padH padW dH : ℕ} [NeZero H₀] [NeZero W₀]
    (R : (ZMod (H₀ + padH) × ZMod (W₀ + padW)) → Matrix (Fin dH) (Fin dH) ℂ)
    (h₁ h₂ : (Fin H₀ × Fin W₀) → Fin dH → ℝ) :
    paddedSpectralConv2D R (h₁ + h₂) = paddedSpectralConv2D R h₁ + paddedSpectralConv2D R h₂ := by
  ext p i
  simp only [paddedSpectralConv2D_def, zeroPadSpectral2D_add, spectralConv2D_add, Pi.add_apply]

/-- Scalar homogeneity of `paddedSpectralConv2D`. -/
theorem paddedSpectralConv2D_smul {H₀ W₀ padH padW dH : ℕ} [NeZero H₀] [NeZero W₀]
    (R : (ZMod (H₀ + padH) × ZMod (W₀ + padW)) → Matrix (Fin dH) (Fin dH) ℂ) (r : ℝ)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) :
    paddedSpectralConv2D R (r • h) = r • paddedSpectralConv2D R h := by
  ext p i
  simp only [paddedSpectralConv2D_def, zeroPadSpectral2D_smul, spectralConv2D_smul, Pi.smul_apply]

/-- Non-periodic 2D global spectral branch applying `paddedSpectralConv2D` and pointwise channel
bypass `Ws *ᵥ h p` prior to activation `σ` (Section 3.2, Eq. `eq:spectral_branch`). -/
noncomputable def paddedSpectralBranch2D {H₀ W₀ padH padW dH : ℕ} [NeZero H₀] [NeZero W₀]
    (σ : ℝ → ℝ) (Ws : Matrix (Fin dH) (Fin dH) ℝ)
    (R : (ZMod (H₀ + padH) × ZMod (W₀ + padW)) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) (p : Fin H₀ × Fin W₀) : Fin dH → ℝ :=
  NeuralNetwork.multidimAct σ (Ws *ᵥ h p + paddedSpectralConv2D R h p)

theorem paddedSpectralBranch2D_def {H₀ W₀ padH padW dH : ℕ} [NeZero H₀] [NeZero W₀]
    (σ : ℝ → ℝ) (Ws : Matrix (Fin dH) (Fin dH) ℝ)
    (R : (ZMod (H₀ + padH) × ZMod (W₀ + padW)) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) (p : Fin H₀ × Fin W₀) :
    paddedSpectralBranch2D σ Ws R h p =
      NeuralNetwork.multidimAct σ (Ws *ᵥ h p + paddedSpectralConv2D R h p) := by rfl

@[simp, grind =] theorem paddedSpectralBranch2D_apply {H₀ W₀ padH padW dH : ℕ}
    [NeZero H₀] [NeZero W₀] (σ : ℝ → ℝ) (Ws : Matrix (Fin dH) (Fin dH) ℝ)
    (R : (ZMod (H₀ + padH) × ZMod (W₀ + padW)) → Matrix (Fin dH) (Fin dH) ℂ)
    (h : (Fin H₀ × Fin W₀) → Fin dH → ℝ) (p : Fin H₀ × Fin W₀) (i : Fin dH) :
    paddedSpectralBranch2D σ Ws R h p i =
      σ ((Ws *ᵥ h p) i + paddedSpectralConv2D R h p i) := by
  rw [paddedSpectralBranch2D_def, NeuralNetwork.multidimAct_apply, Pi.add_apply]

/-- Coupled global-local 2D outflow LGNO hidden layer combining `paddedSpectralBranch2D`,
batch-`0` `outflowLocalBranch2D`, `multCoupling`, `concatChannels4`, and residual mixing `L.mix`. -/
noncomputable def outflowLGNOLayer2D {H W padH padW dH c gw : ℕ} [NeZero H] [NeZero W]
    (σ : ℝ → ℝ) (hcH : c ≤ H) (hcW : c ≤ W) (L : OutflowLGNOLayer2D H W padH padW dH c gw)
    (h : (Fin (2 * H) × Fin (2 * W)) → Fin dH → ℝ) (p : Fin (2 * H) × Fin (2 * W)) : Fin dH → ℝ :=
  let g := paddedSpectralBranch2D σ L.Ws L.R h
  let l := fun (q : Fin (2 * H) × Fin (2 * W)) ch ↦ outflowLocalBranch2D σ hcH hcW L.Wc
    L.net₁ L.K₁ L.b₁ L.net₂ L.K₂ L.b₂ (fun _ ch' i' j' ↦ h (i', j') ch') 0 ch q.1 q.2
  h p + L.mix *ᵥ concatChannels4 (h p) (g p) (l p) (multCoupling L.Ag L.Al g l p)

theorem outflowLGNOLayer2D_def {H W padH padW dH c gw : ℕ} [NeZero H] [NeZero W]
    (σ : ℝ → ℝ) (hcH : c ≤ H) (hcW : c ≤ W) (L : OutflowLGNOLayer2D H W padH padW dH c gw)
    (h : (Fin (2 * H) × Fin (2 * W)) → Fin dH → ℝ) (p : Fin (2 * H) × Fin (2 * W)) :
    outflowLGNOLayer2D σ hcH hcW L h p =
      let g := paddedSpectralBranch2D σ L.Ws L.R h
      let l := fun (q : Fin (2 * H) × Fin (2 * W)) ch ↦ outflowLocalBranch2D σ hcH hcW L.Wc
        L.net₁ L.K₁ L.b₁ L.net₂ L.K₂ L.b₂ (fun _ ch' i' j' ↦ h (i', j') ch') 0 ch q.1 q.2
      h p + L.mix *ᵥ concatChannels4 (h p) (g p) (l p) (multCoupling L.Ag L.Al g l p) := by rfl

@[simp, grind =] theorem outflowLGNOLayer2D_apply {H W padH padW dH c gw : ℕ} [NeZero H] [NeZero W]
    (σ : ℝ → ℝ) (hcH : c ≤ H) (hcW : c ≤ W) (L : OutflowLGNOLayer2D H W padH padW dH c gw)
    (h : (Fin (2 * H) × Fin (2 * W)) → Fin dH → ℝ) (p : Fin (2 * H) × Fin (2 * W)) (i : Fin dH) :
    outflowLGNOLayer2D σ hcH hcW L h p i =
      let g := paddedSpectralBranch2D σ L.Ws L.R h
      let l := fun (q : Fin (2 * H) × Fin (2 * W)) ch ↦ outflowLocalBranch2D σ hcH hcW L.Wc
        L.net₁ L.K₁ L.b₁ L.net₂ L.K₂ L.b₂ (fun _ ch' i' j' ↦ h (i', j') ch') 0 ch q.1 q.2
      h p i + (L.mix *ᵥ concatChannels4 (h p) (g p) (l p) (multCoupling L.Ag L.Al g l p)) i := by
  rw [outflowLGNOLayer2D_def, Pi.add_apply]

/-- Multi-layer 2D outflow LGNO increment operator $\Phi_\theta$ via `composeOperatorLayers`. -/
@[irreducible] noncomputable def outflowLGNOIncrement2D {H W padH padW d dH dMid c gw : ℕ}
    [NeZero H] [NeZero W]
    (σ : ℝ → ℝ) (hcH : c ≤ H) (hcW : c ≤ W) (lift : NeuralNetwork.AffineLayer (d + 2) dH)
    (layers : List (OutflowLGNOLayer2D H W padH padW dH c gw))
    (head₁ : NeuralNetwork.AffineLayer dH dMid) (head₂ : NeuralNetwork.AffineLayer dMid d)
    (u : (Fin (2 * H) × Fin (2 * W)) → Fin d → ℝ) : (Fin (2 * H) × Fin (2 * W)) → Fin d → ℝ :=
  composeOperatorLayers (fun v ↦ liftField σ lift (appendRawCoords2D v))
    (layers.map (outflowLGNOLayer2D σ hcH hcW))
    (outputHead σ head₁ head₂) u

theorem outflowLGNOIncrement2D_def {H W padH padW d dH dMid c gw : ℕ} [NeZero H] [NeZero W]
    (σ : ℝ → ℝ) (hcH : c ≤ H) (hcW : c ≤ W) (lift : NeuralNetwork.AffineLayer (d + 2) dH)
    (layers : List (OutflowLGNOLayer2D H W padH padW dH c gw))
    (head₁ : NeuralNetwork.AffineLayer dH dMid) (head₂ : NeuralNetwork.AffineLayer dMid d)
    (u : (Fin (2 * H) × Fin (2 * W)) → Fin d → ℝ) :
    outflowLGNOIncrement2D σ hcH hcW lift layers head₁ head₂ u =
      composeOperatorLayers (fun v ↦ liftField σ lift (appendRawCoords2D v))
        (layers.map (outflowLGNOLayer2D σ hcH hcW))
        (outputHead σ head₁ head₂) u := by unfold outflowLGNOIncrement2D; rfl

end CoupledOutflowLGNO

/-! ### 4. Primitive-Variable 2D Euler Outflow Rollout and Benchmark Instantiations -/

section OutflowEulerRollout
variable {ι : Type*}

/-- Unconstrained one-step residual primitive-variable prediction on `Euler.EulerPrim2D`. -/
noncomputable def outflowRawUpdate2D (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u : ι → Euler.EulerPrim2D) (x : ι) : Euler.EulerPrim2D :=
  Euler.EulerPrim2D.toVec.symm (flowMap dt Φ (fun y ↦ (u y).toVec) x)
theorem outflowRawUpdate2D_def (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u : ι → Euler.EulerPrim2D) (x : ι) : outflowRawUpdate2D dt Φ u x =
      Euler.EulerPrim2D.toVec.symm (flowMap dt Φ (fun y ↦ (u y).toVec) x) := by rfl
@[simp, grind =] theorem toVec_outflowRawUpdate2D (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u : ι → Euler.EulerPrim2D) (x : ι) :
    (outflowRawUpdate2D dt Φ u x).toVec = flowMap dt Φ (fun y ↦ (u y).toVec) x :=
  Equiv.apply_symm_apply _ _
@[simp, grind =] theorem outflowRawUpdate2D_rho (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u : ι → Euler.EulerPrim2D) (x : ι) :
    (outflowRawUpdate2D dt Φ u x).rho = (u x).rho + dt * Φ (fun y ↦ (u y).toVec) x 0 := by
  simp [outflowRawUpdate2D_def, flowMap_def]
@[simp, grind =] theorem outflowRawUpdate2D_u (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u : ι → Euler.EulerPrim2D) (x : ι) :
    (outflowRawUpdate2D dt Φ u x).u = (u x).u + dt * Φ (fun y ↦ (u y).toVec) x 1 := by
  simp [outflowRawUpdate2D_def, flowMap_def]
@[simp, grind =] theorem outflowRawUpdate2D_v (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u : ι → Euler.EulerPrim2D) (x : ι) :
    (outflowRawUpdate2D dt Φ u x).v = (u x).v + dt * Φ (fun y ↦ (u y).toVec) x 2 := by
  simp [outflowRawUpdate2D_def, flowMap_def]
@[simp, grind =] theorem outflowRawUpdate2D_p (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u : ι → Euler.EulerPrim2D) (x : ι) :
    (outflowRawUpdate2D dt Φ u x).p = (u x).p + dt * Φ (fun y ↦ (u y).toVec) x 3 := by
  simp [outflowRawUpdate2D_def, flowMap_def]
@[simp, grind =] theorem outflowRawUpdate2D_zero_dt (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u : ι → Euler.EulerPrim2D) : outflowRawUpdate2D 0 Φ u = u := by
  funext x; rw [outflowRawUpdate2D_def, flowMap_zero_dt, Equiv.symm_apply_apply]

/-- Positivity-preserving one-step 2D Euler outflow update via `Euler.outflowPostprocessPrim`. -/
noncomputable def outflowEulerStep2D (β ρMin pMin dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u : ι → Euler.EulerPrim2D) (x : ι) : Euler.EulerPrim2D :=
  Euler.outflowPostprocessPrim β ρMin pMin (outflowRawUpdate2D dt Φ u x)
theorem outflowEulerStep2D_def (β ρMin pMin dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u : ι → Euler.EulerPrim2D) (x : ι) : outflowEulerStep2D β ρMin pMin dt Φ u x =
      Euler.outflowPostprocessPrim β ρMin pMin (outflowRawUpdate2D dt Φ u x) := by rfl
@[simp, grind =] theorem outflowEulerStep2D_rho (β ρMin pMin dt : ℝ)
    (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ)) (u : ι → Euler.EulerPrim2D) (x : ι) :
    (outflowEulerStep2D β ρMin pMin dt Φ u x).rho =
      Euler.posShift β ρMin (outflowRawUpdate2D dt Φ u x).rho := by
  rw [outflowEulerStep2D_def, Euler.outflowPostprocessPrim_rho]
@[simp, grind =] theorem outflowEulerStep2D_u (β ρMin pMin dt : ℝ)
    (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ)) (u : ι → Euler.EulerPrim2D) (x : ι) :
    (outflowEulerStep2D β ρMin pMin dt Φ u x).u = (outflowRawUpdate2D dt Φ u x).u := by
  rw [outflowEulerStep2D_def, Euler.outflowPostprocessPrim_u]
@[simp, grind =] theorem outflowEulerStep2D_v (β ρMin pMin dt : ℝ)
    (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ)) (u : ι → Euler.EulerPrim2D) (x : ι) :
    (outflowEulerStep2D β ρMin pMin dt Φ u x).v = (outflowRawUpdate2D dt Φ u x).v := by
  rw [outflowEulerStep2D_def, Euler.outflowPostprocessPrim_v]
@[simp, grind =] theorem outflowEulerStep2D_p (β ρMin pMin dt : ℝ)
    (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ)) (u : ι → Euler.EulerPrim2D) (x : ι) :
    (outflowEulerStep2D β ρMin pMin dt Φ u x).p =
      Euler.posShift β pMin (outflowRawUpdate2D dt Φ u x).p := by
  rw [outflowEulerStep2D_def, Euler.outflowPostprocessPrim_p]

/-- Single-step unconditional physical admissibility and floor bounds for `outflowEulerStep2D`. -/
theorem isPhysical_outflowEulerStep2D {β ρMin pMin : ℝ} (hβ : 0 < β) (hρ : 0 < ρMin) (hp : 0 < pMin)
    (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ)) (u : ι → Euler.EulerPrim2D) (x : ι) :
    (outflowEulerStep2D β ρMin pMin dt Φ u x).IsPhysical ∧
      ρMin < (outflowEulerStep2D β ρMin pMin dt Φ u x).rho ∧
      pMin < (outflowEulerStep2D β ρMin pMin dt Φ u x).p :=
  Euler.isPhysical_outflowPostprocessPrim hβ hρ hp (outflowRawUpdate2D dt Φ u x)
/-- Multi-step rollout physical admissibility for every `n : ℕ` when `u₀ x` is physical. -/
theorem isPhysical_iterate_outflowEulerStep2D {β ρMin pMin : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρMin) (hp : 0 < pMin) (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    {u₀ : ι → Euler.EulerPrim2D} {x : ι} (hu₀ : (u₀ x).IsPhysical) (n : ℕ) :
    ((outflowEulerStep2D β ρMin pMin dt Φ)^[n] u₀ x).IsPhysical := by
  cases n with
  | zero => exact hu₀
  | succ m =>
    rw [Function.iterate_succ_apply']; exact (isPhysical_outflowEulerStep2D hβ hρ hp dt Φ _ x).1
/-- Strict floor bounds $\rho > \rho_{\min}, p > p_{\min}$ for `1 ≤ n` without initial physicality.
-/
theorem lt_iterate_outflowEulerStep2D_of_one_le {β ρMin pMin : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρMin) (hp : 0 < pMin) (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u₀ : ι → Euler.EulerPrim2D) {n : ℕ} (hn : 1 ≤ n) (x : ι) :
    ((outflowEulerStep2D β ρMin pMin dt Φ)^[n] u₀ x).IsPhysical ∧
      ρMin < ((outflowEulerStep2D β ρMin pMin dt Φ)^[n] u₀ x).rho ∧
      pMin < ((outflowEulerStep2D β ρMin pMin dt Φ)^[n] u₀ x).p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply']; exact isPhysical_outflowEulerStep2D hβ hρ hp dt Φ _ x
/-- Benchmark rollout physical admissibility ($\beta = 100, \rho_{\min} = 10^{-6}, p_{\min} =
10^{-8}$). -/
theorem isPhysical_iterate_outflowEulerStep2D_benchmark
    (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    {u₀ : ι → Euler.EulerPrim2D} {x : ι} (hu₀ : (u₀ x).IsPhysical) (n : ℕ) :
    ((outflowEulerStep2D 100 ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 8) dt Φ)^[n] u₀ x).IsPhysical :=
  isPhysical_iterate_outflowEulerStep2D (by norm_num) (by positivity) (by positivity) dt Φ hu₀ n
/-- Benchmark strict floor bounds (`1 ≤ n`) at $\beta = 100, \rho_{\min} = 10^{-6},
p_{\min} = 10^{-8}$. -/
theorem lt_iterate_outflowEulerStep2D_benchmark_of_one_le
    (dt : ℝ) (Φ : (ι → Fin 4 → ℝ) → (ι → Fin 4 → ℝ))
    (u₀ : ι → Euler.EulerPrim2D) {n : ℕ} (hn : 1 ≤ n) (x : ι) :
    ((outflowEulerStep2D 100 ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 8) dt Φ)^[n] u₀ x).IsPhysical ∧
      (10 : ℝ)⁻¹ ^ 6 < ((outflowEulerStep2D 100 ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 8) dt Φ)^[n]
        u₀ x).rho ∧
      (10 : ℝ)⁻¹ ^ 8 < ((outflowEulerStep2D 100 ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 8) dt Φ)^[n]
        u₀ x).p :=
  lt_iterate_outflowEulerStep2D_of_one_le (by norm_num) (by positivity) (by positivity) dt Φ u₀ hn x
end OutflowEulerRollout

section ConcreteBenchmark256
/-- Shallow local convolutional `GhostPadNetwork` on the $128 \times 128$ pooled outflow grid. -/
noncomputable def outflowPadNet128 : GhostPadNetwork 1 64 128 128 6 (ghostWidth 7) :=
  convGhostPadNet (dMid := 64) (Real.scaledSoftplus 1)
    (fun _ δ m ↦ if δ.val = 1 ∧ m.val = 0 then 1 else 0) 0 ⟨1, 0⟩
    (fun _ δ m ↦ if δ.val = 1 ∧ m.val = 5 then 1 else 0) 0 ⟨1, 0⟩
    (fun _ m δ ↦ if m.val = 0 ∧ δ.val = 1 then 1 else 0) 0 ⟨1, 0⟩
    (fun _ m δ ↦ if m.val = 5 ∧ δ.val = 1 then 1 else 0) 0 ⟨1, 0⟩
/-- Concrete 2D outflow LGNO layer on $256 \times 256$ with positive pre-DFT spectral padding
$\mathrm{pad}_H = \mathrm{pad}_W = 16$, $24 \times 24$ retained Fourier modes, and nonzero local
($k = 7, c = 6$), coupling, and mixing weights. -/
noncomputable def outflowBenchmarkLayer256 :
    OutflowLGNOLayer2D 128 128 16 16 64 6 (ghostWidth 7) where
  Ws := 1
  R := fun k ↦ if k ∈ lowPassModes2D (2 * 128 + 16) (2 * 128 + 16) 24 24 then 1 else 0
  Wc := Matrix.of fun _ _ ↦ 1
  net₁ := outflowPadNet128; K₁ := fun _ _ ↦ 1; b₁ := fun _ ↦ 1
  net₂ := outflowPadNet128; K₂ := fun _ _ ↦ 1; b₂ := fun _ ↦ 1
  Ag := 1; Al := 1; mix := Matrix.of fun _ _ ↦ 1
/-- `outflowBenchmarkLayer256.R` is band-limited to the $24 \times 24$ low-pass mode set on the
padded $272 \times 272$ spectral grid. -/
theorem isBandLimited2D_outflowBenchmarkLayer256 :
    IsBandLimited2D (lowPassModes2D (2 * 128 + 16) (2 * 128 + 16) 24 24)
      outflowBenchmarkLayer256.R := by
  rw [isBandLimited2D_iff]; intro k hk; dsimp only [outflowBenchmarkLayer256]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
/-- Non-degenerate 4-layer, width-64, head-width-128, kernel-7 ($g_w = 3$), positively padded
($\mathrm{pad}_H = \mathrm{pad}_W = 16$), $24 \times 24$-mode coupled 2D outflow LGNO increment
operator on the $256 \times 256$ outflow Euler mesh. -/
noncomputable def outflowLGNOIncrement256 :
    ((Fin (2 * 128) × Fin (2 * 128)) → Fin 4 → ℝ) →
      ((Fin (2 * 128) × Fin (2 * 128)) → Fin 4 → ℝ) :=
  outflowLGNOIncrement2D (H := 128) (W := 128) (padH := 16) (padW := 16) (d := 4) (dH := 64)
    (dMid := 128) (c := 6) (gw := ghostWidth 7) (Real.scaledSoftplus 1) (by decide) (by decide)
    { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 1 }
    (List.replicate 4 outflowBenchmarkLayer256)
    { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 1 }
    { weight := Matrix.of fun _ _ ↦ 1, bias := 0 }
private lemma concatChannels4_pos' {dH : ℕ} {h g l c : Fin dH → ℝ}
    (hh : ∀ i, 0 < h i) (hg : ∀ i, 0 < g i) (hl : ∀ i, 0 < l i) (hc : ∀ i, 0 < c i)
    (k : Fin (4 * dH)) : 0 < concatChannels4 h g l c k := by
  have hdH : 0 < dH := by
    by_contra h0; have hz : dH = 0 := Nat.eq_zero_of_not_pos h0; subst hz; exact Fin.elim0 k
  rw [concatChannels4_def, dite_eq_left_of_eq_true (eq_true hdH)]; dsimp only
  split_ifs <;> [exact hh _; exact hg _; exact hl _; exact hc _]
private lemma outflowLGNOLayer2D_benchmark256_pos
    (h : (Fin (2 * 128) × Fin (2 * 128)) → Fin 64 → ℝ) (hh : ∀ p i, 0 < h p i) :
    ∀ p i, 0 < outflowLGNOLayer2D (Real.scaledSoftplus 1) (by decide) (by decide)
      outflowBenchmarkLayer256 h p i := by
  intro p i; rw [outflowLGNOLayer2D_apply]; dsimp only
  set g := paddedSpectralBranch2D (Real.scaledSoftplus 1) outflowBenchmarkLayer256.Ws
    outflowBenchmarkLayer256.R h
  set l := fun (q : Fin (2 * 128) × Fin (2 * 128)) ch ↦ outflowLocalBranch2D (Real.scaledSoftplus 1)
    (by decide) (by decide) outflowBenchmarkLayer256.Wc outflowBenchmarkLayer256.net₁
    outflowBenchmarkLayer256.K₁ outflowBenchmarkLayer256.b₁ outflowBenchmarkLayer256.net₂
    outflowBenchmarkLayer256.K₂ outflowBenchmarkLayer256.b₂ (fun _ ch' i' j' ↦ h (i', j') ch')
    0 ch q.1 q.2
  have hg : ∀ m, 0 < g p m := fun m ↦ by
    dsimp only [g]; rw [paddedSpectralBranch2D_apply]; exact Real.scaledSoftplus_pos one_pos _
  have hl : ∀ m, 0 < l p m := fun m ↦ by
    dsimp only [l]; rw [outflowLocalBranch2D_apply]; exact Real.scaledSoftplus_pos one_pos _
  have hc : ∀ m, 0 < multCoupling outflowBenchmarkLayer256.Ag outflowBenchmarkLayer256.Al g l p m :=
    fun m ↦ by
      rw [multCoupling_apply]; change 0 < ((1 : Matrix (Fin 64) (Fin 64) ℝ) *ᵥ g p) m *
        ((1 : Matrix (Fin 64) (Fin 64) ℝ) *ᵥ l p) m
      rw [Matrix.one_mulVec, Matrix.one_mulVec]; exact mul_pos (hg m) (hl m)
  have hmix_nn : 0 ≤ (outflowBenchmarkLayer256.mix *ᵥ concatChannels4 (h p) (g p) (l p)
      (multCoupling outflowBenchmarkLayer256.Ag outflowBenchmarkLayer256.Al g l p)) i := by
    rw [Matrix.mulVec, dotProduct]; refine Finset.sum_nonneg fun k _ ↦ ?_
    change 0 ≤ (1 : ℝ) * concatChannels4 (h p) (g p) (l p) _ k
    rw [one_mul]; exact (concatChannels4_pos' (hh p) hg hl hc k).le
  linarith [hh p i]
private lemma foldl_replicate_pos' {ι : Type*} {dH : ℕ} (F : (ι → Fin dH → ℝ) → (ι → Fin dH → ℝ))
    (hF : ∀ z, (∀ x i, 0 < z x i) → ∀ x i, 0 < F z x i) (n : ℕ)
    {z : ι → Fin dH → ℝ} (hz : ∀ x i, 0 < z x i) :
    ∀ x i, 0 < ((List.replicate n F).foldl (fun w L ↦ L w) z) x i := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih => rw [List.replicate_succ, List.foldl_cons]; exact ih (hF z hz)
/-- Strict lower bound `1 < outflowLGNOIncrement256 u p c` on every output channel `c : Fin 4`. -/
theorem outflowLGNOIncrement256_gt_one (u : (Fin (2 * 128) × Fin (2 * 128)) → Fin 4 → ℝ)
    (p : Fin (2 * 128) × Fin (2 * 128)) (c : Fin 4) : 1 < outflowLGNOIncrement256 u p c := by
  dsimp only [outflowLGNOIncrement256]; rw [outflowLGNOIncrement2D_def, composeOperatorLayers_def]
  set hL := ((List.replicate 4 outflowBenchmarkLayer256).map
    (outflowLGNOLayer2D (Real.scaledSoftplus 1) (by decide) (by decide))).foldl (fun w L ↦ L w)
    (liftField (Real.scaledSoftplus 1) { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 1 }
      (appendRawCoords2D u))
  have hfinal : ∀ x i, 0 < hL x i := by
    dsimp only [hL]; rw [List.map_replicate]
    exact foldl_replicate_pos' _ outflowLGNOLayer2D_benchmark256_pos 4
      fun x i ↦ by rw [liftField_apply]; exact Real.scaledSoftplus_pos one_pos _
  rw [outputHead_apply]; dsimp only; rw [Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
  have hterm : ∀ m : Fin 128, (1 : ℝ) <
      (Matrix.of fun (_ : Fin 4) (_ : Fin 128) ↦ (1 : ℝ)) c m *
        NeuralNetwork.multidimAct (Real.scaledSoftplus 1)
          (({ weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 1 } :
            NeuralNetwork.AffineLayer 64 128).eval (hL p)) m := fun m ↦ by
    simp only [Matrix.of_apply, one_mul, NeuralNetwork.multidimAct_apply,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    have hsum_pos : 0 < ∑ k : Fin 64, hL p k :=
      Finset.sum_pos (fun k _ ↦ hfinal p k) ⟨0, Finset.mem_univ _⟩
    have h1lt : 1 < Real.scaledSoftplus 1 1 :=
      (max_lt_iff.mp (Real.max_zero_lt_scaledSoftplus one_pos 1)).2
    exact h1lt.trans (Real.strictMono_scaledSoftplus one_pos (by linarith))
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 128)))
    ⟨0, Finset.mem_univ _⟩ fun m _ ↦ hterm m
  have h128 : (∑ _ : Fin 128, (1 : ℝ)) = 128 := by simp
  rw [h128] at hlt; linarith
/-- Component `0` of `outflowLGNOIncrement256 u p` strictly exceeds `1` at every grid cell `p`. -/
theorem outflowLGNOIncrement256_pos_zero
    (u : (Fin (2 * 128) × Fin (2 * 128)) → Fin 4 → ℝ) (p : Fin (2 * 128) × Fin (2 * 128)) :
    1 < outflowLGNOIncrement256 u p 0 := outflowLGNOIncrement256_gt_one u p 0
/-- `outflowLGNOIncrement256` produces a strictly nonzero neural increment on every input `u`. -/
theorem outflowLGNOIncrement256_ne_zero (u : (Fin (2 * 128) × Fin (2 * 128)) → Fin 4 → ℝ) :
    outflowLGNOIncrement256 u ≠ 0 := fun h ↦ by
  have hp := outflowLGNOIncrement256_pos_zero u (0, 0); rw [h] at hp; norm_num at hp
/-- Discretized 2D quadrant initial state on `Fin (2 * H) × Fin (2 * W)` at `gridCellCenter2D`. -/
noncomputable def discreteQuadrantShock2D {H W : ℕ}
    (q : Fin 4 → Euler.EulerPrim2D) (p : Fin (2 * H) × Fin (2 * W)) : Euler.EulerPrim2D :=
  Euler.quadrantInitialData q (gridCellCenter2D p)
theorem discreteQuadrantShock2D_def {H W : ℕ} (q : Fin 4 → Euler.EulerPrim2D) :
    discreteQuadrantShock2D (H := H) (W := W) q =
      fun p ↦ Euler.quadrantInitialData q (gridCellCenter2D p) := by rfl
@[simp, grind =] theorem discreteQuadrantShock2D_apply {H W : ℕ}
    (q : Fin 4 → Euler.EulerPrim2D) (p : Fin (2 * H) × Fin (2 * W)) :
    discreteQuadrantShock2D q p = Euler.quadrantInitialData q (gridCellCenter2D p) := by rfl
/-- Explicit non-zero specialization of `outflowLGNOIncrement256` on `Euler.shockTestS1`. -/
theorem outflowLGNOIncrement256_shockTestS1_ne_zero :
    outflowLGNOIncrement256 (fun p ↦ (discreteQuadrantShock2D Euler.shockTestS1 p).toVec) ≠ 0 :=
  outflowLGNOIncrement256_ne_zero _
/-- Physical admissibility of `discreteQuadrantShock2D q` when all four quadrants are physical. -/
theorem isPhysical_discreteQuadrantShock2D {H W : ℕ} {q : Fin 4 → Euler.EulerPrim2D}
    (hq : ∀ i : Fin 4, (q i).IsPhysical) (p : Fin (2 * H) × Fin (2 * W)) :
    (discreteQuadrantShock2D q p).IsPhysical :=
  Euler.isPhysical_quadrantInitialData hq (gridCellCenter2D p)
/-- End-to-end $n$-step rollout physical admissibility starting from discretized shock test `S1`. -/
theorem isPhysical_rollout_benchmark256_shockTestS1 (n : ℕ) (p : Fin (2 * 128) × Fin (2 * 128)) :
    ((outflowEulerStep2D 100 ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 8) (1 / 100)
        outflowLGNOIncrement256)^[n]
      (discreteQuadrantShock2D Euler.shockTestS1) p).IsPhysical :=
  isPhysical_iterate_outflowEulerStep2D_benchmark (1 / 100) outflowLGNOIncrement256
    (isPhysical_discreteQuadrantShock2D Euler.isPhysical_shockTestS1 p) n
/-- End-to-end $n$-step rollout physical admissibility starting from discretized shock test `S2`. -/
theorem isPhysical_rollout_benchmark256_shockTestS2 (n : ℕ) (p : Fin (2 * 128) × Fin (2 * 128)) :
    ((outflowEulerStep2D 100 ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 8) (1 / 100)
        outflowLGNOIncrement256)^[n]
      (discreteQuadrantShock2D Euler.shockTestS2) p).IsPhysical :=
  isPhysical_iterate_outflowEulerStep2D_benchmark (1 / 100) outflowLGNOIncrement256
    (isPhysical_discreteQuadrantShock2D Euler.isPhysical_shockTestS2 p) n
/-- End-to-end $n$-step rollout physical admissibility starting from discretized shock test `S3`. -/
theorem isPhysical_rollout_benchmark256_shockTestS3 (n : ℕ) (p : Fin (2 * 128) × Fin (2 * 128)) :
    ((outflowEulerStep2D 100 ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 8) (1 / 100)
        outflowLGNOIncrement256)^[n]
      (discreteQuadrantShock2D Euler.shockTestS3) p).IsPhysical :=
  isPhysical_iterate_outflowEulerStep2D_benchmark (1 / 100) outflowLGNOIncrement256
    (isPhysical_discreteQuadrantShock2D Euler.isPhysical_shockTestS3 p) n
/-- End-to-end $n$-step rollout physical admissibility starting from discretized shock test `S4`. -/
theorem isPhysical_rollout_benchmark256_shockTestS4 (n : ℕ) (p : Fin (2 * 128) × Fin (2 * 128)) :
    ((outflowEulerStep2D 100 ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 8) (1 / 100)
        outflowLGNOIncrement256)^[n]
      (discreteQuadrantShock2D Euler.shockTestS4) p).IsPhysical :=
  isPhysical_iterate_outflowEulerStep2D_benchmark (1 / 100) outflowLGNOIncrement256
    (isPhysical_discreteQuadrantShock2D Euler.isPhysical_shockTestS4 p) n

end ConcreteBenchmark256

end Outflow
end Papers.arxiv_2606_18221
