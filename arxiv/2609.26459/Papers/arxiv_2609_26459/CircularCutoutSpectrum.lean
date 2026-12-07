module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Wildt, Wolfgang Nowak, "Fast
   Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators", arXiv:2609.26459,
   https://arxiv.org/abs/2609.26459v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26459.CircularCutoutCerts
import Papers.arxiv_2609_26459.C4SymmetryCount

/-!
# Exact Eigenvalue Degeneracy `λ_6 = λ_7` on the 1856-Cell Circular Cutout

Certifies via $D_4$-symmetry sector decomposition of the rank-64 rational kernel approximation
`kMaskTilde` (`‖K_mask - kMaskTilde‖₂ ≤ 4`) and the exact integer Gram / Gershgorin certificates in
`CircularCutoutCerts.lean` that the `1856 × 1856` circular-cutout covariance matrix
`K_mask := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)` satisfies
`126 ≤ λ₅`, `λ₆ ≤ 117`, `100 ≤ λ₇`, and `λ₆ = λ₇` (0-indexed `eigenvalues₀ 5 = eigenvalues₀ 6`).

## Main declarations

- `TensorGrid.circularCutoutMask_lambda6_eq_lambda7`.

## Source correspondence

- `fft_kld.tex` (`arXiv:2609.26459`): Section 3 (lines 431--434).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26459

open Matrix
open scoped InnerProductSpace RealInnerProductSpace MatrixOrder

namespace TensorGrid

section CircularCutoutSpectrum

/-! ### 1. Quadrant Sum Bridge -/

private noncomputable def ix48 (p : circularCutoutMask) : Fin 48 :=
  ⟨(p.1 0).val, by simpa only [grid48x48_shape] using (p.1 0).isLt⟩

private noncomputable def iy48 (p : circularCutoutMask) : Fin 48 :=
  ⟨(p.1 1).val, by simpa only [grid48x48_shape] using (p.1 1).isLt⟩

private noncomputable def mkGrid48' (a b : Fin 48) : GridIdx grid48x48 :=
  fun k ↦ match k with
  | ⟨0, _⟩ => ⟨a.val, by rw [grid48x48_shape]; exact a.isLt⟩
  | ⟨1, _⟩ => ⟨b.val, by rw [grid48x48_shape]; exact b.isLt⟩

@[simp] private lemma mkGrid48'_zero (a b : Fin 48) : (mkGrid48' a b 0).val = a.val := rfl
@[simp] private lemma mkGrid48'_one (a b : Fin 48) : (mkGrid48' a b 1).val = b.val := rfl

private lemma sub47_sq_int {n : ℕ} (hn : n < 48) :
    (2 * ((47 - n : ℕ) : ℤ) - 47) ^ 2 = (2 * (n : ℤ) - 47) ^ 2 := by
  rw [Nat.cast_sub (by omega)]; push_cast; ring

private lemma mem_circularCutoutMask_mkGrid48' (a b : Fin 48) :
    mkGrid48' a b ∈ circularCutoutMask ↔
      (576 : ℤ) ≤ (2 * (a.val : ℤ) - 47) ^ 2 + (2 * (b.val : ℤ) - 47) ^ 2 := by
  rw [mem_circularCutoutMask]; simp [mkGrid48'_zero, mkGrid48'_one]

private def quadMaskFin : Finset (Fin 24 × Fin 24) :=
  Finset.univ.filter fun q ↦ inQuadMask q.1.1 q.2.1 = true

private lemma mem_quadMaskFin (q : Fin 24 × Fin 24) :
    q ∈ quadMaskFin ↔
      (576 : ℤ) ≤ (2 * (q.1.val : ℤ) - 47) ^ 2 + (2 * (q.2.val : ℤ) - 47) ^ 2 := by
  simp only [quadMaskFin, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [inQuadMask_eq_decide, decide_eq_true_eq]
  constructor <;> intro h <;> linarith [show (47 - 2 * (q.1.val : ℤ)) ^ 2 =
    (2 * (q.1.val : ℤ) - 47) ^ 2 by ring,
    show (47 - 2 * (q.2.val : ℤ)) ^ 2 = (2 * (q.2.val : ℤ) - 47) ^ 2 by ring]

private noncomputable def cutoutQuadEquiv :
    (Bool × Bool) × quadMaskFin ≃ circularCutoutMask where
  toFun z :=
    let x48 : Fin 48 := if z.1.1 then ⟨47 - z.2.1.1.val, by omega⟩ else ⟨z.2.1.1.val, by omega⟩
    let y48 : Fin 48 := if z.1.2 then ⟨47 - z.2.1.2.val, by omega⟩ else ⟨z.2.1.2.val, by omega⟩
    ⟨mkGrid48' x48 y48, by
      rw [mem_circularCutoutMask_mkGrid48']
      have hq := (mem_quadMaskFin z.2.1).mp z.2.2
      have hsx := sub47_sq_int (Nat.lt_trans z.2.1.1.isLt (by omega))
      have hsy := sub47_sq_int (Nat.lt_trans z.2.1.2.isLt (by omega))
      dsimp only [x48, y48]
      cases z.1.1 <;> cases z.1.2 <;> simp [hsx, hsy] <;> linarith⟩
  invFun p :=
    let bx := decide (24 ≤ (ix48 p).val)
    let byy := decide (24 ≤ (iy48 p).val)
    let qx : Fin 24 := if hx : (ix48 p).val < 24 then ⟨(ix48 p).val, hx⟩
      else ⟨47 - (ix48 p).val, by omega⟩
    let qy : Fin 24 := if hy : (iy48 p).val < 24 then ⟨(iy48 p).val, hy⟩
      else ⟨47 - (iy48 p).val, by omega⟩
    ⟨(bx, byy), ⟨(qx, qy), by
      rw [mem_quadMaskFin]
      have hp := (mem_circularCutoutMask p.1).mp p.2
      change (576 : ℤ) ≤
        (2 * ((ix48 p).val : ℤ) - 47) ^ 2 + (2 * ((iy48 p).val : ℤ) - 47) ^ 2 at hp
      by_cases hx : (ix48 p).val < 24 <;> by_cases hy : (iy48 p).val < 24 <;>
        simp [qx, qy, hx, hy, sub47_sq_int (ix48 p).isLt, sub47_sq_int (iy48 p).isLt] <;>
        linarith⟩⟩
  left_inv z := by
    rcases z with ⟨⟨bx, byy⟩, ⟨⟨qx, qy⟩, hq⟩⟩
    have hqx : ¬(47 - qx.1 < 24) := by have := qx.isLt; omega
    have hqy : ¬(47 - qy.1 < 24) := by have := qy.isLt; omega
    apply Prod.ext
    · apply Prod.ext <;> cases bx <;> cases byy <;> simp [ix48, iy48, mkGrid48'] <;> omega
    · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;>
        cases bx <;> cases byy <;> simp [ix48, iy48, mkGrid48', hqx, hqy] <;> omega
  right_inv p := by
    have hxlt : (p.1 0).val < 48 := (ix48 p).isLt
    have hylt : (p.1 1).val < 48 := (iy48 p).isLt
    apply Subtype.ext; funext k; apply Fin.ext
    fin_cases k
    · change ((if decide (24 ≤ (p.1 0).val) then ⟨47 - _, _⟩ else ⟨_, _⟩ : Fin 48).val) =
        (p.1 0).val
      by_cases hx : (p.1 0).val < 24
      · simp [ix48, show ¬(24 ≤ (p.1 0).val) by omega, hx]
      · simp [ix48, show (24 ≤ (p.1 0).val) by omega, hx]; omega
    · change ((if decide (24 ≤ (p.1 1).val) then ⟨47 - _, _⟩ else ⟨_, _⟩ : Fin 48).val) =
        (p.1 1).val
      by_cases hy : (p.1 1).val < 24
      · simp [iy48, show ¬(24 ≤ (p.1 1).val) by omega, hy]
      · simp [iy48, show (24 ≤ (p.1 1).val) by omega, hy]; omega

private lemma sum_circularCutoutMask_of_symm (F : Fin 48 → Fin 48 → ℝ)
    (hx : ∀ x y : Fin 48, F ⟨47 - x.1, by omega⟩ y = F x y)
    (hy : ∀ x y : Fin 48, F x ⟨47 - y.1, by omega⟩ = F x y) :
    ∑ p : circularCutoutMask, F (ix48 p) (iy48 p) =
      4 * ∑ x : Fin 24, ∑ y : Fin 24,
        if inQuadMask x.1 y.1 then F ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ else 0 := by
  have h1 : ∑ p : circularCutoutMask, F (ix48 p) (iy48 p) =
      ∑ z : (Bool × Bool) × quadMaskFin,
        F (ix48 (cutoutQuadEquiv z)) (iy48 (cutoutQuadEquiv z)) :=
    (Fintype.sum_equiv cutoutQuadEquiv _ _ fun _ ↦ rfl).symm
  rw [h1, Fintype.sum_prod_type]
  have hx_eq : ∀ bx byy : Bool, ∀ q : quadMaskFin,
      ix48 (cutoutQuadEquiv ((bx, byy), q)) =
        if bx then ⟨47 - q.1.1.1, by omega⟩ else ⟨q.1.1.1, by omega⟩ := fun bx _ _ ↦ by
    cases bx <;> rfl
  have hy_eq : ∀ bx byy : Bool, ∀ q : quadMaskFin,
      iy48 (cutoutQuadEquiv ((bx, byy), q)) =
        if byy then ⟨47 - q.1.2.1, by omega⟩ else ⟨q.1.2.1, by omega⟩ := fun _ byy _ ↦ by
    cases byy <;> rfl
  have hconst : ∀ b : Bool × Bool,
      ∑ q : quadMaskFin, F (ix48 (cutoutQuadEquiv (b, q))) (iy48 (cutoutQuadEquiv (b, q))) =
        ∑ q : quadMaskFin, F ⟨q.1.1.1, by omega⟩ ⟨q.1.2.1, by omega⟩ := fun ⟨bx, byy⟩ ↦ by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    cases bx <;> cases byy <;> simp only [hx_eq, hy_eq, Bool.false_eq_true, ↓reduceIte]
    · exact hy ⟨q.1.1.1, by omega⟩ ⟨q.1.2.1, by omega⟩
    · exact hx ⟨q.1.1.1, by omega⟩ ⟨q.1.2.1, by omega⟩
    · exact (hx ⟨q.1.1.1, by omega⟩ ⟨47 - q.1.2.1, by omega⟩).trans
        (hy ⟨q.1.1.1, by omega⟩ ⟨q.1.2.1, by omega⟩)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul]
  rw [show ((2 * 2 : ℕ) : ℝ) = 4 by norm_num]
  congr 1
  rw [Finset.sum_coe_sort quadMaskFin (fun q ↦ F ⟨q.1.1, by omega⟩ ⟨q.2.1, by omega⟩),
    quadMaskFin, Finset.sum_filter, Fintype.sum_prod_type]

private lemma inner_eq_gramRat {n : ℕ} (c : Fin n → EuclideanSpace ℝ circularCutoutMask)
    (f : ℕ → ℕ → ℕ → ℤ)
    (hc : ∀ i p, c i p = (f i.1 (ix48 p).1 (iy48 p).1 : ℝ) / 65536)
    (hx : ∀ i j : Fin n, ∀ x y : Fin 48,
      f i.1 (47 - x.1) y.1 * f j.1 (47 - x.1) y.1 = f i.1 x.1 y.1 * f j.1 x.1 y.1)
    (hy : ∀ i j : Fin n, ∀ x y : Fin 48,
      f i.1 x.1 (47 - y.1) * f j.1 x.1 (47 - y.1) = f i.1 x.1 y.1 * f j.1 x.1 y.1)
    (G : List (List ℤ))
    (hG : ∀ i j : Fin n, qDot24 (f i.1) (f j.1) = get2D G i.1 j.1)
    (i j : Fin n) :
    ⟪c i, c j⟫_ℝ = gramRat G n i j := by
  have h1 : ⟪c i, c j⟫_ℝ =
      ∑ p : circularCutoutMask,
        ((f i.1 (ix48 p).1 (iy48 p).1 * f j.1 (ix48 p).1 (iy48 p).1 : ℤ) : ℝ) / 4294967296 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hc i p, hc j p]; push_cast; ring
  rw [h1, sum_circularCutoutMask_of_symm
    (fun x y ↦ ((f i.1 x.1 y.1 * f j.1 x.1 y.1 : ℤ) : ℝ) / 4294967296)
    (fun x y ↦ by simp [hx i j x y]) (fun x y ↦ by simp [hy i j x y])]
  have hsum : (∑ x : Fin 24, ∑ y : Fin 24,
      if inQuadMask x.1 y.1 then ((f i.1 x.1 y.1 * f j.1 x.1 y.1 : ℤ) : ℝ) / 4294967296 else 0) =
      (qDot24 (f i.1) (f j.1) : ℝ) / 4294967296 := by
    rw [qDot24_eq_sumNat, sumNat_eq_sum_fin]
    simp_rw [sumNat_eq_sum_fin, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    cases inQuadMask x.1 y.1 <;> simp
  rw [hsum, hG i j, gramRat_apply]
  ring

/-! ### 2. Sector Vectors, Symmetries, and Operator Decomposition of `kMaskTilde` -/

private noncomputable def SxPerm : circularCutoutMask ≃ circularCutoutMask where
  toFun p := ⟨mkGrid48' ⟨47 - (ix48 p).1, by omega⟩ (iy48 p), by
    rw [mem_circularCutoutMask_mkGrid48', sub47_sq_int (ix48 p).isLt]
    exact (mem_circularCutoutMask p.1).mp p.2⟩
  invFun p := ⟨mkGrid48' ⟨47 - (ix48 p).1, by omega⟩ (iy48 p), by
    rw [mem_circularCutoutMask_mkGrid48', sub47_sq_int (ix48 p).isLt]
    exact (mem_circularCutoutMask p.1).mp p.2⟩
  left_inv p := by
    have h0 : (p.1 0).val < 48 := (ix48 p).isLt
    apply Subtype.ext; funext k; apply Fin.ext
    fin_cases k
    · simp [ix48, mkGrid48']; omega
    · rfl
  right_inv p := by
    have h0 : (p.1 0).val < 48 := (ix48 p).isLt
    apply Subtype.ext; funext k; apply Fin.ext
    fin_cases k
    · simp [ix48, mkGrid48']; omega
    · rfl

private noncomputable def SdPerm : circularCutoutMask ≃ circularCutoutMask where
  toFun p := ⟨mkGrid48' (iy48 p) (ix48 p), by
    rw [mem_circularCutoutMask_mkGrid48', add_comm]
    exact (mem_circularCutoutMask p.1).mp p.2⟩
  invFun p := ⟨mkGrid48' (iy48 p) (ix48 p), by
    rw [mem_circularCutoutMask_mkGrid48', add_comm]
    exact (mem_circularCutoutMask p.1).mp p.2⟩
  left_inv p := by
    apply Subtype.ext; funext k; apply Fin.ext
    fin_cases k <;> rfl
  right_inv p := by
    apply Subtype.ext; funext k; apply Fin.ext
    fin_cases k <;> rfl

private noncomputable def R_op :
    EuclideanSpace ℝ circularCutoutMask ≃ₗᵢ[ℝ] EuclideanSpace ℝ circularCutoutMask :=
  permIsometry rot90CircularCutout

private noncomputable def R2_op :
    EuclideanSpace ℝ circularCutoutMask ≃ₗᵢ[ℝ] EuclideanSpace ℝ circularCutoutMask :=
  R_op.trans R_op

private noncomputable def Sx_op :
    EuclideanSpace ℝ circularCutoutMask ≃ₗᵢ[ℝ] EuclideanSpace ℝ circularCutoutMask :=
  permIsometry SxPerm

private noncomputable def Sd_op :
    EuclideanSpace ℝ circularCutoutMask ≃ₗᵢ[ℝ] EuclideanSpace ℝ circularCutoutMask :=
  permIsometry SdPerm

private lemma ix48_rot90_symm (p : circularCutoutMask) :
    ix48 (rot90CircularCutout.symm p) = iy48 p := by
  have h1 := rot90CircularCutout_one_val (rot90CircularCutout.symm p)
  rw [rot90CircularCutout.apply_symm_apply] at h1
  exact Fin.ext h1.symm

private lemma iy48_rot90_symm (p : circularCutoutMask) :
    iy48 (rot90CircularCutout.symm p) = ⟨47 - (ix48 p).1, by omega⟩ := by
  have h0 := rot90CircularCutout_zero_val (rot90CircularCutout.symm p)
  rw [rot90CircularCutout.apply_symm_apply] at h0
  have hlt : ((rot90CircularCutout.symm p).1 1).val < 48 := by
    simpa only [iy48] using (iy48 (rot90CircularCutout.symm p)).isLt
  have hpx : (p.1 0).val < 48 := by simpa only [ix48] using (ix48 p).isLt
  exact Fin.ext (by change ((rot90CircularCutout.symm p).1 1).val = 47 - (p.1 0).val; omega)

private lemma ix48_SxPerm_symm (p : circularCutoutMask) :
    ix48 (SxPerm.symm p) = ⟨47 - (ix48 p).1, by omega⟩ := rfl

private lemma iy48_SxPerm_symm (p : circularCutoutMask) :
    iy48 (SxPerm.symm p) = iy48 p := rfl

private lemma ix48_SdPerm_symm (p : circularCutoutMask) :
    ix48 (SdPerm.symm p) = iy48 p := rfl

private lemma iy48_SdPerm_symm (p : circularCutoutMask) :
    iy48 (SdPerm.symm p) = ix48 p := rfl

private noncomputable def cESp (k : Fin 10) : EuclideanSpace ℝ circularCutoutMask :=
  let a := (pairLeIdx k.1).1
  let b := (pairLeIdx k.1).2
  let ha : a < 4 := (pairLeIdx_lt k.isLt).1
  let hb : b < 4 := (pairLeIdx_lt k.isLt).2
  WithLp.toLp 2 fun p ↦
    if a = b then ue48Real ⟨a, ha⟩ (ix48 p) * ue48Real ⟨a, ha⟩ (iy48 p)
    else ue48Real ⟨a, ha⟩ (ix48 p) * ue48Real ⟨b, hb⟩ (iy48 p) +
      ue48Real ⟨b, hb⟩ (ix48 p) * ue48Real ⟨a, ha⟩ (iy48 p)

private noncomputable def cESm (k : Fin 6) : EuclideanSpace ℝ circularCutoutMask :=
  let a := (pairLtIdx k.1).1
  let b := (pairLtIdx k.1).2
  let ha : a < 4 := (pairLtIdx_lt k.isLt).1
  let hb : b < 4 := (pairLtIdx_lt k.isLt).2
  WithLp.toLp 2 fun p ↦
    uo48Real ⟨a, ha⟩ (ix48 p) * uo48Real ⟨b, hb⟩ (iy48 p) -
      uo48Real ⟨b, hb⟩ (ix48 p) * uo48Real ⟨a, ha⟩ (iy48 p)

private noncomputable def cASp (k : Fin 10) : EuclideanSpace ℝ circularCutoutMask :=
  let a := (pairLeIdx k.1).1
  let b := (pairLeIdx k.1).2
  let ha : a < 4 := (pairLeIdx_lt k.isLt).1
  let hb : b < 4 := (pairLeIdx_lt k.isLt).2
  WithLp.toLp 2 fun p ↦
    if a = b then uo48Real ⟨a, ha⟩ (ix48 p) * uo48Real ⟨a, ha⟩ (iy48 p)
    else uo48Real ⟨a, ha⟩ (ix48 p) * uo48Real ⟨b, hb⟩ (iy48 p) +
      uo48Real ⟨b, hb⟩ (ix48 p) * uo48Real ⟨a, ha⟩ (iy48 p)

private noncomputable def cASm (k : Fin 6) : EuclideanSpace ℝ circularCutoutMask :=
  let a := (pairLtIdx k.1).1
  let b := (pairLtIdx k.1).2
  let ha : a < 4 := (pairLtIdx_lt k.isLt).1
  let hb : b < 4 := (pairLtIdx_lt k.isLt).2
  WithLp.toLp 2 fun p ↦
    ue48Real ⟨a, ha⟩ (ix48 p) * ue48Real ⟨b, hb⟩ (iy48 p) -
      ue48Real ⟨b, hb⟩ (ix48 p) * ue48Real ⟨a, ha⟩ (iy48 p)

private noncomputable def cOdd (k : Fin 16) : EuclideanSpace ℝ circularCutoutMask :=
  WithLp.toLp 2 fun p ↦
    ue48Real ⟨k.1 / 4, by omega⟩ (ix48 p) * uo48Real ⟨k.1 % 4, by omega⟩ (iy48 p)

private noncomputable def cRodd (k : Fin 16) : EuclideanSpace ℝ circularCutoutMask :=
  R_op (cOdd k)

private lemma R_op_cESp (k : Fin 10) : R_op (cESp k) = cESp k := by
  ext p; simp only [R_op, permIsometry_apply, cESp, ix48_rot90_symm, iy48_rot90_symm]
  split_ifs
  · simp [ue48Real_reflect, mul_comm]
  · simp [ue48Real_reflect]; ring

private lemma Sd_op_cESp (k : Fin 10) : Sd_op (cESp k) = cESp k := by
  ext p; simp only [Sd_op, permIsometry_apply, cESp, ix48_SdPerm_symm, iy48_SdPerm_symm]
  split_ifs <;> ring

private lemma R_op_cESm (k : Fin 6) : R_op (cESm k) = cESm k := by
  ext p; simp only [R_op, permIsometry_apply, cESm, ix48_rot90_symm, iy48_rot90_symm]
  simp [uo48Real_reflect]; ring

private lemma Sd_op_cESm (k : Fin 6) : Sd_op (cESm k) = -cESm k := by
  ext p; simp only [Sd_op, permIsometry_apply, cESm, ix48_SdPerm_symm, iy48_SdPerm_symm]
  simp; ring

private lemma R_op_cASp (k : Fin 10) : R_op (cASp k) = -cASp k := by
  ext p; simp only [R_op, permIsometry_apply, cASp, ix48_rot90_symm, iy48_rot90_symm]
  split_ifs <;> simp [uo48Real_reflect] <;> ring

private lemma Sd_op_cASp (k : Fin 10) : Sd_op (cASp k) = cASp k := by
  ext p; simp only [Sd_op, permIsometry_apply, cASp, ix48_SdPerm_symm, iy48_SdPerm_symm]
  split_ifs <;> ring

private lemma R_op_cASm (k : Fin 6) : R_op (cASm k) = -cASm k := by
  ext p; simp only [R_op, permIsometry_apply, cASm, ix48_rot90_symm, iy48_rot90_symm]
  simp [ue48Real_reflect]; ring

private lemma Sd_op_cASm (k : Fin 6) : Sd_op (cASm k) = -cASm k := by
  ext p; simp only [Sd_op, permIsometry_apply, cASm, ix48_SdPerm_symm, iy48_SdPerm_symm]
  simp; ring

private lemma R_op_sq_cOdd (k : Fin 16) : R_op (R_op (cOdd k)) = -cOdd k := by
  ext p; simp only [R_op, permIsometry_apply, cOdd, ix48_rot90_symm, iy48_rot90_symm]
  simp [ue48Real_reflect, uo48Real_reflect]

private lemma Sx_op_cOdd (k : Fin 16) : Sx_op (cOdd k) = cOdd k := by
  ext p; simp only [Sx_op, permIsometry_apply, cOdd, ix48_SxPerm_symm, iy48_SxPerm_symm]
  simp [ue48Real_reflect]

private lemma R_op_sq_cRodd (k : Fin 16) : R_op (R_op (cRodd k)) = -cRodd k := by
  change R_op (R_op (R_op (cOdd k))) = -R_op (cOdd k)
  rw [R_op_sq_cOdd, map_neg]

private lemma Sx_op_cRodd (k : Fin 16) : Sx_op (cRodd k) = -cRodd k := by
  ext p
  have h1 : ix48 (rot90CircularCutout.symm (SxPerm.symm p)) = iy48 p := by
    rw [ix48_rot90_symm, iy48_SxPerm_symm]
  have h2 : iy48 (rot90CircularCutout.symm (SxPerm.symm p)) = ix48 p := by
    apply Fin.ext
    simp only [iy48_rot90_symm, ix48_SxPerm_symm]
    have := (ix48 p).isLt; omega
  change (cRodd k) (SxPerm.symm p) = -(cRodd k) p
  simp only [cRodd, R_op, permIsometry_apply, cOdd]
  rw [h1, h2, ix48_rot90_symm, iy48_rot90_symm, uo48Real_reflect]
  ring

private lemma inner_eq_zero_of_isom_pm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E ≃ₗᵢ[ℝ] E) {u v : E} (hu : T u = u) (hv : T v = -v) : ⟪u, v⟫_ℝ = 0 := by
  have h := T.inner_map_map u v
  rw [hu, hv, inner_neg_right] at h
  linarith

private noncomputable def tRank {m : ℕ} (c : Fin m → EuclideanSpace ℝ circularCutoutMask)
    (s2 : Fin m → ℝ) (x : EuclideanSpace ℝ circularCutoutMask) :
    EuclideanSpace ℝ circularCutoutMask :=
  ∑ a : Fin m, ((s2 a)⁻¹ * ⟪c a, x⟫_ℝ) • c a

private lemma finset_sum_eucl_apply {I α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ I) (p : I) :
    (∑ a ∈ s, f a) p = ∑ a ∈ s, f a p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma tRank_apply {m : ℕ} (c : Fin m → EuclideanSpace ℝ circularCutoutMask)
    (s2 : Fin m → ℝ) (x : EuclideanSpace ℝ circularCutoutMask) (p : circularCutoutMask) :
    tRank c s2 x p =
      ∑ q : circularCutoutMask, (∑ a : Fin m, (s2 a)⁻¹ * c a p * c a q) * x q := by
  rw [tRank, finset_sum_eucl_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma cRodd_apply (k : Fin 16) (p : circularCutoutMask) :
    cRodd k p = -uo48Real ⟨k.1 % 4, by omega⟩ (ix48 p) * ue48Real ⟨k.1 / 4, by omega⟩ (iy48 p) := by
  simp only [cRodd, R_op, permIsometry_apply, cOdd, ix48_rot90_symm, iy48_rot90_symm,
    uo48Real_reflect]
  ring

private def fin16ProdEquiv : Fin 16 ≃ Fin 4 × Fin 4 where
  toFun k := (⟨k.1 / 4, by omega⟩, ⟨k.1 % 4, by omega⟩)
  invFun ab := ⟨4 * ab.1.1 + ab.2.1, by omega⟩
  left_inv k := Fin.ext (by dsimp; omega)
  right_inv ab := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

private lemma sum_pairs_eq_sum_four (f₁ f₂ g₁ g₂ : Fin 4 → ℝ) :
    (f₁ 0 * g₁ 0) * (f₂ 0 * g₂ 0) + (f₁ 1 * g₁ 1) * (f₂ 1 * g₂ 1) +
      (f₁ 2 * g₁ 2) * (f₂ 2 * g₂ 2) + (f₁ 3 * g₁ 3) * (f₂ 3 * g₂ 3) +
      ((2 : ℝ)⁻¹ * (f₁ 0 * g₁ 1 + f₁ 1 * g₁ 0) * (f₂ 0 * g₂ 1 + f₂ 1 * g₂ 0) +
       (2 : ℝ)⁻¹ * (f₁ 0 * g₁ 2 + f₁ 2 * g₁ 0) * (f₂ 0 * g₂ 2 + f₂ 2 * g₂ 0) +
       (2 : ℝ)⁻¹ * (f₁ 0 * g₁ 3 + f₁ 3 * g₁ 0) * (f₂ 0 * g₂ 3 + f₂ 3 * g₂ 0) +
       (2 : ℝ)⁻¹ * (f₁ 1 * g₁ 2 + f₁ 2 * g₁ 1) * (f₂ 1 * g₂ 2 + f₂ 2 * g₂ 1) +
       (2 : ℝ)⁻¹ * (f₁ 1 * g₁ 3 + f₁ 3 * g₁ 1) * (f₂ 1 * g₂ 3 + f₂ 3 * g₂ 1) +
       (2 : ℝ)⁻¹ * (f₁ 2 * g₁ 3 + f₁ 3 * g₁ 2) * (f₂ 2 * g₂ 3 + f₂ 3 * g₂ 2)) +
      ((2 : ℝ)⁻¹ * (f₁ 0 * g₁ 1 - f₁ 1 * g₁ 0) * (f₂ 0 * g₂ 1 - f₂ 1 * g₂ 0) +
       (2 : ℝ)⁻¹ * (f₁ 0 * g₁ 2 - f₁ 2 * g₁ 0) * (f₂ 0 * g₂ 2 - f₂ 2 * g₂ 0) +
       (2 : ℝ)⁻¹ * (f₁ 0 * g₁ 3 - f₁ 3 * g₁ 0) * (f₂ 0 * g₂ 3 - f₂ 3 * g₂ 0) +
       (2 : ℝ)⁻¹ * (f₁ 1 * g₁ 2 - f₁ 2 * g₁ 1) * (f₂ 1 * g₂ 2 - f₂ 2 * g₂ 1) +
       (2 : ℝ)⁻¹ * (f₁ 1 * g₁ 3 - f₁ 3 * g₁ 1) * (f₂ 1 * g₂ 3 - f₂ 3 * g₂ 1) +
       (2 : ℝ)⁻¹ * (f₁ 2 * g₁ 3 - f₁ 3 * g₁ 2) * (f₂ 2 * g₂ 3 - f₂ 3 * g₂ 2)) =
      ∑ a : Fin 4, ∑ b : Fin 4, f₁ a * f₂ a * (g₁ b * g₂ b) := by
  simp only [Fin.sum_univ_four]
  have hp : ∀ a b c d : ℝ,
      (2 : ℝ)⁻¹ * (a + b) * (c + d) + (2 : ℝ)⁻¹ * (a - b) * (c - d) = a * c + b * d :=
    fun _ _ _ _ ↦ by ring
  linarith [hp (f₁ 0 * g₁ 1) (f₁ 1 * g₁ 0) (f₂ 0 * g₂ 1) (f₂ 1 * g₂ 0),
    hp (f₁ 0 * g₁ 2) (f₁ 2 * g₁ 0) (f₂ 0 * g₂ 2) (f₂ 2 * g₂ 0),
    hp (f₁ 0 * g₁ 3) (f₁ 3 * g₁ 0) (f₂ 0 * g₂ 3) (f₂ 3 * g₂ 0),
    hp (f₁ 1 * g₁ 2) (f₁ 2 * g₁ 1) (f₂ 1 * g₂ 2) (f₂ 2 * g₂ 1),
    hp (f₁ 1 * g₁ 3) (f₁ 3 * g₁ 1) (f₂ 1 * g₂ 3) (f₂ 3 * g₂ 1),
    hp (f₁ 2 * g₁ 3) (f₁ 3 * g₁ 2) (f₂ 2 * g₂ 3) (f₂ 3 * g₂ 2)]

private lemma kMaskTilde_eq_sum_sectors (x : EuclideanSpace ℝ circularCutoutMask) :
    kMaskTilde.toEuclideanLin x =
      tRank cESp (s2Real s2LeInt 10) x + tRank cESm (s2Real s2Const2 6) x +
      tRank cASp (s2Real s2LeInt 10) x + tRank cASm (s2Real s2Const2 6) x +
      tRank cOdd (s2Real s2Const1 16) x + tRank cRodd (s2Real s2Const1 16) x := by
  ext p
  change (∑ q : circularCutoutMask, kMaskTilde p q * x q) = _
  simp only [PiLp.add_apply, tRank_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul]
  congr 1
  rw [kMaskTilde_apply, show (⟨(p.1 0).val, _⟩ : Fin 48) = ix48 p from rfl,
    show (⟨(q.1 0).val, _⟩ : Fin 48) = ix48 q from rfl,
    show (⟨(p.1 1).val, _⟩ : Fin 48) = iy48 p from rfl,
    show (⟨(q.1 1).val, _⟩ : Fin 48) = iy48 q from rfl,
    k1TildeReal_eq_sum, k1TildeReal_eq_sum, Finset.sum_mul_sum]
  have hv10 : (0 : Fin 10).1 = 0 ∧ (1 : Fin 10).1 = 1 ∧ (2 : Fin 10).1 = 2 ∧
      (3 : Fin 10).1 = 3 ∧ (4 : Fin 10).1 = 4 ∧ (5 : Fin 10).1 = 5 ∧
      (6 : Fin 10).1 = 6 ∧ (7 : Fin 10).1 = 7 ∧ (8 : Fin 10).1 = 8 ∧
      (9 : Fin 10).1 = 9 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hv6 : (0 : Fin 6).1 = 0 ∧ (1 : Fin 6).1 = 1 ∧ (2 : Fin 6).1 = 2 ∧
      (3 : Fin 6).1 = 3 ∧ (4 : Fin 6).1 = 4 ∧ (5 : Fin 6).1 = 5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : (∑ a : Fin 10, (s2Real s2LeInt 10 a)⁻¹ * cESp a p * cESp a q) +
      (∑ a : Fin 6, (s2Real s2Const2 6 a)⁻¹ * cASm a p * cASm a q) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        ue48Real a (ix48 p) * ue48Real a (ix48 q) *
          (ue48Real b (iy48 p) * ue48Real b (iy48 q)) := by
    rw [← sum_pairs_eq_sum_four (fun a ↦ ue48Real a (ix48 p)) (fun a ↦ ue48Real a (ix48 q))
      (fun a ↦ ue48Real a (iy48 p)) (fun a ↦ ue48Real a (iy48 q))]
    simp_rw [mul_assoc]
    rw [sum_fin10_s2LeInt_eq, sum_fin6_s2Const2_eq]
    dsimp only [cESp, cASm]
    simp only [hv10.1, hv10.2.1, hv10.2.2.1, hv10.2.2.2.1, hv10.2.2.2.2.1, hv10.2.2.2.2.2.1,
      hv10.2.2.2.2.2.2.1, hv10.2.2.2.2.2.2.2.1, hv10.2.2.2.2.2.2.2.2.1, hv10.2.2.2.2.2.2.2.2.2,
      hv6.1, hv6.2.1, hv6.2.2.1, hv6.2.2.2.1, hv6.2.2.2.2.1, hv6.2.2.2.2.2,
      pairLeIdx_0, pairLeIdx_1, pairLeIdx_2, pairLeIdx_3, pairLeIdx_4, pairLeIdx_5,
      pairLeIdx_6, pairLeIdx_7, pairLeIdx_8, pairLeIdx_9, pairLtIdx_0, pairLtIdx_1,
      pairLtIdx_2, pairLtIdx_3, pairLtIdx_4, pairLtIdx_5]
    norm_num; ring
  have h2 : (∑ a : Fin 10, (s2Real s2LeInt 10 a)⁻¹ * cASp a p * cASp a q) +
      (∑ a : Fin 6, (s2Real s2Const2 6 a)⁻¹ * cESm a p * cESm a q) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        uo48Real a (ix48 p) * uo48Real a (ix48 q) *
          (uo48Real b (iy48 p) * uo48Real b (iy48 q)) := by
    rw [← sum_pairs_eq_sum_four (fun a ↦ uo48Real a (ix48 p)) (fun a ↦ uo48Real a (ix48 q))
      (fun a ↦ uo48Real a (iy48 p)) (fun a ↦ uo48Real a (iy48 q))]
    simp_rw [mul_assoc]
    rw [sum_fin10_s2LeInt_eq, sum_fin6_s2Const2_eq]
    dsimp only [cASp, cESm]
    simp only [hv10.1, hv10.2.1, hv10.2.2.1, hv10.2.2.2.1, hv10.2.2.2.2.1, hv10.2.2.2.2.2.1,
      hv10.2.2.2.2.2.2.1, hv10.2.2.2.2.2.2.2.1, hv10.2.2.2.2.2.2.2.2.1, hv10.2.2.2.2.2.2.2.2.2,
      hv6.1, hv6.2.1, hv6.2.2.1, hv6.2.2.2.1, hv6.2.2.2.2.1, hv6.2.2.2.2.2,
      pairLeIdx_0, pairLeIdx_1, pairLeIdx_2, pairLeIdx_3, pairLeIdx_4, pairLeIdx_5,
      pairLeIdx_6, pairLeIdx_7, pairLeIdx_8, pairLeIdx_9, pairLtIdx_0, pairLtIdx_1,
      pairLtIdx_2, pairLtIdx_3, pairLtIdx_4, pairLtIdx_5]
    norm_num; ring
  have h3 : (∑ a : Fin 16, (s2Real s2Const1 16 a)⁻¹ * cOdd a p * cOdd a q) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        ue48Real a (ix48 p) * ue48Real a (ix48 q) *
          (uo48Real b (iy48 p) * uo48Real b (iy48 q)) := by
    rw [Fintype.sum_equiv fin16ProdEquiv _ (fun ab : Fin 4 × Fin 4 ↦
      ue48Real ab.1 (ix48 p) * ue48Real ab.1 (ix48 q) *
        (uo48Real ab.2 (iy48 p) * uo48Real ab.2 (iy48 q))) (fun k ↦ by
      change (s2Real s2Const1 16 k)⁻¹ *
          (ue48Real ⟨k.1 / 4, _⟩ (ix48 p) * uo48Real ⟨k.1 % 4, _⟩ (iy48 p)) *
          (ue48Real ⟨k.1 / 4, _⟩ (ix48 q) * uo48Real ⟨k.1 % 4, _⟩ (iy48 q)) = _
      rw [s2Real_s2Const1_inv]; simp only [fin16ProdEquiv, Equiv.coe_fn_mk]; ring)]
    exact Fintype.sum_prod_type _
  have h4 : (∑ a : Fin 16, (s2Real s2Const1 16 a)⁻¹ * cRodd a p * cRodd a q) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        uo48Real a (ix48 p) * uo48Real a (ix48 q) *
          (ue48Real b (iy48 p) * ue48Real b (iy48 q)) := by
    rw [Fintype.sum_equiv fin16ProdEquiv _ (fun ab : Fin 4 × Fin 4 ↦
      uo48Real ab.2 (ix48 p) * uo48Real ab.2 (ix48 q) *
        (ue48Real ab.1 (iy48 p) * ue48Real ab.1 (iy48 q))) (fun k ↦ by
      rw [cRodd_apply, cRodd_apply, s2Real_s2Const1_inv]
      simp only [fin16ProdEquiv, Equiv.coe_fn_mk]; ring)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hexp : ∑ x : Fin 4, ∑ y : Fin 4,
      (ue48Real x (ix48 p) * ue48Real x (ix48 q) + uo48Real x (ix48 p) * uo48Real x (ix48 q)) *
      (ue48Real y (iy48 p) * ue48Real y (iy48 q) + uo48Real y (iy48 p) * uo48Real y (iy48 q)) =
      (∑ a : Fin 4, ∑ b : Fin 4,
        ue48Real a (ix48 p) * ue48Real a (ix48 q) *
          (ue48Real b (iy48 p) * ue48Real b (iy48 q))) +
      (∑ a : Fin 4, ∑ b : Fin 4,
        uo48Real a (ix48 p) * uo48Real a (ix48 q) *
          (uo48Real b (iy48 p) * uo48Real b (iy48 q))) +
      (∑ a : Fin 4, ∑ b : Fin 4,
        ue48Real a (ix48 p) * ue48Real a (ix48 q) *
          (uo48Real b (iy48 p) * uo48Real b (iy48 q))) +
      (∑ a : Fin 4, ∑ b : Fin 4,
        uo48Real a (ix48 p) * uo48Real a (ix48 q) *
          (ue48Real b (iy48 p) * ue48Real b (iy48 q))) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    abel
  rw [hexp, ← h1, ← h2, ← h3, ← h4]
  abel

/-! ### 3. Sector Subspaces, Projections, and Spectral Bounds for `kMaskTilde` -/

private lemma inner_cESp (i j : Fin 10) : ⟪cESp i, cESp j⟫_ℝ = gramRat geSpArr 10 i j := by
  refine inner_eq_gramRat cESp fESpInt (fun k p ↦ ?_) (fun a b x y ↦ ?_) (fun a b x y ↦ ?_)
    geSpArr (fun a b ↦ qDot24_eSp_eq a.2 b.2) i j
  · dsimp only [cESp]; rw [fESpInt_apply]
    split_ifs <;> simp [ue48Real_apply] <;> ring
  · have h : ∀ k : Fin 10, fESpInt k.1 (47 - x.1) y.1 = fESpInt k.1 x.1 y.1 := fun k ↦ by
      rw [fESpInt_apply, fESpInt_apply]
      split_ifs <;> simp [ue48Int_reflect ⟨_, (pairLeIdx_lt k.2).1⟩ x,
        ue48Int_reflect ⟨_, (pairLeIdx_lt k.2).2⟩ x]
    rw [h a, h b]
  · have h : ∀ k : Fin 10, fESpInt k.1 x.1 (47 - y.1) = fESpInt k.1 x.1 y.1 := fun k ↦ by
      rw [fESpInt_apply, fESpInt_apply]
      split_ifs <;> simp [ue48Int_reflect ⟨_, (pairLeIdx_lt k.2).1⟩ y,
        ue48Int_reflect ⟨_, (pairLeIdx_lt k.2).2⟩ y]
    rw [h a, h b]

private lemma inner_cESm (i j : Fin 6) : ⟪cESm i, cESm j⟫_ℝ = gramRat geSmArr 6 i j := by
  refine inner_eq_gramRat cESm fESmInt (fun k p ↦ ?_) (fun a b x y ↦ ?_) (fun a b x y ↦ ?_)
    geSmArr (fun a b ↦ qDot24_eSm_eq a.2 b.2) i j
  · dsimp only [cESm]; rw [fESmInt_apply]; simp [uo48Real_apply]; ring
  · have h : ∀ k : Fin 6, fESmInt k.1 (47 - x.1) y.1 = -fESmInt k.1 x.1 y.1 := fun k ↦ by
      rw [fESmInt_apply, fESmInt_apply]
      simp [uo48Int_reflect ⟨_, (pairLtIdx_lt k.2).1⟩ x,
        uo48Int_reflect ⟨_, (pairLtIdx_lt k.2).2⟩ x]; ring
    rw [h a, h b]; ring
  · have h : ∀ k : Fin 6, fESmInt k.1 x.1 (47 - y.1) = -fESmInt k.1 x.1 y.1 := fun k ↦ by
      rw [fESmInt_apply, fESmInt_apply]
      simp [uo48Int_reflect ⟨_, (pairLtIdx_lt k.2).1⟩ y,
        uo48Int_reflect ⟨_, (pairLtIdx_lt k.2).2⟩ y]; ring
    rw [h a, h b]; ring

private lemma inner_cASp (i j : Fin 10) : ⟪cASp i, cASp j⟫_ℝ = gramRat gaSpArr 10 i j := by
  refine inner_eq_gramRat cASp fASpInt (fun k p ↦ ?_) (fun a b x y ↦ ?_) (fun a b x y ↦ ?_)
    gaSpArr (fun a b ↦ qDot24_aSp_eq a.2 b.2) i j
  · dsimp only [cASp]; rw [fASpInt_apply]
    split_ifs <;> simp [uo48Real_apply] <;> ring
  · have h : ∀ k : Fin 10, fASpInt k.1 (47 - x.1) y.1 = -fASpInt k.1 x.1 y.1 := fun k ↦ by
      rw [fASpInt_apply, fASpInt_apply]
      (split_ifs <;> simp [uo48Int_reflect ⟨_, (pairLeIdx_lt k.2).1⟩ x,
        uo48Int_reflect ⟨_, (pairLeIdx_lt k.2).2⟩ x]); ring
    rw [h a, h b]; ring
  · have h : ∀ k : Fin 10, fASpInt k.1 x.1 (47 - y.1) = -fASpInt k.1 x.1 y.1 := fun k ↦ by
      rw [fASpInt_apply, fASpInt_apply]
      (split_ifs <;> simp [uo48Int_reflect ⟨_, (pairLeIdx_lt k.2).1⟩ y,
        uo48Int_reflect ⟨_, (pairLeIdx_lt k.2).2⟩ y]); ring
    rw [h a, h b]; ring

private lemma inner_cASm (i j : Fin 6) : ⟪cASm i, cASm j⟫_ℝ = gramRat gaSmArr 6 i j := by
  refine inner_eq_gramRat cASm fASmInt (fun k p ↦ ?_) (fun a b x y ↦ ?_) (fun a b x y ↦ ?_)
    gaSmArr (fun a b ↦ qDot24_aSm_eq a.2 b.2) i j
  · dsimp only [cASm]; rw [fASmInt_apply]; simp [ue48Real_apply]; ring
  · have h : ∀ k : Fin 6, fASmInt k.1 (47 - x.1) y.1 = fASmInt k.1 x.1 y.1 := fun k ↦ by
      rw [fASmInt_apply, fASmInt_apply]
      simp [ue48Int_reflect ⟨_, (pairLtIdx_lt k.2).1⟩ x,
        ue48Int_reflect ⟨_, (pairLtIdx_lt k.2).2⟩ x]
    rw [h a, h b]
  · have h : ∀ k : Fin 6, fASmInt k.1 x.1 (47 - y.1) = fASmInt k.1 x.1 y.1 := fun k ↦ by
      rw [fASmInt_apply, fASmInt_apply]
      simp [ue48Int_reflect ⟨_, (pairLtIdx_lt k.2).1⟩ y,
        ue48Int_reflect ⟨_, (pairLtIdx_lt k.2).2⟩ y]
    rw [h a, h b]

private lemma inner_cOdd (i j : Fin 16) : ⟪cOdd i, cOdd j⟫_ℝ = gramRat goddArr 16 i j := by
  refine inner_eq_gramRat cOdd fOddInt (fun k p ↦ ?_) (fun a b x y ↦ ?_) (fun a b x y ↦ ?_)
    goddArr (fun a b ↦ qDot24_odd_eq a.2 b.2) i j
  · dsimp only [cOdd]; rw [fOddInt_apply]
    simp [ue48Real_apply, uo48Real_apply]; ring
  · have h : ∀ k : Fin 16, fOddInt k.1 (47 - x.1) y.1 = fOddInt k.1 x.1 y.1 := fun k ↦ by
      rw [fOddInt_apply, fOddInt_apply]
      simp [ue48Int_reflect ⟨k.1 / 4, by omega⟩ x]
    rw [h a, h b]
  · have h : ∀ k : Fin 16, fOddInt k.1 x.1 (47 - y.1) = -fOddInt k.1 x.1 y.1 := fun k ↦ by
      rw [fOddInt_apply, fOddInt_apply]
      simp [uo48Int_reflect ⟨k.1 % 4, by omega⟩ y]
    rw [h a, h b]; ring

private noncomputable def M_eSp : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
  Submodule.span ℝ (Set.range cESp)

private noncomputable def M_eSm : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
  Submodule.span ℝ (Set.range cESm)

private noncomputable def M_aSp : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
  Submodule.span ℝ (Set.range cASp)

private noncomputable def M_aSm : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
  Submodule.span ℝ (Set.range cASm)

private noncomputable def M_odd : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
  Submodule.span ℝ (Set.range cOdd)

private noncomputable def M_Rodd : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
  Submodule.span ℝ (Set.range cRodd)

private lemma span_range_map_eq {α : Type*}
    (T : EuclideanSpace ℝ circularCutoutMask ≃ₗᵢ[ℝ] EuclideanSpace ℝ circularCutoutMask)
    (c : α → EuclideanSpace ℝ circularCutoutMask) (s : ℝ) (hc : ∀ k, T (c k) = s • c k) :
    ∀ v ∈ Submodule.span ℝ (Set.range c), T v = s • v := by
  intro v hv
  refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ hk ▸ hc k)
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, smul_add])
    (fun r _ _ ha ↦ by rw [map_smul, ha, smul_comm]) hv

private lemma R2_op_apply (v : EuclideanSpace ℝ circularCutoutMask) : R2_op v = R_op (R_op v) := rfl

private lemma M_eSp_symm {v : EuclideanSpace ℝ circularCutoutMask} (hv : v ∈ M_eSp) :
    R_op v = v ∧ Sd_op v = v ∧ R2_op v = v := by
  have hR : R_op v = v := by
    simpa using span_range_map_eq R_op cESp 1 (fun k ↦ by simpa using R_op_cESp k) v hv
  have hSd : Sd_op v = v := by
    simpa using span_range_map_eq Sd_op cESp 1 (fun k ↦ by simpa using Sd_op_cESp k) v hv
  exact ⟨hR, hSd, by rw [R2_op_apply, hR, hR]⟩

private lemma M_eSm_symm {v : EuclideanSpace ℝ circularCutoutMask} (hv : v ∈ M_eSm) :
    R_op v = v ∧ Sd_op v = -v ∧ R2_op v = v := by
  have hR : R_op v = v := by
    simpa using span_range_map_eq R_op cESm 1 (fun k ↦ by simpa using R_op_cESm k) v hv
  have hSd : Sd_op v = -v := by
    simpa using span_range_map_eq Sd_op cESm (-1) (fun k ↦ by simpa using Sd_op_cESm k) v hv
  exact ⟨hR, hSd, by rw [R2_op_apply, hR, hR]⟩

private lemma M_aSp_symm {v : EuclideanSpace ℝ circularCutoutMask} (hv : v ∈ M_aSp) :
    R_op v = -v ∧ Sd_op v = v ∧ R2_op v = v := by
  have hR : R_op v = -v := by
    simpa using span_range_map_eq R_op cASp (-1) (fun k ↦ by simpa using R_op_cASp k) v hv
  have hSd : Sd_op v = v := by
    simpa using span_range_map_eq Sd_op cASp 1 (fun k ↦ by simpa using Sd_op_cASp k) v hv
  exact ⟨hR, hSd, by rw [R2_op_apply, hR, map_neg, hR, neg_neg]⟩

private lemma M_aSm_symm {v : EuclideanSpace ℝ circularCutoutMask} (hv : v ∈ M_aSm) :
    R_op v = -v ∧ Sd_op v = -v ∧ R2_op v = v := by
  have hR : R_op v = -v := by
    simpa using span_range_map_eq R_op cASm (-1) (fun k ↦ by simpa using R_op_cASm k) v hv
  have hSd : Sd_op v = -v := by
    simpa using span_range_map_eq Sd_op cASm (-1) (fun k ↦ by simpa using Sd_op_cASm k) v hv
  exact ⟨hR, hSd, by rw [R2_op_apply, hR, map_neg, hR, neg_neg]⟩

private lemma M_odd_symm {v : EuclideanSpace ℝ circularCutoutMask} (hv : v ∈ M_odd) :
    R2_op v = -v ∧ Sx_op v = v := by
  have hR2 : R2_op v = -v := by
    simpa using span_range_map_eq R2_op cOdd (-1)
      (fun k ↦ by rw [R2_op_apply]; simpa using R_op_sq_cOdd k) v hv
  have hSx : Sx_op v = v := by
    simpa using span_range_map_eq Sx_op cOdd 1 (fun k ↦ by simpa using Sx_op_cOdd k) v hv
  exact ⟨hR2, hSx⟩

private lemma M_Rodd_symm {v : EuclideanSpace ℝ circularCutoutMask} (hv : v ∈ M_Rodd) :
    R2_op v = -v ∧ Sx_op v = -v := by
  have hR2 : R2_op v = -v := by
    simpa using span_range_map_eq R2_op cRodd (-1)
      (fun k ↦ by rw [R2_op_apply]; simpa using R_op_sq_cRodd k) v hv
  have hSx : Sx_op v = -v := by
    simpa using span_range_map_eq Sx_op cRodd (-1) (fun k ↦ by simpa using Sx_op_cRodd k) v hv
  exact ⟨hR2, hSx⟩

private noncomputable def sectorSub (k : Fin 6) :
    Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
  match k with
  | 0 => M_eSp
  | 1 => M_eSm
  | 2 => M_aSp
  | 3 => M_aSm
  | 4 => M_odd
  | 5 => M_Rodd

private lemma sectorSub_orth {i j : Fin 6} (hij : i ≠ j)
    {u v : EuclideanSpace ℝ circularCutoutMask} (hu : u ∈ sectorSub i) (hv : v ∈ sectorSub j) :
    ⟪u, v⟫_ℝ = 0 := by
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> dsimp only [sectorSub] at hu hv
  · exact inner_eq_zero_of_isom_pm Sd_op (M_eSp_symm hu).2.1 (M_eSm_symm hv).2.1
  · exact inner_eq_zero_of_isom_pm R_op (M_eSp_symm hu).1 (M_aSp_symm hv).1
  · exact inner_eq_zero_of_isom_pm R_op (M_eSp_symm hu).1 (M_aSm_symm hv).1
  · exact inner_eq_zero_of_isom_pm R2_op (M_eSp_symm hu).2.2 (M_odd_symm hv).1
  · exact inner_eq_zero_of_isom_pm R2_op (M_eSp_symm hu).2.2 (M_Rodd_symm hv).1
  · rw [real_inner_comm]
    exact inner_eq_zero_of_isom_pm Sd_op (M_eSp_symm hv).2.1 (M_eSm_symm hu).2.1
  · exact inner_eq_zero_of_isom_pm R_op (M_eSm_symm hu).1 (M_aSp_symm hv).1
  · exact inner_eq_zero_of_isom_pm R_op (M_eSm_symm hu).1 (M_aSm_symm hv).1
  · exact inner_eq_zero_of_isom_pm R2_op (M_eSm_symm hu).2.2 (M_odd_symm hv).1
  · exact inner_eq_zero_of_isom_pm R2_op (M_eSm_symm hu).2.2 (M_Rodd_symm hv).1
  · rw [real_inner_comm]; exact inner_eq_zero_of_isom_pm R_op (M_eSp_symm hv).1 (M_aSp_symm hu).1
  · rw [real_inner_comm]; exact inner_eq_zero_of_isom_pm R_op (M_eSm_symm hv).1 (M_aSp_symm hu).1
  · exact inner_eq_zero_of_isom_pm Sd_op (M_aSp_symm hu).2.1 (M_aSm_symm hv).2.1
  · exact inner_eq_zero_of_isom_pm R2_op (M_aSp_symm hu).2.2 (M_odd_symm hv).1
  · exact inner_eq_zero_of_isom_pm R2_op (M_aSp_symm hu).2.2 (M_Rodd_symm hv).1
  · rw [real_inner_comm]; exact inner_eq_zero_of_isom_pm R_op (M_eSp_symm hv).1 (M_aSm_symm hu).1
  · rw [real_inner_comm]; exact inner_eq_zero_of_isom_pm R_op (M_eSm_symm hv).1 (M_aSm_symm hu).1
  · rw [real_inner_comm]
    exact inner_eq_zero_of_isom_pm Sd_op (M_aSp_symm hv).2.1 (M_aSm_symm hu).2.1
  · exact inner_eq_zero_of_isom_pm R2_op (M_aSm_symm hu).2.2 (M_odd_symm hv).1
  · exact inner_eq_zero_of_isom_pm R2_op (M_aSm_symm hu).2.2 (M_Rodd_symm hv).1
  · rw [real_inner_comm]; exact inner_eq_zero_of_isom_pm R2_op (M_eSp_symm hv).2.2 (M_odd_symm hu).1
  · rw [real_inner_comm]; exact inner_eq_zero_of_isom_pm R2_op (M_eSm_symm hv).2.2 (M_odd_symm hu).1
  · rw [real_inner_comm]; exact inner_eq_zero_of_isom_pm R2_op (M_aSp_symm hv).2.2 (M_odd_symm hu).1
  · rw [real_inner_comm]; exact inner_eq_zero_of_isom_pm R2_op (M_aSm_symm hv).2.2 (M_odd_symm hu).1
  · exact inner_eq_zero_of_isom_pm Sx_op (M_odd_symm hu).2 (M_Rodd_symm hv).2
  · rw [real_inner_comm]
    exact inner_eq_zero_of_isom_pm R2_op (M_eSp_symm hv).2.2 (M_Rodd_symm hu).1
  · rw [real_inner_comm]
    exact inner_eq_zero_of_isom_pm R2_op (M_eSm_symm hv).2.2 (M_Rodd_symm hu).1
  · rw [real_inner_comm]
    exact inner_eq_zero_of_isom_pm R2_op (M_aSp_symm hv).2.2 (M_Rodd_symm hu).1
  · rw [real_inner_comm]
    exact inner_eq_zero_of_isom_pm R2_op (M_aSm_symm hv).2.2 (M_Rodd_symm hu).1
  · rw [real_inner_comm]; exact inner_eq_zero_of_isom_pm Sx_op (M_odd_symm hv).2 (M_Rodd_symm hu).2

private lemma tRank_mem {m : ℕ} (c : Fin m → EuclideanSpace ℝ circularCutoutMask)
    (s2 : Fin m → ℝ) (x : EuclideanSpace ℝ circularCutoutMask) :
    tRank c s2 x ∈ Submodule.span ℝ (Set.range c) :=
  Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma inner_tRank_starProjection {m : ℕ}
    (c : Fin m → EuclideanSpace ℝ circularCutoutMask) (s2 : Fin m → ℝ)
    (x : EuclideanSpace ℝ circularCutoutMask) :
    let M := Submodule.span ℝ (Set.range c)
    ⟪x, tRank c s2 x⟫_ℝ = ⟪M.starProjection x, tRank c s2 (M.starProjection x)⟫_ℝ := by
  intro M
  have htr : tRank c s2 (M.starProjection x) = tRank c s2 x := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h0 := Submodule.starProjection_inner_eq_zero (K := M) x (c a)
      (Submodule.subset_span ⟨a, rfl⟩)
    rw [real_inner_comm, inner_sub_right] at h0
    rw [show ⟪c a, M.starProjection x⟫_ℝ = ⟪c a, x⟫_ℝ by linarith]
  rw [← htr]
  have h1 := Submodule.starProjection_inner_eq_zero (K := M) x (tRank c s2 (M.starProjection x))
    (tRank_mem c s2 (M.starProjection x))
  rw [inner_sub_left] at h1
  linarith

private lemma sum_sq_starProjection_sector_le (x : EuclideanSpace ℝ circularCutoutMask) :
    ∑ k : Fin 6, ‖(sectorSub k).starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p : Fin 6 → EuclideanSpace ℝ circularCutoutMask := fun k ↦ (sectorSub k).starProjection x
  have horth : ∀ i j : Fin 6, i ≠ j → ⟪p i, p j⟫_ℝ = 0 := fun i j hij ↦
    sectorSub_orth hij (Submodule.starProjection_apply_mem _ x)
      (Submodule.starProjection_apply_mem _ x)
  have hsum_norm : ‖∑ k : Fin 6, p k‖ ^ 2 = ∑ k : Fin 6, ‖p k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq _
    · intro j _ hji; exact horth i j hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let r := x - ∑ k : Fin 6, p k
  have hr_orth : ⟪∑ k : Fin 6, p k, r⟫_ℝ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show r = (x - p i) - ∑ j ∈ Finset.univ.erase i, p j by
      simp only [r, ← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)]; abel]
    have h0 : ⟪p i, x - p i⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero x (p i) (Submodule.starProjection_apply_mem _ x)
    rw [inner_sub_right, h0, zero_sub, inner_sum,
      Finset.sum_eq_zero (fun j hj ↦ horth i j (Finset.ne_of_mem_erase hj).symm), neg_zero]
  have hx_eq : x = (∑ k : Fin 6, p k) + r := by simp [r]
  have hpyth : ‖x‖ ^ 2 = ‖∑ k : Fin 6, p k‖ ^ 2 + ‖r‖ ^ 2 := by
    conv_lhs => rw [hx_eq]
    rw [norm_add_sq_real, hr_orth, mul_zero, add_zero]
  rw [hpyth, hsum_norm]
  linarith [sq_nonneg ‖r‖]

private lemma tRank_zero {m : ℕ} (c : Fin m → EuclideanSpace ℝ circularCutoutMask)
    (s2 : Fin m → ℝ) : tRank c s2 0 = 0 := by
  simp [tRank]

private lemma tRank_cRodd_R_op (x : EuclideanSpace ℝ circularCutoutMask) :
    tRank cRodd (s2Real s2Const1 16) (R_op x) = R_op (tRank cOdd (s2Real s2Const1 16) x) := by
  simp only [tRank, map_sum, map_smul, cRodd, R_op.inner_map_map]

private lemma M_Rodd_eq_map :
    M_Rodd = M_odd.map R_op.toLinearMap := by
  ext v; constructor <;> intro hv
  · refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ Submodule.smul_mem _ r ha) hv
    rw [← hk]; exact ⟨cOdd k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hw
    rw [← hk]; exact Submodule.subset_span ⟨k, rfl⟩

private lemma sum_smul_mem_span {n : ℕ} (c : Fin n → EuclideanSpace ℝ circularCutoutMask)
    (w : Fin n → ℝ) : ∑ a, w a • c a ∈ Submodule.span ℝ (Set.range c) :=
  Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma kMaskTilde_lower_sectors :
    ∃ (v_eSp v_aSp v_aSm v_odd0 : EuclideanSpace ℝ circularCutoutMask)
      (V_odd2 : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask)),
      v_eSp ∈ M_eSp ∧ v_eSp ≠ 0 ∧
        (∀ x ∈ Submodule.span ℝ {v_eSp}, 190 * ‖x‖ ^ 2 ≤ ⟪x, tRank cESp (s2Real s2LeInt 10) x⟫_ℝ) ∧
      v_aSp ∈ M_aSp ∧ v_aSp ≠ 0 ∧
        (∀ x ∈ Submodule.span ℝ {v_aSp}, 150 * ‖x‖ ^ 2 ≤ ⟪x, tRank cASp (s2Real s2LeInt 10) x⟫_ℝ) ∧
      v_aSm ∈ M_aSm ∧ v_aSm ≠ 0 ∧
        (∀ x ∈ Submodule.span ℝ {v_aSm}, 130 * ‖x‖ ^ 2 ≤ ⟪x, tRank cASm (s2Real s2Const2 6) x⟫_ℝ) ∧
      v_odd0 ∈ M_odd ∧ v_odd0 ≠ 0 ∧
        (∀ x ∈ Submodule.span ℝ {v_odd0},
          180 * ‖x‖ ^ 2 ≤ ⟪x, tRank cOdd (s2Real s2Const1 16) x⟫_ℝ) ∧
      V_odd2 ≤ M_odd ∧ Module.finrank ℝ V_odd2 = 2 ∧
        (∀ x ∈ V_odd2, 104 * ‖x‖ ^ 2 ≤ ⟪x, tRank cOdd (s2Real s2Const1 16) x⟫_ℝ) := by
  have he := rankOneSum_lower_bound cESp (s2Real s2LeInt 10) geSp_isSymm inner_cESp
    (fun _ ↦ vecFromList zeSpArr 10) lower_eSp_cert.1 lower_eSp_cert.2
  have ha := rankOneSum_lower_bound cASp (s2Real s2LeInt 10) gaSp_isSymm inner_cASp
    (fun _ ↦ vecFromList zaSpArr 10) lower_aSp_cert.1 lower_aSp_cert.2
  have ham := rankOneSum_lower_bound cASm (s2Real s2Const2 6) gaSm_isSymm inner_cASm
    (fun _ ↦ vecFromList zaSmArr 6) lower_aSm_cert.1 lower_aSm_cert.2
  have ho0 := rankOneSum_lower_bound cOdd (s2Real s2Const1 16) godd_isSymm inner_cOdd
    (fun _ ↦ vecFromList z0oddArr 16) lower_odd0_cert.1 lower_odd0_cert.2
  have ho2 := rankOneSum_lower_bound cOdd (s2Real s2Const1 16) godd_isSymm inner_cOdd
    (fun r a ↦ (get2D ZoddArr r.1 a.1 : ℝ)) lower_odd2_cert.1 lower_odd2_cert.2
  set v_eSp := ∑ a, vecFromList zeSpArr 10 a • cESp a
  set v_aSp := ∑ a, vecFromList zaSpArr 10 a • cASp a
  set v_aSm := ∑ a, vecFromList zaSmArr 6 a • cASm a
  set v_odd0 := ∑ a, vecFromList z0oddArr 16 a • cOdd a
  set v2 : Fin 2 → EuclideanSpace ℝ circularCutoutMask :=
    fun r ↦ ∑ a, (get2D ZoddArr r.1 a.1 : ℝ) • cOdd a
  have hne1 : ∀ v : EuclideanSpace ℝ circularCutoutMask,
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ v))) = 1 → v ≠ 0 := by
    intro v hdim hv0
    rw [hv0, Set.range_const, Submodule.span_zero_singleton, finrank_bot] at hdim
    exact absurd hdim (by decide)
  refine ⟨v_eSp, v_aSp, v_aSm, v_odd0, Submodule.span ℝ (Set.range v2),
    sum_smul_mem_span cESp _, hne1 v_eSp he.1,
    fun x hx ↦ he.2 x (by simpa only [Set.range_const] using hx),
    sum_smul_mem_span cASp _, hne1 v_aSp ha.1,
    fun x hx ↦ ha.2 x (by simpa only [Set.range_const] using hx),
    sum_smul_mem_span cASm _, hne1 v_aSm ham.1,
    fun x hx ↦ ham.2 x (by simpa only [Set.range_const] using hx),
    sum_smul_mem_span cOdd _, hne1 v_odd0 ho0.1,
    fun x hx ↦ ho0.2 x (by simpa only [Set.range_const] using hx),
    ?_, ho2.1, ho2.2⟩
  rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact sum_smul_mem_span cOdd _

private lemma kMaskTilde_upper_sectors :
    ∃ (w_eSp w_aSp w_aSm w_odd : EuclideanSpace ℝ circularCutoutMask),
      w_eSp ∈ M_eSp ∧
        (∀ x ∈ (Submodule.span ℝ {w_eSp})ᗮ,
          ⟪x, tRank cESp (s2Real s2LeInt 10) x⟫_ℝ ≤ 90 * ‖x‖ ^ 2) ∧
      (∀ x, ⟪x, tRank cESm (s2Real s2Const2 6) x⟫_ℝ ≤ 90 * ‖x‖ ^ 2) ∧
      w_aSp ∈ M_aSp ∧
        (∀ x ∈ (Submodule.span ℝ {w_aSp})ᗮ,
          ⟪x, tRank cASp (s2Real s2LeInt 10) x⟫_ℝ ≤ 62 * ‖x‖ ^ 2) ∧
      w_aSm ∈ M_aSm ∧
        (∀ x ∈ (Submodule.span ℝ {w_aSm})ᗮ,
          ⟪x, tRank cASm (s2Real s2Const2 6) x⟫_ℝ ≤ 38 * ‖x‖ ^ 2) ∧
      w_odd ∈ M_odd ∧
        (∀ x ∈ (Submodule.span ℝ {w_odd})ᗮ,
          ⟪x, tRank cOdd (s2Real s2Const1 16) x⟫_ℝ ≤ 113 * ‖x‖ ^ 2) := by
  have hs2_le : ∀ a : Fin 10, 0 < s2Real s2LeInt 10 a := s2Real_s2LeInt_pos
  have hs2_c2 : ∀ a : Fin 6, 0 < s2Real s2Const2 6 a := s2Real_s2Const2_pos 6
  have hs2_c1 : ∀ a : Fin 16, 0 < s2Real s2Const1 16 a := s2Real_s2Const1_pos 16
  have hue := rankOneSum_upper_bound cESp (s2Real s2LeInt 10) hs2_le inner_cESp
    (fun _ ↦ vecFromList ueSpArr 10) (fun _ ↦ (17 : ℝ) / (c4eSp : ℝ)) (by norm_num) upper_eSp_cert
  have hua := rankOneSum_upper_bound cASp (s2Real s2LeInt 10) hs2_le inner_cASp
    (fun _ ↦ vecFromList uaSpArr 10) (fun _ ↦ (14 : ℝ) / (c4aSp : ℝ)) (by norm_num) upper_aSp_cert
  have huam := rankOneSum_upper_bound cASm (s2Real s2Const2 6) hs2_c2 inner_cASm
    (fun _ ↦ vecFromList uaSmArr 6) (fun _ ↦ (12 : ℝ) / (c4aSm : ℝ)) (by norm_num) upper_aSm_cert
  have huo := rankOneSum_upper_bound cOdd (s2Real s2Const1 16) hs2_c1 inner_cOdd
    (fun _ ↦ vecFromList uoddArr 16) (fun _ ↦ (8 : ℝ) / (c4odd : ℝ)) (by norm_num) upper_odd_cert
  have htr_esm : ∑ a : Fin 6, (s2Real s2Const2 6 a)⁻¹ * ‖cESm a‖ ^ 2 ≤ 90 := by
    have hnorm : ∀ a : Fin 6, ‖cESm a‖ ^ 2 = gramRat geSmArr 6 a a := fun a ↦ by
      rw [← real_inner_self_eq_norm_sq, inner_cESm a a]
    simp_rw [hnorm]
    exact eSm_trace_cert
  have hesm := rankOneSum_trace_bound cESm (s2Real s2Const2 6) hs2_c2 htr_esm
  set w_eSp := ∑ a, (vecFromList ueSpArr 10 a * (s2Real s2LeInt 10 a)⁻¹) • cESp a
  set w_aSp := ∑ a, (vecFromList uaSpArr 10 a * (s2Real s2LeInt 10 a)⁻¹) • cASp a
  set w_aSm := ∑ a, (vecFromList uaSmArr 6 a * (s2Real s2Const2 6 a)⁻¹) • cASm a
  set w_odd := ∑ a, (vecFromList uoddArr 16 a * (s2Real s2Const1 16 a)⁻¹) • cOdd a
  refine ⟨w_eSp, w_aSp, w_aSm, w_odd,
    sum_smul_mem_span cESp _, fun x hx ↦ hue.2 x (by simpa only [Set.range_const] using hx), hesm,
    sum_smul_mem_span cASp _, fun x hx ↦ hua.2 x (by simpa only [Set.range_const] using hx),
    sum_smul_mem_span cASm _, fun x hx ↦ huam.2 x (by simpa only [Set.range_const] using hx),
    sum_smul_mem_span cOdd _, fun x hx ↦ huo.2 x (by simpa only [Set.range_const] using hx)⟩

/-! ### 4. Certification of `λ₆ = λ₇` on `circularCutoutMask` -/

private noncomputable def W_plus : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) where
  carrier := {v | R_op (R_op v) = v}
  add_mem' ha hb := by change R_op (R_op (_ + _)) = _; rw [map_add, map_add, ha, hb]
  zero_mem' := by simp
  smul_mem' r _ hv := by change R_op (R_op (_ • _)) = _; rw [map_smul, map_smul, hv]

private lemma kMask_rot90_eq (i j : circularCutoutMask) :
    let K_mask := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)
    K_mask (rot90CircularCutout i) (rot90CircularCutout j) = K_mask i j := by
  intro K_mask
  have hi1 : (i.1 1).val < 48 := by rw [← grid48x48_shape 1]; exact (i.1 1).isLt
  have hj1 : (j.1 1).val < 48 := by rw [← grid48x48_shape 1]; exact (j.1 1).isLt
  simp only [K_mask, maskedCovMatrix_apply, squaredExpKernel_def]
  have hnsq :
      ‖WithLp.toLp 2 (grid48x48.cellPoint (rot90CircularCutout i).1 -
          grid48x48.cellPoint (rot90CircularCutout j).1)‖ ^ 2 =
        ‖WithLp.toLp 2 (grid48x48.cellPoint i.1 - grid48x48.cellPoint j.1)‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Pi.sub_apply, cellPoint_apply,
      rot90CircularCutout_zero_val, rot90CircularCutout_one_val, grid48x48_spacing]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hnsq]

private lemma rot90CircularCutout_pow_four (p : circularCutoutMask) :
    rot90CircularCutout (rot90CircularCutout (rot90CircularCutout (rot90CircularCutout p))) =
      p := by
  apply Subtype.ext; ext k
  have hi0 : (p.1 0).val < 48 := by rw [← grid48x48_shape 0]; exact (p.1 0).isLt
  have hi1 : (p.1 1).val < 48 := by rw [← grid48x48_shape 1]; exact (p.1 1).isLt
  fin_cases k <;> dsimp only <;>
    simp only [Fin.zero_eta, Fin.mk_one, rot90CircularCutout_zero_val,
      rot90CircularCutout_one_val] <;> omega

private lemma R_op_pow_four (v : EuclideanSpace ℝ circularCutoutMask) :
    R_op (R_op (R_op (R_op v))) = v := by
  ext p
  change v.ofLp (rot90CircularCutout.symm (rot90CircularCutout.symm
    (rot90CircularCutout.symm (rot90CircularCutout.symm p)))) = v.ofLp p
  exact congrArg v.ofLp (by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, Equiv.symm_apply_eq, Equiv.symm_apply_eq,
      rot90CircularCutout_pow_four])

private lemma finrank_sup_of_orth
    (A B : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask))
    (hAB : ∀ u ∈ A, ∀ v ∈ B, ⟪u, v⟫_ℝ = 0) :
    Module.finrank ℝ ↥(A ⊔ B) = Module.finrank ℝ ↥A + Module.finrank ℝ ↥B := by
  have hinf : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
    have h0 := hAB x hxA x hxB
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
    simp [h0]
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hinf, finrank_bot, add_zero] at h
  exact h

private lemma inner_kMask_sub_kMaskTilde (x : EuclideanSpace ℝ circularCutoutMask) :
    let K_mask := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)
    |⟪x, K_mask.toEuclideanLin x⟫_ℝ - ⟪x, kMaskTilde.toEuclideanLin x⟫_ℝ| ≤ 4 * ‖x‖ ^ 2 := by
  intro K_mask
  have h := kMask_sub_kMaskTilde_bound x
  have heq : ⟪x, K_mask.toEuclideanLin x⟫_ℝ - ⟪x, kMaskTilde.toEuclideanLin x⟫_ℝ =
      x.ofLp ⬝ᵥ ((K_mask - kMaskTilde) *ᵥ x.ofLp) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      Matrix.sub_mulVec, dotProduct_sub]
    rw [dotProduct_comm _ x.ofLp, dotProduct_comm _ x.ofLp]
  rw [heq]
  exact h

private lemma inner_kMaskTilde_eq_sum (x : EuclideanSpace ℝ circularCutoutMask) :
    ⟪x, kMaskTilde.toEuclideanLin x⟫_ℝ =
      ⟪(sectorSub 0).starProjection x,
        tRank cESp (s2Real s2LeInt 10) ((sectorSub 0).starProjection x)⟫_ℝ +
      ⟪(sectorSub 1).starProjection x,
        tRank cESm (s2Real s2Const2 6) ((sectorSub 1).starProjection x)⟫_ℝ +
      ⟪(sectorSub 2).starProjection x,
        tRank cASp (s2Real s2LeInt 10) ((sectorSub 2).starProjection x)⟫_ℝ +
      ⟪(sectorSub 3).starProjection x,
        tRank cASm (s2Real s2Const2 6) ((sectorSub 3).starProjection x)⟫_ℝ +
      ⟪(sectorSub 4).starProjection x,
        tRank cOdd (s2Real s2Const1 16) ((sectorSub 4).starProjection x)⟫_ℝ +
      ⟪(sectorSub 5).starProjection x,
        tRank cRodd (s2Real s2Const1 16) ((sectorSub 5).starProjection x)⟫_ℝ := by
  rw [kMaskTilde_eq_sum_sectors, inner_add_right, inner_add_right, inner_add_right,
    inner_add_right, inner_add_right]
  rw [inner_tRank_starProjection cESp, inner_tRank_starProjection cESm,
    inner_tRank_starProjection cASp, inner_tRank_starProjection cASm,
    inner_tRank_starProjection cOdd, inner_tRank_starProjection cRodd]
  rfl

private lemma starProjection_sector_sum_eq {x : EuclideanSpace ℝ circularCutoutMask}
    {a : Fin 6 → EuclideanSpace ℝ circularCutoutMask} (ha : ∀ k, a k ∈ sectorSub k)
    (hx : x = ∑ k : Fin 6, a k) (j : Fin 6) :
    (sectorSub j).starProjection x = a j := by
  have hdiff : x - a j = ∑ k ∈ Finset.univ.erase j, a k := by
    rw [hx, ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)]
    abel
  have hzero : (sectorSub j).starProjection (x - a j) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro y hy
    rw [hdiff, inner_sum]
    exact Finset.sum_eq_zero fun k hk ↦
      sectorSub_orth (Finset.ne_of_mem_erase hk).symm hy (ha k)
  rw [show x = a j + (x - a j) by abel, map_add, hzero, add_zero,
    Submodule.starProjection_eq_self_iff.mpr (ha j)]

private lemma norm_sq_sum_sectors {x : EuclideanSpace ℝ circularCutoutMask}
    {a : Fin 6 → EuclideanSpace ℝ circularCutoutMask} (ha : ∀ k, a k ∈ sectorSub k)
    (hx : x = ∑ k : Fin 6, a k) :
    ‖x‖ ^ 2 = ∑ k : Fin 6, ‖a k‖ ^ 2 := by
  rw [hx, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq _
  · intro j _ hji; exact sectorSub_orth hji.symm (ha i) (ha j)
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma starProjection_sector_orth_mem {S : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask)}
    {x w : EuclideanSpace ℝ circularCutoutMask} {k : Fin 6}
    (hx : x ∈ Sᗮ) (hwS : w ∈ S) (hwk : w ∈ sectorSub k) :
    (sectorSub k).starProjection x ∈ (Submodule.span ℝ {w})ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [inner_smul_left, RCLike.conj_to_real]
  have h0 := Submodule.starProjection_inner_eq_zero (K := sectorSub k) x w hwk
  rw [real_inner_comm, inner_sub_right] at h0
  have hwx : ⟪w, x⟫_ℝ = 0 := (Submodule.mem_orthogonal S x).mp hx w hwS
  rw [show ⟪w, (sectorSub k).starProjection x⟫_ℝ = 0 by linarith, mul_zero]

/-- **Certified rank-6 eigenvalue degeneracy (`arXiv:2609.26459`, Section 3, lines 431--434)**:
on `circularCutoutMask` (`1856` cells) with `squaredExpKernel 0.15`, the masked covariance matrix
`K_mask` is positive definite with `126 ≤ λ₅`, `λ₆ ≤ 117`, `100 ≤ λ₇`, and exact degeneracy
`λ₆ = λ₇` (`hH.eigenvalues₀ ⟨5, _⟩ = hH.eigenvalues₀ ⟨6, _⟩`). -/
theorem circularCutoutMask_lambda6_eq_lambda7 :
    let K_mask := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)
    K_mask.PosDef ∧ ∃ (hH : K_mask.IsHermitian) (hmN : 6 < Fintype.card circularCutoutMask),
      126 ≤ hH.eigenvalues₀ ⟨4, by omega⟩ ∧
      hH.eigenvalues₀ ⟨5, by omega⟩ ≤ 117 ∧
      100 ≤ hH.eigenvalues₀ ⟨6, hmN⟩ ∧
      hH.eigenvalues₀ ⟨5, by omega⟩ = hH.eigenvalues₀ ⟨6, hmN⟩ := by
  classical
  let K_mask := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)
  have herr_fn : ∀ x : EuclideanSpace ℝ circularCutoutMask,
      |⟪x, K_mask.toEuclideanLin x⟫_ℝ - ⟪x, kMaskTilde.toEuclideanLin x⟫_ℝ| ≤ 4 * ‖x‖ ^ 2 :=
    inner_kMask_sub_kMaskTilde
  have hKσ : ∀ i j : circularCutoutMask,
      K_mask (rot90CircularCutout i) (rot90CircularCutout j) = K_mask i j := kMask_rot90_eq
  have hR_comm : ∀ v : EuclideanSpace ℝ circularCutoutMask,
      R_op (K_mask.toEuclideanLin v) = K_mask.toEuclideanLin (R_op v) :=
    permIsometry_commutes_of_apply_perm hKσ
  have hpd : K_mask.PosDef := paper_table1_grids_posDef.2.2.2.2.2.2.1
  let hH : K_mask.IsHermitian := hpd.isHermitian
  have hcard : Fintype.card circularCutoutMask = 1856 := by
    rw [Fintype.card_coe, card_circularCutoutMask]
  have hmN : 6 < Fintype.card circularCutoutMask := by rw [hcard]; decide
  obtain ⟨v_eSp, v_aSp, v_aSm, v_odd0, V_odd2, hve_mem, hve_ne, hve_lo,
    hva_mem, hva_ne, hva_lo, hvam_mem, hvam_ne, hvam_lo, hvo0_mem, hvo0_ne, hvo0_lo,
    hVo2_sub, hVo2_dim, hVo2_lo⟩ := kMaskTilde_lower_sectors
  obtain ⟨w_eSp, w_aSp, w_aSm, w_odd, hwe_mem, hwe_hi, hesm_hi, hwa_mem, hwa_hi,
    hwam_mem, hwam_hi, hwo_mem, hwo_hi⟩ := kMaskTilde_upper_sectors
  have hR_ve : R_op v_odd0 ∈ M_Rodd := by
    rw [M_Rodd_eq_map]; exact Submodule.mem_map_of_mem hvo0_mem
  have hR_we : R_op w_odd ∈ M_Rodd := by
    rw [M_Rodd_eq_map]; exact Submodule.mem_map_of_mem hwo_mem
  let V_Rodd2 : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
    V_odd2.map R_op.toLinearMap
  have hVR2_sub : V_Rodd2 ≤ M_Rodd := by
    rw [M_Rodd_eq_map]; exact Submodule.map_mono hVo2_sub
  have hVR2_dim : Module.finrank ℝ V_Rodd2 = 2 :=
    (LinearEquiv.finrank_map_eq R_op.toLinearEquiv V_odd2).trans hVo2_dim
  have hRodd_lo0 : ∀ x ∈ Submodule.span ℝ {R_op v_odd0},
      180 * ‖x‖ ^ 2 ≤ ⟪x, tRank cRodd (s2Real s2Const1 16) x⟫_ℝ := fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hy : c • v_odd0 ∈ Submodule.span ℝ {v_odd0} :=
      Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have h1 := hvo0_lo (c • v_odd0) hy
    rw [show c • R_op v_odd0 = R_op (c • v_odd0) by rw [map_smul]]
    rw [tRank_cRodd_R_op, R_op.inner_map_map, R_op.norm_map]
    exact h1
  have hVR2_lo : ∀ x ∈ V_Rodd2,
      104 * ‖x‖ ^ 2 ≤ ⟪x, tRank cRodd (s2Real s2Const1 16) x⟫_ℝ := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    have h1 := hVo2_lo y hy
    change 104 * ‖R_op y‖ ^ 2 ≤ ⟪R_op y, tRank cRodd (s2Real s2Const1 16) (R_op y)⟫_ℝ
    rw [tRank_cRodd_R_op, R_op.inner_map_map, R_op.norm_map]
    exact h1
  have hRodd_hi : ∀ x ∈ (Submodule.span ℝ {R_op w_odd})ᗮ,
      ⟪x, tRank cRodd (s2Real s2Const1 16) x⟫_ℝ ≤ 113 * ‖x‖ ^ 2 := fun x hx ↦ by
    let y := R_op.symm x
    have hy_orth : y ∈ (Submodule.span ℝ {w_odd})ᗮ := by
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro z hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hRz : R_op (c • w_odd) ∈ Submodule.span ℝ {R_op w_odd} := by
        rw [map_smul]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      have hx0 := hx _ hRz
      rw [show y = R_op.symm x from rfl, ← R_op.inner_map_map (c • w_odd) (R_op.symm x),
        R_op.apply_symm_apply]
      exact hx0
    have h1 := hwo_hi y hy_orth
    rw [show x = R_op y from (R_op.apply_symm_apply x).symm, tRank_cRodd_R_op,
      R_op.inner_map_map, R_op.norm_map]
    exact h1
  let V_plus : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
    Submodule.span ℝ {v_eSp} ⊔ Submodule.span ℝ {v_aSp} ⊔ Submodule.span ℝ {v_aSm}
  have hVp_sub : V_plus ≤ W_plus := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [Submodule.span_le]; rintro _ rfl; exact (M_eSp_symm hve_mem).2.2
    · rw [Submodule.span_le]; rintro _ rfl; exact (M_aSp_symm hva_mem).2.2
    · rw [Submodule.span_le]; rintro _ rfl; exact (M_aSm_symm hvam_mem).2.2
  have hVp_dim : Module.finrank ℝ V_plus = 3 := by
    have h02 : ∀ u ∈ Submodule.span ℝ {v_eSp}, ∀ v ∈ Submodule.span ℝ {v_aSp},
        ⟪u, v⟫_ℝ = 0 := fun u hu v hv ↦
      sectorSub_orth (by decide : (0 : Fin 6) ≠ 2)
        ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hve_mem)) hu)
        ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hva_mem)) hv)
    have h02_3 : ∀ u ∈ Submodule.span ℝ {v_eSp} ⊔ Submodule.span ℝ {v_aSp},
        ∀ v ∈ Submodule.span ℝ {v_aSm}, ⟪u, v⟫_ℝ = 0 := fun u hu v hv ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
      rw [inner_add_left,
        sectorSub_orth (by decide : (0 : Fin 6) ≠ 3)
          ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hve_mem)) ha)
          ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvam_mem)) hv),
        sectorSub_orth (by decide : (2 : Fin 6) ≠ 3)
          ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hva_mem)) hb)
          ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvam_mem)) hv),
        add_zero]
    rw [show V_plus = (Submodule.span ℝ {v_eSp} ⊔ Submodule.span ℝ {v_aSp}) ⊔
      Submodule.span ℝ {v_aSm} from rfl,
      finrank_sup_of_orth _ _ h02_3, finrank_sup_of_orth _ _ h02,
      finrank_span_singleton hve_ne, finrank_span_singleton hva_ne,
      finrank_span_singleton hvam_ne]
  have hVp_lo : ∀ x ∈ V_plus, 126 * ‖x‖ ^ 2 ≤ ⟪x, K_mask.toEuclideanLin x⟫_ℝ := fun x hx ↦ by
    obtain ⟨ab, hab, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hab
    have haM : a ∈ sectorSub 0 := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hve_mem)) ha
    have hbM : b ∈ sectorSub 2 := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hva_mem)) hb
    have hcM : c ∈ sectorSub 3 := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvam_mem)) hc
    let arr : Fin 6 → EuclideanSpace ℝ circularCutoutMask := ![a, 0, b, c, 0, 0]
    have harr : ∀ k : Fin 6, arr k ∈ sectorSub k := fun k ↦ by
      fin_cases k <;> dsimp only [arr, sectorSub] <;>
        first | exact haM | exact hbM | exact hcM | exact Submodule.zero_mem _
    have hsum : (a + b) + c = ∑ k : Fin 6, arr k := by simp [arr, Fin.sum_univ_six]
    have hnorm : ‖(a + b) + c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
      rw [norm_sq_sum_sectors harr hsum]; simp [arr, Fin.sum_univ_six]
    have htilde : 130 * ‖(a + b) + c‖ ^ 2 ≤
        ⟪(a + b) + c, kMaskTilde.toEuclideanLin ((a + b) + c)⟫_ℝ := by
      rw [inner_kMaskTilde_eq_sum]
      rw [starProjection_sector_sum_eq harr hsum 0, starProjection_sector_sum_eq harr hsum 1,
        starProjection_sector_sum_eq harr hsum 2, starProjection_sector_sum_eq harr hsum 3,
        starProjection_sector_sum_eq harr hsum 4, starProjection_sector_sum_eq harr hsum 5]
      simp only [arr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        tRank_zero, inner_zero_right, add_zero]
      have ha1 := hve_lo a ha
      have hb1 := hva_lo b hb
      have hc1 := hvam_lo c hc
      rw [hnorm]
      nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, sq_nonneg ‖c‖]
    have herr := (abs_le.mp (herr_fn ((a + b) + c))).1
    linarith
  let wp3 : Fin 3 → EuclideanSpace ℝ circularCutoutMask := ![w_eSp, w_aSp, w_aSm]
  let S_plus : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
    Submodule.span ℝ (Set.range wp3)
  have hw0p : w_eSp ∈ S_plus := Submodule.subset_span ⟨(0 : Fin 3), rfl⟩
  have hw1p : w_aSp ∈ S_plus := Submodule.subset_span ⟨(1 : Fin 3), rfl⟩
  have hw2p : w_aSm ∈ S_plus := Submodule.subset_span ⟨(2 : Fin 3), rfl⟩
  have hSp_sub : S_plus ≤ W_plus := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (M_eSp_symm hwe_mem).2.2
    · exact (M_aSp_symm hwa_mem).2.2
    · exact (M_aSm_symm hwam_mem).2.2
  have hSp_dim : Module.finrank ℝ S_plus ≤ 3 :=
    (finrank_span_le_card (R := ℝ) (Set.range wp3)).trans (by
      rw [Set.toFinset_range]
      exact (Finset.card_image_le (s := Finset.univ)).trans (by simp))
  have hSp_hi : ∀ x ∈ W_plus, x ∈ S_plusᗮ →
      ⟪x, K_mask.toEuclideanLin x⟫_ℝ ≤ 94 * ‖x‖ ^ 2 := fun x hxW hxS ↦ by
    have hp4 : (sectorSub 4).starProjection x = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
      intro y hy
      rw [real_inner_comm]
      exact inner_eq_zero_of_isom_pm R2_op (show R2_op x = x from hxW) (M_odd_symm hy).1
    have hp5 : (sectorSub 5).starProjection x = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
      intro y hy
      rw [real_inner_comm]
      exact inner_eq_zero_of_isom_pm R2_op (show R2_op x = x from hxW) (M_Rodd_symm hy).1
    have h0 := hwe_hi ((sectorSub 0).starProjection x)
      (starProjection_sector_orth_mem hxS hw0p hwe_mem)
    have h1 := hesm_hi ((sectorSub 1).starProjection x)
    have h2 := hwa_hi ((sectorSub 2).starProjection x)
      (starProjection_sector_orth_mem hxS hw1p hwa_mem)
    have h3 := hwam_hi ((sectorSub 3).starProjection x)
      (starProjection_sector_orth_mem hxS hw2p hwam_mem)
    have hsq := sum_sq_starProjection_sector_le x
    rw [Fin.sum_univ_six] at hsq
    have htilde : ⟪x, kMaskTilde.toEuclideanLin x⟫_ℝ ≤ 90 * ‖x‖ ^ 2 := by
      rw [inner_kMaskTilde_eq_sum, hp4, hp5, tRank_zero, tRank_zero,
        inner_zero_right, add_zero, add_zero]
      have hsq4 : ‖(sectorSub 0).starProjection x‖ ^ 2 + ‖(sectorSub 1).starProjection x‖ ^ 2 +
          ‖(sectorSub 2).starProjection x‖ ^ 2 + ‖(sectorSub 3).starProjection x‖ ^ 2 ≤
          ‖x‖ ^ 2 := by
        nlinarith [sq_nonneg ‖(sectorSub 4).starProjection x‖,
          sq_nonneg ‖(sectorSub 5).starProjection x‖, hsq]
      nlinarith [sq_nonneg ‖(sectorSub 2).starProjection x‖,
        sq_nonneg ‖(sectorSub 3).starProjection x‖]
    have herr := (abs_le.mp (herr_fn x)).2
    linarith
  let V_5 : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
    V_plus ⊔ Submodule.span ℝ {v_odd0} ⊔ Submodule.span ℝ {R_op v_odd0}
  have hV5_dim : Module.finrank ℝ V_5 = 5 := by
    have hVp_o : ∀ u ∈ V_plus, ∀ v ∈ Submodule.span ℝ {v_odd0}, ⟪u, v⟫_ℝ = 0 := fun u hu v hv ↦
      inner_eq_zero_of_isom_pm R2_op (show R2_op u = u from hVp_sub hu)
        (M_odd_symm ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvo0_mem)) hv)).1
    have hVp_Ro : ∀ u ∈ V_plus ⊔ Submodule.span ℝ {v_odd0},
        ∀ v ∈ Submodule.span ℝ {R_op v_odd0}, ⟪u, v⟫_ℝ = 0 := fun u hu v hv ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
      have hva := inner_eq_zero_of_isom_pm R2_op (show R2_op a = a from hVp_sub ha)
        (M_Rodd_symm ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hR_ve)) hv)).1
      have hvb := sectorSub_orth (by decide : (4 : Fin 6) ≠ 5)
        ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvo0_mem)) hb)
        ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hR_ve)) hv)
      rw [inner_add_left, hva, hvb, add_zero]
    have hRne : R_op v_odd0 ≠ 0 := by
      intro h0
      exact hvo0_ne (R_op.injective (by simp [h0]))
    rw [show V_5 = (V_plus ⊔ Submodule.span ℝ {v_odd0}) ⊔ Submodule.span ℝ {R_op v_odd0} from rfl,
      finrank_sup_of_orth _ _ hVp_Ro, finrank_sup_of_orth _ _ hVp_o, hVp_dim,
      finrank_span_singleton hvo0_ne, finrank_span_singleton hRne]
  have hV5_lo : ∀ x ∈ V_5, 126 * ‖x‖ ^ 2 ≤ ⟪x, K_mask.toEuclideanLin x⟫_ℝ := fun x hx ↦ by
    obtain ⟨vpo, hvpo, r0, hr0, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨vp, hvp, o0, ho0, rfl⟩ := Submodule.mem_sup.mp hvpo
    obtain ⟨ab, hab, c, hc, rfl⟩ := Submodule.mem_sup.mp hvp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hab
    have haM : a ∈ sectorSub 0 := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hve_mem)) ha
    have hbM : b ∈ sectorSub 2 := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hva_mem)) hb
    have hcM : c ∈ sectorSub 3 := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvam_mem)) hc
    have hoM : o0 ∈ sectorSub 4 :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvo0_mem)) ho0
    have hrM : r0 ∈ sectorSub 5 := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hR_ve)) hr0
    let arr : Fin 6 → EuclideanSpace ℝ circularCutoutMask := ![a, 0, b, c, o0, r0]
    have harr : ∀ k : Fin 6, arr k ∈ sectorSub k := fun k ↦ by
      fin_cases k <;> dsimp only [arr, sectorSub] <;> first
        | exact haM | exact hbM | exact hcM | exact hoM | exact hrM | exact Submodule.zero_mem _
    have hsum : (((a + b) + c) + o0) + r0 = ∑ k : Fin 6, arr k := by
      simp [arr, Fin.sum_univ_six]
    have hnorm : ‖(((a + b) + c) + o0) + r0‖ ^ 2 =
        ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖o0‖ ^ 2 + ‖r0‖ ^ 2 := by
      rw [norm_sq_sum_sectors harr hsum]; simp [arr, Fin.sum_univ_six]
    have htilde : 130 * ‖(((a + b) + c) + o0) + r0‖ ^ 2 ≤
        ⟪(((a + b) + c) + o0) + r0, kMaskTilde.toEuclideanLin ((((a + b) + c) + o0) + r0)⟫_ℝ := by
      rw [inner_kMaskTilde_eq_sum]
      rw [starProjection_sector_sum_eq harr hsum 0, starProjection_sector_sum_eq harr hsum 1,
        starProjection_sector_sum_eq harr hsum 2, starProjection_sector_sum_eq harr hsum 3,
        starProjection_sector_sum_eq harr hsum 4, starProjection_sector_sum_eq harr hsum 5]
      simp only [arr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        tRank_zero, inner_zero_right, add_zero]
      have ha1 := hve_lo a ha
      have hb1 := hva_lo b hb
      have hc1 := hvam_lo c hc
      have ho1 := hvo0_lo o0 ho0
      have hr1 := hRodd_lo0 r0 hr0
      rw [hnorm]
      nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, sq_nonneg ‖c‖, sq_nonneg ‖o0‖, sq_nonneg ‖r0‖]
    have herr := (abs_le.mp (herr_fn ((((a + b) + c) + o0) + r0))).1
    linarith
  have hlam4 : 126 ≤ hH.eigenvalues₀ ⟨4, by rw [hcard]; decide⟩ :=
    eigenvalues₀_ge_of_subspace hH (k := 5) (by decide) (by rw [hcard]; decide)
      (by simpa using hV5_dim.ge) hV5_lo
  let V_7 : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) :=
    V_plus ⊔ V_odd2 ⊔ V_Rodd2
  have hV7_dim : Module.finrank ℝ V_7 = 7 := by
    have hVp_o : ∀ u ∈ V_plus, ∀ v ∈ V_odd2, ⟪u, v⟫_ℝ = 0 := fun u hu v hv ↦
      inner_eq_zero_of_isom_pm R2_op (show R2_op u = u from hVp_sub hu)
        (M_odd_symm (hVo2_sub hv)).1
    have hVp_Ro : ∀ u ∈ V_plus ⊔ V_odd2, ∀ v ∈ V_Rodd2, ⟪u, v⟫_ℝ = 0 := fun u hu v hv ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
      have hva := inner_eq_zero_of_isom_pm R2_op (show R2_op a = a from hVp_sub ha)
        (M_Rodd_symm (hVR2_sub hv)).1
      have hvb := sectorSub_orth (by decide : (4 : Fin 6) ≠ 5) (hVo2_sub hb) (hVR2_sub hv)
      rw [inner_add_left, hva, hvb, add_zero]
    rw [show V_7 = (V_plus ⊔ V_odd2) ⊔ V_Rodd2 from rfl,
      finrank_sup_of_orth _ _ hVp_Ro, finrank_sup_of_orth _ _ hVp_o,
      hVp_dim, hVo2_dim, hVR2_dim]
  have hV7_lo : ∀ x ∈ V_7, 100 * ‖x‖ ^ 2 ≤ ⟪x, K_mask.toEuclideanLin x⟫_ℝ := fun x hx ↦ by
    obtain ⟨vpo, hvpo, r0, hr0, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨vp, hvp, o0, ho0, rfl⟩ := Submodule.mem_sup.mp hvpo
    obtain ⟨ab, hab, c, hc, rfl⟩ := Submodule.mem_sup.mp hvp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hab
    have haM : a ∈ sectorSub 0 := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hve_mem)) ha
    have hbM : b ∈ sectorSub 2 := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hva_mem)) hb
    have hcM : c ∈ sectorSub 3 := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvam_mem)) hc
    have hoM : o0 ∈ sectorSub 4 := hVo2_sub ho0
    have hrM : r0 ∈ sectorSub 5 := hVR2_sub hr0
    let arr : Fin 6 → EuclideanSpace ℝ circularCutoutMask := ![a, 0, b, c, o0, r0]
    have harr : ∀ k : Fin 6, arr k ∈ sectorSub k := fun k ↦ by
      fin_cases k <;> dsimp only [arr, sectorSub] <;> first
        | exact haM | exact hbM | exact hcM | exact hoM | exact hrM | exact Submodule.zero_mem _
    have hsum : (((a + b) + c) + o0) + r0 = ∑ k : Fin 6, arr k := by
      simp [arr, Fin.sum_univ_six]
    have hnorm : ‖(((a + b) + c) + o0) + r0‖ ^ 2 =
        ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖o0‖ ^ 2 + ‖r0‖ ^ 2 := by
      rw [norm_sq_sum_sectors harr hsum]; simp [arr, Fin.sum_univ_six]
    have htilde : 104 * ‖(((a + b) + c) + o0) + r0‖ ^ 2 ≤
        ⟪(((a + b) + c) + o0) + r0, kMaskTilde.toEuclideanLin ((((a + b) + c) + o0) + r0)⟫_ℝ := by
      rw [inner_kMaskTilde_eq_sum]
      rw [starProjection_sector_sum_eq harr hsum 0, starProjection_sector_sum_eq harr hsum 1,
        starProjection_sector_sum_eq harr hsum 2, starProjection_sector_sum_eq harr hsum 3,
        starProjection_sector_sum_eq harr hsum 4, starProjection_sector_sum_eq harr hsum 5]
      simp only [arr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        tRank_zero, inner_zero_right, add_zero]
      have ha1 := hve_lo a ha
      have hb1 := hva_lo b hb
      have hc1 := hvam_lo c hc
      have ho1 := hVo2_lo o0 ho0
      have hr1 := hVR2_lo r0 hr0
      rw [hnorm]
      nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, sq_nonneg ‖c‖, sq_nonneg ‖o0‖, sq_nonneg ‖r0‖]
    have herr := (abs_le.mp (herr_fn ((((a + b) + c) + o0) + r0))).1
    linarith
  have hlam6 : 100 ≤ hH.eigenvalues₀ ⟨6, hmN⟩ :=
    eigenvalues₀_ge_of_subspace hH (k := 7) (by decide) hmN (by simpa using hV7_dim.ge) hV7_lo
  let w5 : Fin 5 → EuclideanSpace ℝ circularCutoutMask :=
    ![w_eSp, w_aSp, w_aSm, w_odd, R_op w_odd]
  let S_5 : Submodule ℝ (EuclideanSpace ℝ circularCutoutMask) := Submodule.span ℝ (Set.range w5)
  have hw0 : w_eSp ∈ S_5 := Submodule.subset_span ⟨(0 : Fin 5), rfl⟩
  have hw1 : w_aSp ∈ S_5 := Submodule.subset_span ⟨(1 : Fin 5), rfl⟩
  have hw2 : w_aSm ∈ S_5 := Submodule.subset_span ⟨(2 : Fin 5), rfl⟩
  have hw3 : w_odd ∈ S_5 := Submodule.subset_span ⟨(3 : Fin 5), rfl⟩
  have hw4 : R_op w_odd ∈ S_5 := Submodule.subset_span ⟨(4 : Fin 5), rfl⟩
  have hS5_dim : Module.finrank ℝ S_5 ≤ 5 :=
    (finrank_span_le_card (R := ℝ) (Set.range w5)).trans (by
      rw [Set.toFinset_range]
      exact (Finset.card_image_le (s := Finset.univ)).trans (by simp))
  have hS5_hi : ∀ x ∈ S_5ᗮ, ⟪x, K_mask.toEuclideanLin x⟫_ℝ ≤ 117 * ‖x‖ ^ 2 := fun x hxS ↦ by
    have h0 := hwe_hi ((sectorSub 0).starProjection x)
      (starProjection_sector_orth_mem hxS hw0 hwe_mem)
    have h1 := hesm_hi ((sectorSub 1).starProjection x)
    have h2 := hwa_hi ((sectorSub 2).starProjection x)
      (starProjection_sector_orth_mem hxS hw1 hwa_mem)
    have h3 := hwam_hi ((sectorSub 3).starProjection x)
      (starProjection_sector_orth_mem hxS hw2 hwam_mem)
    have h4 := hwo_hi ((sectorSub 4).starProjection x)
      (starProjection_sector_orth_mem hxS hw3 hwo_mem)
    have h5 := hRodd_hi ((sectorSub 5).starProjection x)
      (starProjection_sector_orth_mem hxS hw4 hR_we)
    have hsq := sum_sq_starProjection_sector_le x
    rw [Fin.sum_univ_six] at hsq
    have htilde : ⟪x, kMaskTilde.toEuclideanLin x⟫_ℝ ≤ 113 * ‖x‖ ^ 2 := by
      rw [inner_kMaskTilde_eq_sum]
      nlinarith [sq_nonneg ‖(sectorSub 0).starProjection x‖,
        sq_nonneg ‖(sectorSub 1).starProjection x‖,
        sq_nonneg ‖(sectorSub 2).starProjection x‖,
        sq_nonneg ‖(sectorSub 3).starProjection x‖,
        sq_nonneg ‖(sectorSub 4).starProjection x‖,
        sq_nonneg ‖(sectorSub 5).starProjection x‖]
    have herr := (abs_le.mp (herr_fn x)).2
    linarith
  have hlam5 : hH.eigenvalues₀ ⟨5, by rw [hcard]; decide⟩ ≤ 117 :=
    eigenvalues₀_le_of_codim hH (r := 5) (by rw [hcard]; decide) hS5_dim hS5_hi
  have hinv_W : ∀ v ∈ W_plus, K_mask.toEuclideanLin v ∈ W_plus := fun v hv ↦ by
    change R_op (R_op (K_mask.toEuclideanLin v)) = K_mask.toEuclideanLin v
    rw [hR_comm, hR_comm]
    exact congrArg K_mask.toEuclideanLin hv
  let e : Fin (Fintype.card circularCutoutMask) ≃ circularCutoutMask :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let u := hH.eigenvectorBasis (e ⟨5, by rw [hcard]; decide⟩)
  let μ := hH.eigenvalues₀ ⟨5, by rw [hcard]; decide⟩
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 _
  have hu_eig : K_mask.toEuclideanLin u = μ • u := by
    refine WithLp.ofLp_injective 2 ?_
    simpa [u, μ, Matrix.IsHermitian.eigenvalues, e] using
      hH.mulVec_eigenvectorBasis (e ⟨5, by rw [hcard]; decide⟩)
  have hμ_ge : 100 ≤ μ := hlam6.trans (hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by decide)))
  have hμ_le : μ ≤ 117 := hlam5
  let u_plus : EuclideanSpace ℝ circularCutoutMask := (1 / 2 : ℝ) • (u + R_op (R_op u))
  have hup_mem : u_plus ∈ W_plus := by
    change R_op (R_op ((1 / 2 : ℝ) • (u + R_op (R_op u)))) = (1 / 2 : ℝ) • (u + R_op (R_op u))
    rw [map_smul, map_smul, map_add, map_add, R_op_pow_four, add_comm]
  have hup_eig : K_mask.toEuclideanLin u_plus = μ • u_plus := by
    dsimp only [u_plus]
    rw [map_smul, map_add, hu_eig, ← hR_comm, ← hR_comm, hu_eig, map_smul, map_smul, smul_add]
    module
  have hup_zero : u_plus = 0 := by
    by_contra hne
    exact no_eigenvalue_in_open_interval_of_subspace_bounds hH hinv_W hVp_sub hVp_dim.ge
      (fun x hx ↦ by have := hVp_lo x hx; linarith [sq_nonneg ‖x‖])
      hSp_sub hSp_dim hSp_hi (by norm_num : (94 : ℝ) < 126)
      (by linarith) (by linarith) hup_mem hne hup_eig
  have hu_odd : R_op (R_op u) = -u := by
    have h2 := congrArg (fun z : EuclideanSpace ℝ circularCutoutMask ↦ (2 : ℝ) • z) hup_zero
    simp only [u_plus, smul_smul, smul_zero] at h2; norm_num at h2
    exact eq_neg_of_add_eq_zero_right h2
  have hmult := (c4_odd_eigenvector_orthogonal_pair hKσ hu_norm hu_eig hu_odd).2.2.2
  have h56 : hH.eigenvalues₀ ⟨5, by rw [hcard]; decide⟩ = hH.eigenvalues₀ ⟨6, hmN⟩ := by
    by_contra hne
    let b : Fin (Fintype.card circularCutoutMask) → EuclideanSpace ℝ circularCutoutMask :=
      fun k ↦ hH.eigenvectorBasis (e k)
    let S : Finset (Fin (Fintype.card circularCutoutMask)) :=
      Finset.univ.filter fun k ↦ hH.eigenvalues₀ k = μ
    have heig_lin : ∀ k, K_mask.toEuclideanLin (b k) = hH.eigenvalues₀ k • b k := fun k ↦ by
      refine WithLp.ofLp_injective 2 ?_
      simpa [b, Matrix.IsHermitian.eigenvalues, e] using hH.mulVec_eigenvectorBasis (e k)
    have hle : Module.End.eigenspace K_mask.toEuclideanLin μ ≤
        Submodule.span ℝ (Set.range fun k : S ↦ b k.1) := by
      intro x hx
      have hKx : K_mask.toEuclideanLin x = μ • x := Module.End.mem_eigenspace_iff.mp hx
      have hzero : ∀ k ∉ S, ⟪b k, x⟫_ℝ = 0 := fun k hk ↦ by
        have hne_k : hH.eigenvalues₀ k ≠ μ := by
          simpa [S, Finset.mem_filter, Finset.mem_univ, true_and] using hk
        have hsym : ⟪K_mask.toEuclideanLin (b k), x⟫_ℝ = ⟪b k, K_mask.toEuclideanLin x⟫_ℝ :=
          (isSymmetric_toEuclideanLin_iff.mpr hH) (b k) x
        rw [heig_lin k, hKx, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
        have hmul : (hH.eigenvalues₀ k - μ) * ⟪b k, x⟫_ℝ = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne_k)
      have hrepr : x = ∑ k : Fin (Fintype.card circularCutoutMask), ⟪b k, x⟫_ℝ • b k := by
        have hs := (hH.eigenvectorBasis.sum_repr' x).symm
        exact hs.trans (Fintype.sum_equiv e (fun k ↦ ⟪b k, x⟫_ℝ • b k)
          (fun r ↦ ⟪hH.eigenvectorBasis r, x⟫_ℝ • hH.eigenvectorBasis r) fun _ ↦ rfl).symm
      have hsum_eq : ∑ k : Fin (Fintype.card circularCutoutMask), ⟪b k, x⟫_ℝ • b k =
          ∑ k ∈ S, ⟪b k, x⟫_ℝ • b k := by
        rw [← Finset.sum_add_sum_compl S]
        have hc : ∑ k ∈ Sᶜ, ⟪b k, x⟫_ℝ • b k = 0 := Finset.sum_eq_zero fun k hk ↦ by
          rw [hzero k (Finset.mem_compl.mp hk), zero_smul]
        rw [hc, add_zero]
      rw [hrepr, hsum_eq]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
    have hdim_le :
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : S ↦ b k.1)) ≤ S.card := by
      refine (finrank_span_le_card (R := ℝ) (Set.range fun k : S ↦ b k.1)).trans ?_
      rw [Set.toFinset_range]; exact (Finset.card_image_le (s := Finset.univ)).trans (by simp)
    have hS_ge2 : 1 < S.card := by
      have := (hmult.trans (Submodule.finrank_mono hle)).trans hdim_le; omega
    have hS_sub : S ⊆ {⟨5, by rw [hcard]; decide⟩} := by
      intro k hk
      have hkeq : hH.eigenvalues₀ k = μ := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_singleton]; apply Fin.ext; by_contra hk5
      rcases lt_or_gt_of_ne hk5 with hk_lt | hk_gt
      · have hk4 : k ≤ ⟨4, by rw [hcard]; decide⟩ := Fin.mk_le_mk.mpr (by dsimp at hk_lt; omega)
        have hge : 126 ≤ hH.eigenvalues₀ k := hlam4.trans (hH.eigenvalues₀_antitone hk4)
        linarith
      · have h6k : ⟨6, hmN⟩ ≤ k := Fin.mk_le_mk.mpr (by dsimp at hk_gt; omega)
        have hle6 : hH.eigenvalues₀ k ≤ hH.eigenvalues₀ ⟨6, hmN⟩ := hH.eigenvalues₀_antitone h6k
        have h6_lt : hH.eigenvalues₀ ⟨6, hmN⟩ < μ := lt_of_le_of_ne
          (hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by decide))) (Ne.symm hne)
        linarith
    have hS_le1 : S.card ≤ 1 := (Finset.card_le_card hS_sub).trans (by simp)
    omega
  exact ⟨hpd, hH, hmN, hlam4, hlam5, hlam6, h56⟩

end CircularCutoutSpectrum
end TensorGrid
end Papers.arxiv_2609_26459
