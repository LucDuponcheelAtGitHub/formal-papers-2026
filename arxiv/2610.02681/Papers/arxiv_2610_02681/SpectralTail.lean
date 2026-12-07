module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v1), https://arxiv.org/abs/2610.02681v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_02681.MatrixDefs

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectral Tail Compression and Polynomial Tail Decay

This module formalizes Appendix A (Lemmas A.1 and A.2) of `arXiv:2610.02681v1` under
standard Lean axioms:

* **Spectral tail sums and basic bounds** (`appendixNStar`, `eigTailSum`): monotonicity and
  counting bounds for eigenvalues above `t`, along with Frobenius, operator-norm, and total
  positive-eigenvalue bounds for `C = A + R`.
* **Spectral compression** (`eigTailSum_compression`, Lemma A.1; `eigTailSum_le_max_quadratic`):
  using quadratic and cubic Hadamard powers `X^{\circ q} ≼ (C + s I)^{\circ q}`, subspace traces
  over `W`, and explicit error control on diagonal and off-diagonal parts.
* **Polynomial tail decay** (`eigTailSum_tail_le`, Lemma A.2): iterating quadratic and one initial
  cubic compression step from `[1/3, 1/2]` to derive `S(t) ≤ 4 n (16 n / t)^{3/4}`.
-/

public section

namespace Papers.arxiv_2610_02681

open scoped Matrix Real

/-! ### Threshold Constant and Root Helpers -/

/-- Explicit order threshold `N_* = 104^30` used in the spectral compression lemmas. -/
noncomputable def appendixNStar : ℕ :=
  104 ^ 30

theorem appendixNStar_def : appendixNStar = 104 ^ 30 := by
  rfl

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_cases ha : 0 ≤ a
  · exact le_of_pow_le_pow_left₀ (by decide) hb h
  · linarith

private lemma le_rpow_inv_nat {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : k ≠ 0)
    (hab : a ^ k ≤ b) : a ≤ b ^ (1 / (k : ℝ)) := by
  have hb0 : 0 ≤ b := le_trans (pow_nonneg ha k) hab
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hpow : (b ^ (1 / (k : ℝ))) ^ k = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0, one_div_mul_cancel hk0, Real.rpow_one]
  rw [← hpow] at hab
  exact le_of_pow_le_pow_left₀ hk (Real.rpow_nonneg hb0 _) hab

private lemma appendix_n_root30_ge {n : ℕ} (hn : appendixNStar ≤ n) :
    (104 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) := by
  have hn' : (104 : ℝ) ^ 30 ≤ (n : ℝ) := by
    have hnat : 104 ^ 30 ≤ n := appendixNStar_def ▸ hn
    exact_mod_cast hnat
  have h := le_rpow_inv_nat (by norm_num : (0 : ℝ) ≤ 104) (by decide : (30 : ℕ) ≠ 0) hn'
  norm_num at h ⊢
  exact h

private lemma appendix_q2_const_le {n : ℕ} (hn : appendixNStar ≤ n) :
    5 * (n : ℝ) ^ (-2 / 15 : ℝ) ≤ 1 / 4 := by
  have hx : (104 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) := appendix_n_root30_ge hn
  have hx0 : 0 < (n : ℝ) ^ (1 / 30 : ℝ) := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : (n : ℝ) ^ (-2 / 15 : ℝ) = (((n : ℝ) ^ (1 / 30 : ℝ)) ^ 4)⁻¹ := by
    have h1 : (-2 / 15 : ℝ) = -((1 / 30 : ℝ) * (4 : ℕ)) := by norm_num
    rw [h1, Real.rpow_neg hn0, Real.rpow_mul hn0, Real.rpow_natCast]
  rw [hpow]
  have hx4 : (20 : ℝ) ≤ ((n : ℝ) ^ (1 / 30 : ℝ)) ^ 4 := by
    have : (104 : ℝ) ^ 4 ≤ ((n : ℝ) ^ (1 / 30 : ℝ)) ^ 4 := by gcongr
    linarith [show (20 : ℝ) ≤ 104 ^ 4 by norm_num]
  rw [mul_inv_le_iff₀ (pow_pos hx0 4)]
  linarith

private lemma appendix_q3_const_le {n : ℕ} (hn : appendixNStar ≤ n) :
    26 * (n : ℝ) ^ (-1 / 30 : ℝ) ≤ 1 / 4 := by
  have hx : (104 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) := appendix_n_root30_ge hn
  have hx0 : 0 < (n : ℝ) ^ (1 / 30 : ℝ) := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : (n : ℝ) ^ (-1 / 30 : ℝ) = ((n : ℝ) ^ (1 / 30 : ℝ))⁻¹ := by
    have h1 : (-1 / 30 : ℝ) = -(1 / 30 : ℝ) := by norm_num
    rw [h1, Real.rpow_neg hn0]
  rw [hpow, mul_inv_le_iff₀ hx0]
  linarith

/-! ### Spectral Tail Sum and Basic Spectral Bounds -/

/-- The spectral tail sum `S(t) = ∑_{θ_i ≥ t} θ_i` of the eigenvalues of a real symmetric
matrix `C` (defaulting to `0` if `C` is not Hermitian). -/
noncomputable def eigTailSum {V : Type*} [Fintype V] (C : Matrix V V ℝ) (t : ℝ) : ℝ := by
  classical
  exact if hC : C.IsHermitian then
    ∑ i : Fin (Fintype.card V), if t ≤ hC.eigenvalues₀ i then hC.eigenvalues₀ i else 0
  else 0

theorem eigTailSum_def {V : Type*} [Fintype V] [DecidableEq V] (C : Matrix V V ℝ) (t : ℝ) :
    eigTailSum C t =
      if hC : C.IsHermitian then
        ∑ i : Fin (Fintype.card V), if t ≤ hC.eigenvalues₀ i then hC.eigenvalues₀ i else 0
      else 0 := by
  unfold eigTailSum
  congr!

theorem eigTailSum_eq_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.IsHermitian) (t : ℝ) :
    eigTailSum C t =
      ∑ i : Fin (Fintype.card V), if t ≤ hC.eigenvalues₀ i then hC.eigenvalues₀ i else 0 := by
  rw [eigTailSum_def]
  split_ifs
  rfl

private lemma eigTailSum_eq_sum_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.IsHermitian) (t : ℝ) :
    eigTailSum C t = ∑ i : V, if t ≤ hC.eigenvalues i then hC.eigenvalues i else 0 := by
  rw [eigTailSum_eq_of_isHermitian hC]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hC.eigenvalues_apply_equivOfCardEq i]

theorem eigTailSum_nonneg {V : Type*} [Fintype V] (C : Matrix V V ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ eigTailSum C t := by
  classical
  rw [eigTailSum_def]
  split_ifs with hC
  · exact Finset.sum_nonneg fun i _ ↦ by split_ifs with h; exacts [ht.trans h, le_rfl]
  · exact le_rfl

theorem eigTailSum_anti {V : Type*} [Fintype V] (C : Matrix V V ℝ)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    eigTailSum C t₂ ≤ eigTailSum C t₁ := by
  classical
  rw [eigTailSum_def, eigTailSum_def]
  split_ifs with hC
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h2 h1 h1
    · exact le_rfl
    · exact absurd (ht.trans h2) h1
    · exact ht₁.trans h1
    · exact le_rfl
  · exact le_rfl

theorem card_filter_ge_mul_le_eigTailSum {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.IsHermitian) (t : ℝ) :
    ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦ t ≤ hC.eigenvalues₀ i).card : ℝ) * t ≤
      eigTailSum C t := by
  rw [eigTailSum_eq_of_isHermitian hC, ← Finset.sum_filter]
  let I := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ t ≤ hC.eigenvalues₀ i
  calc (I.card : ℝ) * t = ∑ _ ∈ I, t := by simp
    _ ≤ ∑ i ∈ I, hC.eigenvalues₀ i :=
        Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2

theorem frobNorm_le_two_mul_card {V : Type*} [Fintype V] {A R : Matrix V V ℝ}
    (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ)) :
    PaperLib.Matrix.frobNorm (A + R) ≤ 2 * (Fintype.card V : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have hZ : A + R = 0 := Subsingleton.elim _ _
    simp [hZ]
  · have hA_sq : PaperLib.Matrix.frobNorm A ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 := by
      rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq]
      calc ∑ i : V, ∑ j : V, A i j ^ 2
          ≤ ∑ _ : V, ∑ _ : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ by rcases hA_bin i j with h | h <;> simp [h]
        _ = (Fintype.card V : ℝ) ^ 2 := by simp [sq]
    have hA_le : PaperLib.Matrix.frobNorm A ≤ (Fintype.card V : ℝ) :=
      le_of_sq_le_sq_nonneg (Nat.cast_nonneg _) hA_sq
    have h1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hpos
    have hR_le : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) := by
      have hpow := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
      rw [Real.rpow_one] at hpow
      exact hR_frob.trans hpow
    calc PaperLib.Matrix.frobNorm (A + R)
        ≤ PaperLib.Matrix.frobNorm A + PaperLib.Matrix.frobNorm R := frobNorm_add_le A R
      _ ≤ (Fintype.card V : ℝ) + (Fintype.card V : ℝ) := add_le_add hA_le hR_le
      _ = 2 * (Fintype.card V : ℝ) := by ring

theorem l2OpNorm_le_two_mul_card {V : Type*} [Fintype V] [DecidableEq V] {A R : Matrix V V ℝ}
    (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ)) :
    Matrix.l2OpNorm (A + R) ≤ 2 * (Fintype.card V : ℝ) :=
  (l2OpNorm_le_frobNorm (A + R)).trans (frobNorm_le_two_mul_card hA_bin hR_frob)

theorem sum_pos_eigenvalues₀_le_three_mul_card_mul {V : Type*} [Fintype V] [DecidableEq V]
    {A R : Matrix V V ℝ} (hA_diag : ∀ i, A i i = 0) (hR_diag : ∀ i, R i i ≤ 2)
    {s : ℝ} (hs1 : 1 ≤ s) (hlam : -s ≤ leastEigenvalue (A + R))
    (hC : (A + R).IsHermitian) :
    ∑ i : Fin (Fintype.card V), max (hC.eigenvalues₀ i) 0 ≤ 3 * (Fintype.card V : ℝ) * s := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  · have htr : (A + R).trace ≤ 2 * (Fintype.card V : ℝ) := by
      calc (A + R).trace = ∑ i : V, (A i i + R i i) := by simp [Matrix.trace]
        _ ≤ ∑ _ : V, (2 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by rw [hA_diag i, zero_add]; exact hR_diag i
        _ = 2 * (Fintype.card V : ℝ) := by simp [mul_comm]
    have hne : Nonempty V := Fintype.card_pos_iff.mp hpos
    have hge_neg_s : ∀ i : Fin (Fintype.card V), -s ≤ hC.eigenvalues₀ i := fun i ↦ by
      rw [leastEigenvalue_eq_eigenvalues₀ hC] at hlam
      exact hlam.trans (hC.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.isLt))
    have hsplit : ∀ i : Fin (Fintype.card V),
        max (hC.eigenvalues₀ i) 0 = hC.eigenvalues₀ i + max (-hC.eigenvalues₀ i) 0 := fun i ↦ by
      rcases le_total 0 (hC.eigenvalues₀ i) with h | h
      · simp [h, neg_nonpos.mpr h]
      · simp [h, neg_nonneg.mpr h]
    have hneg_le : ∀ i : Fin (Fintype.card V), max (-hC.eigenvalues₀ i) 0 ≤ s := fun i ↦
      max_le (by linarith [hge_neg_s i]) (by linarith)
    calc ∑ i : Fin (Fintype.card V), max (hC.eigenvalues₀ i) 0
        = (A + R).trace + ∑ i : Fin (Fintype.card V), max (-hC.eigenvalues₀ i) 0 := by
          rw [Finset.sum_congr rfl (fun i _ ↦ hsplit i), Finset.sum_add_distrib,
            trace_eq_sum_eigenvalues₀ hC]
      _ ≤ 2 * (Fintype.card V : ℝ) + ∑ _ : Fin (Fintype.card V), s :=
          add_le_add htr (Finset.sum_le_sum fun i _ ↦ hneg_le i)
      _ = 2 * (Fintype.card V : ℝ) + (Fintype.card V : ℝ) * s := by simp
      _ ≤ 2 * (Fintype.card V : ℝ) * s + (Fintype.card V : ℝ) * s := by
          have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; nlinarith
      _ = 3 * (Fintype.card V : ℝ) * s := by ring

theorem eigTailSum_le_three_mul_card_mul {V : Type*} [Fintype V]
    {A R : Matrix V V ℝ} (hA_sym : A.IsSymm) (hA_diag : ∀ i, A i i = 0)
    (hR_psd : R.PosSemidef) (hR_diag : ∀ i, R i i ≤ 2)
    {s : ℝ} (hs1 : 1 ≤ s) (hlam : -s ≤ leastEigenvalue (A + R)) (t : ℝ) :
    eigTailSum (A + R) t ≤ 3 * (Fintype.card V : ℝ) * s := by
  classical
  have hR_sym : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_psd.isHermitian
  have hC : (A + R).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA_sym.add hR_sym)
  rw [eigTailSum_eq_of_isHermitian hC]
  calc ∑ i : Fin (Fintype.card V), (if t ≤ hC.eigenvalues₀ i then hC.eigenvalues₀ i else 0)
      ≤ ∑ i : Fin (Fintype.card V), max (hC.eigenvalues₀ i) 0 := Finset.sum_le_sum fun i _ ↦ by
          split_ifs
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ ≤ 3 * (Fintype.card V : ℝ) * s :=
        sum_pos_eigenvalues₀_le_three_mul_card_mul hA_diag hR_diag hs1 hlam hC

/-! ### Helper Lemmas for Compression -/

private lemma subspaceTrace_sum {V ι : Type*} [Fintype V] [DecidableEq V]
    (W : Submodule ℝ (EuclideanSpace ℝ V)) (s : Finset ι) (f : ι → Matrix V V ℝ) :
    PaperLib.FullyNonlinearElliptic.subspaceTrace W (∑ i ∈ s, f i) =
      ∑ i ∈ s, PaperLib.FullyNonlinearElliptic.subspaceTrace W (f i) := by
  simp only [subspaceTrace_eq_frobInner, frobInner_sum_right]

private lemma sum_vecMulVec_eigenvectorBasis_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    ∑ i : V, Matrix.vecMulVec ⇑(hM.eigenvectorBasis i) ⇑(hM.eigenvectorBasis i) = 1 := by
  let U : Matrix V V ℝ := (hM.eigenvectorUnitary : Matrix V V ℝ)
  have hU : U * star U = 1 := (Unitary.mem_iff.mp hM.eigenvectorUnitary.prop).2
  ext p q
  have hpq := congrArg (fun N : Matrix V V ℝ ↦ N p q) hU
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply] at hpq ⊢
  rw [← hpq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [U]

private lemma subspaceTrace_le_eigTailSum_add {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.IsHermitian) (W : Submodule ℝ (EuclideanSpace ℝ V))
    {K : ℝ} (hK : 0 ≤ K) :
    PaperLib.FullyNonlinearElliptic.subspaceTrace W C ≤
      eigTailSum C K + K * (Module.finrank ℝ W : ℝ) := by
  let z : V → V → ℝ := fun i ↦ ⇑(hC.eigenvectorBasis i)
  have htrC : PaperLib.FullyNonlinearElliptic.subspaceTrace W C =
      ∑ i : V, hC.eigenvalues i * ‖W.starProjection (hC.eigenvectorBasis i)‖ ^ 2 := by
    conv_lhs => rw [← spectral_sum_vecMulVec hC]
    rw [subspaceTrace_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [PaperLib.FullyNonlinearElliptic.subspaceTrace_smul, subspaceTrace_vecMulVec]
  have hproj_sum : ∑ i : V, ‖W.starProjection (hC.eigenvectorBasis i)‖ ^ 2 =
      (Module.finrank ℝ W : ℝ) := by
    calc ∑ i : V, ‖W.starProjection (hC.eigenvectorBasis i)‖ ^ 2
        = ∑ i : V, PaperLib.FullyNonlinearElliptic.subspaceTrace W (Matrix.vecMulVec (z i) (z i)) :=
          Finset.sum_congr rfl fun i _ ↦ (subspaceTrace_vecMulVec W (z i)).symm
      _ = PaperLib.FullyNonlinearElliptic.subspaceTrace W (∑ i : V, Matrix.vecMulVec (z i) (z i)) :=
          (subspaceTrace_sum W Finset.univ _).symm
      _ = PaperLib.FullyNonlinearElliptic.subspaceTrace W 1 := by
          rw [sum_vecMulVec_eigenvectorBasis_eq_one hC]
      _ = (Module.finrank ℝ W : ℝ) := PaperLib.FullyNonlinearElliptic.subspaceTrace_one W
  rw [htrC, eigTailSum_eq_sum_eigenvalues hC K, ← hproj_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hp_le1 : ‖W.starProjection (hC.eigenvectorBasis i)‖ ^ 2 ≤ 1 := by
    have hnorm := W.norm_starProjection_apply_le (hC.eigenvectorBasis i)
    rw [hC.eigenvectorBasis.orthonormal.1 i] at hnorm
    nlinarith [norm_nonneg (W.starProjection (hC.eigenvectorBasis i))]
  have hp_nn : 0 ≤ ‖W.starProjection (hC.eigenvectorBasis i)‖ ^ 2 := sq_nonneg _
  split_ifs with hi
  · have := hK.trans hi; nlinarith
  · have := le_of_not_ge hi; nlinarith

private lemma hadamardPow_nat_apply {V : Type*} (M : Matrix V V ℝ) (q : ℕ) (i j : V) :
    M.hadamardPow (q : ℝ) i j = M i j ^ q := by
  rw [Matrix.hadamardPow_apply, Real.rpow_natCast]

private lemma posSemidef_hadamardPow_mul {V : Type*} [Finite V]
    {A B : Matrix V V ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Matrix.of (fun i j ↦ A i j * B i j) |>.PosSemidef := by
  let _ := Fintype.ofFinite V
  exact hA.hadamard hB

private lemma posSemidef_hadamardPow_nat {V : Type*} [Finite V]
    {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    ∀ q : ℕ, (M.hadamardPow (q : ℝ)).PosSemidef
  | 0 => by
      have h1 : M.hadamardPow ((0 : ℕ) : ℝ) = SimpleGraph.allOnesMatrix V ℝ := by
        ext i j; simp
      rw [h1]
      exact posSemidef_allOnesMatrix
  | q + 1 => by
      have hsucc : M.hadamardPow ((q + 1 : ℕ) : ℝ) =
          Matrix.of (fun i j ↦ (M.hadamardPow (q : ℝ)) i j * M i j) := by
        ext i j
        simp only [hadamardPow_nat_apply, Matrix.of_apply, pow_succ]
      rw [hsucc]
      exact posSemidef_hadamardPow_mul (posSemidef_hadamardPow_nat hM q) hM

private lemma posSemidef_sub_hadamardPow_nat {V : Type*} [Finite V]
    {X Y : Matrix V V ℝ} (hX : X.PosSemidef) (hYX : (Y - X).PosSemidef) :
    ∀ q : ℕ, (Y.hadamardPow (q : ℝ) - X.hadamardPow (q : ℝ)).PosSemidef
  | 0 => by
      have h0 : Y.hadamardPow ((0 : ℕ) : ℝ) - X.hadamardPow ((0 : ℕ) : ℝ) = 0 := by
        ext i j; simp
      rw [h0]
      exact Matrix.PosSemidef.zero
  | q + 1 => by
      have hsplit : Y.hadamardPow ((q + 1 : ℕ) : ℝ) - X.hadamardPow ((q + 1 : ℕ) : ℝ) =
          Matrix.of (fun i j ↦ (Y.hadamardPow (q : ℝ)) i j * (Y - X) i j) +
            Matrix.of (fun i j ↦ (Y.hadamardPow (q : ℝ) - X.hadamardPow (q : ℝ)) i j *
              X i j) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, hadamardPow_nat_apply]
        ring
      rw [hsplit]
      have hY : Y.PosSemidef := by simpa using hYX.add hX
      exact (posSemidef_hadamardPow_mul (posSemidef_hadamardPow_nat hY q) hYX).add
        (posSemidef_hadamardPow_mul (posSemidef_sub_hadamardPow_nat hX hYX q) hX)

private lemma hadamard_poly_lip {q : ℕ} (hq : q = 2 ∨ q = 3) {x y : ℝ}
    (hx_lo : -2 ≤ x) (hx_hi : x ≤ 3) (hy_lo : 0 ≤ y) (hy_hi : y ≤ 1) :
    |(x ^ q - x) - (y ^ q - y)| ≤ (if q = 2 then (5 : ℝ) else 26) * |x - y| := by
  rcases hq with rfl | rfl
  · simp only [↓reduceIte]
    have hfac : (x ^ 2 - x) - (y ^ 2 - y) = (x - y) * (x + y - 1) := by ring
    have hbound : |x + y - 1| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hfac, abs_mul]
    exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_eq (mul_comm _ _)
  · simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hfac : (x ^ 3 - x) - (y ^ 3 - y) = (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) := by ring
    have hnonneg : 0 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg (2 * x + y)]
    have hbound : |x ^ 2 + x * y + y ^ 2 - 1| ≤ 26 := by
      have hx2 : x ^ 2 ≤ 9 := by nlinarith
      have hy2 : y ^ 2 ≤ 1 := by nlinarith
      have hxy : x * y ≤ 9 := by nlinarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hfac, abs_mul]
    exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_eq (mul_comm _ _)

private lemma diag_sub_hadamardPow_bounds {q : ℕ} (hq : q = 2 ∨ q = 3)
    {c s : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hs1 : 1 ≤ s) :
    0 ≤ (c + s) ^ q - c ∧ (c + s) ^ q - c ≤ (3 * s) ^ q := by
  have h1cs : 1 ≤ c + s := by linarith
  have hpow_ge : c + s ≤ (c + s) ^ q := by
    rcases hq with rfl | rfl
    · nlinarith
    · have : 1 ≤ (c + s) ^ 2 := by nlinarith
      nlinarith
  have hpow_le : (c + s) ^ q ≤ (3 * s) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
  exact ⟨by linarith, by linarith⟩

private lemma compression_offdiag_frob_le {V : Type*} [Fintype V] [DecidableEq V]
    {A R D : Matrix V V ℝ} (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hR_psd : R.PosSemidef) (hR_diag : ∀ i, R i i ≤ 2)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {s : ℝ} {q : ℕ} (hq : q = 2 ∨ q = 3)
    (hD_diag : ∀ i, D i i = ((A + R) i i + s) ^ q - (A + R) i i)
    (hD_off : ∀ i j, i ≠ j → D i j = 0) :
    PaperLib.Matrix.frobNorm ((A + R + s • 1).hadamardPow (q : ℝ) - (A + R) - D) ≤
      (if q = 2 then (5 : ℝ) else 26) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) := by
  let C : Matrix V V ℝ := A + R
  let E : Matrix V V ℝ := (C + s • 1).hadamardPow (q : ℝ) - C - D
  let Lq : ℝ := if q = 2 then 5 else 26
  have hLq_pos : 0 < Lq := by rcases hq with rfl | rfl <;> norm_num [Lq]
  have hE_entry : ∀ i j : V, |E i j| ≤ Lq * |R i j| := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [E, C, hD_diag i, mul_nonneg hLq_pos.le (abs_nonneg _)]
    · have hEij : E i j = C i j ^ q - C i j := by
        simp [E, C, hij, hD_off i j hij]
      have hAij_poly : A i j ^ q - A i j = 0 := by
        rcases hA_bin i j with h | h <;> rcases hq with rfl | rfl <;> simp [h]
      have hRij_abs : |R i j| ≤ 2 := by
        have h1 := abs_apply_le_sqrt_diag_mul_diag hR_psd i j
        have h2 : √(R i i * R j j) ≤ √(2 * 2) := Real.sqrt_le_sqrt
          (mul_le_mul (hR_diag i) (hR_diag j) (diag_nonneg_of_posSemidef hR_psd j) (by norm_num))
        have h4 : √(2 * 2 : ℝ) = 2 := by
          rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        exact h1.trans (h2.trans_eq h4)
      have hA_bounds : 0 ≤ A i j ∧ A i j ≤ 1 := by rcases hA_bin i j with h | h <;> simp [h]
      have hC_lo : -2 ≤ C i j := by
        have h := (abs_le.mp hRij_abs).1
        exact by change -2 ≤ A i j + R i j; linarith
      have hC_hi : C i j ≤ 3 := by
        have h := (abs_le.mp hRij_abs).2
        exact by change A i j + R i j ≤ 3; linarith
      have hlip := hadamard_poly_lip hq hC_lo hC_hi hA_bounds.1 hA_bounds.2
      rw [hEij, ← sub_zero (C i j ^ q - C i j), ← hAij_poly]
      have hdiff : C i j - A i j = R i j := by simp [C]
      rwa [hdiff] at hlip
  have hE_sq : PaperLib.Matrix.frobNorm E ^ 2 ≤ (Lq * PaperLib.Matrix.frobNorm R) ^ 2 := by
    rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq, mul_pow,
      PaperLib.Matrix.frobNorm_sq_eq_sum_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hE_entry i j) 2
    simpa [mul_pow, sq_abs] using hsq
  exact (le_of_sq_le_sq_nonneg
    (mul_nonneg hLq_pos.le (PaperLib.Matrix.frobNorm_nonneg R)) hE_sq).trans
    (mul_le_mul_of_nonneg_left hR_frob hLq_pos.le)

private lemma compression_err_term3 {n : ℕ} (hn : appendixNStar ≤ n) {q : ℕ} (hq : q = 2 ∨ q = 3)
    {t S d : ℝ} (ht_pos : 0 < t) (hS_pos : 0 < S) (hd_nn : 0 ≤ d)
    (hd_le : d ≤ (S / t) ^ q) (htS : (n : ℝ) ^ (9 / 5 : ℝ) ≤ t * S) :
    (if q = 2 then (5 : ℝ) else 26) * (n : ℝ) ^ (2 / 3 : ℝ) * √d ≤
      (1 / 4 : ℝ) * (S ^ q / (n : ℝ) ^ (q - 1)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by simp [appendixNStar_def]) hn
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let Lq : ℝ := if q = 2 then 5 else 26
  have htSq : (n : ℝ) ^ (9 * (q : ℝ) / 5 : ℝ) ≤ (t * S) ^ q := by
    have h := pow_le_pow_left₀ (Real.rpow_pos_of_pos hnR_pos _).le htS q
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le] at h
    simpa [mul_comm, mul_div_assoc] using h
  have hLq_n : Lq ^ 2 * (n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (2 * (q - 1)) ≤
      (1 / 16 : ℝ) * (n : ℝ) ^ (9 * (q : ℝ) / 5 : ℝ) := by
    rcases hq with rfl | rfl
    · have hsq : (5 * (n : ℝ) ^ (-2 / 15 : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (appendix_q2_const_le hn) 2
      have hneg : ((n : ℝ) ^ (-2 / 15 : ℝ)) ^ 2 = (n : ℝ) ^ (-4 / 15 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]; norm_num
      rw [mul_pow, hneg] at hsq
      have hpow1 : (n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (2 * (2 - 1)) =
          (n : ℝ) ^ (18 / 5 : ℝ) * (n : ℝ) ^ (-4 / 15 : ℝ) := by
        rw [show 2 * (2 - 1) = 2 by rfl, ← Real.rpow_natCast, ← Real.rpow_add hnR_pos,
          ← Real.rpow_add hnR_pos]; norm_num
      rw [show Lq = 5 by simp [Lq], mul_assoc, hpow1]
      calc 5 ^ 2 * ((n : ℝ) ^ (18 / 5 : ℝ) * (n : ℝ) ^ (-4 / 15 : ℝ))
          = (5 ^ 2 * (n : ℝ) ^ (-4 / 15 : ℝ)) * (n : ℝ) ^ (18 / 5 : ℝ) := by ring
        _ ≤ (1 / 4 : ℝ) ^ 2 * (n : ℝ) ^ (18 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hnR_pos.le _)
        _ = (1 / 16 : ℝ) * (n : ℝ) ^ (9 * ((2 : ℕ) : ℝ) / 5 : ℝ) := by norm_num
    · have hsq : (26 * (n : ℝ) ^ (-1 / 30 : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (appendix_q3_const_le hn) 2
      have hneg : ((n : ℝ) ^ (-1 / 30 : ℝ)) ^ 2 = (n : ℝ) ^ (-1 / 15 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]; norm_num
      rw [mul_pow, hneg] at hsq
      have hpow1 : (n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (2 * (3 - 1)) =
          (n : ℝ) ^ (27 / 5 : ℝ) * (n : ℝ) ^ (-1 / 15 : ℝ) := by
        rw [show 2 * (3 - 1) = 4 by rfl, ← Real.rpow_natCast, ← Real.rpow_add hnR_pos,
          ← Real.rpow_add hnR_pos]; norm_num
      rw [show Lq = 26 by simp [Lq], mul_assoc, hpow1]
      calc 26 ^ 2 * ((n : ℝ) ^ (27 / 5 : ℝ) * (n : ℝ) ^ (-1 / 15 : ℝ))
          = (26 ^ 2 * (n : ℝ) ^ (-1 / 15 : ℝ)) * (n : ℝ) ^ (27 / 5 : ℝ) := by ring
        _ ≤ (1 / 4 : ℝ) ^ 2 * (n : ℝ) ^ (27 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hnR_pos.le _)
        _ = (1 / 16 : ℝ) * (n : ℝ) ^ (9 * ((3 : ℕ) : ℝ) / 5 : ℝ) := by norm_num
  have htq0 : t ^ q ≠ 0 := (pow_pos ht_pos q).ne'
  have hnq0 : (n : ℝ) ^ (2 * (q - 1)) ≠ 0 := (pow_pos hnR_pos _).ne'
  have h23 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]; norm_num
  have hLHS_eq : (Lq * (n : ℝ) ^ (2 / 3 : ℝ) * √d) ^ 2 = Lq ^ 2 * (n : ℝ) ^ (4 / 3 : ℝ) * d := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd_nn, h23]
  have hrhs_eq : ((1 / 4 : ℝ) * (S ^ q / (n : ℝ) ^ (q - 1))) ^ 2 =
      ((1 / 16 : ℝ) * (t * S) ^ q) * ((S / t) ^ q / (n : ℝ) ^ (2 * (q - 1))) := by
    rw [mul_pow, div_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm (q - 1) 2,
      div_pow, show q * 2 = q + q by ring, pow_add]
    field_simp
    ring
  have hsq_goal : (Lq * (n : ℝ) ^ (2 / 3 : ℝ) * √d) ^ 2 ≤
      ((1 / 4 : ℝ) * (S ^ q / (n : ℝ) ^ (q - 1))) ^ 2 := by
    rw [hLHS_eq, hrhs_eq]
    calc Lq ^ 2 * (n : ℝ) ^ (4 / 3 : ℝ) * d
        ≤ Lq ^ 2 * (n : ℝ) ^ (4 / 3 : ℝ) * (S / t) ^ q :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = (Lq ^ 2 * (n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (2 * (q - 1))) *
            ((S / t) ^ q / (n : ℝ) ^ (2 * (q - 1))) := by field_simp
      _ ≤ ((1 / 16 : ℝ) * (n : ℝ) ^ (9 * (q : ℝ) / 5 : ℝ)) *
            ((S / t) ^ q / (n : ℝ) ^ (2 * (q - 1))) :=
          mul_le_mul_of_nonneg_right hLq_n (by positivity)
      _ ≤ ((1 / 16 : ℝ) * (t * S) ^ q) * ((S / t) ^ q / (n : ℝ) ^ (2 * (q - 1))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htSq (by norm_num))
            (by positivity)
  exact le_of_sq_le_sq_nonneg
    (mul_nonneg (by norm_num) (div_nonneg (pow_nonneg hS_pos.le q) (by positivity))) hsq_goal

/-! ### Lemma A.1: Spectral Compression and Quadratic Alternative -/

/-- Spectral tail compression inequality: for `n ≥ 104^30`, `q ∈ {2, 3}`, and `t` above the
compression threshold with `t S(t) ≥ n^{9/5}`, compressing `C = A + R` at threshold `t` yields
`S(t^q / (16 n)^{q-1}) ≥ S(t)^q / (4 n^{q-1})`. -/
theorem eigTailSum_compression
    {V : Type*} [Fintype V]
    {A R : Matrix V V ℝ} (hA_sym : A.IsSymm) (hA_diag : ∀ i, A i i = 0)
    (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1) (hR_psd : R.PosSemidef)
    (hR_diag : ∀ i, R i i ≤ 2)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {s : ℝ} (hs1 : 1 ≤ s)
    (hlam : -s ≤ leastEigenvalue (A + R))
    (hn : appendixNStar ≤ Fintype.card V)
    {q : ℕ} (hq : q = 2 ∨ q = 3)
    {t : ℝ} (ht_pos : 0 < t)
    (ht_lo : 16 * s * (Fintype.card V : ℝ) ^ (1 - 1 / (q : ℝ)) ≤ t)
    (htS : (Fintype.card V : ℝ) ^ (9 / 5 : ℝ) ≤ t * eigTailSum (A + R) t) :
    (eigTailSum (A + R) t) ^ q / (4 * (Fintype.card V : ℝ) ^ (q - 1)) ≤
      eigTailSum (A + R) (t ^ q / (16 * (Fintype.card V : ℝ)) ^ (q - 1)) := by
  classical
  let C : Matrix V V ℝ := A + R
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le (by simp [appendixNStar_def]) hn
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hne : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  have hR_sym : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_psd.isHermitian
  have hC : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA_sym.add hR_sym)
  have hS_pos : 0 < eigTailSum C t :=
    (mul_pos_iff_of_pos_left ht_pos).mp (lt_of_lt_of_le (Real.rpow_pos_of_pos hnR_pos _) htS)
  let z : V → V → ℝ := fun i ↦ ⇑(hC.eigenvectorBasis i)
  let I : Finset V := Finset.univ.filter fun i : V ↦ t ≤ hC.eigenvalues i
  have hS_eq : eigTailSum C t = ∑ i ∈ I, hC.eigenvalues i := by
    rw [eigTailSum_eq_sum_eigenvalues hC, ← Finset.sum_filter]
  have hI_le : (I.card : ℝ) ≤ eigTailSum C t / t := by
    rw [le_div_iff₀ ht_pos, hS_eq]
    calc (I.card : ℝ) * t = ∑ _ ∈ I, t := by simp
      _ ≤ ∑ i ∈ I, hC.eigenvalues i := Finset.sum_le_sum fun _ hi ↦ (Finset.mem_filter.mp hi).2
  let X : Matrix V V ℝ := ∑ i ∈ I, hC.eigenvalues i • Matrix.vecMulVec (z i) (z i)
  have hX_psd : X.PosSemidef := Matrix.posSemidef_sum I fun i hi ↦ by
    have hvec : (Matrix.vecMulVec (z i) (z i)).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (z i)
    exact hvec.smul (ht_pos.le.trans (Finset.mem_filter.mp hi).2)
  have hCsX_psd : (C + s • (1 : Matrix V V ℝ) - X).PosSemidef := by
    let coeff : V → ℝ := fun i ↦ (if i ∈ I then 0 else hC.eigenvalues i) + s
    have hX_univ : X = ∑ i : V, (if i ∈ I then hC.eigenvalues i else 0) •
        Matrix.vecMulVec (z i) (z i) := by simp [X]
    have hdecomp : C + s • (1 : Matrix V V ℝ) - X =
        ∑ i : V, coeff i • Matrix.vecMulVec (z i) (z i) := by
      conv_lhs =>
        rw [← spectral_sum_vecMulVec hC, ← sum_vecMulVec_eigenvectorBasis_eq_one hC,
          Finset.smul_sum, hX_univ]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul, ← sub_smul]; congr 1; dsimp only [coeff]; split_ifs <;> ring
    rw [hdecomp]
    refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
    have hcoeff_nn : 0 ≤ coeff i := by
      dsimp only [coeff]; split_ifs
      · linarith
      · have hle : leastEigenvalue C ≤ hC.eigenvalues i := by
          let e : Fin (Fintype.card V) ≃ V :=
            Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
          have hi_eq : hC.eigenvalues i = hC.eigenvalues₀ (e.symm i) := by
            simpa [e] using hC.eigenvalues_apply_equivOfCardEq (e.symm i)
          rw [leastEigenvalue_eq_eigenvalues₀ hC, hi_eq]
          exact hC.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm i).isLt)
        linarith
    have hvec : (Matrix.vecMulVec (z i) (z i)).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (z i)
    exact hvec.smul hcoeff_nn
  have hhad_psd :
      ((C + s • (1 : Matrix V V ℝ)).hadamardPow (q : ℝ) - X.hadamardPow (q : ℝ)).PosSemidef :=
    posSemidef_sub_hadamardPow_nat hX_psd hCsX_psd q
  let hadamardVec : (Fin q → I) → EuclideanSpace ℝ V :=
    fun p ↦ WithLp.toLp 2 (fun v ↦ ∏ m : Fin q, z (p m).1 v)
  let W : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ (Set.range hadamardVec)
  let d : ℝ := (Module.finrank ℝ W : ℝ)
  have hd_le_card : Module.finrank ℝ W ≤ I.card ^ q :=
    (finrank_range_le_card hadamardVec).trans_eq (by simp [Fintype.card_coe, Fintype.card_fin])
  have hd_le : d ≤ (eigTailSum C t / t) ^ q :=
    (Nat.cast_le.mpr hd_le_card).trans
      (by push_cast; exact pow_le_pow_left₀ (by positivity) hI_le q)
  have hX_pow_eq : X.hadamardPow (q : ℝ) = ∑ p : Fin q → I,
      (∏ m : Fin q, hC.eigenvalues (p m).1) •
        Matrix.vecMulVec (fun u ↦ (hadamardVec p).ofLp u)
          (fun v ↦ (hadamardVec p).ofLp v) := by
    ext u v
    have hXuv : X u v = ∑ i : I, hC.eigenvalues i.1 * (z i.1 u * z i.1 v) := by
      simp only [X, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
      rw [← Finset.sum_coe_sort I]
    rw [hadamardPow_nat_apply, hXuv, Fintype.sum_pow]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      hadamardVec]
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [Finset.prod_mul_distrib]
  have hrange_le : LinearMap.range (Matrix.toEuclideanLin (X.hadamardPow (q : ℝ))) ≤ W := by
    rintro _ ⟨x, rfl⟩
    rw [hX_pow_eq, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem W fun p _ ↦ ?_
    have hcol : Matrix.toEuclideanLin (Matrix.vecMulVec (fun u ↦ (hadamardVec p).ofLp u)
          (fun v ↦ (hadamardVec p).ofLp v)) x =
        ((fun v ↦ (hadamardVec p).ofLp v) ⬝ᵥ x.ofLp) • hadamardVec p := by
      ext v
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [map_smul, LinearMap.smul_apply, hcol]
    exact Submodule.smul_mem W _ (Submodule.smul_mem W _ (Submodule.subset_span ⟨p, rfl⟩))
  have htrX : X.trace = eigTailSum C t := by
    rw [hS_eq]
    simp only [X, Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hzi : ∑ v : V, z i v * z i v = 1 := by
      have hsq : ‖hC.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hC.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [z, sq] using hsq
    rw [← Finset.mul_sum, hzi, mul_one]
  have hholder : (eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1) ≤
      PaperLib.FullyNonlinearElliptic.subspaceTrace W
        ((C + s • (1 : Matrix V V ℝ)).hadamardPow (q : ℝ)) := by
    have hq_ge1 : 1 ≤ q := by rcases hq with rfl | rfl <;> omega
    have hpow_le := pow_sum_div_card_le_sum_pow
      (fun v (_ : v ∈ (Finset.univ : Finset V)) ↦ diag_nonneg_of_posSemidef hX_psd v) (q - 1)
    rw [Nat.sub_add_cancel hq_ge1, Finset.card_univ] at hpow_le
    have hX_tr_pow : (X.hadamardPow (q : ℝ)).trace = ∑ v : V, X v v ^ q := by
      simp [Matrix.trace]
    calc (eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1)
        = (∑ v : V, X v v) ^ q / (n : ℝ) ^ (q - 1) := by rw [← htrX]; rfl
      _ ≤ ∑ v : V, X v v ^ q := hpow_le
      _ = (X.hadamardPow (q : ℝ)).trace := hX_tr_pow.symm
      _ = PaperLib.FullyNonlinearElliptic.subspaceTrace W (X.hadamardPow (q : ℝ)) :=
          (subspaceTrace_eq_trace_of_range_le hrange_le).symm
      _ ≤ PaperLib.FullyNonlinearElliptic.subspaceTrace W
            ((C + s • (1 : Matrix V V ℝ)).hadamardPow (q : ℝ)) :=
          subspaceTrace_mono_of_posSemidef W hhad_psd
  let D : Matrix V V ℝ := Matrix.diagonal fun i ↦ (C i i + s) ^ q - C i i
  let E : Matrix V V ℝ := (C + s • (1 : Matrix V V ℝ)).hadamardPow (q : ℝ) - C - D
  have hCDE : (C + s • (1 : Matrix V V ℝ)).hadamardPow (q : ℝ) = C + D + E := by
    simp only [E]; abel
  have hD_bound : PaperLib.FullyNonlinearElliptic.subspaceTrace W D ≤ (3 * s) ^ q * d := by
    have hdiag_le : ((3 * s) ^ q • (1 : Matrix V V ℝ) - D).PosSemidef := by
      have hmat : (3 * s) ^ q • (1 : Matrix V V ℝ) - D =
          Matrix.diagonal fun i ↦ (3 * s) ^ q - ((C i i + s) ^ q - C i i) := by
        ext i j; by_cases hij : i = j <;> simp [D, hij]
      rw [hmat]
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      have hCii0 : 0 ≤ C i i := by simpa [C, hA_diag i] using diag_nonneg_of_posSemidef hR_psd i
      have hCii2 : C i i ≤ 2 := by simpa [C, hA_diag i] using hR_diag i
      simpa using sub_nonneg.mpr (diag_sub_hadamardPow_bounds hq hCii0 hCii2 hs1).2
    exact (subspaceTrace_mono_of_posSemidef W hdiag_le).trans_eq
      (by rw [PaperLib.FullyNonlinearElliptic.subspaceTrace_smul,
        PaperLib.FullyNonlinearElliptic.subspaceTrace_one])
  let Lq : ℝ := if q = 2 then 5 else 26
  have hE_frob : PaperLib.Matrix.frobNorm E ≤ Lq * (n : ℝ) ^ (2 / 3 : ℝ) :=
    compression_offdiag_frob_le hA_bin hR_psd hR_diag hR_frob hq
      (fun i ↦ by simp [D, C]) (fun i j hij ↦ by simp [D, hij])
  have hE_bound :
      PaperLib.FullyNonlinearElliptic.subspaceTrace W E ≤ Lq * (n : ℝ) ^ (2 / 3 : ℝ) * √d := by
    have h1 := (abs_le.mp (abs_subspaceTrace_le W E)).2
    have h2 := mul_le_mul_of_nonneg_left hE_frob (Real.sqrt_nonneg d)
    linarith
  let K : ℝ := t ^ q / (16 * (n : ℝ)) ^ (q - 1)
  have hK_pos : 0 < K := div_pos (pow_pos ht_pos q) (pow_pos (by positivity) (q - 1))
  have hC_bound : PaperLib.FullyNonlinearElliptic.subspaceTrace W C ≤ eigTailSum C K + K * d :=
    subspaceTrace_le_eigTailSum_add hC W hK_pos.le
  have htr_eq :
      PaperLib.FullyNonlinearElliptic.subspaceTrace W
          ((C + s • (1 : Matrix V V ℝ)).hadamardPow (q : ℝ)) =
        PaperLib.FullyNonlinearElliptic.subspaceTrace W C +
          PaperLib.FullyNonlinearElliptic.subspaceTrace W D +
          PaperLib.FullyNonlinearElliptic.subspaceTrace W E := by
    rw [hCDE, PaperLib.FullyNonlinearElliptic.subspaceTrace_add,
      PaperLib.FullyNonlinearElliptic.subspaceTrace_add]
  have hS_pow_pos : 0 < (eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1) :=
    div_pos (pow_pos hS_pos q) (pow_pos hnR_pos (q - 1))
  have hterm1 : K * d ≤ (1 / 16 : ℝ) * ((eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1)) := by
    have h16_le : (16 : ℝ) ≤ 16 ^ (q - 1) := by rcases hq with rfl | rfl <;> norm_num
    have htq0 : t ^ q ≠ 0 := pow_ne_zero q ht_pos.ne'
    calc K * d ≤ K * (eigTailSum C t / t) ^ q := mul_le_mul_of_nonneg_left hd_le hK_pos.le
      _ = (1 / (16 : ℝ) ^ (q - 1)) * ((eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1)) := by
          simp only [K, mul_pow, div_pow]; field_simp
      _ ≤ (1 / 16 : ℝ) * ((eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1)) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) h16_le) hS_pow_pos.le
  have hterm2 : (3 * s) ^ q * d ≤
      (9 / 256 : ℝ) * ((eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1)) := by
    have hs0 : 0 ≤ s := by linarith
    have hst : s / t ≤ (16 * (n : ℝ) ^ (1 - 1 / (q : ℝ)))⁻¹ := by
      have hden_pos : 0 < 16 * (n : ℝ) ^ (1 - 1 / (q : ℝ)) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hnR_pos _)
      rw [div_le_iff₀ ht_pos, inv_mul_eq_div, le_div_iff₀ hden_pos]; linarith
    have hpow_st : (3 * (s / t)) ^ q ≤ (3 / 16 : ℝ) ^ q / (n : ℝ) ^ (q - 1) := by
      have h1 : (3 * (s / t)) ^ q ≤ (3 * (16 * (n : ℝ) ^ (1 - 1 / (q : ℝ)))⁻¹) ^ q :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hst (by norm_num)) q
      have hnpow : ((n : ℝ) ^ (1 - 1 / (q : ℝ))) ^ q = (n : ℝ) ^ (q - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le, ← Real.rpow_natCast]
        have hexp : (1 - 1 / (q : ℝ)) * (q : ℝ) = ((q - 1 : ℕ) : ℝ) := by
          rcases hq with rfl | rfl <;> norm_num
        rw [hexp]
      rw [mul_pow, mul_pow, inv_pow, mul_pow, hnpow, mul_inv] at h1
      calc (3 * (s / t)) ^ q = 3 ^ q * (s / t) ^ q := mul_pow _ _ _
        _ ≤ 3 ^ q * ((16 ^ q)⁻¹ * ((n : ℝ) ^ (q - 1))⁻¹) := h1
        _ = (3 / 16 : ℝ) ^ q / (n : ℝ) ^ (q - 1) := by rw [div_pow]; ring
    have h316 : (3 / 16 : ℝ) ^ q ≤ 9 / 256 := by rcases hq with rfl | rfl <;> norm_num
    calc (3 * s) ^ q * d ≤ (3 * s) ^ q * (eigTailSum C t / t) ^ q :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = (3 * (s / t)) ^ q * (eigTailSum C t) ^ q := by
          rw [mul_pow, div_pow, mul_pow, div_pow]; ring
      _ ≤ ((3 / 16 : ℝ) ^ q / (n : ℝ) ^ (q - 1)) * (eigTailSum C t) ^ q :=
          mul_le_mul_of_nonneg_right hpow_st (pow_nonneg hS_pos.le q)
      _ = (3 / 16 : ℝ) ^ q * ((eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1)) := by ring
      _ ≤ (9 / 256 : ℝ) * ((eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1)) :=
          mul_le_mul_of_nonneg_right h316 hS_pow_pos.le
  have hterm3 : Lq * (n : ℝ) ^ (2 / 3 : ℝ) * √d ≤
      (1 / 4 : ℝ) * ((eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1)) :=
    compression_err_term3 hn hq ht_pos hS_pos (Nat.cast_nonneg _) hd_le htS
  have hsum_err : (K + (3 * s) ^ q) * d + Lq * (n : ℝ) ^ (2 / 3 : ℝ) * √d ≤
      (3 / 4 : ℝ) * ((eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1)) := by nlinarith
  linarith [show (eigTailSum C t) ^ q / (4 * (n : ℝ) ^ (q - 1)) =
    (1 / 4 : ℝ) * ((eigTailSum C t) ^ q / (n : ℝ) ^ (q - 1)) by ring]

/-- Quadratic spectral compression alternative (generalizing the upper bound `s ≤ n^{1/4}`): for
`t ≥ 16 s √n`, `S(t) ≤ max (2 √(n S(t^2 / (16 n)))) (n^{9/5} / t)`. -/
theorem eigTailSum_le_max_quadratic
    {V : Type*} [Fintype V]
    {A R : Matrix V V ℝ} (hA_sym : A.IsSymm) (hA_diag : ∀ i, A i i = 0)
    (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1) (hR_psd : R.PosSemidef)
    (hR_diag : ∀ i, R i i ≤ 2)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {s : ℝ} (hs1 : 1 ≤ s)
    (hlam : -s ≤ leastEigenvalue (A + R)) (hn : appendixNStar ≤ Fintype.card V)
    {t : ℝ} (ht_lo : 16 * s * √(Fintype.card V : ℝ) ≤ t) :
    eigTailSum (A + R) t ≤
      max (2 * √((Fintype.card V : ℝ) * eigTailSum (A + R) (t ^ 2 / (16 * (Fintype.card V : ℝ)))))
        ((Fintype.card V : ℝ) ^ (9 / 5 : ℝ) / t) := by
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le (by simp [appendixNStar_def]) hn
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  by_cases htS : (n : ℝ) ^ (9 / 5 : ℝ) ≤ t * eigTailSum (A + R) t
  · have hrt : (n : ℝ) ^ (1 - 1 / ((2 : ℕ) : ℝ)) = √(n : ℝ) := by
      rw [Real.sqrt_eq_rpow]; congr 1; norm_num
    have hcomp := eigTailSum_compression hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob
      hs1 hlam hn (Or.inl rfl) ht_pos (by rw [hrt]; exact ht_lo) htS
    simp only [Nat.add_one_sub_one, pow_one] at hcomp
    refine le_max_of_le_left (le_of_sq_le_sq_nonneg (by positivity) ?_)
    have hSK_nn := eigTailSum_nonneg (A + R) (by positivity : 0 ≤ t ^ 2 / (16 * (n : ℝ)))
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hnR_pos.le hSK_nn)]
    have hmul : eigTailSum (A + R) t ^ 2 ≤
        4 * (n : ℝ) * eigTailSum (A + R) (t ^ 2 / (16 * (n : ℝ))) := by
      rw [div_le_iff₀ (by positivity)] at hcomp; linarith
    linarith
  · push Not at htS
    exact le_max_of_le_right ((le_div_iff₀ ht_pos).mpr (mul_comm t _ ▸ htS.le))

/-! ### Lemma A.2: Polynomial Spectral Tail Decay -/

private lemma tail_step {V : Type*} [Fintype V]
    {A R : Matrix V V ℝ} (hA_sym : A.IsSymm) (hA_diag : ∀ i, A i i = 0)
    (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1) (hR_psd : R.PosSemidef)
    (hR_diag : ∀ i, R i i ≤ 2)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ (Fintype.card V : ℝ) ^ (1 / 4 : ℝ))
    (hlam : -s ≤ leastEigenvalue (A + R))
    (hn : appendixNStar ≤ Fintype.card V)
    {q : ℕ} (hq : q = 2 ∨ q = 3)
    {c : ℝ} (hc_pos : 0 < c) (hc_hi : c ≤ 1 / (q : ℝ) - 1 / 4)
    (hF : (Fintype.card V : ℝ) ^ (3 * c / 4) <
      eigTailSum (A + R) (16 * (Fintype.card V : ℝ) ^ (1 - c)) / (4 * (Fintype.card V : ℝ))) :
    (Fintype.card V : ℝ) ^ (3 * ((q : ℝ) * c) / 4) <
      eigTailSum (A + R) (16 * (Fintype.card V : ℝ) ^ (1 - (q : ℝ) * c)) /
        (4 * (Fintype.card V : ℝ)) := by
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le (by simp [appendixNStar_def]) hn
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnR_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  let x : ℝ := 16 * (n : ℝ) ^ (1 - c)
  have hx_pos : 0 < x := mul_pos (by norm_num) (Real.rpow_pos_of_pos hnR_pos _)
  have hx_lo : 16 * s * (n : ℝ) ^ (1 - 1 / (q : ℝ)) ≤ x := by
    have hexp : (1 / 4 : ℝ) + (1 - 1 / (q : ℝ)) ≤ 1 - c := by linarith
    calc 16 * s * (n : ℝ) ^ (1 - 1 / (q : ℝ))
        ≤ 16 * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 1 / (q : ℝ)) := by gcongr
      _ = 16 * (n : ℝ) ^ ((1 / 4 : ℝ) + (1 - 1 / (q : ℝ))) := by
          rw [mul_assoc, ← Real.rpow_add hnR_pos]
      _ ≤ 16 * (n : ℝ) ^ (1 - c) := by gcongr
  have hc_le_half : c ≤ 1 / 2 := by
    have : 1 / (q : ℝ) ≤ 1 / 2 := by rcases hq with rfl | rfl <;> norm_num
    linarith
  have hxS : (n : ℝ) ^ (9 / 5 : ℝ) ≤ x * eigTailSum (A + R) x := by
    have hS_gt : 4 * (n : ℝ) ^ (1 + 3 * c / 4) < eigTailSum (A + R) x := by
      have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (n : ℝ))).mp hF
      rw [mul_comm, mul_assoc, ← Real.rpow_one_add' hnR_pos.le (by positivity)] at hmul
      exact hmul
    calc (n : ℝ) ^ (9 / 5 : ℝ)
        ≤ (n : ℝ) ^ (2 - c / 4) := Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by linarith)
      _ ≤ 64 * (n : ℝ) ^ (2 - c / 4) := by
          have := Real.rpow_nonneg hnR_pos.le (2 - c / 4); linarith
      _ = x * (4 * (n : ℝ) ^ (1 + 3 * c / 4)) := by
          dsimp only [x]
          calc 64 * (n : ℝ) ^ (2 - c / 4)
              = 16 * 4 * ((n : ℝ) ^ (1 - c) * (n : ℝ) ^ (1 + 3 * c / 4)) := by
                rw [← Real.rpow_add hnR_pos]; ring_nf
            _ = (16 * (n : ℝ) ^ (1 - c)) * (4 * (n : ℝ) ^ (1 + 3 * c / 4)) := by ring
      _ ≤ x * eigTailSum (A + R) x := by gcongr
  have hcomp := eigTailSum_compression hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob
    hs1 hlam hn hq hx_pos hx_lo hxS
  have hx_step : x ^ q / (16 * (n : ℝ)) ^ (q - 1) = 16 * (n : ℝ) ^ (1 - (q : ℝ) * c) := by
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rcases hq with rfl | rfl <;> norm_num
    rw [show x = 16 * (n : ℝ) ^ (1 - c) from rfl, mul_pow, mul_pow]
    have h16_pow : (16 : ℝ) ^ q / (16 : ℝ) ^ (q - 1) = 16 := by
      rcases hq with rfl | rfl <;> norm_num
    have hn_pow : ((n : ℝ) ^ (1 - c)) ^ q / (n : ℝ) ^ (q - 1) =
        (n : ℝ) ^ (1 - (q : ℝ) * c) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - c)), ← Real.rpow_mul hnR_pos.le,
        ← Real.rpow_natCast (n : ℝ) (q - 1), ← Real.rpow_sub hnR_pos, hq_sub]
      congr 1; ring
    calc (16 : ℝ) ^ q * ((n : ℝ) ^ (1 - c)) ^ q / ((16 : ℝ) ^ (q - 1) * (n : ℝ) ^ (q - 1))
        = ((16 : ℝ) ^ q / (16 : ℝ) ^ (q - 1)) *
            (((n : ℝ) ^ (1 - c)) ^ q / (n : ℝ) ^ (q - 1)) := by ring
      _ = 16 * (n : ℝ) ^ (1 - (q : ℝ) * c) := by rw [h16_pow, hn_pow]
  rw [hx_step] at hcomp
  have hF_pow : (n : ℝ) ^ (3 * ((q : ℝ) * c) / 4) <
      (eigTailSum (A + R) x / (4 * (n : ℝ))) ^ q := by
    have hq_ne : q ≠ 0 := by rcases hq with rfl | rfl <;> decide
    have h := pow_lt_pow_left₀ hF (Real.rpow_nonneg hnR_pos.le _) hq_ne
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le] at h
    have hexp : (3 * c / 4) * (q : ℝ) = 3 * ((q : ℝ) * c) / 4 := by ring
    rwa [hexp] at h
  have h4_eq : (eigTailSum (A + R) x / (4 * (n : ℝ))) ^ q ≤
      (eigTailSum (A + R) x) ^ q / (4 * (n : ℝ) ^ (q - 1)) / (4 * (n : ℝ)) := by
    have hS_nn := eigTailSum_nonneg (A + R) hx_pos.le
    rcases hq with rfl | rfl
    · exact (show (eigTailSum (A + R) x / (4 * (n : ℝ))) ^ 2 =
        (eigTailSum (A + R) x) ^ 2 / (4 * (n : ℝ) ^ (2 - 1)) / (4 * (n : ℝ)) by ring).le
    · have h3 : (eigTailSum (A + R) x / (4 * (n : ℝ))) ^ 3 = (1 / 4 : ℝ) *
          ((eigTailSum (A + R) x) ^ 3 / (4 * (n : ℝ) ^ (3 - 1)) / (4 * (n : ℝ))) := by ring
      rw [h3]
      linarith [show 0 ≤ (eigTailSum (A + R) x) ^ 3 / (4 * (n : ℝ) ^ (3 - 1)) / (4 * (n : ℝ))
        by positivity]
  exact hF_pow.trans_le (h4_eq.trans (div_le_div_of_nonneg_right hcomp (by positivity)))

private lemma tail_step_pow_two {V : Type*} [Fintype V]
    {A R : Matrix V V ℝ} (hA_sym : A.IsSymm) (hA_diag : ∀ i, A i i = 0)
    (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1) (hR_psd : R.PosSemidef)
    (hR_diag : ∀ i, R i i ≤ 2)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ (Fintype.card V : ℝ) ^ (1 / 4 : ℝ))
    (hlam : -s ≤ leastEigenvalue (A + R))
    (hn : appendixNStar ≤ Fintype.card V)
    (k : ℕ) :
    ∀ c : ℝ, 0 < c → (2 : ℝ) ^ k * c ≤ 1 / 2 →
      (Fintype.card V : ℝ) ^ (3 * c / 4) <
        eigTailSum (A + R) (16 * (Fintype.card V : ℝ) ^ (1 - c)) / (4 * (Fintype.card V : ℝ)) →
      (Fintype.card V : ℝ) ^ (3 * ((2 : ℝ) ^ k * c) / 4) <
        eigTailSum (A + R) (16 * (Fintype.card V : ℝ) ^ (1 - (2 : ℝ) ^ k * c)) /
          (4 * (Fintype.card V : ℝ)) := by
  induction k with
  | zero => intro c _ _ hF; simpa using hF
  | succ m ih =>
    intro c hc_pos hck hF
    have hcm : (2 : ℝ) ^ m * c ≤ 1 / 4 := by
      have : (2 : ℝ) ^ (m + 1) * c = 2 * ((2 : ℝ) ^ m * c) := by ring
      linarith
    have hFm := ih c hc_pos (by linarith) hF
    have hnext := tail_step hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob hs1 hs2 hlam hn
      (Or.inl rfl) (mul_pos (pow_pos (by norm_num) m) hc_pos) (by norm_num; exact hcm) hFm
    rwa [show ((2 : ℕ) : ℝ) * ((2 : ℝ) ^ m * c) = (2 : ℝ) ^ (m + 1) * c by ring] at hnext

/-- Polynomial spectral tail decay: for `n ≥ 104^30` and `16 n^{7/8} ≤ t ≤ 2 n`,
`S(t) ≤ 4 n (16 n / t)^{3/4}`. -/
theorem eigTailSum_tail_le
    {V : Type*} [Fintype V]
    {A R : Matrix V V ℝ} (hA_sym : A.IsSymm) (hA_diag : ∀ i, A i i = 0)
    (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1) (hR_psd : R.PosSemidef)
    (hR_diag : ∀ i, R i i ≤ 2)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ (Fintype.card V : ℝ) ^ (1 / 4 : ℝ))
    (hlam : -s ≤ leastEigenvalue (A + R))
    (hn : appendixNStar ≤ Fintype.card V)
    {t : ℝ} (ht_lo : 16 * (Fintype.card V : ℝ) ^ (7 / 8 : ℝ) ≤ t)
    (ht_hi : t ≤ 2 * (Fintype.card V : ℝ)) :
    eigTailSum (A + R) t ≤
      4 * (Fintype.card V : ℝ) * ((16 * (Fintype.card V : ℝ)) / t) ^ (3 / 4 : ℝ) := by
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le (by simp [appendixNStar_def]) hn
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnR_gt1 : (1 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by simp [appendixNStar_def]) hn : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hnR_gt1
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  have h16nt_gt1 : 1 < 16 * (n : ℝ) / t := by
    have : 8 ≤ 16 * (n : ℝ) / t := (le_div_iff₀ ht_pos).mpr (by linarith); linarith
  let a : ℝ := Real.log (16 * (n : ℝ) / t) / Real.log n
  have ha_pos : 0 < a := div_pos (Real.log_pos h16nt_gt1) hlog_pos
  have ha_le : a ≤ 1 / 8 := by
    have h16nt_le : 16 * (n : ℝ) / t ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [div_le_iff₀ ht_pos]
      calc 16 * (n : ℝ) = (16 * (n : ℝ) ^ (7 / 8 : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hnR_pos]; norm_num
        _ ≤ t * (n : ℝ) ^ (1 / 8 : ℝ) := by gcongr
        _ = (n : ℝ) ^ (1 / 8 : ℝ) * t := mul_comm _ _
    have hlog_le := (Real.log_le_log (by positivity) h16nt_le).trans (Real.log_rpow hnR_pos _).le
    exact (div_le_iff₀ hlog_pos).mpr hlog_le
  have hna_eq : (n : ℝ) ^ a = 16 * (n : ℝ) / t := by
    rw [Real.rpow_def_of_pos hnR_pos, mul_comm, div_mul_cancel₀ _ hlog_pos.ne']
    exact Real.exp_log (by positivity)
  have ht_eq : t = 16 * (n : ℝ) ^ (1 - a) := by
    rw [Real.rpow_sub hnR_pos, Real.rpow_one, hna_eq]
    have hn0 : (n : ℝ) ≠ 0 := hnR_pos.ne'; field_simp
  have hrhs_eq : 4 * (n : ℝ) * ((16 * (n : ℝ)) / t) ^ (3 / 4 : ℝ) =
      4 * (n : ℝ) * (n : ℝ) ^ (3 * a / 4) := by
    rw [← hna_eq, ← Real.rpow_mul hnR_pos.le]; ring_nf
  rw [hrhs_eq]
  by_contra! hgt
  have hF_start : (n : ℝ) ^ (3 * a / 4) <
      eigTailSum (A + R) (16 * (n : ℝ) ^ (1 - a)) / (4 * (n : ℝ)) := by
    rw [← ht_eq, lt_div_iff₀ (by positivity)]; linarith
  have hex : ∃ j : ℕ, 1 / 3 ≤ (2 : ℝ) ^ j * a := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((1 / 3 : ℝ) / a) (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, (div_le_iff₀ ha_pos).mp hj.le⟩
  classical
  let j : ℕ := Nat.find hex
  have hj_spec : 1 / 3 ≤ (2 : ℝ) ^ j * a := Nat.find_spec hex
  have hj_ge2 : 2 ≤ j := by
    by_contra! hj_lt
    interval_cases j
    · simp only [pow_zero, one_mul] at hj_spec; linarith
    · simp only [pow_one] at hj_spec; linarith
  have hj_prev : (2 : ℝ) ^ (j - 1) * a < 1 / 3 :=
    not_le.mp (Nat.find_min hex (Nat.sub_lt (by omega) Nat.one_pos))
  have hj_lt_23 : (2 : ℝ) ^ j * a < 2 / 3 := by
    have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hmul : (2 : ℝ) ^ j * a = 2 * ((2 : ℝ) ^ (j - 1) * a) := by rw [hpow]; ring
    linarith
  have hfinal : ∃ ba : ℝ, 1 / 3 ≤ ba ∧ ba ≤ 1 / 2 ∧
      (n : ℝ) ^ (3 * ba / 4) <
        eigTailSum (A + R) (16 * (n : ℝ) ^ (1 - ba)) / (4 * (n : ℝ)) := by
    by_cases hj_half : (2 : ℝ) ^ j * a ≤ 1 / 2
    · exact ⟨(2 : ℝ) ^ j * a, hj_spec, hj_half,
        tail_step_pow_two hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob
          hs1 hs2 hlam hn j a ha_pos hj_half hF_start⟩
    · push Not at hj_half
      have hj_ge3 : 3 ≤ j := by
        by_contra! hj_lt3
        have hj2 : j = 2 := by omega
        rw [hj2] at hj_half; norm_num at hj_half; linarith
      have ha_lt_112 : a ≤ 1 / 12 := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := by
          have : (2 : ℕ) ≤ j - 1 := by omega
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ (j - 1) := by gcongr; norm_num
        have h1 := mul_le_mul_of_nonneg_right h4 ha_pos.le
        linarith
      have hq3 := tail_step hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob
        hs1 hs2 hlam hn (Or.inr rfl) ha_pos (by norm_num; exact ha_lt_112) hF_start
      have hba_eq : (2 : ℝ) ^ (j - 2) * ((3 : ℝ) * a) = (3 / 4 : ℝ) * ((2 : ℝ) ^ j * a) := by
        have hpow : (2 : ℝ) ^ j = 4 * (2 : ℝ) ^ (j - 2) := by
          conv_lhs => rw [show j = (j - 2) + 2 by omega, pow_add]
          ring
        rw [hpow]; ring
      have hba_lo : 1 / 3 ≤ (2 : ℝ) ^ (j - 2) * ((3 : ℝ) * a) := by linarith
      have hba_hi : (2 : ℝ) ^ (j - 2) * ((3 : ℝ) * a) ≤ 1 / 2 := by linarith
      exact ⟨(2 : ℝ) ^ (j - 2) * ((3 : ℝ) * a), hba_lo, hba_hi,
        tail_step_pow_two hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob
          hs1 hs2 hlam hn (j - 2) ((3 : ℝ) * a) (mul_pos (by norm_num) ha_pos) hba_hi hq3⟩
  rcases hfinal with ⟨ba, hba_lo, _hba_hi, hF_ba⟩
  have hS_upper := eigTailSum_le_three_mul_card_mul hA_sym hA_diag hR_psd hR_diag hs1 hlam
    (16 * (n : ℝ) ^ (1 - ba))
  have hF_upper : eigTailSum (A + R) (16 * (n : ℝ) ^ (1 - ba)) / (4 * (n : ℝ)) ≤
      (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc eigTailSum (A + R) (16 * (n : ℝ) ^ (1 - ba)) / (4 * (n : ℝ))
        ≤ (3 * (n : ℝ) * s) / (4 * (n : ℝ)) := div_le_div_of_nonneg_right hS_upper (by positivity)
      _ = (3 / 4 : ℝ) * s := by have hn0 : (n : ℝ) ≠ 0 := hnR_pos.ne'; field_simp
      _ ≤ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr
  have hn14_le : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (3 * ba / 4) :=
    Real.rpow_le_rpow_of_exponent_le hnR_gt1.le (by linarith)
  have hn14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnR_pos _
  linarith

end Papers.arxiv_2610_02681
