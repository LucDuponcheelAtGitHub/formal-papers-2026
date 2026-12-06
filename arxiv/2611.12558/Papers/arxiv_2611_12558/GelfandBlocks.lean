module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2611_12558.GelfandProps

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Hyperbolic Layer Block Bounds, Reverse-Exponent Lemma, and Sampling-Gelfand Bridge

This file formalizes hyperbolic layer block operator bounds (`blockDiagOp`,
`quasiGelfandNumber_lpFiniteId_le_diagOp`), the reverse-exponent finite sequence space lemma
`quasiGelfandNumber_lpFiniteId_rev` (`lem:gel_rev`), and the sampling-to-Gelfand comparison
`eGelfandWidth_wiener_le_eSamplingWidthLp` (`lem:gel_samp`) from arXiv:2611.12558v1.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

/-- Two-sided weight bounds `2^(j - d) ≤ ω_k ≤ 2^j` on a hyperbolic layer `k ∈ hyp_j`. -/
theorem omegaWeight_mem_hypLayer_bounds {d j : ℕ} {k : Fin d → ℤ} (hk : k ∈ hypLayer d j) :
    (2 : ℝ) ^ ((j : ℝ) - d) ≤ omegaWeight k ∧ omegaWeight k ≤ (2 : ℝ) ^ (j : ℝ) := by
  obtain ⟨m, hm, hkm⟩ := mem_hypLayer.mp hk
  rw [UnitAddTorus.mem_dyadicIntBox] at hkm
  have hsum : (∑ i : Fin d, ((m i).natAbs : ℝ)) = j := by
    rw [← hm, UnitAddTorus.dyadicIndexNorm_def, Nat.cast_sum]
  have hi (i : Fin d) : (2 : ℝ) ^ (((m i).natAbs : ℝ) - 1) ≤ |(k i : ℝ)| + 1 ∧
      |(k i : ℝ)| + 1 ≤ (2 : ℝ) ^ ((m i).natAbs : ℝ) := by
    have hs := hkm i; rw [UnitAddTorus.dyadicIntSegment_def] at hs
    rcases lt_trichotomy (m i) 0 with hneg | hzero | hpos
    · simp only [hneg.ne, ↓reduceIte, hneg.not_gt, Finset.mem_image, Finset.mem_Ico] at hs
      obtain ⟨a, ⟨ha_lo, ha_hi⟩, ha_eq⟩ := hs
      have hm_nat : (-m i).toNat = (m i).natAbs := by omega
      have hm_ge : 1 ≤ (m i).natAbs := by omega
      rw [hm_nat] at ha_lo ha_hi
      have ha_nn : (0 : ℝ) ≤ a := by exact_mod_cast (by positivity : (0 : ℤ) ≤ 2 ^ _).trans ha_lo
      rw [show |(k i : ℝ)| = (a : ℝ) by
        rw [← ha_eq, Int.cast_neg, abs_neg, abs_of_nonneg ha_nn]]
      have hlo : (2 : ℝ) ^ (((m i).natAbs : ℝ) - 1) ≤ (a : ℝ) := by
        rw [show ((m i).natAbs : ℝ) - 1 = (((m i).natAbs - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hm_ge, Nat.cast_one], Real.rpow_natCast]; exact_mod_cast ha_lo
      exact ⟨by linarith, by
        rw [Real.rpow_natCast]; exact_mod_cast (by omega : a + 1 ≤ (2 : ℤ) ^ (m i).natAbs)⟩
    · simp only [hzero, ↓reduceIte, Finset.mem_singleton] at hs; rw [hs, hzero]; norm_num
    · simp only [hpos.ne', ↓reduceIte, hpos, Finset.mem_Ico] at hs
      have hm_nat : (m i).toNat = (m i).natAbs := by omega
      have hm_ge : 1 ≤ (m i).natAbs := by omega
      rw [hm_nat] at hs
      have hk_nn : (0 : ℝ) ≤ k i := by exact_mod_cast (by positivity : (0 : ℤ) ≤ 2 ^ _).trans hs.1
      rw [abs_of_nonneg hk_nn]
      have hlo : (2 : ℝ) ^ (((m i).natAbs : ℝ) - 1) ≤ (k i : ℝ) := by
        rw [show ((m i).natAbs : ℝ) - 1 = (((m i).natAbs - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hm_ge, Nat.cast_one], Real.rpow_natCast]; exact_mod_cast hs.1
      exact ⟨by linarith, by
        rw [Real.rpow_natCast]; exact_mod_cast (by omega : k i + 1 ≤ (2 : ℤ) ^ (m i).natAbs)⟩
  rw [omegaWeight_def]; refine ⟨?_, ?_⟩
  · have hsum_sub : (j : ℝ) - d = ∑ i : Fin d, (((m i).natAbs : ℝ) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hsum]
    rw [hsum_sub, Real.rpow_sum_of_pos (by norm_num)]; gcongr with i; exact (hi i).1
  · calc ∏ i : Fin d, (|(k i : ℝ)| + 1)
        ≤ ∏ i : Fin d, (2 : ℝ) ^ ((m i).natAbs : ℝ) := by gcongr with i; exact (hi i).2
      _ = (2 : ℝ) ^ (j : ℝ) := by rw [← Real.rpow_sum_of_pos (by norm_num), hsum]

/-- Coordinate restriction `ℓ_θ(ℤ^d) → ℓ_θ^{#S}` onto a finite frequency set `S`. -/
def lpProj {d : ℕ} (S : Finset (Fin d → ℤ)) (θ : ℝ≥0∞) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) θ →ₗ[ℂ] lp (fun _ : Fin S.card ↦ ℂ) θ where
  toFun x := ⟨fun i ↦ x (S.equivFin.symm i).1, Memℓp.all _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate inclusion `ℓ_θ^{#S} → ℓ_θ(ℤ^d)` extending by zero outside `S`. -/
def lpIncl {d : ℕ} (S : Finset (Fin d → ℤ)) (θ : ℝ≥0∞) :
    lp (fun _ : Fin S.card ↦ ℂ) θ →ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) θ where
  toFun y := ⟨fun k ↦ if hk : k ∈ S then y (S.equivFin ⟨k, hk⟩) else 0,
    (memℓp_zero_iff.mpr (S.finite_toSet.subset fun k hk ↦ by
      by_contra hkS; dsimp at hk; split_ifs at hk <;> contradiction)).of_exponent_ge
      (bot_le : 0 ≤ θ)⟩
  map_add' x y := by ext k; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' a x := by
    ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private def diagScaleFin {N : ℕ} (w : Fin N → ℝ) (θ : ℝ≥0∞) :
    lp (fun _ : Fin N ↦ ℂ) θ →ₗ[ℂ] lp (fun _ : Fin N ↦ ℂ) θ where
  toFun y := ⟨fun i ↦ ((w i : ℝ) : ℂ) * y i, Memℓp.all _⟩
  map_add' x y := by
    ext i; simp only [lp.coeFn_add, Pi.add_apply]; change _ = _ * x i + _ * y i; ring
  map_smul' a x := by
    ext i; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; change _ = a * (_ * x i); ring

/-- Finite-block diagonal multiplier `Δ_S` restricting `D_t` to `S ⊂ ℤ^d`. -/
def blockDiagOp (d : ℕ) (t : ℝ) (S : Finset (Fin d → ℤ)) {θ η : ℝ≥0∞}
    (_hθ : 0 < θ) (_hη : 0 < η) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) θ →ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) η where
  toFun x := ⟨fun k ↦ if k ∈ S then ((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k else 0,
    (memℓp_zero_iff.mpr (S.finite_toSet.subset fun k hk ↦ by
      by_contra hkS; dsimp at hk; split_ifs at hk <;> contradiction)).of_exponent_ge
      (bot_le : 0 ≤ η)⟩
  map_add' x y := by ext k; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' a x := by
    ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp; ring

private lemma lpProj_apply {d : ℕ} (S : Finset (Fin d → ℤ)) (θ : ℝ≥0∞)
    (x : lp (fun _ : Fin d → ℤ ↦ ℂ) θ) (i : Fin S.card) :
    lpProj S θ x i = x (S.equivFin.symm i).1 := rfl

private lemma lpIncl_apply {d : ℕ} (S : Finset (Fin d → ℤ)) (θ : ℝ≥0∞)
    (y : lp (fun _ : Fin S.card ↦ ℂ) θ) (k : Fin d → ℤ) :
    lpIncl S θ y k = if hk : k ∈ S then y (S.equivFin ⟨k, hk⟩) else 0 := rfl

private lemma diagScaleFin_apply {N : ℕ} (w : Fin N → ℝ) (θ : ℝ≥0∞)
    (y : lp (fun _ : Fin N ↦ ℂ) θ) (i : Fin N) :
    diagScaleFin w θ y i = ((w i : ℝ) : ℂ) * y i := rfl

lemma blockDiagOp_apply (d : ℕ) (t : ℝ) (S : Finset (Fin d → ℤ)) {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (x : lp (fun _ : Fin d → ℤ ↦ ℂ) θ) (k : Fin d → ℤ) :
    blockDiagOp d t S hθ hη x k =
      if k ∈ S then ((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k else 0 := by
  unfold blockDiagOp; rfl

private lemma lp_norm_apply_le {α : Type*} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (x : lp (fun _ : α ↦ ℂ) θ) (i : α) : ‖x i‖ ≤ ‖x‖ := by
  by_cases htop : θ = ⊤
  · subst htop; exact lp.norm_apply_le_norm (by simp) x i
  · have hpt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' htop
    refine (Real.rpow_le_rpow_iff (norm_nonneg _)
      ((lp_isQuasiNorm α hθ).norm_nonneg _) hpt).mp ?_
    rw [lp.norm_rpow_eq_tsum hpt]
    exact ((lp.memℓp x).summable hpt).le_tsum i fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

private lemma quasiOpENorm_lpProj_le {d : ℕ} (S : Finset (Fin d → ℤ)) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    PaperLib.NormedSpace.quasiOpENorm (lpProj S θ) ≤ 1 := by
  refine (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r := 1) fun x hx ↦ ?_).trans_eq
    ENNReal.ofReal_one
  have hqn := lp_isQuasiNorm (Fin S.card) hθ
  by_cases htop : θ = ⊤
  · subst htop; by_cases hS : Nonempty (Fin S.card)
    · rw [lp.norm_eq_ciSup]; exact (ciSup_le fun i ↦ lp.norm_apply_le_norm (by simp) x _).trans hx
    · rw [show lpProj S ⊤ x = 0 from by ext i; exact (not_nonempty_iff.mp hS).elim i,
        hqn.norm_zero]; norm_num
  · have hpt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' htop
    refine ((Real.rpow_le_rpow_iff (hqn.norm_nonneg _)
      ((lp_isQuasiNorm (Fin d → ℤ) hθ).norm_nonneg _) hpt).mp ?_).trans hx
    rw [lp.norm_rpow_eq_tsum hpt (lpProj S θ x), lp.norm_rpow_eq_tsum hpt x, tsum_fintype]
    calc ∑ i : Fin S.card, ‖x (S.equivFin.symm i).1‖ ^ θ.toReal
        = ∑ k : S, ‖x k.1‖ ^ θ.toReal :=
          Equiv.sum_comp S.equivFin.symm (fun k : S ↦ ‖x k.1‖ ^ θ.toReal)
      _ = ∑ k ∈ S, ‖x k‖ ^ θ.toReal := Finset.sum_coe_sort S (fun k ↦ ‖x k‖ ^ θ.toReal)
      _ ≤ ∑' k, ‖x k‖ ^ θ.toReal :=
          ((lp.memℓp x).summable hpt).sum_le_tsum S fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

private lemma quasiOpENorm_lpIncl_le {d : ℕ} (S : Finset (Fin d → ℤ)) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    PaperLib.NormedSpace.quasiOpENorm (lpIncl S θ) ≤ 1 := by
  refine (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r := 1) fun y hy ↦ ?_).trans_eq
    ENNReal.ofReal_one
  have hqn := lp_isQuasiNorm (Fin d → ℤ) hθ
  by_cases htop : θ = ⊤
  · subst htop; rw [lp.norm_eq_ciSup]; refine ciSup_le fun k ↦ ?_
    rw [lpIncl_apply]; split_ifs
    · exact (lp.norm_apply_le_norm (by simp) y _).trans hy
    · simp
  · have hpt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' htop
    refine ((Real.rpow_le_rpow_iff (hqn.norm_nonneg _)
      ((lp_isQuasiNorm (Fin S.card) hθ).norm_nonneg _) hpt).mp ?_).trans hy
    rw [lp.norm_rpow_eq_tsum hpt (lpIncl S θ y), lp.norm_rpow_eq_tsum hpt y,
      tsum_fintype (f := fun i : Fin S.card ↦ ‖y i‖ ^ θ.toReal),
      tsum_eq_sum (s := S) fun k hk ↦ by simp [lpIncl_apply, hk, Real.zero_rpow hpt.ne']]
    refine le_of_eq ?_
    calc ∑ k ∈ S, ‖lpIncl S θ y k‖ ^ θ.toReal
        = ∑ k : S, ‖y (S.equivFin k)‖ ^ θ.toReal := by
          rw [← Finset.sum_coe_sort S (fun k ↦ ‖lpIncl S θ y k‖ ^ θ.toReal)]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [lpIncl_apply, k.2]
      _ = ∑ i : Fin S.card, ‖y i‖ ^ θ.toReal :=
          Equiv.sum_comp S.equivFin (fun i ↦ ‖y i‖ ^ θ.toReal)

private lemma quasiOpENorm_diagScaleFin_le {N : ℕ} (w : Fin N → ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    {M : ℝ} (hM : 0 ≤ M) (hw : ∀ i, |w i| ≤ M) :
    PaperLib.NormedSpace.quasiOpENorm (diagScaleFin w θ) ≤ ENNReal.ofReal M := by
  refine PaperLib.NormedSpace.quasiOpENorm_le_of_forall fun y hy ↦ ?_
  have hqn := lp_isQuasiNorm (Fin N) hθ
  have hpt (i : Fin N) : ‖diagScaleFin w θ y i‖ ≤ M * ‖y i‖ := by
    rw [diagScaleFin_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
  by_cases htop : θ = ⊤
  · subst htop; by_cases hN : Nonempty (Fin N)
    · rw [lp.norm_eq_ciSup]; exact ciSup_le fun i ↦ (hpt i).trans
        ((mul_le_mul_of_nonneg_left ((lp.norm_apply_le_norm (by simp) y i).trans hy)
          hM).trans_eq (mul_one M))
    · rw [show diagScaleFin w ⊤ y = 0 from by ext i; exact (not_nonempty_iff.mp hN).elim i,
        hqn.norm_zero]; exact hM
  · have hpt_pos : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' htop
    have hpow : ‖diagScaleFin w θ y‖ ^ θ.toReal ≤ (M * ‖y‖) ^ θ.toReal := by
      rw [Real.mul_rpow hM (hqn.norm_nonneg _), lp.norm_rpow_eq_tsum hpt_pos (diagScaleFin w θ y),
        lp.norm_rpow_eq_tsum hpt_pos y, tsum_fintype, tsum_fintype, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [← Real.mul_rpow hM (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hpt i) hpt_pos.le
    exact ((Real.rpow_le_rpow_iff (hqn.norm_nonneg _) (mul_nonneg hM (hqn.norm_nonneg _))
      hpt_pos).mp hpow).trans ((mul_le_mul_of_nonneg_left hy hM).trans_eq (mul_one M))

private lemma quasiOpENorm_lpFiniteId_lt_top (N : ℕ) {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η) :
    PaperLib.NormedSpace.quasiOpENorm (PaperLib.NormedSpace.lpFiniteId ℂ N θ η) < ⊤ := by
  have hqn := lp_isQuasiNorm (Fin N) hη
  by_cases htop : η = ⊤
  · subst htop
    refine lt_of_le_of_lt (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r := 1) fun x hx ↦ ?_)
      ENNReal.ofReal_lt_top
    by_cases hN : Nonempty (Fin N)
    · rw [lp.norm_eq_ciSup]; refine ciSup_le fun i ↦ ?_
      rw [PaperLib.NormedSpace.lpFiniteId_apply]; exact (lp_norm_apply_le hθ x i).trans hx
    · rw [show PaperLib.NormedSpace.lpFiniteId ℂ N θ ⊤ x = 0 from by
        ext i; exact (not_nonempty_iff.mp hN).elim i, hqn.norm_zero]; norm_num
  · have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
    refine lt_of_le_of_lt (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r :=
      (N : ℝ) ^ (1 / η.toReal))
        fun x hx ↦ ?_) ENNReal.ofReal_lt_top
    have hpow : ‖PaperLib.NormedSpace.lpFiniteId ℂ N θ η x‖ ^ η.toReal ≤ (N : ℝ) := by
      rw [lp.norm_rpow_eq_tsum hηt, tsum_fintype]; simp_rw [PaperLib.NormedSpace.lpFiniteId_apply]
      refine (Finset.sum_le_sum fun i _ ↦ (Real.rpow_le_rpow (norm_nonneg _)
        ((lp_norm_apply_le hθ x i).trans hx) hηt.le).trans_eq (Real.one_rpow _)).trans_eq
          (by simp)
    exact (Real.rpow_le_rpow_iff (hqn.norm_nonneg _) (by positivity) hηt).mp
      (hpow.trans_eq (by
        rw [← Real.rpow_mul (Nat.cast_nonneg N), one_div_mul_cancel hηt.ne', Real.rpow_one]))

/-- Upper Gelfand-number bound for a finite-block diagonal operator `Δ_S` via `lpFiniteId`. -/
theorem quasiGelfandNumber_blockDiagOp_le {d : ℕ} {t : ℝ} (S : Finset (Fin d → ℤ))
    {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η) {M_S : ℝ} (hM : 0 ≤ M_S)
    (hbound : ∀ k ∈ S, omegaWeight k ^ (-t) ≤ M_S) (m : ℕ) :
    PaperLib.NormedSpace.quasiGelfandNumber (blockDiagOp d t S hθ hη) m ≤
      ENNReal.ofReal M_S *
        PaperLib.NormedSpace.quasiGelfandNumber
          (PaperLib.NormedSpace.lpFiniteId ℂ S.card θ η) m := by
  let w : Fin S.card → ℝ := fun i ↦ omegaWeight (S.equivFin.symm i).1 ^ (-t)
  have hfac : blockDiagOp d t S hθ hη = (lpIncl S η).comp ((diagScaleFin w η).comp
      ((PaperLib.NormedSpace.lpFiniteId ℂ S.card θ η).comp (lpProj S θ))) := by
    ext x k; rw [blockDiagOp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, lpIncl_apply]
    split_ifs
    · rw [diagScaleFin_apply, PaperLib.NormedSpace.lpFiniteId_apply, lpProj_apply]; simp [w]
    · rfl
  rw [hfac]
  have hqnθ := lp_isQuasiNorm (Fin S.card) hθ; have hqnη := lp_isQuasiNorm (Fin S.card) hη
  have hqn_d := lp_isQuasiNorm (Fin d → ℤ) hη
  have hid_lt :
      PaperLib.NormedSpace.quasiGelfandNumber
        (PaperLib.NormedSpace.lpFiniteId ℂ S.card θ η) m < ⊤ :=
    (PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le m)).trans_lt
      ((quasiGelfandNumber_zero_eq (PaperLib.NormedSpace.lpFiniteId ℂ S.card θ η)).symm ▸
        quasiOpENorm_lpFiniteId_lt_top S.card hθ hη)
  have hP_op := (quasiOpENorm_lpProj_le S hθ).trans_lt ENNReal.one_lt_top
  have hR_lt := (quasiGelfandNumber_comp_le_right hqnθ hqnη _ _ m hid_lt hP_op).trans_lt
    (ENNReal.mul_lt_top hid_lt hP_op)
  have hw_le (i : Fin S.card) : |w i| ≤ M_S := by
    rw [abs_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg _) _)]
    exact hbound _ (S.equivFin.symm i).2
  have hS_op := quasiOpENorm_diagScaleFin_le w hη hM hw_le
  have hS_lt := hS_op.trans_lt ENNReal.ofReal_lt_top
  have hcomp2 := (quasiGelfandNumber_comp_le_left hqnη hqnη _ _ m hS_lt hR_lt).trans_lt
    (ENNReal.mul_lt_top hS_lt hR_lt)
  refine (quasiGelfandNumber_comp_le_left hqnη hqn_d _ _ m
    ((quasiOpENorm_lpIncl_le S hη).trans_lt ENNReal.one_lt_top) hcomp2).trans ?_
  refine (mul_le_mul (quasiOpENorm_lpIncl_le S hη) ((quasiGelfandNumber_comp_le_left hqnη hqnη _ _
    m hS_lt hR_lt).trans (mul_le_mul hS_op (quasiGelfandNumber_comp_le_right hqnθ hqnη _ _ m
      hid_lt hP_op) bot_le bot_le)) bot_le bot_le).trans ?_
  rw [one_mul]; exact mul_le_mul_right ((mul_le_mul_right
    (quasiOpENorm_lpProj_le S hθ) _).trans_eq (mul_one _)) _

/-- Lower Gelfand-number bound for `D_t` on a finite frequency block `S ⊂ ℤ^d`. -/
theorem quasiGelfandNumber_lpFiniteId_le_diagOp {d : ℕ} {t : ℝ} (S : Finset (Fin d → ℤ))
    {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η t)
    {c_S : ℝ} (hc : 0 < c_S) (hbound : ∀ k ∈ S, c_S ≤ omegaWeight k ^ (-t)) (m : ℕ) :
    ENNReal.ofReal c_S *
        PaperLib.NormedSpace.quasiGelfandNumber
          (PaperLib.NormedSpace.lpFiniteId ℂ S.card θ η) m ≤
      PaperLib.NormedSpace.quasiGelfandNumber (diagOp d t hθ hη hEmb) m := by
  let w : Fin S.card → ℝ := fun i ↦ omegaWeight (S.equivFin.symm i).1 ^ t
  have hfac : PaperLib.NormedSpace.lpFiniteId ℂ S.card θ η = (diagScaleFin w η).comp
      ((lpProj S η).comp ((diagOp d t hθ hη hEmb).comp (lpIncl S θ))) := by
    ext y i; rw [PaperLib.NormedSpace.lpFiniteId_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, diagScaleFin_apply, lpProj_apply, diagOp_apply, lpIncl_apply]
    have hmem := (S.equivFin.symm i).2; split_ifs
    rw [Equiv.apply_symm_apply, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (omegaWeight_pos _), add_neg_cancel, Real.rpow_zero]; simp
  have hqnθ := lp_isQuasiNorm (Fin d → ℤ) hθ; have hqnη := lp_isQuasiNorm (Fin d → ℤ) hη
  have hqn_fη := lp_isQuasiNorm (Fin S.card) hη
  obtain ⟨C_d, _, hCd⟩ := exists_diagOp_bound d t hθ hη hEmb
  have hdiag_op : PaperLib.NormedSpace.quasiOpENorm (diagOp d t hθ hη hEmb) < ⊤ :=
    (PaperLib.NormedSpace.quasiOpENorm_le_of_forall fun x hx ↦
      (hCd x).trans (mul_le_of_le_one_right (by positivity) hx)).trans_lt ENNReal.ofReal_lt_top
  have hdiag_lt : PaperLib.NormedSpace.quasiGelfandNumber (diagOp d t hθ hη hEmb) m < ⊤ :=
    (PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le m)).trans_lt
      ((quasiGelfandNumber_zero_eq (diagOp d t hθ hη hEmb)).symm ▸ hdiag_op)
  have hI_op := (quasiOpENorm_lpIncl_le S hθ).trans_lt ENNReal.one_lt_top
  have hP_op := (quasiOpENorm_lpProj_le S hη).trans_lt ENNReal.one_lt_top
  have hR_lt := (quasiGelfandNumber_comp_le_right hqnθ hqnη _ _ m hdiag_lt hI_op).trans_lt
    (ENNReal.mul_lt_top hdiag_lt hI_op)
  have hP_lt := (quasiGelfandNumber_comp_le_left hqnη hqn_fη _ _ m hP_op hR_lt).trans_lt
    (ENNReal.mul_lt_top hP_op hR_lt)
  have hw_le (i : Fin S.card) : |w i| ≤ c_S⁻¹ := by
    rw [abs_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg _) _),
      ← neg_neg t, Real.rpow_neg (omegaWeight_nonneg _)]
    exact inv_anti₀ hc (hbound _ (S.equivFin.symm i).2)
  have hS_op := quasiOpENorm_diagScaleFin_le w hη (inv_nonneg.mpr hc.le) hw_le
  have hid_le :
      PaperLib.NormedSpace.quasiGelfandNumber
        (PaperLib.NormedSpace.lpFiniteId ℂ S.card θ η) m ≤
      ENNReal.ofReal c_S⁻¹ * PaperLib.NormedSpace.quasiGelfandNumber (diagOp d t hθ hη hEmb) m := by
    rw [hfac]
    refine (quasiGelfandNumber_comp_le_left hqn_fη hqn_fη _ _ m
      (hS_op.trans_lt ENNReal.ofReal_lt_top) hP_lt).trans ?_
    refine mul_le_mul hS_op ((quasiGelfandNumber_comp_le_left hqnη hqn_fη _ _ m hP_op hR_lt).trans
      ((mul_le_mul (quasiOpENorm_lpProj_le S hη)
        ((quasiGelfandNumber_comp_le_right hqnθ hqnη _ _ m hdiag_lt hI_op).trans
          ((mul_le_mul_right (quasiOpENorm_lpIncl_le S hθ) _).trans_eq (mul_one _)))
        bot_le bot_le).trans_eq (one_mul _))) bot_le bot_le
  calc ENNReal.ofReal c_S *
        PaperLib.NormedSpace.quasiGelfandNumber
          (PaperLib.NormedSpace.lpFiniteId ℂ S.card θ η) m
      ≤ ENNReal.ofReal c_S *
          (ENNReal.ofReal c_S⁻¹ * PaperLib.NormedSpace.quasiGelfandNumber (diagOp d t hθ hη hEmb) m)
            :=
        mul_le_mul_right hid_le _
    _ = PaperLib.NormedSpace.quasiGelfandNumber (diagOp d t hθ hη hEmb) m := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]

/-! ### 4. Reverse-Exponent Finite Sequence Space Gelfand Numbers (`lem:gel_rev`) -/

/-- For `0 < q ≤ p ≤ ∞` and `m < N`, `c_m(id : ℓ_p^N → ℓ_q^N) = (N - m)^(1/q - 1/p)`. -/
theorem quasiGelfandNumber_lpFiniteId_rev (N m : ℕ) {p q : ℝ≥0∞}
    (hq : 0 < q) (hqp : q ≤ p) (hm : m < N) :
    PaperLib.NormedSpace.quasiGelfandNumber (PaperLib.NormedSpace.lpFiniteId ℂ N p q) m =
      ENNReal.ofReal (((N - m : ℕ) : ℝ) ^
        (PaperLib.NormedSpace.invExponent q - PaperLib.NormedSpace.invExponent p)) := by
  classical
  have hp := lt_of_lt_of_le hq hqp
  have hqn_p := lp_isQuasiNorm (Fin N) hp; have hqn_q := lp_isQuasiNorm (Fin N) hq
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm)
  let eFin : lp (fun _ : Fin N ↦ ℂ) p ≃ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun x i ↦ x i, invFun := fun x ↦ ⟨x, Memℓp.all x⟩,
      left_inv := fun _ ↦ lp.ext rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine le_antisymm ?_ ?_
  · let M : Submodule ℂ (lp (fun _ : Fin N ↦ ℂ) p) :=
      { carrier := {x | ∀ i : Fin m, x ⟨i.1, lt_of_lt_of_le i.2 hm.le⟩ = 0},
        zero_mem' := fun _ ↦ rfl, add_mem' := fun hx hy i ↦ by simp [hx i, hy i],
        smul_mem' := fun a x hx i ↦ by simp [hx i] }
    let φ : lp (fun _ : Fin N ↦ ℂ) p →ₗ[ℂ] (Fin m → ℂ) :=
      ⟨⟨fun x i ↦ x ⟨i.1, lt_of_lt_of_le i.2 hm.le⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hrank : Module.rank ℂ (lp (fun _ : Fin N ↦ ℂ) p ⧸ M) ≤ m := by
      rw [← (by ext x; simp [φ, M, LinearMap.mem_ker, funext_iff]; rfl : LinearMap.ker φ = M)]
      have hle := φ.quotKerEquivRange.lift_rank_eq.le.trans
        (Cardinal.lift_le.mpr (Submodule.rank_le (LinearMap.range φ)))
      rw [rank_fun'] at hle
      simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff, Fintype.card_fin] using hle
    refine (PaperLib.NormedSpace.quasiGelfandNumber_le _ hrank).trans ?_
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]
    refine iSup_le fun x ↦ ENNReal.ofReal_le_ofReal ?_
    let S : Finset (Fin N) := Finset.univ.filter fun i ↦ m ≤ i.1
    have hScard : S.card = N - m := by
      let eLt : {i : Fin N // i.1 < m} ≃ Fin m :=
        ⟨fun i ↦ ⟨i.1.1, i.2⟩, fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hm.le⟩, j.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hc : (Sᶜ).card = m := by
        rw [show Sᶜ = Finset.univ.filter fun i : Fin N ↦ i.1 < m by ext i; simp [S, not_le],
          ← Fintype.card_subtype (fun i : Fin N ↦ i.1 < m)]
        exact (Fintype.card_congr eLt).trans (Fintype.card_fin m)
      have hsum := Finset.card_add_card_compl S; rw [Fintype.card_fin, hc] at hsum; omega
    have hx_zero : ∀ i ∉ S, x.1 i = 0 := fun i hi ↦ x.2.1 ⟨i.1, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi; exact hi⟩
    by_cases hp_top : p = ⊤
    · subst hp_top; rw [PaperLib.NormedSpace.invExponent_top, sub_zero]
      by_cases hq_top : q = ⊤
      · subst hq_top; simpa [show ‖PaperLib.NormedSpace.lpFiniteId ℂ N ⊤ ⊤ x.1‖ = ‖x.1‖ from by
          rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
          simp [PaperLib.NormedSpace.lpFiniteId_apply]] using x.2.2
      · have hqt := ENNReal.toReal_pos hq.ne' hq_top
        rw [PaperLib.NormedSpace.invExponent_of_ne_top hq_top]
        refine (Real.rpow_le_rpow_iff (hqn_q.norm_nonneg _) (by positivity) hqt).mp ?_
        rw [lp.norm_rpow_eq_tsum hqt, tsum_fintype, ← Real.rpow_mul hNm_pos.le,
          one_div_mul_cancel hqt.ne', Real.rpow_one, ← hScard]
        simp_rw [PaperLib.NormedSpace.lpFiniteId_apply]
        rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
          simp [hx_zero i hi, Real.zero_rpow hqt.ne']]
        exact (Finset.sum_le_sum fun i _ ↦ (Real.rpow_le_rpow (norm_nonneg _)
          ((lp.norm_apply_le_norm (by simp) x.1 i).trans x.2.2) hqt.le).trans_eq
            (Real.one_rpow _)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
    · have hq_top := ne_top_of_le_ne_top hp_top hqp
      have hqt := ENNReal.toReal_pos hq.ne' hq_top; have hpt := ENNReal.toReal_pos hp.ne' hp_top
      have hqle := ENNReal.toReal_mono hp_top hqp
      rw [PaperLib.NormedSpace.invExponent_of_ne_top hq_top,
        PaperLib.NormedSpace.invExponent_of_ne_top hp_top]
      set r := p.toReal / q.toReal
      have hmean := Real.arith_mean_le_rpow_mean S (fun _ ↦ (S.card : ℝ)⁻¹)
        (fun i ↦ ‖x.1 i‖ ^ q.toReal) (fun _ _ ↦ by positivity)
        (by rw [Finset.sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ (by rw [hScard]; exact hNm_pos.ne')])
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ((one_le_div hqt).mpr hqle)
      simp only [← Finset.mul_sum] at hmean
      have hsum_rpow : (∑ i ∈ S, (‖x.1 i‖ ^ q.toReal) ^ r) ≤ 1 := by
        simp_rw [show ∀ i : Fin N, (‖x.1 i‖ ^ q.toReal) ^ r = ‖x.1 i‖ ^ p.toReal from fun i ↦ by
          rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hqt.ne']]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _).trans ((by
            rw [lp.norm_rpow_eq_tsum hpt x.1, tsum_fintype] :
              ∑ i : Fin N, ‖x.1 i‖ ^ p.toReal = ‖x.1‖ ^ p.toReal).symm ▸
            ((Real.rpow_le_rpow (hqn_p.norm_nonneg _) x.2.2 hpt.le).trans_eq (Real.one_rpow _)))
      have h2 : (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖x.1 i‖ ^ q.toReal ≤ ((S.card : ℝ)⁻¹) ^ (1 / r) :=
        hmean.trans (Real.rpow_le_rpow (by positivity)
          ((mul_le_mul_of_nonneg_left hsum_rpow (by positivity)).trans_eq (mul_one _))
            (by positivity))
      refine (Real.rpow_le_rpow_iff (hqn_q.norm_nonneg _) (by positivity) hqt).mp ?_
      rw [lp.norm_rpow_eq_tsum hqt (PaperLib.NormedSpace.lpFiniteId ℂ N p q x.1), tsum_fintype,
        ← Real.rpow_mul hNm_pos.le,
        show (1 / q.toReal - 1 / p.toReal) * q.toReal = 1 - q.toReal / p.toReal by
          field_simp [hqt.ne', hpt.ne']]
      simp_rw [PaperLib.NormedSpace.lpFiniteId_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
        simp [hx_zero i hi, Real.zero_rpow hqt.ne']]
      calc ∑ i ∈ S, ‖x.1 i‖ ^ q.toReal
          ≤ (S.card : ℝ) * ((S.card : ℝ)⁻¹) ^ (1 / r) :=
            (inv_mul_le_iff₀ (show (0 : ℝ) < S.card by rw [hScard]; exact hNm_pos)).mp h2
        _ = ((N - m : ℕ) : ℝ) ^ (1 : ℝ) * ((N - m : ℕ) : ℝ) ^ (-(q.toReal / p.toReal)) := by
            rw [hScard, Real.rpow_one, Real.inv_rpow hNm_pos.le, Real.rpow_neg hNm_pos.le,
              one_div_div]
        _ = ((N - m : ℕ) : ℝ) ^ (1 - q.toReal / p.toReal) := by
            rw [← Real.rpow_add hNm_pos, sub_eq_add_neg]
  · rw [PaperLib.NormedSpace.quasiGelfandNumber_def]; refine le_iInf fun M ↦ ?_
    have hfin_p : Module.Finite ℂ (lp (fun _ : Fin N ↦ ℂ) p) := Module.Finite.equiv eFin.symm
    have hdim_M : N - m ≤ Module.finrank ℂ M.1 := by
      have htot := Submodule.finrank_quotient_add_finrank M.1
      rw [eFin.finrank_eq, Module.finrank_fin_fun] at htot
      have hq_le : Module.finrank ℂ (lp (fun _ : Fin N ↦ ℂ) p ⧸ M.1) ≤ m := by
        rw [← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank]; simpa using M.2
      omega
    let act (x : lp (fun _ : Fin N ↦ ℂ) p) := Finset.univ.filter fun i ↦ ‖x i‖ = 1
    have hNpos : Nonempty (Fin N) := ⟨⟨0, Nat.zero_lt_of_lt hm⟩⟩
    have hex_cand : ∃ x ∈ M.1, (∀ i, ‖x i‖ ≤ 1) ∧ (act x).Nonempty := by
      have hM_ne : ∃ x₀ ∈ M.1, x₀ ≠ 0 := by
        by_contra h; push Not at h
        have : Subsingleton M.1 := ⟨fun a b ↦ Subtype.ext (by rw [h a.1 a.2, h b.1 b.2])⟩
        have h0 : Module.finrank ℂ M.1 = 0 := Submodule.finrank_eq_zero.mpr (by
          rw [Submodule.eq_bot_iff]; exact h)
        omega
      obtain ⟨x₀, hx₀M, hx₀_ne⟩ := hM_ne
      set s₀ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖x₀ i‖
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ‖x₀ i‖
      have hs₀ : 0 < s₀ := by
        by_contra hle; push Not at hle
        exact hx₀_ne (lp.ext (funext fun i ↦ norm_eq_zero.mp (le_antisymm
          ((Finset.le_sup' (fun j ↦ ‖x₀ j‖) (Finset.mem_univ i)).trans hle) (norm_nonneg _))))
      refine ⟨((s₀⁻¹ : ℝ) : ℂ) • x₀, M.1.smul_mem _ hx₀M, fun i ↦ ?_, ⟨i₀, ?_⟩⟩
      · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hs₀.le)]
        exact (inv_mul_le_iff₀ hs₀).mpr
          ((Finset.le_sup' (fun j ↦ ‖x₀ j‖) (Finset.mem_univ i)).trans_eq (mul_one _).symm)
      · simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hs₀.le)]
        rw [← hi₀]; exact inv_mul_cancel₀ hs₀.ne'
    let K := (Finset.range (N + 1)).filter fun k ↦
      ∃ x ∈ M.1, (∀ i, ‖x i‖ ≤ 1) ∧ (act x).Nonempty ∧ (act x).card = k
    have hK_ne : K.Nonempty := by
      obtain ⟨x, hxM, hx1, hx_ne⟩ := hex_cand
      exact ⟨(act x).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))),
        x, hxM, hx1, hx_ne, rfl⟩⟩
    obtain ⟨x, hxM, hx1, hx_ne, hcard_x⟩ := (Finset.mem_filter.mp (Finset.max'_mem K hK_ne)).2
    have hk_ge : N - m ≤ (act x).card := by
      refine hdim_M.trans ?_; by_contra hlt; push Not at hlt
      let res : M.1 →ₗ[ℂ] (act x → ℂ) := ⟨⟨fun y i ↦ y.1 i.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have hker_ne : LinearMap.ker res ≠ ⊥ := fun hbot ↦ by
        have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle; omega
      obtain ⟨⟨y, hyM⟩, hy_ker, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hy_act : ∀ i ∈ act x, y i = 0 := fun i hi ↦ congrFun hy_ker ⟨i, hi⟩
      let B := Finset.univ \ act x
      have hyB : ∃ i₀ ∈ B, y i₀ ≠ 0 := by
        by_contra h0; push Not at h0; refine hy_ne (Subtype.ext (lp.ext (funext fun i ↦ ?_)))
        by_cases hi : i ∈ act x
        · exact hy_act i hi
        · exact h0 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
      obtain ⟨i₀, hi₀B, hyi₀⟩ := hyB; have hB_ne : B.Nonempty := ⟨i₀, hi₀B⟩
      let g (t : ℝ) := B.sup' hB_ne fun i ↦ ‖x i + (t : ℂ) • y i‖
      have hg_cont : Continuous g := Continuous.finset_sup'_apply hB_ne fun i _ ↦
        (continuous_const.add ((Complex.continuous_ofReal.smul continuous_const))).norm
      have hg0 : g 0 < 1 := (Finset.sup'_lt_iff hB_ne).mpr fun i hi ↦
        lt_of_le_of_ne (by simpa using hx1 i) (by simpa [act] using (Finset.mem_sdiff.mp hi).2)
      set T := (2 + ‖x i₀‖) / ‖y i₀‖
      have hT_pos : 0 < T := div_pos (by positivity) (norm_pos_iff.mpr hyi₀)
      have hgT : 1 < g T := lt_of_lt_of_le (by
        have hsub : ‖(T : ℂ) • y i₀‖ - ‖x i₀‖ ≤ ‖x i₀ + (T : ℂ) • y i₀‖ := by
          simpa [add_comm] using norm_sub_norm_le ((T : ℂ) • y i₀) (-x i₀)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hT_pos.le,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hyi₀)] at hsub; linarith)
        (Finset.le_sup' (fun i ↦ ‖x i + (T : ℂ) • y i‖) hi₀B)
      obtain ⟨t, _, hgt⟩ := intermediate_value_Icc hT_pos.le hg_cont.continuousOn ⟨hg0.le, hgT.le⟩
      let z : lp (fun _ : Fin N ↦ ℂ) p := x + (t : ℂ) • y
      have hz1 : ∀ i, ‖z i‖ ≤ 1 := fun i ↦ by
        by_cases hi : i ∈ act x
        · simp only [z, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
            hy_act i hi, smul_zero, add_zero]; exact hx1 i
        · exact (Finset.le_sup' (fun j ↦ ‖x j + (t : ℂ) • y j‖)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)).trans_eq hgt
      have hact_sub : act x ⊂ act z := (Finset.ssubset_iff_of_subset fun i hi ↦ by
        have hi' := hi
        simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp only [z, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
          hy_act i hi', smul_zero, add_zero]
        exact hi).mpr (by
          obtain ⟨i₁, hi₁B, hi₁_eq⟩ := Finset.exists_mem_eq_sup' hB_ne
            fun i ↦ ‖x i + (t : ℂ) • y i‖
          exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁_eq.symm.trans hgt⟩,
            (Finset.mem_sdiff.mp hi₁B).2⟩)
      exact not_lt.mpr ((Finset.le_max' K _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))), z,
        M.1.add_mem hxM (M.1.smul_mem _ hyM), hz1, hx_ne.mono hact_sub.subset, rfl⟩)).trans_eq
        hcard_x.symm) (Finset.card_lt_card hact_sub)
    obtain ⟨j₀, hj₀⟩ := hx_ne
    have hx_norm_ge : 1 ≤ ‖x‖ :=
      ((Finset.mem_filter.mp hj₀).2).symm.le.trans (lp_norm_apply_le hp x j₀)
    have hx_pos := lt_of_lt_of_le one_pos hx_norm_ge
    let x₁ : lp (fun _ : Fin N ↦ ℂ) p := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (by
      rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]
      exact le_iSup (fun y : {y : lp (fun _ : Fin N ↦ ℂ) p // y ∈ M.1 ∧ ‖y‖ ≤ 1} ↦
        ENNReal.ofReal ‖PaperLib.NormedSpace.lpFiniteId ℂ N p q y.1‖) ⟨x₁, M.1.smul_mem _ hxM, by
          rw [hqn_p.norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
            inv_mul_cancel₀ hx_pos.ne']⟩)
    rw [show PaperLib.NormedSpace.lpFiniteId ℂ N p q x₁ =
      ((‖x‖⁻¹ : ℝ) : ℂ) • PaperLib.NormedSpace.lpFiniteId ℂ N p q x from map_smul _ _ _,
      hqn_q.norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_eq_div, le_div_iff₀ hx_pos]
    by_cases hp_top : p = ⊤
    · subst hp_top
      have hx_eq1 : ‖x‖ = 1 :=
        le_antisymm (by rw [lp.norm_eq_ciSup]; exact ciSup_le hx1) hx_norm_ge
      rw [hx_eq1, mul_one, PaperLib.NormedSpace.invExponent_top, sub_zero]
      by_cases hq_top : q = ⊤
      · subst hq_top; simp [show ‖PaperLib.NormedSpace.lpFiniteId ℂ N ⊤ ⊤ x‖ = ‖x‖ from by
          rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]; simp [PaperLib.NormedSpace.lpFiniteId_apply],
            hx_eq1]
      · have hqt := ENNReal.toReal_pos hq.ne' hq_top
        rw [PaperLib.NormedSpace.invExponent_of_ne_top hq_top]
        refine (Real.rpow_le_rpow_iff (by positivity) (hqn_q.norm_nonneg _) hqt).mp ?_
        rw [← Real.rpow_mul hNm_pos.le, one_div_mul_cancel hqt.ne', Real.rpow_one,
          lp.norm_rpow_eq_tsum hqt, tsum_fintype]
        calc ((N - m : ℕ) : ℝ) ≤ ((act x).card : ℝ) := by exact_mod_cast hk_ge
          _ = ∑ i ∈ act x, ‖x i‖ ^ q.toReal := by
              rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2,
                Real.one_rpow], Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ i : Fin N, ‖PaperLib.NormedSpace.lpFiniteId ℂ N ⊤ q x i‖ ^ q.toReal := by
              simp_rw [PaperLib.NormedSpace.lpFiniteId_apply]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                Real.rpow_nonneg (norm_nonneg _) _
    · have hq_top := ne_top_of_le_ne_top hp_top hqp
      have hqt := ENNReal.toReal_pos hq.ne' hq_top; have hpt := ENNReal.toReal_pos hp.ne' hp_top
      have hqle := ENNReal.toReal_mono hp_top hqp
      rw [PaperLib.NormedSpace.invExponent_of_ne_top hq_top,
        PaperLib.NormedSpace.invExponent_of_ne_top hp_top]
      set Sq := ∑ i : Fin N, ‖x i‖ ^ q.toReal; set Sp := ∑ i : Fin N, ‖x i‖ ^ p.toReal
      have hSp_ge : ((N - m : ℕ) : ℝ) ≤ Sp := calc
        ((N - m : ℕ) : ℝ) ≤ ((act x).card : ℝ) := by exact_mod_cast hk_ge
        _ = ∑ i ∈ act x, ‖x i‖ ^ p.toReal := by
            rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2,
              Real.one_rpow], Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ Sp := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hSp_pos := lt_of_lt_of_le hNm_pos hSp_ge
      have hSp_le_Sq : Sp ≤ Sq := Finset.sum_le_sum fun i _ ↦ by
        by_cases hi0 : ‖x i‖ = 0
        · simp [hi0, Real.zero_rpow hpt.ne', Real.zero_rpow hqt.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi0))
            (hx1 i) hqle
      have hnorm_p_eq : ‖x‖ = Sp ^ (1 / p.toReal) := by
        rw [← Real.rpow_left_inj (hqn_p.norm_nonneg _) (by positivity) hpt.ne',
          lp.norm_rpow_eq_tsum hpt, tsum_fintype, ← Real.rpow_mul hSp_pos.le,
          one_div_mul_cancel hpt.ne', Real.rpow_one]
      have hnorm_q_eq : ‖PaperLib.NormedSpace.lpFiniteId ℂ N p q x‖ = Sq ^ (1 / q.toReal) := by
        rw [← Real.rpow_left_inj (hqn_q.norm_nonneg _) (by positivity) hqt.ne',
          lp.norm_rpow_eq_tsum hqt, tsum_fintype, ← Real.rpow_mul (hSp_pos.trans_le hSp_le_Sq).le,
          one_div_mul_cancel hqt.ne',
            Real.rpow_one]; simp_rw [PaperLib.NormedSpace.lpFiniteId_apply]; rfl
      rw [hnorm_p_eq, hnorm_q_eq]
      calc ((N - m : ℕ) : ℝ) ^ (1 / q.toReal - 1 / p.toReal) * Sp ^ (1 / p.toReal)
          ≤ Sp ^ (1 / q.toReal - 1 / p.toReal) * Sp ^ (1 / p.toReal) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hNm_pos.le hSp_ge
              (sub_nonneg.mpr (one_div_le_one_div_of_le hqt hqle))) (by positivity)
        _ = Sp ^ (1 / q.toReal) := by rw [← Real.rpow_add hSp_pos, sub_add_cancel]
        _ ≤ Sq ^ (1 / q.toReal) := Real.rpow_le_rpow hSp_pos.le hSp_le_Sq (by positivity)

/-- Foucart–Pajor–Rauhut–Ullrich finite-sequence Gelfand-number bounds over `ℂ`
(`0 < p ≤ 1`, `p < q ≤ 2`). -/
theorem fpru_lpFiniteId_bounds {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpq : p < q) (hq2 : q ≤ 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N m : ℕ, 1 ≤ m → m < N →
      let c := PaperLib.NormedSpace.quasiGelfandNumber
        (PaperLib.NormedSpace.lpFiniteId ℂ N (ENNReal.ofReal p) (ENNReal.ofReal q)) m
      let rhs := (min 1 (Real.log (Real.exp 1 * N / m) / m)) ^ (1 / p - 1 / q)
      ENNReal.ofReal (c₁ * rhs) ≤ c ∧ c ≤ ENNReal.ofReal (c₂ * rhs) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ :=
    PaperLib.NormedSpace.fpru_quasiGelfandNumber_id_lpFin hp0 hp1 hpq hq2
  exact ⟨c₁, c₂, hc₁, hc₂, fun N m hm hmn ↦ h ℂ N m hm hmn⟩

/-- Vybíral finite-sequence Gelfand-number bounds over `ℂ` for `1 < p < q ≤ 2`. -/
theorem vybiral_lpFiniteId_lt_two_bounds {p q : ℝ} (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N m : ℕ, 1 ≤ m → m < N →
      let c := PaperLib.NormedSpace.quasiGelfandNumber
        (PaperLib.NormedSpace.lpFiniteId ℂ N (ENNReal.ofReal p) (ENNReal.ofReal q)) m
      let rhs := (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) ^
        ((1 / p - 1 / q) / (1 / p - 1 / 2))
      ENNReal.ofReal (c₁ * rhs) ≤ c ∧ c ≤ ENNReal.ofReal (c₂ * rhs) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ :=
    PaperLib.NormedSpace.vybiral_quasiGelfandNumber_id_lpFin.1 hp1 hpq hq2
  exact ⟨c₁, c₂, hc₁, hc₂, fun N m hm hmn ↦ h ℂ N m hm hmn⟩

/-- Vybíral finite-sequence Gelfand-number bounds over `ℂ` for `1 < p ≤ 2 ≤ q ≤ ∞`. -/
theorem vybiral_lpFiniteId_ge_two_bounds {p : ℝ} {q : ℝ≥0∞}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N m : ℕ, 1 ≤ m → m < N →
      let c := PaperLib.NormedSpace.quasiGelfandNumber
        (PaperLib.NormedSpace.lpFiniteId ℂ N (ENNReal.ofReal p) q) m
      let rhs := max ((N : ℝ) ^ (PaperLib.NormedSpace.invExponent q - 1 / p))
        (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (1 - (m : ℝ) / N))
      ENNReal.ofReal (c₁ * rhs) ≤ c ∧ c ≤ ENNReal.ofReal (c₂ * rhs) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ :=
    PaperLib.NormedSpace.vybiral_quasiGelfandNumber_id_lpFin.2.1 hp1 hp2 hq2
  exact ⟨c₁, c₂, hc₁, hc₂, fun N m hm hmn ↦ h ℂ N m hm hmn⟩

/-- Vybíral finite-sequence Gelfand-number lower bound over `ℂ` for `p = 1` and `2 ≤ q ≤ ∞`. -/
theorem vybiral_lpFiniteId_one_ge_two_lower {q : ℝ≥0∞} (hq2 : 2 ≤ q) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ N m : ℕ, 1 ≤ m → m < N →
      let c := PaperLib.NormedSpace.quasiGelfandNumber (PaperLib.NormedSpace.lpFiniteId ℂ N 1 q) m
      let rhs := max ((N : ℝ) ^ (PaperLib.NormedSpace.invExponent q - 1))
        ((m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - (m : ℝ) / N))
      ENNReal.ofReal (c₁ * rhs) ≤ c := by
  obtain ⟨c₁, hc₁, h⟩ := PaperLib.NormedSpace.vybiral_quasiGelfandNumber_id_lpFin.2.2 hq2
  exact ⟨c₁, hc₁, fun N m hm hmn ↦ h ℂ N m hm hmn⟩

/-! ### 5. Sampling-to-Gelfand Comparison (`lem:gel_samp`) -/

/-- For any quasi-normed space `X` with bounded point-evaluation map `toCont : X →ₗ[ℂ] C(𝕋^d, ℂ)`
and `1 ≤ q ≤ ∞`, `eGelfandWidth (toLp ∘ toCont) m ≤
  PaperLib.UnitAddTorus.eSamplingWidthLp toCont q m`. -/
theorem eGelfandWidth_le_eSamplingWidthLp {d : ℕ} {X : Type*}
    [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ))
    (hB : ∃ B : ℝ, ∀ f : X, ‖f‖ ≤ 1 → ‖toCont f‖ ≤ B)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (m : ℕ) :
    eGelfandWidth
      ((ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ).toLinearMap.comp toCont)
      m ≤ PaperLib.UnitAddTorus.eSamplingWidthLp toCont q m := by
  obtain ⟨B, hB⟩ := hB
  rw [eGelfandWidth_def, PaperLib.UnitAddTorus.eSamplingWidthLp_def]
  refine le_iInf₂ fun pts R ↦ ?_
  let L : Fin m → {φ : X →ₗ[ℂ] ℂ // PaperLib.NormedSpace.quasiOpENorm φ < ⊤} := fun j ↦
    ⟨⟨⟨fun f ↦ toCont f (pts j), fun f g ↦ by simp⟩, fun a f ↦ by simp⟩,
      (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r := max B 0) fun f hf ↦
        (ContinuousMap.norm_coe_le_norm (toCont f) (pts j)).trans
          ((hB f hf).trans (le_max_left _ _))).trans_lt ENNReal.ofReal_lt_top⟩
  refine iInf₂_le_of_le L R (iSup_le fun f ↦ ?_)
  dsimp only [L]; simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [ofReal_norm]
  exact le_iSup (fun y : {y : X // ‖y‖ ≤ 1} ↦
    ‖ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ (toCont y.1) -
      R (fun j ↦ toCont y.1 (pts j))‖ₑ) f

/-- Specialized sampling-to-Gelfand comparison for `WeightedWienerSpace d r θ →ₗ[ℂ] L_q(𝕋^d)`. -/
theorem eGelfandWidth_wiener_le_eSamplingWidthLp (d : ℕ) (r : ℝ) {θ q : ℝ≥0∞}
    (hθ : 0 < θ) [Fact (1 ≤ q)] (hEmb : HasWeightedEmbedding θ 1 r) (m : ℕ) :
    eGelfandWidth (toLp d r hθ hEmb (q := q)) m ≤
      PaperLib.UnitAddTorus.eSamplingWidthLp (toCont d r hθ hEmb) q m := by
  obtain ⟨C, hC, hbound⟩ := exists_toCont_bound d r hθ hEmb
  have hEq : toLp d r hθ hEmb (q := q) =
      (ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ).toLinearMap.comp
        (toCont d r hθ hEmb) :=
    LinearMap.ext fun f ↦ toLp_apply (q := q) d r hθ hEmb f
  rw [hEq]
  exact eGelfandWidth_le_eSamplingWidthLp (toCont d r hθ hEmb)
    ⟨C, fun f hf ↦ (hbound f).trans (mul_le_of_le_one_right hC.le hf)⟩ q m

end Papers.arxiv_2611_12558
