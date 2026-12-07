module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Groh, "Spectral Properties of $
   C_{0}$-Semigroups of Positive Operators on C$^*$-Algebras", arXiv:2601.05025v2,
   https://arxiv.org/abs/2601.05025v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2601_05025.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.LocallyConvex.Separation
import PaperLib.Analysis.CStarAlgebra.StateDecomposition
import PaperLib.Analysis.LocallyConvex.BoundedWeakStar
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian

/-!
# Section 3 (Predual Foundation): Sakai's Four-Positive Decomposition for $W^*$-Preduals

This module derives `WStarPredual.toIsJordanOrderedSpace` directly from the abstract $W^*$-predual
duality `toDualEquiv : M ≃ₗᵢ[ℂ] StrongDual ℂ E` and `nonneg_iff` (Sakai 1971, Theorems 1.7.8 and
1.14.3), eliminating any bundled `IsJordanOrderedSpace` field from `WStarPredual`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ComplexOrder

namespace Papers.arxiv_2601_05025

section WStarPredualJordan

variable {M E : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]

/-! ### Basic cone properties of $E_+$ from `WStarPredual` -/

private lemma wstar_isClosed_nonneg (hW : WStarPredual M E) : IsClosed {φ : E | 0 ≤ φ} := by
  have heq : {φ : E | 0 ≤ φ} =
      ⋂ (a : M) (_ : 0 ≤ a), {φ : E | 0 ≤ hW.toDualEquiv a φ} := by
    ext φ
    simp only [mem_ofPred_eq, mem_iInter]
    exact hW.nonneg_iff φ
  rw [heq]
  refine isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ ?_
  have hclosed_C : IsClosed {z : ℂ | 0 ≤ z} := by
    have hset : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
      ext z
      simpa only [mem_ofPred_eq, eq_comm] using (Complex.nonneg_iff (z := z))
    rw [hset]
    exact (isClosed_Ici.preimage Complex.continuous_re).inter
      (isClosed_singleton.preimage Complex.continuous_im)
  exact hclosed_C.preimage (hW.toDualEquiv a).continuous

private lemma wstar_add_nonneg (hW : WStarPredual M E) {φ ψ : E} (hφ : 0 ≤ φ) (hψ : 0 ≤ ψ) :
    0 ≤ φ + ψ := by
  rw [hW.nonneg_iff] at hφ hψ ⊢
  intro a ha
  rw [map_add]
  exact add_nonneg (hφ a ha) (hψ a ha)

private lemma wstar_smul_nonneg (hW : WStarPredual M E) {c : ℝ} {φ : E} (hc : 0 ≤ c)
    (hφ : 0 ≤ φ) : 0 ≤ c • φ := by
  rw [hW.nonneg_iff] at hφ ⊢
  intro a ha
  rw [(hW.toDualEquiv a).map_smul_of_tower]
  change 0 ≤ (c : ℂ) * hW.toDualEquiv a φ
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hc, rfl⟩) (hφ a ha)

/-! ### Involution on $E$ and decomposition $E = E_h + \mathrm{i} E_h$ -/

private lemma star_decomp_isSelfAdjoint {X : Type*} [Ring X] [StarRing X]
    [Module ℂ X] [StarModule ℂ X] (a : X) :
    IsSelfAdjoint ((2⁻¹ : ℂ) • (a + star a)) ∧
      IsSelfAdjoint ((-(2⁻¹ : ℂ) * Complex.I) • (a - star a)) := by
  constructor
  · rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    simp
  · rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    have hsc : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
      simp [star_mul, mul_comm]
    rw [hsc, smul_sub, smul_sub]
    simp only [neg_mul, neg_smul]
    abel

private lemma eq_add_I_smul_star_decomp {X : Type*} [AddCommGroup X] [Module ℂ X] (x y : X) :
    x = (2⁻¹ : ℂ) • (x + y) + Complex.I • ((-(2⁻¹ : ℂ) * Complex.I) • (x - y)) := by
  rw [smul_smul]
  have h1 : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
    calc Complex.I * (-(2⁻¹ : ℂ) * Complex.I)
        = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) := by ring
      _ = -(2⁻¹ : ℂ) * (-1 : ℂ) := by rw [Complex.I_mul_I]
      _ = (2⁻¹ : ℂ) := by ring
  rw [h1, smul_add, smul_sub]
  have hhalf : (2⁻¹ : ℂ) • x + (2⁻¹ : ℂ) • x = x := by
    rw [← add_smul]
    norm_num
  calc x = (2⁻¹ : ℂ) • x + (2⁻¹ : ℂ) • x := hhalf.symm
    _ = (2⁻¹ : ℂ) • x + (2⁻¹ : ℂ) • y + ((2⁻¹ : ℂ) • x - (2⁻¹ : ℂ) • y) := by abel

private lemma isSelfAdjoint_iff_norm_add_tI_sq [Nontrivial M] {a : M} {r : ℝ} (ha : ‖a‖ ≤ r) :
    IsSelfAdjoint a ↔
      ∀ t : ℝ, ‖a + ((t : ℂ) * Complex.I) • (1 : M)‖ ^ 2 ≤ r ^ 2 + t ^ 2 := by
  constructor
  · intro hsa t
    have hnorm1 : ‖(1 : M)‖ = 1 := norm_one
    have hstar : star (a + ((t : ℂ) * Complex.I) • (1 : M)) *
        (a + ((t : ℂ) * Complex.I) • (1 : M)) =
        a * a + ((t ^ 2 : ℝ) : ℂ) • (1 : M) := by
      rw [star_add, star_smul, star_one, hsa.star_eq]
      have hsc : star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
        simp [star_mul, mul_comm]
      rw [hsc, neg_smul, add_mul, mul_add, mul_add]
      simp only [neg_mul, smul_mul_assoc, mul_smul_comm, smul_neg, one_mul, mul_one, smul_smul]
      have hcoef : ((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I) = -((t ^ 2 : ℝ) : ℂ) := by
        calc ((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)
            = (t : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
          _ = (t : ℂ) ^ 2 * (-1 : ℂ) := by rw [Complex.I_mul_I]
          _ = -((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcoef, neg_smul, neg_neg]
      abel
    have hsq : ‖a + ((t : ℂ) * Complex.I) • (1 : M)‖ ^ 2 =
        ‖a * a + ((t ^ 2 : ℝ) : ℂ) • (1 : M)‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hstar]
    rw [hsq]
    calc ‖a * a + ((t ^ 2 : ℝ) : ℂ) • (1 : M)‖
        ≤ ‖a * a‖ + ‖((t ^ 2 : ℝ) : ℂ) • (1 : M)‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖a‖ + ‖((t ^ 2 : ℝ) : ℂ)‖ * ‖(1 : M)‖ := by
          gcongr
          · exact norm_mul_le _ _
          · exact (norm_smul _ _).le
      _ = ‖a‖ ^ 2 + t ^ 2 := by
          rw [hnorm1, mul_one, ← sq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
      _ ≤ r ^ 2 + t ^ 2 := by
          gcongr
  · intro hbound
    have him_zero : ∀ s ∈ TauCeti.stateSpace M, (s a).im = 0 := by
      intro s hs
      let z : ℂ := s a
      have hs1 : s 1 = 1 := TauCeti.map_one_of_mem_stateSpace hs
      have hlin : ∀ t : ℝ, 2 * t * z.im ≤ r ^ 2 - (z.re ^ 2 + z.im ^ 2) := by
        intro t
        have hs_val : s (a + ((t : ℂ) * Complex.I) • (1 : M)) = z + (t : ℂ) * Complex.I := by
          simp only [map_add, map_smul, smul_eq_mul, hs1, mul_one, z]
        have hnorm_le : ‖z + (t : ℂ) * Complex.I‖ ≤
            ‖a + ((t : ℂ) * Complex.I) • (1 : M)‖ := by
          rw [← hs_val]
          exact TauCeti.norm_apply_le_of_mem_stateSpace hs _
        have hsq1 : ‖z + (t : ℂ) * Complex.I‖ ^ 2 ≤ r ^ 2 + t ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (hbound t)
        have hexp : ‖z + (t : ℂ) * Complex.I‖ ^ 2 =
            z.re ^ 2 + z.im ^ 2 + 2 * t * z.im + t ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im]
          ring
        linarith
      let C : ℝ := r ^ 2 - (z.re ^ 2 + z.im ^ 2)
      by_contra hne
      have h1 := hlin ((|C| + 1) / (2 * z.im))
      have hdiv : 2 * ((|C| + 1) / (2 * z.im)) * z.im = |C| + 1 := by
        have hne2 : 2 * z.im ≠ 0 := mul_ne_zero two_ne_zero hne
        calc 2 * ((|C| + 1) / (2 * z.im)) * z.im
            = (|C| + 1) * ((2 * z.im) / (2 * z.im)) := by ring
          _ = |C| + 1 := by rw [div_self hne2, mul_one]
      rw [hdiv] at h1
      change |C| + 1 ≤ C at h1
      linarith [le_abs_self C]
    let h₁ : M := (2⁻¹ : ℂ) • (a + star a)
    let h₂ : M := (-(2⁻¹ : ℂ) * Complex.I) • (a - star a)
    obtain ⟨hh₁, hh₂⟩ := star_decomp_isSelfAdjoint a
    have ha_eq : a = h₁ + Complex.I • h₂ := eq_add_I_smul_star_decomp a (star a)
    have hself_im (h : M) (hh : IsSelfAdjoint h) (s : WeakDual ℂ M)
        (hs : s ∈ TauCeti.stateSpace M) : (s h).im = 0 := by
      have hnn : 0 ≤ h + algebraMap ℝ M ‖h‖ := by
        rw [← sub_neg_eq_add]
        exact sub_nonneg.mpr (hh.neg_algebraMap_norm_le_self)
      have hs_nn := TauCeti.map_nonneg_of_mem_stateSpace hs hnn
      have hs_1 : s (algebraMap ℝ M ‖h‖) = (‖h‖ : ℂ) := by
        rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul,
          TauCeti.map_one_of_mem_stateSpace hs, smul_eq_mul, mul_one]
      have him := (Complex.nonneg_iff.mp hs_nn).2
      rw [map_add, hs_1, Complex.add_im, Complex.ofReal_im, add_zero] at him
      exact him.symm
    have hh₂_zero : h₂ = 0 := by
      refine CStarAlgebra.ext_of_forall_stateSpace_eq fun s hs ↦ ?_
      have hre : (s h₂).re = 0 := by
        have h1im : (s h₁).im = 0 := hself_im h₁ hh₁ s hs
        have hsa := him_zero s hs
        have hsa_eq : s a = s h₁ + Complex.I * s h₂ := by
          have hsm : s (Complex.I • h₂) = Complex.I * s h₂ := map_smul s Complex.I h₂
          calc s a = s (h₁ + Complex.I • h₂) := by rw [ha_eq]
            _ = s h₁ + s (Complex.I • h₂) := map_add s h₁ (Complex.I • h₂)
            _ = s h₁ + Complex.I * s h₂ := by rw [hsm]
        rw [hsa_eq, Complex.add_im, h1im, zero_add, Complex.mul_im,
          Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at hsa
        exact hsa
      have him := hself_im h₂ hh₂ s hs
      simp only [map_zero]
      exact Complex.ext hre him
    rw [ha_eq, hh₂_zero, smul_zero, add_zero]
    exact hh₁

private lemma isClosed_weakDual_ball_shift {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (g₀ : StrongDual 𝕜 X) (c : ℝ) :
    IsClosed {f : WeakDual 𝕜 X | ‖WeakDual.toStrongDual f + g₀‖ ≤ c} := by
  by_cases hc : c < 0
  · have hemp : {f : WeakDual 𝕜 X | ‖WeakDual.toStrongDual f + g₀‖ ≤ c} = ∅ := by
      ext f
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hc.trans_le (norm_nonneg _)
    rw [hemp]
    exact isClosed_empty
  · have hc_nn : 0 ≤ c := not_lt.mp hc
    have heq : {f : WeakDual 𝕜 X | ‖WeakDual.toStrongDual f + g₀‖ ≤ c} =
        ⋂ (x : X) (_ : ‖x‖ ≤ 1), {f : WeakDual 𝕜 X | ‖f x + g₀ x‖ ≤ c} := by
      ext f
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro hf x hx
        have h1 : ‖f x + g₀ x‖ = ‖(WeakDual.toStrongDual f + g₀) x‖ := rfl
        rw [h1]
        exact ((WeakDual.toStrongDual f + g₀).le_opNorm x).trans
          ((mul_le_mul_of_nonneg_right hf (norm_nonneg x)).trans (mul_le_of_le_one_right hc_nn hx))
      · intro h
        refine ContinuousLinearMap.opNorm_le_bound _ hc_nn fun x ↦ ?_
        by_cases hx0 : x = 0
        · simp [hx0]
        · let x₁ : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
          have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hx₁ : ‖x₁‖ ≤ 1 := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hx_pos.le),
              inv_mul_cancel₀ hx_pos.ne']
          have h1 := h x₁ hx₁
          have hsmul : ‖f x₁ + g₀ x₁‖ = ‖x‖⁻¹ * ‖f x + g₀ x‖ := by
            have hlin : f x₁ + g₀ x₁ = ((‖x‖⁻¹ : ℝ) : 𝕜) • (f x + g₀ x) := by
              change f (((‖x‖⁻¹ : ℝ) : 𝕜) • x) + g₀ (((‖x‖⁻¹ : ℝ) : 𝕜) • x) = _
              rw [map_smul, map_smul, smul_add]
            rw [hlin, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
          rw [hsmul] at h1
          exact ((inv_mul_le_iff₀ hx_pos).mp h1).trans_eq (mul_comm _ _)
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_Iic.preimage
      (continuous_norm.comp ((WeakDual.eval_continuous x).add continuous_const))

private lemma isCompact_weakDual_selfAdjoint_ball [Nontrivial M] (hW : WStarPredual M E)
    (r : ℝ) :
    IsCompact {f : WeakDual ℂ E |
      IsSelfAdjoint (hW.toDualEquiv.symm (WeakDual.toStrongDual f)) ∧
        ‖WeakDual.toStrongDual f‖ ≤ r} := by
  let B : Set (WeakDual ℂ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r
  have hB_cpt : IsCompact B := WeakDual.isCompact_closedBall (𝕜 := ℂ) 0 r
  let S : Set (WeakDual ℂ E) := {f : WeakDual ℂ E |
    IsSelfAdjoint (hW.toDualEquiv.symm (WeakDual.toStrongDual f)) ∧
      ‖WeakDual.toStrongDual f‖ ≤ r}
  have hS_eq : S = B ∩ ⋂ (t : ℝ), {f : WeakDual ℂ E |
      ‖WeakDual.toStrongDual f + hW.toDualEquiv (((t : ℂ) * Complex.I) • (1 : M))‖ ≤
        Real.sqrt (r ^ 2 + t ^ 2)} := by
    ext f
    simp only [S, B, mem_ofPred_eq, mem_inter_iff, mem_preimage, Metric.mem_closedBall,
      dist_zero_right, mem_iInter]
    constructor
    · rintro ⟨hsa, hnorm⟩
      refine ⟨hnorm, fun t ↦ ?_⟩
      have ha_norm : ‖hW.toDualEquiv.symm (WeakDual.toStrongDual f)‖ ≤ r := by
        simpa [hW.toDualEquiv.symm.norm_map] using hnorm
      have hsq := (isSelfAdjoint_iff_norm_add_tI_sq ha_norm).mp hsa t
      have hnorm_eq :
          ‖WeakDual.toStrongDual f + hW.toDualEquiv (((t : ℂ) * Complex.I) • 1)‖ =
            ‖hW.toDualEquiv.symm (WeakDual.toStrongDual f) +
              ((t : ℂ) * Complex.I) • 1‖ := by
        rw [← hW.toDualEquiv.norm_map, map_add, hW.toDualEquiv.apply_symm_apply]
      rw [hnorm_eq]
      exact Real.le_sqrt_of_sq_le hsq
    · rintro ⟨hnorm, ht⟩
      have ha_norm : ‖hW.toDualEquiv.symm (WeakDual.toStrongDual f)‖ ≤ r := by
        simpa [hW.toDualEquiv.symm.norm_map] using hnorm
      refine ⟨(isSelfAdjoint_iff_norm_add_tI_sq ha_norm).mpr fun t ↦ ?_, hnorm⟩
      have hnorm_eq :
          ‖hW.toDualEquiv.symm (WeakDual.toStrongDual f) + ((t : ℂ) * Complex.I) • 1‖ =
            ‖WeakDual.toStrongDual f +
              hW.toDualEquiv (((t : ℂ) * Complex.I) • 1)‖ := by
        rw [← hW.toDualEquiv.norm_map, map_add, hW.toDualEquiv.apply_symm_apply]
      rw [hnorm_eq]
      have hsq : ‖WeakDual.toStrongDual f + hW.toDualEquiv (((t : ℂ) * Complex.I) • 1)‖ ^ 2 ≤
          (Real.sqrt (r ^ 2 + t ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ht t) 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
  change IsCompact S
  rw [hS_eq]
  refine hB_cpt.inter_right (isClosed_iInter fun t ↦ isClosed_weakDual_ball_shift _ _)

private lemma exists_star_eq_and_norm_le [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E)
    (φ : E) :
    ∃ φ_star : E, ‖φ_star‖ ≤ ‖φ‖ ∧
      ∀ a : M, hW.toDualEquiv a φ_star = star (hW.toDualEquiv (star a) φ) := by
  let Φ_lin : StrongDual ℂ E →ₗ[ℂ] ℂ :=
    { toFun g := star (hW.toDualEquiv (star (hW.toDualEquiv.symm g)) φ)
      map_add' g₁ g₂ := by simp [map_add, star_add]
      map_smul' c g := by
        simp only [map_smul, star_smul, smul_apply, RingHom.id_apply,
          smul_eq_mul, star_mul, star_star, mul_comm] }
  let Φ : StrongDual ℂ (StrongDual ℂ E) :=
    LinearMap.mkContinuous Φ_lin ‖φ‖ fun g ↦ by
      change ‖star (hW.toDualEquiv (star (hW.toDualEquiv.symm g)) φ)‖ ≤ ‖φ‖ * ‖g‖
      rw [norm_star]
      calc ‖hW.toDualEquiv (star (hW.toDualEquiv.symm g)) φ‖
          ≤ ‖hW.toDualEquiv (star (hW.toDualEquiv.symm g))‖ * ‖φ‖ :=
            (hW.toDualEquiv _).le_opNorm φ
        _ = ‖star (hW.toDualEquiv.symm g)‖ * ‖φ‖ := by rw [hW.toDualEquiv.norm_map]
        _ = ‖hW.toDualEquiv.symm g‖ * ‖φ‖ := by rw [norm_star]
        _ = ‖g‖ * ‖φ‖ := by rw [hW.toDualEquiv.symm.norm_map]
        _ = ‖φ‖ * ‖g‖ := mul_comm _ _
  have hΦ_range : Φ ∈ Set.range (NormedSpace.inclusionInDoubleDual ℂ E) := by
    rw [ContinuousLinearMap.mem_range_inclusionInDoubleDual_iff_continuous_boundedWeakStar,
      NormedSpace.BoundedWeakStar.continuous_iff_forall_closedBall]
    intro r _
    let S_r : Set (WeakDual ℂ E) := {f : WeakDual ℂ E |
      IsSelfAdjoint (hW.toDualEquiv.symm (WeakDual.toStrongDual f)) ∧
        ‖WeakDual.toStrongDual f‖ ≤ r}
    have hS_cpt : IsCompact S_r := isCompact_weakDual_selfAdjoint_ball hW r
    have : CompactSpace S_r := isCompact_iff_compactSpace.mp hS_cpt
    let B_r := {f : WeakDual ℂ E // ‖WeakDual.toStrongDual f‖ ≤ r}
    let ψ : S_r × S_r → WeakDual ℂ E := fun p ↦ p.1.1 + Complex.I • p.2.1
    let F : S_r × S_r → ℂ := fun p ↦ star (p.1.1 φ) + Complex.I * star (p.2.1 φ)
    let g : B_r → ℂ := fun f ↦ Φ (WeakDual.toStrongDual f.1)
    have hψ_cont : Continuous ψ :=
      (continuous_subtype_val.comp continuous_fst).add
        ((continuous_const : Continuous fun _ : S_r × S_r ↦ Complex.I).smul
          (continuous_subtype_val.comp continuous_snd))
    have hF_cont : Continuous F :=
      (continuous_star.comp
        ((WeakDual.eval_continuous φ).comp (continuous_subtype_val.comp continuous_fst))).add
        (continuous_const.mul (continuous_star.comp
          ((WeakDual.eval_continuous φ).comp (continuous_subtype_val.comp continuous_snd))))
    have hΦ_psi : ∀ p : S_r × S_r, Φ (WeakDual.toStrongDual (ψ p)) = F p := by
      intro p
      have hstr : WeakDual.toStrongDual (ψ p) =
          WeakDual.toStrongDual p.1.1 + Complex.I • WeakDual.toStrongDual p.2.1 := by
        ext x
        rfl
      rw [hstr, map_add, map_smul, smul_eq_mul]
      have hself (q : S_r) : Φ (WeakDual.toStrongDual q.1) = star (q.1 φ) := by
        change star (hW.toDualEquiv (star (hW.toDualEquiv.symm (WeakDual.toStrongDual q.1))) φ) =
          star (q.1 φ)
        rw [q.2.1.star_eq, hW.toDualEquiv.apply_symm_apply]
        rfl
      rw [hself p.1, hself p.2]
    have hsurj_B : ∀ f : B_r, ∃ p : S_r × S_r, ψ p = f.1 := by
      intro f
      let a : M := hW.toDualEquiv.symm (WeakDual.toStrongDual f.1)
      have ha_norm : ‖a‖ ≤ r := by simpa [a, hW.toDualEquiv.symm.norm_map] using f.2
      let a₁ : M := (2⁻¹ : ℂ) • (a + star a)
      let a₂ : M := (-(2⁻¹ : ℂ) * Complex.I) • (a - star a)
      obtain ⟨ha₁_sa, ha₂_sa⟩ := star_decomp_isSelfAdjoint a
      have ha₁_norm : ‖a₁‖ ≤ r := by
        calc ‖a₁‖ = ‖(2⁻¹ : ℂ)‖ * ‖a + star a‖ := norm_smul _ _
          _ ≤ (2 : ℝ)⁻¹ * (‖a‖ + ‖star a‖) := by
              rw [(by norm_num : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹)]
              gcongr
              exact norm_add_le _ _
          _ = (2 : ℝ)⁻¹ * (‖a‖ + ‖a‖) := by rw [norm_star]
          _ = ‖a‖ := by ring
          _ ≤ r := ha_norm
      have ha₂_norm : ‖a₂‖ ≤ r := by
        have hcoeff : ‖-(2⁻¹ : ℂ) * Complex.I‖ = (2 : ℝ)⁻¹ := by
          rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
          norm_num
        calc ‖a₂‖ = ‖-(2⁻¹ : ℂ) * Complex.I‖ * ‖a - star a‖ := norm_smul _ _
          _ ≤ (2 : ℝ)⁻¹ * (‖a‖ + ‖star a‖) := by
              rw [hcoeff]
              gcongr
              exact norm_sub_le _ _
          _ = (2 : ℝ)⁻¹ * (‖a‖ + ‖a‖) := by rw [norm_star]
          _ = ‖a‖ := by ring
          _ ≤ r := ha_norm
      have ha_eq : a = a₁ + Complex.I • a₂ := eq_add_I_smul_star_decomp a (star a)
      let p₁ : S_r :=
        ⟨StrongDual.toWeakDual (hW.toDualEquiv a₁), by
          change IsSelfAdjoint (hW.toDualEquiv.symm (hW.toDualEquiv a₁)) ∧
            ‖hW.toDualEquiv a₁‖ ≤ r
          rw [hW.toDualEquiv.symm_apply_apply, hW.toDualEquiv.norm_map]
          exact ⟨ha₁_sa, ha₁_norm⟩⟩
      let p₂ : S_r :=
        ⟨StrongDual.toWeakDual (hW.toDualEquiv a₂), by
          change IsSelfAdjoint (hW.toDualEquiv.symm (hW.toDualEquiv a₂)) ∧
            ‖hW.toDualEquiv a₂‖ ≤ r
          rw [hW.toDualEquiv.symm_apply_apply, hW.toDualEquiv.norm_map]
          exact ⟨ha₂_sa, ha₂_norm⟩⟩
      refine ⟨(p₁, p₂), ?_⟩
      apply WeakDual.toStrongDual.injective
      have hstr : WeakDual.toStrongDual (ψ (p₁, p₂)) =
          hW.toDualEquiv a₁ + Complex.I • hW.toDualEquiv a₂ := by
        ext x
        rfl
      rw [hstr, ← map_smul, ← map_add, ← ha_eq]
      exact hW.toDualEquiv.apply_symm_apply _
    simp only [NormedSpace.BoundedWeakStar.toStrongDual_ofStrongDual]
    rw [continuous_iff_isClosed]
    intro C hC
    have hcl : IsClosed (ψ '' (F ⁻¹' C)) :=
      ((hC.preimage hF_cont).isCompact.image hψ_cont).isClosed
    have hpre : g ⁻¹' C = (Subtype.val : B_r → WeakDual ℂ E) ⁻¹' (ψ '' (F ⁻¹' C)) := by
      ext f
      simp only [mem_preimage, mem_image, Prod.exists]
      constructor
      · intro hfC
        obtain ⟨p, hp⟩ := hsurj_B f
        refine ⟨p.1, p.2, ?_, hp⟩
        change F p ∈ C
        rw [← hΦ_psi p, hp]
        exact hfC
      · rintro ⟨p₁, p₂, hpC, hpeq⟩
        change Φ (WeakDual.toStrongDual f.1) ∈ C
        rw [← hpeq, hΦ_psi (p₁, p₂)]
        exact hpC
    change IsClosed (g ⁻¹' C)
    rw [hpre]
    exact hcl.preimage continuous_subtype_val
  obtain ⟨φ_star, hφ_star⟩ := hΦ_range
  refine ⟨φ_star, ?_, fun a ↦ ?_⟩
  · refine NormedSpace.norm_le_dual_bound ℂ φ_star (norm_nonneg φ) fun f ↦ ?_
    have heq : f φ_star = Φ f := by
      rw [← hφ_star]
      rfl
    rw [heq]
    exact (Φ.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _)
        (norm_nonneg f))
  · have heq : hW.toDualEquiv a φ_star = Φ (hW.toDualEquiv a) := by
      rw [← hφ_star]
      rfl
    rw [heq]
    change star (hW.toDualEquiv (star (hW.toDualEquiv.symm (hW.toDualEquiv a))) φ) =
      star (hW.toDualEquiv (star a) φ)
    rw [hW.toDualEquiv.symm_apply_apply]

private def WStarPredual.selfAdjointSubmodule (hW : WStarPredual M E) : Submodule ℝ E where
  carrier := {ψ : E | ∀ a : M, IsSelfAdjoint a → (hW.toDualEquiv a ψ).im = 0}
  zero_mem' a _ := by simp
  add_mem' hx hy a ha := by
    rw [map_add, Complex.add_im, hx a ha, hy a ha, add_zero]
  smul_mem' c x hx a ha := by
    rw [(hW.toDualEquiv a).map_smul_of_tower, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hx a ha, mul_zero]

private lemma isClosed_selfAdjointSubmodule (hW : WStarPredual M E) :
    IsClosed (hW.selfAdjointSubmodule : Set E) := by
  have heq : (hW.selfAdjointSubmodule : Set E) =
      ⋂ (a : M) (_ : IsSelfAdjoint a), {ψ : E | (hW.toDualEquiv a ψ).im = 0} := by
    ext ψ
    simp [WStarPredual.selfAdjointSubmodule]
  rw [heq]
  refine isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_singleton.preimage (Complex.continuous_im.comp (hW.toDualEquiv a).continuous)

private lemma exists_re_im_selfAdjoint [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E)
    (φ : E) :
    ∃ φ_re φ_im : hW.selfAdjointSubmodule,
      ‖(φ_re : E)‖ ≤ ‖φ‖ ∧ ‖(φ_im : E)‖ ≤ ‖φ‖ ∧
        φ = (φ_re : E) + Complex.I • (φ_im : E) := by
  obtain ⟨φ_star, hnorm, hstar⟩ := exists_star_eq_and_norm_le hW φ
  let φ_re_val : E := (2⁻¹ : ℂ) • (φ + φ_star)
  let φ_im_val : E := (-(2⁻¹ : ℂ) * Complex.I) • (φ - φ_star)
  have hre_mem : φ_re_val ∈ hW.selfAdjointSubmodule := by
    intro a ha
    dsimp only [φ_re_val]
    rw [map_smul, map_add, smul_eq_mul, hstar a, ha.star_eq]
    have hsum : hW.toDualEquiv a φ + star (hW.toDualEquiv a φ) =
        ((2 * (hW.toDualEquiv a φ).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    rw [hsum, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
      Complex.ofReal_im]
  have him_mem : φ_im_val ∈ hW.selfAdjointSubmodule := by
    intro a ha
    dsimp only [φ_im_val]
    rw [map_smul, map_sub, smul_eq_mul, hstar a, ha.star_eq]
    have hdiff : hW.toDualEquiv a φ - star (hW.toDualEquiv a φ) =
        ((2 * (hW.toDualEquiv a φ).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [two_mul]
    rw [hdiff]
    have hprod : (-(2⁻¹ : ℂ) * Complex.I) * (((2 * (hW.toDualEquiv a φ).im : ℝ) : ℂ) *
        Complex.I) = (((hW.toDualEquiv a φ).im : ℝ) : ℂ) := by
      calc (-(2⁻¹ : ℂ) * Complex.I) * (((2 * (hW.toDualEquiv a φ).im : ℝ) : ℂ) * Complex.I)
          = -((2⁻¹ : ℂ) * ((2 * (hW.toDualEquiv a φ).im : ℝ) : ℂ)) *
              (Complex.I * Complex.I) := by ring
        _ = -((2⁻¹ : ℂ) * (2 : ℂ) * ((hW.toDualEquiv a φ).im : ℂ)) * (-1 : ℂ) := by
            rw [Complex.I_mul_I]; push_cast; ring
        _ = ((hW.toDualEquiv a φ).im : ℂ) := by ring
    rw [hprod, Complex.ofReal_im]
  have hre_norm : ‖φ_re_val‖ ≤ ‖φ‖ := by
    calc ‖φ_re_val‖ = ‖(2⁻¹ : ℂ)‖ * ‖φ + φ_star‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖φ‖ + ‖φ_star‖) := by
          rw [(by norm_num : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹)]
          gcongr
          exact norm_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖φ‖ + ‖φ‖) := by gcongr
      _ = ‖φ‖ := by ring
  have him_norm : ‖φ_im_val‖ ≤ ‖φ‖ := by
    have hcoeff : ‖-(2⁻¹ : ℂ) * Complex.I‖ = (2 : ℝ)⁻¹ := by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
      norm_num
    calc ‖φ_im_val‖ = ‖-(2⁻¹ : ℂ) * Complex.I‖ * ‖φ - φ_star‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖φ‖ + ‖φ_star‖) := by
          rw [hcoeff]
          gcongr
          exact norm_sub_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖φ‖ + ‖φ‖) := by gcongr
      _ = ‖φ‖ := by ring
  exact ⟨⟨φ_re_val, hre_mem⟩, ⟨φ_im_val, him_mem⟩, hre_norm, him_norm,
    eq_add_I_smul_star_decomp φ φ_star⟩

private lemma unique_re_im_selfAdjoint (hW : WStarPredual M E)
    {u₁ v₁ u₂ v₂ : hW.selfAdjointSubmodule}
    (heq : (u₁ : E) + Complex.I • (v₁ : E) = (u₂ : E) + Complex.I • (v₂ : E)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  let u : E := (u₁ : E) - (u₂ : E)
  let v : E := (v₁ : E) - (v₂ : E)
  have hu_mem : u ∈ hW.selfAdjointSubmodule := hW.selfAdjointSubmodule.sub_mem u₁.2 u₂.2
  have hv_mem : v ∈ hW.selfAdjointSubmodule := hW.selfAdjointSubmodule.sub_mem v₁.2 v₂.2
  have huv : u + Complex.I • v = 0 := by
    dsimp only [u, v]
    rw [smul_sub]
    calc (u₁ : E) - (u₂ : E) + (Complex.I • (v₁ : E) - Complex.I • (v₂ : E))
        = ((u₁ : E) + Complex.I • (v₁ : E)) - ((u₂ : E) + Complex.I • (v₂ : E)) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have ha_sa (a : M) (ha : IsSelfAdjoint a) : hW.toDualEquiv a u = 0 ∧ hW.toDualEquiv a v = 0 := by
    have h0 : hW.toDualEquiv a (u + Complex.I • v) = 0 := by rw [huv, map_zero]
    rw [map_add, map_smul, smul_eq_mul] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      one_mul, sub_self, Complex.zero_re, Complex.add_im, Complex.mul_im, add_zero, Complex.zero_im,
      hu_mem a ha, hv_mem a ha, zero_add] at hre him
    exact ⟨Complex.ext hre (hu_mem a ha), Complex.ext him (hv_mem a ha)⟩
  have hzero (w : E) (hw : ∀ a : M, IsSelfAdjoint a → hW.toDualEquiv a w = 0) : w = 0 := by
    rw [← norm_le_zero_iff]
    refine NormedSpace.norm_le_dual_bound ℂ w le_rfl fun f ↦ ?_
    let a := hW.toDualEquiv.symm f
    let a₁ : M := (2⁻¹ : ℂ) • (a + star a)
    let a₂ : M := (-(2⁻¹ : ℂ) * Complex.I) • (a - star a)
    obtain ⟨ha₁, ha₂⟩ := star_decomp_isSelfAdjoint a
    have ha_eq : a = a₁ + Complex.I • a₂ := eq_add_I_smul_star_decomp a (star a)
    have hf_eq : f = hW.toDualEquiv a₁ + Complex.I • hW.toDualEquiv a₂ := by
      have h1 : hW.toDualEquiv a = f := hW.toDualEquiv.apply_symm_apply f
      calc f = hW.toDualEquiv a := h1.symm
        _ = hW.toDualEquiv (a₁ + Complex.I • a₂) := by rw [ha_eq]
        _ = hW.toDualEquiv a₁ + Complex.I • hW.toDualEquiv a₂ := by
            rw [map_add, hW.toDualEquiv.map_smul Complex.I a₂]
    have hfw : f w = hW.toDualEquiv a₁ w + Complex.I * hW.toDualEquiv a₂ w := by
      rw [hf_eq]
      rfl
    rw [hfw, hw a₁ ha₁, hw a₂ ha₂]
    simp
  have hu0 : u = 0 := hzero u fun a ha ↦ (ha_sa a ha).1
  have hv0 : v = 0 := hzero v fun a ha ↦ (ha_sa a ha).2
  exact ⟨Subtype.ext (sub_eq_zero.mp hu0), Subtype.ext (sub_eq_zero.mp hv0)⟩

/-! ### Real dual $E_h^* \simeq \mathfrak{M}_{\mathrm{sa}}$ and positive-cone norming -/

private def saRePart [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E) (φ : E) :
    hW.selfAdjointSubmodule :=
  (exists_re_im_selfAdjoint hW φ).choose

private def saImPart [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E) (φ : E) :
    hW.selfAdjointSubmodule :=
  (exists_re_im_selfAdjoint hW φ).choose_spec.choose

private lemma saRePart_norm_le [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E) (φ : E) :
    ‖(saRePart hW φ : E)‖ ≤ ‖φ‖ :=
  (exists_re_im_selfAdjoint hW φ).choose_spec.choose_spec.1

private lemma saImPart_norm_le [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E) (φ : E) :
    ‖(saImPart hW φ : E)‖ ≤ ‖φ‖ :=
  (exists_re_im_selfAdjoint hW φ).choose_spec.choose_spec.2.1

private lemma eq_saRePart_add_I_smul_saImPart [Nontrivial M] [CompleteSpace E]
    (hW : WStarPredual M E) (φ : E) :
    φ = (saRePart hW φ : E) + Complex.I • (saImPart hW φ : E) :=
  (exists_re_im_selfAdjoint hW φ).choose_spec.choose_spec.2.2

private lemma saRePart_imPart_add [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E)
    (φ₁ φ₂ : E) :
    saRePart hW (φ₁ + φ₂) = saRePart hW φ₁ + saRePart hW φ₂ ∧
      saImPart hW (φ₁ + φ₂) = saImPart hW φ₁ + saImPart hW φ₂ := by
  refine unique_re_im_selfAdjoint hW ?_
  rw [← eq_saRePart_add_I_smul_saImPart hW (φ₁ + φ₂)]
  conv_lhs =>
    rw [eq_saRePart_add_I_smul_saImPart hW φ₁, eq_saRePart_add_I_smul_saImPart hW φ₂]
  simp only [Submodule.coe_add, smul_add]
  abel

private lemma saRePart_imPart_smul [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E)
    (c : ℂ) (φ : E) :
    saRePart hW (c • φ) = c.re • saRePart hW φ - c.im • saImPart hW φ ∧
      saImPart hW (c • φ) = c.re • saImPart hW φ + c.im • saRePart hW φ := by
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hc_re (r : ℝ) : saRePart hW ((r : ℂ) • φ) = r • saRePart hW φ ∧
      saImPart hW ((r : ℂ) • φ) = r • saImPart hW φ := by
    refine unique_re_im_selfAdjoint hW ?_
    rw [← eq_saRePart_add_I_smul_saImPart hW ((r : ℂ) • φ)]
    conv_lhs => rw [eq_saRePart_add_I_smul_saImPart hW φ]
    simp only [Submodule.coe_smul, ← Complex.coe_smul, smul_add, smul_smul, mul_comm]
  have hI_im (r : ℝ) : saRePart hW (((r : ℂ) * Complex.I) • φ) = -(r • saImPart hW φ) ∧
      saImPart hW (((r : ℂ) * Complex.I) • φ) = r • saRePart hW φ := by
    refine unique_re_im_selfAdjoint hW ?_
    rw [← eq_saRePart_add_I_smul_saImPart hW (((r : ℂ) * Complex.I) • φ)]
    conv_lhs => rw [eq_saRePart_add_I_smul_saImPart hW φ]
    have hI1 : ((r : ℂ) * Complex.I) * Complex.I = -(r : ℂ) := by
      calc ((r : ℂ) * Complex.I) * Complex.I
          = (r : ℂ) * (Complex.I * Complex.I) := by ring
        _ = (r : ℂ) * (-1 : ℂ) := by rw [Complex.I_mul_I]
        _ = -(r : ℂ) := by ring
    simp only [Submodule.coe_neg, Submodule.coe_smul, ← Complex.coe_smul, smul_add, smul_smul]
    rw [hI1, neg_smul, mul_comm (r : ℂ) Complex.I]
    abel
  have hadd_smul : (c • φ) = (c.re : ℂ) • φ + ((c.im : ℂ) * Complex.I) • φ := by
    conv_lhs => rw [hc, add_smul]
  refine unique_re_im_selfAdjoint hW ?_
  rw [← eq_saRePart_add_I_smul_saImPart hW (c • φ), hadd_smul]
  have h1 := hc_re c.re
  have h2 := hI_im c.im
  calc (c.re : ℂ) • φ + ((c.im : ℂ) * Complex.I) • φ
      = ((saRePart hW ((c.re : ℂ) • φ) : E) + Complex.I • (saImPart hW ((c.re : ℂ) • φ) : E)) +
          ((saRePart hW (((c.im : ℂ) * Complex.I) • φ) : E) +
            Complex.I • (saImPart hW (((c.im : ℂ) * Complex.I) • φ) : E)) := by
        rw [← eq_saRePart_add_I_smul_saImPart, ← eq_saRePart_add_I_smul_saImPart]
    _ = ((c.re • saRePart hW φ : E) + Complex.I • (c.re • saImPart hW φ : E)) +
          ((-(c.im • saImPart hW φ) : E) + Complex.I • (c.im • saRePart hW φ : E)) := by
        rw [h1.1, h1.2, h2.1, h2.2]
        simp only [Submodule.coe_neg, Submodule.coe_smul]
    _ = ((c.re • saRePart hW φ - c.im • saImPart hW φ : hW.selfAdjointSubmodule) : E) +
          Complex.I • ((c.re • saImPart hW φ +
            c.im • saRePart hW φ : hW.selfAdjointSubmodule) : E) := by
        simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, smul_add,
          smul_comm Complex.I]
        abel

private def toRealDualExtend [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E)
    (f : StrongDual ℝ hW.selfAdjointSubmodule) : StrongDual ℂ E :=
  LinearMap.mkContinuous
    { toFun φ := (f (saRePart hW φ) : ℂ) + Complex.I * (f (saImPart hW φ) : ℂ)
      map_add' φ₁ φ₂ := by
        obtain ⟨hre, him⟩ := saRePart_imPart_add hW φ₁ φ₂
        rw [hre, him, map_add, map_add]
        push_cast
        ring
      map_smul' c φ := by
        obtain ⟨hre, him⟩ := saRePart_imPart_smul hW c φ
        rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [RingHom.id_apply, smul_eq_mul]
        calc ((c.re * f (saRePart hW φ) - c.im * f (saImPart hW φ) : ℝ) : ℂ) +
              Complex.I * ((c.re * f (saImPart hW φ) + c.im * f (saRePart hW φ) : ℝ) : ℂ)
            = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) *
                ((f (saRePart hW φ) : ℂ) + Complex.I * (f (saImPart hW φ) : ℂ)) := by
              push_cast
              calc (c.re : ℂ) * f (saRePart hW φ) - c.im * f (saImPart hW φ) +
                    Complex.I * (c.re * f (saImPart hW φ) + c.im * f (saRePart hW φ))
                  = (c.re + Complex.I * c.im) *
                        (f (saRePart hW φ) + Complex.I * f (saImPart hW φ)) -
                      (c.im * (Complex.I * Complex.I + 1) * f (saImPart hW φ)) := by ring
                _ = (c.re + Complex.I * c.im) *
                      (f (saRePart hW φ) + Complex.I * f (saImPart hW φ)) := by
                    rw [Complex.I_mul_I]; ring
          _ = c * ((f (saRePart hW φ) : ℂ) + Complex.I * (f (saImPart hW φ) : ℂ)) := by
              have hce : (c.re : ℂ) + Complex.I * (c.im : ℂ) = c := by
                apply Complex.ext <;> simp
              rw [hce] }
    (2 * ‖f‖) fun φ ↦ by
      change ‖(f (saRePart hW φ) : ℂ) + Complex.I * (f (saImPart hW φ) : ℂ)‖ ≤ (2 * ‖f‖) * ‖φ‖
      calc ‖(f (saRePart hW φ) : ℂ) + Complex.I * (f (saImPart hW φ) : ℂ)‖
          ≤ ‖(f (saRePart hW φ) : ℂ)‖ + ‖Complex.I * (f (saImPart hW φ) : ℂ)‖ := norm_add_le _ _
        _ = |f (saRePart hW φ)| + |f (saImPart hW φ)| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖f‖ * ‖saRePart hW φ‖ + ‖f‖ * ‖saImPart hW φ‖ :=
            add_le_add (f.le_opNorm _) (f.le_opNorm _)
        _ ≤ ‖f‖ * ‖φ‖ + ‖f‖ * ‖φ‖ := by
            gcongr
            · exact (saRePart_norm_le hW φ : _)
            · exact (saImPart_norm_le hW φ : _)
        _ = (2 * ‖f‖) * ‖φ‖ := by ring

private lemma toRealDualExtend_apply [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E)
    (f : StrongDual ℝ hW.selfAdjointSubmodule) (φ : E) :
    toRealDualExtend hW f φ = (f (saRePart hW φ) : ℂ) + Complex.I * (f (saImPart hW φ) : ℂ) :=
  rfl

private lemma isSelfAdjoint_symm_toRealDualExtend [Nontrivial M] [CompleteSpace E]
    (hW : WStarPredual M E) (f : StrongDual ℝ hW.selfAdjointSubmodule) :
    IsSelfAdjoint (hW.toDualEquiv.symm (toRealDualExtend hW f)) := by
  let a : M := hW.toDualEquiv.symm (toRealDualExtend hW f)
  let a₁ : M := (2⁻¹ : ℂ) • (a + star a)
  let a₂ : M := (-(2⁻¹ : ℂ) * Complex.I) • (a - star a)
  obtain ⟨ha₁, ha₂⟩ := star_decomp_isSelfAdjoint a
  have ha_eq : a = a₁ + Complex.I • a₂ := eq_add_I_smul_star_decomp a (star a)
  have ha₂_psi : ∀ ψ : hW.selfAdjointSubmodule, hW.toDualEquiv a₂ (ψ : E) = 0 := by
    intro ψ
    have hre_psi : saRePart hW (ψ : E) = ψ ∧ saImPart hW (ψ : E) = 0 := by
      refine unique_re_im_selfAdjoint hW ?_
      rw [← eq_saRePart_add_I_smul_saImPart hW (ψ : E)]
      simp
    have hF_psi : (toRealDualExtend hW f (ψ : E)).im = 0 := by
      rw [toRealDualExtend_apply, hre_psi.2, map_zero, Complex.ofReal_zero, mul_zero, add_zero,
        Complex.ofReal_im]
    have hFa : toRealDualExtend hW f (ψ : E) = hW.toDualEquiv a (ψ : E) := by
      rw [show hW.toDualEquiv a = toRealDualExtend hW f from hW.toDualEquiv.apply_symm_apply _]
    have hFa_eq : hW.toDualEquiv a (ψ : E) =
        hW.toDualEquiv a₁ (ψ : E) + Complex.I * hW.toDualEquiv a₂ (ψ : E) := by
      calc hW.toDualEquiv a (ψ : E)
          = hW.toDualEquiv (a₁ + Complex.I • a₂) (ψ : E) := by rw [ha_eq]
        _ = (hW.toDualEquiv a₁ + Complex.I • hW.toDualEquiv a₂) (ψ : E) := by
            rw [map_add, hW.toDualEquiv.map_smul Complex.I a₂]
        _ = hW.toDualEquiv a₁ (ψ : E) + Complex.I * hW.toDualEquiv a₂ (ψ : E) := rfl
    rw [hFa, hFa_eq, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, ψ.2 a₁ ha₁, zero_add] at hF_psi
    exact Complex.ext hF_psi (ψ.2 a₂ ha₂)
  have ha₂_zero : a₂ = 0 := by
    apply hW.toDualEquiv.injective
    rw [map_zero]
    ext φ
    have hm_add := (hW.toDualEquiv a₂).map_add (saRePart hW φ : E)
      (Complex.I • (saImPart hW φ : E))
    have hm_smul := (hW.toDualEquiv a₂).map_smul Complex.I (saImPart hW φ : E)
    change hW.toDualEquiv a₂ φ = 0
    rw [eq_saRePart_add_I_smul_saImPart hW φ, hm_add, hm_smul, ha₂_psi (saRePart hW φ),
      ha₂_psi (saImPart hW φ), smul_zero, add_zero]
  change IsSelfAdjoint a
  rw [ha_eq, ha₂_zero, smul_zero, add_zero]
  exact ha₁

private def toRealDualFwd (hW : WStarPredual M E)
    (h : selfAdjoint M) : StrongDual ℝ hW.selfAdjointSubmodule :=
  LinearMap.mkContinuous
    { toFun ψ := (hW.toDualEquiv (h : M) (ψ : E)).re
      map_add' ψ₁ ψ₂ := by simp [map_add]
      map_smul' c ψ := by
        change (hW.toDualEquiv (h : M) (c • (ψ : E))).re = _
        rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rfl }
    ‖(h : M)‖ fun ψ ↦ by
      change |(hW.toDualEquiv (h : M) (ψ : E)).re| ≤ ‖(h : M)‖ * ‖ψ‖
      calc |(hW.toDualEquiv (h : M) (ψ : E)).re|
          ≤ ‖hW.toDualEquiv (h : M) (ψ : E)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖hW.toDualEquiv (h : M)‖ * ‖(ψ : E)‖ := (hW.toDualEquiv (h : M)).le_opNorm _
        _ = ‖(h : M)‖ * ‖ψ‖ := by rw [hW.toDualEquiv.norm_map]; rfl

private lemma toRealDualFwd_apply (hW : WStarPredual M E)
    (h : selfAdjoint M) (ψ : hW.selfAdjointSubmodule) :
    toRealDualFwd hW h ψ = (hW.toDualEquiv (h : M) (ψ : E)).re :=
  rfl

private def toRealDualInv [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E)
    (f : StrongDual ℝ hW.selfAdjointSubmodule) : selfAdjoint M :=
  ⟨hW.toDualEquiv.symm (toRealDualExtend hW f), isSelfAdjoint_symm_toRealDualExtend hW f⟩

private lemma toRealDual_left_inv [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E)
    (h : selfAdjoint M) : toRealDualInv hW (toRealDualFwd hW h) = h := by
  ext1
  apply hW.toDualEquiv.injective
  change hW.toDualEquiv (hW.toDualEquiv.symm (toRealDualExtend hW (toRealDualFwd hW h))) =
    hW.toDualEquiv (h : M)
  rw [hW.toDualEquiv.apply_symm_apply]
  ext φ
  rw [toRealDualExtend_apply, toRealDualFwd_apply, toRealDualFwd_apply]
  have hre_val (ψ : hW.selfAdjointSubmodule) :
      (hW.toDualEquiv (h : M) (ψ : E)) = ((hW.toDualEquiv (h : M) (ψ : E)).re : ℂ) := by
    apply Complex.ext <;> simp [ψ.2 (h : M) h.2]
  conv_rhs =>
    rw [eq_saRePart_add_I_smul_saImPart hW φ, map_add, map_smul, smul_eq_mul,
      hre_val (saRePart hW φ), hre_val (saImPart hW φ)]

private lemma toRealDual_right_inv [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E)
    (f : StrongDual ℝ hW.selfAdjointSubmodule) : toRealDualFwd hW (toRealDualInv hW f) = f := by
  ext ψ
  rw [toRealDualFwd_apply]
  change (hW.toDualEquiv (hW.toDualEquiv.symm (toRealDualExtend hW f)) (ψ : E)).re = f ψ
  rw [hW.toDualEquiv.apply_symm_apply, toRealDualExtend_apply]
  have hre_psi : saRePart hW (ψ : E) = ψ ∧ saImPart hW (ψ : E) = 0 := by
    refine unique_re_im_selfAdjoint hW ?_
    rw [← eq_saRePart_add_I_smul_saImPart hW (ψ : E)]
    simp
  rw [hre_psi.1, hre_psi.2, map_zero, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re]

private lemma toRealDual_norm_map [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E)
    (h : selfAdjoint M) : ‖toRealDualFwd hW h‖ = ‖h‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (h : M)) fun ψ ↦ ?_
    rw [toRealDualFwd_apply]
    calc |(hW.toDualEquiv (h : M) (ψ : E)).re|
        ≤ ‖hW.toDualEquiv (h : M) (ψ : E)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖hW.toDualEquiv (h : M)‖ * ‖(ψ : E)‖ := (hW.toDualEquiv (h : M)).le_opNorm _
      _ = ‖(h : M)‖ * ‖ψ‖ := by rw [hW.toDualEquiv.norm_map]; rfl
  · change ‖(h : M)‖ ≤ ‖toRealDualFwd hW h‖
    rw [← hW.toDualEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
    by_cases hz : hW.toDualEquiv (h : M) φ = 0
    · simp only [hz, norm_zero]
      positivity
    · let z : ℂ := hW.toDualEquiv (h : M) φ
      let u : ℂ := star z / (‖z‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz)]
      let ψ : E := u • φ
      have hψ_norm : ‖ψ‖ = ‖φ‖ := by
        rw [norm_smul, hu_norm, one_mul]
      have hψ_val : hW.toDualEquiv (h : M) ψ = (‖z‖ : ℂ) := by
        change hW.toDualEquiv (h : M) (u • φ) = (‖z‖ : ℂ)
        rw [map_smul, smul_eq_mul]
        change (star z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ)
        have hconj : star z * z = (‖z‖ : ℂ) * (‖z‖ : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, ← Complex.normSq_eq_norm_sq, Complex.star_def]
          apply Complex.ext <;> simp [Complex.normSq_apply]; ring
        rw [div_mul_eq_mul_div, hconj, mul_div_cancel_right₀ _
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
      have him0 : (hW.toDualEquiv (h : M) (saImPart hW ψ : E)).im = 0 :=
        (saImPart hW ψ).2 (h : M) h.2
      have hre_eq : (hW.toDualEquiv (h : M) ψ).re =
          (hW.toDualEquiv (h : M) (saRePart hW ψ : E)).re := by
        conv_lhs =>
          rw [eq_saRePart_add_I_smul_saImPart hW ψ, map_add, map_smul, smul_eq_mul]
        simp [him0]
      have hz_le : ‖z‖ ≤ ‖toRealDualFwd hW h‖ * ‖(saRePart hW ψ : E)‖ := by
        calc ‖z‖ = (hW.toDualEquiv (h : M) ψ).re := by rw [hψ_val, Complex.ofReal_re]
          _ = (hW.toDualEquiv (h : M) (saRePart hW ψ : E)).re := hre_eq
          _ ≤ |toRealDualFwd hW h (saRePart hW ψ)| := le_abs_self _
          _ ≤ ‖toRealDualFwd hW h‖ * ‖saRePart hW ψ‖ :=
              (toRealDualFwd hW h).le_opNorm (saRePart hW ψ)
      refine hz_le.trans ?_
      gcongr
      exact (saRePart_norm_le hW ψ).trans_eq hψ_norm

private def toRealDualEquiv [Nontrivial M] [CompleteSpace E] (hW : WStarPredual M E) :
    selfAdjoint M ≃ₗᵢ[ℝ] StrongDual ℝ hW.selfAdjointSubmodule where
  toFun := toRealDualFwd hW
  invFun := toRealDualInv hW
  map_add' h₁ h₂ := by
    ext ψ
    simp [toRealDualFwd_apply, map_add]
  map_smul' c h := by
    ext ψ
    rw [toRealDualFwd_apply]
    change (hW.toDualEquiv (c • (h : M)) (ψ : E)).re = _
    rw [← Complex.coe_smul, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  left_inv := toRealDual_left_inv hW
  right_inv := toRealDual_right_inv hW
  norm_map' := toRealDual_norm_map hW

private lemma isSelfAdjoint_algebraMap_real {M : Type*} [Ring M] [StarRing M]
    [Algebra ℝ M] [StarModule ℝ M] (r : ℝ) : IsSelfAdjoint (algebraMap ℝ M r) := by
  rw [IsSelfAdjoint, Algebra.algebraMap_eq_smul_one, star_smul, star_one, star_trivial]

private lemma nonneg_and_norm_le_iff {a : M} (ha : IsSelfAdjoint a) {r : ℝ}
    (hr : 0 ≤ r) :
    (0 ≤ a ∧ ‖a‖ ≤ r) ↔ (‖a‖ ≤ r ∧ ‖algebraMap ℝ M r - a‖ ≤ r) := by
  constructor
  · rintro ⟨ha_nn, ha_norm⟩
    refine ⟨ha_norm, ?_⟩
    have hicc : a ∈ Set.Icc 0 (algebraMap ℝ M r) :=
      (CStarAlgebra.mem_Icc_algebraMap_iff_norm_le hr).mpr ⟨ha_nn, ha_norm⟩
    have hdiff_icc : algebraMap ℝ M r - a ∈ Set.Icc 0 (algebraMap ℝ M r) :=
      ⟨sub_nonneg.mpr hicc.2, sub_le_self _ hicc.1⟩
    exact ((CStarAlgebra.mem_Icc_algebraMap_iff_norm_le hr).mp hdiff_icc).2
  · rintro ⟨ha_norm, hdiff_norm⟩
    refine ⟨?_, ha_norm⟩
    have hdiff_sa : IsSelfAdjoint (algebraMap ℝ M r - a) :=
      (isSelfAdjoint_algebraMap_real r).sub ha
    have h1 : algebraMap ℝ M r - a ≤ algebraMap ℝ M ‖algebraMap ℝ M r - a‖ :=
      hdiff_sa.le_algebraMap_norm_self
    set c : ℝ := ‖algebraMap ℝ M r - a‖
    have hc : c ≤ r := hdiff_norm
    have h2 : algebraMap ℝ M c ≤ algebraMap ℝ M r := by
      rw [← sub_nonneg, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_smul]
      exact smul_nonneg (sub_nonneg.mpr hc) zero_le_one
    have h3 : algebraMap ℝ M r - a ≤ algebraMap ℝ M r := h1.trans h2
    rwa [sub_le_self_iff] at h3

private lemma isClosed_weakDual_nonneg_cone [Nontrivial M] [CompleteSpace E]
    (hW : WStarPredual M E) :
    IsClosed {g : WeakDual ℝ hW.selfAdjointSubmodule |
      0 ≤ ((toRealDualEquiv hW).symm (WeakDual.toStrongDual g) : M)} := by
  have : CompleteSpace hW.selfAdjointSubmodule :=
    (isClosed_selfAdjointSubmodule hW).completeSpace_coe
  let K : Set (WeakDual ℝ hW.selfAdjointSubmodule) :=
    {g | 0 ≤ ((toRealDualEquiv hW).symm (WeakDual.toStrongDual g) : M)}
  have hK_conv : Convex ℝ K := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb _
    change 0 ≤ ((toRealDualEquiv hW).symm (WeakDual.toStrongDual (a • g₁ + b • g₂)) : M)
    have hlin : (WeakDual.toStrongDual (a • g₁ + b • g₂)) =
        a • WeakDual.toStrongDual g₁ + b • WeakDual.toStrongDual g₂ := by
      ext ψ
      rfl
    rw [hlin, map_add, map_smul, map_smul]
    exact add_nonneg (smul_nonneg ha hg₁) (smul_nonneg hb hg₂)
  rw [hK_conv.isClosed_iff_forall_isClosed_inter_closedBall]
  intro r
  by_cases hr : r < 0
  · have hemp : K ∩ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r = ∅ := by
      ext g
      simp only [mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right,
        mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      exact hr.trans_le (norm_nonneg _)
    rw [hemp]
    exact isClosed_empty
  · have hr_nn : 0 ≤ r := not_lt.mp hr
    let g₀ : StrongDual ℝ hW.selfAdjointSubmodule :=
      toRealDualEquiv hW ⟨algebraMap ℝ M r, isSelfAdjoint_algebraMap_real r⟩
    have heq : K ∩ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r =
        WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r ∩
          {g : WeakDual ℝ hW.selfAdjointSubmodule |
            ‖WeakDual.toStrongDual g + (-g₀)‖ ≤ r} := by
      ext g
      simp only [K, mem_inter_iff, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall,
        dist_zero_right]
      let a := (toRealDualEquiv hW).symm (WeakDual.toStrongDual g)
      have ha_norm : ‖(a : M)‖ = ‖WeakDual.toStrongDual g‖ :=
        (toRealDualEquiv hW).symm.norm_map _
      have hdiff_norm : ‖WeakDual.toStrongDual g + (-g₀)‖ = ‖algebraMap ℝ M r - (a : M)‖ := by
        have h1 : WeakDual.toStrongDual g + (-g₀) =
            -(toRealDualEquiv hW
              (⟨algebraMap ℝ M r, isSelfAdjoint_algebraMap_real r⟩ - a)) := by
          rw [map_sub, (toRealDualEquiv hW).apply_symm_apply]
          abel
        rw [h1, norm_neg, (toRealDualEquiv hW).norm_map]
        rfl
      rw [hdiff_norm, ← ha_norm]
      have hiff := nonneg_and_norm_le_iff a.2 hr_nn
      tauto
    rw [heq]
    exact (WeakDual.isCompact_closedBall (𝕜 := ℝ) 0 r).isClosed.inter
      (isClosed_weakDual_ball_shift (-g₀) r)

private lemma norm_le_one_of_forall_nonneg_abs_re_le_one [Nontrivial M] [CompleteSpace E]
    (hW : WStarPredual M E) (h : selfAdjoint M)
    (hle : ∀ φ : E, 0 ≤ φ → ‖φ‖ ≤ 1 → |(hW.toDualEquiv (h : M) φ).re| ≤ 1) :
    ‖(h : M)‖ ≤ 1 := by
  have hone_sub (h' : selfAdjoint M)
      (hle' : ∀ φ : E, 0 ≤ φ → ‖φ‖ ≤ 1 → |(hW.toDualEquiv (h' : M) φ).re| ≤ 1) :
      (h' : M) ≤ 1 := by
    rw [← sub_nonneg]
    by_contra hnot
    let K : Set (WeakDual ℝ hW.selfAdjointSubmodule) :=
      {g | 0 ≤ ((toRealDualEquiv hW).symm (WeakDual.toStrongDual g) : M)}
    have hK_conv : Convex ℝ K := by
      intro g₁ hg₁ g₂ hg₂ a b ha hb _
      change 0 ≤ ((toRealDualEquiv hW).symm (WeakDual.toStrongDual (a • g₁ + b • g₂)) : M)
      have hlin : WeakDual.toStrongDual (a • g₁ + b • g₂) =
          a • WeakDual.toStrongDual g₁ + b • WeakDual.toStrongDual g₂ := by
        ext ψ
        rfl
      rw [hlin, map_add, map_smul, map_smul]
      exact add_nonneg (smul_nonneg ha hg₁) (smul_nonneg hb hg₂)
    have hK_closed : IsClosed K := isClosed_weakDual_nonneg_cone hW
    let target : selfAdjoint M := ⟨1 - (h' : M), (by simp : IsSelfAdjoint (1 : M)).sub h'.2⟩
    let g₀ : WeakDual ℝ hW.selfAdjointSubmodule :=
      StrongDual.toWeakDual (toRealDualEquiv hW target)
    have hg₀_not : g₀ ∉ K := by
      change ¬ (0 ≤ ((toRealDualEquiv hW).symm (toRealDualEquiv hW target) : M))
      rw [(toRealDualEquiv hW).symm_apply_apply]
      exact hnot
    obtain ⟨L, u, hL_lt, hL_gt⟩ :=
      geometric_hahn_banach_point_closed hK_conv hK_closed hg₀_not
    obtain ⟨ψ, hψ⟩ := WeakDual.exists_forall_apply_eq_apply L
    have h0_mem : (0 : WeakDual ℝ hW.selfAdjointSubmodule) ∈ K := by
      change 0 ≤ ((toRealDualEquiv hW).symm (0 : StrongDual ℝ hW.selfAdjointSubmodule) : M)
      simp
    have hu_neg : u < 0 := by
      have h0 := hL_gt 0 h0_mem
      simpa [map_zero] using h0
    have hψ_nonneg : 0 ≤ (ψ : E) := by
      rw [hW.nonneg_iff]
      intro a ha
      have hre_nonneg : 0 ≤ (hW.toDualEquiv a (ψ : E)).re := by
        let g : WeakDual ℝ hW.selfAdjointSubmodule :=
          StrongDual.toWeakDual (toRealDualEquiv hW ⟨a, ha.isSelfAdjoint⟩)
        have hg_mem : g ∈ K := by
          change 0 ≤ ((toRealDualEquiv hW).symm (toRealDualEquiv hW ⟨a, ha.isSelfAdjoint⟩) : M)
          simpa using ha
        by_contra hneg
        have hlt : (hW.toDualEquiv a (ψ : E)).re < 0 := not_le.mp hneg
        have hgv : g ψ = (hW.toDualEquiv a (ψ : E)).re := by
          change (toRealDualEquiv hW ⟨a, ha.isSelfAdjoint⟩) ψ = _
          rfl
        let t : ℝ := (|u| + 1) / (-(g ψ))
        have hgp : 0 < -(g ψ) := by
          rw [hgv]
          linarith
        have ht_pos : 0 < t := div_pos (by positivity) hgp
        have hK_smul : ∀ {c : ℝ} {f : WeakDual ℝ hW.selfAdjointSubmodule},
            0 ≤ c → f ∈ K → c • f ∈ K := by
          intro c f hc hf
          change 0 ≤ ((toRealDualEquiv hW).symm (WeakDual.toStrongDual (c • f)) : M)
          have hlin : WeakDual.toStrongDual (c • f) = c • WeakDual.toStrongDual f := by
            ext x
            rfl
          rw [hlin, map_smul]
          exact smul_nonneg hc hf
        have htg_mem : t • g ∈ K := hK_smul ht_pos.le hg_mem
        have h1 := hL_gt (t • g) htg_mem
        rw [hψ (t • g)] at h1
        have htgv : (t • g) ψ = t * g ψ := by
          change t • g ψ = t * g ψ
          rw [smul_eq_mul]
        rw [htgv] at h1
        have hcalc : t * g ψ = -(|u| + 1) := by
          dsimp only [t]
          calc ((|u| + 1) / (-(g ψ))) * g ψ
              = -(((|u| + 1) / (-(g ψ))) * (-(g ψ))) := by ring
            _ = -(|u| + 1) := by rw [div_mul_cancel₀ _ hgp.ne']
        linarith [neg_abs_le u]
      have him_zero : (hW.toDualEquiv a (ψ : E)).im = 0 := ψ.2 a ha.isSelfAdjoint
      exact Complex.nonneg_iff.mpr ⟨hre_nonneg, him_zero.symm⟩
    have hg₀_neg : g₀ ψ < 0 := by
      have h1 := hL_lt
      rw [hψ g₀] at h1
      exact h1.trans hu_neg
    have hψ_ne : (ψ : E) ≠ 0 := by
      intro h0
      rw [show ψ = 0 from Subtype.ext h0, map_zero] at hg₀_neg
      exact lt_irrefl _ hg₀_neg
    let φ : E := ‖(ψ : E)‖⁻¹ • (ψ : E)
    have hφ_pos : 0 ≤ φ := wstar_smul_nonneg hW (inv_nonneg.mpr (norm_nonneg _)) hψ_nonneg
    have hφ_norm : ‖φ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ_ne)]
    have hφ_neg : (hW.toDualEquiv (1 - (h' : M)) φ).re < 0 := by
      change (hW.toDualEquiv (1 - (h' : M)) (‖(ψ : E)‖⁻¹ • (ψ : E))).re < 0
      rw [(hW.toDualEquiv _).map_smul_of_tower, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hψ_ne)) hg₀_neg
    have h1_val : (hW.toDualEquiv 1 φ).re = ‖φ‖ := (hW.norm_eq_re_toDualEquiv_one hφ_pos).symm
    have hnorm_one : ‖φ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ_ne)]
    rw [map_sub, sub_apply, Complex.sub_re, h1_val, hnorm_one] at hφ_neg
    linarith [(abs_le.mp (hle' φ hφ_pos hφ_norm)).2]
  have hle_1 : (h : M) ≤ 1 := hone_sub h hle
  have hneg_le_1 : ((-h : selfAdjoint M) : M) ≤ 1 :=
    hone_sub (-h) fun φ hφ hn ↦ by
      simpa [map_neg, abs_neg] using hle φ hφ hn
  have hone_le : (-1 : M) ≤ (h : M) := by
    change -(h : M) ≤ 1 at hneg_le_1
    rwa [neg_le] at hneg_le_1
  have hnorm_bound := h.2.norm_le_max_of_le_of_le hone_le hle_1
  simpa [norm_neg, norm_one] using hnorm_bound

/-! ### Density and geometric series in $E_h$ -/

private lemma nonneg_mem_selfAdjointSubmodule (hW : WStarPredual M E) {φ : E} (hφ : 0 ≤ φ) :
    φ ∈ hW.selfAdjointSubmodule := by
  intro a ha
  have hnn : 0 ≤ a + algebraMap ℝ M ‖a‖ := by
    rw [← sub_neg_eq_add]
    exact sub_nonneg.mpr ha.neg_algebraMap_norm_le_self
  have h1 : (hW.toDualEquiv (a + algebraMap ℝ M ‖a‖) φ).im = 0 :=
    (Complex.nonneg_iff.mp ((hW.nonneg_iff φ).mp hφ _ hnn)).2.symm
  have h2 : hW.toDualEquiv (algebraMap ℝ M ‖a‖) φ = ((‖a‖ * ‖φ‖ : ℝ) : ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← hW.ofReal_norm_eq_toDualEquiv_one hφ, ← Complex.ofReal_mul]
  rw [map_add, add_apply, h2, Complex.add_im, Complex.ofReal_im, add_zero] at h1
  exact h1

private lemma closedBall_subset_closure_unitDiffCone [Nontrivial M] [CompleteSpace E]
    (hW : WStarPredual M E) :
    Metric.closedBall (0 : hW.selfAdjointSubmodule) 1 ⊆
      closure {x : hW.selfAdjointSubmodule |
        ∃ p q : hW.selfAdjointSubmodule,
          0 ≤ (p : E) ∧ 0 ≤ (q : E) ∧ ‖(p : E)‖ + ‖(q : E)‖ ≤ 1 ∧ x = p - q} := by
  let C : Set hW.selfAdjointSubmodule :=
    {x | ∃ p q : hW.selfAdjointSubmodule,
      0 ≤ (p : E) ∧ 0 ≤ (q : E) ∧ ‖(p : E)‖ + ‖(q : E)‖ ≤ 1 ∧ x = p - q}
  have hC_conv : Convex ℝ C := by
    rintro x₁ ⟨p₁, q₁, hp₁, hq₁, hnorm₁, rfl⟩ x₂ ⟨p₂, q₂, hp₂, hq₂, hnorm₂, rfl⟩ a b ha hb hab
    refine ⟨a • p₁ + b • p₂, a • q₁ + b • q₂,
      wstar_add_nonneg hW (wstar_smul_nonneg hW ha hp₁) (wstar_smul_nonneg hW hb hp₂),
      wstar_add_nonneg hW (wstar_smul_nonneg hW ha hq₁) (wstar_smul_nonneg hW hb hq₂), ?_, ?_⟩
    · calc ‖((a • p₁ + b • p₂ : hW.selfAdjointSubmodule) : E)‖ +
            ‖((a • q₁ + b • q₂ : hW.selfAdjointSubmodule) : E)‖
          ≤ (‖a • (p₁ : E)‖ + ‖b • (p₂ : E)‖) + (‖a • (q₁ : E)‖ + ‖b • (q₂ : E)‖) :=
            add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ = a * (‖(p₁ : E)‖ + ‖(q₁ : E)‖) + b * (‖(p₂ : E)‖ + ‖(q₂ : E)‖) := by
            simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
            ring
        _ ≤ a * 1 + b * 1 := by gcongr
        _ = 1 := by linarith
    · simp only [smul_sub]
      abel
  have h0_mem : (0 : hW.selfAdjointSubmodule) ∈ C :=
    ⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩
  intro x hx
  by_contra hx_not
  obtain ⟨f₀, u₀, hfx_lt, hfy_gt⟩ :=
    geometric_hahn_banach_point_closed hC_conv.closure isClosed_closure hx_not
  let f : StrongDual ℝ hW.selfAdjointSubmodule := -f₀
  let u : ℝ := -u₀
  have hfy_lt : ∀ y ∈ closure C, f y < u := fun y hy ↦ by
    change -f₀ y < -u₀
    exact neg_lt_neg (hfy_gt y hy)
  have hfx_gt : u < f x := by
    change -u₀ < -f₀ x
    exact neg_lt_neg hfx_lt
  have hu_pos : 0 < u := by
    have h := hfy_lt 0 (subset_closure h0_mem)
    simpa [map_zero] using h
  let f₁ : StrongDual ℝ hW.selfAdjointSubmodule := u⁻¹ • f
  have hf₁_lt : ∀ y ∈ C, f₁ y < 1 := by
    intro y hy
    change u⁻¹ * f y < 1
    rw [← div_eq_inv_mul, div_lt_one hu_pos]
    exact hfy_lt y (subset_closure hy)
  have hf₁_gt : 1 < f₁ x := by
    change 1 < u⁻¹ * f x
    rw [← div_eq_inv_mul, one_lt_div hu_pos]
    exact hfx_gt
  let h : selfAdjoint M := (toRealDualEquiv hW).symm f₁
  have hh_norm : ‖(h : M)‖ ≤ 1 := by
    refine norm_le_one_of_forall_nonneg_abs_re_le_one hW h fun φ hφ hφ_norm ↦ ?_
    let ψ : hW.selfAdjointSubmodule := ⟨φ, nonneg_mem_selfAdjointSubmodule hW hφ⟩
    have hψ_mem : ψ ∈ C := ⟨ψ, 0, hφ, le_rfl, by simpa using hφ_norm, by simp⟩
    have hneg_mem : -ψ ∈ C := ⟨0, ψ, le_rfl, hφ, by simpa using hφ_norm, by simp⟩
    have hf₁_eq : (hW.toDualEquiv (h : M) φ).re = f₁ ψ := by
      have hf := congrArg (fun l : StrongDual ℝ hW.selfAdjointSubmodule ↦ l ψ)
        ((toRealDualEquiv hW).apply_symm_apply f₁)
      exact hf
    rw [hf₁_eq, abs_le]
    refine ⟨?_, (hf₁_lt ψ hψ_mem).le⟩
    have hneg := (hf₁_lt (-ψ) hneg_mem).le
    rw [map_neg] at hneg
    linarith
  have hf₁_norm : ‖f₁‖ ≤ 1 := by
    have hnorm_eq : ‖f₁‖ = ‖(h : M)‖ := by
      rw [← (toRealDualEquiv hW).symm.norm_map]
      rfl
    rwa [hnorm_eq]
  have hfx_le : f₁ x ≤ 1 := by
    calc f₁ x ≤ |f₁ x| := le_abs_self _
      _ ≤ ‖f₁‖ * ‖x‖ := f₁.le_opNorm x
      _ ≤ 1 * 1 := mul_le_mul hf₁_norm (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
          (norm_nonneg x) zero_le_one
      _ = 1 := mul_one _
  exact hf₁_gt.not_ge hfx_le

private lemma exists_sub_nonneg_of_mem_selfAdjointSubmodule [Nontrivial M] [CompleteSpace E]
    (hW : WStarPredual M E) (ψ : hW.selfAdjointSubmodule) :
    ∃ ψ_pos ψ_neg : E, 0 ≤ ψ_pos ∧ 0 ≤ ψ_neg ∧ ‖ψ_pos‖ + ‖ψ_neg‖ ≤ 2 * ‖(ψ : E)‖ ∧
      (ψ : E) = ψ_pos - ψ_neg := by
  by_cases hψ0 : ψ = 0
  · refine ⟨0, 0, le_rfl, le_rfl, by simp, by simp [hψ0]⟩
  · have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
    let C : Set hW.selfAdjointSubmodule :=
      {x | ∃ p q : hW.selfAdjointSubmodule,
        0 ≤ (p : E) ∧ 0 ≤ (q : E) ∧ ‖(p : E)‖ + ‖(q : E)‖ ≤ 1 ∧ x = p - q}
    have happrox : ∀ (y : hW.selfAdjointSubmodule) (δ : ℝ), 0 < δ → ‖y‖ ≤ δ →
        ∃ p q : hW.selfAdjointSubmodule,
          0 ≤ (p : E) ∧ 0 ≤ (q : E) ∧ ‖(p : E)‖ + ‖(q : E)‖ ≤ δ ∧
            ‖y - (p - q)‖ ≤ (2 : ℝ)⁻¹ * δ := by
      intro y δ hδ hy
      have hy_ball : δ⁻¹ • y ∈ Metric.closedBall (0 : hW.selfAdjointSubmodule) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
        exact (inv_mul_le_iff₀ hδ).mpr (by simpa using hy)
      have hy_clos : δ⁻¹ • y ∈ closure C := closedBall_subset_closure_unitDiffCone hW hy_ball
      rw [Metric.mem_closure_iff] at hy_clos
      obtain ⟨c, ⟨p₀, q₀, hp₀, hq₀, hnorm₀, rfl⟩, hc_dist⟩ := hy_clos (2 : ℝ)⁻¹ (by norm_num)
      refine ⟨δ • p₀, δ • q₀, wstar_smul_nonneg hW hδ.le hp₀, wstar_smul_nonneg hW hδ.le hq₀,
        ?_, ?_⟩
      · calc ‖((δ • p₀ : hW.selfAdjointSubmodule) : E)‖ +
              ‖((δ • q₀ : hW.selfAdjointSubmodule) : E)‖
            = δ * (‖(p₀ : E)‖ + ‖(q₀ : E)‖) := by
              simp only [Submodule.coe_smul, norm_smul, Real.norm_of_nonneg hδ.le]
              ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hnorm₀ hδ.le
          _ = δ := mul_one δ
      · have hdiff : y - (δ • p₀ - δ • q₀) = δ • (δ⁻¹ • y - (p₀ - q₀)) := by
          rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
        rw [hdiff, norm_smul, Real.norm_of_nonneg hδ.le]
        rw [dist_eq_norm] at hc_dist
        exact (mul_le_mul_of_nonneg_left hc_dist.le hδ.le).trans_eq (mul_comm _ _)
    let step (n : ℕ) (r : hW.selfAdjointSubmodule) :
        Σ' (p q : hW.selfAdjointSubmodule),
          0 ≤ (p : E) ∧ 0 ≤ (q : E) ∧
            (‖r‖ ≤ (2 : ℝ)⁻¹ ^ n * ‖ψ‖ →
              ‖(p : E)‖ + ‖(q : E)‖ ≤ (2 : ℝ)⁻¹ ^ n * ‖ψ‖ ∧
                ‖r - (p - q)‖ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * ‖ψ‖) :=
      if h : ‖r‖ ≤ (2 : ℝ)⁻¹ ^ n * ‖ψ‖ then
        let ex := happrox r ((2 : ℝ)⁻¹ ^ n * ‖ψ‖) (by positivity) h
        ⟨ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.1,
          ex.choose_spec.choose_spec.2.1, fun _ ↦
            ⟨ex.choose_spec.choose_spec.2.2.1, by
              rw [pow_succ', mul_assoc]
              exact ex.choose_spec.choose_spec.2.2.2⟩⟩
      else ⟨0, 0, le_rfl, le_rfl, fun h' ↦ False.elim (h h')⟩
    let State (n : ℕ) :=
      { t : hW.selfAdjointSubmodule × hW.selfAdjointSubmodule × hW.selfAdjointSubmodule //
        0 ≤ (t.2.1 : E) ∧ 0 ≤ (t.2.2 : E) ∧ ‖t.1‖ ≤ (2 : ℝ)⁻¹ ^ n * ‖ψ‖ }
    let seq : (n : ℕ) → State n :=
      Nat.rec
        ⟨(ψ, 0, 0), le_rfl, le_rfl, by simp⟩
        fun n prev ↦
          let s := step n prev.1.1
          let hprev := s.2.2.2.2 prev.2.2.2
          ⟨(prev.1.1 - (s.1 - s.2.1), s.1, s.2.1), s.2.2.1, s.2.2.2.1, hprev.2⟩
    let rSeq (n : ℕ) : hW.selfAdjointSubmodule := (seq n).1.1
    let pSeq (n : ℕ) : hW.selfAdjointSubmodule := (seq (n + 1)).1.2.1
    let qSeq (n : ℕ) : hW.selfAdjointSubmodule := (seq (n + 1)).1.2.2
    have hp_pos (n : ℕ) : 0 ≤ (pSeq n : E) := (seq (n + 1)).2.1
    have hq_pos (n : ℕ) : 0 ≤ (qSeq n : E) := (seq (n + 1)).2.2.1
    have hr_norm (n : ℕ) : ‖rSeq n‖ ≤ (2 : ℝ)⁻¹ ^ n * ‖ψ‖ := (seq n).2.2.2
    have hpq_norm (n : ℕ) : ‖(pSeq n : E)‖ + ‖(qSeq n : E)‖ ≤ (2 : ℝ)⁻¹ ^ n * ‖ψ‖ := by
      have hspec := (step n (seq n).1.1).2.2.2.2 (seq n).2.2.2
      exact hspec.1
    have hr_succ (n : ℕ) : rSeq (n + 1) = rSeq n - (pSeq n - qSeq n) := rfl
    have hsum_pq : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * ‖ψ‖) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖ψ‖
    have hsum_p_norm : Summable (fun n : ℕ ↦ ‖(pSeq n : E)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ (le_add_of_nonneg_right (norm_nonneg (qSeq n : E))).trans (hpq_norm n)) hsum_pq
    have hsum_q_norm : Summable (fun n : ℕ ↦ ‖(qSeq n : E)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ (le_add_of_nonneg_left (norm_nonneg (pSeq n : E))).trans (hpq_norm n)) hsum_pq
    have hsum_p : Summable (fun n : ℕ ↦ (pSeq n : E)) := hsum_p_norm.of_norm
    have hsum_q : Summable (fun n : ℕ ↦ (qSeq n : E)) := hsum_q_norm.of_norm
    let ψ_pos : E := ∑' n : ℕ, (pSeq n : E)
    let ψ_neg : E := ∑' n : ℕ, (qSeq n : E)
    have hψ_pos_nn : 0 ≤ ψ_pos := by
      refine (wstar_isClosed_nonneg hW).mem_of_tendsto hsum_p.hasSum.tendsto_sum_nat ?_
      refine Eventually.of_forall fun N ↦ ?_
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        exact wstar_add_nonneg hW ih (hp_pos k)
    have hψ_neg_nn : 0 ≤ ψ_neg := by
      refine (wstar_isClosed_nonneg hW).mem_of_tendsto hsum_q.hasSum.tendsto_sum_nat ?_
      refine Eventually.of_forall fun N ↦ ?_
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        exact wstar_add_nonneg hW ih (hq_pos k)
    have hnorm_sum : ‖ψ_pos‖ + ‖ψ_neg‖ ≤ 2 * ‖(ψ : E)‖ := by
      have hp_le : ‖ψ_pos‖ ≤ ∑' n : ℕ, ‖(pSeq n : E)‖ :=
        norm_tsum_le_tsum_norm hsum_p_norm
      have hq_le : ‖ψ_neg‖ ≤ ∑' n : ℕ, ‖(qSeq n : E)‖ :=
        norm_tsum_le_tsum_norm hsum_q_norm
      calc ‖ψ_pos‖ + ‖ψ_neg‖
          ≤ (∑' n : ℕ, ‖(pSeq n : E)‖) + (∑' n : ℕ, ‖(qSeq n : E)‖) := add_le_add hp_le hq_le
        _ = ∑' n : ℕ, (‖(pSeq n : E)‖ + ‖(qSeq n : E)‖) :=
            (hsum_p_norm.tsum_add hsum_q_norm).symm
        _ ≤ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * ‖ψ‖ :=
            (hsum_p_norm.add hsum_q_norm).tsum_le_tsum hpq_norm hsum_pq
        _ = (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) * ‖ψ‖ := tsum_mul_right
        _ = 2 * ‖(ψ : E)‖ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            norm_num
    have hdiff_eq : (ψ : E) = ψ_pos - ψ_neg := by
      have hteles (N : ℕ) :
          (∑ n ∈ Finset.range N, ((pSeq n : E) - (qSeq n : E))) =
            (ψ : E) - (rSeq N : E) := by
        induction N with
        | zero =>
          have h0 : rSeq 0 = ψ := rfl
          simp [h0]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have hstep : (rSeq (k + 1) : E) = (rSeq k : E) - ((pSeq k : E) - (qSeq k : E)) := by
            exact congrArg Subtype.val (hr_succ k)
          rw [hstep]
          abel
      have hr_tend : Tendsto (fun N : ℕ ↦ (rSeq N : E)) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine squeeze_zero (fun _ ↦ norm_nonneg _) hr_norm ?_
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
          (by norm_num) (by norm_num)).mul_const ‖ψ‖
      have hlim1 : Tendsto (fun N : ℕ ↦ (ψ : E) - (rSeq N : E)) atTop (𝓝 (ψ : E)) := by
        simpa using tendsto_const_nhds.sub hr_tend
      have hlim2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((pSeq n : E) - (qSeq n : E)))
          atTop (𝓝 (ψ_pos - ψ_neg)) := by
        have heq_sum : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((pSeq n : E) - (qSeq n : E))) =
            fun N : ℕ ↦ (∑ n ∈ Finset.range N, (pSeq n : E)) -
              (∑ n ∈ Finset.range N, (qSeq n : E)) := by
          ext N
          exact Finset.sum_sub_distrib _ _
        rw [heq_sum]
        exact hsum_p.hasSum.tendsto_sum_nat.sub hsum_q.hasSum.tendsto_sum_nat
      have hlim1' : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((pSeq n : E) - (qSeq n : E)))
          atTop (𝓝 (ψ : E)) := by
        simpa only [hteles] using hlim1
      exact tendsto_nhds_unique hlim1' hlim2
    exact ⟨ψ_pos, ψ_neg, hψ_pos_nn, hψ_neg_nn, hnorm_sum, hdiff_eq⟩

end WStarPredualJordan

/-- **Sakai's four-positive decomposition for abstract $W^*$-preduals** (`ams-sec3.tex:14,334-340`):
every Banach space $E$ admitting a `WStarPredual M E` structure (with $M \simeq_{\mathrm{li}} E^*$
and matching positive cones) automatically satisfies `IsJordanOrderedSpace E`. -/
theorem WStarPredual.toIsJordanOrderedSpace
    {M E : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E] [CompleteSpace E]
    (hW : WStarPredual M E) : IsJordanOrderedSpace E where
  isClosed_nonneg := wstar_isClosed_nonneg hW
  add_nonneg hx hy := wstar_add_nonneg hW hx hy
  smul_nonneg hc hx := wstar_smul_nonneg hW hc hx
  exists_bound_sum_four_nonneg := by
    rcases subsingleton_or_nontrivial M with _ | _
    · have hsub_dual : Subsingleton (StrongDual ℂ E) :=
        ⟨fun f g ↦ by
          obtain ⟨a, rfl⟩ := hW.toDualEquiv.surjective f
          obtain ⟨b, rfl⟩ := hW.toDualEquiv.surjective g
          rw [Subsingleton.elim a b]⟩
      have hsub_E : Subsingleton E :=
        ⟨fun x y ↦ by
          rw [← sub_eq_zero, ← norm_le_zero_iff]
          exact NormedSpace.norm_le_dual_bound ℂ (x - y) le_rfl fun f ↦ by
            rw [Subsingleton.elim f 0]
            simp⟩
      refine ⟨0, le_rfl, fun x ↦ ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ by simp, ?_⟩⟩
      rw [Subsingleton.elim x 0]
      simp
    · refine ⟨2, by norm_num, fun φ ↦ ?_⟩
      obtain ⟨φ_re, φ_im, hre_norm, him_norm, hφ_eq⟩ := exists_re_im_selfAdjoint hW φ
      obtain ⟨φ₀, φ₂, hφ₀_pos, hφ₂_pos, hnorm_02, hre_eq⟩ :=
        exists_sub_nonneg_of_mem_selfAdjointSubmodule hW φ_re
      obtain ⟨φ₁, φ₃, hφ₁_pos, hφ₃_pos, hnorm_13, him_eq⟩ :=
        exists_sub_nonneg_of_mem_selfAdjointSubmodule hW φ_im
      refine ⟨![φ₀, φ₁, φ₂, φ₃], ?_, ?_, ?_⟩
      · intro j
        fin_cases j <;> assumption
      · intro j
        have h0_nn : 0 ≤ ‖φ₀‖ := norm_nonneg _
        have h1_nn : 0 ≤ ‖φ₁‖ := norm_nonneg _
        have h2_nn : 0 ≤ ‖φ₂‖ := norm_nonneg _
        have h3_nn : 0 ≤ ‖φ₃‖ := norm_nonneg _
        fin_cases j
        · dsimp; linarith
        · dsimp; linarith
        · dsimp; linarith
        · dsimp; linarith
      · simp only [Fin.sum_univ_four, Fin.coe_ofNat_eq_mod, Matrix.cons_val, Nat.reduceMod,
          pow_zero, pow_one, one_smul, Complex.I_sq, Complex.I_pow_three, neg_smul]
        calc φ = (φ_re : E) + Complex.I • (φ_im : E) := hφ_eq
          _ = (φ₀ - φ₂) + Complex.I • (φ₁ - φ₃) := by rw [hre_eq, him_eq]
          _ = φ₀ + Complex.I • φ₁ + -φ₂ + -(Complex.I • φ₃) := by rw [smul_sub]; abel
  exists_sum_four_dual_nonneg Φ := by
    obtain ⟨a_j, ha_pos, ha_norm, ha_eq⟩ :=
      CStarAlgebra.exists_sum_four_nonneg (hW.toDualEquiv.symm Φ)
    refine ⟨fun j ↦ hW.toDualEquiv (a_j j), fun j ↦ hW.isPositiveFunctional_toDualEquiv (ha_pos j),
      fun j ↦ ?_, ?_⟩
    · rw [hW.toDualEquiv.norm_map]
      exact (ha_norm j).trans_eq (hW.toDualEquiv.symm.norm_map Φ)
    · have hmap := congrArg hW.toDualEquiv ha_eq
      rw [hW.toDualEquiv.apply_symm_apply, map_sum] at hmap
      simpa only [map_smul] using hmap

end Papers.arxiv_2601_05025
