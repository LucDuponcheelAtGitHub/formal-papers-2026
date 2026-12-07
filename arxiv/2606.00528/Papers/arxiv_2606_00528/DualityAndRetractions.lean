module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markjoe O. Uba, "Perturbation-resilient
   inertial Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings",
   arXiv:2606.00528, https://arxiv.org/abs/2606.00528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00528.Defs
public import PaperLib.Analysis.NormedSpace.UniformSmoothness

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Duality Mapping, Consistency of $\phi$, and Sunny Generalized Nonexpansive Retractions

This module formalizes Section 2 (`\section{Preliminaries}`) of Markjoe O. Uba's
*Perturbation-resilient inertial Krasnosel'skii-type hybrid retractions for generalized
nonexpansive mappings* (`arXiv:2606.00528v3`), together with the uniform continuity of the
normalized duality map on bounded subsets of uniformly smooth Banach spaces used in Section 3.

## Main declarations

- `dualityMap_bijective`, `dualityMapInv`: Alber's bijectivity theorem for the normalized duality
  mapping $J : \mathfrak{E} \to \mathfrak{E}^*$ on smooth, strictly convex, reflexive real normed
  spaces, together with its inverse $J^{-1}$ and `@[simp]` inversion identities.
- `uniformContinuousOn_dualityMap_closedBall`, `continuous_dualityMap_of_isUniformlySmooth`:
  uniform continuity of $J$ on bounded balls (and global continuity) under
  `NormedSpace.IsUniformlySmooth`.
- `tendsto_norm_sub_zero_of_tendsto_phi`: Kamimura–Takahashi's
  consistency lemma in smooth uniformly convex spaces: if at least one of $\{x_n\}, \{y_n\}$ is
  bounded and $\phi(x_n, y_n) \to 0$, then $\|x_n - y_n\| \to 0$.
- `retraction_variational_ineq`, `retraction_pythagorean`, `retraction_uniqueMin`,
  `retraction_pythagorean_and_uniqueMin`, `eq_phiProj_of_isSunnyGenNonexpRetractionOnto`:
  variational
  characterization, Pythagorean inequality, and unique $\phi$-minimization for sunny generalized
  nonexpansive retractions.
- `isSunnyGenNonexpRetract_iff_isClosed_convex_image_dualityMap`: Kohsaka–Takahashi's
  characterization showing that a
  nonempty subset $D \subset \mathfrak{E}$ is a sunny generalized nonexpansive retract iff $JD$ is
  closed and convex in $\mathfrak{E}^*$.
- `fixedPoints_isClosed_and_image_convex_of_isGenNonexpansive`,
  `isSunnyGenNonexpRetract_commonFixedPoints`: Ibaraki–Takahashi's
  closedness and dual convexity of $\mathrm{Fix}(T)$ for generalized nonexpansive mappings,
  and sunny generalized nonexpansive retract property of common fixed-point sets $F(\Gamma)$.

## Source correspondence

- `Inertial_Bregman-Fejer__Arxiv_v2.tex` (`arXiv:2606.00528v3`):
  Section 2 and Section 3 (bounded-ball continuity of $J$).

## Formalization Notes

None. As documented in `Papers/arxiv_2606_00528/Defs.lean`, `IsSunnyGenNonexpRetractionOnto`
formalizes the standard Kohsaka–Takahashi condition $\phi(R_D x, z) \le \phi(x, z)$ for
$z \in D$. Moreover, `retraction_pythagorean_and_uniqueMin` and
`isSunnyGenNonexpRetract_iff_isClosed_convex_image_dualityMap` do not require an explicit
closedness assumption on $D$, as `IsClosed D` follows automatically
(`isClosed_of_isSunnyGenNonexpRetract`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_00528

/-! ### Alber's Bijectivity Theorem and Uniform Continuity of the Duality Map -/

section DualityBijection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace.IsSmoothNorm E] [StrictConvexSpace ℝ E]

/-- **Alber (1996) bijectivity of the duality map**: on a smooth, strictly convex, reflexive real
normed space, `NormedSpace.dualityMap ℝ` is a bijection from `E` onto `StrongDual ℝ E`. -/
theorem dualityMap_bijective
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Function.Bijective (NormedSpace.dualityMap ℝ (E := E)) := by
  refine ⟨fun x y hxy ↦ ?_, fun xStar ↦ ?_⟩
  · apply NormedSpace.dualityMapP_injective (p := 2) (by norm_num)
    simpa only [NormedSpace.dualityMapP_two] using hxy
  · rcases eq_or_ne xStar 0 with rfl | hxStar
    · exact ⟨0, NormedSpace.dualityMap_zero⟩
    · have hx_pos : 0 < ‖xStar‖ := norm_pos_iff.mpr hxStar
      let B : Set E := Metric.closedBall (0 : E) 1
      have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      have hB_weak : TauCeti.IsWeakSeqClosed B :=
        Metric.isClosed_closedBall.isWeakSeqClosed_of_convex (convex_closedBall 0 1)
      have hφ_lsc :
          TauCeti.IsWeakSeqLowerSemicontinuousOn (fun x : E ↦ ((-xStar x : ℝ) : EReal)) B := by
        have h := TauCeti.isWeakSeqLowerSemicontinuous_coe_strongDual (-xStar)
        simpa using h.isWeakSeqLowerSemicontinuousOn B
      obtain ⟨u, huB, humin, -⟩ :=
        TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn hRefl hB_ne hB_weak hφ_lsc
          (Or.inl Metric.isBounded_closedBall)
      have hu_norm_le : ‖u‖ ≤ 1 := by simpa [B] using huB
      have hle_u : ∀ y : E, ‖y‖ ≤ 1 → xStar y ≤ xStar u := by
        intro y hy
        have hmin := isMinOn_iff.mp humin y (by simpa [B] using hy)
        have hmin' : (-xStar u : ℝ) ≤ -xStar y := EReal.coe_le_coe_iff.mp hmin
        linarith
      have hnorm_le_xu : ‖xStar‖ ≤ xStar u := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨y, hy_norm, hy_ge⟩ := StrongDual.exists_norm_le_one_re_ge xStar hε
        have hy_ge' : ‖xStar‖ - ε ≤ xStar y := by simpa using hy_ge
        linarith [hle_u y hy_norm]
      have hxu_le_norm : xStar u ≤ ‖xStar‖ :=
        (Real.le_norm_self _).trans
          ((xStar.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu_norm_le))
      have hxu_eq : xStar u = ‖xStar‖ := le_antisymm hxu_le_norm hnorm_le_xu
      have hu_norm_ge : 1 ≤ ‖u‖ := by
        have hmul : ‖xStar‖ * 1 ≤ ‖xStar‖ * ‖u‖ :=
          (mul_one _).trans_le
            (hxu_eq.symm.trans_le ((Real.le_norm_self _).trans (xStar.le_opNorm u)))
        exact le_of_mul_le_mul_left hmul hx_pos
      have hu_norm : ‖u‖ = 1 := le_antisymm hu_norm_le hu_norm_ge
      let x : E := ‖xStar‖ • u
      have hx_norm : ‖x‖ = ‖xStar‖ := by simp [x, norm_smul, hu_norm]
      have hmem : xStar ∈ TauCeti.dualitySet ℝ x := by
        rw [TauCeti.mem_dualitySet_iff]
        refine ⟨?_, by simpa using hx_norm.symm⟩
        simp only [x, map_smul, smul_eq_mul, hxu_eq, hx_norm, sq, RCLike.ofReal_real_eq_id, id_eq]
      exact ⟨x, (NormedSpace.eq_dualityMap_of_mem_dualitySet hmem).symm⟩

/-- Inverse of `NormedSpace.dualityMap ℝ` on a smooth, strictly convex, reflexive real normed
space. -/
noncomputable def dualityMapInv
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (xStar : StrongDual ℝ E) : E :=
  ((dualityMap_bijective hRefl).2 xStar).choose

/-- Definitional unfolding of `dualityMapInv`. -/
theorem dualityMapInv_def
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (xStar : StrongDual ℝ E) :
    dualityMapInv hRefl xStar = ((dualityMap_bijective hRefl).2 xStar).choose := by
  rfl

/-- Applying `NormedSpace.dualityMap ℝ` to `dualityMapInv hRefl xStar` recovers `xStar`. -/
@[simp, grind =]
theorem dualityMap_dualityMapInv
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (xStar : StrongDual ℝ E) :
    NormedSpace.dualityMap ℝ (dualityMapInv hRefl xStar) = xStar :=
  ((dualityMap_bijective hRefl).2 xStar).choose_spec

/-- Applying `dualityMapInv` to `NormedSpace.dualityMap ℝ x` recovers `x`. -/
@[simp, grind =]
theorem dualityMapInv_dualityMap
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) (x : E) :
    dualityMapInv hRefl (NormedSpace.dualityMap ℝ x) = x :=
  (dualityMap_bijective hRefl).1 (dualityMap_dualityMapInv hRefl _)

/-- The norm of `dualityMapInv hRefl xStar` equals `‖xStar‖`. -/
@[simp]
theorem norm_dualityMapInv
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (xStar : StrongDual ℝ E) :
    ‖dualityMapInv hRefl xStar‖ = ‖xStar‖ := by
  rw [← NormedSpace.norm_dualityMap (𝕜 := ℝ), dualityMap_dualityMapInv]

/-- `dualityMapInv` maps `0` to `0`. -/
@[simp]
theorem dualityMapInv_zero
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    dualityMapInv hRefl (0 : StrongDual ℝ E) = 0 := by
  rw [← NormedSpace.dualityMap_zero (𝕜 := ℝ), dualityMapInv_dualityMap]

/-- Pairing `xStar` with `dualityMapInv hRefl xStar` yields `‖xStar‖ ^ 2`. -/
theorem dualityMapInv_apply_self
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (xStar : StrongDual ℝ E) :
    xStar (dualityMapInv hRefl xStar) = ‖xStar‖ ^ 2 := by
  have h := NormedSpace.dualityMap_apply_self (𝕜 := ℝ) (dualityMapInv hRefl xStar)
  rwa [dualityMap_dualityMapInv, norm_dualityMapInv] at h

end DualityBijection

private lemma abs_half_norm_sq_sub_le {E : Type*} [SeminormedAddCommGroup E] {R : ℝ} {u v : E}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    |‖u‖ ^ 2 / 2 - ‖v‖ ^ 2 / 2| ≤ R * ‖u - v‖ := by
  have h1 : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
  have h2 : 0 ≤ (‖u‖ + ‖v‖) / 2 :=
    div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_two
  have h3 : (‖u‖ + ‖v‖) / 2 ≤ R := by linarith
  have hid : ‖u‖ ^ 2 / 2 - ‖v‖ ^ 2 / 2 = (‖u‖ - ‖v‖) * ((‖u‖ + ‖v‖) / 2) := by ring
  rw [hid, abs_mul, abs_of_nonneg h2]
  exact (mul_le_mul h1 h3 h2 (norm_nonneg _)).trans_eq (mul_comm _ _)

section UniformSmoothContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsUniformlySmooth E]

private lemma half_norm_sq_bregman_nonneg (x h : E) :
    0 ≤ ‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - NormedSpace.dualityMap ℝ x h := by
  have hb := NormedSpace.bregmanDist_nonneg (E := E) (p := 2) (by norm_num) (x + h) x
  simpa only [NormedSpace.bregmanDist_def, NormedSpace.dualityMapP_two, Real.rpow_two,
    add_sub_cancel_left] using hb

private lemma half_norm_sq_bregman_le_symm (x h : E) :
    ‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - NormedSpace.dualityMap ℝ x h ≤
      (‖x + h‖ ^ 2 + ‖x - h‖ ^ 2) / 2 - ‖x‖ ^ 2 := by
  have hb_neg := half_norm_sq_bregman_nonneg x (-h)
  rw [map_neg] at hb_neg
  have h1 : 0 ≤ ‖x - h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 + NormedSpace.dualityMap ℝ x h := by
    simpa [sub_eq_add_neg] using hb_neg
  linarith

private lemma half_norm_sq_bregman_uniform {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ x ∈ Metric.closedBall (0 : E) R, ∀ h : E, ‖h‖ ≤ δ →
        0 ≤ ‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - NormedSpace.dualityMap ℝ x h ∧
          ‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - NormedSpace.dualityMap ℝ x h ≤ ε * ‖h‖ := by
  set η : ℝ := ε / (3 * (2 * R + 1))
  have hη : 0 < η := by positivity
  obtain ⟨τ₀, hτ₀, hmod⟩ := (NormedSpace.isUniformlySmooth_iff E).mp ‹_› η hη
  set δ : ℝ := min 1 (min (ε / 3) (ε / 4 * τ₀ / 2))
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_eps3 : δ ≤ ε / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_tau : δ ≤ ε / 4 * τ₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, hδ_le_one, fun x hx h hh ↦ ⟨half_norm_sq_bregman_nonneg x h, ?_⟩⟩
  refine (half_norm_sq_bregman_le_symm x h).trans ?_
  have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    by_cases hsmall : ‖x‖ ≤ ε / 4
    · have hsq1 : ‖x + h‖ ^ 2 ≤ (‖x‖ + ‖h‖) ^ 2 := by
        nlinarith [norm_add_le x h, norm_nonneg (x + h)]
      have hsq2 : ‖x - h‖ ^ 2 ≤ (‖x‖ + ‖h‖) ^ 2 := by
        nlinarith [norm_sub_le x h, norm_nonneg (x - h)]
      have hcoeff : 2 * ‖x‖ + ‖h‖ ≤ ε := by linarith
      nlinarith [hh_pos]
    · push Not at hsmall
      set r : ℝ := ‖x‖
      have hr_pos : 0 < r := by linarith
      set τ : ℝ := ‖h‖ / r
      have hτ_pos : 0 < τ := div_pos hh_pos hr_pos
      have hτ_lt : τ < τ₀ := by
        rw [div_lt_iff₀ hr_pos]
        have h1 : ‖h‖ ≤ ε / 4 * τ₀ / 2 := hh.trans hδ_le_tau
        nlinarith
      have hmod_le : NormedSpace.modulusOfSmoothness E τ ≤ η * τ := hmod τ hτ_pos hτ_lt
      let u : E := r⁻¹ • x
      let v : E := ‖h‖⁻¹ • h
      have hu : ‖u‖ ≤ 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
      have hv : ‖v‖ ≤ 1 := by
        dsimp [v]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le), inv_mul_cancel₀ hh_pos.ne']
      have hcoef : r * (‖h‖ / r) * ‖h‖⁻¹ = 1 := by field_simp [hr_pos.ne', hh_pos.ne']
      have hadd_eq : x + h = r • (u + τ • v) := by
        dsimp [u, v, τ]
        rw [smul_add, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul,
          hcoef, one_smul]
      have hsub_eq : x - h = r • (u - τ • v) := by
        dsimp [u, v, τ]
        rw [smul_sub, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul,
          hcoef, one_smul]
      have hnorm_add : ‖x + h‖ = r * ‖u + τ • v‖ := by
        rw [hadd_eq, norm_smul, Real.norm_of_nonneg hr_pos.le]
      have hnorm_sub : ‖x - h‖ = r * ‖u - τ • v‖ := by
        rw [hsub_eq, norm_smul, Real.norm_of_nonneg hr_pos.le]
      have havg_sub : (‖x + h‖ + ‖x - h‖) / 2 - r ≤ η * ‖h‖ := by
        have hle := NormedSpace.le_modulusOfSmoothness E (τ := τ) hu hv
        have h1 : (‖x + h‖ + ‖x - h‖) / 2 - r =
            r * ((‖u + τ • v‖ + ‖u - τ • v‖) / 2 - 1) := by
          rw [hnorm_add, hnorm_sub]; ring
        rw [h1]
        calc
          r * ((‖u + τ • v‖ + ‖u - τ • v‖) / 2 - 1) ≤ r * NormedSpace.modulusOfSmoothness E τ :=
            mul_le_mul_of_nonneg_left hle hr_pos.le
          _ ≤ r * (η * τ) := mul_le_mul_of_nonneg_left hmod_le hr_pos.le
          _ = η * ‖h‖ := by dsimp [τ]; field_simp [hr_pos.ne']
      have havg_nonneg : 0 ≤ (‖x + h‖ + ‖x - h‖) / 2 - r := by
        have htri : ‖(x + h) + (x - h)‖ ≤ ‖x + h‖ + ‖x - h‖ := norm_add_le _ _
        have h2x : (x + h) + (x - h) = (2 : ℝ) • x := by rw [two_smul]; abel
        rw [h2x, norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
        linarith
      have havg_add : (‖x + h‖ + ‖x - h‖) / 2 + r ≤ 2 * R + 1 := by
        have hh1 : ‖h‖ ≤ 1 := hh.trans hδ_le_one
        linarith [norm_add_le x h, norm_sub_le x h]
      have hdiff_sq : ((‖x + h‖ - ‖x - h‖) / 2) ^ 2 ≤ (ε / 3) * ‖h‖ := by
        have hdiff_abs : |‖x + h‖ - ‖x - h‖| ≤ 2 * ‖h‖ := by
          have htri := abs_norm_sub_norm_le (x + h) (x - h)
          have heq : (x + h) - (x - h) = (2 : ℝ) • h := by rw [two_smul]; abel
          rwa [heq, norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
        have hhalf_abs : |(‖x + h‖ - ‖x - h‖) / 2| ≤ ‖h‖ := by
          rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
        have hsq : ((‖x + h‖ - ‖x - h‖) / 2) ^ 2 ≤ ‖h‖ ^ 2 := by
          simpa only [sq_abs] using sq_le_sq' (by linarith [(abs_le.mp hhalf_abs).1])
            ((abs_le.mp hhalf_abs).2)
        exact hsq.trans (by nlinarith [hh, hδ_le_eps3, hh_pos])
      have hid : (‖x + h‖ ^ 2 + ‖x - h‖ ^ 2) / 2 - r ^ 2 =
          ((‖x + h‖ + ‖x - h‖) / 2 - r) * ((‖x + h‖ + ‖x - h‖) / 2 + r) +
            ((‖x + h‖ - ‖x - h‖) / 2) ^ 2 := by ring
      rw [hid]
      have hprod :
          ((‖x + h‖ + ‖x - h‖) / 2 - r) * ((‖x + h‖ + ‖x - h‖) / 2 + r) ≤
            (η * ‖h‖) * (2 * R + 1) :=
        mul_le_mul havg_sub havg_add (by positivity) (by positivity)
      have heta : (η * ‖h‖) * (2 * R + 1) = (ε / 3) * ‖h‖ := by
        dsimp [η]; field_simp [show 2 * R + 1 ≠ 0 by positivity]
      linarith [mul_nonneg hε.le hh_pos.le]

/-- On a uniformly smooth real Banach space, `NormedSpace.dualityMap ℝ` is uniformly continuous
on every closed ball `Metric.closedBall (0 : E) R`. -/
theorem uniformContinuousOn_dualityMap_closedBall (R : ℝ) :
    UniformContinuousOn (NormedSpace.dualityMap ℝ (E := E)) (Metric.closedBall (0 : E) R) := by
  set R₁ : ℝ := max R 1
  have hR₁ : 0 < R₁ := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hsub : Metric.closedBall (0 : E) R ⊆ Metric.closedBall (0 : E) R₁ :=
    Metric.closedBall_subset_closedBall (le_max_left R 1)
  refine (Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_).mono hsub
  obtain ⟨δ₀, hδ₀, hδ₀_le, hbound⟩ :=
    half_norm_sq_bregman_uniform (E := E) hR₁ (by positivity : 0 < ε / 3)
  set δ : ℝ := ε * δ₀ / (6 * (R₁ + 1))
  refine ⟨δ, by positivity, fun x hx y hy hxy ↦ ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  have hx_le : ‖x‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_le : ‖y‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  let J := NormedSpace.dualityMap ℝ (E := E)
  have hop : ‖J x - J y‖ ≤ 2 / 3 * ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let u : E := ‖z‖⁻¹ • z
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), hz_pos.ne']
      let h : E := δ₀ • u
      have hh_norm : ‖h‖ = δ₀ := by
        dsimp [h]; rw [norm_smul, Real.norm_of_nonneg hδ₀.le, hu_norm, mul_one]
      obtain ⟨hx_nn, hx_ub⟩ := hbound x hx h hh_norm.le
      obtain ⟨hy_nn, hy_ub⟩ := hbound y hy h hh_norm.le
      have hx_ub' : ‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - J x h ≤ ε / 3 * δ₀ := by
        simpa [hh_norm] using hx_ub
      have hy_ub' : ‖y + h‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2 - J y h ≤ ε / 3 * δ₀ := by
        simpa [hh_norm] using hy_ub
      have hlip_xy : |‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2| ≤ (R₁ + 1) * ‖x - y‖ :=
        abs_half_norm_sq_sub_le (by linarith) (by linarith)
      have hlip_xh : |‖x + h‖ ^ 2 / 2 - ‖y + h‖ ^ 2 / 2| ≤ (R₁ + 1) * ‖x - y‖ := by
        have hxh : ‖x + h‖ ≤ R₁ + 1 := (norm_add_le x h).trans (by linarith)
        have hyh : ‖y + h‖ ≤ R₁ + 1 := (norm_add_le y h).trans (by linarith)
        simpa only [add_sub_add_right_eq_sub] using abs_half_norm_sq_sub_le hxh hyh
      have hdiff_h : |(J x - J y) h| ≤ ε / 3 * δ₀ + 2 * (R₁ + 1) * ‖x - y‖ := by
        have heq : (J x - J y) h =
            ((‖y + h‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2 - J y h) -
              (‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - J x h)) +
              (‖x + h‖ ^ 2 / 2 - ‖y + h‖ ^ 2 / 2) - (‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2) := by
          simp only [sub_apply]; ring
        have hA : |(‖y + h‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2 - J y h) -
            (‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - J x h)| ≤ ε / 3 * δ₀ :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        rw [heq]
        refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        linarith
      have hxy_bound : 2 * (R₁ + 1) * ‖x - y‖ ≤ ε / 3 * δ₀ := by
        have hmul := mul_le_mul_of_nonneg_left hxy.le (by positivity : 0 ≤ 2 * (R₁ + 1))
        have hδeq : 2 * (R₁ + 1) * δ = ε / 3 * δ₀ := by
          dsimp [δ]; field_simp [show R₁ + 1 ≠ 0 by positivity]; ring
        exact hmul.trans_eq hδeq
      have hscale : |(J x - J y) h| = (δ₀ * ‖z‖⁻¹) * ‖(J x - J y) z‖ := by
        dsimp [h, u]
        rw [smul_smul, map_smul, smul_eq_mul, abs_mul,
          abs_of_nonneg (mul_nonneg hδ₀.le (inv_nonneg.mpr hz_pos.le))]
      have hle_prod : (δ₀ * ‖z‖⁻¹) * ‖(J x - J y) z‖ ≤ 2 / 3 * ε * δ₀ := by
        rw [← hscale]; linarith
      have hle_final : δ₀ * ‖(J x - J y) z‖ ≤ δ₀ * (2 / 3 * ε * ‖z‖) := by
        have hid : δ₀ * ‖(J x - J y) z‖ = ‖z‖ * ((δ₀ * ‖z‖⁻¹) * ‖(J x - J y) z‖) := by
          field_simp [hz_pos.ne']
        rw [hid]
        exact (mul_le_mul_of_nonneg_left hle_prod hz_pos.le).trans_eq (by ring)
      exact le_of_mul_le_mul_left hle_final hδ₀
  exact hop.trans_lt (by linarith)

/-- On a uniformly smooth real Banach space, `NormedSpace.dualityMap ℝ` is continuous in the norm
topology. -/
theorem continuous_dualityMap_of_isUniformlySmooth :
    Continuous (NormedSpace.dualityMap ℝ (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hmem : Metric.closedBall (0 : E) (‖x‖ + 1) ∈ 𝓝 x := by
    refine mem_of_superset (Metric.ball_mem_nhds x one_pos) fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hny : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
    linarith
  exact (uniformContinuousOn_dualityMap_closedBall (‖x‖ + 1)).continuousOn.continuousAt hmem

end UniformSmoothContinuity

/-! ### Kamimura–Takahashi Consistency Lemma -/

section PhiConsistency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace.IsSmoothNorm E] [UniformConvexSpace E]

private lemma max_sq_sub_left_le {a b M : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hbM : b ≤ M) :
    (max a b) ^ 2 - a ^ 2 ≤ 2 * M * |a - b| := by
  have hdiff : max a b - a ≤ |a - b| := by
    rcases le_total a b with hle | hle
    · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    · rw [max_eq_left hle, sub_self]; exact abs_nonneg _
  have hid : (max a b) ^ 2 - a ^ 2 = (max a b - a) * (max a b + a) := by ring
  have hsum_le : max a b + a ≤ 2 * M := by linarith [max_le haM hbM]
  rw [hid]
  exact (mul_le_mul hdiff hsum_le (add_nonneg (le_max_of_le_left ha) ha)
    (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- **Kamimura–Takahashi (2003) consistency lemma**: in a smooth uniformly convex real Banach
space, if `{x}` and `{y}` are sequences at least one of which is bounded and
`phi (x n) (y n) → 0`, then `‖x n - y n‖ → 0`. -/
theorem tendsto_norm_sub_zero_of_tendsto_phi {x y : ℕ → E}
    (hxy_bdd : Bornology.IsBounded (Set.range x) ∨ Bornology.IsBounded (Set.range y))
    (hphi : Tendsto (fun n ↦ phi (x n) (y n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  have hnorm_diff : Tendsto (fun n ↦ ‖x n‖ - ‖y n‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hphi.eventually (Iio_mem_nhds (sq_pos_of_pos hε))] with n hn
    rw [Real.dist_eq, sub_zero]
    have hsq : (‖x n‖ - ‖y n‖) ^ 2 < ε ^ 2 := (phi_bounds (x n) (y n)).1.trans_lt hn
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hε.le)
  have hdiff_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |‖x n‖ - ‖y n‖| ≤ K := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hnorm_diff 1 one_pos)
    let K : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun n ↦ |‖x n‖ - ‖y n‖|)
    refine ⟨K, le_trans zero_le_one (le_max_left _ _), fun n ↦ ?_⟩
    by_cases hn : n < N
    · exact le_trans (Finset.le_sup' (fun m ↦ |‖x m‖ - ‖y m‖|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))) (le_max_right _ _)
    · have h1 : |‖x n‖ - ‖y n‖| < 1 := by
        simpa [Real.dist_eq, sub_zero] using hN n (Nat.le_of_not_lt hn)
      exact h1.le.trans (le_max_left _ _)
  obtain ⟨K, hK_nonneg, hK⟩ := hdiff_bdd
  have hboth_bdd : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ‖x n‖ ≤ M ∧ ‖y n‖ ≤ M := by
    rcases hxy_bdd with hb | hb <;> obtain ⟨C, hC⟩ := hb.exists_norm_le <;>
      refine ⟨max C 0 + K + 1, by positivity, fun n ↦ ?_⟩
    · have hx_le : ‖x n‖ ≤ max C 0 := (hC (x n) (mem_range_self n)).trans (le_max_left _ _)
      exact ⟨by linarith, by linarith [(abs_le.mp (hK n)).1]⟩
    · have hy_le : ‖y n‖ ≤ max C 0 := (hC (y n) (mem_range_self n)).trans (le_max_left _ _)
      exact ⟨by linarith [(abs_le.mp (hK n)).2], by linarith⟩
  obtain ⟨M, hM_pos, hM⟩ := hboth_bdd
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ :=
    exists_forall_closed_ball_dist_add_le_two_sub (E := E) (div_pos hε hM_pos)
  have h_err : Tendsto (fun n ↦ 8 * M * |‖x n‖ - ‖y n‖| + phi (x n) (y n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 8 * M * |‖x n‖ - ‖y n‖|) atTop (𝓝 (8 * M * |0|)) :=
      (hnorm_diff.abs).const_mul (8 * M)
    simpa only [abs_zero, mul_zero, add_zero] using h1.add hphi
  have h_thresh : 0 < 2 * δ * (ε / 2) ^ 2 := by positivity
  filter_upwards [h_err.eventually (Iio_mem_nhds h_thresh)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hge
  push Not at hge
  set r : ℝ := max ‖x n‖ ‖y n‖
  have hr_ge : ε / 2 ≤ r := by
    linarith [norm_sub_le (x n) (y n), le_max_left ‖x n‖ ‖y n‖, le_max_right ‖x n‖ ‖y n‖]
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hε) hr_ge
  have hr_le : r ≤ M := max_le (hM n).1 (hM n).2
  have hu : ‖r⁻¹ • x n‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_one₀ hr_pos]
    exact le_max_left _ _
  have hv : ‖r⁻¹ • y n‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_one₀ hr_pos]
    exact le_max_right _ _
  have huv_sep : ε / M ≤ ‖r⁻¹ • x n - r⁻¹ • y n‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_eq_div]
    exact div_le_div₀ (norm_nonneg _) hge hr_pos hr_le
  have hadd_le : ‖r⁻¹ • x n + r⁻¹ • y n‖ ≤ 2 - δ := huc hu hv huv_sep
  have hsum_norm : ‖x n + y n‖ ≤ r * (2 - δ) := by
    have h1 : ‖r⁻¹ • (x n + y n)‖ ≤ 2 - δ := by rwa [smul_add]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos] at h1
    exact h1
  have hmid_norm : ‖((1 / 2 : ℝ) • (x n + y n))‖ ≤ r * (1 - δ / 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hpair_eq : 4 * NormedSpace.dualityMap ℝ (y n) ((1 / 2 : ℝ) • (x n + y n)) =
      ‖x n‖ ^ 2 + 3 * ‖y n‖ ^ 2 - phi (x n) (y n) := by
    rw [map_smul, map_add, smul_eq_mul, phi_def, NormedSpace.dualityMap_apply_self]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hpair_le : NormedSpace.dualityMap ℝ (y n) ((1 / 2 : ℝ) • (x n + y n)) ≤
      r ^ 2 * (1 - δ / 2) := by
    have h1 : NormedSpace.dualityMap ℝ (y n) ((1 / 2 : ℝ) • (x n + y n)) ≤
        ‖NormedSpace.dualityMap ℝ (y n)‖ * ‖(1 / 2 : ℝ) • (x n + y n)‖ :=
      (Real.le_norm_self _).trans ((NormedSpace.dualityMap ℝ (y n)).le_opNorm _)
    rw [NormedSpace.norm_dualityMap] at h1
    have h2 : ‖y n‖ * ‖(1 / 2 : ℝ) • (x n + y n)‖ ≤ r * (r * (1 - δ / 2)) :=
      mul_le_mul (le_max_right _ _) hmid_norm (norm_nonneg _) hr_pos.le
    linarith [show r * (r * (1 - δ / 2)) = r ^ 2 * (1 - δ / 2) by ring]
  have hr_sq_x : r ^ 2 - ‖x n‖ ^ 2 ≤ 2 * M * |‖x n‖ - ‖y n‖| :=
    max_sq_sub_left_le (norm_nonneg _) (hM n).1 (hM n).2
  have hr_sq_y : r ^ 2 - ‖y n‖ ^ 2 ≤ 2 * M * |‖x n‖ - ‖y n‖| := by
    simpa only [max_comm, abs_sub_comm] using
      max_sq_sub_left_le (norm_nonneg _) (hM n).2 (hM n).1
  have hsq : (ε / 2) ^ 2 ≤ r ^ 2 := by nlinarith [half_pos hε]
  have hlow : 2 * δ * (ε / 2) ^ 2 ≤ 2 * δ * r ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

end PhiConsistency

/-! ### Sunny Generalized Nonexpansive Retractions -/

section RetractionFacts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E]

private lemma mem_of_sunny {R : E → E} {D : Set E}
    (hR : IsSunnyGenNonexpRetractionOnto R D) (x : E) : R x ∈ D :=
  (isRetractionOnto_iff.mp (isSunnyRetractionOnto_iff.mp
    (isSunnyGenNonexpRetractionOnto_iff.mp hR).1).1).1 x

/-- Variational characterization of a sunny generalized nonexpansive retraction:
`0 ≤ (dualityMap ℝ (R x) - dualityMap ℝ z) (x - R x)` for all `x : E` and `z ∈ D`. -/
theorem retraction_variational_ineq {R : E → E} {D : Set E}
    (hR : IsSunnyGenNonexpRetractionOnto R D) (x : E) {z : E} (hz : z ∈ D) :
    0 ≤ (NormedSpace.dualityMap ℝ (R x) - NormedSpace.dualityMap ℝ z) (x - R x) := by
  have hR' := isSunnyGenNonexpRetractionOnto_iff.mp hR
  have htend := (hasDerivAt_phi_left_add_smul (R x) z (x - R x)).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ t⁻¹ • (phi (R x + (0 + t) • (x - R x)) z - phi (R x + (0 : ℝ) • (x - R x)) z) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsunny := (isSunnyRetractionOnto_iff.mp hR'.1).2 x t ht.le
    have hle : phi (R x) z ≤ phi (R x + t • (x - R x)) z := by
      simpa only [hsunny] using hR'.2 (R x + t • (x - R x)) z hz
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hle)
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds htend hev]

/-- Pythagorean inequality for a sunny generalized nonexpansive retraction:
`phi x (R x) + phi (R x) z ≤ phi x z` for all `x : E` and `z ∈ D`. -/
theorem retraction_pythagorean {R : E → E} {D : Set E}
    (hR : IsSunnyGenNonexpRetractionOnto R D) (x : E) {z : E} (hz : z ∈ D) :
    phi x (R x) + phi (R x) z ≤ phi x z := by
  linarith [phi_three_point x (R x) z, retraction_variational_ineq hR x hz]

/-- A sunny generalized nonexpansive retraction `R` onto `D` maps every `x` to the unique
minimizer of `w ↦ phi x w` on `D`. -/
theorem retraction_uniqueMin [StrictConvexSpace ℝ E] {R : E → E} {D : Set E}
    (hR : IsSunnyGenNonexpRetractionOnto R D) (x : E) :
    IsMinOn (fun w ↦ phi x w) D (R x) ∧
      ∀ z ∈ D, IsMinOn (fun w ↦ phi x w) D z → z = R x := by
  refine ⟨isMinOn_iff.mpr fun z hz ↦ ?_, fun z hz hzmin ↦ ?_⟩
  · linarith [retraction_pythagorean hR x hz, phi_nonneg (R x) z]
  · have hzx : phi x z ≤ phi x (R x) := isMinOn_iff.mp hzmin (R x) (mem_of_sunny hR x)
    have hpyth := retraction_pythagorean hR x hz
    have heq : phi (R x) z = 0 := le_antisymm (by linarith) (phi_nonneg (R x) z)
    exact (phi_eq_zero_iff.mp heq).symm

/-- Combined statement of the retraction lemma: variational characterization, Pythagorean
inequality, and unique `phi`-minimization for any sunny generalized nonexpansive retraction. -/
theorem retraction_pythagorean_and_uniqueMin [StrictConvexSpace ℝ E] {R : E → E} {D : Set E}
    (hR : IsSunnyGenNonexpRetractionOnto R D) :
    (∀ x : E, ∀ z ∈ D,
        0 ≤ (NormedSpace.dualityMap ℝ (R x) - NormedSpace.dualityMap ℝ z) (x - R x)) ∧
      (∀ x : E, ∀ z ∈ D, phi x (R x) + phi (R x) z ≤ phi x z) ∧
      (∀ x : E, IsMinOn (fun w ↦ phi x w) D (R x) ∧
        ∀ z ∈ D, IsMinOn (fun w ↦ phi x w) D z → z = R x) :=
  ⟨fun x _ hz ↦ retraction_variational_ineq hR x hz,
    fun x _ hz ↦ retraction_pythagorean hR x hz,
    fun x ↦ retraction_uniqueMin hR x⟩

/-- Every sunny generalized nonexpansive retraction onto `D` agrees pointwise with `phiProj D`. -/
theorem eq_phiProj_of_isSunnyGenNonexpRetractionOnto [StrictConvexSpace ℝ E] {R : E → E}
    {D : Set E} (hR : IsSunnyGenNonexpRetractionOnto R D) (x : E) :
    R x = phiProj D x := by
  have huniq := retraction_uniqueMin hR x
  have hex : ∃ z ∈ D, IsMinOn (fun w ↦ phi x w) D z := ⟨R x, mem_of_sunny hR x, huniq.1⟩
  exact (huniq.2 (phiProj D x) (phiProj_mem_of_exists hex) (isMinOn_phiProj_of_exists hex)).symm

/-- Any sunny generalized nonexpansive retract is nonempty. -/
theorem nonempty_of_isSunnyGenNonexpRetract {D : Set E} (hD : IsSunnyGenNonexpRetract D) :
    D.Nonempty := by
  obtain ⟨R, hR⟩ := isSunnyGenNonexpRetract_iff.mp hD
  exact ⟨R 0, mem_of_sunny hR 0⟩

/-- Any sunny generalized nonexpansive retract in a smooth strictly convex real normed space is
closed. -/
theorem isClosed_of_isSunnyGenNonexpRetract [StrictConvexSpace ℝ E] {D : Set E}
    (hD : IsSunnyGenNonexpRetract D) : IsClosed D := by
  obtain ⟨R, hR⟩ := isSunnyGenNonexpRetract_iff.mp hD
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hle : phi x (R x) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hnhds : {w : E | phi x w < ε} ∈ 𝓝 x :=
      (continuous_phi_right x).continuousAt.preimage_mem_nhds (phi_self x ▸ Iio_mem_nhds hε)
    obtain ⟨z, hz_phi, hzD⟩ := mem_closure_iff_nhds.mp hx _ hnhds
    linarith [retraction_pythagorean hR x hzD, phi_nonneg (R x) z, show phi x z < ε from hz_phi]
  have heq : phi x (R x) = 0 := le_antisymm hle (phi_nonneg x (R x))
  rw [phi_eq_zero_iff.mp heq]
  exact mem_of_sunny hR x

end RetractionFacts

/-! ### Kohsaka–Takahashi Retract Characterization -/

section RetractCharacterization

private lemma dualityMap_dualityMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace.IsSmoothNorm E] [NormedSpace.IsSmoothNorm (StrongDual ℝ E)] (x : E) :
    NormedSpace.dualityMap ℝ (NormedSpace.dualityMap ℝ x) =
      NormedSpace.inclusionInDoubleDual ℝ E x := by
  symm
  refine NormedSpace.eq_dualityMap_of_mem_dualitySet ((TauCeti.mem_dualitySet_iff).mpr ⟨?_, ?_⟩)
  · simp only [NormedSpace.dual_def, NormedSpace.dualityMap_apply_self,
      NormedSpace.norm_dualityMap, RCLike.ofReal_real_eq_id, id_eq]
  · change ‖NormedSpace.inclusionInDoubleDualLi ℝ (E := E) x‖ = ‖NormedSpace.dualityMap ℝ x‖
    rw [(NormedSpace.inclusionInDoubleDualLi ℝ).norm_map, NormedSpace.norm_dualityMap]

private lemma phi_dualityMap_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace.IsSmoothNorm E] [NormedSpace.IsSmoothNorm (StrongDual ℝ E)] (x z : E) :
    phi (NormedSpace.dualityMap ℝ z) (NormedSpace.dualityMap ℝ x) = phi x z := by
  rw [phi_def, phi_def, NormedSpace.norm_dualityMap, NormedSpace.norm_dualityMap,
    dualityMap_dualityMap, NormedSpace.dual_def]
  ring

/-- **Kohsaka–Takahashi (2007) retract characterization**: in a smooth, strictly convex, reflexive
real normed space, a nonempty subset `D : Set E` is a sunny generalized nonexpansive retract if
and only if `NormedSpace.dualityMap ℝ '' D` is closed and convex in `StrongDual ℝ E`. -/
theorem isSunnyGenNonexpRetract_iff_isClosed_convex_image_dualityMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E] [StrictConvexSpace ℝ E]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {D : Set E} (hD_ne : D.Nonempty) :
    IsSunnyGenNonexpRetract D ↔
      IsClosed (NormedSpace.dualityMap ℝ '' D) ∧ Convex ℝ (NormedSpace.dualityMap ℝ '' D) := by
  have hDualStrict : StrictConvexSpace ℝ (StrongDual ℝ E) :=
    (NormedSpace.isSmoothNorm_iff_strictConvexSpace_strongDual hRefl).mp ‹_›
  have hDualSmooth : NormedSpace.IsSmoothNorm (StrongDual ℝ E) :=
    (NormedSpace.strictConvexSpace_iff_isSmoothNorm_strongDual hRefl).mp ‹_›
  have hReflDual : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hRefl
  constructor
  · intro hD
    obtain ⟨R, hR⟩ := isSunnyGenNonexpRetract_iff.mp hD
    refine ⟨?_, ?_⟩
    · rw [← closure_subset_iff_isClosed]
      intro xStar hxStar
      let x : E := dualityMapInv hRefl xStar
      have hle : phi x (R x) ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hnhds : {uStar : StrongDual ℝ E | phi uStar xStar < ε} ∈ 𝓝 xStar :=
          (continuous_phi_left xStar).continuousAt.preimage_mem_nhds
            (phi_self xStar ▸ Iio_mem_nhds hε)
        obtain ⟨yStar, hyStar_phi, ⟨z, hzD, rfl⟩⟩ := mem_closure_iff_nhds.mp hxStar _ hnhds
        have hbridge : phi x z = phi (NormedSpace.dualityMap ℝ z) xStar := by
          rw [← dualityMap_dualityMapInv hRefl xStar]
          exact (phi_dualityMap_symm x z).symm
        linarith [retraction_pythagorean hR x hzD, phi_nonneg (R x) z,
          show phi (NormedSpace.dualityMap ℝ z) xStar < ε from hyStar_phi]
      have heq : phi x (R x) = 0 := le_antisymm hle (phi_nonneg x (R x))
      have hxD : x ∈ D := (phi_eq_zero_iff.mp heq) ▸ mem_of_sunny hR x
      exact ⟨x, hxD, dualityMap_dualityMapInv hRefl xStar⟩
    · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
      let J := NormedSpace.dualityMap ℝ (E := E)
      let wStar : StrongDual ℝ E := a • J z₁ + b • J z₂
      let x : E := dualityMapInv hRefl wStar
      have h1 : 0 ≤ (J (R x) - J z₁) (x - R x) := retraction_variational_ineq hR x hz₁
      have h2 : 0 ≤ (J (R x) - J z₂) (x - R x) := retraction_variational_ineq hR x hz₂
      have hsum :
          a * ((J (R x) - J z₁) (x - R x)) + b * ((J (R x) - J z₂) (x - R x)) =
          -((J (R x) - J x) (R x - x)) := by
        have hw : J x = wStar := dualityMap_dualityMapInv hRefl wStar
        simp only [sub_apply, hw, wStar, add_apply, smul_apply, smul_eq_mul, map_sub]
        linear_combination (J (R x) x - J (R x) (R x)) * hab
      have hnn : 0 ≤ a * ((J (R x) - J z₁) (x - R x)) + b * ((J (R x) - J z₂) (x - R x)) :=
        add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
      have hnonpos : (J (R x) - J x) (R x - x) ≤ 0 := by linarith
      have hxeq : R x = x := by
        by_contra hne
        have hpos : 0 < (J (R x) - J x) (R x - x) := by
          simpa only [NormedSpace.dualityMapP_two] using
            NormedSpace.dualityMapP_strictMono (p := 2) (by norm_num) hne
        exact hnonpos.not_gt hpos
      exact ⟨x, hxeq ▸ mem_of_sunny hR x, dualityMap_dualityMapInv hRefl wStar⟩
  · rintro ⟨hC_cl, hC_conv⟩
    let J := NormedSpace.dualityMap ℝ (E := E)
    let JStar := NormedSpace.dualityMap ℝ (E := StrongDual ℝ E)
    let C : Set (StrongDual ℝ E) := J '' D
    have hC_ne : C.Nonempty := hD_ne.image _
    have hmin_exists : ∀ x : E, ∃! zStar : StrongDual ℝ E,
        zStar ∈ C ∧ IsMinOn (fun wStar : StrongDual ℝ E ↦ phi wStar (J x)) C zStar := by
      intro x
      have hf_strict : StrictConvexOn ℝ C (fun wStar : StrongDual ℝ E ↦ phi wStar (J x)) := by
        have hsb := NormedSpace.strictConvexOn_bregmanDist_left (E := StrongDual ℝ E) (p := 2)
          (by norm_num) (J x)
        refine ⟨hC_conv, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
        have hlt := hsb.2 (mem_univ u) (mem_univ v) huv ha hb hab
        simp only [smul_eq_mul] at hlt
        simp only [smul_eq_mul, phi_eq_two_mul_bregmanDist_two]; linarith
      have hf_lsc : LowerSemicontinuousOn (fun wStar : StrongDual ℝ E ↦ phi wStar (J x)) C :=
        (continuous_phi_left (J x)).continuousOn.lowerSemicontinuousOn
      have hcoerc : TauCeti.IsNormCoerciveOn
          (fun wStar : StrongDual ℝ E ↦ (phi wStar (J x) : EReal)) C := by
        rw [TauCeti.isNormCoerciveOn_iff]
        intro t
        refine (NormedSpace.isBounded_sublevel_bregmanDist_left (E := StrongDual ℝ E) (p := 2)
          (by norm_num) (J x) (t / 2)).subset ?_
        intro wStar hwStar
        have hphi_le : phi wStar (J x) ≤ t := EReal.coe_le_coe_iff.mp hwStar.2
        rw [mem_ofPred_eq]
        linarith [phi_eq_two_mul_bregmanDist_two wStar (J x)]
      exact TauCeti.existsUnique_isMinOn_of_strictConvexOn hReflDual hC_ne hC_cl hf_strict hf_lsc
        (Or.inr hcoerc)
    let minDual : E → StrongDual ℝ E := fun x ↦ (hmin_exists x).choose
    let R : E → E := fun x ↦ dualityMapInv hRefl (minDual x)
    have hmin_spec : ∀ x : E, minDual x ∈ C ∧
        IsMinOn (fun wStar : StrongDual ℝ E ↦ phi wStar (J x)) C (minDual x) :=
      fun x ↦ (hmin_exists x).choose_spec.1
    have hmin_uniq : ∀ x : E, ∀ wStar ∈ C,
        IsMinOn (fun uStar : StrongDual ℝ E ↦ phi uStar (J x)) C wStar → wStar = minDual x :=
      fun x wStar hwC hwmin ↦ (hmin_exists x).choose_spec.2 wStar ⟨hwC, hwmin⟩
    have hR_mem : ∀ x : E, R x ∈ D := fun x ↦ by
      obtain ⟨z, hzD, hz_eq⟩ := (hmin_spec x).1
      have hJz : J (R x) = J z := (dualityMap_dualityMapInv hRefl (minDual x)).trans hz_eq.symm
      exact (dualityMap_bijective hRefl).1 hJz ▸ hzD
    have hR_fix : ∀ z ∈ D, R z = z := fun z hzD ↦ by
      have hmin_z : IsMinOn (fun wStar : StrongDual ℝ E ↦ phi wStar (J z)) C (J z) :=
        isMinOn_iff.mpr fun wStar _ ↦ by rw [phi_self]; exact phi_nonneg wStar (J z)
      have hmin_eq : J z = minDual z := hmin_uniq z (J z) ⟨z, hzD, rfl⟩ hmin_z
      dsimp [R]; rw [← hmin_eq, dualityMapInv_dualityMap]
    have hvar : ∀ x : E, ∀ z ∈ D, 0 ≤ (J (R x) - J z) (x - R x) := fun x z hzD ↦ by
      let dStar : StrongDual ℝ E := J z - minDual x
      have htend :=
        (hasDerivAt_phi_left_add_smul (minDual x) (J x) dStar).tendsto_slope_zero_right
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
          0 ≤ t⁻¹ • (phi (minDual x + (0 + t) • dStar) (J x) -
            phi (minDual x + (0 : ℝ) • dStar) (J x)) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hcomb_mem : minDual x + t • dStar ∈ C := by
          have heq : minDual x + t • dStar = (1 - t) • minDual x + t • J z := by
            dsimp [dStar]; rw [smul_sub, sub_smul, one_smul]; abel
          rw [heq]
          exact hC_conv (hmin_spec x).1 ⟨z, hzD, rfl⟩ (sub_nonneg.mpr ht.2.le) ht.1.le
            (sub_add_cancel 1 t)
        have hmin_le := isMinOn_iff.mp (hmin_spec x).2 _ hcomb_mem
        simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hmin_le)
      have hdual_nonneg := le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
      have hJRx : minDual x = J (R x) := (dualityMap_dualityMapInv hRefl (minDual x)).symm
      have hdual_eq : (JStar (minDual x) - JStar (J x)) dStar = (J (R x) - J z) (x - R x) := by
        dsimp [JStar, J] at *
        rw [hJRx, dualityMap_dualityMap, dualityMap_dualityMap]
        simp only [dStar, hJRx, sub_apply, NormedSpace.dual_def, map_sub]
        ring
      linarith
    have hnonexp : ∀ x : E, ∀ z ∈ D, phi (R x) z ≤ phi x z := fun x z hzD ↦ by
      linarith [phi_three_point x (R x) z, hvar x z hzD, phi_nonneg x (R x)]
    have hsunny : ∀ x : E, ∀ t : ℝ, 0 ≤ t → R (R x + t • (x - R x)) = R x := fun x t ht ↦ by
      let xt : E := R x + t • (x - R x)
      have hv1_t : 0 ≤ (J (R x) - J (R xt)) (xt - R x) := by
        rw [show xt - R x = t • (x - R x) by dsimp [xt]; abel, map_smul, smul_eq_mul]
        exact mul_nonneg ht (hvar x (R xt) (hR_mem xt))
      have hv2 : 0 ≤ (J (R xt) - J (R x)) (xt - R xt) := hvar xt (R x) (hR_mem x)
      have hsum : (J (R x) - J (R xt)) (xt - R x) + (J (R xt) - J (R x)) (xt - R xt) =
          -((J (R xt) - J (R x)) (R xt - R x)) := by simp only [sub_apply, map_sub]; ring
      have hnonpos : (J (R xt) - J (R x)) (R xt - R x) ≤ 0 := by linarith
      by_contra hne
      have hpos : 0 < (J (R xt) - J (R x)) (R xt - R x) := by
        simpa only [NormedSpace.dualityMapP_two] using
          NormedSpace.dualityMapP_strictMono (p := 2) (by norm_num) hne
      exact hnonpos.not_gt hpos
    exact isSunnyGenNonexpRetract_iff.mpr
      ⟨R, isSunnyGenNonexpRetractionOnto_iff.mpr
        ⟨isSunnyRetractionOnto_iff.mpr ⟨isRetractionOnto_iff.mpr ⟨hR_mem, hR_fix⟩, hsunny⟩,
          hnonexp⟩⟩

end RetractCharacterization

/-! ### Fixed-Point Sets and Common Retracts -/

section CommonRetract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace.IsSmoothNorm E] [StrictConvexSpace ℝ E]

/-- **Ibaraki–Takahashi (2010) dual fixed-point representation**: for any generalized nonexpansive
mapping `T` on a smooth, strictly convex, reflexive real normed space, the image of
`Function.fixedPoints T` under `NormedSpace.dualityMap ℝ` is the intersection of closed dual
halfspaces `⋂ x, {xStar : StrongDual ℝ E | 2 * xStar (x - T x) ≤ ‖x‖ ^ 2 - ‖T x‖ ^ 2}`. -/
theorem image_dualityMap_fixedPoints_eq
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {T : E → E} (hT : IsGenNonexpansive T) :
    NormedSpace.dualityMap ℝ '' Function.fixedPoints T =
      ⋂ x : E, {xStar : StrongDual ℝ E | 2 * xStar (x - T x) ≤ ‖x‖ ^ 2 - ‖T x‖ ^ 2} := by
  have hT' := isGenNonexpansive_iff.mp hT
  ext xStar
  simp only [mem_image, Function.mem_fixedPoints, Function.IsFixedPt, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩ x
    have hphi := hT'.2 x p hp
    rw [phi_def, phi_def] at hphi
    rw [map_sub]; linarith
  · intro hx
    let p : E := dualityMapInv hRefl xStar
    have hphi : ∀ x : E, phi (T x) p ≤ phi x p := fun x ↦ by
      have hx' := hx x
      rw [← dualityMap_dualityMapInv hRefl xStar, map_sub] at hx'
      rw [phi_def, phi_def]; linarith
    have hp0 : phi (T p) p ≤ 0 := by simpa only [phi_self] using hphi p
    have hp_eq : phi (T p) p = 0 := le_antisymm hp0 (phi_nonneg (T p) p)
    exact ⟨p, phi_eq_zero_iff.mp hp_eq, dualityMap_dualityMapInv hRefl xStar⟩

/-- For any generalized nonexpansive mapping `T` on a smooth, strictly convex, reflexive real
normed space, `Function.fixedPoints T` is closed and
`NormedSpace.dualityMap ℝ '' Function.fixedPoints T` is closed and convex. -/
theorem fixedPoints_isClosed_and_image_convex_of_isGenNonexpansive
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {T : E → E} (hT : IsGenNonexpansive T) :
    IsClosed (Function.fixedPoints T) ∧
      IsClosed (NormedSpace.dualityMap ℝ '' Function.fixedPoints T) ∧
      Convex ℝ (NormedSpace.dualityMap ℝ '' Function.fixedPoints T) := by
  have hT_ne : (Function.fixedPoints T).Nonempty := (isGenNonexpansive_iff.mp hT).1
  have himg_eq := image_dualityMap_fixedPoints_eq hRefl hT
  have himg_cl : IsClosed (NormedSpace.dualityMap ℝ '' Function.fixedPoints T) := by
    rw [himg_eq]
    refine isClosed_iInter fun x ↦ isClosed_le ?_ continuous_const
    exact continuous_const.mul (ContinuousLinearMap.apply ℝ ℝ (x - T x)).continuous
  have himg_conv : Convex ℝ (NormedSpace.dualityMap ℝ '' Function.fixedPoints T) := by
    rw [himg_eq]
    refine convex_iInter fun x uStar hu vStar hv a b ha hb hab ↦ ?_
    rw [mem_ofPred_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hu' : 2 * uStar (x - T x) ≤ ‖x‖ ^ 2 - ‖T x‖ ^ 2 := hu
    have hv' : 2 * vStar (x - T x) ≤ ‖x‖ ^ 2 - ‖T x‖ ^ 2 := hv
    have ha' := mul_le_mul_of_nonneg_left hu' ha
    have hb' := mul_le_mul_of_nonneg_left hv' hb
    have hsum :
        a * (‖x‖ ^ 2 - ‖T x‖ ^ 2) + b * (‖x‖ ^ 2 - ‖T x‖ ^ 2) = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hfix_retract : IsSunnyGenNonexpRetract (Function.fixedPoints T) :=
    (isSunnyGenNonexpRetract_iff_isClosed_convex_image_dualityMap hRefl hT_ne).mpr
      ⟨himg_cl, himg_conv⟩
  exact ⟨isClosed_of_isSunnyGenNonexpRetract hfix_retract, himg_cl, himg_conv⟩

/-- Because `NormedSpace.dualityMap ℝ` is bijective under reflexivity, taking its image commutes
with arbitrary intersections of fixed-point sets (including the empty family `Γ = ∅`). -/
theorem image_dualityMap_commonFixedPoints_eq
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (Γ : Set (E → E)) :
    NormedSpace.dualityMap ℝ '' commonFixedPoints Γ =
      ⋂ T ∈ Γ, NormedSpace.dualityMap ℝ '' Function.fixedPoints T := by
  ext xStar
  simp only [mem_image, mem_commonFixedPoints_iff, mem_iInter, Function.mem_fixedPoints,
    Function.IsFixedPt]
  constructor
  · rintro ⟨p, hp, rfl⟩ T hT
    exact ⟨p, hp T hT, rfl⟩
  · intro hx
    refine ⟨dualityMapInv hRefl xStar, fun T hT ↦ ?_, dualityMap_dualityMapInv hRefl xStar⟩
    obtain ⟨q, hq_fix, hq_eq⟩ := hx T hT
    have hq_inv : q = dualityMapInv hRefl xStar := by
      rw [← hq_eq, dualityMapInv_dualityMap]
    exact hq_inv ▸ hq_fix

/-- **Common fixed-point retract lemma**: in a smooth, strictly convex, reflexive real normed
space, if `Γ` is a family of generalized nonexpansive mappings with nonempty common fixed-point
set `commonFixedPoints Γ`, then `commonFixedPoints Γ` is closed and a sunny generalized
nonexpansive retract of `E` (including when `Γ = ∅`). -/
theorem isSunnyGenNonexpRetract_commonFixedPoints
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {Γ : Set (E → E)} (hΓ : ∀ T ∈ Γ, IsGenNonexpansive T)
    (hF : (commonFixedPoints Γ).Nonempty) :
    IsClosed (commonFixedPoints Γ) ∧ IsSunnyGenNonexpRetract (commonFixedPoints Γ) := by
  have hall :=
    fun T hT ↦ fixedPoints_isClosed_and_image_convex_of_isGenNonexpansive hRefl (hΓ T hT)
  have hcl : IsClosed (commonFixedPoints Γ) := by
    rw [commonFixedPoints_def]; exact isClosed_biInter fun T hT ↦ (hall T hT).1
  have himg_cl : IsClosed (NormedSpace.dualityMap ℝ '' commonFixedPoints Γ) := by
    rw [image_dualityMap_commonFixedPoints_eq hRefl Γ]
    exact isClosed_biInter fun T hT ↦ (hall T hT).2.1
  have himg_conv : Convex ℝ (NormedSpace.dualityMap ℝ '' commonFixedPoints Γ) := by
    rw [image_dualityMap_commonFixedPoints_eq hRefl Γ]
    exact convex_iInter₂ fun T hT ↦ (hall T hT).2.2
  exact ⟨hcl, (isSunnyGenNonexpRetract_iff_isClosed_convex_image_dualityMap hRefl hF).mpr
    ⟨himg_cl, himg_conv⟩⟩

end CommonRetract

end Papers.arxiv_2606_00528
