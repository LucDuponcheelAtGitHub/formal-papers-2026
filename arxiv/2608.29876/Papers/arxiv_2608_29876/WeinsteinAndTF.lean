module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Anh Thu Doan, Dinh-Thi Nguyen, "Local
   Density Approximation and Other Limit Regimes for a Homogeneous Bose Gas with Repulsive
   Three-Body Interactions in Low-Dimensional Space", arXiv:2608.29876v1,
   https://arxiv.org/abs/2608.29876v1, DOI: https://doi.org/10.1007/s10013-026-00811-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29876.Defs

import PaperLib.Analysis.SemilinearEllipticSplitting.KwongUniqueProof

/-!
# Sharpness and Uniqueness for 2D Weinstein Inequality and Thomas--Fermi Theory

Establishes sharpness and complete optimizer classification for the 2D sharp Gagliardo--Nirenberg
inequality (`aStar_sharp`, `weinsteinOptimizer_classification`,
`weinsteinOptimizer_unitMass_classification`, `weinsteinOptimizer_unitMass_nonneg_classification`,
and relative classifications `weinsteinOptimizer_unitMass_relative`,
`weinsteinOptimizer_unitMass_nonneg_relative`), the resulting non-existence of 2D NLS minimizers
at subcritical/critical attraction $a \le a_*$ for $b > 0$ (`nlsInfEnergy_twoD_eq_zero_of_le_aStar`,
`not_exists_nlsMinimizer_twoD_of_le_aStar`, `aStar_lt_of_isNLSMinimizer`), and the complete
Thomas--Fermi minimization theory in every dimension $d \ge 1$ (`tfCanonicalMinimizer_admissible`,
`tfEnergy_canonicalMinimizer`, `tfInfEnergy_eq`, `tfInfEnergy_neg`, `tfInfEnergy_eq_scaling`,
`tfCanonicalMinimizer_isTFMinimizer`, `isTFMinimizer_iff_ae_twoValues`,
`tfMinimizer_unique_of_radiallySymmetric_antitone`, `exists_two_not_translate_ae_tfMinimizer`).

## Main declarations

* **2D Weinstein sharpness, optimizer classification, and NLS threshold**:
  `aStar_sharp`,
  `weinsteinOptimizer_classification`,
  `weinsteinOptimizer_unitMass_classification`,
  `weinsteinOptimizer_unitMass_nonneg_classification`,
  `weinsteinOptimizer_unitMass_relative`,
  `weinsteinOptimizer_unitMass_nonneg_relative`,
  `weinsteinNormalizedGroundState_minimizes_grad`,
  `nlsInfEnergy_twoD_eq_zero_of_le_aStar`,
  `not_exists_nlsMinimizer_twoD_of_le_aStar`,
  `aStar_lt_of_isNLSMinimizer`.
* **Thomas--Fermi energy, canonical minimizer, radial uniqueness, and counterexample**:
  `tfCanonicalMinimizer_admissible`,
  `tfEnergy_canonicalMinimizer`,
  `tfInfEnergy_eq`,
  `tfInfEnergy_neg`,
  `tfInfEnergy_eq_scaling`,
  `tfCanonicalMinimizer_isTFMinimizer`,
  `isTFMinimizer_iff_ae_twoValues`,
  `tfMinimizer_unique_of_radiallySymmetric_antitone`,
  `exists_two_not_translate_ae_tfMinimizer`.

## Source correspondence

From `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex` (`arXiv:2608.29876`):

* `\label{ineq:gn}` — `aStar_sharp`,
  `weinsteinOptimizer_classification`,
  `weinsteinOptimizer_unitMass_classification`,
  `weinsteinOptimizer_unitMass_nonneg_classification`,
  `weinsteinOptimizer_unitMass_relative`,
  `weinsteinOptimizer_unitMass_nonneg_relative`.
* `\label{thm:existence}` — `tfInfEnergy_eq`,
  `tfInfEnergy_neg`,
  `tfCanonicalMinimizer_isTFMinimizer`,
  `tfMinimizer_unique_of_radiallySymmetric_antitone`,
  `exists_two_not_translate_ae_tfMinimizer`.
* `\label{energy:TF}`, `\label{functional:TF}` —
  `tfCanonicalMinimizer_admissible`,
  `tfEnergy_canonicalMinimizer`,
  `isTFMinimizer_iff_ae_twoValues`.
* `\label{energy:TF-scaling}` — `tfInfEnergy_eq_scaling`.

## Formalization notes

* **Statement discrepancy in `\label{thm:existence}`(ii) / `\eqref{energy:TF}`**: The source
  states that the Thomas--Fermi problem $E_{a,b}^{\mathrm{TF}}$ admits a unique minimizer (up to
  translation, per the surrounding prose). Because the Thomas--Fermi functional
  $\mathcal{E}_{a,b}^{\mathrm{TF}}[\varrho]$ has no gradient term, every density equal a.e. to
  $\frac{3a}{2b} \mathbf{1}_E$ for any measurable set $E \subseteq \mathbb{R}^d$ of volume
  $\frac{2b}{3a}$ is an admissible minimizer (`isTFMinimizer_iff_ae_twoValues`).
  In particular, the disjoint union of two half-volume balls yields a minimizer that is not a.e.
  equal to any translate of the canonical single-ball minimizer $\varrho_{a,b}^{\mathrm{TF}}$
  (`exists_two_not_translate_ae_tfMinimizer`). Uniqueness up to a.e. equality
  holds once radial symmetry and monotonicity in $\|x\|$ are imposed
  (`tfMinimizer_unique_of_radiallySymmetric_antitone`).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_29876

open TauCeti MeasureTheory Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "⊤Ω[" d "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
local notation "H₀¹(" Ω ")" => TauCeti.W1p0 volume Ω 2
local notation "H¹(" Ω ")" => TauCeti.W1p volume Ω 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section WeinsteinSharpnessAndUniqueness

private lemma abs_rpow_four_eq' (r : ℝ) : |r| ^ (4 : ℝ) = r ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]

private lemma norm_value_pos_of_ne_zero {d : ℕ} {u : H₀¹(⊤Ω[d])} (hu : u ≠ 0) :
    0 < ‖W1p.value (u : H¹(⊤Ω[d]))‖ :=
  norm_pos_iff.mpr fun h0 ↦
    hu (W1p0.ext_value (p := 2) (by rwa [Submodule.coe_zero, W1p.value_zero]))

private lemma norm_gradient_pos_of_ne_zero_2d {u : H₀¹(⊤Ω[2])} (hu : u ≠ 0) :
    0 < ‖W1p.gradient (u : H¹(⊤Ω[2]))‖ := by
  refine norm_pos_iff.mpr fun hg ↦ ?_
  have hgn := weinstein_gagliardoNirenberg_2d u
  rw [hg, norm_zero, sq, mul_zero, zero_mul] at hgn
  have h4_nn : 0 ≤ ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _
  have h4_le0 : (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) ≤ 0 :=
    nonpos_of_mul_nonpos_right hgn (div_pos aStar_pos two_pos)
  have h4_eq0 : (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) = 0 := le_antisymm h4_le0 h4_nn
  have hae0 : (fun x : ℝ^[2] ↦ W1p.value (u : H¹(⊤Ω[2])) x ^ 4) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ Even.pow_nonneg (by decide : Even 4) _)
      (integrable_pow_four_value (by decide) (by decide) u)).mp h4_eq0
  have hval0 : W1p.value (u : H¹(⊤Ω[2])) = 0 := by
    apply Lp.ext
    have hz : (0 : Lp ℝ 2 (volume.restrict (⊤Ω[2] : Set ℝ^[2]))) =ᵐ[volume] 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[2] : Set ℝ^[2]))
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hae0, hz] with x hx hzx
    rw [hzx, Pi.zero_apply]
    exact (pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0)).mp hx
  exact (norm_value_pos_of_ne_zero hu).ne' (by rw [hval0, norm_zero])

private lemma integral_pow_four_smul {d : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[d])) :
    (∫ x : ℝ^[d], W1p.value ((c • u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 4) =
      c ^ 4 * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4 := by
  have hsmul := W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[d]) (p := 2) c (u : H¹(⊤Ω[d]))
  simp only [Opens.coe_top, Measure.restrict_univ] at hsmul
  have hae : (fun x : ℝ^[d] ↦ W1p.value ((c • u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 4) =ᵐ[volume]
      fun x ↦ c ^ 4 * W1p.value (u : H¹(⊤Ω[d])) x ^ 4 :=
    hsmul.mono fun x hx ↦ by
      dsimp only
      rw [Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [integral_congr_ae hae, integral_const_mul]

private lemma integral_pow_four_fiberDilateUniv_2d {β : ℝ} (hβ : 0 < β) (u : H₀¹(⊤Ω[2])) :
    (∫ x : ℝ^[2], W1p.value (W1p0.fiberDilateUniv β hβ u : H¹(⊤Ω[2])) x ^ 4) =
      β ^ 2 * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 := by
  have hhalf : (((2 : ℕ) : ℝ) / 2) = 1 := by norm_num
  have hae : (fun x : ℝ^[2] ↦ W1p.value (W1p0.fiberDilateUniv β hβ u : H¹(⊤Ω[2])) x ^ 4)
      =ᵐ[volume] fun x ↦ β ^ 4 * W1p.value (u : H¹(⊤Ω[2])) (β • x) ^ 4 :=
    (W1p0.value_fiberDilateUniv_ae β hβ u).mono fun x hx ↦ by
      dsimp only
      rw [hx, hhalf, Real.rpow_one, mul_pow]
  have hcomp : (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) (β • x) ^ 4) =
      (β ^ 2)⁻¹ * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 := by
    rw [Measure.integral_comp_smul_of_nonneg volume
        (fun x ↦ W1p.value (u : H¹(⊤Ω[2])) x ^ 4) β (hR := hβ.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
  have hpow : β ^ 4 * (β ^ 2)⁻¹ = β ^ 2 := by field_simp [hβ.ne']
  exact (integral_congr_ae hae).trans <|
    (integral_const_mul (β ^ 4) _).trans <|
      (congrArg (β ^ 4 * ·) hcomp).trans <|
        (mul_assoc (β ^ 4) (β ^ 2)⁻¹ _).symm.trans (congrArg (· * _) hpow)

private lemma fiberDilateUniv_smul {d : ℕ} {β : ℝ} (hβ : 0 < β) (c : ℝ) (u : H₀¹(⊤Ω[d])) :
    W1p0.fiberDilateUniv β hβ (c • u) = c • W1p0.fiberDilateUniv β hβ u := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have hsmul1 : (W1p.value ((c • u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
      c • (W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) := by
    simpa only [Submodule.coe_smul, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[d]) (p := 2) c (u : H¹(⊤Ω[d]))
  have h1 := W1p0.value_fiberDilateUniv_ae β hβ (c • u)
  have h2 := (Measure.quasiMeasurePreserving_smul (μ := volume) hβ.ne').ae_eq_comp hsmul1
  have h3 : (W1p.value ((c • W1p0.fiberDilateUniv β hβ u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) :
      ℝ^[d] → ℝ) =ᵐ[volume]
      c • (W1p.value (W1p0.fiberDilateUniv β hβ u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) := by
    simpa only [Submodule.coe_smul, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[d]) (p := 2) c
        (W1p0.fiberDilateUniv β hβ u : H¹(⊤Ω[d]))
  have h4 := W1p0.value_fiberDilateUniv_ae β hβ u
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  have hx2' : W1p.value ((c • u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) (β • x) =
      c * W1p.value (u : H¹(⊤Ω[d])) (β • x) :=
    hx2.trans (by simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul])
  have hx3' : W1p.value ((c • W1p0.fiberDilateUniv β hβ u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x =
      c * W1p.value (W1p0.fiberDilateUniv β hβ u : H¹(⊤Ω[d])) x :=
    hx3.trans (by simp only [Pi.smul_apply, smul_eq_mul])
  calc W1p.value (W1p0.fiberDilateUniv β hβ (c • u) : H¹(⊤Ω[d])) x
      = β ^ ((d : ℝ) / 2) * W1p.value ((c • u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) (β • x) := hx1
    _ = β ^ ((d : ℝ) / 2) * (c * W1p.value (u : H¹(⊤Ω[d])) (β • x)) := congrArg _ hx2'
    _ = c * (β ^ ((d : ℝ) / 2) * W1p.value (u : H¹(⊤Ω[d])) (β • x)) := by ring
    _ = c * W1p.value (W1p0.fiberDilateUniv β hβ u : H¹(⊤Ω[d])) x := congrArg _ hx4.symm
    _ = W1p.value ((c • W1p0.fiberDilateUniv β hβ u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x := hx3'.symm

private lemma fiberDilateUniv_neg {d : ℕ} {β : ℝ} (hβ : 0 < β) (u : H₀¹(⊤Ω[d])) :
    W1p0.fiberDilateUniv β hβ (-u) = -W1p0.fiberDilateUniv β hβ u := by
  simpa only [neg_one_smul] using fiberDilateUniv_smul hβ (-1) u

private lemma fiberDilateUniv_fiberDilateUniv' {d : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (u : H₀¹(⊤Ω[d])) :
    W1p0.fiberDilateUniv t₁ ht₁ (W1p0.fiberDilateUniv t₂ ht₂ u) =
      W1p0.fiberDilateUniv (t₁ * t₂) (mul_pos ht₁ ht₂) u := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have h1 := W1p0.value_fiberDilateUniv_ae t₁ ht₁ (W1p0.fiberDilateUniv t₂ ht₂ u)
  have h2 := W1p0.value_fiberDilateUniv_ae t₂ ht₂ u
  have h12 := W1p0.value_fiberDilateUniv_ae (t₁ * t₂) (mul_pos ht₁ ht₂) u
  have hmap := (Measure.quasiMeasurePreserving_smul (μ := volume) ht₁.ne').ae_eq_comp h2
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [h1, hmap, h12] with x hx1 hx2 hx12
  dsimp only [Function.comp_apply] at hx1 hx2 hx12
  rw [hx1, hx2, hx12, smul_smul, mul_comm t₂ t₁, Real.mul_rpow ht₁.le ht₂.le, mul_assoc]

private lemma fiberDilateUniv_one' {d : ℕ} (u : H₀¹(⊤Ω[d])) :
    W1p0.fiberDilateUniv 1 one_pos u = u := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have h1 := W1p0.value_fiberDilateUniv_ae 1 one_pos u
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [h1] with x hx
  rw [hx, Real.one_rpow, one_mul, one_smul]

private lemma fiberDilateUniv_inv_cancel' {d : ℕ} {t : ℝ} (ht : 0 < t) (u : H₀¹(⊤Ω[d])) :
    W1p0.fiberDilateUniv t ht (W1p0.fiberDilateUniv t⁻¹ (inv_pos.mpr ht) u) = u := by
  rw [fiberDilateUniv_fiberDilateUniv']
  have hmul : W1p0.fiberDilateUniv (t * t⁻¹) (mul_pos ht (inv_pos.mpr ht)) u =
      W1p0.fiberDilateUniv 1 one_pos u := by
    congr 1; exact mul_inv_cancel₀ ht.ne'
  rw [hmul, fiberDilateUniv_one']

private lemma fiberDilateUniv_inv_cancel_right {d : ℕ} {t : ℝ} (ht : 0 < t) (u : H₀¹(⊤Ω[d])) :
    W1p0.fiberDilateUniv t⁻¹ (inv_pos.mpr ht) (W1p0.fiberDilateUniv t ht u) = u := by
  simpa only [inv_inv] using fiberDilateUniv_inv_cancel' (inv_pos.mpr ht) u

private lemma fiberDilateUniv_translateUniv {d : ℕ} {t : ℝ} (ht : 0 < t) (y : ℝ^[d])
    (u : H₀¹(⊤Ω[d])) :
    W1p0.fiberDilateUniv t ht (W1p0.translateUniv y u) =
      W1p0.translateUniv (t⁻¹ • y) (W1p0.fiberDilateUniv t ht u) := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have h1 := W1p0.value_fiberDilateUniv_ae t ht (W1p0.translateUniv y u)
  have h2 := (Measure.quasiMeasurePreserving_smul (μ := volume) ht.ne').ae_eq_comp
    (W1p0.value_translateUniv_ae y u)
  have h3 := W1p0.value_translateUniv_ae (t⁻¹ • y) (W1p0.fiberDilateUniv t ht u)
  have h4 := (measurePreserving_sub_right (volume : Measure ℝ^[d]) (t⁻¹ • y)
    ).quasiMeasurePreserving.ae_eq_comp (W1p0.value_fiberDilateUniv_ae t ht u)
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  have hx2' : W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) (t • x) =
      W1p.value (u : H¹(⊤Ω[d])) (t • x - y) := hx2
  have hx4' : W1p.value (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[d])) (x - t⁻¹ • y) =
      t ^ ((d : ℝ) / 2) * W1p.value (u : H¹(⊤Ω[d])) (t • (x - t⁻¹ • y)) := hx4
  have harg : t • (x - t⁻¹ • y) = t • x - y := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  calc W1p.value (W1p0.fiberDilateUniv t ht (W1p0.translateUniv y u) : H¹(⊤Ω[d])) x
      = t ^ ((d : ℝ) / 2) * W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) (t • x) := hx1
    _ = t ^ ((d : ℝ) / 2) * W1p.value (u : H¹(⊤Ω[d])) (t • x - y) := congrArg _ hx2'
    _ = t ^ ((d : ℝ) / 2) * W1p.value (u : H¹(⊤Ω[d])) (t • (x - t⁻¹ • y)) := by rw [harg]
    _ = W1p.value (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[d])) (x - t⁻¹ • y) := hx4'.symm
    _ = W1p.value (W1p0.translateUniv (t⁻¹ • y) (W1p0.fiberDilateUniv t ht u) : H¹(⊤Ω[d])) x :=
        hx3.symm

private lemma translateUniv_inv_cancel {d : ℕ} (y : ℝ^[d]) (u : H₀¹(⊤Ω[d])) :
    W1p0.translateUniv (-y) (W1p0.translateUniv y u) = u := by
  simpa only [W1p0.translateUniv_symm] using (W1p0.translateUniv y).symm_apply_apply u

private lemma translateUniv_smul {d : ℕ} (y : ℝ^[d]) (c : ℝ) (u : H₀¹(⊤Ω[d])) :
    W1p0.translateUniv y (c • u) = c • W1p0.translateUniv y u := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have hsmul1 : (W1p.value ((c • u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
      c • (W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) := by
    simpa only [Submodule.coe_smul, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[d]) (p := 2) c (u : H¹(⊤Ω[d]))
  have h1 := W1p0.value_translateUniv_ae y (c • u)
  have h2 := (measurePreserving_sub_right (volume : Measure ℝ^[d]) y
    ).quasiMeasurePreserving.ae_eq_comp hsmul1
  have h3 : (W1p.value ((c • W1p0.translateUniv y u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) : ℝ^[d] → ℝ)
      =ᵐ[volume] c • (W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) := by
    simpa only [Submodule.coe_smul, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[d]) (p := 2) c
        (W1p0.translateUniv y u : H¹(⊤Ω[d]))
  have h4 := W1p0.value_translateUniv_ae y u
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  have hx2' : W1p.value ((c • u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) (x - y) =
      c * W1p.value (u : H¹(⊤Ω[d])) (x - y) :=
    hx2.trans (by simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul])
  have hx3' : W1p.value ((c • W1p0.translateUniv y u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x =
      c * W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x :=
    hx3.trans (by simp only [Pi.smul_apply, smul_eq_mul])
  calc W1p.value (W1p0.translateUniv y (c • u) : H¹(⊤Ω[d])) x
      = W1p.value ((c • u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) (x - y) := hx1
    _ = c * W1p.value (u : H¹(⊤Ω[d])) (x - y) := hx2'
    _ = c * W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x := congrArg _ hx4.symm
    _ = W1p.value ((c • W1p0.translateUniv y u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x := hx3'.symm

private lemma ae_comp_smul_pos {d : ℕ} {P : ℝ^[d] → Prop} {β : ℝ} (hβ : 0 < β)
    (h : ∀ᵐ x : ℝ^[d], P x) : ∀ᵐ x : ℝ^[d], P (β • x) := by
  rw [ae_iff] at h ⊢
  change (volume : Measure ℝ^[d]) ((fun x : ℝ^[d] ↦ β • x) ⁻¹' {z : ℝ^[d] | ¬ P z}) = 0
  rw [Measure.addHaar_preimage_smul volume hβ.ne', h, mul_zero]

private lemma ae_comp_sub_right {d : ℕ} {P : ℝ^[d] → Prop} (y : ℝ^[d])
    (h : ∀ᵐ x : ℝ^[d], P x) : ∀ᵐ x : ℝ^[d], P (x - y) := by
  rw [ae_iff] at h ⊢
  exact (measurePreserving_sub_right (volume : Measure ℝ^[d]) y
    ).quasiMeasurePreserving.preimage_null h

private lemma value_fiberDilateUniv_ae_nonneg {d : ℕ} {β : ℝ} (hβ : 0 < β) {u : H₀¹(⊤Ω[d])}
    (hu : ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (u : H¹(⊤Ω[d])) x) :
    ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (W1p0.fiberDilateUniv β hβ u : H¹(⊤Ω[d])) x := by
  have hcomp := ae_comp_smul_pos hβ hu
  filter_upwards [W1p0.value_fiberDilateUniv_ae β hβ u, hcomp] with x hx1 hx2
  rw [hx1]
  exact mul_nonneg (Real.rpow_nonneg hβ.le _) hx2

private lemma value_translateUniv_ae_nonneg {d : ℕ} (y : ℝ^[d]) {u : H₀¹(⊤Ω[d])}
    (hu : ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (u : H¹(⊤Ω[d])) x) :
    ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x := by
  have hcomp := ae_comp_sub_right y hu
  filter_upwards [W1p0.value_translateUniv_ae y u, hcomp] with x hx1 hx2
  rw [hx1]
  exact hx2

private lemma not_neg_ae_nonneg_of_mem_massSphere {d : ℕ} {w : H₀¹(⊤Ω[d])}
    (hw_mem : w ∈ massSphere ⊤Ω[d] 1)
    (hw_nn : ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (w : H¹(⊤Ω[d])) x)
    (hnw_nn : ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value ((-w : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x) : False := by
  have hneg_ae : (W1p.value ((-w : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
      -(W1p.value (w : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) := by
    simpa only [Submodule.coe_neg, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_neg_ae (w : H¹(⊤Ω[d]))
  have hw0 : W1p.value (w : H¹(⊤Ω[d])) = 0 := by
    apply Lp.ext
    have hz : (0 : Lp ℝ 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d]))) =ᵐ[volume] 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d]))
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hw_nn, hnw_nn, hneg_ae, hz] with x hx1 hx2 hx3 hzx
    rw [hzx, Pi.zero_apply]
    have hx3' : W1p.value ((-w : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x =
        -W1p.value (w : H¹(⊤Ω[d])) x := hx3.trans (Pi.neg_apply _ _)
    linarith [show 0 ≤ -W1p.value (w : H¹(⊤Ω[d])) x from hx3' ▸ hx2]
  have hnorm := mem_massSphere_iff.mp hw_mem
  rw [hw0, norm_zero] at hnorm
  norm_num at hnorm

private lemma weinsteinGroundState_nehari_classification {z : H₀¹(⊤Ω[2])}
    (hz_neh : IsMassNehariMember ⊤Ω[2] (2 + 4 / ((2 : ℕ) : ℝ)) 1 0 z)
    (hz_act : autonomousAction ⊤Ω[2] (2 + 4 / ((2 : ℕ) : ℝ)) 1 z = (1 / 2 : ℝ) * aStar) :
    ∃ y : ℝ^[2], z = W1p0.translateUniv y (weinsteinGroundState 2 (by decide)) ∨
      z = -W1p0.translateUniv y (weinsteinGroundState 2 (by decide)) :=
  (kwong_fixedFreq_uniqueness_proof
    (isEnergySubcritical_massCritical (by decide : 1 ≤ 2)) one_pos).elim fun w hw₀ ↦
    hw₀.elim fun _ hw ↦
      hw.2.2.2.2.2.2.1 (weinsteinGroundState 2 (by decide))
        (weinsteinGroundState_ne_zero (by decide))
        (weinsteinGroundState_ae_nonneg (by decide))
        (weinsteinGroundState_isAutonomousLimitSol (by decide)) |>.elim fun y₀ hy₀ ↦ by
      have hw_eq : w = W1p0.translateUniv (-y₀) (weinsteinGroundState 2 (by decide)) :=
        (translateUniv_inv_cancel y₀ w).symm.trans (congrArg (W1p0.translateUniv (-y₀)) hy₀.symm)
      have hw_act : autonomousAction ⊤Ω[2] (2 + 4 / ((2 : ℕ) : ℝ)) 1 w = (1 / 2 : ℝ) * aStar := by
        rw [hw_eq, autonomousAction_translateUniv,
          weinsteinGroundState_autonomousAction (by decide), aStar_def]
      exact ((hw.2.2.2.2.2.2.2 z hz_neh).2.mp (hz_act.trans hw_act.symm)).elim fun y₁ hy₁ ↦
        ⟨y₁ + (-y₀), hy₁.elim
          (fun hpos ↦ Or.inl (hpos.trans ((congrArg (W1p0.translateUniv y₁) hw_eq).trans
            (W1p0.translateUniv_translateUniv y₁ (-y₀) (weinsteinGroundState 2 (by decide))))))
          (fun hneg ↦ Or.inr (hneg.trans (congrArg Neg.neg
            ((congrArg (W1p0.translateUniv y₁) hw_eq).trans
              (W1p0.translateUniv_translateUniv y₁ (-y₀) (weinsteinGroundState 2 (by decide)))))))⟩

/-- Sharpness of the 2D Weinstein constant $a_*$: for any $C > a_*$, the normalized ground state
$Q_0$ witnesses $\|\nabla u\|_{L^2(\mathbb{R}^2)}^2 < \frac{C}{2} \int_{\mathbb{R}^2} u^4$. -/
theorem aStar_sharp (C : ℝ) (hC : aStar < C) :
    ∃ u : H₀¹(⊤Ω[2]), u ∈ massSphere ⊤Ω[2] 1 ∧
      ‖W1p.gradient (u : H¹(⊤Ω[2]))‖ ^ 2 <
        (C / 2) * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 := by
  refine ⟨weinsteinNormalizedGroundState, weinsteinNormalizedGroundState_mem_massSphere, ?_⟩
  rw [weinsteinNormalizedGroundState_norm_gradient_sq,
    weinsteinNormalizedGroundState_integral_pow_four]
  have haS : 0 < aStar := aStar_pos
  have hrhs : (C / 2) * (2 / aStar) = C / aStar := by field_simp [haS.ne']
  rw [hrhs, lt_div_iff₀ haS, one_mul]
  exact hC

private lemma norm_value_smul_of_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (u : H₀¹(⊤Ω[d])) :
    ‖W1p.value ((c • u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖ =
      c * ‖W1p.value (u : H¹(⊤Ω[d]))‖ := by
  rw [Submodule.coe_smul, W1p.value_smul (mu := volume) (Omega := ⊤Ω[d]) (p := 2),
    norm_smul, Real.norm_of_nonneg hc.le]

private lemma norm_value_smul_real {d : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[d])) :
    ‖W1p.value ((c • u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖ =
      |c| * ‖W1p.value (u : H¹(⊤Ω[d]))‖ := by
  rw [Submodule.coe_smul, W1p.value_smul (mu := volume) (Omega := ⊤Ω[d]) (p := 2),
    norm_smul, Real.norm_eq_abs]

private lemma norm_gradient_smul_of_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (u : H₀¹(⊤Ω[d])) :
    ‖W1p.gradient ((c • u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖ =
      c * ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ := by
  rw [Submodule.coe_smul, W1p.gradient_smul (mu := volume) (Omega := ⊤Ω[d]) (p := 2),
    norm_smul, Real.norm_of_nonneg hc.le]

private lemma one_smul_w1p0 {d : ℕ} (u : H₀¹(⊤Ω[d])) : (1 : ℝ) • u = u := one_smul ℝ u

private lemma neg_one_smul_w1p0 {d : ℕ} (u : H₀¹(⊤Ω[d])) : (-1 : ℝ) • u = -u := neg_one_smul ℝ u

private lemma smul_inv_smul_w1p0 {d : ℕ} {c : ℝ} (hc : c ≠ 0) (u : H₀¹(⊤Ω[d])) :
    c⁻¹ • (c • u) = u := by
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma neg_smul_inv_smul_w1p0 {d : ℕ} {c : ℝ} (hc : c ≠ 0) (u : H₀¹(⊤Ω[d])) :
    (-c⁻¹) • (-(c • u)) = u := by
  rw [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma weinstein_nehari_of_norms {z : H₀¹(⊤Ω[2])}
    (hz_val : ‖W1p.value (z : H¹(⊤Ω[2]))‖ = √aStar)
    (hz_grad : ‖W1p.gradient (z : H¹(⊤Ω[2]))‖ = √aStar)
    (hz_i4 : (∫ x : ℝ^[2], W1p.value (z : H¹(⊤Ω[2])) x ^ 4) = 2 * aStar) :
    ∃ y : ℝ^[2], z = W1p0.translateUniv y (weinsteinGroundState 2 (by decide)) ∨
      z = -W1p0.translateUniv y (weinsteinGroundState 2 (by decide)) := by
  have haS_pos := aStar_pos
  have haS_sqrt : 0 < √aStar := Real.sqrt_pos.mpr haS_pos
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, Submodule.coe_zero, W1p.value_zero, norm_zero] at hz_val
    exact haS_sqrt.ne' hz_val.symm
  have hz_int : Integrable (fun x : ℝ^[2] ↦
      |W1p.value (z : H¹(⊤Ω[2])) x| ^ (2 + 4 / ((2 : ℕ) : ℝ))) (volume.restrict ⊤Ω[2]) := by
    have h4 : (fun x : ℝ^[2] ↦ |W1p.value (z : H¹(⊤Ω[2])) x| ^ (2 + 4 / ((2 : ℕ) : ℝ))) =
        fun x ↦ W1p.value (z : H¹(⊤Ω[2])) x ^ 4 := by
      ext x; rw [show (2 : ℝ) + 4 / ((2 : ℕ) : ℝ) = 4 by norm_num, abs_rpow_four_eq']
    rw [h4]
    exact (integrable_pow_four_value (by decide) (by decide) z).integrableOn
  have hz_rpow4 : (∫ x : ℝ^[2], |W1p.value (z : H¹(⊤Ω[2])) x| ^ (2 + 4 / ((2 : ℕ) : ℝ))) =
      2 * aStar := by
    have hp4 : (2 : ℝ) + 4 / ((2 : ℕ) : ℝ) = 4 := by norm_num
    have hint_eq : (∫ x : ℝ^[2], |W1p.value (z : H¹(⊤Ω[2])) x| ^ (2 + 4 / ((2 : ℕ) : ℝ))) =
        ∫ x : ℝ^[2], W1p.value (z : H¹(⊤Ω[2])) x ^ 4 :=
      integral_congr_ae (Eventually.of_forall fun x ↦
        (congrArg (fun p : ℝ ↦ |W1p.value (z : H¹(⊤Ω[2])) x| ^ p) hp4).trans
          (abs_rpow_four_eq' _))
    exact hint_eq.trans hz_i4
  have hz_neh : IsMassNehariMember ⊤Ω[2] (2 + 4 / ((2 : ℕ) : ℝ)) 1 0 z := by
    refine isMassNehariMember_iff.mpr ⟨hz_ne, by simp, hz_int, ?_⟩
    simp only [one_mul, Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top,
      setIntegral_univ]
    rw [hz_grad, hz_val, hz_rpow4, Real.sq_sqrt haS_pos.le]
    ring
  have hz_act : autonomousAction ⊤Ω[2] (2 + 4 / ((2 : ℕ) : ℝ)) 1 z = (1 / 2 : ℝ) * aStar := by
    rw [autonomousAction_def, autonomousEnergy_def]
    simp only [Opens.coe_top, setIntegral_univ]
    rw [hz_grad, hz_val, hz_rpow4, Real.sq_sqrt haS_pos.le]
    norm_num
    ring
  exact weinsteinGroundState_nehari_classification hz_neh hz_act

private lemma weinsteinOptimizer_z_orbit {v : H₀¹(⊤Ω[2])} {c₁ β₁ : ℝ}
    (hc₁_pos : 0 < c₁) (hβ₁_pos : 0 < β₁)
    (hc₁_def : c₁ = ‖W1p.value (v : H¹(⊤Ω[2]))‖⁻¹)
    (hβ₁_def : β₁ = (c₁ * ‖W1p.gradient (v : H¹(⊤Ω[2]))‖)⁻¹)
    (hv_ne : v ≠ 0)
    (hv_eq : (aStar / 2) * (∫ x : ℝ^[2], W1p.value (v : H¹(⊤Ω[2])) x ^ 4) =
      ‖W1p.gradient (v : H¹(⊤Ω[2]))‖ ^ 2 * ‖W1p.value (v : H¹(⊤Ω[2]))‖ ^ 2) :
    ∃ y : ℝ^[2],
      √aStar • W1p0.fiberDilateUniv β₁ hβ₁_pos (c₁ • v) =
          W1p0.translateUniv y (weinsteinGroundState 2 (by decide)) ∨
        √aStar • W1p0.fiberDilateUniv β₁ hβ₁_pos (c₁ • v) =
          -W1p0.translateUniv y (weinsteinGroundState 2 (by decide)) := by
  have hn_pos : 0 < ‖W1p.value (v : H¹(⊤Ω[2]))‖ := norm_value_pos_of_ne_zero hv_ne
  have hg_pos : 0 < ‖W1p.gradient (v : H¹(⊤Ω[2]))‖ := norm_gradient_pos_of_ne_zero_2d hv_ne
  have haS_pos := aStar_pos
  have haS_sqrt : 0 < √aStar := Real.sqrt_pos.mpr haS_pos
  have h1_val : ‖W1p.value ((c₁ • v : H₀¹(⊤Ω[2])) : H¹(⊤Ω[2]))‖ = 1 :=
    (norm_value_smul_of_pos hc₁_pos v).trans
      (by rw [hc₁_def, inv_mul_cancel₀ hn_pos.ne'])
  have h1_grad : ‖W1p.gradient ((c₁ • v : H₀¹(⊤Ω[2])) : H¹(⊤Ω[2]))‖ =
      c₁ * ‖W1p.gradient (v : H¹(⊤Ω[2]))‖ :=
    norm_gradient_smul_of_pos hc₁_pos v
  have hz_val : ‖W1p.value ((√aStar • W1p0.fiberDilateUniv β₁ hβ₁_pos (c₁ • v) :
        H₀¹(⊤Ω[2])) : H¹(⊤Ω[2]))‖ = √aStar := by
    rw [norm_value_smul_of_pos haS_sqrt, W1p0.norm_value_fiberDilateUniv, h1_val, mul_one]
  have hz_grad : ‖W1p.gradient ((√aStar • W1p0.fiberDilateUniv β₁ hβ₁_pos (c₁ • v) :
        H₀¹(⊤Ω[2])) : H¹(⊤Ω[2]))‖ = √aStar := by
    rw [norm_gradient_smul_of_pos haS_sqrt, W1p0.norm_gradient_fiberDilateUniv, h1_grad,
      hβ₁_def, inv_mul_cancel₀ (mul_ne_zero hc₁_pos.ne' hg_pos.ne'), mul_one]
  have hz_i4 : (∫ x : ℝ^[2], W1p.value ((√aStar • W1p0.fiberDilateUniv β₁ hβ₁_pos (c₁ • v) :
        H₀¹(⊤Ω[2])) : H¹(⊤Ω[2])) x ^ 4) = 2 * aStar := by
    rw [integral_pow_four_smul, integral_pow_four_fiberDilateUniv_2d, integral_pow_four_smul]
    have hi4_eq : (∫ x : ℝ^[2], W1p.value (v : H¹(⊤Ω[2])) x ^ 4) =
        2 * ‖W1p.gradient (v : H¹(⊤Ω[2]))‖ ^ 2 * ‖W1p.value (v : H¹(⊤Ω[2]))‖ ^ 2 / aStar := by
      field_simp [haS_pos.ne']; linarith
    have hsq4 : (√aStar) ^ 4 = aStar ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt haS_pos.le]
    rw [hi4_eq, hβ₁_def, hc₁_def, hsq4]
    field_simp [haS_pos.ne', hn_pos.ne', hg_pos.ne']
  exact weinstein_nehari_of_norms hz_val hz_grad hz_i4

private lemma weinsteinGroundState_eq_smul_normalized :
    weinsteinGroundState 2 (by decide) = √aStar • weinsteinNormalizedGroundState := by
  have haS_sqrt : 0 < √aStar := Real.sqrt_pos.mpr aStar_pos
  refine (W1p0.ext_value (p := 2) (Lp.ext ?_)).symm
  have h1 : (W1p.value ((√aStar • weinsteinNormalizedGroundState : H₀¹(⊤Ω[2])) :
        H¹(⊤Ω[2])) : ℝ^[2] → ℝ) =ᵐ[volume]
      √aStar • (W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) : ℝ^[2] → ℝ) := by
    simpa only [Submodule.coe_smul, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[2]) (p := 2) √aStar
        (weinsteinNormalizedGroundState : H¹(⊤Ω[2]))
  have h2 : (W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) : ℝ^[2] → ℝ) =ᵐ[volume]
      (√aStar)⁻¹ • (W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2])) : ℝ^[2] → ℝ) := by
    rw [weinsteinNormalizedGroundState_def]
    simpa only [Submodule.coe_smul, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[2]) (p := 2) (√aStar)⁻¹
        (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2]))
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [h1, h2] with x hx1 hx2
  have hx1' : W1p.value ((√aStar • weinsteinNormalizedGroundState : H₀¹(⊤Ω[2])) :
        H¹(⊤Ω[2])) x = √aStar * W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x :=
    hx1.trans (by simp only [Pi.smul_apply, smul_eq_mul])
  have hx2' : W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x =
      (√aStar)⁻¹ * W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2])) x :=
    hx2.trans (by simp only [Pi.smul_apply, smul_eq_mul])
  rw [hx1', hx2', ← mul_assoc, mul_inv_cancel₀ haS_sqrt.ne', one_mul]

private lemma smul_right_injective_w1p0 {d : ℕ} {c : ℝ} (hc : c ≠ 0) {u v : H₀¹(⊤Ω[d])}
    (h : c • u = c • v) : u = v :=
  smul_right_injective H₀¹(⊤Ω[d]) hc h

private lemma smul_neg_w1p0 {d : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[d])) :
    -(c • u) = c • (-u) :=
  (smul_neg c u).symm

private lemma weinsteinOptimizer_unscale {v : H₀¹(⊤Ω[2])} {c₁ β₁ : ℝ}
    (hc₁_pos : 0 < c₁) (hβ₁_pos : 0 < β₁) {y : ℝ^[2]}
    (hy : √aStar • W1p0.fiberDilateUniv β₁ hβ₁_pos (c₁ • v) =
        W1p0.translateUniv y (weinsteinGroundState 2 (by decide)) ∨
      √aStar • W1p0.fiberDilateUniv β₁ hβ₁_pos (c₁ • v) =
        -W1p0.translateUniv y (weinsteinGroundState 2 (by decide))) :
    ∃ (c β : ℝ) (hβ : 0 < β) (y' : ℝ^[2]), c ≠ 0 ∧
      v = c • W1p0.translateUniv y' (W1p0.fiberDilateUniv β hβ weinsteinNormalizedGroundState) := by
  have haS_sqrt : 0 < √aStar := Real.sqrt_pos.mpr aStar_pos
  have hv₂_eq : W1p0.fiberDilateUniv β₁ hβ₁_pos (c₁ • v) =
        W1p0.translateUniv y weinsteinNormalizedGroundState ∨
      W1p0.fiberDilateUniv β₁ hβ₁_pos (c₁ • v) =
        -W1p0.translateUniv y weinsteinNormalizedGroundState := by
    rcases hy with hpos | hneg
    · refine Or.inl ?_
      have hpos' : √aStar • W1p0.fiberDilateUniv β₁ hβ₁_pos (c₁ • v) =
          W1p0.translateUniv y (√aStar • weinsteinNormalizedGroundState) :=
        hpos.trans (congrArg (W1p0.translateUniv y) weinsteinGroundState_eq_smul_normalized)
      exact smul_right_injective_w1p0 haS_sqrt.ne'
        (hpos'.trans (translateUniv_smul y √aStar weinsteinNormalizedGroundState))
    · refine Or.inr ?_
      have hneg' : √aStar • W1p0.fiberDilateUniv β₁ hβ₁_pos (c₁ • v) =
          -W1p0.translateUniv y (√aStar • weinsteinNormalizedGroundState) :=
        hneg.trans (congrArg (fun u ↦ -(W1p0.translateUniv y u))
          weinsteinGroundState_eq_smul_normalized)
      exact smul_right_injective_w1p0 haS_sqrt.ne'
        (hneg'.trans ((congrArg Neg.neg
          (translateUniv_smul y √aStar weinsteinNormalizedGroundState)).trans
            (smul_neg_w1p0 √aStar (W1p0.translateUniv y weinsteinNormalizedGroundState))))
  have hinv_tr : W1p0.fiberDilateUniv β₁⁻¹ (inv_pos.mpr hβ₁_pos)
        (W1p0.translateUniv y weinsteinNormalizedGroundState) =
      W1p0.translateUniv (β₁ • y) (W1p0.fiberDilateUniv β₁⁻¹ (inv_pos.mpr hβ₁_pos)
        weinsteinNormalizedGroundState) :=
    (fiberDilateUniv_translateUniv (inv_pos.mpr hβ₁_pos) y
      weinsteinNormalizedGroundState).trans
        (congrArg (fun s ↦ W1p0.translateUniv (s • y)
          (W1p0.fiberDilateUniv β₁⁻¹ (inv_pos.mpr hβ₁_pos) weinsteinNormalizedGroundState))
          (inv_inv β₁))
  rcases hv₂_eq with hpos | hneg
  · have h0 := congrArg (W1p0.fiberDilateUniv β₁⁻¹ (inv_pos.mpr hβ₁_pos)) hpos
    have hv₁ := (fiberDilateUniv_inv_cancel_right hβ₁_pos (c₁ • v)).symm.trans (h0.trans hinv_tr)
    refine ⟨c₁⁻¹, β₁⁻¹, inv_pos.mpr hβ₁_pos, β₁ • y, inv_ne_zero hc₁_pos.ne', ?_⟩
    exact (smul_inv_smul_w1p0 hc₁_pos.ne' v).symm.trans (congrArg (c₁⁻¹ • ·) hv₁)
  · have h0 := congrArg (W1p0.fiberDilateUniv β₁⁻¹ (inv_pos.mpr hβ₁_pos)) hneg
    have hv₁ := (fiberDilateUniv_inv_cancel_right hβ₁_pos (c₁ • v)).symm.trans
      (h0.trans ((fiberDilateUniv_neg (inv_pos.mpr hβ₁_pos)
          (W1p0.translateUniv y weinsteinNormalizedGroundState)).trans
        (congrArg Neg.neg hinv_tr)))
    refine ⟨-c₁⁻¹, β₁⁻¹, inv_pos.mpr hβ₁_pos, β₁ • y,
      neg_ne_zero.mpr (inv_ne_zero hc₁_pos.ne'), ?_⟩
    exact (neg_smul_inv_smul_w1p0 hc₁_pos.ne' v).symm.trans
      (congrArg ((-c₁⁻¹) • ·) (neg_eq_iff_eq_neg.mpr hv₁))

/-- Complete classification of nonzero optimizers of the 2D Weinstein Gagliardo--Nirenberg
inequality: every optimizer $v \in H^1(\mathbb{R}^2)$ is of the form
$v = c T_y (Q_0)_\beta$ with $c \ne 0$, $\beta > 0$, and $y \in \mathbb{R}^2$. -/
theorem weinsteinOptimizer_classification {v : H₀¹(⊤Ω[2])} (hv : IsWeinsteinOptimizer v) :
    ∃ (c β : ℝ) (hβ : 0 < β) (y : ℝ^[2]), c ≠ 0 ∧
      v = c • W1p0.translateUniv y (W1p0.fiberDilateUniv β hβ weinsteinNormalizedGroundState) := by
  have hv_pair := isWeinsteinOptimizer_iff.mp hv
  have hv_ne : v ≠ 0 := hv_pair.1
  have hn_pos : 0 < ‖W1p.value (v : H¹(⊤Ω[2]))‖ := norm_value_pos_of_ne_zero hv_ne
  have hg_pos : 0 < ‖W1p.gradient (v : H¹(⊤Ω[2]))‖ := norm_gradient_pos_of_ne_zero_2d hv_ne
  have hc₁_pos : 0 < ‖W1p.value (v : H¹(⊤Ω[2]))‖⁻¹ := inv_pos.mpr hn_pos
  have hβ₁_pos : 0 < (‖W1p.value (v : H¹(⊤Ω[2]))‖⁻¹ * ‖W1p.gradient (v : H¹(⊤Ω[2]))‖)⁻¹ :=
    inv_pos.mpr (mul_pos hc₁_pos hg_pos)
  exact (weinsteinOptimizer_z_orbit hc₁_pos hβ₁_pos rfl rfl hv_ne hv_pair.2).elim fun y hy ↦
    weinsteinOptimizer_unscale hc₁_pos hβ₁_pos hy

private lemma abs_eq_one_of_eq_smul_unit {v w : H₀¹(⊤Ω[2])} {c : ℝ}
    (hv : v ∈ massSphere ⊤Ω[2] 1) (hw : w ∈ massSphere ⊤Ω[2] 1) (heq : v = c • w) :
    v = w ∨ v = -w := by
  have h1 : ‖W1p.value (v : H¹(⊤Ω[2]))‖ = |c| * ‖W1p.value (w : H¹(⊤Ω[2]))‖ :=
    (congrArg (fun z : H₀¹(⊤Ω[2]) ↦ ‖W1p.value (z : H¹(⊤Ω[2]))‖) heq).trans
      (norm_value_smul_real c w)
  rw [mem_massSphere_iff.mp hv, mem_massSphere_iff.mp hw, mul_one] at h1
  rcases (abs_eq zero_le_one).mp h1.symm with hc1 | hcm1
  · exact Or.inl (heq.trans ((congrArg (· • w) hc1).trans (one_smul_w1p0 w)))
  · exact Or.inr (heq.trans ((congrArg (· • w) hcm1).trans (neg_one_smul_w1p0 w)))

/-- Classification of unit-mass optimizers of the 2D Weinstein inequality: every optimizer
$v \in S_1(\mathbb{R}^2)$ satisfies $v = \pm T_y (Q_0)_\beta$ for some $\beta > 0$ and
$y \in \mathbb{R}^2$. -/
theorem weinsteinOptimizer_unitMass_classification {v : H₀¹(⊤Ω[2])}
    (hv_mem : v ∈ massSphere ⊤Ω[2] 1) (hv_opt : IsWeinsteinOptimizer v) :
    ∃ (β : ℝ) (hβ : 0 < β) (y : ℝ^[2]),
      v = W1p0.translateUniv y (W1p0.fiberDilateUniv β hβ weinsteinNormalizedGroundState) ∨
        v = -W1p0.translateUniv y (W1p0.fiberDilateUniv β hβ weinsteinNormalizedGroundState) :=
  (weinsteinOptimizer_classification hv_opt).elim fun _ hc ↦
    hc.elim fun β hβ_rest ↦ hβ_rest.elim fun hβ hy_rest ↦ hy_rest.elim fun y hpair ↦
      ⟨β, hβ, y, abs_eq_one_of_eq_smul_unit hv_mem
        ((translateUniv_mem_massSphere_iff y).mpr
          ((fiberDilateUniv_mem_massSphere_iff β hβ).mpr
            weinsteinNormalizedGroundState_mem_massSphere))
        hpair.2⟩

/-- Classification of a.e.-nonnegative unit-mass optimizers of the 2D Weinstein inequality:
every nonnegative unit-mass optimizer has the form $v = T_y (Q_0)_\beta$ with $\beta > 0$ and
$y \in \mathbb{R}^2$. -/
theorem weinsteinOptimizer_unitMass_nonneg_classification {v : H₀¹(⊤Ω[2])}
    (hv_mem : v ∈ massSphere ⊤Ω[2] 1) (hv_opt : IsWeinsteinOptimizer v)
    (hv_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (v : H¹(⊤Ω[2])) x) :
    ∃ (β : ℝ) (hβ : 0 < β) (y : ℝ^[2]),
      v = W1p0.translateUniv y (W1p0.fiberDilateUniv β hβ weinsteinNormalizedGroundState) :=
  (weinsteinOptimizer_unitMass_classification hv_mem hv_opt).elim fun β hβ_rest ↦
    hβ_rest.elim fun hβ hy_rest ↦ hy_rest.elim fun y hdisj ↦ hdisj.elim
      (fun hpos ↦ ⟨β, hβ, y, hpos⟩)
      (fun hneg ↦ by
        let w := W1p0.translateUniv y (W1p0.fiberDilateUniv β hβ weinsteinNormalizedGroundState)
        have hw_mem : w ∈ massSphere ⊤Ω[2] 1 :=
          (translateUniv_mem_massSphere_iff y).mpr
            ((fiberDilateUniv_mem_massSphere_iff β hβ).mpr
              weinsteinNormalizedGroundState_mem_massSphere)
        have hw_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (w : H¹(⊤Ω[2])) x :=
          value_translateUniv_ae_nonneg y
            (value_fiberDilateUniv_ae_nonneg hβ weinsteinNormalizedGroundState_ae_nonneg)
        have hnw_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value ((-w : H₀¹(⊤Ω[2])) : H¹(⊤Ω[2])) x := by
          rw [← hneg]
          exact hv_nn
        exact False.elim (not_neg_ae_nonneg_of_mem_massSphere hw_mem hw_nn hnw_nn))

private lemma orbit_invert_rel {Q₀ v w : H₀¹(⊤Ω[2])} {β₀ β₁ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁)
    {y₀ y₁ : ℝ^[2]}
    (hQ₀ : Q₀ = W1p0.translateUniv y₀ (W1p0.fiberDilateUniv β₀ hβ₀ w))
    (hv : v = W1p0.translateUniv y₁ (W1p0.fiberDilateUniv β₁ hβ₁ w)) :
    v = W1p0.translateUniv (y₁ - (β₀ * β₁⁻¹) • y₀)
      (W1p0.fiberDilateUniv (β₁ * β₀⁻¹) (mul_pos hβ₁ (inv_pos.mpr hβ₀)) Q₀) := by
  have htr : W1p0.fiberDilateUniv β₀ hβ₀ w = W1p0.translateUniv (-y₀) Q₀ :=
    (translateUniv_inv_cancel y₀ (W1p0.fiberDilateUniv β₀ hβ₀ w)).symm.trans
      (congrArg (W1p0.translateUniv (-y₀)) hQ₀.symm)
  have hw_eq : w = W1p0.fiberDilateUniv β₀⁻¹ (inv_pos.mpr hβ₀) (W1p0.translateUniv (-y₀) Q₀) :=
    (fiberDilateUniv_inv_cancel_right hβ₀ w).symm.trans
      (congrArg (W1p0.fiberDilateUniv β₀⁻¹ (inv_pos.mpr hβ₀)) htr)
  have hβ_pos : 0 < β₁ * β₀⁻¹ := mul_pos hβ₁ (inv_pos.mpr hβ₀)
  have h1 : W1p0.fiberDilateUniv β₁ hβ₁ w =
      W1p0.fiberDilateUniv (β₁ * β₀⁻¹) hβ_pos (W1p0.translateUniv (-y₀) Q₀) :=
    (congrArg (W1p0.fiberDilateUniv β₁ hβ₁) hw_eq).trans
      (fiberDilateUniv_fiberDilateUniv' hβ₁ (inv_pos.mpr hβ₀) (W1p0.translateUniv (-y₀) Q₀))
  have h2 : W1p0.fiberDilateUniv (β₁ * β₀⁻¹) hβ_pos (W1p0.translateUniv (-y₀) Q₀) =
      W1p0.translateUniv (-((β₀ * β₁⁻¹) • y₀)) (W1p0.fiberDilateUniv (β₁ * β₀⁻¹) hβ_pos Q₀) := by
    have htr2 := fiberDilateUniv_translateUniv hβ_pos (-y₀) Q₀
    have hcoef : (β₁ * β₀⁻¹)⁻¹ • (-y₀) = -((β₀ * β₁⁻¹) • y₀) := by
      rw [smul_neg, mul_inv, inv_inv, mul_comm β₀ β₁⁻¹]
    exact htr2.trans (congrArg (fun z ↦ W1p0.translateUniv z _) hcoef)
  have hcomp : W1p0.fiberDilateUniv β₁ hβ₁ w =
      W1p0.translateUniv (-((β₀ * β₁⁻¹) • y₀)) (W1p0.fiberDilateUniv (β₁ * β₀⁻¹) hβ_pos Q₀) :=
    h1.trans h2
  exact hv.trans ((congrArg (W1p0.translateUniv y₁) hcomp).trans
    ((W1p0.translateUniv_translateUniv y₁ (-((β₀ * β₁⁻¹) • y₀)) _).trans
      (congrArg (fun z ↦ W1p0.translateUniv z _) (sub_eq_add_neg y₁ _).symm)))

/-- Relative classification of unit-mass optimizers of the 2D Weinstein inequality: given any
unit-mass optimizer $Q_0$, every unit-mass optimizer $v$ satisfies $v = \pm T_y (Q_0)_\beta$ for
some $\beta > 0$ and $y \in \mathbb{R}^2$. -/
theorem weinsteinOptimizer_unitMass_relative {Q₀ v : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    (hv_mem : v ∈ massSphere ⊤Ω[2] 1) (hv_opt : IsWeinsteinOptimizer v) :
    ∃ (β : ℝ) (hβ : 0 < β) (y : ℝ^[2]),
      v = W1p0.translateUniv y (W1p0.fiberDilateUniv β hβ Q₀) ∨
        v = -W1p0.translateUniv y (W1p0.fiberDilateUniv β hβ Q₀) :=
  (weinsteinOptimizer_unitMass_classification hQ₀_mem hQ₀_opt).elim fun β₀ hβ₀_rest ↦
    hβ₀_rest.elim fun hβ₀ hy₀_rest ↦ hy₀_rest.elim fun y₀ hQ₀_disj ↦
      (weinsteinOptimizer_unitMass_classification hv_mem hv_opt).elim fun β₁ hβ₁_rest ↦
        hβ₁_rest.elim fun hβ₁ hy₁_rest ↦ hy₁_rest.elim fun y₁ hv_disj ↦ by
          let β := β₁ * β₀⁻¹
          have hβ : 0 < β := mul_pos hβ₁ (inv_pos.mpr hβ₀)
          let y := y₁ - (β₀ * β₁⁻¹) • y₀
          refine ⟨β, hβ, y, ?_⟩
          have hfn : ∀ (u : H₀¹(⊤Ω[2])),
              W1p0.translateUniv y (W1p0.fiberDilateUniv β hβ (-u)) =
                -W1p0.translateUniv y (W1p0.fiberDilateUniv β hβ u) := fun u ↦
            (congrArg (W1p0.translateUniv y) (fiberDilateUniv_neg hβ u)).trans (map_neg _ _)
          rcases hQ₀_disj with hQ₀_pos | hQ₀_neg <;> rcases hv_disj with hv_pos | hv_neg
          · exact Or.inl (orbit_invert_rel hβ₀ hβ₁ hQ₀_pos hv_pos)
          · have hnv : -v = W1p0.translateUniv y₁
                (W1p0.fiberDilateUniv β₁ hβ₁ weinsteinNormalizedGroundState) :=
              neg_eq_iff_eq_neg.mpr hv_neg
            exact Or.inr (neg_eq_iff_eq_neg.mp (orbit_invert_rel hβ₀ hβ₁ hQ₀_pos hnv))
          · have hnQ₀ : -Q₀ = W1p0.translateUniv y₀
                (W1p0.fiberDilateUniv β₀ hβ₀ weinsteinNormalizedGroundState) :=
              neg_eq_iff_eq_neg.mpr hQ₀_neg
            have hrel := orbit_invert_rel hβ₀ hβ₁ hnQ₀ hv_pos
            exact Or.inr (hrel.trans (hfn Q₀))
          · have hnQ₀ : -Q₀ = W1p0.translateUniv y₀
                (W1p0.fiberDilateUniv β₀ hβ₀ weinsteinNormalizedGroundState) :=
              neg_eq_iff_eq_neg.mpr hQ₀_neg
            have hnv : -v = W1p0.translateUniv y₁
                (W1p0.fiberDilateUniv β₁ hβ₁ weinsteinNormalizedGroundState) :=
              neg_eq_iff_eq_neg.mpr hv_neg
            have hrel := orbit_invert_rel hβ₀ hβ₁ hnQ₀ hnv
            exact Or.inl (neg_inj.mp (hrel.trans (hfn Q₀)))

/-- Relative classification of a.e.-nonnegative unit-mass optimizers of the 2D Weinstein
inequality: given any nonnegative unit-mass optimizer $Q_0$, every nonnegative unit-mass optimizer
$v$ satisfies $v = T_y (Q_0)_\beta$ for some $\beta > 0$ and $y \in \mathbb{R}^2$. -/
theorem weinsteinOptimizer_unitMass_nonneg_relative {Q₀ v : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1)
    (hQ₀_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (Q₀ : H¹(⊤Ω[2])) x)
    (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    (hv_mem : v ∈ massSphere ⊤Ω[2] 1)
    (hv_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (v : H¹(⊤Ω[2])) x)
    (hv_opt : IsWeinsteinOptimizer v) :
    ∃ (β : ℝ) (hβ : 0 < β) (y : ℝ^[2]),
      v = W1p0.translateUniv y (W1p0.fiberDilateUniv β hβ Q₀) :=
  (weinsteinOptimizer_unitMass_relative hQ₀_mem hQ₀_opt hv_mem hv_opt).elim fun β hβ_rest ↦
    hβ_rest.elim fun hβ hy_rest ↦ hy_rest.elim fun y hdisj ↦ hdisj.elim
      (fun hpos ↦ ⟨β, hβ, y, hpos⟩)
      (fun hneg ↦ by
        let w := W1p0.translateUniv y (W1p0.fiberDilateUniv β hβ Q₀)
        have hw_mem : w ∈ massSphere ⊤Ω[2] 1 :=
          (translateUniv_mem_massSphere_iff y).mpr
            ((fiberDilateUniv_mem_massSphere_iff β hβ).mpr hQ₀_mem)
        have hw_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (w : H¹(⊤Ω[2])) x :=
          value_translateUniv_ae_nonneg y (value_fiberDilateUniv_ae_nonneg hβ hQ₀_nn)
        have hnw_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value ((-w : H₀¹(⊤Ω[2])) : H¹(⊤Ω[2])) x := by
          rw [← hneg]
          exact hv_nn
        exact False.elim (not_neg_ae_nonneg_of_mem_massSphere hw_mem hw_nn hnw_nn))

/-- Among unit-mass functions in $H^1(\mathbb{R}^2)$ sharing the quartic integral of $Q_0$, the
normalized Weinstein ground state $Q_0$ minimizes the Dirichlet energy $\|\nabla u\|_{L^2}^2$. -/
theorem weinsteinNormalizedGroundState_minimizes_grad {u : H₀¹(⊤Ω[2])}
    (hu : u ∈ massSphere ⊤Ω[2] 1)
    (h4 : (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) =
      ∫ x : ℝ^[2], W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x ^ 4) :
    ‖W1p.gradient (weinsteinNormalizedGroundState : H¹(⊤Ω[2]))‖ ^ 2 ≤
      ‖W1p.gradient (u : H¹(⊤Ω[2]))‖ ^ 2 := by
  have hgn := weinstein_gagliardoNirenberg_2d u
  rw [mem_massSphere_iff.mp hu, one_pow, mul_one, h4,
    weinsteinNormalizedGroundState_integral_pow_four] at hgn
  rw [weinsteinNormalizedGroundState_norm_gradient_sq]
  have hrhs : (aStar / 2) * (2 / aStar) = 1 := by field_simp [aStar_pos.ne']
  linarith

/-- For $b \ge 0$ and $a \le a_*$, the 2D cubic--quintic NLS ground-state energy infimum vanishes:
$E_{a,b}^{\mathrm{NLS}} = 0$. -/
theorem nlsInfEnergy_twoD_eq_zero_of_le_aStar {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ aStar) :
    nlsInfEnergy 2 a b = 0 := by
  have hbdd : BddBelow (nlsEnergy 2 a b '' massSphere ⊤Ω[2] 1) :=
    bddBelow_nlsEnergy_massSphere_2d a hb (Or.inr ha)
  have hge0 : 0 ≤ nlsInfEnergy 2 a b := by
    rw [nlsInfEnergy_def]
    refine le_csInf (nonempty_nlsEnergy_massSphere a b) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hgn := weinstein_gagliardoNirenberg_2d u
    rw [mem_massSphere_iff.mp hu, one_pow, mul_one] at hgn
    have h4_nn : 0 ≤ ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 :=
      integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _
    have h6_nn : 0 ≤ ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 :=
      integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 6) _
    have ha_mul : (a / 2) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) ≤
        (aStar / 2) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) := by gcongr
    have hb_mul : 0 ≤ (b / 6) * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 :=
      mul_nonneg (by positivity) h6_nn
    rw [nlsEnergy_def]
    linarith
  have hle0 : nlsInfEnergy 2 a b ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let i6 : ℝ := ∫ x : ℝ^[2], W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x ^ 6
    have hi6 : 0 < i6 := weinsteinNormalizedGroundState_integral_pow_six_pos
    let K : ℝ := 1 + (|a| / 2) * (2 / aStar) + (b / 6) * i6
    have hK : 0 < K := by
      have haS := aStar_pos
      positivity
    let t : ℝ := min 1 (√(ε / K))
    have ht_pos : 0 < t := lt_min one_pos (Real.sqrt_pos.mpr (div_pos hε hK))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_sq_le : t ^ 2 ≤ ε / K := by
      have h1 : t ≤ √(ε / K) := min_le_right _ _
      calc t ^ 2 ≤ (√(ε / K)) ^ 2 := sq_le_sq₀ ht_pos.le (Real.sqrt_nonneg _) |>.mpr h1
        _ = ε / K := Real.sq_sqrt (div_pos hε hK).le
    have hmem : W1p0.fiberDilateUniv t ht_pos weinsteinNormalizedGroundState ∈
        massSphere ⊤Ω[2] 1 :=
      (fiberDilateUniv_mem_massSphere_iff t ht_pos).mpr
        weinsteinNormalizedGroundState_mem_massSphere
    have hinf := nlsInfEnergy_le_of_mem_massSphere hbdd hmem
    have henergy : nlsEnergy 2 a b (W1p0.fiberDilateUniv t ht_pos weinsteinNormalizedGroundState) =
        t ^ 2 * 1 - t ^ 2 * (a / 2) * (2 / aStar) + t ^ 4 * (b / 6) * i6 := by
      rw [nlsEnergy_fiberDilateUniv a b ht_pos, weinsteinNormalizedGroundState_norm_gradient_sq,
        weinsteinNormalizedGroundState_integral_pow_four]
    have ht4_le : t ^ 4 ≤ t ^ 2 := by
      have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
      have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hbound : t ^ 2 * 1 - t ^ 2 * (a / 2) * (2 / aStar) + t ^ 4 * (b / 6) * i6 ≤ t ^ 2 * K := by
      have h1 : -((a / 2) * (2 / aStar)) ≤ (|a| / 2) * (2 / aStar) := by
        have h2a : 0 ≤ (2 / aStar) := div_nonneg zero_le_two aStar_pos.le
        nlinarith [neg_le_abs a]
      have h2 : t ^ 4 * ((b / 6) * i6) ≤ t ^ 2 * ((b / 6) * i6) :=
        mul_le_mul_of_nonneg_right ht4_le (mul_nonneg (by positivity) hi6.le)
      dsimp only [K]
      nlinarith [sq_nonneg t]
    have htK : t ^ 2 * K ≤ ε := (mul_le_mul_of_nonneg_right ht_sq_le hK.le).trans_eq
      (div_mul_cancel₀ ε hK.ne')
    linarith
  exact le_antisymm hle0 hge0

/-- Non-existence of 2D NLS minimizers for $b > 0$ and $a \le a_*$. -/
theorem not_exists_nlsMinimizer_twoD_of_le_aStar {a b : ℝ} (hb : 0 < b) (ha : a ≤ aStar) :
    ¬ ∃ u : H₀¹(⊤Ω[2]), IsNLSMinimizer 2 a b u := by
  rintro ⟨u, hu⟩
  obtain ⟨hu_mem, hu_eq⟩ := isNLSMinimizer_iff.mp hu
  rw [nlsInfEnergy_twoD_eq_zero_of_le_aStar hb.le ha] at hu_eq
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm := mem_massSphere_iff.mp hu_mem
    rw [h0, Submodule.coe_zero, W1p.value_zero, norm_zero] at hnorm
    norm_num at hnorm
  have hgn := weinstein_gagliardoNirenberg_2d u
  rw [mem_massSphere_iff.mp hu_mem, one_pow, mul_one] at hgn
  have h4_nn : 0 ≤ ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _
  have ha_mul : (a / 2) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) ≤
      (aStar / 2) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) := by gcongr
  have h6_pos : 0 < ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 := by
    have hnn : 0 ≤ ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 :=
      integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 6) _
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hae0 : (fun x : ℝ^[2] ↦ W1p.value (u : H¹(⊤Ω[2])) x ^ 6) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ Even.pow_nonneg (by decide : Even 6) _)
        (integrable_pow_six_value (by decide) (by decide) u)).mp h0.symm
    have hval0 : W1p.value (u : H¹(⊤Ω[2])) = 0 := by
      apply Lp.ext
      have hz : (0 : Lp ℝ 2 (volume.restrict (⊤Ω[2] : Set ℝ^[2]))) =ᵐ[volume] 0 := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[2] : Set ℝ^[2]))
      simp only [Opens.coe_top, Measure.restrict_univ]
      filter_upwards [hae0, hz] with x hx hzx
      rw [hzx, Pi.zero_apply]
      exact (pow_eq_zero_iff (by decide : (6 : ℕ) ≠ 0)).mp hx
    exact (norm_value_pos_of_ne_zero hu_ne).ne' (by rw [hval0, norm_zero])
  have hb_pos : 0 < (b / 6) * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 :=
    mul_pos (by positivity) h6_pos
  rw [nlsEnergy_def] at hu_eq
  linarith

/-- Any 2D NLS minimizer for $b > 0$ requires supercritical attraction $a > a_*$. -/
theorem aStar_lt_of_isNLSMinimizer {a b : ℝ} {u : H₀¹(⊤Ω[2])} (hb : 0 < b)
    (hu : IsNLSMinimizer 2 a b u) : aStar < a := by
  by_contra hle
  push Not at hle
  exact not_exists_nlsMinimizer_twoD_of_le_aStar hb hle ⟨u, hu⟩

end WeinsteinSharpnessAndUniqueness

section ThomasFermiTheory

private lemma tfRadius_rpow_nat {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tfRadius d a b ^ d * unitBallVolume d = 2 * b / (3 * a) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hbase_nn : 0 ≤ (2 * b / (3 * a)) / unitBallVolume d :=
    div_nonneg (div_nonneg (by positivity) (by positivity)) (unitBallVolume_pos d).le
  rw [tfRadius_def, ← Real.rpow_natCast _ d, ← Real.rpow_mul hbase_nn,
    one_div_mul_cancel hd_pos.ne', Real.rpow_one, div_mul_cancel₀ _ (unitBallVolume_pos d).ne']

private lemma tfAdmissible_indicator_const {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {s : Set ℝ^[d]} (hs : MeasurableSet s) (hvol : volume s = ENNReal.ofReal (2 * b / (3 * a))) :
    tfAdmissible d (s.indicator (fun _ ↦ 3 * a / (2 * b))) := by
  have hc_nn : 0 ≤ 3 * a / (2 * b) := by positivity
  have hfin : volume s ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  refine tfAdmissible_iff.mpr ⟨indicator_nonneg (fun _ _ ↦ hc_nn),
    memLp_indicator_const 1 hs.nullMeasurableSet _ (Or.inr hfin),
    memLp_indicator_const 3 hs.nullMeasurableSet _ (Or.inr hfin), ?_⟩
  rw [integral_indicator_const _ hs, smul_eq_mul, measureReal_def, hvol,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp [ha.ne', hb.ne']

private lemma tfEnergy_indicator_const {d : ℕ} {a b : ℝ} (hb : 0 < b) {s : Set ℝ^[d]}
    (hadm : tfAdmissible d (s.indicator (fun _ ↦ 3 * a / (2 * b)))) :
    tfEnergy d a b (s.indicator (fun _ ↦ 3 * a / (2 * b))) = -(3 * a ^ 2) / (8 * b) := by
  rw [tfEnergy_eq_add_integral_sq hb hadm]
  have hzero : (fun x : ℝ^[d] ↦ s.indicator (fun _ ↦ 3 * a / (2 * b)) x *
      (s.indicator (fun _ ↦ 3 * a / (2 * b)) x - 3 * a / (2 * b)) ^ 2) = 0 := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hzero, Pi.zero_def, integral_zero, mul_zero, add_zero]

/-- Admissibility of the canonical Thomas--Fermi minimizer $\varrho_{a,b}^{\mathrm{TF}}$ for
$d \ge 1$ and $a, b > 0$. -/
theorem tfCanonicalMinimizer_admissible {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : tfAdmissible d (tfCanonicalMinimizer d a b) := by
  rw [tfCanonicalMinimizer_def]
  refine tfAdmissible_indicator_const ha hb measurableSet_ball ?_
  rw [volume_ball_eq_unitBallVolume hd 0 (tfRadius_pos d ha hb).le, tfRadius_rpow_nat hd ha hb]

/-- Exact Thomas--Fermi energy value
$\mathcal{E}_{a,b}^{\mathrm{TF}}[\varrho_{a,b}^{\mathrm{TF}}] = -\frac{3 a^2}{8 b}$ for $d \ge 1$
and $a, b > 0$. -/
theorem tfEnergy_canonicalMinimizer {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tfEnergy d a b (tfCanonicalMinimizer d a b) = -(3 * a ^ 2) / (8 * b) := by
  have hadm := tfCanonicalMinimizer_admissible hd ha hb
  rw [tfCanonicalMinimizer_def] at hadm ⊢
  exact tfEnergy_indicator_const hb hadm

/-- Exact Thomas--Fermi ground-state energy infimum
$E_{a,b}^{\mathrm{TF}} = -\frac{3 a^2}{8 b}$ for $d \ge 1$ and $a, b > 0$. -/
theorem tfInfEnergy_eq {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tfInfEnergy d a b = -(3 * a ^ 2) / (8 * b) := by
  have hadm := tfCanonicalMinimizer_admissible hd ha hb
  refine le_antisymm ?_ ?_
  · rw [tfInfEnergy_def]
    exact (csInf_le (bddBelow_tfEnergy a hb) ⟨_, hadm, rfl⟩).trans_eq
      (tfEnergy_canonicalMinimizer hd ha hb)
  · rw [tfInfEnergy_def]
    refine le_csInf ⟨_, _, hadm, rfl⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    rw [tfEnergy_eq_add_integral_sq hb hρ]
    have hint_nn : 0 ≤ (b / 6) * ∫ x : ℝ^[d], ρ x * (ρ x - 3 * a / (2 * b)) ^ 2 :=
      mul_nonneg (by positivity) (integral_nonneg fun x ↦ mul_nonneg (hρ.nonneg x) (sq_nonneg _))
    linarith

/-- Strict negativity $E_{a,b}^{\mathrm{TF}} < 0$ for $d \ge 1$ and $a, b > 0$. -/
theorem tfInfEnergy_neg {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tfInfEnergy d a b < 0 := by
  rw [tfInfEnergy_eq hd ha hb]
  have hpos : 0 < 3 * a ^ 2 / (8 * b) := by positivity
  linarith [show -(3 * a ^ 2) / (8 * b) = -(3 * a ^ 2 / (8 * b)) from neg_div _ _]

/-- Exact Thomas--Fermi infimum energy scaling law
$E_{a,b}^{\mathrm{TF}} = \frac{a^2}{b} E_{1,1}^{\mathrm{TF}}$ for $d \ge 1$ and $a, b > 0$. -/
theorem tfInfEnergy_eq_scaling {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tfInfEnergy d a b = (a ^ 2 / b) * tfInfEnergy d 1 1 := by
  rw [tfInfEnergy_eq hd ha hb, tfInfEnergy_eq hd one_pos one_pos]
  field_simp [hb.ne']

/-- The canonical radial profile $\varrho_{a,b}^{\mathrm{TF}}$ minimizes the Thomas--Fermi
functional for $d \ge 1$ and $a, b > 0$. -/
theorem tfCanonicalMinimizer_isTFMinimizer {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : IsTFMinimizer d a b (tfCanonicalMinimizer d a b) :=
  isTFMinimizer_iff.mpr ⟨tfCanonicalMinimizer_admissible hd ha hb,
    (tfEnergy_canonicalMinimizer hd ha hb).trans (tfInfEnergy_eq hd ha hb).symm⟩

/-- Pointwise a.e. characterization of all Thomas--Fermi minimizers: for $d \ge 1$ and $a, b > 0$,
$\varrho$ is a minimizer of $E_{a,b}^{\mathrm{TF}}$ iff $\varrho$ is admissible and takes values in
$\{0, \frac{3a}{2b}\}$ almost everywhere. -/
theorem isTFMinimizer_iff_ae_twoValues {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : ℝ^[d] → ℝ} :
    IsTFMinimizer d a b ρ ↔
      tfAdmissible d ρ ∧ ∀ᵐ x : ℝ^[d], ρ x = 0 ∨ ρ x = 3 * a / (2 * b) := by
  rw [isTFMinimizer_iff, tfInfEnergy_eq hd ha hb]
  constructor
  · rintro ⟨hρ, he⟩
    refine ⟨hρ, ?_⟩
    rw [tfEnergy_eq_add_integral_sq hb hρ] at he
    have hint0 : (∫ x : ℝ^[d], ρ x * (ρ x - 3 * a / (2 * b)) ^ 2) = 0 := by
      have hmul : (b / 6) * (∫ x : ℝ^[d], ρ x * (ρ x - 3 * a / (2 * b)) ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    have hint_int : Integrable (fun x : ℝ^[d] ↦ ρ x * (ρ x - 3 * a / (2 * b)) ^ 2) volume := by
      have hexp : (fun x : ℝ^[d] ↦ ρ x * (ρ x - 3 * a / (2 * b)) ^ 2) =
          fun x ↦ ρ x ^ 3 + (-2 * (3 * a / (2 * b))) * ρ x ^ 2 +
            (3 * a / (2 * b)) ^ 2 * ρ x := by
        ext x; ring
      rw [hexp]
      exact ((hρ.integrable_pow_three.add (hρ.integrable_sq.const_mul _)).add
        (hρ.integrable.const_mul _))
    have hae0 : (fun x : ℝ^[d] ↦ ρ x * (ρ x - 3 * a / (2 * b)) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hρ.nonneg x) (sq_nonneg _))
        hint_int).mp hint0
    refine hae0.mono fun x hx ↦ ?_
    rcases mul_eq_zero.mp hx with h0 | hsq
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro ⟨hρ, hae⟩
    refine ⟨hρ, ?_⟩
    rw [tfEnergy_eq_add_integral_sq hb hρ]
    have hae0 : (fun x : ℝ^[d] ↦ ρ x * (ρ x - 3 * a / (2 * b)) ^ 2) =ᵐ[volume] 0 :=
      hae.mono fun x hx ↦ by
        dsimp only
        rcases hx with h0 | hc
        · simp [h0]
        · simp [hc]
    rw [integral_congr_ae hae0, Pi.zero_def, integral_zero, mul_zero, add_zero]

private lemma integrable_ball_indicator_const {d : ℕ} (hd : 1 ≤ d) (r c : ℝ) (hr : 0 ≤ r) :
    Integrable ((Metric.ball (0 : ℝ^[d]) r).indicator (fun _ ↦ c)) volume := by
  have hvol : volume (Metric.ball (0 : ℝ^[d]) r) ≠ ⊤ := by
    rw [volume_ball_eq_unitBallVolume hd 0 hr]; exact ENNReal.ofReal_ne_top
  exact memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 measurableSet_ball.nullMeasurableSet c (Or.inr hvol))

private lemma integral_ball_indicator_const {d : ℕ} (hd : 1 ≤ d) (r c : ℝ) (hr : 0 ≤ r) :
    (∫ x : ℝ^[d], (Metric.ball (0 : ℝ^[d]) r).indicator (fun _ ↦ c) x) =
      (r ^ d * unitBallVolume d) * c := by
  rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, measureReal_def,
    volume_ball_eq_unitBallVolume hd 0 hr,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr d) (unitBallVolume_pos d).le)]

private lemma tfMinimizer_radial_val_lt {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : ℝ^[d] → ℝ} (hρ_adm : tfAdmissible d ρ)
    (h2val : ∀ᵐ x : ℝ^[d], ρ x = 0 ∨ ρ x = 3 * a / (2 * b))
    (hanti : ∀ x y : ℝ^[d], ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x)
    {x₀ : ℝ^[d]} (hx₀_pos : 0 < ‖x₀‖) (hx₀_lt : ‖x₀‖ < tfRadius d a b) :
    ρ x₀ = 3 * a / (2 * b) := by
  let c : ℝ := 3 * a / (2 * b)
  have hc_pos : 0 < c := by positivity
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hae_le : ρ ≤ᵐ[volume] (Metric.ball (0 : ℝ^[d]) ‖x₀‖).indicator (fun _ ↦ c) := by
      filter_upwards [h2val] with y hy
      by_cases hy_mem : y ∈ Metric.ball (0 : ℝ^[d]) ‖x₀‖
      · rw [indicator_of_mem hy_mem]
        rcases hy with h0 | hc_eq
        · rw [h0]; exact hc_pos.le
        · rw [hc_eq]
      · rw [indicator_of_notMem hy_mem]
        have hy_ge : ‖x₀‖ ≤ ‖y‖ := by
          simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hy_mem
        have hy_lt : ρ y < c := (hanti x₀ y hy_ge).trans_lt hlt
        rcases hy with h0 | hc_eq
        · exact h0.le
        · exact False.elim (hy_lt.ne hc_eq)
    have hint_le : (1 : ℝ) ≤ (‖x₀‖ ^ d * unitBallVolume d) * c := by
      have hm := integral_mono_ae hρ_adm.integrable
        (integrable_ball_indicator_const hd ‖x₀‖ c (norm_nonneg x₀)) hae_le
      rw [(tfAdmissible_iff.mp hρ_adm).2.2.2,
        integral_ball_indicator_const hd ‖x₀‖ c (norm_nonneg x₀)] at hm
      exact hm
    have hpow_lt : ‖x₀‖ ^ d < tfRadius d a b ^ d :=
      pow_lt_pow_left₀ hx₀_lt (norm_nonneg x₀) (by omega)
    have hvol_lt : (‖x₀‖ ^ d * unitBallVolume d) * c < 1 := by
      have h1 : (‖x₀‖ ^ d * unitBallVolume d) * c < (tfRadius d a b ^ d * unitBallVolume d) * c :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hpow_lt (unitBallVolume_pos d)) hc_pos
      have h2 : (tfRadius d a b ^ d * unitBallVolume d) * c = 1 := by
        rw [tfRadius_rpow_nat hd ha hb]
        dsimp only [c]
        field_simp [ha.ne', hb.ne']
      linarith
    linarith
  · have hpos_ball : 0 < volume (Metric.ball (0 : ℝ^[d]) ‖x₀‖) :=
      Metric.measure_ball_pos volume (0 : ℝ^[d]) hx₀_pos
    have hsub : Metric.ball (0 : ℝ^[d]) ‖x₀‖ ⊆ {y : ℝ^[d] | ¬ (ρ y = 0 ∨ ρ y = c)} := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hy_gt : c < ρ y := hgt.trans_le (hanti y x₀ hy.le)
      rw [mem_ofPred_eq]
      rintro (h0 | hc_eq)
      · linarith
      · linarith
    have hnull : volume {y : ℝ^[d] | ¬ (ρ y = 0 ∨ ρ y = c)} = 0 := ae_iff.mp h2val
    exact hpos_ball.not_ge ((measure_mono hsub).trans hnull.le)

private lemma tfMinimizer_radial_val_gt {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : ℝ^[d] → ℝ} (hρ_adm : tfAdmissible d ρ)
    (h2val : ∀ᵐ x : ℝ^[d], ρ x = 0 ∨ ρ x = 3 * a / (2 * b))
    (hanti : ∀ x y : ℝ^[d], ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x)
    {x₁ : ℝ^[d]} (hx₁_gt : tfRadius d a b < ‖x₁‖) :
    ρ x₁ = 0 := by
  let c : ℝ := 3 * a / (2 * b)
  have hc_pos : 0 < c := by positivity
  refine le_antisymm ?_ (hρ_adm.nonneg x₁)
  by_contra hgt0
  push Not at hgt0
  have hae_le : (Metric.ball (0 : ℝ^[d]) ‖x₁‖).indicator (fun _ ↦ c) ≤ᵐ[volume] ρ := by
    filter_upwards [h2val] with y hy
    by_cases hy_mem : y ∈ Metric.ball (0 : ℝ^[d]) ‖x₁‖
    · rw [indicator_of_mem hy_mem]
      rw [Metric.mem_ball, dist_zero_right] at hy_mem
      have hy_pos : 0 < ρ y := hgt0.trans_le (hanti y x₁ hy_mem.le)
      rcases hy with h0 | hc_eq
      · linarith
      · rw [hc_eq]
    · rw [indicator_of_notMem hy_mem]
      exact hρ_adm.nonneg y
  have hint_le : (‖x₁‖ ^ d * unitBallVolume d) * c ≤ 1 := by
    have hm := integral_mono_ae (integrable_ball_indicator_const hd ‖x₁‖ c (norm_nonneg x₁))
      hρ_adm.integrable hae_le
    rw [(tfAdmissible_iff.mp hρ_adm).2.2.2,
      integral_ball_indicator_const hd ‖x₁‖ c (norm_nonneg x₁)] at hm
    exact hm
  have hpow_gt : tfRadius d a b ^ d < ‖x₁‖ ^ d :=
    pow_lt_pow_left₀ hx₁_gt (tfRadius_pos d ha hb).le (by omega)
  have hvol_gt : 1 < (‖x₁‖ ^ d * unitBallVolume d) * c := by
    have h1 : (tfRadius d a b ^ d * unitBallVolume d) * c < (‖x₁‖ ^ d * unitBallVolume d) * c :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hpow_gt (unitBallVolume_pos d)) hc_pos
    have h2 : (tfRadius d a b ^ d * unitBallVolume d) * c = 1 := by
      rw [tfRadius_rpow_nat hd ha hb]
      dsimp only [c]
      field_simp [ha.ne', hb.ne']
    linarith
  linarith

/-- Uniqueness up to a.e. equality among radially symmetric, nonincreasing Thomas--Fermi
minimizers for $d \ge 1$ and $a, b > 0$. -/
theorem tfMinimizer_unique_of_radiallySymmetric_antitone {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {ρ : ℝ^[d] → ℝ} (hmin : IsTFMinimizer d a b ρ)
    (hrad : ∀ x y : ℝ^[d], ‖x‖ = ‖y‖ → ρ x = ρ y)
    (hanti : ∀ x y : ℝ^[d], ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) :
    ρ =ᵐ[volume] tfCanonicalMinimizer d a b := by
  obtain ⟨hρ_adm, h2val⟩ := (isTFMinimizer_iff_ae_twoValues hd ha hb).mp hmin
  let e₀ : ℝ^[d] := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [PiLp.norm_single, norm_one]
  have hnt : Nontrivial ℝ^[d] := by
    refine nontrivial_of_ne e₀ 0 fun h0 ↦ ?_
    have hnorm := congrArg norm h0
    rw [he₀, norm_zero] at hnorm
    norm_num at hnorm
  have h0_null : volume (Metric.sphere (0 : ℝ^[d]) 0) = 0 := Measure.addHaar_sphere volume 0 0
  have hR_null : volume (Metric.sphere (0 : ℝ^[d]) (tfRadius d a b)) = 0 :=
    Measure.addHaar_sphere volume 0 (tfRadius d a b)
  have hae_off : ∀ᵐ x : ℝ^[d], ‖x‖ ≠ 0 ∧ ‖x‖ ≠ tfRadius d a b := by
    have h1 : ∀ᵐ x : ℝ^[d], x ∉ Metric.sphere (0 : ℝ^[d]) 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using h0_null
    have h2 : ∀ᵐ x : ℝ^[d], x ∉ Metric.sphere (0 : ℝ^[d]) (tfRadius d a b) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hR_null
    filter_upwards [h1, h2] with x hx0 hxR
    simp only [Metric.mem_sphere, dist_zero_right] at hx0 hxR
    exact ⟨hx0, hxR⟩
  filter_upwards [hae_off] with x ⟨hx0, hxR⟩
  have hx_norm_eq : ‖x‖ = ‖‖x‖ • e₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), he₀, mul_one]
  rw [hrad x (‖x‖ • e₀) hx_norm_eq, tfCanonicalMinimizer_def]
  rcases lt_or_gt_of_ne hxR with hx_lt | hx_gt
  · have hx_pos : 0 < ‖‖x‖ • e₀‖ := by
      rw [← hx_norm_eq]; exact lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have hball : x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d a b) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx_lt
    rw [indicator_of_mem hball]
    exact tfMinimizer_radial_val_lt hd ha hb hρ_adm h2val hanti hx_pos
      (hx_norm_eq ▸ hx_lt)
  · have hnotball : x ∉ Metric.ball (0 : ℝ^[d]) (tfRadius d a b) := by
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx_gt.le
    rw [indicator_of_notMem hnotball]
    exact tfMinimizer_radial_val_gt hd ha hb hρ_adm h2val hanti (hx_norm_eq ▸ hx_gt)

/-- Witness that Thomas--Fermi minimizers are not unique up to translation in general: for every
$d \ge 1$ and $a, b > 0$, a two-ball profile $\varrho_2$ is an admissible minimizer for
$E_{a,b}^{\mathrm{TF}}$ that is not almost everywhere equal to any spatial translate of
$\varrho_{a,b}^{\mathrm{TF}}$. -/
theorem exists_two_not_translate_ae_tfMinimizer {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    ∃ ρ : ℝ^[d] → ℝ, IsTFMinimizer d a b ρ ∧
      ∀ y : ℝ^[d], ¬ (ρ =ᵐ[volume] fun x ↦ tfCanonicalMinimizer d a b (x - y)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let r' : ℝ := ((b / (3 * a)) / unitBallVolume d) ^ (1 / (d : ℝ))
  have hr'_pos : 0 < r' := Real.rpow_pos_of_pos
    (div_pos (div_pos hb (by positivity)) (unitBallVolume_pos d)) _
  have hr'_pow : r' ^ d * unitBallVolume d = b / (3 * a) := by
    have hbase_nn : 0 ≤ (b / (3 * a)) / unitBallVolume d :=
      div_nonneg (div_nonneg hb.le (by positivity)) (unitBallVolume_pos d).le
    dsimp only [r']
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hbase_nn, one_div_mul_cancel hd_pos.ne',
      Real.rpow_one, div_mul_cancel₀ _ (unitBallVolume_pos d).ne']
  let e₀ : ℝ^[d] := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [PiLp.norm_single, norm_one]
  let z : ℝ^[d] := (4 * r') • e₀
  have hz_norm : ‖z‖ = 4 * r' := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  let B₁ : Set ℝ^[d] := Metric.ball 0 r'
  let B₂ : Set ℝ^[d] := Metric.ball z r'
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_ball, dist_zero_right] at hx₁
    rw [Metric.mem_ball, dist_eq_norm] at hx₂
    have htri : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
    linarith
  have hvol1 : volume B₁ = ENNReal.ofReal (b / (3 * a)) := by
    rw [volume_ball_eq_unitBallVolume hd 0 hr'_pos.le, hr'_pow]
  have hvol2 : volume B₂ = ENNReal.ofReal (b / (3 * a)) := by
    rw [volume_ball_eq_unitBallVolume hd z hr'_pos.le, hr'_pow]
  have hvol_union : volume (B₁ ∪ B₂) = ENNReal.ofReal (2 * b / (3 * a)) := by
    rw [measure_union hdisj measurableSet_ball, hvol1, hvol2,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  let ρ₂ : ℝ^[d] → ℝ := (B₁ ∪ B₂).indicator (fun _ ↦ 3 * a / (2 * b))
  have hρ₂_adm : tfAdmissible d ρ₂ :=
    tfAdmissible_indicator_const ha hb (measurableSet_ball.union measurableSet_ball) hvol_union
  have hρ₂_min : IsTFMinimizer d a b ρ₂ :=
    isTFMinimizer_iff.mpr ⟨hρ₂_adm,
      (tfEnergy_indicator_const hb hρ₂_adm).trans (tfInfEnergy_eq hd ha hb).symm⟩
  refine ⟨ρ₂, hρ₂_min, fun y hae ↦ ?_⟩
  let p₁ : ℝ^[d] := (-(r' / 2)) • e₀
  let p₂ : ℝ^[d] := (4 * r' + r' / 2) • e₀
  let U₁ : Set ℝ^[d] := Metric.ball p₁ (r' / 2)
  let U₂ : Set ℝ^[d] := Metric.ball p₂ (r' / 2)
  have hU₁_sub : U₁ ⊆ B₁ ∪ B₂ := by
    intro x hx
    refine Or.inl ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Metric.mem_ball, dist_zero_right]
    have hp₁_norm : ‖p₁‖ = r' / 2 := by
      dsimp only [p₁]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr'_pos), he₀, mul_one]
    have htri : ‖x‖ ≤ ‖x - p₁‖ + ‖p₁‖ := by
      calc ‖x‖ = ‖(x - p₁) + p₁‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - p₁‖ + ‖p₁‖ := norm_add_le _ _
    linarith
  have hU₂_sub : U₂ ⊆ B₁ ∪ B₂ := by
    intro x hx
    refine Or.inr ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Metric.mem_ball, dist_eq_norm]
    have hp₂z : p₂ - z = (r' / 2) • e₀ := by
      dsimp only [p₂, z]; rw [← sub_smul]; congr 1; ring
    have hp₂z_norm : ‖p₂ - z‖ = r' / 2 := by
      rw [hp₂z, norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
    have htri : ‖x - z‖ ≤ ‖x - p₂‖ + ‖p₂ - z‖ := by
      calc ‖x - z‖ = ‖(x - p₂) + (p₂ - z)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - p₂‖ + ‖p₂ - z‖ := norm_add_le _ _
    linarith
  have hit : ∀ (U : Set ℝ^[d]), U ⊆ B₁ ∪ B₂ → 0 < volume U →
      ∃ x ∈ U, x - y ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d a b) := by
    intro U hU_sub hU_pos
    by_contra hnone
    push Not at hnone
    have hbad : U ⊆ {x : ℝ^[d] | ρ₂ x ≠ tfCanonicalMinimizer d a b (x - y)} := by
      intro x hx
      have h1 : ρ₂ x = 3 * a / (2 * b) := indicator_of_mem (hU_sub hx) _
      have h2 : tfCanonicalMinimizer d a b (x - y) = 0 := by
        rw [tfCanonicalMinimizer_def]
        exact indicator_of_notMem (hnone x hx) _
      rw [mem_ofPred_eq, h1, h2]
      exact (by positivity : (0 : ℝ) < 3 * a / (2 * b)).ne'
    have hnull : volume {x : ℝ^[d] | ρ₂ x ≠ tfCanonicalMinimizer d a b (x - y)} = 0 :=
      ae_iff.mp hae
    exact hU_pos.not_ge ((measure_mono hbad).trans hnull.le)
  obtain ⟨x₁, hx₁_U, hx₁_ball⟩ :=
    hit U₁ hU₁_sub (Metric.measure_ball_pos volume p₁ (half_pos hr'_pos))
  obtain ⟨x₂, hx₂_U, hx₂_ball⟩ :=
    hit U₂ hU₂_sub (Metric.measure_ball_pos volume p₂ (half_pos hr'_pos))
  have hp_diff : p₂ - p₁ = (5 * r') • e₀ := by
    dsimp only [p₂, p₁]; rw [← sub_smul]; congr 1; ring
  have hp_diff_norm : ‖p₂ - p₁‖ = 5 * r' := by
    rw [hp_diff, norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  rw [Metric.mem_ball, dist_eq_norm] at hx₁_U hx₂_U
  rw [Metric.mem_ball, dist_zero_right] at hx₁_ball hx₂_ball
  have hdist_gt : 4 * r' < ‖x₂ - x₁‖ := by
    have htri : ‖p₂ - p₁‖ ≤ ‖p₂ - x₂‖ + ‖x₂ - x₁‖ + ‖x₁ - p₁‖ := by
      calc ‖p₂ - p₁‖ = ‖((p₂ - x₂) + (x₂ - x₁)) + (x₁ - p₁)‖ := by
            congr 1; abel
        _ ≤ ‖(p₂ - x₂) + (x₂ - x₁)‖ + ‖x₁ - p₁‖ := norm_add_le _ _
        _ ≤ ‖p₂ - x₂‖ + ‖x₂ - x₁‖ + ‖x₁ - p₁‖ := by
            linarith [norm_add_le (p₂ - x₂) (x₂ - x₁)]
    rw [norm_sub_rev x₂ p₂] at hx₂_U
    linarith
  have hdist_lt : ‖x₂ - x₁‖ < 2 * tfRadius d a b := by
    have htri : ‖x₂ - x₁‖ ≤ ‖x₂ - y‖ + ‖x₁ - y‖ := by
      calc ‖x₂ - x₁‖ = ‖(x₂ - y) - (x₁ - y)‖ := by congr 1; abel
        _ ≤ ‖x₂ - y‖ + ‖x₁ - y‖ := norm_sub_le _ _
    linarith
  have hR_le : tfRadius d a b ≤ 2 * r' := by
    have hpow_le : tfRadius d a b ^ d ≤ (2 * r') ^ d := by
      have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
      have h1 : tfRadius d a b ^ d = 2 * (r' ^ d) := by
        have hu := unitBallVolume_pos d
        have hR := tfRadius_rpow_nat hd ha hb
        calc tfRadius d a b ^ d
            = (2 * b / (3 * a)) / unitBallVolume d := (eq_div_iff hu.ne').mpr hR
          _ = 2 * ((b / (3 * a)) / unitBallVolume d) := by ring
          _ = 2 * (r' ^ d) := by rw [← (eq_div_iff hu.ne').mpr hr'_pow]
      rw [h1, mul_pow]
      exact mul_le_mul_of_nonneg_right h2d (pow_nonneg hr'_pos.le d)
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow_le
  linarith

end ThomasFermiTheory

end Papers.arxiv_2608_29876

end
end
