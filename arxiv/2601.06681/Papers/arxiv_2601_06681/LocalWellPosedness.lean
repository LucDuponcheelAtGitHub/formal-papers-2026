module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.PDE.DirichletSemigroup.BoundarySemigroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_06681.DispersalOperator
public import Papers.arxiv_2601_06681.FunctionSpaces
public import Papers.arxiv_2601_06681.Semigroups
public import Papers.arxiv_2601_06681.WaterDuhamel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Local Well-Posedness, Uniqueness, and `C¹` Regularity (arXiv:2601.06681v2)

This module formalizes the mild-solution framework and Section 2.1 of Tadej, Martinez-Garcia, and
Hecht (`arXiv:2601.06681v2`, repaired for mild solutions), proved under standard Lean axioms:

- **Duhamel, reaction, and Grönwall helpers**: `norm_reaction_sub_le_of_bounds`,
  `continuousOn_cZeroOmega_mul`, `continuousOn_dispersalDuhamel`, `toLp_one_waterDuhamel_Icc`,
  `dispersalDuhamel_nonneg`, and `gronwall_zero_of_le_integral`.
- **Mild solutions (`IsMildKlausmeierSolution`)**: coupled Duhamel formulation on
  `C([0, T], CZeroOmega Ω × DirichletC0Space ↑Ω)` with `isMildKlausmeierSolution_def`,
  `isMildKlausmeierSolution_iff`, concatenation (`isMildKlausmeierSolution_concat`), time-shift
  restriction (`isMildKlausmeierSolution_shift`), and Grönwall uniqueness
  (`isMildKlausmeierSolution_unique`).
- **Time differentiability and local well-posedness**: `C¹([0, T), CZeroOmega Ω)` regularity of
  the biomass component (`hasDerivWithinAt_of_isMildKlausmeierSolution`) and Banach fixed-point
  existence (`exists_mildKlausmeierSolution_of_bound`, `exists_unique_mildKlausmeierSolution`).

## Main declarations

- `norm_reaction_sub_le_of_bounds`, `continuousOn_cZeroOmega_mul`,
  `continuousOn_dispersalDuhamel`, `toLp_one_waterDuhamel_Icc`, `intervalIntegral_exp_mul_eq`,
  `evalCLM_cZeroOmega`, `evalCLM_cZeroOmega_apply`, `dispersalDuhamel_nonneg`,
  `gronwall_zero_of_le_integral`
- `IsMildKlausmeierSolution`, `isMildKlausmeierSolution_def`, `isMildKlausmeierSolution_iff`
- `isMildKlausmeierSolution_congr`, `isMildKlausmeierSolution_mono`,
  `isMildKlausmeierSolution_concat`, `isMildKlausmeierSolution_shift`,
  `isMildKlausmeierSolution_unique`
- `hasDerivWithinAt_of_isMildKlausmeierSolution`, `continuousOn_deriv_of_isMildKlausmeierSolution`
- `localWellPosednessTime`, `localWellPosednessTime_pos`,
  `exists_mildKlausmeierSolution_of_bound`, `exists_unique_mildKlausmeierSolution`

## Source correspondence

- `main.tex` Section 2.1 (`\label{thm:Well-Posedness}`, repaired
  for mild solutions in `C([0, T], C_{0,Ω}(ℝⁿ) × C_0(Ω))` with `v ∈ C¹([0, T), C_{0,Ω}(ℝⁿ))`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Real Topology

namespace Papers.arxiv_2601_06681

open TauCeti.Semigroups
open TauCeti.PDE

/-! ### Section 1: Algebraic, continuity, Duhamel, semigroup-split, and Grönwall helpers -/

section Helpers

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0}

/-- Local Lipschitz bound for the bilinear-quadratic uptake reaction `(u, z) ↦ u² z` on bounded
balls in `CZeroOmega Ω × DirichletC0Space ↑Ω`. -/
theorem norm_reaction_sub_le_of_bounds {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M_u R₁ : ℝ} (hMu : 0 ≤ M_u) (hR₁ : 0 ≤ R₁)
    {u₁ u₂ : CZeroOmega Ω} {z₁ z₂ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hu₁ : ‖u₁‖ ≤ M_u) (hu₂ : ‖u₂‖ ≤ M_u) (hz₁ : ‖z₁‖ ≤ R₁) :
    ‖(u₁.mul u₁).mul (dirichletC0ToCZeroOmega Ω z₁) -
        (u₂.mul u₂).mul (dirichletC0ToCZeroOmega Ω z₂)‖ ≤
      (2 * M_u * R₁ + M_u ^ 2) * max ‖u₁ - u₂‖ ‖z₁ - z₂‖ := by
  have heq : (u₁.mul u₁).mul (dirichletC0ToCZeroOmega Ω z₁) -
        (u₂.mul u₂).mul (dirichletC0ToCZeroOmega Ω z₂) =
      ((u₁ - u₂).mul (u₁ + u₂)).mul (dirichletC0ToCZeroOmega Ω z₁) +
        (u₂.mul u₂).mul (dirichletC0ToCZeroOmega Ω (z₁ - z₂)) := by
    ext x
    simp only [CZeroOmega.sub_apply, CZeroOmega.add_apply, CZeroOmega.mul_apply,
      map_sub, dirichletC0ToCZeroOmega_apply]
    ring
  rw [heq]
  have h1 : ‖((u₁ - u₂).mul (u₁ + u₂)).mul (dirichletC0ToCZeroOmega Ω z₁)‖ ≤
      (2 * M_u * R₁) * max ‖u₁ - u₂‖ ‖z₁ - z₂‖ := by
    have hsq : ‖(u₁ - u₂).mul (u₁ + u₂)‖ ≤ ‖u₁ - u₂‖ * (2 * M_u) :=
      (CZeroOmega.norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans ((add_le_add hu₁ hu₂).trans_eq (two_mul M_u).symm))
          (norm_nonneg _))
    refine (CZeroOmega.norm_mul_le _ _).trans ?_
    rw [(dirichletC0ToCZeroOmega Ω).norm_map z₁]
    calc ‖(u₁ - u₂).mul (u₁ + u₂)‖ * ‖z₁‖ ≤ (‖u₁ - u₂‖ * (2 * M_u)) * R₁ :=
          mul_le_mul hsq hz₁ (norm_nonneg _) (by positivity)
      _ ≤ (max ‖u₁ - u₂‖ ‖z₁ - z₂‖ * (2 * M_u)) * R₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hR₁
      _ = (2 * M_u * R₁) * max ‖u₁ - u₂‖ ‖z₁ - z₂‖ := by ring
  have h2 : ‖(u₂.mul u₂).mul (dirichletC0ToCZeroOmega Ω (z₁ - z₂))‖ ≤
      M_u ^ 2 * max ‖u₁ - u₂‖ ‖z₁ - z₂‖ := by
    have hsq : ‖u₂.mul u₂‖ ≤ M_u ^ 2 := (CZeroOmega.norm_mul_le u₂ u₂).trans
      (by simpa only [sq] using mul_le_mul hu₂ hu₂ (norm_nonneg _) hMu)
    refine (CZeroOmega.norm_mul_le _ _).trans ?_
    rw [(dirichletC0ToCZeroOmega Ω).norm_map (z₁ - z₂)]
    exact mul_le_mul hsq (le_max_right _ _) (norm_nonneg _) (by positivity)
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- Pointwise multiplication on `CZeroOmega Ω` preserves `ContinuousOn`. -/
theorem continuousOn_cZeroOmega_mul {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {s : Set ℝ} {f g : ℝ → CZeroOmega Ω} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ (f t).mul (g t)) s := by
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  obtain ⟨δ₁, hδ₁, hgb⟩ := Metric.continuousOn_iff.mp hg t₀ ht₀ 1 one_pos
  obtain ⟨δf, hδf, hft⟩ := Metric.continuousOn_iff.mp hf t₀ ht₀
    (ε / (2 * (‖g t₀‖ + 1))) (by positivity)
  obtain ⟨δg, hδg, hgt⟩ := Metric.continuousOn_iff.mp hg t₀ ht₀
    (ε / (2 * (‖f t₀‖ + 1))) (by positivity)
  refine ⟨min δ₁ (min δf δg), lt_min hδ₁ (lt_min hδf hδg), fun t ht hd ↦ ?_⟩
  have hg_le : ‖g t‖ ≤ ‖g t₀‖ + 1 := by
    have h1 := hgb t ht (hd.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at h1; linarith [norm_sub_norm_le (g t) (g t₀)]
  have hf_lt : ‖f t - f t₀‖ < ε / (2 * (‖g t₀‖ + 1)) := by
    rw [← dist_eq_norm]; exact hft t ht (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hg_lt : ‖g t - g t₀‖ < ε / (2 * (‖f t₀‖ + 1)) := by
    rw [← dist_eq_norm]; exact hgt t ht (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hdiff : (f t).mul (g t) - (f t₀).mul (g t₀) =
      (f t - f t₀).mul (g t) + (f t₀).mul (g t - g t₀) := by
    ext x; simp only [CZeroOmega.sub_apply, CZeroOmega.add_apply, CZeroOmega.mul_apply]; ring
  rw [dist_eq_norm, hdiff]
  calc ‖(f t - f t₀).mul (g t) + (f t₀).mul (g t - g t₀)‖
      ≤ ‖f t - f t₀‖ * (‖g t₀‖ + 1) + (‖f t₀‖ + 1) * ‖g t - g t₀‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((CZeroOmega.norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hg_le (norm_nonneg _)))
          ((CZeroOmega.norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))))
    _ < (ε / (2 * (‖g t₀‖ + 1))) * (‖g t₀‖ + 1) + (‖f t₀‖ + 1) * (ε / (2 * (‖f t₀‖ + 1))) :=
        add_lt_add (mul_lt_mul_of_pos_right hf_lt (by positivity))
          (mul_lt_mul_of_pos_left hg_lt (by positivity))
    _ = ε := by
        have h1' : ‖g t₀‖ + 1 ≠ 0 := by positivity
        have h2' : ‖f t₀‖ + 1 ≠ 0 := by positivity
        field_simp [h1', h2']; ring

private theorem continuous_contractionSemigroup_realOperator {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X) :
    Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro ⟨r₀, x₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc1 : Continuous (fun p : ℝ × X ↦ ‖p.2 - x₀‖) := (continuous_snd.sub continuous_const).norm
  have hc2 : Continuous (fun p : ℝ × X ↦ ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖) :=
    (((S.continuous_realOperator_apply x₀).comp continuous_fst).sub continuous_const).norm
  have h0 : Tendsto (fun p : ℝ × X ↦ ‖p.2 - x₀‖ + ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖)
      (𝓝 (r₀, x₀)) (𝓝 0) := by
    simpa only [sub_self, norm_zero, add_zero] using
      (hc1.continuousAt (x := (r₀, x₀))).tendsto.add (hc2.continuousAt (x := (r₀, x₀))).tendsto
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) h0
  calc ‖S.realOperator p.1 p.2 - S.realOperator r₀ x₀‖
      = ‖S.realOperator p.1 (p.2 - x₀) + (S.realOperator p.1 x₀ - S.realOperator r₀ x₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖p.2 - x₀‖ + ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖ :=
        (norm_add_le _ _).trans (add_le_add (((S.realOperator p.1).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real p.1))) le_rfl)

private def picardClamp {T : ℝ} (hT : 0 < T) (s : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min s T), le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

private theorem continuous_picardClamp {T : ℝ} (hT : 0 < T) : Continuous (picardClamp hT) :=
  Continuous.subtype_mk
    ((continuous_const (y := (0 : ℝ))).max ((continuous_id (X := ℝ)).min continuous_const)) _

private theorem picardClamp_eq {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    picardClamp hT s = ⟨s, hs⟩ := by
  ext; dsimp [picardClamp]; rw [min_eq_left hs.2, max_eq_right hs.1]

/-- Continuity on $[0, T]$ of the Duhamel integral curve for `dispersalSemigroup` with continuous
forcing `g`. -/
theorem continuousOn_dispersalDuhamel {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B T : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) (hT : 0 < T)
    (v₀ : CZeroOmega Ω) {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator t v₀ +
        ∫ s in (0 : ℝ)..t, (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator (t - s) (g s))
      (Set.Icc 0 T) := by
  let g_ext : ℝ → CZeroOmega Ω := fun s ↦ g (picardClamp hT s).1
  have hg_ext : ContinuousOn g_ext (Set.Icc 0 (T + 1)) :=
    (hg.comp_continuous (continuous_subtype_val.comp (continuous_picardClamp hT))
      fun s ↦ (picardClamp hT s).2).continuousOn
  have hderiv := hasDerivWithinAt_dispersalDuhamel hJ Ω hΩb hd_v hB
    (by linarith : 0 < T + 1) v₀ hg_ext
  intro t ht
  have hcongr : Set.EqOn (fun t ↦ (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator t v₀ +
        ∫ s in (0 : ℝ)..t, (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator (t - s) (g_ext s))
      (fun t ↦ (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator t v₀ +
        ∫ s in (0 : ℝ)..t, (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator (t - s) (g s))
      (Set.Icc 0 T) := fun r hr ↦ by
    refine congrArg (_ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [Set.uIcc_of_le hr.1] at hs; dsimp only [g_ext]
    rw [picardClamp_eq hT ⟨hs.1, hs.2.trans hr.2⟩]
  exact ((hderiv t ⟨ht.1, by linarith [ht.2]⟩).continuousWithinAt.mono
    (Set.Icc_subset_Ico_right (lt_add_one T))).congr hcongr.symm (hcongr ht).symm

private theorem waterDuhamel_congr_T_and_g (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T₁ T₂ : ℝ} (hd_w : 0 < d_w) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g₁ g₂ : ℝ → CZeroOmega Ω}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T₁)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T₂))
    {t : ℝ} (ht₁ : t ∈ Set.Icc 0 T₁) (ht₂ : t ∈ Set.Icc 0 T₂)
    (hgeq : ∀ s ∈ Set.Icc 0 t, g₁ s = g₂ s) :
    waterDuhamel hα hα1 hΩ hd_w hT₁ w₀ hg₁ t = waterDuhamel hα hα1 hΩ hd_w hT₂ w₀ hg₂ t := by
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht_pos
  · simp [waterDuhamel_zero]
  · apply dirichletC0ToL1_injective Ω.isOpen hΩ.isBounded
    rw [toLp_one_waterDuhamel hα hα1 hΩ hd_w hT₁ w₀ hg₁ ⟨ht_pos, ht₁.2⟩,
      toLp_one_waterDuhamel hα hα1 hΩ hd_w hT₂ w₀ hg₂ ⟨ht_pos, ht₂.2⟩]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht_pos.le] at hs; rw [hgeq s hs]

private theorem contractionSemigroup_zero_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (S : ContractionSemigroup X)
    (u : X) : S 0 u = u := by
  simpa only [ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
    S.toStronglyContinuousSemigroup.map_zero_apply u

private theorem semigroup_smul_add_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ContractionSemigroup X) {a b c d e f : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : a + b = e) (h2 : c + d = f) (u : X) :
    (Real.exp a • S c.toNNReal) (Real.exp b • S d.toNNReal u) = Real.exp e • S f.toNNReal u := by
  have hadd := S.toStronglyContinuousSemigroup.map_add c.toNNReal d.toNNReal
  rw [← Real.toNNReal_add hc hd] at hadd
  have hadd' : S c.toNNReal (S d.toNNReal u) = S (c + d).toNNReal u := by
    simpa only [ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ContinuousLinearMap.comp_apply] using (congrArg (fun T ↦ T u) hadd).symm
  rw [smul_apply, map_smul, smul_smul, ← Real.exp_add, h1, hadd', h2]

/-- Identification of `waterDuhamel` with the $L^1(\Omega)$ Bochner Duhamel formula on the closed
interval $[0, T]$. -/
theorem toLp_one_waterDuhamel_Icc (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    dirichletC0ToL1 hΩ.isBounded (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t) =
      Real.exp (-t) • dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (d_w * t).toNNReal
          (dirichletC0ToL1 hΩ.isBounded w₀) +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
          (d_w * (t - s)).toNNReal (CZeroOmega.toLp Ω 1 hΩ.isBounded (g s)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [waterDuhamel_zero, contractionSemigroup_zero_apply]
  · exact toLp_one_waterDuhamel hα hα1 hΩ hd_w hT w₀ hg ⟨ht_pos, ht.2⟩

private theorem intervalIntegrable_contractionSemigroup {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {a b t : ℝ} (hab : a ≤ b) {g : ℝ → X} (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun s ↦ S.realOperator (t - s) (g s)) volume a b :=
  ((continuous_contractionSemigroup_realOperator S).comp_continuousOn
    ((continuousOn_const.sub continuousOn_id).prodMk hg)).intervalIntegrable_of_Icc hab

private theorem intervalIntegrable_dirichletExp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {κ d_w a b t : ℝ} (hab : a ≤ b) {g : ℝ → X} (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun s ↦ Real.exp (-(κ * (t - s))) • S (d_w * (t - s)).toNNReal (g s))
      volume a b := by
  have hc : ContinuousOn (fun s ↦ Real.exp (-(κ * (t - s))) • S.realOperator (d_w * (t - s)) (g s))
      (Set.Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id)).neg).continuousOn.smul
      ((continuous_contractionSemigroup_realOperator S).comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).prodMk hg))
  refine (hc.congr fun s _ ↦ ?_).intervalIntegrable_of_Icc hab
  rw [S.toStronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]

/-- Exact evaluation of $\int_a^b \mu e^{-\mu(t - s)}\,ds = e^{-\mu(t - b)} - e^{-\mu(t - a)}$.
-/
theorem intervalIntegral_exp_mul_eq (μ t a b : ℝ) :
    ∫ s in a..b, μ * Real.exp (-μ * (t - s)) =
      Real.exp (-μ * (t - b)) - Real.exp (-μ * (t - a)) := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun r ↦ Real.exp (-μ * (t - r))) (μ * Real.exp (-μ * (t - s))) s := fun s _ ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ -μ * (t - r)) μ s := by
      simpa [sub_eq_add_neg] using (((hasDerivAt_id s).const_sub t).const_mul (-μ))
    convert hl.exp using 1; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id)))).intervalIntegrable a b)

private theorem dispersalDuhamel_split {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (v₀ : X) {g : ℝ → X}
    (hg : ContinuousOn g (Set.Icc 0 (t₁ + t₂))) :
    S.realOperator (t₁ + t₂) v₀ + ∫ s in (0 : ℝ)..(t₁ + t₂), S.realOperator (t₁ + t₂ - s) (g s) =
      S.realOperator t₂ (S.realOperator t₁ v₀ + ∫ s in (0 : ℝ)..t₁, S.realOperator (t₁ - s) (g s)) +
        ∫ u in (0 : ℝ)..t₂, S.realOperator (t₂ - u) (g (t₁ + u)) := by
  have hi_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t₁ + t₂ →
      IntervalIntegrable (fun s ↦ S.realOperator (t₁ + t₂ - s) (g s)) volume a b :=
    fun a b ha hab hb ↦ intervalIntegrable_contractionSemigroup S (t := t₁ + t₂) hab
      (hg.mono (Set.Icc_subset_Icc ha hb))
  have hpart1 : S.realOperator t₂ (∫ s in (0 : ℝ)..t₁, S.realOperator (t₁ - s) (g s)) =
      ∫ s in (0 : ℝ)..t₁, S.realOperator (t₁ + t₂ - s) (g s) := by
    rw [← (S.realOperator t₂).intervalIntegral_comp_comm (intervalIntegrable_contractionSemigroup S
      (t := t₁) ht₁ (hg.mono (Set.Icc_subset_Icc_right (by linarith))))]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht₁] at hs
    rw [← S.realOperator_add_apply t₂ (t₁ - s) ht₂ (sub_nonneg.mpr hs.2),
      show t₂ + (t₁ - s) = t₁ + t₂ - s by ring]
  have hpart2 : (∫ u in (0 : ℝ)..t₂, S.realOperator (t₂ - u) (g (t₁ + u))) =
      ∫ s in t₁..(t₁ + t₂), S.realOperator (t₁ + t₂ - s) (g s) := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u ↦ S.realOperator (t₂ - u) (g (t₁ + u))) t₁ (a := t₁) (b := t₁ + t₂)
    rw [sub_self, add_sub_cancel_left] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show t₂ - (s - t₁) = t₁ + t₂ - s by ring, show t₁ + (s - t₁) = s by ring]
  rw [map_add, ← S.realOperator_add_apply t₂ t₁ ht₂ ht₁, show t₂ + t₁ = t₁ + t₂ by ring,
    hpart1, hpart2, add_assoc, intervalIntegral.integral_add_adjacent_intervals
      (hi_all 0 t₁ le_rfl ht₁ (by linarith)) (hi_all t₁ (t₁ + t₂) ht₁ (by linarith) le_rfl)]

private theorem waterDuhamel_toLp_split {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {d_w t₁ t₂ : ℝ} (hd_w : 0 ≤ d_w) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (Z₀ : X) {G : ℝ → X}
    (hG : ContinuousOn G (Set.Icc 0 (t₁ + t₂))) :
    Real.exp (-(t₁ + t₂)) • S (d_w * (t₁ + t₂)).toNNReal Z₀ +
        ∫ s in (0 : ℝ)..(t₁ + t₂),
          Real.exp (-(t₁ + t₂ - s)) • S (d_w * (t₁ + t₂ - s)).toNNReal (G s) =
      Real.exp (-t₂) • S (d_w * t₂).toNNReal (Real.exp (-t₁) • S (d_w * t₁).toNNReal Z₀ +
          ∫ s in (0 : ℝ)..t₁, Real.exp (-(t₁ - s)) • S (d_w * (t₁ - s)).toNNReal (G s)) +
        ∫ u in (0 : ℝ)..t₂, Real.exp (-(t₂ - u)) • S (d_w * (t₂ - u)).toNNReal (G (t₁ + u)) := by
  let L : X →L[ℝ] X := Real.exp (-t₂) • S (d_w * t₂).toNNReal
  have hi_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t₁ + t₂ →
      IntervalIntegrable (fun s ↦ Real.exp (-(t₁ + t₂ - s)) •
        S (d_w * (t₁ + t₂ - s)).toNNReal (G s)) volume a b := fun a b ha hab hb ↦ by
    simpa only [one_mul] using intervalIntegrable_dirichletExp S (κ := 1) (d_w := d_w)
      (t := t₁ + t₂) hab (hG.mono (Set.Icc_subset_Icc ha hb))
  have h0 : L (Real.exp (-t₁) • S (d_w * t₁).toNNReal Z₀) =
      Real.exp (-(t₁ + t₂)) • S (d_w * (t₁ + t₂)).toNNReal Z₀ :=
    semigroup_smul_add_step S (mul_nonneg hd_w ht₂) (mul_nonneg hd_w ht₁) (by ring) (by ring) Z₀
  have h1 : L (∫ s in (0 : ℝ)..t₁, Real.exp (-(t₁ - s)) • S (d_w * (t₁ - s)).toNNReal (G s)) =
      ∫ s in (0 : ℝ)..t₁, Real.exp (-(t₁ + t₂ - s)) • S (d_w * (t₁ + t₂ - s)).toNNReal (G s) := by
    have h_int : IntervalIntegrable (fun s ↦ Real.exp (-(t₁ - s)) •
        S (d_w * (t₁ - s)).toNNReal (G s)) volume 0 t₁ := by
      simpa only [one_mul] using intervalIntegrable_dirichletExp S (κ := 1) (d_w := d_w)
        (t := t₁) ht₁ (hG.mono (Set.Icc_subset_Icc_right (by linarith)))
    rw [← L.intervalIntegral_comp_comm h_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht₁] at hs
    exact semigroup_smul_add_step S (mul_nonneg hd_w ht₂) (mul_nonneg hd_w (sub_nonneg.mpr hs.2))
      (by ring) (by ring) (G s)
  have h2 : (∫ u in (0 : ℝ)..t₂,
        Real.exp (-(t₂ - u)) • S (d_w * (t₂ - u)).toNNReal (G (t₁ + u))) =
      ∫ s in t₁..(t₁ + t₂),
        Real.exp (-(t₁ + t₂ - s)) • S (d_w * (t₁ + t₂ - s)).toNNReal (G s) := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u ↦ Real.exp (-(t₂ - u)) • S (d_w * (t₂ - u)).toNNReal (G (t₁ + u)))
      t₁ (a := t₁) (b := t₁ + t₂)
    rw [sub_self, add_sub_cancel_left] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show t₂ - (s - t₁) = t₁ + t₂ - s by ring, show t₁ + (s - t₁) = s by ring]
  change _ = L _ + _
  rw [map_add, h0, h1, h2, add_assoc, intervalIntegral.integral_add_adjacent_intervals
    (hi_all 0 t₁ le_rfl ht₁ (by linarith)) (hi_all t₁ (t₁ + t₂) ht₁ (by linarith) le_rfl)]

private theorem norm_contractionSemigroup_duhamel_sub_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {t : ℝ} (ht : 0 ≤ t) (v₁₀ v₂₀ : X) {g₁ g₂ : ℝ → X}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 t)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 t))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 t))
    (hbd : ∀ s ∈ Set.Icc 0 t, ‖g₁ s - g₂ s‖ ≤ u s) :
    ‖(S.realOperator t v₁₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₁ s)) -
        (S.realOperator t v₂₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₂ s))‖ ≤
      ‖v₁₀ - v₂₀‖ + ∫ s in (0 : ℝ)..t, u s := by
  have hint1 := intervalIntegrable_contractionSemigroup S (t := t) ht hg₁
  have hint2 := intervalIntegrable_contractionSemigroup S (t := t) ht hg₂
  have h1 : ‖S.realOperator t v₁₀ - S.realOperator t v₂₀‖ ≤ ‖v₁₀ - v₂₀‖ := by
    rw [← map_sub]; exact ((S.realOperator t).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real t))
  have hn_int : IntervalIntegrable
      (fun s ↦ ‖S.realOperator (t - s) (g₁ s) - S.realOperator (t - s) (g₂ s)‖) volume 0 t :=
    (((continuous_contractionSemigroup_realOperator S).comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk hg₁)).sub
      ((continuous_contractionSemigroup_realOperator S).comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).prodMk hg₂))).norm.intervalIntegrable_of_Icc ht
  have h2 : ‖∫ s in (0 : ℝ)..t, (S.realOperator (t - s) (g₁ s) - S.realOperator (t - s) (g₂ s))‖ ≤
      ∫ s in (0 : ℝ)..t, u s :=
    (intervalIntegral.norm_integral_le_integral_norm ht).trans <|
      intervalIntegral.integral_mono_on ht hn_int (hu.intervalIntegrable_of_Icc ht) fun s hs ↦ by
        rw [← map_sub]; exact ((S.realOperator (t - s)).le_opNorm _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real _)).trans (hbd s hs))
  calc ‖(S.realOperator t v₁₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₁ s)) -
          (S.realOperator t v₂₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₂ s))‖
      = ‖(S.realOperator t v₁₀ - S.realOperator t v₂₀) +
          ((∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₁ s)) -
            ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₂ s))‖ := by congr 1; abel
    _ = ‖(S.realOperator t v₁₀ - S.realOperator t v₂₀) +
          ∫ s in (0 : ℝ)..t, (S.realOperator (t - s) (g₁ s) - S.realOperator (t - s) (g₂ s))‖ := by
        rw [intervalIntegral.integral_sub hint1 hint2]
    _ ≤ ‖v₁₀ - v₂₀‖ + ∫ s in (0 : ℝ)..t, u s := (norm_add_le _ _).trans (add_le_add h1 h2)

private theorem norm_contractionSemigroup_duhamel_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {t : ℝ} (ht : 0 ≤ t) (v₀ : X) {g : ℝ → X} (hg : ContinuousOn g (Set.Icc 0 t))
    (L : ℝ) (hbd : ∀ s ∈ Set.Icc 0 t, ‖g s‖ ≤ L) :
    ‖S.realOperator t v₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g s)‖ ≤ ‖v₀‖ + t * L := by
  have hsub := norm_contractionSemigroup_duhamel_sub_le S ht v₀ 0 hg
    (continuousOn_const (c := (0 : X))) (continuousOn_const (c := L))
    (fun s hs ↦ show ‖g s - (0 : X)‖ ≤ L from by simpa only [sub_zero] using hbd s hs)
  simpa only [map_zero, intervalIntegral.integral_zero, add_zero, sub_zero,
    intervalIntegral.integral_const, smul_eq_mul] using hsub

private theorem norm_waterDuhamel_sub_integral_le (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₁₀ w₂₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g₁ g₂ : ℝ → CZeroOmega Ω}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 t))
    (hbd : ∀ s ∈ Set.Icc 0 t, ‖g₁ s - g₂ s‖ ≤ u s) :
    ‖waterDuhamel hα hα1 hΩ hd_w hT w₁₀ hg₁ t - waterDuhamel hα hα1 hΩ hd_w hT w₂₀ hg₂ t‖ ≤
      ‖w₁₀ - w₂₀‖ + ∫ s in (0 : ℝ)..t, u s := by
  have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.mul
      (((hg₁.mono (Set.Icc_subset_Icc_right ht.2)).sub
        (hg₂.mono (Set.Icc_subset_Icc_right ht.2))).norm)).intervalIntegrable_of_Icc ht.1
  exact (norm_waterDuhamel_sub_le hα hα1 hΩ hd_w hT w₁₀ w₂₀ hg₁ hg₂ ht).trans <| add_le_add
    (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [ht.1])))
    (intervalIntegral.integral_mono_on ht.1 hint1 (hu.intervalIntegrable_of_Icc ht.1) fun s hs ↦
      (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith [hs.2]))).trans (hbd s hs))

private theorem norm_waterDuhamel_le_const (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (L : ℝ) (hbd : ∀ s ∈ Set.Icc 0 t, ‖g s‖ ≤ L) :
    ‖waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t‖ ≤ ‖w₀‖ + t * L := by
  let W := (waterSemigroup hα hα1 hΩ hd_w.le).realOperator t w₀
  have hW : ‖W‖ ≤ ‖w₀‖ := ((waterSemigroup hα hα1 hΩ hd_w.le).realOperator t).le_opNorm w₀ |>.trans
    (mul_le_of_le_one_left (norm_nonneg _) ((norm_waterSemigroup_realOperator_le hα hα1 hΩ hd_w.le
      ht.1).trans (Real.exp_le_one_iff.mpr (by linarith [ht.1]))))
  have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * ‖g s‖) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.mul
      (hg.mono (Set.Icc_subset_Icc_right ht.2)).norm).intervalIntegrable_of_Icc ht.1
  have hmono : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖g s‖ ≤ t * L :=
    (intervalIntegral.integral_mono_on ht.1 hint1 (intervalIntegrable_const (c := L)) fun s hs ↦
      (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith [hs.2]))).trans (hbd s hs)).trans_eq
      (by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
  calc ‖waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t‖
      = ‖(waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t - W) + W‖ := by abel_nf
    _ ≤ t * L + ‖w₀‖ := (norm_add_le _ _).trans (add_le_add
        ((norm_waterDuhamel_sub_waterSemigroup_le hα hα1 hΩ hd_w hT w₀ hg ht).trans hmono) hW)
    _ = ‖w₀‖ + t * L := add_comm _ _

private abbrev PicardSpace (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T : ℝ) :=
  BoundedContinuousFunction (Set.Icc (0 : ℝ) T)
    (CZeroOmega Ω × DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))

private def picardU {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) (s : ℝ) : CZeroOmega Ω := (f (picardClamp hT s)).1

private def picardZ {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) (s : ℝ) : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  (f (picardClamp hT s)).2

private theorem continuous_picardU {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) : Continuous (picardU hT f) :=
  continuous_fst.comp (f.continuous.comp (continuous_picardClamp hT))

private theorem continuous_picardZ {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) : Continuous (picardZ hT f) :=
  continuous_snd.comp (f.continuous.comp (continuous_picardClamp hT))

private def picardFv {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) (s : ℝ) : CZeroOmega Ω :=
  ((picardU hT f s).mul (picardU hT f s)).mul (dirichletC0ToCZeroOmega Ω (picardZ hT f s))

private theorem continuousOn_picardFv {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) (f : PicardSpace Ω T) : ContinuousOn (picardFv hT f) (Set.Icc 0 T) :=
  continuousOn_cZeroOmega_mul (continuousOn_cZeroOmega_mul (continuous_picardU hT f).continuousOn
    (continuous_picardU hT f).continuousOn)
    ((dirichletC0ToCZeroOmega Ω).continuous.comp_continuousOn
      (continuous_picardZ hT f).continuousOn)

private theorem picard_dispersal_dist_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {T t L d : ℝ} (ht : t ∈ Set.Icc 0 T) (hTL : T * L ≤ 1 / 2) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (v₀ : X) {F₁ F₂ : ℝ → X} (hF₁ : ContinuousOn F₁ (Set.Icc 0 T))
    (hF₂ : ContinuousOn F₂ (Set.Icc 0 T)) (hbd : ∀ s ∈ Set.Icc 0 T, ‖F₁ s - F₂ s‖ ≤ L * d) :
    dist (S.realOperator t v₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F₁ s))
        (S.realOperator t v₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F₂ s)) ≤
      (1 / 2 : ℝ) * d := by
  rw [dist_eq_norm]
  have hle := norm_contractionSemigroup_duhamel_sub_le S ht.1 v₀ v₀
    (hF₁.mono (Set.Icc_subset_Icc_right ht.2)) (hF₂.mono (Set.Icc_subset_Icc_right ht.2))
    (continuousOn_const (c := L * d)) fun s hs ↦ hbd s ⟨hs.1, hs.2.trans ht.2⟩
  simp only [sub_self, norm_zero, zero_add, sub_zero, intervalIntegral.integral_const,
    smul_eq_mul] at hle
  calc _ ≤ t * (L * d) := hle
    _ ≤ T * (L * d) := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hL hd)
    _ = (T * L) * d := by ring
    _ ≤ (1 / 2 : ℝ) * d := mul_le_mul_of_nonneg_right hTL hd

private theorem picard_water_exp_dist_le (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {μ t L d : ℝ} (hμ : 0 ≤ μ) (ht : t ∈ Set.Icc 0 T) (hTL : T * L ≤ 1 / 2) (hL : 0 ≤ L)
    (hd : 0 ≤ d) {H₁ H₂ : ℝ → CZeroOmega Ω}
    (hE₁ : ContinuousOn (fun s ↦ Real.exp (μ * s) • H₁ s) (Set.Icc 0 T))
    (hE₂ : ContinuousOn (fun s ↦ Real.exp (μ * s) • H₂ s) (Set.Icc 0 T))
    (hbd : ∀ s ∈ Set.Icc 0 T, ‖H₁ s - H₂ s‖ ≤ L * d) :
    dist (Real.exp (-μ * t) • waterDuhamel hα hα1 hΩ hd_w hT w₀ hE₁ t)
        (Real.exp (-μ * t) • waterDuhamel hα hα1 hΩ hd_w hT w₀ hE₂ t) ≤
      (1 / 2 : ℝ) * d := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hle := norm_waterDuhamel_sub_integral_le hα hα1 hΩ hd_w hT w₀ w₀ hE₁ hE₂ ht
    (continuousOn_const (c := Real.exp (μ * t) * (L * d))) fun s hs ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hμ))
        (hbd s ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg _) (Real.exp_nonneg _)
  simp only [sub_self, norm_zero, zero_add, sub_zero, intervalIntegral.integral_const,
    smul_eq_mul] at hle
  calc Real.exp (-μ * t) *
        ‖waterDuhamel hα hα1 hΩ hd_w hT w₀ hE₁ t - waterDuhamel hα hα1 hΩ hd_w hT w₀ hE₂ t‖
      ≤ Real.exp (-μ * t) * (t * (Real.exp (μ * t) * (L * d))) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    _ = (Real.exp (-μ * t) * Real.exp (μ * t)) * (t * (L * d)) := by ring
    _ = t * (L * d) := by
        rw [← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ T * (L * d) := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hL hd)
    _ = (T * L) * d := by ring
    _ ≤ (1 / 2 : ℝ) * d := mul_le_mul_of_nonneg_right hTL hd

/-- Pointwise evaluation functional `v ↦ v x` on `CZeroOmega Ω` as a continuous linear map. -/
@[expose] def evalCLM_cZeroOmega (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : CZeroOmega Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by change |v x| ≤ 1 * ‖v‖; simpa only [one_mul] using v.norm_apply_le x

private theorem picardU_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) (s : ℝ) : picardU hT f s = (f (picardClamp hT s)).1 := rfl

private theorem picardZ_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) (s : ℝ) : picardZ hT f s = (f (picardClamp hT s)).2 := rfl

/-- Pointwise evaluation of `evalCLM_cZeroOmega Ω x` at `v`. -/
theorem evalCLM_cZeroOmega_apply (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (v : CZeroOmega Ω) : evalCLM_cZeroOmega Ω x v = v x := rfl

/-- Nonnegativity preservation for the dispersal Duhamel formula: if $v_0 \ge 0$ and $g(s) \ge 0$
for all $s \in [0, t]$, then $\mathcal{T}_{\mathcal{A}}(t) v_0 +
\int_0^t \mathcal{T}_{\mathcal{A}}(t - s) g(s)\,ds \ge 0$. -/
theorem dispersalDuhamel_nonneg {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v B t : ℝ} (hd_v : 0 ≤ d_v) (hB : 0 ≤ B) (ht : 0 ≤ t)
    {v₀ : CZeroOmega Ω} (hv₀ : ∀ x, 0 ≤ v₀ x) {g : ℝ → CZeroOmega Ω}
    (hg : ContinuousOn g (Set.Icc 0 t)) (hg_nn : ∀ s ∈ Set.Icc 0 t, ∀ x, 0 ≤ g s x)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ((dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator t v₀ +
      ∫ s in (0 : ℝ)..t,
        (dispersalSemigroup hJ Ω hΩb hd_v hB).realOperator (t - s) (g s)) x := by
  let S_A := dispersalSemigroup hJ Ω hΩb hd_v hB
  have h2 : 0 ≤ (∫ s in (0 : ℝ)..t, S_A.realOperator (t - s) (g s)) x := by
    change 0 ≤ evalCLM_cZeroOmega Ω x (∫ s in (0 : ℝ)..t, S_A.realOperator (t - s) (g s))
    rw [← (evalCLM_cZeroOmega Ω x).intervalIntegral_comp_comm
      (intervalIntegrable_contractionSemigroup S_A (t := t) ht hg)]
    exact intervalIntegral.integral_nonneg ht fun s hs ↦
      dispersalSemigroup_nonneg hJ Ω hΩb hd_v hB (sub_nonneg.mpr hs.2) (hg_nn s hs) x
  exact add_nonneg (dispersalSemigroup_nonneg hJ Ω hΩb hd_v hB ht hv₀ x) h2

/-- Grönwall uniqueness lemma on `[0, T]`: if `u : ℝ → ℝ` is continuous and nonnegative on
`[0, T]` and satisfies `u t ≤ L * ∫ s in 0..t, u s` for all `t ∈ [0, T]` with `0 ≤ L`, then
`u t = 0` on `[0, T]`. -/
theorem gronwall_zero_of_le_integral {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t)
    (hu_le : ∀ t ∈ Set.Icc 0 T, u t ≤ L * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Set.Icc 0 T, u t = 0 := by
  let c : ℝ := L + 1; have hc : 0 < c := by dsimp [c]; linarith
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-2 * c * t) * u t
  obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hu_cont)
  set M : ℝ := φ t₀
  have hM_nn : 0 ≤ M := mul_nonneg (Real.exp_nonneg _) (hu_nn t₀ ht₀)
  have hu_bound : ∀ s ∈ Set.Icc 0 t₀, u s ≤ M * Real.exp (2 * c * s) := fun s hs ↦ by
    have hmul := mul_le_mul_of_nonneg_left (ht₀_max ⟨hs.1, hs.2.trans ht₀.2⟩)
      (Real.exp_nonneg (2 * c * s))
    calc u s = Real.exp (2 * c * s) * φ s := by
          dsimp [φ]; rw [← mul_assoc, ← Real.exp_add, show 2 * c * s + -2 * c * s = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ M * Real.exp (2 * c * s) := hmul.trans_eq (mul_comm _ _)
  have hint_u_le : ∫ s in (0 : ℝ)..t₀, u s ≤ M * (2 * c)⁻¹ * Real.exp (2 * c * t₀) := by
    have hint2 : IntervalIntegrable (fun s ↦ M * Real.exp (2 * c * s)) volume 0 t₀ :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t₀
    have hmono := intervalIntegral.integral_mono_on ht₀.1
      ((hu_cont.mono (Set.Icc_subset_Icc_right ht₀.2)).intervalIntegrable_of_Icc ht₀.1)
      hint2 hu_bound
    have hderiv : ∀ s ∈ Set.uIcc 0 t₀,
        HasDerivAt (fun r ↦ M * (2 * c)⁻¹ * Real.exp (2 * c * r))
          (M * Real.exp (2 * c * s)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ 2 * c * r) (2 * c) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * c)
      convert (h1.exp).const_mul (M * (2 * c)⁻¹) using 1; field_simp [hc.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2] at hmono
    have h0 : 0 ≤ M * (2 * c)⁻¹ * Real.exp (2 * c * 0) := by positivity
    linarith
  have hM_le : M ≤ (L / (2 * c)) * M := by
    have hmul := mul_le_mul_of_nonneg_left
      ((hu_le t₀ ht₀).trans (mul_le_mul_of_nonneg_left hint_u_le hL))
      (Real.exp_nonneg (-2 * c * t₀))
    change M ≤ _ at hmul
    refine hmul.trans_eq ?_
    have hexp1 : Real.exp (-2 * c * t₀) * Real.exp (2 * c * t₀) = 1 := by
      rw [← Real.exp_add, show -2 * c * t₀ + 2 * c * t₀ = 0 by ring, Real.exp_zero]
    calc Real.exp (-2 * c * t₀) * (L * (M * (2 * c)⁻¹ * Real.exp (2 * c * t₀)))
        = (L * (2 * c)⁻¹) * M * (Real.exp (-2 * c * t₀) * Real.exp (2 * c * t₀)) := by ring
      _ = (L / (2 * c)) * M := by rw [hexp1, mul_one, div_eq_mul_inv]
  have hM_zero : M = 0 := by
    have : L / (2 * c) < 1 := by rw [div_lt_one (by positivity)]; dsimp [c]; linarith
    nlinarith
  intro t ht
  exact (mul_eq_zero.mp (le_antisymm ((ht₀_max ht).trans_eq hM_zero)
    (mul_nonneg (Real.exp_nonneg _) (hu_nn t ht)))).resolve_left (Real.exp_pos _).ne'

end Helpers

/-! ### Section 2: Mild solutions, uniqueness, `C¹` regularity, and local well-posedness -/

section LocalWellPosedness

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0}

/-- Predicate defining a mild solution `(v, w)` in `C([0, T], CZeroOmega Ω × DirichletC0Space ↑Ω)`
of the non-local Klausmeier model on `[0, T]` with initial datum `(v₀, w₀)`. -/
def IsMildKlausmeierSolution (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (A B : ℝ) (hB : 0 ≤ B)
    {T : ℝ} (hT : 0 < T) (v₀ : CZeroOmega Ω)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (v : ℝ → CZeroOmega Ω) (w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∃ (hv : ContinuousOn v (Set.Icc 0 T)) (hw : ContinuousOn w (Set.Icc 0 T)),
    ∀ t ∈ Set.Icc 0 T,
      v t = (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB).realOperator t v₀ +
        ∫ s in (0 : ℝ)..t, (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB).realOperator (t - s)
          (((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) ∧
      w t = waterDuhamel hα hα1 hΩ hd_w hT w₀
        (g := fun s ↦ -(((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) +
          CZeroOmega.constIndicator Ω A)
        (((continuousOn_cZeroOmega_mul (continuousOn_cZeroOmega_mul hv hv)
          ((dirichletC0ToCZeroOmega Ω).continuous.comp_continuousOn hw)).neg).add
          continuousOn_const) t

/-- Definitional characterization of `IsMildKlausmeierSolution`. -/
theorem isMildKlausmeierSolution_def (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (A B : ℝ) (hB : 0 ≤ B)
    {T : ℝ} (hT : 0 < T) (v₀ : CZeroOmega Ω)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (v : ℝ → CZeroOmega Ω) (w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w ↔
      ∃ (hv : ContinuousOn v (Set.Icc 0 T)) (hw : ContinuousOn w (Set.Icc 0 T)),
        ∀ t ∈ Set.Icc 0 T,
          v t = (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB).realOperator t v₀ +
            ∫ s in (0 : ℝ)..t,
              (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB).realOperator (t - s)
                (((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) ∧
          w t = waterDuhamel hα hα1 hΩ hd_w hT w₀
            (g := fun s ↦ -(((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) +
              CZeroOmega.constIndicator Ω A)
            (((continuousOn_cZeroOmega_mul (continuousOn_cZeroOmega_mul hv hv)
              ((dirichletC0ToCZeroOmega Ω).continuous.comp_continuousOn hw)).neg).add
              continuousOn_const) t :=
  Iff.rfl

/-- Characterization of `IsMildKlausmeierSolution` independent of the continuity proof term
supplied to `waterDuhamel`. -/
theorem isMildKlausmeierSolution_iff (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (A B : ℝ) (hB : 0 ≤ B)
    {T : ℝ} (hT : 0 < T) (v₀ : CZeroOmega Ω)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (v : ℝ → CZeroOmega Ω) (w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w ↔
      ContinuousOn v (Set.Icc 0 T) ∧ ContinuousOn w (Set.Icc 0 T) ∧
        ∃ (hg : ContinuousOn (fun s ↦
          -(((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) +
          CZeroOmega.constIndicator Ω A) (Set.Icc 0 T)),
        ∀ t ∈ Set.Icc 0 T,
          v t = (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB).realOperator t v₀ +
            ∫ s in (0 : ℝ)..t,
              (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB).realOperator (t - s)
                (((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) ∧
          w t = waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t :=
  ⟨fun ⟨hv, hw, h⟩ ↦ ⟨hv, hw, _, h⟩, fun ⟨hv, hw, _, h⟩ ↦ ⟨hv, hw, h⟩⟩

namespace IsMildKlausmeierSolution

variable {hα : 0 < α} {hα1 : α < 1} {J : EuclideanSpace ℝ (Fin n) → ℝ}
  {hJ : IsKlausmeierKernel J} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α}
  {d_v d_w : ℝ} {hd_v : 0 ≤ d_v} {hd_w : 0 < d_w} {A B : ℝ} {hB : 0 ≤ B}
  {T : ℝ} {hT : 0 < T} {v₀ : CZeroOmega Ω}
  {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}

/-- Continuity of the biomass component `v` on `[0, T]` for a mild solution `(v, w)`. -/
theorem continuousOn_fst
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w) :
    ContinuousOn v (Set.Icc 0 T) := h.1

/-- Continuity of the water component `w` on `[0, T]` for a mild solution `(v, w)`. -/
theorem continuousOn_snd
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w) :
    ContinuousOn w (Set.Icc 0 T) := h.2.1

/-- Continuity of the reaction term `s ↦ (v s)² (w s)` on `[0, T]` for a mild solution. -/
theorem continuousOn_reaction
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w) :
    ContinuousOn (fun s ↦ ((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s)))
      (Set.Icc 0 T) :=
  continuousOn_cZeroOmega_mul (continuousOn_cZeroOmega_mul h.continuousOn_fst h.continuousOn_fst)
    ((dirichletC0ToCZeroOmega Ω).continuous.comp_continuousOn h.continuousOn_snd)

/-- Continuity of the water forcing `s ↦ A - (v s)² (w s)` on `[0, T]` for a mild solution. -/
theorem continuousOn_waterForcing
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w) :
    ContinuousOn (fun s ↦ -(((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) +
      CZeroOmega.constIndicator Ω A) (Set.Icc 0 T) :=
  h.continuousOn_reaction.neg.add continuousOn_const

/-- Mild Duhamel representation of the biomass component `v t` for `t ∈ [0, T]`. -/
theorem v_eq (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    v t = (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB).realOperator t v₀ +
      ∫ s in (0 : ℝ)..t, (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB).realOperator (t - s)
        (((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) := (h.2.2 t ht).1

/-- Mild Duhamel representation of the water component `w t` for `t ∈ [0, T]`. -/
theorem w_eq (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hg : ContinuousOn (fun s ↦ -(((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) +
      CZeroOmega.constIndicator Ω A) (Set.Icc 0 T)) :
    w t = waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t := (h.2.2 t ht).2

/-- Initial condition `v 0 = v₀` for a mild solution `(v, w)`. -/
theorem apply_zero_fst
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w) : v 0 = v₀ := by
  rw [h.v_eq ⟨le_rfl, hT.le⟩, StronglyContinuousSemigroup.realOperator_zero_apply,
    intervalIntegral.integral_same, add_zero]

/-- Initial condition `w 0 = w₀` for a mild solution `(v, w)`. -/
theorem apply_zero_snd
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w) : w 0 = w₀ := by
  rw [h.w_eq ⟨le_rfl, hT.le⟩ h.continuousOn_waterForcing, waterDuhamel_zero]

/-- $L^1(\Omega)$ Bochner Duhamel representation of `w t` on `[0, T]` for a mild solution. -/
theorem toLp_one_w_eq
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    dirichletC0ToL1 hΩ.isBounded (w t) =
      Real.exp (-t) • dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (d_w * t).toNNReal
          (dirichletC0ToL1 hΩ.isBounded w₀) +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
          (d_w * (t - s)).toNNReal (CZeroOmega.toLp Ω 1 hΩ.isBounded
            (-(((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) +
              CZeroOmega.constIndicator Ω A)) := by
  rw [h.w_eq ht h.continuousOn_waterForcing,
    toLp_one_waterDuhamel_Icc hα hα1 hΩ hd_w hT w₀ h.continuousOn_waterForcing ht]

end IsMildKlausmeierSolution

/-- Congruence of mild solutions on `[0, T]` under pointwise equality on `[0, T]`. -/
theorem isMildKlausmeierSolution_congr (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} {hd_v : 0 ≤ d_v} {hd_w : 0 < d_w} {A B : ℝ} {hB : 0 ≤ B}
    {T : ℝ} {hT : 0 < T} {v₀ : CZeroOmega Ω}
    {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {v₁ v₂ : ℝ → CZeroOmega Ω}
    {w₁ w₂ : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv : Set.EqOn v₁ v₂ (Set.Icc 0 T)) (hw : Set.EqOn w₁ w₂ (Set.Icc 0 T))
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v₁ w₁) :
    IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v₂ w₂ := by
  refine ⟨h.continuousOn_fst.congr hv.symm, h.continuousOn_snd.congr hw.symm, fun t ht ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · rw [← hv ht, h.v_eq ht]
    refine congrArg (_ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩; rw [hv hsT, hw hsT]
  · rw [← hw ht, h.w_eq ht h.continuousOn_waterForcing]
    refine waterDuhamel_congr_T_and_g hα hα1 hΩ hd_w hT hT w₀ _ _ ht ht fun s hs ↦ ?_
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩; rw [hv hsT, hw hsT]

/-- Restriction of a mild solution from `[0, T₂]` to a shorter interval `[0, T₁]`. -/
theorem isMildKlausmeierSolution_mono (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} {hd_v : 0 ≤ d_v} {hd_w : 0 < d_w} {A B : ℝ} {hB : 0 ≤ B}
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT : T₁ ≤ T₂)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT₂ v₀ w₀ v w) :
    IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT₁ v₀ w₀ v w := by
  refine ⟨h.continuousOn_fst.mono (Set.Icc_subset_Icc_right hT),
    h.continuousOn_snd.mono (Set.Icc_subset_Icc_right hT), fun t ht ↦ ?_⟩
  have ht₂ : t ∈ Set.Icc 0 T₂ := ⟨ht.1, ht.2.trans hT⟩
  refine ⟨h.v_eq ht₂, ?_⟩
  rw [h.w_eq ht₂ h.continuousOn_waterForcing]
  exact waterDuhamel_congr_T_and_g hα hα1 hΩ hd_w hT₂ hT₁ w₀ _ _ ht₂ ht fun _ _ ↦ rfl

/-- Concatenation of two mild solutions on `[0, T₁]` and `[0, T₂]` matching at `t = T₁` yields a
mild solution on `[0, T₁ + T₂]`. -/
theorem isMildKlausmeierSolution_concat (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} {hd_v : 0 ≤ d_v} {hd_w : 0 < d_w} {A B : ℝ} {hB : 0 ≤ B}
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {v₁ v₂ : ℝ → CZeroOmega Ω}
    {w₁ w₂ : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h₁ : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT₁ v₀ w₀ v₁ w₁)
    (h₂ : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT₂ (v₁ T₁) (w₁ T₁) v₂ w₂) :
    IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB (add_pos hT₁ hT₂) v₀ w₀
      (fun t ↦ if t ≤ T₁ then v₁ t else v₂ (t - T₁))
      (fun t ↦ if t ≤ T₁ then w₁ t else w₂ (t - T₁)) := by
  let v : ℝ → CZeroOmega Ω := fun t ↦ if t ≤ T₁ then v₁ t else v₂ (t - T₁)
  let w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    fun t ↦ if t ≤ T₁ then w₁ t else w₂ (t - T₁)
  have hv_right : Set.EqOn v (fun t ↦ v₂ (t - T₁)) (Set.Icc T₁ (T₁ + T₂)) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [v, h₂.apply_zero_fst]
    · simp [v, not_le.mpr hlt]
  have hw_right : Set.EqOn w (fun t ↦ w₂ (t - T₁)) (Set.Icc T₁ (T₁ + T₂)) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [w, h₂.apply_zero_snd]
    · simp [w, not_le.mpr hlt]
  have hsub_map : MapsTo (fun t : ℝ ↦ t - T₁) (Set.Icc T₁ (T₁ + T₂)) (Set.Icc 0 T₂) :=
    fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  have hv_cont : ContinuousOn v (Set.Icc 0 (T₁ + T₂)) := by
    rw [← Set.Icc_union_Icc_eq_Icc hT₁.le (by linarith)]
    exact ContinuousOn.union_of_isClosed (h₁.continuousOn_fst.congr fun t ht ↦ by simp [v, ht.2])
      ((h₂.continuousOn_fst.comp (continuous_sub_right T₁).continuousOn hsub_map).congr hv_right)
      isClosed_Icc isClosed_Icc
  have hw_cont : ContinuousOn w (Set.Icc 0 (T₁ + T₂)) := by
    rw [← Set.Icc_union_Icc_eq_Icc hT₁.le (by linarith)]
    exact ContinuousOn.union_of_isClosed (h₁.continuousOn_snd.congr fun t ht ↦ by simp [w, ht.2])
      ((h₂.continuousOn_snd.comp (continuous_sub_right T₁).continuousOn hsub_map).congr hw_right)
      isClosed_Icc isClosed_Icc
  refine ⟨hv_cont, hw_cont, fun t ht ↦ ?_⟩
  let S_A := dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB
  let F_v : (ℝ → CZeroOmega Ω) →
      (ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) → ℝ → CZeroOmega Ω :=
    fun u z s ↦ ((u s).mul (u s)).mul (dirichletC0ToCZeroOmega Ω (z s))
  have hFv_cont : ContinuousOn (F_v v w) (Set.Icc 0 (T₁ + T₂)) :=
    continuousOn_cZeroOmega_mul (continuousOn_cZeroOmega_mul hv_cont hv_cont)
      ((dirichletC0ToCZeroOmega Ω).continuous.comp_continuousOn hw_cont)
  have hg_cont : ContinuousOn
      (fun s ↦ -(F_v v w s) + CZeroOmega.constIndicator Ω A) (Set.Icc 0 (T₁ + T₂)) :=
    hFv_cont.neg.add continuousOn_const
  by_cases ht1 : t ≤ T₁
  · have ht_Icc : t ∈ Set.Icc 0 T₁ := ⟨ht.1, ht1⟩
    refine ⟨?_, ?_⟩
    · rw [show (fun t ↦ if t ≤ T₁ then v₁ t else v₂ (t - T₁)) t = v₁ t by simp [ht1],
        h₁.v_eq ht_Icc]
      refine congrArg (_ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [Set.uIcc_of_le ht.1] at hs; simp [hs.2.trans ht1]
    · rw [show (fun t ↦ if t ≤ T₁ then w₁ t else w₂ (t - T₁)) t = w₁ t by simp [ht1],
        h₁.w_eq ht_Icc h₁.continuousOn_waterForcing]
      exact waterDuhamel_congr_T_and_g hα hα1 hΩ hd_w hT₁ (add_pos hT₁ hT₂) w₀ _ _ ht_Icc ht
        fun s hs ↦ by simp [hs.2.trans ht1]
  · rw [not_le] at ht1
    let τ : ℝ := t - T₁
    have hτ_Icc : τ ∈ Set.Icc 0 T₂ := ⟨sub_nonneg.mpr ht1.le, by linarith [ht.2]⟩
    have hsplit_t : T₁ + τ = t := by dsimp [τ]; ring
    have hFv_right : ∀ u ∈ Set.Icc 0 τ, F_v v w (T₁ + u) = F_v v₂ w₂ u := fun u hu ↦ by
      have hmem : T₁ + u ∈ Set.Icc T₁ (T₁ + T₂) :=
        ⟨by linarith [hu.1], by linarith [hu.2, hτ_Icc.2]⟩
      dsimp only [F_v]
      change ((v (T₁ + u)).mul (v (T₁ + u))).mul (dirichletC0ToCZeroOmega Ω (w (T₁ + u))) = _
      rw [hv_right hmem, hw_right hmem]; dsimp only; rw [add_sub_cancel_left]
    refine ⟨?_, ?_⟩
    · have hsp := dispersalDuhamel_split S_A hT₁.le hτ_Icc.1 v₀
        (hFv_cont.mono (Set.Icc_subset_Icc_right (by linarith [hτ_Icc.2])))
      rw [hsplit_t] at hsp
      have heq1 : ∫ s in (0 : ℝ)..T₁, S_A.realOperator (T₁ - s) (F_v v w s) =
          ∫ s in (0 : ℝ)..T₁, S_A.realOperator (T₁ - s) (F_v v₁ w₁ s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hT₁.le] at hs; dsimp only [F_v, v, w]; simp [hs.2]
      have heq2 : ∫ u in (0 : ℝ)..τ, S_A.realOperator (τ - u) (F_v v w (T₁ + u)) =
          ∫ u in (0 : ℝ)..τ, S_A.realOperator (τ - u) (F_v v₂ w₂ u) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hτ_Icc.1] at hu; rw [hFv_right u hu]
      dsimp only [F_v] at heq1 heq2 hsp
      rw [heq1, ← h₁.v_eq ⟨hT₁.le, le_rfl⟩, heq2] at hsp
      rw [show (fun t ↦ if t ≤ T₁ then v₁ t else v₂ (t - T₁)) t = v₂ τ by simp [not_le.mpr ht1, τ],
        h₂.v_eq hτ_Icc]
      exact hsp.symm
    · apply dirichletC0ToL1_injective Ω.isOpen hΩ.isBounded
      rw [show (fun t ↦ if t ≤ T₁ then w₁ t else w₂ (t - T₁)) t = w₂ τ by simp [not_le.mpr ht1, τ],
        h₂.toLp_one_w_eq hτ_Icc,
        toLp_one_waterDuhamel_Icc hα hα1 hΩ hd_w (add_pos hT₁ hT₂) w₀ hg_cont ht]
      set S₁ := dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
      have hsp := waterDuhamel_toLp_split S₁ hd_w.le hT₁.le hτ_Icc.1
        (dirichletC0ToL1 hΩ.isBounded w₀)
        ((CZeroOmega.toLp Ω 1 hΩ.isBounded).continuous.comp_continuousOn
          (hg_cont.mono (Set.Icc_subset_Icc_right (by linarith [hτ_Icc.2]))))
      dsimp only [Function.comp_def] at hsp; rw [hsplit_t] at hsp
      have heq1 : ∫ s in (0 : ℝ)..T₁, Real.exp (-(T₁ - s)) • S₁ (d_w * (T₁ - s)).toNNReal
            (CZeroOmega.toLp Ω 1 hΩ.isBounded (-(F_v v w s) + CZeroOmega.constIndicator Ω A)) =
          ∫ s in (0 : ℝ)..T₁, Real.exp (-(T₁ - s)) • S₁ (d_w * (T₁ - s)).toNNReal
            (CZeroOmega.toLp Ω 1 hΩ.isBounded
              (-(F_v v₁ w₁ s) + CZeroOmega.constIndicator Ω A)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hT₁.le] at hs; dsimp only [F_v, v, w]; simp [hs.2]
      have heq2 : ∫ u in (0 : ℝ)..τ, Real.exp (-(τ - u)) • S₁ (d_w * (τ - u)).toNNReal
            (CZeroOmega.toLp Ω 1 hΩ.isBounded
              (-(F_v v w (T₁ + u)) + CZeroOmega.constIndicator Ω A)) =
          ∫ u in (0 : ℝ)..τ, Real.exp (-(τ - u)) • S₁ (d_w * (τ - u)).toNNReal
            (CZeroOmega.toLp Ω 1 hΩ.isBounded
              (-(F_v v₂ w₂ u) + CZeroOmega.constIndicator Ω A)) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hτ_Icc.1] at hu; rw [hFv_right u hu]
      dsimp only [F_v] at heq1 heq2 hsp ⊢
      rw [heq1, ← h₁.toLp_one_w_eq ⟨hT₁.le, le_rfl⟩, heq2] at hsp
      exact hsp.symm

/-- Time-shift property of mild solutions: if `(v, w)` is a mild solution on `[0, T]` and
`0 ≤ t₀`, `0 < τ`, `t₀ + τ ≤ T`, then `s ↦ (v (t₀ + s), w (t₀ + s))` is a mild solution on
`[0, τ]` starting from `(v t₀, w t₀)`. -/
theorem isMildKlausmeierSolution_shift (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} {hd_v : 0 ≤ d_v} {hd_w : 0 < d_w} {A B : ℝ} {hB : 0 ≤ B}
    {T t₀ τ : ℝ} (hT : 0 < T) (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (ht₀τ : t₀ + τ ≤ T)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w) :
    IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hτ (v t₀) (w t₀)
      (fun s ↦ v (t₀ + s)) (fun s ↦ w (t₀ + s)) := by
  have hmap : MapsTo (fun s : ℝ ↦ t₀ + s) (Set.Icc 0 τ) (Set.Icc 0 T) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hv_c : ContinuousOn (fun s ↦ v (t₀ + s)) (Set.Icc 0 τ) :=
    h.continuousOn_fst.comp (continuous_const.add continuous_id).continuousOn hmap
  have hw_c : ContinuousOn (fun s ↦ w (t₀ + s)) (Set.Icc 0 τ) :=
    h.continuousOn_snd.comp (continuous_const.add continuous_id).continuousOn hmap
  have hg_c : ContinuousOn (fun s ↦
      -(((v (t₀ + s)).mul (v (t₀ + s))).mul (dirichletC0ToCZeroOmega Ω (w (t₀ + s)))) +
      CZeroOmega.constIndicator Ω A) (Set.Icc 0 τ) :=
    h.continuousOn_waterForcing.comp (continuous_const.add continuous_id).continuousOn hmap
  refine (isMildKlausmeierSolution_iff ..).2 ⟨hv_c, hw_c, hg_c, fun s hs ↦ ?_⟩
  have hmem : t₀ + s ∈ Set.Icc 0 T := hmap hs
  refine ⟨?_, ?_⟩
  · have hsp := dispersalDuhamel_split (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB)
      ht₀ hs.1 v₀ (h.continuousOn_reaction.mono (Set.Icc_subset_Icc_right hmem.2))
    rw [← h.v_eq ⟨ht₀, by linarith [hτ.le]⟩, ← h.v_eq hmem] at hsp
    exact hsp
  · apply dirichletC0ToL1_injective Ω.isOpen hΩ.isBounded
    rw [h.toLp_one_w_eq hmem, toLp_one_waterDuhamel_Icc hα hα1 hΩ hd_w hτ (w t₀) hg_c hs]
    set S₁ := dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
    have hsp := waterDuhamel_toLp_split S₁ hd_w.le ht₀ hs.1 (dirichletC0ToL1 hΩ.isBounded w₀)
      ((CZeroOmega.toLp Ω 1 hΩ.isBounded).continuous.comp_continuousOn
        (h.continuousOn_waterForcing.mono (Set.Icc_subset_Icc_right hmem.2)))
    dsimp only [Function.comp_def] at hsp
    rw [← h.toLp_one_w_eq ⟨ht₀, by linarith [hτ.le]⟩] at hsp
    exact hsp

/-- Uniqueness of mild solutions on `[0, T]`: any two mild solutions starting from the same
initial datum `(v₀, w₀)` coincide identically on `[0, T]`. -/
theorem isMildKlausmeierSolution_unique (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (A B : ℝ) (hB : 0 ≤ B)
    {T : ℝ} (hT : 0 < T) (v₀ : CZeroOmega Ω)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {v₁ v₂ : ℝ → CZeroOmega Ω}
    {w₁ w₂ : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h₁ : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v₁ w₁)
    (h₂ : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v₂ w₂) :
    ∀ t ∈ Set.Icc 0 T, v₁ t = v₂ t ∧ w₁ t = w₂ t := by
  obtain ⟨M₁v, hM₁v⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁.continuousOn_fst.norm
  obtain ⟨M₂v, hM₂v⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂.continuousOn_fst.norm
  obtain ⟨M₁w, hM₁w⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁.continuousOn_snd.norm
  let M : ℝ := max (max M₁v M₂v) M₁w
  have hbd_M : ∀ f ∈ Set.Icc 0 T, ‖v₁ f‖ ≤ M ∧ ‖v₂ f‖ ≤ M ∧ ‖w₁ f‖ ≤ M := fun s hs ↦ by
    have a1 := hM₁v s hs; have a2 := hM₂v s hs; have a3 := hM₁w s hs
    simp only [Real.norm_of_nonneg (norm_nonneg _)] at a1 a2 a3
    exact ⟨a1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      a2.trans ((le_max_right _ _).trans (le_max_left _ _)), a3.trans (le_max_right _ _)⟩
  let u : ℝ → ℝ := fun t ↦ ‖v₁ t - v₂ t‖ + ‖w₁ t - w₂ t‖
  have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
    (h₁.continuousOn_fst.sub h₂.continuousOn_fst).norm.add
      (h₁.continuousOn_snd.sub h₂.continuousOn_snd).norm
  have hFv_diff : ∀ s ∈ Set.Icc 0 T,
      ‖((v₁ s).mul (v₁ s)).mul (dirichletC0ToCZeroOmega Ω (w₁ s)) -
        ((v₂ s).mul (v₂ s)).mul (dirichletC0ToCZeroOmega Ω (w₂ s))‖ ≤
        (3 * M ^ 2) * u s := fun s hs ↦ by
    obtain ⟨hv1, hv2, hw1⟩ := hbd_M s hs
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans hv1
    have hmax : max ‖v₁ s - v₂ s‖ ‖w₁ s - w₂ s‖ ≤ u s :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact (norm_reaction_sub_le_of_bounds hM_nn hM_nn hv1 hv2 hw1).trans
      ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (by ring))
  have hu_le : ∀ t ∈ Set.Icc 0 T, u t ≤ (2 * (3 * M ^ 2)) * ∫ s in (0 : ℝ)..t, u s :=
    fun t ht ↦ by
      have hu_t := hu_cont.mono (Set.Icc_subset_Icc_right ht.2)
      have hv_diff : ‖v₁ t - v₂ t‖ ≤ (3 * M ^ 2) * ∫ s in (0 : ℝ)..t, u s := by
        rw [h₁.v_eq ht, h₂.v_eq ht]
        simpa [intervalIntegral.integral_const_mul] using norm_contractionSemigroup_duhamel_sub_le
          (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB) ht.1 v₀ v₀
          (h₁.continuousOn_reaction.mono (Set.Icc_subset_Icc_right ht.2))
          (h₂.continuousOn_reaction.mono (Set.Icc_subset_Icc_right ht.2))
          (continuousOn_const.mul hu_t) fun s hs ↦ hFv_diff s ⟨hs.1, hs.2.trans ht.2⟩
      have hw_diff : ‖w₁ t - w₂ t‖ ≤ (3 * M ^ 2) * ∫ s in (0 : ℝ)..t, u s := by
        rw [h₁.w_eq ht h₁.continuousOn_waterForcing, h₂.w_eq ht h₂.continuousOn_waterForcing]
        simpa [intervalIntegral.integral_const_mul] using norm_waterDuhamel_sub_integral_le
          hα hα1 hΩ hd_w hT w₀ w₀ h₁.continuousOn_waterForcing h₂.continuousOn_waterForcing ht
          (continuousOn_const.mul hu_t) fun s hs ↦ by
            have h_eq : (-(((v₁ s).mul (v₁ s)).mul (dirichletC0ToCZeroOmega Ω (w₁ s))) +
                  CZeroOmega.constIndicator Ω A) -
                (-(((v₂ s).mul (v₂ s)).mul (dirichletC0ToCZeroOmega Ω (w₂ s))) +
                  CZeroOmega.constIndicator Ω A) =
                -(((v₁ s).mul (v₁ s)).mul (dirichletC0ToCZeroOmega Ω (w₁ s)) -
                  ((v₂ s).mul (v₂ s)).mul (dirichletC0ToCZeroOmega Ω (w₂ s))) := by abel
            rw [h_eq, norm_neg]; exact hFv_diff s ⟨hs.1, hs.2.trans ht.2⟩
      linarith
  have hu_zero := gronwall_zero_of_le_integral hT.le (by positivity) hu_cont
    (fun t _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) hu_le
  intro t ht
  have hut := hu_zero t ht; dsimp only [u] at hut
  have hv_zero : ‖v₁ t - v₂ t‖ = 0 := by
    linarith [norm_nonneg (v₁ t - v₂ t), norm_nonneg (w₁ t - w₂ t)]
  have hw_zero : ‖w₁ t - w₂ t‖ = 0 := by
    linarith [norm_nonneg (v₁ t - v₂ t), norm_nonneg (w₁ t - w₂ t)]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hv_zero), sub_eq_zero.mp (norm_eq_zero.mp hw_zero)⟩

/-- Any mild solution `(v, w)` on `[0, T]` satisfies `v ∈ C¹([0, T), CZeroOmega Ω)` with
exact right-continuous Fréchet time derivative `d_v ℒ v + v² w - B v`. -/
theorem hasDerivWithinAt_of_isMildKlausmeierSolution (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} {hd_v : 0 ≤ d_v} {hd_w : 0 < d_w} {A B : ℝ} {hB : 0 ≤ B}
    {T : ℝ} {hT : 0 < T} {v₀ : CZeroOmega Ω}
    {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w) :
    ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt v (d_v • dispersalOp hJ Ω hΩ.isBounded (v t) +
        ((v t).mul (v t)).mul (dirichletC0ToCZeroOmega Ω (w t)) - B • v t)
        (Set.Ico 0 T) t := by
  have hduh := hasDerivWithinAt_dispersalDuhamel hJ Ω hΩ.isBounded hd_v hB hT v₀
    h.continuousOn_reaction
  intro t ht
  have hcongr : Set.EqOn
      (fun r ↦ (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB).realOperator r v₀ +
        ∫ s in (0 : ℝ)..r,
          (dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB).realOperator (r - s)
            (((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))))
      v (Set.Ico 0 T) := fun r hr ↦ (h.v_eq ⟨hr.1, hr.2.le⟩).symm
  have hres := (hduh t ht).congr_of_eventuallyEq_of_mem
    (eventually_nhdsWithin_of_forall fun r hr ↦ (hcongr hr).symm) ht
  have hrw : dispersalSemigroupGen hJ Ω hΩ.isBounded d_v B (v t) +
      ((v t).mul (v t)).mul (dirichletC0ToCZeroOmega Ω (w t)) =
      d_v • dispersalOp hJ Ω hΩ.isBounded (v t) +
        ((v t).mul (v t)).mul (dirichletC0ToCZeroOmega Ω (w t)) - B • v t := by
    rw [dispersalSemigroupGen_apply]; abel
  rwa [hcongr ht, hrw] at hres

/-- The right-hand side of the vegetation equation is continuous on `[0, T]` along any mild
solution `(v, w)`. -/
theorem continuousOn_deriv_of_isMildKlausmeierSolution (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} {hd_v : 0 ≤ d_v} {hd_w : 0 < d_w} {A B : ℝ} {hB : 0 ≤ B}
    {T : ℝ} {hT : 0 < T} {v₀ : CZeroOmega Ω}
    {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w) :
    ContinuousOn (fun t ↦ d_v • dispersalOp hJ Ω hΩ.isBounded (v t) +
      ((v t).mul (v t)).mul (dirichletC0ToCZeroOmega Ω (w t)) - B • v t) (Set.Icc 0 T) :=
  ((continuousOn_const (c := d_v)).smul
    ((dispersalOp hJ Ω hΩ.isBounded).continuous.comp_continuousOn h.continuousOn_fst)).add
    h.continuousOn_reaction |>.sub ((continuousOn_const (c := B)).smul h.continuousOn_fst)

/-- Uniform local existence horizon depending only on an initial norm bound `R` and `|A|`. -/
def localWellPosednessTime (R A : ℝ) : ℝ :=
  1 / (2 * ((R + 1) ^ 3 + |A| + 3 * (R + 1) ^ 2 + 1))

/-- Positivity of the uniform local existence horizon `localWellPosednessTime R A` when `0 ≤ R`.
-/
theorem localWellPosednessTime_pos {R : ℝ} (hR : 0 ≤ R) (A : ℝ) :
    0 < localWellPosednessTime R A := by
  unfold localWellPosednessTime; positivity

/-- Local-in-time Banach fixed-point existence of a mild solution on `[0, T]` for any
`0 < T ≤ localWellPosednessTime R A` whenever `‖v₀‖ ≤ R` and `‖w₀‖ ≤ R`. -/
theorem exists_mildKlausmeierSolution_of_bound (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (A B : ℝ) (hB : 0 ≤ B)
    {R T : ℝ} (hR : 0 ≤ R) (hT : 0 < T) (hT_le : T ≤ localWellPosednessTime R A)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ‖v₀‖ ≤ R) (hw₀ : ‖w₀‖ ≤ R) :
    ∃ (v : ℝ → CZeroOmega Ω) (w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w ∧
      ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ R + 1 ∧ ‖w t‖ ≤ R + 1 := by
  let M : ℝ := R + 1; have hM_pos : 0 < M := by linarith
  let D : ℝ := M ^ 3 + |A| + 3 * M ^ 2 + 1; have hD_pos : 0 < D := by positivity
  have hTD : T * D ≤ 1 / 2 := by
    have h1 : localWellPosednessTime R A = 1 / (2 * D) := rfl; rw [h1] at hT_le
    exact (mul_le_mul_of_nonneg_right hT_le hD_pos.le).trans_eq (by field_simp [hD_pos.ne'])
  have hTM1 : T * (M ^ 3 + |A|) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by dsimp [D]; linarith [sq_nonneg M]) hT.le).trans
      (hTD.trans (by norm_num))
  have hTM2 : T * (3 * M ^ 2) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (by dsimp [D]; linarith [pow_nonneg hM_pos.le 3, abs_nonneg A])
      hT.le).trans hTD
  let +nondep : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let S_A := dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB
  let Fw : PicardSpace Ω T → ℝ → CZeroOmega Ω :=
    fun f s ↦ -(picardFv hT f s) + CZeroOmega.constIndicator Ω A
  have hFw_cont : ∀ f : PicardSpace Ω T, ContinuousOn (Fw f) (Set.Icc 0 T) := fun f ↦
    (continuousOn_picardFv hT f).neg.add continuousOn_const
  let Φ₁ : PicardSpace Ω T → ℝ → CZeroOmega Ω := fun f t ↦
    S_A.realOperator t v₀ + ∫ s in (0 : ℝ)..t, S_A.realOperator (t - s) (picardFv hT f s)
  let Φ₂ : PicardSpace Ω T → ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    fun f t ↦ waterDuhamel hα hα1 hΩ hd_w hT w₀ (hFw_cont f) t
  let Φ : PicardSpace Ω T → PicardSpace Ω T := fun f ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ (Φ₁ f t.1, Φ₂ f t.1),
      (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_dispersalDuhamel hJ Ω hΩ.isBounded hd_v hB hT v₀
          (continuousOn_picardFv hT f))).prodMk
        (continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_waterDuhamel hα hα1 hΩ hd_w hT w₀ (hFw_cont f)))⟩
  let B_set : Set (PicardSpace Ω T) := Metric.closedBall 0 M
  have hFv_bound : ∀ f ∈ B_set, ∀ s ∈ Set.Icc 0 T, ‖picardFv hT f s‖ ≤ M ^ 3 := fun f hf s _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    have hu : ‖picardU hT f s‖ ≤ M :=
      (le_max_left _ _).trans ((f.norm_coe_le_norm (picardClamp hT s)).trans hf)
    have hz : ‖picardZ hT f s‖ ≤ M :=
      (le_max_right _ _).trans ((f.norm_coe_le_norm (picardClamp hT s)).trans hf)
    have hsq : ‖(picardU hT f s).mul (picardU hT f s)‖ ≤ M ^ 2 :=
      (CZeroOmega.norm_mul_le _ _).trans
        (by simpa [sq] using mul_le_mul hu hu (norm_nonneg _) hM_pos.le)
    refine (CZeroOmega.norm_mul_le _ _).trans ?_
    rw [(dirichletC0ToCZeroOmega Ω).norm_map]
    exact (mul_le_mul hsq hz (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h_mapsTo : MapsTo Φ B_set B_set := fun f hf ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, BoundedContinuousFunction.norm_le hM_pos.le]
    intro t
    have htle : t.1 * (M ^ 3 + |A|) ≤ 1 :=
      (mul_le_mul_of_nonneg_right t.2.2 (by positivity)).trans hTM1
    have hΦ₁ : ‖Φ₁ f t.1‖ ≤ M := (norm_contractionSemigroup_duhamel_le S_A t.2.1 v₀
      ((continuousOn_picardFv hT f).mono (Set.Icc_subset_Icc_right t.2.2)) (M ^ 3 + |A|)
      fun s hs ↦ (hFv_bound f hf s ⟨hs.1, hs.2.trans t.2.2⟩).trans
        (le_add_of_nonneg_right (abs_nonneg A))).trans (by dsimp [M]; linarith)
    have hΦ₂ : ‖Φ₂ f t.1‖ ≤ M :=
      (norm_waterDuhamel_le_const hα hα1 hΩ hd_w hT w₀ (hFw_cont f) t.2 (M ^ 3 + |A|)
        fun s hs ↦ by
          have h1 := hFv_bound f hf s ⟨hs.1, hs.2.trans t.2.2⟩
          have h2 := CZeroOmega.norm_constIndicator_le Ω A
          have h3 := norm_add_le (-(picardFv hT f s)) (CZeroOmega.constIndicator Ω A)
          rw [norm_neg] at h3; linarith).trans (by dsimp [M]; linarith)
    exact max_le hΦ₁ hΦ₂
  have h_contract : ContractingWith (1 / 2 : ℝ≥0) (h_mapsTo.restrict Φ B_set B_set) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    change dist (Φ f₁.1) (Φ f₂.1) ≤ (1 / 2 : ℝ) * dist f₁.1 f₂.1
    have hf₁ : ‖f₁.1‖ ≤ M := by
      have hm := f₁.2; dsimp [B_set] at hm; rwa [Metric.mem_closedBall, dist_zero_right] at hm
    have hf₂ : ‖f₂.1‖ ≤ M := by
      have hm := f₂.2; dsimp [B_set] at hm; rwa [Metric.mem_closedBall, dist_zero_right] at hm
    have hFv_lip : ∀ s ∈ Set.Icc 0 T, ‖picardFv hT f₁.1 s - picardFv hT f₂.1 s‖ ≤
        (3 * M ^ 2) * dist f₁.1 f₂.1 := fun s _ ↦ by
      have h1 : ‖picardU hT f₁.1 s‖ ≤ M :=
        (le_max_left _ _).trans ((f₁.1.norm_coe_le_norm _).trans hf₁)
      have h2 : ‖picardU hT f₂.1 s‖ ≤ M :=
        (le_max_left _ _).trans ((f₂.1.norm_coe_le_norm _).trans hf₂)
      have h3 : ‖picardZ hT f₁.1 s‖ ≤ M :=
        (le_max_right _ _).trans ((f₁.1.norm_coe_le_norm _).trans hf₁)
      have hd_pt : ‖f₁.1 (picardClamp hT s) - f₂.1 (picardClamp hT s)‖ ≤ dist f₁.1 f₂.1 := by
        simpa only [dist_eq_norm] using f₁.1.dist_coe_le_dist (picardClamp hT s)
      have hd_max : max ‖picardU hT f₁.1 s - picardU hT f₂.1 s‖
          ‖picardZ hT f₁.1 s - picardZ hT f₂.1 s‖ ≤ dist f₁.1 f₂.1 := by
        simp_rw [picardU_apply, picardZ_apply]
        exact max_le ((le_max_left _ _).trans hd_pt) ((le_max_right _ _).trans hd_pt)
      exact (norm_reaction_sub_le_of_bounds hM_pos.le hM_pos.le h1 h2 h3).trans
        ((mul_le_mul_of_nonneg_left hd_max (by positivity)).trans_eq (by ring))
    rw [BoundedContinuousFunction.dist_le (by positivity)]; intro t
    have hL_nn : 0 ≤ 3 * M ^ 2 := by positivity
    have hdist₁ := picard_dispersal_dist_le S_A t.2 hTM2 hL_nn dist_nonneg v₀
      (continuousOn_picardFv hT f₁.1) (continuousOn_picardFv hT f₂.1) hFv_lip
    have hdist₂ : dist (Φ₂ f₁.1 t.1) (Φ₂ f₂.1 t.1) ≤ (1 / 2 : ℝ) * dist f₁.1 f₂.1 := by
      rw [dist_eq_norm]
      have hle := norm_waterDuhamel_sub_integral_le hα hα1 hΩ hd_w hT w₀ w₀
        (hFw_cont f₁.1) (hFw_cont f₂.1) t.2
        (continuousOn_const (c := (3 * M ^ 2) * dist f₁.1 f₂.1)) fun s hs ↦ by
          have h_eq : Fw f₁.1 s - Fw f₂.1 s = -(picardFv hT f₁.1 s - picardFv hT f₂.1 s) := by
            dsimp [Fw]; abel
          rw [h_eq, norm_neg]; exact hFv_lip s ⟨hs.1, hs.2.trans t.2.2⟩
      simp only [sub_self, norm_zero, zero_add, sub_zero, intervalIntegral.integral_const,
        smul_eq_mul] at hle
      calc _ ≤ t.1 * ((3 * M ^ 2) * dist f₁.1 f₂.1) := hle
        _ ≤ T * ((3 * M ^ 2) * dist f₁.1 f₂.1) := mul_le_mul_of_nonneg_right t.2.2 (by positivity)
        _ = (T * (3 * M ^ 2)) * dist f₁.1 f₂.1 := by ring
        _ ≤ (1 / 2 : ℝ) * dist f₁.1 f₂.1 := mul_le_mul_of_nonneg_right hTM2 dist_nonneg
    exact max_le hdist₁ hdist₂
  obtain ⟨fstar, hfstar_mem, hfstar_fix, -⟩ :=
    h_contract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete h_mapsTo
      (Metric.mem_closedBall_self hM_pos.le) (edist_ne_top 0 (Φ 0))
  refine ⟨picardU hT fstar, picardZ hT fstar,
    ⟨(continuous_picardU hT fstar).continuousOn, (continuous_picardZ hT fstar).continuousOn,
      fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have hpt := DFunLike.congr_fun hfstar_fix ⟨t, ht⟩
    have hpt1 : Φ₁ fstar t = picardU hT fstar t := by
      have h1 := congrArg Prod.fst hpt
      change Φ₁ fstar t = (fstar ⟨t, ht⟩).1 at h1; dsimp [picardU]; rwa [picardClamp_eq hT ht]
    have hpt2 : Φ₂ fstar t = picardZ hT fstar t := by
      have h2 := congrArg Prod.snd hpt
      change Φ₂ fstar t = (fstar ⟨t, ht⟩).2 at h2; dsimp [picardZ]; rwa [picardClamp_eq hT ht]
    refine ⟨hpt1.symm, hpt2.symm.trans (waterDuhamel_congr_T_and_g hα hα1 hΩ hd_w hT hT w₀
      _ _ ht ht fun _ _ ↦ rfl)⟩
  · rw [Metric.mem_closedBall, dist_zero_right] at hfstar_mem
    have h1 := (fstar.norm_coe_le_norm (picardClamp hT t)).trans hfstar_mem
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩

/-- Local-in-time well-posedness (repaired for mild solutions): for every initial datum
`(v₀, w₀) ∈ CZeroOmega Ω × DirichletC0Space ↑Ω`, there exist `T > 0` and a unique mild solution
`(v, w)` in `C([0, T], CZeroOmega Ω × DirichletC0Space ↑Ω)` with
`v ∈ C¹([0, T), CZeroOmega Ω)`. -/
theorem exists_unique_mildKlausmeierSolution (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (A B : ℝ) (hB : 0 ≤ B)
    (v₀ : CZeroOmega Ω) (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (T : ℝ) (hT : 0 < T),
      ∃ (v : ℝ → CZeroOmega Ω) (w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w ∧
        (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt v (d_v • dispersalOp hJ Ω hΩ.isBounded (v t) +
          ((v t).mul (v t)).mul (dirichletC0ToCZeroOmega Ω (w t)) - B • v t)
          (Set.Ico 0 T) t) ∧
        (∀ v' w', IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v' w' →
          ∀ t ∈ Set.Icc 0 T, v' t = v t ∧ w' t = w t) := by
  let R : ℝ := max ‖v₀‖ ‖w₀‖
  have hR : 0 ≤ R := le_trans (norm_nonneg v₀) (le_max_left _ _)
  let T : ℝ := localWellPosednessTime R A
  have hT : 0 < T := localWellPosednessTime_pos hR A
  obtain ⟨v, w, hsol, _⟩ := exists_mildKlausmeierSolution_of_bound hα hα1 hJ hΩ hd_v hd_w A B hB
    hR hT le_rfl (le_max_left _ _) (le_max_right _ _)
  exact ⟨T, hT, v, w, hsol, hasDerivWithinAt_of_isMildKlausmeierSolution hα hα1 hJ hΩ hsol,
    fun v' w' hsol' ↦ isMildKlausmeierSolution_unique hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀
      hsol' hsol⟩

end LocalWellPosedness

end Papers.arxiv_2601_06681
