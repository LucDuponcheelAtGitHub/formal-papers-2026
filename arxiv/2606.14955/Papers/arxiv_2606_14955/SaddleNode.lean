module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie C. Blackwood, Katerina Nik, Simon
   Nik, "Dynamics of Coral-Macroalgae Interactions under Crowding", arXiv:2606.14955,
   https://arxiv.org/abs/2606.14955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2606_14955.Interior
public import Papers.arxiv_2606_14955.Sotomayor

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Saddle-Node Bifurcation of Interior Equilibria

This module formalizes Subsection 5.2 (**Theorem 5.5**) of
Blackwood, Nik, and Nik (`arXiv:2606.14955`):

- Fourth derivative `reducedLFourthDeriv` of `L(y)` and the concavity jet dichotomy at an interior
  point `y₃ ∈ (0, y_C)`: under strict concavity of `L` on `(0, y_C]`, either `L''(y₃) < 0` or
  `L''(y₃) = L'''(y₃) = 0` and `L⁽⁴⁾(y₃) = -6 g / (y₃ (1 - y₃)⁵) < 0`.
- Right and left null eigenvectors `saddleNodeVecU`, `saddleNodeVecW`, simple zero eigenvalue,
  transversal parameter derivative `Wᵀ F_g(E₃⋆, g⋆) = -x₃⋆ / (1 - y₃⋆) ≠ 0`, and quadratic Hessian
  projection `Wᵀ D²F(E₃⋆, g⋆)(U, U) = x₃⋆ L''(y₃⋆)` (`june.tex`, lines 862--880).
- **Theorem 5.5 (`thm_saddlenode`)**: Under `(GA)`, strict concavity of `L_{g⋆}` on `(0, y_C]`, and
  `g⋆ > g₁`, for every `δ > 0` the planar system undergoes a saddle-node fold bifurcation at the
  unique interior equilibrium `E₃⋆ = (K(y₃⋆), y₃⋆)` as `g` crosses `g⋆`: no interior equilibria
  exist for `g ∈ (g⋆, γ - n)`, a unique nonhyperbolic equilibrium `E₃⋆` exists at `g = g⋆`, and in
  a left neighborhood `(g⋆ - η, g⋆)` exactly two interior equilibria exist—a locally asymptotically
  stable node `E₁⋆(g)` and an unstable saddle `E₂⋆(g)`—which coalesce at `E₃⋆` as `g → (g⋆)⁻`.
- **Quadratic Sotomayor & scalar normal-form specialization (`isSotomayorSaddleNode_eqE3`,
  `thm_saddlenode_quadratic`)**: When `L''_{g⋆}(y₃⋆) < 0` (including unconditionally for
  `0 < δ ≤ 1` or `δ ≥ 2` with Eq. (4.4)), both Sotomayor's planar saddle-node criterion
  Eq. (5.3) and `Bifurcation.exists_saddleNode_subcritical` hold with nonvanishing quadratic
  fold curvature.
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff

namespace Papers.arxiv_2606_14955

noncomputable section

/-! ### 1. Fourth Derivative of `L` and Concavity Jet Dichotomy -/

/-- Fourth derivative `L⁽⁴⁾(y)` of the reduced scalar function `L(y)` on `(0, 1)`. -/
@[expose]
def reducedLFourthDeriv (p : ModelParams) (y : ℝ) : ℝ :=
  p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * (p.δ - 3) * p.d * y ^ (p.δ - 4) / (p.a + p.b) -
    24 * p.g / (1 - y) ^ 5

theorem reducedLFourthDeriv_def (p : ModelParams) (y : ℝ) :
    reducedLFourthDeriv p y =
      p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * (p.δ - 3) * p.d * y ^ (p.δ - 4) / (p.a + p.b) -
        24 * p.g / (1 - y) ^ 5 :=
  rfl

theorem reducedLFourthDeriv_apply (p : ModelParams) (y : ℝ) :
    reducedLFourthDeriv p y =
      p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * (p.δ - 3) * p.d * y ^ (p.δ - 4) / (p.a + p.b) -
        24 * p.g / (1 - y) ^ 5 :=
  rfl

/-- Fourth derivative `HasDerivAt` for `L'''(y)` on `y > 0, y ≠ 1`. -/
theorem hasDerivAt_reducedLThirdDeriv {p : ModelParams} {y : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1) :
    HasDerivAt (reducedLThirdDeriv p) (reducedLFourthDeriv p y) y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (p.δ - 3)) ((p.δ - 3) * y ^ (p.δ - 3 - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
  have h1 :
      HasDerivAt
        (fun t : ℝ ↦ p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * p.d * t ^ (p.δ - 3) / (p.a + p.b))
        (p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * p.d *
          ((p.δ - 3) * y ^ (p.δ - 3 - 1)) / (p.a + p.b)) y :=
    (hrpow.const_mul (p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * p.d)).div_const (p.a + p.b)
  have hden : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 4) (-4 * (1 - y) ^ 3) y := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
    refine (hsub.pow 4).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 6 * p.g / (1 - t) ^ 4) (24 * p.g / (1 - y) ^ 5) y := by
    refine ((hasDerivAt_const y (6 * p.g)).fun_div hden (pow_ne_zero 4 h1y)).congr_deriv ?_
    field_simp [h1y]
    ring
  refine (h1.fun_sub h2).congr_deriv ?_
  simp only [reducedLFourthDeriv_apply]
  have hexp : p.δ - 3 - 1 = p.δ - 4 := by ring
  rw [hexp]
  ring

/-- Under `(GA)` and strict concavity of `L` on `(0, y_C]`, `L''(y) ≤ 0` for all `y ∈ (0, y_C)`. -/
theorem reducedLSecondDeriv_nonpos_of_strictConcaveOn {p : ModelParams} (h : GeneralAssumptions p)
    (hconc : StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL p))
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (yC p)) :
    reducedLSecondDeriv p y ≤ 0 := by
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  have hconc_ioo : StrictConcaveOn ℝ (Ioo 0 (yC p)) (reducedL p) :=
    ⟨convex_Ioo 0 (yC p), fun x hx z hz hxz a b ha hb hab ↦
      hconc.2 ⟨hx.1, hx.2.le⟩ ⟨hz.1, hz.2.le⟩ hxz ha hb hab⟩
  have hanti1 := hconc_ioo.strictAntiOn_deriv fun z hz ↦
    (hasDerivAt_reducedL (p := p) hz.1 (lt_trans hz.2 hyC_lt1).ne).differentiableAt
  have hanti : StrictAntiOn (reducedLDeriv p) (Ioo 0 (yC p)) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    rw [← (hasDerivAt_reducedL (p := p) hy₁.1 (lt_trans hy₁.2 hyC_lt1).ne).deriv,
      ← (hasDerivAt_reducedL (p := p) hy₂.1 (lt_trans hy₂.2 hyC_lt1).ne).deriv]
    exact hanti1 hy₁ hy₂ hlt
  by_contra hpos
  push Not at hpos
  have hlim := (hasDerivAt_reducedLDeriv (p := p) hy.1
    (lt_trans hy.2 hyC_lt1).ne).tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t⁻¹ • (reducedLDeriv p (y + t) - reducedLDeriv p y) ∧ y + t < yC p := by
    refine Filter.Eventually.and (hlim.eventually (lt_mem_nhds hpos)) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hy.2)] with t ht
    linarith [ht.2]
  obtain ⟨t, ⟨hslope_pos, hy_add_lt⟩, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  change 0 < t at ht_pos
  simp only [smul_eq_mul] at hslope_pos
  have hyt_mem : y + t ∈ Ioo (0 : ℝ) (yC p) := ⟨by linarith [hy.1, ht_pos], hy_add_lt⟩
  have hdec : reducedLDeriv p (y + t) < reducedLDeriv p y :=
    hanti hy hyt_mem (lt_add_of_pos_right y ht_pos)
  have hprod_neg : t⁻¹ * (reducedLDeriv p (y + t) - reducedLDeriv p y) < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr ht_pos) (sub_neg.mpr hdec)
  linarith

/-- **Concavity jet dichotomy**: Under `(GA)` and strict concavity of `L` on `(0, y_C]`, at every
interior point `y₃ ∈ (0, y_C)` either `L''(y₃) < 0` or `L''(y₃) = L'''(y₃) = 0` with exact
fourth derivative `L⁽⁴⁾(y₃) = -6 g / (y₃ (1 - y₃)⁵) < 0`. -/
theorem reducedLSecondDeriv_neg_or_fourthDeriv_eq {p : ModelParams} (h : GeneralAssumptions p)
    (hconc : StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL p))
    {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p)) :
    reducedLSecondDeriv p y₃ < 0 ∨
      (reducedLSecondDeriv p y₃ = 0 ∧
        reducedLThirdDeriv p y₃ = 0 ∧
        reducedLFourthDeriv p y₃ = -6 * p.g / (y₃ * (1 - y₃) ^ 5) ∧
        reducedLFourthDeriv p y₃ < 0) := by
  have hle : reducedLSecondDeriv p y₃ ≤ 0 :=
    reducedLSecondDeriv_nonpos_of_strictConcaveOn h hconc hy₃
  rcases lt_or_eq_of_le hle with hneg | hzero
  · exact Or.inl hneg
  · right
    have hyC_lt1 : yC p < 1 := yC_lt_one h
    have hy₃_lt1 : y₃ < 1 := lt_trans hy₃.2 hyC_lt1
    have h1y_pos : 0 < 1 - y₃ := sub_pos.mpr hy₃_lt1
    have h1y_ne : 1 - y₃ ≠ 0 := h1y_pos.ne'
    have hy₃_ne : y₃ ≠ 0 := hy₃.1.ne'
    have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
    have hlocmax : IsLocalMax (reducedLSecondDeriv p) y₃ := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds hy₃.1 hy₃.2) fun y hy ↦ ?_
      rw [hzero]
      exact reducedLSecondDeriv_nonpos_of_strictConcaveOn h hconc hy
    have hthird : reducedLThirdDeriv p y₃ = 0 :=
      hlocmax.hasDerivAt_eq_zero (hasDerivAt_reducedLSecondDeriv hy₃.1 hy₃_lt1.ne)
    set A : ℝ := p.γ * p.δ * (p.δ - 1) * p.d * y₃ ^ (p.δ - 2) / (p.a + p.b)
    have hA_eq : A = 2 * p.g / (1 - y₃) ^ 3 := by
      have h2 := hzero
      rw [reducedLSecondDeriv_apply] at h2
      dsimp only [A]
      linarith
    have hrpow3 : y₃ ^ (p.δ - 3) = y₃ ^ (p.δ - 2) / y₃ := by
      rw [show p.δ - 3 = (p.δ - 2) - 1 by ring, Real.rpow_sub_one hy₃_ne]
    have hrpow4 : y₃ ^ (p.δ - 4) = y₃ ^ (p.δ - 3) / y₃ := by
      rw [show p.δ - 4 = (p.δ - 3) - 1 by ring, Real.rpow_sub_one hy₃_ne]
    have hthird_A : A * (p.δ - 2) / y₃ = 6 * p.g / (1 - y₃) ^ 4 := by
      have h3 := hthird
      rw [reducedLThirdDeriv_apply, hrpow3] at h3
      have hid :
          p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * p.d * (y₃ ^ (p.δ - 2) / y₃) / (p.a + p.b) =
            A * (p.δ - 2) / y₃ := by
        dsimp only [A]
        field_simp [hab_ne, hy₃_ne]
      linarith
    have hrel : (p.δ - 2) * (1 - y₃) = 3 * y₃ := by
      rw [hA_eq] at hthird_A
      have hg_ne : p.g ≠ 0 := h.g_pos.ne'
      field_simp [h1y_ne, hy₃_ne] at hthird_A
      nlinarith [h.g_pos]
    have hfourth : reducedLFourthDeriv p y₃ = -6 * p.g / (y₃ * (1 - y₃) ^ 5) := by
      rw [reducedLFourthDeriv_apply, hrpow4, hrpow3]
      have hid :
          p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * (p.δ - 3) * p.d *
              (y₃ ^ (p.δ - 2) / y₃ / y₃) / (p.a + p.b) =
            (A * (p.δ - 2) / y₃) * (p.δ - 3) / y₃ := by
        dsimp only [A]
        field_simp [hab_ne, hy₃_ne]
      rw [hid, hthird_A]
      have hlin : (p.δ - 3) * (1 - y₃) - 4 * y₃ = -1 := by
        calc (p.δ - 3) * (1 - y₃) - 4 * y₃
            = (p.δ - 2) * (1 - y₃) - (1 - y₃) - 4 * y₃ := by ring
          _ = 3 * y₃ - (1 - y₃) - 4 * y₃ := by rw [hrel]
          _ = -1 := by ring
      field_simp [h1y_ne, hy₃_ne]
      linear_combination 6 * p.g * hlin
    have hfourth_neg : reducedLFourthDeriv p y₃ < 0 := by
      rw [hfourth]
      exact div_neg_of_neg_of_pos (by linarith [h.g_pos])
        (mul_pos hy₃.1 (pow_pos h1y_pos 5))
    exact ⟨hzero, hthird, hfourth, hfourth_neg⟩

/-! ### 2. Unique Critical Coexistence State `E₃⋆` at `g = g⋆` -/

/-- Under `(GA)` and `g₁ < g⋆`, the shifted parameters `p.withGrazing (gStar p)` satisfy `(GA)`
and preserve `y_C`. -/
theorem generalAssumptions_withGrazing_gStar {p : ModelParams} (h : GeneralAssumptions p)
    (hgStar : g1 p < gStar p) :
    GeneralAssumptions (p.withGrazing (gStar p)) ∧ yC (p.withGrazing (gStar p)) = yC p := by
  have hg1_ord := g1_mem_Ioo h
  have hgStar_ord := gStar_mem_Ico h
  exact ⟨h.withGrazing (lt_trans hg1_ord.1 hgStar) (by linarith [hgStar_ord.2]),
    yC_withGrazing h (lt_trans hg1_ord.1 hgStar) (by linarith [hgStar_ord.2])⟩

/-- Existence and uniqueness of the nonhyperbolic interior equilibrium `E₃⋆ = (K(y₃⋆), y₃⋆)` at
`g = g⋆`, together with the strict global maximum property `g̃(y) < g⋆` for `y ∈ [0, y_C] \ {y₃⋆}`,
whenever `g⋆ > g₁` and `L_{g⋆}` is strictly concave on `(0, y_C]`. -/
theorem existsUnique_y3_at_gStar {p : ModelParams} (h : GeneralAssumptions p)
    (hgStar : g1 p < gStar p)
    (hconc : StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL (p.withGrazing (gStar p)))) :
    ∃! y₃ : ℝ,
      y₃ ∈ Ioo (0 : ℝ) (yC p) ∧
      IsInteriorEquilibrium (p.withGrazing (gStar p)) (coralNullcline p y₃, y₃) ∧
      reducedL (p.withGrazing (gStar p)) y₃ = 0 ∧
      reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0 ∧
      tildeG p y₃ = gStar p ∧
      ∀ y ∈ Icc (0 : ℝ) (yC p), y ≠ y₃ → tildeG p y < gStar p := by
  set pStar := p.withGrazing (gStar p)
  obtain ⟨hpStar, hyC_eq⟩ := generalAssumptions_withGrazing_gStar h hgStar
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  have hconc_icc : StrictConcaveOn ℝ (Icc (0 : ℝ) (yC p)) (reducedL pStar) := by
    have h1 : StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC pStar)) (reducedL pStar) := by
      rwa [hyC_eq]
    have h2 := (strictConcaveOn_reducedL_Icc_iff_Ioc hpStar).mpr h1
    rwa [hyC_eq] at h2
  obtain ⟨yHat, hyHat_icc, hmax⟩ := exists_isMaxOn_tildeG h
  have hgStar_eq : gStar p = tildeG p yHat := gStar_eq_of_isMaxOn hyHat_icc hmax
  have hyHat_mem : yHat ∈ Ioo (0 : ℝ) (yC p) := by
    refine ⟨lt_of_le_of_ne hyHat_icc.1 ?_, lt_of_le_of_ne hyHat_icc.2 ?_⟩
    · rintro rfl; rw [tildeG_zero h] at hgStar_eq; linarith
    · rintro rfl; rw [tildeG_yC h] at hgStar_eq; linarith [(thresholds_ordering h).2.1]
  have hyHat_lt1 : yHat < 1 := lt_trans hyHat_mem.2 hyC_lt1
  have hyHat_star : yHat ∈ Ioo (0 : ℝ) (yC pStar) := by rwa [hyC_eq]
  have hLyHat : reducedL pStar yHat = 0 := by
    rw [reducedL_eq_tildeG_div pStar hyHat_lt1.ne, tildeG_withGrazing, ModelParams.withGrazing_g,
      ← hgStar_eq, sub_self, zero_div]
  have hL_nonpos : ∀ y ∈ Icc (0 : ℝ) (yC p), reducedL pStar y ≤ 0 := by
    intro y hy
    have hy1 : y ≠ 1 := (lt_of_le_of_lt hy.2 hyC_lt1).ne
    rw [reducedL_eq_tildeG_div pStar hy1, tildeG_withGrazing, ModelParams.withGrazing_g]
    apply div_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr (lt_of_le_of_lt hy.2 hyC_lt1).le)
    have hle : tildeG p y ≤ tildeG p yHat := hmax hy
    linarith [hgStar_eq]
  have hlocmax : IsLocalMax (reducedL pStar) yHat := by
    refine Filter.eventually_of_mem (Icc_mem_nhds hyHat_mem.1 hyHat_mem.2) fun y hy ↦ ?_
    rw [hLyHat]
    exact hL_nonpos y hy
  have hLyHat' : reducedLDeriv pStar yHat = 0 :=
    hlocmax.hasDerivAt_eq_zero (hasDerivAt_reducedL hyHat_mem.1 hyHat_lt1.ne)
  have hint := (isInteriorEquilibrium_iff_reducedL hpStar (coralNullcline p yHat) yHat).mpr
    ⟨hyHat_star, rfl, hLyHat⟩
  have hstrict_max : ∀ y ∈ Icc (0 : ℝ) (yC p), y ≠ yHat → tildeG p y < gStar p := by
    intro y hy hne
    have hy_lt1 : y < 1 := lt_of_le_of_lt hy.2 hyC_lt1
    have hle : tildeG p y ≤ gStar p := by rw [hgStar_eq]; exact hmax hy
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hLy : reducedL pStar y = 0 := by
      rw [reducedL_eq_tildeG_div pStar hy_lt1.ne, tildeG_withGrazing, ModelParams.withGrazing_g,
        heq, sub_self, zero_div]
    have hmid_mem : (yHat + y) / 2 ∈ Icc (0 : ℝ) (yC p) :=
      ⟨by linarith [hyHat_mem.1, hy.1], by linarith [hyHat_mem.2, hy.2]⟩
    have hineq := hconc_icc.2 hyHat_icc hy (Ne.symm hne)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hcomb : (1 / 2 : ℝ) * yHat + (1 / 2 : ℝ) * y = (yHat + y) / 2 := by ring
    simp only [smul_eq_mul] at hineq
    rw [hcomb, hLyHat, hLy] at hineq
    linarith [hL_nonpos _ hmid_mem]
  refine ⟨yHat, ⟨hyHat_mem, hint, hLyHat, hLyHat', hgStar_eq.symm, hstrict_max⟩, ?_⟩
  rintro y' ⟨hy'_mem, _, _, _, hy'_eq, _⟩
  by_contra hne
  exact (hstrict_max y' ⟨hy'_mem.1.le, hy'_mem.2.le⟩ hne).ne hy'_eq

/-! ### 3. Sotomayor Eigenvectors and Derivatives at `E₃⋆` (`june.tex`, lines 862--880) -/

/-- Right null eigenvector `U = (-(b + δ d (y₃⋆)^{δ - 1}) / (a + b), 1)` of `J(E₃⋆)` at `g = g⋆`
(`june.tex`, line 865). -/
@[expose]
def saddleNodeVecU (p : ModelParams) (y₃ : ℝ) : Fin 2 → ℝ :=
  ![-(p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) / (p.a + p.b), 1]

theorem saddleNodeVecU_def (p : ModelParams) (y₃ : ℝ) :
    saddleNodeVecU p y₃ = ![-(p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) / (p.a + p.b), 1] :=
  rfl

/-- Left null eigenvector `W = (1, -γ x₃⋆ / ((a + b) y₃⋆))` of `J(E₃⋆)` at `g = g⋆`
(`june.tex`, line 865). -/
@[expose]
def saddleNodeVecW (p : ModelParams) (y₃ : ℝ) : Fin 2 → ℝ :=
  ![1, -p.γ * coralNullcline p y₃ / ((p.a + p.b) * y₃)]

theorem saddleNodeVecW_def (p : ModelParams) (y₃ : ℝ) :
    saddleNodeVecW p y₃ = ![1, -p.γ * coralNullcline p y₃ / ((p.a + p.b) * y₃)] :=
  rfl

/-- Simple zero eigenpair verification for `D_X F(E₃⋆, g⋆)` with `U, W` (`june.tex`, line 865). -/
theorem isSimpleZeroEigenpair_eqE3 {p : ModelParams} (h : GeneralAssumptions p)
    (hgStar : g1 p < gStar p) {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
    (hL : reducedL (p.withGrazing (gStar p)) y₃ = 0)
    (hL' : reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0) :
    IsSimpleZeroEigenpair2x2
      (spatialJacobian2x2 (fun g' X ↦ planarField (p.withGrazing g') X)
        (gStar p) (coralNullcline p y₃, y₃))
      (saddleNodeVecU p y₃) (saddleNodeVecW p y₃) := by
  set pStar := p.withGrazing (gStar p)
  obtain ⟨hpStar, hyC_eq⟩ := generalAssumptions_withGrazing_gStar h hgStar
  have hy₃_star : y₃ ∈ Ioo (0 : ℝ) (yC pStar) := by rwa [hyC_eq]
  have hy₃_lt1 : y₃ < 1 := lt_trans hy₃.2 (yC_lt_one h)
  have hy₃_ne : y₃ ≠ 0 := hy₃.1.ne'
  have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  have hx₃_pos : 0 < coralNullcline p y₃ := (coralNullcline_mem_Ioo h hy₃).1
  have hint := (isInteriorEquilibrium_iff_reducedL hpStar (coralNullcline p y₃) y₃).mpr
    ⟨hy₃_star, rfl, hL⟩
  have hF0 : macroFactor pStar (coralNullcline p y₃) y₃ = 0 :=
    (mul_eq_zero.mp (congrArg Prod.fst hint.2)).resolve_left hx₃_pos.ne'
  have hG0 : coralFactor pStar (coralNullcline p y₃) y₃ = 0 :=
    (mul_eq_zero.mp (congrArg Prod.snd hint.2)).resolve_left hy₃_ne
  have hFy_eq : p.a - p.γ - gStar p / (1 - y₃) ^ 2 = p.γ * (saddleNodeVecU p y₃ 0) := by
    have hL'_exp : p.γ * (p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) / (p.a + p.b) +
        (p.a - p.γ) - gStar p / (1 - y₃) ^ 2 = 0 := by
      simpa [reducedLDeriv_apply, pStar] using hL'
    simp only [saddleNodeVecU_def, Matrix.cons_val_zero]
    field_simp [hab_ne] at hL'_exp ⊢
    linarith
  have hJ_eq :
      spatialJacobian2x2 (fun g' X ↦ planarField (p.withGrazing g') X)
        (gStar p) (coralNullcline p y₃, y₃) =
      planarJacobian pStar (coralNullcline p y₃) y₃ :=
    spatialJacobian2x2_eq_of_hasFDerivAt
      (hasFDerivAt_planarField (p := pStar) h.δ_pos hy₃_lt1.ne)
  rw [isSimpleZeroEigenpair2x2_iff, hJ_eq]
  have hdet0 : (planarJacobian pStar (coralNullcline p y₃) y₃).det = 0 := by
    have hd := planarJacobian_det_interior hpStar hy₃_star hL
    have hc : coralNullcline pStar y₃ = coralNullcline p y₃ := rfl
    rw [hc] at hd
    rw [hd, hL', mul_zero]
  have htr_neg : (planarJacobian pStar (coralNullcline p y₃) y₃).trace < 0 :=
    planarJacobian_trace_interior_neg hpStar hy₃_star hL
  refine ⟨?_, ?_, ?_, hdet0, htr_neg.ne⟩
  · refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [planarJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.zero_apply, pStar, ModelParams.withGrazing_a, ModelParams.withGrazing_b,
        ModelParams.withGrazing_γ, ModelParams.withGrazing_g, hF0, zero_sub, hFy_eq]
      simp [saddleNodeVecU_def]
      ring
    · simp only [planarJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.zero_apply, pStar, ModelParams.withGrazing_a, ModelParams.withGrazing_b,
        ModelParams.withGrazing_d, ModelParams.withGrazing_δ, hG0, zero_sub, saddleNodeVecU_def]
      field_simp [hab_ne]
      ring
  · refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [planarJacobian_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.zero_apply, pStar, ModelParams.withGrazing_a, ModelParams.withGrazing_b,
        ModelParams.withGrazing_γ, hF0, zero_sub, saddleNodeVecW_def]
      field_simp [hab_ne, hy₃_ne]
      ring
    · simp only [planarJacobian_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.zero_apply, pStar, ModelParams.withGrazing_a, ModelParams.withGrazing_b,
        ModelParams.withGrazing_γ, ModelParams.withGrazing_g, ModelParams.withGrazing_d,
        ModelParams.withGrazing_δ, hG0, zero_sub, hFy_eq, saddleNodeVecU_def, saddleNodeVecW_def]
      field_simp [hab_ne, hy₃_ne]
      ring
  · simp only [dotProduct, Fin.sum_univ_two, saddleNodeVecW_def, saddleNodeVecU_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpow : 0 < y₃ ^ (p.δ - 1) := Real.rpow_pos_of_pos hy₃.1 _
    have h1 : -(p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) / (p.a + p.b) < 0 :=
      div_neg_of_neg_of_pos
        (neg_neg_of_pos (add_pos h.b_pos (mul_pos (mul_pos h.δ_pos h.d_pos) hpow))) h.a_add_b_pos
    have h2 : -p.γ * coralNullcline p y₃ / ((p.a + p.b) * y₃) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [h.γ_pos, hx₃_pos]) (mul_pos h.a_add_b_pos hy₃.1)
    linarith

/-- Transversal parameter derivative `Wᵀ F_g(E₃⋆, g⋆) = -x₃⋆ / (1 - y₃⋆) ≠ 0`
(`june.tex`, line 867). -/
theorem param_deriv_planarField_eqE3 {p : ModelParams} (h : GeneralAssumptions p)
    {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p)) :
    let W := saddleNodeVecW p y₃
    let E₃ := (coralNullcline p y₃, y₃)
    W 0 * (deriv (fun g' ↦ planarField (p.withGrazing g') E₃) (gStar p)).1 +
      W 1 * (deriv (fun g' ↦ planarField (p.withGrazing g') E₃) (gStar p)).2 =
      -coralNullcline p y₃ / (1 - y₃) ∧
    -coralNullcline p y₃ / (1 - y₃) ≠ 0 := by
  intro W E₃
  have hx₃_pos : 0 < coralNullcline p y₃ := (coralNullcline_mem_Ioo h hy₃).1
  have hy₃_lt1 : y₃ < 1 := lt_trans hy₃.2 (yC_lt_one h)
  have h1y_pos : 0 < 1 - y₃ := sub_pos.mpr hy₃_lt1
  have h1_d :
      HasDerivAt (fun g' : ℝ ↦ E₃.1 * macroFactor (p.withGrazing g') E₃.1 E₃.2)
        (-coralNullcline p y₃ / (1 - y₃)) (gStar p) := by
    have hfun : (fun g' : ℝ ↦ E₃.1 * macroFactor (p.withGrazing g') E₃.1 E₃.2) =
        fun g' ↦ E₃.1 * (p.γ * (1 - E₃.1) - p.n + (p.a - p.γ) * E₃.2) +
          (-coralNullcline p y₃ / (1 - y₃)) * g' := by
      ext g'
      simp only [E₃, macroFactor_apply, ModelParams.withGrazing_γ, ModelParams.withGrazing_n,
        ModelParams.withGrazing_a, ModelParams.withGrazing_g]
      ring
    rw [hfun]
    simpa using (hasDerivAt_const (gStar p)
      (E₃.1 * (p.γ * (1 - E₃.1) - p.n + (p.a - p.γ) * E₃.2))).fun_add
      ((hasDerivAt_id (gStar p)).const_mul (-coralNullcline p y₃ / (1 - y₃)))
  have h2_d :
      HasDerivAt (fun g' : ℝ ↦ E₃.2 * coralFactor (p.withGrazing g') E₃.1 E₃.2) 0 (gStar p) := by
    simpa [coralFactor_apply] using
      hasDerivAt_const (gStar p) (E₃.2 * coralFactor p E₃.1 E₃.2)
  have hprod :
      deriv (fun g' ↦ planarField (p.withGrazing g') E₃) (gStar p) =
        (-coralNullcline p y₃ / (1 - y₃), 0) :=
    (h1_d.prodMk h2_d).deriv
  rw [hprod]
  refine ⟨?_, (div_neg_of_neg_of_pos (neg_lt_zero.mpr hx₃_pos) h1y_pos).ne⟩
  simp [W, saddleNodeVecW_def]

/-- Quadratic Hessian projection `Wᵀ D²F(E₃⋆, g⋆)(U, U) = x₃⋆ L''_{g⋆}(y₃⋆)`
(`june.tex`, lines 869--879). -/
theorem second_fderiv_planarField_eqE3 {p : ModelParams} (h : GeneralAssumptions p)
    {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
    (hL' : reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0) :
    let U := saddleNodeVecU p y₃
    let W := saddleNodeVecW p y₃
    let E₃ := (coralNullcline p y₃, y₃)
    W 0 * (fderiv ℝ (fderiv ℝ (planarField (p.withGrazing (gStar p)))) E₃
        (U 0, U 1) (U 0, U 1)).1 +
      W 1 * (fderiv ℝ (fderiv ℝ (planarField (p.withGrazing (gStar p)))) E₃
        (U 0, U 1) (U 0, U 1)).2 =
      coralNullcline p y₃ * reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ := by
  intro U W E₃
  set pStar := p.withGrazing (gStar p)
  set u : ℝ × ℝ := (U 0, U 1)
  have hu1 : u.1 = -(p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) / (p.a + p.b) := rfl
  have hu2 : u.2 = 1 := rfl
  have hy₃_lt1 : y₃ < 1 := lt_trans hy₃.2 (yC_lt_one h)
  have h1y : 1 - y₃ ≠ 0 := (sub_pos.mpr hy₃_lt1).ne'
  have hy₃_ne : y₃ ≠ 0 := hy₃.1.ne'
  have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  have hFy_eq : p.a - p.γ - gStar p / (1 - y₃) ^ 2 = p.γ * u.1 := by
    have hL'_exp : p.γ * (p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) / (p.a + p.b) +
        (p.a - p.γ) - gStar p / (1 - y₃) ^ 2 = 0 := by
      simpa [reducedLDeriv_apply, pStar] using hL'
    rw [hu1]
    field_simp [hab_ne] at hL'_exp ⊢
    linarith
  let g₁ : ℝ × ℝ → ℝ := fun q ↦
    (macroFactor pStar q.1 q.2 - p.γ * q.1) * u.1 +
      q.1 * (p.a - p.γ - gStar p / (1 - q.2) ^ 2) * u.2
  let g₂ : ℝ × ℝ → ℝ := fun q ↦
    -(p.a + p.b) * q.2 * u.1 +
      (coralFactor pStar q.1 q.2 - q.2 * (p.b + p.δ * p.d * q.2 ^ (p.δ - 1))) * u.2
  have hf_eq : ∀ᶠ q in 𝓝 E₃, fderiv ℝ (planarField pStar) q u = (g₁ q, g₂ q) := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hy₃_lt1] with q
      (hq1 : q.2 < 1)
    rw [(hasFDerivAt_planarField (p := pStar) h.δ_pos hq1.ne).fderiv]
    ext <;> simp [ODE.prodMatrixCLM_apply, planarJacobian_def, g₁, g₂, pStar]
  set d₁ : ℝ := -2 * gStar p * coralNullcline p y₃ / (1 - y₃) ^ 3
  have hg₁_deriv : HasDerivAt (fun t : ℝ ↦ g₁ (E₃ + t • u)) d₁ 0 := by
    have hfun : (fun t : ℝ ↦ g₁ (E₃ + t • u)) = fun t : ℝ ↦
        (macroFactor pStar (E₃.1 + t * u.1) (y₃ + t * u.2) - p.γ * (E₃.1 + t * u.1)) * u.1 +
          (E₃.1 + t * u.1) * (p.a - p.γ - gStar p / (1 - (y₃ + t * u.2)) ^ 2) * u.2 := by
      ext t; simp [g₁, E₃]
    rw [hfun]
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - (y₃ + t * u.2)) (-u.2) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        ((hasDerivAt_const (0 : ℝ) y₃).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const u.2))
    have hfrac1 : HasDerivAt (fun t : ℝ ↦ gStar p / (1 - (y₃ + t * u.2)))
        (gStar p * u.2 / (1 - y₃) ^ 2) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (gStar p)).fun_div hden
        (by simpa using h1y)).congr_deriv ?_
      simp only [zero_mul, add_zero]
      field_simp [h1y]
      ring
    have hF_d : HasDerivAt (fun t : ℝ ↦ macroFactor pStar (E₃.1 + t * u.1) (y₃ + t * u.2))
        (-p.γ * u.1 + (p.a - p.γ - gStar p / (1 - y₃) ^ 2) * u.2) 0 := by
      have ha : HasDerivAt
          (fun t : ℝ ↦ p.γ * (1 - (E₃.1 + t * u.1)) - p.n + (p.a - p.γ) * (y₃ + t * u.2))
          (-p.γ * u.1 + (p.a - p.γ) * u.2) 0 := by
        refine (((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
          ((hasDerivAt_const (0 : ℝ) E₃.1).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const u.1))).const_mul p.γ).sub_const p.n).fun_add
          (((hasDerivAt_const (0 : ℝ) y₃).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const u.2)).const_mul (p.a - p.γ))).congr_deriv ?_
        ring
      exact (ha.fun_sub hfrac1).congr_deriv (by ring)
    have hterm1 : HasDerivAt
        (fun t : ℝ ↦ (macroFactor pStar (E₃.1 + t * u.1) (y₃ + t * u.2) -
          p.γ * (E₃.1 + t * u.1)) * u.1)
        ((-2 * p.γ * u.1 + (p.a - p.γ - gStar p / (1 - y₃) ^ 2) * u.2) * u.1) 0 := by
      refine ((hF_d.fun_sub (((hasDerivAt_const (0 : ℝ) E₃.1).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const u.1)).const_mul p.γ)).mul_const u.1).congr_deriv ?_
      ring
    have hsq_d : HasDerivAt (fun t : ℝ ↦ (1 - (y₃ + t * u.2)) ^ 2) (-2 * (1 - y₃) * u.2) 0 := by
      refine (hden.pow 2).congr_deriv ?_
      simp only [Nat.cast_ofNat, zero_mul, add_zero]
      ring
    have hfrac2 : HasDerivAt (fun t : ℝ ↦ p.a - p.γ - gStar p / (1 - (y₃ + t * u.2)) ^ 2)
        (-2 * gStar p * u.2 / (1 - y₃) ^ 3) 0 := by
      have hdiv := (hasDerivAt_const (0 : ℝ) (gStar p)).fun_div hsq_d
        (pow_ne_zero 2 (by simpa using h1y))
      refine ((hasDerivAt_const (0 : ℝ) (p.a - p.γ)).fun_sub hdiv).congr_deriv ?_
      simp only [zero_mul, add_zero]
      field_simp [h1y]
      ring
    have hx_d : HasDerivAt (fun t : ℝ ↦ E₃.1 + t * u.1) u.1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) E₃.1).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const u.1)
    have hterm2 := (hx_d.fun_mul hfrac2).mul_const u.2
    refine (hterm1.fun_add hterm2).congr_deriv ?_
    simp only [zero_mul, add_zero, E₃, d₁]
    rw [hFy_eq, hu2]
    ring
  set d₂ : ℝ := -2 * (p.a + p.b) * u.1 - 2 * p.b - p.δ * (p.δ + 1) * p.d * y₃ ^ (p.δ - 1)
  have hg₂_deriv : HasDerivAt (fun t : ℝ ↦ g₂ (E₃ + t • u)) d₂ 0 := by
    have hfun : (fun t : ℝ ↦ g₂ (E₃ + t • u)) = fun t : ℝ ↦
        -(p.a + p.b) * (y₃ + t * u.2) * u.1 +
          (coralFactor pStar (E₃.1 + t * u.1) (y₃ + t * u.2) -
            (y₃ + t * u.2) * (p.b + p.δ * p.d * (y₃ + t * u.2) ^ (p.δ - 1))) * u.2 := by
      ext t; simp [g₂, E₃]
    rw [hfun]
    have hy_d : HasDerivAt (fun t : ℝ ↦ y₃ + t * u.2) u.2 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) y₃).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const u.2)
    have hy0_at : y₃ + (0 : ℝ) * u.2 ≠ 0 := by simpa using hy₃_ne
    have hrpow1 : HasDerivAt (fun t : ℝ ↦ (y₃ + t * u.2) ^ p.δ) (p.δ * y₃ ^ (p.δ - 1) * u.2) 0 := by
      have h0 : HasDerivAt (fun x : ℝ ↦ x ^ p.δ)
          (p.δ * (y₃ + (0 : ℝ) * u.2) ^ (p.δ - 1)) (y₃ + (0 : ℝ) * u.2) :=
        Real.hasDerivAt_rpow_const (Or.inl hy0_at)
      simpa [Function.comp_def, mul_assoc] using h0.comp (0 : ℝ) hy_d
    have hrpow2 : HasDerivAt (fun t : ℝ ↦ (y₃ + t * u.2) ^ (p.δ - 1))
        ((p.δ - 1) * y₃ ^ (p.δ - 2) * u.2) 0 := by
      have h0 : HasDerivAt (fun x : ℝ ↦ x ^ (p.δ - 1))
          ((p.δ - 1) * (y₃ + (0 : ℝ) * u.2) ^ (p.δ - 1 - 1)) (y₃ + (0 : ℝ) * u.2) :=
        Real.hasDerivAt_rpow_const (Or.inl hy0_at)
      have hexp : p.δ - 1 - 1 = p.δ - 2 := by ring
      simpa [Function.comp_def, hexp, mul_assoc] using h0.comp (0 : ℝ) hy_d
    have hcor_d : HasDerivAt (fun t : ℝ ↦ coralFactor pStar (E₃.1 + t * u.1) (y₃ + t * u.2))
        (-(p.a + p.b) * u.1 - p.b * u.2 - p.d * (p.δ * y₃ ^ (p.δ - 1) * u.2)) 0 := by
      have hlin : HasDerivAt
          (fun t : ℝ ↦ p.b - p.m₀ - (p.a + p.b) * (E₃.1 + t * u.1) - p.b * (y₃ + t * u.2))
          (-(p.a + p.b) * u.1 - p.b * u.2) 0 := by
        refine ((((hasDerivAt_const (0 : ℝ) (p.b - p.m₀)).fun_sub
          (((hasDerivAt_const (0 : ℝ) E₃.1).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const u.1)).const_mul (p.a + p.b))).fun_sub
          (hy_d.const_mul p.b))).congr_deriv ?_
        ring
      exact hlin.fun_sub (hrpow1.const_mul p.d)
    have hprod_d := hy_d.fun_mul
      ((hasDerivAt_const (0 : ℝ) p.b).fun_add (hrpow2.const_mul (p.δ * p.d)))
    have hfull := ((hy_d.const_mul (-(p.a + p.b))).mul_const u.1).fun_add
      ((hcor_d.fun_sub hprod_d).mul_const u.2)
    refine hfull.congr_deriv ?_
    simp only [zero_mul, add_zero, d₂]
    have hrpow_mul : y₃ * y₃ ^ (p.δ - 2) = y₃ ^ (p.δ - 1) := by
      rw [show p.δ - 2 = (p.δ - 1) - 1 by ring, Real.rpow_sub_one hy₃_ne (p.δ - 1)]
      field_simp [hy₃_ne]
    rw [hu2]
    calc -(p.a + p.b) * 1 * u.1 +
            (-(p.a + p.b) * u.1 - p.b * 1 - p.d * (p.δ * y₃ ^ (p.δ - 1) * 1) -
              (1 * (p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) +
                y₃ * (0 + p.δ * p.d * ((p.δ - 1) * y₃ ^ (p.δ - 2) * 1)))) * 1
        = -2 * (p.a + p.b) * u.1 - 2 * p.b - 2 * p.δ * p.d * y₃ ^ (p.δ - 1) -
            p.δ * (p.δ - 1) * p.d * (y₃ * y₃ ^ (p.δ - 2)) := by ring
      _ = -2 * (p.a + p.b) * u.1 - 2 * p.b - p.δ * (p.δ + 1) * p.d * y₃ ^ (p.δ - 1) := by
          rw [hrpow_mul]; ring
  have h2 := second_fderiv_prod_apply
    (contDiffAt_planarField_of_pos pStar hy₃_ne hy₃_lt1.ne) hf_eq hg₁_deriv hg₂_deriv
  change W 0 * (fderiv ℝ (fderiv ℝ (planarField pStar)) E₃ u u).1 +
      W 1 * (fderiv ℝ (fderiv ℝ (planarField pStar)) E₃ u u).2 = _
  rw [h2]
  simp only [W, saddleNodeVecW_def, Matrix.cons_val_zero, Matrix.cons_val_one, d₁, d₂,
    reducedLSecondDeriv_apply, pStar, ModelParams.withGrazing_γ, ModelParams.withGrazing_δ,
    ModelParams.withGrazing_d, ModelParams.withGrazing_a, ModelParams.withGrazing_b,
    ModelParams.withGrazing_g]
  have hrpow_eq : y₃ ^ (p.δ - 1) = y₃ * y₃ ^ (p.δ - 2) := by
    rw [show p.δ - 2 = (p.δ - 1) - 1 by ring, Real.rpow_sub_one hy₃_ne (p.δ - 1)]
    field_simp [hy₃_ne]
  rw [hu1, hrpow_eq]
  field_simp [hab_ne, hy₃_ne, h1y]
  ring

/-- **Sotomayor planar saddle-node verification (Eq. (5.3))**: When `L''_{g⋆}(y₃⋆) < 0`
(for example `0 < δ ≤ 1` or `δ ≥ 2` with Eq. (4.4)), `planarField` satisfies
`IsSotomayorSaddleNode` at `(E₃⋆, g⋆)`. -/
theorem isSotomayorSaddleNode_eqE3 {p : ModelParams} (h : GeneralAssumptions p)
    (hgStar : g1 p < gStar p) {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
    (hL : reducedL (p.withGrazing (gStar p)) y₃ = 0)
    (hL' : reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0)
    (hL'' : reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ < 0) :
    IsSotomayorSaddleNode (fun g' X ↦ planarField (p.withGrazing g') X)
      (gStar p) (coralNullcline p y₃, y₃) (saddleNodeVecU p y₃) (saddleNodeVecW p y₃) := by
  set pStar := p.withGrazing (gStar p)
  obtain ⟨hpStar, hyC_eq⟩ := generalAssumptions_withGrazing_gStar h hgStar
  have hy₃_star : y₃ ∈ Ioo (0 : ℝ) (yC pStar) := by rwa [hyC_eq]
  have hint := (isInteriorEquilibrium_iff_reducedL hpStar (coralNullcline p y₃) y₃).mpr
    ⟨hy₃_star, rfl, hL⟩
  have hx₃_pos : 0 < coralNullcline p y₃ := (coralNullcline_mem_Ioo h hy₃).1
  rw [isSotomayorSaddleNode_iff]
  refine ⟨contDiffAt_uncurry_planarField_of_pos p hy₃.1.ne' (lt_trans hy₃.2 (yC_lt_one h)).ne,
    hint.2, isSimpleZeroEigenpair_eqE3 h hgStar hy₃ hL hL', ?_, ?_⟩
  · obtain ⟨hval, hne⟩ := param_deriv_planarField_eqE3 h hy₃
    rwa [hval]
  · rw [second_fderiv_planarField_eqE3 h hy₃ hL']
    exact (mul_neg_of_pos_of_neg hx₃_pos hL'').ne

/-! ### 4. Theorem 5.5: Saddle-Node Bifurcation at `E₃⋆` -/

private lemma exists_local_fold_tildeG {p : ModelParams} (h : GeneralAssumptions p)
    (hgStar : g1 p < gStar p)
    (hconc : StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL (p.withGrazing (gStar p))))
    {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
    (hL : reducedL (p.withGrazing (gStar p)) y₃ = 0)
    (hL' : reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0) :
    ∃ ε₀ > (0 : ℝ),
      Icc (y₃ - ε₀) (y₃ + ε₀) ⊆ Ioo (0 : ℝ) (yC p) ∧
      (∀ y ∈ Ioo (y₃ - ε₀) y₃, 0 < deriv (tildeG p) y) ∧
      (∀ y ∈ Ioo y₃ (y₃ + ε₀), deriv (tildeG p) y < 0) := by
  set pStar := p.withGrazing (gStar p)
  obtain ⟨hpStar, hyC_eq⟩ := generalAssumptions_withGrazing_gStar h hgStar
  have hconc_star : StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC pStar)) (reducedL pStar) := by
    rwa [hyC_eq]
  have hy₃_star : y₃ ∈ Ioo (0 : ℝ) (yC pStar) := by rwa [hyC_eq]
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  let d₁ : ℝ → ℝ := fun y ↦ (1 - y) * reducedLDeriv pStar y - reducedL pStar y
  let d₂ : ℝ → ℝ := fun y ↦ (1 - y) * reducedLSecondDeriv pStar y - 2 * reducedLDeriv pStar y
  let d₃ : ℝ → ℝ := fun y ↦ (1 - y) * reducedLThirdDeriv pStar y - 3 * reducedLSecondDeriv pStar y
  let d₄ : ℝ → ℝ := fun y ↦ (1 - y) * reducedLFourthDeriv pStar y - 4 * reducedLThirdDeriv pStar y
  have hd₁_eq : ∀ y ∈ Ioo (0 : ℝ) (yC p), deriv (tildeG p) y = d₁ y := by
    intro y hy
    have hd := hasDerivAt_tildeG (p := pStar) hy.1 (lt_trans hy.2 hyC_lt1).ne
    have hfun : tildeG pStar = tildeG p := funext (tildeG_withGrazing p (gStar p))
    rw [hfun] at hd
    exact hd.deriv
  have hd₁_deriv : ∀ y ∈ Ioo (0 : ℝ) (yC p), HasDerivAt d₁ (d₂ y) y := by
    intro y hy
    have hy1 : y ≠ 1 := (lt_trans hy.2 hyC_lt1).ne
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
    refine ((hsub.fun_mul (hasDerivAt_reducedLDeriv hy.1 hy1)).fun_sub
      (hasDerivAt_reducedL hy.1 hy1)).congr_deriv ?_
    dsimp [d₂]; ring
  have hd₂_deriv : ∀ y ∈ Ioo (0 : ℝ) (yC p), HasDerivAt d₂ (d₃ y) y := by
    intro y hy
    have hy1 : y ≠ 1 := (lt_trans hy.2 hyC_lt1).ne
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
    refine ((hsub.fun_mul (hasDerivAt_reducedLSecondDeriv hy.1 hy1)).fun_sub
      ((hasDerivAt_reducedLDeriv hy.1 hy1).const_mul 2)).congr_deriv ?_
    dsimp [d₃]; ring
  have hd₃_deriv : ∀ y ∈ Ioo (0 : ℝ) (yC p), HasDerivAt d₃ (d₄ y) y := by
    intro y hy
    have hy1 : y ≠ 1 := (lt_trans hy.2 hyC_lt1).ne
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
    refine ((hsub.fun_mul (hasDerivAt_reducedLThirdDeriv hy.1 hy1)).fun_sub
      ((hasDerivAt_reducedLSecondDeriv hy.1 hy1).const_mul 3)).congr_deriv ?_
    dsimp [d₄]; ring
  have hd₁_y₃ : d₁ y₃ = 0 := by dsimp only [d₁]; rw [hL, hL']; ring
  have hr_room : 0 < min (y₃ / 2) ((yC p - y₃) / 2) :=
    lt_min (half_pos hy₃.1) (half_pos (sub_pos.mpr hy₃.2))
  rcases reducedLSecondDeriv_neg_or_fourthDeriv_eq hpStar hconc_star hy₃_star with
      hL''_neg | ⟨hL''0, hL'''0, _, hL4_neg⟩
  · have hd₂_neg : d₂ y₃ < 0 := by
      dsimp only [d₂]
      rw [hL', mul_zero, sub_zero]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr (lt_trans hy₃.2 hyC_lt1)) hL''_neg
    have hd₂_cont : ContinuousAt d₂ y₃ := by
      have h1y : 1 - y₃ ≠ 0 := (sub_pos.mpr (lt_trans hy₃.2 hyC_lt1)).ne'
      have hc2 : ContinuousAt (reducedLSecondDeriv pStar) y₃ :=
        (hasDerivAt_reducedLSecondDeriv (p := pStar) hy₃.1
          (lt_trans hy₃.2 hyC_lt1).ne).continuousAt
      have hc1 : ContinuousAt (reducedLDeriv pStar) y₃ :=
        (hasDerivAt_reducedLDeriv (p := pStar) hy₃.1 (lt_trans hy₃.2 hyC_lt1).ne).continuousAt
      exact ((continuousAt_const.sub continuousAt_id).mul hc2).sub (continuousAt_const.mul hc1)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hd₂_cont.eventually (gt_mem_nhds hd₂_neg))
    set ε₀ := min (min (y₃ / 2) ((yC p - y₃) / 2)) (δ / 2)
    have hε₀_pos : 0 < ε₀ := lt_min hr_room (half_pos hδ)
    have hsub : Icc (y₃ - ε₀) (y₃ + ε₀) ⊆ Ioo (0 : ℝ) (yC p) := by
      intro y hy
      have h1 : ε₀ ≤ y₃ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : ε₀ ≤ (yC p - y₃) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hd₁_cont : ContinuousOn d₁ (Icc (y₃ - ε₀) (y₃ + ε₀)) :=
      fun y hy ↦ (hd₁_deriv y (hsub hy)).continuousAt.continuousWithinAt
    have hd₁_anti : StrictAntiOn d₁ (Icc (y₃ - ε₀) (y₃ + ε₀)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hd₁_cont fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hd₁_deriv y (hsub ⟨hy.1.le, hy.2.le⟩)).deriv]
      apply hδ_ball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h3 : ε₀ ≤ δ / 2 := min_le_right _ _
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨ε₀, hε₀_pos, hsub, ?_, ?_⟩
    · intro y hy
      rw [hd₁_eq y (hsub ⟨hy.1.le, by linarith [hy.2]⟩), ← hd₁_y₃]
      exact hd₁_anti ⟨hy.1.le, by linarith [hy.2]⟩ ⟨by linarith, by linarith⟩ hy.2
    · intro y hy
      rw [hd₁_eq y (hsub ⟨by linarith [hy.1], hy.2.le⟩), ← hd₁_y₃]
      exact hd₁_anti ⟨by linarith, by linarith⟩ ⟨by linarith [hy.1], hy.2.le⟩ hy.1
  · have hd₂_y₃ : d₂ y₃ = 0 := by dsimp only [d₂]; rw [hL', hL''0]; ring
    have hd₃_y₃ : d₃ y₃ = 0 := by dsimp only [d₃]; rw [hL''0, hL'''0]; ring
    have hd₄_neg : d₄ y₃ < 0 := by
      dsimp only [d₄]
      rw [hL'''0, mul_zero, sub_zero]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr (lt_trans hy₃.2 hyC_lt1)) hL4_neg
    have hd₄_cont : ContinuousAt d₄ y₃ := by
      have h1y : 1 - y₃ ≠ 0 := (sub_pos.mpr (lt_trans hy₃.2 hyC_lt1)).ne'
      have hc4 : ContinuousAt (reducedLFourthDeriv pStar) y₃ := by
        have hrpow : ContinuousAt (fun t : ℝ ↦ t ^ (p.δ - 4)) y₃ :=
          ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hy₃.1.ne')
        have h1 : ContinuousAt
            (fun t : ℝ ↦
              pStar.γ * pStar.δ * (pStar.δ - 1) * (pStar.δ - 2) * (pStar.δ - 3) * pStar.d *
                t ^ (pStar.δ - 4) / (pStar.a + pStar.b)) y₃ :=
          ((continuousAt_const.mul hrpow).div_const _)
        have h2 : ContinuousAt (fun t : ℝ ↦ 24 * pStar.g / (1 - t) ^ 5) y₃ :=
          continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 5)
            (pow_ne_zero 5 h1y)
        exact h1.sub h2
      have hc3 : ContinuousAt (reducedLThirdDeriv pStar) y₃ :=
        (hasDerivAt_reducedLThirdDeriv (p := pStar) hy₃.1
          (lt_trans hy₃.2 hyC_lt1).ne).continuousAt
      exact ((continuousAt_const.sub continuousAt_id).mul hc4).sub (continuousAt_const.mul hc3)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hd₄_cont.eventually (gt_mem_nhds hd₄_neg))
    set ε₀ := min (min (y₃ / 2) ((yC p - y₃) / 2)) (δ / 2)
    have hε₀_pos : 0 < ε₀ := lt_min hr_room (half_pos hδ)
    have hsub : Icc (y₃ - ε₀) (y₃ + ε₀) ⊆ Ioo (0 : ℝ) (yC p) := by
      intro y hy
      have h1 : ε₀ ≤ y₃ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : ε₀ ≤ (yC p - y₃) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hd₃_anti : StrictAntiOn d₃ (Icc (y₃ - ε₀) (y₃ + ε₀)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y hy ↦ (hd₃_deriv y (hsub hy)).continuousAt.continuousWithinAt) fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hd₃_deriv y (hsub ⟨hy.1.le, hy.2.le⟩)).deriv]
      apply hδ_ball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h3 : ε₀ ≤ δ / 2 := min_le_right _ _
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hd₂_monoL : StrictMonoOn d₂ (Icc (y₃ - ε₀) y₃) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun y hy ↦ (hd₂_deriv y (hsub ⟨hy.1, by linarith [hy.2]⟩)).continuousAt.continuousWithinAt)
        fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hd₂_deriv y (hsub ⟨hy.1.le, by linarith [hy.2]⟩)).deriv, ← hd₃_y₃]
      exact hd₃_anti ⟨hy.1.le, by linarith [hy.2]⟩ ⟨by linarith, by linarith⟩ hy.2
    have hd₂_antiR : StrictAntiOn d₂ (Icc y₃ (y₃ + ε₀)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y hy ↦ (hd₂_deriv y (hsub ⟨by linarith [hy.1], hy.2⟩)).continuousAt.continuousWithinAt)
        fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hd₂_deriv y (hsub ⟨by linarith [hy.1], hy.2.le⟩)).deriv, ← hd₃_y₃]
      exact hd₃_anti ⟨by linarith, by linarith⟩ ⟨by linarith [hy.1], hy.2.le⟩ hy.1
    have hd₁_antiL : StrictAntiOn d₁ (Icc (y₃ - ε₀) y₃) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y hy ↦ (hd₁_deriv y (hsub ⟨hy.1, by linarith [hy.2]⟩)).continuousAt.continuousWithinAt)
        fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hd₁_deriv y (hsub ⟨hy.1.le, by linarith [hy.2]⟩)).deriv, ← hd₂_y₃]
      exact hd₂_monoL ⟨hy.1.le, hy.2.le⟩ ⟨by linarith, le_rfl⟩ hy.2
    have hd₁_antiR : StrictAntiOn d₁ (Icc y₃ (y₃ + ε₀)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y hy ↦ (hd₁_deriv y (hsub ⟨by linarith [hy.1], hy.2⟩)).continuousAt.continuousWithinAt)
        fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hd₁_deriv y (hsub ⟨by linarith [hy.1], hy.2.le⟩)).deriv, ← hd₂_y₃]
      exact hd₂_antiR ⟨le_rfl, by linarith⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
    refine ⟨ε₀, hε₀_pos, hsub, ?_, ?_⟩
    · intro y hy
      rw [hd₁_eq y (hsub ⟨hy.1.le, by linarith [hy.2]⟩), ← hd₁_y₃]
      exact hd₁_antiL ⟨hy.1.le, hy.2.le⟩ ⟨by linarith, le_rfl⟩ hy.2
    · intro y hy
      rw [hd₁_eq y (hsub ⟨by linarith [hy.1], hy.2.le⟩), ← hd₁_y₃]
      exact hd₁_antiR ⟨le_rfl, by linarith⟩ ⟨hy.1.le, hy.2.le⟩ hy.1

/-- **Theorem 5.5**: Suppose `(GA)` holds, `L_{g⋆}` is strictly concave
on `(0, y_C]` (for example `0 < δ ≤ 1`, or `δ ≥ 2` with Eq. (4.4)), and `g⋆ > g₁`. Then
for every `δ > 0`, system Eq. (2.5) undergoes a saddle-node fold bifurcation at the unique
interior equilibrium `E₃⋆ = (K(y₃⋆), y₃⋆)` as `g` crosses `g⋆`:
1. At `g = g⋆`, `E₃⋆` is the unique interior equilibrium in `Ω`, is nonhyperbolic with a simple zero
   eigenvalue (`tr J(E₃⋆) < 0`, `det J(E₃⋆) = 0`), and satisfies the transversal parameter condition
   `Wᵀ F_g(E₃⋆, g⋆) = -x₃⋆ / (1 - y₃⋆) ≠ 0`.
2. On `(0, y_C)`, `y ↦ ((K(y), y), g̃(y))` is a `C^∞` fold curve parametrizing all interior
   equilibria across `g' ∈ (0, γ - n)`, attaining its unique strict global maximum `g⋆` at `y₃⋆`
   with `g̃'(y₃⋆) = 0`.
3. For every `g' ∈ (g⋆, γ - n)`, system Eq. (2.5) has no interior equilibria in `Ω`.
4. For every neighborhood radius `ε > 0`, there exists `η > 0` (`g₁ ≤ g⋆ - η`) such that for every
   `g' ∈ (g⋆ - η, g⋆)`, system Eq. (2.5) has **exact two** interior equilibria in `Ω`, namely
   `E₁⋆(g') = (K(y₁), y₁)` (`y₁ ∈ (y₃⋆ - ε, y₃⋆)`, stable node and locally asymptotically stable)
   and `E₂⋆(g') = (K(y₂), y₂)` (`y₂ ∈ (y₃⋆, y₃⋆ + ε)`, hyperbolic saddle and Lyapunov unstable),
   which coalesce at `E₃⋆` as `g' → (g⋆)⁻`. -/
theorem thm_saddlenode {p : ModelParams} (h : GeneralAssumptions p)
    (hconc : StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL (p.withGrazing (gStar p))))
    (hgStar : g1 p < gStar p) :
    ∃! y₃ : ℝ,
      y₃ ∈ Ioo (0 : ℝ) (yC p) ∧
      IsInteriorEquilibrium (p.withGrazing (gStar p)) (coralNullcline p y₃, y₃) ∧
      IsNonhyperbolic (p.withGrazing (gStar p)) (coralNullcline p y₃, y₃) ∧
      ¬ Dynamics.IsHyperbolicSingularity
          (planarField (p.withGrazing (gStar p))) (coralNullcline p y₃, y₃) ∧
      IsSimpleZeroEigenpair2x2
        (spatialJacobian2x2 (fun g' X ↦ planarField (p.withGrazing g') X)
          (gStar p) (coralNullcline p y₃, y₃))
        (saddleNodeVecU p y₃) (saddleNodeVecW p y₃) ∧
      (saddleNodeVecW p y₃) 0 *
          (deriv (fun g' ↦ planarField (p.withGrazing g') (coralNullcline p y₃, y₃))
            (gStar p)).1 +
        (saddleNodeVecW p y₃) 1 *
          (deriv (fun g' ↦ planarField (p.withGrazing g') (coralNullcline p y₃, y₃))
            (gStar p)).2 = -coralNullcline p y₃ / (1 - y₃) ∧
      -coralNullcline p y₃ / (1 - y₃) ≠ 0 ∧
      tildeG p y₃ = gStar p ∧
      deriv (tildeG p) y₃ = 0 ∧
      (∀ y ∈ Icc (0 : ℝ) (yC p), y ≠ y₃ → tildeG p y < gStar p) ∧
      ContDiffOn ℝ ∞ (fun y : ℝ ↦ ((coralNullcline p y, y), tildeG p y)) (Ioo (0 : ℝ) (yC p)) ∧
      (∀ g' ∈ Ioo (0 : ℝ) (p.γ - p.n), ∀ q : ℝ × ℝ,
        IsInteriorEquilibrium (p.withGrazing g') q ↔
          ∃ y ∈ Ioo (0 : ℝ) (yC p), q = (coralNullcline p y, y) ∧ g' = tildeG p y) ∧
      (∀ q : ℝ × ℝ,
        IsInteriorEquilibrium (p.withGrazing (gStar p)) q ↔ q = (coralNullcline p y₃, y₃)) ∧
      (∀ g' ∈ Ioo (gStar p) (p.γ - p.n), ∀ q : ℝ × ℝ,
        ¬ IsInteriorEquilibrium (p.withGrazing g') q) ∧
      (∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), g1 p ≤ gStar p - η ∧
        ∀ g' ∈ Ioo (gStar p - η) (gStar p),
          ∃ y₁ ∈ Ioo (max 0 (y₃ - ε)) y₃, ∃ y₂ ∈ Ioo y₃ (min (yC p) (y₃ + ε)),
            IsInteriorEquilibrium (p.withGrazing g') (coralNullcline p y₁, y₁) ∧
            IsStableNode (p.withGrazing g') (coralNullcline p y₁, y₁) ∧
            ODE.IsLocallyAsymptoticallyStable
              (planarField (p.withGrazing g')) (coralNullcline p y₁, y₁) ∧
            IsInteriorEquilibrium (p.withGrazing g') (coralNullcline p y₂, y₂) ∧
            IsSaddle (p.withGrazing g') (coralNullcline p y₂, y₂) ∧
            ¬ ODE.IsLyapunovStable
              (planarField (p.withGrazing g')) (coralNullcline p y₂, y₂) ∧
            ∀ q : ℝ × ℝ, IsInteriorEquilibrium (p.withGrazing g') q ↔
              q = (coralNullcline p y₁, y₁) ∨ q = (coralNullcline p y₂, y₂)) := by
  obtain ⟨y₃, ⟨hy₃, hint_star, hL, hL', htilde_y₃, hstrict_max⟩, huniq_y₃⟩ :=
    existsUnique_y3_at_gStar h hgStar hconc
  have hg1_ord := g1_mem_Ioo h
  have hgStar_ord := gStar_mem_Ico h
  set pStar := p.withGrazing (gStar p)
  obtain ⟨hpStar, hyC_eq⟩ := generalAssumptions_withGrazing_gStar h hgStar
  have hy₃_star : y₃ ∈ Ioo (0 : ℝ) (yC pStar) := by rwa [hyC_eq]
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  have hy₃_lt1 : y₃ < 1 := lt_trans hy₃.2 hyC_lt1
  obtain ⟨hnh, hnotsing⟩ :=
    interior_nonhyperbolic_of_reducedLDeriv_eq_zero hpStar hy₃_star hL hL'
  have heig := isSimpleZeroEigenpair_eqE3 h hgStar hy₃ hL hL'
  obtain ⟨hparam_val, hparam_ne⟩ := param_deriv_planarField_eqE3 h hy₃
  have hderiv_tilde_y₃ : deriv (tildeG p) y₃ = 0 := by
    have hd := hasDerivAt_tildeG (p := pStar) hy₃.1 hy₃_lt1.ne
    have hfun : tildeG pStar = tildeG p := funext (tildeG_withGrazing p (gStar p))
    rw [hfun] at hd
    rw [hd.deriv, hL', hL, mul_zero, sub_zero]
  have hfold_smooth :
      ContDiffOn ℝ ∞ (fun y : ℝ ↦ ((coralNullcline p y, y), tildeG p y)) (Ioo (0 : ℝ) (yC p)) := by
    have hK : ContDiffOn ℝ ∞ (coralNullcline p) (Ioo (0 : ℝ) (yC p)) :=
      (contDiffOn_coralNullcline_Ioc p).mono Ioo_subset_Ioc_self
    have hG_smooth : ContDiffOn ℝ ∞ (tildeG p) (Ioo (0 : ℝ) (yC p)) := by
      rw [contDiffOn_infty]
      intro n y hy
      have hrpow : ContDiffAt ℝ n (fun t : ℝ ↦ t ^ p.δ) y :=
        Real.contDiffAt_rpow_const (Or.inl hy.1.ne')
      have hinner : ContDiffAt ℝ n
          (fun t : ℝ ↦ p.γ / (p.a + p.b) * (p.a + p.m₀ + p.b * t + p.d * t ^ p.δ) -
            p.n + (p.a - p.γ) * t) y :=
        (((contDiffAt_const.mul
          ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
            (contDiffAt_const.mul hrpow))).sub contDiffAt_const).add
          (contDiffAt_const.mul contDiffAt_id))
      exact ((contDiffAt_const.sub contDiffAt_id).mul hinner).contDiffWithinAt
    exact (hK.prodMk contDiffOn_id).prodMk hG_smooth
  have hparam_iff : ∀ g' ∈ Ioo (0 : ℝ) (p.γ - p.n), ∀ q : ℝ × ℝ,
      IsInteriorEquilibrium (p.withGrazing g') q ↔
        ∃ y ∈ Ioo (0 : ℝ) (yC p), q = (coralNullcline p y, y) ∧ g' = tildeG p y := by
    intro g' hg' ⟨x, y⟩
    have hp' : GeneralAssumptions (p.withGrazing g') :=
      h.withGrazing hg'.1 (by linarith [hg'.2])
    have hyC' : yC (p.withGrazing g') = yC p :=
      yC_withGrazing h hg'.1 (by linarith [hg'.2])
    rw [isInteriorEquilibrium_iff_reducedL hp', hyC']
    constructor
    · rintro ⟨hy, rfl, hLy⟩
      have hy1 : y ≠ 1 := (lt_trans hy.2 hyC_lt1).ne
      rw [reducedL_eq_tildeG_div (p.withGrazing g') hy1, tildeG_withGrazing,
        ModelParams.withGrazing_g, div_eq_zero_iff] at hLy
      have hnum : tildeG p y - g' = 0 :=
        hLy.resolve_right (sub_ne_zero.mpr (Ne.symm hy1))
      exact ⟨y, hy, rfl, by linarith⟩
    · rintro ⟨y', hy', hpair, rfl⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have hy1 : y ≠ 1 := (lt_trans hy'.2 hyC_lt1).ne
      refine ⟨hy', rfl, ?_⟩
      rw [reducedL_eq_tildeG_div (p.withGrazing (tildeG p y)) hy1, tildeG_withGrazing,
        ModelParams.withGrazing_g, sub_self, zero_div]
  have huniq_at_star : ∀ q : ℝ × ℝ,
      IsInteriorEquilibrium pStar q ↔ q = (coralNullcline p y₃, y₃) := by
    intro q
    rw [hparam_iff (gStar p) ⟨lt_trans hg1_ord.1 hgStar, hgStar_ord.2⟩ q]
    constructor
    · rintro ⟨y, hy, rfl, hy_eq⟩
      have heq_y : y = y₃ := by
        by_contra hne
        exact (hstrict_max y ⟨hy.1.le, hy.2.le⟩ hne).ne hy_eq.symm
      rw [heq_y]
    · rintro rfl
      exact ⟨y₃, hy₃, rfl, htilde_y₃.symm⟩
  have hno_above : ∀ g' ∈ Ioo (gStar p) (p.γ - p.n), ∀ q : ℝ × ℝ,
      ¬ IsInteriorEquilibrium (p.withGrazing g') q := by
    intro g' hg' q hint
    have hg'_mem : g' ∈ Ioo (0 : ℝ) (p.γ - p.n) :=
      ⟨lt_trans (lt_trans hg1_ord.1 hgStar) hg'.1, hg'.2⟩
    obtain ⟨y, hy, _, rfl⟩ := (hparam_iff g' hg'_mem q).mp hint
    rcases eq_or_ne y y₃ with rfl | hne
    · linarith [hg'.1, htilde_y₃]
    · linarith [hg'.1, hstrict_max y ⟨hy.1.le, hy.2.le⟩ hne]
  obtain ⟨ε₀, hε₀_pos, hε₀_sub, hd_pos_L, hd_neg_R⟩ :=
    exists_local_fold_tildeG h hgStar hconc hy₃ hL hL'
  have htwo_below : ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), g1 p ≤ gStar p - η ∧
      ∀ g' ∈ Ioo (gStar p - η) (gStar p),
        ∃ y₁ ∈ Ioo (max 0 (y₃ - ε)) y₃, ∃ y₂ ∈ Ioo y₃ (min (yC p) (y₃ + ε)),
          IsInteriorEquilibrium (p.withGrazing g') (coralNullcline p y₁, y₁) ∧
          IsStableNode (p.withGrazing g') (coralNullcline p y₁, y₁) ∧
          ODE.IsLocallyAsymptoticallyStable
            (planarField (p.withGrazing g')) (coralNullcline p y₁, y₁) ∧
          IsInteriorEquilibrium (p.withGrazing g') (coralNullcline p y₂, y₂) ∧
          IsSaddle (p.withGrazing g') (coralNullcline p y₂, y₂) ∧
          ¬ ODE.IsLyapunovStable
            (planarField (p.withGrazing g')) (coralNullcline p y₂, y₂) ∧
          ∀ q : ℝ × ℝ, IsInteriorEquilibrium (p.withGrazing g') q ↔
            q = (coralNullcline p y₁, y₁) ∨ q = (coralNullcline p y₂, y₂) := by
    intro ε hε
    set r := min ε₀ (ε / 2)
    have hr_pos : 0 < r := lt_min hε₀_pos (half_pos hε)
    have hr_le_ε₀ : r ≤ ε₀ := min_le_left _ _
    have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    have hr_sub : Icc (y₃ - r) (y₃ + r) ⊆ Ioo (0 : ℝ) (yC p) :=
      fun y hy ↦ hε₀_sub ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hcont_tilde : ContinuousOn (tildeG p) (Icc (0 : ℝ) (yC p)) := continuousOn_tildeG_Icc h
    have hmonoL : StrictMonoOn (tildeG p) (Icc (y₃ - r) y₃) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hcont_tilde.mono fun y hy ↦
          ⟨(hr_sub ⟨hy.1, by linarith [hy.2]⟩).1.le, (hr_sub ⟨hy.1, by linarith [hy.2]⟩).2.le⟩)
        fun y hy ↦ ?_
      rw [interior_Icc] at hy
      exact hd_pos_L y ⟨by linarith [hy.1], hy.2⟩
    have hantiR : StrictAntiOn (tildeG p) (Icc y₃ (y₃ + r)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hcont_tilde.mono fun y hy ↦
          ⟨(hr_sub ⟨by linarith [hy.1], hy.2⟩).1.le, (hr_sub ⟨by linarith [hy.1], hy.2⟩).2.le⟩)
        fun y hy ↦ ?_
      rw [interior_Icc] at hy
      exact hd_neg_R y ⟨hy.1, by linarith [hy.2]⟩
    let K : Set ℝ := Icc (0 : ℝ) (yC p) \ Ioo (y₃ - r) (y₃ + r)
    have hK_compact : IsCompact K := isCompact_Icc.diff isOpen_Ioo
    have h0_mem_K : (0 : ℝ) ∈ K := by
      refine ⟨left_mem_Icc.mpr (yC_pos h).le, fun h0_in ↦ ?_⟩
      have hleft_pos := (hr_sub ⟨le_rfl, by linarith [hr_pos]⟩).1
      linarith [h0_in.1]
    obtain ⟨yK, hyK_mem, hyK_max⟩ :=
      hK_compact.exists_isMaxOn ⟨0, h0_mem_K⟩ (hcont_tilde.mono sdiff_subset)
    have hyK_ne : yK ≠ y₃ := fun heq ↦
      hyK_mem.2 (by rw [heq]; exact ⟨sub_lt_self y₃ hr_pos, lt_add_of_pos_right y₃ hr_pos⟩)
    have hgap_K : 0 < gStar p - tildeG p yK :=
      sub_pos.mpr (hstrict_max yK hyK_mem.1 hyK_ne)
    have hgap_L : 0 < gStar p - tildeG p (y₃ - r) :=
      sub_pos.mpr (hstrict_max (y₃ - r)
        ⟨(hr_sub ⟨le_rfl, by linarith⟩).1.le, (hr_sub ⟨le_rfl, by linarith⟩).2.le⟩ (by linarith))
    have hgap_R : 0 < gStar p - tildeG p (y₃ + r) :=
      sub_pos.mpr (hstrict_max (y₃ + r)
        ⟨(hr_sub ⟨by linarith, le_rfl⟩).1.le, (hr_sub ⟨by linarith, le_rfl⟩).2.le⟩ (by linarith))
    set η := min (min (gStar p - g1 p) (gStar p - tildeG p yK))
      (min (gStar p - tildeG p (y₃ - r)) (gStar p - tildeG p (y₃ + r)))
    have hη_pos : 0 < η :=
      lt_min (lt_min (sub_pos.mpr hgStar) hgap_K) (lt_min hgap_L hgap_R)
    have hg1_le : g1 p ≤ gStar p - η := by
      have : η ≤ gStar p - g1 p := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    refine ⟨η, hη_pos, hg1_le, fun g' hg' ↦ ?_⟩
    have hg'_gt_g1 : g1 p < g' := lt_of_le_of_lt hg1_le hg'.1
    have hg'_mem : g' ∈ Ioo (0 : ℝ) (p.γ - p.n) :=
      ⟨lt_trans hg1_ord.1 hg'_gt_g1, lt_trans hg'.2 hgStar_ord.2⟩
    have hp' : GeneralAssumptions (p.withGrazing g') :=
      h.withGrazing hg'_mem.1 (by linarith [hg'_mem.2])
    have hyC' : yC (p.withGrazing g') = yC p :=
      yC_withGrazing h hg'_mem.1 (by linarith [hg'_mem.2])
    have hg'_gt_L : tildeG p (y₃ - r) < g' := by
      have : η ≤ gStar p - tildeG p (y₃ - r) := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [hg'.1]
    have hg'_gt_R : tildeG p (y₃ + r) < g' := by
      have : η ≤ gStar p - tildeG p (y₃ + r) := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [hg'.1]
    have hg'_gt_K : tildeG p yK < g' := by
      have : η ≤ gStar p - tildeG p yK := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith [hg'.1]
    obtain ⟨y₁, hy₁_icc, hy₁_eq⟩ := intermediate_value_Icc (by linarith : y₃ - r ≤ y₃)
      (hcont_tilde.mono fun y hy ↦
        ⟨(hr_sub ⟨hy.1, by linarith [hy.2]⟩).1.le, (hr_sub ⟨hy.1, by linarith [hy.2]⟩).2.le⟩)
      ⟨hg'_gt_L.le, htilde_y₃ ▸ hg'.2.le⟩
    obtain ⟨y₂, hy₂_icc, hy₂_eq⟩ := intermediate_value_Icc' (by linarith : y₃ ≤ y₃ + r)
      (hcont_tilde.mono fun y hy ↦
        ⟨(hr_sub ⟨by linarith [hy.1], hy.2⟩).1.le, (hr_sub ⟨by linarith [hy.1], hy.2⟩).2.le⟩)
      ⟨hg'_gt_R.le, htilde_y₃ ▸ hg'.2.le⟩
    have hy₁_ioo : y₁ ∈ Ioo (y₃ - r) y₃ :=
      ⟨lt_of_le_of_ne hy₁_icc.1 fun heq ↦ by linarith [heq ▸ hy₁_eq],
       lt_of_le_of_ne hy₁_icc.2 fun heq ↦ by linarith [heq ▸ hy₁_eq, htilde_y₃, hg'.2]⟩
    have hy₂_ioo : y₂ ∈ Ioo y₃ (y₃ + r) :=
      ⟨lt_of_le_of_ne hy₂_icc.1 fun heq ↦ by linarith [heq.symm ▸ hy₂_eq, htilde_y₃, hg'.2],
       lt_of_le_of_ne hy₂_icc.2 fun heq ↦ by linarith [heq ▸ hy₂_eq]⟩
    have hy₁_dom : y₁ ∈ Ioo (0 : ℝ) (yC p) := hr_sub ⟨hy₁_icc.1, by linarith [hy₁_icc.2]⟩
    have hy₂_dom : y₂ ∈ Ioo (0 : ℝ) (yC p) := hr_sub ⟨by linarith [hy₂_icc.1], hy₂_icc.2⟩
    have hy₁_dom' : y₁ ∈ Ioo (0 : ℝ) (yC (p.withGrazing g')) := by rwa [hyC']
    have hy₂_dom' : y₂ ∈ Ioo (0 : ℝ) (yC (p.withGrazing g')) := by rwa [hyC']
    have hLy₁ : reducedL (p.withGrazing g') y₁ = 0 := by
      have hy1 : y₁ ≠ 1 := (lt_trans hy₁_dom.2 hyC_lt1).ne
      rw [reducedL_eq_tildeG_div _ hy1, tildeG_withGrazing, ModelParams.withGrazing_g,
        hy₁_eq, sub_self, zero_div]
    have hLy₂ : reducedL (p.withGrazing g') y₂ = 0 := by
      have hy1 : y₂ ≠ 1 := (lt_trans hy₂_dom.2 hyC_lt1).ne
      rw [reducedL_eq_tildeG_div _ hy1, tildeG_withGrazing, ModelParams.withGrazing_g,
        hy₂_eq, sub_self, zero_div]
    have hfun_tilde : tildeG (p.withGrazing g') = tildeG p := funext (tildeG_withGrazing p g')
    have hL'y₁_pos : 0 < reducedLDeriv (p.withGrazing g') y₁ := by
      have hy1 : y₁ < 1 := lt_trans hy₁_dom.2 hyC_lt1
      rw [reducedLDeriv_eq_deriv_tildeG_div_of_root hy₁_dom.1 hy1.ne hLy₁, hfun_tilde]
      exact div_pos (hd_pos_L y₁ ⟨by linarith [hy₁_ioo.1], hy₁_ioo.2⟩) (sub_pos.mpr hy1)
    have hL'y₂_neg : reducedLDeriv (p.withGrazing g') y₂ < 0 := by
      have hy1 : y₂ < 1 := lt_trans hy₂_dom.2 hyC_lt1
      rw [reducedLDeriv_eq_deriv_tildeG_div_of_root hy₂_dom.1 hy1.ne hLy₂, hfun_tilde]
      exact div_neg_of_neg_of_pos (hd_neg_R y₂ ⟨hy₂_ioo.1, by linarith [hy₂_ioo.2]⟩)
        (sub_pos.mpr hy1)
    obtain ⟨hnode₁, hlas₁⟩ :=
      interior_stableNode_of_reducedLDeriv_pos hp' hy₁_dom' hLy₁ hL'y₁_pos
    obtain ⟨hsad₂, hnotlyap₂⟩ :=
      interior_saddle_of_reducedLDeriv_neg hp' hy₂_dom' hLy₂ hL'y₂_neg
    have hint₁ : IsInteriorEquilibrium (p.withGrazing g') (coralNullcline p y₁, y₁) :=
      (hparam_iff g' hg'_mem _).mpr ⟨y₁, hy₁_dom, rfl, hy₁_eq.symm⟩
    have hint₂ : IsInteriorEquilibrium (p.withGrazing g') (coralNullcline p y₂, y₂) :=
      (hparam_iff g' hg'_mem _).mpr ⟨y₂, hy₂_dom, rfl, hy₂_eq.symm⟩
    have hy₁_eps : y₁ ∈ Ioo (max 0 (y₃ - ε)) y₃ :=
      ⟨max_lt hy₁_dom.1 (by linarith [hy₁_ioo.1, hr_lt_ε]), hy₁_ioo.2⟩
    have hy₂_eps : y₂ ∈ Ioo y₃ (min (yC p) (y₃ + ε)) :=
      ⟨hy₂_ioo.1, lt_min hy₂_dom.2 (by linarith [hy₂_ioo.2, hr_lt_ε])⟩
    refine ⟨y₁, hy₁_eps, y₂, hy₂_eps, hint₁, hnode₁, hlas₁, hint₂, hsad₂, hnotlyap₂, fun q ↦ ?_⟩
    rw [hparam_iff g' hg'_mem q]
    constructor
    · rintro ⟨y, hy, rfl, hy_eq⟩
      have hy_in_r : y ∈ Ioo (y₃ - r) (y₃ + r) := by
        by_contra hnot
        have hy_K : y ∈ K := ⟨⟨hy.1.le, hy.2.le⟩, hnot⟩
        have hle : tildeG p y ≤ tildeG p yK := hyK_max hy_K
        linarith [hy_eq, hg'_gt_K]
      rcases lt_trichotomy y y₃ with hlt | rfl | hgt
      · left
        have heq_y : y = y₁ :=
          hmonoL.injOn ⟨hy_in_r.1.le, hlt.le⟩ hy₁_icc (hy_eq.symm.trans hy₁_eq.symm)
        rw [heq_y]
      · linarith [hy_eq, htilde_y₃, hg'.2]
      · right
        have heq_y : y = y₂ :=
          hantiR.injOn ⟨hgt.le, hy_in_r.2.le⟩ hy₂_icc (hy_eq.symm.trans hy₂_eq.symm)
        rw [heq_y]
    · rintro (rfl | rfl)
      · exact ⟨y₁, hy₁_dom, rfl, hy₁_eq.symm⟩
      · exact ⟨y₂, hy₂_dom, rfl, hy₂_eq.symm⟩
  refine ⟨y₃, ⟨hy₃, hint_star, hnh, hnotsing, heig, hparam_val, hparam_ne, htilde_y₃,
    hderiv_tilde_y₃, hstrict_max, hfold_smooth, hparam_iff, huniq_at_star, hno_above,
    htwo_below⟩, ?_⟩
  rintro y' ⟨hy', _, _, _, _, _, _, htilde_y', _, _, _, _, _, _, _⟩
  by_contra hne
  exact (hstrict_max y' ⟨hy'.1.le, hy'.2.le⟩ hne).ne htilde_y'

/-- **Quadratic fold specialization of Theorem 5.5 (`Bifurcation.exists_saddleNode_subcritical`)**:
When `L''_{g⋆}(y₃⋆) < 0` at `y₃⋆` (for example unconditionally when `0 < δ ≤ 1`, or when `δ ≥ 2`
with Eq. (4.4)), the scalar normal-form theorem
`Bifurcation.exists_saddleNode_subcritical` and Sotomayor's planar criterion `IsSotomayorSaddleNode`
both hold with strictly negative fold curvature `g̃''(y₃⋆) = (1 - y₃⋆) L''_{g⋆}(y₃⋆) < 0`. -/
theorem thm_saddlenode_quadratic {p : ModelParams} (h : GeneralAssumptions p)
    (hgStar : g1 p < gStar p) {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
    (hL : reducedL (p.withGrazing (gStar p)) y₃ = 0)
    (hL' : reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0)
    (hL'' : reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ < 0) :
    IsSotomayorSaddleNode (fun g' X ↦ planarField (p.withGrazing g') X)
      (gStar p) (coralNullcline p y₃, y₃) (saddleNodeVecU p y₃) (saddleNodeVecW p y₃) ∧
    (let f : ℝ × ℝ → ℝ := fun q ↦ reducedL (p.withGrazing q.1) q.2
     ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
       Ioo (gStar p - η) (gStar p + η) ×ˢ Ioo (y₃ - ε) (y₃ + ε) ⊆ univ ×ˢ Ioo (0 : ℝ) (yC p) ∧
       ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ 2 μCurve (Ioo (y₃ - ε) (y₃ + ε)) ∧
         μCurve y₃ = gStar p ∧ deriv μCurve y₃ = 0 ∧ deriv (deriv μCurve) y₃ < 0 ∧
         (∀ y ∈ Ioo (y₃ - ε) (y₃ + ε), y ≠ y₃ → μCurve y < gStar p) ∧
         (∀ g' ∈ Ioo (gStar p) (gStar p + η), ∀ y ∈ Ioo (y₃ - ε) (y₃ + ε), f (g', y) ≠ 0) ∧
         {y ∈ Ioo (y₃ - ε) (y₃ + ε) | f (gStar p, y) = 0} = {y₃} ∧
         (∃ η₀ ∈ Ioo 0 η, ∀ g' ∈ Ioo (gStar p - η₀) (gStar p),
           ∃ y₁ ∈ Ioo (y₃ - ε) y₃, ∃ y₂ ∈ Ioo y₃ (y₃ + ε),
             {y ∈ Ioo (y₃ - ε) (y₃ + ε) | f (g', y) = 0} = {y₁, y₂}) ∧
         (∀ y₁ ∈ Ioo (y₃ - ε) y₃, ∀ y₂ ∈ Ioo y₃ (y₃ + ε),
           deriv (fun y ↦ f (μCurve y₁, y)) y₁ * deriv (fun y ↦ f (μCurve y₂, y)) y₂ < 0)) := by
  refine ⟨isSotomayorSaddleNode_eqE3 h hgStar hy₃ hL hL' hL'', ?_⟩
  intro f
  set Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo (0 : ℝ) (yC p)
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have hmem : (gStar p, y₃) ∈ Ω := ⟨ trivial, hy₃ ⟩
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  have hy₃_lt1 : y₃ < 1 := lt_trans hy₃.2 hyC_lt1
  have h1y_pos : 0 < 1 - y₃ := sub_pos.mpr hy₃_lt1
  have hf_c2 : ContDiffOn ℝ 2 f Ω := by
    intro q hq
    have hy0 : q.2 ≠ 0 := hq.2.1.ne'
    have h1y : 1 - q.2 ≠ 0 := (sub_pos.mpr (lt_trans hq.2.2 hyC_lt1)).ne'
    have hrpow : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ r.2 ^ p.δ) q :=
      (Real.contDiffAt_rpow_const (Or.inl hy0)).comp q contDiff_snd.contDiffAt
    have hterm1 : ContDiffAt ℝ 2
        (fun r : ℝ × ℝ ↦ p.γ * (p.a + p.m₀ + p.b * r.2 + p.d * r.2 ^ p.δ) / (p.a + p.b) -
          p.n + (p.a - p.γ) * r.2) q :=
      (((contDiffAt_const.mul
        ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)).add
          (contDiffAt_const.mul hrpow))).div_const _).sub contDiffAt_const).add
        (contDiffAt_const.mul contDiffAt_snd)
    have hterm2 : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ r.1 / (1 - r.2)) q :=
      contDiffAt_fst.div (contDiffAt_const.sub contDiffAt_snd) h1y
    exact (hterm1.sub hterm2).contDiffWithinAt
  have hf0 : f (gStar p, y₃) = 0 := hL
  have hx0 : deriv (fun y ↦ f (gStar p, y)) y₃ = 0 := by
    rw [(hasDerivAt_reducedL (p := p.withGrazing (gStar p)) hy₃.1 hy₃_lt1.ne).deriv]
    exact hL'
  have hμ_deriv : HasDerivAt (fun g' ↦ f (g', y₃)) (-1 / (1 - y₃)) (gStar p) := by
    have hfun : (fun g' ↦ f (g', y₃)) =
        fun g' ↦ (p.γ * (p.a + p.m₀ + p.b * y₃ + p.d * y₃ ^ p.δ) / (p.a + p.b) -
          p.n + (p.a - p.γ) * y₃) + (-1 / (1 - y₃)) * g' := by
      ext g'
      simp only [f, reducedL_apply, ModelParams.withGrazing_γ, ModelParams.withGrazing_a,
        ModelParams.withGrazing_m₀, ModelParams.withGrazing_b, ModelParams.withGrazing_d,
        ModelParams.withGrazing_δ, ModelParams.withGrazing_n, ModelParams.withGrazing_g]
      ring
    rw [hfun]
    simpa using (hasDerivAt_const (gStar p)
      (p.γ * (p.a + p.m₀ + p.b * y₃ + p.d * y₃ ^ p.δ) / (p.a + p.b) -
        p.n + (p.a - p.γ) * y₃)).fun_add
      ((hasDerivAt_id (gStar p)).const_mul (-1 / (1 - y₃)))
  have hμ_ne : deriv (fun g' ↦ f (g', y₃)) (gStar p) ≠ 0 := by
    rw [hμ_deriv.deriv]
    exact (div_neg_of_neg_of_pos (by norm_num) h1y_pos).ne
  have hxx_val :
      deriv (deriv (fun y ↦ f (gStar p, y))) y₃ =
        reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ := by
    have hev : deriv (fun y ↦ f (gStar p, y)) =ᶠ[𝓝 y₃]
        reducedLDeriv (p.withGrazing (gStar p)) := by
      filter_upwards [Ioo_mem_nhds hy₃.1 hy₃_lt1] with y hy
      exact (hasDerivAt_reducedL (p := p.withGrazing (gStar p)) hy.1 hy.2.ne).deriv
    rw [hev.deriv_eq]
    exact (hasDerivAt_reducedLDeriv (p := p.withGrazing (gStar p)) hy₃.1 hy₃_lt1.ne).deriv
  have hturn : -deriv (deriv (fun y ↦ f (gStar p, y))) y₃ /
      deriv (fun g' ↦ f (g', y₃)) (gStar p) < 0 := by
    rw [hxx_val, hμ_deriv.deriv]
    have h1y_ne : 1 - y₃ ≠ 0 := h1y_pos.ne'
    have heq : -reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ / (-1 / (1 - y₃)) =
        (1 - y₃) * reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ := by
      field_simp [h1y_ne]
    rw [heq]
    exact mul_neg_of_pos_of_neg h1y_pos hL''
  exact Bifurcation.exists_saddleNode_subcritical hΩ hmem le_rfl hf_c2 hf0 hx0 hμ_ne hturn

/-! ### 5. Quartic-Tangency Counterexample to Quadratic Sotomayor Nondegeneracy (`L''(y₃⋆) = 0`) -/

/-- Exact rational parameter witness at `δ = 3` realizing a quartic tangency `L''_{g⋆}(1/4) = 0`
while satisfying `(GA)`, `g₁ < g⋆`, and `StrictConcaveOn ℝ (Ioc 0 y_C) L_{g⋆}`. -/
@[expose]
def quarticTangencyParams : ModelParams :=
  { a := 1 / 2
    b := 31 / 100
    γ := 4 / 5
    g := 1 / 192
    n := 11899 / 24300
    m₀ := 1 / 1000
    d := 1 / 60
    δ := 3 }

theorem quarticTangencyParams_def :
    quarticTangencyParams =
      { a := 1 / 2
        b := 31 / 100
        γ := 4 / 5
        g := 1 / 192
        n := 11899 / 24300
        m₀ := 1 / 1000
        d := 1 / 60
        δ := 3 } :=
  rfl

/-- **Counterexample to `L''(y₃⋆) < 0` and Eq. (5.3) from `StrictConcaveOn` alone
(`june.tex`, lines 880, 896, 1321)**: At `quarticTangencyParams` (`δ = 3`), `(GA)` holds,
`g₁ < g⋆` (`g⋆ = 1/192`), `L_{g⋆}` is strictly concave on `(0, y_C]`, and `y₃⋆ = 1/4` is the
unique critical interior equilibrium at `g = g⋆`, yet `L''_{g⋆}(1/4) = 0` (with
`L⁽⁴⁾_{g⋆}(1/4) < 0`), so Sotomayor's quadratic fold condition Eq. (5.3) fails. -/
theorem saddlenode_quartic_tangency_counterexample :
    let p := quarticTangencyParams
    GeneralAssumptions p ∧
      g1 p < gStar p ∧
      gStar p = p.g ∧
      StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL (p.withGrazing (gStar p))) ∧
      (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (yC p) ∧
      reducedL (p.withGrazing (gStar p)) (1 / 4) = 0 ∧
      reducedLDeriv (p.withGrazing (gStar p)) (1 / 4) = 0 ∧
      reducedLSecondDeriv (p.withGrazing (gStar p)) (1 / 4) = 0 ∧
      reducedLFourthDeriv (p.withGrazing (gStar p)) (1 / 4) < 0 ∧
      ¬ IsSotomayorSaddleNode (fun g' X ↦ planarField (p.withGrazing g') X)
        (gStar p) (coralNullcline p (1 / 4), 1 / 4)
        (saddleNodeVecU p (1 / 4)) (saddleNodeVecW p (1 / 4)) := by
  intro p
  have hGA : GeneralAssumptions p := by
    refine ⟨by norm_num [p, quarticTangencyParams], by norm_num [p, quarticTangencyParams],
      by norm_num [p, quarticTangencyParams], by norm_num [p, quarticTangencyParams],
      by norm_num [p, quarticTangencyParams], by norm_num [p, quarticTangencyParams],
      by norm_num [p, quarticTangencyParams], by norm_num [p, quarticTangencyParams],
      by norm_num [p, quarticTangencyParams], by norm_num [p, quarticTangencyParams],
      by norm_num [p, quarticTangencyParams], ?_⟩
    rw [lt_min_iff]
    refine ⟨by norm_num [p, quarticTangencyParams], ?_⟩
    have hden_pos : 0 < Real.sqrt (2 * (p.γ - p.a)) :=
      Real.sqrt_pos.mpr (by norm_num [p, quarticTangencyParams])
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
    have h1 : (p.m₀ + p.d) * Real.sqrt (2 * (p.γ - p.a)) =
        Real.sqrt ((p.m₀ + p.d) ^ 2 * (2 * (p.γ - p.a))) := by
      conv_lhs =>
        rw [← Real.sqrt_sq (by norm_num [p, quarticTangencyParams] : (0 : ℝ) ≤ p.m₀ + p.d)]
      exact (Real.sqrt_mul (by positivity) _).symm
    have h2 : p.b * Real.sqrt (p.γ * (p.a + p.m₀) / (p.a + p.b) - p.n) =
        Real.sqrt (p.b ^ 2 * (p.γ * (p.a + p.m₀) / (p.a + p.b) - p.n)) := by
      conv_lhs =>
        arg 1
        rw [← Real.sqrt_sq (by norm_num [p, quarticTangencyParams] : (0 : ℝ) ≤ p.b)]
      exact (Real.sqrt_mul (by norm_num [p, quarticTangencyParams]) _).symm
    rw [h1, h2]
    exact Real.sqrt_lt_sqrt (by norm_num [p, quarticTangencyParams])
      (by norm_num [p, quarticTangencyParams])
  have hyC_gt : (1 / 4 : ℝ) < yC p := by
    have hH_lt : coralSlopeAux p (1 / 4) < coralSlopeAux p (yC p) := by
      rw [yC_spec hGA]
      simp only [coralSlopeAux_apply, p, quarticTangencyParams]
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    by_contra hle
    push Not at hle
    have hge := (strictMonoOn_coralSlopeAux hGA.b_pos hGA.d_pos hGA.δ_pos).monotoneOn
      (yC_pos hGA).le (by norm_num) hle
    linarith
  have hy₃_mem : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (yC p) := ⟨by norm_num, hyC_gt⟩
  have hyC_lt1 : yC p < 1 := yC_lt_one hGA
  have hL0 : reducedL p (1 / 4) = 0 := by
    simp only [reducedL_apply, p, quarticTangencyParams]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hL'0 : reducedLDeriv p (1 / 4) = 0 := by
    simp only [reducedLDeriv_apply, p, quarticTangencyParams]
    rw [show (3 - 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hL''0 : reducedLSecondDeriv p (1 / 4) = 0 := by
    simp only [reducedLSecondDeriv_apply, p, quarticTangencyParams]
    rw [show (3 - 2 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hL''_neg_ne : ∀ y ∈ Ioo (0 : ℝ) (yC p), y ≠ (1 / 4 : ℝ) →
      reducedLSecondDeriv p y < 0 := by
    intro y hy hne
    have h1y_pos : 0 < 1 - y := sub_pos.mpr (lt_trans hy.2 hyC_lt1)
    have h1y_ne : 1 - y ≠ 0 := h1y_pos.ne'
    have hformula : reducedLSecondDeriv p y =
        -((4 * y - 1) ^ 2 * ((4 * y - 5) ^ 2 + 2)) / (2592 * (1 - y) ^ 3) := by
      simp only [reducedLSecondDeriv_apply, p, quarticTangencyParams]
      rw [show (3 - 2 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [h1y_ne]
      ring
    rw [hformula]
    have hsq_pos : 0 < (4 * y - 1) ^ 2 := sq_pos_of_ne_zero (by intro heq; apply hne; linarith)
    have hnum_pos : 0 < (4 * y - 1) ^ 2 * ((4 * y - 5) ^ 2 + 2) :=
      mul_pos hsq_pos (by positivity)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos)
      (mul_pos (by norm_num) (pow_pos h1y_pos 3))
  have hderiv_antiL : StrictAntiOn (deriv (reducedL p)) (Ioo 0 (1 / 4 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 / 4)) ?_ ?_
    · intro y hy
      have hy1 : y ≠ 1 := (lt_trans (lt_trans hy.2 hy₃_mem.2) hyC_lt1).ne
      have hd_eq : deriv (reducedL p) =ᶠ[𝓝 y] reducedLDeriv p := by
        filter_upwards [Ioo_mem_nhds hy.1 (lt_trans hy.2 (lt_trans hy₃_mem.2 hyC_lt1))] with t ht
        exact (hasDerivAt_reducedL ht.1 ht.2.ne).deriv
      exact ((hasDerivAt_reducedLDeriv hy.1 hy1).congr_of_eventuallyEq
        hd_eq).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      have hy1 : y ≠ 1 := (lt_trans (lt_trans hy.2 hy₃_mem.2) hyC_lt1).ne
      have hd_eq : deriv (reducedL p) =ᶠ[𝓝 y] reducedLDeriv p := by
        filter_upwards [Ioo_mem_nhds hy.1 (lt_trans hy.2 (lt_trans hy₃_mem.2 hyC_lt1))] with t ht
        exact (hasDerivAt_reducedL ht.1 ht.2.ne).deriv
      rw [((hasDerivAt_reducedLDeriv hy.1 hy1).congr_of_eventuallyEq hd_eq).deriv]
      exact hL''_neg_ne y ⟨hy.1, lt_trans hy.2 hy₃_mem.2⟩ hy.2.ne
  have hderiv_antiR : StrictAntiOn (deriv (reducedL p)) (Ioo (1 / 4 : ℝ) (yC p)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo (1 / 4) (yC p)) ?_ ?_
    · intro y hy
      have hy1 : y ≠ 1 := (lt_trans hy.2 hyC_lt1).ne
      have hd_eq : deriv (reducedL p) =ᶠ[𝓝 y] reducedLDeriv p := by
        filter_upwards [Ioo_mem_nhds (lt_trans hy₃_mem.1 hy.1) (lt_trans hy.2 hyC_lt1)] with t ht
        exact (hasDerivAt_reducedL ht.1 ht.2.ne).deriv
      exact ((hasDerivAt_reducedLDeriv (lt_trans hy₃_mem.1 hy.1) hy1).congr_of_eventuallyEq
        hd_eq).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      have hy1 : y ≠ 1 := (lt_trans hy.2 hyC_lt1).ne
      have hd_eq : deriv (reducedL p) =ᶠ[𝓝 y] reducedLDeriv p := by
        filter_upwards [Ioo_mem_nhds (lt_trans hy₃_mem.1 hy.1) (lt_trans hy.2 hyC_lt1)] with t ht
        exact (hasDerivAt_reducedL ht.1 ht.2.ne).deriv
      rw [((hasDerivAt_reducedLDeriv (lt_trans hy₃_mem.1 hy.1) hy1).congr_of_eventuallyEq
        hd_eq).deriv]
      exact hL''_neg_ne y ⟨lt_trans hy₃_mem.1 hy.1, hy.2⟩ hy.1.ne'
  have hderiv_contAt : ContinuousAt (deriv (reducedL p)) (1 / 4 : ℝ) := by
    have hy1 : (1 / 4 : ℝ) ≠ 1 := by norm_num
    have hd_eq : deriv (reducedL p) =ᶠ[𝓝 (1 / 4 : ℝ)] reducedLDeriv p := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)]
        with t ht
      exact (hasDerivAt_reducedL ht.1 ht.2.ne).deriv
    exact ((hasDerivAt_reducedLDeriv (by norm_num) hy1).congr_of_eventuallyEq hd_eq).continuousAt
  have hderiv_anti : StrictAntiOn (deriv (reducedL p)) (Ioo 0 (yC p)) := by
    have hpos_L : ∀ a ∈ Ioo (0 : ℝ) (1 / 4),
        deriv (reducedL p) (1 / 4) < deriv (reducedL p) a := by
      intro a ha
      let m := (a + 1 / 4) / 2
      have hm : m ∈ Ioo (0 : ℝ) (1 / 4) := by
        dsimp [m]; constructor <;> linarith [ha.1, ha.2]
      have h1 : deriv (reducedL p) m < deriv (reducedL p) a :=
        hderiv_antiL ha hm (by dsimp [m]; linarith [ha.2])
      have h2 : deriv (reducedL p) (1 / 4) ≤ deriv (reducedL p) m := by
        have hev :
            ∀ᶠ z in 𝓝[<] (1 / 4 : ℝ), deriv (reducedL p) z ≤ deriv (reducedL p) m := by
          filter_upwards
            [Ioo_mem_nhdsLT (show (m : ℝ) < 1 / 4 by exact hm.2)] with z hz
          exact (hderiv_antiL hm ⟨lt_trans hm.1 hz.1, hz.2⟩ hz.1).le
        exact le_of_tendsto (hderiv_contAt.tendsto.mono_left nhdsWithin_le_nhds) hev
      exact lt_of_le_of_lt h2 h1
    have hneg_R : ∀ b ∈ Ioo (1 / 4 : ℝ) (yC p),
        deriv (reducedL p) b < deriv (reducedL p) (1 / 4) := by
      intro b hb
      let m := (1 / 4 + b) / 2
      have hm : m ∈ Ioo (1 / 4 : ℝ) (yC p) := by
        dsimp [m]; constructor <;> linarith [hb.1, hb.2]
      have h1 : deriv (reducedL p) b < deriv (reducedL p) m :=
        hderiv_antiR hm hb (by dsimp [m]; linarith [hb.1])
      have h2 : deriv (reducedL p) m ≤ deriv (reducedL p) (1 / 4) := by
        have hev :
            ∀ᶠ z in 𝓝[>] (1 / 4 : ℝ), deriv (reducedL p) m ≤ deriv (reducedL p) z := by
          filter_upwards
            [Ioo_mem_nhdsGT (show (1 / 4 : ℝ) < m by exact hm.1)] with z hz
          exact (hderiv_antiR ⟨hz.1, lt_trans hz.2 hm.2⟩ hm hz.2).le
        exact ge_of_tendsto (hderiv_contAt.tendsto.mono_left nhdsWithin_le_nhds) hev
      exact lt_of_lt_of_le h1 h2
    intro a ha b hb hab
    rcases le_or_gt b (1 / 4 : ℝ) with hb_le | hb_gt
    · rcases eq_or_lt_of_le hb_le with rfl | hb_lt
      · exact hpos_L a ⟨ha.1, hab⟩
      · exact hderiv_antiL ⟨ha.1, lt_trans hab hb_lt⟩ ⟨hb.1, hb_lt⟩ hab
    · rcases le_or_gt (1 / 4 : ℝ) a with ha_ge | ha_lt
      · rcases eq_or_lt_of_le ha_ge with rfl | ha_gt
        · exact hneg_R b ⟨hb_gt, hb.2⟩
        · exact hderiv_antiR ⟨ha_gt, ha.2⟩ ⟨lt_trans ha_gt hab, hb.2⟩ hab
      · exact lt_trans (hneg_R b ⟨hb_gt, hb.2⟩) (hpos_L a ⟨ha.1, ha_lt⟩)
  have hconc_icc : StrictConcaveOn ℝ (Icc (0 : ℝ) (yC p)) (reducedL p) :=
    StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 (yC p))
      (continuousOn_reducedL_Icc hGA) (by rwa [interior_Icc])
  have hconc_ioc : StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL p) :=
    (strictConcaveOn_reducedL_Icc_iff_Ioc hGA).mp hconc_icc
  have hL_le_zero : ∀ y ∈ Icc (0 : ℝ) (yC p), reducedL p y ≤ 0 := by
    have hL_monoL : StrictMonoOn (reducedL p) (Icc (0 : ℝ) (1 / 4)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((continuousOn_reducedL_Icc hGA).mono (Icc_subset_Icc_right hy₃_mem.2.le)) fun y hy ↦ ?_
      rw [interior_Icc] at hy
      have hder : deriv (reducedL p) (1 / 4) = 0 := by
        rw [(hasDerivAt_reducedL (p := p) hy₃_mem.1
          (lt_trans hy₃_mem.2 hyC_lt1).ne).deriv, hL'0]
      rw [← hder]
      exact hderiv_anti ⟨hy.1, lt_trans hy.2 hy₃_mem.2⟩ hy₃_mem hy.2
    have hL_antiR : StrictAntiOn (reducedL p) (Icc (1 / 4 : ℝ) (yC p)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        ((continuousOn_reducedL_Icc hGA).mono (Icc_subset_Icc_left hy₃_mem.1.le)) fun y hy ↦ ?_
      rw [interior_Icc] at hy
      have hder : deriv (reducedL p) (1 / 4) = 0 := by
        rw [(hasDerivAt_reducedL (p := p) hy₃_mem.1
          (lt_trans hy₃_mem.2 hyC_lt1).ne).deriv, hL'0]
      rw [← hder]
      exact hderiv_anti hy₃_mem ⟨lt_trans hy₃_mem.1 hy.1, hy.2⟩ hy.1
    intro y hy
    rcases le_or_gt y (1 / 4 : ℝ) with hy_le | hy_gt
    · rcases eq_or_lt_of_le hy_le with rfl | hy_lt
      · exact hL0.le
      · rw [← hL0]
        exact (hL_monoL ⟨hy.1, hy_le⟩ ⟨hy₃_mem.1.le, le_rfl⟩ hy_lt).le
    · rw [← hL0]
      exact (hL_antiR ⟨le_rfl, hy₃_mem.2.le⟩ ⟨hy_gt.le, hy.2⟩ hy_gt).le
  have htG_at : tildeG p (1 / 4) = p.g := by
    have hdiv := hL0
    rw [reducedL_eq_tildeG_div p (by norm_num), div_eq_zero_iff] at hdiv
    exact sub_eq_zero.mp (hdiv.resolve_right (by norm_num))
  have hgStar_eq : gStar p = p.g := by
    rw [gStar_def]
    refine IsGreatest.csSup_eq ⟨⟨1 / 4, ⟨hy₃_mem.1.le, hy₃_mem.2.le⟩, htG_at⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy1 : y < 1 := lt_of_le_of_lt hy.2 hyC_lt1
    have hLy := hL_le_zero y hy
    rw [reducedL_eq_tildeG_div p hy1.ne] at hLy
    have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
    have hnum : tildeG p y - p.g ≤ 0 := by
      by_contra hpos
      push Not at hpos
      linarith [div_pos hpos h1y_pos]
    linarith
  have hg1_lt : g1 p < gStar p := by
    rw [hgStar_eq]
    simp only [g1_apply, p, quarticTangencyParams]
    norm_num
  have hp_eq : p.withGrazing (gStar p) = p := by
    ext <;> simp [hgStar_eq]
  have hL4_neg : reducedLFourthDeriv (p.withGrazing (gStar p)) (1 / 4) < 0 := by
    rw [hp_eq]
    rcases reducedLSecondDeriv_neg_or_fourthDeriv_eq hGA hconc_ioc hy₃_mem with hneg | h4
    · linarith [hL''0]
    · exact h4.2.2.2
  have hnot_soto :
      ¬ IsSotomayorSaddleNode (fun g' X ↦ planarField (p.withGrazing g') X)
          (gStar p) (coralNullcline p (1 / 4), 1 / 4)
          (saddleNodeVecU p (1 / 4)) (saddleNodeVecW p (1 / 4)) := by
    intro hsoto
    rw [isSotomayorSaddleNode_iff] at hsoto
    have h2 := second_fderiv_planarField_eqE3 hGA hy₃_mem (by rw [hp_eq]; exact hL'0)
    rw [h2, hp_eq, hL''0, mul_zero] at hsoto
    exact hsoto.2.2.2.2 rfl
  refine ⟨hGA, hg1_lt, hgStar_eq, ?_, hy₃_mem, ?_, ?_, ?_, hL4_neg, hnot_soto⟩
  · rwa [hp_eq]
  · rw [hp_eq]; exact hL0
  · rw [hp_eq]; exact hL'0
  · rw [hp_eq]; exact hL''0

end

end Papers.arxiv_2606_14955
