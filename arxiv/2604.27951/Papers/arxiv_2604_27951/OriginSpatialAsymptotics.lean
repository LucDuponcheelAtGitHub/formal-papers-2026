module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ObliqueCornerAsymptotics
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2604_27951.AdnBarSystem
public import Papers.arxiv_2604_27951.SymmetricDensityLaplace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Spatial Origin Asymptotics of the Stationary Density (Theorem 4.1)

This module completes Section 4.1 and Remark 2.2 of Jules Flin, *Stationary Distribution
of Brownian Motion in the Half-Plane with Two-sided Reflections* (`arXiv:2604.27951v2`):

1. **Homogeneous oblique-Laplace asymptote (`leadingOriginAsymptote`,
   `satisfiesLeadingObliqueLaplaceSystem_leadingOriginAsymptote`)**: connects
   `SatisfiesLeadingObliqueLaplaceSystem` to $C_0 \sin(\delta_+ - \alpha\theta) r^{-\alpha}$.
2. **Headline Theorem 4.1 (`stationary_density_origin_asymptotics`)**: combines
   `satisfiesAdnEllipticSystem_of_bar`,
   `PDE.kondratiev_costabel_dauge_oblique_corner_expansion`, Corollary 2.3, and
   `laplace_pos_asymptotic_scaling` to establish $C_0 > 0$, uniform angular convergence, and
   $\pi(r\cos\theta, r\sin\theta) \asymp \sin(\delta_+ - \alpha\theta) r^{-\alpha}$ as
   $r \to 0^+$ for all $\theta \in [0, \pi]$.
3. **Explicit symmetric origin check (`symmetricDensity_origin_asymptotics`)**: verifies
   Theorem 4.1 on `symmetricDensity` with explicit constant $C_0 = \sqrt{2 / \pi} > 0$.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory PaperLib Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 1. Homogeneous Leading Oblique-Laplace Asymptote -/

/-- Principal homogeneous origin asymptote
$\pi_0(u, v) = C_0 \Phi_{\delta_+, \alpha}(u, v)$, evaluating in polar coordinates
$(r\cos\theta, r\sin\theta)$ to $C_0 \sin(\delta_+ - \alpha\theta)\, r^{-\alpha}$. -/
def leadingOriginAsymptote (rPos rNeg C₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  C₀ * PDE.obliqueCornerMode (deltaPos rPos) (vwAlpha rPos rNeg) p

lemma leadingOriginAsymptote_def (rPos rNeg C₀ : ℝ) (p : ℝ × ℝ) :
    leadingOriginAsymptote rPos rNeg C₀ p =
      C₀ * PDE.obliqueCornerMode (deltaPos rPos) (vwAlpha rPos rNeg) p := by rfl

/-- `leadingOriginAsymptote rPos rNeg C₀` solves `SatisfiesLeadingObliqueLaplaceSystem`,
evaluates in polar coordinates to
$C_0 \sin(\delta_+ - \alpha\theta) r^{-\alpha}$, positive away from $(0, 0)$ for $C_0 > 0$. -/
theorem satisfiesLeadingObliqueLaplaceSystem_leadingOriginAsymptote {rPos rNeg : ℝ}
    (hlt : rPos < rNeg) (C₀ : ℝ) :
    SatisfiesLeadingObliqueLaplaceSystem rPos rNeg (leadingOriginAsymptote rPos rNeg C₀) ∧
    (∀ r > 0, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      leadingOriginAsymptote rPos rNeg C₀ (r * Real.cos θ, r * Real.sin θ) =
        C₀ * Real.sin (deltaPos rPos - vwAlpha rPos rNeg * θ) * r ^ (-vwAlpha rPos rNeg)) ∧
    (0 < C₀ → ∀ p ∈ {q : ℝ × ℝ | 0 ≤ q.2} \ {(0, 0)},
      0 < leadingOriginAsymptote rPos rNeg C₀ p) := by
  have hα_eq : vwAlpha rPos rNeg = PDE.obliqueCornerExponent rPos rNeg := by
    rw [vwAlpha_def]; rfl
  have hδ_eq : deltaPos rPos = PDE.obliqueCornerAnglePos rPos := rfl
  obtain ⟨_, hpos, hcd, _, ⟨hpde, _, _⟩, _⟩ :=
    PDE.obliqueCornerMode_polar_and_bvp hlt zero_lt_one
  set u := PDE.obliqueCornerMode (PDE.obliqueCornerAnglePos rPos)
    (PDE.obliqueCornerExponent rPos rNeg)
  have hlead_eq : leadingOriginAsymptote rPos rNeg C₀ = fun p ↦ C₀ * u p := by
    ext p; simp [leadingOriginAsymptote, hα_eq, hδ_eq, u]
  have hcd_uhp : ContDiffOn ℝ 2 u (upperHalfPlane2D \ {(0, 0)}) := hcd
  have hdiff_inward : ∀ x : ℝ, x ≠ 0 →
      DifferentiableWithinAt ℝ (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 := by
    intro x hx
    have hline : DifferentiableOn ℝ (fun r : ℝ ↦ u (x, r)) (Ici 0) :=
      (hcd_uhp.differentiableOn (by norm_num)).comp
        ((differentiableOn_const x).prodMk differentiableOn_id)
        (fun r (hr : 0 ≤ r) ↦ ⟨hr, fun h ↦ hx (congrArg Prod.fst h)⟩)
    exact hline 0 le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hlead_eq]
    refine ⟨contDiffOn_const.mul hcd_uhp, fun x y hy ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ C₀ * u (r, y)) s) =
          fun s : ℝ ↦ C₀ * deriv (fun r : ℝ ↦ u (r, y)) s :=
        funext fun _ ↦ deriv_const_mul_field C₀
      have h2 : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ C₀ * u (x, r)) s) =
          fun s : ℝ ↦ C₀ * deriv (fun r : ℝ ↦ u (x, r)) s :=
        funext fun _ ↦ deriv_const_mul_field C₀
      rw [h1, h2, deriv_const_mul_field C₀, deriv_const_mul_field C₀]
      linear_combination 2 * C₀ * hpde x y hy
    · obtain ⟨_, _, _, _, _, _, hbc_pos_tr, _, _⟩ :=
        PDE.obliqueCornerMode_halfPlane_truncation_bvp hlt (show (0 : ℝ) < x + 1 by linarith)
      have hbc := hbc_pos_tr x ⟨hx, by linarith⟩
      have hcongr_v : derivWithin (fun r : ℝ ↦ if 0 ≤ r then u (x, r) else 0) (Ici 0) 0 =
          derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 :=
        derivWithin_congr (fun r (hr : 0 ≤ r) ↦ ite_eq_left hr) (ite_eq_left le_rfl)
      have hcongr_u : (fun r : ℝ ↦ if (0 : ℝ) ≤ 0 then u (r, 0) else 0) =
          fun r : ℝ ↦ u (r, 0) := funext fun _ ↦ ite_eq_left le_rfl
      rw [hcongr_v, hcongr_u] at hbc
      rw [derivWithin_const_mul C₀ (hdiff_inward x hx.ne'), deriv_const_mul_field C₀]
      linear_combination C₀ * hbc
    · obtain ⟨_, _, _, _, _, _, _, hbc_neg_tr, _⟩ :=
        PDE.obliqueCornerMode_halfPlane_truncation_bvp hlt (show (0 : ℝ) < -x + 1 by linarith)
      have hbc := hbc_neg_tr x ⟨by linarith, hx⟩
      have hcongr_v : derivWithin (fun r : ℝ ↦ if 0 ≤ r then u (x, r) else 0) (Ici 0) 0 =
          derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 :=
        derivWithin_congr (fun r (hr : 0 ≤ r) ↦ ite_eq_left hr) (ite_eq_left le_rfl)
      have hcongr_u : (fun r : ℝ ↦ if (0 : ℝ) ≤ 0 then u (r, 0) else 0) =
          fun r : ℝ ↦ u (r, 0) := funext fun _ ↦ ite_eq_left le_rfl
      rw [hcongr_v, hcongr_u] at hbc
      rw [derivWithin_const_mul C₀ (hdiff_inward x hx.ne), deriv_const_mul_field C₀]
      linear_combination C₀ * hbc
  · intro r hr θ hθ
    dsimp [leadingOriginAsymptote]
    rw [PDE.obliqueCornerMode_polar _ _ hr hθ]
    ring
  · intro hC p hp
    rw [hlead_eq]
    exact mul_pos hC (hpos p hp)

/-! ### 3. Headline Theorem 4.1: Spatial Radial Origin Asymptotics -/

section SpatialOriginAsymptotics

private lemma isTheta_of_tendsto_div_pos {f g : ℝ → ℝ} {l : Filter ℝ} {C : ℝ} (hC : 0 < C)
    (hg_pos : ∀ᶠ r in l, 0 < g r)
    (htend : Tendsto (fun r : ℝ ↦ f r / g r) l (𝓝 C)) :
    f =Θ[l] g := by
  have hev : ∀ᶠ r in l, 0 < g r ∧ C / 2 ≤ f r / g r ∧ f r / g r ≤ 2 * C := by
    filter_upwards [hg_pos,
      htend.eventually (Ioo_mem_nhds (a := C / 2) (b := 2 * C) (by linarith) (by linarith))]
      with r hr ⟨h1, h2⟩
    exact ⟨hr, h1.le, h2.le⟩
  refine ⟨isBigO_iff.mpr ⟨2 * C, ?_⟩, isBigO_iff.mpr ⟨(C / 2)⁻¹, ?_⟩⟩
  · filter_upwards [hev] with r ⟨hgr, hlow, hhigh⟩
    have hfr_pos : 0 < f r := by
      have h1 : C / 2 * g r ≤ f r := (le_div_iff₀ hgr).mp hlow
      linarith [mul_pos (half_pos hC) hgr]
    rw [Real.norm_of_nonneg hfr_pos.le, Real.norm_of_nonneg hgr.le]
    exact (div_le_iff₀ hgr).mp hhigh
  · filter_upwards [hev] with r ⟨hgr, hlow, _⟩
    have hfr : C / 2 * g r ≤ f r := (le_div_iff₀ hgr).mp hlow
    have hfr_pos : 0 < f r := lt_of_lt_of_le (mul_pos (half_pos hC) hgr) hfr
    rw [Real.norm_of_nonneg hgr.le, Real.norm_of_nonneg hfr_pos.le]
    exact (le_inv_mul_iff₀ (half_pos hC)).mpr hfr

private lemma sin_origin_profile_pos {rPos rNeg θ : ℝ} (hlt : rPos < rNeg)
    (hθ : θ ∈ Icc 0 Real.pi) :
    0 < Real.sin (deltaPos rPos - vwAlpha rPos rNeg * θ) := by
  have hα_pos : 0 < vwAlpha rPos rNeg := (vwAlpha_pos_iff rPos rNeg).mpr hlt
  have hδp := deltaPos_mem_Ioo rPos
  have hδn := deltaNeg_mem_Ioo rNeg
  have hα_pi : vwAlpha rPos rNeg * Real.pi = deltaPos rPos + deltaNeg rNeg - Real.pi := by
    rw [vwAlpha_eq_angles, div_mul_cancel₀ _ Real.pi_ne_zero]
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · have hle : vwAlpha rPos rNeg * θ ≤ vwAlpha rPos rNeg * Real.pi :=
      mul_le_mul_of_nonneg_left hθ.2 hα_pos.le
    linarith [hδp.1, hδp.2, hδn.1, hδn.2]
  · have hnn : 0 ≤ vwAlpha rPos rNeg * θ := mul_nonneg hα_pos.le hθ.1
    linarith [hδp.1, hδp.2, hδn.1, hδn.2]

/-- **Headline Theorem 4.1 (`main.tex` lines 506--544)**:
for any positively recurrent Basic Adjoint Relationship probability triple
$(\boldsymbol{\pi}, \pi_+\,du, \pi_-\,du)$ whose stationary density $\pi$ has a nonnegative $C^2$
representative on `puncturedHalfPlaneNhd` with local $L^1(\mathbb{R})$ dominance near $v = 0^+$,
there exists a strictly positive constant $C_0 > 0$ such that:
1. $\pi$ satisfies the full Agmon--Douglis--Nirenberg elliptic boundary value system
   `SatisfiesAdnEllipticSystem rPos rNeg mu1 mu2 πFn`;
2. `leadingOriginAsymptote rPos rNeg C₀` satisfies the homogeneous oblique-Laplace system
   `SatisfiesLeadingObliqueLaplaceSystem rPos rNeg`;
3. $r^\alpha \pi(r\cos\theta, r\sin\theta) \to C_0 \sin(\delta_+ - \alpha\theta)$ uniformly for
   $\theta \in [0, \pi]$ as $r \to 0^+$;
4. for every $\theta \in [0, \pi]$,
   $\pi(r\cos\theta, r\sin\theta) / (\sin(\delta_+ - \alpha\theta) r^{-\alpha}) \to C_0 > 0$ and
   $\pi(r\cos\theta, r\sin\theta) \asymp \sin(\delta_+ - \alpha\theta) r^{-\alpha}$
   as $r \to 0^+$. -/
theorem stationary_density_origin_asymptotics {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    (πFn : ℝ × ℝ → ℝ) (piPos piNeg : ℝ → ℝ)
    (hπ_smooth : ContDiffOn ℝ 2 πFn puncturedHalfPlaneNhd)
    (hπ_meas : Measurable πFn)
    (hπ_nonneg : ∀ p : ℝ × ℝ, 0 ≤ p.2 → 0 ≤ πFn p)
    (hπ_eq : πMeasure = volume.withDensity
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (if 0 ≤ p.2 then πFn p else 0)))
    (hπ_dom : ∃ δ > 0, ∃ dom : ℝ → ℝ, Integrable dom volume ∧
      ∀ v ∈ Ioo 0 δ, ∀ᵐ u ∂volume, πFn (u, v) ≤ dom u)
    (hpiPos_meas : Measurable piPos) (hpiNeg_meas : Measurable piNeg)
    (hpiPos_int : Integrable piPos) (hpiNeg_int : Integrable piNeg)
    (hpiPos_supp : ∀ u < 0, piPos u = 0) (hpiNeg_supp : ∀ u > 0, piNeg u = 0)
    (hpiPos_nonneg : ∀ u, 0 ≤ piPos u) (hpiNeg_nonneg : ∀ u, 0 ≤ piNeg u)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure
      (volume.withDensity (fun u ↦ ENNReal.ofReal (piPos u)))
      (volume.withDensity (fun u ↦ ENNReal.ofReal (piNeg u)))) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      SatisfiesAdnEllipticSystem rPos rNeg mu1 mu2 πFn ∧
      SatisfiesLeadingObliqueLaplaceSystem rPos rNeg (leadingOriginAsymptote rPos rNeg C₀) ∧
      TendstoUniformlyOn
        (fun r θ ↦ r ^ (vwAlpha rPos rNeg) * πFn (r * Real.cos θ, r * Real.sin θ))
        (fun θ ↦ C₀ * Real.sin (deltaPos rPos - vwAlpha rPos rNeg * θ))
        (𝓝[>] 0) (Icc 0 Real.pi) ∧
      (∀ θ ∈ Icc 0 Real.pi,
        Tendsto (fun r : ℝ ↦
          πFn (r * Real.cos θ, r * Real.sin θ) /
            (Real.sin (deltaPos rPos - vwAlpha rPos rNeg * θ) * r ^ (-vwAlpha rPos rNeg)))
          (𝓝[>] 0) (𝓝 C₀) ∧
        ((fun r : ℝ ↦ πFn (r * Real.cos θ, r * Real.sin θ)) =Θ[𝓝[>] 0]
          fun r : ℝ ↦
            Real.sin (deltaPos rPos - vwAlpha rPos rNeg * θ) * r ^ (-vwAlpha rPos rNeg))) := by
  have hadn := satisfiesAdnEllipticSystem_of_bar πFn piPos piNeg hπ_smooth hπ_meas hπ_nonneg
    hπ_eq hπ_dom hpiPos_meas hpiNeg_meas hpiPos_int hpiNeg_int hpiPos_supp hpiNeg_supp
    hpiPos_nonneg hpiNeg_nonneg hbar
  let pi : ℝ → ℝ → ℝ := fun u v ↦ if 0 ≤ v then πFn (u, v) else 0
  have hpi_meas : Measurable (Function.uncurry pi) :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd) hπ_meas measurable_const
  have hpi_nonneg : ∀ u v : ℝ, 0 ≤ pi u v := fun u v ↦ by
    dsimp [pi]; split_ifs with hv; exacts [hπ_nonneg (u, v) hv, le_rfl]
  have hpi_supp : ∀ u v : ℝ, v < 0 → pi u v = 0 := fun u v hv ↦ ite_eq_right (not_le.mpr hv)
  have hF_c : ContinuousOn πFn puncturedHalfPlaneNhd := hπ_smooth.continuousOn
  have hpi_trace : ∀ᵐ u ∂volume, Tendsto (fun v : ℝ ↦ pi u v) (𝓝[>] 0) (𝓝 (pi u 0)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u (hu : u ≠ 0)
    have hca : ContinuousAt πFn (u, 0) :=
      (hF_c (u, 0) (Or.inr hu)).continuousAt (isOpen_puncturedHalfPlaneNhd.mem_nhds (Or.inr hu))
    have hv_ca : ContinuousAt (fun v : ℝ ↦ πFn (u, v)) 0 :=
      hca.comp (Continuous.prodMk_right u).continuousAt
    have ht : Tendsto (fun v : ℝ ↦ πFn (u, v)) (𝓝[>] 0) (𝓝 (pi u 0)) := by
      simpa [pi] using hv_ca.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.congr' (by filter_upwards [self_mem_nhdsWithin] with v hv; simp [pi, hv.le])
  have hpi_dom : ∃ δ > 0, ∃ dom : ℝ → ℝ, Integrable dom volume ∧
      ∀ v ∈ Ioo 0 δ, ∀ᵐ u ∂volume, pi u v ≤ dom u := by
    obtain ⟨δ, hδ, dom, hdom_int, hdom_le⟩ := hπ_dom
    refine ⟨δ, hδ, dom, hdom_int, fun v hv ↦ ?_⟩
    filter_upwards [hdom_le v hv] with u hu; simpa [pi, hv.1.le] using hu
  obtain ⟨_, _, _, hae_bdry⟩ := lateral_density_eq_half_boundary_density pi piPos piNeg
    hπ_eq hpi_meas hpi_nonneg hpi_supp hpi_trace hpi_dom hpiPos_meas hpiNeg_meas
    hpiPos_int hpiNeg_int hpiPos_supp hpiNeg_supp hpiPos_nonneg hpiNeg_nonneg hbar
  have hpi_int : Integrable (fun p : ℝ × ℝ ↦ pi p.1 p.2) volume := by
    refine ⟨hpi_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p : ℝ × ℝ ↦ hpi_nonneg p.1 p.2)]
    have hlt : πMeasure univ < ⊤ := measure_lt_top πMeasure univ
    simpa [hπ_eq, withDensity_apply _ MeasurableSet.univ] using hlt
  have hu_smooth : ContDiffOn ℝ 2 πFn ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < 1} \ {(0, 0)}) := by
    refine hπ_smooth.mono fun q ⟨⟨hq2, _⟩, hne⟩ ↦ ?_
    rcases lt_or_eq_of_le hq2 with hgt | heq
    · exact Or.inl hgt
    · refine Or.inr fun hq1 ↦ hne ?_
      ext; exacts [hq1, heq.symm]
  have hu_int : IntegrableOn πFn {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < 1} := by
    have hm : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < 1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt continuous_norm.measurable measurable_const)
    exact hpi_int.integrableOn.congr_fun (fun q hq ↦ by simp [pi, hq.1.le]) hm
  have hu_int_pos : IntegrableOn (fun x : ℝ ↦ πFn (x, 0)) (Ioo 0 1) := by
    refine (hpiPos_int.const_mul 2).integrableOn.congr ?_
    filter_upwards [ae_restrict_of_ae hae_bdry, ae_restrict_mem measurableSet_Ioo]
      with u hu hmem
    have h1 := hu.1 hmem.1
    simp only [pi, le_refl, ↓reduceIte] at h1
    linarith
  have hu_int_neg : IntegrableOn (fun x : ℝ ↦ πFn (x, 0)) (Ioo (-1) 0) := by
    refine (hpiNeg_int.const_mul 2).integrableOn.congr ?_
    filter_upwards [ae_restrict_of_ae hae_bdry, ae_restrict_mem measurableSet_Ioo]
      with u hu hmem
    have h1 := hu.2 hmem.2
    simp only [pi, le_refl, ↓reduceIte] at h1
    linarith
  obtain ⟨C₀, hC₀_nonneg, hunif_kcd⟩ := PDE.kondratiev_costabel_dauge_oblique_corner_expansion
    hrec.rPos_lt_rNeg zero_lt_one
    (fun q hq _ ↦ hπ_nonneg q hq) hu_smooth hu_int hu_int_pos hu_int_neg
    (fun x y hy _ ↦ hadn.2.1 x y hy)
    (fun x hx ↦ hadn.2.2.1 x hx.1)
    (fun x hx ↦ hadn.2.2.2 x hx.2)
  have hα_eq : vwAlpha rPos rNeg = PDE.obliqueCornerExponent rPos rNeg := by
    rw [vwAlpha_def]; rfl
  have hδ_eq : deltaPos rPos = PDE.obliqueCornerAnglePos rPos := rfl
  have hunif : TendstoUniformlyOn
      (fun r θ ↦ r ^ (vwAlpha rPos rNeg) * πFn (r * Real.cos θ, r * Real.sin θ))
      (fun θ ↦ C₀ * Real.sin (deltaPos rPos - vwAlpha rPos rNeg * θ))
      (𝓝[>] 0) (Icc 0 Real.pi) := by
    simpa only [← hα_eq, ← hδ_eq] using hunif_kcd
  -- Strict positivity C₀ > 0 via Laplace origin scaling at x = -1
  have hC₀_pos : 0 < C₀ := by
    refine lt_of_le_of_ne hC₀_nonneg fun hC₀_zero ↦ ?_
    have hC0 : C₀ = 0 := hC₀_zero.symm
    have ht0 : Tendsto (fun u : ℝ ↦ u ^ (vwAlpha rPos rNeg) * πFn (u, 0)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := hunif.tendsto_at (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      simpa [hC0] using h1
    let πPos := volume.withDensity (fun u ↦ ENNReal.ofReal (piPos u))
    let πNeg := volume.withDensity (fun u ↦ ENNReal.ofReal (piNeg u))
    have : IsFiniteMeasure πPos := isFiniteMeasure_withDensity_ofReal hpiPos_int.2
    have : IsFiniteMeasure πNeg := isFiniteMeasure_withDensity_ofReal hpiNeg_int.2
    have hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D := by
      have hm_if : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.2 then πFn p else 0) := hpi_meas
      rw [hπ_eq, ae_withDensity_iff hm_if.ennreal_ofReal]
      refine Eventually.of_forall fun p hp ↦ by_contra fun hnot ↦ ?_
      have hnot0 : ¬ 0 ≤ p.2 := hnot
      exact hp (by simp [hnot0])
    have hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis :=
      (ae_withDensity_iff hpiPos_meas.ennreal_ofReal).mpr (Eventually.of_forall fun u hu ↦
        by_contra fun hnot ↦ hu (by simp [hpiPos_supp u (not_le.mp hnot)]))
    have hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis :=
      (ae_withDensity_iff hpiNeg_meas.ennreal_ofReal).mpr (Eventually.of_forall fun u hu ↦
        by_contra fun hnot ↦ hu (by simp [hpiNeg_supp u (not_le.mp hnot)]))
    obtain ⟨C₁, _, Λ₀, hC₁_pos, _, hΛ₀_pos, hscale⟩ :=
      laplace_pos_asymptotic_scaling hrec hsupp hsuppPos hsuppNeg hbar (x := (-1 : ℂ)) (by simp)
    set α : ℝ := vwAlpha rPos rNeg
    obtain ⟨hα_pos, hα_lt1⟩ := hrec.vwAlpha_mem_Ioo
    have _h1mα : 0 < 1 - α := sub_pos.mpr hα_lt1
    set Kα : ℝ := (1 - α)⁻¹ + 1
    have hKα_pos : 0 < Kα := by dsimp [Kα]; positivity
    set ε : ℝ := C₁ / (4 * Kα)
    have hε_pos : 0 < ε := div_pos hC₁_pos (by positivity)
    obtain ⟨δ, hδ_pos, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht0 ε hε_pos
    set M_tot : ℝ := ∫ u : ℝ, piPos u
    have _hM_nn : 0 ≤ M_tot := integral_nonneg hpiPos_nonneg
    have hexp_decay : Tendsto (fun lam : ℝ ↦ (lam ^ (1 - α) * Real.exp (-δ * lam)) * M_tot)
        atTop (𝓝 0) := by
      simpa using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - α) δ hδ_pos).mul_const M_tot
    obtain ⟨Λ₁, hΛ₁⟩ := Metric.tendsto_atTop.mp hexp_decay (C₁ / 4) (by positivity)
    set lam : ℝ := max Λ₀ (max Λ₁ (2 / δ + 1))
    have hlam_Λ₀ : Λ₀ ≤ lam := le_max_left _ _
    have hlam_Λ₁ : Λ₁ ≤ lam := le_trans (le_max_left _ _) (le_max_right _ _)
    have hlam_δ : 2 / δ + 1 ≤ lam := le_trans (le_max_right _ _) (le_max_right _ _)
    have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ₀_pos hlam_Λ₀
    have _hinv_lt_δ : lam⁻¹ < δ := by
      have h1 : 2 < lam * δ := by
        have h2 : 2 / δ < lam := by linarith
        exact (div_lt_iff₀ hδ_pos).mp h2
      rw [inv_lt_iff_one_lt_mul₀ hlam_pos]; linarith
    have hlow : C₁ * lam ^ (α - 1) ≤ ‖lateralLaplacePos πPos ((lam : ℂ) * (-1 : ℂ))‖ :=
      (hscale lam hlam_Λ₀).1
    have hlat_le : ‖lateralLaplacePos πPos ((lam : ℂ) * (-1 : ℂ))‖ ≤
        ∫ u : ℝ, Real.exp (-lam * u) * piPos u := by
      rw [lateralLaplacePos_def]
      dsimp [πPos]
      rw [integral_withDensity_eq_integral_toReal_smul hpiPos_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
        (Eventually.of_forall fun u ↦ ?_)))
      dsimp only
      rw [ENNReal.toReal_ofReal (hpiPos_nonneg u), Complex.real_smul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (hpiPos_nonneg u), Complex.norm_exp]
      have hre : (((lam : ℂ) * (-1 : ℂ)) * (u : ℂ)).re = -lam * u := by
        simp [neg_mul]
      rw [hre, mul_comm]
    let B1 : ℝ → ℝ := Set.indicator (Ioc 0 lam⁻¹) (fun u ↦ ε * u ^ (-α))
    let B2 : ℝ → ℝ := Set.indicator (Ioi 0) (fun u ↦ (ε * lam ^ α) * Real.exp (-lam * u))
    let B3 : ℝ → ℝ := fun u ↦ Real.exp (-δ * lam) * piPos u
    have hB1_int : Integrable B1 volume := by
      rw [integrable_indicator_iff measurableSet_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (inv_nonneg.mpr hlam_pos.le)]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).const_mul ε
    have hB1_val : ∫ u : ℝ, B1 u = ε * (1 - α)⁻¹ * lam ^ (α - 1) := by
      rw [integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (inv_nonneg.mpr hlam_pos.le),
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < -α)),
        Real.zero_rpow (by linarith : -α + 1 ≠ 0), sub_zero,
        Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le,
        show -(-α + 1) = α - 1 by ring, show -α + 1 = 1 - α by ring]
      ring
    have hexp_on : IntegrableOn (fun u : ℝ ↦ Real.exp (-lam * u)) (Ioi 0) := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam_pos) 0
    have hB2_int : Integrable B2 volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (hexp_on.const_mul _)
    have hB2_val : ∫ u : ℝ, B2 u = ε * lam ^ (α - 1) := by
      have hexp_val : ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) = lam⁻¹ := by
        have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hlam_pos) 0
        simpa [neg_mul, one_div] using h
      rw [integral_indicator measurableSet_Ioi, integral_const_mul, hexp_val, mul_assoc,
        ← Real.rpow_neg_one lam, ← Real.rpow_add hlam_pos, show α + -1 = α - 1 by ring]
    have hB3_int : Integrable B3 volume := hpiPos_int.const_mul _
    have hB3_val : ∫ u : ℝ, B3 u = Real.exp (-δ * lam) * M_tot := integral_const_mul _ _
    have hlhs_int : Integrable (fun u : ℝ ↦ Real.exp (-lam * u) * piPos u) volume := by
      refine hpiPos_int.mono'
        (((continuous_const.mul continuous_id).rexp.measurable.mul
          hpiPos_meas).aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u < 0
      · simp [hpiPos_supp u hu]
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hpiPos_nonneg u))]
        exact mul_le_of_le_one_left (hpiPos_nonneg u)
          (Real.exp_le_one_iff.mpr (by nlinarith [not_lt.mp hu]))
    have hdom_ae : ∀ᵐ u ∂volume, Real.exp (-lam * u) * piPos u ≤ B1 u + B2 u + B3 u := by
      filter_upwards [hae_bdry, compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))]
        with u hbd hu_ne0
      have hB1_nn : 0 ≤ B1 u := Set.indicator_nonneg (s := Ioc 0 lam⁻¹)
        (fun x hx ↦ mul_nonneg hε_pos.le (Real.rpow_nonneg hx.1.le _)) u
      have hB2_nn : 0 ≤ B2 u := Set.indicator_nonneg (s := Ioi 0) (fun x _ ↦ by positivity) u
      have hB3_nn : 0 ≤ B3 u := mul_nonneg (Real.exp_nonneg _) (hpiPos_nonneg u)
      rcases lt_or_gt_of_ne hu_ne0 with hu_neg | hu_pos
      · rw [hpiPos_supp u hu_neg, mul_zero]; positivity
      · by_cases hu_δ : u < δ
        · have hdist : dist u 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]; exact hu_δ
          have hpi_u : u ^ α * πFn (u, 0) < ε := by
            have hd := hδ_bd hu_pos hdist
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
                (hπ_nonneg (u, 0) le_rfl))] at hd
            exact hd
          have hpos_u : piPos u ≤ ε * u ^ (-α) := by
            have h1 := hbd.1 hu_pos
            simp only [pi, le_refl, ↓reduceIte] at h1
            rw [h1]
            have hle1 : πFn (u, 0) / 2 ≤ πFn (u, 0) :=
              half_le_self (hπ_nonneg (u, 0) le_rfl)
            have hle2 : πFn (u, 0) ≤ ε * u ^ (-α) := by
              rw [Real.rpow_neg hu_pos.le, ← div_eq_mul_inv, le_div_iff₀'
                (Real.rpow_pos_of_pos hu_pos α)]
              exact hpi_u.le
            exact hle1.trans hle2
          by_cases hu_inv : u ≤ lam⁻¹
          · have h1 : Real.exp (-lam * u) * piPos u ≤ B1 u := by
              dsimp [B1]
              rw [Set.indicator_of_mem (mem_Ioc.mpr ⟨hu_pos, hu_inv⟩)]
              exact (mul_le_of_le_one_left (hpiPos_nonneg u)
                (Real.exp_le_one_iff.mpr (by nlinarith))).trans hpos_u
            linarith
          · have hu_gt : lam⁻¹ < u := not_le.mp hu_inv
            have hpow_le : u ^ (-α) ≤ lam ^ α := by
              have h0 := ((inv_lt_iff_one_lt_mul₀' hlam_pos).mp hu_gt).le
              have h1 : 1 ≤ u * lam := by linarith
              rw [Real.rpow_neg hu_pos.le, inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hu_pos α),
                ← Real.mul_rpow hu_pos.le hlam_pos.le]
              exact Real.one_le_rpow h1 hα_pos.le
            have h2 : Real.exp (-lam * u) * piPos u ≤ B2 u := by
              dsimp [B2]
              rw [Set.indicator_of_mem (mem_Ioi.mpr hu_pos)]
              calc Real.exp (-lam * u) * piPos u
                _ ≤ Real.exp (-lam * u) * (ε * u ^ (-α)) :=
                    mul_le_mul_of_nonneg_left hpos_u (Real.exp_nonneg _)
                _ ≤ Real.exp (-lam * u) * (ε * lam ^ α) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hpow_le hε_pos.le) (Real.exp_nonneg _)
                _ = (ε * lam ^ α) * Real.exp (-lam * u) := by ring
            linarith
        · have _hu_ge : δ ≤ u := not_lt.mp hu_δ
          have h3 : Real.exp (-lam * u) * piPos u ≤ B3 u :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (hpiPos_nonneg u)
          linarith
    have hint_le : (∫ u : ℝ, Real.exp (-lam * u) * piPos u) ≤
        (C₁ / 4) * lam ^ (α - 1) + Real.exp (-δ * lam) * M_tot := by
      have hm := integral_mono_ae hlhs_int ((hB1_int.add hB2_int).add hB3_int) hdom_ae
      have hs1 := integral_add (hB1_int.add hB2_int) hB3_int
      have hs2 := integral_add hB1_int hB2_int
      dsimp only [Pi.add_apply] at hm hs1 hs2
      rw [hs1, hs2, hB1_val, hB2_val, hB3_val] at hm
      have hε_eq : ε * (1 - α)⁻¹ * lam ^ (α - 1) + ε * lam ^ (α - 1) =
          (C₁ / 4) * lam ^ (α - 1) := by
        calc ε * (1 - α)⁻¹ * lam ^ (α - 1) + ε * lam ^ (α - 1)
          _ = (ε * Kα) * lam ^ (α - 1) := by dsimp [Kα]; ring
          _ = (C₁ / 4) * lam ^ (α - 1) := by
              congr 1; dsimp [ε]; field_simp [hKα_pos.ne']
      linarith
    have hcomb := (hlow.trans hlat_le).trans hint_le
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hlam_pos.le (1 - α))
    have hpow_cancel : lam ^ (1 - α) * lam ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hlam_pos, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
    have hlhs_eq : lam ^ (1 - α) * (C₁ * lam ^ (α - 1)) = C₁ := by
      calc lam ^ (1 - α) * (C₁ * lam ^ (α - 1))
        _ = C₁ * (lam ^ (1 - α) * lam ^ (α - 1)) := by ring
        _ = C₁ := by rw [hpow_cancel, mul_one]
    have hrhs_eq : lam ^ (1 - α) * ((C₁ / 4) * lam ^ (α - 1) + Real.exp (-δ * lam) * M_tot) =
        C₁ / 4 + (lam ^ (1 - α) * Real.exp (-δ * lam)) * M_tot := by
      calc lam ^ (1 - α) * ((C₁ / 4) * lam ^ (α - 1) + Real.exp (-δ * lam) * M_tot)
        _ = (C₁ / 4) * (lam ^ (1 - α) * lam ^ (α - 1)) +
              (lam ^ (1 - α) * Real.exp (-δ * lam)) * M_tot := by ring
        _ = C₁ / 4 + (lam ^ (1 - α) * Real.exp (-δ * lam)) * M_tot := by
              rw [hpow_cancel, mul_one]
    rw [hlhs_eq, hrhs_eq] at hmul
    have htail_lt : (lam ^ (1 - α) * Real.exp (-δ * lam)) * M_tot < C₁ / 4 := by
      have hd := hΛ₁ lam hlam_Λ₁
      rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    linarith
  have hlead := (satisfiesLeadingObliqueLaplaceSystem_leadingOriginAsymptote
    hrec.rPos_lt_rNeg C₀).1
  refine ⟨C₀, hC₀_pos, hadn, hlead, hunif, fun θ hθ ↦ ?_⟩
  set α : ℝ := vwAlpha rPos rNeg
  set sθ : ℝ := Real.sin (deltaPos rPos - α * θ)
  have hsθ_pos : 0 < sθ := sin_origin_profile_pos hrec.rPos_lt_rNeg hθ
  have hpt := hunif.tendsto_at hθ
  have hdiv : Tendsto (fun r : ℝ ↦ (r ^ α * πFn (r * Real.cos θ, r * Real.sin θ)) / sθ)
      (𝓝[>] 0) (𝓝 C₀) := by
    have h := hpt.div_const sθ
    rwa [mul_div_cancel_right₀ C₀ hsθ_pos.ne'] at h
  have hdiv_eq : Tendsto (fun r : ℝ ↦
      πFn (r * Real.cos θ, r * Real.sin θ) / (sθ * r ^ (-α))) (𝓝[>] 0) (𝓝 C₀) := by
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Real.rpow_neg hr.le]
    have hr_ne : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
    field_simp [hsθ_pos.ne', hr_ne]
  have hg_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < sθ * r ^ (-α) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_pos hsθ_pos (Real.rpow_pos_of_pos hr _)
  exact ⟨hdiv_eq, isTheta_of_tendsto_div_pos hC₀_pos hg_pos hdiv_eq⟩

end SpatialOriginAsymptotics

/-! ### 4. Explicit Verification on the Symmetric Stationary Density -/

section SymmetricOriginCheck

/-- Smooth extension of `symmetricDensity` to `puncturedHalfPlaneNhd`
($\mathbb{R}^2 \setminus \{(0, y) \mid y \le 0\}$) agreeing with `symmetricDensity` on
$\overset{\circ}{\mathbb{H}}_+$ and extending continuously to $2\pi_\pm(u)$ on
$(\mathbb{R} \setminus \{0\}) \times \{0\}$. -/
def symmetricDensityExt (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 ∨ p.1 ≠ 0 then
    (Real.sqrt Real.pi)⁻¹ *
      (Real.sqrt (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + p.2) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) *
      Real.exp (-Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.2)
  else 0

lemma symmetricDensityExt_def (p : ℝ × ℝ) :
    symmetricDensityExt p =
      if 0 < p.2 ∨ p.1 ≠ 0 then
        (Real.sqrt Real.pi)⁻¹ *
          (Real.sqrt (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + p.2) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) *
          Real.exp (-Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.2)
      else 0 := by rfl

private lemma symmetricDensityExt_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc 0 Real.pi) :
    symmetricDensityExt (r * Real.cos θ, r * Real.sin θ) =
      Real.sqrt (2 / (Real.pi * r)) * Real.cos (θ / 2 - Real.pi / 4) *
        Real.exp (-2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2) := by
  have hp : 0 < r * Real.sin θ ∨ r * Real.cos θ ≠ 0 := by
    by_cases hsin : 0 < Real.sin θ
    · exact Or.inl (mul_pos hr hsin)
    · refine Or.inr (mul_ne_zero hr.ne' fun hcos ↦ ?_)
      have h1 := Real.cos_sq_add_sin_sq θ
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
      have hsin0 : Real.sin θ = 0 := le_antisymm (not_lt.mp hsin) hsin_nn
      rw [hcos, hsin0] at h1; norm_num at h1
  have hrad : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
    have h1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [h1, Real.sqrt_sq hr.le]
  have hhalf : 1 + Real.sin θ = 2 * Real.cos (θ / 2 - Real.pi / 4) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2 - Real.pi / 4)
    rw [show 2 * (θ / 2 - Real.pi / 4) = θ - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two] at h1
    linarith
  have hcos_nn : 0 ≤ Real.cos (θ / 2 - Real.pi / 4) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> linarith [hθ.1, hθ.2]
  have hsqrt_num : Real.sqrt (r + r * Real.sin θ) =
      Real.sqrt 2 * Real.sqrt r * Real.cos (θ / 2 - Real.pi / 4) := by
    have h1 : r + r * Real.sin θ =
        (Real.sqrt 2 * Real.sqrt r * Real.cos (θ / 2 - Real.pi / 4)) ^ 2 := by
      calc r + r * Real.sin θ
        _ = 2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2 := by linear_combination r * hhalf
        _ = (Real.sqrt 2) ^ 2 * (Real.sqrt r) ^ 2 * Real.cos (θ / 2 - Real.pi / 4) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hr.le]
        _ = (Real.sqrt 2 * Real.sqrt r * Real.cos (θ / 2 - Real.pi / 4)) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have hexp_eq : -r - r * Real.sin θ = -2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2 := by
    linear_combination -r * hhalf
  rw [symmetricDensityExt, ite_eq_left hp, hrad, hsqrt_num, hexp_eq]
  congr 1
  rw [Real.sqrt_div (by norm_num), Real.sqrt_mul Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hr).ne']
  rw [Real.sq_sqrt hr.le]
  ring

/-- **Explicit Symmetric Origin Asymptotics (`main.tex`, lines 546--548)**:
in the symmetric benchmark $(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$ ($\alpha = \frac{1}{2}$,
$\delta_+ = \frac{3\pi}{4}$), the explicit origin constant is $C_0 = \sqrt{2 / \pi} > 0$,
`symmetricDensityExt` satisfies uniform convergence on $[0, \pi]$, and `symmetricDensity`
satisfies $\pi(r\cos\theta, r\sin\theta) \asymp \sin(\delta_+ - \alpha\theta) r^{-1/2}$ as
$r \to 0^+$ for all $\theta \in (0, \pi)$. -/
theorem symmetricDensity_origin_asymptotics :
    0 < Real.sqrt (2 / Real.pi) ∧
    SatisfiesLeadingObliqueLaplaceSystem (-1) 1
      (leadingOriginAsymptote (-1) 1 (Real.sqrt (2 / Real.pi))) ∧
    TendstoUniformlyOn
      (fun r θ ↦ r ^ (vwAlpha (-1) 1) * symmetricDensityExt (r * Real.cos θ, r * Real.sin θ))
      (fun θ ↦ Real.sqrt (2 / Real.pi) * Real.sin (deltaPos (-1) - vwAlpha (-1) 1 * θ))
      (𝓝[>] 0) (Icc 0 Real.pi) ∧
    (∀ θ ∈ Ioo 0 Real.pi,
      Tendsto (fun r : ℝ ↦
        symmetricDensity (r * Real.cos θ) (r * Real.sin θ) /
          (Real.sin (deltaPos (-1) - vwAlpha (-1) 1 * θ) * r ^ (-vwAlpha (-1) 1)))
        (𝓝[>] 0) (𝓝 (Real.sqrt (2 / Real.pi))) ∧
      ((fun r : ℝ ↦ symmetricDensity (r * Real.cos θ) (r * Real.sin θ)) =Θ[𝓝[>] 0]
        fun r : ℝ ↦ Real.sin (deltaPos (-1) - vwAlpha (-1) 1 * θ) * r ^ (-vwAlpha (-1) 1))) := by
  set C₀ : ℝ := Real.sqrt (2 / Real.pi)
  have hC₀_pos : 0 < C₀ := Real.sqrt_pos.mpr (div_pos zero_lt_two Real.pi_pos)
  have hlead := (satisfiesLeadingObliqueLaplaceSystem_leadingOriginAsymptote
    (by norm_num : (-1 : ℝ) < 1) C₀).1
  have htrig : ∀ θ : ℝ, Real.sin (deltaPos (-1) - vwAlpha (-1) 1 * θ) =
      Real.cos (θ / 2 - Real.pi / 4) := fun θ ↦ by
    have hd : deltaPos (-1) = 3 * Real.pi / 4 := by
      rw [deltaPos_def, Real.arctan_neg, Real.arctan_one]; ring
    rw [hd, symmetric_vwAlpha,
      show 3 * Real.pi / 4 - (1 / 2) * θ = Real.pi / 2 - (θ / 2 - Real.pi / 4) by ring,
      Real.sin_pi_div_two_sub]
  have hunif : TendstoUniformlyOn
      (fun r θ ↦ r ^ (vwAlpha (-1) 1) * symmetricDensityExt (r * Real.cos θ, r * Real.sin θ))
      (fun θ ↦ C₀ * Real.sin (deltaPos (-1) - vwAlpha (-1) 1 * θ))
      (𝓝[>] 0) (Icc 0 Real.pi) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine Metric.mem_nhdsWithin_iff.mpr ⟨ε / (2 * C₀ + 1), div_pos hε (by positivity),
      fun r ⟨hr_ball, (hr_pos : 0 < r)⟩ θ hθ ↦ ?_⟩
    have hr_lt : r < ε / (2 * C₀ + 1) := by
      simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_ball
    rw [symmetricDensityExt_polar hr_pos hθ, htrig θ, symmetric_vwAlpha, ← Real.sqrt_eq_rpow]
    have hsq_eq : Real.sqrt r * Real.sqrt (2 / (Real.pi * r)) = C₀ := by
      rw [← Real.sqrt_mul hr_pos.le,
        show r * (2 / (Real.pi * r)) = 2 / Real.pi by field_simp [Real.pi_ne_zero, hr_pos.ne']]
    set x : ℝ := 2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2
    have hx_nn : 0 ≤ x := by dsimp [x]; positivity
    have hx_le : x ≤ 2 * r := by
      dsimp [x]; nlinarith [Real.cos_sq_le_one (θ / 2 - Real.pi / 4)]
    have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_ge : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have habs_exp : |1 - Real.exp (-x)| ≤ 2 * r := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hdiff : C₀ * Real.cos (θ / 2 - Real.pi / 4) -
        Real.sqrt r * (Real.sqrt (2 / (Real.pi * r)) * Real.cos (θ / 2 - Real.pi / 4) *
          Real.exp (-x)) =
        C₀ * Real.cos (θ / 2 - Real.pi / 4) * (1 - Real.exp (-x)) := by
      calc C₀ * Real.cos (θ / 2 - Real.pi / 4) -
            Real.sqrt r * (Real.sqrt (2 / (Real.pi * r)) * Real.cos (θ / 2 - Real.pi / 4) *
              Real.exp (-x))
        _ = C₀ * Real.cos (θ / 2 - Real.pi / 4) -
              (Real.sqrt r * Real.sqrt (2 / (Real.pi * r))) * Real.cos (θ / 2 - Real.pi / 4) *
                Real.exp (-x) := by ring
        _ = C₀ * Real.cos (θ / 2 - Real.pi / 4) * (1 - Real.exp (-x)) := by rw [hsq_eq]; ring
    rw [Real.dist_eq,
      show -2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2 = -x by dsimp [x]; ring,
      hdiff, abs_mul, abs_mul, abs_of_pos hC₀_pos]
    have hcos_le : |Real.cos (θ / 2 - Real.pi / 4)| ≤ 1 := Real.abs_cos_le_one _
    have hprod_le : C₀ * |Real.cos (θ / 2 - Real.pi / 4)| * |1 - Real.exp (-x)| ≤ 2 * C₀ * r := by
      have h1 : C₀ * |Real.cos (θ / 2 - Real.pi / 4)| ≤ C₀ := by nlinarith
      nlinarith [abs_nonneg (1 - Real.exp (-x))]
    have hlt_eps : (2 * C₀ + 1) * r < ε := (lt_div_iff₀' (by positivity)).mp hr_lt
    linarith
  refine ⟨hC₀_pos, hlead, hunif, fun θ hθ ↦ ?_⟩
  have hθ_Icc : θ ∈ Icc 0 Real.pi := ⟨hθ.1.le, hθ.2.le⟩
  set sθ : ℝ := Real.sin (deltaPos (-1) - vwAlpha (-1) 1 * θ)
  have hsθ_pos : 0 < sθ := sin_origin_profile_pos (by norm_num) hθ_Icc
  have hpt := (hunif.tendsto_at hθ_Icc).div_const sθ
  rw [mul_div_cancel_right₀ C₀ hsθ_pos.ne'] at hpt
  have hdiv : Tendsto (fun r : ℝ ↦
      symmetricDensity (r * Real.cos θ) (r * Real.sin θ) / (sθ * r ^ (-vwAlpha (-1) 1)))
      (𝓝[>] 0) (𝓝 C₀) := by
    refine hpt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hext_eq : symmetricDensityExt (r * Real.cos θ, r * Real.sin θ) =
        symmetricDensity (r * Real.cos θ) (r * Real.sin θ) := by
      rw [symmetricDensityExt_polar hr hθ_Icc, symmetricDensity_polar hr hθ]
    rw [hext_eq, Real.rpow_neg hr.le]
    have hr_ne : r ^ (vwAlpha (-1) 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    field_simp [hsθ_pos.ne', hr_ne]
  have hg_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < sθ * r ^ (-vwAlpha (-1) 1) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_pos hsθ_pos (Real.rpow_pos_of_pos hr _)
  exact ⟨hdiv, isTheta_of_tendsto_div_pos hC₀_pos hg_pos hdiv⟩

end SymmetricOriginCheck

end Papers.arxiv_2604_27951
