/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02198.ErgodicDichotomy
public import Papers.arxiv_2608_02198.SubTopEigenvalue
public import Papers.arxiv_2608_02198.TopEigenvalueDirichlet
public import Papers.arxiv_2608_02198.TopEigenvalueExplosive

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Erratum Counterexample and Joint Non-Vacuity Witnesses (`arXiv:2608.02198`)

This module establishes:

1. **Proposition 3.4(a) boundary-regularity counterexample**:
   `not_exists_radial_C2_closed_of_open_strict_bound` shows that the literal open-interval
   hypothesis $-\frac{p-1}{(p r)^{p/(p-1)}} < f(r)$ for $r \in (0, R)$ in Proposition 3.4(a)
   (`BirGalIsh2026v14.tex:1913-1929`) does **not** guarantee a radial
   $C^2(\overline{B_R})$ solution when $f(R) = -\frac{p-1}{(p R)^{p/(p-1)}}$ (repaired in
   `Papers.arxiv_2608_02198.RadialExistence` by proving both the sharp
   $C^2(B_R) \cap C^1(\overline{B_R})$ theorem on $(0, R)$ and the $C^2(\overline{B_R})$ theorem
   on $(0, R]$).
2. **Joint non-vacuity witnesses**: explicit concrete instantiations of the headline theorems
   (Theorem 1.1, Proposition 1.2, Proposition 4.3, Theorem 5.7, Propositions 5.12, 5.14, 5.15,
   5.16, and Corollary 5.18) on non-degenerate Euclidean balls $B_1(0) \subseteq \mathbb{R}^2$,
   verifying that all standing hypotheses hold simultaneously on genuine domains.

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`),
Proposition 3.4 (lines 1913–1929) and joint instantiations of Theorems 1.1,
5.7, Propositions 1.2, 4.3, 5.12, 5.14, 5.15, 5.16, and Corollary 5.18.

## Axioms

Standard Lean axioms only.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped Gradient NNReal

namespace Papers.arxiv_2608_02198

private lemma radialGamma_strict_gt_min {p r z : ℝ} (hp : 1 < p) (hr : 0 < r)
    (hz : z ≠ radialGammaArgmin p r) :
    radialGammaMin p r < radialGamma p r z := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpr : 0 < p * r := mul_pos hp0 hr
  have hz0_pos : 0 < radialGammaArgmin p r := by
    rw [radialGammaArgmin_def]; positivity
  by_cases hz_le : z ≤ 0
  · have hmin_neg : radialGammaMin p r < 0 := by
      rw [radialGammaMin_def]
      exact div_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hpr _)
    have hval_nn : 0 ≤ radialGamma p r z := by
      rw [radialGamma_def]
      have h1 : 0 ≤ -z / r := div_nonneg (neg_nonneg.mpr hz_le) hr.le
      have h2 : 0 ≤ |z| ^ p := Real.rpow_nonneg (abs_nonneg z) p
      linarith
    linarith
  · push Not at hz_le
    set z₀ := radialGammaArgmin p r
    have hpow_z₀ : p * z₀ ^ (p - 1) = r⁻¹ := by
      have hz₀_eq : z₀ = (p * r) ^ (-(1 / (p - 1))) := by
        rw [show z₀ = radialGammaArgmin p r from rfl, radialGammaArgmin_def, one_div,
          Real.inv_rpow hpr.le, ← Real.rpow_neg hpr.le]
      rw [hz₀_eq, ← Real.rpow_mul hpr.le,
        show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne'],
        Real.rpow_neg_one, mul_inv, mul_inv_cancel_left₀ hp0.ne']
    let g : ℝ → ℝ := fun t ↦ -(t / r) + t ^ p
    have hg_deriv : ∀ t > 0, HasDerivAt g (-(1 / r) + p * t ^ (p - 1)) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun x ↦ -(x / r)) (-(1 / r)) t :=
        ((hasDerivAt_id t).div_const r).neg
      have h2 : HasDerivAt (fun x ↦ x ^ p) (p * t ^ (p - 1)) t := by
        simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
      exact h1.add h2
    have hg_val : ∀ t > 0, g t = radialGamma p r t := fun t ht ↦ by
      simp [g, radialGamma_def, abs_of_pos ht, neg_div]
    rw [← hg_val z hz_le, ← radialGamma_argmin hp hr, ← hg_val z₀ hz0_pos]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hcont : ContinuousOn g (Icc z z₀) := fun t ht ↦
        (hg_deriv t (lt_of_lt_of_le hz_le ht.1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (Ioo z z₀) := fun t ht ↦
        (hg_deriv t (lt_trans hz_le ht.1)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hderiv_eq⟩ := exists_deriv_eq_slope g hlt hcont hdiff
      have hc_pos : 0 < c := lt_trans hz_le hc.1
      have hdc : deriv g c = -(1 / r) + p * c ^ (p - 1) := (hg_deriv c hc_pos).deriv
      have hpow_lt : c ^ (p - 1) < z₀ ^ (p - 1) :=
        Real.rpow_lt_rpow hc_pos.le hc.2 hp1
      have hdc_neg : deriv g c < 0 := by
        rw [hdc, one_div]
        have : p * c ^ (p - 1) < p * z₀ ^ (p - 1) := mul_lt_mul_of_pos_left hpow_lt hp0
        linarith
      rw [hderiv_eq, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hdc_neg
      linarith
    · have hcont : ContinuousOn g (Icc z₀ z) := fun t ht ↦
        (hg_deriv t (lt_of_lt_of_le hz0_pos ht.1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (Ioo z₀ z) := fun t ht ↦
        (hg_deriv t (lt_trans hz0_pos ht.1)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hderiv_eq⟩ := exists_deriv_eq_slope g hgt hcont hdiff
      have hc_pos : 0 < c := lt_trans hz0_pos hc.1
      have hdc : deriv g c = -(1 / r) + p * c ^ (p - 1) := (hg_deriv c hc_pos).deriv
      have hpow_gt : z₀ ^ (p - 1) < c ^ (p - 1) :=
        Real.rpow_lt_rpow hz0_pos.le hc.1 hp1
      have hdc_pos : 0 < deriv g c := by
        rw [hdc, one_div]
        have : p * z₀ ^ (p - 1) < p * c ^ (p - 1) := mul_lt_mul_of_pos_left hpow_gt hp0
        linarith
      rw [hderiv_eq, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hdc_pos
      linarith

/-- **Erratum counterexample to Proposition 3.4(a)** (`BirGalIsh2026v14.tex:1913-1929`):
for every $N \ge 3$, intermediate index $0 < i < N - 1$ (1-indexed $1 < i < N$), $p > 1$,
and $R > 0$, the constant forcing
$f(r) = -\frac{p - 1}{(p R)^{p/(p-1)}}$ belongs to $C^1([0, R])$ and satisfies the stated
open-interval strict bound $-\frac{p - 1}{(p r)^{p/(p-1)}} < f(r)$ for all $r \in (0, R)$,
yet there is **no** radial solution $u \in C^2(\overline{B_R})$ of
$-\lambda_i(D^2 u) + |Du|^p = f(|x|)$ in $B_R$. -/
theorem not_exists_radial_C2_closed_of_open_strict_bound {N : ℕ} (hN : 3 ≤ N)
    {i : Fin N} (hi0 : 0 < i.1) (hiN : i.1 + 1 < N) {p R : ℝ} (hp : 1 < p) (hR : 0 < R) :
    ContDiffOn ℝ 1 (fun _ : ℝ ↦ radialGammaMin p R) (Icc 0 R) ∧
    (∀ r ∈ Ioo 0 R, radialGammaMin p r < radialGammaMin p R) ∧
    ¬ ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
        IsRadialOn 0 (closedBall 0 R) u ∧
        ContDiffOn ℝ 2 u (closedBall 0 R) ∧
        ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
          eigOp i p 0 (fun _ ↦ radialGammaMin p R) x (u x) (∇ u x)
            (TauCeti.hessianOperator u x) = 0 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  refine ⟨contDiffOn_const, ?_, ?_⟩
  · intro r hr
    rw [radialGammaMin_def, radialGammaMin_def]
    have hpow_lt : (p * r) ^ (p / (p - 1)) < (p * R) ^ (p / (p - 1)) :=
      Real.rpow_lt_rpow (mul_pos hp0 hr.1).le (mul_lt_mul_of_pos_left hr.2 hp0)
        (div_pos hp0 hp1)
    have hdiv_lt : (p - 1) / (p * R) ^ (p / (p - 1)) < (p - 1) / (p * r) ^ (p / (p - 1)) :=
      div_lt_div_of_pos_left hp1 (Real.rpow_pos_of_pos (mul_pos hp0 hr.1) _) hpow_lt
    rw [neg_div, neg_div]
    linarith
  · rintro ⟨u, hrad, hcd2, hpde⟩
    have hN0 : 0 < N := by omega
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN0⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let U : ℝ → ℝ := fun t ↦ u (t • e₀)
    have hmaps : MapsTo (fun t : ℝ ↦ t • e₀) (Icc 0 R) (closedBall 0 R) := fun t ht ↦ by
      simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he₀, mul_one,
        abs_of_nonneg ht.1]
      exact ht.2
    have hU_cd2 : ContDiffOn ℝ 2 U (Icc 0 R) :=
      hcd2.comp (contDiff_id.smul contDiff_const).contDiffOn hmaps
    obtain ⟨U₀, hU₀⟩ := isRadialOn_iff.mp hrad
    have hrad_eq : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R, u x = U ‖x - 0‖ := by
      intro x hx
      have hnx_mem : ‖x - 0‖ • e₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R :=
        hmaps ⟨norm_nonneg _, by simpa [mem_closedBall, dist_eq_norm] using hx⟩
      rw [hU₀ x hx]
      dsimp only [U]
      rw [hU₀ _ hnx_mem]
      simp [norm_smul, he₀]
    let s : ℝ → ℝ := derivWithin U (Icc 0 R)
    have hs_cd1 : ContDiffOn ℝ 1 s (Icc 0 R) :=
      hU_cd2.derivWithin (uniqueDiffOn_Icc hR) (by norm_num)
    have hs_eq_open : ∀ t ∈ Ioo 0 R, s t = deriv U t := fun t ht ↦
      derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
    have hode : ∀ t ∈ Ioo 0 R, radialGamma p t (s t) = radialGammaMin p R := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      set x : EuclideanSpace ℝ (Fin N) := t • e₀
      have hx_ne : x ≠ 0 := by
        intro h0
        have := congr_arg norm h0
        simp [x, norm_smul, he₀, abs_of_pos ht_pos] at this
        linarith
      have hx_norm : ‖x - 0‖ = t := by simp [x, norm_smul, he₀, abs_of_pos ht_pos]
      have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R := by
        rw [mem_ball_zero_iff]
        have hx_n : ‖x‖ = t := by simpa [sub_zero] using hx_norm
        rw [hx_n]; exact ht.2
      have hu_ev : u =ᶠ[𝓝 x] (fun z ↦ U ‖z - 0‖) := Filter.mem_of_superset
        (isOpen_ball.mem_nhds hx_ball) fun z hz ↦ hrad_eq z (ball_subset_closedBall hz)
      have hU_at : ContDiffAt ℝ 2 U ‖x - 0‖ := by
        rw [hx_norm]
        exact hU_cd2.contDiffAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
      have hgrad_u : ‖∇ u x‖ = |s t| := by
        have hgr_eq : ∇ u x = ∇ (fun z ↦ U ‖z - 0‖) x := by
          simp only [gradient, hu_ev.fderiv_eq]
        rw [hgr_eq, Viscosity.gradient_radial hx_ne (hU_at.differentiableAt (by norm_num)),
          norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx_ne)), hx_norm,
          hs_eq_open t ht]
      have hhess_u : eigVal i (TauCeti.hessianOperator u x) = s t / t := by
        have hhe_eq : TauCeti.hessianOperator u x =
            TauCeti.hessianOperator (fun z ↦ U ‖z - 0‖) x := by
          rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
          have hgr_ev : (fun z ↦ ∇ u z) =ᶠ[𝓝 x] (fun z ↦ ∇ (fun w ↦ U ‖w - 0‖) z) :=
            (hu_ev.fderiv (𝕜 := ℝ)).mono fun z hz ↦ by simp only [gradient, hz]
          exact hgr_ev.fderiv_eq (𝕜 := ℝ)
        rw [hhe_eq, eigVal_def, Viscosity.hessianOperator_radial hx_ne hU_at,
          Viscosity.orderedEig_rankOne finrank_euclideanSpace_fin (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx_ne))]),
          hx_norm, hs_eq_open t ht]
        split_ifs with h1 h2 h3
        · omega
        · rfl
        · omega
        · rfl
      have hpde_x := hpde x hx_ball
      simp only [eigOp_apply, zero_mul, add_zero, hhess_u, hgrad_u] at hpde_x
      rw [radialGamma_def, neg_div]
      linarith
    have hR_mem : R ∈ Icc (0 : ℝ) R := ⟨hR.le, le_rfl⟩
    have hR_lim : Tendsto (fun t ↦ radialGamma p t (s t)) (𝓝[Ioo 0 R] R)
        (𝓝 (radialGamma p R (s R))) := by
      have hs_c : ContinuousWithinAt s (Ioo 0 R) R :=
        (hs_cd1.continuousOn R hR_mem).mono Ioo_subset_Icc_self
      have h1 : Tendsto (fun t : ℝ ↦ -(s t / t)) (𝓝[Ioo 0 R] R) (𝓝 (-(s R / R))) :=
        (hs_c.div continuousWithinAt_id hR.ne').neg
      have h2 : Tendsto (fun t : ℝ ↦ |s t| ^ p) (𝓝[Ioo 0 R] R) (𝓝 (|s R| ^ p)) :=
        (Continuous.continuousAt (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le)).tendsto.comp
          hs_c
      simpa only [radialGamma_def, neg_div] using h1.add h2
    have hne_bot : (𝓝[Ioo 0 R] R).NeBot := by
      rw [nhdsWithin_neBot]
      intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      refine ⟨R - min (ε / 2) (R / 2), hball ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq]
        have hmin_pos : 0 < min (ε / 2) (R / 2) := lt_min (half_pos hε) (half_pos hR)
        have hmin_lt : min (ε / 2) (R / 2) < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        rw [abs_of_neg (by linarith)]
        linarith
      · exact ⟨by linarith [min_le_right (ε / 2) (R / 2)],
          by linarith [lt_min (half_pos hε) (half_pos hR)]⟩
    have hode_R : radialGamma p R (s R) = radialGammaMin p R :=
      tendsto_nhds_unique hR_lim (tendsto_const_nhds.congr'
        (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hode t ht).symm))
    have hsR_eq : s R = radialGammaArgmin p R := by
      by_contra hne
      linarith [radialGamma_strict_gt_min hp hR hne]
    have hsR_pos : 0 < s R := by
      rw [hsR_eq, radialGammaArgmin_def]; positivity
    have hs_pos_ev : ∀ᶠ t in 𝓝[Icc 0 R] R, 0 < s t :=
      (hs_cd1.continuousOn R hR_mem).eventually (Ioi_mem_nhds hsR_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hs_pos_ev
    set a := R - min (δ / 2) (R / 2)
    have ha_pos : 0 < a := by
      have : min (δ / 2) (R / 2) ≤ R / 2 := min_le_right _ _
      linarith
    have ha_lt_R : a < R := by
      have : 0 < min (δ / 2) (R / 2) := lt_min (half_pos hδ_pos) (half_pos hR)
      linarith
    have hIoc_sub : Ioc a R ⊆ Icc 0 R := fun t ht ↦ ⟨(lt_trans ha_pos ht.1).le, ht.2⟩
    have hs_pos_Ioc : ∀ t ∈ Ioc a R, 0 < s t := fun t ht ↦ by
      refine hδ ⟨?_, hIoc_sub ht⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      have : min (δ / 2) (R / 2) ≤ δ / 2 := min_le_left _ _
      linarith [ht.1]
    let G : ℝ → ℝ := fun t ↦ -(s t / t) + (s t) ^ p
    have hG_const : ∀ t ∈ Ioc a R, G t = radialGammaMin p R := fun t ht ↦ by
      have hst_pos : 0 < s t := hs_pos_Ioc t ht
      have hG_eq : G t = radialGamma p t (s t) := by
        simp [G, radialGamma_def, abs_of_pos hst_pos, neg_div]
      rw [hG_eq]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hode_R
      · exact hode t ⟨lt_trans ha_pos ht.1, hlt⟩
    have hG_deriv_zero : HasDerivWithinAt G 0 (Ioc a R) R :=
      (hasDerivWithinAt_const R (Ioc a R) (radialGammaMin p R)).congr hG_const
        (hG_const R ⟨ha_lt_R, le_rfl⟩)
    have hs_diff : DifferentiableWithinAt ℝ s (Icc 0 R) R :=
      hs_cd1.differentiableOn one_ne_zero R hR_mem
    set s' : ℝ := derivWithin s (Icc 0 R) R
    have hs' : HasDerivWithinAt s s' (Ioc a R) R := hs_diff.hasDerivWithinAt.mono hIoc_sub
    have hG_deriv_calc : HasDerivWithinAt G
        (-((s' * R - s R * 1) / R ^ 2) + p * (s R) ^ (p - 1) * s') (Ioc a R) R := by
      have h1 : HasDerivWithinAt (fun t ↦ -(s t / t))
          (-((s' * R - s R * 1) / R ^ 2)) (Ioc a R) R :=
        (hs'.div (hasDerivWithinAt_id R (Ioc a R)) hR.ne').neg
      have h2 : HasDerivWithinAt (fun t ↦ (s t) ^ p) (p * (s R) ^ (p - 1) * s') (Ioc a R) R := by
        have hrpow : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * (s R) ^ (p - 1)) (s R) := by
          simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl hsR_pos.ne')
        exact hrpow.comp_hasDerivWithinAt R hs'
      exact h1.add h2
    have huniq : UniqueDiffWithinAt ℝ (Ioc a R) R :=
      (uniqueDiffOn_Ioc a R) R ⟨ha_lt_R, le_rfl⟩
    have hderiv_eq : -((s' * R - s R * 1) / R ^ 2) + p * (s R) ^ (p - 1) * s' = 0 :=
      huniq.eq_deriv _ hG_deriv_calc hG_deriv_zero
    have hpow_R : p * (s R) ^ (p - 1) = R⁻¹ := by
      have hpr : 0 < p * R := mul_pos hp0 hR
      have hsR_pow : s R = (p * R) ^ (-(1 / (p - 1))) := by
        rw [hsR_eq, radialGammaArgmin_def, one_div, Real.inv_rpow hpr.le, ← Real.rpow_neg hpr.le]
      rw [hsR_pow, ← Real.rpow_mul hpr.le,
        show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne'],
        Real.rpow_neg_one, mul_inv, mul_inv_cancel_left₀ hp0.ne']
    rw [hpow_R] at hderiv_eq
    have hcancel : s R / R ^ 2 = 0 := by
      have hR_ne : R ≠ 0 := hR.ne'
      field_simp [hR_ne] at hderiv_eq ⊢
      linarith
    have hpos : 0 < s R / R ^ 2 := div_pos hsR_pos (sq_pos_of_pos hR)
    linarith

/-! ### Joint non-vacuity witnesses on the unit ball $B_1(0) \subseteq \mathbb{R}^2$ -/

private lemma isConnected_ball_fin2 :
    IsConnected (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩

/-- Joint non-vacuity witness for Theorem 1.1 (`no_blowUp_subsolution_subtop`) on
$B_1(0) \subseteq \mathbb{R}^2$ with $i = 0$ ($\lambda_1$), $p = 2$, $C = 0$, at the boundary
point $e_0 \in \partial B_1(0)$. -/
theorem witness_no_blowUp_subsolution_subtop :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single ⟨0, by decide⟩ 1
    IsOpen Ω ∧ x₀ ∈ frontier Ω ∧ HasInteriorSphereAt Ω x₀ ∧
    ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      UpperSemicontinuousOn u Ω →
      Viscosity.IsSubsolutionOn Ω (eigOp ⟨0, by decide⟩ 2 0 (fun _ ↦ 0)) u →
      ¬ Filter.Tendsto u (𝓝[Ω] x₀) Filter.atTop := by
  have hN : 0 < 2 := by decide
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single ⟨0, hN⟩ 1
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀_fr : x₀ ∈ frontier Ω := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm]
    exact hx₀_norm
  have hsph : HasInteriorSphereAt Ω x₀ := by
    rw [hasInteriorSphereAt_iff]
    exact ⟨hx₀_fr, 0, 1, zero_lt_one, subset_rfl, by rw [mem_sphere_zero_iff_norm]; exact hx₀_norm⟩
  refine ⟨isOpen_ball, hx₀_fr, hsph, fun u hu_usc hu_sub hblow ↦
    no_blowUp_subsolution_subtop (i := (⟨0, hN⟩ : Fin 2)) (by simp)
      (by norm_num : (1 : ℝ) < 2) (C := 0) isOpen_ball hsph ⟨u, hu_usc, hu_sub, hblow⟩⟩

/-- Joint non-vacuity witness for Proposition 1.2 (`dirichlet_ball_const_neg_equiv`) on
$B_1(0) \subseteq \mathbb{R}^2$ with $i = 0$ ($\lambda_1$), $p = 2$: a Dirichlet solution exists
at the critical threshold $C = 1/4$ and does not exist for $C = 1$. -/
theorem witness_dirichlet_ball_const_neg_equiv :
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDirichletSolution (ball 0 1) ⟨0, by decide⟩ 2 0 (fun _ ↦ -(1 / 4 : ℝ)) u) ∧
    (¬ ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDirichletSolution (ball 0 1) ⟨0, by decide⟩ 2 0 (fun _ ↦ -(1 : ℝ)) u) := by
  have hN : 0 < 2 := by decide
  have hi : (⟨0, hN⟩ : Fin 2).1 + 1 < 2 := by simp
  have hp : (1 : ℝ) < 2 := by norm_num
  constructor
  · have hEq := (dirichlet_ball_const_neg_equiv (N := 2) hN hi hp
      (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one (γ := 1) zero_lt_one).2.1
    rw [hEq, subTopBallThreshold_def]
    have hpow : (1 / 4 : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) = 1 / 2 := by
      have hhalf : ((2 : ℝ) - 1) / (2 : ℝ) = (1 / 2 : ℝ) := by norm_num
      rw [hhalf, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]
    have hnum : ((2 : ℝ) - 1) ^ (((2 : ℝ) - 1) / (2 : ℝ)) = 1 := by norm_num
    rw [hpow, hnum]
    norm_num
  · intro hex
    have hEq := (dirichlet_ball_const_neg_equiv (N := 2) hN hi hp
      zero_lt_one zero_lt_one (γ := 1) zero_lt_one).2.1
    have hle := hEq.mp hex
    rw [subTopBallThreshold_def] at hle
    norm_num at hle

/-- Joint non-vacuity witness for Theorem 5.7 (`exists_ergodic_pair`, `unique_ergodic_const`,
`ergodic_const_eq_ergodicThreshold`) on $B_1(0) \subseteq \mathbb{R}^2$ with $p = 2$ and
$f \equiv 0$. -/
theorem witness_exists_ergodic_pair_and_threshold :
    ∃ (C : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsBlowUpSolution (ball 0 1) ⟨1, by decide⟩ 2 0 (fun _ ↦ C) v ∧
      C = ergodicThreshold (⟨1, by decide⟩ : Fin 2) 2
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ 0) ∧
      ∀ (C' : ℝ) (v' : EuclideanSpace ℝ (Fin 2) → ℝ),
        IsBlowUpSolution (ball 0 1) ⟨1, by decide⟩ 2 0 (fun _ ↦ C') v' → C' = C := by
  have hN : 0 < 2 := by decide
  have hΩ : EllipticPDE.IsC2Domain hN (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    EllipticPDE.isC2Domain_ball hN 0 zero_lt_one
  have hp : (2 : ℝ) ∈ Ioc 1 2 := ⟨by norm_num, le_rfl⟩
  have hf_lip : ∀ K ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, IsCompact K →
      ∃ L : ℝ≥0, LipschitzOnWith L (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) K :=
    fun _ _ _ ↦ ⟨0, LipschitzWith.const (0 : ℝ) |>.lipschitzOnWith⟩
  have hf_bdd : ∃ Bf : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |(0 : ℝ)| ≤ Bf :=
    ⟨0, fun _ _ ↦ by simp⟩
  obtain ⟨C, v, hv⟩ := exists_ergodic_pair hN hΩ isConnected_ball_fin2 hp hf_lip hf_bdd
  have hC_eq := ergodic_const_eq_ergodicThreshold (f := fun _ ↦ (0 : ℝ))
    hN hΩ isConnected_ball_fin2 hp hf_lip hf_bdd hv
  refine ⟨C, v, by simpa using hv, hC_eq, fun C' v' hv' ↦
    unique_ergodic_const (f := fun _ ↦ (0 : ℝ)) hN hΩ hp continuousOn_const hf_bdd
      (by simpa using hv') hv⟩

/-- Joint non-vacuity witness for Propositions 5.12, 5.14, and 5.15
(`existsUnique_dirichlet_lambdaN_damped`, `existsUnique_blowUp_lambdaN_damped`) on
$B_1(0) \subseteq \mathbb{R}^2$ with $p = 2$, $\gamma = 1$, $f \equiv 0$, $L = 0$. -/
theorem witness_existsUnique_dirichlet_and_blowUp_lambdaN :
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDirichletSolution (ball 0 1) ⟨1, by decide⟩ 2 1 (fun _ ↦ 0) u ∧
      ∀ v, IsDirichletSolution (ball 0 1) ⟨1, by decide⟩ 2 1 (fun _ ↦ 0) v →
        ∀ x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1), v x = u x) ∧
    (∃ U : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsBlowUpSolution (ball 0 1) ⟨1, by decide⟩ 2 1 (fun _ ↦ 0) U ∧
      ∀ V, IsBlowUpSolution (ball 0 1) ⟨1, by decide⟩ 2 1 (fun _ ↦ 0) V →
        ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, V x = U x) := by
  have hN : 0 < 2 := by decide
  have hΩ : EllipticPDE.IsC2Domain hN (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    EllipticPDE.isC2Domain_ball hN 0 zero_lt_one
  have hp : (2 : ℝ) ∈ Ioc 1 2 := ⟨by norm_num, le_rfl⟩
  have hf_bdd : ∃ Bf : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |(0 : ℝ)| ≤ Bf :=
    ⟨0, fun _ _ ↦ by simp⟩
  have hf_lo : BddBelow ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) '' ball 0 1) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hf_lim : Tendsto
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (0 : ℝ) * (Metric.infDist x (frontier (ball 0 1))) ^ ((2 : ℝ) / ((2 : ℝ) - 1)))
      (boundaryFilter (ball 0 1)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  exact ⟨existsUnique_dirichlet_lambdaN_damped hN hΩ hp zero_lt_one continuousOn_const hf_bdd,
    existsUnique_blowUp_lambdaN_damped hN hΩ hp zero_lt_one le_rfl continuousOn_const hf_lo hf_lim⟩

/-- Joint non-vacuity witness for Propositions 4.3, 5.16, and Corollary 5.18
(`existsUnique_dirichlet_subtop_uniformConvex`, `existsUnique_dirichlet_lambdaN_uniformConvex`,
`exists_dirichlet_lambdaN_zero_uniformConvex`) on $B_1(0) \subseteq \mathbb{R}^2$ with $p = 2$
and $f \equiv 0$. -/
theorem witness_uniformConvex_dirichlet :
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDirichletSolution (ball 0 1) ⟨0, by decide⟩ 2 1 (fun _ ↦ 0) u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDirichletSolution (ball 0 1) ⟨1, by decide⟩ 2 0 (fun _ ↦ 0) u) := by
  have hN : 0 < 2 := by decide
  have hi : (⟨0, hN⟩ : Fin 2).1 + 1 < 2 := by simp
  have hΩ_eq : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      ⋂ y ∈ ({(0 : EuclideanSpace ℝ (Fin 2))} : Set _), ball y 1 := by simp
  obtain ⟨_, _, _, _, _, _, _, hsub⟩ :=
    existsUnique_dirichlet_subtop_uniformConvex (N := 2) hN hi
      isOpen_ball isBounded_ball (by norm_num : (1 : ℝ) < 2) continuousOn_const
      le_rfl le_rfl (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
      (singleton_nonempty 0) zero_lt_one hΩ_eq (fun h ↦ (lt_irrefl _ h).elim)
  obtain ⟨u₁, hu₁, _⟩ := hsub 1 zero_lt_one
  have hu₂ := exists_dirichlet_lambdaN_zero_uniformConvex (N := 2) hN isOpen_ball isBounded_ball
    ⟨0, mem_ball_self zero_lt_one⟩ (by norm_num : (1 : ℝ) < 2) continuousOn_const
    le_rfl le_rfl (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
    (singleton_nonempty 0) zero_lt_one hΩ_eq (fun h ↦ (lt_irrefl _ h).elim)
  exact ⟨⟨u₁, hu₁⟩, hu₂⟩

end Papers.arxiv_2608_02198

end
