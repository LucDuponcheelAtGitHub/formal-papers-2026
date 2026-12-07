module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.SlemrodEnergy
public import Papers.arxiv_2609_29891.OneComponent

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Theorem 3.10: Slemrod's One-Component Long-Time Convergence Theorem

This module proves Theorem 3.10 (`longtimeSlemrod`, `theorems/longtimeSlemrod.tex` in
`arXiv:2609.29891v2`) for unique global mild solutions of the one-component Becker--Döring
equations under standard Lean axioms:

1. **Ball--Carr refined maximum-principle tail bound (`ballCarr_tail_bound`,
   `ocMass_eq_of_tendsto_lt_zs`)**: when the asymptotic equilibrium fugacity satisfies $z_* < z_s$,
   choosing $z_1 = (z_* + z_s) / 2 \in (z_*, z_s)$ and comparing $c_r(t)$ against the stationary
   profile $K z_1^r Q_r$ above a Slemrod threshold $R_0 \ge 2$ via $C^1$ smoothing of
   $x \mapsto x_+$ and dyadic boundary averaging ($N \to \infty$) yields
   $\sum_{r \ge R_0} r (c_r(t) - K z_1^r Q_r)_+ \le \sum_{r \ge R_0} r (c_r(T_0) - K z_1^r Q_r)_+$,
   so mass cannot escape to infinity and $\mathrm{ocMass}(\bar{c}^{z_*}) = \mathrm{ocMass}(c^0)$.
2. **Theorem 3.10 (`longtimeSlemrod`)**: combines the zero-mass reduction, the full-trajectory
   convergence `exists_tendsto_ocEquil_of_unique` (`SlemrodEnergy.lean`), and the subcritical vs.
   critical fugacity identification to deduce
   $c_i(t) \to (\mathrm{ocLimitFugacity}\,Q\,z_s\,(\mathrm{ocMass}\,c^0))^i Q_i$ for all
   $i \ge 1$.
3. **Concrete non-vacuity (`bounded_unique_global_mild_solution`,
   `constBD_longtimeSlemrod_witness`)**: proves uniqueness of global mild solutions via iterated
   integral bounds for bounded positive rates ($0 < a_r, b_r \le M$) and instantiates
   `longtimeSlemrod` unconditionally on $a_r \equiv 1$ with `normKelvinQ zs` and pure-monomer
   initial state `ocMonomerInit ρ`.

## Source correspondence

* Theorem 3.10 (`longtimeSlemrod`): `MainTheorem.tex` lines 73–74,
  `theorems/longtimeSlemrod.tex`, and `Introduction.tex` lines 26–37 (`arXiv:2609.29891v2`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal Interval
open Filter Topology Set MeasureTheory

namespace Papers.arxiv_2609_29891

/-! ### Smooth Positive Part and One-Component Mild Right-Derivatives -/

private noncomputable def posSmooth (δ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ δ then x ^ 2 / (2 * δ) else x - δ / 2

private noncomputable def posSmoothDeriv (δ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ δ then x / δ else 1

private lemma posSmooth_nonneg {δ x : ℝ} (hδ : 0 < δ) : 0 ≤ posSmooth δ x := by
  dsimp only [posSmooth]; split_ifs with h1 h2
  · exact le_rfl
  · exact div_nonneg (sq_nonneg x) (mul_nonneg zero_le_two hδ.le)
  · linarith [not_le.mp h1, not_le.mp h2]

private lemma posSmoothDeriv_nonneg {δ x : ℝ} (hδ : 0 < δ) : 0 ≤ posSmoothDeriv δ x := by
  dsimp only [posSmoothDeriv]; split_ifs with h1 h2
  exacts [le_rfl, div_nonneg (lt_of_not_ge h1).le hδ.le, zero_le_one]

private lemma posSmoothDeriv_le_one {δ x : ℝ} (hδ : 0 < δ) : posSmoothDeriv δ x ≤ 1 := by
  dsimp only [posSmoothDeriv]; split_ifs with h1 h2
  exacts [zero_le_one, (div_le_one hδ).mpr h2, le_rfl]

private lemma posSmooth_eq_zero_of_nonpos {δ x : ℝ} (hx : x ≤ 0) : posSmooth δ x = 0 := by
  simp [posSmooth, hx]

private lemma posSmoothDeriv_eq_zero_of_nonpos {δ x : ℝ} (hx : x ≤ 0) :
    posSmoothDeriv δ x = 0 := by
  simp [posSmoothDeriv, hx]

private lemma posSmooth_eq_quad {δ x : ℝ} (hx0 : 0 ≤ x) (hxδ : x ≤ δ) :
    posSmooth δ x = x ^ 2 / (2 * δ) := by
  rcases hx0.eq_or_lt with rfl | hxp
  · simp [posSmooth]
  · rw [posSmooth, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hxp),
      ite_eq_left_iff.mpr fun h ↦ absurd hxδ h]

private lemma posSmooth_eq_lin {δ x : ℝ} (hδ : 0 < δ) (hxδ : δ ≤ x) :
    posSmooth δ x = x - δ / 2 := by
  rcases hxδ.eq_or_lt with rfl | hxg
  · rw [posSmooth, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hδ),
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; field_simp [hδ.ne']; ring
  · rw [posSmooth, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hδ.trans hxg)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hxg)]

private lemma abs_posSmooth_sub_max {δ x : ℝ} (hδ : 0 < δ) :
    |posSmooth δ x - max x 0| ≤ δ / 2 := by
  dsimp only [posSmooth]; split_ifs with h1 h2
  · rw [max_eq_right h1, sub_zero, abs_zero]; exact (half_pos hδ).le
  · rw [max_eq_left (lt_of_not_ge h1).le, abs_le, div_sub' (by positivity),
      div_le_div_iff₀ (by positivity) zero_lt_two, ← neg_div,
      div_le_div_iff₀ zero_lt_two (by positivity)]
    exact ⟨by nlinarith [sq_nonneg (x - δ)], by nlinarith [sq_nonneg (x - δ), h2]⟩
  · rw [max_eq_left (lt_of_not_ge h1).le, show x - δ / 2 - x = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ)]

private lemma continuous_posSmooth {δ : ℝ} (hδ : 0 < δ) : Continuous (posSmooth δ) := by
  have h1 : ContinuousOn (posSmooth δ) (Iic 0) :=
    continuousOn_const.congr fun _ hx ↦ posSmooth_eq_zero_of_nonpos hx
  have h2 : ContinuousOn (posSmooth δ) (Icc 0 δ) :=
    ((continuous_pow 2).div_const (2 * δ)).continuousOn.congr fun _ hx ↦ posSmooth_eq_quad hx.1 hx.2
  have h3 : ContinuousOn (posSmooth δ) (Ici δ) :=
    (continuous_id.sub continuous_const).continuousOn.congr fun _ hx ↦ posSmooth_eq_lin hδ hx
  have hu1 : Iic 0 ∪ Icc 0 δ = Iic δ := by
    ext x; simp only [mem_union, mem_Iic, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun hx ↦ hx.trans hδ.le) (fun hx ↦ hx.2),
      fun hx ↦ (le_total x 0).imp id (fun h0 ↦ ⟨h0, hx⟩)⟩
  have h123 := (hu1 ▸ h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed
    h3 isClosed_Iic isClosed_Ici
  rwa [Iic_union_Ici, continuousOn_univ] at h123

private lemma hasDerivAt_posSmooth {δ x : ℝ} (hδ : 0 < δ) :
    HasDerivAt (posSmooth δ) (posSmoothDeriv δ x) x := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 y := fun y ↦ hasDerivAt_const y 0
  have h2 : ∀ y : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * δ)) (y / δ) y := fun y ↦ by
    have hd := (hasDerivAt_pow 2 y).div_const (2 * δ)
    convert hd using 1; push_cast; field_simp [hδ.ne']
  have h3 : ∀ y : ℝ, HasDerivAt (fun u : ℝ ↦ u - δ / 2) 1 y :=
    fun y ↦ (hasDerivAt_id y).sub_const (δ / 2)
  rcases lt_trichotomy x 0 with hlt0 | rfl | hgt0
  · rw [posSmoothDeriv_eq_zero_of_nonpos hlt0.le]
    refine (h1 x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt0] with y hy; exact posSmooth_eq_zero_of_nonpos hy.le
  · rw [posSmoothDeriv_eq_zero_of_nonpos le_rfl]
    have hdL : HasDerivWithinAt (posSmooth δ) 0 (Iic 0) 0 :=
      (h1 0).hasDerivWithinAt.congr (fun _ hy ↦ posSmooth_eq_zero_of_nonpos hy)
        (posSmooth_eq_zero_of_nonpos le_rfl)
    have hdR_sub : HasDerivWithinAt (posSmooth δ) 0 (Icc 0 δ) 0 := by
      have h20 := (h2 0).hasDerivWithinAt (s := Icc 0 δ); rw [zero_div] at h20
      exact h20.congr (fun _ hy ↦ posSmooth_eq_quad hy.1 hy.2) (posSmooth_eq_quad le_rfl hδ.le)
    have hd_uni := hdL.union (hdR_sub.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hδ))
    rw [Iic_union_Ici] at hd_uni; exact hd_uni.hasDerivAt univ_mem
  · rcases lt_trichotomy x δ with hltδ | hxd | hgtδ
    · have hdx : posSmoothDeriv δ x = x / δ := by
        rw [posSmoothDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt0),
          ite_eq_left_iff.mpr fun h ↦ absurd hltδ.le h]
      rw [hdx]; refine (h2 x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioo.mem_nhds ⟨hgt0, hltδ⟩ : Ioo 0 δ ∈ nhds x)] with y hy
      exact posSmooth_eq_quad hy.1.le hy.2.le
    · have hdx : posSmoothDeriv δ x = 1 := by
        rw [posSmoothDeriv, hxd, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hδ),
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, div_self hδ.ne']
      rw [hdx]
      have hdL_sub : HasDerivWithinAt (posSmooth δ) 1 (Icc 0 δ) x := by
        have h2d := (h2 x).hasDerivWithinAt (s := Icc 0 δ)
        have hx1 : x / δ = 1 := by rw [hxd, div_self hδ.ne']
        rw [hx1] at h2d
        exact h2d.congr (fun _ hy ↦ posSmooth_eq_quad hy.1 hy.2)
          (posSmooth_eq_quad (hxd ▸ hδ.le) hxd.le)
      have hdL : HasDerivWithinAt (posSmooth δ) 1 (Iic x) x :=
        hdL_sub.mono_of_mem_nhdsWithin (by rw [hxd]; exact Icc_mem_nhdsLE hδ)
      have hdR := ((h3 x).hasDerivWithinAt (s := Ici x)).congr
        (fun _ hy ↦ posSmooth_eq_lin hδ (hxd ▸ hy)) (posSmooth_eq_lin hδ hxd.ge)
      have hd_uni := hdL.union hdR
      rw [Iic_union_Ici] at hd_uni; exact hd_uni.hasDerivAt univ_mem
    · have hdx : posSmoothDeriv δ x = 1 := by
        rw [posSmoothDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hδ.trans hgtδ)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgtδ)]
      rw [hdx]; refine (h3 x).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgtδ] with y hy; exact posSmooth_eq_lin hδ hy.le

private lemma hasDerivWithinAt_ocMild {a b c0 : ℕ → ℝ} {c : ℝ → ℕ → ℝ}
    (hSol : OcIsGlobalMildSolution a b c0 c) {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ c τ r)
      (-(ocFlux a b (c t) r - ocFlux a b (c t) (r - 1))) (Ici t) t := by
  let g (τ : ℝ) : ℝ := ocFlux a b (c τ) r - ocFlux a b (c τ) (r - 1)
  have hcont_c : ∀ k ≥ 1, ContinuousOn (fun τ ↦ c τ k) (Ici 0) := fun k hk ↦ by
    have hc := hSol.2.2.2.2.1 k hk; rwa [timeDom_top] at hc
  have hcont_g : ContinuousOn g (Ici 0) := by
    have hfl : ∀ k ≥ 1, ContinuousOn (fun τ ↦ ocFlux a b (c τ) k) (Ici 0) := fun k hk ↦
      ((continuousOn_const.mul (hcont_c 1 le_rfl)).mul (hcont_c k hk)).sub
        (continuousOn_const.mul (hcont_c (k + 1) (by omega)))
    exact (hfl r (by omega)).sub (hfl (r - 1) (by omega))
  have hInt : IntervalIntegrable g volume 0 t :=
    (hcont_g.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hIoi_sub : Ioi t ⊆ Ici (0 : ℝ) := fun _ hx ↦ ht.trans hx.le
  have hmeas : StronglyMeasurableAtFilter g (𝓝[>] t) volume :=
    (hcont_g.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici t).filter_mono
      (nhdsWithin_mono t hIoi_sub)
  have hca : ContinuousWithinAt g (Ioi t) t :=
    (hcont_g t ht).mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin hIoi_sub)
  have hFTC : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) (Ici t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hInt hmeas hca
  have heq : ∀ τ ∈ Ici t, c τ r = c0 r - ∫ s in (0 : ℝ)..τ, g s := fun τ hτ ↦
    (hSol.2.2.2.2.2.2 τ (mem_timeDom_iff.mpr ⟨ht.trans hτ, ENNReal.ofReal_lt_top⟩)).2 r hr
  simpa only [zero_sub] using
    ((hasDerivWithinAt_const t (Ici t) (c0 r)).sub hFTC).congr heq (heq t self_mem_Ici)

/-! ### Ball--Carr Comparison Principle and Subcritical Mass Conservation -/

private lemma ballCarr_deriv_sum_bound {a b d c : ℕ → ℝ} {z₁ C ρ δ : ℝ} {R₀ N : ℕ}
    (hR₀ : 2 ≤ R₀) (hN : R₀ + 2 ≤ N) (hδ : 0 < δ) (hz₁ : 0 < z₁) (hC0 : 0 ≤ C)
    (ha_nn : ∀ r ≥ 1, 0 ≤ a r) (hb_nn : ∀ r ≥ 1, 0 ≤ b r)
    (hSub : ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ))
    (hd_nn : ∀ r ≥ 1, 0 ≤ d r) (hflux_d : ∀ r ≥ 1, a r * z₁ * d r = b (r + 1) * d (r + 1))
    (hSlem : ∀ r ≥ R₀, a r * z₁ ≤ b r) (hc1_nn : 0 ≤ c 1) (hc1_le : c 1 ≤ z₁)
    (hc1_bd : c 1 ≤ ρ) (hwR : c R₀ - d R₀ ≤ 0) :
    ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * posSmoothDeriv δ (c r - d r) *
        (ocFlux a b c (r - 1) - ocFlux a b c r) ≤
      (N : ℝ) * (2 * C * max ρ 1 * ((N + 1 : ℕ) : ℝ) ^ 2) * δ +
        (N : ℝ) * b (N + 1) * max (c (N + 1) - d (N + 1)) 0 := by
  let w (r : ℕ) : ℝ := c r - d r
  let s (r : ℕ) : ℝ := posSmoothDeriv δ (w r)
  have hs0 : ∀ r, 0 ≤ s r := fun _ ↦ posSmoothDeriv_nonneg hδ
  have hs1 : ∀ r, s r ≤ 1 := fun _ ↦ posSmoothDeriv_le_one hδ
  have hsR : s R₀ = 0 := posSmoothDeriv_eq_zero_of_nonpos hwR
  have hflux_id : ∀ r ≥ R₀, ocFlux a b c (r - 1) - ocFlux a b c r =
      (a (r - 1) * c 1 * w (r - 1) - (b r + a r * c 1) * w r + b (r + 1) * w (r + 1)) +
        (c 1 - z₁) * (a (r - 1) * d (r - 1) - a r * d r) := fun r hr ↦ by
    have h1 := hflux_d (r - 1) (by omega); have h2 := hflux_d r (by omega)
    rw [show r - 1 + 1 = r by omega] at h1
    simp only [ocFlux_apply, show r - 1 + 1 = r by omega, w]; linarith
  have herr_le : ∀ r ∈ Finset.Icc R₀ N, (r : ℝ) * s r *
      ((c 1 - z₁) * (a (r - 1) * d (r - 1) - a r * d r)) ≤ 0 := fun r hr ↦ by
    have hr_ge := (Finset.mem_Icc.mp hr).1
    have h1 := hflux_d (r - 1) (by omega); rw [show r - 1 + 1 = r by omega] at h1
    have hmul : z₁ * (a r * d r) ≤ z₁ * (a (r - 1) * d (r - 1)) := by
      have h2 := mul_le_mul_of_nonneg_right (hSlem r hr_ge) (hd_nn r (by omega)); linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (hs0 r))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc1_le)
        (sub_nonneg.mpr (le_of_mul_le_mul_left hmul hz₁)))
  have hsplit_sum : ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * s r *
      (ocFlux a b c (r - 1) - ocFlux a b c r) ≤
      ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * s r *
        (a (r - 1) * c 1 * w (r - 1) - (b r + a r * c 1) * w r + b (r + 1) * w (r + 1)) :=
    Finset.sum_le_sum fun r hr ↦ by
      rw [hflux_id r (Finset.mem_Icc.mp hr).1, mul_add]; linarith [herr_le r hr]
  have hsum_eq :
      (∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * s r *
          (a (r - 1) * c 1 * w (r - 1) - (b r + a r * c 1) * w r + b (r + 1) * w (r + 1))) =
        ((R₀ + 1 : ℕ) : ℝ) * s (R₀ + 1) * a R₀ * c 1 * w R₀ +
        (∑ k ∈ Finset.Icc (R₀ + 1) (N - 1),
          (((k - 1 : ℕ) : ℝ) * s (k - 1) * b k - (k : ℝ) * s k * (b k + a k * c 1) +
            ((k + 1 : ℕ) : ℝ) * s (k + 1) * a k * c 1) * w k) +
        (((N - 1 : ℕ) : ℝ) * s (N - 1) * b N - (N : ℝ) * s N * (b N + a N * c 1)) * w N +
        (N : ℝ) * s N * b (N + 1) * w (N + 1) := by
    have hA : ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * s r * (a (r - 1) * c 1 * w (r - 1)) =
        ((R₀ + 1 : ℕ) : ℝ) * s (R₀ + 1) * a R₀ * c 1 * w R₀ +
          ∑ k ∈ Finset.Icc (R₀ + 1) (N - 1), ((k + 1 : ℕ) : ℝ) * s (k + 1) * a k * c 1 * w k := by
      rw [show Finset.Icc R₀ N = insert R₀ (Finset.Icc (R₀ + 1) N) from by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), hsR, mul_zero, zero_mul, zero_add]
      have hbij : ∑ r ∈ Finset.Icc (R₀ + 1) N, (r : ℝ) * s r * (a (r - 1) * c 1 * w (r - 1)) =
          ∑ k ∈ Finset.Icc R₀ (N - 1), ((k + 1 : ℕ) : ℝ) * s (k + 1) * a k * c 1 * w k :=
        Finset.sum_bij (fun r _ ↦ r - 1)
          (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega))
          (fun _ h1 _ h2 h ↦ by
            have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega)
          (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega),
            by omega⟩)
          fun r hr ↦ by
            have := (Finset.mem_Icc.mp hr).1; rw [show r - 1 + 1 = r by omega]; ring
      rw [hbij, show Finset.Icc R₀ (N - 1) = insert R₀ (Finset.Icc (R₀ + 1) (N - 1)) from by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hB : ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * s r * ((b r + a r * c 1) * w r) =
        (∑ k ∈ Finset.Icc (R₀ + 1) (N - 1), (k : ℝ) * s k * (b k + a k * c 1) * w k) +
          (N : ℝ) * s N * (b N + a N * c 1) * w N := by
      rw [show Finset.Icc R₀ N = insert R₀ (insert N (Finset.Icc (R₀ + 1) (N - 1))) from by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        hsR, mul_zero, zero_mul, zero_add,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
    have hC : ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * s r * (b (r + 1) * w (r + 1)) =
        (∑ k ∈ Finset.Icc (R₀ + 1) (N - 1), ((k - 1 : ℕ) : ℝ) * s (k - 1) * b k * w k) +
          ((N - 1 : ℕ) : ℝ) * s (N - 1) * b N * w N +
          (N : ℝ) * s N * b (N + 1) * w (N + 1) := by
      rw [show Finset.Icc R₀ N = insert N (Finset.Icc R₀ (N - 1)) from by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      have hbij : ∑ r ∈ Finset.Icc R₀ (N - 1), (r : ℝ) * s r * (b (r + 1) * w (r + 1)) =
          ∑ k ∈ Finset.Icc (R₀ + 1) N, ((k - 1 : ℕ) : ℝ) * s (k - 1) * b k * w k :=
        Finset.sum_bij (fun r _ ↦ r + 1)
          (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega))
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega),
            by have := (Finset.mem_Icc.mp hk).1; omega⟩)
          fun r _ ↦ by rw [show r + 1 - 1 = r by omega]; ring
      rw [hbij, show Finset.Icc (R₀ + 1) N = insert N (Finset.Icc (R₀ + 1) (N - 1)) from by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    rw [show (∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * s r *
          (a (r - 1) * c 1 * w (r - 1) - (b r + a r * c 1) * w r + b (r + 1) * w (r + 1))) =
        (∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * s r * (a (r - 1) * c 1 * w (r - 1))) -
        (∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * s r * ((b r + a r * c 1) * w r)) +
        ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * s r * (b (r + 1) * w (r + 1)) by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib], hA, hB, hC]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  have hR0_term : ((R₀ + 1 : ℕ) : ℝ) * s (R₀ + 1) * a R₀ * c 1 * w R₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hs0 _)) (ha_nn R₀ (by omega))) hc1_nn) hwR
  have hs_le_one : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ N + 1 →
      ((k - 1 : ℕ) : ℝ) * s (k - 1) * b k + ((k + 1 : ℕ) : ℝ) * s (k + 1) * a k * c 1 ≤
        2 * C * max ρ 1 * ((N + 1 : ℕ) : ℝ) ^ 2 := fun k hk1 hkN ↦ by
    have hk_le : (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ N + 1)
    have hm1 : ((k - 1 : ℕ) : ℝ) * s (k - 1) ≤ ((N + 1 : ℕ) : ℝ) :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (hs1 (k - 1))).trans
        (by exact_mod_cast (by omega : k - 1 ≤ N + 1))
    have hm2 : ((k + 1 : ℕ) : ℝ) * s (k + 1) ≤ ((N + 1 : ℕ) : ℝ) :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (hs1 (k + 1))).trans (by exact_mod_cast hkN)
    have h1 := mul_le_mul hm1 ((hSub k hk1).2.trans (mul_le_mul_of_nonneg_left hk_le hC0))
      (hb_nn k hk1) (Nat.cast_nonneg _)
    have h2 := mul_le_mul (mul_le_mul hm2 ((hSub k hk1).1.trans
      (mul_le_mul_of_nonneg_left hk_le hC0)) (ha_nn k hk1) (Nat.cast_nonneg _))
      (hc1_bd.trans (le_max_left ρ 1)) hc1_nn (by positivity)
    have h1' : ((N + 1 : ℕ) : ℝ) * (C * ((N + 1 : ℕ) : ℝ)) ≤
        ((N + 1 : ℕ) : ℝ) * (C * ((N + 1 : ℕ) : ℝ)) * max ρ 1 :=
      le_mul_of_one_le_right (by positivity) (le_max_right ρ 1)
    linarith
  have hmid_le : ∀ k ∈ Finset.Icc (R₀ + 1) (N - 1),
      (((k - 1 : ℕ) : ℝ) * s (k - 1) * b k - (k : ℝ) * s k * (b k + a k * c 1) +
        ((k + 1 : ℕ) : ℝ) * s (k + 1) * a k * c 1) * w k ≤
        (2 * C * max ρ 1 * ((N + 1 : ℕ) : ℝ) ^ 2) * δ := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk; have hk1 : 1 ≤ k := by omega
    let Ck : ℝ := ((k - 1 : ℕ) : ℝ) * s (k - 1) * b k - (k : ℝ) * s k * (b k + a k * c 1) +
      ((k + 1 : ℕ) : ℝ) * s (k + 1) * a k * c 1
    have hac_le_b := (mul_le_mul_of_nonneg_left hc1_le (ha_nn k hk1)).trans (hSlem k (by omega))
    rcases le_or_gt (w k) 0 with hwn | hwp
    · have hsk : s k = 0 := posSmoothDeriv_eq_zero_of_nonpos hwn
      have hCk_nn : 0 ≤ Ck := by
        dsimp only [Ck]; rw [hsk]; simp only [mul_zero, zero_mul, sub_zero]
        exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hs0 _)) (hb_nn k hk1))
          (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hs0 _)) (ha_nn k hk1)) hc1_nn)
      exact (mul_nonpos_of_nonneg_of_nonpos hCk_nn hwn).trans (by positivity)
    · rcases le_or_gt (w k) δ with hwδ | hwg
      · have h3 : 0 ≤ (k : ℝ) * s k * (b k + a k * c 1) := mul_nonneg (mul_nonneg
          (Nat.cast_nonneg _) (hs0 k)) (add_nonneg (hb_nn k hk1)
          (mul_nonneg (ha_nn k hk1) hc1_nn))
        have hCk_le : Ck ≤ 2 * C * max ρ 1 * ((N + 1 : ℕ) : ℝ) ^ 2 := by
          dsimp only [Ck]; linarith [hs_le_one k hk1 (by omega)]
        exact (mul_le_mul hCk_le hwδ hwp.le (by positivity)).trans_eq (by ring)
      · have hsk : s k = 1 := by
          dsimp only [s]; rw [posSmoothDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h
            (not_le.mpr (hδ.trans hwg)), ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hwg)]
        have hCk_np : Ck ≤ 0 := by
          have hCk_eq : Ck = ((k - 1 : ℕ) : ℝ) * (s (k - 1) - 1) * b k +
              ((k + 1 : ℕ) : ℝ) * (s (k + 1) - 1) * (a k * c 1) + (a k * c 1 - b k) := by
            dsimp only [Ck]; rw [hsk]
            rw [show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub hk1, Nat.cast_one],
              show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]; ring
          have ht1 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
            (Nat.cast_nonneg (k - 1)) (sub_nonpos.mpr (hs1 (k - 1)))) (hb_nn k hk1)
          have ht2 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
            (Nat.cast_nonneg (k + 1)) (sub_nonpos.mpr (hs1 (k + 1))))
            (mul_nonneg (ha_nn k hk1) hc1_nn)
          rw [hCk_eq]; linarith
        exact (mul_nonpos_of_nonpos_of_nonneg hCk_np (hδ.trans hwg).le).trans (by positivity)
  have hN_le : (((N - 1 : ℕ) : ℝ) * s (N - 1) * b N - (N : ℝ) * s N * (b N + a N * c 1)) * w N ≤
      (2 * C * max ρ 1 * ((N + 1 : ℕ) : ℝ) ^ 2) * δ := by
    have hN1 : 1 ≤ N := by omega
    let CN : ℝ := ((N - 1 : ℕ) : ℝ) * s (N - 1) * b N - (N : ℝ) * s N * (b N + a N * c 1)
    rcases le_or_gt (w N) 0 with hwn | hwp
    · have hsN : s N = 0 := posSmoothDeriv_eq_zero_of_nonpos hwn
      have hCN_nn : 0 ≤ CN := by
        dsimp only [CN]; rw [hsN]; simp only [mul_zero, zero_mul, sub_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hs0 _)) (hb_nn N hN1)
      exact (mul_nonpos_of_nonneg_of_nonpos hCN_nn hwn).trans (by positivity)
    · rcases le_or_gt (w N) δ with hwδ | hwg
      · have h3 : 0 ≤ (N : ℝ) * s N * (b N + a N * c 1) := mul_nonneg (mul_nonneg
          (Nat.cast_nonneg _) (hs0 N)) (add_nonneg (hb_nn N hN1)
          (mul_nonneg (ha_nn N hN1) hc1_nn))
        have h4 : 0 ≤ ((N + 1 : ℕ) : ℝ) * s (N + 1) * a N * c 1 := mul_nonneg (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (hs0 _)) (ha_nn N hN1)) hc1_nn
        have hCN_le : CN ≤ 2 * C * max ρ 1 * ((N + 1 : ℕ) : ℝ) ^ 2 := by
          dsimp only [CN]; linarith [hs_le_one N hN1 le_rfl]
        exact (mul_le_mul hCN_le hwδ hwp.le (by positivity)).trans_eq (by ring)
      · have hsN : s N = 1 := by
          dsimp only [s]; rw [posSmoothDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h
            (not_le.mpr (hδ.trans hwg)), ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hwg)]
        have hCN_np : CN ≤ 0 := by
          have hNm : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one]
          have ht1 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
            (sub_nonneg.mpr (by exact_mod_cast hN1 : (1 : ℝ) ≤ N))
            (sub_nonpos.mpr (hs1 (N - 1)))) (hb_nn N hN1)
          have ht2 := hb_nn N hN1
          have ht3 := mul_nonneg (Nat.cast_nonneg N) (mul_nonneg (ha_nn N hN1) hc1_nn)
          dsimp only [CN]; rw [hsN, hNm]; linarith
        exact (mul_nonpos_of_nonpos_of_nonneg hCN_np (hδ.trans hwg).le).trans (by positivity)
  have htop_le : (N : ℝ) * s N * b (N + 1) * w (N + 1) ≤
      (N : ℝ) * b (N + 1) * max (w (N + 1)) 0 := by
    have hsw : s N * w (N + 1) ≤ max (w (N + 1)) 0 := by
      rcases le_or_gt (w (N + 1)) 0 with hwn | hwp
      · rw [max_eq_right hwn]; exact mul_nonpos_of_nonneg_of_nonpos (hs0 N) hwn
      · rw [max_eq_left hwp.le]; exact mul_le_of_le_one_left hwp.le (hs1 N)
    exact (mul_le_mul_of_nonneg_left hsw (mul_nonneg (Nat.cast_nonneg _)
      (hb_nn (N + 1) (by omega)))).trans_eq' (by ring) |>.trans_eq (by ring)
  have hmid_sum : ∑ k ∈ Finset.Icc (R₀ + 1) (N - 1),
      (((k - 1 : ℕ) : ℝ) * s (k - 1) * b k - (k : ℝ) * s k * (b k + a k * c 1) +
        ((k + 1 : ℕ) : ℝ) * s (k + 1) * a k * c 1) * w k ≤
      ((N - 1 : ℕ) : ℝ) * ((2 * C * max ρ 1 * ((N + 1 : ℕ) : ℝ) ^ 2) * δ) := by
    refine (Finset.sum_le_sum hmid_le).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : N - 1 + 1 - (R₀ + 1) ≤ N - 1)) (by positivity)
  have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : N - 1 + 1 = N)
  exact (hsplit_sum.trans_eq hsum_eq).trans <|
    (add_le_add (add_le_add (add_le_add hR0_term hmid_sum) hN_le) htop_le).trans_eq <| by
      rw [← hN_cast]; ring

private lemma ballCarr_tail_bound {a b Q c0 : ℕ → ℝ} {c : ℝ → ℕ → ℝ}
    (hPos : ∀ r ≥ 1, 0 < a r ∧ 0 < b r)
    (hSub : ∃ C : ℝ, ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ))
    (hDB : OcSatisfiesDetailedBalance a b Q) (hSol : OcIsGlobalMildSolution a b c0 c)
    {z₁ K T₀ : ℝ} (hz₁ : 0 < z₁) (hK : 0 ≤ K) (hT₀ : 0 ≤ T₀) {R₀ : ℕ} (hR₀ : 2 ≤ R₀)
    (hSlem : ∀ r ≥ R₀, a r * z₁ ≤ b r) (hc1 : ∀ t ≥ T₀, c t 1 ≤ z₁)
    (hR_bd : ∀ t ≥ T₀, c t R₀ ≤ K * ocEquil Q z₁ R₀) (hdX : OcInXPlus (ocEquil Q z₁)) :
    ∀ t ≥ T₀,
      ∑' r : {r : OcOmega // R₀ ≤ r.1},
        (r.1.1 : ℝ) * max (c t r.1.1 - K * ocEquil Q z₁ r.1.1) 0 ≤
      ∑' r : {r : OcOmega // R₀ ≤ r.1},
        (r.1.1 : ℝ) * max (c T₀ r.1.1 - K * ocEquil Q z₁ r.1.1) 0 := by
  obtain ⟨C, hC⟩ := hSub
  have hC0 : 0 ≤ C := by
    have h1 := (hPos 1 le_rfl).1; have h2 := (hC 1 le_rfl).1
    rw [Nat.cast_one, mul_one] at h2; linarith
  have hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b (r + 1) :=
    fun r hr ↦ ⟨(hPos r hr).1.le, (hPos (r + 1) (by omega)).2.le⟩
  set ρ := ocMass c0; have hρ0 : 0 ≤ ρ := ocMass_nonneg hSol.ocInXPlus_init
  set d := fun r ↦ K * ocEquil Q z₁ r; let w (τ : ℝ) (r : ℕ) : ℝ := c τ r - d r
  have hsum_w : ∀ t ≥ 0, Summable fun r : {r : OcOmega // R₀ ≤ r.1} ↦
      (r.1.1 : ℝ) * max (w t r.1.1) 0 := fun t ht ↦ by
    have hXt := hSol.2.1 t (mem_timeDom_iff.mpr ⟨ht, ENNReal.ofReal_lt_top⟩)
    exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
      (fun r ↦ mul_le_mul_of_nonneg_left (max_le (by linarith [mul_nonneg hK (hdX.nonneg r.1.2)])
        (hXt.nonneg r.1.2)) (Nat.cast_nonneg _)) (hXt.summable.comp_injective Subtype.val_injective)
  intro t ht; rcases ht.eq_or_lt with rfl | ht_gt; · exact le_rfl
  have hwR : ∀ τ ≥ T₀, w τ R₀ ≤ 0 := fun τ hτ ↦ sub_nonpos.mpr (hR_bd τ hτ)
  have hflux_d : ∀ r ≥ 1, a r * z₁ * d r = b (r + 1) * d (r + 1) := fun r hr ↦ by
    have hdb := hDB.2.2 r hr; have hQr1 := hDB.1 (r + 1) (by omega)
    dsimp only [d, ocEquil_apply]; rw [hdb, pow_succ]; field_simp [hQr1.ne']
  have hcont_c : ∀ k ≥ 1, ContinuousOn (fun τ ↦ c τ k) (Icc T₀ t) := fun k hk ↦ by
    have hc := hSol.2.2.2.2.1 k hk; rw [timeDom_top] at hc; exact hc.mono fun τ hτ ↦ hT₀.trans hτ.1
  have hfin_ineq : ∀ (N : ℕ) (hN : R₀ + 2 ≤ N) (δ : ℝ) (hδ : 0 < δ),
      ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * posSmooth δ (w t r) ≤
        (∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * posSmooth δ (w T₀ r)) +
        (N : ℝ) * (2 * C * max ρ 1 * ((N + 1 : ℕ) : ℝ) ^ 2) * δ * (t - T₀) +
        ∫ τ in T₀..t, (N : ℝ) * b (N + 1) * max (w τ (N + 1)) 0 := fun N hN δ hδ ↦ by
    let F (τ : ℝ) : ℝ := ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * posSmooth δ (w τ r)
    let E₀ : ℝ := (N : ℝ) * (2 * C * max ρ 1 * ((N + 1 : ℕ) : ℝ) ^ 2) * δ
    let g_bd (τ : ℝ) : ℝ := (N : ℝ) * b (N + 1) * max (w τ (N + 1)) 0
    have hg_cont : ContinuousOn g_bd (Icc T₀ t) := continuousOn_const.mul
      ((continuous_id.max continuous_const).comp_continuousOn ((hcont_c (N + 1) (by omega)).sub
        continuousOn_const))
    let B (τ : ℝ) : ℝ := F T₀ + E₀ * (τ - T₀) + ∫ s in T₀..τ, g_bd s
    have hB_cont : ContinuousOn B (Icc T₀ t) :=
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).add
        (uIcc_of_le ht_gt.le ▸ intervalIntegral.continuousOn_primitive_interval'
          (hg_cont.intervalIntegrable_of_Icc ht_gt.le) Set.left_mem_uIcc)
    have hF_cont : ContinuousOn F (Icc T₀ t) := continuousOn_finsetSum _ fun r hr ↦
      continuousOn_const.mul ((continuous_posSmooth hδ).comp_continuousOn
        ((hcont_c r (by have := (Finset.mem_Icc.mp hr).1; omega)).sub continuousOn_const))
    have hB_deriv : ∀ τ ∈ Ico T₀ t, HasDerivWithinAt B (E₀ + g_bd τ) (Ici τ) τ := fun τ hτ ↦ by
      have h1 : HasDerivWithinAt (fun u ↦ F T₀ + E₀ * (u - T₀)) E₀ (Ici τ) τ := by
        have hd := (((hasDerivAt_id τ).sub_const T₀).const_mul E₀).const_add (F T₀)
        simpa using hd.hasDerivWithinAt (s := Ici τ)
      have hsub : Icc T₀ t ∈ 𝓝[>] τ :=
        mem_of_superset (Ioo_mem_nhdsGT hτ.2) fun _ hx ↦ ⟨hτ.1.trans hx.1.le, hx.2.le⟩
      exact h1.add (intervalIntegral.integral_hasDerivWithinAt_right
        ((hg_cont.mono (Icc_subset_Icc_right hτ.2.le)).intervalIntegrable_of_Icc hτ.1)
        ((hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ).filter_mono
          (nhdsWithin_le_of_mem hsub)) ((hg_cont τ ⟨hτ.1, hτ.2.le⟩).mono_of_mem_nhdsWithin hsub))
    let D (τ : ℝ) : ℝ := ∑ r ∈ Finset.Icc R₀ N,
      (r : ℝ) * posSmoothDeriv δ (w τ r) * (ocFlux a b (c τ) (r - 1) - ocFlux a b (c τ) r)
    have hF_deriv : ∀ τ ∈ Ico T₀ t, HasDerivWithinAt F (D τ) (Ici τ) τ := fun τ hτ ↦
      HasDerivWithinAt.fun_sum fun r hr ↦ by
        have hw_d := (hasDerivWithinAt_ocMild hSol (hR₀.trans (Finset.mem_Icc.mp hr).1)
          (hT₀.trans hτ.1)).sub_const (d r)
        have hcomp := (hasDerivAt_posSmooth hδ (x := w τ r)).comp_hasDerivWithinAt τ hw_d
        exact (hcomp.const_mul (r : ℝ)).congr_deriv (by dsimp [D]; ring)
    have hD_le : ∀ τ ∈ Ico T₀ t, D τ ≤ E₀ + g_bd τ := fun τ hτ ↦ by
      have hdom : τ ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨hT₀.trans hτ.1, ENNReal.ofReal_lt_top⟩
      have hXτ := hSol.2.1 τ hdom
      exact ballCarr_deriv_sum_bound hR₀ hN hδ hz₁ hC0 (fun r hr ↦ (hPos r hr).1.le)
        (fun r hr ↦ (hPos r hr).2.le) hC (fun r hr ↦ mul_nonneg hK (hdX.nonneg hr)) hflux_d hSlem
        (hXτ.nonneg le_rfl) (hc1 τ hτ.1)
        ((monomer_le_ocMass hXτ).trans_eq (ocMass_eq_of_ocIsMildSolution hSol hRates hdom))
        (hwR τ hτ.1)
    have hle := image_le_of_deriv_right_le_deriv_boundary hF_cont hF_deriv (by simp [B])
      hB_cont hB_deriv hD_le ⟨ht_gt.le, le_rfl⟩
    dsimp only [F, B, E₀, g_bd] at hle; linarith
  have hfin_max : ∀ (N : ℕ) (hN : R₀ + 2 ≤ N),
      ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * max (w t r) 0 ≤
        (∑' r : {r : OcOmega // R₀ ≤ r.1}, (r.1.1 : ℝ) * max (w T₀ r.1.1) 0) +
          ∫ τ in T₀..t, (N : ℝ) * b (N + 1) * max (w τ (N + 1)) 0 := fun N hN ↦ by
    let δk (k : ℕ) : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
    have hδk : ∀ k, 0 < δk k := fun k ↦ by positivity
    have hδ_lim : Tendsto δk atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ by dsimp [δk]; push_cast; rfl
    have hsum_lim : ∀ τ : ℝ,
        Tendsto (fun k ↦ ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * posSmooth (δk k) (w τ r))
          atTop (nhds (∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * max (w τ r) 0)) := fun τ ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (hδ_lim.const_mul ((N : ℝ) * ((N + 1 : ℕ) : ℝ))).div_const 2)
      rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ (N : ℝ) * (δk k / 2)) fun r hr ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
          exact mul_le_mul (by exact_mod_cast (Finset.mem_Icc.mp hr).2)
            (abs_posSmooth_sub_max (hδk k)) (abs_nonneg _) (Nat.cast_nonneg N)).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        ← show ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * (δk k / 2)) =
          (N : ℝ) * ((N : ℝ) + 1) * δk k / 2 by push_cast; ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (N + 1) R₀) (by positivity)
    have hT₀_lim := ((hsum_lim T₀).add ((hδ_lim.const_mul
      ((N : ℝ) * (2 * C * max ρ 1 * ((N + 1 : ℕ) : ℝ) ^ 2))).mul_const (t - T₀))).add
      (tendsto_const_nhds (x := ∫ τ in T₀..t, (N : ℝ) * b (N + 1) * max (w τ (N + 1)) 0))
    rw [mul_zero, zero_mul, add_zero] at hT₀_lim
    have hle_fin := le_of_tendsto_of_tendsto (hsum_lim t) hT₀_lim
      (Eventually.of_forall fun k ↦ hfin_ineq N hN (δk k) (hδk k))
    have hsub_le : ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * max (w T₀ r) 0 ≤
        ∑' r : {r : OcOmega // R₀ ≤ r.1}, (r.1.1 : ℝ) * max (w T₀ r.1.1) 0 := by
      let S : Finset {r : OcOmega // R₀ ≤ r.1} := (Finset.Icc R₀ N).attach.map
        ⟨fun r ↦ ⟨⟨r.1, mem_OcOmega_iff.mpr (by have := (Finset.mem_Icc.mp r.2).1; omega)⟩,
          (Finset.mem_Icc.mp r.2).1⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h)⟩
      rw [show ∑ r ∈ Finset.Icc R₀ N, (r : ℝ) * max (w T₀ r) 0 =
          ∑ r ∈ S, (r.1.1 : ℝ) * max (w T₀ r.1.1) 0 by
        simp only [S, Finset.sum_map]
        exact (Finset.sum_attach (Finset.Icc R₀ N) fun r ↦ (r : ℝ) * max (w T₀ r) 0).symm]
      exact (hsum_w T₀ hT₀).sum_le_tsum S
        fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    linarith
  have hprefix_le : ∀ K : ℕ, R₀ + 2 ≤ K →
      ∑ r ∈ Finset.Icc R₀ K, (r : ℝ) * max (w t r) 0 ≤
        ∑' r : {r : OcOmega // R₀ ≤ r.1}, (r.1.1 : ℝ) * max (w T₀ r.1.1) 0 := fun K hK_ge ↦ by
    let tailAvg (M : ℕ) (τ : ℝ) : ℝ :=
      (∑ N ∈ Finset.Ico M (2 * M), (N : ℝ) * b (N + 1) * max (w τ (N + 1)) 0) / (M : ℝ)
    have hM_ineq : ∀ M ≥ K, ∑ r ∈ Finset.Icc R₀ K, (r : ℝ) * max (w t r) 0 ≤
        (∑' r : {r : OcOmega // R₀ ≤ r.1}, (r.1.1 : ℝ) * max (w T₀ r.1.1) 0) +
          ∫ τ in T₀..t, tailAvg M τ := fun M hMK ↦ by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hInt_N : ∀ N ∈ Finset.Ico M (2 * M),
          IntervalIntegrable (fun τ ↦ (N : ℝ) * b (N + 1) * max (w τ (N + 1)) 0) volume T₀ t :=
        fun N _ ↦ (continuousOn_const.mul ((continuous_id.max continuous_const).comp_continuousOn
          ((hcont_c (N + 1) (by omega)).sub continuousOn_const))).intervalIntegrable_of_Icc
            ht_gt.le
      have havg := Finset.sum_le_sum fun N (hNM : N ∈ Finset.Ico M (2 * M)) ↦
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (hMK.trans (Finset.mem_Ico.mp hNM).1))
          fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)).trans
          (hfin_max N (hK_ge.trans (hMK.trans (Finset.mem_Ico.mp hNM).1)))
      rw [Finset.sum_const, Nat.card_Ico, show 2 * M - M = M by omega, nsmul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, show 2 * M - M = M by omega,
        nsmul_eq_mul, ← intervalIntegral.integral_finsetSum hInt_N] at havg
      have hdiv := div_le_div_of_nonneg_right havg hM_pos.le
      rw [mul_div_cancel_left₀ _ hM_pos.ne', add_div, mul_div_cancel_left₀ _ hM_pos.ne'] at hdiv
      refine hdiv.trans_eq ?_; congr 1
      simp only [tailAvg, div_eq_mul_inv, intervalIntegral.integral_mul_const]
    have hsum_bd : ∀ (M : ℕ), 1 ≤ M → ∀ τ ∈ Ioc T₀ t,
        ∑ N ∈ Finset.Ico M (2 * M), (N : ℝ) * b (N + 1) * max (w τ (N + 1)) 0 ≤
          (2 * C * (M : ℝ)) * ∑ N ∈ Finset.Ico M (2 * M), ((N + 1 : ℕ) : ℝ) * c τ (N + 1) :=
      fun M _ τ hτ ↦ by
        have hXτ := hSol.2.1 τ (mem_timeDom_iff.mpr ⟨hT₀.trans hτ.1.le, ENNReal.ofReal_lt_top⟩)
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun N hNM ↦ ?_
        have hd_nn : 0 ≤ d (N + 1) := mul_nonneg hK (hdX.nonneg (by omega))
        have hw_le : max (w τ (N + 1)) 0 ≤ c τ (N + 1) :=
          max_le (sub_le_self _ hd_nn) (hXτ.nonneg (by omega))
        calc (N : ℝ) * b (N + 1) * max (w τ (N + 1)) 0
            ≤ (2 * (M : ℝ)) * (C * ((N + 1 : ℕ) : ℝ)) * c τ (N + 1) :=
              mul_le_mul (mul_le_mul (by exact_mod_cast (Finset.mem_Ico.mp hNM).2.le)
                (hC (N + 1) (by omega)).2 (hPos (N + 1) (by omega)).2.le (by positivity))
                hw_le (le_max_right _ _) (by positivity)
          _ = (2 * C * (M : ℝ)) * (((N + 1 : ℕ) : ℝ) * c τ (N + 1)) := by ring
    have htail_bd : ∀ M ≥ K, ∀ τ ∈ Ioc T₀ t, ‖tailAvg M τ‖ ≤ 2 * C * ρ := fun M hMK τ hτ ↦ by
      have hdom : τ ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨hT₀.trans hτ.1.le, ENNReal.ofReal_lt_top⟩
      have hXτ := hSol.2.1 τ hdom; have hmτ := ocMass_eq_of_ocIsMildSolution hSol hRates hdom
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun N _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPos (N + 1) (by omega)).2.le)
          (le_max_right _ _)) hM_pos.le)]
      have hmass_le : ∑ N ∈ Finset.Ico M (2 * M), ((N + 1 : ℕ) : ℝ) * c τ (N + 1) ≤ ρ := by
        let S : Finset OcOmega := (Finset.Ico M (2 * M)).attach.map
          ⟨fun N ↦ ⟨N.1 + 1, mem_OcOmega_iff.mpr (by omega)⟩,
           fun _ _ h ↦ Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))⟩
        rw [show ∑ N ∈ Finset.Ico M (2 * M), ((N + 1 : ℕ) : ℝ) * c τ (N + 1) =
            ∑ n ∈ S, (n.1 : ℝ) * c τ n.1 by
          simp only [S, Finset.sum_map]
          exact (Finset.sum_attach (Finset.Ico M (2 * M))
            fun N ↦ ((N + 1 : ℕ) : ℝ) * c τ (N + 1)).symm]
        change ∑ n ∈ S, (n.1 : ℝ) * c τ n.1 ≤ ocMass c0; rw [← hmτ, ocMass_def]
        exact hXτ.summable.sum_le_tsum S fun x _ ↦ mul_nonneg (Nat.cast_nonneg _) (hXτ.nonneg x.2)
      exact (div_le_div_of_nonneg_right ((hsum_bd M (by omega) τ hτ).trans
        (mul_le_mul_of_nonneg_left hmass_le (by positivity))) hM_pos.le).trans_eq
        (by field_simp [hM_pos.ne'])
    have htail_pt : ∀ τ ∈ Ioc T₀ t, Tendsto (fun M : ℕ ↦ tailAvg M τ) atTop (nhds 0) :=
      fun τ hτ ↦ by
        have hdom : τ ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨hT₀.trans hτ.1.le, ENNReal.ofReal_lt_top⟩
        have hXτ := hSol.2.1 τ hdom; have hmτ := ocMass_eq_of_ocIsMildSolution hSol hRates hdom
        let subN (n : ℕ) : Finset OcOmega :=
          (Finset.Icc 1 n).attach.map
            ⟨fun k : {x : ℕ // x ∈ Finset.Icc 1 n} ↦
              (⟨k.1, mem_OcOmega_iff.mpr (Finset.mem_Icc.mp k.2).1⟩ : OcOmega),
             fun _ _ h ↦ Subtype.ext (congrArg (fun x : OcOmega ↦ x.1) h)⟩
        have hsubN_eq : ∀ n : ℕ, ∑ r ∈ subN n, (r.1 : ℝ) * c τ r.1 =
            ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * c τ k := fun n ↦
          (Finset.sum_map _ _ _).trans
            (Finset.sum_attach (Finset.Icc 1 n) fun k ↦ (k : ℝ) * c τ k)
        have hsum_conv : Tendsto (fun n : ℕ ↦ ∑ r ∈ subN n, (r.1 : ℝ) * c τ r.1)
            atTop (nhds ρ) := by
          change Tendsto _ atTop (nhds (ocMass c0)); rw [← hmτ, ocMass_def]
          refine hXτ.summable.hasSum.comp <| tendsto_atTop_finset_of_monotone
            (fun _ _ hAB r hr ↦ by
              simp only [subN, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hr ⊢
              obtain ⟨k, hk, rfl⟩ := hr
              exact ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
                (Finset.mem_Icc.mp hk).2.trans hAB⟩, rfl⟩)
            fun r ↦ ⟨r.1, by
              simp only [subN, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨r.1, Finset.mem_Icc.mpr ⟨r.2, le_rfl⟩, Subtype.ext rfl⟩⟩
        have htail_conv : Tendsto (fun M : ℕ ↦ 2 * C * ((∑ r ∈ subN (2 * M), (r.1 : ℝ) * c τ r.1) -
            ∑ r ∈ subN M, (r.1 : ℝ) * c τ r.1)) atTop (nhds 0) := by
          simpa [sub_self] using ((hsum_conv.comp (tendsto_atTop_mono (fun M ↦ by omega :
            ∀ M : ℕ, M ≤ 2 * M) tendsto_id)).sub hsum_conv).const_mul (2 * C)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_conv
          (Eventually.of_forall fun M ↦ ?_) (eventually_atTop.mpr ⟨1, fun M hM1 ↦ ?_⟩)
        · rcases Nat.eq_zero_or_pos M with rfl | hMp; · simp [tailAvg]
          · exact div_nonneg (Finset.sum_nonneg fun N _ ↦ mul_nonneg (mul_nonneg
              (Nat.cast_nonneg _) (hPos (N + 1) (by omega)).2.le) (le_max_right _ _))
              (Nat.cast_nonneg M)
        · have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
          have hIco_eq : ∑ N ∈ Finset.Ico M (2 * M), ((N + 1 : ℕ) : ℝ) * c τ (N + 1) =
              (∑ r ∈ subN (2 * M), (r.1 : ℝ) * c τ r.1) - ∑ r ∈ subN M, (r.1 : ℝ) * c τ r.1 := by
            rw [hsubN_eq (2 * M), hsubN_eq M, show Finset.Icc 1 (2 * M) = Finset.Icc 1 M ∪
                Finset.Icc (M + 1) (2 * M) from by
              ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
              Finset.sum_union (Finset.disjoint_left.mpr fun k h1' h2' ↦ by
                simp only [Finset.mem_Icc] at h1' h2'; omega), add_sub_cancel_left]
            exact Finset.sum_bij (fun N _ ↦ N + 1)
              (fun N hN ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Ico.mp hN; omega))
              (fun _ _ _ _ h ↦ by omega)
              (fun k hk ↦ ⟨k - 1, Finset.mem_Ico.mpr (by have := Finset.mem_Icc.mp hk; omega),
                by have := (Finset.mem_Icc.mp hk).1; omega⟩) fun _ _ ↦ rfl
          exact (div_le_div_of_nonneg_right
            ((hsum_bd M hM1 τ hτ).trans_eq (congrArg _ hIco_eq)) hMp.le).trans_eq
            (by field_simp [hMp.ne'])
    have hint_lim : Tendsto (fun M : ℕ ↦ ∫ τ in T₀..t, tailAvg (M + K) τ) atTop (nhds 0) := by
      have hmeas : ∀ M : ℕ, AEStronglyMeasurable (tailAvg (M + K)) (volume.restrict (Ioc T₀ t)) :=
        fun M ↦ ((continuousOn_finsetSum (Finset.Ico (M + K) (2 * (M + K))) fun N _ ↦
          continuousOn_const.mul ((continuous_id.max continuous_const).comp_continuousOn
            ((hcont_c (N + 1) (by omega)).sub continuousOn_const))).div_const _).mono
          Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc
      simpa only [integral_zero, intervalIntegral.integral_of_le ht_gt.le] using
        tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc T₀ t))
          (F := fun M τ ↦ tailAvg (M + K) τ) (f := fun _ ↦ 0) (fun _ ↦ 2 * C * ρ) hmeas
          (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * C * ρ))
          (fun M ↦ (ae_restrict_iff' measurableSet_Ioc).mpr <|
            Eventually.of_forall fun τ hτ ↦ htail_bd (M + K) (Nat.le_add_left K M) τ hτ)
          ((ae_restrict_iff' measurableSet_Ioc).mpr <|
            Eventually.of_forall fun τ hτ ↦ (htail_pt τ hτ).comp (tendsto_add_atTop_nat K))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hint_lim)
      (Eventually.of_forall fun M ↦ hM_ineq (M + K) (Nat.le_add_left K M))
  have hconv : Tendsto (fun K : ℕ ↦ ∑ r ∈ Finset.Icc R₀ (K + (R₀ + 2)), (r : ℝ) * max (w t r) 0)
      atTop (nhds (∑' r : {r : OcOmega // R₀ ≤ r.1}, (r.1.1 : ℝ) * max (w t r.1.1) 0)) := by
    let subK (K : ℕ) : Finset {r : OcOmega // R₀ ≤ r.1} :=
      (Finset.Icc R₀ (K + (R₀ + 2))).attach.map ⟨fun r ↦ ⟨⟨r.1, mem_OcOmega_iff.mpr
          (by have := (Finset.mem_Icc.mp r.2).1; omega)⟩, (Finset.mem_Icc.mp r.2).1⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h)⟩
    simp_rw [show ∀ K, (∑ r ∈ Finset.Icc R₀ (K + (R₀ + 2)), (r : ℝ) * max (w t r) 0) =
        ∑ r ∈ subK K, (r.1.1 : ℝ) * max (w t r.1.1) 0 from fun K ↦ by
      simp only [subK, Finset.sum_map]
      exact (Finset.sum_attach (Finset.Icc R₀ (K + (R₀ + 2)))
        fun r ↦ (r : ℝ) * max (w t r) 0).symm]
    refine (hsum_w t (hT₀.trans ht_gt.le)).hasSum.comp <| tendsto_atTop_finset_of_monotone
      (fun _ _ hAB r hr ↦ ?_) fun r ↦ ⟨r.1.1, ?_⟩
    · simp only [subK, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hr ⊢
      obtain ⟨k, hk, hkr⟩ := hr
      exact ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans (by omega)⟩, hkr⟩
    · simp only [subK, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨r.1.1, Finset.mem_Icc.mpr ⟨r.2, Nat.le_add_right _ _⟩, Subtype.ext (Subtype.ext rfl)⟩
  exact le_of_tendsto hconv (Eventually.of_forall fun K ↦ hprefix_le (K + (R₀ + 2)) (by omega))

private lemma ocMass_head_add_tail {f : ℕ → ℝ} (hf : OcInXPlus f) (M : ℕ) :
    (∑ r ∈ (Finset.Ico 1 M).subtype (fun n ↦ 1 ≤ n), (r.1 : ℝ) * f r.1) +
      (∑' r : {r : OcOmega // M ≤ r.1}, (r.1.1 : ℝ) * f r.1.1) = ocMass f := by
  let subM : Finset OcOmega := (Finset.Ico 1 M).subtype (fun n ↦ 1 ≤ n)
  have hcpl := hf.summable.sum_add_tsum_compl (s := subM)
  let heq_sub : ((subM : Set OcOmega)ᶜ : Set OcOmega) ≃ {r : OcOmega // M ≤ r.1} :=
    { toFun := fun r ↦ ⟨r.1, by
        by_contra! hlt; exact r.2 (Finset.mem_subtype.mpr (Finset.mem_Ico.mpr ⟨r.1.2, hlt⟩))⟩
      invFun := fun r ↦ ⟨r.1, fun hr ↦
        absurd r.2 (not_le.mpr (Finset.mem_Ico.mp (Finset.mem_subtype.mp hr)).2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hts : (∑' r : ((subM : Set OcOmega)ᶜ : Set OcOmega), (r.1.1 : ℝ) * f r.1.1) =
      ∑' r : {r : OcOmega // M ≤ r.1}, (r.1.1 : ℝ) * f r.1.1 :=
    (Equiv.tsum_eq heq_sub.symm fun r : ((subM : Set OcOmega)ᶜ : Set OcOmega) ↦
      (r.1.1 : ℝ) * f r.1.1).symm.trans (tsum_congr fun _ ↦ rfl)
  exact (congrArg _ hts).symm.trans (hcpl.trans (ocMass_def f).symm)

private lemma ocMass_tail_tendsto_zero {f : ℕ → ℝ} (hf : OcInXPlus f) :
    Tendsto (fun M : ℕ ↦ ∑' r : {r : OcOmega // M ≤ r.1}, (r.1.1 : ℝ) * f r.1.1)
      atTop (nhds 0) := by
  let subM (M : ℕ) : Finset OcOmega := (Finset.Ico 1 M).subtype (fun n ↦ 1 ≤ n)
  have hfin_conv : Tendsto (fun M : ℕ ↦ ∑ r ∈ subM M, (r.1 : ℝ) * f r.1)
      atTop (nhds (ocMass f)) := by
    rw [ocMass_def]
    refine hf.summable.hasSum.comp <| tendsto_atTop_finset_of_monotone
      (fun _ _ hAB r hr ↦ Finset.mem_subtype.mpr (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp (Finset.mem_subtype.mp hr)).1,
         (Finset.mem_Ico.mp (Finset.mem_subtype.mp hr)).2.trans_le hAB⟩))
      fun r ↦ ⟨r.1 + 1, Finset.mem_subtype.mpr (Finset.mem_Ico.mpr ⟨r.2, Nat.lt_succ_self _⟩)⟩
  simpa only [sub_self] using ((tendsto_const_nhds (x := ocMass f)).sub hfin_conv).congr
    fun M ↦ (eq_sub_of_add_eq' (ocMass_head_add_tail hf M)).symm

private lemma ocTail_tsum_le_of_le_finset {f : ℕ → ℝ} (hf : OcInXPlus f) {R₀ M₀ : ℕ}
    (hRM : R₀ ≤ M₀) {K : ℝ} (hK : 0 ≤ K) {d : ℕ → ℝ} (hd : ∀ r ≥ 1, 0 ≤ d r)
    (hfin : ∀ r ∈ Finset.Icc R₀ M₀, f r ≤ K * d r) :
    (∑' r : {r : OcOmega // R₀ ≤ r.1}, (r.1.1 : ℝ) * max (f r.1.1 - K * d r.1.1) 0) ≤
      ∑' r : {r : OcOmega // M₀ ≤ r.1}, (r.1.1 : ℝ) * f r.1.1 := by
  have hs1 : Summable fun r : {r : OcOmega // R₀ ≤ r.1} ↦
      (r.1.1 : ℝ) * max (f r.1.1 - K * d r.1.1) 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
      (fun r ↦ mul_le_mul_of_nonneg_left
        (max_le (sub_le_self _ (mul_nonneg hK (hd r.1.1 r.1.2))) (hf.nonneg r.1.2))
        (Nat.cast_nonneg _)) (hf.summable.comp_injective Subtype.val_injective)
  let g (r : {r : OcOmega // R₀ ≤ r.1}) : ℝ := if M₀ ≤ r.1.1 then (r.1.1 : ℝ) * f r.1.1 else 0
  have hs2 : Summable g := Summable.of_nonneg_of_le
    (fun r ↦ by dsimp [g]; split_ifs <;> simp [mul_nonneg (Nat.cast_nonneg _) (hf.nonneg r.1.2)])
    (fun r ↦ by dsimp [g]; split_ifs <;> simp [mul_nonneg (Nat.cast_nonneg _) (hf.nonneg r.1.2)])
    (hf.summable.comp_injective Subtype.val_injective)
  have hpt : ∀ r : {r : OcOmega // R₀ ≤ r.1},
      (r.1.1 : ℝ) * max (f r.1.1 - K * d r.1.1) 0 ≤ g r := fun r ↦ by
    dsimp only [g]; by_cases hrM : M₀ ≤ r.1.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrM h]
      exact mul_le_mul_of_nonneg_left
        (max_le (sub_le_self _ (mul_nonneg hK (hd r.1.1 r.1.2))) (hf.nonneg r.1.2))
        (Nat.cast_nonneg _)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrM,
        max_eq_right (sub_nonpos.mpr (hfin r.1.1 (Finset.mem_Icc.mpr ⟨r.2, by omega⟩))), mul_zero]
  let emb : {r : OcOmega // M₀ ≤ r.1} → {r : OcOmega // R₀ ≤ r.1} :=
    fun r ↦ ⟨r.1, hRM.trans r.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : {r : OcOmega // R₀ ≤ r.1} ↦ x.1) h)
  have hsum_eq : ∑' r : {r : OcOmega // R₀ ≤ r.1}, g r =
      ∑' r : {r : OcOmega // M₀ ≤ r.1}, (r.1.1 : ℝ) * f r.1.1 := by
    have hzero : ∀ r ∉ Set.range emb, g r = 0 := fun r hr ↦ by
      change (if M₀ ≤ r.1.1 then (r.1.1 : ℝ) * f r.1.1 else 0) = 0
      split_ifs with hM; exacts [absurd ⟨⟨r.1, hM⟩, Subtype.ext rfl⟩ hr, rfl]
    rw [← tsum_subtype_eq_of_support_subset (s := Set.range emb) fun r hr ↦ by
      by_contra hnot; exact hr (hzero r hnot),
      ← Equiv.tsum_eq (Equiv.ofInjective emb hemb) (fun x ↦ g x.1)]
    exact tsum_congr fun r ↦ ite_eq_left_iff.mpr fun h ↦ absurd r.2 h
  exact (hs1.tsum_le_tsum hpt hs2).trans_eq hsum_eq

private lemma ocTail_tsum_mono {g : OcOmega → ℝ} (hg_nn : ∀ r, 0 ≤ g r) (hg_sum : Summable g)
    {R₀ M : ℕ} (hRM : R₀ ≤ M) :
    ∑' r : {r : OcOmega // M ≤ r.1}, g r.1 ≤ ∑' r : {r : OcOmega // R₀ ≤ r.1}, g r.1 := by
  let emb : {r : OcOmega // M ≤ r.1} → {r : OcOmega // R₀ ≤ r.1} :=
    fun r ↦ ⟨r.1, hRM.trans r.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : {r : OcOmega // R₀ ≤ r.1} ↦ x.1) h)
  exact (hg_sum.comp_injective Subtype.val_injective).tsum_le_of_sum_le fun S ↦ by
    classical
    exact ((Finset.sum_map S ⟨emb, hemb⟩ (fun r : {r : OcOmega // R₀ ≤ r.1} ↦ g r.1)).symm).trans_le
      ((hg_sum.comp_injective Subtype.val_injective).sum_le_tsum _ fun r _ ↦ hg_nn r.1)

private lemma ocMass_tail_le_of_ballCarr {f : ℕ → ℝ} (hf : OcInXPlus f) {R₀ M : ℕ}
    (hRM : R₀ ≤ M) {K ε : ℝ} (hK : 0 ≤ K) {d : ℕ → ℝ} (hd : OcInXPlus d)
    (hball : ∑' r : {r : OcOmega // R₀ ≤ r.1}, (r.1.1 : ℝ) * max (f r.1.1 - K * d r.1.1) 0 ≤ ε)
    (hdM : K * ∑' r : {r : OcOmega // M ≤ r.1}, (r.1.1 : ℝ) * d r.1.1 ≤ ε) :
    ∑' r : {r : OcOmega // M ≤ r.1}, (r.1.1 : ℝ) * f r.1.1 ≤ 2 * ε := by
  let w (r : OcOmega) : ℝ := (r.1 : ℝ) * max (f r.1 - K * d r.1) 0
  have hw_nn : ∀ r, 0 ≤ w r := fun r ↦ mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hw_sum : Summable w := Summable.of_nonneg_of_le hw_nn
    (fun r ↦ mul_le_mul_of_nonneg_left
      (max_le (sub_le_self _ (mul_nonneg hK (hd.nonneg r.2))) (hf.nonneg r.2)) (Nat.cast_nonneg _))
    hf.summable
  have hs_wM := hw_sum.comp_injective (Subtype.val_injective (p := fun r : OcOmega ↦ M ≤ r.1))
  have hs_dM := (hd.summable.comp_injective
    (Subtype.val_injective (p := fun r : OcOmega ↦ M ≤ r.1))).mul_left K
  have hs_fM := hf.summable.comp_injective (Subtype.val_injective (p := fun r : OcOmega ↦ M ≤ r.1))
  have hpt : ∀ r : {r : OcOmega // M ≤ r.1},
      (r.1.1 : ℝ) * f r.1.1 ≤ w r.1 + K * ((r.1.1 : ℝ) * d r.1.1) := fun r ↦ by
    have h1 : f r.1.1 ≤ max (f r.1.1 - K * d r.1.1) 0 + K * d r.1.1 := by
      linarith [le_max_left (f r.1.1 - K * d r.1.1) 0]
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq (by dsimp [w]; ring)
  have h2 : ∑' r : {r : OcOmega // M ≤ r.1}, K * ((r.1.1 : ℝ) * d r.1.1) ≤ ε :=
    (tsum_mul_left (a := K) (f := fun r : {r : OcOmega // M ≤ r.1} ↦ (r.1.1 : ℝ) * d r.1.1)) ▸ hdM
  have h1 := ((hs_fM.tsum_le_tsum hpt (hs_wM.add hs_dM)).trans_eq (hs_wM.tsum_add hs_dM)).trans
    (add_le_add ((ocTail_tsum_mono hw_nn hw_sum hRM).trans hball) h2)
  exact h1.trans_eq (by ring)

private lemma ocMass_le_of_tendsto {a b c0 : ℕ → ℝ} {c : ℝ → ℕ → ℝ} {y : ℕ → ℝ}
    (hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b (r + 1)) (hSol : OcIsGlobalMildSolution a b c0 c)
    (hy : OcInXPlus y) (hlim : ∀ r ≥ 1, Tendsto (fun t ↦ c t r) atTop (nhds (y r))) :
    ocMass y ≤ ocMass c0 := by
  classical
  refine hy.summable.tsum_le_of_sum_le fun S ↦ ?_
  have hlimS : Tendsto (fun t ↦ ∑ r ∈ S, (r.1 : ℝ) * c t r.1) atTop
      (nhds (∑ r ∈ S, (r.1 : ℝ) * y r.1)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]; exact ((hlim j.1 j.2).const_mul (j.1 : ℝ)).add ih
  refine le_of_tendsto hlimS (eventually_atTop.mpr ⟨0, fun t ht0 ↦ ?_⟩)
  have hdom : t ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨ht0, ENNReal.ofReal_lt_top⟩
  have hXt := hSol.2.1 t hdom
  exact (hXt.summable.sum_le_tsum S fun m _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hXt.nonneg m.2)).trans_eq
    ((ocMass_def _).symm.trans (ocMass_eq_of_ocIsMildSolution hSol hRates hdom))

private lemma ocMass_eq_of_tendsto_lt_zs {a b Q c0 : ℕ → ℝ} {zs zStar : ℝ} {c : ℝ → ℕ → ℝ}
    (hPos : ∀ r ≥ 1, 0 < a r ∧ 0 < b r)
    (hSub : ∃ C : ℝ, ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ))
    (hDB : OcSatisfiesDetailedBalance a b Q) (hzs : 0 < zs)
    (hRoot : Tendsto (fun r : ℕ ↦ (Q r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs)))
    (hMono : HasSlemrodMonoBound a b zs) (hSol : OcIsGlobalMildSolution a b c0 c)
    (hzStar : zStar ∈ Icc 0 zs) (hzStar_lt : zStar < zs)
    (hlim : ∀ r ≥ 1, Tendsto (fun t ↦ c t r) atTop (nhds (ocEquil Q zStar r))) :
    ocMass (ocEquil Q zStar) = ocMass c0 := by
  have hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b (r + 1) :=
    fun r hr ↦ ⟨(hPos r hr).1.le, (hPos (r + 1) (by omega)).2.le⟩
  set z₁ : ℝ := (zStar + zs) / 2
  have hz₁_gt : zStar < z₁ := by dsimp [z₁]; linarith
  have hz₁_pos : 0 < z₁ := hzStar.1.trans_lt hz₁_gt
  have hz₁_lt : z₁ < zs := by dsimp [z₁]; linarith
  have hdX := ocInXPlus_ocEquil_of_lt hDB.1 hzs hRoot hz₁_pos.le hz₁_lt
  have hXz := ocInXPlus_ocEquil_of_lt hDB.1 hzs hRoot hzStar.1 hzStar_lt
  obtain ⟨R, hSlem_R⟩ := hMono z₁ hz₁_pos.le hz₁_lt
  set R₀ : ℕ := max R 2
  have hR₀ : 2 ≤ R₀ := le_max_right R 2
  have hSlem : ∀ r ≥ R₀, a r * z₁ ≤ b r := fun r hr ↦ hSlem_R r ((le_max_left R 2).trans hr)
  have hev1 : ∀ᶠ t : ℝ in atTop, c t 1 ≤ z₁ := by
    have heq1 : ocEquil Q zStar 1 = zStar := by simp [ocEquil_apply, hDB.2.1]
    exact (tendsto_order.mp (heq1 ▸ hlim 1 le_rfl)).2 z₁ hz₁_gt |>.mono fun _ h ↦ h.le
  have hd_pos : ∀ r ≥ 1, 0 < ocEquil Q z₁ r := fun r hr ↦ mul_pos (pow_pos hz₁_pos r) (hDB.1 r hr)
  have hc_lt_R₀ : ∀ᶠ t : ℝ in atTop, c t R₀ ≤ 2 * ocEquil Q z₁ R₀ := by
    have hlt_R₀ : ocEquil Q zStar R₀ < 2 * ocEquil Q z₁ R₀ := by
      have hle : ocEquil Q zStar R₀ ≤ ocEquil Q z₁ R₀ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hzStar.1 hz₁_gt.le R₀) (hDB.1 R₀ (by omega)).le
      linarith [hd_pos R₀ (by omega)]
    exact (tendsto_order.mp (hlim R₀ (by omega))).2 _ hlt_R₀ |>.mono fun _ h ↦ h.le
  obtain ⟨T₀, hT₀_bd⟩ := eventually_atTop.mp ((hev1.and hc_lt_R₀).and (eventually_ge_atTop (0 : ℝ)))
  have hT₀ : 0 ≤ T₀ := (hT₀_bd T₀ le_rfl).2
  have hXT₀ := hSol.2.1 T₀ (mem_timeDom_iff.mpr ⟨hT₀, ENNReal.ofReal_lt_top⟩)
  refine le_antisymm (ocMass_le_of_tendsto hRates hSol hXz hlim) ?_
  rw [← not_lt]; intro hlt
  set ε : ℝ := (ocMass c0 - ocMass (ocEquil Q zStar)) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (ocMass_tail_tendsto_zero hXT₀) ε hε
  set M₀ : ℕ := max R₀ (M₁ + 1)
  have hM₀_ge : R₀ ≤ M₀ := le_max_left _ _
  have hT₀_bd_M₀ : ∑' r : {r : OcOmega // M₀ ≤ r.1}, (r.1.1 : ℝ) * c T₀ r.1.1 ≤ ε := by
    have hm := hM₁ M₀ (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun r ↦
      mul_nonneg (Nat.cast_nonneg _) (hXT₀.nonneg r.1.2))] at hm; exact hm.le
  let ratio (r : ℕ) : ℝ := c T₀ r / ocEquil Q z₁ r
  let K : ℝ := max 2 ((Finset.Icc R₀ M₀).sup' (Finset.nonempty_Icc.mpr hM₀_ge) ratio)
  have hK2 : 2 ≤ K := le_max_left _ _; have hK0 : 0 ≤ K := by linarith
  have hT₀_sum_le :
      (∑' r : {r : OcOmega // R₀ ≤ r.1},
        (r.1.1 : ℝ) * max (c T₀ r.1.1 - K * ocEquil Q z₁ r.1.1) 0) ≤ ε :=
    (ocTail_tsum_le_of_le_finset hXT₀ hM₀_ge hK0 (fun _ hr ↦ hdX.nonneg hr) fun r hr ↦
      (div_le_iff₀ (hd_pos r (by have := (Finset.mem_Icc.mp hr).1; omega))).mp <|
        (Finset.le_sup' ratio hr).trans (le_max_right _ _)).trans hT₀_bd_M₀
  obtain ⟨M₃, hM₃⟩ := Metric.tendsto_atTop.mp (ocMass_tail_tendsto_zero hdX) (ε / K)
    (div_pos hε (by linarith))
  set M : ℕ := max M₀ (M₃ + 1)
  have hd_bd_M : K * ∑' r : {r : OcOmega // M ≤ r.1}, (r.1.1 : ℝ) * ocEquil Q z₁ r.1.1 ≤ ε := by
    have hm := hM₃ M (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun r ↦
      mul_nonneg (Nat.cast_nonneg _) (hdX.nonneg r.1.2))] at hm
    exact (mul_le_mul_of_nonneg_left hm.le hK0).trans_eq (mul_div_cancel₀ _ (by linarith))
  have htail_t : ∀ t ≥ T₀,
      ∑' r : {r : OcOmega // M ≤ r.1}, (r.1.1 : ℝ) * c t r.1.1 ≤ 2 * ε := fun t ht ↦
    ocMass_tail_le_of_ballCarr
      (hSol.2.1 t (mem_timeDom_iff.mpr ⟨hT₀.trans ht, ENNReal.ofReal_lt_top⟩))
      (hM₀_ge.trans (le_max_left _ _)) hK0 hdX
      ((ballCarr_tail_bound hPos hSub hDB hSol hz₁_pos hK0 hT₀ hR₀ hSlem
        (fun t ht ↦ (hT₀_bd t ht).1.1)
        (fun t ht ↦ ((hT₀_bd t ht).1.2).trans
          (mul_le_mul_of_nonneg_right hK2 (hd_pos R₀ (by omega)).le)) hdX t ht).trans hT₀_sum_le)
      hd_bd_M
  let subM : Finset OcOmega := (Finset.Ico 1 M).subtype (fun n ↦ 1 ≤ n)
  have hhead_bd : ∀ t ≥ T₀, ocMass c0 - 2 * ε ≤ ∑ r ∈ subM, (r.1 : ℝ) * c t r.1 := fun t ht ↦ by
    have hdom : t ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨hT₀.trans ht, ENNReal.ofReal_lt_top⟩
    have hmt := ocMass_eq_of_ocIsMildSolution hSol hRates hdom
    have hsp := ocMass_head_add_tail (hSol.2.1 t hdom) M
    have htail := htail_t t ht
    change ∑ r ∈ subM, (r.1 : ℝ) * c t r.1 +
      ∑' r : {r : OcOmega // M ≤ r.1}, (r.1.1 : ℝ) * c t r.1.1 = ocMass (c t) at hsp
    linarith
  have hhead_lim : Tendsto (fun t ↦ ∑ r ∈ subM, (r.1 : ℝ) * c t r.1) atTop
      (nhds (∑ r ∈ subM, (r.1 : ℝ) * ocEquil Q zStar r.1)) := by
    induction subM using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]; exact ((hlim j.1 j.2).const_mul (j.1 : ℝ)).add ih
  have hhead_le := le_of_tendsto_of_tendsto tendsto_const_nhds hhead_lim
    (eventually_atTop.mpr ⟨T₀, hhead_bd⟩)
  have hhead_le_mass : ∑ r ∈ subM, (r.1 : ℝ) * ocEquil Q zStar r.1 ≤ ocMass (ocEquil Q zStar) :=
    ocMass_def _ ▸ hXz.summable.sum_le_tsum subM fun r _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hXz.nonneg r.2)
  linarith [show ocMass c0 - 2 * ε = (ocMass c0 + ocMass (ocEquil Q zStar)) / 2 by dsimp [ε]; ring]

/-- **Theorem 3.10 (Slemrod's one-component long-time convergence theorem, `arXiv:2609.29891v2`)**:
under positivity $a_r, b_r > 0$, sublinear growth $a_r, b_r = \mathcal{O}(r)$, detailed balance
`OcSatisfiesDetailedBalance a b Q`, root limit $\lim_{r \to \infty} Q_r^{1/r} = 1 / z_s$ with
$z_s > 0$, and Slemrod's monotonicity bound `HasSlemrodMonoBound a b zs`, every unique global mild
solution $c$ with initial state $c^0 \in X^+$ converges coordinatewise to
$z_*^i Q_i$ where $z_* = \mathrm{ocLimitFugacity}(Q, z_s, \mathrm{ocMass}\,c^0)$. -/
theorem longtimeSlemrod {a b Q c0 : ℕ → ℝ} {zs : ℝ} {c : ℝ → ℕ → ℝ}
    (hPos : ∀ r ≥ 1, 0 < a r ∧ 0 < b r)
    (hSub : ∃ C : ℝ, ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ))
    (hDB : OcSatisfiesDetailedBalance a b Q) (hzs : 0 < zs)
    (hRoot : Tendsto (fun r : ℕ ↦ (Q r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs)))
    (hMono : HasSlemrodMonoBound a b zs) (hc0 : OcInXPlus c0)
    (hSol : OcIsGlobalMildSolution a b c0 c)
    (hUniq : ∀ c' : ℝ → ℕ → ℝ, OcIsGlobalMildSolution a b c0 c' →
      ∀ t ≥ 0, ∀ r ≥ 1, c' t r = c t r) :
    ∀ i ≥ 1,
      Tendsto (fun t ↦ c t i) atTop (nhds ((ocLimitFugacity Q zs (ocMass c0)) ^ i * Q i)) := by
  rcases (ocMass_nonneg hc0).eq_or_lt with hm0 | hρ
  · have hc0_zero : ∀ r ≥ 1, c0 r = 0 := fun r hr ↦ by
      have hle := hc0.summable.le_tsum ⟨r, mem_OcOmega_iff.mpr hr⟩
        fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (hc0.nonneg m.2)
      change (r : ℝ) * c0 r ≤ ocMass c0 at hle
      have hrp : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr; nlinarith [hc0.nonneg hr]
    have hzero_sol : OcIsGlobalMildSolution a b c0 (fun _ _ ↦ 0) :=
      ⟨ENNReal.zero_lt_top, fun _ _ ↦ ⟨fun _ _ ↦ le_rfl, by simp⟩,
       ⟨0, by rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [ocMass_def]⟩,
       fun n hn ↦ (hc0_zero n hn).symm, fun _ _ ↦ continuousOn_const,
       fun _ _ ↦ ⟨Filter.Eventually.of_forall fun _ ↦ by simp, by simp⟩,
       fun _ _ ↦ ⟨by simp [hc0_zero 1 le_rfl, ocFlux_apply],
         fun n hn ↦ by simp [hc0_zero n (by omega), ocFlux_apply]⟩⟩
    have hz0 : ocLimitFugacity Q zs 0 = 0 := by
      rw [ocLimitFugacity_def, ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h]
      exact ((ocFugacityOfMass_spec hDB.1 hzs hRoot le_rfl (by simp)).2.2.2 0 ⟨le_rfl, hzs.le⟩
        (ocInXPlus_ocEquil_of_lt hDB.1 hzs hRoot le_rfl hzs) (ocEquil_zero_mass Q)).symm
    intro i hi; rw [← hm0, hz0, zero_pow (by omega : i ≠ 0), zero_mul]
    exact tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ hUniq _ hzero_sol t ht i hi⟩)
  · obtain ⟨zStar, hzStar, hXz, hm_le, hlim⟩ :=
      exists_tendsto_ocEquil_of_unique hPos hSub hDB hzs hRoot hρ hSol hUniq
    have hz_eq : zStar = ocLimitFugacity Q zs (ocMass c0) := by
      rcases hzStar.2.eq_or_lt with hzs_eq | hzStar_lt
      · have hXz_zs : OcInXPlus (ocEquil Q zs) := hzs_eq ▸ hXz
        have hrho_eq := ofReal_ocMass_ocEquil_zs hDB.1 hzs.le
          ((ocInXPlus_ocEquil_zs_iff hDB.1 hzs.le).mp hXz_zs)
        by_cases hle : ENNReal.ofReal (ocMass c0) ≤ ocRhoS Q zs
        · have hm_eq := le_antisymm (hzs_eq ▸ hm_le)
            ((ENNReal.ofReal_le_ofReal_iff (ocMass_nonneg hXz_zs)).mp (hrho_eq ▸ hle))
          rw [ocLimitFugacity_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h, hzs_eq]
          exact (ocFugacityOfMass_spec hDB.1 hzs hRoot hρ.le hle).2.2.2 zs ⟨hzs.le, le_rfl⟩
            hXz_zs hm_eq
        · rw [ocLimitFugacity_def, ite_eq_right_iff.mpr fun h ↦ absurd h hle, hzs_eq]
      · have hm_eq := ocMass_eq_of_tendsto_lt_zs hPos hSub hDB hzs hRoot hMono hSol
          hzStar hzStar_lt hlim
        have hle : ENNReal.ofReal (ocMass c0) ≤ ocRhoS Q zs := by
          rw [← hm_eq, ocMass_def, ENNReal.ofReal_tsum_of_nonneg (fun n ↦
            mul_nonneg (Nat.cast_nonneg _) (hXz.nonneg n.2)) hXz.summable, ocRhoS_def]
          exact tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hzStar.1 hzStar_lt.le _)
              (hDB.1 n.1 n.2).le) (Nat.cast_nonneg _)
        rw [ocLimitFugacity_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        exact (ocFugacityOfMass_spec hDB.1 hzs hRoot hρ.le hle).2.2.2 zStar hzStar hXz hm_eq
    intro i hi; simpa [← hz_eq, ocEquil_apply] using hlim i hi

/-! ### Concrete Non-Vacuity on Constant Coagulation with Kelvin Partition Function -/

private lemma normKelvinQ_ratio_bounds {zs : ℝ} (hzs : 0 < zs) {m : ℕ} (hm : 1 ≤ m) :
    zs ≤ normKelvinQ zs m / normKelvinQ zs (m + 1) ∧
      normKelvinQ zs m / normKelvinQ zs (m + 1) ≤ zs * Real.exp 1 := by
  have hr : normKelvinQ zs m / normKelvinQ zs (m + 1) =
      zs * Real.exp (((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (m : ℝ) ^ ((2 : ℝ) / 3)) := by
    rw [normKelvinQ_def, normKelvinQ_def, mul_div_mul_comm, ← zpow_sub₀ hzs.ne', ← Real.exp_sub,
      show (1 - (m : ℤ)) - (1 - ((m + 1 : ℕ) : ℤ)) = 1 by push_cast; ring, zpow_one]
    congr 2; ring
  rw [hr]
  have hpow (u : ℝ) (hu : 0 ≤ u) (k : ℕ) : (u ^ ((1 : ℝ) / 3)) ^ k = u ^ ((k : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu, one_div_mul_eq_div]
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set x := ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3); set y := (m : ℝ) ^ ((1 : ℝ) / 3)
  have hyx : y ≤ x := Real.rpow_le_rpow hmp.le (by exact_mod_cast Nat.le_succ m) (by norm_num)
  have hd3 : x ^ 3 - y ^ 3 = 1 := by
    rw [hpow _ (by positivity) 3, hpow _ hmp.le 3]; norm_num [Real.rpow_one]
  have heq2 : ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (m : ℝ) ^ ((2 : ℝ) / 3) = x ^ 2 - y ^ 2 := by
    rw [show ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) / 3 by norm_num,
      ← hpow _ (by positivity) 2, ← hpow _ hmp.le 2]
  have h1 : (1 : ℝ) ≤ y := Real.one_rpow ((1 : ℝ) / 3) ▸
    Real.rpow_le_rpow zero_le_one (by exact_mod_cast hm) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hmul : (x ^ 2 - y ^ 2) * y = (x ^ 3 - y ^ 3) - x ^ 2 * (x - y) := by ring
  rw [heq2]
  exact ⟨le_mul_of_one_le_right hzs.le
      (Real.one_le_exp (sub_nonneg.mpr (sq_le_sq' (by linarith) hyx))),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [sq_nonneg x, sub_nonneg.mpr hyx])) hzs.le⟩

private lemma constBD_rates_bounds {zs : ℝ} (hzs : 0 < zs) :
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun r ↦ if r ≤ 1 then 1 else normKelvinQ zs (r - 1) / normKelvinQ zs r
    (∀ r ≥ 1, 0 < a r ∧ 0 < b r) ∧
    (∀ r ≥ 1, a r ≤ 1 ∧ b r ≤ max 1 (zs * Real.exp 1)) ∧
    OcSatisfiesDetailedBalance a b (normKelvinQ zs) := by
  intro a b
  have hQp : ∀ r ≥ 1, 0 < normKelvinQ zs r := fun r _ ↦ by rw [normKelvinQ_def]; positivity
  have hB : ∀ r ≥ 1, 0 < b r ∧ b r ≤ max 1 (zs * Real.exp 1) := fun r hr ↦ by
    dsimp only [b]; split_ifs with h1
    · exact ⟨zero_lt_one, le_max_left _ _⟩
    · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩; rw [Nat.add_sub_cancel]
      exact ⟨div_pos (hQp m (by omega)) (hQp (m + 1) (by omega)),
        (normKelvinQ_ratio_bounds hzs (by omega)).2.trans (le_max_right _ _)⟩
  exact ⟨fun r hr ↦ ⟨zero_lt_one, (hB r hr).1⟩, fun r hr ↦ ⟨le_rfl, (hB r hr).2⟩,
    ⟨hQp, by simp [normKelvinQ_def], fun n hn ↦ by
      dsimp only [a, b]; rw [one_mul, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel]⟩⟩

private lemma constBD_hasSlemrodMonoBound {zs : ℝ} (hzs : 0 < zs) :
    HasSlemrodMonoBound (fun _ ↦ 1)
      (fun r ↦ if r ≤ 1 then 1 else normKelvinQ zs (r - 1) / normKelvinQ zs r) zs := by
  intro z _ hzzs; refine ⟨2, fun r hr ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  change (1 : ℝ) * z ≤ if m + 1 ≤ 1 then 1 else normKelvinQ zs (m + 1 - 1) / normKelvinQ zs (m + 1)
  rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel, one_mul]
  exact hzzs.le.trans (normKelvinQ_ratio_bounds hzs (by omega)).1

private lemma summable_of_ocInXPlus {c : ℕ → ℝ} (hc : OcInXPlus c) :
    Summable (fun n : OcOmega ↦ c n.1) :=
  Summable.of_nonneg_of_le (fun n ↦ hc.nonneg n.2)
    (fun n ↦ le_mul_of_one_le_left (hc.nonneg n.2) (by exact_mod_cast n.2)) hc.summable

private lemma summable_abs_sub_ocInXPlus {c c' : ℕ → ℝ} (hc : OcInXPlus c) (hc' : OcInXPlus c') :
    Summable (fun n : OcOmega ↦ |c n.1 - c' n.1|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun n ↦ (abs_sub _ _).trans (by
      rw [abs_of_nonneg (hc.nonneg n.2), abs_of_nonneg (hc'.nonneg n.2)]))
    ((summable_of_ocInXPlus hc).add (summable_of_ocInXPlus hc'))

private lemma flux_diff_le_bdd {a b c c' : ℕ → ℝ} {ρ M : ℝ}
    (hc : OcInXPlus c) (hc' : OcInXPlus c') (hm' : ocMass c' = ρ) (hM : 0 ≤ M)
    (ha : ∀ r ≥ 1, 0 ≤ a r ∧ a r ≤ M) (hb : ∀ r ≥ 1, 0 ≤ b r ∧ b r ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    |ocFlux a b c n - ocFlux a b c' n| ≤
      M * (c n * |c 1 - c' 1| + ρ * |c n - c' n| + |c (n + 1) - c' (n + 1)|) := by
  have hc1' : c' 1 ≤ ρ := hm' ▸ monomer_le_ocMass hc'
  have h1 : |a n * ((c 1 - c' 1) * c n + c' 1 * (c n - c' n))| ≤
      M * (c n * |c 1 - c' 1| + ρ * |c n - c' n|) := by
    rw [abs_mul, abs_of_nonneg (ha n hn).1]
    refine mul_le_mul (ha n hn).2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) hM
    rw [abs_mul, abs_mul, abs_of_nonneg (hc.nonneg hn), abs_of_nonneg (hc'.nonneg le_rfl),
      mul_comm |c 1 - c' 1| (c n)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc1' (abs_nonneg _))
  have h2 : |b (n + 1) * (c (n + 1) - c' (n + 1))| ≤ M * |c (n + 1) - c' (n + 1)| := by
    rw [abs_mul, abs_of_nonneg (hb (n + 1) (by omega)).1]
    exact mul_le_mul_of_nonneg_right (hb (n + 1) (by omega)).2 (abs_nonneg _)
  rw [show ocFlux a b c n - ocFlux a b c' n =
      a n * ((c 1 - c' 1) * c n + c' 1 * (c n - c' n)) - b (n + 1) * (c (n + 1) - c' (n + 1))
      by simp only [ocFlux_apply]; ring]
  exact (abs_sub _ _).trans (by linarith)

private lemma summable_flux_diff_of_bdd {a b c c' : ℕ → ℝ} {ρ M : ℝ}
    (hc : OcInXPlus c) (hc' : OcInXPlus c') (hm' : ocMass c' = ρ) (hM : 0 ≤ M)
    (ha : ∀ r ≥ 1, 0 ≤ a r ∧ a r ≤ M) (hb : ∀ r ≥ 1, 0 ≤ b r ∧ b r ≤ M) :
    Summable (fun n : OcOmega ↦ |ocFlux a b c n.1 - ocFlux a b c' n.1|) := by
  let shift (n : OcOmega) : OcOmega := ⟨n.1 + 1, mem_OcOmega_iff.mpr (by omega)⟩
  have hsh : Function.Injective shift := fun _ _ h ↦
    Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))
  have hd := summable_abs_sub_ocInXPlus hc hc'
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun n ↦ flux_diff_le_bdd hc hc' hm' hM ha hb n.2)
    (((((summable_of_ocInXPlus hc).mul_right _).add (hd.mul_left ρ)).add
      (hd.comp_injective hsh)).mul_left M)

private lemma summable_flux_of_bdd {a b d : ℕ → ℝ} {ρ M : ℝ}
    (hd : OcInXPlus d) (hmd : ocMass d = ρ) (hM : 0 ≤ M)
    (ha : ∀ r ≥ 1, 0 ≤ a r ∧ a r ≤ M) (hb : ∀ r ≥ 1, 0 ≤ b r ∧ b r ≤ M) :
    Summable (fun n : OcOmega ↦ ocFlux a b d n.1) := by
  let shift (n : OcOmega) : OcOmega := ⟨n.1 + 1, mem_OcOmega_iff.mpr (by omega)⟩
  have hsh : Function.Injective shift := fun _ _ h ↦
    Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))
  have hs := summable_of_ocInXPlus hd
  refine Summable.of_norm_bounded
    ((hs.mul_left (M * ρ)).add ((hs.comp_injective hsh).mul_left M)) fun n ↦ ?_
  have hn1 : 1 ≤ n.1 + 1 := Nat.le_add_left 1 n.1
  rw [Real.norm_eq_abs, ocFlux_apply]
  have h1 := mul_nonneg (mul_nonneg (ha n.1 n.2).1 (hd.nonneg le_rfl)) (hd.nonneg n.2)
  have h2 := mul_nonneg (hb (n.1 + 1) hn1).1 (hd.nonneg hn1)
  have hb1 := mul_le_mul_of_nonneg_right (mul_le_mul (ha n.1 n.2).2 (hmd ▸ monomer_le_ocMass hd)
    (hd.nonneg le_rfl) hM) (hd.nonneg n.2)
  have hb2 := mul_le_mul_of_nonneg_right (hb (n.1 + 1) hn1).2 (hd.nonneg hn1)
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2]; dsimp [shift]; linarith)

private lemma constBD_diff_rhs_le {a b c c' : ℕ → ℝ} {ρ M : ℝ}
    (hc : OcInXPlus c) (hc' : OcInXPlus c') (hm : ocMass c = ρ) (hm' : ocMass c' = ρ)
    (hM : 0 ≤ M) (ha : ∀ r ≥ 1, 0 ≤ a r ∧ a r ≤ M) (hb : ∀ r ≥ 1, 0 ≤ b r ∧ b r ≤ M) :
    |(ocFlux a b c 1 + ∑' n : OcOmega, ocFlux a b c n.1) -
        (ocFlux a b c' 1 + ∑' n : OcOmega, ocFlux a b c' n.1)| +
      ∑' r : {r : OcOmega // 2 ≤ r.1},
        |(ocFlux a b c r.1 - ocFlux a b c (r.1 - 1)) -
          (ocFlux a b c' r.1 - ocFlux a b c' (r.1 - 1))| ≤
      4 * M * (2 * ρ + 1) * ∑' n : OcOmega, |c n.1 - c' n.1| := by
  have hc_sum := summable_of_ocInXPlus hc; have hd_sum := summable_abs_sub_ocInXPlus hc hc'
  let shift (n : OcOmega) : OcOmega := ⟨n.1 + 1, mem_OcOmega_iff.mpr (by omega)⟩
  have hsh : Function.Injective shift := fun _ _ h ↦
    Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))
  have hρ0 : 0 ≤ ρ := hm ▸ ocMass_nonneg hc
  have hc_le_ρ : ∑' n : OcOmega, c n.1 ≤ ρ := hm ▸ ocMass_def c ▸ hc_sum.tsum_le_tsum
    (fun n ↦ le_mul_of_one_le_left (hc.nonneg n.2) (by exact_mod_cast n.2)) hc.summable
  have h1_le_sum := hd_sum.le_tsum ⟨1, mem_OcOmega_iff.mpr le_rfl⟩ fun _ _ ↦ abs_nonneg _
  have hsh_sum : Summable fun n : OcOmega ↦ |c (n.1 + 1) - c' (n.1 + 1)| :=
    hd_sum.comp_injective hsh
  have hsh_le : ∑' n : OcOmega, |c (n.1 + 1) - c' (n.1 + 1)| ≤ ∑' n : OcOmega, |c n.1 - c' n.1| :=
    hsh_sum.tsum_le_tsum_of_inj shift hsh (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) hd_sum
  have hF_bd : (∑' n : OcOmega,
      (c n.1 * |c 1 - c' 1| + ρ * |c n.1 - c' n.1| + |c (n.1 + 1) - c' (n.1 + 1)|)) ≤
      (2 * ρ + 1) * ∑' n : OcOmega, |c n.1 - c' n.1| := by
    have h12 : Summable fun n : OcOmega ↦ c n.1 * |c 1 - c' 1| + ρ * |c n.1 - c' n.1| :=
      (hc_sum.mul_right _).add (hd_sum.mul_left ρ)
    rw [h12.tsum_add hsh_sum, (hc_sum.mul_right _).tsum_add (hd_sum.mul_left ρ),
      tsum_mul_right, tsum_mul_left]
    have h1 := (mul_le_mul_of_nonneg_right hc_le_ρ (abs_nonneg (c 1 - c' 1))).trans
      (mul_le_mul_of_nonneg_left h1_le_sum hρ0)
    have h2 := add_le_add (add_le_add h1 (le_refl (ρ * ∑' n : OcOmega, |c n.1 - c' n.1|))) hsh_le
    exact h2.trans_eq (by ring)
  have hJ_sum := summable_flux_diff_of_bdd hc hc' hm' hM ha hb
  have hF_sum : Summable fun n : OcOmega ↦
      M * (c n.1 * |c 1 - c' 1| + ρ * |c n.1 - c' n.1| + |c (n.1 + 1) - c' (n.1 + 1)|) :=
    (((hc_sum.mul_right _).add (hd_sum.mul_left ρ)).add hsh_sum).mul_left M
  set Jsum : ℝ := ∑' n : OcOmega, |ocFlux a b c n.1 - ocFlux a b c' n.1|
  have htsum_J : Jsum ≤ M * (2 * ρ + 1) * ∑' n : OcOmega, |c n.1 - c' n.1| := by
    have hle := hJ_sum.tsum_le_tsum (fun n ↦ flux_diff_le_bdd hc hc' hm' hM ha hb n.2) hF_sum
    rw [tsum_mul_left] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left hF_bd hM).trans_eq (by ring))
  have hdiff_sum : |∑' n : OcOmega, ocFlux a b c n.1 - ∑' n : OcOmega, ocFlux a b c' n.1| ≤
      Jsum := by
    rw [← (summable_flux_of_bdd hc hm hM ha hb).tsum_sub (summable_flux_of_bdd hc' hm' hM ha hb),
      ← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hJ_sum)
  have hterm1 : |(ocFlux a b c 1 + ∑' n : OcOmega, ocFlux a b c n.1) -
      (ocFlux a b c' 1 + ∑' n : OcOmega, ocFlux a b c' n.1)| ≤ 2 * Jsum := by
    have hJ1 := hJ_sum.le_tsum ⟨1, mem_OcOmega_iff.mpr le_rfl⟩ fun _ _ ↦ abs_nonneg _
    have htri := abs_add_le (ocFlux a b c 1 - ocFlux a b c' 1)
      (∑' n : OcOmega, ocFlux a b c n.1 - ∑' n : OcOmega, ocFlux a b c' n.1)
    rw [show (ocFlux a b c 1 + ∑' n : OcOmega, ocFlux a b c n.1) -
        (ocFlux a b c' 1 + ∑' n : OcOmega, ocFlux a b c' n.1) =
        (ocFlux a b c 1 - ocFlux a b c' 1) +
        (∑' n : OcOmega, ocFlux a b c n.1 - ∑' n : OcOmega, ocFlux a b c' n.1) by ring]
    exact htri.trans ((add_le_add hJ1 hdiff_sum).trans_eq (two_mul _).symm)
  let sh2 : {r : OcOmega // 2 ≤ r.1} → OcOmega :=
    fun r ↦ ⟨r.1.1 - 1, mem_OcOmega_iff.mpr (by have := r.2; omega)⟩
  have hsh2 : Function.Injective sh2 := fun a₁ b₁ h ↦ by
    have h1 := a₁.2; have h2 := b₁.2; have hval := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (by dsimp [sh2] at hval; omega))
  have hr2_pt : ∀ r : {r : OcOmega // 2 ≤ r.1},
      |(ocFlux a b c r.1.1 - ocFlux a b c (r.1.1 - 1)) -
        (ocFlux a b c' r.1.1 - ocFlux a b c' (r.1.1 - 1))| ≤
      |ocFlux a b c r.1.1 - ocFlux a b c' r.1.1| +
        |ocFlux a b c (sh2 r).1 - ocFlux a b c' (sh2 r).1| := fun r ↦ by
    have heq : (ocFlux a b c r.1.1 - ocFlux a b c (r.1.1 - 1)) -
        (ocFlux a b c' r.1.1 - ocFlux a b c' (r.1.1 - 1)) =
        (ocFlux a b c r.1.1 - ocFlux a b c' r.1.1) -
        (ocFlux a b c (sh2 r).1 - ocFlux a b c' (sh2 r).1) := by dsimp [sh2]; ring
    rw [heq]; exact abs_sub _ _
  have hs_r1 := hJ_sum.comp_injective (Subtype.val_injective (p := fun r : OcOmega ↦ 2 ≤ r.1))
  have hs_r2 := hJ_sum.comp_injective hsh2
  have hs_lhs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hr2_pt (hs_r1.add hs_r2)
  have hts1 : (∑' r : {r : OcOmega // 2 ≤ r.1}, |ocFlux a b c r.1.1 - ocFlux a b c' r.1.1|) ≤
      Jsum :=
    hs_r1.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) hJ_sum
  have hts2 :
      (∑' r : {r : OcOmega // 2 ≤ r.1}, |ocFlux a b c (sh2 r).1 - ocFlux a b c' (sh2 r).1|) ≤
      Jsum :=
    hs_r2.tsum_le_tsum_of_inj sh2 hsh2 (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) hJ_sum
  have hterm2 : (∑' r : {r : OcOmega // 2 ≤ r.1},
      |(ocFlux a b c r.1.1 - ocFlux a b c (r.1.1 - 1)) -
        (ocFlux a b c' r.1.1 - ocFlux a b c' (r.1.1 - 1))|) ≤ 2 * Jsum :=
    (((hs_lhs.tsum_le_tsum hr2_pt (hs_r1.add hs_r2)).trans_eq (hs_r1.tsum_add hs_r2)).trans
      (add_le_add hts1 hts2)).trans_eq (two_mul _).symm
  have h4 : |(ocFlux a b c 1 + ∑' n : OcOmega, ocFlux a b c n.1) -
      (ocFlux a b c' 1 + ∑' n : OcOmega, ocFlux a b c' n.1)| +
      ∑' r : {r : OcOmega // 2 ≤ r.1},
        |(ocFlux a b c r.1.1 - ocFlux a b c (r.1.1 - 1)) -
          (ocFlux a b c' r.1.1 - ocFlux a b c' (r.1.1 - 1))| ≤ 4 * Jsum :=
    (add_le_add hterm1 hterm2).trans_eq (by ring)
  exact h4.trans ((mul_le_mul_of_nonneg_left htsum_J (by norm_num)).trans_eq (by ring))

private lemma mild_flux_integrable {a b c0 : ℕ → ℝ} {c : ℝ → ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ r ≥ 1, 0 ≤ a r ∧ a r ≤ M) (hb : ∀ r ≥ 1, 0 ≤ b r ∧ b r ≤ M)
    (hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b (r + 1))
    (hSol : OcIsGlobalMildSolution a b c0 c) (r : OcOmega) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ ↦ if r.1 = 1 then
        ocFlux a b (c τ) 1 + ∑' n : OcOmega, ocFlux a b (c τ) n.1
      else ocFlux a b (c τ) r.1 - ocFlux a b (c τ) (r.1 - 1)) volume 0 t := by
  have hflux_cont : ∀ k ≥ 1, ContinuousOn (fun τ ↦ ocFlux a b (c τ) k) (Ici 0) := fun k hk ↦ by
    have h1 := hSol.2.2.2.2.1 1 le_rfl; have hk1 := hSol.2.2.2.2.1 k hk
    have hk2 := hSol.2.2.2.2.1 (k + 1) (by omega)
    rw [timeDom_top] at h1 hk1 hk2
    exact ((continuousOn_const.mul h1).mul hk1).sub (continuousOn_const.mul hk2)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  by_cases hr1 : r.1 = 1
  · have hm : AEStronglyMeasurable
        (fun τ ↦ ocFlux a b (c τ) 1 + ∑' n : OcOmega, ocFlux a b (c τ) n.1)
        (volume.restrict (Icc 0 t)) :=
      (((hflux_cont 1 le_rfl).mono Icc_subset_Ici_self).aestronglyMeasurable
        measurableSet_Icc).add (AEStronglyMeasurable.tsum (L := SummationFilter.unconditional _)
        fun n ↦ ((hflux_cont n.1 n.2).mono Icc_subset_Ici_self).aestronglyMeasurable
          measurableSet_Icc)
    have hcongr : AEStronglyMeasurable (fun τ ↦ if r.1 = 1 then
        ocFlux a b (c τ) 1 + ∑' n : OcOmega, ocFlux a b (c τ) n.1
        else ocFlux a b (c τ) r.1 - ocFlux a b (c τ) (r.1 - 1)) (volume.restrict (Icc 0 t)) :=
      hm.congr (Eventually.of_forall fun τ ↦ by simp [hr1])
    set ρ := ocMass c0
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := 2 * (M * (ρ + 1) * ρ))).mono' hcongr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hdom : τ ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨hτ.1, ENNReal.ofReal_lt_top⟩
    have hXτ := hSol.2.1 τ hdom; have hmτ := ocMass_eq_of_ocIsMildSolution hSol hRates hdom
    have hJ_sum := summable_flux_of_bdd hXτ hmτ hM ha hb
    let shift (n : OcOmega) : OcOmega := ⟨n.1 + 1, mem_OcOmega_iff.mpr (by omega)⟩
    have hsh : Function.Injective shift := fun _ _ h ↦
      Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))
    have hs := summable_of_ocInXPlus hXτ
    have hs_le_ρ : ∑' n : OcOmega, c τ n.1 ≤ ρ := by
      have hle := hs.tsum_le_tsum
        (fun n ↦ le_mul_of_one_le_left (hXτ.nonneg n.2) (by exact_mod_cast n.2)) hXτ.summable
      rwa [← ocMass_def, hmτ] at hle
    have hpt : ∀ n : OcOmega, |ocFlux a b (c τ) n.1| ≤ M * ρ * c τ n.1 + M * c τ (n.1 + 1) :=
      fun n ↦ by
        have hn1 : 1 ≤ n.1 + 1 := Nat.le_add_left 1 n.1
        have h1 := mul_nonneg (mul_nonneg (ha n.1 n.2).1 (hXτ.nonneg le_rfl)) (hXτ.nonneg n.2)
        have h2 := mul_nonneg (hb (n.1 + 1) hn1).1 (hXτ.nonneg hn1)
        have hb1 := mul_le_mul_of_nonneg_right (mul_le_mul (ha n.1 n.2).2
          (hmτ ▸ monomer_le_ocMass hXτ) (hXτ.nonneg le_rfl) hM) (hXτ.nonneg n.2)
        have hb2 := mul_le_mul_of_nonneg_right (hb (n.1 + 1) hn1).2 (hXτ.nonneg hn1)
        rw [ocFlux_apply]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith)
    have hbd_sum : ∑' n : OcOmega, |ocFlux a b (c τ) n.1| ≤ M * (ρ + 1) * ρ := by
      have hs1 : Summable fun n : OcOmega ↦ M * ρ * c τ n.1 := hs.mul_left (M * ρ)
      have hs2 : Summable fun n : OcOmega ↦ M * c τ (n.1 + 1) :=
        (hs.comp_injective hsh).mul_left M
      have hle := (hJ_sum.abs.tsum_le_tsum hpt (hs1.add hs2)).trans_eq (hs1.tsum_add hs2)
      rw [tsum_mul_left, tsum_mul_left] at hle
      have hsh_le := (hs.comp_injective hsh).tsum_le_tsum_of_inj shift hsh
        (fun n _ ↦ hXτ.nonneg n.2) (fun _ ↦ le_rfl) hs
      have hρ0 : 0 ≤ ρ := ocMass_nonneg hSol.ocInXPlus_init
      have h1 := mul_le_mul_of_nonneg_left hs_le_ρ (mul_nonneg hM hρ0)
      have h2 := mul_le_mul_of_nonneg_left (hsh_le.trans hs_le_ρ) hM
      linarith
    have h1 := (hJ_sum.abs.le_tsum ⟨1, mem_OcOmega_iff.mpr le_rfl⟩ fun _ _ ↦ abs_nonneg _).trans
      hbd_sum
    have h2 := ((Real.norm_eq_abs _).symm ▸ norm_tsum_le_tsum_norm hJ_sum.norm).trans
      (by simpa only [Real.norm_eq_abs] using hbd_sum)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr1 h, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith)
  · have hr1' : 1 ≤ r.1 := r.2
    exact ((((hflux_cont r.1 hr1').sub (hflux_cont (r.1 - 1) (by omega))).mono
      Icc_subset_Ici_self).congr fun _ _ ↦ by simp [hr1]).integrableOn_Icc

private lemma iter_pow_step {K ρ t : ℝ} (hK0 : 0 ≤ K) (ht : 0 ≤ t) (k : ℕ)
    {g : ℝ → ℝ} (hg_int : IntervalIntegrable g volume 0 t)
    (hg_le : ∀ τ ∈ Icc 0 t, g τ ≤ (2 * ρ) * ((K * τ) ^ k / (k.factorial : ℝ))) :
    K * ∫ τ in (0 : ℝ)..t, g τ ≤ (2 * ρ) * ((K * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
  have hInt : IntervalIntegrable (fun τ ↦ (2 * ρ) * ((K * τ) ^ k / (k.factorial : ℝ)))
      volume 0 t :=
    (continuous_const.mul
      (((continuous_const.mul continuous_id).pow k).div_const _)).intervalIntegrable 0 t
  have hpow : ∫ τ in (0 : ℝ)..t, (2 * ρ) * ((K * τ) ^ k / (k.factorial : ℝ)) =
      (2 * ρ) * (K ^ k / (k.factorial : ℝ)) * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
    rw [show (fun τ : ℝ ↦ (2 * ρ) * ((K * τ) ^ k / (k.factorial : ℝ))) =
        fun τ : ℝ ↦ ((2 * ρ) * (K ^ k / (k.factorial : ℝ))) * τ ^ k by
        ext τ; rw [mul_pow]; ring,
      intervalIntegral.integral_const_mul, _root_.integral_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.cast_succ]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht hg_int hInt hg_le)
    hK0).trans_eq ?_
  rw [hpow, Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ', pow_succ']; ring

/-- Uniqueness of global mild solutions for bounded positive rates $0 < a_r, b_r \le M$ on $X^+$. -/
theorem bounded_unique_global_mild_solution {a b c0 : ℕ → ℝ} {c c' : ℝ → ℕ → ℝ} {M : ℝ}
    (hPos : ∀ r ≥ 1, 0 < a r ∧ 0 < b r) (hBd : ∀ r ≥ 1, a r ≤ M ∧ b r ≤ M)
    (hSol : OcIsGlobalMildSolution a b c0 c) (hSol' : OcIsGlobalMildSolution a b c0 c') :
    ∀ t ≥ 0, ∀ r ≥ 1, c' t r = c t r := by
  have hM : 0 ≤ M := ((hPos 1 le_rfl).1.trans_le (hBd 1 le_rfl).1).le
  have ha : ∀ r ≥ 1, 0 ≤ a r ∧ a r ≤ M := fun r hr ↦ ⟨(hPos r hr).1.le, (hBd r hr).1⟩
  have hb : ∀ r ≥ 1, 0 ≤ b r ∧ b r ≤ M := fun r hr ↦ ⟨(hPos r hr).2.le, (hBd r hr).2⟩
  have hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b (r + 1) :=
    fun r hr ↦ ⟨(hPos r hr).1.le, (hPos (r + 1) (by omega)).2.le⟩
  set ρ := ocMass c0; let K : ℝ := 4 * M * (2 * ρ + 1)
  have hK0 : 0 ≤ K := by have := ocMass_nonneg hSol.ocInXPlus_init; positivity
  let diffSum (t : ℝ) : ℝ := ∑' n : OcOmega, |c t n.1 - c' t n.1|
  have hm_eq : ∀ d : ℝ → ℕ → ℝ, OcIsGlobalMildSolution a b c0 d →
      ∀ t ≥ 0, ocMass (d t) = ρ := fun d hd t ht ↦
    ocMass_eq_of_ocIsMildSolution hd hRates (mem_timeDom_iff.mpr ⟨ht, ENNReal.ofReal_lt_top⟩)
  have hdiff_le2rho : ∀ t ≥ 0, diffSum t ≤ 2 * ρ := fun t ht ↦ by
    have hdom : t ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨ht, ENNReal.ofReal_lt_top⟩
    have hc := hSol.2.1 t hdom; have hc' := hSol'.2.1 t hdom
    have hsc := summable_of_ocInXPlus hc; have hsc' := summable_of_ocInXPlus hc'
    have h1 := hsc.tsum_le_tsum (fun n ↦ le_mul_of_one_le_left (hc.nonneg n.2)
      (by exact_mod_cast n.2)) hc.summable
    have h2 := hsc'.tsum_le_tsum (fun n ↦ le_mul_of_one_le_left (hc'.nonneg n.2)
      (by exact_mod_cast n.2)) hc'.summable
    rw [← ocMass_def, hm_eq c hSol t ht] at h1; rw [← ocMass_def, hm_eq c' hSol' t ht] at h2
    exact ((summable_abs_sub_ocInXPlus hc hc').tsum_le_tsum (fun n ↦ (abs_sub _ _).trans (by
      rw [abs_of_nonneg (hc.nonneg n.2), abs_of_nonneg (hc'.nonneg n.2)]))
      (hsc.add hsc')).trans (by rw [hsc.tsum_add hsc']; linarith)
  have hdiff_int : ∀ t ≥ 0, IntervalIntegrable diffSum volume 0 t := fun t ht ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hm_diff : AEStronglyMeasurable diffSum (volume.restrict (Icc 0 t)) :=
      AEStronglyMeasurable.tsum (L := SummationFilter.unconditional _) fun n ↦ by
        have hc1 := hSol.2.2.2.2.1 n.1 n.2; have hc2 := hSol'.2.2.2.2.1 n.1 n.2
        rw [timeDom_top] at hc1 hc2
        exact ((continuous_abs.comp_continuousOn (hc1.sub hc2)).mono
          Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 2 * ρ)).mono' hm_diff <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)]
      exact hdiff_le2rho τ hτ.1
  have hdiff_le : ∀ t ≥ 0, diffSum t ≤ K * ∫ τ in (0 : ℝ)..t, diffSum τ := fun t ht ↦ by
    let rhsDiff (r : ℕ) (τ : ℝ) : ℝ :=
      if r = 1 then (ocFlux a b (c τ) 1 + ∑' n : OcOmega, ocFlux a b (c τ) n.1) -
        (ocFlux a b (c' τ) 1 + ∑' n : OcOmega, ocFlux a b (c' τ) n.1)
      else (ocFlux a b (c τ) r - ocFlux a b (c τ) (r - 1)) -
        (ocFlux a b (c' τ) r - ocFlux a b (c' τ) (r - 1))
    have hrhs_int : ∀ r : OcOmega, IntervalIntegrable (fun τ ↦ |rhsDiff r.1 τ|) volume 0 t :=
      fun r ↦ (((mild_flux_integrable hM ha hb hRates hSol r ht).sub
        (mild_flux_integrable hM ha hb hRates hSol' r ht)).congr fun τ _ ↦ by
          dsimp [rhsDiff]; split_ifs <;> rfl).norm
    have hcoord_le : ∀ r : OcOmega, |c t r.1 - c' t r.1| ≤ ∫ τ in (0 : ℝ)..t, |rhsDiff r.1 τ| :=
      fun r ↦ by
        have hdom : t ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨ht, ENNReal.ofReal_lt_top⟩
        have hsub_int : ∫ τ in (0 : ℝ)..t, rhsDiff r.1 τ =
            (∫ τ in (0 : ℝ)..t, if r.1 = 1 then
              ocFlux a b (c τ) 1 + ∑' n : OcOmega, ocFlux a b (c τ) n.1
              else ocFlux a b (c τ) r.1 - ocFlux a b (c τ) (r.1 - 1)) -
            (∫ τ in (0 : ℝ)..t, if r.1 = 1 then
              ocFlux a b (c' τ) 1 + ∑' n : OcOmega, ocFlux a b (c' τ) n.1
              else ocFlux a b (c' τ) r.1 - ocFlux a b (c' τ) (r.1 - 1)) := by
          rw [← intervalIntegral.integral_sub (mild_flux_integrable hM ha hb hRates hSol r ht)
            (mild_flux_integrable hM ha hb hRates hSol' r ht)]
          exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp [rhsDiff]; split_ifs <;> rfl
        have heq : c t r.1 - c' t r.1 = -(∫ τ in (0 : ℝ)..t, rhsDiff r.1 τ) := by
          rw [hsub_int]; by_cases hr1 : r.1 = 1
          · simp only [hr1, ↓reduceIte]
            linarith [(hSol.2.2.2.2.2.2 t hdom).1, (hSol'.2.2.2.2.2.2 t hdom).1]
          · simp only [hr1, ↓reduceIte]; have hr1' : 1 ≤ r.1 := r.2
            linarith [(hSol.2.2.2.2.2.2 t hdom).2 r.1 (by omega),
              (hSol'.2.2.2.2.2.2 t hdom).2 r.1 (by omega)]
        rw [heq, abs_neg]
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun τ ↦ rhsDiff r.1 τ) ht
    have hdom_t : t ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨ht, ENNReal.ofReal_lt_top⟩
    refine (summable_abs_sub_ocInXPlus (hSol.2.1 t hdom_t)
      (hSol'.2.1 t hdom_t)).tsum_le_of_sum_le fun S ↦ ?_
    have hS_int : IntervalIntegrable (fun τ ↦ ∑ r ∈ S, |rhsDiff r.1 τ|) volume 0 t := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hrhs_int a).add ih
    have hint_le : ∫ τ in (0 : ℝ)..t, ∑ r ∈ S, |rhsDiff r.1 τ| ≤
        ∫ τ in (0 : ℝ)..t, K * diffSum τ := by
      refine intervalIntegral.integral_mono_on ht hS_int
        ((hdiff_int t ht).const_mul K) fun τ hτ ↦ ?_
      have hdom : τ ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨hτ.1, ENNReal.ofReal_lt_top⟩
      have hcτ := hSol.2.1 τ hdom; have hc'τ := hSol'.2.1 τ hdom
      have hJ := summable_flux_diff_of_bdd hcτ hc'τ (hm_eq c' hSol' τ hτ.1) hM ha hb
      let sh2 : {r : OcOmega // 2 ≤ r.1} → OcOmega :=
        fun r ↦ ⟨r.1.1 - 1, mem_OcOmega_iff.mpr (by have := r.2; omega)⟩
      have hsh2 : Function.Injective sh2 := fun a₁ b₁ h ↦ by
        have h1 := a₁.2; have h2 := b₁.2; have hval := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (by dsimp [sh2] at hval; omega))
      have hr2_pt : ∀ r : {r : OcOmega // 2 ≤ r.1}, |rhsDiff r.1.1 τ| ≤
          |ocFlux a b (c τ) r.1.1 - ocFlux a b (c' τ) r.1.1| +
            |ocFlux a b (c τ) (sh2 r).1 - ocFlux a b (c' τ) (sh2 r).1| := fun r ↦ by
        have h2 : r.1.1 ≠ 1 := by have := r.2; omega
        rw [show rhsDiff r.1.1 τ = (ocFlux a b (c τ) r.1.1 - ocFlux a b (c' τ) r.1.1) -
            (ocFlux a b (c τ) (sh2 r).1 - ocFlux a b (c' τ) (sh2 r).1) by
            simp only [rhsDiff, ite_eq_right_iff.mpr fun h ↦ absurd h h2, sh2]; ring]
        exact abs_sub _ _
      have hs_rhs2 : Summable fun r : {r : OcOmega // 2 ≤ r.1} ↦ |rhsDiff r.1.1 τ| :=
        Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hr2_pt
          ((hJ.comp_injective Subtype.val_injective).add (hJ.comp_injective hsh2))
      let S1 := S.filter (fun r : OcOmega ↦ r.1 = 1); let S2 := S.filter (fun r : OcOmega ↦ 2 ≤ r.1)
      have hunion : S = S1 ∪ S2 := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter, S1, S2]
        refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        rcases eq_or_lt_of_le (mem_OcOmega_iff.mp r.2) with h1 | h2
        exacts [Or.inl ⟨h, h1.symm⟩, Or.inr ⟨h, by omega⟩]
      have hS1_le : ∑ r ∈ S1, |rhsDiff r.1 τ| ≤ |rhsDiff 1 τ| := by
        let o1 : OcOmega := ⟨1, mem_OcOmega_iff.mpr le_rfl⟩
        by_cases h1 : o1 ∈ S
        · have : S1 = {o1} := by
            ext r; simp only [S1, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ ↦ Subtype.ext h, fun h ↦ ⟨h ▸ h1, congrArg Subtype.val h⟩⟩
          rw [this, Finset.sum_singleton]
        · have : S1 = ∅ := Finset.eq_empty_of_forall_notMem fun r hr ↦
            have hm := Finset.mem_filter.mp hr; h1 ((Subtype.ext hm.2 : r = o1) ▸ hm.1)
          rw [this, Finset.sum_empty]; exact abs_nonneg _
      have hS2_eq : ∑ r ∈ S2, |rhsDiff r.1 τ| =
          ∑ r ∈ S.subtype (fun r : OcOmega ↦ 2 ≤ r.1), |rhsDiff r.1.1 τ| :=
        (Finset.sum_subtype_eq_sum_filter (s := S) (p := fun r : OcOmega ↦ 2 ≤ r.1)
          fun r : OcOmega ↦ |rhsDiff r.1 τ|).symm
      have hr2_eq : (∑' r : {r : OcOmega // 2 ≤ r.1}, |rhsDiff r.1.1 τ|) =
          ∑' r : {r : OcOmega // 2 ≤ r.1},
            |(ocFlux a b (c τ) r.1.1 - ocFlux a b (c τ) (r.1.1 - 1)) -
              (ocFlux a b (c' τ) r.1.1 - ocFlux a b (c' τ) (r.1.1 - 1))| :=
        tsum_congr fun r ↦ by
          have h2 : r.1.1 ≠ 1 := by have := r.2; omega
          dsimp [rhsDiff]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      have hS_split : ∑ r ∈ S, |rhsDiff r.1 τ| ≤
          |rhsDiff 1 τ| + ∑ r ∈ S.subtype (fun r : OcOmega ↦ 2 ≤ r.1), |rhsDiff r.1.1 τ| := by
        conv_lhs => rw [hunion, Finset.sum_union
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
        rw [← hS2_eq]; exact add_le_add hS1_le le_rfl
      exact (hS_split.trans (add_le_add le_rfl
        ((hs_rhs2.sum_le_tsum _ fun _ _ ↦ abs_nonneg _).trans_eq hr2_eq))).trans
        (constBD_diff_rhs_le hcτ hc'τ (hm_eq c hSol τ hτ.1) (hm_eq c' hSol' τ hτ.1) hM ha hb)
    exact ((Finset.sum_le_sum fun r _ ↦ hcoord_le r).trans_eq
      (intervalIntegral.integral_finsetSum (fun r _ ↦ hrhs_int r)).symm).trans
      (hint_le.trans_eq (intervalIntegral.integral_const_mul K diffSum))
  have hiter : ∀ k : ℕ, ∀ t ≥ 0, diffSum t ≤ (2 * ρ) * ((K * t) ^ k / (k.factorial : ℝ)) := by
    intro k; induction k with
    | zero => intro t ht; simpa using hdiff_le2rho t ht
    | succ k ih =>
      intro t ht
      exact (hdiff_le t ht).trans (iter_pow_step hK0 ht k (hdiff_int t ht) fun τ hτ ↦ ih τ hτ.1)
  intro t ht r hr
  have hzero : diffSum t = 0 := le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (K * t)).const_mul (2 * ρ) |>.trans_eq
      (by rw [mul_zero])) (Eventually.of_forall fun k ↦ hiter k t ht))
    (tsum_nonneg fun _ ↦ abs_nonneg _)
  have hdom : t ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨ht, ENNReal.ofReal_lt_top⟩
  have hle := (summable_abs_sub_ocInXPlus (hSol.2.1 t hdom) (hSol'.2.1 t hdom)).le_tsum
    ⟨r, mem_OcOmega_iff.mpr hr⟩ fun _ _ ↦ abs_nonneg _
  change |c t r - c' t r| ≤ diffSum t at hle; rw [hzero] at hle
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hle)).symm

/-- Concrete unconditional non-vacuity witness for Theorem 3.10 (`longtimeSlemrod`):
for any $z_s > 0$ and $\rho \ge 0$, the constant-coagulation Becker--Döring system
$a_r \equiv 1$ with Kelvin partition function `normKelvinQ zs` satisfies every hypothesis of
Theorem 3.10 including uniqueness of global mild solutions, so its unique global mild solution
with pure-monomer initial state `ocMonomerInit ρ` converges coordinatewise to
$z_*^i (\mathrm{normKelvinQ}\,z_s)_i$ where
$z_* = \mathrm{ocLimitFugacity}\,(\mathrm{normKelvinQ}\,z_s)\,z_s\,\rho$. -/
theorem constBD_longtimeSlemrod_witness {zs ρ : ℝ} (hzs : 0 < zs) (hρ : 0 ≤ ρ) :
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun r ↦ if r ≤ 1 then 1 else normKelvinQ zs (r - 1) / normKelvinQ zs r
    ∃ c : ℝ → ℕ → ℝ,
      OcIsGlobalMildSolution a b (ocMonomerInit ρ) c ∧
      (∀ c' : ℝ → ℕ → ℝ, OcIsGlobalMildSolution a b (ocMonomerInit ρ) c' →
        ∀ t ≥ 0, ∀ r ≥ 1, c' t r = c t r) ∧
      (∀ i ≥ 1, Tendsto (fun t ↦ c t i) atTop
        (nhds ((ocLimitFugacity (normKelvinQ zs) zs ρ) ^ i * normKelvinQ zs i))) := by
  intro a b
  obtain ⟨hPos, hBd, hDB⟩ := constBD_rates_bounds hzs
  let M : ℝ := max 1 (zs * Real.exp 1)
  have hBdM : ∀ r ≥ 1, a r ≤ M ∧ b r ≤ M :=
    fun r hr ↦ ⟨(hBd r hr).1.trans (le_max_left _ _), (hBd r hr).2⟩
  have hSub : ∃ C : ℝ, ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ) :=
    ⟨M, fun r hr ↦ ⟨(hBdM r hr).1.trans (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast hr)), (hBdM r hr).2.trans (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast hr))⟩⟩
  have hImp : HasImprovedOcCond a (normKelvinQ zs) zs :=
    ⟨(osc_hasImprovedOcCond (α := 0) ⟨le_rfl, zero_le_one⟩ hzs).1, 1 / 24, by norm_num,
      fun k hk r r' hr1 hr3k hr'1 hkr' ↦ by
        dsimp [a]
        calc (1 / 24 : ℝ) * (1 / (r' : ℝ)) = 1 / (24 * (r' : ℝ)) := by ring
          _ ≤ 1 / ((r + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast (by omega : r + 1 ≤ 24 * r'))⟩
  obtain ⟨hx0, hm⟩ := ocInXPlus_ocMonomerInit hρ
  obtain ⟨c, hSol, _, _⟩ := longtime_ocBD_new (fun r hr ↦ (hPos r hr).1)
    ⟨1, fun r hr ↦ le_mul_of_one_le_right zero_le_one (by exact_mod_cast hr)⟩ hDB hzs hImp hx0
  have hUniq : ∀ c' : ℝ → ℕ → ℝ, OcIsGlobalMildSolution a b (ocMonomerInit ρ) c' →
      ∀ t ≥ 0, ∀ r ≥ 1, c' t r = c t r := fun c' hc' ↦
    bounded_unique_global_mild_solution hPos hBdM hSol hc'
  refine ⟨c, hSol, hUniq, ?_⟩
  simpa [hm] using longtimeSlemrod hPos hSub hDB hzs (tendsto_normKelvinQ_root hzs)
    (constBD_hasSlemrodMonoBound hzs) hx0 hSol hUniq

end Papers.arxiv_2609_29891
