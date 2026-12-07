module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30118.UpperBoundMoments
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv

/-!
# Canonical Impossibility Upper Bound and Worst-Case $1/2$ Asymptotics

This module formalizes the canonical common-decay, equal-length upper bound (`\label{cor:upper}`,
Theorem 1) and worst-case $1/2$ barrier asymptotics (`\label{cor:worst}`, Corollary 2) under
standard Lean axioms (`common_decay.tex`, Section 3; `proof_upper.tex`, Appendix A.2).

## Main declarations

- `Papers.arxiv_2606_30118.tendsto_canonicalThresholdBound_atTop`,
  `Papers.arxiv_2606_30118.antitoneOn_asymptoticThresholdBound`,
  `Papers.arxiv_2606_30118.tendsto_asymptoticThresholdBound_nhdsLT_one`,
  `Papers.arxiv_2606_30118.tendsto_canonicalThresholdBound_joint_one_half`.
- `Papers.arxiv_2606_30118.tendsto_twoPointCRBound_canonical_le_of_mul_tendsto_zero`,
  `Papers.arxiv_2606_30118.tendsto_twoPointCRBound_canonical_le_of_mul_tendsto_atTop`.
- `Papers.arxiv_2606_30118.thm_upper_canonical`,
  `Papers.arxiv_2606_30118.thm_upper_canonical_tieBreak`.

## Source correspondence

- `common_decay.tex` (Section 3, Theorem 1 and Corollary 2) & `proof_upper.tex` (Appendix A.2):
  all declarations in this module.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_30118

/-! ### Worst-case asymptotics and the $1 / 2$ barrier (Corollary 2) -/

/-- Part 1 of Corollary 2 (`common_decay.tex`, Eq. (195)): for any fixed decay factor $g \in [0,
1)$, $\lim_{S \to \infty} U_S(g) = U_\infty(g)$. -/
theorem tendsto_canonicalThresholdBound_atTop {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    Tendsto (fun S : ℕ ↦ canonicalThresholdBound g S) atTop (𝓝 (asymptoticThresholdBound g)) := by
  have hgne : g ≠ 1 := ne_of_lt hg1
  have hpow : Tendsto (fun S : ℕ ↦ g ^ S) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg1
  have h1pow : Tendsto (fun S : ℕ ↦ 1 - g ^ S) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  have hr : Tendsto (fun S : ℕ ↦ (1 - g) / (1 - g ^ S)) atTop (𝓝 (1 - g)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 1 - g)).mul (h1pow.inv₀ one_ne_zero)
  have hexp_r : Tendsto (fun S : ℕ ↦ Real.exp (-((1 - g) / (1 - g ^ S)))) atTop
      (𝓝 (Real.exp (-(1 - g)))) := (Real.continuous_exp.tendsto _).comp hr.neg
  have hprod0 : Tendsto
      (fun S : ℕ ↦ g ^ S * Real.exp (-(S : ℝ) * ((1 - g) / (1 - g ^ S)))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun S ↦ ?_) (Eventually.of_forall fun S ↦ ?_) hpow
    · exact mul_nonneg (pow_nonneg hg0 S) (Real.exp_pos _).le
    · have hr0 : 0 ≤ (1 - g) / (1 - g ^ S) :=
        div_nonneg (by linarith) (sub_nonneg.mpr (pow_le_one₀ hg0 hg1.le))
      have hSr0 : 0 ≤ (S : ℝ) * ((1 - g) / (1 - g ^ S)) := mul_nonneg (Nat.cast_nonneg S) hr0
      exact mul_le_of_le_one_right (pow_nonneg hg0 S) (Real.exp_le_one_iff.mpr (by linarith))
  have hnum : Tendsto (fun S : ℕ ↦ (1 - g ^ S * Real.exp (-(S : ℝ) * ((1 - g) / (1 - g ^ S)))) *
        (1 - Real.exp (-((1 - g) / (1 - g ^ S))))) atTop (𝓝 (1 - Real.exp (-(1 - g)))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hprod0).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_r)
  have hden_ne : 1 - g * Real.exp (-(1 - g)) ≠ 0 := by
    have hexp1 : Real.exp (-(1 - g)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith [hg1, mul_le_of_le_one_right hg0 hexp1]
  have hden : Tendsto (fun S : ℕ ↦ 1 - g * Real.exp (-((1 - g) / (1 - g ^ S))))
      atTop (𝓝 (1 - g * Real.exp (-(1 - g)))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hexp_r)
  have hfun : (fun S : ℕ ↦ canonicalThresholdBound g S) =
      fun S : ℕ ↦ (1 - g ^ S * Real.exp (-(S : ℝ) * ((1 - g) / (1 - g ^ S)))) *
        (1 - Real.exp (-((1 - g) / (1 - g ^ S)))) /
        (1 - g * Real.exp (-((1 - g) / (1 - g ^ S)))) :=
    funext (canonicalThresholdBound_of_ne_one hgne)
  rw [hfun, asymptoticThresholdBound_def]; exact hnum.div hden hden_ne

/-- Part 2 of Corollary 2 (`common_decay.tex`, line 201): $U_\infty(g)$ is non-increasing on $[0,
1)$. -/
theorem antitoneOn_asymptoticThresholdBound :
    AntitoneOn asymptoticThresholdBound (Ico 0 1) := by
  have hden_pos : ∀ g ∈ Ico (0 : ℝ) 1, 0 < 1 - g * Real.exp (-(1 - g)) := by
    intro g hg; have hexp1 : Real.exp (-(1 - g)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hg.2])
    linarith [hg.2, mul_le_of_le_one_right hg.1 hexp1]
  have hd : ∀ g ∈ Ico (0 : ℝ) 1, HasDerivAt asymptoticThresholdBound
        (Real.exp (-(1 - g)) * (g - Real.exp (-(1 - g))) /
          (1 - g * Real.exp (-(1 - g))) ^ 2) g := by
    intro g hg
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 - t)) 1 g := by
      convert ((hasDerivAt_const g (1 : ℝ)).sub (hasDerivAt_id' g)).neg using 1; ring
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(1 - t)))
        (0 - Real.exp (-(1 - g)) * 1) g := (hasDerivAt_const g (1 : ℝ)).sub h1.exp
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - t * Real.exp (-(1 - t)))
        (0 - (1 * Real.exp (-(1 - g)) + g * (Real.exp (-(1 - g)) * 1))) g :=
      (hasDerivAt_const g (1 : ℝ)).sub ((hasDerivAt_id' g).mul h1.exp)
    have hfun : asymptoticThresholdBound = fun t ↦
        (1 - Real.exp (-(1 - t))) / (1 - t * Real.exp (-(1 - t))) :=
      funext asymptoticThresholdBound_def
    rw [hfun]
    convert HasDerivAt.div hnum hden (ne_of_gt (hden_pos g hg)) using 1; ring
  have hdiff : DifferentiableOn ℝ asymptoticThresholdBound (Ico 0 1) :=
    fun g hg ↦ (hd g hg).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hdiff.continuousOn
    (hdiff.mono interior_subset) fun g hg ↦ ?_
  have hg' : g ∈ Ico (0 : ℝ) 1 := interior_subset hg; rw [(hd g hg').deriv]
  have hle : g ≤ Real.exp (-(1 - g)) := by have := Real.add_one_le_exp (-(1 - g)); linarith
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle)) (sq_nonneg _)

/-- Part 3 of Corollary 2 (`common_decay.tex`, Eq. (204)): $\lim_{g \uparrow 1} U_\infty(g) = 1 /
2$. -/
theorem tendsto_asymptoticThresholdBound_nhdsLT_one :
    Tendsto asymptoticThresholdBound (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have h1 : ∀ g : ℝ, HasDerivAt (fun t : ℝ ↦ -(1 - t)) 1 g := fun g ↦ by
    convert ((hasDerivAt_const g (1 : ℝ)).sub (hasDerivAt_id' g)).neg using 1; ring
  have hd1 : HasDerivAt (fun g : ℝ ↦ 1 - Real.exp (-(1 - g))) (-1) 1 := by
    convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (h1 1).exp using 1; simp
  have hd2 : HasDerivAt (fun g : ℝ ↦ 1 - g * Real.exp (-(1 - g))) (-2) 1 := by
    convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id' 1).mul (h1 1).exp) using 1
    simp; ring
  have hsub : Iio (1 : ℝ) ⊆ ({1} : Set ℝ)ᶜ := fun _ hg ↦ ne_of_lt hg
  have hs1 := (hasDerivAt_iff_tendsto_slope.mp hd1).mono_left (nhdsWithin_mono 1 hsub)
  have hs2 := (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left (nhdsWithin_mono 1 hsub)
  have hquot : Tendsto (fun g : ℝ ↦ slope (fun t : ℝ ↦ 1 - Real.exp (-(1 - t))) 1 g /
        slope (fun t : ℝ ↦ 1 - t * Real.exp (-(1 - t))) 1 g)
      (𝓝[<] 1) (𝓝 ((-1) / (-2))) := hs1.div hs2 (by norm_num)
  rw [show (-1 : ℝ) / (-2) = 1 / 2 by norm_num] at hquot; refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g (hg : g < 1)
  have hne : g - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hg)
  simp only [slope_def_field, sub_self, neg_zero, Real.exp_zero, mul_one, sub_zero,
    asymptoticThresholdBound_def]; field_simp

/-- Part 4 of Corollary 2 (`common_decay.tex`, lines 209–210): along any joint limit $g_k \in [0,
1)$ with $g_k \to 1$ and $g_k^{S_k} \to 0$, $\lim_{k \to \infty} U_{S_k}(g_k) = 1 / 2$. -/
theorem tendsto_canonicalThresholdBound_joint_one_half {g : ℕ → ℝ} {S : ℕ → ℕ}
    (hg0 : ∀ k, 0 ≤ g k) (hg1 : ∀ k, g k < 1) (hg_lim : Tendsto g atTop (𝓝 1))
    (hpow : Tendsto (fun k ↦ (g k) ^ (S k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ canonicalThresholdBound (g k) (S k)) atTop (𝓝 (1 / 2)) := by
  set r : ℕ → ℝ := fun k ↦ (1 - g k) / (1 - (g k) ^ (S k))
  have h1pow : Tendsto (fun k ↦ 1 - (g k) ^ (S k)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hnum : Tendsto (fun k ↦ 1 - g k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hg_lim
    dsimp [r]; rw [← zero_div (1 : ℝ)]; exact hnum.div h1pow one_ne_zero
  have hr_pos : ∀ᶠ k in atTop, 0 < r k :=
    (h1pow.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun k hk ↦
      div_pos (sub_pos.mpr (hg1 k)) hk
  have hr_nhds : Tendsto r atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_lim, hr_pos.mono fun _ hk ↦ ne_of_gt hk⟩
  have hd_exp : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' 0).neg.exp using 1; simp
  have hslope : Tendsto (fun k ↦ (1 - Real.exp (-r k)) / r k) atTop (𝓝 1) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hd_exp).comp hr_nhds).congr fun k ↦ by
      simp [smul_eq_mul, div_eq_inv_mul]
  have hprod0 : Tendsto (fun k ↦ (g k) ^ (S k) * Real.exp (-(S k : ℝ) * r k)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ ?_) (hr_pos.mono fun k hk ↦ ?_) hpow
    · exact mul_nonneg (pow_nonneg (hg0 k) _) (Real.exp_pos _).le
    · have h0 : 0 ≤ (S k : ℝ) * r k := mul_nonneg (Nat.cast_nonneg _) hk.le
      exact mul_le_of_le_one_right (pow_nonneg (hg0 k) _) (Real.exp_le_one_iff.mpr (by linarith))
  have hnum : Tendsto
      (fun k ↦ (1 - (g k) ^ (S k) * Real.exp (-(S k : ℝ) * r k)) * ((1 - Real.exp (-r k)) / r k))
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hprod0).mul hslope
  have hexp_r : Tendsto (fun k ↦ Real.exp (-r k)) atTop (𝓝 1) := by
    rw [← Real.exp_zero]; exact (Real.continuous_exp.tendsto 0).comp (by simpa using hr_lim.neg)
  have hden : Tendsto (fun k ↦ (1 - Real.exp (-r k)) / r k + (1 - (g k) ^ (S k)) * Real.exp (-r k))
      atTop (𝓝 2) := by
    rw [show (2 : ℝ) = 1 + 1 * 1 by norm_num]
    exact hslope.add (h1pow.mul hexp_r)
  refine (hnum.div hden (by norm_num)).congr' ?_
  filter_upwards [hr_pos, h1pow.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hrk h1k
  have hgne : g k ≠ 1 := ne_of_lt (hg1 k); have hrne : r k ≠ 0 := ne_of_gt hrk
  have h1ne : 1 - (g k) ^ (S k) ≠ 0 := ne_of_gt h1k; rw [canonicalThresholdBound_of_ne_one hgne]
  have hgk : 1 - g k * Real.exp (-r k) =
      1 - Real.exp (-r k) + r k * (1 - g k ^ S k) * Real.exp (-r k) := by
    dsimp [r]; field_simp; ring
  change ((1 - g k ^ S k * Real.exp (-(S k : ℝ) * r k)) * ((1 - Real.exp (-r k)) / r k)) /
      ((1 - Real.exp (-r k)) / r k + (1 - g k ^ S k) * Real.exp (-r k)) =
    (1 - g k ^ S k * Real.exp (-(S k : ℝ) * r k)) * (1 - Real.exp (-r k)) /
      (1 - g k * Real.exp (-r k))
  rw [hgk]; field_simp

/-! ### Fixed-$y_{\widetilde{\gamma}}$ asymptotic bounds and Probability-space Theorem 1 -/

private theorem tendsto_N_cast_canonical {S : ℕ} (hS : 0 < S) {m : ℕ → ℕ}
    (hm : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ ((S * m k : ℕ) : ℝ)) atTop atTop := by
  simpa only [Nat.cast_mul] using Tendsto.const_mul_atTop (Nat.cast_pos.mpr hS) hm

private theorem tendsto_lam_canonical {S : ℕ} (hS : 0 < S) {m : ℕ → ℕ}
    (hm : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop) :
    ∀ s < S, Tendsto (fun k ↦ (m k : ℝ) / ((S * m k : ℕ) : ℝ)) atTop (𝓝 ((S : ℝ)⁻¹)) := by
  intro _ _; refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with k hmk
  have hmne : (m k : ℝ) ≠ 0 := hmk.ne'; have hSne : (S : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS).ne'
  push_cast; field_simp

/-- Fixed-`y₀ = canonicalHardValue g S` asymptotic upper bound when `m k → ∞` and `(S * m k) *
p k → 0` (`common_decay.tex`, Step 3; `proof_upper.tex`, lines 375–385). -/
theorem tendsto_twoPointCRBound_canonical_le_of_mul_tendsto_zero {g : ℝ} (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) {S : ℕ} (hS : 0 < S) {m : ℕ → ℕ} {p : ℕ → ℝ}
    (hm : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hxp : Tendsto (fun k ↦ ((S * m k : ℕ) : ℝ) * p k) atTop (𝓝 0)) :
    ∀ b : ℝ, canonicalThresholdBound g S < b →
      ∀ᶠ k in atTop, twoPointCRBound (fun _ ↦ g) (fun _ ↦ m k) S (S * m k)
        (canonicalHardValue g S) (p k) < b := by
  set y0 := canonicalHardValue g S
  have hy0 : 0 ≤ y0 := canonicalHardValue_nonneg hg0 hg1 hS
  have hcg : 0 < canonicalDecayAvg g S := canonicalDecayAvg_pos hg0 hS
  have hM : Tendsto (fun k ↦ twoPointProphetMax (fun _ ↦ g) (fun _ ↦ m k) S (S * m k) y0)
      atTop (𝓝 (y0 + canonicalDecayAvg g S)) :=
    tendsto_twoPointProphetMax_canonical hg0 hS hm hy0
  have hup_lim : Tendsto (fun k ↦ (1 + y0 * (((S * m k : ℕ) : ℝ) * p k)) *
        canonicalDecayAvg g S / twoPointProphetMax (fun _ ↦ g) (fun _ ↦ m k) S (S * m k) y0)
      atTop (𝓝 (canonicalDecayAvg g S / (y0 + canonicalDecayAvg g S))) := by
    have hnum : Tendsto (fun k ↦ (1 + y0 * (((S * m k : ℕ) : ℝ) * p k)) * canonicalDecayAvg g S)
        atTop (𝓝 (canonicalDecayAvg g S)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := y0)).mul hxp)).mul_const (canonicalDecayAvg g S))
    exact hnum.div hM (by linarith)
  have hle_sum : ∀ k, 0 < m k →
      ∑ s ∈ Finset.range S, cumDecay (fun _ ↦ g) s * ((m k : ℝ) / ((S * m k : ℕ) : ℝ)) =
        canonicalDecayAvg g S := fun k hmk ↦ by
    have hmne : (m k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmk).ne'
    have hSne : (S : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS).ne'
    rw [canonicalDecayAvg_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [cumDecay_const, Nat.cast_mul]; field_simp
  intro b hb
  have hlim_lt : canonicalDecayAvg g S / (y0 + canonicalDecayAvg g S) < b :=
    lt_of_le_of_lt (canonicalDecayAvg_div_add_le_canonicalThresholdBound hg0 hg1 hS) hb
  filter_upwards [hm.eventually_gt_atTop 0, hup_lim.eventually (gt_mem_nhds hlim_lt)]
    with k hmk_r hupper
  have hmk : 0 < m k := Nat.cast_pos.mp hmk_r
  have hN_pos : 0 < S * m k := Nat.mul_pos hS hmk
  have hM_nn : 0 ≤ twoPointProphetMax (fun _ ↦ g) (fun _ ↦ m k) S (S * m k) y0 :=
    twoPointProphetMax_nonneg _ _ _ _ hy0
  rcases eq_or_lt_of_le (hp0 k) with hp_zero | hp_pos
  · rw [← hp_zero, twoPointCRBound_zero]
    have h0 : 0 ≤ canonicalDecayAvg g S / (y0 + canonicalDecayAvg g S) := by positivity
    linarith
  · rw [twoPointCRBound_def]
    have hlin := twoPointThresholdUpperBound_le_linear (fun _ ↦ hg0) (fun _ ↦ m k) S hN_pos
      hy0 hp_pos (hp1 k)
    rw [hle_sum k hmk] at hlin
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hlin hM_nn) hupper

/-- Fixed-`y₀ = canonicalHardValue g S` asymptotic upper bound when `m k → ∞` and `(S * m k) *
p k → ∞` (`common_decay.tex`, Step 3; `proof_upper.tex`, lines 375–385). -/
theorem tendsto_twoPointCRBound_canonical_le_of_mul_tendsto_atTop {g : ℝ} (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) {S : ℕ} (hS : 0 < S) {m : ℕ → ℕ} {p : ℕ → ℝ}
    (hm : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop) (hp1 : ∀ k, p k ≤ 1)
    (hxp : Tendsto (fun k ↦ ((S * m k : ℕ) : ℝ) * p k) atTop atTop) :
    ∀ b : ℝ, canonicalThresholdBound g S < b →
      ∀ᶠ k in atTop, twoPointCRBound (fun _ ↦ g) (fun _ ↦ m k) S (S * m k)
        (canonicalHardValue g S) (p k) < b := by
  set y0 := canonicalHardValue g S
  have hy0 : 0 ≤ y0 := canonicalHardValue_nonneg hg0 hg1 hS
  have hcg : 0 < canonicalDecayAvg g S := canonicalDecayAvg_pos hg0 hS
  have hSr : 0 < (S : ℝ) := Nat.cast_pos.mpr hS
  have hmp_top : Tendsto (fun k ↦ (m k : ℝ) * p k) atTop atTop := by
    have h1 : Tendsto (fun k ↦ (S : ℝ)⁻¹ * (((S * m k : ℕ) : ℝ) * p k)) atTop atTop :=
      Tendsto.const_mul_atTop (inv_pos.mpr hSr) hxp
    refine h1.congr fun k ↦ ?_
    have hSne : (S : ℝ) ≠ 0 := hSr.ne'
    push_cast; field_simp
  have hM : Tendsto (fun k ↦ twoPointProphetMax (fun _ ↦ g) (fun _ ↦ m k) S (S * m k) y0)
      atTop (𝓝 (y0 + canonicalDecayAvg g S)) :=
    tendsto_twoPointProphetMax_canonical hg0 hS hm hy0
  have h0_lim : Tendsto (fun k ↦ (((S * m k : ℕ) : ℝ) * p k)⁻¹ + y0) atTop (𝓝 y0) := by
    simpa using (tendsto_inv_atTop_zero.comp hxp).add (tendsto_const_nhds (x := y0))
  have htail_lim : Tendsto (fun k ↦ ∑ s ∈ Finset.Ico 1 S,
      (cumDecay (fun _ ↦ g) s * (((S * m k : ℕ) : ℝ) * p k)⁻¹ + cumDecay (fun _ ↦ g) s * y0) *
        Real.exp (-((m k : ℝ) * p k))) atTop (𝓝 0) := by
    have hsum_c : (∑ s ∈ Finset.Ico 1 S, cumDecay (fun _ ↦ g) s * 0) = 0 := by simp
    rw [← hsum_c]
    refine tendsto_finsetSum _ fun s _ ↦ ?_
    have h1 : Tendsto (fun k ↦ cumDecay (fun _ ↦ g) s * (((S * m k : ℕ) : ℝ) * p k)⁻¹ +
        cumDecay (fun _ ↦ g) s * y0) atTop (𝓝 (cumDecay (fun _ ↦ g) s * y0)) := by
      simpa using (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hxp)).add tendsto_const_nhds
    have hexp : Tendsto (fun k ↦ Real.exp (-((m k : ℝ) * p k))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hmp_top)
    simpa using h1.mul hexp
  have hup_lim : Tendsto (fun k ↦ (((((S * m k : ℕ) : ℝ) * p k)⁻¹ + y0) + ∑ s ∈ Finset.Ico 1 S,
        (cumDecay (fun _ ↦ g) s * (((S * m k : ℕ) : ℝ) * p k)⁻¹ + cumDecay (fun _ ↦ g) s * y0) *
          Real.exp (-((m k : ℝ) * p k))) /
        twoPointProphetMax (fun _ ↦ g) (fun _ ↦ m k) S (S * m k) y0)
      atTop (𝓝 (y0 / (y0 + canonicalDecayAvg g S))) := by
    have hnum := h0_lim.add htail_lim
    rw [add_zero] at hnum
    exact (hnum.div hM (by linarith)).congr fun _ ↦ rfl
  intro b hb
  have hlim_lt : y0 / (y0 + canonicalDecayAvg g S) < b :=
    lt_of_le_of_lt (canonicalHardValue_div_add_le_canonicalThresholdBound hg0 hg1 hS) hb
  filter_upwards [hm.eventually_gt_atTop 0, hxp.eventually_gt_atTop 0,
    hup_lim.eventually (gt_mem_nhds hlim_lt)] with k hmk_r hkxp hupper
  have hmk : 0 < m k := Nat.cast_pos.mp hmk_r
  have hN_pos : 0 < S * m k := Nat.mul_pos hS hmk
  have hNr_pos : 0 < ((S * m k : ℕ) : ℝ) := Nat.cast_pos.mpr hN_pos
  have hp_pos : 0 < p k := pos_of_mul_pos_right hkxp hNr_pos.le
  have h1p0 : 0 ≤ 1 - p k := sub_nonneg.mpr (hp1 k)
  have hM_nn : 0 ≤ twoPointProphetMax (fun _ ↦ g) (fun _ ↦ m k) S (S * m k) y0 :=
    twoPointProphetMax_nonneg _ _ _ _ hy0
  have h_ub : twoPointThresholdUpperBound (fun _ ↦ g) (fun _ ↦ m k) S (S * m k) y0 (p k) ≤
      ((((S * m k : ℕ) : ℝ) * p k)⁻¹ + y0) + ∑ s ∈ Finset.Ico 1 S,
        (cumDecay (fun _ ↦ g) s * (((S * m k : ℕ) : ℝ) * p k)⁻¹ + cumDecay (fun _ ↦ g) s * y0) *
          Real.exp (-((m k : ℝ) * p k)) := by
    rw [twoPointThresholdUpperBound_def, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hS]
    refine add_le_add ?_ (Finset.sum_le_sum fun s hs ↦ ?_)
    · simp only [cumDecay_zero]
      have h1pow : (1 - (1 - p k) ^ m k) ≤ 1 := by
        linarith [pow_nonneg h1p0 (m k)]
      have hterm0 : 0 ≤ (1 : ℝ) / ((S * m k : ℕ) : ℝ) + 1 * y0 * p k := by positivity
      calc
        ((1 : ℝ) / ((S * m k : ℕ) : ℝ) + 1 * y0 * p k) *
            (1 - p k) ^ cumPhaseLen (fun _ ↦ m k) 0 * ((1 - (1 - p k) ^ m k) / p k)
          ≤ ((1 : ℝ) / ((S * m k : ℕ) : ℝ) + 1 * y0 * p k) * 1 * (1 / p k) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hterm0)
              (div_le_div_of_nonneg_right h1pow hp_pos.le)
              (div_nonneg (sub_nonneg.mpr (pow_le_one₀ h1p0 (by linarith))) hp_pos.le)
              (mul_nonneg hterm0 zero_le_one)
            simp
        _ = (((S * m k : ℕ) : ℝ) * p k)⁻¹ + y0 := by
            have hNne : ((S * m k : ℕ) : ℝ) ≠ 0 := hNr_pos.ne'
            have hpne : p k ≠ 0 := hp_pos.ne'
            field_simp
    · have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hΓ : 0 ≤ cumDecay (fun _ ↦ g) s := cumDecay_nonneg (fun _ ↦ hg0) s
      have h1pow_le : (1 - (1 - p k) ^ m k) / p k ≤ 1 / p k :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg h1p0 (m k)]) hp_pos.le
      have hpow_le : (1 - p k) ^ cumPhaseLen (fun _ ↦ m k) s ≤ (1 - p k) ^ (m k) := by
        rw [cumPhaseLen_const]
        exact pow_le_pow_of_le_one h1p0 (by linarith [hp_pos]) (Nat.le_mul_of_pos_left (m k) hs1)
      have hexp_le : (1 - p k) ^ (m k) ≤ Real.exp (-((m k : ℝ) * p k)) := by
        calc
          (1 - p k) ^ (m k) ≤ (Real.exp (-p k)) ^ (m k) :=
            pow_le_pow_left₀ h1p0 (Real.one_sub_le_exp_neg _) _
          _ = Real.exp (-((m k : ℝ) * p k)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hterm0 : 0 ≤ cumDecay (fun _ ↦ g) s / ((S * m k : ℕ) : ℝ) +
          cumDecay (fun _ ↦ g) s * y0 * p k := by positivity
      calc
        (cumDecay (fun _ ↦ g) s / ((S * m k : ℕ) : ℝ) + cumDecay (fun _ ↦ g) s * y0 * p k) *
            (1 - p k) ^ cumPhaseLen (fun _ ↦ m k) s * ((1 - (1 - p k) ^ m k) / p k)
          ≤ (cumDecay (fun _ ↦ g) s / ((S * m k : ℕ) : ℝ) +
              cumDecay (fun _ ↦ g) s * y0 * p k) * Real.exp (-((m k : ℝ) * p k)) * (1 / p k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hpow_le.trans hexp_le) hterm0) h1pow_le
              (div_nonneg (sub_nonneg.mpr (pow_le_one₀ h1p0 (by linarith [hp_pos]))) hp_pos.le)
              (by positivity)
        _ = (cumDecay (fun _ ↦ g) s * (((S * m k : ℕ) : ℝ) * p k)⁻¹ +
              cumDecay (fun _ ↦ g) s * y0) * Real.exp (-((m k : ℝ) * p k)) := by
            have hNne : ((S * m k : ℕ) : ℝ) ≠ 0 := hNr_pos.ne'
            have hpne : p k ≠ 0 := hp_pos.ne'
            field_simp
  rw [twoPointCRBound_def]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right h_ub hM_nn) hupper

/-- **Theorem 1** (`common_decay.tex`): for $S \ge 1$, $g \in [0, 1]$, and
phase lengths $m_k \to \infty$, the **single** hard parameter $y_0 = \mathrm{canonicalHardValue}\ g\
S$ (independent of $p_k$) defines a two-point reward family $X_k$ on
`twoPointUniformMeasure (1 / (S * m_k)^2)` that realizes every $p_k \in [0, 1]$ eventually via a
tie-breaking policy and satisfies $\limsup_{k \to \infty} \mathrm{CR}_{S m_k}(A_k) \le
\mathrm{canonicalThresholdBound}\ g\ S$ for **every** threshold-process sequence $A_k$. -/
theorem thm_upper_canonical {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {S : ℕ} (hS : 0 < S)
    {m : ℕ → ℕ} (hm : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop) :
    let y₀ := canonicalHardValue g S
    let μ := fun k ↦ twoPointUniformMeasure (1 / ((S * m k : ℕ) : ℝ) ^ 2)
    let E := twoPointCanonicalRareEvent
    let X := fun k ↦ twoPointDecayedReward (fun _ ↦ g) (fun _ ↦ m k) S (S * m k) y₀ E
    (0 ≤ y₀) ∧ (∀ᶠ k in atTop, y₀ < ((S * m k : ℕ) : ℝ)) ∧
      (∀ᶠ k in atTop, ∀ p ∈ Icc (0 : ℝ) 1, ∃ α₁ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧
        (μ k).real (tieBreakAcceptEvent (twoPointBaseReward E (S * m k) y₀)
          twoPointCanonicalUnif (fun _ ↦ α₁) (fun _ ↦ θ) 0) = p ∧
        IsTwoPointThresholdProcess (μ k) (S * m k) p E
          (tieBreakAcceptEvent (twoPointBaseReward E (S * m k) y₀)
            twoPointCanonicalUnif (fun _ ↦ α₁) (fun _ ↦ θ))) ∧
      (∀ (p : ℕ → ℝ) (A : ℕ → ℕ → Set (ℕ → Bool × ℝ)),
        (∀ k, p k ∈ Icc (0 : ℝ) 1) →
        (∀ᶠ k in atTop, IsTwoPointThresholdProcess (μ k) (S * m k) (p k) E (A k)) →
        Filter.limsup (fun k ↦ competitiveRatio (μ k) (X k) (S * m k)
          (firstAcceptTime (A k) (S * m k))) atTop ≤ canonicalThresholdBound g S) := by
  intro y₀ μ E X
  have hy₀_nn : 0 ≤ y₀ := canonicalHardValue_nonneg hg0 hg1 hS
  have hN_top := tendsto_N_cast_canonical hS hm
  have hy_lt : ∀ᶠ k in atTop, y₀ < ((S * m k : ℕ) : ℝ) := hN_top.eventually_gt_atTop y₀
  refine ⟨hy₀_nn, hy_lt, ?_, fun p A hp hA ↦ ?_⟩
  · filter_upwards [hN_top.eventually_ge_atTop 2, hy_lt] with k hkN hyn
    have hkN_nat : 2 ≤ S * m k := by exact_mod_cast hkN
    intro q hq
    rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
    · refine ⟨((S * m k : ℕ) : ℝ) + 1, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · have hev : (μ k).real (tieBreakAcceptEvent (twoPointBaseReward E (S * m k) y₀)
            twoPointCanonicalUnif (fun _ ↦ ((S * m k : ℕ) : ℝ) + 1) (fun _ ↦ 0) 0) = 0 := by
          rw [measureReal_tieBreakAcceptEvent_twoPointBaseReward_canonical
            (by positivity) (inv_sq_le_one _) hyn _ ⟨le_rfl, zero_le_one⟩]
          simp
        exact hev
      · have hproc := isTwoPointThresholdProcess_tieBreak_canonical hkN_nat hyn
          (((S * m k : ℕ) : ℝ) + 1) ⟨le_rfl, zero_le_one⟩
        have hev : (μ k).real (tieBreakAcceptEvent (twoPointBaseReward E (S * m k) y₀)
            twoPointCanonicalUnif (fun _ ↦ ((S * m k : ℕ) : ℝ) + 1) (fun _ ↦ 0) 0) = 0 := by
          rw [measureReal_tieBreakAcceptEvent_twoPointBaseReward_canonical
            (by positivity) (inv_sq_le_one _) hyn _ ⟨le_rfl, zero_le_one⟩]
          simp
        dsimp only at hproc
        rw [hev] at hproc
        exact hproc
    · set q₀ := 1 / ((S * m k : ℕ) : ℝ) ^ 2
      have hq₀0 : 0 ≤ q₀ := by positivity
      have hq₀_lt1 : q₀ < 1 := by
        have hk2 : (2 : ℝ) ≤ ((S * m k : ℕ) : ℝ) := by exact_mod_cast hkN_nat
        have h4 : (4 : ℝ) ≤ ((S * m k : ℕ) : ℝ) ^ 2 := by nlinarith
        dsimp [q₀]; rw [div_lt_one (by linarith)]; linarith
      rcases le_or_gt q q₀ with hqq₀ | hq₀q
      · have hq₀_pos : 0 < q₀ := lt_of_lt_of_le hq_pos hqq₀
        have hθ : q / q₀ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hq.1 hq₀_pos.le, (div_le_one hq₀_pos).mpr hqq₀⟩
        have hev : (μ k).real (tieBreakAcceptEvent (twoPointBaseReward E (S * m k) y₀)
            twoPointCanonicalUnif (fun _ ↦ ((S * m k : ℕ) : ℝ)) (fun _ ↦ q / q₀) 0) = q := by
          rw [measureReal_tieBreakAcceptEvent_twoPointBaseReward_canonical
            hq₀0 hq₀_lt1.le hyn _ hθ]
          simp [mul_div_cancel₀ _ hq₀_pos.ne']
        refine ⟨((S * m k : ℕ) : ℝ), q / q₀, hθ, hev, ?_⟩
        have hproc := isTwoPointThresholdProcess_tieBreak_canonical hkN_nat hyn
          ((S * m k : ℕ) : ℝ) hθ
        dsimp only at hproc
        rw [hev] at hproc
        exact hproc
      · have h1q_pos : 0 < 1 - q₀ := sub_pos.mpr hq₀_lt1
        let θ := (q - q₀) / (1 - q₀)
        have hθ : θ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) h1q_pos.le, (div_le_one h1q_pos).mpr (by linarith [hq.2])⟩
        have hev : (μ k).real (tieBreakAcceptEvent (twoPointBaseReward E (S * m k) y₀)
            twoPointCanonicalUnif (fun _ ↦ y₀) (fun _ ↦ θ) 0) = q := by
          rw [measureReal_tieBreakAcceptEvent_twoPointBaseReward_canonical
            hq₀0 hq₀_lt1.le hyn _ hθ]
          simp only [not_lt_of_gt hyn, ↓reduceIte, ne_of_lt hyn, lt_irrefl]
          dsimp [θ]; rw [mul_div_cancel₀ _ h1q_pos.ne']; ring
        refine ⟨y₀, θ, hθ, hev, ?_⟩
        have hproc := isTwoPointThresholdProcess_tieBreak_canonical hkN_nat hyn y₀ hθ
        dsimp only at hproc
        rw [hev] at hproc
        exact hproc
  · let u : ℕ → ℝ :=
      fun k ↦ competitiveRatio (μ k) (X k) (S * m k) (firstAcceptTime (A k) (S * m k))
    change Filter.limsup u atTop ≤ canonicalThresholdBound g S
    have hu0 : ∀ k, 0 ≤ u k := fun k ↦ by
      simpa only [u, X, ← cumPhaseLen_const (m k) S] using
        competitiveRatio_twoPointDecayedReward_nonneg (μ k) (fun _ ↦ hg0) (fun _ ↦ m k) S
          (S * m k) hy₀_nn E (firstAcceptTime (A k) (cumPhaseLen (fun _ ↦ m k) S))
    have hu_cobdd : atTop.IsCoboundedUnder (· ≤ ·) u :=
      ⟨0, fun _ hb ↦ let ⟨_, hk⟩ := (Filter.eventually_map.mp hb).exists; (hu0 _).trans hk⟩
    by_contra hgt
    let ε := (Filter.limsup u atTop - canonicalThresholdBound g S) / 2
    let b := canonicalThresholdBound g S + ε
    have hb_gt : canonicalThresholdBound g S < b := by
      dsimp [b, ε]; linarith [lt_of_not_ge hgt]
    have hb_lt : b < Filter.limsup u atTop := by dsimp [b, ε]; linarith [lt_of_not_ge hgt]
    rcases Filter.extraction_of_frequently_atTop (Filter.frequently_lt_of_lt_limsup hu_cobdd hb_lt)
        with ⟨ψ, hψ_mono, hψ_lt⟩
    rcases exists_subseq_tendsto_atTop_or_nhds (fun k ↦ ((S * m (ψ k) : ℕ) : ℝ) * p (ψ k))
        (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hp (ψ k)).1) with ⟨η, hη_mono, hφ_dich⟩
    let φ := ψ ∘ η
    have hφ_gt : ∀ k, b < u (φ k) := fun k ↦ hψ_lt (η k)
    have hφ_top : Tendsto φ atTop atTop := (hψ_mono.comp hη_mono).tendsto_atTop
    have hm_sub : Tendsto (fun j ↦ (m (φ j) : ℝ)) atTop atTop := hm.comp hφ_top
    have hN_sub := tendsto_N_cast_canonical hS hm_sub
    have hlam_sub := tendsto_lam_canonical hS hm_sub
    have hu_le_cr : ∀ᶠ j in atTop,
        u (φ j) ≤ twoPointCRBound (fun _ ↦ g) (fun _ ↦ m (φ j)) S (S * m (φ j)) y₀ (p (φ j)) := by
      filter_upwards [hφ_top.eventually hA, hm_sub.eventually_gt_atTop 0,
        hφ_top.eventually hy_lt] with j hjA hmj hyn
      have hmj_pos : 0 < m (φ j) := Nat.cast_pos.mp hmj
      have hNj_pos : 0 < S * m (φ j) := Nat.mul_pos hS hmj_pos
      have : IsProbabilityMeasure (μ (φ j)) :=
        isProbabilityMeasure_twoPointUniformMeasure_inv_sq (S * m (φ j))
      rcases eq_or_lt_of_le (hp (φ j)).1 with hp_zero | hp_pos
      · have hzero : u (φ j) = 0 := by
          simpa only [u, X, ← cumPhaseLen_const (m (φ j)) S] using
            competitiveRatio_twoPointDecayedReward_eq_zero_of_accept_zero (μ (φ j))
              (fun _ ↦ g) (fun _ ↦ m (φ j)) S (S * m (φ j)) y₀ E fun i _ ↦
                (hjA.measureReal_accept i).trans hp_zero.symm
        rw [hzero, ← hp_zero, twoPointCRBound_zero]
      · have hle := competitiveRatio_twoPointDecayedReward_le_twoPointCRBound
          (n_s := fun _ ↦ m (φ j)) hjA hNj_pos hS hmj_pos
          (fun _ ↦ hg0) (fun _ ↦ hg1) hy₀_nn hyn.le hp_pos (hp (φ j)).2
        simpa only [u, X, ← cumPhaseLen_const (m (φ j)) S] using hle
    rcases hφ_dich with hxp_top | ⟨x₀, hx₀0, hxp_lim⟩
    · have hcr_lt := tendsto_twoPointCRBound_canonical_le_of_mul_tendsto_atTop hg0 hg1 hS hm_sub
        (fun j ↦ (hp (φ j)).2) hxp_top b hb_gt
      obtain ⟨j, hj1, hj2⟩ := (hu_le_cr.and hcr_lt).exists
      exact absurd (hj1.trans_lt hj2) (not_lt.mpr (hφ_gt j).le)
    · rcases eq_or_lt_of_le hx₀0 with rfl | hx₀_pos
      · have hcr_lt := tendsto_twoPointCRBound_canonical_le_of_mul_tendsto_zero hg0 hg1 hS hm_sub
          (fun j ↦ (hp (φ j)).1) (fun j ↦ (hp (φ j)).2) hxp_lim b hb_gt
        obtain ⟨j, hj1, hj2⟩ := (hu_le_cr.and hcr_lt).exists
        exact absurd (hj1.trans_lt hj2) (not_lt.mpr (hφ_gt j).le)
      · have hxp_φ : Tendsto (fun j ↦ ((S * m (φ j) : ℕ) : ℝ) * p (φ j)) atTop (𝓝 x₀) :=
          hxp_lim
        have hp_ev : ∀ᶠ j in atTop, 0 < p (φ j) :=
          (hN_sub.eventually_gt_atTop 0).mp <| (hxp_φ.eventually (lt_mem_nhds hx₀_pos)).mono
            fun _ hjxp hjN ↦ pos_of_mul_pos_right hjxp hjN.le
        let pPos : ℕ → ℝ := fun j ↦ if 0 < p (φ j) then p (φ j) else 1
        have hlim_cr : Tendsto (fun j ↦ twoPointCRBound (fun _ ↦ g) (fun _ ↦ m (φ j)) S
            (S * m (φ j)) y₀ (p (φ j))) atTop
            (𝓝 (asymptoticCRFun (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S x₀ y₀)) :=
          (tendsto_twoPointCRBound_of_mul_tendsto hS (fun _ ↦ hg0) (fun _ _ ↦ by positivity)
            hN_sub hlam_sub (p := pPos)
            (fun j ↦ by dsimp [pPos]; split_ifs with h; exacts [h, zero_lt_one])
            (fun j ↦ by dsimp [pPos]; split_ifs with h; exacts [(hp (φ j)).2, le_rfl])
            (hxp_φ.congr' (hp_ev.mono fun _ hj ↦ by simp only [pPos, hj, ↓reduceIte]))
            hx₀_pos hy₀_nn).congr' (hp_ev.mono fun _ hj ↦ by simp only [pPos, hj, ↓reduceIte])
        have hcr_lt : ∀ᶠ j in atTop, twoPointCRBound (fun _ ↦ g) (fun _ ↦ m (φ j)) S
            (S * m (φ j)) y₀ (p (φ j)) < b := by
          have hf_le := asymptoticCRFun_canonical_le_canonicalThresholdBound hg0 hg1 hS hx₀_pos
          exact hlim_cr.eventually (gt_mem_nhds (lt_of_le_of_lt hf_le hb_gt))
        obtain ⟨j, hj1, hj2⟩ := (hu_le_cr.and hcr_lt).exists
        exact absurd (hj1.trans_lt hj2) (not_lt.mpr (hφ_gt j).le)

/-- Observed-reward tie-breaking corollary of `thm_upper_canonical`: any phase-scaled policy
`fun i ↦ stageDecay (fun _ ↦ g) (fun _ ↦ m k) S i * α₁ k` realizing `p k ∈ [0, 1]` inherits
`canonicalThresholdBound g S` against the single hard value `canonicalHardValue g S`. -/
theorem thm_upper_canonical_tieBreak {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {S : ℕ} (hS : 0 < S)
    {m : ℕ → ℕ} (hm : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop) :
    let y₀ := canonicalHardValue g S
    let μ := fun k ↦ twoPointUniformMeasure (1 / ((S * m k : ℕ) : ℝ) ^ 2)
    let E := twoPointCanonicalRareEvent
    let X := fun k ↦ twoPointDecayedReward (fun _ ↦ g) (fun _ ↦ m k) S (S * m k) y₀ E
    ∀ (p α₁ θ : ℕ → ℝ), (∀ k, p k ∈ Icc (0 : ℝ) 1) → (∀ᶠ k in atTop, θ k ∈ Icc (0 : ℝ) 1) →
      (∀ᶠ k in atTop, (μ k).real (tieBreakAcceptEvent (twoPointBaseReward E (S * m k) y₀)
        twoPointCanonicalUnif (fun _ ↦ α₁ k) (fun _ ↦ θ k) 0) = p k) →
      Filter.limsup (fun k ↦ competitiveRatio (μ k) (X k) (S * m k)
        (firstAcceptTime (tieBreakAcceptEvent (X k) twoPointCanonicalUnif
          (fun i ↦ stageDecay (fun _ ↦ g) (fun _ ↦ m k) S i * α₁ k) (fun _ ↦ θ k))
          (S * m k))) atTop ≤ canonicalThresholdBound g S := by
  intro y₀ μ E X p α₁ θ hp hθ hprob
  obtain ⟨_, hy_lt, _, hbound⟩ := thm_upper_canonical hg0 hg1 hS hm
  let Y := fun k ↦ twoPointBaseReward E (S * m k) y₀
  let A_base : ℕ → ℕ → Set (ℕ → Bool × ℝ) := fun k ↦
    tieBreakAcceptEvent (Y k) twoPointCanonicalUnif (fun _ ↦ α₁ k) (fun _ ↦ θ k)
  have hproc : ∀ᶠ k in atTop,
      IsTwoPointThresholdProcess (μ k) (S * m k) (p k) E (A_base k) := by
    filter_upwards [(tendsto_N_cast_canonical hS hm).eventually_ge_atTop 2, hy_lt, hθ, hprob]
      with k hkN hyn hkθ hkprob
    have hbase := isTwoPointThresholdProcess_tieBreak_canonical (by exact_mod_cast hkN)
      hyn (α₁ k) hkθ
    change IsTwoPointThresholdProcess (μ k) (S * m k) (p k) E (A_base k)
    rwa [← hkprob]
  have heq : (fun k ↦ competitiveRatio (μ k) (X k) (S * m k)
        (firstAcceptTime (tieBreakAcceptEvent (X k) twoPointCanonicalUnif
          (fun i ↦ stageDecay (fun _ ↦ g) (fun _ ↦ m k) S i * α₁ k) (fun _ ↦ θ k))
          (S * m k))) =
      (fun k ↦ competitiveRatio (μ k) (X k) (S * m k) (firstAcceptTime (A_base k) (S * m k))) := by
    ext k
    have hcr := competitiveRatio_tieBreakAcceptEvent_decayedReward_eq (μ k) (fun _ ↦ hg0)
      (fun _ ↦ m k) S (Y k) twoPointCanonicalUnif (α₁ k) (fun _ ↦ θ k)
    simpa only [cumPhaseLen_const, X, twoPointDecayedReward_def, A_base, Y] using hcr
  rw [heq]; exact hbound p A_base hp hproc

end Papers.arxiv_2606_30118
