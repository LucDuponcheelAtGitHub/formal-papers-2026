module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "A family of Hurwitz polynomial vector fields in $\mathbb{R}^3$ having non-constant periodic
   orbits", arXiv:2610.09176, https://arxiv.org/abs/2610.09176. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda and Salomón Rebollo-Perdomo,
"A family of Hurwitz polynomial vector fields in R^3 having non-constant periodic orbits",
arXiv:2610.09176 (v2, 2026), https://arxiv.org/abs/2610.09176.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2610_09176.FamilySymmetry
public import Papers.arxiv_2610_09176.PeriodicOrbit

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LocalStability
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Equilibrium Uniqueness, Periodic Orbits `γ₁, γ₂`, Floquet Hyperbolicity, and Orbital Stability

This module formalizes the local equilibrium, periodic-orbit existence, Floquet monodromy,
hyperbolic saddle, and orbital asymptotic stability properties of the two-parameter polynomial
vector field family `Papers.arxiv_2610_09176.hurwitzFamilyField` (`arXiv:2610.09176v1`,
Lemma  and Section ).

## Main declarations

* `Papers.arxiv_2610_09176.hurwitzFamilyField_eq_zero_iff`,
  `Papers.arxiv_2610_09176.isHurwitzStable_fderiv_hurwitzFamilyField_zero`,
  `Papers.arxiv_2610_09176.isLocallyAsymptoticallyStable_hurwitzFamilyField_zero`: uniqueness of
  the origin as equilibrium of `hurwitzFamilyField μ e` for `0 < μ`, Hurwitz stability of its
  Jacobian at `0`, and local asymptotic stability of `0`.
* `Papers.arxiv_2610_09176.hasDerivAt_innerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.hasDerivAt_outerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.isMinimalPeriodicODESol_innerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.isMinimalPeriodicODESol_outerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.isNonconstPeriodicOrbit_innerPeriodicCircle`,
  `Papers.arxiv_2610_09176.isNonconstPeriodicOrbit_outerPeriodicCircle`: `2π`-periodic ODE
  solutions and minimal-period periodic orbits `γ₁` and `γ₂`.
* `Papers.arxiv_2610_09176.reducedJacobian`,
  `Papers.arxiv_2610_09176.isHyperbolicPeriodicOrbit_innerPeriodicCircle`,
  `Papers.arxiv_2610_09176.isSaddlePeriodicOrbit_innerPeriodicCircle`,
  `Papers.arxiv_2610_09176.isHyperbolicPeriodicOrbit_outerPeriodicCircle`,
  `Papers.arxiv_2610_09176.isLocallyAsymptoticallyStableOrbit_outerPeriodicCircle`: rotating-frame
  Floquet monodromy reduction to the `2 × 2` cylindrical radial-axial Jacobian, hyperbolicity of
  both periodic orbits, saddle classification of `γ₁`, and orbital Lyapunov and asymptotic stability
  of `γ₂`.

## Source correspondence

- Source file: `version-final-v2.tex` (`arXiv:2610.09176v1`).
- Lemma  and Section  (pp. 7–9):
  - Unique equilibrium at `0` and its local asymptotic stability:
    `Papers.arxiv_2610_09176.hurwitzFamilyField_eq_zero_iff`,
    `Papers.arxiv_2610_09176.isHurwitzStable_fderiv_hurwitzFamilyField_zero`,
    `Papers.arxiv_2610_09176.isLocallyAsymptoticallyStable_hurwitzFamilyField_zero`.
  - Minimal-period `2π`-periodic trajectories on `γ₁` and `γ₂`:
    `Papers.arxiv_2610_09176.isMinimalPeriodicODESol_innerPeriodicTrajectory`,
    `Papers.arxiv_2610_09176.isMinimalPeriodicODESol_outerPeriodicTrajectory`,
    `Papers.arxiv_2610_09176.isNonconstPeriodicOrbit_innerPeriodicCircle`,
    `Papers.arxiv_2610_09176.isNonconstPeriodicOrbit_outerPeriodicCircle`.
  - Cylindrical `2 × 2` Jacobian, Floquet monodromy, saddle hyperbolicity of `γ₁`, and local
    asymptotic stability of `γ₂`:
    `Papers.arxiv_2610_09176.reducedJacobian`,
    `Papers.arxiv_2610_09176.isHyperbolicPeriodicOrbit_innerPeriodicCircle`,
    `Papers.arxiv_2610_09176.isSaddlePeriodicOrbit_innerPeriodicCircle`,
    `Papers.arxiv_2610_09176.isHyperbolicPeriodicOrbit_outerPeriodicCircle`,
    `Papers.arxiv_2610_09176.isLocallyAsymptoticallyStableOrbit_outerPeriodicCircle`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set Topology ODE

namespace Papers.arxiv_2610_09176

/-! ### 1. General Inner-Product Local Asymptotic Stability Helper -/

section InnerProductLocalStability

private lemma strict_barrier_Icc_of_hasDerivWithinAt_neg {V V' : ℝ → ℝ} {T Bbar c : ℝ}
    (hBbar : 0 < Bbar) (hc : 0 < c)
    (hV_cont : ContinuousOn V (Icc 0 T))
    (hV_deriv : ∀ s ∈ Ico 0 T, V s ≤ Bbar → HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < Bbar)
    (hdec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ -c * V s) :
    ∀ t ∈ Icc 0 T, V t < Bbar := by
  intro t ht
  by_contra hnot
  have hVt : Bbar ≤ V t := not_lt.mp hnot
  have ht_ne : t ≠ 0 := fun h0 ↦ by linarith [h0 ▸ hV0]
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_ne)
  let B₀ : ℝ := max (V 0) (Bbar / 2)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (half_pos hBbar) (le_max_right _ _)
  have hB₀_lt : B₀ < Bbar := max_lt hV0 (half_lt_self hBbar)
  let S : Set ℝ := {s ∈ Icc 0 t | V s ≤ B₀}
  have hS_closed : IsClosed S :=
    (hV_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, le_max_left _ _⟩
  let tstar : ℝ := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem hS_ne ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt_t : tstar < t := lt_of_le_of_ne hmem.1.2 fun h ↦ by
    have hle := hmem.2
    rw [h] at hle
    linarith
  have hgt_after : ∀ s ∈ Ioc tstar t, B₀ < V s := fun s hs ↦ by
    by_contra hle
    have hsS : s ∈ S := ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩
    exact hs.1.not_ge (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩ hsS)
  have hVtstar_ge : B₀ ≤ V tstar := by
    have hseq_tend : Tendsto (fun n : ℕ ↦ tstar + (t - tstar) / ((n : ℝ) + 2)) atTop (𝓝 tstar) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (t - tstar) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using tendsto_const_nhds.add hdiv
    have hseq_mem : ∀ n : ℕ, tstar + (t - tstar) / ((n : ℝ) + 2) ∈ Ioc tstar t := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 0 < (t - tstar) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlt_t) hn
      have h2 : (t - tstar) / ((n : ℝ) + 2) ≤ t - tstar :=
        div_le_self (sub_pos.mpr hlt_t).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by linarith, by linarith⟩
    have hseq_V : Tendsto (fun n : ℕ ↦ V (tstar + (t - tstar) / ((n : ℝ) + 2)))
        atTop (𝓝 (V tstar)) :=
      (hV_cont tstar ⟨hmem.1.1, hmem.1.2.trans ht.2⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (Eventually.of_forall fun n ↦ ⟨hmem.1.1.trans (hseq_mem n).1.le,
            (hseq_mem n).2.trans ht.2⟩))
    exact ge_of_tendsto' hseq_V fun n ↦ (hgt_after _ (hseq_mem n)).le
  have hVtstar : V tstar = B₀ := le_antisymm hmem.2 hVtstar_ge
  have htstar_Ico : tstar ∈ Ico 0 T := ⟨hmem.1.1, hlt_t.trans_le ht.2⟩
  have hd := hV_deriv tstar htstar_Ico (hmem.2.trans hB₀_lt.le)
  have hV'_neg : V' tstar ≤ -c * B₀ := by
    simpa only [hVtstar] using hdec tstar htstar_Ico (hmem.2.trans hB₀_lt.le)
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hev := (tendsto_order.mp hslope).2 (-(c * B₀) / 2) (by linarith [mul_pos hc hB₀_pos])
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let s : ℝ := tstar + min ((t - tstar) / 2) (δ / 2)
  have hs_gt : tstar < s := by
    dsimp [s]; linarith [lt_min (half_pos (sub_pos.mpr hlt_t)) (half_pos hδ_pos)]
  have hs_le_t : s ≤ t := by
    dsimp [s]; linarith [min_le_left ((t - tstar) / 2) (δ / 2)]
  have hs_dist : dist s tstar < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
    dsimp [s]; linarith [min_le_right ((t - tstar) / 2) (δ / 2)]
  have hslope_lt := hball hs_dist ⟨hs_gt.le, hs_gt.ne'⟩
  rw [slope_def_field, hVtstar] at hslope_lt
  have hVs_gt : B₀ < V s := hgt_after s ⟨hs_gt, hs_le_t⟩
  have hpos_div : 0 < (V s - B₀) / (s - tstar) :=
    div_pos (sub_pos.mpr hVs_gt) (sub_pos.mpr hs_gt)
  linarith [mul_pos hc hB₀_pos]

private theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable_innerProduct
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {x₀ : H} {B : H →L[ℝ] H}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    IsLocallyAsymptoticallyStable f x₀ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  have hlyap : IsLyapunovStable f x₀ := by
    refine ⟨hf0, fun ε hε ↦ ?_⟩
    let ρ : ℝ := min ε ρ₁
    have hρ : 0 < ρ := lt_min hε hρ₁
    let Bbar : ℝ := c₁ * (ρ / 2) ^ 2
    have hBbar : 0 < Bbar := by positivity
    let μ : ℝ := 1 / (2 * c₂)
    have hμ : 0 < μ := by positivity
    let δ : ℝ := Real.sqrt (Bbar / c₂)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hBbar hc₂)
    refine ⟨δ, hδ, fun T _ x hx hinit t ht ↦ ?_⟩
    let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
    let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (f (x s))
    have hV_cont : ContinuousOn V (Icc 0 T) :=
      hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
    have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
      hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hx.hasDerivWithinAt_Ici hs).sub_const x₀)
    have hV0_lt : V 0 < Bbar := by
      have hsq : ‖x 0 - x₀‖ ^ 2 < Bbar / c₂ := by
        have := pow_lt_pow_left₀ hinit (norm_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at this
      calc V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := hup _
        _ < c₂ * (Bbar / c₂) := mul_lt_mul_of_pos_left hsq hc₂
        _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
    have hbelow_norm : ∀ u : H, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
      le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
    have hV_dec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ -μ * V s := fun s _ hVs ↦ by
      set u : H := x s - x₀
      have hu_lt : dist (x s) x₀ < ρ₁ := by
        rw [dist_eq_norm]
        exact (hbelow_norm u hVs).trans_lt ((half_lt_self hρ).trans_le (min_le_right ε ρ₁))
      have hrem_s : ‖f (x s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
        simpa only [hf0, sub_zero, u] using hrem hu_lt
      set w : H := f (x s) - B u
      have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
        dsimp only [V']
        rw [show f (x s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
          hB.two_mul_lyapunovBilinForm_apply]
      have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
        have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
        have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hrem_s (by positivity)
        have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
          field_simp [hc₂.ne']
        linarith
      have hdiv : V s / c₂ ≤ ‖u‖ ^ 2 := (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hup u)
      calc V' s ≤ -(1 / 2 : ℝ) * ‖u‖ ^ 2 := by linarith
        _ ≤ -(1 / 2 : ℝ) * (V s / c₂) := mul_le_mul_of_nonpos_left hdiv (by norm_num)
        _ = -μ * V s := by dsimp [μ]; ring
    have hVt_lt : V t < Bbar :=
      strict_barrier_Icc_of_hasDerivWithinAt_neg hBbar hμ hV_cont
        (fun s hs _ ↦ hV_deriv s hs) hV0_lt hV_dec t ht
    exact (hbelow_norm (x t - x₀) hVt_lt.le).trans_lt
      ((half_lt_self hρ).trans_le (min_le_left ε ρ₁))
  obtain ⟨δ₂, ⟨hδ₂_pos, _⟩, K, _, α, hα, hdec⟩ :=
    exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable one_pos hf0 hfderiv hB
  refine ⟨hlyap, δ₂, hδ₂_pos, fun x hx hinit ↦ ?_⟩
  have hbound := hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) hinit
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ K * Real.exp (-α * t)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def, id_eq] using (tendsto_const_nhds (x := K)).mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)))
    simpa only [zero_mul] using h1.mul (tendsto_const_nhds (x := ‖x 0 - x₀‖))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hbound t ht).2)

end InnerProductLocalStability

/-! ### 2. Equilibrium Uniqueness and Local Asymptotic Stability at the Origin -/

section OriginEquilibrium

/-- **Unique singular point at the origin**: for every `μ > 0` and every `e : ℝ`, the origin `0` is
the unique zero of `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` in `ℝ³`. -/
theorem hurwitzFamilyField_eq_zero_iff {μ : ℝ} (hμ : 0 < μ) (e : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    hurwitzFamilyField μ e q = 0 ↔ q = 0 := by
  refine ⟨fun hq ↦ ?_, fun h0 ↦ h0 ▸ hurwitzFamilyField_zero μ e⟩
  have h0 : hurwitzFamilyField μ e q 0 = 0 := congrFun (congrArg WithLp.ofLp hq) 0
  have h1 : hurwitzFamilyField μ e q 1 = 0 := congrFun (congrArg WithLp.ofLp hq) 1
  have h2 : hurwitzFamilyField μ e q 2 = 0 := congrFun (congrArg WithLp.ofLp hq) 2
  rw [hurwitzFamilyField_apply_two] at h2
  set u : ℝ := q 0 ^ 2 + q 1 ^ 2
  have hz : q 2 = -u / 10 := by linarith
  have hrad_eq :
      q 0 * hurwitzFamilyField μ e q 0 + q 1 * hurwitzFamilyField μ e q 1 =
        -(25 * μ / 21) * u * (u - 1) * (u - 4) := by
    rw [hurwitzFamilyField_apply_zero, hurwitzFamilyField_apply_one]
    dsimp only [u]
    rw [hz]
    ring
  rw [h0, h1, mul_zero, mul_zero, add_zero] at hrad_eq
  have hne : -(25 * μ / 21) ≠ 0 := by linarith
  have hu_cases : u = 0 ∨ u = 1 ∨ u = 4 := by
    rcases mul_eq_zero.mp hrad_eq.symm with h012 | h4
    · rcases mul_eq_zero.mp h012 with h01 | hu1
      · rcases mul_eq_zero.mp h01 with hcoeff | hu0
        · exact False.elim (hne hcoeff)
        · exact Or.inl hu0
      · exact Or.inr (Or.inl (sub_eq_zero.mp hu1))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h4))
  rcases hu_cases with hu0 | hu1 | hu4
  · have hq0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have hq2 : q 2 = 0 := by rw [hz, hu0]; ring
    ext i; fin_cases i <;> simp [hq0, hq1, hq2]
  · exfalso
    have hq01 : q 0 ^ 2 + q 1 ^ 2 = 1 := hu1
    have hq0_sq : q 0 ^ 2 = 1 - q 1 ^ 2 := by linear_combination hq01
    rw [hurwitzFamilyField_apply_zero, hz, hu1] at h0
    rw [hurwitzFamilyField_apply_one, hz, hu1] at h1
    rw [hq0_sq] at h0 h1
    ring_nf at h0 h1
    nlinarith [hq01]
  · exfalso
    have hq04 : q 0 ^ 2 + q 1 ^ 2 = 4 := hu4
    have hq0_sq : q 0 ^ 2 = 4 - q 1 ^ 2 := by linear_combination hq04
    rw [hurwitzFamilyField_apply_zero, hz, hu4] at h0
    rw [hurwitzFamilyField_apply_one, hz, hu4] at h1
    rw [hq0_sq] at h0 h1
    ring_nf at h0 h1
    nlinarith [hq04]

/-- **Hurwitz stability of the Jacobian at the origin**: for every `μ > 0` and `e : ℝ`, the
linearization `fderiv ℝ (hurwitzFamilyField μ e) 0` is Hurwitz stable (with eigenvalues `-1` and
`-100 μ / 21 ± i`). -/
theorem isHurwitzStable_fderiv_hurwitzFamilyField_zero {μ : ℝ} (hμ : 0 < μ) (e : ℝ) :
    (fderiv ℝ (hurwitzFamilyField μ e) 0).IsHurwitzStable := by
  rw [show (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 0] by ext i; fin_cases i <;> rfl,
    isHurwitzStable_fderiv_hurwitzFamilyField_xz_iff, routhHurd_eq_delta_poly]
  refine ⟨?_, ?_, ?_⟩
  · rw [charCoeff2_def]; norm_num; linarith
  · rw [charCoeff0_def, auxPolyG_def, auxPolyF3_def, auxPolyF4_def]
    have hsq : 0 ≤ μ ^ 2 := sq_nonneg μ
    nlinarith
  · rw [routhDelta0_def, routhDelta1_def, routhDelta2_def, routhDelta3_def,
      auxPolyG_def, auxPolyF2_def, auxPolyF3_def]
    norm_num
    positivity

/-- **Local asymptotic stability of the origin**: for every `μ > 0` and `e : ℝ`, the equilibrium `0`
of `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_hurwitzFamilyField_zero {μ : ℝ} (hμ : 0 < μ) (e : ℝ) :
    IsLocallyAsymptoticallyStable (hurwitzFamilyField μ e) 0 :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable_innerProduct
    (hurwitzFamilyField_zero μ e)
    ((hasFDerivAt_hurwitzFamilyField μ e 0).differentiableAt.hasFDerivAt)
    (isHurwitzStable_fderiv_hurwitzFamilyField_zero hμ e)

end OriginEquilibrium

/-! ### 3. Minimal-Period `2π`-Periodic Trajectories on `γ₁` and `γ₂` -/

section PeriodicTrajectories

private noncomputable def tripleToEucl3CLM : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> rfl }

/-- Derivative of `Papers.arxiv_2610_09176.innerPeriodicTrajectory` along
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e` for all `μ, e, t : ℝ`. -/
theorem hasDerivAt_innerPeriodicTrajectory (μ e t : ℝ) :
    HasDerivAt innerPeriodicTrajectory
      (hurwitzFamilyField μ e (innerPeriodicTrajectory t)) t := by
  have hcs' : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq t
  have hc0 : HasDerivAt (fun s : ℝ ↦ innerPeriodicTrajectory s 0)
      (hurwitzFamilyField μ e (innerPeriodicTrajectory t) 0) t := by
    refine (Real.hasDerivAt_cos t).congr_deriv ?_
    rw [hurwitzFamilyField_apply_zero, innerPeriodicTrajectory_apply_zero,
      innerPeriodicTrajectory_apply_one, innerPeriodicTrajectory_apply_two, hcs']
    ring
  have hc1 : HasDerivAt (fun s : ℝ ↦ innerPeriodicTrajectory s 1)
      (hurwitzFamilyField μ e (innerPeriodicTrajectory t) 1) t := by
    refine (Real.hasDerivAt_sin t).congr_deriv ?_
    rw [hurwitzFamilyField_apply_one, innerPeriodicTrajectory_apply_zero,
      innerPeriodicTrajectory_apply_one, innerPeriodicTrajectory_apply_two, hcs']
    ring
  have hc2 : HasDerivAt (fun s : ℝ ↦ innerPeriodicTrajectory s 2)
      (hurwitzFamilyField μ e (innerPeriodicTrajectory t) 2) t := by
    refine (hasDerivAt_const t (-1 / 10 : ℝ)).congr_deriv ?_
    change 0 = hurwitzFamilyField μ e (innerPeriodicTrajectory t) 2
    rw [hurwitzFamilyField_apply_two, innerPeriodicTrajectory_apply_zero,
      innerPeriodicTrajectory_apply_one, innerPeriodicTrajectory_apply_two, hcs']
    ring
  have hcomp :=
    (tripleToEucl3CLM.hasFDerivAt.comp t (hc0.prodMk (hc1.prodMk hc2))).hasDerivAt
  have hf_eq : (tripleToEucl3CLM ∘ fun s : ℝ ↦
      (innerPeriodicTrajectory s 0, innerPeriodicTrajectory s 1, innerPeriodicTrajectory s 2)) =
      innerPeriodicTrajectory := funext fun s ↦ by ext i; fin_cases i <;> rfl
  rw [hf_eq] at hcomp
  exact hcomp.congr_deriv (by ext i; fin_cases i <;> simp [tripleToEucl3CLM])

/-- Derivative of `Papers.arxiv_2610_09176.outerPeriodicTrajectory` along
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e` for all `μ, e, t : ℝ`. -/
theorem hasDerivAt_outerPeriodicTrajectory (μ e t : ℝ) :
    HasDerivAt outerPeriodicTrajectory
      (hurwitzFamilyField μ e (outerPeriodicTrajectory t)) t := by
  have hcs2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq t
  have hcs3 : Real.cos t ^ 3 = Real.cos t * (1 - Real.sin t ^ 2) := by
    calc Real.cos t ^ 3 = Real.cos t * Real.cos t ^ 2 := by ring
      _ = Real.cos t * (1 - Real.sin t ^ 2) := by rw [hcs2]
  have hcs4 : Real.cos t ^ 4 = (1 - Real.sin t ^ 2) ^ 2 := by
    calc Real.cos t ^ 4 = (Real.cos t ^ 2) ^ 2 := by ring
      _ = (1 - Real.sin t ^ 2) ^ 2 := by rw [hcs2]
  have hcs5 : Real.cos t ^ 5 = Real.cos t * (1 - Real.sin t ^ 2) ^ 2 := by
    calc Real.cos t ^ 5 = Real.cos t * (Real.cos t ^ 2) ^ 2 := by ring
      _ = Real.cos t * (1 - Real.sin t ^ 2) ^ 2 := by rw [hcs2]
  have hc0 : HasDerivAt (fun s : ℝ ↦ outerPeriodicTrajectory s 0)
      (hurwitzFamilyField μ e (outerPeriodicTrajectory t) 0) t := by
    refine ((Real.hasDerivAt_cos t).const_mul 2).congr_deriv ?_
    change 2 * -Real.sin t = hurwitzFamilyField μ e (outerPeriodicTrajectory t) 0
    rw [hurwitzFamilyField_apply_zero, outerPeriodicTrajectory_apply_zero,
      outerPeriodicTrajectory_apply_one, outerPeriodicTrajectory_apply_two]
    ring_nf
    simp only [hcs5, hcs3, hcs2]
    ring
  have hc1 : HasDerivAt (fun s : ℝ ↦ outerPeriodicTrajectory s 1)
      (hurwitzFamilyField μ e (outerPeriodicTrajectory t) 1) t := by
    refine ((Real.hasDerivAt_sin t).const_mul 2).congr_deriv ?_
    change 2 * Real.cos t = hurwitzFamilyField μ e (outerPeriodicTrajectory t) 1
    rw [hurwitzFamilyField_apply_one, outerPeriodicTrajectory_apply_zero,
      outerPeriodicTrajectory_apply_one, outerPeriodicTrajectory_apply_two]
    ring_nf
    simp only [hcs4, hcs3, hcs2]
    ring
  have hc2 : HasDerivAt (fun s : ℝ ↦ outerPeriodicTrajectory s 2)
      (hurwitzFamilyField μ e (outerPeriodicTrajectory t) 2) t := by
    refine (hasDerivAt_const t (-2 / 5 : ℝ)).congr_deriv ?_
    change 0 = hurwitzFamilyField μ e (outerPeriodicTrajectory t) 2
    rw [hurwitzFamilyField_apply_two, outerPeriodicTrajectory_apply_zero,
      outerPeriodicTrajectory_apply_one, outerPeriodicTrajectory_apply_two]
    ring_nf
    simp only [hcs2]
    ring
  have hcomp :=
    (tripleToEucl3CLM.hasFDerivAt.comp t (hc0.prodMk (hc1.prodMk hc2))).hasDerivAt
  have hf_eq : (tripleToEucl3CLM ∘ fun s : ℝ ↦
      (outerPeriodicTrajectory s 0, outerPeriodicTrajectory s 1, outerPeriodicTrajectory s 2)) =
      outerPeriodicTrajectory := funext fun s ↦ by ext i; fin_cases i <;> rfl
  rw [hf_eq] at hcomp
  exact hcomp.congr_deriv (by ext i; fin_cases i <;> simp [tripleToEucl3CLM])

/-- `Papers.arxiv_2610_09176.innerPeriodicTrajectory` is a minimal-period `2π`-periodic ODE
solution of `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` for all `μ, e : ℝ`. -/
theorem isMinimalPeriodicODESol_innerPeriodicTrajectory (μ e : ℝ) :
    IsMinimalPeriodicODESol (hurwitzFamilyField μ e) (2 * Real.pi) innerPeriodicTrajectory := by
  refine ⟨Real.two_pi_pos, fun t ↦ ?_, fun S hS hperS ↦ ?_, hasDerivAt_innerPeriodicTrajectory μ e⟩
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, innerPeriodicTrajectory_apply_zero, Real.cos_add_two_pi]
    · simp only [Fin.mk_one, innerPeriodicTrajectory_apply_one, Real.sin_add_two_pi]
    · rfl
  · have hcos : Real.cos S = 1 := by
      have h0 := congrFun (congrArg WithLp.ofLp (hperS 0)) 0
      simpa only [zero_add, innerPeriodicTrajectory_apply_zero, Real.cos_zero] using h0
    rcases (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hS.1, Real.pi_pos]) hS.2).mp hcos with
      rfl
    exact lt_irrefl 0 hS.1

/-- `Papers.arxiv_2610_09176.outerPeriodicTrajectory` is a minimal-period `2π`-periodic ODE
solution of `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` for all `μ, e : ℝ`. -/
theorem isMinimalPeriodicODESol_outerPeriodicTrajectory (μ e : ℝ) :
    IsMinimalPeriodicODESol (hurwitzFamilyField μ e) (2 * Real.pi) outerPeriodicTrajectory := by
  refine ⟨Real.two_pi_pos, fun t ↦ ?_, fun S hS hperS ↦ ?_, hasDerivAt_outerPeriodicTrajectory μ e⟩
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, outerPeriodicTrajectory_apply_zero, Real.cos_add_two_pi]
    · simp only [Fin.mk_one, outerPeriodicTrajectory_apply_one, Real.sin_add_two_pi]
    · rfl
  · have hcos : Real.cos S = 1 := by
      have h0 := congrFun (congrArg WithLp.ofLp (hperS 0)) 0
      simp only [zero_add, outerPeriodicTrajectory_apply_zero, Real.cos_zero, mul_one] at h0
      linarith
    rcases (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hS.1, Real.pi_pos]) hS.2).mp hcos with
      rfl
    exact lt_irrefl 0 hS.1

/-- `Papers.arxiv_2610_09176.innerPeriodicCircle` is a non-constant periodic orbit of
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e` for all `μ, e : ℝ`. -/
theorem isNonconstPeriodicOrbit_innerPeriodicCircle (μ e : ℝ) :
    IsNonconstPeriodicOrbit (hurwitzFamilyField μ e) innerPeriodicCircle :=
  ⟨2 * Real.pi, innerPeriodicTrajectory,
    (isMinimalPeriodicODESol_innerPeriodicTrajectory μ e).isPeriodicODESol,
    range_innerPeriodicTrajectory⟩

/-- `Papers.arxiv_2610_09176.outerPeriodicCircle` is a non-constant periodic orbit of
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e` for all `μ, e : ℝ`. -/
theorem isNonconstPeriodicOrbit_outerPeriodicCircle (μ e : ℝ) :
    IsNonconstPeriodicOrbit (hurwitzFamilyField μ e) outerPeriodicCircle :=
  ⟨2 * Real.pi, outerPeriodicTrajectory,
    (isMinimalPeriodicODESol_outerPeriodicTrajectory μ e).isPeriodicODESol,
    range_outerPeriodicTrajectory⟩

end PeriodicTrajectories

/-! ### 4. Cylindrical `2 × 2` Jacobian, Floquet Monodromy, and Hyperbolic Classification -/

section FloquetHyperbolicity

/-- The `2 × 2` cylindrical radial-axial Jacobian matrix of `(F_r, F_z)` at `(r, z)` in the
co-rotating frame (`arXiv:2610.09176v1`, Section 3). -/
noncomputable def reducedJacobian (μ r z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(5 * μ / 21) * (21 * r ^ 4 - 75 * r ^ 2 + 20 + 80 * z ^ 2)
    | 0, 1 => -(800 * μ / 21) * r * z
    | 1, 0 => -r / 5
    | 1, 1 => -1

/-- Defining equation for `Papers.arxiv_2610_09176.reducedJacobian`. -/
theorem reducedJacobian_def (μ r z : ℝ) :
    reducedJacobian μ r z =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -(5 * μ / 21) * (21 * r ^ 4 - 75 * r ^ 2 + 20 + 80 * z ^ 2)
        | 0, 1 => -(800 * μ / 21) * r * z
        | 1, 0 => -r / 5
        | 1, 1 => -1 := rfl

private lemma pow_smul_subBlock_of_col_one_zero {B : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : B 0 1 = 0) (h11 : B 1 1 = 0) (h21 : B 2 1 = 0) (T : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![B 0 0, B 0 2], ![B 2 0, B 2 2]]
    ∀ k : ℕ,
      ((T • B) ^ k) 0 1 = 0 ∧ ((T • B) ^ k) 1 1 = (if k = 0 then 1 else 0) ∧
      ((T • B) ^ k) 2 1 = 0 ∧
      ((T • B) ^ k) 0 0 = ((T • M) ^ k) 0 0 ∧ ((T • B) ^ k) 0 2 = ((T • M) ^ k) 0 1 ∧
      ((T • B) ^ k) 2 0 = ((T • M) ^ k) 1 0 ∧ ((T • B) ^ k) 2 2 = ((T • M) ^ k) 1 1 := by
  intro M k
  induction k with
  | zero =>
    simp [M]
  | succ k ih =>
    obtain ⟨hc01, hc11, hc21, h00, h02, h20, h22⟩ := ih
    have hk1_01 : ((T • B) ^ (k + 1)) 0 1 = 0 := by
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
      simp [Matrix.smul_apply, hc01, h01, h11, h21]
    have hk1_11 : ((T • B) ^ (k + 1)) 1 1 = 0 := by
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
      simp [Matrix.smul_apply, hc11, h01, h11, h21]
    have hk1_21 : ((T • B) ^ (k + 1)) 2 1 = 0 := by
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
      simp [Matrix.smul_apply, hc21, h01, h11, h21]
    have hk1_00 : ((T • B) ^ (k + 1)) 0 0 = ((T • M) ^ (k + 1)) 0 0 := by
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp [M, hc01, h00, h02]
    have hk1_02 : ((T • B) ^ (k + 1)) 0 2 = ((T • M) ^ (k + 1)) 0 1 := by
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp [M, hc01, h00, h02]
    have hk1_20 : ((T • B) ^ (k + 1)) 2 0 = ((T • M) ^ (k + 1)) 1 0 := by
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp [M, hc21, h20, h22]
    have hk1_22 : ((T • B) ^ (k + 1)) 2 2 = ((T • M) ^ (k + 1)) 1 1 := by
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp [M, hc21, h20, h22]
    exact ⟨hk1_01, by simp [hk1_11], hk1_21, hk1_00, hk1_02, hk1_20, hk1_22⟩

private lemma charpoly_exp_smul_of_col_one_zero {B : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : B 0 1 = 0) (h11 : B 1 1 = 0) (h21 : B 2 1 = 0) (T : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![B 0 0, B 0 2], ![B 2 0, B 2 2]]
    (NormedSpace.exp (T • B)).charpoly = (X - C 1) * (NormedSpace.exp (T • M)).charpoly := by
  intro M
  have hpow := pow_smul_subBlock_of_col_one_zero h01 h11 h21 T
  have hexp_entry : ∀ (i j : Fin 3) (u v : Fin 2),
      (∀ k : ℕ, ((T • B) ^ k) i j = ((T • M) ^ k) u v) →
      (NormedSpace.exp (T • B)) i j = (NormedSpace.exp (T • M)) u v := by
    intro i j u v hk
    have h1 := Matrix.exp_series_hasSum_exp_apply (T • B) i j
    have h2 := Matrix.exp_series_hasSum_exp_apply (T • M) u v
    have hfun : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((T • B) ^ k) i j) =
        fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((T • M) ^ k) u v := funext fun k ↦ by rw [hk k]
    rw [hfun] at h1
    exact h1.unique h2
  have he00 : (NormedSpace.exp (T • B)) 0 0 = (NormedSpace.exp (T • M)) 0 0 :=
    hexp_entry 0 0 0 0 fun k ↦ (hpow k).2.2.2.1
  have he02 : (NormedSpace.exp (T • B)) 0 2 = (NormedSpace.exp (T • M)) 0 1 :=
    hexp_entry 0 2 0 1 fun k ↦ (hpow k).2.2.2.2.1
  have he20 : (NormedSpace.exp (T • B)) 2 0 = (NormedSpace.exp (T • M)) 1 0 :=
    hexp_entry 2 0 1 0 fun k ↦ (hpow k).2.2.2.2.2.1
  have he22 : (NormedSpace.exp (T • B)) 2 2 = (NormedSpace.exp (T • M)) 1 1 :=
    hexp_entry 2 2 1 1 fun k ↦ (hpow k).2.2.2.2.2.2
  have hexp_col1 : ∀ (i : Fin 3) (d : ℝ),
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) i 1 = d) →
      (NormedSpace.exp (T • B)) i 1 = d := by
    intro i d hd
    have h1 := Matrix.exp_series_hasSum_exp_apply (T • B) i 1
    have h0 : HasSum (fun k : ℕ ↦ if k = 0 then d else (0 : ℝ)) d := hasSum_ite_eq 0 d
    have hfun : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((T • B) ^ k) i 1) =
        fun k : ℕ ↦ if k = 0 then d else (0 : ℝ) := by
      funext k
      cases k with
      | zero => simp [hd]
      | succ m =>
        rcases eq_or_ne i 1 with rfl | hi1
        · simp [(hpow (m + 1)).2.1]
        · fin_cases i
          · simp [(hpow (m + 1)).1]
          · exact False.elim (hi1 rfl)
          · simp [(hpow (m + 1)).2.2.1]
    rw [hfun] at h1
    exact h1.unique h0
  have he01 : (NormedSpace.exp (T • B)) 0 1 = 0 := hexp_col1 0 0 (by simp)
  have he11 : (NormedSpace.exp (T • B)) 1 1 = 1 := hexp_col1 1 1 (by simp)
  have he21 : (NormedSpace.exp (T • B)) 2 1 = 0 := hexp_col1 2 0 (by simp)
  rw [Matrix.charpoly_fin_three, Matrix.charpoly_fin_two, Matrix.trace_fin_three,
    Matrix.trace_fin_two, Matrix.det_fin_three, Matrix.det_fin_two,
    Matrix.principalMinorSum_two_fin_three, he00, he01, he02, he11, he20, he21, he22]
  simp only [zero_mul, sub_zero, add_zero, one_mul, mul_one, map_zero, map_one, map_add, map_sub,
    map_mul]
  ring

private noncomputable def matrixToEucl3CLM (M : Matrix (Fin 3) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    ((LinearMap.toContinuousLinearMap M.mulVecLin).comp
      (EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)))

private lemma matrixToEucl3CLM_one :
    matrixToEucl3CLM 1 = 1 := by
  ext q i; simp [matrixToEucl3CLM]

private lemma matrixToEucl3CLM_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixToEucl3CLM (M * N) = matrixToEucl3CLM M * matrixToEucl3CLM N := by
  ext q i
  change ((M * N) *ᵥ (EuclideanSpace.equiv (Fin 3) ℝ q)) i =
    (M *ᵥ (EuclideanSpace.equiv (Fin 3) ℝ
      (WithLp.toLp 2 (N *ᵥ (EuclideanSpace.equiv (Fin 3) ℝ q))))) i
  rw [← Matrix.mulVec_mulVec]
  rfl

private lemma matrixToEucl3CLM_sub (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixToEucl3CLM (M - N) = matrixToEucl3CLM M - matrixToEucl3CLM N := by
  ext q i; simp [matrixToEucl3CLM]

private lemma matrixToEucl3CLM_smul (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixToEucl3CLM (c • M) = c • matrixToEucl3CLM M := by
  ext q i; simp [matrixToEucl3CLM]

private lemma matrixToEucl3CLM_pow (M : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    matrixToEucl3CLM (M ^ k) = (matrixToEucl3CLM M) ^ k := by
  induction k with
  | zero => simp [matrixToEucl3CLM_one]
  | succ k ih => rw [pow_succ, pow_succ, matrixToEucl3CLM_mul, ih]

private lemma matrixToEucl3CLM_continuous :
    Continuous (matrixToEucl3CLM : Matrix (Fin 3) (Fin 3) ℝ →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) := by
  let lin : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    { toFun := matrixToEucl3CLM
      map_add' := fun M N ↦ by ext q i; simp [matrixToEucl3CLM]
      map_smul' := fun c M ↦ matrixToEucl3CLM_smul c M }
  exact lin.continuous_of_finiteDimensional

private lemma matrixToEucl3CLM_exp (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixToEucl3CLM (NormedSpace.exp M) = NormedSpace.exp (matrixToEucl3CLM M) := by
  ext q i
  let piCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))
  have h2 : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℝ) • (matrixToEucl3CLM M) ^ k) q i)
      (NormedSpace.exp (matrixToEucl3CLM M) q i) := by
    have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (matrixToEucl3CLM M) ^ k)
        (NormedSpace.exp (matrixToEucl3CLM M)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (matrixToEucl3CLM M)).congr
        fun k ↦ NormedSpace.expSeries_apply_eq (matrixToEucl3CLM M) k).hasSum
    have hev1 : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℝ) • (matrixToEucl3CLM M) ^ k) q)
        (NormedSpace.exp (matrixToEucl3CLM M) q) :=
      hsum.map (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) q)
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) q).continuous
    exact hev1.map piCLM piCLM.continuous
  have h1 : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℝ) • (matrixToEucl3CLM M) ^ k) q i)
      (matrixToEucl3CLM (NormedSpace.exp M) q i) := by
    have hrow : HasSum (fun k : ℕ ↦ ∑ j : Fin 3, ((k.factorial⁻¹ : ℚ) • (M ^ k) i j) * q j)
        (∑ j : Fin 3, (NormedSpace.exp M) i j * q j) :=
      hasSum_sum fun j _ ↦ (Matrix.exp_series_hasSum_exp_apply M i j).mul_right (q j)
    refine hrow.congr_fun fun k ↦ ?_
    rw [← matrixToEucl3CLM_pow, ← matrixToEucl3CLM_smul]
    change (((k.factorial⁻¹ : ℝ) • (M ^ k)) *ᵥ (EuclideanSpace.equiv (Fin 3) ℝ q)) i =
      ∑ j : Fin 3, ((k.factorial⁻¹ : ℚ) • (M ^ k) i j) * q j
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Rat.smul_def, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [EuclideanSpace.equiv]
  exact h1.unique h2

private lemma charpoly_matrixToEucl3CLM (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ((matrixToEucl3CLM M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly = M.charpoly := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.charpoly_toMatrix _ b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hbj : (EuclideanSpace.equiv (Fin 3) ℝ) (b j) = Pi.single j 1 := by
    ext k; simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply, eq_comm]
  change (M *ᵥ (EuclideanSpace.equiv (Fin 3) ℝ) (b j)) i = M i j
  rw [hbj, Matrix.mulVec_single_one]
  rfl

private lemma charpoly_monodromy_zAxisOrbit (μ e : ℝ)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc_rot : ∀ t : ℝ, c t = zAxisRotation t (c 0)) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := hurwitzJacobianMatrix μ e (c 0)
    ((monodromyCLM (hurwitzFamilyField μ e) c (2 * Real.pi) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
      (NormedSpace.exp ((2 * Real.pi) • (A - zAxisGeneratorMatrix))).charpoly := by
  open scoped Matrix.Norms.Operator in
  intro A
  let R : ℝ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun t ↦ matrixToEucl3CLM (zAxisRotationMatrix t)
  let Rinv : ℝ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun t ↦ matrixToEucl3CLM (zAxisRotationMatrix (-t))
  let Aop := matrixToEucl3CLM A
  let Jop := matrixToEucl3CLM zAxisGeneratorMatrix
  have hR_eq : ∀ t : ℝ,
      ((zAxisRotation t).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = R t := fun t ↦ by
    ext q i
    fin_cases i <;>
      simp [R, matrixToEucl3CLM, zAxisRotation_apply_zero, zAxisRotation_apply_one,
        zAxisRotation_apply_two, zAxisRotationMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> ring
  have hRinv_cont : Continuous Rinv :=
    matrixToEucl3CLM_continuous.comp
      ((continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_zAxisRotationMatrix t).continuousAt).comp continuous_neg)
  have hR0 : R 0 = 1 := by simp [R, matrixToEucl3CLM_one]
  have hR2pi : R (2 * Real.pi) = 1 := by simp [R, matrixToEucl3CLM_one]
  have hRinv_mul : ∀ t : ℝ, Rinv t * R t = 1 := fun t ↦ by
    simp [Rinv, R, ← matrixToEucl3CLM_mul, matrixToEucl3CLM_one]
  have hcomm : ∀ t : ℝ, Commute Jop (R t) := fun t ↦ by
    rw [Commute, SemiconjBy]
    simp only [Jop, R, ← matrixToEucl3CLM_mul,
      (commute_zAxisGeneratorMatrix_zAxisRotationMatrix t).eq]
  have hR_deriv : ∀ t : ℝ, HasDerivAt R (Jop * R t) t := fun t ↦ by
    let lin : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ]
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      { toFun := matrixToEucl3CLM
        map_add' := fun M N ↦ by ext q i; simp [matrixToEucl3CLM]
        map_smul' := fun c M ↦ matrixToEucl3CLM_smul c M
        cont := matrixToEucl3CLM_continuous }
    have hd := lin.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_zAxisRotationMatrix t)
    refine hd.congr_deriv ?_
    change matrixToEucl3CLM (zAxisGeneratorMatrix * zAxisRotationMatrix t) = Jop * R t
    rw [matrixToEucl3CLM_mul]
  have hpath : (fun s : ℝ ↦ fderiv ℝ (hurwitzFamilyField μ e) (c s)) =
      fun s : ℝ ↦ R s * Aop * Rinv s := by
    funext s
    rw [hc_rot s, fderiv_hurwitzFamilyField_zAxisRotation, hR_eq s, hR_eq (-s)]
    have hA0 : fderiv ℝ (hurwitzFamilyField μ e) (c 0) = Aop :=
      (hasFDerivAt_hurwitzFamilyField μ e (c 0)).fderiv
    rw [hA0]
    rfl
  rw [monodromyCLM_eq_dysonSeriesLeft, hpath,
    dysonSeriesLeft_conj_eq_exp_of_apply_eq_one hRinv_cont hR0 hR2pi hRinv_mul hcomm hR_deriv]
  have hexp_eq :
      NormedSpace.exp ((2 * Real.pi) • (Aop - Jop)) =
        matrixToEucl3CLM (NormedSpace.exp ((2 * Real.pi) • (A - zAxisGeneratorMatrix))) := by
    rw [matrixToEucl3CLM_exp, matrixToEucl3CLM_smul, matrixToEucl3CLM_sub]
  rw [hexp_eq, charpoly_matrixToEucl3CLM]

private lemma charpoly_monodromy_innerPeriodicTrajectory (μ e : ℝ) :
    ((monodromyCLM (hurwitzFamilyField μ e) innerPeriodicTrajectory (2 * Real.pi) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
      (X - C 1) * (NormedSpace.exp ((2 * Real.pi) • reducedJacobian μ 1 (-1 / 10))).charpoly := by
  have hc_rot : ∀ t : ℝ, innerPeriodicTrajectory t = zAxisRotation t (innerPeriodicTrajectory 0) :=
    fun t ↦ by
      ext i; fin_cases i
      · simp [innerPeriodicTrajectory_apply_zero, innerPeriodicTrajectory_apply_one,
          zAxisRotation_apply_zero]
      · simp [innerPeriodicTrajectory_apply_zero, innerPeriodicTrajectory_apply_one,
          zAxisRotation_apply_one]
      · rfl
  rw [charpoly_monodromy_zAxisOrbit μ e hc_rot]
  set B : Matrix (Fin 3) (Fin 3) ℝ :=
    hurwitzJacobianMatrix μ e (innerPeriodicTrajectory 0) - zAxisGeneratorMatrix
  have hB01 : B 0 1 = 0 := by
    simp [B, hurwitzJacobianMatrix_def, zAxisGeneratorMatrix_def,
      innerPeriodicTrajectory_apply_zero, innerPeriodicTrajectory_apply_one,
      innerPeriodicTrajectory_apply_two]
    norm_num
  have hB11 : B 1 1 = 0 := by
    simp [B, hurwitzJacobianMatrix_def, zAxisGeneratorMatrix_def,
      innerPeriodicTrajectory_apply_zero, innerPeriodicTrajectory_apply_one,
      innerPeriodicTrajectory_apply_two]
    norm_num
  have hB21 : B 2 1 = 0 := by
    simp [B, hurwitzJacobianMatrix_def, zAxisGeneratorMatrix_def,
      innerPeriodicTrajectory_apply_zero, innerPeriodicTrajectory_apply_one,
      innerPeriodicTrajectory_apply_two]
  have hM : Matrix.of ![![B 0 0, B 0 2], ![B 2 0, B 2 2]] = reducedJacobian μ 1 (-1 / 10) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, hurwitzJacobianMatrix_def, zAxisGeneratorMatrix_def, reducedJacobian_def,
        innerPeriodicTrajectory_apply_zero, innerPeriodicTrajectory_apply_one,
        innerPeriodicTrajectory_apply_two] <;>
      ring
  have hfact := charpoly_exp_smul_of_col_one_zero hB01 hB11 hB21 (2 * Real.pi)
  dsimp only at hfact
  rwa [hM] at hfact

private lemma charpoly_monodromy_outerPeriodicTrajectory (μ e : ℝ) :
    ((monodromyCLM (hurwitzFamilyField μ e) outerPeriodicTrajectory (2 * Real.pi) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
      (X - C 1) * (NormedSpace.exp ((2 * Real.pi) • reducedJacobian μ 2 (-2 / 5))).charpoly := by
  have hc_rot : ∀ t : ℝ, outerPeriodicTrajectory t = zAxisRotation t (outerPeriodicTrajectory 0) :=
    fun t ↦ by
      ext i; fin_cases i
      · simp [outerPeriodicTrajectory_apply_zero, outerPeriodicTrajectory_apply_one,
          zAxisRotation_apply_zero]
      · simp [outerPeriodicTrajectory_apply_zero, outerPeriodicTrajectory_apply_one,
          zAxisRotation_apply_one]
      · rfl
  rw [charpoly_monodromy_zAxisOrbit μ e hc_rot]
  set B : Matrix (Fin 3) (Fin 3) ℝ :=
    hurwitzJacobianMatrix μ e (outerPeriodicTrajectory 0) - zAxisGeneratorMatrix
  have hB01 : B 0 1 = 0 := by
    simp [B, hurwitzJacobianMatrix_def, zAxisGeneratorMatrix_def,
      outerPeriodicTrajectory_apply_zero, outerPeriodicTrajectory_apply_one,
      outerPeriodicTrajectory_apply_two]
    norm_num
  have hB11 : B 1 1 = 0 := by
    simp [B, hurwitzJacobianMatrix_def, zAxisGeneratorMatrix_def,
      outerPeriodicTrajectory_apply_zero, outerPeriodicTrajectory_apply_one,
      outerPeriodicTrajectory_apply_two]
    norm_num
  have hB21 : B 2 1 = 0 := by
    simp [B, hurwitzJacobianMatrix_def, zAxisGeneratorMatrix_def,
      outerPeriodicTrajectory_apply_zero, outerPeriodicTrajectory_apply_one,
      outerPeriodicTrajectory_apply_two]
  have hM : Matrix.of ![![B 0 0, B 0 2], ![B 2 0, B 2 2]] = reducedJacobian μ 2 (-2 / 5) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, hurwitzJacobianMatrix_def, zAxisGeneratorMatrix_def, reducedJacobian_def,
        outerPeriodicTrajectory_apply_zero, outerPeriodicTrajectory_apply_one,
        outerPeriodicTrajectory_apply_two] <;>
      norm_num <;>
      ring
  have hfact := charpoly_exp_smul_of_col_one_zero hB01 hB11 hB21 (2 * Real.pi)
  dsimp only at hfact
  rwa [hM] at hfact

private lemma isHyperbolicPeriodicOrbit_of_charpoly_factor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {T : ℝ} {γ : Set E} {c : ℝ → E} {P : ℝ[X]}
    (hF : ContDiff ℝ 1 F) (hc : IsMinimalPeriodicODESol F T c) (hrange : range c = γ)
    (hchar : ((monodromyCLM F c T : E →ₗ[ℝ] E).charpoly) = (X - C 1) * P)
    (hP : ∀ z : ℂ, Polynomial.aeval z P = 0 → z ≠ 1 ∧ ‖z‖ ≠ 1) :
    IsHyperbolicPeriodicOrbit F T γ := by
  refine ⟨hF, c, hc, hrange, ?_, ?_⟩
  · rw [hchar]
    let Q : ℂ[X] := P.map (algebraMap ℝ ℂ)
    have hmap : (((X - C (1 : ℝ)) * P).map (algebraMap ℝ ℂ)) = (X - C (1 : ℂ)) * Q := by
      simp [Q]
    rw [hmap]
    have hQ1 : Q.eval 1 ≠ 0 := by
      intro h0
      have haeval : Polynomial.aeval (1 : ℂ) P = 0 := by
        rw [← Polynomial.eval_map_algebraMap]; exact h0
      exact (hP 1 haeval).1 rfl
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hQ1 (by simp [h0])
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) hQ_ne),
      Polynomial.rootMultiplicity_X_sub_C, ite_eq_left rfl,
      Polynomial.rootMultiplicity_eq_zero (fun hroot ↦ hQ1 hroot), add_zero]
  · intro z hz hne1
    rw [hchar] at hz
    have hmul : (z - 1) * Polynomial.aeval z P = 0 := by
      simpa only [map_mul, map_sub, aeval_X, aeval_C, map_one] using hz
    have hPz : Polynomial.aeval z P = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
    exact (hP z hPz).2

/-- **Hyperbolicity of the inner periodic orbit `γ₁`**: for every `μ > 0` and `e : ℝ`,
`Papers.arxiv_2610_09176.innerPeriodicCircle` is a hyperbolic `2π`-periodic orbit of
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e`. -/
theorem isHyperbolicPeriodicOrbit_innerPeriodicCircle {μ : ℝ} (hμ : 0 < μ) (e : ℝ) :
    IsHyperbolicPeriodicOrbit (hurwitzFamilyField μ e) (2 * Real.pi) innerPeriodicCircle := by
  have hdet : (reducedJacobian μ 1 (-1 / 10)).det < 0 := by
    rw [Matrix.det_fin_two, reducedJacobian_def]
    norm_num
    linarith
  obtain ⟨hnonunit, _, _⟩ := exists_pos_lt_one_and_one_lt_of_det_neg Real.two_pi_pos hdet
  exact isHyperbolicPeriodicOrbit_of_charpoly_factor (contDiff_hurwitzFamilyField μ e)
    (isMinimalPeriodicODESol_innerPeriodicTrajectory μ e) range_innerPeriodicTrajectory
    (charpoly_monodromy_innerPeriodicTrajectory μ e) hnonunit

/-- **Saddle classification of the inner periodic orbit `γ₁`**: for every `μ > 0` and `e : ℝ`,
`Papers.arxiv_2610_09176.innerPeriodicCircle` is a saddle `2π`-periodic orbit of
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e`, having one contracting Floquet multiplier
`‖μs‖ < 1` and one expanding Floquet multiplier `1 < ‖μu‖`. -/
theorem isSaddlePeriodicOrbit_innerPeriodicCircle {μ : ℝ} (hμ : 0 < μ) (e : ℝ) :
    IsSaddlePeriodicOrbit (hurwitzFamilyField μ e) (2 * Real.pi) innerPeriodicCircle := by
  have hdet : (reducedJacobian μ 1 (-1 / 10)).det < 0 := by
    rw [Matrix.det_fin_two, reducedJacobian_def]
    norm_num
    linarith
  obtain ⟨_, ⟨μs, hμs_root, _, hμs_lt⟩, ⟨μu, hμu_root, hμu_gt⟩⟩ :=
    exists_pos_lt_one_and_one_lt_of_det_neg Real.two_pi_pos hdet
  refine ⟨isHyperbolicPeriodicOrbit_innerPeriodicCircle hμ e, innerPeriodicTrajectory,
    isMinimalPeriodicODESol_innerPeriodicTrajectory μ e, range_innerPeriodicTrajectory,
    ⟨μs, ?_, hμs_lt⟩, ⟨μu, ?_, hμu_gt⟩⟩
  · rw [charpoly_monodromy_innerPeriodicTrajectory]
    simp [hμs_root]
  · rw [charpoly_monodromy_innerPeriodicTrajectory]
    simp [hμu_root]

/-- **Hyperbolicity of the outer periodic orbit `γ₂`**: for every `μ > 0` and `e : ℝ`,
`Papers.arxiv_2610_09176.outerPeriodicCircle` is a hyperbolic `2π`-periodic orbit of
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e`, with both non-trivial Floquet multipliers
strictly inside the unit circle (`‖z‖ < 1`). -/
theorem isHyperbolicPeriodicOrbit_outerPeriodicCircle {μ : ℝ} (hμ : 0 < μ) (e : ℝ) :
    IsHyperbolicPeriodicOrbit (hurwitzFamilyField μ e) (2 * Real.pi) outerPeriodicCircle := by
  have hhurw : (reducedJacobian μ 2 (-2 / 5)).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two,
      reducedJacobian_def]
    constructor <;> (norm_num; linarith)
  refine isHyperbolicPeriodicOrbit_of_charpoly_factor (contDiff_hurwitzFamilyField μ e)
    (isMinimalPeriodicODESol_outerPeriodicTrajectory μ e) range_outerPeriodicTrajectory
    (charpoly_monodromy_outerPeriodicTrajectory μ e) fun z hz ↦ ?_
  have hlt := (norm_lt_one_of_isHurwitzStable_exp Real.two_pi_pos hhurw hz).2
  exact ⟨fun h1 ↦ hlt.ne ((congrArg norm h1).trans norm_one), hlt.ne⟩

end FloquetHyperbolicity

/-! ### 5. Orbital Lyapunov and Local Asymptotic Stability of `γ₂` -/

section OuterOrbitAsymptoticStability

private noncomputable def squaredRadiusAxialField (μ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(2 * μ / 21) * w 0 * (21 * w 0 ^ 2 - 125 * w 0 + 400 * w 1 ^ 2 + 100),
      -w 1 - w 0 / 10]

private noncomputable def squaredRadiusAxialEquil : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4, -2 / 5]

private lemma squaredRadiusAxialField_equil (μ : ℝ) :
    squaredRadiusAxialField μ squaredRadiusAxialEquil = 0 := by
  ext i
  fin_cases i
  · change -(2 * μ / 21) * (4 : ℝ) *
      (21 * (4 : ℝ) ^ 2 - 125 * (4 : ℝ) + 400 * (-2 / 5 : ℝ) ^ 2 + 100) = 0
    ring
  · change -(-2 / 5 : ℝ) - (4 : ℝ) / 10 = 0
    ring

private noncomputable def squaredRadiusAxialJacobian (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-344 * μ / 21, 2560 * μ / 21], ![-1 / 10, -1]]

private lemma hasFDerivAt_squaredRadiusAxialField_equil (μ : ℝ) :
    HasFDerivAt (squaredRadiusAxialField μ)
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        ((LinearMap.toContinuousLinearMap (squaredRadiusAxialJacobian μ).mulVecLin).comp
          (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))))
      squaredRadiusAxialEquil := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
  let w₀ := squaredRadiusAxialEquil
  have hw₀0 : w₀ 0 = 4 := rfl
  have hw₀1 : w₀ 1 = -2 / 5 := rfl
  have hd0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) p0 w₀ := p0.hasFDerivAt
  have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) p1 w₀ := p1.hasFDerivAt
  have hd0_sq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 ^ 2) ((2 * w₀ 0) • p0) w₀ := by
    simpa only [sq, two_mul, add_smul] using hd0.fun_mul hd0
  have hd1_sq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 ^ 2) ((2 * w₀ 1) • p1) w₀ := by
    simpa only [sq, two_mul, add_smul] using hd1.fun_mul hd1
  have hpoly : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ 21 * w 0 ^ 2 - 125 * w 0 + 400 * w 1 ^ 2 + 100)
      (((21 : ℝ) • ((2 * w₀ 0) • p0) - (125 : ℝ) • p0) + (400 : ℝ) • ((2 * w₀ 1) • p1)) w₀ :=
    (((hd0_sq.const_mul 21).sub (hd0.const_mul 125)).add (hd1_sq.const_mul 400)).add_const 100
  have hc0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ squaredRadiusAxialField μ w 0)
      (∑ j : Fin 2, squaredRadiusAxialJacobian μ 0 j •
        ((ContinuousLinearMap.proj (R := ℝ) j).comp
          (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)))) w₀ := by
    refine ((hd0.const_mul (-(2 * μ / 21))).fun_mul hpoly).congr_fderiv ?_
    ext v
    have hp0v : p0 v = v 0 := rfl
    have hp1v : p1 v = v 1 := rfl
    change -(2 * μ / 21) * w₀ 0 *
        ((21 * (2 * w₀ 0 * p0 v) - 125 * p0 v) + 400 * (2 * w₀ 1 * p1 v)) +
        (21 * w₀ 0 ^ 2 - 125 * w₀ 0 + 400 * w₀ 1 ^ 2 + 100) * (-(2 * μ / 21) * p0 v) =
      ∑ j : Fin 2, squaredRadiusAxialJacobian μ 0 j * v j
    rw [Fin.sum_univ_two, hp0v, hp1v, hw₀0, hw₀1]
    simp only [squaredRadiusAxialJacobian, Matrix.of_apply]
    norm_num
    ring
  have hc1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ squaredRadiusAxialField μ w 1)
      (∑ j : Fin 2, squaredRadiusAxialJacobian μ 1 j •
        ((ContinuousLinearMap.proj (R := ℝ) j).comp
          (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)))) w₀ := by
    have hc1' : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ -w 1 - w 0 / 10)
        (-p1 - (10 : ℝ)⁻¹ • p0) w₀ := by
      convert hd1.neg.sub (hd0.mul_const (10 : ℝ)⁻¹) using 1
      ext w
      simp [div_eq_mul_inv]
    refine hc1'.congr_fderiv ?_
    ext v
    have hp0v : p0 v = v 0 := rfl
    have hp1v : p1 v = v 1 := rfl
    change -p1 v - (10 : ℝ)⁻¹ * p0 v = ∑ j : Fin 2, squaredRadiusAxialJacobian μ 1 j * v j
    rw [Fin.sum_univ_two, hp0v, hp1v]
    simp only [squaredRadiusAxialJacobian, Matrix.of_apply]
    norm_num
    ring
  let eqv := EuclideanSpace.equiv (Fin 2) ℝ
  have hpi : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 2 ↦
      squaredRadiusAxialField μ w i)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ∑ j : Fin 2, squaredRadiusAxialJacobian μ i j •
          ((ContinuousLinearMap.proj (R := ℝ) j).comp
            (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)))) w₀ :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hc0
      · exact hc1
  have hcomp := eqv.symm.hasFDerivAt.comp w₀ hpi
  have hf_eq : (eqv.symm ∘ fun w : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 2 ↦
      squaredRadiusAxialField μ w i) = squaredRadiusAxialField μ := funext fun w ↦ by ext i; rfl
  rw [hf_eq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v i
  change ∑ j : Fin 2, squaredRadiusAxialJacobian μ i j * v j =
    ((squaredRadiusAxialJacobian μ) *ᵥ (EuclideanSpace.equiv (Fin 2) ℝ v)) i
  rw [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rfl

private lemma isHurwitzStable_fderiv_squaredRadiusAxialField_equil {μ : ℝ} (hμ : 0 < μ) :
    (fderiv ℝ (squaredRadiusAxialField μ) squaredRadiusAxialEquil).IsHurwitzStable := by
  rw [(hasFDerivAt_squaredRadiusAxialField_equil μ).fderiv,
    ContinuousLinearMap.isHurwitzStable_euclideanSpace_iff_toMatrix]
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        ((LinearMap.toContinuousLinearMap (squaredRadiusAxialJacobian μ).mulVecLin).comp
          (EuclideanSpace.equiv (Fin 2) ℝ :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)))).toLinearMap =
      squaredRadiusAxialJacobian μ := by
    ext i j
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      Matrix.mulVec, dotProduct]
  rw [hmat, Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two,
    squaredRadiusAxialJacobian]
  constructor <;> (norm_num; linarith)

private noncomputable def squaredRadiusAxialProj
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![q 0 ^ 2 + q 1 ^ 2, q 2]

private noncomputable def pairToEucl2CLM : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> rfl }

private lemma hasDerivWithinAt_squaredRadiusAxialProj_comp
    {μ e : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (hq : HasDerivWithinAt q (hurwitzFamilyField μ e (q t)) s t) :
    HasDerivWithinAt (fun u ↦ squaredRadiusAxialProj (q u))
      (squaredRadiusAxialField μ (squaredRadiusAxialProj (q t))) s t := by
  have h0 : HasDerivWithinAt (fun u ↦ q u 0) (hurwitzFamilyField μ e (q t) 0) s t :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
      (EuclideanSpace.equiv (Fin 3) ℝ :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hq
  have h1 : HasDerivWithinAt (fun u ↦ q u 1) (hurwitzFamilyField μ e (q t) 1) s t :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
      (EuclideanSpace.equiv (Fin 3) ℝ :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hq
  have h2 : HasDerivWithinAt (fun u ↦ q u 2) (hurwitzFamilyField μ e (q t) 2) s t :=
    ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
      (EuclideanSpace.equiv (Fin 3) ℝ :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hq
  have hc0 : HasDerivWithinAt (fun u : ℝ ↦ squaredRadiusAxialProj (q u) 0)
      (squaredRadiusAxialField μ (squaredRadiusAxialProj (q t)) 0) s t := by
    refine ((h0.pow 2).add (h1.pow 2)).congr_deriv ?_
    change 2 * q t 0 ^ (2 - 1) * hurwitzFamilyField μ e (q t) 0 +
        2 * q t 1 ^ (2 - 1) * hurwitzFamilyField μ e (q t) 1 =
      squaredRadiusAxialField μ (squaredRadiusAxialProj (q t)) 0
    rw [hurwitzFamilyField_apply_zero, hurwitzFamilyField_apply_one,
      squaredRadiusAxialField]
    simp only [Nat.reduceSub, pow_one, squaredRadiusAxialProj, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hc1 : HasDerivWithinAt (fun u : ℝ ↦ squaredRadiusAxialProj (q u) 1)
      (squaredRadiusAxialField μ (squaredRadiusAxialProj (q t)) 1) s t := by
    refine h2.congr_deriv ?_
    rw [hurwitzFamilyField_apply_two, squaredRadiusAxialField]
    simp only [squaredRadiusAxialProj, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcomp :=
    (pairToEucl2CLM.hasFDerivAt.comp_hasFDerivWithinAt t (hc0.prodMk hc1)).hasDerivWithinAt
  have hf_eq : (pairToEucl2CLM ∘ fun u : ℝ ↦
      (squaredRadiusAxialProj (q u) 0, squaredRadiusAxialProj (q u) 1)) =
      fun u ↦ squaredRadiusAxialProj (q u) := funext fun u ↦ by ext i; fin_cases i <;> rfl
  rw [hf_eq] at hcomp
  exact hcomp.congr_deriv (by ext i; fin_cases i <;> simp [pairToEucl2CLM])

private lemma outerPeriodicCircle_nonempty : outerPeriodicCircle.Nonempty :=
  ⟨outerPeriodicTrajectory 0, range_outerPeriodicTrajectory ▸ mem_range_self 0⟩

private lemma abs_sub_two_and_abs_add_le_infDist_outer
    (q : EuclideanSpace ℝ (Fin 3)) :
    let r : ℝ := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
    |r - 2| ≤ infDist q outerPeriodicCircle ∧ |q 2 + 2 / 5| ≤ infDist q outerPeriodicCircle := by
  intro r
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = q 0 ^ 2 + q 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hlow_sq : (r - 2) ^ 2 + (q 2 + 2 / 5) ^ 2 ≤ infDist q outerPeriodicCircle ^ 2 := by
    have hle : Real.sqrt ((r - 2) ^ 2 + (q 2 + 2 / 5) ^ 2) ≤ infDist q outerPeriodicCircle := by
      refine (Metric.le_infDist outerPeriodicCircle_nonempty).mpr fun x hx ↦ ?_
      rw [mem_outerPeriodicCircle_iff] at hx
      rw [dist_eq_norm, Real.sqrt_le_iff]
      refine ⟨norm_nonneg _, ?_⟩
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hcs : (q 0 * x 0 + q 1 * x 1) ^ 2 ≤ (2 * r) ^ 2 := by
        calc (q 0 * x 0 + q 1 * x 1) ^ 2
            ≤ (q 0 ^ 2 + q 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
              nlinarith [sq_nonneg (q 0 * x 1 - q 1 * x 0)]
          _ = r ^ 2 * 4 := by rw [hr_sq, hx.1]
          _ = (2 * r) ^ 2 := by ring
      have hdot : q 0 * x 0 + q 1 * x 1 ≤ 2 * r := by
        nlinarith [abs_nonneg (q 0 * x 0 + q 1 * x 1), sq_abs (q 0 * x 0 + q 1 * x 1)]
      have hsub2 : q 2 - x 2 = q 2 + 2 / 5 := by rw [hx.2]; ring
      change (q 0 - x 0) ^ 2 + (q 1 - x 1) ^ 2 + (q 2 - x 2) ^ 2 ≥ (r - 2) ^ 2 + (q 2 + 2 / 5) ^ 2
      rw [hsub2]
      nlinarith [sq_nonneg (q 0 - x 0), sq_nonneg (q 1 - x 1)]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  refine ⟨?_, ?_⟩
  · have h1 : |r - 2| ^ 2 ≤ infDist q outerPeriodicCircle ^ 2 := by
      rw [sq_abs]; linarith [sq_nonneg (q 2 + 2 / 5)]
    exact le_of_sq_le_sq h1 infDist_nonneg
  · have h2 : |q 2 + 2 / 5| ^ 2 ≤ infDist q outerPeriodicCircle ^ 2 := by
      rw [sq_abs]; linarith [sq_nonneg (r - 2)]
    exact le_of_sq_le_sq h2 infDist_nonneg

private lemma abs_coord_proj_sub_equil_le (q : EuclideanSpace ℝ (Fin 3)) :
    |q 0 ^ 2 + q 1 ^ 2 - 4| ≤ ‖squaredRadiusAxialProj q - squaredRadiusAxialEquil‖ ∧
    |q 2 + 2 / 5| ≤ ‖squaredRadiusAxialProj q - squaredRadiusAxialEquil‖ := by
  have hnorm_sq :
      ‖squaredRadiusAxialProj q - squaredRadiusAxialEquil‖ ^ 2 =
        (q 0 ^ 2 + q 1 ^ 2 - 4) ^ 2 + (q 2 + 2 / 5) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (q 0 ^ 2 + q 1 ^ 2 - 4) ^ 2 + (q 2 - -2 / 5) ^ 2 =
      (q 0 ^ 2 + q 1 ^ 2 - 4) ^ 2 + (q 2 + 2 / 5) ^ 2
    ring
  refine ⟨?_, ?_⟩
  · have h1 : |q 0 ^ 2 + q 1 ^ 2 - 4| ^ 2 ≤
        ‖squaredRadiusAxialProj q - squaredRadiusAxialEquil‖ ^ 2 := by
      rw [sq_abs, hnorm_sq]; linarith [sq_nonneg (q 2 + 2 / 5)]
    exact le_of_sq_le_sq h1 (norm_nonneg _)
  · have h2 : |q 2 + 2 / 5| ^ 2 ≤
        ‖squaredRadiusAxialProj q - squaredRadiusAxialEquil‖ ^ 2 := by
      rw [sq_abs, hnorm_sq]; linarith [sq_nonneg (q 0 ^ 2 + q 1 ^ 2 - 4)]
    exact le_of_sq_le_sq h2 (norm_nonneg _)

private lemma norm_proj_sub_equil_le_of_infDist_lt_one {q : EuclideanSpace ℝ (Fin 3)}
    (hd : infDist q outerPeriodicCircle < 1) :
    ‖squaredRadiusAxialProj q - squaredRadiusAxialEquil‖ ≤ 6 * infDist q outerPeriodicCircle := by
  set r : ℝ := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = q 0 ^ 2 + q 1 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨hr_le, hz_le⟩ := abs_sub_two_and_abs_add_le_infDist_outer q
  have hr_lt3 : r < 3 := by
    have := (abs_lt.mp (hr_le.trans_lt hd)).2
    linarith
  have hu_le : |q 0 ^ 2 + q 1 ^ 2 - 4| ≤ 5 * infDist q outerPeriodicCircle := by
    have hid : q 0 ^ 2 + q 1 ^ 2 - 4 = (r + 2) * (r - 2) := by linear_combination -hr_sq
    rw [hid, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) hr_le (abs_nonneg _) (by positivity)
  have hnorm_le :
      ‖squaredRadiusAxialProj q - squaredRadiusAxialEquil‖ ≤
        |q 0 ^ 2 + q 1 ^ 2 - 4| + |q 2 + 2 / 5| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (q 0 ^ 2 + q 1 ^ 2 - 4) ^ 2 + (q 2 - -2 / 5) ^ 2 ≤
      (|q 0 ^ 2 + q 1 ^ 2 - 4| + |q 2 + 2 / 5|) ^ 2
    rw [show q 2 - -2 / 5 = q 2 + 2 / 5 by ring,
      ← sq_abs (q 0 ^ 2 + q 1 ^ 2 - 4), ← sq_abs (q 2 + 2 / 5)]
    nlinarith [abs_nonneg (q 0 ^ 2 + q 1 ^ 2 - 4), abs_nonneg (q 2 + 2 / 5)]
  linarith

private lemma infDist_outer_le_of_norm_proj_lt_one {q : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖squaredRadiusAxialProj q - squaredRadiusAxialEquil‖ < 1) :
    infDist q outerPeriodicCircle ≤ 2 * ‖squaredRadiusAxialProj q - squaredRadiusAxialEquil‖ := by
  set d : ℝ := ‖squaredRadiusAxialProj q - squaredRadiusAxialEquil‖
  obtain ⟨hc0_le, hc1_le⟩ := abs_coord_proj_sub_equil_le q
  have hc0_le' : |q 0 ^ 2 + q 1 ^ 2 - 4| ≤ d := hc0_le
  have hc1_le' : |q 2 + 2 / 5| ≤ d := hc1_le
  have hu_pos : 0 < q 0 ^ 2 + q 1 ^ 2 := by
    have := (abs_lt.mp (hc0_le'.trans_lt hw)).1
    linarith
  set r : ℝ := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
  have hr_sq : r ^ 2 = q 0 ^ 2 + q 1 ^ 2 := Real.sq_sqrt hu_pos.le
  let xstar : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![2 * q 0 / r, 2 * q 1 / r, -2 / 5]
  have hxstar : xstar ∈ outerPeriodicCircle := by
    rw [mem_outerPeriodicCircle_iff]
    refine ⟨?_, rfl⟩
    simp only [xstar, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    calc (2 * q 0 / r) ^ 2 + (2 * q 1 / r) ^ 2
        = 4 * (q 0 ^ 2 + q 1 ^ 2) / r ^ 2 := by ring
      _ = 4 * r ^ 2 / r ^ 2 := by rw [hr_sq]
      _ = 4 := mul_div_cancel_right₀ 4 (pow_ne_zero 2 hr_ne)
  have hdist_le : dist q xstar ≤ |r - 2| + |q 2 + 2 / 5| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (q 0 - xstar 0) ^ 2 + (q 1 - xstar 1) ^ 2 + (q 2 - xstar 2) ^ 2 ≤
      (|r - 2| + |q 2 + 2 / 5|) ^ 2
    have hxy : (q 0 - xstar 0) ^ 2 + (q 1 - xstar 1) ^ 2 = (r - 2) ^ 2 := by
      simp only [xstar, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      calc (q 0 - 2 * q 0 / r) ^ 2 + (q 1 - 2 * q 1 / r) ^ 2
          = (q 0 ^ 2 + q 1 ^ 2) * (r - 2) ^ 2 / r ^ 2 := by field_simp [hr_ne]
        _ = r ^ 2 * (r - 2) ^ 2 / r ^ 2 := by rw [hr_sq]
        _ = (r - 2) ^ 2 := mul_div_cancel_left₀ _ (pow_ne_zero 2 hr_ne)
    have hz : (q 2 - xstar 2) ^ 2 = (q 2 + 2 / 5) ^ 2 := by
      simp only [xstar, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
    rw [hxy, hz, ← sq_abs (r - 2), ← sq_abs (q 2 + 2 / 5)]
    nlinarith [abs_nonneg (r - 2), abs_nonneg (q 2 + 2 / 5)]
  have hr2_le : |r - 2| ≤ |q 0 ^ 2 + q 1 ^ 2 - 4| / 2 := by
    have hid : |q 0 ^ 2 + q 1 ^ 2 - 4| = (r + 2) * |r - 2| := by
      rw [show q 0 ^ 2 + q 1 ^ 2 - 4 = (r + 2) * (r - 2) by linear_combination -hr_sq,
        abs_mul, abs_of_pos (by linarith)]
    rw [hid]
    nlinarith [abs_nonneg (r - 2)]
  have hinf := Metric.infDist_le_dist_of_mem (x := q) hxstar
  have hinf_nn : 0 ≤ infDist q outerPeriodicCircle := infDist_nonneg
  linarith

/-- **Orbital Lyapunov and local asymptotic stability of `γ₂`**: for every `μ > 0` and `e : ℝ`, the
outer `2π`-periodic orbit `Papers.arxiv_2610_09176.outerPeriodicCircle` of
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStableOrbit_outerPeriodicCircle {μ : ℝ} (hμ : 0 < μ) (e : ℝ) :
    IsLocallyAsymptoticallyStableOrbit (hurwitzFamilyField μ e) outerPeriodicCircle := by
  have hproj_las : IsLocallyAsymptoticallyStable
      (squaredRadiusAxialField μ) squaredRadiusAxialEquil :=
    isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable_innerProduct
      (squaredRadiusAxialField_equil μ)
      ((hasFDerivAt_squaredRadiusAxialField_equil μ).differentiableAt.hasFDerivAt)
      (isHurwitzStable_fderiv_squaredRadiusAxialField_equil hμ)
  have hlyap_orbit : IsOrbitallyLyapunovStable (hurwitzFamilyField μ e) outerPeriodicCircle := by
    refine ⟨isNonconstPeriodicOrbit_outerPeriodicCircle μ e, fun ε hε ↦ ?_⟩
    obtain ⟨δw, hδw_pos, hstab_w⟩ := hproj_las.1.2 (min (1 / 2) (ε / 2))
      (lt_min (by norm_num) (half_pos hε))
    refine ⟨min (1 / 2) (δw / 6), lt_min (by norm_num) (by linarith),
      fun τ hτ q hq hinit t ht ↦ ?_⟩
    let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ squaredRadiusAxialProj (q s)
    have hw_sol : IsLocalForwardODESol (squaredRadiusAxialField μ) univ (w 0) τ w :=
      ⟨hτ, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦
        hasDerivWithinAt_squaredRadiusAxialProj_comp (hq.2.2.2 s hs)⟩
    have hw0 : ‖w 0 - squaredRadiusAxialEquil‖ < δw :=
      (norm_proj_sub_equil_le_of_infDist_lt_one
        (hinit.trans_le (by linarith [min_le_left (1 / 2 : ℝ) (δw / 6)]))).trans_lt
        (by linarith [min_le_right (1 / 2 : ℝ) (δw / 6)])
    have hwt := hstab_w τ hτ w hw_sol hw0 t ht
    exact (infDist_outer_le_of_norm_proj_lt_one
      (hwt.trans_le ((min_le_left _ _).trans (by norm_num)))).trans_lt
      (by linarith [hwt.trans_le (min_le_right (1 / 2 : ℝ) (ε / 2))])
  obtain ⟨δw_att, hδw_att_pos, hatt_w⟩ := hproj_las.2
  obtain ⟨δw_trap, hδw_trap_pos, htrap_w⟩ := hproj_las.1.2 (1 / 2) (by norm_num)
  let δw_both : ℝ := min δw_att δw_trap
  have hδw_both_pos : 0 < δw_both := lt_min hδw_att_pos hδw_trap_pos
  let δ₀ : ℝ := min (1 / 2) (δw_both / 6)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  have hmem_ball : ∀ q : EuclideanSpace ℝ (Fin 3),
      ‖squaredRadiusAxialProj q - squaredRadiusAxialEquil‖ < 1 / 2 →
      q ∈ Metric.closedBall 0 3 := fun q hw ↦ by
    obtain ⟨hc0_le, hc1_le⟩ := abs_coord_proj_sub_equil_le q
    have hu_lt : q 0 ^ 2 + q 1 ^ 2 < 9 / 2 := by
      have := (abs_lt.mp (hc0_le.trans_lt hw)).2
      linarith
    have hz_abs : |q 2| < 1 := by
      rw [abs_lt]
      have := abs_lt.mp (hc1_le.trans_lt hw)
      constructor <;> linarith
    have hz_sq : q 2 ^ 2 < 1 := by
      have h : |q 2| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg (q 2)]
      rwa [sq_abs, one_pow] at h
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith
  refine ⟨hlyap_orbit, δ₀, hδ₀_pos, fun q₀ hq₀ ↦ ?_, fun q hq hinit ↦ ?_⟩
  · have hw0 : ‖squaredRadiusAxialProj q₀ - squaredRadiusAxialEquil‖ < δw_trap :=
      (norm_proj_sub_equil_le_of_infDist_lt_one
        (hq₀.trans_le (by linarith [min_le_left (1 / 2 : ℝ) (δw_both / 6)]))).trans_lt
        (by linarith [min_le_right (1 / 2 : ℝ) (δw_both / 6), min_le_right δw_att δw_trap])
    obtain ⟨γ, hγ0, hγ_sol, _⟩ :=
      existsUnique_globalForward_of_compactTrapping isOpen_univ
        (contDiff_hurwitzFamilyField μ e (k := 1)).contDiffOn (mem_univ q₀)
        (isCompact_closedBall 0 3) (subset_univ _)
        fun T γ _ hγ0 hγ t ht ↦ by
          let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ squaredRadiusAxialProj (γ s)
          have hw_loc : IsLocalForwardODESol (squaredRadiusAxialField μ) univ (w 0) t w :=
            ⟨ht.1, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦
              hasDerivWithinAt_squaredRadiusAxialProj_comp
                ((hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.mono Icc_subset_Ici_self)⟩
          have hw0' : ‖w 0 - squaredRadiusAxialEquil‖ < δw_trap := by
            simpa only [w, hγ0] using hw0
          exact hmem_ball (γ t) (htrap_w t ht.1 w hw_loc hw0' t ⟨ht.1, le_rfl⟩)
    exact ⟨γ, ⟨hγ0, fun _ _ ↦ mem_univ _, fun t ht ↦ (hγ_sol t ht).2.2.hasDerivWithinAt⟩⟩
  · let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ squaredRadiusAxialProj (q s)
    have hw_glob : IsGlobalForwardODESol (squaredRadiusAxialField μ) univ (w 0) w :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦
        hasDerivWithinAt_squaredRadiusAxialProj_comp (hq.2.2 s hs)⟩
    have hw0 : ‖w 0 - squaredRadiusAxialEquil‖ < δw_att :=
      (norm_proj_sub_equil_le_of_infDist_lt_one
        (hinit.trans_le (by linarith [min_le_left (1 / 2 : ℝ) (δw_both / 6)]))).trans_lt
        (by linarith [min_le_right (1 / 2 : ℝ) (δw_both / 6), min_le_left δw_att δw_trap])
    have hw_tend := hatt_w w hw_glob hw0
    rw [tendsto_iff_norm_sub_tendsto_zero] at hw_tend
    have hw_norm_tend : Tendsto (fun t ↦ ‖w t - squaredRadiusAxialEquil‖) atTop (𝓝 0) := by
      simpa only [sub_zero] using hw_tend
    have hev_lt : ∀ᶠ t in atTop, ‖w t - squaredRadiusAxialEquil‖ < 1 :=
      (tendsto_order.mp hw_norm_tend).2 1 zero_lt_one
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hw_norm_tend)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hev_lt] with t ht
    rw [sub_zero, Real.norm_of_nonneg infDist_nonneg]
    exact infDist_outer_le_of_norm_proj_lt_one ht

end OuterOrbitAsymptoticStability

end Papers.arxiv_2610_09176

end
