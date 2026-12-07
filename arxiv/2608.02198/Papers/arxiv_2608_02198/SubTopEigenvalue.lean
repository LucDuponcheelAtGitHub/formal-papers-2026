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

public import Papers.arxiv_2608_02198.Defs
public import Papers.arxiv_2608_02198.Regularity
public import Papers.arxiv_2608_02198.RadialExistence
public import Papers.arxiv_2608_02198.RadialEquivalence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Sub-Top Eigenvalue Nonexistence, Blow-Down, and Dirichlet Problems (`arXiv:2608.02198`, Section 4)

Formalization of Section 4 and the corresponding Section 1 headline results
of Isabeau Birindelli, Giulio Galise, and Hitoshi Ishii, *Balance between degenerate elliptic
operators and coercive Hamiltonians* (`arXiv:2608.02198`), under standard Lean axioms.

## Main declarations

* `radialEikonalConst`, `radial_subsolution_eikonal_lipschitz`: Remark 4.1 — every radial
  subsolution of $-\lambda_i(D^2 u) + |Du|^p = C$ ($i < N$, $p > 1$) on $B_R(y_0)$ is a 1D
  viscosity subsolution of $|U'| \le K$ and $K$-Lipschitz on $(R/2, R)$.
* `no_radial_blowUp_subsolution_subtop`, `no_blowUp_subsolution_subtop`: Theorem 1.1 —
  nonexistence of boundary blow-up viscosity subsolutions at any
  boundary point satisfying the interior sphere condition when $i < N$ and $p > 1$.
* `no_blowDown_subsolution_lambda1`, `exists_blowDown_solution_puncturedBall`: Remark 4.2 —
  nonexistence of boundary blow-down subsolutions for $i = 1$ under an
  interior sphere condition, versus existence of smooth radial blow-down solutions on a small
  punctured ball $B_R(0) \setminus \{0\}$ for $2 \le i \le N$ and $p \in (1, 2]$.
* `subTopBallThreshold`, `unique_dirichlet_ball_const_neg_zero`, `dirichlet_ball_const_neg_equiv`:
  Proposition 1.2 — equivalence, uniqueness, and sharp radius threshold
  $\bar R = (p - 1)^{(p-1)/p} / (p C^{(p-1)/p})$ for the undamped and damped Dirichlet problems
  on $B_R(0)$ with $f \equiv -C$ ($C > 0$, $i < N$).
* `existsUnique_dirichlet_subtop_uniformConvex`: Proposition 4.3 —
  existence and uniqueness for the damped Dirichlet problem on uniformly convex intersections of
  balls of radius $R \le \bar R$.

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`):
* Section 1 & Section 4.1 (Theorem 1.1, Remarks 4.1–4.2):
  `no_blowUp_subsolution_subtop`, `radial_subsolution_eikonal_lipschitz`,
  `no_blowDown_subsolution_lambda1`, `exists_blowDown_solution_puncturedBall`.
* Section 1 & Section 4.2:
  `subTopBallThreshold`, `unique_dirichlet_ball_const_neg_zero`,
  `dirichlet_ball_const_neg_equiv`, `existsUnique_dirichlet_subtop_uniformConvex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient InnerProductSpace NNReal

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Shared Helpers -/

section Helpers

private lemma eigVal_radial_sub_le {N : ℕ} {i : Fin N} (hi : i.1 + 1 < N) {U : ℝ → ℝ}
    {x y₀ : Euc N} (hx : x ≠ y₀) (hU : ContDiffAt ℝ 2 U ‖x - y₀‖) :
    eigVal i (TauCeti.hessianOperator (fun z ↦ U ‖z - y₀‖) x) ≤
      deriv U ‖x - y₀‖ / ‖x - y₀‖ := by
  rw [eigVal_def, Viscosity.hessianOperator_radial hx hU]
  exact Viscosity.orderedEig_rankOne_le_of_lt finrank_euclideanSpace_fin
    (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]) _ _ hi

private lemma eigVal_radial_eq_div_of_deriv2_le {N : ℕ} {i : Fin N} (hi : 0 < i.1) {U : ℝ → ℝ}
    {x : Euc N} (hx : x ≠ 0) (hU : ContDiffAt ℝ 2 U ‖x‖)
    (hle : deriv (deriv U) ‖x‖ ≤ deriv U ‖x‖ / ‖x‖) :
    eigVal i (TauCeti.hessianOperator (fun z ↦ U ‖z‖) x) = deriv U ‖x‖ / ‖x‖ := by
  have he : ‖‖x - (0 : Euc N)‖⁻¹ • (x - (0 : Euc N))‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]
  rw [eigVal_def, show (fun z : Euc N ↦ U ‖z‖) = fun z ↦ U ‖z - (0 : Euc N)‖ by simp,
    Viscosity.hessianOperator_radial hx (by simpa using hU),
    Viscosity.orderedEig_rankOne finrank_euclideanSpace_fin he _ _ i]
  simp only [sub_zero, hle, ↓reduceIte, Nat.ne_of_gt hi]

private lemma upperSemicontinuousOn_sub_continuousOn {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : UpperSemicontinuousOn f s) (hg : ContinuousOn g s) :
    UpperSemicontinuousOn (fun r ↦ f r - g r) s := fun r hr c hc ↦ by
  filter_upwards [hf r hr (f r + (c - (f r - g r)) / 2) (by linarith),
    (hg r hr).eventually (Ioi_mem_nhds (by linarith : g r - (c - (f r - g r)) / 2 < g r))]
    with t ht1 ht2
  change f t - g t < c; linarith

private lemma grad_hess_const {N : ℕ} (c : ℝ) (x : Euc N) :
    ∇ (fun _ : Euc N ↦ c) x = 0 ∧ TauCeti.hessianOperator (fun _ : Euc N ↦ c) x = 0 :=
  ⟨by simp [gradient], by
    rw [← TauCeti.fderiv_gradient,
      show ∇ (fun _ : Euc N ↦ c) = fun _ ↦ 0 from funext fun _ ↦ by simp [gradient]]; simp⟩

private lemma isSubsolutionOn_const_eigOp {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    (i : Fin N) {p : ℝ} (hp : 0 < p) {f : Euc N → ℝ} (hf : ∀ x ∈ Ω, 0 ≤ f x) :
    Viscosity.IsSubsolutionOn Ω (eigOp i p 0 f) (fun _ ↦ 0) := by
  rw [Viscosity.isSubsolutionOn_iff_classical hΩ contDiffOn_const
    (isDegenerateElliptic_eigOp i p 0 f)]
  intro x hx
  rw [eigOp_apply, (grad_hess_const 0 x).1, (grad_hess_const 0 x).2, eigVal_def,
    Viscosity.orderedEig_zero, norm_zero, Real.zero_rpow hp.ne']; linarith [hf x hx]

private lemma isSupersolutionOn_zero_eigOp_const_neg {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    (i : Fin N) {p γ C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) :
    Viscosity.IsSupersolutionOn Ω (eigOp i p γ (fun _ ↦ -C)) (fun _ ↦ 0) := by
  rw [Viscosity.isSupersolutionOn_iff_classical hΩ contDiffOn_const
    (isDegenerateElliptic_eigOp i p γ (fun _ ↦ -C))]
  intro x _
  rw [eigOp_apply, (grad_hess_const 0 x).1, (grad_hess_const 0 x).2, eigVal_def,
    Viscosity.orderedEig_zero, norm_zero, Real.zero_rpow hp.ne']; linarith

private lemma lipschitzOnWith_sInf {N : ℕ} {S : Set (Euc N)} {ℱ : Set (Euc N → ℝ)} {L : ℝ≥0}
    (hℱ_ne : ℱ.Nonempty) (hlip : ∀ g ∈ ℱ, LipschitzOnWith L g S)
    (hbdd : ∀ x ∈ S, BddBelow ((fun g : Euc N → ℝ ↦ g x) '' ℱ)) :
    LipschitzOnWith L (fun x ↦ sInf ((fun g : Euc N → ℝ ↦ g x) '' ℱ)) S := by
  have hstep : ∀ a ∈ S, ∀ b ∈ S,
      sInf ((fun g : Euc N → ℝ ↦ g b) '' ℱ) - sInf ((fun g : Euc N → ℝ ↦ g a) '' ℱ) ≤
        L * dist a b := fun a ha b hb ↦ by
    have hle : sInf ((fun g : Euc N → ℝ ↦ g b) '' ℱ) - L * dist a b ≤
        sInf ((fun g : Euc N → ℝ ↦ g a) '' ℱ) := le_csInf (hℱ_ne.image _) (by
      rintro _ ⟨g, hg, rfl⟩
      have h1 := csInf_le (hbdd b hb) ⟨g, hg, rfl⟩
      have h2 : |g a - g b| ≤ L * dist a b := by
        simpa [Real.dist_eq] using (hlip g hg).dist_le_mul a ha b hb
      linarith [(abs_le.mp h2).1])
    linarith
  exact LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hstep x hx y hy], by rw [dist_comm]; exact hstep y hy x hx⟩

private lemma lipschitzOnWith_sSup {N : ℕ} {S : Set (Euc N)} {ℱ : Set (Euc N → ℝ)} {L : ℝ≥0}
    (hℱ_ne : ℱ.Nonempty) (hlip : ∀ g ∈ ℱ, LipschitzOnWith L g S)
    (hbdd : ∀ x ∈ S, BddAbove ((fun g : Euc N → ℝ ↦ g x) '' ℱ)) :
    LipschitzOnWith L (fun x ↦ sSup ((fun g : Euc N → ℝ ↦ g x) '' ℱ)) S := by
  have hstep : ∀ a ∈ S, ∀ b ∈ S,
      sSup ((fun g : Euc N → ℝ ↦ g a) '' ℱ) - sSup ((fun g : Euc N → ℝ ↦ g b) '' ℱ) ≤
        L * dist a b := fun a ha b hb ↦ by
    have hle : sSup ((fun g : Euc N → ℝ ↦ g a) '' ℱ) ≤
        sSup ((fun g : Euc N → ℝ ↦ g b) '' ℱ) + L * dist a b := csSup_le (hℱ_ne.image _) (by
      rintro _ ⟨g, hg, rfl⟩
      have h1 := le_csSup (hbdd b hb) ⟨g, hg, rfl⟩
      have h2 : |g a - g b| ≤ L * dist a b := by
        simpa [Real.dist_eq] using (hlip g hg).dist_le_mul a ha b hb
      linarith [(abs_le.mp h2).2])
    linarith
  exact LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.dist_eq, abs_le]
    exact ⟨by rw [dist_comm]; linarith [hstep y hy x hx], hstep x hx y hy⟩

private lemma exists_mem_sphere_of_mem_frontier_iInter_ball {N : ℕ}
    {Ω Y : Set (Euc N)} {R : ℝ} (hΩ_open : IsOpen Ω) (hΩ_eq : Ω = ⋂ y ∈ Y, ball y R)
    {x : Euc N} (hx : x ∈ frontier Ω) : ∃ y ∈ Y, x ∈ sphere y R := by
  have hx_not : x ∉ Ω := by rw [← hΩ_open.interior_eq]; exact hx.2
  rw [hΩ_eq] at hx_not; simp only [mem_iInter, not_forall] at hx_not
  obtain ⟨y, hyY, hnot_ball⟩ := hx_not
  have hx_cl : x ∈ closedBall y R := closure_minimal
    (fun z hz ↦ ball_subset_closedBall (by rw [hΩ_eq] at hz; exact mem_iInter₂.mp hz y hyY))
    isClosed_closedBall hx.1
  exact ⟨y, hyY, mem_sphere.mpr (le_antisymm (mem_closedBall.mp hx_cl)
    (by simpa [mem_ball] using hnot_ball))⟩

end Helpers

/-! ### Section 1: Nonexistence of Blow-Up Subsolutions (Theorem 1.1 & Remark 4.1) -/

section NonexistenceBlowUp

variable {N : ℕ}

/-- The eikonal slope bound $K = \sup\{x \ge 0 \mid x^p - \frac{2}{R} x \le \max(C, 0)\}$ used in
Theorem 1.1 and Remark 4.1. -/
def radialEikonalConst (p C R : ℝ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ x ^ p - 2 * x / R ≤ max C 0}

/-- Definitional unfolding of `radialEikonalConst`. -/
theorem radialEikonalConst_def (p C R : ℝ) :
    radialEikonalConst p C R = sSup {x : ℝ | 0 ≤ x ∧ x ^ p - 2 * x / R ≤ max C 0} := by
  rw [radialEikonalConst]

private lemma bddAbove_radialEikonalSet {p R : ℝ} (hp : 1 < p) (hR : 0 < R) (C : ℝ) :
    BddAbove {x : ℝ | 0 ≤ x ∧ x ^ p - 2 * x / R ≤ max C 0} := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set C₀ := max C 0
  refine ⟨max ((4 / R) ^ (1 / (p - 1))) ((2 * C₀ + 1) ^ (1 / p)), fun z ⟨_, hz_le⟩ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hM1 : (4 / R) ^ (1 / (p - 1)) < z := lt_of_le_of_lt (le_max_left _ _) hlt
  have hM2 : (2 * C₀ + 1) ^ (1 / p) < z := lt_of_le_of_lt (le_max_right _ _) hlt
  have hz_pos : 0 < z := lt_trans (Real.rpow_pos_of_pos (by positivity) _) hM1
  have h1 : 4 / R < z ^ (p - 1) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hM1 hp1
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one] at h
  have h2 : 2 * C₀ + 1 < z ^ p := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hM2 hp0
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at h
  have h3 : 4 * z / R < z ^ p := by
    rw [show p = 1 + (p - 1) by ring, Real.rpow_add hz_pos, Real.rpow_one,
      show 4 * z / R = z * (4 / R) by ring]
    exact mul_lt_mul_of_pos_left h1 hz_pos
  linarith [show 4 * z / R = 2 * (2 * z / R) by ring]

/-- Positivity of `radialEikonalConst p C R` for $p > 1$ and $R > 0$. -/
theorem radialEikonalConst_pos {p R : ℝ} (hp : 1 < p) (hR : 0 < R) (C : ℝ) :
    0 < radialEikonalConst p C R := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set x₀ := (1 / R) ^ (1 / (p - 1))
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos (by positivity) _
  have hx₀_mem : x₀ ∈ {x : ℝ | 0 ≤ x ∧ x ^ p - 2 * x / R ≤ max C 0} := by
    refine ⟨hx₀_pos.le, ?_⟩
    have hxp : x₀ ^ p = x₀ / R := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hx₀_pos, Real.rpow_one, show x₀ ^ (p - 1) = 1 / R by
        dsimp [x₀]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one],
        mul_one_div]
    linarith [show 2 * x₀ / R = 2 * (x₀ / R) by ring, le_max_right C 0, div_pos hx₀_pos hR]
  rw [radialEikonalConst_def]
  exact lt_of_lt_of_le hx₀_pos (le_csSup (bddAbove_radialEikonalSet hp hR C) hx₀_mem)

private lemma radial_subsol_test_at {i : Fin N} (hi : i.1 + 1 < N) {p C R : ℝ}
    {y₀ : Euc N} {U : ℝ → ℝ}
    (hsub : Viscosity.IsSubsolutionOn (ball y₀ R) (eigOp i p 0 (fun _ ↦ C))
      (fun x ↦ U ‖x - y₀‖))
    {I : Set ℝ} (hI_open : IsOpen I) (hI : I ⊆ Ioo 0 R) {r₀ : ℝ} (hr₀ : r₀ ∈ I) {φ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ 2 φ r₀) (ht : TauCeti.PDE.TouchesFromAboveOn I U φ r₀) :
    -deriv φ r₀ / r₀ + |deriv φ r₀| ^ p ≤ C := by
  have hr₀_pos : 0 < r₀ := (hI hr₀).1
  set x₀ : Euc N := y₀ + r₀ • EuclideanSpace.single ⟨0, Nat.zero_lt_of_lt i.isLt⟩ (1 : ℝ)
  have hx₀_norm : ‖x₀ - y₀‖ = r₀ := by
    simp [x₀, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
  have hx₀_ne : x₀ ≠ y₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hx₀_norm; linarith
  have hx₀_ball : x₀ ∈ ball y₀ R := by simpa [mem_ball, dist_eq_norm, hx₀_norm] using (hI hr₀).2
  have hφ' : ContDiffAt ℝ 2 φ ‖x₀ - y₀‖ := by simpa only [hx₀_norm] using hφ
  have hψ_touch : TauCeti.PDE.TouchesFromAboveOn (ball y₀ R)
      (fun z ↦ U ‖z - y₀‖) (fun z ↦ φ ‖z - y₀‖) x₀ := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht ⊢
    refine ⟨hx₀_ball, by simpa only [hx₀_norm] using ht.2.1, ?_⟩
    have ht_nhds : ∀ᶠ r in 𝓝 r₀, U r ≤ φ r := by
      have h2 := ht.2.2; rwa [nhdsWithin_eq_nhds.mpr (hI_open.mem_nhds hr₀)] at h2
    have hcont : ContinuousAt (fun z : Euc N ↦ ‖z - y₀‖) x₀ :=
      (continuous_id.sub continuous_const).norm.continuousAt
    exact (hcont.tendsto.eventually (by simpa only [hx₀_norm] using ht_nhds)).filter_mono
      nhdsWithin_le_nhds
  have hres := hsub x₀ hx₀_ball (fun z ↦ φ ‖z - y₀‖) (Viscosity.contDiffAt_radial hx₀_ne hφ')
    hψ_touch
  rw [eigOp_apply, zero_mul, add_zero] at hres
  have hgrad : ‖∇ (fun z ↦ φ ‖z - y₀‖) x₀‖ = |deriv φ r₀| := by
    rw [← hx₀_norm]
    exact Viscosity.norm_gradient_radial hx₀_ne (hφ'.differentiableAt (by norm_num))
  have heig : eigVal i (TauCeti.hessianOperator (fun z ↦ φ ‖z - y₀‖) x₀) ≤ deriv φ r₀ / r₀ := by
    simpa only [hx₀_norm] using eigVal_radial_sub_le hi hx₀_ne hφ'
  rw [hgrad] at hres; rw [neg_div]; linarith

private lemma upper_lip_of_isRadSubsolutionOn_eikonal {a b K : ℝ} (hK : 0 < K)
    {U : ℝ → ℝ} (hU_usc : UpperSemicontinuousOn U (Ioo a b))
    (hsub : IsRadSubsolutionOn (Ioo a b) (fun _ _ q _ ↦ |q| - K) U) :
    ∀ r₁ ∈ Ioo a b, ∀ r₂ ∈ Ioo a b, r₁ < r₂ → U r₂ - U r₁ ≤ K * (r₂ - r₁) := by
  intro r₁ hr₁ r₂ hr₂ h12
  have hbound : ∀ c > K, ∀ ε > 0, U r₂ ≤ U r₁ + c * (r₂ - r₁) + ε / ((r₂ + b) / 2 - r₂) := by
    intro c hc ε hε
    set b' := (r₂ + b) / 2
    have hb'1 : r₂ < b' := by dsimp [b']; linarith [hr₂.2]
    have hb'2 : b' < b := by dsimp [b']; linarith [hr₂.2]
    have hIcc_sub : Icc r₁ b' ⊆ Ioo a b := fun r hr ↦
      ⟨lt_of_lt_of_le hr₁.1 hr.1, lt_of_le_of_lt hr.2 hb'2⟩
    obtain ⟨rM, _, hrM_max⟩ := (hU_usc.mono hIcc_sub).exists_isMaxOn
      ⟨r₁, left_mem_Icc.mpr (h12.trans hb'1).le⟩ isCompact_Icc
    let Φ : ℝ → ℝ := fun r ↦ U r₁ + c * (r - r₁) + ε / (b' - r)
    have hΦ_cont : ContinuousOn Φ (Ico r₁ b') :=
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).add
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun _ hr ↦ sub_ne_zero.mpr hr.2.ne')
    by_contra hnot; push Not at hnot
    set M_gap : ℝ := max (U rM - U r₁) 0 + 1
    have hM_gap_pos : 0 < M_gap := by dsimp [M_gap]; positivity
    set δ := min ((b' - r₁) / 2) (ε / M_gap)
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε hM_gap_pos)
    have hδ_lt : r₁ < b' - δ := by linarith [min_le_left ((b' - r₁) / 2) (ε / M_gap)]
    have hnear_neg : ∀ r ∈ Ico (b' - δ) b', U r - Φ r < 0 := fun r hr ↦ by
      have hUr : U r ≤ U rM := hrM_max ⟨by linarith [hr.1], hr.2.le⟩
      have hdiv_ge : M_gap ≤ ε / (b' - r) := le_trans ((le_div_iff₀ hδ_pos).mpr <| by
        have h := mul_le_mul_of_nonneg_left (min_le_right ((b' - r₁) / 2) (ε / M_gap)) hM_gap_pos.le
        rwa [mul_div_cancel₀ _ hM_gap_pos.ne'] at h)
        (div_le_div_of_nonneg_left hε.le (sub_pos.mpr hr.2) (by linarith [hr.1]))
      have hc_nn : 0 ≤ c * (r - r₁) := mul_nonneg (by linarith) (by linarith [hr.1])
      dsimp [Φ, M_gap] at hdiv_ge ⊢; linarith [le_max_left (U rM - U r₁) 0]
    have hsub_I : Icc r₁ (b' - δ) ⊆ Ioo a b := fun r hr ↦ hIcc_sub ⟨hr.1, by linarith [hr.2]⟩
    obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := (upperSemicontinuousOn_sub_continuousOn (hU_usc.mono hsub_I)
      (hΦ_cont.mono fun r hr ↦ ⟨hr.1, by linarith [hr.2]⟩)).exists_isMaxOn
      ⟨r₁, left_mem_Icc.mpr hδ_lt.le⟩ isCompact_Icc
    have hr₂_le : r₂ < b' - δ := by by_contra h; push Not at h; linarith [hnear_neg r₂ ⟨h, hb'1⟩]
    have hr₀_ge : 0 < U r₀ - Φ r₀ := lt_of_lt_of_le (by linarith) (hr₀_max ⟨h12.le, hr₂_le.le⟩)
    have hr₀_gt : r₁ < r₀ := lt_of_le_of_ne hr₀_mem.1 fun h ↦ by
      rw [← h] at hr₀_ge; dsimp [Φ] at hr₀_ge; linarith [div_pos hε (by linarith : 0 < b' - r₁)]
    have hr₀_lt : r₀ < b' - δ := lt_of_le_of_ne hr₀_mem.2 fun h ↦ by
      rw [h] at hr₀_ge; linarith [hnear_neg (b' - δ) ⟨le_rfl, by linarith⟩]
    let φ : ℝ → ℝ := fun r ↦ Φ r + (U r₀ - Φ r₀)
    have hbr₀_ne : b' - r₀ ≠ 0 := by linarith
    have hφ_cd2 : ContDiffAt ℝ 2 φ r₀ :=
      ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))).add
        (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) hbr₀_ne)).add contDiffAt_const
    have hφ_touch : TauCeti.PDE.TouchesFromAboveOn (Ioo a b) U φ r₀ := by
      rw [TauCeti.PDE.touchesFromAboveOn_iff]
      refine ⟨hsub_I hr₀_mem, by dsimp [φ]; ring, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hr₀_gt hr₀_lt)] with r hr
      have hmax : U r - Φ r ≤ U r₀ - Φ r₀ := hr₀_max (Ioo_subset_Icc_self hr)
      dsimp [φ]; linarith
    have hres := (isRadSubsolutionOn_iff.mp hsub) r₀ (hsub_I hr₀_mem) φ hφ_cd2 hφ_touch
    have hd_φ : HasDerivAt φ (c + ε / (b' - r₀) ^ 2) r₀ := by
      have h1 := (hasDerivAt_const r₀ (U r₁)).add (((hasDerivAt_id r₀).sub_const r₁).const_mul c)
      have h2 := (((hasDerivAt_const r₀ b').sub (hasDerivAt_id r₀)).inv hbr₀_ne).const_mul ε
      exact (((h1.add h2).add_const (U r₀ - Φ r₀)).congr_of_eventuallyEq (Eventually.of_forall
        fun r ↦ by simp [φ, Φ, div_eq_mul_inv])).congr_deriv (by dsimp; ring)
    have hpos : 0 < ε / (b' - r₀) ^ 2 := div_pos hε (sq_pos_of_pos (by linarith))
    rw [hd_φ.deriv, abs_of_pos (by linarith : 0 < c + ε / (b' - r₀) ^ 2)] at hres; linarith
  have hfor_c : ∀ c > K, U r₂ - U r₁ ≤ c * (r₂ - r₁) := fun c hc ↦ by
    by_contra hgt; push Not at hgt
    set gap := U r₂ - U r₁ - c * (r₂ - r₁)
    have hden : 0 < (r₂ + b) / 2 - r₂ := by linarith [hr₂.2]
    have h1 := hbound c hc (gap * ((r₂ + b) / 2 - r₂) / 2) (by dsimp [gap]; positivity)
    rw [div_right_comm, mul_div_cancel_right₀ _ hden.ne'] at h1; dsimp [gap] at h1; linarith
  by_contra hgt; push Not at hgt
  set c := K + (U r₂ - U r₁ - K * (r₂ - r₁)) / (2 * (r₂ - r₁))
  have h1 := hfor_c c (by
    dsimp [c]; linarith [div_pos (sub_pos.mpr hgt) (mul_pos two_pos (sub_pos.mpr h12))])
  have h2 : c * (r₂ - r₁) = K * (r₂ - r₁) + (U r₂ - U r₁ - K * (r₂ - r₁)) / 2 := by
    dsimp [c]; field_simp [(sub_pos.mpr h12).ne']
  linarith

private lemma lipschitzOnWith_of_isRadSubsolutionOn_eikonal {a b K : ℝ} (hK : 0 < K)
    {U : ℝ → ℝ} (hU_usc : UpperSemicontinuousOn U (Ioo a b))
    (hsub : IsRadSubsolutionOn (Ioo a b) (fun _ _ q _ ↦ |q| - K) U) :
    LipschitzOnWith ⟨K, hK.le⟩ U (Ioo a b) := by
  have hup := upper_lip_of_isRadSubsolutionOn_eikonal hK hU_usc hsub
  let V : ℝ → ℝ := fun t ↦ U (-t)
  have hneg_t : ∀ {u v s : ℝ}, Tendsto (fun r : ℝ ↦ -r) (𝓝[Ioo u v] s) (𝓝[Ioo (-v) (-u)] (-s)) :=
    fun {_ _ s} ↦ tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_neg.continuousAt (x := s)).tendsto.mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with r hr
          exact ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
  have hV_usc : UpperSemicontinuousOn V (Ioo (-b) (-a)) := fun t ht c hc ↦ by
    have h2 : Tendsto (fun r : ℝ ↦ -r) (𝓝[Ioo (-b) (-a)] t) (𝓝[Ioo a b] (-t)) := by
      simpa only [neg_neg] using hneg_t (u := -b) (v := -a) (s := t)
    exact h2.eventually (hU_usc (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ c hc)
  have hV_sub : IsRadSubsolutionOn (Ioo (-b) (-a)) (fun _ _ q _ ↦ |q| - K) V := by
    rw [isRadSubsolutionOn_iff]; intro t₀ ht₀ φ hφ ht
    have ht' : TauCeti.PDE.TouchesFromAboveOn (Ioo a b) U (fun r ↦ φ (-r)) (-t₀) := by
      rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht ⊢
      refine ⟨⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩, by simpa [V] using ht.2.1, ?_⟩
      have h2 : Tendsto (fun r : ℝ ↦ -r) (𝓝[Ioo a b] (-t₀)) (𝓝[Ioo (-b) (-a)] t₀) := by
        simpa only [neg_neg] using hneg_t (u := a) (v := b) (s := -t₀)
      filter_upwards [h2.eventually ht.2.2] with r hr; simpa [V] using hr
    have hφ' : ContDiffAt ℝ 2 φ (- -t₀) := by simpa only [neg_neg] using hφ
    have hres := (isRadSubsolutionOn_iff.mp hsub) (-t₀) ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
      (fun r ↦ φ (-r)) (hφ'.comp (-t₀) contDiff_neg.contDiffAt) ht'
    have hd : HasDerivAt (fun r : ℝ ↦ φ (-r)) (-deriv φ t₀) (-t₀) := by
      simpa only [Function.comp_def, neg_neg, mul_neg_one] using
        (hφ'.differentiableAt (by norm_num)).hasDerivAt.comp (-t₀) (hasDerivAt_neg (-t₀))
    rw [hd.deriv, abs_neg] at hres; exact hres
  have hdn : ∀ r₁ ∈ Ioo a b, ∀ r₂ ∈ Ioo a b, r₁ < r₂ → U r₁ - U r₂ ≤ K * (r₂ - r₁) := by
    intro r₁ hr₁ r₂ hr₂ h12
    have h := upper_lip_of_isRadSubsolutionOn_eikonal hK hV_usc hV_sub
      (-r₂) ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩
      (-r₁) ⟨by linarith [hr₁.2], by linarith [hr₁.1]⟩ (by linarith)
    simp only [V, neg_neg] at h; linarith
  refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_
  change dist (U r₁) (U r₂) ≤ K * dist r₁ r₂
  rcases lt_trichotomy r₁ r₂ with h12 | rfl | h21
  · rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr h12), neg_sub, abs_le]
    exact ⟨by linarith [hup r₁ hr₁ r₂ hr₂ h12], hdn r₁ hr₁ r₂ hr₂ h12⟩
  · simp
  · rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr h21), abs_le]
    exact ⟨by linarith [hdn r₂ hr₂ r₁ hr₁ h21], hup r₂ hr₂ r₁ hr₁ h21⟩

/-- **Remark 4.1**: a radial USC viscosity subsolution $u(x) = U(\|x - y_0\|)$ of
$-\lambda_i(D^2 u) + |Du|^p = C$ ($i < N$, $p > 1$) on $B_R(y_0)$ satisfies the 1D eikonal
inequality $|U'| \le K$ in the viscosity sense on $(R/2, R)$ with $K = \mathrm{radialEikonalConst}
\ p\ C\ R$, and is therefore $K$-Lipschitz continuous on $(R/2, R)$. -/
theorem radial_subsolution_eikonal_lipschitz {i : Fin N} (hi : i.1 + 1 < N) {p C R : ℝ}
    (hp : 1 < p) (hR : 0 < R) (y₀ : EuclideanSpace ℝ (Fin N)) {U : ℝ → ℝ}
    (hU_usc : UpperSemicontinuousOn U (Ioo (R / 2) R))
    (hsub : Viscosity.IsSubsolutionOn (ball y₀ R) (eigOp i p 0 (fun _ ↦ C))
      (fun x ↦ U ‖x - y₀‖)) :
    IsRadSubsolutionOn (Ioo (R / 2) R) (fun _ _ q _ ↦ |q| - radialEikonalConst p C R) U ∧
    LipschitzOnWith ⟨radialEikonalConst p C R, (radialEikonalConst_pos hp hR C).le⟩
      U (Ioo (R / 2) R) := by
  have heik : IsRadSubsolutionOn (Ioo (R / 2) R)
      (fun _ _ q _ ↦ |q| - radialEikonalConst p C R) U := by
    rw [isRadSubsolutionOn_iff]; intro r₀ hr₀ φ hφ ht
    have htest := radial_subsol_test_at hi hsub isOpen_Ioo
      (fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩) hr₀ hφ ht
    have hdiv : deriv φ r₀ / r₀ ≤ 2 * |deriv φ r₀| / R := by
      calc deriv φ r₀ / r₀ ≤ |deriv φ r₀| / r₀ :=
            div_le_div_of_nonneg_right (le_abs_self _) (by linarith [hr₀.1])
        _ ≤ |deriv φ r₀| / (R / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hr₀.1.le
        _ = 2 * |deriv φ r₀| / R := by ring
    rw [neg_div] at htest
    have hle : |deriv φ r₀| ≤ radialEikonalConst p C R := by
      rw [radialEikonalConst_def]
      exact le_csSup (bddAbove_radialEikonalSet hp hR C)
        ⟨abs_nonneg _, by linarith [le_max_left C 0]⟩
    linarith
  exact ⟨heik, lipschitzOnWith_of_isRadSubsolutionOn_eikonal
    (radialEikonalConst_pos hp hR C) hU_usc heik⟩

/-- **Theorem 1.1, Step 2**: there is no radial USC viscosity subsolution $u(x) = U(\|x - y_0\|)$
of $-\lambda_i(D^2 u) + |Du|^p = C$ ($i < N$, $p > 1$) on $B_R(y_0)$ blowing up as $r \to R^-$. -/
theorem no_radial_blowUp_subsolution_subtop {i : Fin N} (hi : i.1 + 1 < N) {p C R : ℝ}
    (hp : 1 < p) (hR : 0 < R) (y₀ : EuclideanSpace ℝ (Fin N)) :
    ¬ ∃ U : ℝ → ℝ,
        UpperSemicontinuousOn U (Ico 0 R) ∧
        Viscosity.IsSubsolutionOn (ball y₀ R) (eigOp i p 0 (fun _ ↦ C)) (fun x ↦ U ‖x - y₀‖) ∧
        Tendsto U (𝓝[<] R) atTop := by
  rintro ⟨U, hU_usc, hsub, hblow⟩
  have hlip := (radial_subsolution_eikonal_lipschitz hi hp hR y₀
    (hU_usc.mono fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩) hsub).2
  set r₀ : ℝ := 2 * R / 3; set K := radialEikonalConst p C R
  have hr₀ : r₀ ∈ Ioo (R / 2) R := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hK : 0 < K := radialEikonalConst_pos hp hR C
  obtain ⟨r, hr, hr_big⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT (by linarith : R / 2 < R))
    ((Filter.tendsto_atTop.mp hblow) (U r₀ + K * R + 1))).exists
  have hd := hlip.dist_le_mul r hr r₀ hr₀
  rw [Real.dist_eq, Real.dist_eq] at hd
  change |U r - U r₀| ≤ K * |r - r₀| at hd
  have hdist : |r - r₀| ≤ R := abs_le.mpr ⟨by linarith [hr.1, hr₀.2], by linarith [hr.2, hr₀.1]⟩
  linarith [(abs_le.mp hd).2, mul_le_mul_of_nonneg_left hdist hK.le]

/-- **Theorem 1.1**: for $p > 1$, $i < N$, $C \in \mathbb{R}$, and an open
set $\Omega \subseteq \mathbb{R}^N$ satisfying the interior sphere condition at
$x_0 \in \partial\Omega$, there exists no viscosity subsolution $u \in \mathrm{USC}(\Omega)$ of
$-\lambda_i(D^2 u) + |Du|^p = C$ in $\Omega$ satisfying $\lim_{x \to x_0} u(x) = +\infty$. -/
theorem no_blowUp_subsolution_subtop {i : Fin N} (hi : i.1 + 1 < N) {p C : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (_hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hsph : HasInteriorSphereAt Ω x₀) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
        UpperSemicontinuousOn u Ω ∧
        Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun _ ↦ C)) u ∧
        Tendsto u (𝓝[Ω] x₀) atTop := by
  rintro ⟨u, hu_usc, hu_sub, hblow⟩
  obtain ⟨_, y₀, R, hR, hball, hx₀_sph⟩ := hasInteriorSphereAt_iff.mp hsph
  obtain ⟨W, hW_usc, _, hW_ge, hW_sub⟩ :=
    exists_radial_subsolution_on_ball (Nat.zero_lt_of_lt i.isLt) i (zero_lt_one.trans hp) y₀
      (f := fun _ ↦ C) continuousOn_const (hu_usc.mono hball) (hu_sub.mono isOpen_ball hball)
  have hx₀_norm : ‖x₀ - y₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hx₀_sph
  let γ : ℝ → Euc N := fun r ↦ y₀ + (r / R) • (x₀ - y₀)
  have hγ_norm : ∀ r ∈ Ico 0 R, ‖γ r - y₀‖ = r := fun r hr ↦ by
    simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr.1 hR.le), hx₀_norm, div_mul_cancel₀ _ hR.ne']
  have hγ_ball : ∀ r ∈ Ico 0 R, γ r ∈ ball y₀ R := fun r hr ↦ by
    simpa [mem_ball, dist_eq_norm, hγ_norm r hr] using hr.2
  have hγ_tend : Tendsto γ (𝓝[<] R) (𝓝[Ω] x₀) := tendsto_nhdsWithin_iff.mpr
    ⟨by have hcont : Continuous γ :=
          continuous_const.add ((continuous_id.div_const R).smul continuous_const)
        simpa [γ, div_self hR.ne'] using (hcont.continuousAt (x := R)).tendsto.mono_left
          nhdsWithin_le_nhds,
     by filter_upwards [Ioo_mem_nhdsLT hR] with r hr; exact hball (hγ_ball r ⟨hr.1.le, hr.2⟩)⟩
  have hW_blow : Tendsto W (𝓝[<] R) atTop := tendsto_atTop_mono' (𝓝[<] R) (by
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    simpa only [Function.comp_apply, hγ_norm r ⟨hr.1.le, hr.2⟩] using
      hW_ge (γ r) (hγ_ball r ⟨hr.1.le, hr.2⟩)) (hblow.comp hγ_tend)
  exact no_radial_blowUp_subsolution_subtop hi hp hR y₀ ⟨W, hW_usc, hW_sub, hW_blow⟩

end NonexistenceBlowUp

/-! ### Section 2: Blow-Down Behavior (Remark 4.2) -/

section BlowDown

variable {N : ℕ}

/-- **Remark 4.2(a)**: for $i = 1$ (index `⟨0, hN⟩`), $p > 1$,
$C \in \mathbb{R}$, and an open set $\Omega \subseteq \mathbb{R}^N$ satisfying the interior sphere
condition at $x_0 \in \partial\Omega$, there exists no viscosity subsolution
$u \in \mathrm{USC}(\Omega)$ of $-\lambda_1(D^2 u) + |Du|^p = C$ in $\Omega$ satisfying
$\lim_{x \to x_0} u(x) = -\infty$. -/
theorem no_blowDown_subsolution_lambda1 (hN : 0 < N) {p : ℝ} (_hp : 1 < p) (C : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (_hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hsph : HasInteriorSphereAt Ω x₀) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
        UpperSemicontinuousOn u Ω ∧
        Viscosity.IsSubsolutionOn Ω (eigOp ⟨0, hN⟩ p 0 (fun _ ↦ C)) u ∧
        Tendsto u (𝓝[Ω] x₀) atBot := by
  rintro ⟨u, hu_usc, hu_sub, hblow⟩
  obtain ⟨_, y₀, R, hR, hball, hx₀_sph⟩ := hasInteriorSphereAt_iff.mp hsph
  let g : Euc N → ℝ := fun x ↦ u x + (C / 2) * ‖x‖ ^ 2
  have hg_conv : ConvexOn ℝ (ball y₀ R) g :=
    semiconvex_of_subsolution_lambda1 hN isOpen_ball (convex_ball y₀ R) p C
      (hu_usc.mono hball) (hu_sub.mono isOpen_ball hball)
  have hcl_sub : closedBall y₀ (R / 2) ⊆ ball y₀ R := closedBall_subset_ball (by linarith)
  obtain ⟨zM, _, hzM_max⟩ := (isCompact_closedBall y₀ (R / 2)).exists_isMaxOn
    ⟨y₀, mem_closedBall_self (by positivity)⟩ ((hg_conv.continuousOn isOpen_ball).mono hcl_sub)
  have hu_lower : ∀ x ∈ ball y₀ R,
      3 * g y₀ - 2 * g zM - (|C| / 2) * (‖y₀‖ + R) ^ 2 ≤ u x := fun x hx ↦ by
    set z : Euc N := y₀ - (1 / 2 : ℝ) • (x - y₀)
    have hx' : ‖x - y₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
    have hz_cl : z ∈ closedBall y₀ (R / 2) := by
      rw [mem_closedBall, dist_eq_norm, show z - y₀ = -((1 / 2 : ℝ) • (x - y₀)) by dsimp [z]; abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have hineq := hg_conv.2 hx (hcl_sub hz_cl) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (1 / 3 : ℝ) + 2 / 3 = 1)
    rw [show (1 / 3 : ℝ) • x + (2 / 3 : ℝ) • z = y₀ by dsimp [z]; module] at hineq
    simp only [smul_eq_mul] at hineq
    have hnx : ‖x‖ ≤ ‖y₀‖ + R := by
      calc ‖x‖ = ‖(x - y₀) + y₀‖ := by abel_nf
        _ ≤ ‖x - y₀‖ + ‖y₀‖ := norm_add_le _ _
        _ ≤ ‖y₀‖ + R := by linarith
    have hCterm : (C / 2) * ‖x‖ ^ 2 ≤ (|C| / 2) * (‖y₀‖ + R) ^ 2 :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self C) (by norm_num))
        (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg x) hnx 2) (by positivity))
    have hgz : g z ≤ g zM := hzM_max hz_cl
    dsimp [g] at hineq hgz ⊢; linarith
  have hx₀_norm : ‖x₀ - y₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hx₀_sph
  let γ : ℝ → Euc N := fun t ↦ y₀ + t • (x₀ - y₀)
  have hγ_ball : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ ball y₀ R := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm, show γ t - y₀ = t • (x₀ - y₀) by simp [γ], norm_smul,
      Real.norm_eq_abs, abs_of_pos ht.1, hx₀_norm]; nlinarith [ht.2]
  have hγ_tend : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝[Ω] x₀) := tendsto_nhdsWithin_iff.mpr
    ⟨by have hcont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
        simpa [γ] using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
     by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht; exact hball (hγ_ball t ht)⟩
  obtain ⟨t, ht_Ioo, ht_small⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
    ((Filter.tendsto_atBot.mp (hblow.comp hγ_tend))
      (3 * g y₀ - 2 * g zM - (|C| / 2) * (‖y₀‖ + R) ^ 2 - 1))).exists
  simp only [Function.comp_apply] at ht_small; linarith [hu_lower (γ t) (hγ_ball t ht_Ioo)]

/-- **Remark 4.2(b)**: for $N \ge 2$, $i \ge 2$ (`0 < i.1`),
$p \in (1, 2]$, and any $C \in \mathbb{R}$, there exist $R > 0$ and a $C^2$ radial classical and
viscosity solution $u$ of $-\lambda_i(D^2 u) + |Du|^p = C$ on the punctured ball
$B_R(0) \setminus \{0\}$ satisfying $\lim_{x \to 0} u(x) = -\infty$. -/
theorem exists_blowDown_solution_puncturedBall {N : ℕ} (_hN : 1 < N) {i : Fin N} (hi : 0 < i.1)
    {p : ℝ} (hp : p ∈ Set.Ioc 1 2) (C : ℝ) :
    ∃ R > 0, ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsRadialOn 0 (ball 0 R \ {0}) u ∧
      ContDiffOn ℝ 2 u (ball 0 R \ {0}) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0},
        eigOp i p 0 (fun _ ↦ C) x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0) ∧
      Viscosity.IsSolutionOn (ball 0 R \ {0}) (eigOp i p 0 (fun _ ↦ C)) u ∧
      Tendsto u (𝓝[ball 0 R \ {0}] 0) atBot := by
  have hp1 : 1 < p := hp.1
  have hp2 : p ≤ 2 := hp.2
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp1
  let φ : ℝ → ℝ := fun w ↦ w ^ p - w
  set wMin : ℝ := (1 / p) ^ (1 / (p - 1))
  have hwMin_pos : 0 < wMin := Real.rpow_pos_of_pos (by positivity) _
  have hwMin_lt1 : wMin < 1 :=
    Real.rpow_lt_one (by positivity) (by rw [div_lt_one hp0]; exact hp1) (by positivity)
  have hφ_deriv : ∀ w > 0, HasDerivAt φ (p * w ^ (p - 1) - 1) w := fun w hw ↦
    (Real.hasDerivAt_rpow_const (p := p) (x := w) (Or.inl hw.ne')).sub (hasDerivAt_id w)
  have hφ_dpos : ∀ w > wMin, 0 < p * w ^ (p - 1) - 1 := fun w hw ↦ by
    have hpow := Real.rpow_lt_rpow hwMin_pos.le hw hpm1
    rw [show wMin ^ (p - 1) = 1 / p by
      dsimp [wMin]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpm1.ne',
        Real.rpow_one]] at hpow
    have hmul := mul_lt_mul_of_pos_left hpow hp0; rw [mul_one_div_cancel hp0.ne'] at hmul; linarith
  have hφ_cont : ContinuousOn φ (Ici wMin) :=
    (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hp0.le).continuousOn.sub continuousOn_id
  have hφ_mono : StrictMonoOn φ (Ici wMin) :=
    strictMonoOn_of_deriv_pos (convex_Ici wMin) hφ_cont fun w hw ↦ by
      rw [interior_Ici] at hw; rw [(hφ_deriv w (hwMin_pos.trans hw)).deriv]; exact hφ_dpos w hw
  have hφ_surj : ∀ y > φ wMin, ∃ w > wMin, φ w = y := fun y hy ↦ by
    set B : ℝ := max ((2 : ℝ) ^ (1 / (p - 1))) (max (wMin + 1) (|y| + 1))
    have hB2 : wMin + 1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    have hB3 : |y| + 1 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
    have hBp1 : 2 ≤ B ^ (p - 1) := by
      have h := Real.rpow_le_rpow (by positivity) (le_max_left _ _ : _ ≤ B) hpm1.le
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hpm1.ne',
        Real.rpow_one] at h
    have hBp : 2 * B ≤ B ^ p := by
      conv_rhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add (by linarith : 0 < B), Real.rpow_one]; nlinarith
    obtain ⟨w, hw, hw_eq⟩ := intermediate_value_Icc (by linarith : wMin ≤ B)
      (hφ_cont.mono fun _ ht ↦ ht.1) ⟨hy.le, by dsimp [φ]; linarith [le_abs_self y]⟩
    exact ⟨w, lt_of_le_of_ne hw.1 fun h ↦ by rw [← h] at hw_eq; linarith, hw_eq⟩
  let ψ : ℝ → ℝ := fun y ↦ if h : φ wMin < y then (hφ_surj y h).choose else 1
  have hψ_gt : ∀ {y}, φ wMin < y → wMin < ψ y := fun hy ↦ by
    simp only [ψ, hy, ↓reduceDIte]; exact (hφ_surj _ hy).choose_spec.1
  have hψ_eq : ∀ {y}, φ wMin < y → φ (ψ y) = y := fun hy ↦ by
    simp only [ψ, hy, ↓reduceDIte]; exact (hφ_surj _ hy).choose_spec.2
  have hψ_leftInv : ∀ {w}, wMin < w → ψ (φ w) = w := fun hw ↦
    hφ_mono.injOn (hψ_gt (hφ_mono le_rfl hw.le hw)).le hw.le (hψ_eq (hφ_mono le_rfl hw.le hw))
  have hψ_mono : StrictMonoOn ψ (Ioi (φ wMin)) := fun y₁ hy₁ y₂ hy₂ h12 ↦ by
    by_contra h; push Not at h
    have hle := hφ_mono.monotoneOn (hψ_gt hy₂).le (hψ_gt hy₁).le h
    rw [hψ_eq hy₁, hψ_eq hy₂] at hle; linarith
  have hψ_contAt : ∀ {y₀}, φ wMin < y₀ → ContinuousAt ψ y₀ := fun {y₀} hy₀ ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    set ε' := min (ε / 2) ((ψ y₀ - wMin) / 2)
    have hε'_pos : 0 < ε' := lt_min (by linarith) (by linarith [hψ_gt hy₀])
    have hwL : wMin < ψ y₀ - ε' := by linarith [min_le_right (ε / 2) ((ψ y₀ - wMin) / 2)]
    have hwR : wMin < ψ y₀ + ε' := by linarith [hψ_gt hy₀]
    have hφL : φ (ψ y₀ - ε') < y₀ := by
      have h := hφ_mono hwL.le (hψ_gt hy₀).le (by linarith); rwa [hψ_eq hy₀] at h
    have hφR : y₀ < φ (ψ y₀ + ε') := by
      have h := hφ_mono (hψ_gt hy₀).le hwR.le (by linarith); rwa [hψ_eq hy₀] at h
    refine ⟨min (y₀ - φ (ψ y₀ - ε')) (φ (ψ y₀ + ε') - y₀), lt_min (by linarith) (by linarith),
      fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 : φ (ψ y₀ - ε') < y := by
      linarith [(abs_lt.mp hy).1, min_le_left (y₀ - φ (ψ y₀ - ε')) (φ (ψ y₀ + ε') - y₀)]
    have h2 : y < φ (ψ y₀ + ε') := by
      linarith [(abs_lt.mp hy).2, min_le_right (y₀ - φ (ψ y₀ - ε')) (φ (ψ y₀ + ε') - y₀)]
    have hy_gt : φ wMin < y := lt_trans (hφ_mono le_rfl hwL.le hwL) h1
    have hψL : ψ y₀ - ε' < ψ y := by
      have h := hψ_mono (hφ_mono le_rfl hwL.le hwL) hy_gt h1; rwa [hψ_leftInv hwL] at h
    have hψR : ψ y < ψ y₀ + ε' := by
      have h := hψ_mono hy_gt (hφ_mono le_rfl hwR.le hwR) h2; rwa [hψ_leftInv hwR] at h
    rw [abs_lt]; constructor <;> linarith [min_le_left (ε / 2) ((ψ y₀ - wMin) / 2)]
  have hψ_deriv : ∀ {y₀}, φ wMin < y₀ →
      HasDerivAt ψ (p * (ψ y₀) ^ (p - 1) - 1)⁻¹ y₀ := fun {y₀} hy₀ ↦ by
    rw [hasDerivAt_iff_tendsto_slope]
    have hψ_tend : Tendsto ψ (𝓝[≠] y₀) (𝓝[≠] (ψ y₀)) := tendsto_nhdsWithin_iff.mpr
      ⟨(hψ_contAt hy₀).tendsto.mono_left nhdsWithin_le_nhds, by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hy₀), self_mem_nhdsWithin]
          with y hy hne heq
        have hne' : y ≠ y₀ := hne
        exact hne' (by rw [← hψ_eq hy, ← hψ_eq hy₀, Set.mem_singleton_iff.mp heq])⟩
    refine (((hasDerivAt_iff_tendsto_slope.mp (hφ_deriv (ψ y₀)
      (hwMin_pos.trans (hψ_gt hy₀)))).comp hψ_tend).inv₀
        (hφ_dpos (ψ y₀) (hψ_gt hy₀)).ne').congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hy₀), self_mem_nhdsWithin] with y hy _
    simp only [Function.comp_apply, slope_def_field, hψ_eq hy, hψ_eq hy₀, inv_div]
  set w₁ : ℝ := (wMin + 1) / 2
  have hw₁_gt : wMin < w₁ := by dsimp [w₁]; linarith
  have hφ_w₁_neg : φ w₁ < 0 := by
    have h := hφ_mono hw₁_gt.le hwMin_lt1.le (by dsimp [w₁]; linarith); simpa [φ] using h
  set m : ℝ := -φ w₁
  have hm_pos : 0 < m := neg_pos.mpr hφ_w₁_neg
  set R : ℝ := min 1 ((m / (2 * (|C| + 1))) ^ ((p - 1) / p))
  have hR_pos : 0 < R := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hCr_gt : ∀ r ∈ Ioo 0 R, φ w₁ < C * r ^ (p / (p - 1)) := fun r hr ↦ by
    have hRpow : R ^ (p / (p - 1)) ≤ m / (2 * (|C| + 1)) := by
      have h := Real.rpow_le_rpow hR_pos.le (min_le_right 1 _) (by positivity : 0 ≤ p / (p - 1))
      rwa [← Real.rpow_mul (by positivity),
        show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hpm1.ne'], Real.rpow_one] at h
    have hrpow : r ^ (p / (p - 1)) < m / (2 * (|C| + 1)) :=
      lt_of_lt_of_le (Real.rpow_lt_rpow hr.1.le hr.2 (by positivity)) hRpow
    have habs : |C * r ^ (p / (p - 1))| ≤ m / 2 := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
      calc |C| * r ^ (p / (p - 1))
          ≤ (|C| + 1) * (m / (2 * (|C| + 1))) :=
            mul_le_mul (by linarith) hrpow.le (Real.rpow_nonneg hr.1.le _) (by positivity)
        _ = m / 2 := by field_simp [show |C| + 1 ≠ 0 by positivity]
    have := (abs_le.mp habs).1; dsimp [m] at this; linarith
  have hCr_dom : ∀ r ∈ Ioo 0 R, φ wMin < C * r ^ (p / (p - 1)) := fun r hr ↦
    lt_trans (hφ_mono le_rfl hw₁_gt.le hw₁_gt) (hCr_gt r hr)
  let q : ℝ → ℝ := fun r ↦ r ^ (-(1 / (p - 1))) * ψ (C * r ^ (p / (p - 1)))
  have hq_ge : ∀ r ∈ Ioo 0 R, w₁ * r⁻¹ ≤ q r := fun r hr ↦ by
    have hw_ge : w₁ < ψ (C * r ^ (p / (p - 1))) := by
      have h := hψ_mono (hφ_mono le_rfl hw₁_gt.le hw₁_gt) (hCr_dom r hr) (hCr_gt r hr)
      rwa [hψ_leftInv hw₁_gt] at h
    have hrpow_ge : r⁻¹ ≤ r ^ (-(1 / (p - 1))) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hr.1 (hr.2.le.trans (min_le_left _ _))
        (by have : (1 : ℝ) ≤ 1 / (p - 1) := (le_div_iff₀ hpm1).mpr (by linarith); linarith)
    calc w₁ * r⁻¹ = r⁻¹ * w₁ := mul_comm _ _
      _ ≤ r ^ (-(1 / (p - 1))) * ψ (C * r ^ (p / (p - 1))) :=
        mul_le_mul hrpow_ge hw_ge.le (hwMin_pos.trans hw₁_gt).le (Real.rpow_nonneg hr.1.le _)
  have hq_pos : ∀ r ∈ Ioo 0 R, 0 < q r := fun r hr ↦
    lt_of_lt_of_le (mul_pos (hwMin_pos.trans hw₁_gt) (inv_pos.mpr hr.1)) (hq_ge r hr)
  have hq_eq : ∀ r ∈ Ioo 0 R, q r ^ p - q r / r = C := fun r hr ↦ by
    set w := ψ (C * r ^ (p / (p - 1)))
    have h1 : q r ^ p = r ^ (-(p / (p - 1))) * w ^ p := by
      dsimp [q, w]
      rw [Real.mul_rpow (Real.rpow_nonneg hr.1.le _) (hwMin_pos.trans (hψ_gt (hCr_dom r hr))).le,
        ← Real.rpow_mul hr.1.le]; congr 2; ring
    have h2 : q r / r = r ^ (-(p / (p - 1))) * w := by
      dsimp [q, w]
      rw [mul_div_right_comm, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr.1]
      congr 2; field_simp [hpm1.ne']; ring
    rw [h1, h2, ← mul_sub, show w ^ p - w = φ w from rfl, hψ_eq (hCr_dom r hr), ← mul_assoc,
      mul_comm (r ^ (-(p / (p - 1)))) C, mul_assoc, ← Real.rpow_add hr.1, neg_add_cancel,
      Real.rpow_zero, mul_one]
  have hq_cd1 : ContDiffOn ℝ 1 q (Ioo 0 R) := by
    let dq : ℝ → ℝ := fun r ↦
      -(1 / (p - 1)) * r ^ (-(1 / (p - 1)) - 1) * ψ (C * r ^ (p / (p - 1))) +
      r ^ (-(1 / (p - 1))) * ((p * (ψ (C * r ^ (p / (p - 1)))) ^ (p - 1) - 1)⁻¹ *
        (C * ((p / (p - 1)) * r ^ (p / (p - 1) - 1))))
    have hhd : ∀ r ∈ Ioo 0 R, HasDerivAt q (dq r) r := fun r hr ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / (p - 1))))
          (-(1 / (p - 1)) * r ^ (-(1 / (p - 1)) - 1)) r :=
        Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')
      have hd2 : HasDerivAt (fun t : ℝ ↦ C * t ^ (p / (p - 1)))
          (C * ((p / (p - 1)) * r ^ (p / (p - 1) - 1))) r :=
        (Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')).const_mul C
      exact hd1.mul (by simpa only [Function.comp_def] using (hψ_deriv (hCr_dom r hr)).comp r hd2)
    have hrp : ∀ α : ℝ, ContinuousOn (fun r : ℝ ↦ r ^ α) (Ioo 0 R) := fun _ _ hr ↦
      ((continuousAt_id (x := _)).rpow_const (Or.inl hr.1.ne')).continuousWithinAt
    have hψ_cc : ContinuousOn (fun r ↦ ψ (C * r ^ (p / (p - 1)))) (Ioo 0 R) := fun r hr ↦
      (ContinuousAt.comp (g := ψ) (f := fun t : ℝ ↦ C * t ^ (p / (p - 1)))
        (hψ_contAt (hCr_dom r hr))
        (((continuousAt_id (x := r)).rpow_const (Or.inl hr.1.ne')).const_mul C)).continuousWithinAt
    have hden : ContinuousOn
        (fun r : ℝ ↦ (p * (ψ (C * r ^ (p / (p - 1)))) ^ (p - 1) - 1)⁻¹) (Ioo 0 R) :=
      ContinuousOn.inv₀ ((continuousOn_const.mul (hψ_cc.rpow_const fun r hr ↦
        Or.inl (hwMin_pos.trans (hψ_gt (hCr_dom r hr))).ne')).sub continuousOn_const)
        fun r hr ↦ (hφ_dpos _ (hψ_gt (hCr_dom r hr))).ne'
    have hdq_cont : ContinuousOn dq (Ioo 0 R) :=
      ((continuousOn_const.mul (hrp _)).mul hψ_cc).add
        ((hrp _).mul (hden.mul (continuousOn_const.mul (continuousOn_const.mul (hrp _)))))
    exact (contDiffOn_succ_iff_derivWithin (n := (0 : ℕ)) isOpen_Ioo.uniqueDiffOn).mpr
      ⟨fun r hr ↦ (hhd r hr).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.mpr (hdq_cont.congr fun r hr ↦ by
          rw [derivWithin_of_isOpen isOpen_Ioo hr, (hhd r hr).deriv])⟩
  have hq_deriv_neg : ∀ r ∈ Ioo 0 R, deriv q r < 0 := fun r hr ↦ by
    have hdq : HasDerivAt q (deriv q r) r :=
      ((hq_cd1.differentiableOn one_ne_zero r hr).differentiableAt
        (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have heq0 : p * q r ^ (p - 1) * deriv q r - (deriv q r * r - q r * 1) / r ^ 2 = 0 :=
      ((((Real.hasDerivAt_rpow_const (p := p) (x := q r) (Or.inl (hq_pos r hr).ne')).comp r hdq).sub
        (hdq.div (hasDerivAt_id r) hr.1.ne')).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht; exact (hq_eq t ht).symm)).unique
        (hasDerivAt_const r C)
    have hcoeff_pos : 0 < p * r * q r ^ (p - 1) - 1 := by
      have hce : r * q r ^ (p - 1) = (ψ (C * r ^ (p / (p - 1)))) ^ (p - 1) := by
        dsimp [q]
        rw [Real.mul_rpow (Real.rpow_nonneg hr.1.le _) (hwMin_pos.trans (hψ_gt (hCr_dom r hr))).le,
          ← mul_assoc, ← Real.rpow_mul hr.1.le, neg_mul, one_div_mul_cancel hpm1.ne',
          Real.rpow_neg_one, mul_inv_cancel₀ hr.1.ne', one_mul]
      rw [mul_assoc, hce]; exact hφ_dpos _ (hψ_gt (hCr_dom r hr))
    have hlin : (p * r * q r ^ (p - 1) - 1) * deriv q r = -q r / r := by
      have hmul := congrArg (· * r) heq0
      have : (p * q r ^ (p - 1) * deriv q r - (deriv q r * r - q r * 1) / r ^ 2) * r =
          (p * r * q r ^ (p - 1) - 1) * deriv q r + q r / r := by field_simp [hr.1.ne']; ring
      rw [neg_div]; linarith
    have hneg : (p * r * q r ^ (p - 1) - 1) * deriv q r < 0 := by
      rw [hlin]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (hq_pos r hr)) hr.1
    nlinarith
  set r₀ : ℝ := R / 2
  have hr₀ : r₀ ∈ Ioo 0 R := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  let U : ℝ → ℝ := fun r ↦ ∫ t in r₀..r, q t
  have hU_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt U (q r) r := fun r hr ↦ by
    set a := min r₀ r / 2; set b := (max r₀ r + R) / 2
    have hr_in : r ∈ Ioo a b :=
      ⟨by dsimp [a]; linarith [min_le_right r₀ r, hr.1, lt_min hr₀.1 hr.1],
       by dsimp [b]; linarith [le_max_right r₀ r, hr.2, max_lt hr₀.2 hr.2]⟩
    have hr₀_in : r₀ ∈ Icc a b := ⟨by dsimp [a]; linarith [min_le_left r₀ r, hr₀.1],
      by dsimp [b]; linarith [le_max_left r₀ r, hr₀.2]⟩
    have hIcc_sub : Icc a b ⊆ Ioo 0 R := fun _ ht ↦
      ⟨lt_of_lt_of_le (by dsimp [a]; linarith [lt_min hr₀.1 hr.1]) ht.1,
       lt_of_le_of_lt ht.2 (by dsimp [b]; linarith [max_lt hr₀.2 hr.2])⟩
    let qE : ℝ → ℝ := fun t ↦ q (max a (min b t))
    have hqE_cont : Continuous qE :=
      (hq_cd1.continuousOn.mono hIcc_sub).comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun _ ↦ ⟨le_max_left _ _, max_le (by linarith [hr_in.1, hr_in.2]) (min_le_left _ _)⟩
    have hqE_eq : EqOn qE q (Icc a b) := fun _ ht ↦ by
      simp [qE, min_eq_right ht.2, max_eq_right ht.1]
    have hd := intervalIntegral.integral_hasDerivAt_right (hqE_cont.intervalIntegrable r₀ r)
      (hqE_cont.stronglyMeasurableAtFilter _ _) hqE_cont.continuousAt
    rw [hqE_eq (Ioo_subset_Icc_self hr_in)] at hd
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hr_in] with t ht
      exact (intervalIntegral.integral_congr fun _ hs ↦
        hqE_eq (uIcc_subset_Icc hr₀_in (Ioo_subset_Icc_self ht) hs)).symm)
  have hU_cd2 : ContDiffOn ℝ 2 U (Ioo 0 R) :=
    (contDiffOn_succ_iff_derivWithin (n := (1 : ℕ)) isOpen_Ioo.uniqueDiffOn).mpr
      ⟨fun r hr ↦ (hU_deriv r hr).differentiableAt.differentiableWithinAt, by simp,
        hq_cd1.congr fun r hr ↦ by rw [derivWithin_of_isOpen isOpen_Ioo hr, (hU_deriv r hr).deriv]⟩
  let u : Euc N → ℝ := fun x ↦ U ‖x‖
  have hu_cd2 : ContDiffOn ℝ 2 u (ball 0 R \ {0}) := fun x hx ↦ by
    have hnx : ‖x‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hx.2, mem_ball_zero_iff.mp hx.1⟩
    have hfun : (fun z : Euc N ↦ U ‖z - (0 : Euc N)‖) = u := funext fun z ↦ by simp [u]
    exact hfun ▸ (Viscosity.contDiffAt_radial (y₀ := (0 : Euc N)) hx.2
      (by simpa only [sub_zero] using hU_cd2.contDiffAt (isOpen_Ioo.mem_nhds hnx))).contDiffWithinAt
  have hu_class : ∀ x ∈ ball (0 : Euc N) R \ {0},
      eigOp i p 0 (fun _ ↦ C) x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0 := fun x hx ↦ by
    have hnx : ‖x‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hx.2, mem_ball_zero_iff.mp hx.1⟩
    have hdU : deriv U ‖x‖ = q ‖x‖ := (hU_deriv ‖x‖ hnx).deriv
    have hd2U : deriv (deriv U) ‖x‖ = deriv q ‖x‖ := Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.mem_nhds hnx] with t ht; exact (hU_deriv t ht).deriv)
    have hle : deriv (deriv U) ‖x‖ ≤ deriv U ‖x‖ / ‖x‖ := by
      rw [hdU, hd2U]
      exact (hq_deriv_neg ‖x‖ hnx).le.trans (div_nonneg (hq_pos ‖x‖ hnx).le hnx.1.le)
    have heig : eigVal i (TauCeti.hessianOperator u x) = q ‖x‖ / ‖x‖ := by
      rw [eigVal_radial_eq_div_of_deriv2_le hi hx.2 (hU_cd2.contDiffAt (isOpen_Ioo.mem_nhds hnx))
        hle, hdU]
    have hgrad : ‖∇ u x‖ = q ‖x‖ := by
      have h1 := Viscosity.norm_gradient_radial (y₀ := (0 : Euc N)) hx.2
        (by simpa only [sub_zero] using (hU_deriv ‖x‖ hnx).differentiableAt)
      simpa only [u, sub_zero, hdU, abs_of_pos (hq_pos ‖x‖ hnx)] using h1
    rw [eigOp_apply, heig, hgrad, zero_mul, add_zero]; linarith [hq_eq ‖x‖ hnx]
  have hu_sol : Viscosity.IsSolutionOn (ball 0 R \ {0}) (eigOp i p 0 (fun _ ↦ C)) u :=
    (Viscosity.isSolutionOn_iff_classical (isOpen_ball.sdiff isClosed_singleton) hu_cd2
      (isDegenerateElliptic_eigOp i p 0 (fun _ ↦ C))).mpr hu_class
  have hu_blow : Tendsto u (𝓝[ball 0 R \ {0}] 0) atBot := by
    have hU_le : ∀ r ∈ Ioo 0 r₀, U r ≤ w₁ * (Real.log r - Real.log r₀) := fun r hr ↦ by
      have hIcc_sub : Icc r r₀ ⊆ Ioo 0 R := fun _ ht ↦
        ⟨lt_of_lt_of_le hr.1 ht.1, lt_of_le_of_lt ht.2 hr₀.2⟩
      have hmono := intervalIntegral.integral_mono_on hr.2.le
        ((continuousOn_const.mul (continuousOn_inv₀.mono fun _ ht ↦
          (hIcc_sub ht).1.ne')).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hr.2.le)
        ((hq_cd1.continuousOn.mono hIcc_sub).intervalIntegrable_of_Icc
          (μ := MeasureTheory.volume) hr.2.le) fun t ht ↦ hq_ge t (hIcc_sub ht)
      simp only [Pi.mul_apply] at hmono
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr.1 hr₀.1,
        Real.log_div hr₀.1.ne' hr.1.ne'] at hmono
      have hswap : U r = -(∫ t in r..r₀, q t) := by dsimp [U]; rw [intervalIntegral.integral_symm]
      have hring : w₁ * (Real.log r - Real.log r₀) = -(w₁ * (Real.log r₀ - Real.log r)) := by ring
      dsimp [w₁] at hring ⊢; linarith
    have hnorm_tend : Tendsto (fun x : Euc N ↦ ‖x‖) (𝓝[ball 0 R \ {0}] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by
          simpa using (continuous_norm.continuousAt (x := (0 : Euc N))).tendsto.mono_left
            nhdsWithin_le_nhds,
         by filter_upwards [self_mem_nhdsWithin] with x hx; exact norm_pos_iff.mpr hx.2⟩
    refine tendsto_atBot_mono' (𝓝[ball 0 R \ {0}] 0) (by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : Euc N) hr₀.1),
        self_mem_nhdsWithin] with x hxb hx
      exact hU_le ‖x‖ ⟨norm_pos_iff.mpr hx.2, mem_ball_zero_iff.mp hxb⟩)
      ((Filter.Tendsto.const_mul_atBot (hwMin_pos.trans hw₁_gt)
        (Real.tendsto_log_nhdsGT_zero.atBot_add tendsto_const_nhds)).comp hnorm_tend)
  exact ⟨R, hR_pos, u, isRadialOn_iff.mpr ⟨U, fun _ _ ↦ by simp [u]⟩, hu_cd2, hu_class, hu_sol,
    hu_blow⟩

end BlowDown

/-! ### Section 3: Equivalence and Sharp Threshold on Balls (Proposition 1.2) -/

section BallDirichletEquiv

variable {N : ℕ}

/-- The critical radius $\bar R = \frac{(p - 1)^{(p - 1) / p}}{p C^{(p - 1) / p}}$ for the
sub-top Dirichlet problem on $B_R$ with $f \equiv -C$ ($C > 0$, $p > 1$). -/
def subTopBallThreshold (p C : ℝ) : ℝ :=
  (p - 1) ^ ((p - 1) / p) / (p * C ^ ((p - 1) / p))

/-- Definitional unfolding of `subTopBallThreshold`. -/
theorem subTopBallThreshold_def (p C : ℝ) :
    subTopBallThreshold p C = (p - 1) ^ ((p - 1) / p) / (p * C ^ ((p - 1) / p)) := by
  rw [subTopBallThreshold]

/-- Equivalent factored form $(1 / p) ((p - 1) / C)^{(p - 1) / p}$ of `subTopBallThreshold`. -/
theorem subTopBallThreshold_eq {p C : ℝ} (hp : 1 < p) (hC : 0 < C) :
    subTopBallThreshold p C = (1 / p) * ((p - 1) / C) ^ ((p - 1) / p) := by
  rw [subTopBallThreshold_def, Real.div_rpow (sub_pos.mpr hp).le hC.le]; ring

/-- Positivity of `subTopBallThreshold p C` for $p > 1$ and $C > 0$. -/
theorem subTopBallThreshold_pos {p C : ℝ} (hp : 1 < p) (hC : 0 < C) :
    0 < subTopBallThreshold p C := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [subTopBallThreshold_def]; positivity

private lemma radialGammaMin_le_neg_iff_le_threshold {p C R : ℝ}
    (hp : 1 < p) (hC : 0 < C) (hR : 0 < R) :
    radialGammaMin p R ≤ -C ↔ R ≤ subTopBallThreshold p C := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpos : 0 < (p * R) ^ (p / (p - 1)) := Real.rpow_pos_of_pos (mul_pos hp0 hR) _
  rw [radialGammaMin_def, subTopBallThreshold_eq hp hC]
  constructor
  · intro hle
    rw [neg_div] at hle
    have h2 : (p * R) ^ (p / (p - 1)) ≤ (p - 1) / C :=
      (le_div_iff₀ hC).mpr (by linarith [(le_div_iff₀ hpos).mp (by linarith : C ≤ _)])
    have h3 := Real.rpow_le_rpow hpos.le h2 (by positivity : 0 ≤ (p - 1) / p)
    rw [← Real.rpow_mul (mul_pos hp0 hR).le,
      show p / (p - 1) * ((p - 1) / p) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (one_div_pos.mpr hp0).le
    rwa [← mul_assoc, one_div_mul_cancel hp0.ne', one_mul] at h4
  · intro hle
    have h1 : p * R ≤ ((p - 1) / C) ^ ((p - 1) / p) := by
      have h := mul_le_mul_of_nonneg_left hle hp0.le
      rwa [← mul_assoc, mul_one_div_cancel hp0.ne', one_mul] at h
    have h2 := Real.rpow_le_rpow (mul_pos hp0 hR).le h1 (by positivity : 0 ≤ p / (p - 1))
    rw [← Real.rpow_mul (by positivity),
      show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one] at h2
    have h3 : C ≤ (p - 1) / (p * R) ^ (p / (p - 1)) :=
      (le_div_iff₀ hpos).mpr (by linarith [(le_div_iff₀ hC).mp h2])
    rw [neg_div]; linarith

private lemma isSupersolutionOn_eigOp_dilate {i : Fin N} {p C R lam : ℝ}
    (hp : 1 < p) (hlam0 : 0 < lam) (hlam1 : lam < 1) {v : Euc N → ℝ}
    (hv_sup : Viscosity.IsSupersolutionOn (ball 0 R) (eigOp i p 0 (fun _ ↦ -C)) v) :
    Viscosity.IsSupersolutionOn (ball 0 R)
      (eigOp i p 0 (fun _ ↦ -C * lam ^ (p / (p - 1))))
      (fun x ↦ lam ^ ((2 - p) / (p - 1)) * v (lam • x)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set a : ℝ := lam ^ ((2 - p) / (p - 1))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hlam0 _
  intro x₀ hx₀ φ hφ ht
  let ψ : Euc N → ℝ := fun y ↦ a⁻¹ * φ (lam⁻¹ • y)
  set y₀ : Euc N := lam • x₀
  have hval : lam⁻¹ • y₀ = x₀ := by simp [y₀, smul_smul, inv_mul_cancel₀ hlam0.ne']
  have hy₀_ball : y₀ ∈ ball (0 : Euc N) R := by
    rw [mem_ball, dist_zero_right] at hx₀ ⊢
    rw [show y₀ = lam • x₀ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hlam0]
    nlinarith [norm_nonneg x₀]
  have hψ_cd2 : ContDiffAt ℝ 2 ψ y₀ :=
    contDiffAt_const.mul ((by rwa [hval] : ContDiffAt ℝ 2 φ (lam⁻¹ • y₀)).comp y₀
      (contDiff_id.const_smul lam⁻¹).contDiffAt)
  have hψ_touch : TauCeti.PDE.TouchesFromBelowOn (ball 0 R) v ψ y₀ := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff] at ht ⊢
    refine ⟨hy₀_ball, by simp only [ψ, hval, ← ht.2.1, y₀]; field_simp [ha_pos.ne'], ?_⟩
    have ht_nhds : ∀ᶠ x in 𝓝 x₀, φ x ≤ a * v (lam • x) := by
      have h2 := ht.2.2; rwa [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hx₀)] at h2
    have hcont : ContinuousAt (fun y : Euc N ↦ lam⁻¹ • y) y₀ :=
      (continuous_id.const_smul lam⁻¹).continuousAt
    have hev : ∀ᶠ y in 𝓝 y₀, φ (lam⁻¹ • y) ≤ a * v (lam • (lam⁻¹ • y)) :=
      hcont.tendsto.eventually (by rwa [hval])
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with y hy
    rw [show lam • (lam⁻¹ • y) = y by simp [smul_smul, mul_inv_cancel₀ hlam0.ne']] at hy
    exact (inv_mul_le_iff₀ ha_pos).mpr hy
  have hres := hv_sup y₀ hy₀_ball ψ hψ_cd2 hψ_touch
  rw [eigOp_apply, zero_mul, add_zero] at hres ⊢
  have hgrad_near : ∇ ψ =ᶠ[𝓝 y₀] (fun y : Euc N ↦ (a⁻¹ * lam⁻¹) • ∇ φ (lam⁻¹ • y)) := by
    have hdiff_ev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ φ x := by
      filter_upwards [hφ.eventually (by decide : (2 : WithTop ℕ∞) ≠ (⊤ : ℕ∞))] with x hx
      exact hx.differentiableAt (by norm_num)
    have hcont : ContinuousAt (fun y : Euc N ↦ lam⁻¹ • y) y₀ :=
      (continuous_id.const_smul lam⁻¹).continuousAt
    filter_upwards [hcont.tendsto.eventually
      (by rwa [hval] : ∀ᶠ x in 𝓝 (lam⁻¹ • y₀), DifferentiableAt ℝ φ x)] with y hy
    have hfd_ψ : HasFDerivAt ψ
        (a⁻¹ • ((fderiv ℝ φ (lam⁻¹ • y)).comp (lam⁻¹ • ContinuousLinearMap.id ℝ (Euc N)))) y :=
      ((hy.hasFDerivAt).comp y ((hasFDerivAt_id y).const_smul lam⁻¹)).const_mul a⁻¹
    have hclm : a⁻¹ • ((fderiv ℝ φ (lam⁻¹ • y)).comp (lam⁻¹ • ContinuousLinearMap.id ℝ (Euc N))) =
        (a⁻¹ * lam⁻¹) • fderiv ℝ φ (lam⁻¹ • y) := by
      ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_smul]
    rw [gradient, hfd_ψ.fderiv, hclm, map_smul, gradient]
  have hgrad_y₀ : ∇ ψ y₀ = (a⁻¹ * lam⁻¹) • ∇ φ x₀ := by
    simpa only [hval] using hgrad_near.self_of_nhds
  have hhess_y₀ : TauCeti.hessianOperator ψ y₀ =
      (a⁻¹ * lam⁻¹ ^ 2) • TauCeti.hessianOperator φ x₀ := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
    have hdiff_grad : DifferentiableAt ℝ (∇ φ) x₀ :=
      ((InnerProductSpace.toDual ℝ (Euc N)).symm.contDiff.contDiffAt.comp x₀
        (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
    have hfd_g : HasFDerivAt (∇ φ) (fderiv ℝ (∇ φ) x₀) (lam⁻¹ • y₀) := by
      rw [hval]; exact hdiff_grad.hasFDerivAt
    have hfd_rhs : HasFDerivAt (fun z : Euc N ↦ (a⁻¹ * lam⁻¹) • ∇ φ (lam⁻¹ • z))
        ((a⁻¹ * lam⁻¹) • ((fderiv ℝ (∇ φ) x₀).comp
          (lam⁻¹ • ContinuousLinearMap.id ℝ (Euc N)))) y₀ :=
      (hfd_g.comp y₀ ((hasFDerivAt_id y₀).const_smul lam⁻¹)).const_smul (a⁻¹ * lam⁻¹)
    rw [hgrad_near.fderiv_eq, hfd_rhs.fderiv]; ext v; simp [sq, mul_smul]
  have hscale_pos : 0 < a⁻¹ * lam⁻¹ ^ 2 := by positivity
  have heig_y₀ : eigVal i (TauCeti.hessianOperator ψ y₀) =
      (a⁻¹ * lam⁻¹ ^ 2) * eigVal i (TauCeti.hessianOperator φ x₀) := by
    rw [hhess_y₀, eigVal_def, eigVal_def, Viscosity.orderedEig_smul_nonneg _ i hscale_pos.le]
  have hpow_eq : (a⁻¹ * lam⁻¹) ^ p = a⁻¹ * lam⁻¹ ^ 2 := by
    rw [show a⁻¹ = lam ^ (-(2 - p) / (p - 1)) by dsimp [a]; rw [← Real.rpow_neg hlam0.le, neg_div],
      ← Real.rpow_neg_one lam, ← Real.rpow_add hlam0, ← Real.rpow_mul hlam0.le,
      show (lam ^ (-1 : ℝ)) ^ 2 = lam ^ (-2 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]; norm_num, ← Real.rpow_add hlam0]
    congr 1; field_simp [hp1.ne']; ring
  have hnorm_y₀ : ‖∇ ψ y₀‖ ^ p = (a⁻¹ * lam⁻¹ ^ 2) * ‖∇ φ x₀‖ ^ p := by
    rw [hgrad_y₀, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _), hpow_eq]
  have hinv_scale : (a⁻¹ * lam⁻¹ ^ 2)⁻¹ = lam ^ (p / (p - 1)) := by
    rw [mul_inv, inv_inv, inv_pow, inv_inv]; dsimp [a]
    rw [show lam ^ 2 = lam ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hlam0]
    congr 1; field_simp [hp1.ne']; ring
  rw [heig_y₀, hnorm_y₀] at hres
  have hmul := mul_le_mul_of_nonneg_left hres (inv_pos.mpr hscale_pos).le
  have hsimp : (a⁻¹ * lam⁻¹ ^ 2)⁻¹ *
      (-(a⁻¹ * lam⁻¹ ^ 2 * eigVal i (TauCeti.hessianOperator φ x₀)) +
        a⁻¹ * lam⁻¹ ^ 2 * ‖∇ φ x₀‖ ^ p - -C) =
      -eigVal i (TauCeti.hessianOperator φ x₀) + ‖∇ φ x₀‖ ^ p +
        (a⁻¹ * lam⁻¹ ^ 2)⁻¹ * C := by field_simp [hscale_pos.ne']; ring
  rw [mul_zero, hsimp, hinv_scale] at hmul; linarith

/-- Uniqueness for the undamped Dirichlet problem $-\lambda_i(D^2 u) + |Du|^p = -C$ in $B_R(0)$,
$u = 0$ on $\partial B_R(0)$, for any $i \in \mathrm{Fin}\,N$, $p > 1$, $C > 0$, $R > 0$. -/
theorem unique_dirichlet_ball_const_neg_zero (i : Fin N) {p C R : ℝ}
    (hp : 1 < p) (hC : 0 < C) (hR : 0 < R) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsDirichletSolution (ball 0 R) i p 0 (fun _ ↦ -C) u)
    (hv : IsDirichletSolution (ball 0 R) i p 0 (fun _ ↦ -C) v) :
    ∀ x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin N)) R), u x = v x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hle : ∀ {u₁ v₁ : Euc N → ℝ},
      IsDirichletSolution (ball 0 R) i p 0 (fun _ ↦ -C) u₁ →
      IsDirichletSolution (ball 0 R) i p 0 (fun _ ↦ -C) v₁ →
      ∀ x ∈ closure (ball (0 : Euc N) R), u₁ x ≤ v₁ x := by
    intro u₁ v₁ hu₁ hv₁
    obtain ⟨hu₁_cont, ⟨hu₁_sub, _⟩, hu₁_fr⟩ := isDirichletSolution_iff.mp hu₁
    obtain ⟨hv₁_cont_cl, ⟨_, hv₁_sup⟩, hv₁_fr⟩ := isDirichletSolution_iff.mp hv₁
    have hcl_eq : closure (ball (0 : Euc N) R) = closedBall 0 R := closure_ball 0 hR.ne'
    have hv₁_cont : ContinuousOn v₁ (closedBall 0 R) := by rwa [← hcl_eq]
    have hv₁_uc : UniformContinuousOn v₁ (closedBall 0 R) :=
      (isCompact_closedBall (0 : Euc N) R).uniformContinuousOn_of_continuous hv₁_cont
    obtain ⟨xM, _, hxM⟩ := (isCompact_closedBall (0 : Euc N) R).exists_isMaxOn
      ⟨0, mem_closedBall_self hR.le⟩ hv₁_cont.abs
    set M : ℝ := |v₁ xM| + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hM_le : ∀ x ∈ closedBall (0 : Euc N) R, |v₁ x| ≤ M := fun x hx ↦ by
      have h1 : |v₁ x| ≤ |v₁ xM| := hxM hx; dsimp [M]; linarith
    have hfor_eps : ∀ ε > 0, ∀ x ∈ closedBall (0 : Euc N) R, u₁ x ≤ v₁ x + 2 * ε := by
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hv₁_uc (ε / 2) (by positivity)
      have hpow_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), |t ^ ((2 - p) / (p - 1)) - 1| < ε / (2 * M) := by
        have htend : Tendsto (fun t : ℝ ↦ t ^ ((2 - p) / (p - 1))) (𝓝[<] 1) (𝓝 1) := by
          simpa using ((continuousAt_id (x := (1 : ℝ))).rpow_const (p := (2 - p) / (p - 1))
            (Or.inl one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds
        filter_upwards [htend.eventually
          (Metric.ball_mem_nhds (1 : ℝ) (by positivity : 0 < ε / (2 * M)))] with t ht
        simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hdist_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t ∧ (1 - t) * R < δ := by
        filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (by rw [sub_lt_self_iff]; positivity) :
          max 0 (1 - δ / R) < 1)] with t ht
        exact ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, (lt_div_iff₀ hR).mp (by
          linarith [lt_of_le_of_lt (le_max_right _ _) ht.1])⟩
      obtain ⟨lam, ⟨⟨hlam0, hlam_δ⟩, hlam_pow⟩, hlam1⟩ :=
        ((hdist_ev.and hpow_ev).and self_mem_nhdsWithin).exists
      have hlam1' : lam < 1 := hlam1
      let v_lam : Euc N → ℝ := fun x ↦ lam ^ ((2 - p) / (p - 1)) * v₁ (lam • x)
      have hsmul_cl : ∀ x ∈ closedBall (0 : Euc N) R, lam • x ∈ closedBall (0 : Euc N) R :=
        fun x hx ↦ by
          rw [mem_closedBall_zero_iff] at hx ⊢
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam0]; nlinarith [norm_nonneg x]
      have hv_approx : ∀ x ∈ closedBall (0 : Euc N) R, |v_lam x - v₁ x| < ε := fun x hx ↦ by
        have hdx : dist (lam • x) x < δ := by
          rw [dist_eq_norm, show lam • x - x = (lam - 1) • x by module, norm_smul,
            Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]
          linarith [mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx)
            (by linarith : 0 ≤ 1 - lam)]
        have hdiff1 : |v₁ (lam • x) - v₁ x| < ε / 2 := by
          simpa [Real.dist_eq] using hδ (lam • x) (hsmul_cl x hx) x hx hdx
        have hdiff2 : |(lam ^ ((2 - p) / (p - 1)) - 1) * v₁ (lam • x)| < ε / 2 := by
          rw [abs_mul]
          calc |lam ^ ((2 - p) / (p - 1)) - 1| * |v₁ (lam • x)|
              ≤ |lam ^ ((2 - p) / (p - 1)) - 1| * M :=
                mul_le_mul_of_nonneg_left (hM_le _ (hsmul_cl x hx)) (abs_nonneg _)
            _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hlam_pow hM_pos
            _ = ε / 2 := by field_simp [hM_pos.ne']
        rw [show v_lam x - v₁ x =
            (lam ^ ((2 - p) / (p - 1)) - 1) * v₁ (lam • x) + (v₁ (lam • x) - v₁ x) by
          dsimp [v_lam]; ring]
        linarith [abs_add_le ((lam ^ ((2 - p) / (p - 1)) - 1) * v₁ (lam • x)) (v₁ (lam • x) - v₁ x)]
      let w_lam : Euc N → ℝ := fun x ↦ v_lam x + ε
      set η : ℝ := C * (1 - lam ^ (p / (p - 1)))
      have hη_pos : 0 < η := by
        have hlt := Real.rpow_lt_one hlam0.le hlam1' (by positivity : 0 < p / (p - 1))
        dsimp [η]; nlinarith
      have hw_sup : Viscosity.IsSupersolutionOn (ball 0 R)
          (eigOp i p 0 (fun _ ↦ -C + η)) w_lam := by
        have h2 : Viscosity.IsSupersolutionOn (ball 0 R) (eigOp i p 0 (fun _ ↦ -C + η)) v_lam :=
          (isSupersolutionOn_eigOp_dilate hp hlam0 hlam1' hv₁_sup).congr
            (fun _ _ _ _ _ ↦ by simp only [eigOp_apply, η]; ring) (fun _ _ ↦ rfl)
        intro x hx φ hφ ht
        have ht' : TauCeti.PDE.TouchesFromBelowOn (ball 0 R) v_lam (fun z ↦ φ z - ε) x := by
          rw [TauCeti.PDE.touchesFromBelowOn_iff] at ht ⊢
          refine ⟨hx, by dsimp [w_lam] at ht; linarith [ht.2.1], ?_⟩
          filter_upwards [ht.2.2] with z hz; dsimp [w_lam] at hz; linarith
        have hres := h2 x hx (fun z ↦ φ z - ε) (hφ.sub contDiffAt_const) ht'
        have hgrad : ∇ (fun z ↦ φ z - ε) = ∇ φ :=
          funext fun _ ↦ by simp [gradient, fderiv_sub_const]
        have hhess : TauCeti.hessianOperator (fun z ↦ φ z - ε) x =
            TauCeti.hessianOperator φ x := by
          rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad]
        simpa only [eigOp_apply, zero_mul, add_zero, congrFun hgrad x, hhess] using hres
      have hw_cont : ContinuousOn w_lam (closure (ball 0 R)) := by
        rw [hcl_eq]
        exact ((hv₁_cont.comp (continuous_id.const_smul lam).continuousOn hsmul_cl).const_mul _).add
          continuousOn_const
      have hbdry : ∀ x ∈ frontier (ball (0 : Euc N) R), u₁ x ≤ w_lam x := fun x hx ↦ by
        have h1 := (abs_lt.mp (hv_approx x (by rw [← hcl_eq]; exact frontier_subset_closure hx))).1
        rw [hv₁_fr x hx] at h1; rw [hu₁_fr x hx]; dsimp [w_lam]; linarith
      have hcmp := comparison_eigOp_strict isOpen_ball isBounded_ball i hp0 hη_pos
        continuousOn_const hu₁_cont.upperSemicontinuousOn hw_cont.lowerSemicontinuousOn
        (hu₁_sub.congr (fun _ _ _ _ _ ↦ by simp [eigOp_apply]) (fun _ _ ↦ rfl)) hw_sup hbdry
      intro x hx
      have h1 := hcmp x (by rwa [hcl_eq])
      have h2 := (abs_lt.mp (hv_approx x hx)).2
      dsimp [w_lam] at h1; linarith
    intro x hx; by_contra hlt; push Not at hlt
    linarith [hfor_eps ((u₁ x - v₁ x) / 4) (by linarith) x (by rwa [← hcl_eq])]
  intro x hx; exact le_antisymm (hle hu hv x hx) (hle hv hu x hx)

private lemma dirichlet_const_neg_nonpos {i : Fin N} {p C R : ℝ}
    (hp : 0 < p) (hC : 0 < C) (hR : 0 < R) {u : Euc N → ℝ}
    (hu : IsDirichletSolution (ball 0 R) i p 0 (fun _ ↦ -C) u) :
    ∀ x ∈ closure (ball (0 : Euc N) R), u x ≤ 0 := by
  obtain ⟨hu_cont, ⟨hu_sub, _⟩, hu_fr⟩ := isDirichletSolution_iff.mp hu
  have hcl_eq : closure (ball (0 : Euc N) R) = closedBall 0 R := closure_ball 0 hR.ne'
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := (isCompact_closedBall (0 : Euc N) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR.le⟩ (by rwa [← hcl_eq] : ContinuousOn u (closedBall 0 R))
  intro x hx; have hle : u x ≤ u x₀ := hx₀_max (by rwa [← hcl_eq])
  by_contra hpos; push Not at hpos
  have hx₀_ball : x₀ ∈ ball (0 : Euc N) R := by
    by_contra hnot
    linarith [hu_fr x₀ (by rw [frontier, hcl_eq, isOpen_ball.interior_eq]; exact ⟨hx₀_cl, hnot⟩)]
  have hres := hu_sub x₀ hx₀_ball (fun _ ↦ u x₀) contDiffAt_const
    (TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx₀_ball, rfl, by
      filter_upwards [self_mem_nhdsWithin] with z hz; exact hx₀_max (ball_subset_closedBall hz)⟩)
  rw [eigOp_apply, (grad_hess_const (u x₀) x₀).1, (grad_hess_const (u x₀) x₀).2, eigVal_def,
    Viscosity.orderedEig_zero, norm_zero, Real.zero_rpow hp.ne'] at hres; linarith

/-- **Proposition 1.2**: for $i < N$, $p > 1$, $C > 0$, $R > 0$, and
$\gamma > 0$, the undamped Dirichlet problem $\mathrm{DP}_0$ and damped Dirichlet problem
$\mathrm{DP}_\gamma$ on $B_R(0)$ with $f \equiv -C$ are equivalent in solvability, both admit
at most one solution in $C(\overline{B_R(0)})$, and they admit a solution if and only if
$R \le \mathrm{subTopBallThreshold}\ p\ C = (p - 1)^{(p-1)/p} / (p C^{(p-1)/p})$. -/
theorem dirichlet_ball_const_neg_equiv {N : ℕ} (hN : 0 < N) {i : Fin N} (hi : i.1 + 1 < N)
    {p C R γ : ℝ} (hp : 1 < p) (hC : 0 < C) (hR : 0 < R) (hγ : 0 < γ) :
    ((∃ u, IsDirichletSolution (ball (0 : EuclideanSpace ℝ (Fin N)) R) i p 0 (fun _ ↦ -C) u) ↔
      (∃ u, IsDirichletSolution (ball (0 : EuclideanSpace ℝ (Fin N)) R) i p γ (fun _ ↦ -C) u)) ∧
    ((∃ u, IsDirichletSolution (ball (0 : EuclideanSpace ℝ (Fin N)) R) i p 0 (fun _ ↦ -C) u) ↔
      R ≤ subTopBallThreshold p C) ∧
    ((∃ u, IsDirichletSolution (ball (0 : EuclideanSpace ℝ (Fin N)) R) i p γ (fun _ ↦ -C) u) ↔
      R ≤ subTopBallThreshold p C) ∧
    (∀ u v, IsDirichletSolution (ball (0 : EuclideanSpace ℝ (Fin N)) R) i p 0 (fun _ ↦ -C) u →
      IsDirichletSolution (ball (0 : EuclideanSpace ℝ (Fin N)) R) i p 0 (fun _ ↦ -C) v →
      ∀ x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin N)) R), u x = v x) ∧
    (∀ u v, IsDirichletSolution (ball (0 : EuclideanSpace ℝ (Fin N)) R) i p γ (fun _ ↦ -C) u →
      IsDirichletSolution (ball (0 : EuclideanSpace ℝ (Fin N)) R) i p γ (fun _ ↦ -C) v →
      ∀ x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin N)) R), u x = v x) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have huniq_γ : ∀ u v : Euc N → ℝ,
      IsDirichletSolution (ball 0 R) i p γ (fun _ ↦ -C) u →
      IsDirichletSolution (ball 0 R) i p γ (fun _ ↦ -C) v →
      ∀ x ∈ closure (ball (0 : Euc N) R), u x = v x := fun u v hu hv x hx ↦ by
    obtain ⟨hu_c, ⟨hu_sub, hu_sup⟩, hu_fr⟩ := isDirichletSolution_iff.mp hu
    obtain ⟨hv_c, ⟨hv_sub, hv_sup⟩, hv_fr⟩ := isDirichletSolution_iff.mp hv
    exact le_antisymm
      (comparison_eigOp_proper isOpen_ball isBounded_ball i hp0 hγ continuousOn_const
        hu_c.upperSemicontinuousOn hv_c.lowerSemicontinuousOn hu_sub hv_sup
        (fun z hz ↦ by rw [hu_fr z hz, hv_fr z hz]) x hx)
      (comparison_eigOp_proper isOpen_ball isBounded_ball i hp0 hγ continuousOn_const
        hv_c.upperSemicontinuousOn hu_c.lowerSemicontinuousOn hv_sub hu_sup
        (fun z hz ↦ by rw [hv_fr z hz, hu_fr z hz]) x hx)
  have h0_imp_γ : (∃ u, IsDirichletSolution (ball (0 : Euc N) R) i p 0 (fun _ ↦ -C) u) →
      (∃ u, IsDirichletSolution (ball (0 : Euc N) R) i p γ (fun _ ↦ -C) u) := by
    rintro ⟨u₀, hu₀⟩
    have hu₀_le := dirichlet_const_neg_nonpos hp0 hC hR hu₀
    obtain ⟨hu₀_c, ⟨hu₀_sub, _⟩, hu₀_fr⟩ := isDirichletSolution_iff.mp hu₀
    have hu₀_subγ : Viscosity.IsSubsolutionOn (ball 0 R) (eigOp i p γ (fun _ ↦ -C)) u₀ :=
      fun x hx φ hφ ht ↦ by
        have h := hu₀_sub x hx φ hφ ht; simp only [eigOp_apply, zero_mul, add_zero] at h ⊢
        linarith [mul_nonpos_of_nonneg_of_nonpos hγ.le (hu₀_le x (subset_closure hx))]
    obtain ⟨u, hu_dir, _, _⟩ := existsUnique_dirichlet_eigOp_of_barriers isOpen_ball isBounded_ball
      i hp0 hγ continuousOn_const hu₀_c continuousOn_const hu₀_le hu₀_subγ
      (isSupersolutionOn_zero_eigOp_const_neg isOpen_ball i hp0 hC.le) hu₀_fr (fun _ _ ↦ rfl)
    exact ⟨u, hu_dir⟩
  have hγ_imp_R : (∃ u, IsDirichletSolution (ball (0 : Euc N) R) i p γ (fun _ ↦ -C) u) →
      R ≤ subTopBallThreshold p C := by
    rintro ⟨u_γ, hu_γ⟩
    obtain ⟨hu_c, hu_sol, hu_fr⟩ := isDirichletSolution_iff.mp hu_γ
    have hcl_eq : closure (ball (0 : Euc N) R) = closedBall 0 R := closure_ball 0 hR.ne'
    have hfr_eq : frontier (ball (0 : Euc N) R) = sphere 0 R := by
      rw [frontier, hcl_eq, isOpen_ball.interior_eq, closedBall_sdiff_ball]
    have hrot_inv : ∀ (U : Euc N ≃ₗᵢ[ℝ] Euc N) x, x ∈ closedBall (0 : Euc N) R →
        u_γ (U x) = u_γ x := fun U x hx ↦
      huniq_γ (fun z ↦ u_γ (U z)) u_γ (isDirichletSolution_iff.mpr
        ⟨hu_c.comp U.continuous.continuousOn fun z hz ↦ by
          rw [hcl_eq] at hz ⊢; simpa [mem_closedBall_zero_iff] using hz,
         by have h := isSolutionOn_eigOp_comp_linearIsometryEquiv i p γ hu_sol U
            rwa [show U ⁻¹' ball (0 : Euc N) R = ball 0 R by
              ext z; simp [mem_ball, dist_eq_norm]] at h,
         fun z hz ↦ hu_fr (U z) (by
           rw [hfr_eq] at hz ⊢; simpa [mem_sphere_zero_iff_norm] using hz)⟩)
        hu_γ x (by rwa [hcl_eq])
    set e₀ : Euc N := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let U_γ : ℝ → ℝ := fun r ↦ u_γ (r • e₀)
    have hu_rad : ∀ x ∈ closedBall (0 : Euc N) R, u_γ x = U_γ ‖x‖ := fun x hx ↦ by
      have hnorm : ‖‖x‖ • e₀‖ = ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_norm, he₀, mul_one]
      have heq := hrot_inv (Submodule.reflection (ℝ ∙ (‖x‖ • e₀ - x))ᗮ) (‖x‖ • e₀)
        (by rw [mem_closedBall_zero_iff, hnorm]; exact mem_closedBall_zero_iff.mp hx)
      rwa [Submodule.reflection_sub hnorm] at heq
    have hU_cont : ContinuousOn U_γ (Icc 0 R) :=
      (by rwa [← hcl_eq] : ContinuousOn u_γ (closedBall 0 R)).comp
        (continuous_id.smul continuous_const).continuousOn fun r hr ↦ by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1,
            he₀, mul_one]
          exact hr.2
    have hU_R : U_γ R = 0 := hu_fr (R • e₀) (by
      rw [hfr_eq, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
        he₀, mul_one])
    have hsub0 : Viscosity.IsSubsolutionOn (ball 0 R \ {0})
        (eigOp i p 0 (fun x ↦ -C - γ * U_γ ‖x‖)) u_γ := fun x hx φ hφ ht ↦ by
      have ht' : TauCeti.PDE.TouchesFromAboveOn (ball 0 R) u_γ φ x := by
        rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht ⊢
        refine ⟨hx.1, ht.2.1, ?_⟩
        have h2 := ht.2.2
        rw [nhdsWithin_eq_nhds.mpr ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hx)] at h2
        exact h2.filter_mono nhdsWithin_le_nhds
      have hres := hu_sol.1 x hx.1 φ hφ ht'
      rw [hu_rad x (ball_subset_closedBall hx.1)] at hres
      simp only [eigOp_apply, zero_mul, add_zero] at hres ⊢; linarith
    have hnec := necessary_cond_radial_subsolution hN hi hp hR
      (continuousOn_const.sub (continuousOn_const.mul (hU_cont.mono Ioo_subset_Icc_self)))
      (hu_c.upperSemicontinuousOn.mono (Set.sdiff_subset.trans subset_closure)) hsub0
    have htend_lhs : Tendsto (radialGammaMin p) (𝓝[<] R) (𝓝 (radialGammaMin p R)) := by
      have hcont : ContinuousAt (radialGammaMin p) R := by
        rw [show radialGammaMin p = fun t ↦ -(p - 1) / (p * t) ^ (p / (p - 1)) from
          funext fun t ↦ radialGammaMin_def p t]
        exact continuousAt_const.div
          ((continuousAt_const.mul continuousAt_id).rpow_const (Or.inl (mul_pos hp0 hR).ne'))
          (Real.rpow_pos_of_pos (mul_pos hp0 hR) _).ne'
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have htend_rhs : Tendsto (fun r ↦ -C - γ * U_γ r) (𝓝[<] R) (𝓝 (-C)) := by
      have h1 := (hU_cont R (right_mem_Icc.mpr hR.le)).tendsto; rw [hU_R] at h1
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (h1.mono_left
        (nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hR) fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩))))
    exact (radialGammaMin_le_neg_iff_le_threshold hp hC hR).mp
      (le_of_tendsto_of_tendsto htend_lhs htend_rhs
        (by filter_upwards [Ioo_mem_nhdsLT hR] with r hr; exact hnec r hr))
  have hR_imp_0 : R ≤ subTopBallThreshold p C →
      ∃ u, IsDirichletSolution (ball (0 : Euc N) R) i p 0 (fun _ ↦ -C) u := fun hRle ↦ by
    rw [subTopBallThreshold_eq hp hC] at hRle
    obtain ⟨u, _, _, _, _, _, _, _, hsol⟩ := exists_radial_dirichlet_ball_const_neg hN hp hC hR hRle
    exact ⟨u, (hsol i hi).2⟩
  refine ⟨⟨h0_imp_γ, fun h ↦ hR_imp_0 (hγ_imp_R h)⟩,
    ⟨fun h ↦ hγ_imp_R (h0_imp_γ h), hR_imp_0⟩, ⟨hγ_imp_R, fun h ↦ h0_imp_γ (hR_imp_0 h)⟩,
    fun u v hu hv ↦ unique_dirichlet_ball_const_neg_zero i hp hC hR hu hv, huniq_γ⟩

end BallDirichletEquiv

/-! ### Section 4: Uniformly Convex Domains (Proposition 4.3) -/

section UniformConvexDirichlet

variable {N : ℕ}

private lemma exists_upper_barrier_uniformConvex (hN : 0 < N) (i : Fin N)
    {Ω Y : Set (Euc N)} (hΩ_open : IsOpen Ω) {p Mpos R : ℝ} (hp : 1 < p) (hMpos : 0 ≤ Mpos)
    (hY_ne : Y.Nonempty) (hR : 0 < R) (hΩ_eq : Ω = ⋂ y ∈ Y, ball y R)
    {f : Euc N → ℝ} (hf_cont : ContinuousOn f Ω) (hf_le : ∀ x ∈ Ω, f x ≤ Mpos) :
    ∃ w : Euc N → ℝ, ContinuousOn w (closure Ω) ∧ (∀ x ∈ frontier Ω, w x = 0) ∧
      (∀ x ∈ closure Ω, 0 ≤ w x) ∧ Viscosity.IsSupersolutionOn Ω (eigOp i p 0 f) w := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcl_sub : ∀ y ∈ Y, closure Ω ⊆ closedBall y R := fun y hy ↦
    closure_minimal (fun x hx ↦ ball_subset_closedBall
      (by rw [hΩ_eq] at hx; exact mem_iInter₂.mp hx y hy)) isClosed_closedBall
  set c_w : ℝ := Mpos ^ (1 / p)
  have hc_w_nn : 0 ≤ c_w := Real.rpow_nonneg hMpos _
  have hc_w_pow : c_w ^ p = Mpos := by
    rw [show c_w = Mpos ^ (1 / p) from rfl, ← Real.rpow_mul hMpos, one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  let η : Euc N → Euc N → Euc N → ℝ := fun y z x ↦ c_w * ⟪R⁻¹ • (y - z), x - z⟫_ℝ
  let ℱ_w : Set (Euc N → ℝ) := {g | ∃ y ∈ Y, ∃ z ∈ sphere y R, g = η y z}
  have hℱw_ne : ℱ_w.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hY_ne
    refine ⟨η y₀ (y₀ + EuclideanSpace.single ⟨0, hN⟩ R), y₀, hy₀, _, ?_, rfl⟩
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left]; simp [abs_of_pos hR]
  have hξ_norm : ∀ {y z : Euc N}, z ∈ sphere y R → ‖R⁻¹ • (y - z)‖ = 1 := fun {y z} hz ↦ by
    have h := mem_sphere.mp hz; rw [dist_eq_norm, norm_sub_rev] at h
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, h, inv_mul_cancel₀ hR.ne']
  have hη_nn : ∀ y ∈ Y, ∀ z ∈ sphere y R, ∀ x ∈ closure Ω, 0 ≤ η y z x := fun y hy z hz x hx ↦ by
    have hzx : ‖y - z‖ = R := by
      have h := mem_sphere.mp hz; rwa [dist_eq_norm, norm_sub_rev] at h
    have hxy : ‖x - y‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hcl_sub y hy hx
    have hinner : 0 ≤ ⟪y - z, x - z⟫_ℝ := by
      rw [show x - z = (y - z) + (x - y) by abel, inner_add_right, real_inner_self_eq_norm_sq, hzx]
      have hcs : |⟪y - z, x - y⟫_ℝ| ≤ R * ‖x - y‖ := by
        simpa [hzx] using abs_real_inner_le_norm (y - z) (x - y)
      nlinarith [(abs_le.mp hcs).1]
    simp only [η, real_inner_smul_left]
    exact mul_nonneg hc_w_nn (mul_nonneg (inv_nonneg.mpr hR.le) hinner)
  have hη_lip : ∀ y ∈ Y, ∀ z ∈ sphere y R, LipschitzOnWith ⟨c_w, hc_w_nn⟩ (η y z) (closure Ω) :=
    fun y _ z hz ↦ LipschitzOnWith.of_dist_le_mul fun x₁ _ x₂ _ ↦ by
      rw [Real.dist_eq, dist_eq_norm,
        show η y z x₁ - η y z x₂ = c_w * ⟪R⁻¹ • (y - z), x₁ - x₂⟫_ℝ by
          simp only [η, ← mul_sub, ← inner_sub_right, sub_sub_sub_cancel_right],
        abs_mul, abs_of_nonneg hc_w_nn]
      calc c_w * |⟪R⁻¹ • (y - z), x₁ - x₂⟫_ℝ|
          ≤ c_w * (‖R⁻¹ • (y - z)‖ * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hc_w_nn
        _ = c_w * ‖x₁ - x₂‖ := by rw [hξ_norm hz, one_mul]
  have hη_sup : ∀ y ∈ Y, ∀ z ∈ sphere y R,
      Viscosity.IsSupersolutionOn Ω (eigOp i p 0 f) (η y z) := fun y _ z hz ↦ by
    set v₀ : Euc N := c_w • (R⁻¹ • (y - z))
    have hη_eq : η y z = fun x ↦ ⟪v₀, x⟫_ℝ + (-⟪v₀, z⟫_ℝ) := funext fun x ↦ by
      simp only [η, v₀, real_inner_smul_left, inner_sub_right]; ring
    have hη_cd2 : ContDiffOn ℝ 2 (η y z) Ω := by
      rw [hη_eq]
      exact ((InnerProductSpace.toDual ℝ (Euc N) v₀).contDiff.add contDiff_const).contDiffOn
    have hgrad : ∀ x : Euc N, ∇ (η y z) x = v₀ := fun x ↦ by
      have hfd : HasFDerivAt (fun w : Euc N ↦ ⟪v₀, w⟫_ℝ + (-⟪v₀, z⟫_ℝ))
          (InnerProductSpace.toDual ℝ (Euc N) v₀) x :=
        ((InnerProductSpace.toDual ℝ (Euc N) v₀).hasFDerivAt).add_const _
      rw [hη_eq, gradient, hfd.fderiv]; simp
    have hhess : ∀ x : Euc N, TauCeti.hessianOperator (η y z) x = 0 := fun x ↦ by
      rw [← TauCeti.fderiv_gradient, show ∇ (η y z) = fun _ ↦ v₀ from funext hgrad]; simp
    rw [Viscosity.isSupersolutionOn_iff_classical hΩ_open hη_cd2
      (isDegenerateElliptic_eigOp i p 0 f)]
    intro x hx
    rw [eigOp_apply, hgrad x, hhess x, eigVal_def, Viscosity.orderedEig_zero, zero_mul, add_zero,
      neg_zero, zero_add, show ‖v₀‖ = c_w by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_w_nn, hξ_norm hz, mul_one], hc_w_pow]
    linarith [hf_le x hx]
  let w : Euc N → ℝ := fun x ↦ sInf ((fun g : Euc N → ℝ ↦ g x) '' ℱ_w)
  have hw_nn : ∀ x ∈ closure Ω, 0 ≤ w x := fun x hx ↦
    le_csInf (hℱw_ne.image _) (by
      rintro _ ⟨g, ⟨y, hy, z, hz, rfl⟩, rfl⟩; exact hη_nn y hy z hz x hx)
  have hw_cont : ContinuousOn w (closure Ω) :=
    (lipschitzOnWith_sInf hℱw_ne (by rintro _ ⟨y, hy, z, hz, rfl⟩; exact hη_lip y hy z hz)
      fun x hx ↦ ⟨0, by
        rintro _ ⟨g, ⟨y, hy, z, hz, rfl⟩, rfl⟩; exact hη_nn y hy z hz x hx⟩).continuousOn
  have hw_fr : ∀ x ∈ frontier Ω, w x = 0 := fun x hx ↦ by
    obtain ⟨y, hyY, hxs⟩ := exists_mem_sphere_of_mem_frontier_iInter_ball hΩ_open hΩ_eq hx
    have hle : w x ≤ η y x x :=
      csInf_le ⟨0, by rintro _ ⟨g, ⟨y', hy', z', hz', rfl⟩, rfl⟩
                      exact hη_nn y' hy' z' hz' x (frontier_subset_closure hx)⟩
        ⟨η y x, ⟨y, hyY, x, hxs, rfl⟩, rfl⟩
    exact le_antisymm (hle.trans_eq (by simp [η])) (hw_nn x (frontier_subset_closure hx))
  have hw_sup0 : Viscosity.IsSupersolutionOn Ω (eigOp i p 0 f) w :=
    Viscosity.isSupersolutionOn_sInf_of_lsc hΩ_open (continuousOn_eigOp i hp0 0 hf_cont) hℱw_ne
      (by rintro _ ⟨y, hy, z, hz, rfl⟩
          exact ((hη_lip y hy z hz).continuousOn.mono subset_closure).lowerSemicontinuousOn)
      (by rintro _ ⟨y, hy, z, hz, rfl⟩; exact hη_sup y hy z hz)
      (fun x hx ↦ ⟨Ω, hΩ_open.mem_nhds hx, 0, by
        rintro _ ⟨y, hy, z, hz, rfl⟩ w' hw'; exact hη_nn y hy z hz w' (subset_closure hw'.1)⟩)
      (hw_cont.mono subset_closure).lowerSemicontinuousOn
  exact ⟨w, hw_cont, hw_fr, hw_nn, hw_sup0⟩

private lemma exists_lower_barrier_uniformConvex (hN : 0 < N) {i : Fin N} (hi : i.1 + 1 < N)
    {Ω Y : Set (Euc N)} (hΩ_open : IsOpen Ω) {p Mneg R : ℝ} (hp : 1 < p) (hMneg : 0 ≤ Mneg)
    (hY_ne : Y.Nonempty) (hR : 0 < R) (hΩ_eq : Ω = ⋂ y ∈ Y, ball y R)
    (hR_le : 0 < Mneg → R ≤ subTopBallThreshold p Mneg)
    {f : Euc N → ℝ} (hf_cont : ContinuousOn f Ω) (hf_ge : ∀ x ∈ Ω, -Mneg ≤ f x) :
    ∃ v : Euc N → ℝ, ContinuousOn v (closure Ω) ∧ (∀ x ∈ frontier Ω, v x = 0) ∧
      (∀ x ∈ closure Ω, v x ≤ 0) ∧ Viscosity.IsSubsolutionOn Ω (eigOp i p 0 f) v := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcl_sub : ∀ y ∈ Y, closure Ω ⊆ closedBall y R := fun y hy ↦
    closure_minimal (fun x hx ↦ ball_subset_closedBall
      (by rw [hΩ_eq] at hx; exact mem_iInter₂.mp hx y hy)) isClosed_closedBall
  rcases eq_or_lt_of_le hMneg with hMn0 | hMn_pos
  · exact ⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl,
      isSubsolutionOn_const_eigOp hΩ_open i hp0 fun x hx ↦ by linarith [hf_ge x hx, hMn0]⟩
  · have hRle' : R ≤ (1 / p) * ((p - 1) / Mneg) ^ ((p - 1) / p) := by
      rw [← subTopBallThreshold_eq hp hMn_pos]; exact hR_le hMn_pos
    obtain ⟨u₀, _, _, _, ⟨L₀, hL₀⟩, hu₀_fr, hu₀_le, _, hu₀_sol⟩ :=
      exists_radial_dirichlet_ball_const_neg hN hp hMn_pos hR hRle'
    have hu₀_sub := (isDirichletSolution_iff.mp (hu₀_sol i hi).2).2.1.1
    let ℱ_v : Set (Euc N → ℝ) := {g | ∃ y ∈ Y, g = fun x ↦ u₀ (x - y)}
    have hℱv_ne : ℱ_v.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hY_ne; exact ⟨fun x ↦ u₀ (x - y₀), y₀, hy₀, rfl⟩
    have hgv_le : ∀ y ∈ Y, ∀ x ∈ closure Ω, u₀ (x - y) ≤ 0 := fun y hy x hx ↦
      hu₀_le (x - y) (by simpa [mem_closedBall, dist_eq_norm] using hcl_sub y hy hx)
    have hgv_lip : ∀ y ∈ Y, LipschitzOnWith L₀ (fun x ↦ u₀ (x - y)) (closure Ω) := fun y hy ↦
      LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ by
        simpa [dist_eq_norm] using hL₀.dist_le_mul (x₁ - y)
          (by simpa [mem_closedBall, dist_eq_norm] using hcl_sub y hy hx₁)
          (x₂ - y) (by simpa [mem_closedBall, dist_eq_norm] using hcl_sub y hy hx₂)
    have hgv_sub : ∀ y ∈ Y,
        Viscosity.IsSubsolutionOn Ω (eigOp i p 0 f) (fun x ↦ u₀ (x - y)) := fun y hy ↦ by
      have htr := isSubsolutionOn_eigOp_comp_add i p 0 hu₀_sub (-y)
      rw [show (· + (-y)) ⁻¹' ball (0 : Euc N) R = ball y R by
        ext z; simp [mem_ball, dist_eq_norm, ← sub_eq_add_neg]] at htr
      have hsubΩ : Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun _ ↦ -Mneg))
          (fun x ↦ u₀ (x - y)) :=
        (htr.mono hΩ_open fun x hx ↦ by rw [hΩ_eq] at hx; exact mem_iInter₂.mp hx y hy).congr
          (fun _ _ _ _ _ ↦ rfl) fun _ _ ↦ by simp [sub_eq_add_neg]
      intro x hx φ hφ ht
      have hres := hsubΩ x hx φ hφ ht
      simp only [eigOp_apply, zero_mul, add_zero, sub_neg_eq_add] at hres ⊢; linarith [hf_ge x hx]
    let v : Euc N → ℝ := fun x ↦ sSup ((fun g : Euc N → ℝ ↦ g x) '' ℱ_v)
    have hv_le : ∀ x ∈ closure Ω, v x ≤ 0 := fun x hx ↦
      csSup_le (hℱv_ne.image _) (by rintro _ ⟨g, ⟨y, hy, rfl⟩, rfl⟩; exact hgv_le y hy x hx)
    have hv_cont : ContinuousOn v (closure Ω) :=
      (lipschitzOnWith_sSup hℱv_ne (by rintro _ ⟨y, hy, rfl⟩; exact hgv_lip y hy)
        fun x hx ↦ ⟨0, by rintro _ ⟨g, ⟨y, hy, rfl⟩, rfl⟩; exact hgv_le y hy x hx⟩).continuousOn
    have hv_fr : ∀ x ∈ frontier Ω, v x = 0 := fun x hx ↦ by
      obtain ⟨y, hyY, hxs⟩ := exists_mem_sphere_of_mem_frontier_iInter_ball hΩ_open hΩ_eq hx
      have hge : u₀ (x - y) ≤ v x :=
        le_csSup ⟨0, by rintro _ ⟨g, ⟨y', hy', rfl⟩, rfl⟩
                        exact hgv_le y' hy' x (frontier_subset_closure hx)⟩
          ⟨fun z ↦ u₀ (z - y), ⟨y, hyY, rfl⟩, rfl⟩
      have h0 : u₀ (x - y) = 0 := hu₀_fr (x - y) (by
        rw [frontier, closure_ball (0 : Euc N) hR.ne', isOpen_ball.interior_eq,
          closedBall_sdiff_ball]
        simpa [mem_sphere, dist_eq_norm] using hxs)
      exact le_antisymm (hv_le x (frontier_subset_closure hx)) (h0 ▸ hge)
    exact ⟨v, hv_cont, hv_fr, hv_le,
      Viscosity.isSubsolutionOn_sSup_of_usc hΩ_open (continuousOn_eigOp i hp0 0 hf_cont) hℱv_ne
        (by rintro _ ⟨y, hy, rfl⟩
            exact ((hgv_lip y hy).continuousOn.mono subset_closure).upperSemicontinuousOn)
        (by rintro _ ⟨y, hy, rfl⟩; exact hgv_sub y hy)
        (fun x hx ↦ ⟨Ω, hΩ_open.mem_nhds hx, 0, by
          rintro _ ⟨y, hy, rfl⟩ z hz; exact hgv_le y hy z (subset_closure hz.1)⟩)
        (hv_cont.mono subset_closure).upperSemicontinuousOn⟩

/-- **Proposition 4.3**: for $N \ge 1$, $i < N$, $p > 1$, a bounded open
uniformly convex domain $\Omega = \bigcap_{y \in Y} B_R(y)$ with $Y$ nonempty and $R > 0$, and
$f \in C(\Omega)$ with $-M_- \le f \le M_+$ on $\Omega$ satisfying
$R \le \mathrm{subTopBallThreshold}\ p\ M_-$ whenever $M_- > 0$, there exist uniform continuous
barriers $v \le 0 \le w$ on $\overline\Omega$ vanishing on $\partial\Omega$ such that for every
$\gamma > 0$, the damped Dirichlet problem $-\lambda_i(D^2 u) + |Du|^p + \gamma u = f$ in
$\Omega$, $u = 0$ on $\partial\Omega$ admits a unique viscosity solution $u \in C(\overline\Omega)$
with $v \le u \le w$ on $\overline\Omega$. -/
theorem existsUnique_dirichlet_subtop_uniformConvex (hN : 0 < N) {i : Fin N} (hi : i.1 + 1 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ} (hp : 1 < p)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    {Mpos Mneg : ℝ} (hMpos : 0 ≤ Mpos) (hMneg : 0 ≤ Mneg)
    (hf_le : ∀ x ∈ Ω, f x ≤ Mpos) (hf_ge : ∀ x ∈ Ω, -Mneg ≤ f x)
    {Y : Set (EuclideanSpace ℝ (Fin N))} (hY_ne : Y.Nonempty) {R : ℝ} (hR : 0 < R)
    (hΩ_eq : Ω = ⋂ y ∈ Y, ball y R)
    (hR_le : 0 < Mneg → R ≤ subTopBallThreshold p Mneg) :
    ∃ v w : EuclideanSpace ℝ (Fin N) → ℝ,
      ContinuousOn v (closure Ω) ∧ ContinuousOn w (closure Ω) ∧
      (∀ x ∈ frontier Ω, v x = 0) ∧ (∀ x ∈ frontier Ω, w x = 0) ∧
      (∀ x ∈ closure Ω, v x ≤ 0 ∧ 0 ≤ w x) ∧
      ∀ γ : ℝ, 0 < γ →
        ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
          IsDirichletSolution Ω i p γ f u ∧
          (∀ x ∈ closure Ω, v x ≤ u x ∧ u x ≤ w x) ∧
          ∀ u' : EuclideanSpace ℝ (Fin N) → ℝ,
            IsDirichletSolution Ω i p γ f u' →
            ∀ x ∈ closure Ω, u' x = u x := by
  obtain ⟨w, hw_cont, hw_fr, hw_nn, hw_sup0⟩ :=
    exists_upper_barrier_uniformConvex hN i hΩ_open hp hMpos hY_ne hR hΩ_eq hf_cont hf_le
  obtain ⟨v, hv_cont, hv_fr, hv_le, hv_sub0⟩ :=
    exists_lower_barrier_uniformConvex hN hi hΩ_open hp hMneg hY_ne hR hΩ_eq hR_le hf_cont hf_ge
  refine ⟨v, w, hv_cont, hw_cont, hv_fr, hw_fr, fun x hx ↦ ⟨hv_le x hx, hw_nn x hx⟩, fun γ hγ ↦ ?_⟩
  have hv_subγ : Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) v := fun x hx φ hφ ht ↦ by
    have h := hv_sub0 x hx φ hφ ht; simp only [eigOp_apply, zero_mul, add_zero] at h ⊢
    linarith [mul_nonpos_of_nonneg_of_nonpos hγ.le (hv_le x (subset_closure hx))]
  have hw_supγ : Viscosity.IsSupersolutionOn Ω (eigOp i p γ f) w := fun x hx φ hφ ht ↦ by
    have h := hw_sup0 x hx φ hφ ht; simp only [eigOp_apply, zero_mul, add_zero] at h ⊢
    linarith [mul_nonneg hγ.le (hw_nn x (subset_closure hx))]
  exact existsUnique_dirichlet_eigOp_of_barriers hΩ_open hΩ_bdd i (zero_lt_one.trans hp) hγ hf_cont
    hv_cont hw_cont (fun x hx ↦ (hv_le x hx).trans (hw_nn x hx)) hv_subγ hw_supγ hv_fr hw_fr

end UniformConvexDirichlet

end Papers.arxiv_2608_02198
