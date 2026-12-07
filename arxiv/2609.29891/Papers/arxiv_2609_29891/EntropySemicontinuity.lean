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

public import Papers.arxiv_2609_29891.SteadyState

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Finite-Volume Gibbs States, Minimizing Sequences, and Relative-Entropy Semicontinuity

This module formalizes finite-volume Gibbs equilibria $\bar{c}^\Gamma(\rho, \sigma)$, the
characterization of relative-entropy minimizing sequences on prescribed-mass fibers
$X^+_{\rho,\sigma}$, and the truncated relative-entropy lower semicontinuity inequality with
respect to quasi-steady states $\bar{c}$, all under standard Lean axioms.

## Main declarations

* `existsUnique_equilOn_params`, `equilOnParams`, `equilOn`, `equilOn_spec`: unique finite-volume
  Gibbs state $\bar{c}^\Gamma(\rho_0, \sigma_0)$ matching prescribed masses $(\rho_0, \sigma_0)$
  on any finite set $\Gamma \subset \Omega$ containing $(1, 0)$ and $(0, 1)$.
* `inXPlusMass_nonempty`, `sInf_relEntropy_eq_zero`, `steadyStateMinimising`: vanishing infimum of
  $H[\cdot \mid \bar{c}^{z,w}]$ on $X^+_{\rho,\sigma}$, pointwise convergence of minimizing
  sequences to $\bar{c}^{z,w}$, and strong weighted convergence on $\Gamma_{M,\delta}$.
* `semicontGamma`, `mem_semicontGamma_iff`, `relativeEntropySemicontinuity`,
  `relativeEntropySemicontinuity_le`: the subcritical truncation set $\Gamma$ and the relative
  entropy semicontinuity lower bound $H^\Gamma[c \mid \bar{c}] \ge H[c \mid \bar{c}^{z,w}] +
  H^\Gamma[\bar{c}^\Gamma(\rho^N, \sigma^N) \mid \bar{c}] - \varepsilon$.

## Source correspondence

* Minimizing sequences (`steadyStateMinimising`, Theorem 1.7): `Introduction.tex` lines 120–130.
* Finite-volume Gibbs states $\bar{c}^\Gamma(\rho, \sigma)$ and relative-entropy semicontinuity
  (`relativeEntropySemicontinuity`, Lemma 2.15): `mInfty.tex` lines 22–24 and
  `lemmas/relativeEntropySemicontinuity.tex`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open Filter Topology

namespace Papers.arxiv_2609_29891

/-! ### Finite-Volume Gibbs States (`equilOn`) -/

private lemma equil_exp_apply (Q : ℕ × ℕ → ℝ) (s t : ℝ) (p : ℕ × ℕ) :
    equil Q (Real.exp s) (Real.exp t) p =
      Q p * Real.exp ((p.1 : ℝ) * s + (p.2 : ℝ) * t) := by
  rw [equil_apply, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

private noncomputable def finPot (Q : ℕ × ℕ → ℝ) (Γ : Finset (ℕ × ℕ)) (ρ₀ σ₀ : ℝ)
    (st : ℝ × ℝ) : ℝ :=
  (∑ p ∈ Γ, Q p * Real.exp ((p.1 : ℝ) * st.1 + (p.2 : ℝ) * st.2)) - ρ₀ * st.1 - σ₀ * st.2

private lemma exp_linear_lower_bound {q m : ℝ} (hq : 0 < q) (hm : 0 < m) :
    ∃ L : ℝ, ∀ x : ℝ, L ≤ q * Real.exp x - m * x := by
  refine ⟨m * (1 - Real.log (m / q)), fun x ↦ ?_⟩
  have h1 := Real.add_one_le_exp (x - Real.log (m / q))
  have hexp : Real.exp (x - Real.log (m / q)) = q * Real.exp x / m := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hm hq)]
    field_simp [hq.ne', hm.ne']
  rw [hexp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hm.le
  rw [mul_div_cancel₀ _ hm.ne'] at h2; linarith

private lemma exp_linear_coercive_unif {q m_lo m_hi B : ℝ} (hq : 0 < q) (hmlo : 0 < m_lo)
    (hmle : m_lo ≤ m_hi) :
    (∃ L : ℝ, ∀ m x : ℝ, m_lo ≤ m → m ≤ m_hi → L ≤ q * Real.exp x - m * x) ∧
    (∃ R > 0, ∀ m x : ℝ, m_lo ≤ m → m ≤ m_hi → |x| ≥ R → B < q * Real.exp x - m * x) := by
  have hmhi : 0 < m_hi := hmlo.trans_le hmle
  obtain ⟨L_a, hLa⟩ := exp_linear_lower_bound hq hmhi
  obtain ⟨L_b, hLb⟩ := exp_linear_lower_bound hq hmlo
  refine ⟨⟨min L_a L_b, fun m x hm1 hm2 ↦ ?_⟩, ?_⟩
  · rcases le_or_gt 0 x with hx | hx
    · exact (min_le_left _ _).trans ((hLa x).trans (by nlinarith))
    · exact (min_le_right _ _).trans ((hLb x).trans (by nlinarith))
  · let R := max 1 (max (2 * (m_hi + 1) / q) (max (B + 1) (B / m_lo + 1)))
    refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m x hm1 hm2 hx ↦ ?_⟩
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
      have hx2 : 2 * (m_hi + 1) / q ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
      have hx3 : B + 1 ≤ x :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
      have hquad : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
        simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hx0 3
      have hqx : 2 * (m_hi + 1) ≤ q * x := by
        have := mul_le_mul_of_nonneg_left hx2 hq.le
        rwa [mul_div_cancel₀ _ hq.ne'] at this
      have hmul : (m_hi + 1) * x ≤ q * (x ^ 2 / 2) := by nlinarith
      nlinarith
    · rw [abs_of_neg hx0] at hx
      have h1 : B / m_lo + 1 ≤ -x :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
      have h2 := mul_le_mul_of_nonneg_left h1 hmlo.le
      rw [mul_add, mul_div_cancel₀ _ hmlo.ne'] at h2
      have hm_pos : 0 < m := hmlo.trans_le hm1
      have h3 : -m_lo * x ≤ -m * x := by nlinarith
      linarith [mul_pos hq (Real.exp_pos x)]

/-- Unique existence of positive parameters $(z, w)$ realizing prescribed masses
$(\rho_0, \sigma_0)$ for the Gibbs equilibrium `equil Q z w` restricted to a finite set
$\Gamma \subseteq \Omega$ containing both monomers $(1, 0)$ and $(0, 1)$. -/
theorem existsUnique_equilOn_params {Q : ℕ × ℕ → ℝ} {Γ : Finset (ℕ × ℕ)}
    (h10 : (1, 0) ∈ Γ) (h01 : (0, 1) ∈ Γ) (hQpos : ∀ p ∈ Γ, 0 < Q p)
    {ρ₀ σ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) :
    ∃! zw : ℝ × ℝ, 0 < zw.1 ∧ 0 < zw.2 ∧
      (∑ p ∈ Γ, (p.1 : ℝ) * equil Q zw.1 zw.2 p = ρ₀) ∧
      (∑ p ∈ Γ, (p.2 : ℝ) * equil Q zw.1 zw.2 p = σ₀) := by
  have huniq : ∀ z₁ w₁ z₂ w₂ : ℝ, 0 < z₁ → 0 < w₁ → 0 < z₂ → 0 < w₂ →
      (∑ p ∈ Γ, (p.1 : ℝ) * equil Q z₁ w₁ p = ρ₀) →
      (∑ p ∈ Γ, (p.2 : ℝ) * equil Q z₁ w₁ p = σ₀) →
      (∑ p ∈ Γ, (p.1 : ℝ) * equil Q z₂ w₂ p = ρ₀) →
      (∑ p ∈ Γ, (p.2 : ℝ) * equil Q z₂ w₂ p = σ₀) → z₁ = z₂ ∧ w₁ = w₂ := by
    intro z₁ w₁ z₂ w₂ hz₁ hw₁ hz₂ hw₂ hr₁ hs₁ hr₂ hs₂
    let a := Real.log z₁ - Real.log z₂
    let b := Real.log w₁ - Real.log w₂
    let g : ℕ × ℕ → ℝ := fun p ↦ (a * (p.1 : ℝ) + b * (p.2 : ℝ)) *
      (equil Q z₁ w₁ p - equil Q z₂ w₂ p)
    have hg_nn : ∀ p ∈ Γ, 0 ≤ g p := fun p hp ↦ by
      let x₁ := (p.1 : ℝ) * Real.log z₁ + (p.2 : ℝ) * Real.log w₁
      let x₂ := (p.1 : ℝ) * Real.log z₂ + (p.2 : ℝ) * Real.log w₂
      have heq_diff : equil Q z₁ w₁ p - equil Q z₂ w₂ p = Q p * (Real.exp x₁ - Real.exp x₂) := by
        have h1 := equil_exp_apply Q (Real.log z₁) (Real.log w₁) p
        have h2 := equil_exp_apply Q (Real.log z₂) (Real.log w₂) p
        rw [Real.exp_log hz₁, Real.exp_log hw₁] at h1
        rw [Real.exp_log hz₂, Real.exp_log hw₂] at h2
        rw [h1, h2]; dsimp [x₁, x₂]; ring
      change 0 ≤ (a * (p.1 : ℝ) + b * (p.2 : ℝ)) * (equil Q z₁ w₁ p - equil Q z₂ w₂ p)
      rw [show a * (p.1 : ℝ) + b * (p.2 : ℝ) = x₁ - x₂ by dsimp [a, b, x₁, x₂]; ring, heq_diff,
        show (x₁ - x₂) * (Q p * (Real.exp x₁ - Real.exp x₂)) =
          Q p * ((x₁ - x₂) * (Real.exp x₁ - Real.exp x₂)) by ring]
      rcases le_total x₁ x₂ with hle | hle
      · exact mul_nonneg (hQpos p hp).le
          (mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)))
      · exact mul_nonneg (hQpos p hp).le
          (mul_nonneg (by linarith) (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)))
    have hsum0 : ∑ p ∈ Γ, g p = 0 := by
      have hsplit : ∑ p ∈ Γ, g p =
          a * ((∑ p ∈ Γ, (p.1 : ℝ) * equil Q z₁ w₁ p) - ∑ p ∈ Γ, (p.1 : ℝ) * equil Q z₂ w₂ p) +
          b * ((∑ p ∈ Γ, (p.2 : ℝ) * equil Q z₁ w₁ p) - ∑ p ∈ Γ, (p.2 : ℝ) * equil Q z₂ w₂ p) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by dsimp [g]; ring
      rw [hsplit, hr₁, hr₂, hs₁, hs₂]; ring
    have hzero : ∀ p ∈ Γ, g p = 0 := fun p hp ↦
      le_antisymm ((Finset.single_le_sum hg_nn hp).trans hsum0.le) (hg_nn p hp)
    have h10g := hzero (1, 0) h10
    have h01g := hzero (0, 1) h01
    simp only [g, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero, zero_add,
      equil_apply, pow_one, pow_zero, one_mul] at h10g h01g
    refine ⟨by_contra fun hne ↦ ?_, by_contra fun hne ↦ ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [mul_pos_of_neg_of_neg (sub_neg.mpr (Real.log_lt_log hz₁ hlt))
          (show z₁ * Q (1, 0) - z₂ * Q (1, 0) < 0 by nlinarith [hQpos (1, 0) h10])]
      · linarith [mul_pos (sub_pos.mpr (Real.log_lt_log hz₂ hgt))
          (show 0 < z₁ * Q (1, 0) - z₂ * Q (1, 0) by nlinarith [hQpos (1, 0) h10])]
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [mul_pos_of_neg_of_neg (sub_neg.mpr (Real.log_lt_log hw₁ hlt))
          (show w₁ * Q (0, 1) - w₂ * Q (0, 1) < 0 by nlinarith [hQpos (0, 1) h01])]
      · linarith [mul_pos (sub_pos.mpr (Real.log_lt_log hw₂ hgt))
          (show 0 < w₁ * Q (0, 1) - w₂ * Q (0, 1) by nlinarith [hQpos (0, 1) h01])]
  let F := finPot Q Γ ρ₀ σ₀
  have hF_ge_mon : ∀ st : ℝ × ℝ,
      Q (1, 0) * Real.exp st.1 + Q (0, 1) * Real.exp st.2 - ρ₀ * st.1 - σ₀ * st.2 ≤ F st := by
    intro st
    have hne : (1, 0) ≠ (0, 1) := by decide
    have hsub : ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)) ⊆ Γ := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun p : ℕ × ℕ ↦ Q p * Real.exp ((p.1 : ℝ) * st.1 + (p.2 : ℝ) * st.2)) hsub
      fun p hp _ ↦ mul_nonneg (hQpos p hp).le (Real.exp_pos _).le
    rw [Finset.sum_pair hne] at hsum_ge
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, zero_add] at hsum_ge
    dsimp [F, finPot]; linarith
  obtain ⟨L₁, hL₁⟩ := exp_linear_lower_bound (hQpos (1, 0) h10) hρ₀
  obtain ⟨L₂, hL₂⟩ := exp_linear_lower_bound (hQpos (0, 1) h01) hσ₀
  let B₀ := F (0, 0) + 1
  obtain ⟨_, ⟨R₁, hR₁, hB₁⟩⟩ :=
    exp_linear_coercive_unif (B := B₀ - L₂) (hQpos (1, 0) h10) hρ₀ le_rfl
  obtain ⟨_, ⟨R₂, hR₂, hB₂⟩⟩ :=
    exp_linear_coercive_unif (B := B₀ - L₁) (hQpos (0, 1) h01) hσ₀ le_rfl
  let R := max R₁ R₂ + 1
  have hR_pos : 0 < R := by linarith [lt_of_lt_of_le hR₁ (le_max_left R₁ R₂)]
  let box : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have h0_box : ((0 : ℝ), (0 : ℝ)) ∈ box := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hF_cont : Continuous F := by
    have hsum_cont : ∀ s : Finset (ℕ × ℕ), Continuous (fun ab : ℝ × ℝ ↦
        ∑ p ∈ s, Q p * Real.exp ((p.1 : ℝ) * ab.1 + (p.2 : ℝ) * ab.2)) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))).add ih
    exact ((hsum_cont Γ).sub (continuous_const.mul continuous_fst)).sub
      (continuous_const.mul continuous_snd)
  obtain ⟨stStar, hst_box, hmin_box⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨(0, 0), h0_box⟩ hF_cont.continuousOn
  have hF_star_le : F stStar ≤ F (0, 0) := hmin_box h0_box
  have hstrict_1 : |stStar.1| < R := by
    by_contra hge; push Not at hge
    have h1 := hB₁ ρ₀ stStar.1 le_rfl le_rfl (by linarith [le_max_left R₁ R₂])
    have h2 := hL₂ stStar.2
    linarith [hF_ge_mon stStar]
  have hstrict_2 : |stStar.2| < R := by
    by_contra hge; push Not at hge
    have h1 := hB₂ σ₀ stStar.2 le_rfl le_rfl (by linarith [le_max_right R₁ R₂])
    have h2 := hL₁ stStar.1
    linarith [hF_ge_mon stStar]
  have hloc_s : IsLocalMin (fun s : ℝ ↦ F (s, stStar.2)) stStar.1 := by
    have hsub : Set.Ioo (-R) R ∈ nhds stStar.1 := Ioo_mem_nhds (abs_lt.mp hstrict_1).1
      (abs_lt.mp hstrict_1).2
    refine IsMinOn.isLocalMin (s := Set.Ioo (-R) R) (fun s hs ↦ ?_) hsub
    exact hmin_box ⟨⟨hs.1.le, hs.2.le⟩, hst_box.2⟩
  have hloc_t : IsLocalMin (fun t : ℝ ↦ F (stStar.1, t)) stStar.2 := by
    have hsub : Set.Ioo (-R) R ∈ nhds stStar.2 := Ioo_mem_nhds (abs_lt.mp hstrict_2).1
      (abs_lt.mp hstrict_2).2
    refine IsMinOn.isLocalMin (s := Set.Ioo (-R) R) (fun t ht ↦ ?_) hsub
    exact hmin_box ⟨hst_box.1, ⟨ht.1.le, ht.2.le⟩⟩
  have hd_s : HasDerivAt (fun s : ℝ ↦ F (s, stStar.2))
      ((∑ p ∈ Γ, (p.1 : ℝ) * equil Q (Real.exp stStar.1) (Real.exp stStar.2) p) - ρ₀) stStar.1 := by
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ p ∈ Γ,
        Q p * Real.exp ((p.1 : ℝ) * s + (p.2 : ℝ) * stStar.2))
        (∑ p ∈ Γ, (p.1 : ℝ) * equil Q (Real.exp stStar.1) (Real.exp stStar.2) p) stStar.1 := by
      refine HasDerivAt.fun_sum fun p _ ↦ ?_
      have hlin : HasDerivAt (fun s : ℝ ↦ (p.1 : ℝ) * s + (p.2 : ℝ) * stStar.2) (p.1 : ℝ)
          stStar.1 := by
        simpa using ((hasDerivAt_id stStar.1).const_mul (p.1 : ℝ)).add_const ((p.2 : ℝ) * stStar.2)
      refine (hlin.exp.const_mul (Q p)).congr_deriv ?_
      rw [equil_exp_apply]; ring
    have hlin : HasDerivAt (fun s : ℝ ↦ ρ₀ * s) ρ₀ stStar.1 := by
      simpa using (hasDerivAt_id stStar.1).const_mul ρ₀
    exact (hsum.fun_sub hlin).sub_const (σ₀ * stStar.2)
  have hd_t : HasDerivAt (fun t : ℝ ↦ F (stStar.1, t))
      ((∑ p ∈ Γ, (p.2 : ℝ) * equil Q (Real.exp stStar.1) (Real.exp stStar.2) p) - σ₀) stStar.2 := by
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ p ∈ Γ,
        Q p * Real.exp ((p.1 : ℝ) * stStar.1 + (p.2 : ℝ) * t))
        (∑ p ∈ Γ, (p.2 : ℝ) * equil Q (Real.exp stStar.1) (Real.exp stStar.2) p) stStar.2 := by
      refine HasDerivAt.fun_sum fun p _ ↦ ?_
      have hlin : HasDerivAt (fun t : ℝ ↦ (p.1 : ℝ) * stStar.1 + (p.2 : ℝ) * t) (p.2 : ℝ)
          stStar.2 := by
        simpa using ((hasDerivAt_id stStar.2).const_mul (p.2 : ℝ)).const_add ((p.1 : ℝ) * stStar.1)
      refine (hlin.exp.const_mul (Q p)).congr_deriv ?_
      rw [equil_exp_apply]; ring
    have hlin : HasDerivAt (fun t : ℝ ↦ σ₀ * t) σ₀ stStar.2 := by
      simpa using (hasDerivAt_id stStar.2).const_mul σ₀
    exact (hsum.sub_const (ρ₀ * stStar.1)).fun_sub hlin
  have hmass1 : ∑ p ∈ Γ, (p.1 : ℝ) * equil Q (Real.exp stStar.1) (Real.exp stStar.2) p = ρ₀ :=
    sub_eq_zero.mp (hloc_s.hasDerivAt_eq_zero hd_s)
  have hmass2 : ∑ p ∈ Γ, (p.2 : ℝ) * equil Q (Real.exp stStar.1) (Real.exp stStar.2) p = σ₀ :=
    sub_eq_zero.mp (hloc_t.hasDerivAt_eq_zero hd_t)
  exact ⟨(Real.exp stStar.1, Real.exp stStar.2),
    ⟨Real.exp_pos _, Real.exp_pos _, hmass1, hmass2⟩,
    fun zw hzw ↦ Prod.ext
      (huniq zw.1 zw.2 _ _ hzw.1 hzw.2.1 (Real.exp_pos _) (Real.exp_pos _) hzw.2.2.1 hzw.2.2.2
        hmass1 hmass2).1
      (huniq zw.1 zw.2 _ _ hzw.1 hzw.2.1 (Real.exp_pos _) (Real.exp_pos _) hzw.2.2.1 hzw.2.2.2
        hmass1 hmass2).2⟩

/-- Positive parameters $(z^\Gamma, w^\Gamma)$ of the finite-volume Gibbs state on $\Gamma$ with
masses $(\rho_0, \sigma_0)$ (defaulting to $(1, 1)$ when the hypotheses fail). -/
@[expose]
noncomputable def equilOnParams (Q : ℕ × ℕ → ℝ) (Γ : Finset (ℕ × ℕ)) (ρ₀ σ₀ : ℝ) : ℝ × ℝ :=
  @dite _ ((1, 0) ∈ Γ ∧ (0, 1) ∈ Γ ∧ (∀ p ∈ Γ, 0 < Q p) ∧ 0 < ρ₀ ∧ 0 < σ₀)
    (Classical.propDecidable _)
    (fun h ↦ (existsUnique_equilOn_params h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose)
    (fun _ ↦ (1, 1))

lemma equilOnParams_def (Q : ℕ × ℕ → ℝ) (Γ : Finset (ℕ × ℕ)) (ρ₀ σ₀ : ℝ) :
    equilOnParams Q Γ ρ₀ σ₀ =
      @dite _ ((1, 0) ∈ Γ ∧ (0, 1) ∈ Γ ∧ (∀ p ∈ Γ, 0 < Q p) ∧ 0 < ρ₀ ∧ 0 < σ₀)
        (Classical.propDecidable _)
        (fun h ↦ (existsUnique_equilOn_params h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose)
        (fun _ ↦ (1, 1)) := rfl

/-- Finite-volume Gibbs state $\bar{c}^\Gamma(\rho_0, \sigma_0)$ on $\Gamma$ matching masses
$(\rho_0, \sigma_0)$. -/
@[expose]
noncomputable def equilOn (Q : ℕ × ℕ → ℝ) (Γ : Finset (ℕ × ℕ)) (ρ₀ σ₀ : ℝ) : ℕ × ℕ → ℝ :=
  equil Q (equilOnParams Q Γ ρ₀ σ₀).1 (equilOnParams Q Γ ρ₀ σ₀).2

lemma equilOn_def (Q : ℕ × ℕ → ℝ) (Γ : Finset (ℕ × ℕ)) (ρ₀ σ₀ : ℝ) :
    equilOn Q Γ ρ₀ σ₀ = equil Q (equilOnParams Q Γ ρ₀ σ₀).1 (equilOnParams Q Γ ρ₀ σ₀).2 := rfl

/-- Specification of `equilOnParams` and `equilOn`: positivity of parameters and exact mass
matching on $\Gamma$. -/
theorem equilOn_spec {Q : ℕ × ℕ → ℝ} {Γ : Finset (ℕ × ℕ)}
    (h10 : (1, 0) ∈ Γ) (h01 : (0, 1) ∈ Γ) (hQpos : ∀ p ∈ Γ, 0 < Q p)
    {ρ₀ σ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) :
    0 < (equilOnParams Q Γ ρ₀ σ₀).1 ∧ 0 < (equilOnParams Q Γ ρ₀ σ₀).2 ∧
      (∑ p ∈ Γ, (p.1 : ℝ) * equilOn Q Γ ρ₀ σ₀ p = ρ₀) ∧
      (∑ p ∈ Γ, (p.2 : ℝ) * equilOn Q Γ ρ₀ σ₀ p = σ₀) := by
  have hcond : (1, 0) ∈ Γ ∧ (0, 1) ∈ Γ ∧ (∀ p ∈ Γ, 0 < Q p) ∧ 0 < ρ₀ ∧ 0 < σ₀ :=
    ⟨h10, h01, hQpos, hρ₀, hσ₀⟩
  have hspec := (existsUnique_equilOn_params h10 h01 hQpos hρ₀ hσ₀).choose_spec.1
  have hpar : equilOnParams Q Γ ρ₀ σ₀ =
      (existsUnique_equilOn_params h10 h01 hQpos hρ₀ hσ₀).choose := by
    rw [equilOnParams_def]; exact dite_eq_left_of_eq_true (eq_true hcond)
  rw [equilOn_def, hpar]
  exact hspec

/-! ### Uniform Box Bounds and Potential Convergence for Finite-Volume Equilibria -/

private lemma steadyState_pot_eq_inf {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q)
    {ρ σ z w : ℝ} (hLim : IsSteadyStateLimit Q ρ σ z w) :
    ∀ u v : ℝ, 0 < u → 0 < v → (u, v) ∈ regionOfExistence Q →
      (∑' p : Omega, equil Q z w p.1) - ρ * Real.log z - σ * Real.log w ≤
        (∑' p : Omega, equil Q u v p.1) - ρ * Real.log u - σ * Real.log v := by
  intro u v hu hv huv
  have hQpos := (hasRootBounds_def.mp hQ).1
  obtain ⟨hz, hw, hzw, hvar⟩ := isSteadyStateLimit_def.mp hLim
  have hs1 := summable_equil_of_mem_regionOfExistence hzw
  have hs2 := summable_equil_of_mem_regionOfExistence huv
  have heq := (mem_regionOfExistence_iff.mp hzw).2.2
  have hterm : ∀ p : Omega, Real.log (u / z) * ((p.1.1 : ℝ) * equil Q z w p.1) +
      Real.log (v / w) * ((p.1.2 : ℝ) * equil Q z w p.1) ≤
      equil Q u v p.1 - equil Q z w p.1 := fun p ↦ by
    let δ := (p.1.1 : ℝ) * Real.log (u / z) + (p.1.2 : ℝ) * Real.log (v / w)
    have h1 := Real.add_one_le_exp δ
    have hmul := mul_le_mul_of_nonneg_left h1 (heq.nonneg p.2)
    have hexp : equil Q z w p.1 * Real.exp δ = equil Q u v p.1 := by
      have hA := equil_exp_apply Q (Real.log z) (Real.log w) p.1
      have hB := equil_exp_apply Q (Real.log u) (Real.log v) p.1
      rw [Real.exp_log hz, Real.exp_log hw] at hA
      rw [Real.exp_log hu, Real.exp_log hv] at hB
      rw [hA, hB, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [δ]; rw [Real.log_div hu.ne' hz.ne', Real.log_div hv.ne' hw.ne']; ring
    rw [mul_add, mul_one, hexp] at hmul
    have hrew : equil Q z w p.1 * δ = Real.log (u / z) * ((p.1.1 : ℝ) * equil Q z w p.1) +
        Real.log (v / w) * ((p.1.2 : ℝ) * equil Q z w p.1) := by dsimp [δ]; ring
    linarith
  have hsum_le : Real.log (u / z) * typeIMass (equil Q z w) +
      Real.log (v / w) * typeIIMass (equil Q z w) ≤
      (∑' p : Omega, equil Q u v p.1) - ∑' p : Omega, equil Q z w p.1 := by
    have hL := (heq.summable_fst.mul_left (Real.log (u / z))).add
      (heq.summable_snd.mul_left (Real.log (v / w)))
    have hts := hL.tsum_le_tsum hterm (hs2.sub hs1)
    rw [(heq.summable_fst.mul_left _).tsum_add (heq.summable_snd.mul_left _),
      tsum_mul_left, tsum_mul_left, hs2.tsum_sub hs1, ← typeIMass_def, ← typeIIMass_def] at hts
    exact hts
  have hv_ineq := hvar u v hu hv huv
  rw [Real.log_div hz.ne' hu.ne', Real.log_div hw.ne' hv.ne'] at hv_ineq
  rw [Real.log_div hu.ne' hz.ne', Real.log_div hv.ne' hw.ne'] at hsum_le
  linarith

private lemma steadyState_pot_le_liminf_omegaLe {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q)
    {ρ σ z w : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hLim : IsSteadyStateLimit Q ρ σ z w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ η > 0, ∀ ρ₀ σ₀ : ℝ, |ρ₀ - ρ| ≤ η → |σ₀ - σ| ≤ η →
      ∀ s t : ℝ, (∑' p : Omega, equil Q z w p.1) - ρ * Real.log z - σ * Real.log w - ε ≤
        finPot Q (omegaLe M) ρ₀ σ₀ (s, t) := by
  have hQpos := (hasRootBounds_def.mp hQ).1
  obtain ⟨q₁, _, hq₁, _, _, hbd⟩ := hQ.exists_geom_bounds
  obtain ⟨hz, hw, hzw, _⟩ := isSteadyStateLimit_def.mp hLim
  let Φstar := (∑' p : Omega, equil Q z w p.1) - ρ * Real.log z - σ * Real.log w
  by_contra hno; push Not at hno
  have hstep : ∀ k : ℕ, ∃ ρk σk sk tk : ℝ,
      |ρk - ρ| ≤ min (ρ / 2) (1 / ((k + 1 : ℕ) : ℝ)) ∧
      |σk - σ| ≤ min (σ / 2) (1 / ((k + 1 : ℕ) : ℝ)) ∧
      finPot Q (omegaLe (k + 1)) ρk σk (sk, tk) < Φstar - ε := fun k ↦ by
    have hη : 0 < min (ρ / 2) (min (σ / 2) (1 / ((k + 1 : ℕ) : ℝ))) := by positivity
    obtain ⟨ρk, σk, hρk, hσk, sk, tk, hlt⟩ :=
      hno (k + 1) (Nat.succ_pos k) _ hη
    exact ⟨ρk, σk, sk, tk,
      hρk.trans (min_le_min le_rfl (min_le_right _ _)),
      hσk.trans (min_le_right _ _), hlt⟩
  choose ρSeq σSeq sSeq tSeq hSeq using hstep
  have hρ_lo : ∀ k, ρ / 2 ≤ ρSeq k := fun k ↦ by
    have h1 := (hSeq k).1.trans (min_le_left _ _); linarith [(abs_le.mp h1).1]
  have hσ_lo : ∀ k, σ / 2 ≤ σSeq k := fun k ↦ by
    have h1 := (hSeq k).2.1.trans (min_le_left _ _); linarith [(abs_le.mp h1).1]
  have hρ_hi : ∀ k, ρSeq k ≤ 2 * ρ := fun k ↦ by
    have h1 := (hSeq k).1.trans (min_le_left _ _); linarith [(abs_le.mp h1).2]
  have hσ_hi : ∀ k, σSeq k ≤ 2 * σ := fun k ↦ by
    have h1 := (hSeq k).2.1.trans (min_le_left _ _); linarith [(abs_le.mp h1).2]
  have hconv_seq : ∀ (a : ℕ → ℝ) (v : ℝ),
      (∀ k, |a k - v| ≤ 1 / ((k + 1 : ℕ) : ℝ)) → Tendsto a atTop (nhds v) := by
    intro a v ha; rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    refine ⟨K, fun k hk ↦ ?_⟩; rw [Real.dist_eq]
    have h1 : (1 / ((k + 1 : ℕ) : ℝ)) ≤ 1 / ((K : ℝ) + 1) := by
      rw [← Nat.cast_add_one]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact (ha k).trans_lt (h1.trans_lt hK)
  have hρ_conv : Tendsto ρSeq atTop (nhds ρ) :=
    hconv_seq ρSeq ρ fun k ↦ (hSeq k).1.trans (min_le_right _ _)
  have hσ_conv : Tendsto σSeq atTop (nhds σ) :=
    hconv_seq σSeq σ fun k ↦ (hSeq k).2.1.trans (min_le_right _ _)
  have hq10 : 0 < Q (1, 0) := hQpos (1, 0) one_zero_mem_Omega
  have hq01 : 0 < Q (0, 1) := hQpos (0, 1) zero_one_mem_Omega
  obtain ⟨⟨L₁, hL₁⟩, _⟩ :=
    exp_linear_coercive_unif (B := 0) hq10 (m_lo := ρ / 2) (m_hi := 2 * ρ) (by positivity)
      (by linarith)
  obtain ⟨⟨L₂, hL₂⟩, _⟩ :=
    exp_linear_coercive_unif (B := 0) hq01 (m_lo := σ / 2) (m_hi := 2 * σ) (by positivity)
      (by linarith)
  obtain ⟨_, ⟨R₁, _, hB₁⟩⟩ :=
    exp_linear_coercive_unif (B := Φstar - L₂) hq10 (m_lo := ρ / 2) (m_hi := 2 * ρ)
      (by positivity) (by linarith)
  obtain ⟨_, ⟨R₂, _, hB₂⟩⟩ :=
    exp_linear_coercive_unif (B := Φstar - L₁) hq01 (m_lo := σ / 2) (m_hi := 2 * σ)
      (by positivity) (by linarith)
  let R := max R₁ R₂
  have hmem_box : ∀ k, (sSeq k, tSeq k) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := fun k ↦ by
    have hmon_le : Q (1, 0) * Real.exp (sSeq k) + Q (0, 1) * Real.exp (tSeq k) -
        ρSeq k * sSeq k - σSeq k * tSeq k ≤ finPot Q (omegaLe (k + 1)) (ρSeq k) (σSeq k)
        (sSeq k, tSeq k) := by
      have hsub : ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)) ⊆ omegaLe (k + 1) := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> rw [mem_omegaLe_iff] <;> omega
      have hs := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun p : ℕ × ℕ ↦ Q p * Real.exp ((p.1 : ℝ) * sSeq k + (p.2 : ℝ) * tSeq k)) hsub
        fun p hp _ ↦ mul_nonneg (hQpos p (mem_Omega_of_mem_omegaLe hp)).le (Real.exp_pos _).le
      rw [Finset.sum_pair (by decide : (1, 0) ≠ (0, 1))] at hs
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, zero_add] at hs
      dsimp [finPot]; linarith
    have hs_bd : |sSeq k| ≤ R := by
      by_contra hgt; push Not at hgt
      have h1 := hB₁ (ρSeq k) (sSeq k) (hρ_lo k) (hρ_hi k) ((le_max_left R₁ R₂).trans hgt.le)
      have h2 := hL₂ (σSeq k) (tSeq k) (hσ_lo k) (hσ_hi k)
      linarith [(hSeq k).2.2]
    have ht_bd : |tSeq k| ≤ R := by
      by_contra hgt; push Not at hgt
      have h1 := hB₂ (σSeq k) (tSeq k) (hσ_lo k) (hσ_hi k) ((le_max_right R₁ R₂).trans hgt.le)
      have h2 := hL₁ (ρSeq k) (sSeq k) (hρ_lo k) (hρ_hi k)
      linarith [(hSeq k).2.2]
    exact ⟨abs_le.mp hs_bd, abs_le.mp ht_bd⟩
  obtain ⟨stLim, _, φ, hφ_mono, hφ_conv⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem_box
  have hs_conv : Tendsto (fun k ↦ sSeq (φ k)) atTop (nhds stLim.1) :=
    continuous_fst.continuousAt.tendsto.comp hφ_conv
  have ht_conv : Tendsto (fun k ↦ tSeq (φ k)) atTop (nhds stLim.2) :=
    continuous_snd.continuousAt.tendsto.comp hφ_conv
  have hρφ : Tendsto (fun k ↦ ρSeq (φ k)) atTop (nhds ρ) := hρ_conv.comp hφ_mono.tendsto_atTop
  have hσφ : Tendsto (fun k ↦ σSeq (φ k)) atTop (nhds σ) := hσ_conv.comp hφ_mono.tendsto_atTop
  have hfin_bound : ∀ S : Finset Omega,
      (∑ p ∈ S, equil Q (Real.exp stLim.1) (Real.exp stLim.2) p.1) -
        ρ * stLim.1 - σ * stLim.2 ≤ Φstar - ε := by
    intro S
    let N₀ := S.sup (fun p ↦ p.1.1 + p.1.2)
    have hlim_S : Tendsto (fun k ↦ (∑ p ∈ S,
        Q p.1 * Real.exp ((p.1.1 : ℝ) * sSeq (φ k) + (p.1.2 : ℝ) * tSeq (φ k))) -
        ρSeq (φ k) * sSeq (φ k) - σSeq (φ k) * tSeq (φ k)) atTop
        (nhds ((∑ p ∈ S, equil Q (Real.exp stLim.1) (Real.exp stLim.2) p.1) -
          ρ * stLim.1 - σ * stLim.2)) := by
      have hcont_S : Continuous (fun ab : ℝ × ℝ ↦
          ∑ p ∈ S, Q p.1 * Real.exp ((p.1.1 : ℝ) * ab.1 + (p.1.2 : ℝ) * ab.2)) := by
        classical
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (continuous_const.mul (Real.continuous_exp.comp
            ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))).add
            ih
      have hsum_conv := hcont_S.continuousAt.tendsto.comp hφ_conv
      have hrew : ∑ p ∈ S, Q p.1 * Real.exp ((p.1.1 : ℝ) * stLim.1 + (p.1.2 : ℝ) * stLim.2) =
          ∑ p ∈ S, equil Q (Real.exp stLim.1) (Real.exp stLim.2) p.1 :=
        Finset.sum_congr rfl fun p _ ↦ (equil_exp_apply Q stLim.1 stLim.2 p.1).symm
      rw [hrew] at hsum_conv
      exact (hsum_conv.sub (hρφ.mul hs_conv)).sub (hσφ.mul ht_conv)
    refine le_of_tendsto hlim_S (eventually_atTop.mpr ⟨N₀, fun k hk ↦ ?_⟩)
    have hφk : N₀ ≤ φ k + 1 := (hk.trans (hφ_mono.id_le k)).trans (Nat.le_succ _)
    have hsub_le : ∑ p ∈ S, Q p.1 * Real.exp ((p.1.1 : ℝ) * sSeq (φ k) + (p.1.2 : ℝ) * tSeq (φ k)) ≤
        ∑ p ∈ omegaLe (φ k + 1),
          Q p * Real.exp ((p.1 : ℝ) * sSeq (φ k) + (p.2 : ℝ) * tSeq (φ k)) := by
      have hSsub : S ⊆ omegaSubFinset (φ k + 1) := fun p hp ↦
        mem_omegaSubFinset_iff.mpr
          ((Finset.le_sup (f := fun q : Omega ↦ q.1.1 + q.1.2) hp).trans hφk)
      calc ∑ p ∈ S, Q p.1 * Real.exp ((p.1.1 : ℝ) * sSeq (φ k) + (p.1.2 : ℝ) * tSeq (φ k))
          ≤ ∑ p ∈ omegaSubFinset (φ k + 1),
              Q p.1 * Real.exp ((p.1.1 : ℝ) * sSeq (φ k) + (p.1.2 : ℝ) * tSeq (φ k)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSsub fun p _ _ ↦
              mul_nonneg (hQpos p.1 p.2).le (Real.exp_pos _).le
        _ = ∑ p ∈ omegaLe (φ k + 1),
              Q p * Real.exp ((p.1 : ℝ) * sSeq (φ k) + (p.2 : ℝ) * tSeq (φ k)) :=
            sum_omegaSubFinset (φ k + 1)
              (fun p ↦ Q p * Real.exp ((p.1 : ℝ) * sSeq (φ k) + (p.2 : ℝ) * tSeq (φ k)))
    have hlt := (hSeq (φ k)).2.2
    dsimp [finPot] at hlt
    linarith
  have hsum_lim : Summable (fun p : Omega ↦ equil Q (Real.exp stLim.1) (Real.exp stLim.2) p.1) := by
    refine summable_of_sum_le
      (fun p ↦ by rw [equil_exp_apply]; exact mul_nonneg (hQpos p.1 p.2).le (Real.exp_pos _).le)
      (c := Φstar - ε + ρ * stLim.1 + σ * stLim.2) fun S ↦ by linarith [hfin_bound S]
  have htsum_le : (∑' p : Omega, equil Q (Real.exp stLim.1) (Real.exp stLim.2) p.1) -
      ρ * stLim.1 - σ * stLim.2 ≤ Φstar - ε := by
    have hle : ∑' p : Omega, equil Q (Real.exp stLim.1) (Real.exp stLim.2) p.1 ≤
        Φstar - ε + ρ * stLim.1 + σ * stLim.2 :=
      le_of_tendsto hsum_lim.hasSum
        (eventually_atTop.mpr ⟨∅, fun S _ ↦ by linarith [hfin_bound S]⟩)
    linarith
  -- Step inward by θ ∈ (0, 1): (θ * exp stLim.1, θ * exp stLim.2) ∈ regionOfExistence Q!
  have htheta_mem : ∀ θ : ℝ, 0 < θ → θ < 1 →
      (θ * Real.exp stLim.1, θ * Real.exp stLim.2) ∈ regionOfExistence Q := by
    intro θ hθ0 hθ1
    rw [mem_regionOfExistence_iff, inXPlus_def]
    have hnn : ∀ p ∈ Omega, 0 ≤ equil Q (θ * Real.exp stLim.1) (θ * Real.exp stLim.2) p :=
      fun p hp ↦ by rw [equil_apply]; positivity [hQpos p hp]
    -- n * θ^n ≤ C_θ for all n ≥ 1 since θ < 1 (n * θ^n ≤ 1 / (-log θ) since log(1/θ) > 0)
    have hlog_pos : 0 < -Real.log θ := by linarith [Real.log_neg hθ0 hθ1]
    have hC_bound : ∀ n : ℕ, (n : ℝ) * θ ^ n ≤ (1 / (-Real.log θ)) := fun n ↦ by
      have h1 : (n : ℝ) * (-Real.log θ) ≤ Real.exp ((n : ℝ) * (-Real.log θ)) := by
        linarith [Real.add_one_le_exp ((n : ℝ) * (-Real.log θ))]
      have hexp_inv : Real.exp ((n : ℝ) * (-Real.log θ)) = (θ ^ n)⁻¹ := by
        rw [mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hθ0]
      rw [hexp_inv] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hθ0.le n)
      rw [inv_mul_cancel₀ (pow_pos hθ0 n).ne'] at hmul
      exact (le_div_iff₀ hlog_pos).mpr (by linarith)
    have hdom : ∀ p : Omega, ((p.1.1 + p.1.2 : ℕ) : ℝ) *
        equil Q (θ * Real.exp stLim.1) (θ * Real.exp stLim.2) p.1 ≤
        (1 / (-Real.log θ)) * equil Q (Real.exp stLim.1) (Real.exp stLim.2) p.1 := fun p ↦ by
      have heq_p : equil Q (θ * Real.exp stLim.1) (θ * Real.exp stLim.2) p.1 =
          θ ^ (p.1.1 + p.1.2) * equil Q (Real.exp stLim.1) (Real.exp stLim.2) p.1 := by
        rw [equil_apply, equil_apply, mul_pow, mul_pow, pow_add]; ring
      rw [heq_p, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC_bound (p.1.1 + p.1.2))
        (by rw [equil_exp_apply]; positivity [hQpos p.1 p.2])
    refine ⟨by positivity, by positivity, hnn,
      Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hnn p.1 p.2))
        (fun p ↦ (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right p.1.1 p.1.2)
          (hnn p.1 p.2)).trans (hdom p)) (hsum_lim.mul_left _),
      Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hnn p.1 p.2))
        (fun p ↦ (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left p.1.2 p.1.1)
          (hnn p.1 p.2)).trans (hdom p)) (hsum_lim.mul_left _)⟩
  -- Pick θ ∈ (0, 1) close enough to 1 that -(ρ + σ) * log θ < ε / 2
  let θ := Real.exp (-(ε / (2 * (ρ + σ))))
  have hθ0 : 0 < θ := Real.exp_pos _
  have hθ1 : θ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hpot_le := steadyState_pot_eq_inf hQ hLim (θ * Real.exp stLim.1) (θ * Real.exp stLim.2)
    (by positivity) (by positivity) (htheta_mem θ hθ0 hθ1)
  have htsum_θ_le : ∑' p : Omega, equil Q (θ * Real.exp stLim.1) (θ * Real.exp stLim.2) p.1 ≤
      ∑' p : Omega, equil Q (Real.exp stLim.1) (Real.exp stLim.2) p.1 := by
    refine (summable_equil_of_mem_regionOfExistence (htheta_mem θ hθ0 hθ1)).tsum_le_tsum
      (fun p ↦ ?_) hsum_lim
    have heq_p : equil Q (θ * Real.exp stLim.1) (θ * Real.exp stLim.2) p.1 =
        θ ^ (p.1.1 + p.1.2) * equil Q (Real.exp stLim.1) (Real.exp stLim.2) p.1 := by
      rw [equil_apply, equil_apply, mul_pow, mul_pow, pow_add]; ring
    rw [heq_p]
    have hpow1 : θ ^ (p.1.1 + p.1.2) ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    nlinarith [show 0 ≤ equil Q (Real.exp stLim.1) (Real.exp stLim.2) p.1 by
      rw [equil_exp_apply]; positivity [hQpos p.1 p.2]]
  have hlogθ : Real.log θ = -(ε / (2 * (ρ + σ))) := Real.log_exp _
  have hprod_θ : -(ρ + σ) * Real.log θ = ε / 2 := by
    rw [hlogθ]; field_simp [(add_pos hρ hσ).ne']
  rw [Real.log_mul hθ0.ne' (Real.exp_pos _).ne', Real.log_mul hθ0.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp] at hpot_le
  have hrew_pot :
      (∑' p : Omega, equil Q (θ * Real.exp stLim.1) (θ * Real.exp stLim.2) p.1) -
        ρ * (-(ε / (2 * (ρ + σ))) + stLim.1) - σ * (-(ε / (2 * (ρ + σ))) + stLim.2) =
      (∑' p : Omega, equil Q (θ * Real.exp stLim.1) (θ * Real.exp stLim.2) p.1) -
        ρ * stLim.1 - σ * stLim.2 + -(ρ + σ) * Real.log θ := by rw [hlogθ]; ring
  rw [hrew_pot, hprod_θ] at hpot_le
  have hΦ : Φstar = (∑' p : Omega, equil Q z w p.1) - ρ * Real.log z - σ * Real.log w := rfl
  linarith

/-! ### Minimizing Sequences (`steadyStateMinimising`) -/

/-- Non-emptiness of the prescribed-mass fiber $X^+_{\rho,\sigma}$ for $\rho, \sigma > 0$. -/
theorem inXPlusMass_nonempty {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    {c : ℕ × ℕ → ℝ | InXPlusMass ρ σ c}.Nonempty := by
  let c : ℕ × ℕ → ℝ := fun p ↦ if p = (1, 0) then ρ else if p = (0, 1) then σ else 0
  have hsupp_fst : ∀ p : Omega, p ≠ ⟨(1, 0), one_zero_mem_Omega⟩ → (p.1.1 : ℝ) * c p.1 = 0 := by
    intro p hp
    have hp10 : p.1 ≠ (1, 0) := fun h ↦ hp (Subtype.ext h)
    dsimp [c]; split_ifs with h1 h2
    · exact absurd h1 hp10
    · rw [h2]; simp
    · simp
  have hsupp_snd : ∀ p : Omega, p ≠ ⟨(0, 1), zero_one_mem_Omega⟩ → (p.1.2 : ℝ) * c p.1 = 0 := by
    intro p hp
    have hp01 : p.1 ≠ (0, 1) := fun h ↦ hp (Subtype.ext h)
    dsimp [c]; split_ifs with h1
    · rw [h1]; simp
    · simp
  refine ⟨c, ?_⟩
  change InXPlusMass ρ σ c
  rw [inXPlusMass_def, inXPlus_def]
  refine ⟨⟨fun p _ ↦ by dsimp [c]; split_ifs <;> positivity,
    summable_of_ne_finset_zero (s := {⟨(1, 0), one_zero_mem_Omega⟩})
      fun p hp ↦ hsupp_fst p (by simpa using hp),
    summable_of_ne_finset_zero (s := {⟨(0, 1), zero_one_mem_Omega⟩})
      fun p hp ↦ hsupp_snd p (by simpa using hp)⟩, ?_, ?_⟩
  · rw [typeIMass_def, tsum_eq_single ⟨(1, 0), one_zero_mem_Omega⟩ hsupp_fst]
    simp [c]
  · rw [typeIIMass_def, tsum_eq_single ⟨(0, 1), zero_one_mem_Omega⟩ hsupp_snd]
    simp [c]

/-- Vanishing infimum of the relative entropy $H[\cdot \mid \bar{c}^{z,w}]$ on the prescribed-mass
fiber $X^+_{\rho,\sigma}$ when $(z, w)$ satisfies `IsSteadyStateLimit Q ρ σ z w`. -/
theorem sInf_relEntropy_eq_zero {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) {ρ σ z w : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hLim : IsSteadyStateLimit Q ρ σ z w) :
    sInf ((fun c ↦ relEntropy c (equil Q z w)) '' {c | InXPlusMass ρ σ c}) = 0 := by
  have hQpos := (hasRootBounds_def.mp hQ).1
  obtain ⟨hz, hw, hzw, _⟩ := isSteadyStateLimit_def.mp hLim
  have hne : ((fun c ↦ relEntropy c (equil Q z w)) '' {c | InXPlusMass ρ σ c}).Nonempty :=
    (inXPlusMass_nonempty hρ hσ).image _
  have hnn : ∀ y ∈ (fun c ↦ relEntropy c (equil Q z w)) '' {c | InXPlusMass ρ σ c}, 0 ≤ y := by
    rintro y ⟨c, _, rfl⟩
    exact relEntropy_nonneg c fun p hp ↦ (mem_regionOfExistence_iff.mp hzw).2.2.nonneg hp
  refine le_antisymm ?_ (le_csInf hne hnn)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨M, hM1, η, hη, hM_bound⟩ := steadyState_pot_le_liminf_omegaLe hQ hρ hσ hLim hε
  let Γ := omegaLe M
  have h10 : (1, 0) ∈ Γ := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
  have h01 : (0, 1) ∈ Γ := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
  have hQΓ : ∀ p ∈ Γ, 0 < Q p := fun p hp ↦ hQpos p (mem_Omega_of_mem_omegaLe hp)
  obtain ⟨hzΓ, hwΓ, hm1, hm2⟩ := equilOn_spec h10 h01 hQΓ hρ hσ
  let d : ℕ × ℕ → ℝ := fun p ↦ if p ∈ Γ then equilOn Q Γ ρ σ p else 0
  have hd_mem : InXPlusMass ρ σ d := by
    rw [inXPlusMass_def, inXPlus_def]
    have hnn_d : ∀ p ∈ Omega, 0 ≤ d p := fun p _ ↦ by
      dsimp [d]; split_ifs with hp
      · rw [equilOn_def, equil_apply]; positivity [hQΓ p hp]
      · exact le_rfl
    have hzero_out : ∀ p : Omega, p ∉ omegaSubFinset M → d p.1 = 0 := fun p hp ↦ by
      have hp' : p.1 ∉ Γ := fun h ↦ hp (mem_omegaSubFinset_iff.mpr (mem_omegaLe_iff.mp h).2)
      simp [d, hp']
    refine ⟨⟨hnn_d,
      summable_of_ne_finset_zero (s := omegaSubFinset M) fun p hp ↦ by simp [hzero_out p hp],
      summable_of_ne_finset_zero (s := omegaSubFinset M) fun p hp ↦ by simp [hzero_out p hp]⟩,
      ?_, ?_⟩
    · rw [typeIMass_def, tsum_eq_sum (s := omegaSubFinset M) fun p hp ↦ by simp [hzero_out p hp],
        sum_omegaSubFinset M (fun q ↦ (q.1 : ℝ) * d q)]
      refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans hm1
      have hpΓ : p ∈ Γ := hp
      simp [d, hpΓ]
    · rw [typeIIMass_def, tsum_eq_sum (s := omegaSubFinset M) fun p hp ↦ by simp [hzero_out p hp],
        sum_omegaSubFinset M (fun q ↦ (q.2 : ℝ) * d q)]
      refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans hm2
      have hpΓ : p ∈ Γ := hp
      simp [d, hpΓ]
  have hV_d : freeEnergy Q d =
      ρ * Real.log (equilOnParams Q Γ ρ σ).1 + σ * Real.log (equilOnParams Q Γ ρ σ).2 -
        ∑ p ∈ Γ, equilOn Q Γ ρ σ p := by
    rw [freeEnergy_def, tsum_eq_sum (s := omegaSubFinset M) fun p hp ↦ by
      have hp' : p.1 ∉ Γ := fun h ↦ hp (mem_omegaSubFinset_iff.mpr (mem_omegaLe_iff.mp h).2)
      simp [d, hp'], sum_omegaSubFinset M (fun q ↦ d q * (Real.log (d q / Q q) - 1))]
    have hrew : ∀ p ∈ Γ, d p * (Real.log (d p / Q p) - 1) =
        Real.log (equilOnParams Q Γ ρ σ).1 * ((p.1 : ℝ) * equilOn Q Γ ρ σ p) +
          Real.log (equilOnParams Q Γ ρ σ).2 * ((p.2 : ℝ) * equilOn Q Γ ρ σ p) -
          equilOn Q Γ ρ σ p := fun p hp ↦ by
      have hd_eq : d p = equilOn Q Γ ρ σ p := by simp [d, hp]
      rw [hd_eq, equilOn_def, equil_apply]
      have hdiv : (equilOnParams Q Γ ρ σ).1 ^ p.1 * (equilOnParams Q Γ ρ σ).2 ^ p.2 * Q p / Q p =
          (equilOnParams Q Γ ρ σ).1 ^ p.1 * (equilOnParams Q Γ ρ σ).2 ^ p.2 :=
        mul_div_cancel_right₀ _ (hQΓ p hp).ne'
      rw [hdiv, Real.log_mul (pow_pos hzΓ _).ne' (pow_pos hwΓ _).ne', Real.log_pow, Real.log_pow]
      ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hm1, hm2]; ring
  have hH_d : relEntropy d (equil Q z w) ≤ ε := by
    rw [relEntropy_equil_eq hQ hd_mem.1 hz hw hzw, hd_mem.2.1, hd_mem.2.2, hV_d]
    have hpot := hM_bound ρ σ (by simp [hη.le]) (by simp [hη.le])
      (Real.log (equilOnParams Q Γ ρ σ).1) (Real.log (equilOnParams Q Γ ρ σ).2)
    have hsum_eq : ∑ p ∈ Γ, Q p * Real.exp ((p.1 : ℝ) * Real.log (equilOnParams Q Γ ρ σ).1 +
        (p.2 : ℝ) * Real.log (equilOnParams Q Γ ρ σ).2) = ∑ p ∈ Γ, equilOn Q Γ ρ σ p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [equilOn_def, ← equil_exp_apply, Real.exp_log hzΓ, Real.exp_log hwΓ]
    have hpot' : (∑' p : Omega, equil Q z w p.1) - ρ * Real.log z - σ * Real.log w - ε ≤
        (∑ p ∈ Γ, equilOn Q Γ ρ σ p) - ρ * Real.log (equilOnParams Q Γ ρ σ).1 -
          σ * Real.log (equilOnParams Q Γ ρ σ).2 := by
      simpa [finPot, Γ, hsum_eq] using hpot
    linarith
  exact (csInf_le ⟨0, hnn⟩ ⟨d, hd_mem, rfl⟩).trans hH_d

/-- Elementary Pinsker-type bound $|x - 1|^2 \le 2 (x + 1) \Psi(x)$ for $x \ge 0$. -/
private lemma abs_sub_one_le_of_psi {x : ℝ} (hx : 0 ≤ x) :
    |x - 1| ^ 2 ≤ 2 * (x + 1) * psi x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [psi_of_pos hx_pos]
    by_cases hx1 : x ≤ 1
    · let h : ℝ → ℝ := fun t ↦ t * Real.log t + 1 - t - (t - 1) ^ 2 / 2
      have hh_anti : AntitoneOn h (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · have hc : Continuous (fun t : ℝ ↦ t * Real.log t + 1 - t - (t - 1) ^ 2 / 2) :=
            ((Real.continuous_mul_log.add continuous_const).sub continuous_id).sub
              (((continuous_id.sub continuous_const).pow 2).div_const 2)
          exact hc.continuousOn
        · intro t ht
          have ht0 : t ≠ 0 := (Set.mem_Ioo.mp (by simpa [interior_Ioc] using ht)).1.ne'
          exact ((((Real.hasDerivAt_mul_log ht0).add_const 1).sub (hasDerivAt_id t)).sub
            ((((hasDerivAt_id t).sub_const 1).pow 2).div_const 2)).differentiableAt
            |>.differentiableWithinAt
        · intro t ht
          have htpos : 0 < t := (Set.mem_Ioo.mp (by simpa [interior_Ioc] using ht)).1
          have hd : HasDerivAt h (Real.log t - (t - 1)) t := by
            have h1 := (((Real.hasDerivAt_mul_log htpos.ne').add_const 1).sub (hasDerivAt_id t)).sub
              ((((hasDerivAt_id t).sub_const 1).pow 2).div_const 2)
            exact h1.congr_deriv (by simp [id])
          rw [hd.deriv]; linarith [Real.log_le_sub_one_of_pos htpos]
      have hge : h 1 ≤ h x := hh_anti ⟨hx_pos, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
      have h1_val : h 1 = 0 := by simp [h]
      rw [h1_val] at hge
      have hpsi_ge : (x - 1) ^ 2 / 2 ≤ x * Real.log x + 1 - x := by dsimp [h] at hge; linarith
      rw [sq_abs]; nlinarith [psi_nonneg x, psi_of_pos hx_pos]
    · push Not at hx1
      -- On [1, ∞), g(t) = log t - 2(t - 1)/(t + 1) has g'(t) = (t - 1)^2 / (t (t + 1)^2) ≥ 0
      let g : ℝ → ℝ := fun t ↦ Real.log t - 2 * (t - 1) / (t + 1)
      have hg_mono : MonotoneOn g (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · refine ContinuousOn.sub (Real.continuousOn_log.mono fun t ht ↦
              (lt_of_lt_of_le zero_lt_one ht).ne') ?_
          exact ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).div
            (continuous_id.add continuous_const).continuousOn fun t ht ↦ by
              have : (1 : ℝ) ≤ t := ht; linarith
        · intro t ht
          have ht1 : 1 < t := by simpa [interior_Ici] using ht
          have htp : t + 1 ≠ 0 := by linarith
          exact ((Real.hasDerivAt_log (by linarith)).sub
            ((((hasDerivAt_id t).sub_const 1).const_mul 2).div
              ((hasDerivAt_id t).add_const 1) htp)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht1 : 1 < t := by simpa [interior_Ici] using ht
          have htp : 0 < t + 1 := by linarith
          have ht0 : 0 < t := by linarith
          have hd : HasDerivAt g ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
            have h1 := (Real.hasDerivAt_log ht0.ne').sub
              ((((hasDerivAt_id t).sub_const 1).const_mul 2).div
                ((hasDerivAt_id t).add_const 1) htp.ne')
            refine h1.congr_deriv ?_; simp only [id]; field_simp [ht0.ne', htp.ne']; ring
          rw [hd.deriv]; positivity
      have hge : g 1 ≤ g x := hg_mono le_rfl hx1.le hx1.le
      have h1_val : g 1 = 0 := by simp [g]
      rw [h1_val] at hge
      have hlog_ge : 2 * (x - 1) / (x + 1) ≤ Real.log x := by dsimp [g] at hge; linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hx_pos.le
      have hmul2 := mul_le_mul_of_nonneg_right
        (show x * (2 * (x - 1) / (x + 1)) + 1 - x ≤ x * Real.log x + 1 - x by linarith)
        (show 0 ≤ x + 1 by linarith)
      have hid : (x * (2 * (x - 1) / (x + 1)) + 1 - x) * (x + 1) = (x - 1) ^ 2 := by
        field_simp [show x + 1 ≠ 0 by linarith]; ring
      rw [hid] at hmul2
      rw [sq_abs]
      have hpsi_nn : 0 ≤ x * Real.log x + 1 - x := by
        have := psi_nonneg x; rwa [psi_of_pos hx_pos] at this
      nlinarith

private lemma abs_sub_le_of_mul_psi {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d) :
    |c - d| ^ 2 ≤ 2 * (c + d) * (d * psi (c / d)) := by
  have h1 := abs_sub_one_le_of_psi (div_nonneg hc hd.le)
  have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hd.le 2)
  have hL : d ^ 2 * |c / d - 1| ^ 2 = |c - d| ^ 2 := by
    rw [sq_abs, sq_abs]; field_simp [hd.ne']
  have hR : d ^ 2 * (2 * (c / d + 1) * psi (c / d)) = 2 * (c + d) * (d * psi (c / d)) := by
    field_simp [hd.ne']
  linarith

/-- Characterization of minimizing sequences of $H[\cdot \mid \bar{c}^{z,w}]$ on
$X^+_{\rho,\sigma}$: vanishing infimum, pointwise convergence on $\Omega$, and weighted $\ell^1$
convergence on every subcritical region $\Gamma_{M,\delta}$. -/
theorem steadyStateMinimising {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) {ρ σ z w : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hLim : IsSteadyStateLimit Q ρ σ z w) :
    sInf ((fun c ↦ relEntropy c (equil Q z w)) '' {c | InXPlusMass ρ σ c}) = 0 ∧
    ∀ cSeq : ℕ → ℕ × ℕ → ℝ, (∀ n, InXPlusMass ρ σ (cSeq n)) →
      Tendsto (fun n ↦ relEntropy (cSeq n) (equil Q z w)) atTop (nhds 0) →
      (∀ p ∈ Omega, Tendsto (fun n ↦ cSeq n p) atTop (nhds (equil Q z w p))) ∧
      ∀ (M : ℕ) {δ : ℝ}, 0 < δ →
        let Γ := {p : ℕ × ℕ | p ∈ Omega ∧
          (p.1 + p.2 ≤ M ∨ Real.log (equil Q z w p) / ((p.1 + p.2 : ℕ) : ℝ) ≤ -δ)}
        Tendsto (fun n ↦ ∑' p : Γ, ((p.1.1 + p.1.2 : ℕ) : ℝ) *
          |cSeq n p.1 - equil Q z w p.1|) atTop (nhds 0) := by
  have hQpos := (hasRootBounds_def.mp hQ).1
  obtain ⟨hz, hw, hzw, _⟩ := isSteadyStateLimit_def.mp hLim
  have heq := (mem_regionOfExistence_iff.mp hzw).2.2
  have hd_pos : ∀ p ∈ Omega, 0 < equil Q z w p := fun p hp ↦ by
    rw [equil_apply]; exact mul_pos (mul_pos (pow_pos hz _) (pow_pos hw _)) (hQpos p hp)
  refine ⟨sInf_relEntropy_eq_zero hQ hρ hσ hLim, fun cSeq hcSeq hH ↦ ?_⟩
  have hpt : ∀ p ∈ Omega, Tendsto (fun n ↦ cSeq n p) atTop (nhds (equil Q z w p)) := by
    intro p hp
    have hH_p : ∀ n, equil Q z w p * psi (cSeq n p / equil Q z w p) ≤
        relEntropy (cSeq n) (equil Q z w) := fun n ↦ by
      rw [relEntropy_def]
      exact (summable_relEntropy_equil hQ (hcSeq n).1 hz hw hzw).le_tsum ⟨p, hp⟩
        fun q _ ↦ mul_nonneg (heq.nonneg q.2) (psi_nonneg _)
    have hcn_le : ∀ n, cSeq n p ≤ ρ + σ := fun n ↦ by
      have h1 := weighted_le_bdNorm (hcSeq n).1 hp
      rw [bdNorm_eq_add_masses (hcSeq n).1, (hcSeq n).2.1, (hcSeq n).2.2] at h1
      have hn1 : (1 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast hp
      nlinarith [(hcSeq n).1.nonneg hp]
    rw [Metric.tendsto_atTop]; intro ε hε
    let C := 2 * (ρ + σ + equil Q z w p)
    have hC : 0 < C := by
      have hd := hd_pos p hp
      change 0 < 2 * (ρ + σ + equil Q z w p); linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hH (ε ^ 2 / C) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hHn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (relEntropy_nonneg _ fun q hq ↦ heq.nonneg hq)] at hHn
    have hsq := abs_sub_le_of_mul_psi ((hcSeq n).1.nonneg hp) (hd_pos p hp)
    have hsq_lt : |cSeq n p - equil Q z w p| ^ 2 < ε ^ 2 := by
      have h1 : 2 * (cSeq n p + equil Q z w p) * (equil Q z w p * psi (cSeq n p / equil Q z w p)) ≤
          C * relEntropy (cSeq n) (equil Q z w) := by
        refine mul_le_mul (by dsimp [C]; linarith [hcn_le n]) (hH_p n)
          (mul_nonneg (heq.nonneg hp) (psi_nonneg _)) hC.le
      have h2 := mul_lt_mul_of_pos_left hHn hC
      rw [mul_div_cancel₀ _ hC.ne'] at h2; linarith
    rw [Real.dist_eq]
    nlinarith [abs_nonneg (cSeq n p - equil Q z w p)]
  refine ⟨hpt, fun M δ hδ ↦ ?_⟩
  intro Γ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let g_rad : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.exp (-(δ / 2) * (k : ℝ))
  have hg_sum : Summable (fun p : Omega ↦ g_rad (p.1.1 + p.1.2)) := by
    refine summable_omega_of_radial (fun k _ ↦ by dsimp [g_rad]; positivity) ?_
    let r := Real.exp (-(δ / 2))
    have hr_norm : ‖r‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
    have hgeom := (summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm).mul_left 2
    refine Summable.of_nonneg_of_le (fun k ↦ by dsimp [g_rad]; positivity) (fun k ↦ ?_) hgeom
    dsimp [g_rad]
    have hexp_pow : Real.exp (-(δ / 2) * (k : ℝ)) = r ^ k := by
      dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_pow]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hle : ((k + 1 : ℕ) : ℝ) * (k : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by push_cast; nlinarith
      calc ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * r ^ k)
          = (((k + 1 : ℕ) : ℝ) * (k : ℝ)) * r ^ k := by ring
        _ ≤ (2 * (k : ℝ) ^ 2) * r ^ k :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg (Real.exp_pos _).le _)
        _ = 2 * ((k : ℝ) ^ 2 * r ^ k) := by ring
  have htail_sum : Summable (fun p : Omega ↦
      g_rad (p.1.1 + p.1.2) + ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1) :=
    hg_sum.add heq.summable_weighted
  have htail_zero : Tendsto (fun K : ℕ ↦
      ∑' p : {p : Omega // p ∉ (omegaSubFinset K : Set Omega)},
        (g_rad (p.1.1.1 + p.1.1.2) + ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * equil Q z w p.1.1))
      atTop (nhds 0) := by
    have hfin : Tendsto (fun K : ℕ ↦ ∑ p ∈ omegaSubFinset K,
        (g_rad (p.1.1 + p.1.2) + ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1))
        atTop (nhds (∑' p : Omega,
          (g_rad (p.1.1 + p.1.2) + ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1))) :=
      htail_sum.hasSum.comp <| tendsto_atTop_finset_of_monotone
        (fun _ _ hAB _ hp ↦ mem_omegaSubFinset_iff.mpr ((mem_omegaSubFinset_iff.mp hp).trans hAB))
        (fun p ↦ ⟨p.1.1 + p.1.2, mem_omegaSubFinset_iff.mpr le_rfl⟩)
    have heq_f : (fun K : ℕ ↦ ∑' p : {p : Omega // p ∉ (omegaSubFinset K : Set Omega)},
        (g_rad (p.1.1.1 + p.1.1.2) + ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * equil Q z w p.1.1)) =
        fun K : ℕ ↦ (∑' p : Omega,
          (g_rad (p.1.1 + p.1.2) + ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1)) -
          ∑ p ∈ omegaSubFinset K,
            (g_rad (p.1.1 + p.1.2) + ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1) := by
      ext K; exact eq_sub_of_add_eq' (htail_sum.sum_add_tsum_compl (s := omegaSubFinset K))
    rw [heq_f, ← sub_self _]
    exact tendsto_const_nhds.sub hfin
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp htail_zero (ε / 3) (by positivity)
  let K := max M (max K₁ (Nat.ceil (4 / δ)))
  have hK_tail : ∑' p : {p : Omega // p ∉ (omegaSubFinset K : Set Omega)},
      (g_rad (p.1.1.1 + p.1.1.2) + ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * equil Q z w p.1.1) < ε / 3 := by
    have hm := hK₁ K (le_trans (le_max_left _ _) (le_max_right _ _))
    have hnn_t : 0 ≤ ∑' p : {p : Omega // p ∉ (omegaSubFinset K : Set Omega)},
        (g_rad (p.1.1.1 + p.1.1.2) + ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * equil Q z w p.1.1) :=
      tsum_nonneg fun p ↦ add_nonneg (by dsimp [g_rad]; positivity)
        (mul_nonneg (Nat.cast_nonneg _) (heq.nonneg p.1.2))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn_t] at hm
  have hhead_conv : Tendsto (fun n ↦ ∑ p ∈ omegaLe K,
      ((p.1 + p.2 : ℕ) : ℝ) * |cSeq n p - equil Q z w p|) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ p ∈ omegaLe K,
        ((p.1 + p.2 : ℕ) : ℝ) * |equil Q z w p - equil Q z w p| := by simp
    rw [h0]
    have hsum_t : ∀ s : Finset (ℕ × ℕ), (∀ p ∈ s, p ∈ Omega) →
        Tendsto (fun n ↦ ∑ p ∈ s, ((p.1 + p.2 : ℕ) : ℝ) * |cSeq n p - equil Q z w p|)
          atTop (nhds (∑ p ∈ s, ((p.1 + p.2 : ℕ) : ℝ) * |equil Q z w p - equil Q z w p|)) := by
      intro s hs; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have ha_om := hs a (Finset.mem_insert_self a s)
        exact (tendsto_const_nhds.mul ((hpt a ha_om).sub tendsto_const_nhds).abs).add
          (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
    exact hsum_t (omegaLe K) fun p hp ↦ mem_Omega_of_mem_omegaLe hp
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhead_conv (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hH (ε * δ / 12) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hsum_Γ : Summable (fun p : Γ ↦ ((p.1.1 + p.1.2 : ℕ) : ℝ) *
      |cSeq n p.1 - equil Q z w p.1|) := by
    let emb : Γ → Omega := fun q ↦ ⟨q.1, q.2.1⟩
    have hinj : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (congrArg (fun x : Omega ↦ x.1) h)
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (fun q ↦ ?_) (((hcSeq n).1.summable_weighted.add heq.summable_weighted).comp_injective hinj)
    have hle : |cSeq n q.1 - equil Q z w q.1| ≤ cSeq n q.1 + equil Q z w q.1 := by
      linarith [abs_sub (cSeq n q.1) (equil Q z w q.1),
        abs_of_nonneg ((hcSeq n).1.nonneg q.2.1), abs_of_nonneg (heq.nonneg q.2.1)]
    simpa [emb, mul_add] using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (q.1.1 + q.1.2))
  have hpoint_tail : ∀ p : Γ, K < p.1.1 + p.1.2 →
      ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq n p.1 - equil Q z w p.1| ≤
      (4 / δ) * (equil Q z w p.1 * psi (cSeq n p.1 / equil Q z w p.1)) +
        (g_rad (p.1.1 + p.1.2) + ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1) := by
    intro p hpK
    have hp_om : p.1 ∈ Omega := p.2.1
    have hM_lt : M < p.1.1 + p.1.2 := lt_of_le_of_lt (le_max_left _ _) hpK
    have hlog_le : Real.log (equil Q z w p.1) / ((p.1.1 + p.1.2 : ℕ) : ℝ) ≤ -δ :=
      p.2.2.resolve_left (by omega)
    have hn_pos : (0 : ℝ) < ((p.1.1 + p.1.2 : ℕ) : ℝ) := by exact_mod_cast hp_om
    have hlog_d : Real.log (equil Q z w p.1) ≤ -δ * ((p.1.1 + p.1.2 : ℕ) : ℝ) :=
      (div_le_iff₀ hn_pos).mp hlog_le
    have hcn_nn : 0 ≤ cSeq n p.1 := (hcSeq n).1.nonneg hp_om
    have hdp : 0 < equil Q z w p.1 := hd_pos p.1 hp_om
    have habs_le : |cSeq n p.1 - equil Q z w p.1| ≤ cSeq n p.1 + equil Q z w p.1 := by
      linarith [abs_sub (cSeq n p.1) (equil Q z w p.1), abs_of_nonneg hcn_nn, abs_of_nonneg hdp.le]
    have hterm_c : ((p.1.1 + p.1.2 : ℕ) : ℝ) * cSeq n p.1 ≤
        (4 / δ) * (equil Q z w p.1 * psi (cSeq n p.1 / equil Q z w p.1)) +
          g_rad (p.1.1 + p.1.2) := by
      by_cases hsmall : cSeq n p.1 ≤ Real.exp (-(δ / 2) * ((p.1.1 + p.1.2 : ℕ) : ℝ))
      · have h1 : ((p.1.1 + p.1.2 : ℕ) : ℝ) * cSeq n p.1 ≤ g_rad (p.1.1 + p.1.2) :=
          mul_le_mul_of_nonneg_left hsmall hn_pos.le
        have h2 : 0 ≤ (4 / δ) * (equil Q z w p.1 * psi (cSeq n p.1 / equil Q z w p.1)) :=
          mul_nonneg (by positivity) (mul_nonneg hdp.le (psi_nonneg _))
        linarith
      · push Not at hsmall
        have hcp_pos : 0 < cSeq n p.1 := (Real.exp_pos _).trans hsmall
        have hlog_c : -(δ / 2) * ((p.1.1 + p.1.2 : ℕ) : ℝ) ≤ Real.log (cSeq n p.1) := by
          rw [← Real.log_exp (-(δ / 2) * ((p.1.1 + p.1.2 : ℕ) : ℝ))]
          exact Real.log_le_log (Real.exp_pos _) hsmall.le
        have hlog_ratio : (δ / 2) * ((p.1.1 + p.1.2 : ℕ) : ℝ) ≤
            Real.log (cSeq n p.1 / equil Q z w p.1) := by
          rw [Real.log_div hcp_pos.ne' hdp.ne']; linarith
        have h4 : 4 / δ ≤ ((p.1.1 + p.1.2 : ℕ) : ℝ) :=
          (Nat.le_ceil (4 / δ)).trans (by
            exact_mod_cast (le_trans (le_max_right K₁ _) (le_max_right M _)).trans hpK.le)
        have h1_le : (1 : ℝ) ≤ (δ / 4) * ((p.1.1 + p.1.2 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ δ / 4 by positivity)
          have hid : (δ / 4) * (4 / δ) = 1 := by field_simp [hδ.ne']
          linarith
        have hpsi_id := mul_psi_div_eq hcn_nn hdp
        have hlower : (δ / 4) * (((p.1.1 + p.1.2 : ℕ) : ℝ) * cSeq n p.1) ≤
            equil Q z w p.1 * psi (cSeq n p.1 / equil Q z w p.1) := by
          have hsub : (δ / 4) * ((p.1.1 + p.1.2 : ℕ) : ℝ) ≤
              Real.log (cSeq n p.1 / equil Q z w p.1) - 1 := by linarith
          have hmul := mul_le_mul_of_nonneg_left hsub hcn_nn
          linarith [hdp]
        have hmul4 := mul_le_mul_of_nonneg_left hlower (show 0 ≤ 4 / δ by positivity)
        have hid : (4 / δ) * ((δ / 4) * (((p.1.1 + p.1.2 : ℕ) : ℝ) * cSeq n p.1)) =
            ((p.1.1 + p.1.2 : ℕ) : ℝ) * cSeq n p.1 := by field_simp [hδ.ne']
        have hg_nn : 0 ≤ g_rad (p.1.1 + p.1.2) := by dsimp [g_rad]; positivity
        linarith
    have hmul_abs := mul_le_mul_of_nonneg_left habs_le hn_pos.le
    linarith
  have htsum_Γ_le : ∑' p : Γ, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq n p.1 - equil Q z w p.1| ≤
      (∑ p ∈ omegaLe K, ((p.1 + p.2 : ℕ) : ℝ) * |cSeq n p - equil Q z w p|) +
      (4 / δ) * relEntropy (cSeq n) (equil Q z w) +
      ∑' p : {p : Omega // p ∉ (omegaSubFinset K : Set Omega)},
        (g_rad (p.1.1.1 + p.1.1.2) + ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * equil Q z w p.1.1) := by
    refine le_of_tendsto hsum_Γ.hasSum (eventually_atTop.mpr ⟨∅, fun S _ ↦ ?_⟩)
    classical
    let S_le := S.filter (fun p : Γ ↦ p.1.1 + p.1.2 ≤ K)
    let S_gt := S.filter (fun p : Γ ↦ ¬ (p.1.1 + p.1.2 ≤ K))
    have hsplit : ∑ p ∈ S, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq n p.1 - equil Q z w p.1| =
        (∑ p ∈ S_le, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq n p.1 - equil Q z w p.1|) +
        ∑ p ∈ S_gt, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq n p.1 - equil Q z w p.1| :=
      (Finset.sum_filter_add_sum_filter_not S _ _).symm
    have hle_part : ∑ p ∈ S_le, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq n p.1 - equil Q z w p.1| ≤
        ∑ p ∈ omegaLe K, ((p.1 + p.2 : ℕ) : ℝ) * |cSeq n p - equil Q z w p| := by
      let emb : Γ ↪ ℕ × ℕ := ⟨Subtype.val, Subtype.val_injective⟩
      have hmap_eq : ∑ p ∈ S_le, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq n p.1 - equil Q z w p.1| =
          ∑ p ∈ S_le.map emb, ((p.1 + p.2 : ℕ) : ℝ) * |cSeq n p - equil Q z w p| := by
        rw [Finset.sum_map]; rfl
      rw [hmap_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      intro q hq
      rw [Finset.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact mem_omegaLe_iff.mpr ⟨p.2.1, (Finset.mem_filter.mp hp).2⟩
    have hgt_part : ∑ p ∈ S_gt, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq n p.1 - equil Q z w p.1| ≤
        (4 / δ) * relEntropy (cSeq n) (equil Q z w) +
        ∑' p : {p : Omega // p ∉ (omegaSubFinset K : Set Omega)},
          (g_rad (p.1.1.1 + p.1.1.2) + ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * equil Q z w p.1.1) := by
      have h1 : ∑ p ∈ S_gt, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq n p.1 - equil Q z w p.1| ≤
          (4 / δ) * (∑ p ∈ S_gt, equil Q z w p.1 * psi (cSeq n p.1 / equil Q z w p.1)) +
          ∑ p ∈ S_gt, (g_rad (p.1.1 + p.1.2) + ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun p hp ↦
          hpoint_tail p (by have := (Finset.mem_filter.mp hp).2; omega)
      have hH_le : ∑ p ∈ S_gt, equil Q z w p.1 * psi (cSeq n p.1 / equil Q z w p.1) ≤
          relEntropy (cSeq n) (equil Q z w) := by
        let emb : Γ ↪ Omega := ⟨fun p ↦ ⟨p.1, p.2.1⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun x : Omega ↦ x.1) h)⟩
        have hmap_eq : ∑ p ∈ S_gt, equil Q z w p.1 * psi (cSeq n p.1 / equil Q z w p.1) =
            ∑ p ∈ S_gt.map emb, equil Q z w p.1 * psi (cSeq n p.1 / equil Q z w p.1) := by
          rw [Finset.sum_map]; rfl
        rw [relEntropy_def, hmap_eq]
        exact (summable_relEntropy_equil hQ (hcSeq n).1 hz hw hzw).sum_le_tsum _
          fun q _ ↦ mul_nonneg (heq.nonneg q.2) (psi_nonneg _)
      have hT_le : ∑ p ∈ S_gt,
            (g_rad (p.1.1 + p.1.2) + ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1) ≤
          ∑' p : {p : Omega // p ∉ (omegaSubFinset K : Set Omega)},
            (g_rad (p.1.1.1 + p.1.1.2) + ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * equil Q z w p.1.1) := by
        let S_compl : Finset {p : Omega // p ∉ (omegaSubFinset K : Set Omega)} :=
          S_gt.attach.map ⟨fun p ↦ ⟨⟨p.1.1, p.1.2.1⟩, by
            simp only [Finset.mem_coe, mem_omegaSubFinset_iff]
            exact (Finset.mem_filter.mp p.2).2⟩,
            fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))⟩
        have hsum_eq : ∑ p ∈ S_gt,
            (g_rad (p.1.1 + p.1.2) + ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1) =
            ∑ q ∈ S_compl,
              (g_rad (q.1.1.1 + q.1.1.2) + ((q.1.1.1 + q.1.1.2 : ℕ) : ℝ) * equil Q z w q.1.1) := by
          simp only [S_compl, Finset.sum_map]
          exact (Finset.sum_attach S_gt _).symm
        rw [hsum_eq]
        exact (htail_sum.comp_injective Subtype.val_injective).sum_le_tsum S_compl
          fun q _ ↦ add_nonneg (by dsimp [g_rad]; positivity)
            (mul_nonneg (Nat.cast_nonneg _) (heq.nonneg q.1.2))
      have hmul_H := mul_le_mul_of_nonneg_left hH_le (show 0 ≤ 4 / δ by positivity)
      linarith
    linarith
  have hhead_lt := hN₁ n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))] at hhead_lt
  have hH_lt := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (relEntropy_nonneg _ fun q hq ↦ heq.nonneg hq)] at hH_lt
  have h4H : (4 / δ) * relEntropy (cSeq n) (equil Q z w) < ε / 3 := by
    have := mul_lt_mul_of_pos_left hH_lt (show 0 < 4 / δ by positivity)
    have hid : (4 / δ) * (ε * δ / 12) = ε / 3 := by field_simp [hδ.ne']; ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))]
  linarith

/-! ### Relative-Entropy Semicontinuity (`relativeEntropySemicontinuity`) -/

/-- Subcritical truncation set
$\Gamma(Q, c, M, N, \delta_1) = \{(r, s) \in \Omega \mid r + s \le M \text{ or } (r + s \le N
\text{ and } \ln(\bar{c}_{r,s}^{1/(r+s)}) < -\delta_1)\}$. -/
@[expose]
noncomputable def semicontGamma (Q c : ℕ × ℕ → ℝ) (M N : ℕ) (δ₁ : ℝ) : Finset (ℕ × ℕ) :=
  @Finset.filter _ (fun p ↦ p.1 + p.2 ≤ M ∨
    (p.1 + p.2 ≤ N ∧ Real.log (cbar Q c p ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))) < -δ₁))
    (Classical.decPred _) (omegaLe (max M N))

lemma semicontGamma_def (Q c : ℕ × ℕ → ℝ) (M N : ℕ) (δ₁ : ℝ) :
    semicontGamma Q c M N δ₁ =
      @Finset.filter _ (fun p ↦ p.1 + p.2 ≤ M ∨
        (p.1 + p.2 ≤ N ∧ Real.log (cbar Q c p ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))) < -δ₁))
        (Classical.decPred _) (omegaLe (max M N)) := rfl

@[simp, grind =]
lemma mem_semicontGamma_iff {Q c : ℕ × ℕ → ℝ} {M N : ℕ} {δ₁ : ℝ} {p : ℕ × ℕ} :
    p ∈ semicontGamma Q c M N δ₁ ↔ p ∈ Omega ∧ (p.1 + p.2 ≤ M ∨
      (p.1 + p.2 ≤ N ∧ Real.log (cbar Q c p ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))) < -δ₁)) := by
  rw [semicontGamma_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_omegaLe_iff,
    mem_Omega_iff]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    rcases h2 with hle | ⟨hle, _⟩
    · exact hle.trans (le_max_left M N)
    · exact hle.trans (le_max_right M N)

private lemma semicont_rem_bound {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) {ρ σ ε Cq δ₁ δ₂ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hε : 0 < ε) (hCq0 : 0 ≤ Cq)
    (hQlog : ∀ p ∈ Omega, |Real.log (Q p)| ≤ Cq * ((p.1 + p.2 : ℕ) : ℝ))
    {M N : ℕ} (hM_ceil : Nat.ceil (ρ + σ) ≤ M) (hδ₁_eq : δ₁ = ε / (3 * (ρ + σ)))
    {Ctail : ℝ} (hCtail_eq : Ctail = max (ρ + σ) 6 + Cq + 1 + max |Real.log ρ| |Real.log σ|)
    (hδ₂_le : δ₂ ≤ ε / (3 * Ctail))
    {c : ℕ × ℕ → ℝ} (hc : InXPlusMass ρ σ c) (hc1 : 0 < c (1, 0)) (hc2 : 0 < c (0, 1))
    (htail : tailMass (N + 1) c ≤ δ₂)
    (hρN_le : typeIMassTrunc N c ≤ ρ) (hσN_le : typeIIMassTrunc N c ≤ σ) :
    let Γ := semicontGamma Q c M N δ₁;
    let Γsub : Finset Omega := Γ.attach.map
      ⟨fun p : {x // x ∈ Γ} ↦ ⟨p.1, (mem_semicontGamma_iff.mp p.2).1⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun x : Omega ↦ x.1) h)⟩;
    -(2 * ε / 3) ≤
      (typeIMassTrunc N c - ∑ p ∈ Γ, (p.1 : ℝ) * c p) * Real.log (c (1, 0)) +
      (typeIIMassTrunc N c - ∑ p ∈ Γ, (p.2 : ℝ) * c p) * Real.log (c (0, 1)) -
      (∑' p : {p : Omega // p ∉ (Γsub : Set Omega)},
        c p.1.1 * (Real.log (c p.1.1 / Q p.1.1) - 1)) := by
  intro Γ Γsub
  have hQpos := (hasRootBounds_def.mp hQ).1
  have hδ₁ : 0 < δ₁ := by rw [hδ₁_eq]; positivity
  have hCtail : 0 < Ctail := by
    have h1 : (6 : ℝ) ≤ max (ρ + σ) 6 := le_max_right _ _
    have h2 : (0 : ℝ) ≤ max |Real.log ρ| |Real.log σ| := le_max_of_le_left (abs_nonneg _)
    linarith
  have hcb_pos : ∀ p ∈ Omega, 0 < cbar Q c p := fun p hp ↦ by
    rw [cbar_apply]; exact mul_pos (mul_pos (pow_pos hc1 _) (pow_pos hc2 _)) (hQpos p hp)
  let A := omegaLe N \ Γ
  let B := Γ \ omegaLe N
  have hA_eq : omegaLe N \ (omegaLe N ∩ Γ) = A := by ext p; simp [A]
  have hB_eq : Γ \ (omegaLe N ∩ Γ) = B := by ext p; simp [B]
  have hmass1_diff : typeIMassTrunc N c - ∑ p ∈ Γ, (p.1 : ℝ) * c p =
      (∑ p ∈ A, (p.1 : ℝ) * c p) - ∑ p ∈ B, (p.1 : ℝ) * c p := by
    rw [typeIMassTrunc_def]
    have h1 := Finset.sum_sdiff (s₁ := omegaLe N ∩ Γ) (s₂ := omegaLe N) Finset.inter_subset_left
      (f := fun p ↦ (p.1 : ℝ) * c p)
    have h2 := Finset.sum_sdiff (s₁ := omegaLe N ∩ Γ) (s₂ := Γ) Finset.inter_subset_right
      (f := fun p ↦ (p.1 : ℝ) * c p)
    rw [hA_eq] at h1; rw [hB_eq] at h2; linarith
  have hmass2_diff : typeIIMassTrunc N c - ∑ p ∈ Γ, (p.2 : ℝ) * c p =
      (∑ p ∈ A, (p.2 : ℝ) * c p) - ∑ p ∈ B, (p.2 : ℝ) * c p := by
    rw [typeIIMassTrunc_def]
    have h1 := Finset.sum_sdiff (s₁ := omegaLe N ∩ Γ) (s₂ := omegaLe N) Finset.inter_subset_left
      (f := fun p ↦ (p.2 : ℝ) * c p)
    have h2 := Finset.sum_sdiff (s₁ := omegaLe N ∩ Γ) (s₂ := Γ) Finset.inter_subset_right
      (f := fun p ↦ (p.2 : ℝ) * c p)
    rw [hA_eq] at h1; rw [hB_eq] at h2; linarith
  let Asub : Finset {p : Omega // p ∉ (Γsub : Set Omega)} :=
    A.attach.map ⟨fun p ↦ ⟨⟨p.1, mem_Omega_of_mem_omegaLe (Finset.mem_sdiff.mp p.2).1⟩, by
      intro hmem; rw [Finset.mem_coe, Finset.mem_map] at hmem
      obtain ⟨q, _, hq⟩ := hmem
      have hval : q.1 = p.1 := congrArg Subtype.val hq
      exact (Finset.mem_sdiff.mp p.2).2 (hval ▸ q.2)⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h)⟩
  have hsum_compl : Summable (fun p : {p : Omega // p ∉ (Γsub : Set Omega)} ↦
      c p.1.1 * (Real.log (c p.1.1 / Q p.1.1) - 1)) :=
    (summable_freeEnergy_term hQ hc.1).comp_injective Subtype.val_injective
  have hsplit_compl := hsum_compl.sum_add_tsum_compl (s := Asub)
  have hA_sum_eq : ∑ p ∈ Asub, c p.1.1 * (Real.log (c p.1.1 / Q p.1.1) - 1) =
      ∑ p ∈ A, c p * (Real.log (c p / Q p) - 1) := by
    simp only [Asub, Finset.sum_map]
    exact Finset.sum_attach A (fun p ↦ c p * (Real.log (c p / Q p) - 1))
  have hA_bound : -(ε / 3) ≤
      (∑ p ∈ A, (p.1 : ℝ) * c p) * Real.log (c (1, 0)) +
      (∑ p ∈ A, (p.2 : ℝ) * c p) * Real.log (c (0, 1)) -
      ∑ p ∈ A, c p * (Real.log (c p / Q p) - 1) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hterm_A : ∀ p ∈ A, -δ₁ * (((p.1 + p.2 : ℕ) : ℝ) * c p) ≤
        (p.1 : ℝ) * c p * Real.log (c (1, 0)) + (p.2 : ℝ) * c p * Real.log (c (0, 1)) -
          c p * (Real.log (c p / Q p) - 1) := fun p hp ↦ by
      obtain ⟨hpN, hpnotΓ⟩ := Finset.mem_sdiff.mp hp
      have hp_om := mem_Omega_of_mem_omegaLe hpN
      have hgtM : ¬ (p.1 + p.2 ≤ M) := fun h ↦
        hpnotΓ (mem_semicontGamma_iff.mpr ⟨hp_om, Or.inl h⟩)
      have hlog_cbar_ge : -δ₁ ≤ Real.log (cbar Q c p ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))) := by
        by_contra hlt; push Not at hlt
        exact hpnotΓ (mem_semicontGamma_iff.mpr
          ⟨hp_om, Or.inr ⟨(mem_omegaLe_iff.mp hpN).2, hlt⟩⟩)
      have hn_pos : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast hp_om
      have hlog_cbar : -δ₁ * ((p.1 + p.2 : ℕ) : ℝ) ≤ Real.log (cbar Q c p) := by
        rw [Real.log_rpow (hcb_pos p hp_om)] at hlog_cbar_ge
        have hmul := mul_le_mul_of_nonneg_right hlog_cbar_ge hn_pos.le
        have hid : 1 / ((p.1 + p.2 : ℕ) : ℝ) * Real.log (cbar Q c p) * ((p.1 + p.2 : ℕ) : ℝ) =
            Real.log (cbar Q c p) := by field_simp [hn_pos.ne']
        linarith
      rcases (hc.1.nonneg hp_om).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hcp_le1 : c p ≤ 1 := by
          have hw := weighted_le_bdNorm hc.1 hp_om
          rw [bdNorm_eq_add_masses hc.1, hc.2.1, hc.2.2] at hw
          have hM_ge : ρ + σ ≤ ((p.1 + p.2 : ℕ) : ℝ) :=
            (Nat.le_ceil (ρ + σ)).trans (by exact_mod_cast hM_ceil.trans (by omega : M ≤ p.1 + p.2))
          nlinarith
        have hlog_cp_np : Real.log (c p) ≤ 0 := Real.log_nonpos hpos.le hcp_le1
        have hid : (p.1 : ℝ) * c p * Real.log (c (1, 0)) +
            (p.2 : ℝ) * c p * Real.log (c (0, 1)) - c p * (Real.log (c p / Q p) - 1) =
            c p * (Real.log (cbar Q c p) - Real.log (c p) + 1) := by
          rw [cbar_apply, Real.log_mul (mul_pos (pow_pos hc1 _) (pow_pos hc2 _)).ne'
              (hQpos p hp_om).ne', Real.log_mul (pow_pos hc1 _).ne' (pow_pos hc2 _).ne',
            Real.log_pow, Real.log_pow, Real.log_div hpos.ne' (hQpos p hp_om).ne']; ring
        rw [hid]
        have h1 : -δ₁ * ((p.1 + p.2 : ℕ) : ℝ) ≤ Real.log (cbar Q c p) - Real.log (c p) + 1 := by
          linarith
        linarith [mul_le_mul_of_nonneg_left h1 hpos.le]
    have hsum_A_le : ∑ p ∈ A, ((p.1 + p.2 : ℕ) : ℝ) * c p ≤ ρ + σ := by
      calc ∑ p ∈ A, ((p.1 + p.2 : ℕ) : ℝ) * c p
          ≤ ∑ p ∈ omegaLe N, ((p.1 + p.2 : ℕ) : ℝ) * c p :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ ↦
              mul_nonneg (Nat.cast_nonneg _) (hc.1.nonneg (mem_Omega_of_mem_omegaLe hp))
        _ = typeIMassTrunc N c + typeIIMassTrunc N c := by
            rw [typeIMassTrunc_def, typeIIMassTrunc_def, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
        _ ≤ ρ + σ := add_le_add hρN_le hσN_le
    calc -(ε / 3) = -δ₁ * (ρ + σ) := by rw [hδ₁_eq]; field_simp [(add_pos hρ hσ).ne']
      _ ≤ -δ₁ * ∑ p ∈ A, ((p.1 + p.2 : ℕ) : ℝ) * c p := by
          have := mul_le_mul_of_nonneg_left hsum_A_le hδ₁.le; linarith
      _ = ∑ p ∈ A, -δ₁ * (((p.1 + p.2 : ℕ) : ℝ) * c p) := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum hterm_A
  let TailIdx := {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ N + 1 ≤ p.1 + p.2}
  let embSub : TailIdx → Omega := fun q ↦ ⟨q.1, q.2.1⟩
  have hinjSub : Function.Injective embSub := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : Omega ↦ x.1) h)
  have hsum_tail_sub : Summable (fun q : TailIdx ↦ ((q.1.1 + q.1.2 : ℕ) : ℝ) * c q.1) :=
    (hc.1.summable_weighted.comp_injective hinjSub).congr fun _ ↦ rfl
  have hB_bound : -max |Real.log ρ| |Real.log σ| * tailMass (N + 1) c ≤
      -(∑ p ∈ B, (p.1 : ℝ) * c p) * Real.log (c (1, 0)) -
        (∑ p ∈ B, (p.2 : ℝ) * c p) * Real.log (c (0, 1)) := by
    have hlog1 : Real.log (c (1, 0)) ≤ max |Real.log ρ| |Real.log σ| :=
      (Real.log_le_log hc1 (hc.2.1 ▸ monomer_fst_le_typeIMass hc.1)).trans
        ((le_abs_self _).trans (le_max_left _ _))
    have hlog2 : Real.log (c (0, 1)) ≤ max |Real.log ρ| |Real.log σ| :=
      (Real.log_le_log hc2 (hc.2.2 ▸ monomer_snd_le_typeIIMass hc.1)).trans
        ((le_abs_self _).trans (le_max_right _ _))
    have hB_nn1 : 0 ≤ ∑ p ∈ B, (p.1 : ℝ) * c p := Finset.sum_nonneg fun p hp ↦
      mul_nonneg (Nat.cast_nonneg _)
        (hc.1.nonneg (mem_semicontGamma_iff.mp (Finset.mem_sdiff.mp hp).1).1)
    have hB_nn2 : 0 ≤ ∑ p ∈ B, (p.2 : ℝ) * c p := Finset.sum_nonneg fun p hp ↦
      mul_nonneg (Nat.cast_nonneg _)
        (hc.1.nonneg (mem_semicontGamma_iff.mp (Finset.mem_sdiff.mp hp).1).1)
    have hB_tail : (∑ p ∈ B, (p.1 : ℝ) * c p) + (∑ p ∈ B, (p.2 : ℝ) * c p) ≤
        tailMass (N + 1) c := by
      rw [← Finset.sum_add_distrib, tailMass_def]
      let Bsub : Finset TailIdx :=
        B.attach.map ⟨fun p : {x // x ∈ B} ↦
          ⟨p.1, mem_Omega_iff.mp (mem_semicontGamma_iff.mp (Finset.mem_sdiff.mp p.2).1).1, by
            have h1 : 1 ≤ p.1.1 + p.1.2 :=
              mem_Omega_iff.mp (mem_semicontGamma_iff.mp (Finset.mem_sdiff.mp p.2).1).1
            have hnot : ¬ (1 ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ N) := by
              simpa [mem_omegaLe_iff, mem_Omega_iff] using (Finset.mem_sdiff.mp p.2).2
            omega⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun x : TailIdx ↦ x.1) h)⟩
      have hsum_eq : ∑ p ∈ B, ((p.1 : ℝ) * c p + (p.2 : ℝ) * c p) =
          ∑ q ∈ Bsub, ((q.1.1 + q.1.2 : ℕ) : ℝ) * c q.1 := by
        simp only [Bsub, Finset.sum_map]
        change ∑ p ∈ B, ((p.1 : ℝ) * c p + (p.2 : ℝ) * c p) =
          ∑ x ∈ B.attach, ((x.1.1 + x.1.2 : ℕ) : ℝ) * c x.1
        rw [Finset.sum_attach B (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) * c p)]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
      rw [hsum_eq]
      exact hsum_tail_sub.sum_le_tsum Bsub
        fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hc.1.nonneg (mem_Omega_iff.mpr q.2.1))
    have hM_nn : 0 ≤ max |Real.log ρ| |Real.log σ| := le_max_of_le_left (abs_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hlog1 hB_nn1
    have h2 := mul_le_mul_of_nonneg_left hlog2 hB_nn2
    have h3 := mul_le_mul_of_nonneg_left hB_tail hM_nn
    linarith
  let TailSet : Set {p : Omega // p ∉ (Γsub : Set Omega)} := (Asub : Set _)ᶜ
  have htail_bound : -(max (ρ + σ) 6 + Cq + 1) * tailMass (N + 1) c ≤
      -∑' p : TailSet, c p.1.1.1 * (Real.log (c p.1.1.1 / Q p.1.1.1) - 1) := by
    have hgtN : ∀ p : TailSet, N + 1 ≤ p.1.1.1.1 + p.1.1.1.2 := fun p ↦ by
      by_contra hle; push Not at hle
      have hpN : p.1.1.1 ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨p.1.1.2, by omega⟩
      have hpnotΓ : p.1.1.1 ∉ Γ := fun hΓ ↦ p.1.2 (by
        rw [Finset.mem_coe, Finset.mem_map]
        exact ⟨⟨p.1.1.1, hΓ⟩, Finset.mem_attach _ _, rfl⟩)
      exact p.2 (by
        rw [Finset.mem_coe, Finset.mem_map]
        exact ⟨⟨p.1.1.1, Finset.mem_sdiff.mpr ⟨hpN, hpnotΓ⟩⟩, Finset.mem_attach _ _, rfl⟩)
    let embT : TailSet ↪ TailIdx :=
      ⟨fun p ↦ ⟨p.1.1.1, mem_Omega_iff.mp p.1.1.2, hgtN p⟩, fun _ _ h ↦
        Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x : TailIdx ↦ x.1) h)))⟩
    have hterm_le : ∀ p : TailSet,
        c p.1.1.1 * (Real.log (c p.1.1.1 / Q p.1.1.1) - 1) ≤
          (max (ρ + σ) 6 + Cq + 1) * (((p.1.1.1.1 + p.1.1.1.2 : ℕ) : ℝ) * c p.1.1.1) := fun p ↦ by
      have hp_om := p.1.1.2
      rcases (hc.1.nonneg hp_om).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hn1 : (1 : ℝ) ≤ ((p.1.1.1.1 + p.1.1.1.2 : ℕ) : ℝ) := by
          exact_mod_cast mem_Omega_iff.mp hp_om
        have hcp_le : c p.1.1.1 ≤ ρ + σ := by
          have hw := weighted_le_bdNorm hc.1 hp_om
          rw [bdNorm_eq_add_masses hc.1, hc.2.1, hc.2.2] at hw
          have h1 := mul_le_mul_of_nonneg_right hn1 hpos.le
          linarith
        have hlog_c : Real.log (c p.1.1.1) ≤
            max (ρ + σ) 6 * ((p.1.1.1.1 + p.1.1.1.2 : ℕ) : ℝ) := by
          have h6 : (0 : ℝ) ≤ max (ρ + σ) 6 := le_trans (by norm_num) (le_max_right _ _)
          calc Real.log (c p.1.1.1) ≤ c p.1.1.1 - 1 := Real.log_le_sub_one_of_pos hpos
            _ ≤ max (ρ + σ) 6 * 1 := by linarith [le_max_left (ρ + σ) 6]
            _ ≤ max (ρ + σ) 6 * ((p.1.1.1.1 + p.1.1.1.2 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hn1 h6
        have hlog_Q : -Real.log (Q p.1.1.1) ≤ Cq * ((p.1.1.1.1 + p.1.1.1.2 : ℕ) : ℝ) :=
          (neg_le_abs _).trans (hQlog p.1.1.1 hp_om)
        rw [Real.log_div hpos.ne' (hQpos p.1.1.1 hp_om).ne']
        have hinner : Real.log (c p.1.1.1) - Real.log (Q p.1.1.1) - 1 ≤
            (max (ρ + σ) 6 + Cq + 1) * ((p.1.1.1.1 + p.1.1.1.2 : ℕ) : ℝ) := by linarith
        linarith [mul_le_mul_of_nonneg_left hinner hpos.le]
    have hsum_T : Summable (fun p : TailSet ↦ ((p.1.1.1.1 + p.1.1.1.2 : ℕ) : ℝ) * c p.1.1.1) :=
      (hsum_tail_sub.comp_injective embT.injective).congr fun _ ↦ rfl
    have hts1 := (hsum_compl.comp_injective Subtype.val_injective).tsum_le_tsum hterm_le
      (hsum_T.mul_left _)
    rw [tsum_mul_left] at hts1
    have hts2 : (∑' p : TailSet, ((p.1.1.1.1 + p.1.1.1.2 : ℕ) : ℝ) * c p.1.1.1) ≤
        tailMass (N + 1) c := by
      refine le_of_tendsto hsum_T.hasSum (eventually_atTop.mpr ⟨∅, fun S _ ↦ ?_⟩)
      rw [tailMass_def]
      have hmap : ∑ p ∈ S, ((p.1.1.1.1 + p.1.1.1.2 : ℕ) : ℝ) * c p.1.1.1 =
          ∑ q ∈ S.map embT, ((q.1.1 + q.1.2 : ℕ) : ℝ) * c q.1 := by
        rw [Finset.sum_map]; rfl
      rw [hmap]
      exact hsum_tail_sub.sum_le_tsum (S.map embT)
        fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hc.1.nonneg (mem_Omega_iff.mpr q.2.1))
    have hcoef_nn : 0 ≤ max (ρ + σ) 6 + Cq + 1 := by
      have : (6 : ℝ) ≤ max (ρ + σ) 6 := le_max_right _ _; linarith
    have hmul_t := mul_le_mul_of_nonneg_left hts2 hcoef_nn
    linarith
  have hCtail_tail : Ctail * tailMass (N + 1) c ≤ ε / 3 := by
    have h2 := mul_le_mul_of_nonneg_left (htail.trans hδ₂_le) hCtail.le
    have hid : Ctail * (ε / (3 * Ctail)) = ε / 3 := by field_simp [hCtail.ne']
    linarith
  have hCtail_split : Ctail * tailMass (N + 1) c =
      (max (ρ + σ) 6 + Cq + 1) * tailMass (N + 1) c +
        max |Real.log ρ| |Real.log σ| * tailMass (N + 1) c := by rw [hCtail_eq]; ring
  rw [hmass1_diff, hmass2_diff, ← hsplit_compl, hA_sum_eq]
  linarith

/-- Relative-entropy lower semicontinuity inequality on the subcritical truncation set
$\Gamma = \mathrm{semicontGamma}(Q, c, M, N, \delta_1)$: for any $\varepsilon > 0$ there exist
$M \ge 1$ and $\delta_1, \delta_2 > 0$ such that every $c \in X^+_{\rho,\sigma}$ with positive
monomer densities and tail mass $\le \delta_2$ beyond $N$ satisfies
$H[c \mid \bar{c}^{z,w}] + H^\Gamma[\bar{c}^\Gamma(\rho^N, \sigma^N) \mid \bar{c}] - \varepsilon
\le H^\Gamma[c \mid \bar{c}]$. -/
theorem relativeEntropySemicontinuity {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) {ρ σ z w ε : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hLim : IsSteadyStateLimit Q ρ σ z w) (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 1 ≤ M) (δ₁ : ℝ) (_ : 0 < δ₁) (δ₂ : ℝ) (_ : 0 < δ₂),
      ∀ (N : ℕ) (c : ℕ × ℕ → ℝ), InXPlusMass ρ σ c → 0 < c (1, 0) → 0 < c (0, 1) →
        tailMass (N + 1) c ≤ δ₂ →
        let Γ := semicontGamma Q c M N δ₁
        0 < typeIMassTrunc N c ∧ 0 < typeIIMassTrunc N c ∧ (1, 0) ∈ Γ ∧ (0, 1) ∈ Γ ∧
        relEntropy c (equil Q z w) +
          relEntropyOn Γ (equilOn Q Γ (typeIMassTrunc N c) (typeIIMassTrunc N c)) (cbar Q c) - ε ≤
          relEntropyOn Γ c (cbar Q c) := by
  have hQpos := (hasRootBounds_def.mp hQ).1
  obtain ⟨Cq, hCq0, hQlog⟩ := hQ.exists_abs_log_le
  obtain ⟨hz, hw, hzw, _⟩ := isSteadyStateLimit_def.mp hLim
  obtain ⟨M₀, hM₀_ge1, η, hη, hM₀_pot⟩ :=
    steadyState_pot_le_liminf_omegaLe hQ hρ hσ hLim (ε := ε / 3) (by positivity)
  let M := max M₀ (max 1 (Nat.ceil (ρ + σ)))
  have hM1 : 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  let δ₁ := ε / (3 * (ρ + σ))
  have hδ₁ : 0 < δ₁ := by positivity
  let Ctail := max (ρ + σ) 6 + Cq + 1 + max |Real.log ρ| |Real.log σ|
  have hCtail : 0 < Ctail := by
    have h1 : (6 : ℝ) ≤ max (ρ + σ) 6 := le_max_right _ _
    have h2 : (0 : ℝ) ≤ max |Real.log ρ| |Real.log σ| := le_max_of_le_left (abs_nonneg _)
    dsimp [Ctail]; linarith
  let δ₂ := min (min (ρ / 2) (σ / 2)) (min η (ε / (3 * Ctail)))
  have hδ₂ : 0 < δ₂ := lt_min (lt_min (by positivity) (by positivity)) (lt_min hη (by positivity))
  refine ⟨M, hM1, δ₁, hδ₁, δ₂, hδ₂, fun N c hc hc1 hc2 htail ↦ ?_⟩
  have hρN_le : typeIMassTrunc N c ≤ ρ := by
    rw [← hc.2.1, typeIMassTrunc_def, typeIMass_def, ← sum_omegaSubFinset N]
    exact hc.1.summable_fst.sum_le_tsum (omegaSubFinset N)
      fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (hc.1.nonneg p.2)
  have hσN_le : typeIIMassTrunc N c ≤ σ := by
    rw [← hc.2.2, typeIIMassTrunc_def, typeIIMass_def, ← sum_omegaSubFinset N]
    exact hc.1.summable_snd.sum_le_tsum (omegaSubFinset N)
      fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (hc.1.nonneg p.2)
  have hbd_eq := bdNorm_eq_trunc_add_tail hc.1 N
  rw [bdNorm_eq_add_masses hc.1, hc.2.1, hc.2.2] at hbd_eq
  have hρ_diff : ρ - typeIMassTrunc N c ≤ tailMass (N + 1) c := by linarith
  have hσ_diff : σ - typeIIMassTrunc N c ≤ tailMass (N + 1) c := by linarith
  have hρN_pos : 0 < typeIMassTrunc N c := by
    have h1 := htail.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have hσN_pos : 0 < typeIIMassTrunc N c := by
    have h1 := htail.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  let Γ := semicontGamma Q c M N δ₁
  have h10Γ : (1, 0) ∈ Γ := mem_semicontGamma_iff.mpr ⟨one_zero_mem_Omega, Or.inl (by omega)⟩
  have h01Γ : (0, 1) ∈ Γ := mem_semicontGamma_iff.mpr ⟨zero_one_mem_Omega, Or.inl (by omega)⟩
  refine ⟨hρN_pos, hσN_pos, h10Γ, h01Γ, ?_⟩
  have hQΓ : ∀ p ∈ Γ, 0 < Q p := fun p hp ↦ hQpos p (mem_semicontGamma_iff.mp hp).1
  let ρN := typeIMassTrunc N c
  let σN := typeIIMassTrunc N c
  let dΓ := equilOn Q Γ ρN σN
  obtain ⟨hzΓ, hwΓ, hm1, hm2⟩ := equilOn_spec h10Γ h01Γ hQΓ hρN_pos hσN_pos
  have hcb_pos : ∀ p ∈ Omega, 0 < cbar Q c p := fun p hp ↦ by
    rw [cbar_apply]; exact mul_pos (mul_pos (pow_pos hc1 _) (pow_pos hc2 _)) (hQpos p hp)
  have hH_c_cbar : relEntropyOn Γ c (cbar Q c) =
      (∑ p ∈ Γ, c p * (Real.log (c p / Q p) - 1)) -
        (∑ p ∈ Γ, (p.1 : ℝ) * c p) * Real.log (c (1, 0)) -
        (∑ p ∈ Γ, (p.2 : ℝ) * c p) * Real.log (c (0, 1)) + ∑ p ∈ Γ, cbar Q c p := by
    rw [relEntropyOn_def]
    have hrew : ∀ p ∈ Γ, cbar Q c p * psi (c p / cbar Q c p) =
        c p * (Real.log (c p / Q p) - 1) - Real.log (c (1, 0)) * ((p.1 : ℝ) * c p) -
          Real.log (c (0, 1)) * ((p.2 : ℝ) * c p) + cbar Q c p := fun p hp ↦ by
      have hp_om := (mem_semicontGamma_iff.mp hp).1
      rw [mul_psi_div_eq (hc.1.nonneg hp_om) (hcb_pos p hp_om)]
      rcases (hc.1.nonneg hp_om).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [Real.log_div hpos.ne' (hcb_pos p hp_om).ne', cbar_apply,
          Real.log_mul (mul_pos (pow_pos hc1 _) (pow_pos hc2 _)).ne' (hQpos p hp_om).ne',
          Real.log_mul (pow_pos hc1 _).ne' (pow_pos hc2 _).ne',
          Real.log_pow, Real.log_pow, Real.log_div hpos.ne' (hQpos p hp_om).ne']; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hH_dΓ_cbar : relEntropyOn Γ dΓ (cbar Q c) =
      ρN * Real.log (equilOnParams Q Γ ρN σN).1 + σN * Real.log (equilOnParams Q Γ ρN σN).2 -
        (∑ p ∈ Γ, dΓ p) - ρN * Real.log (c (1, 0)) - σN * Real.log (c (0, 1)) +
        ∑ p ∈ Γ, cbar Q c p := by
    rw [relEntropyOn_def]
    have hrew : ∀ p ∈ Γ, cbar Q c p * psi (dΓ p / cbar Q c p) =
        Real.log (equilOnParams Q Γ ρN σN).1 * ((p.1 : ℝ) * dΓ p) +
          Real.log (equilOnParams Q Γ ρN σN).2 * ((p.2 : ℝ) * dΓ p) - dΓ p -
          Real.log (c (1, 0)) * ((p.1 : ℝ) * dΓ p) -
          Real.log (c (0, 1)) * ((p.2 : ℝ) * dΓ p) + cbar Q c p := fun p hp ↦ by
      have hp_om := (mem_semicontGamma_iff.mp hp).1
      have hdΓ_pos : 0 < dΓ p := by
        dsimp [dΓ]; rw [equilOn_def, equil_apply]; positivity [hQpos p hp_om]
      rw [mul_psi_div_eq hdΓ_pos.le (hcb_pos p hp_om),
        Real.log_div hdΓ_pos.ne' (hcb_pos p hp_om).ne']
      dsimp [dΓ]; rw [equilOn_def, equil_apply]
      rw [Real.log_mul (mul_pos (pow_pos hzΓ _) (pow_pos hwΓ _)).ne' (hQpos p hp_om).ne',
        Real.log_mul (pow_pos hzΓ _).ne' (pow_pos hwΓ _).ne',
        Real.log_mul (mul_pos (pow_pos hc1 _) (pow_pos hc2 _)).ne' (hQpos p hp_om).ne',
        Real.log_mul (pow_pos hc1 _).ne' (pow_pos hc2 _).ne',
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hm1, hm2]; ring
  let Γsub : Finset Omega := Γ.attach.map
    ⟨fun p : {x // x ∈ Γ} ↦ ⟨p.1, (mem_semicontGamma_iff.mp p.2).1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : Omega ↦ x.1) h)⟩
  have hV_split : freeEnergy Q c = (∑ p ∈ Γ, c p * (Real.log (c p / Q p) - 1)) +
      ∑' p : {p : Omega // p ∉ (Γsub : Set Omega)},
        c p.1.1 * (Real.log (c p.1.1 / Q p.1.1) - 1) := by
    rw [freeEnergy_def, ← (summable_freeEnergy_term hQ hc.1).sum_add_tsum_compl (s := Γsub)]
    congr 1; simp only [Γsub, Finset.sum_map]
    exact Finset.sum_attach Γ (fun p ↦ c p * (Real.log (c p / Q p) - 1))
  have hpot_term : -(ε / 3) ≤ ((∑ p ∈ Γ, dΓ p) - ρN * Real.log (equilOnParams Q Γ ρN σN).1 -
      σN * Real.log (equilOnParams Q Γ ρN σN).2) -
      ((∑' p : Omega, equil Q z w p.1) - ρ * Real.log z - σ * Real.log w) := by
    have hsubM₀ : omegaLe M₀ ⊆ Γ := fun p hp ↦ mem_semicontGamma_iff.mpr
      ⟨mem_Omega_of_mem_omegaLe hp, Or.inl ((mem_omegaLe_iff.mp hp).2.trans (le_max_left _ _))⟩
    have hsum_ge : ∑ p ∈ omegaLe M₀,
        Q p * Real.exp ((p.1 : ℝ) * Real.log (equilOnParams Q Γ ρN σN).1 +
          (p.2 : ℝ) * Real.log (equilOnParams Q Γ ρN σN).2) ≤ ∑ p ∈ Γ, dΓ p := by
      have hdΓ_eq : ∀ p ∈ Γ, dΓ p =
          Q p * Real.exp ((p.1 : ℝ) * Real.log (equilOnParams Q Γ ρN σN).1 +
            (p.2 : ℝ) * Real.log (equilOnParams Q Γ ρN σN).2) := fun p _ ↦ by
        dsimp [dΓ]; rw [equilOn_def, ← equil_exp_apply, Real.exp_log hzΓ, Real.exp_log hwΓ]
      rw [Finset.sum_congr rfl hdΓ_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubM₀ fun p hp _ ↦
        mul_nonneg (hQΓ p hp).le (Real.exp_pos _).le
    have hη_le : δ₂ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
    have hM : (∑' p : Omega, equil Q z w p.1) - ρ * Real.log z - σ * Real.log w - ε / 3 ≤
        (∑ p ∈ omegaLe M₀, Q p * Real.exp ((p.1 : ℝ) * Real.log (equilOnParams Q Γ ρN σN).1 +
          (p.2 : ℝ) * Real.log (equilOnParams Q Γ ρN σN).2)) -
          ρN * Real.log (equilOnParams Q Γ ρN σN).1 -
          σN * Real.log (equilOnParams Q Γ ρN σN).2 :=
      hM₀_pot ρN σN (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (Real.log (equilOnParams Q Γ ρN σN).1) (Real.log (equilOnParams Q Γ ρN σN).2)
    linarith
  have hrem_bound := semicont_rem_bound hQ hρ hσ hε hCq0 hQlog
    (le_trans (le_max_right 1 _) (le_max_right M₀ _)) rfl rfl
    ((min_le_right _ _).trans (min_le_right _ _)) hc hc1 hc2 htail hρN_le hσN_le
  rw [relEntropy_equil_eq hQ hc.1 hz hw hzw, hc.2.1, hc.2.2, hV_split, hH_c_cbar, hH_dΓ_cbar]
  linarith

/-- Convenient corollary of `relativeEntropySemicontinuity` dropping the non-negative term
$H^\Gamma[\bar{c}^\Gamma(\rho^N, \sigma^N) \mid \bar{c}]$. -/
theorem relativeEntropySemicontinuity_le {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) {ρ σ z w ε : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hLim : IsSteadyStateLimit Q ρ σ z w) (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 1 ≤ M) (δ₁ : ℝ) (_ : 0 < δ₁) (δ₂ : ℝ) (_ : 0 < δ₂),
      ∀ (N : ℕ) (c : ℕ × ℕ → ℝ), InXPlusMass ρ σ c → 0 < c (1, 0) → 0 < c (0, 1) →
        tailMass (N + 1) c ≤ δ₂ →
        let Γ := semicontGamma Q c M N δ₁
        (1, 0) ∈ Γ ∧ (0, 1) ∈ Γ ∧
        relEntropy c (equil Q z w) - ε ≤ relEntropyOn Γ c (cbar Q c) := by
  obtain ⟨M, hM, δ₁, hδ₁, δ₂, hδ₂, hmain⟩ := relativeEntropySemicontinuity hQ hρ hσ hLim hε
  refine ⟨M, hM, δ₁, hδ₁, δ₂, hδ₂, fun N c hc hc1 hc2 htail ↦ ?_⟩
  obtain ⟨_, _, h10, h01, hineq⟩ := hmain N c hc hc1 hc2 htail
  have hQpos := (hasRootBounds_def.mp hQ).1
  have hnn : 0 ≤ relEntropyOn (semicontGamma Q c M N δ₁)
      (equilOn Q (semicontGamma Q c M N δ₁) (typeIMassTrunc N c) (typeIIMassTrunc N c))
      (cbar Q c) :=
    relEntropyOn_nonneg _ fun p hp ↦ by
      rw [cbar_apply]; positivity [hQpos p (mem_semicontGamma_iff.mp hp).1]
  exact ⟨h10, h01, by linarith⟩

end Papers.arxiv_2609_29891
