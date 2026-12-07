/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace
   To, "Relaxation dynamics of the Inertial Winfree model", arXiv:2605.01695,
   https://arxiv.org/abs/2605.01695. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To
  Title: Relaxation dynamics of the Inertial Winfree model
  Source: arXiv:2605.01695 (v1), https://arxiv.org/abs/2605.01695
  Copyright: Copyright © 2026 Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To (CC BY 4.0)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
  Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
  Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
  Non-endorsement: Neither the original authors nor Creative Commons endorse this adaptation.
-/

public import Papers.arxiv_2605_01695.Defs

import Papers.arxiv_2605_01695.Duhamel

/-!
# Volumetric Obstructions, Phase Cylinder Invariance, and Open Conjectures

This file formalizes Sections 6 and 7 of Moreno-Earle, Ryoo, and To,
*Relaxation dynamics of the Inertial Winfree model* (`arXiv:2605.01695v1`):

- First-order Winfree divergence formula and lower bound $\mathrm{div} X(\Theta) \ge
  \kappa N R(\Theta)(1 - R(\Theta))$ (Section 6.1).
- Compact invariant velocity box $\overline{B_\lambda}$ and constant Euclidean phase-space
  divergence $-N/m$ for the inertial Winfree vector field on $\mathbb{T}^N \times \mathbb{R}^N$.
- `volume_form_R_only_obstruction` (Lemma 6.1): exact formula for the $\mu$-divergence
  $\mathrm{div}_\mu X = -\frac{N}{m} - \frac{h'(R)}{h(R)} S(\theta, p)$ of an $R$-only
  volume form $\mu = h(R(\theta))\,d\theta \wedge dp$, showing it depends on $R$ alone iff $h$ is
  constant.
- Open conjectures from Sections 6.2 and 7 (`RefinedLyapunovConjecture` / Question 6.2,
  `UniformPathwiseSyncConjecture` / Conjecture 7.1, `LargeInertiaGlobalSyncConjecture` /
  Conjecture 7.2) and the formal implication Conjecture 7.2 → Conjecture 7.1.
-/

public section

namespace Papers.arxiv_2605_01695

/-! ### Phase Cylinder Invariance and Vector-Field Divergences -/

/-- Velocity bound $\lambda := \|\Omega^0\|_\infty + \|\mathcal{V}\|_\infty + 2\kappa$ defining the
compact invariant phase cylinder $\mathcal{M} = \mathbb{T}^N \times \overline{B_\lambda}$. -/
@[expose] noncomputable def velocityCylinderRadius {N : ℕ} (ν ω₀ : Fin N → ℝ) (κ : ℝ) : ℝ :=
  ‖ω₀‖ + ‖ν‖ + 2 * κ

/-- Closed $\ell^\infty$-ball $\overline{B_\lambda} = \{p \in \mathbb{R}^N : \|p\|_\infty \le
\lambda\}$. -/
@[expose] def closedVelBall (N : ℕ) (r : ℝ) : Set (Fin N → ℝ) :=
  {p : Fin N → ℝ | ‖p‖ ≤ r}

/-- Positive invariance of $\overline{B_\lambda}$ for the velocities $\dot{\Theta}(t)$ of the
inertial Winfree system. -/
theorem deriv_mem_closedVelBall {N : ℕ} {ν θ₀ ω₀ : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m) {θ : ℝ → Fin N → ℝ}
    (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ) {t : ℝ} (ht : 0 ≤ t) :
    deriv θ t ∈ closedVelBall N (velocityCylinderRadius ν ω₀ κ) := by
  have hr_nn : 0 ≤ velocityCylinderRadius ν ω₀ κ := by
    dsimp [velocityCylinderRadius]
    have := norm_nonneg ω₀; have := norm_nonneg ν
    positivity
  rw [closedVelBall, Set.mem_ofPred_eq, pi_norm_le_iff_of_nonneg hr_nn]
  intro i
  rw [Real.norm_eq_abs]
  rcases speed_limit_vel hκ hm hθ i ht with ⟨h1, h2⟩
  simp only [velocityCylinderRadius, fieldBound_def] at h1 h2 ⊢
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

/-- Euclidean divergence of the first-order Winfree vector field
$X(\Theta) = \sum_{i=1}^N (\nu_i - \kappa R(\Theta)\sin\theta_i)\partial_{\theta_i}$:
$$
\mathrm{div} X(\Theta) =
  \kappa \left(N R(\Theta)(1 - R(\Theta)) + \frac{1}{N}\sum_{i=1}^N \sin^2\theta_i\right)
  \ge \kappa N R(\Theta)(1 - R(\Theta)).
$$ -/
theorem firstOrderWinfree_divergence {N : ℕ} (hN : 0 < N) (ν : Fin N → ℝ) (κ : ℝ)
    (θ : Fin N → ℝ) :
    (∑ i : Fin N, deriv (fun s : ℝ ↦ winfreeField ν κ (Function.update θ i s) i) (θ i)) =
      κ * ((N : ℝ) * orderParam θ * (1 - orderParam θ) +
        (1 / (N : ℝ)) * ∑ i : Fin N, (Real.sin (θ i)) ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcoord_deriv : ∀ i : Fin N,
      HasDerivAt (fun s : ℝ ↦ winfreeField ν κ (Function.update θ i s) i)
        (-κ * (-(1 / (N : ℝ)) * Real.sin (θ i)) * Real.sin (θ i) -
          κ * orderParam θ * Real.cos (θ i)) (θ i) := by
    intro i
    have hR_i : HasDerivAt (fun s : ℝ ↦ orderParam (Function.update θ i s))
        (-(1 / (N : ℝ)) * Real.sin (θ i)) (θ i) := by
      simp only [orderParam_def]
      have hsum : HasDerivAt
          (fun s : ℝ ↦ ∑ j : Fin N, (1 + Real.cos (Function.update θ i s j)))
          (-Real.sin (θ i)) (θ i) := by
        have hsplit : ∀ s : ℝ,
            (∑ j : Fin N, (1 + Real.cos (Function.update θ i s j))) =
              (1 + Real.cos s) +
                ∑ j ∈ Finset.univ.erase i, (1 + Real.cos (θ j)) := by
          intro s
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp_rw [hsplit]
        simpa using ((hasDerivAt_id (θ i)).cos.const_add 1).add_const
          (∑ j ∈ Finset.univ.erase i, (1 + Real.cos (θ j)))
      convert hsum.const_mul (1 / (N : ℝ)) using 1
      ring
    have hsin_i : HasDerivAt Real.sin (Real.cos (θ i)) (θ i) := Real.hasDerivAt_sin (θ i)
    have hprod := (hR_i.const_mul κ).mul hsin_i
    have heq : (fun s : ℝ ↦ winfreeField ν κ (Function.update θ i s) i) =
        fun s : ℝ ↦ ν i - (κ * orderParam (Function.update θ i s)) * Real.sin s := by
      ext s; simp [winfreeField_apply, mul_assoc]
    rw [heq]
    convert (hasDerivAt_const (θ i) (ν i)).sub hprod using 1
    rw [Function.update_eq_self]
    ring
  have hsum_d :
      (∑ i : Fin N, deriv (fun s : ℝ ↦ winfreeField ν κ (Function.update θ i s) i) (θ i)) =
        ∑ i : Fin N, (-κ * (-(1 / (N : ℝ)) * Real.sin (θ i)) * Real.sin (θ i) -
          κ * orderParam θ * Real.cos (θ i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ (hcoord_deriv i).deriv
  rw [hsum_d, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcos_sum : (∑ i : Fin N, Real.cos (θ i)) = (N : ℝ) * orderParam θ - (N : ℝ) := by
    rw [orderParam_def]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp [hN_pos.ne']
    ring
  have hsin_sum :
      (∑ i : Fin N, -κ * (-(1 / (N : ℝ)) * Real.sin (θ i)) * Real.sin (θ i)) =
        κ * ((1 / (N : ℝ)) * ∑ i : Fin N, (Real.sin (θ i)) ^ 2) := by
    have hterm : ∀ i : Fin N,
        -κ * (-(1 / (N : ℝ)) * Real.sin (θ i)) * Real.sin (θ i) =
          (κ * (1 / (N : ℝ))) * (Real.sin (θ i)) ^ 2 := fun i ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [hsin_sum, hcos_sum]
  ring

theorem firstOrderWinfree_divergence_ge {N : ℕ} (hN : 0 < N) (ν : Fin N → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (θ : Fin N → ℝ) :
    κ * (N : ℝ) * orderParam θ * (1 - orderParam θ) ≤
      ∑ i : Fin N, deriv (fun s : ℝ ↦ winfreeField ν κ (Function.update θ i s) i) (θ i) := by
  rw [firstOrderWinfree_divergence hN ν κ θ]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsin_nn : 0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (Real.sin (θ i)) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  nlinarith

/-! ### Lemma 6.1: Obstruction for $R$-Only Volume Forms -/

/-- Auxiliary bilinear form $S(\theta, p) := \frac{1}{N}\sum_{i=1}^N p_i \sin\theta_i$. -/
@[expose] noncomputable def weightedSinMomentum {N : ℕ} (θ p : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, p i * Real.sin (θ i)

/-- Divergence $\mathrm{div}_\mu X(\theta, p) = \frac{1}{h(R(\theta))} \nabla \cdot (h(R) X)$
of the second-order Winfree vector field
$X = \sum_{i=1}^N p_i \partial_{\theta_i} + \sum_{i=1}^N \frac{1}{m}(-p_i + \nu_i -
\kappa R(\theta)\sin\theta_i)\partial_{p_i}$ with respect to the weighted volume form
$\mu = h(R(\theta))\,d\theta \wedge dp$. -/
@[expose] noncomputable def weightedInertialWinfreeDiv {N : ℕ} (ν : Fin N → ℝ) (κ m : ℝ)
    (h : ℝ → ℝ) (θ p : Fin N → ℝ) : ℝ :=
  (1 / h (orderParam θ)) *
    ((∑ i : Fin N, deriv (fun s : ℝ ↦ h (orderParam (Function.update θ i s)) * p i) (θ i)) +
      (∑ i : Fin N, deriv (fun q : ℝ ↦ h (orderParam θ) *
        ((1 / m) * (-(Function.update p i q i) + ν i -
          κ * orderParam θ * Real.sin (θ i)))) (p i)))

/-- **Obstruction for $R$-only volume forms**:
Let $h \in C^1(\mathbb{R}_{\ge 0}; \mathbb{R}_{>0})$ (modeled as a function $h : \mathbb{R} \to
\mathbb{R}$ with $h(r) > 0$ and derivative $h'(r)$ for all $r \ge 0$), and let
$\mu = h(R(\theta))\,d\theta \wedge dp$ on $\mathbb{T}^N \times \mathbb{R}^N$ with $N > 0$ and
$m > 0$.
1. For every $(\theta, p) \in \mathbb{R}^N \times \mathbb{R}^N$,
   $$
   \mathrm{div}_\mu X(\theta, p) = -\frac{N}{m} - \frac{h'(R(\theta))}{h(R(\theta))}
     S(\theta, p), \qquad S(\theta, p) = \frac{1}{N}\sum_{i=1}^N p_i\sin\theta_i.
   $$
2. $\mathrm{div}_\mu X$ is a function of $R(\theta)$ alone if and only if $h$ is constant
   on $[0, 2]$, in which case $\mathrm{div}_\mu X(\theta, p) = -N/m$ everywhere. -/
theorem volume_form_R_only_obstruction {N : ℕ} (hN : 0 < N) (ν : Fin N → ℝ) {κ m : ℝ}
    (hm : 0 < m) {h h' : ℝ → ℝ}
    (hh_pos : ∀ r ≥ 0, 0 < h r)
    (hh_deriv : ∀ r ≥ 0, HasDerivAt h (h' r) r) :
    (∀ θ p : Fin N → ℝ,
      weightedInertialWinfreeDiv ν κ m h θ p =
        -(N : ℝ) / m - (h' (orderParam θ) / h (orderParam θ)) * weightedSinMomentum θ p) ∧
    ((∃ g : ℝ → ℝ, ∀ θ p : Fin N → ℝ, weightedInertialWinfreeDiv ν κ m h θ p = g (orderParam θ)) ↔
      (∃ c : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) 2, h r = c)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Part 1: exact formula (24) for `div_μ X`
  have hformula : ∀ θ p : Fin N → ℝ,
      weightedInertialWinfreeDiv ν κ m h θ p =
        -(N : ℝ) / m - (h' (orderParam θ) / h (orderParam θ)) * weightedSinMomentum θ p := by
    intro θ p
    have hR_nn : 0 ≤ orderParam θ := orderParam_nonneg θ
    have hhR_pos : 0 < h (orderParam θ) := hh_pos _ hR_nn
    have hθ_sum :
        (∑ i : Fin N, deriv (fun s : ℝ ↦ h (orderParam (Function.update θ i s)) * p i) (θ i)) =
          -h' (orderParam θ) * weightedSinMomentum θ p := by
      have hcoord : ∀ i : Fin N,
          HasDerivAt (fun s : ℝ ↦ h (orderParam (Function.update θ i s)) * p i)
            (h' (orderParam θ) * (-(1 / (N : ℝ)) * Real.sin (θ i)) * p i) (θ i) := by
        intro i
        have hR_i : HasDerivAt (fun s : ℝ ↦ orderParam (Function.update θ i s))
            (-(1 / (N : ℝ)) * Real.sin (θ i)) (θ i) := by
          simp only [orderParam_def]
          have hsum : HasDerivAt
              (fun s : ℝ ↦ ∑ j : Fin N, (1 + Real.cos (Function.update θ i s j)))
              (-Real.sin (θ i)) (θ i) := by
            have hsplit : ∀ s : ℝ,
                (∑ j : Fin N, (1 + Real.cos (Function.update θ i s j))) =
                  (1 + Real.cos s) +
                    ∑ j ∈ Finset.univ.erase i, (1 + Real.cos (θ j)) := by
              intro s
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
              simp only [Function.update_self]
              congr 1
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            simp_rw [hsplit]
            simpa using ((hasDerivAt_id (θ i)).cos.const_add 1).add_const
              (∑ j ∈ Finset.univ.erase i, (1 + Real.cos (θ j)))
          convert hsum.const_mul (1 / (N : ℝ)) using 1
          ring
        have hh_at : HasDerivAt h (h' (orderParam θ))
            (orderParam (Function.update θ i (θ i))) := by
          rw [Function.update_eq_self]
          exact hh_deriv (orderParam θ) hR_nn
        have hcomp : HasDerivAt (fun s : ℝ ↦ h (orderParam (Function.update θ i s)))
            (h' (orderParam θ) * (-(1 / (N : ℝ)) * Real.sin (θ i))) (θ i) := by
          have h1 := hh_at.comp (θ i) hR_i
          simpa [Function.comp_def] using h1
        simpa using hcomp.mul_const (p i)
      have heq :
          (∑ i : Fin N, deriv (fun s : ℝ ↦ h (orderParam (Function.update θ i s)) * p i) (θ i)) =
            ∑ i : Fin N, h' (orderParam θ) * (-(1 / (N : ℝ)) * Real.sin (θ i)) * p i :=
        Finset.sum_congr rfl fun i _ ↦ (hcoord i).deriv
      rw [heq]
      dsimp [weightedSinMomentum]
      have hterm : ∀ i : Fin N,
          h' (orderParam θ) * (-(1 / (N : ℝ)) * Real.sin (θ i)) * p i =
            (-h' (orderParam θ) * (1 / (N : ℝ))) * (p i * Real.sin (θ i)) := fun i ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    have hp_sum :
        (∑ i : Fin N, deriv (fun q : ℝ ↦ h (orderParam θ) *
          ((1 / m) * (-(Function.update p i q i) + ν i -
            κ * orderParam θ * Real.sin (θ i)))) (p i)) =
          -((N : ℝ) / m) * h (orderParam θ) := by
      have hcoord : ∀ i : Fin N,
          HasDerivAt (fun q : ℝ ↦ h (orderParam θ) *
            ((1 / m) * (-(Function.update p i q i) + ν i -
              κ * orderParam θ * Real.sin (θ i))))
            (h (orderParam θ) * ((1 / m) * (-1))) (p i) := by
        intro i
        simp only [Function.update_self]
        have hd1 : HasDerivAt (fun q : ℝ ↦ -q + ν i - κ * orderParam θ * Real.sin (θ i))
            (-1) (p i) := by
          simpa using ((hasDerivAt_neg (p i)).add_const (ν i)).sub_const
            (κ * orderParam θ * Real.sin (θ i))
        exact (hd1.const_mul (1 / m)).const_mul (h (orderParam θ))
      have heq :
          (∑ i : Fin N, deriv (fun q : ℝ ↦ h (orderParam θ) *
            ((1 / m) * (-(Function.update p i q i) + ν i -
              κ * orderParam θ * Real.sin (θ i)))) (p i)) =
            ∑ i : Fin N, h (orderParam θ) * ((1 / m) * (-1)) :=
        Finset.sum_congr rfl fun i _ ↦ (hcoord i).deriv
      rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    unfold weightedInertialWinfreeDiv
    rw [hθ_sum, hp_sum]
    field_simp [hhR_pos.ne', hm.ne']
    ring
  refine ⟨hformula, ?_⟩
  constructor
  · -- `(→)`: if `div_μ X` depends only on `R(θ)`, then `h'(r) = 0` on `(0, 2)`,
    -- hence `h` is constant on `[0, 2]`
    rintro ⟨g, hg⟩
    have hh'_zero : ∀ r ∈ Set.Ioo (0 : ℝ) 2, h' r = 0 := by
      intro r hr
      -- Choose uniform phase `θ_r` with `cos (θ_r i) = r - 1` and `sin (θ_r i) > 0`
      let u : ℝ := r - 1
      have hu_gt : -1 < u := by dsimp [u]; linarith [hr.1]
      have hu_lt : u < 1 := by dsimp [u]; linarith [hr.2]
      let φ : ℝ := Real.arccos u
      have hcos_φ : Real.cos φ = u := Real.cos_arccos hu_gt.le hu_lt.le
      have hφ_pos : 0 < φ := Real.arccos_pos.mpr hu_lt
      have hφ_lt_pi : φ < Real.pi := Real.arccos_lt_pi.mpr hu_gt
      have hsin_φ_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
      let θ_r : Fin N → ℝ := fun _ ↦ φ
      have hR_θr : orderParam θ_r = r := by
        rw [orderParam_def]
        simp only [θ_r, hcos_φ, u, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hN_pos.ne']
        ring
      let i₀ : Fin N := ⟨0, hN⟩
      let p₀ : Fin N → ℝ := fun _ ↦ 0
      let p₁ : Fin N → ℝ := Function.update p₀ i₀ 1
      have hS_p₀ : weightedSinMomentum θ_r p₀ = 0 := by
        simp [weightedSinMomentum, p₀]
      have hS_p₁ : weightedSinMomentum θ_r p₁ = (1 / (N : ℝ)) * Real.sin φ := by
        unfold weightedSinMomentum
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hrest : ∑ j ∈ Finset.univ.erase i₀, p₁ j * Real.sin (θ_r j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            simp [p₁, p₀, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest, add_zero]
        simp [p₁, θ_r]
      have h0 := hg θ_r p₀
      have h1 := hg θ_r p₁
      rw [hformula, hR_θr, hS_p₀] at h0
      rw [hformula, hR_θr, hS_p₁] at h1
      have hh_r_pos : 0 < h r := hh_pos r hr.1.le
      have hquot_zero : h' r / h r = 0 := by
        have hdiff : (h' r / h r) * ((1 / (N : ℝ)) * Real.sin φ) = 0 := by linarith
        rcases mul_eq_zero.mp hdiff with hq | hsin0
        · exact hq
        · exact absurd hsin0 (by positivity)
      exact (div_eq_zero_iff.mp hquot_zero).resolve_right hh_r_pos.ne'
    have hcont_h : ContinuousOn h (Set.Icc (0 : ℝ) 2) := fun r hr ↦
      (hh_deriv r hr.1).continuousAt.continuousWithinAt
    have hdiff_h : DifferentiableOn ℝ h (Set.Icc (0 : ℝ) 2) := fun r hr ↦
      (hh_deriv r hr.1).differentiableAt.differentiableWithinAt
    have hderiv_zero_Ioo : ∀ r ∈ interior (Set.Icc (0 : ℝ) 2), deriv h r = 0 := by
      intro r hr
      rw [interior_Icc] at hr
      rw [(hh_deriv r hr.1.le).deriv]
      exact hh'_zero r hr
    have hmono : MonotoneOn h (Set.Icc (0 : ℝ) 2) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 2) hcont_h (hdiff_h.mono interior_subset)
        fun r hr ↦ (hderiv_zero_Ioo r hr).ge
    have hanti : AntitoneOn h (Set.Icc (0 : ℝ) 2) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 2) hcont_h (hdiff_h.mono interior_subset)
        fun r hr ↦ (hderiv_zero_Ioo r hr).le
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
    refine ⟨h 0, fun r hr ↦ ?_⟩
    exact le_antisymm (hanti h0_mem hr hr.1) (hmono h0_mem hr hr.1)
  · -- `(←)`: if `h` is constant on `[0, 2]`, then `div_μ X ≡ -N / m`
    rintro ⟨c, hc⟩
    refine ⟨fun _ ↦ -(N : ℝ) / m, fun θ p ↦ ?_⟩
    rw [hformula]
    have hR_nn : 0 ≤ orderParam θ := orderParam_nonneg θ
    have hR_le2 : orderParam θ ≤ 2 := orderParam_le_two θ
    rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
    · -- At `R(θ) = 0`, every `cos (θ i) = -1`, so `sin (θ i) = 0` and `S(θ, p) = 0`
      have hS0 : weightedSinMomentum θ p = 0 := by
        unfold weightedSinMomentum
        suffices hsum0 : ∑ i : Fin N, p i * Real.sin (θ i) = 0 by rw [hsum0, mul_zero]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hcos_eq : Real.cos (θ i) = -1 := by
          by_contra hne
          have hgt : 0 < 1 + Real.cos (θ i) := by
            have := Real.neg_one_le_cos (θ i)
            linarith [lt_of_le_of_ne this (Ne.symm hne)]
          have hsum_pos : 0 < ∑ j : Fin N, (1 + Real.cos (θ j)) :=
            Finset.sum_pos' (fun j _ ↦ by linarith [Real.neg_one_le_cos (θ j)])
              ⟨i, Finset.mem_univ i, hgt⟩
          have hR_gt : 0 < orderParam θ := by
            rw [orderParam_def]; positivity
          linarith
        have hsin0 : Real.sin (θ i) = 0 := by
          have hsc := Real.sin_sq_add_cos_sq (θ i)
          rw [hcos_eq] at hsc
          have : (Real.sin (θ i)) ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.mp this
        rw [hsin0, mul_zero]
      rw [hS0, mul_zero, sub_zero]
    · rcases eq_or_lt_of_le hR_le2 with hR2 | hR_lt2
      · -- At `R(θ) = 2`, every `cos (θ i) = 1`, so `sin (θ i) = 0` and `S(θ, p) = 0`
        have hS0 : weightedSinMomentum θ p = 0 := by
          unfold weightedSinMomentum
          suffices hsum0 : ∑ i : Fin N, p i * Real.sin (θ i) = 0 by rw [hsum0, mul_zero]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hcos_eq : Real.cos (θ i) = 1 := by
            by_contra hne
            have hlt : 1 + Real.cos (θ i) < 2 := by
              have := Real.cos_le_one (θ i)
              linarith [lt_of_le_of_ne this hne]
            have hsum_lt : ∑ j : Fin N, (1 + Real.cos (θ j)) < 2 * (N : ℝ) := by
              have h1 := Finset.sum_lt_sum
                (f := fun j : Fin N ↦ 1 + Real.cos (θ j)) (g := fun _ : Fin N ↦ (2 : ℝ))
                (fun j _ ↦ by linarith [Real.cos_le_one (θ j)]) ⟨i, Finset.mem_univ i, hlt⟩
              simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_comm] using h1
            have hR_lt : orderParam θ < 2 := by
              rw [orderParam_def]
              rw [one_div, inv_mul_lt_iff₀ hN_pos]
              linarith
            linarith
          have hsin0 : Real.sin (θ i) = 0 := by
            have hsc := Real.sin_sq_add_cos_sq (θ i)
            rw [hcos_eq] at hsc
            have : (Real.sin (θ i)) ^ 2 = 0 := by linarith
            exact sq_eq_zero_iff.mp this
          rw [hsin0, mul_zero]
        rw [hS0, mul_zero, sub_zero]
      · -- For `R(θ) ∈ (0, 2)`, `h` is constant on a neighborhood of `R(θ)`, so `h'(R(θ)) = 0`
        have heq_nhds : h =ᶠ[nhds (orderParam θ)] fun _ ↦ c := by
          filter_upwards [Ioo_mem_nhds hR_pos hR_lt2] with r hr
          exact hc r ⟨hr.1.le, hr.2.le⟩
        have hh'_eq : h' (orderParam θ) = 0 := by
          have hd1 := (hh_deriv (orderParam θ) hR_nn).congr_of_eventuallyEq heq_nhds.symm
          exact hd1.unique (hasDerivAt_const (orderParam θ) c)
        rw [hh'_eq, zero_div, zero_mul, sub_zero]

/-! ### Critical Coupling Strength and Open Conjectures (Sections 6.2 and 7) -/

/-- Critical coupling strength $\kappa_c(\mathcal{V}) := \inf\{\kappa \ge 0 \mid \exists
\Theta^\infty \in \mathbb{R}^N, F_{\mathcal{V},\kappa}(\Theta^\infty) = 0\}$ above which
phase-locked equilibria exist for the first-order Winfree model. -/
@[expose] noncomputable def criticalCouplingStrength {N : ℕ} (ν : Fin N → ℝ) : ℝ :=
  sInf {κ : ℝ | 0 ≤ κ ∧ ∃ θInf : Fin N → ℝ, ∀ i : Fin N, winfreeField ν κ θInf i = 0}

/-- Upper bound $\kappa_c(\mathcal{V}) \le \|\mathcal{V}\|_\infty$ for $N > 0$: for any
$\kappa \ge \|\mathcal{V}\|_\infty$, an equilibrium $\Theta^\infty \in [-\pi/2, \pi/2]^N$ exists
by the Intermediate Value Theorem applied to the self-consistent order-parameter map
$r \mapsto \frac{1}{N}\sum_{i=1}^N (1 + \sqrt{1 - (\nu_i / (\kappa r))^2})$ on $[1, 2]$. -/
theorem criticalCouplingStrength_le_norm {N : ℕ} (hN : 0 < N) (ν : Fin N → ℝ) :
    criticalCouplingStrength ν ≤ ‖ν‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hν0 : ‖ν‖ = 0
  · rw [hν0]
    refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, fun _ ↦ 0, fun i ↦ ?_⟩
    have hνi : ν i = 0 := by simpa [hν0] using norm_le_pi_norm ν i
    simp [winfreeField_apply, hνi]
  · have hν_pos : 0 < ‖ν‖ := lt_of_le_of_ne (norm_nonneg ν) (Ne.symm hν0)
    let κ : ℝ := ‖ν‖
    let Φ : ℝ → ℝ := fun r ↦
      (1 / (N : ℝ)) * ∑ i : Fin N, (1 + Real.sqrt (1 - (ν i / (κ * r)) ^ 2))
    have hΦ_cont : ContinuousOn Φ (Set.Icc (1 : ℝ) 2) := by
      unfold Φ
      refine continuousOn_const.mul ?_
      refine Finset.induction_on Finset.univ continuousOn_const fun i s his ih ↦ ?_
      simp only [Finset.sum_insert his]
      refine (continuousOn_const.add ?_).add ih
      refine Real.continuous_sqrt.comp_continuousOn ?_
      refine continuousOn_const.sub ?_
      refine ContinuousOn.pow ?_ 2
      exact continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun r hr ↦ by
        have := hr.1; positivity
    have hΦ_ge1 : 1 ≤ Φ 1 := by
      unfold Φ
      have hterm : ∀ i : Fin N, 1 ≤ 1 + Real.sqrt (1 - (ν i / (κ * 1)) ^ 2) := fun i ↦ by
        linarith [Real.sqrt_nonneg (1 - (ν i / (κ * 1)) ^ 2)]
      have hsum : (N : ℝ) ≤ ∑ i : Fin N, (1 + Real.sqrt (1 - (ν i / (κ * 1)) ^ 2)) := by
        calc (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∑ i : Fin N, (1 + Real.sqrt (1 - (ν i / (κ * 1)) ^ 2)) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
      calc (1 : ℝ) = (1 / (N : ℝ)) * (N : ℝ) := by field_simp [hN_pos.ne']
        _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (1 + Real.sqrt (1 - (ν i / (κ * 1)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
    have hΦ_le2 : Φ 2 ≤ 2 := by
      unfold Φ
      have hterm : ∀ i : Fin N, 1 + Real.sqrt (1 - (ν i / (κ * 2)) ^ 2) ≤ 2 := fun i ↦ by
        have hsq_nn : 0 ≤ (ν i / (κ * 2)) ^ 2 := sq_nonneg _
        have hsqrt_le : Real.sqrt (1 - (ν i / (κ * 2)) ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
        linarith
      have hsum : ∑ i : Fin N, (1 + Real.sqrt (1 - (ν i / (κ * 2)) ^ 2)) ≤ 2 * (N : ℝ) := by
        calc ∑ i : Fin N, (1 + Real.sqrt (1 - (ν i / (κ * 2)) ^ 2))
            ≤ ∑ _i : Fin N, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = 2 * (N : ℝ) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]
      calc (1 / (N : ℝ)) * ∑ i : Fin N, (1 + Real.sqrt (1 - (ν i / (κ * 2)) ^ 2))
          ≤ (1 / (N : ℝ)) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 := by field_simp [hN_pos.ne']
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (Φ 2 - 2) (Φ 1 - 1) := ⟨by linarith, by linarith⟩
    obtain ⟨r_star, hr_star, hr_eq⟩ :=
      intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
        (hΦ_cont.sub continuousOn_id) hzero_mem
    simp only [Pi.sub_apply, id_eq] at hr_eq
    have hΦ_r : Φ r_star = r_star := by linarith
    let θInf : Fin N → ℝ := fun i ↦ Real.arcsin (ν i / (κ * r_star))
    have harg_le1 : ∀ i : Fin N, |ν i / (κ * r_star)| ≤ 1 := by
      intro i
      have hkr_pos : 0 < κ * r_star := mul_pos hν_pos (by linarith [hr_star.1])
      rw [abs_div, abs_of_pos hkr_pos, div_le_one hkr_pos]
      have hνi : |ν i| ≤ κ := by
        simpa [κ, Real.norm_eq_abs] using norm_le_pi_norm ν i
      nlinarith [hr_star.1]
    have hR_θInf : orderParam θInf = r_star := by
      rw [← hΦ_r, orderParam_def]
      dsimp [Φ]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      exact Real.cos_arcsin (ν i / (κ * r_star))
    refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hν_pos.le, θInf, fun i ↦ ?_⟩
    rw [winfreeField_apply, hR_θInf]
    have h1 := abs_le.mp (harg_le1 i)
    rw [Real.sin_arcsin h1.1 h1.2]
    have hr_pos : 0 < r_star := by linarith [hr_star.1]
    dsimp [κ]
    field_simp [hν_pos.ne', hr_pos.ne']
    ring

/-- **Refined Lyapunov conjecture**:
For every $N > 0$, natural frequencies $\mathcal{V} \in \mathbb{R}^N$, coupling strength
$\kappa > \kappa_c(\mathcal{V})$, inertia $m > 0$, and compact velocity-cylinder radius
$\lambda > 0$ ($\mathcal{M} = \mathbb{T}^N \times \overline{B_\lambda}$),
there exist constants $C_1, C_2 > 0$ and a torus-periodic $C^1$ Lyapunov functional
$\mathcal{L} : \mathbb{R}^N \times \mathbb{R}^N \to \mathbb{R}$ ($2\pi$-periodic in every phase
coordinate $\theta_i$) such that along every solution $\Theta(t)$ to the inertial Winfree system
with $\|\Omega^0\|_\infty + \|\mathcal{V}\|_\infty + 2\kappa \le \lambda$,
$$
-C_1 \|\dot{\Theta}(t)\|_\infty^2 \le \frac{d}{dt} \mathcal{L}(\Theta(t), \dot{\Theta}(t))
\le -C_2 \|\dot{\Theta}(t)\|_\infty^2 \qquad \text{for all } t \ge 0.
$$ -/
@[expose] def RefinedLyapunovConjecture : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (ν : Fin N → ℝ) (κ m lam : ℝ),
    criticalCouplingStrength ν < κ → 0 < m → 0 < lam →
    ∃ (C₁ C₂ : ℝ) (L : (Fin N → ℝ) → (Fin N → ℝ) → ℝ),
      0 < C₁ ∧ 0 < C₂ ∧
      ContDiff ℝ 1 (Function.uncurry L) ∧
      (∀ (θ p : Fin N → ℝ) (i : Fin N),
        L (Function.update θ i (θ i + 2 * Real.pi)) p = L θ p) ∧
      ∀ (θ₀ ω₀ : Fin N → ℝ) (θ : ℝ → Fin N → ℝ),
        ‖ω₀‖ + ‖ν‖ + 2 * κ ≤ lam →
        IsInertialWinfreeSol ν κ m θ₀ ω₀ θ →
        ∀ t ≥ 0, ∃ dL : ℝ,
          HasDerivAt (fun s : ℝ ↦ L (θ s) (deriv θ s)) dL t ∧
          -C₁ * ‖deriv θ t‖ ^ 2 ≤ dL ∧ dL ≤ -C₂ * ‖deriv θ t‖ ^ 2

/-- **$R_0$-independent pathwise synchronization conjecture**:
There exist absolute constants $a, b, c > 0$ (independent of $N$, $\mathcal{V}$, $\kappa$, $m$,
and initial data) such that whenever $N > 0$, $\kappa > 0$, $m > 0$, and
$$
\frac{\|\mathcal{V}\|_\infty}{\kappa} < a,\qquad
m \kappa < b,\qquad
\frac{\|\Omega^0\|_\infty}{\kappa} < c,
$$
every solution $\Theta(t)$ to the inertial Winfree system exhibits oscillator death
(`HasOscillatorDeath θ`). -/
@[expose] def UniformPathwiseSyncConjecture : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    ∀ (N : ℕ), 0 < N → ∀ (ν θ₀ ω₀ : Fin N → ℝ) (κ m : ℝ) (θ : ℝ → Fin N → ℝ),
      0 < κ → 0 < m →
      ‖ν‖ / κ < a →
      m * κ < b →
      ‖ω₀‖ / κ < c →
      IsInertialWinfreeSol ν κ m θ₀ ω₀ θ →
      HasOscillatorDeath θ

/-- **Large inertia and large initial velocity synchronization conjecture**:
For every $N > 0$, intrinsic velocities $\mathcal{V} \in \mathbb{R}^N$, coupling strength
$\kappa \ge \kappa_c(\mathcal{V})$ with $\kappa \ge 0$, any initial data
$(\Theta^0, \Omega^0) \in \mathbb{R}^N \times \mathbb{R}^N$, and any positive inertia $m > 0$,
the solution $\Theta(t)$ to the inertial Winfree system exhibits oscillator death
(`HasOscillatorDeath θ`). -/
@[expose] def LargeInertiaGlobalSyncConjecture : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (ν θ₀ ω₀ : Fin N → ℝ) (κ m : ℝ) (θ : ℝ → Fin N → ℝ),
    0 ≤ κ → criticalCouplingStrength ν ≤ κ → 0 < m →
    IsInertialWinfreeSol ν κ m θ₀ ω₀ θ →
    HasOscillatorDeath θ

/-- `LargeInertiaGlobalSyncConjecture` implies `UniformPathwiseSyncConjecture`, since
$\kappa_c(\mathcal{V}) \le \|\mathcal{V}\|_\infty$. -/
theorem largeInertiaGlobalSync_implies_uniformPathwiseSync
    (hsharp : LargeInertiaGlobalSyncConjecture) :
    UniformPathwiseSyncConjecture := by
  refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one,
    fun N hN ν θ₀ ω₀ κ m θ hκ hm hν _ _ hθ ↦ ?_⟩
  have hν_lt_κ : ‖ν‖ < κ := by
    have := (div_lt_iff₀ hκ).mp hν
    linarith
  have hκc : criticalCouplingStrength ν ≤ κ :=
    (criticalCouplingStrength_le_norm hN ν).trans hν_lt_κ.le
  exact hsharp N hN ν θ₀ ω₀ κ m θ hκ.le hκc hm hθ

end Papers.arxiv_2605_01695
