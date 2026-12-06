/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "Gradient
   estimates and Liouville-type theorems for the semilinear elliptic equation involving the
   nonlinear gradient source", arXiv:2609.13738 (v1), https://arxiv.org/abs/2609.13738. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13738.Cutoff
public import Papers.arxiv_2609_13738.DifferentialInequalities

import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Subcritical Local Gradient Estimates and Liouville Theorem in `G_1` (`arXiv:2609.13738` v1)

This module formalizes Section 3.1.1 (`lem:p>N+3,q<2p/(p+1)` and `theorem:p>N+3,q<1`)
of Liang–Zhang (`arXiv:2609.13738` v1, `CC BY 4.0`), covering the parameter region
`G_1 = {(p, q) | p ≥ (N + 3) / (N - 1), q < 2p / (p + 1)}`:

1. `Papers.arxiv_2609_13738.g1SmallConst`: explicit smallness constant `c_{N, p, q} > 0`.
2. `Papers.arxiv_2609_13738.lem_G1_ineq`: pointwise differential inequality
   (`lem:p>N+3,q<2p/(p+1)`) for `z = u^α w η` on `{x ∈ B_{3R/4} | z(x) > 0}`.
3. `Papers.arxiv_2609_13738.theorem_G1` (and standalone projections `theorem_G1_estimate`,
   `theorem_G1_liouville`): local gradient estimate on proper domains `Ω ≠ ⊤` and Liouville
   nonexistence on `ℝ^N` for bounded positive solutions (`u ≤ c M^{2/(2p - (p+1)q)}`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section ConstantsAndParameters

/-- Young absorption constant `C₁(p, q)` used for `q < 1` in `G_1`. -/
@[expose]
def g1C1 (p q : ℝ) : ℝ :=
  if q < 1 then (1 - q) / (2 - q) * (6 * p) ^ ((2 - q) / (1 - q)) else 0

/-- Young absorption constant `C₂(N, q) = 4 N (q - (N + 1) / N)²` in `G_1`. -/
@[expose]
def g1C2 (N : ℕ) (q : ℝ) : ℝ :=
  4 * (N : ℝ) * (q - ((N : ℝ) + 1) / (N : ℝ)) ^ 2

/-- Positive total absorption constant `C_tot = C₁ + C₂ + 1` ensuring `β > 1`. -/
@[expose]
def g1Ctot (N : ℕ) (p q : ℝ) : ℝ :=
  g1C1 p q + g1C2 N q + 1

/-- Exponent `β = 1 + 2 / C_tot` solving `2 (f'' / f')' + C_tot (f'' / f')² = 0`. -/
@[expose]
def g1Beta (N : ℕ) (p q : ℝ) : ℝ :=
  1 + 2 / g1Ctot N p q

/-- Auxiliary constant `K₁(N, p, q)` arising from Young's inequality when `1 < q`. -/
@[expose]
def g1K1 (N : ℕ) (p q : ℝ) : ℝ :=
  ((q - 1) / q) * (6 * p) ^ (q / (q - 1)) * (4 * (N : ℝ) / q) ^ ((q - 1)⁻¹)

/-- Explicit smallness constant `c_{N, p, q} > 0` for `u ≤ c M^{2/(2p-(p+1)q)}` in `G_1`. -/
@[expose]
def g1SmallConst (N : ℕ) (p q : ℝ) : ℝ :=
  let β := g1Beta N p q
  let Ctot := g1Ctot N p q
  let E := 2 * p - (p + 1) * q
  if q < 1 then
    ((2 - q) * (4 * (N : ℝ))⁻¹ * (2 * β) ^ (2 * q - 2) * Ctot ^ (2 * q - 2)) ^ E⁻¹
  else if q = 1 then
    ((24 * (N : ℝ) * p)⁻¹) ^ E⁻¹
  else
    (((N : ℝ) * g1K1 N p q) ^ (-(q - 1))) ^ E⁻¹

private lemma inG1_params {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG1 N p q) :
    (0 : ℝ) < N ∧ 1 < p ∧ q < 2 ∧ 1 < 3 - q ∧ 0 < 2 * p - (p + 1) * q ∧
      2 * p + (2 * (N : ℝ) + 2) / (N : ℝ) ≤ 6 * p := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hcrit : (1 : ℝ) < ((N : ℝ) + 3) / ((N : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hp1 : 1 < p := lt_of_lt_of_le hcrit hpq.1
  have hq2 : q < 2 := lt_trans hpq.2 (by rw [div_lt_iff₀ (by linarith)]; linarith)
  have hE : 0 < 2 * p - (p + 1) * q := by
    have := (lt_div_iff₀ (by linarith : 0 < p + 1)).1 hpq.2
    linarith
  have hN_bound : (2 * (N : ℝ) + 2) / (N : ℝ) ≤ 3 := by rw [div_le_iff₀ hN_pos]; linarith
  exact ⟨hN_pos, hp1, hq2, by linarith, hE, by linarith⟩

private lemma g1Ctot_ge_one {N : ℕ} {p q : ℝ} (hp : 1 < p) :
    0 ≤ g1C1 p q ∧ 0 ≤ g1C2 N q ∧ 1 ≤ g1Ctot N p q ∧ 1 < g1Beta N p q := by
  have hC1 : 0 ≤ g1C1 p q := by
    unfold g1C1
    split_ifs with hq
    · have h1q : 0 < 1 - q := sub_pos.2 hq
      have h2q : 0 < 2 - q := by linarith
      have h6p : 0 < 6 * p := by linarith
      positivity
    · exact le_rfl
  have hC2 : 0 ≤ g1C2 N q := by unfold g1C2; positivity
  have hCtot : 1 ≤ g1Ctot N p q := by unfold g1Ctot; linarith
  have hβ : 1 < g1Beta N p q := by
    unfold g1Beta; linarith [div_pos zero_lt_two (lt_of_lt_of_le zero_lt_one hCtot)]
  exact ⟨hC1, hC2, hCtot, hβ⟩

private lemma g1K1_pos {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    0 < g1K1 N p q := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq
  have h6p : 0 < 6 * p := by linarith
  unfold g1K1; positivity

theorem g1SmallConst_pos {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG1 N p q) :
    0 < g1SmallConst N p q := by
  obtain ⟨hN_pos, hp1, hq2, _, hE_pos, _⟩ := inG1_params hN hpq
  have hB := g1Ctot_ge_one (N := N) (q := q) hp1
  have hβ_pos : 0 < g1Beta N p q := lt_trans zero_lt_one hB.2.2.2
  have hC_pos : 0 < g1Ctot N p q := lt_of_lt_of_le zero_lt_one hB.2.2.1
  unfold g1SmallConst; dsimp only
  split_ifs with hq1 hq_eq
  · have h2q : 0 < 2 - q := sub_pos.2 hq2; positivity
  · have hp_pos : 0 < p := lt_trans zero_lt_one hp1; positivity
  · have hK := g1K1_pos hN hp1 (lt_of_le_of_ne (not_lt.1 hq1) (Ne.symm hq_eq))
    positivity

private lemma alpha_range_props {N : ℕ} (hN : 2 ≤ N) {q α : ℝ} (hq : q < 2)
    (hα_lo : max (-(3 * (N : ℝ))⁻¹) (-4 / (3 - q)) < α) (hα_hi : α < 0) :
    0 < α + 2 ∧ α * (α + 1) < 0 ∧ (N : ℝ) * α ^ 2 + α * (α + 1) / 2 < 0 ∧
      0 < (α * (3 - q) + 4) / 2 ∧ (α * (3 - q) + 4) / 2 < 2 ∧
      0 < (α + 4) / 2 ∧ (α + 4) / 2 < 2 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h3N_pos : (0 : ℝ) < 3 * (N : ℝ) := by linarith
  have h3q_pos : 0 < 3 - q := by linarith
  have hα_3N : -(3 * (N : ℝ))⁻¹ < α := lt_of_le_of_lt (le_max_left _ _) hα_lo
  have hα_3q : -4 / (3 - q) < α := lt_of_le_of_lt (le_max_right _ _) hα_lo
  have hα_neg16 : -((1 : ℝ) / 6) < α := by
    have : (3 * (N : ℝ))⁻¹ ≤ (1 : ℝ) / 6 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  have hprod : α * (α + 1) < 0 := mul_neg_of_neg_of_pos hα_hi (by linarith)
  have hNα : (N : ℝ) * α ^ 2 + α * (α + 1) / 2 < 0 := by
    have h1 : -1 < 3 * (N : ℝ) * α := by
      have := mul_lt_mul_of_pos_left hα_3N h3N_pos
      rwa [mul_neg, mul_inv_cancel₀ h3N_pos.ne'] at this
    have h2 : 3 * (N : ℝ) * α ≤ (2 * (N : ℝ) + 1) * α :=
      mul_le_mul_of_nonpos_right (by linarith) hα_hi.le
    have h4 : α * ((2 * (N : ℝ) + 1) * α + 1) < 0 := mul_neg_of_neg_of_pos hα_hi (by linarith)
    linarith
  have hα3q : -4 < α * (3 - q) := by
    have := mul_lt_mul_of_pos_right hα_3q h3q_pos
    rwa [div_mul_cancel₀ _ h3q_pos.ne'] at this
  have hα3q_neg : α * (3 - q) < 0 := mul_neg_of_neg_of_pos hα_hi h3q_pos
  exact ⟨by linarith, hprod, hNα, by linarith, by linarith, by linarith, by linarith⟩

end ConstantsAndParameters

section AuxFunctionProperties

private lemma f_derivs_and_bounds {m β Ctot s : ℝ} (hm : 0 < m) (hβ : 1 < β)
    (hC_pos : 0 < Ctot) (hβ_eq : β - 1 = 2 / Ctot) (hs_ge : 1 ≤ s + 1)
    (hs_le : s + 1 ≤ 2 ^ (β⁻¹)) :
    let f : ℝ → ℝ := fun t ↦ m * (t + 1) ^ β - 2 * m;
    ContDiffAt ℝ 3 f s ∧
      m * β ≤ deriv f s ∧ deriv f s ≤ 2 * β * m ∧ 0 < deriv (deriv f) s ∧
      Ctot⁻¹ ≤ deriv (deriv f) s / deriv f s ∧ deriv (deriv f) s / deriv f s ≤ β - 1 ∧
      2 * deriv (fun t ↦ deriv (deriv f) t / deriv f t) s +
        Ctot * (deriv (deriv f) s / deriv f s) ^ 2 = 0 := by
  intro f
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  have hβ1_pos : 0 < β - 1 := sub_pos.2 hβ
  have hs_pos : 0 < s + 1 := lt_of_lt_of_le zero_lt_one hs_ge
  have hnhds : ∀ᶠ t in 𝓝 s, 0 < t + 1 :=
    (isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds hs_pos
  have hcd : ContDiffAt ℝ 3 f s := by
    have hpow : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t + 1) ^ β) s :=
      (Real.contDiffAt_rpow_const_of_ne (p := β) hs_pos.ne').comp s
        (contDiff_id.add contDiff_const).contDiffAt
    exact ((contDiffAt_const.mul hpow).sub contDiffAt_const).of_le (by simp)
  have hd1_eq : deriv f =ᶠ[𝓝 s] fun t ↦ m * β * (t + 1) ^ (β - 1) := by
    filter_upwards [hnhds] with t ht
    have h1 : HasDerivAt (fun r : ℝ ↦ (r + 1) ^ β) (β * (t + 1) ^ (β - 1)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (Real.hasDerivAt_rpow_const (p := β) (Or.inl ht.ne')).comp t
          ((hasDerivAt_id t).add_const (1 : ℝ))
    rw [((h1.const_mul m).sub_const (2 * m)).deriv, mul_assoc]
  have hd1_s : deriv f s = m * β * (s + 1) ^ (β - 1) := hd1_eq.self_of_nhds
  have hd1_ge : m * β ≤ deriv f s := by
    rw [hd1_s]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hs_ge hβ1_pos.le)
  have hd1_le : deriv f s ≤ 2 * β * m := by
    rw [hd1_s]
    have hpow_le : (s + 1) ^ (β - 1) ≤ 2 := by
      calc (s + 1) ^ (β - 1) ≤ (2 ^ (β⁻¹)) ^ (β - 1) :=
            Real.rpow_le_rpow hs_pos.le hs_le hβ1_pos.le
        _ = 2 ^ (β⁻¹ * (β - 1)) := by rw [← Real.rpow_mul zero_le_two]
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two
            (by rw [inv_mul_le_iff₀ hβ_pos]; linarith)
        _ = 2 := Real.rpow_one 2
    calc m * β * (s + 1) ^ (β - 1) ≤ m * β * 2 := by gcongr
      _ = 2 * β * m := by ring
  have hd2_eq : deriv (deriv f) =ᶠ[𝓝 s] fun t ↦ m * β * (β - 1) * (t + 1) ^ (β - 2) := by
    filter_upwards [hd1_eq.eventuallyEq_nhds, hnhds] with t ht_eq ht
    have h1 : HasDerivAt (fun r : ℝ ↦ (r + 1) ^ (β - 1)) ((β - 1) * (t + 1) ^ (β - 2)) t := by
      have h0 : HasDerivAt (fun r : ℝ ↦ (r + 1) ^ (β - 1))
          ((β - 1) * (t + 1) ^ (β - 1 - 1)) t := by
        simpa only [Function.comp_def, id_eq, mul_one] using
          (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl ht.ne')).comp t
            ((hasDerivAt_id t).add_const (1 : ℝ))
      exact h0.congr_deriv (by rw [show β - 1 - 1 = β - 2 by ring])
    rw [ht_eq.deriv_eq, (h1.const_mul (m * β)).deriv]; ring
  have hd2_pos : 0 < deriv (deriv f) s := by rw [hd2_eq.self_of_nhds]; positivity
  have hratio_eq : (fun t ↦ deriv (deriv f) t / deriv f t) =ᶠ[𝓝 s]
      fun t ↦ (β - 1) * (t + 1)⁻¹ := by
    filter_upwards [hd1_eq, hd2_eq, hnhds] with t ht1 ht2 ht
    rw [ht1, ht2]
    have hsub : (t + 1) ^ (β - 2) / (t + 1) ^ (β - 1) = (t + 1)⁻¹ := by
      rw [← Real.rpow_sub ht, show β - 2 - (β - 1) = -1 by ring, Real.rpow_neg_one]
    calc m * β * (β - 1) * (t + 1) ^ (β - 2) / (m * β * (t + 1) ^ (β - 1))
        = (β - 1) * ((t + 1) ^ (β - 2) / (t + 1) ^ (β - 1)) := by
          field_simp [hm.ne', hβ_pos.ne']
      _ = (β - 1) * (t + 1)⁻¹ := by rw [hsub]
  have hratio_s : deriv (deriv f) s / deriv f s = (β - 1) * (s + 1)⁻¹ := hratio_eq.self_of_nhds
  have hs_le2 : s + 1 ≤ 2 := hs_le.trans
    ((Real.rpow_le_rpow_of_exponent_le one_le_two (inv_le_one_of_one_le₀ hβ.le)).trans_eq
      (Real.rpow_one 2))
  have hratio_ge : Ctot⁻¹ ≤ deriv (deriv f) s / deriv f s := by
    rw [hratio_s, hβ_eq]
    have hinv_ge : (2 : ℝ)⁻¹ ≤ (s + 1)⁻¹ := (inv_le_inv₀ zero_lt_two hs_pos).2 hs_le2
    calc Ctot⁻¹ = (2 / Ctot) * 2⁻¹ := by ring
      _ ≤ (2 / Ctot) * (s + 1)⁻¹ := by gcongr
  have hratio_le : deriv (deriv f) s / deriv f s ≤ β - 1 := by
    rw [hratio_s]
    exact mul_le_of_le_one_right hβ1_pos.le (inv_le_one_of_one_le₀ hs_ge)
  have hode : 2 * deriv (fun t ↦ deriv (deriv f) t / deriv f t) s +
      Ctot * (deriv (deriv f) s / deriv f s) ^ 2 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t + 1)⁻¹) (-((s + 1)⁻¹ ^ 2)) s := by
      simpa only [Function.comp_def, id_eq, mul_one, inv_pow] using
        (hasDerivAt_inv hs_pos.ne').comp s ((hasDerivAt_id s).add_const (1 : ℝ))
    have hderiv_s : deriv (fun t ↦ deriv (deriv f) t / deriv f t) s =
        -(β - 1) * (s + 1)⁻¹ ^ 2 := by
      rw [hratio_eq.deriv_eq, (h1.const_mul (β - 1)).deriv]; ring
    rw [hderiv_s, hratio_s, show Ctot = 2 / (β - 1) by rw [hβ_eq]; field_simp [hC_pos.ne']]
    field_simp [hβ1_pos.ne']; ring
  exact ⟨hcd, hd1_ge, hd1_le, hd2_pos, hratio_ge, hratio_le, hode⟩

private lemma v_bounds_and_rel {N : ℕ} {m β : ℝ} (hm : 0 < m) (hβ : 1 < β)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u Ω) (hu_pos : ∀ y ∈ (Ω : Set _), 0 < u y)
    (hu_le : ∀ y ∈ (Ω : Set _), u y ≤ m) :
    let f : ℝ → ℝ := fun s ↦ m * (s + 1) ^ β - 2 * m;
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (2 - u y / m) ^ (β⁻¹) - 1;
    ContDiffOn ℝ 1 v Ω ∧
      (∀ y ∈ (Ω : Set _), 1 ≤ v y + 1 ∧ v y + 1 ≤ 2 ^ (β⁻¹) ∧ -f (v y) = u y) ∧
      (∀ y ∈ (Ω : Set _), ∇ u y = (-deriv f (v y)) • ∇ v y) := by
  intro f v
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  have h2u_ge : ∀ y ∈ (Ω : Set _), 1 ≤ 2 - u y / m := fun y hy ↦ by
    linarith [(div_le_one hm).2 (hu_le y hy)]
  have hv_c1 : ContDiffOn ℝ 1 v Ω := fun y hy ↦ by
    have h2u_at : ContDiffAt ℝ 1 (fun z ↦ 2 - u z / m) y :=
      contDiffAt_const.sub ((hu_c1.contDiffAt (Ω.isOpen.mem_nhds hy)).div_const m)
    exact (((Real.contDiffAt_rpow_const_of_ne (p := β⁻¹)
      (by linarith [h2u_ge y hy])).comp y h2u_at).sub contDiffAt_const).contDiffWithinAt
  have hv_vals : ∀ y ∈ (Ω : Set _), 1 ≤ v y + 1 ∧ v y + 1 ≤ 2 ^ (β⁻¹) ∧ -f (v y) = u y := by
    intro y hy
    have hge1 : 1 ≤ 2 - u y / m := h2u_ge y hy
    have hle2 : 2 - u y / m ≤ 2 := by linarith [div_pos (hu_pos y hy) hm]
    have hpos : 0 < 2 - u y / m := lt_of_lt_of_le zero_lt_one hge1
    have hv1 : v y + 1 = (2 - u y / m) ^ (β⁻¹) := by simp [v]
    refine ⟨?_, ?_, ?_⟩
    · rw [hv1]; exact Real.one_le_rpow hge1 (inv_nonneg.2 hβ_pos.le)
    · rw [hv1]; exact Real.rpow_le_rpow hpos.le hle2 (inv_nonneg.2 hβ_pos.le)
    · simp only [f, hv1, ← Real.rpow_mul hpos.le, inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one]
      field_simp [hm.ne']; ring
  have hgrad_rel : ∀ y ∈ (Ω : Set _), ∇ u y = (-deriv f (v y)) • ∇ v y := by
    intro y hy
    have huv : u =ᶠ[𝓝 y] fun z ↦ -f (v z) := by
      filter_upwards [Ω.isOpen.mem_nhds hy] with z hz
      exact (hv_vals z hz).2.2.symm
    have h1 : ∇ u y = ∇ (fun z ↦ -f (v z)) y := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u y) =
        (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun z ↦ -f (v z)) y)
      rw [huv.fderiv_eq]
    have hvy_pos : 0 < v y + 1 := lt_of_lt_of_le zero_lt_one (hv_vals y hy).1
    have hf_diff : DifferentiableAt ℝ (fun s ↦ -f s) (v y) := by
      have hpow : ContDiffAt ℝ 1 (fun s : ℝ ↦ (s + 1) ^ β) (v y) :=
        (Real.contDiffAt_rpow_const_of_ne (p := β) hvy_pos.ne').comp (v y)
          (contDiff_id.add contDiff_const).contDiffAt
      exact ((contDiffAt_const.mul hpow).sub contDiffAt_const).neg.differentiableAt one_ne_zero
    have hfd : HasDerivAt (fun s ↦ -f s) (-deriv f (v y)) (v y) := by
      simpa using hf_diff.hasDerivAt
    have hv_diff : DifferentiableAt ℝ v y :=
      (hv_c1.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hy)
    have h2 := (hfd.comp_hasGradientAt hv_diff.hasGradientAt).gradient
    simpa only [Function.comp_def] using h1.trans h2
  exact ⟨hv_c1, hv_vals, hgrad_rel⟩

private lemma v_contDiffAt_three {N : ℕ} {m β : ℝ} (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu_c3 : ContDiffAt ℝ 3 u x) (hu_le : u x ≤ m) :
    ContDiffAt ℝ 3 (fun y ↦ (2 - u y / m) ^ (β⁻¹) - 1) x := by
  have h2u_pos : 0 < 2 - u x / m := by linarith [(div_le_one hm).2 hu_le]
  exact ((Real.contDiffAt_rpow_const_of_ne (p := β⁻¹) h2u_pos.ne').comp x
    (contDiffAt_const.sub (hu_c3.div_const m))).sub contDiffAt_const

private lemma grad_u_ne_zero_of_w_pos {N : ℕ} {f' : ℝ} {gu gv : EuclideanSpace ℝ (Fin N)}
    (hf' : f' ≠ 0) (hw : 0 < ‖gv‖ ^ 2) (hrel : gu = (-f') • gv) : gu ≠ 0 := fun h0 ↦ by
  rw [h0, eq_comm, smul_eq_zero] at hrel
  have hrv : gv = 0 := hrel.resolve_left (neg_ne_zero.2 hf')
  rw [hrv, norm_zero, zero_pow two_ne_zero] at hw
  exact lt_irrefl 0 hw

private lemma grad_rpow_add_two_half {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu_pos : 0 < u x) (hu_diff : DifferentiableAt ℝ u x)
    (α : ℝ) :
    ∇ (fun y ↦ u y ^ ((α + 2) / 2)) x = (((α + 2) / 2) * u x ^ (α / 2)) • ∇ u x := by
  simpa only [Function.comp_def, show (α + 2) / 2 - 1 = α / 2 by ring] using
    ((Real.hasDerivAt_rpow_const (p := (α + 2) / 2)
      (Or.inl hu_pos.ne')).comp_hasGradientAt hu_diff.hasGradientAt).gradient

end AuxFunctionProperties

section PureAlgebraicBounds

private lemma rpow_sq_two {x a : ℝ} (hx : 0 ≤ x) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx]; push_cast; ring_nf

private lemma inv_sq_eq_rpow_neg_two {x : ℝ} (hx : 0 ≤ x) : x⁻¹ ^ 2 = x ^ (-2 : ℝ) := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast, inv_pow]

private lemma rpow_two_mul_neg_two {x : ℝ} (hx : 0 < x) : x ^ 2 * x ^ (-2 : ℝ) = 1 := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; simp

private lemma expand_neg_laplacian_v_sq {N : ℕ} (hN_pos : (0 : ℝ) < N)
    {M p q u f' f'' w η : ℝ} (hM : 0 ≤ M) (hu : 0 < u) (hf' : 0 < f')
    (hw : 0 < w) (hη : 0 ≤ η) :
    -((N : ℝ))⁻¹ * (-(u ^ p / f') - M * (|f'| ^ q / f') * w ^ (q / 2) + (f'' / f') * w) ^ 2 * η ≤
      -(M ^ 2 / (N : ℝ)) * f' ^ (2 * q - 2) * w ^ q * η -
      ((N : ℝ))⁻¹ * (u ^ (2 * p) / f' ^ 2) * η +
      (2 / (N : ℝ)) * (f'' * u / f' ^ 2) * u ^ (p - 1) * w * η +
      (2 / (N : ℝ)) * M * f' ^ (q - 2) * f'' * w ^ ((q + 2) / 2) * η := by
  rw [abs_of_pos hf']
  have hA2 : (u ^ p / f') ^ 2 = u ^ (2 * p) / f' ^ 2 := by rw [div_pow, rpow_sq_two hu.le]
  have hB2 : (M * (f' ^ q / f') * w ^ (q / 2)) ^ 2 = M ^ 2 * f' ^ (2 * q - 2) * w ^ q := by
    have hf2 : (f' ^ q / f') ^ 2 = f' ^ (2 * q - 2) := by
      rw [div_pow, rpow_sq_two hf'.le, ← Real.rpow_natCast f' 2, ← Real.rpow_sub hf']
      congr 1
    have hwq : (w ^ (q / 2)) ^ 2 = w ^ q := by rw [rpow_sq_two hw.le]; ring_nf
    rw [mul_pow, mul_pow, hf2, hwq]
  have hAC : 2 * (u ^ p / f') * ((f'' / f') * w) =
      2 * (f'' * u / f' ^ 2) * u ^ (p - 1) * w := by
    have hu_split : u ^ p = u * u ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hu, Real.rpow_one]
    rw [hu_split]; ring
  have hBC : 2 * (M * (f' ^ q / f') * w ^ (q / 2)) * ((f'' / f') * w) =
      2 * M * f' ^ (q - 2) * f'' * w ^ ((q + 2) / 2) := by
    have hf_sub : f' ^ q / (f' * f') = f' ^ (q - 2) := by
      rw [← sq f', ← Real.rpow_natCast f' 2, ← Real.rpow_sub hf']; push_cast; ring_nf
    have hw_add : w ^ (q / 2) * w = w ^ ((q + 2) / 2) := by
      rw [show (q + 2) / 2 = q / 2 + 1 by ring, Real.rpow_add hw, Real.rpow_one]
    calc _ = 2 * M * (f' ^ q / (f' * f')) * f'' * (w ^ (q / 2) * w) := by ring
      _ = _ := by rw [hf_sub, hw_add]
  have hAB_nn : 0 ≤ 2 * (u ^ p / f') * (M * (f' ^ q / f') * w ^ (q / 2)) := by positivity
  have hC2_nn : 0 ≤ ((f'' / f') * w) ^ 2 := sq_nonneg _
  have hcore :
      u ^ (2 * p) / f' ^ 2 + M ^ 2 * f' ^ (2 * q - 2) * w ^ q -
          2 * (f'' * u / f' ^ 2) * u ^ (p - 1) * w -
          2 * M * f' ^ (q - 2) * f'' * w ^ ((q + 2) / 2) ≤
        (-(u ^ p / f') - M * (f' ^ q / f') * w ^ (q / 2) + (f'' / f') * w) ^ 2 := by
    rw [← hA2, ← hB2, ← hAC, ← hBC]
    linarith [show (-(u ^ p / f') - M * (f' ^ q / f') * w ^ (q / 2) + (f'' / f') * w) ^ 2 =
      (u ^ p / f') ^ 2 + (M * (f' ^ q / f') * w ^ (q / 2)) ^ 2 +
        2 * (u ^ p / f') * (M * (f' ^ q / f') * w ^ (q / 2)) + ((f'' / f') * w) ^ 2 -
        2 * (u ^ p / f') * ((f'' / f') * w) -
        2 * (M * (f' ^ q / f') * w ^ (q / 2)) * ((f'' / f') * w) by ring]
  calc -((N : ℝ))⁻¹ * (-(u ^ p / f') - M * (f' ^ q / f') * w ^ (q / 2) + (f'' / f') * w) ^ 2 * η
      = -((N : ℝ)⁻¹ * η * (-(u ^ p / f') - M * (f' ^ q / f') * w ^ (q / 2) +
          (f'' / f') * w) ^ 2) := by ring
    _ ≤ -((N : ℝ)⁻¹ * η * (u ^ (2 * p) / f' ^ 2 + M ^ 2 * f' ^ (2 * q - 2) * w ^ q -
          2 * (f'' * u / f' ^ 2) * u ^ (p - 1) * w -
          2 * M * f' ^ (q - 2) * f'' * w ^ ((q + 2) / 2))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hcore (mul_nonneg (inv_nonneg.2 hN_pos.le) hη))
    _ = _ := by ring

private lemma young_up_lt_one {p q u ratio w η : ℝ} (hp : 1 < p) (hq : q < 1)
    (hu : 0 < u) (hratio : 0 < ratio) (hw : 0 < w) (hη : 0 ≤ η) :
    6 * p * u ^ (p - 1) * w * η ≤
      (2 - q)⁻¹ * ratio ^ (2 * q - 2) * u ^ ((p - 1) * (2 - q)) * w ^ q * η +
      g1C1 p q * ratio ^ 2 * w ^ 2 * η := by
  have h2q_pos : 0 < 2 - q := by linarith
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hconj : (2 - q).HolderConjugate ((2 - q) / (1 - q)) :=
    ⟨by rw [inv_div]; field_simp [h2q_pos.ne']; ring, h2q_pos, div_pos h2q_pos h1q_pos⟩
  have hrw0 : 0 < ratio * w := mul_pos hratio hw
  have hy := Real.young_inequality_of_nonneg
    (a := (ratio * w) ^ (-2 * (1 - q) / (2 - q)) * u ^ (p - 1) * w)
    (b := 6 * p * (ratio * w) ^ (2 * (1 - q) / (2 - q))) (by positivity) (by positivity) hconj
  have hab : ((ratio * w) ^ (-2 * (1 - q) / (2 - q)) * u ^ (p - 1) * w) *
      (6 * p * (ratio * w) ^ (2 * (1 - q) / (2 - q))) = 6 * p * u ^ (p - 1) * w := by
    have hid : (ratio * w) ^ (-2 * (1 - q) / (2 - q)) *
        (ratio * w) ^ (2 * (1 - q) / (2 - q)) = 1 := by
      rw [← Real.rpow_add hrw0,
        show -2 * (1 - q) / (2 - q) + 2 * (1 - q) / (2 - q) = 0 by ring, Real.rpow_zero]
    calc _ = 6 * p * u ^ (p - 1) * w * ((ratio * w) ^ (-2 * (1 - q) / (2 - q)) *
          (ratio * w) ^ (2 * (1 - q) / (2 - q))) := by ring
      _ = _ := by rw [hid, mul_one]
  have ha_pow :
      ((ratio * w) ^ (-2 * (1 - q) / (2 - q)) * u ^ (p - 1) * w) ^ (2 - q) / (2 - q) =
        (2 - q)⁻¹ * ratio ^ (2 * q - 2) * u ^ ((p - 1) * (2 - q)) * w ^ q := by
    rw [Real.mul_rpow (by positivity) hw.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hu.le _),
      ← Real.rpow_mul hrw0.le, ← Real.rpow_mul hu.le,
      show (-2 * (1 - q) / (2 - q)) * (2 - q) = 2 * q - 2 by field_simp [h2q_pos.ne']; ring,
      Real.mul_rpow hratio.le hw.le]
    have hw_comb : w ^ (2 * q - 2) * w ^ (2 - q) = w ^ q := by
      rw [← Real.rpow_add hw, show 2 * q - 2 + (2 - q) = q by ring]
    calc _ = (2 - q)⁻¹ * ratio ^ (2 * q - 2) * u ^ ((p - 1) * (2 - q)) *
            (w ^ (2 * q - 2) * w ^ (2 - q)) := by ring
      _ = _ := by rw [hw_comb]
  have hb_pow :
      (6 * p * (ratio * w) ^ (2 * (1 - q) / (2 - q))) ^ ((2 - q) / (1 - q)) /
          ((2 - q) / (1 - q)) =
        g1C1 p q * ratio ^ 2 * w ^ 2 := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hrw0.le,
      show (2 * (1 - q) / (2 - q)) * ((2 - q) / (1 - q)) = (2 : ℝ) by
        field_simp [h2q_pos.ne', h1q_pos.ne'],
      Real.rpow_two, mul_pow, g1C1, ite_eq_left hq]
    field_simp [h2q_pos.ne', h1q_pos.ne']
  rw [hab, ha_pow, hb_pow] at hy
  exact (mul_le_mul_of_nonneg_right hy hη).trans_eq (by ring)

private lemma young_up_gt_one {N : ℕ} (hN : 2 ≤ N) {M p q u f' w η : ℝ}
    (hM : 0 < M) (hp : 1 < p) (hq : 1 < q) (hu : 0 < u) (hf' : 0 < f') (hw : 0 < w)
    (hη : 0 ≤ η) :
    6 * p * u ^ (p - 1) * w * η ≤
      (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w ^ q * η +
      g1K1 N p q * M ^ (-2 / (q - 1)) * u ^ ((p - 1) * q / (q - 1)) * f' ^ (-2 : ℝ) * η := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hconj : q.HolderConjugate (q / (q - 1)) :=
    ⟨by rw [inv_div]; field_simp [hq_pos.ne']; ring, hq_pos, div_pos hq_pos hq1_pos⟩
  have hc_pos : 0 < q * M ^ 2 / (4 * (N : ℝ)) := by positivity
  have hy := Real.young_inequality_of_nonneg
    (a := (q * M ^ 2 / (4 * (N : ℝ))) ^ q⁻¹ * f' ^ ((2 * q - 2) / q) * w)
    (b := 6 * p * (q * M ^ 2 / (4 * (N : ℝ))) ^ (-q⁻¹) * u ^ (p - 1) * f' ^ ((2 - 2 * q) / q))
    (by positivity) (by positivity) hconj
  have hab : ((q * M ^ 2 / (4 * (N : ℝ))) ^ q⁻¹ * f' ^ ((2 * q - 2) / q) * w) *
      (6 * p * (q * M ^ 2 / (4 * (N : ℝ))) ^ (-q⁻¹) * u ^ (p - 1) * f' ^ ((2 - 2 * q) / q)) =
      6 * p * u ^ (p - 1) * w := by
    have hc_id : (q * M ^ 2 / (4 * (N : ℝ))) ^ q⁻¹ *
        (q * M ^ 2 / (4 * (N : ℝ))) ^ (-q⁻¹) = 1 := by
      rw [← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero]
    have hf_id : f' ^ ((2 * q - 2) / q) * f' ^ ((2 - 2 * q) / q) = 1 := by
      rw [← Real.rpow_add hf', show (2 * q - 2) / q + (2 - 2 * q) / q = 0 by ring, Real.rpow_zero]
    calc _ = 6 * p * u ^ (p - 1) * w * ((q * M ^ 2 / (4 * (N : ℝ))) ^ q⁻¹ *
          (q * M ^ 2 / (4 * (N : ℝ))) ^ (-q⁻¹)) *
          (f' ^ ((2 * q - 2) / q) * f' ^ ((2 - 2 * q) / q)) := by ring
      _ = _ := by rw [hc_id, hf_id, mul_one, mul_one]
  have ha_pow :
      ((q * M ^ 2 / (4 * (N : ℝ))) ^ q⁻¹ * f' ^ ((2 * q - 2) / q) * w) ^ q / q =
        (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w ^ q := by
    rw [Real.mul_rpow (by positivity) hw.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hf'.le _),
      ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul hf'.le, inv_mul_cancel₀ hq_pos.ne', Real.rpow_one,
      show (2 * q - 2) / q * q = 2 * q - 2 by field_simp [hq_pos.ne']]
    field_simp [hq_pos.ne', hN_pos.ne']
  have hb_pow :
      (6 * p * (q * M ^ 2 / (4 * (N : ℝ))) ^ (-q⁻¹) * u ^ (p - 1) *
          f' ^ ((2 - 2 * q) / q)) ^ (q / (q - 1)) / (q / (q - 1)) =
        g1K1 N p q * M ^ (-2 / (q - 1)) * u ^ ((p - 1) * q / (q - 1)) * f' ^ (-2 : ℝ) := by
    have hc_pow : ((q * M ^ 2 / (4 * (N : ℝ))) ^ (-q⁻¹)) ^ (q / (q - 1)) =
        (4 * (N : ℝ) / q) ^ ((q - 1)⁻¹) * M ^ (-2 / (q - 1)) := by
      rw [← Real.rpow_mul hc_pos.le,
        show -q⁻¹ * (q / (q - 1)) = -(q - 1)⁻¹ by field_simp [hq_pos.ne', hq1_pos.ne'],
        show q * M ^ 2 / (4 * (N : ℝ)) = (q / (4 * (N : ℝ))) * M ^ 2 by ring,
        Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div, ← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le,
        show ((2 : ℕ) : ℝ) * -(q - 1)⁻¹ = -2 / (q - 1) by push_cast; ring]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      hc_pow, ← Real.rpow_mul hu.le, ← Real.rpow_mul hf'.le,
      show (2 - 2 * q) / q * (q / (q - 1)) = -2 by field_simp [hq_pos.ne', hq1_pos.ne']; ring,
      show (p - 1) * (q / (q - 1)) = (p - 1) * q / (q - 1) by ring, g1K1, div_eq_inv_mul, inv_div]
    ring
  rw [hab, ha_pow, hb_pow] at hy
  exact (mul_le_mul_of_nonneg_right hy hη).trans_eq (by ring)

private lemma quad_young_split {N : ℕ} (hN_pos : (0 : ℝ) < N) (A B : ℝ) :
    A * B ≤ A ^ 2 / (4 * (N : ℝ)) + (N : ℝ) * B ^ 2 := by
  have h0 : 0 ≤ (A / (2 * √(N : ℝ)) - √(N : ℝ) * B) ^ 2 := sq_nonneg _
  have hsq_N : (√(N : ℝ)) ^ 2 = N := Real.sq_sqrt hN_pos.le
  have hrt_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN_pos).ne'
  have hcross : 2 * (A / (2 * √(N : ℝ))) * (√(N : ℝ) * B) = A * B := by field_simp [hrt_ne]
  have hsq_A : (A / (2 * √(N : ℝ))) ^ 2 = A ^ 2 / (4 * (N : ℝ)) := by
    rw [div_pow, mul_pow, hsq_N]; norm_num
  have hsq_B : (√(N : ℝ) * B) ^ 2 = (N : ℝ) * B ^ 2 := by rw [mul_pow, hsq_N]
  linarith [show (A / (2 * √(N : ℝ)) - √(N : ℝ) * B) ^ 2 =
    (A / (2 * √(N : ℝ))) ^ 2 - 2 * (A / (2 * √(N : ℝ))) * (√(N : ℝ) * B) +
      (√(N : ℝ) * B) ^ 2 by ring]

private lemma young_q_cross_term {N : ℕ} (hN_pos : (0 : ℝ) < N)
    {M q f' f'' w η : ℝ} (hf' : 0 < f') (hw : 0 < w) (hη : 0 ≤ η) :
    -2 * M * (q - ((N : ℝ) + 1) / (N : ℝ)) * f' ^ (q - 2) * f'' * w ^ ((q + 2) / 2) * η ≤
      (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w ^ q * η +
      g1C2 N q * (f'' / f') ^ 2 * w ^ 2 * η := by
  have hq := quad_young_split hN_pos (M * f' ^ (q - 1) * w ^ (q / 2))
    (-2 * (q - ((N : ℝ) + 1) / (N : ℝ)) * (f'' / f') * w)
  have hf2 : (f' ^ (q - 1)) ^ 2 = f' ^ (2 * q - 2) := by rw [rpow_sq_two hf'.le]; ring_nf
  have hwq : (w ^ (q / 2)) ^ 2 = w ^ q := by rw [rpow_sq_two hw.le]; ring_nf
  have hf_sub : f' ^ (q - 1) / f' = f' ^ (q - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one f', ← Real.rpow_add hf']; ring_nf
  have hw_add : w ^ (q / 2) * w = w ^ ((q + 2) / 2) := by
    rw [show (q + 2) / 2 = q / 2 + 1 by ring, Real.rpow_add hw, Real.rpow_one]
  have hAB : (M * f' ^ (q - 1) * w ^ (q / 2)) *
        (-2 * (q - ((N : ℝ) + 1) / (N : ℝ)) * (f'' / f') * w) =
      -2 * M * (q - ((N : ℝ) + 1) / (N : ℝ)) * f' ^ (q - 2) * f'' * w ^ ((q + 2) / 2) := by
    calc _ = -2 * M * (q - ((N : ℝ) + 1) / (N : ℝ)) * (f' ^ (q - 1) / f') * f'' *
            (w ^ (q / 2) * w) := by ring
      _ = _ := by rw [hf_sub, hw_add]
  have hA2 : (M * f' ^ (q - 1) * w ^ (q / 2)) ^ 2 / (4 * (N : ℝ)) =
      (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w ^ q := by
    rw [mul_pow, mul_pow, hf2, hwq]; ring
  have hB2 : (N : ℝ) * (-2 * (q - ((N : ℝ) + 1) / (N : ℝ)) * (f'' / f') * w) ^ 2 =
      g1C2 N q * (f'' / f') ^ 2 * w ^ 2 := by dsimp only [g1C2]; ring
  rw [hAB, hA2, hB2] at hq
  exact (mul_le_mul_of_nonneg_right hq hη).trans_eq (by ring)

private lemma young_q_alpha_term {N : ℕ} (hN_pos : (0 : ℝ) < N)
    {M q α u f' w η : ℝ} (hM : 0 ≤ M) (hq : q < 2) (hα : α < 0)
    (hu : 0 < u) (hf' : 0 < f') (hw : 0 < w) (hη : 0 ≤ η) :
    -M * α * (q - 1) * f' ^ q * u⁻¹ * w ^ ((q + 2) / 2) * η ≤
      if 1 < q then
        (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w ^ q * η +
        (N : ℝ) * α ^ 2 * f' ^ 2 * u ^ (-2 : ℝ) * w ^ 2 * η
      else 0 := by
  split_ifs with hq1
  · have hq1_le : q - 1 ≤ 1 := by linarith
    have hnn : 0 ≤ M * (-α) * f' ^ q * u⁻¹ * w ^ ((q + 2) / 2) := by
      have : 0 < -α := neg_pos.2 hα; positivity
    have hstep1 : -M * α * (q - 1) * f' ^ q * u⁻¹ * w ^ ((q + 2) / 2) ≤
        M * (-α) * f' ^ q * u⁻¹ * w ^ ((q + 2) / 2) := by
      calc _ = (q - 1) * (M * (-α) * f' ^ q * u⁻¹ * w ^ ((q + 2) / 2)) := by ring
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hq1_le hnn
        _ = _ := one_mul _
    have hq := quad_young_split hN_pos (M * f' ^ (q - 1) * w ^ (q / 2)) ((-α) * f' * u⁻¹ * w)
    have hf2 : (f' ^ (q - 1)) ^ 2 = f' ^ (2 * q - 2) := by rw [rpow_sq_two hf'.le]; ring_nf
    have hwq : (w ^ (q / 2)) ^ 2 = w ^ q := by rw [rpow_sq_two hw.le]; ring_nf
    have hu2 : (u⁻¹) ^ 2 = u ^ (-2 : ℝ) := inv_sq_eq_rpow_neg_two hu.le
    have hf_add : f' ^ (q - 1) * f' = f' ^ q := by
      rw [show q = (q - 1) + 1 by ring, Real.rpow_add hf', Real.rpow_one]; ring_nf
    have hw_add : w ^ (q / 2) * w = w ^ ((q + 2) / 2) := by
      rw [show (q + 2) / 2 = q / 2 + 1 by ring, Real.rpow_add hw, Real.rpow_one]
    have hAB : (M * f' ^ (q - 1) * w ^ (q / 2)) * ((-α) * f' * u⁻¹ * w) =
        M * (-α) * f' ^ q * u⁻¹ * w ^ ((q + 2) / 2) := by
      calc _ = M * (-α) * (f' ^ (q - 1) * f') * u⁻¹ * (w ^ (q / 2) * w) := by ring
        _ = _ := by rw [hf_add, hw_add]
    have hA2 : (M * f' ^ (q - 1) * w ^ (q / 2)) ^ 2 / (4 * (N : ℝ)) =
        (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w ^ q := by
      rw [mul_pow, mul_pow, hf2, hwq]; ring
    have hB2 : (N : ℝ) * ((-α) * f' * u⁻¹ * w) ^ 2 =
        (N : ℝ) * α ^ 2 * f' ^ 2 * u ^ (-2 : ℝ) * w ^ 2 := by
      rw [show ((-α) * f' * u⁻¹ * w) ^ 2 = α ^ 2 * f' ^ 2 * (u⁻¹) ^ 2 * w ^ 2 by ring, hu2]
      ring
    rw [hAB, hA2, hB2] at hq
    exact (mul_le_mul_of_nonneg_right (hstep1.trans hq) hη).trans_eq (by ring)
  · have hprod_nn : 0 ≤ α * (q - 1) := mul_nonneg_of_nonpos_of_nonpos hα.le (by linarith)
    rw [show -M * α * (q - 1) * f' ^ q * u⁻¹ * w ^ ((q + 2) / 2) * η =
      -(M * (α * (q - 1)) * f' ^ q * u⁻¹ * w ^ ((q + 2) / 2) * η) by ring, neg_nonpos]
    positivity

private lemma m_absorb_lt_one {N : ℕ} (hN : 2 ≤ N) {M p q u f' ratio m_val : ℝ}
    (hM : 0 < M) (hpq : inG1 N p q) (hq : q < 1) (hu : 0 < u)
    (hu_le : u ≤ g1SmallConst N p q * M ^ (2 / (2 * p - (p + 1) * q)))
    (hf'_le : f' ≤ 2 * g1Beta N p q * m_val)
    (hm_eq : m_val = g1SmallConst N p q * M ^ (2 / (2 * p - (p + 1) * q)))
    (hf' : 0 < f') (hratio_ge : (g1Ctot N p q)⁻¹ ≤ ratio) :
    (2 - q)⁻¹ * ratio ^ (2 * q - 2) * u ^ ((p - 1) * (2 - q)) ≤
      (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) := by
  obtain ⟨hN_pos, hp1, hq2, _, hE_pos, _⟩ := inG1_params hN hpq
  have hB := g1Ctot_ge_one (N := N) (q := q) hp1
  have hc_pos : 0 < g1SmallConst N p q := g1SmallConst_pos hN hpq
  have hβ_pos : 0 < g1Beta N p q := lt_trans zero_lt_one hB.2.2.2
  have hC_pos : 0 < g1Ctot N p q := lt_of_lt_of_le zero_lt_one hB.2.2.1
  have hm_pos : 0 < m_val := by rw [hm_eq]; positivity
  have h2q2_neg : 2 * q - 2 < 0 := by linarith
  have hc_pow : g1SmallConst N p q ^ (2 * p - (p + 1) * q) =
      (2 - q) * (4 * (N : ℝ))⁻¹ * (2 * g1Beta N p q) ^ (2 * q - 2) *
        g1Ctot N p q ^ (2 * q - 2) := by
    have hdef : g1SmallConst N p q =
        ((2 - q) * (4 * (N : ℝ))⁻¹ * (2 * g1Beta N p q) ^ (2 * q - 2) *
          g1Ctot N p q ^ (2 * q - 2)) ^ (2 * p - (p + 1) * q)⁻¹ := by
      simp only [g1SmallConst, ite_eq_left hq]
    rw [hdef, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hE_pos.ne', Real.rpow_one]
  have hu_pow : u ^ ((p - 1) * (2 - q)) ≤ m_val ^ ((p - 1) * (2 - q)) :=
    Real.rpow_le_rpow hu.le (hm_eq ▸ hu_le) (mul_pos (sub_pos.2 hp1) (sub_pos.2 hq2)).le
  have hrat_pow : ratio ^ (2 * q - 2) ≤ g1Ctot N p q ^ (2 - 2 * q) := by
    calc ratio ^ (2 * q - 2) ≤ (g1Ctot N p q)⁻¹ ^ (2 * q - 2) :=
          Real.rpow_le_rpow_of_nonpos (inv_pos.2 hC_pos) hratio_ge h2q2_neg.le
      _ = g1Ctot N p q ^ (2 - 2 * q) := by
          rw [← Real.rpow_neg_one (g1Ctot N p q), ← Real.rpow_mul hC_pos.le]; ring_nf
  have hf'_pow : (2 * g1Beta N p q * m_val) ^ (2 * q - 2) ≤ f' ^ (2 * q - 2) :=
    Real.rpow_le_rpow_of_nonpos hf' hf'_le h2q2_neg.le
  have hm_E : m_val ^ (2 * p - (p + 1) * q) =
      g1SmallConst N p q ^ (2 * p - (p + 1) * q) * M ^ 2 := by
    rw [hm_eq, Real.mul_rpow hc_pos.le (by positivity), ← Real.rpow_mul hM.le,
      show 2 / (2 * p - (p + 1) * q) * (2 * p - (p + 1) * q) = 2 by field_simp [hE_pos.ne'],
      Real.rpow_two]
  have hm_split : m_val ^ ((p - 1) * (2 - q)) =
      m_val ^ (2 * p - (p + 1) * q) * m_val ^ (2 * q - 2) := by
    rw [← Real.rpow_add hm_pos]; ring_nf
  have h2q_pos : 0 < 2 - q := sub_pos.2 hq2
  calc (2 - q)⁻¹ * ratio ^ (2 * q - 2) * u ^ ((p - 1) * (2 - q))
      ≤ (2 - q)⁻¹ * g1Ctot N p q ^ (2 - 2 * q) * m_val ^ ((p - 1) * (2 - q)) := by gcongr
    _ = (2 - q)⁻¹ * g1Ctot N p q ^ (2 - 2 * q) *
          (g1SmallConst N p q ^ (2 * p - (p + 1) * q) * M ^ 2 * m_val ^ (2 * q - 2)) := by
        rw [hm_split, hm_E]
    _ = (M ^ 2 / (4 * (N : ℝ))) * ((2 * g1Beta N p q) ^ (2 * q - 2) * m_val ^ (2 * q - 2)) *
          (g1Ctot N p q ^ (2 - 2 * q) * g1Ctot N p q ^ (2 * q - 2)) := by
        rw [hc_pow]; field_simp [h2q_pos.ne']
    _ = (M ^ 2 / (4 * (N : ℝ))) * (2 * g1Beta N p q * m_val) ^ (2 * q - 2) := by
        rw [← Real.rpow_add hC_pos, show 2 - 2 * q + (2 * q - 2) = 0 by ring, Real.rpow_zero,
          mul_one, Real.mul_rpow (by positivity) hm_pos.le]
    _ ≤ (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) := by gcongr

private lemma m_absorb_eq_one {N : ℕ} (hN : 2 ≤ N) {M p u : ℝ}
    (hM : 0 < M) (hpq : inG1 N p 1) (hu : 0 < u)
    (hu_le : u ≤ g1SmallConst N p 1 * M ^ (2 / (2 * p - (p + 1) * 1))) :
    6 * p * u ^ (p - 1) ≤ M ^ 2 / (4 * (N : ℝ)) := by
  obtain ⟨hN_pos, hp1, _, _, _, _⟩ := inG1_params hN hpq
  have hc_pos : 0 < g1SmallConst N p 1 := g1SmallConst_pos hN hpq
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  have hE_eq : 2 * p - (p + 1) * (1 : ℝ) = p - 1 := by ring
  have hc_pow : g1SmallConst N p 1 ^ (p - 1) = (24 * (N : ℝ) * p)⁻¹ := by
    have hdef : g1SmallConst N p 1 = ((24 * (N : ℝ) * p)⁻¹) ^ (p - 1)⁻¹ := by
      simp only [g1SmallConst, hE_eq]; norm_num
    rw [hdef, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1_pos.ne', Real.rpow_one]
  rw [hE_eq] at hu_le
  calc 6 * p * u ^ (p - 1)
      ≤ 6 * p * (g1SmallConst N p 1 * M ^ (2 / (p - 1))) ^ (p - 1) := by gcongr
    _ = 6 * p * (g1SmallConst N p 1 ^ (p - 1) * M ^ 2) := by
        rw [Real.mul_rpow hc_pos.le (by positivity), ← Real.rpow_mul hM.le,
          show 2 / (p - 1) * (p - 1) = 2 by field_simp [hp1_pos.ne'], Real.rpow_two]
    _ = M ^ 2 / (4 * (N : ℝ)) := by
        rw [hc_pow]; field_simp [hN_pos.ne', hp_pos.ne']; ring

private lemma m_absorb_gt_one {N : ℕ} (hN : 2 ≤ N) {M p q u f' η : ℝ}
    (hM : 0 < M) (hpq : inG1 N p q) (hq : 1 < q) (hu : 0 < u) (hf' : 0 < f') (hη : 0 ≤ η)
    (hu_le : u ≤ g1SmallConst N p q * M ^ (2 / (2 * p - (p + 1) * q))) :
    g1K1 N p q * M ^ (-2 / (q - 1)) * u ^ ((p - 1) * q / (q - 1)) * f' ^ (-2 : ℝ) * η ≤
      ((N : ℝ))⁻¹ * (u ^ (2 * p) / f' ^ 2) * η := by
  obtain ⟨hN_pos, hp1, _, _, hE_pos, _⟩ := inG1_params hN hpq
  have hc_pos : 0 < g1SmallConst N p q := g1SmallConst_pos hN hpq
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq
  have hK_pos : 0 < g1K1 N p q := g1K1_pos hN hp1 hq
  have hc_pow : g1SmallConst N p q ^ (2 * p - (p + 1) * q) =
      ((N : ℝ) * g1K1 N p q) ^ (-(q - 1)) := by
    have hdef : g1SmallConst N p q =
        (((N : ℝ) * g1K1 N p q) ^ (-(q - 1))) ^ (2 * p - (p + 1) * q)⁻¹ := by
      simp only [g1SmallConst, ite_eq_right (not_lt.2 hq.le), ite_eq_right hq.ne']
    rw [hdef, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hE_pos.ne', Real.rpow_one]
  have hm_le_u : (g1SmallConst N p q * M ^ (2 / (2 * p - (p + 1) * q))) ^
        (-((2 * p - (p + 1) * q) / (q - 1))) ≤
      u ^ (-((2 * p - (p + 1) * q) / (q - 1))) :=
    Real.rpow_le_rpow_of_nonpos hu hu_le (neg_nonpos.2 (div_pos hE_pos hq1_pos).le)
  have hm_calc : (g1SmallConst N p q * M ^ (2 / (2 * p - (p + 1) * q))) ^
        (-((2 * p - (p + 1) * q) / (q - 1))) =
      (N : ℝ) * g1K1 N p q * M ^ (-2 / (q - 1)) := by
    have hc_part : g1SmallConst N p q ^ (-((2 * p - (p + 1) * q) / (q - 1))) =
        (N : ℝ) * g1K1 N p q := by
      rw [show -((2 * p - (p + 1) * q) / (q - 1)) = (2 * p - (p + 1) * q) * (-(q - 1)⁻¹) by ring,
        Real.rpow_mul hc_pos.le, hc_pow, ← Real.rpow_mul (by positivity), neg_mul_neg,
        mul_inv_cancel₀ hq1_pos.ne', Real.rpow_one]
    have hM_part : (M ^ (2 / (2 * p - (p + 1) * q))) ^ (-((2 * p - (p + 1) * q) / (q - 1))) =
        M ^ (-2 / (q - 1)) := by
      rw [← Real.rpow_mul hM.le,
        show 2 / (2 * p - (p + 1) * q) * -((2 * p - (p + 1) * q) / (q - 1)) = -2 / (q - 1) by
          field_simp [hE_pos.ne', hq1_pos.ne']]
    rw [Real.mul_rpow hc_pos.le (by positivity), hc_part, hM_part]
  have hu_split : u ^ (2 * p) =
      u ^ (-((2 * p - (p + 1) * q) / (q - 1))) * u ^ ((p - 1) * q / (q - 1)) := by
    rw [← Real.rpow_add hu]; congr 1; field_simp [hq1_pos.ne']; ring
  have hf_inv2 : u ^ (2 * p) / f' ^ 2 = u ^ (2 * p) * f' ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hf'.le, Real.rpow_natCast,
      div_eq_mul_inv]
  have hbase : g1K1 N p q * M ^ (-2 / (q - 1)) * u ^ ((p - 1) * q / (q - 1)) ≤
      ((N : ℝ))⁻¹ * u ^ (2 * p) := by
    calc _ = ((N : ℝ))⁻¹ * ((N : ℝ) * g1K1 N p q * M ^ (-2 / (q - 1))) *
            u ^ ((p - 1) * q / (q - 1)) := by field_simp [hN_pos.ne']
      _ = ((N : ℝ))⁻¹ * (g1SmallConst N p q * M ^ (2 / (2 * p - (p + 1) * q))) ^
            (-((2 * p - (p + 1) * q) / (q - 1))) * u ^ ((p - 1) * q / (q - 1)) := by rw [hm_calc]
      _ ≤ ((N : ℝ))⁻¹ * u ^ (-((2 * p - (p + 1) * q) / (q - 1))) *
            u ^ ((p - 1) * q / (q - 1)) := by gcongr
      _ = ((N : ℝ))⁻¹ * u ^ (2 * p) := by rw [hu_split]; ring
  rw [hf_inv2]
  have hfin := mul_le_mul_of_nonneg_right hbase
    (mul_nonneg (Real.rpow_nonneg hf'.le (-2 : ℝ)) hη)
  linarith

private lemma scale_grad_term {u w η α k e_w e_η : ℝ} (hu : 0 < u) (hw : 0 < w) (hη : 0 < η)
    (hw_exp : -2 + 1 + e_w = -k) (hη_exp : e_η - k = -1) :
    u ^ 2 * w ^ (-2 : ℝ) * η⁻¹ * (w * w ^ e_w) =
      u ^ (2 + α * k) * ((u ^ α * w * η) ^ (-k) * η ^ e_η) := by
  rw [Real.mul_rpow (by positivity) hη.le, Real.mul_rpow (by positivity) hw.le,
    ← Real.rpow_mul hu.le]
  have hu_e : u ^ 2 = u ^ (2 + α * k) * u ^ (α * -k) := by
    rw [← Real.rpow_add hu, show 2 + α * k + α * -k = (2 : ℝ) by ring, Real.rpow_two]
  have hw_e : w ^ (-2 : ℝ) * w * w ^ e_w = w ^ (-k) := by
    calc _ = w ^ (-2 : ℝ) * w ^ (1 : ℝ) * w ^ e_w := by rw [Real.rpow_one]
      _ = w ^ (-2 + 1 + e_w) := by rw [← Real.rpow_add hw, ← Real.rpow_add hw]
      _ = w ^ (-k) := by rw [hw_exp]
  have hη_e : η⁻¹ = η ^ (-k) * η ^ e_η := by
    rw [← Real.rpow_add hη, ← Real.rpow_neg_one η, show -k + e_η = -1 by linarith]
  calc u ^ 2 * w ^ (-2 : ℝ) * η⁻¹ * (w * w ^ e_w)
      = u ^ 2 * (w ^ (-2 : ℝ) * w * w ^ e_w) * η⁻¹ := by ring
    _ = (u ^ (2 + α * k) * u ^ (α * -k)) * w ^ (-k) * (η ^ (-k) * η ^ e_η) := by
        rw [hu_e, hw_e, hη_e]
    _ = _ := by ring

private lemma error_terms_scale {N : ℕ} {M q α u f' f'' w η hs ngη C m_val β_m1 : ℝ}
    (hα_2 : 0 < α + 2) (hα_3q_lo : 0 < (α * (3 - q) + 4) / 2)
    (hα_3q_hi : (α * (3 - q) + 4) / 2 < 2) (hα_4_lo : 0 < (α + 4) / 2)
    (hα_4_hi : (α + 4) / 2 < 2) (hq : q < 2)
    (hu : 0 < u) (hu_le_M1 : u ≤ max 1 m_val) (hm_le_f' : m_val ≤ f') (hm : 0 < m_val)
    (hf''_ratio : |f'' / f'| ≤ β_m1) (hβ_m1 : 0 ≤ β_m1)
    (hM : 0 < M) (hw : 0 < w) (hη : 0 < η) (hhs : 0 ≤ hs) (hngη : 0 ≤ ngη)
    (hC1 : √(N : ℝ) * (max 1 m_val) ^ 2 * m_val ^ (-2 : ℝ) ≤ C)
    (hC2 : |q| * M * (max 1 m_val) ^ 2 * m_val ^ (q - 3) ≤ C)
    (hC3 : 2 * β_m1 * (max 1 m_val) ^ 2 * m_val ^ (-2 : ℝ) ≤ C)
    (hC4 : 4 * (max 1 m_val) ^ 2 * m_val ^ (-2 : ℝ) ≤ C) :
    let z := u ^ α * w * η;
    u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ *
        (√(N : ℝ) * w * hs +
          w * (|q| * M * f' ^ (q - 1) * w ^ ((q - 1) / 2) + 2 * |f'' / f'| * w ^ ((1 : ℝ) / 2)) *
            ngη +
          4 * w * η⁻¹ * ngη ^ 2) ≤
      C * (z ^ (-1 : ℝ) * hs + z ^ (-((3 - q) / 2)) * η ^ ((1 - q) / 2) * ngη +
        z ^ (-((1 : ℝ) / 2)) * η ^ (-((1 : ℝ) / 2)) * ngη + z ^ (-1 : ℝ) * η⁻¹ * ngη ^ 2) := by
  intro z
  have hM1 : 1 ≤ max 1 m_val := le_max_left _ _
  have hf' : 0 < f' := lt_of_lt_of_le hm hm_le_f'
  have hu_le_sq : ∀ r : ℝ, 0 < r → r < 2 → u ^ r ≤ (max 1 m_val) ^ 2 := fun r hr0 hr2 ↦
    (Real.rpow_le_rpow hu.le hu_le_M1 hr0.le).trans
      ((Real.rpow_le_rpow_of_exponent_le hM1 hr2.le).trans_eq (Real.rpow_two _))
  have hu2_lt : α + 2 < 2 := by linarith
  have hu_pow_2 := hu_le_sq (α + 2) hα_2 hu2_lt
  have hu_pow_3q := hu_le_sq ((α * (3 - q) + 4) / 2) hα_3q_lo hα_3q_hi
  have hu_pow_4 := hu_le_sq ((α + 4) / 2) hα_4_lo hα_4_hi
  have hf'_m2 : f' ^ (-2 : ℝ) ≤ m_val ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hm hm_le_f' (by norm_num)
  have hf'_q3 : f' ^ (q - 3) ≤ m_val ^ (q - 3) :=
    Real.rpow_le_rpow_of_nonpos hm hm_le_f' (by linarith)
  have hbase := scale_grad_term (u := u) (w := w) (η := η) (α := α) (k := 1) (e_w := 0) (e_η := 0)
    hu hw hη (by norm_num) (by norm_num)
  simp only [Real.rpow_zero, mul_one, mul_one] at hbase
  have ht1 : u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ * (√(N : ℝ) * w * hs) ≤
      C * (z ^ (-1 : ℝ) * hs) := by
    have heq : u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ * (√(N : ℝ) * w * hs) =
        (√(N : ℝ) * u ^ (α + 2) * f' ^ (-2 : ℝ)) * (z ^ (-1 : ℝ) * hs) := by
      calc _ = √(N : ℝ) * f' ^ (-2 : ℝ) * (u ^ 2 * w ^ (-2 : ℝ) * η⁻¹ * w) * hs := by ring
        _ = √(N : ℝ) * f' ^ (-2 : ℝ) * (u ^ (2 + α) * z ^ (-1 : ℝ)) * hs := by rw [hbase]
        _ = _ := by rw [add_comm (2 : ℝ) α]; ring
    have hc : √(N : ℝ) * u ^ (α + 2) * f' ^ (-2 : ℝ) ≤ C :=
      (by gcongr : √(N : ℝ) * u ^ (α + 2) * f' ^ (-2 : ℝ) ≤
        √(N : ℝ) * (max 1 m_val) ^ 2 * m_val ^ (-2 : ℝ)).trans hC1
    rw [heq]; gcongr
  have ht2 : u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ *
        (w * (|q| * M * f' ^ (q - 1) * w ^ ((q - 1) / 2)) * ngη) ≤
      C * (z ^ (-((3 - q) / 2)) * η ^ ((1 - q) / 2) * ngη) := by
    have hsc := scale_grad_term (u := u) (w := w) (η := η) (α := α) (k := (3 - q) / 2)
      (e_w := (q - 1) / 2) (e_η := (1 - q) / 2) hu hw hη (by ring) (by ring)
    have hf_pow : f' ^ (-2 : ℝ) * f' ^ (q - 1) = f' ^ (q - 3) := by
      rw [← Real.rpow_add hf']; ring_nf
    have heq : u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ *
          (w * (|q| * M * f' ^ (q - 1) * w ^ ((q - 1) / 2)) * ngη) =
        (|q| * M * u ^ ((α * (3 - q) + 4) / 2) * f' ^ (q - 3)) *
          (z ^ (-((3 - q) / 2)) * η ^ ((1 - q) / 2) * ngη) := by
      calc _ = |q| * M * (f' ^ (-2 : ℝ) * f' ^ (q - 1)) *
              (u ^ 2 * w ^ (-2 : ℝ) * η⁻¹ * (w * w ^ ((q - 1) / 2))) * ngη := by ring
        _ = |q| * M * f' ^ (q - 3) *
              (u ^ (2 + α * ((3 - q) / 2)) * (z ^ (-((3 - q) / 2)) * η ^ ((1 - q) / 2))) *
              ngη := by rw [hf_pow, hsc]
        _ = _ := by rw [show 2 + α * ((3 - q) / 2) = (α * (3 - q) + 4) / 2 by ring]; ring
    have hc : |q| * M * u ^ ((α * (3 - q) + 4) / 2) * f' ^ (q - 3) ≤ C :=
      (by gcongr : |q| * M * u ^ ((α * (3 - q) + 4) / 2) * f' ^ (q - 3) ≤
        |q| * M * (max 1 m_val) ^ 2 * m_val ^ (q - 3)).trans hC2
    rw [heq]; gcongr
  have ht3 : u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ *
        (w * (2 * |f'' / f'| * w ^ ((1 : ℝ) / 2)) * ngη) ≤
      C * (z ^ (-((1 : ℝ) / 2)) * η ^ (-((1 : ℝ) / 2)) * ngη) := by
    have hsc := scale_grad_term (u := u) (w := w) (η := η) (α := α) (k := (1 : ℝ) / 2)
      (e_w := (1 : ℝ) / 2) (e_η := -((1 : ℝ) / 2)) hu hw hη (by norm_num) (by norm_num)
    have heq : u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ *
          (w * (2 * |f'' / f'| * w ^ ((1 : ℝ) / 2)) * ngη) =
        (2 * |f'' / f'| * u ^ ((α + 4) / 2) * f' ^ (-2 : ℝ)) *
          (z ^ (-((1 : ℝ) / 2)) * η ^ (-((1 : ℝ) / 2)) * ngη) := by
      calc _ = 2 * |f'' / f'| * f' ^ (-2 : ℝ) *
              (u ^ 2 * w ^ (-2 : ℝ) * η⁻¹ * (w * w ^ ((1 : ℝ) / 2))) * ngη := by ring
        _ = 2 * |f'' / f'| * f' ^ (-2 : ℝ) *
              (u ^ (2 + α * (1 / 2)) * (z ^ (-((1 : ℝ) / 2)) * η ^ (-((1 : ℝ) / 2)))) *
              ngη := by rw [hsc]
        _ = _ := by rw [show 2 + α * ((1 : ℝ) / 2) = (α + 4) / 2 by ring]; ring
    have hc : 2 * |f'' / f'| * u ^ ((α + 4) / 2) * f' ^ (-2 : ℝ) ≤ C :=
      (by gcongr : 2 * |f'' / f'| * u ^ ((α + 4) / 2) * f' ^ (-2 : ℝ) ≤
        2 * β_m1 * (max 1 m_val) ^ 2 * m_val ^ (-2 : ℝ)).trans hC3
    rw [heq]; gcongr
  have ht4 : u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ * (4 * w * η⁻¹ * ngη ^ 2) ≤
      C * (z ^ (-1 : ℝ) * η⁻¹ * ngη ^ 2) := by
    have heq : u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ * (4 * w * η⁻¹ * ngη ^ 2) =
        (4 * u ^ (α + 2) * f' ^ (-2 : ℝ)) * (z ^ (-1 : ℝ) * η⁻¹ * ngη ^ 2) := by
      calc _ = 4 * f' ^ (-2 : ℝ) * (u ^ 2 * w ^ (-2 : ℝ) * η⁻¹ * w) * η⁻¹ * ngη ^ 2 := by ring
        _ = 4 * f' ^ (-2 : ℝ) * (u ^ (2 + α) * z ^ (-1 : ℝ)) * η⁻¹ * ngη ^ 2 := by rw [hbase]
        _ = _ := by rw [add_comm (2 : ℝ) α]; ring
    have hc : 4 * u ^ (α + 2) * f' ^ (-2 : ℝ) ≤ C :=
      (by gcongr : 4 * u ^ (α + 2) * f' ^ (-2 : ℝ) ≤
        4 * (max 1 m_val) ^ 2 * m_val ^ (-2 : ℝ)).trans hC4
    rw [heq]; gcongr
  calc _ = u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ * (√(N : ℝ) * w * hs) +
        u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ * (w * (|q| * M * f' ^ (q - 1) *
          w ^ ((q - 1) / 2)) * ngη) +
        u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ * (w * (2 * |f'' / f'| *
          w ^ ((1 : ℝ) / 2)) * ngη) +
        u ^ 2 * f' ^ (-2 : ℝ) * w ^ (-2 : ℝ) * η⁻¹ * (4 * w * η⁻¹ * ngη ^ 2) := by ring
    _ ≤ _ := (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by ring)

end PureAlgebraicBounds

section MainTheorems

private lemma lem_G1_ineq_const {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG1 N p q)
    {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : ℝ}, max (-(3 * (N : ℝ))⁻¹) (-4 / (3 - q)) < α → α < 0 →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakSolutionEq1 N M p q Ω u →
          (∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            u y ≤ g1SmallConst N p q * M ^ (2 / (2 * p - (p + 1) * q))) →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ}, 0 < R →
            ball x₀ (3 * R / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
            ∀ {k : ℕ},
              let m := g1SmallConst N p q * M ^ (2 / (2 * p - (p + 1) * q))
              let C1 := g1C1 p q
              let C2 := g1C2 N q
              let β := 1 + 2 / (C1 + C2 + 1)
              let f : ℝ → ℝ := fun s ↦ m * (s + 1) ^ β - 2 * m
              let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (2 - u y / m) ^ (β⁻¹) - 1
              let η := etaCutoff x₀ R k
              let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2
              let z : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y ^ α * w y * η y
              ∀ x ∈ ball x₀ (3 * R / 4), 0 < z x →
                u x ^ (2 - α) * (deriv f (v x)) ^ (-2 : ℝ) * w x ^ (-2 : ℝ) * (η x)⁻¹ *
                    ellipticOp (driftVec M q α f v) z x ≤
                  α * (α + 1) / 2 +
                  C * (z x ^ (-1 : ℝ) * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm +
                    z x ^ (-((3 - q) / 2)) * η x ^ ((1 - q) / 2) * ‖∇ η x‖ +
                    z x ^ (-((1 : ℝ) / 2)) * η x ^ (-((1 : ℝ) / 2)) * ‖∇ η x‖ +
                    z x ^ (-1 : ℝ) * (η x)⁻¹ * ‖∇ η x‖ ^ 2) := by
  obtain ⟨hN_pos, hp1, hq2, h3q, hE_pos, h6p_le⟩ := inG1_params hN hpq
  have hB := g1Ctot_ge_one (N := N) (q := q) hp1
  have hc_pos : 0 < g1SmallConst N p q := g1SmallConst_pos hN hpq
  set c := g1SmallConst N p q
  set m := c * M ^ (2 / (2 * p - (p + 1) * q))
  have hm_pos : 0 < m := by positivity
  set C1 := g1C1 p q
  set C2 := g1C2 N q
  set Ctot := g1Ctot N p q
  set β := g1Beta N p q
  have hCtot_pos : 0 < Ctot := lt_of_lt_of_le zero_lt_one hB.2.2.1
  have hβ_gt : 1 < β := hB.2.2.2
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ_gt
  set M1 := max 1 m
  set C := max (√(N : ℝ) * M1 ^ 2 * m ^ (-2 : ℝ))
    (max (|q| * M * M1 ^ 2 * m ^ (q - 3))
      (max (2 * (β - 1) * M1 ^ 2 * m ^ (-2 : ℝ)) (4 * M1 ^ 2 * m ^ (-2 : ℝ))))
  have hC_pos : 0 < C := by
    have hM1 : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact lt_of_lt_of_le (by positivity : 0 < 4 * M1 ^ 2 * m ^ (-2 : ℝ))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨C, hC_pos, fun {α} hα_lo hα_hi {Ω u} hu hu_le {x₀ R} hR hball {k} => ?_⟩
  dsimp only
  intro x hx hz
  set f : ℝ → ℝ := fun s ↦ m * (s + 1) ^ β - 2 * m
  set v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (2 - u y / m) ^ (β⁻¹) - 1
  set η := etaCutoff x₀ R k
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2
  set z : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y ^ α * w y * η y
  have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) := hball hx
  have hu_pos : 0 < u x := hu.pos x hxΩ
  have hu_le_x : u x ≤ m := hu_le x hxΩ
  have hη_pos : 0 < η x := etaCutoff_pos_of_mem_ball hR k hx
  change 0 < z x at hz
  have hw_pos : 0 < w x :=
    pos_of_mul_pos_right (pos_of_mul_pos_left hz hη_pos.le) (Real.rpow_pos_of_pos hu_pos _).le
  have hv_all := v_bounds_and_rel hm_pos hβ_gt hu.contDiffOn hu.pos hu_le
  have hβ_eq : β - 1 = 2 / Ctot := by dsimp only [β, g1Beta]; ring
  obtain ⟨hf_c3, hf'_ge, hf'_le, hf''_pos, hratio_ge, hratio_le, hode⟩ :=
    f_derivs_and_bounds hm_pos hβ_gt hCtot_pos hβ_eq (hv_all.2.1 x hxΩ).1 (hv_all.2.1 x hxΩ).2.1
  have hf'_pos : 0 < deriv f (v x) := lt_of_lt_of_le (mul_pos hm_pos hβ_pos) hf'_ge
  have hgrad_u_nz : ∇ u x ≠ 0 :=
    grad_u_ne_zero_of_w_pos hf'_pos.ne' hw_pos (hv_all.2.2 x hxΩ)
  have hx_compl : x ∈ (openComplementGradZero u hu.contDiffOn : Set (EuclideanSpace ℝ (Fin N))) :=
    ⟨hxΩ, hgrad_u_nz⟩
  have hboot := contDiffOn_three_compl_gradZero hu
  have hu_c3 : ContDiffAt ℝ 3 u x :=
    hboot.1.contDiffAt ((openComplementGradZero u hu.contDiffOn).isOpen.mem_nhds hx_compl)
  have hv_c3 : ContDiffAt ℝ 3 v x := v_contDiffAt_three hm_pos hu_c3 hu_le_x
  have huv_nhds : u =ᶠ[𝓝 x] fun y ↦ -f (v y) := by
    filter_upwards [Ω.isOpen.mem_nhds hxΩ] with y hy; exact (hv_all.2.1 y hy).2.2.symm
  have hpde_nhds : ∀ᶠ y in 𝓝 x, -Δ u y = u y ^ p + M * ‖∇ u y‖ ^ q := by
    filter_upwards [(openComplementGradZero u hu.contDiffOn).isOpen.mem_nhds hx_compl] with y hy
    exact hboot.2 y hy
  have hη_c2 : ContDiffAt ℝ 2 η x :=
    ((contDiffOn_etaCutoff hR k).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)
  have hL := lem_L_wueta (M := M) (p := p) (q := q) (α := α) (γ := 1) hM.le le_rfl
    hu_pos hf_c3 hf'_pos.ne' hv_c3 huv_nhds hpde_nhds hη_c2 hη_pos.le hw_pos
  dsimp only at hL
  have hdiv_u : u x ^ (-α) * ellipticOp (driftVec M q α f v) z x ≤
      (-2 * hessNorm v x ^ 2 +
        (2 * p + 2 * (deriv (deriv f) (v x) * u x / deriv f (v x) ^ 2) + α) *
          u x ^ (p - 1) * w x +
        2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2) * η x -
      M * (q - 1) * (2 * |deriv f (v x)| ^ (q - 2) * deriv (deriv f) (v x) +
        α * |deriv f (v x)| ^ q * (u x)⁻¹) * w x ^ ((q + 2) / 2) * η x +
      (α * (α + 1) * (u x)⁻¹ ^ 2 * deriv f (v x) ^ 2 +
        2 * α * deriv (deriv f) (v x) * (u x)⁻¹) * w x ^ 2 * η x -
      2 * ⟪∇ w x, ∇ η x⟫_ℝ +
      w x * (|q| * M * |deriv f (v x)| ^ (q - 1) * w x ^ ((q - 1) / 2) +
        2 * |deriv (deriv f) (v x) / deriv f (v x)| * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖ +
      √(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm := by
    have hu_split : u x ^ (1 - α) * w x ^ (1 - (1 : ℝ)) = u x * u x ^ (-α) := by
      rw [sub_self, Real.rpow_zero, mul_one, show 1 - α = 1 + -α by ring,
        Real.rpow_add hu_pos, Real.rpow_one]
    have hpow_z : (fun y ↦ u y ^ α * w y ^ (1 : ℝ) * η y) = z := by ext y; simp [z]
    rw [hu_split, hpow_z] at hL
    have hmul := mul_le_mul_of_nonneg_left hL (inv_pos.2 hu_pos).le
    have hlhs : (u x)⁻¹ * (u x * u x ^ (-α) * ellipticOp (driftVec M q α f v) z x) =
        u x ^ (-α) * ellipticOp (driftVec M q α f v) z x := by field_simp [hu_pos.ne']
    rw [hlhs] at hmul
    exact hmul.trans_eq (by field_simp [hu_pos.ne']; ring)
  have hhess := neg_two_hessNorm_sub_two_inner_le (by omega : 0 < N)
    (hv_c3.of_le (by norm_num)) hη_pos
  have hΔv_eq := neg_laplacian_transformed_eq (hf_c3.of_le (by norm_num)) hf'_pos.ne'
    (hv_c3.of_le (by norm_num)) huv_nhds (hboot.2 x hx_compl)
  have hΔv_rew : -Δ v x = -(u x ^ p / deriv f (v x)) -
      M * (|deriv f (v x)| ^ q / deriv f (v x)) * w x ^ (q / 2) +
      (deriv (deriv f) (v x) / deriv f (v x)) * w x := by
    rwa [(hv_all.2.1 x hxΩ).2.2] at hΔv_eq
  have hΔv_sq := expand_neg_laplacian_v_sq (M := M) (p := p) (q := q)
    (f'' := deriv (deriv f) (v x)) hN_pos hM.le hu_pos hf'_pos hw_pos hη_pos.le
  rw [← hΔv_rew] at hΔv_sq
  set f' := deriv f (v x)
  set f'' := deriv (deriv f) (v x)
  have hf'_abs : |f'| = f' := abs_of_pos hf'_pos
  have hup_coeff : (2 * p + (2 * (N : ℝ) + 2) / (N : ℝ) * (f'' * u x / f' ^ 2) + α) *
      u x ^ (p - 1) * w x * η x ≤ 6 * p * u x ^ (p - 1) * w x * η x := by
    have hf''u_le : f'' * u x / f' ^ 2 ≤ 1 := by
      have h1 : f'' * u x / f' ^ 2 ≤ f'' * m / f' ^ 2 := by gcongr
      have hm_div : m / f' ≤ β⁻¹ := by
        rw [div_le_iff₀ hf'_pos]
        calc m = β⁻¹ * (m * β) := by field_simp [hβ_pos.ne']
          _ ≤ β⁻¹ * f' := by gcongr
      have h3 : (f'' / f') * (m / f') ≤ (β - 1) * β⁻¹ :=
        mul_le_mul hratio_le hm_div (div_nonneg hm_pos.le hf'_pos.le) (sub_nonneg.2 hβ_gt.le)
      have h4 : (β - 1) * β⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hβ_pos]; linarith only [hβ_gt]
      calc f'' * u x / f' ^ 2 ≤ f'' * m / f' ^ 2 := h1
        _ = (f'' / f') * (m / f') := by ring
        _ ≤ (β - 1) * β⁻¹ := h3
        _ ≤ 1 := h4
    have hcoeff_le : 2 * p + (2 * (N : ℝ) + 2) / (N : ℝ) * (f'' * u x / f' ^ 2) + α ≤ 6 * p := by
      have h1 : (2 * (N : ℝ) + 2) / (N : ℝ) * (f'' * u x / f' ^ 2) ≤
          (2 * (N : ℝ) + 2) / (N : ℝ) * 1 := by gcongr
      linarith only [h6p_le, hα_hi, h1]
    gcongr
  have hcross := young_q_cross_term (M := M) (q := q) hN_pos hf'_pos hw_pos hη_pos.le (f'' := f'')
  have halpha_q := young_q_alpha_term (M := M) (q := q) hN_pos hM.le hq2 hα_hi hu_pos hf'_pos
    hw_pos hη_pos.le
  have hα_props := alpha_range_props hN hq2 hα_lo hα_hi
  have hu2_term : (α * (α + 1) * (u x)⁻¹ ^ 2 * f' ^ 2 + 2 * α * f'' * (u x)⁻¹) *
        w x ^ 2 * η x +
      (if 1 < q then (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x +
        (N : ℝ) * α ^ 2 * f' ^ 2 * u x ^ (-2 : ℝ) * w x ^ 2 * η x else 0) ≤
      (α * (α + 1) / 2) * u x ^ (-2 : ℝ) * f' ^ 2 * w x ^ 2 * η x +
      (if 1 < q then (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x else 0) := by
    have h2α : 2 * α * f'' * (u x)⁻¹ ≤ 0 := by
      have hα_neg : 0 < -α := neg_pos.2 hα_hi
      have hpos : 0 ≤ 2 * (-α) * f'' * (u x)⁻¹ := by positivity
      linarith only [hpos]
    have hu_inv2 : (u x)⁻¹ ^ 2 = u x ^ (-2 : ℝ) := inv_sq_eq_rpow_neg_two hu_pos.le
    have hnn_base : 0 ≤ f' ^ 2 * u x ^ (-2 : ℝ) * w x ^ 2 * η x :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hu_pos.le _))
        (sq_nonneg _)) hη_pos.le
    have h2α_mul : 2 * α * f'' * (u x)⁻¹ * w x ^ 2 * η x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h2α (sq_nonneg _)) hη_pos.le
    split_ifs with hq1
    · have h1 := mul_le_mul_of_nonneg_right (by linarith only [hα_props.2.2.1] :
        α * (α + 1) + (N : ℝ) * α ^ 2 ≤ α * (α + 1) / 2) hnn_base
      rw [hu_inv2]; linarith only [h1, h2α_mul]
    · have h1 := mul_le_mul_of_nonneg_right (by linarith only [hα_props.2.1] :
        α * (α + 1) ≤ α * (α + 1) / 2) hnn_base
      rw [hu_inv2]; linarith only [h1, h2α_mul]
  have hw2_cancel :
      2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2 * η x +
        (C1 * (f'' / f') ^ 2 * w x ^ 2 * η x + C2 * (f'' / f') ^ 2 * w x ^ 2 * η x) ≤ 0 := by
    have hsum : C1 + C2 ≤ Ctot := by dsimp only [Ctot, g1Ctot]; linarith only
    have hode_le : 2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) +
        (C1 + C2) * (f'' / f') ^ 2 ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_right hsum (sq_nonneg (f'' / f')); linarith only [hode, h1]
    have h2 := mul_le_mul_of_nonneg_right hode_le (mul_nonneg (sq_nonneg (w x)) hη_pos.le)
    linarith only [h2]
  have hmain_absorp :
      6 * p * u x ^ (p - 1) * w x * η x - (M ^ 2 / (N : ℝ)) * f' ^ (2 * q - 2) * w x ^ q * η x -
        ((N : ℝ))⁻¹ * (u x ^ (2 * p) / f' ^ 2) * η x +
        ((M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x +
          C2 * (f'' / f') ^ 2 * w x ^ 2 * η x) +
        (if 1 < q then (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x else 0) ≤
      C1 * (f'' / f') ^ 2 * w x ^ 2 * η x + C2 * (f'' / f') ^ 2 * w x ^ 2 * η x := by
    rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
    · have hy_lt := young_up_lt_one hp1 hq_lt hu_pos
        (lt_of_lt_of_le (inv_pos.2 hCtot_pos) hratio_ge) hw_pos hη_pos.le
      have hmul_abs := mul_le_mul_of_nonneg_right
        (m_absorb_lt_one hN hM hpq hq_lt hu_pos hu_le_x hf'_le rfl hf'_pos hratio_ge)
        (mul_nonneg (Real.rpow_nonneg hw_pos.le q) hη_pos.le)
      simp only [← mul_assoc] at hmul_abs
      have hy_lt' : 6 * p * u x ^ (p - 1) * w x * η x ≤
          (2 - q)⁻¹ * (f'' / f') ^ (2 * q - 2) * u x ^ ((p - 1) * (2 - q)) * w x ^ q * η x +
            C1 * (f'' / f') ^ 2 * w x ^ 2 * η x := hy_lt
      rw [ite_eq_right (not_lt.2 hq_lt.le)]
      have hrem : 0 ≤ (M ^ 2 / (2 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x := by positivity
      have hu2p : 0 ≤ ((N : ℝ))⁻¹ * (u x ^ (2 * p) / f' ^ 2) * η x := by positivity
      linarith only [hy_lt', hmul_abs, hrem, hu2p,
        show -(M ^ 2 / (N : ℝ)) * f' ^ (2 * q - 2) * w x ^ q * η x +
            (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x +
            (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x =
          -((M ^ 2 / (2 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x) by ring]
    · have hmul_abs : 6 * p * u x ^ (p - 1) * w x * η x ≤
          (M ^ 2 / (4 * (N : ℝ))) * w x * η x := by
        have h := m_absorb_eq_one hN hM hpq hu_pos hu_le_x
        rw [mul_assoc (6 * p * u x ^ (p - 1)), mul_assoc (M ^ 2 / (4 * (N : ℝ)))]
        exact mul_le_mul_of_nonneg_right h (mul_nonneg hw_pos.le hη_pos.le)
      have hrem : 0 ≤ (M ^ 2 / (2 * (N : ℝ))) * w x * η x := by positivity
      have hu2p : 0 ≤ ((N : ℝ))⁻¹ * (u x ^ (2 * p) / f' ^ 2) * η x := by positivity
      have hC1_0 : C1 = 0 := by simp [C1, g1C1]
      rw [ite_eq_right (lt_irrefl 1), show f' ^ (2 * (1 : ℝ) - 2) = 1 by norm_num,
        Real.rpow_one, hC1_0]
      simp only [mul_one, zero_mul, zero_add]
      linarith only [hmul_abs, hrem, hu2p,
        show -(M ^ 2 / (N : ℝ)) * w x * η x + (M ^ 2 / (4 * (N : ℝ))) * w x * η x +
          (M ^ 2 / (4 * (N : ℝ))) * w x * η x = -((M ^ 2 / (2 * (N : ℝ))) * w x * η x) by ring]
    · have hy_gt := young_up_gt_one hN hM hp1 hq_gt hu_pos hf'_pos hw_pos hη_pos.le
      have habs_gt := m_absorb_gt_one hN hM hpq hq_gt hu_pos hf'_pos hη_pos.le hu_le_x
      have hrem : 0 ≤ (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x := by positivity
      have hC1_0 : C1 = 0 := by simp [C1, g1C1, not_lt.2 hq_gt.le]
      rw [ite_eq_left hq_gt, hC1_0]
      simp only [zero_mul, zero_add]
      linarith only [hy_gt, habs_gt, hrem,
        show -(M ^ 2 / (N : ℝ)) * f' ^ (2 * q - 2) * w x ^ q * η x +
            (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x +
            (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x +
            (M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x =
          -((M ^ 2 / (4 * (N : ℝ))) * f' ^ (2 * q - 2) * w x ^ q * η x) by ring]
  have hcombined : u x ^ (-α) * ellipticOp (driftVec M q α f v) z x ≤
      (α * (α + 1) / 2) * u x ^ (-2 : ℝ) * f' ^ 2 * w x ^ 2 * η x +
      (√(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm +
        w x * (|q| * M * f' ^ (q - 1) * w x ^ ((q - 1) / 2) +
          2 * |f'' / f'| * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖ +
        4 * w x * (η x)⁻¹ * ‖∇ η x‖ ^ 2) := by
    rw [hf'_abs] at hdiv_u
    have hsplit_2p : (2 * p + 2 * (f'' * u x / f' ^ 2) + α) * u x ^ (p - 1) * w x * η x +
        (2 / (N : ℝ)) * (f'' * u x / f' ^ 2) * u x ^ (p - 1) * w x * η x =
        (2 * p + (2 * (N : ℝ) + 2) / (N : ℝ) * (f'' * u x / f' ^ 2) + α) *
          u x ^ (p - 1) * w x * η x := by field_simp [hN_pos.ne']; ring
    have hsplit_q : -M * (q - 1) * (2 * f' ^ (q - 2) * f'' + α * f' ^ q * (u x)⁻¹) *
          w x ^ ((q + 2) / 2) * η x +
        (2 / (N : ℝ)) * M * f' ^ (q - 2) * f'' * w x ^ ((q + 2) / 2) * η x =
        -2 * M * (q - ((N : ℝ) + 1) / (N : ℝ)) * f' ^ (q - 2) * f'' * w x ^ ((q + 2) / 2) * η x +
        (-M * α * (q - 1) * f' ^ q * (u x)⁻¹ * w x ^ ((q + 2) / 2) * η x) := by
      field_simp [hN_pos.ne']; ring
    linarith only [hdiv_u, hhess, hΔv_sq, hup_coeff, hcross, halpha_q, hu2_term, hw2_cancel,
      hmain_absorp, hsplit_2p, hsplit_q]
  have hmul_scale := mul_le_mul_of_nonneg_left hcombined (by positivity :
    0 ≤ u x ^ 2 * f' ^ (-2 : ℝ) * w x ^ (-2 : ℝ) * (η x)⁻¹)
  have hlhs_fin : u x ^ 2 * f' ^ (-2 : ℝ) * w x ^ (-2 : ℝ) * (η x)⁻¹ *
        (u x ^ (-α) * ellipticOp (driftVec M q α f v) z x) =
      u x ^ (2 - α) * f' ^ (-2 : ℝ) * w x ^ (-2 : ℝ) * (η x)⁻¹ *
        ellipticOp (driftVec M q α f v) z x := by
    have hu_comb : u x ^ 2 * u x ^ (-α) = u x ^ (2 - α) := by
      rw [← Real.rpow_natCast (u x) 2, ← Real.rpow_add hu_pos]; push_cast; ring_nf
    calc _ = (u x ^ 2 * u x ^ (-α)) * f' ^ (-2 : ℝ) * w x ^ (-2 : ℝ) * (η x)⁻¹ *
            ellipticOp (driftVec M q α f v) z x := by ring
      _ = _ := by rw [hu_comb]
  have halpha_fin : u x ^ 2 * f' ^ (-2 : ℝ) * w x ^ (-2 : ℝ) * (η x)⁻¹ *
        ((α * (α + 1) / 2) * u x ^ (-2 : ℝ) * f' ^ 2 * w x ^ 2 * η x) =
      α * (α + 1) / 2 := by
    have hu_id := rpow_two_mul_neg_two hu_pos
    have hf_id : f' ^ (-2 : ℝ) * f' ^ 2 = 1 := (mul_comm _ _).trans (rpow_two_mul_neg_two hf'_pos)
    have hw_id : w x ^ (-2 : ℝ) * w x ^ 2 = 1 := (mul_comm _ _).trans (rpow_two_mul_neg_two hw_pos)
    calc _ = (α * (α + 1) / 2) * (u x ^ 2 * u x ^ (-2 : ℝ)) * (f' ^ (-2 : ℝ) * f' ^ 2) *
            (w x ^ (-2 : ℝ) * w x ^ 2) * ((η x)⁻¹ * η x) := by ring
      _ = _ := by rw [hu_id, hf_id, hw_id, inv_mul_cancel₀ hη_pos.ne']; ring
  have hm_le_f' : m ≤ f' := (le_mul_of_one_le_right hm_pos.le hβ_gt.le).trans hf'_ge
  have hf''_abs_le : |f'' / f'| ≤ β - 1 := by
    rwa [abs_of_pos (div_pos hf''_pos hf'_pos)]
  have hC1_le : √(N : ℝ) * M1 ^ 2 * m ^ (-2 : ℝ) ≤ C := le_max_left _ _
  have hC2_le : |q| * M * M1 ^ 2 * m ^ (q - 3) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3_le : 2 * (β - 1) * M1 ^ 2 * m ^ (-2 : ℝ) ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC4_le : 4 * M1 ^ 2 * m ^ (-2 : ℝ) ≤ C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have herr := error_terms_scale (N := N) (M := M) (q := q) (α := α) (u := u x) (f' := f')
    (f'' := f'') (w := w x) (η := η x) (hs := (fderiv ℝ (∇ η) x).hilbertSchmidtNorm)
    (ngη := ‖∇ η x‖) (C := C) (m_val := m) (β_m1 := β - 1) hα_props.1
    hα_props.2.2.2.1 hα_props.2.2.2.2.1 hα_props.2.2.2.2.2.1 hα_props.2.2.2.2.2.2 hq2
    hu_pos (hu_le_x.trans (le_max_right 1 m)) hm_le_f' hm_pos
    hf''_abs_le (sub_nonneg.2 hβ_gt.le) hM hw_pos
    hη_pos (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (norm_nonneg _)
    hC1_le hC2_le hC3_le hC4_le
  rw [mul_add, halpha_fin, hlhs_fin] at hmul_scale
  have hfin := hmul_scale.trans (add_le_add le_rfl herr)
  dsimp only [z, w, v, f, η, β, g1Beta, g1Ctot] at hfin
  exact hfin

/-- **Lemma `lem:p>N+3,q<2p/(p+1)`** (TeX lines 829–845): pointwise differential inequality for
`z = u^α w η` in `G_1 = {(p, q) | p ≥ (N + 3) / (N - 1), q < 2p / (p + 1)}` on
`{x ∈ ball x₀ (3 * R / 4) | 0 < z x}`, with `c = c(N, p, q) > 0` and `C = C(N, M, p, q) > 0`
independent of `α`. -/
theorem lem_G1_ineq {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG1 N p q) :
    ∃ c : ℝ, 0 < c ∧ ∀ {M : ℝ}, 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ {α : ℝ}, max (-(3 * (N : ℝ))⁻¹) (-4 / (3 - q)) < α → α < 0 →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakSolutionEq1 N M p q Ω u →
          (∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            u y ≤ c * M ^ (2 / (2 * p - (p + 1) * q))) →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ}, 0 < R →
            ball x₀ (3 * R / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
            ∀ {k : ℕ},
              (let m := c * M ^ (2 / (2 * p - (p + 1) * q))
              let C1 := if q < 1 then (1 - q) / (2 - q) * (6 * p) ^ ((2 - q) / (1 - q)) else 0
              let C2 := 4 * (N : ℝ) * (q - ((N : ℝ) + 1) / (N : ℝ)) ^ 2
              let β := 1 + 2 / (C1 + C2 + 1)
              let f : ℝ → ℝ := fun s ↦ m * (s + 1) ^ β - 2 * m
              let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (2 - u y / m) ^ (β⁻¹) - 1
              let η := etaCutoff x₀ R k
              let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2
              let z : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y ^ α * w y * η y
              ∀ x ∈ ball x₀ (3 * R / 4), 0 < z x →
                u x ^ (2 - α) * (deriv f (v x)) ^ (-2 : ℝ) * w x ^ (-2 : ℝ) * (η x)⁻¹ *
                    ellipticOp (driftVec M q α f v) z x ≤
                  α * (α + 1) / 2 +
                  C * (z x ^ (-1 : ℝ) * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm +
                    z x ^ (-((3 - q) / 2)) * η x ^ ((1 - q) / 2) * ‖∇ η x‖ +
                    z x ^ (-((1 : ℝ) / 2)) * η x ^ (-((1 : ℝ) / 2)) * ‖∇ η x‖ +
                    z x ^ (-1 : ℝ) * (η x)⁻¹ * ‖∇ η x‖ ^ 2)) := by
  refine ⟨g1SmallConst N p q, g1SmallConst_pos hN hpq, fun {M} hM ↦ ?_⟩
  simpa only [g1C1, g1C2] using lem_G1_ineq_const hN hpq hM

private lemma superlevel_grad_term {C C_eta ε B CA R z_val η_val ngη_val k b : ℝ}
    (hB_def : B = 4 * C * C_eta / ε * 4)
    (hC : 0 < C) (hC_eta : 0 < C_eta) (hε : 0 < ε) (hR : 0 < R)
    (hη_pos : 0 < η_val) (hη_le : η_val ≤ 1) (hk : 0 < k) (hb : 0 ≤ b + 1 / 2)
    (hng : ngη_val ≤ C_eta * R⁻¹ * η_val ^ ((1 : ℝ) / 2))
    (hCA_ge : B ^ k⁻¹ ≤ CA) (hz_gt : CA * R ^ (-k⁻¹) < z_val) :
    C * (z_val ^ (-k) * η_val ^ b * ngη_val) < ε / 4 := by
  have hB_pos : 0 < B := by rw [hB_def]; positivity
  have hCA_pos : 0 < CA := lt_of_lt_of_le (Real.rpow_pos_of_pos hB_pos _) hCA_ge
  have hη_comb : η_val ^ b * η_val ^ ((1 : ℝ) / 2) ≤ 1 := by
    rw [← Real.rpow_add hη_pos]
    exact Real.rpow_le_one hη_pos.le hη_le hb
  have hng_le : η_val ^ b * ngη_val ≤ C_eta * R⁻¹ := by
    calc _ ≤ η_val ^ b * (C_eta * R⁻¹ * η_val ^ ((1 : ℝ) / 2)) := by gcongr
      _ = C_eta * R⁻¹ * (η_val ^ b * η_val ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ C_eta * R⁻¹ * 1 := by gcongr
      _ = C_eta * R⁻¹ := mul_one _
  have hz_pos : 0 < z_val := lt_trans (by positivity) hz_gt
  have hz_pow : z_val ^ (-k) < CA ^ (-k) * R := by
    calc _ < (CA * R ^ (-k⁻¹)) ^ (-k) :=
          Real.rpow_lt_rpow_of_neg (by positivity) hz_gt (by linarith)
      _ = CA ^ (-k) * R := by
          rw [Real.mul_rpow hCA_pos.le (by positivity), ← Real.rpow_mul hR.le,
            neg_mul_neg, inv_mul_cancel₀ hk.ne', Real.rpow_one]
  have hB_pow : CA ^ (-k) ≤ B⁻¹ := by
    calc _ ≤ (B ^ k⁻¹) ^ (-k) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hCA_ge (by linarith)
      _ = B⁻¹ := by
          rw [← Real.rpow_mul hB_pos.le, mul_neg, inv_mul_cancel₀ hk.ne', Real.rpow_neg_one]
  have hz_nn : 0 ≤ z_val ^ (-k) := Real.rpow_nonneg hz_pos.le _
  calc C * (z_val ^ (-k) * η_val ^ b * ngη_val)
      = C * (z_val ^ (-k) * (η_val ^ b * ngη_val)) := by ring
    _ ≤ C * (z_val ^ (-k) * (C_eta * R⁻¹)) := by gcongr
    _ < C * (CA ^ (-k) * R * (C_eta * R⁻¹)) := by gcongr
    _ = C * C_eta * CA ^ (-k) := by field_simp [hR.ne']
    _ ≤ C * C_eta * B⁻¹ := by gcongr
    _ = ε / 16 := by rw [hB_def]; field_simp [hε.ne']; ring
    _ ≤ ε / 4 := by linarith

private lemma superlevel_strict_neg {q α C C_eta R z_val η_val hs_val ngη_val qη_val : ℝ}
    (hq : q < 2) (hC : 0 < C) (hC_eta : 0 < C_eta) (hR : 0 < R)
    (hη_pos : 0 < η_val) (hη_le : η_val ≤ 1) (hε_pos : 0 < -(α * (α + 1)) / 2)
    (h1 : hs_val ≤ C_eta * R⁻¹ ^ 2 * η_val ^ ((1 : ℝ) / 2))
    (h2 : ngη_val ≤ C_eta * R⁻¹ * η_val ^ ((1 : ℝ) / 2))
    (h3 : qη_val ≤ C_eta * R⁻¹ ^ 2 * η_val ^ ((1 : ℝ) / 2))
    (hz_gt : max (4 * C * C_eta / (-(α * (α + 1)) / 2) * 4)
        (max ((4 * C * C_eta / (-(α * (α + 1)) / 2) * 4) ^ 2)
          ((4 * C * C_eta / (-(α * (α + 1)) / 2) * 4) ^ (2 / (3 - q)))) *
        (R⁻¹ ^ 2 + R ^ (-(2 / (3 - q)))) < z_val) :
    α * (α + 1) / 2 +
      C * (z_val ^ (-1 : ℝ) * hs_val +
        z_val ^ (-((3 - q) / 2)) * η_val ^ ((1 - q) / 2) * ngη_val +
        z_val ^ (-((1 : ℝ) / 2)) * η_val ^ (-((1 : ℝ) / 2)) * ngη_val +
        z_val ^ (-1 : ℝ) * qη_val) < 0 := by
  set ε := -(α * (α + 1)) / 2
  set B := 4 * C * C_eta / ε * 4
  set CA := max B (max (B ^ 2) (B ^ (2 / (3 - q))))
  have h3q_pos : 0 < 3 - q := by linarith
  have hB_pos : 0 < B := by positivity
  have hCA_pos : 0 < CA := lt_of_lt_of_le hB_pos (le_max_left _ _)
  have hz_gt_R2 : CA * R⁻¹ ^ 2 < z_val := by
    nlinarith [mul_pos hCA_pos (Real.rpow_pos_of_pos hR (-(2 / (3 - q))))]
  have hz_gt_R3q : CA * R ^ (-(2 / (3 - q))) < z_val := by
    nlinarith [mul_pos hCA_pos (by positivity : 0 < R⁻¹ ^ 2)]
  have hz_pos : 0 < z_val := lt_trans (by positivity) hz_gt_R2
  have hη_half_le : η_val ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hη_pos.le hη_le (by norm_num)
  have hz_inv : z_val ^ (-1 : ℝ) < (CA * R⁻¹ ^ 2)⁻¹ := by
    rw [Real.rpow_neg_one]; exact (inv_lt_inv₀ hz_pos (by positivity)).2 hz_gt_R2
  have hCA_B : C * C_eta / CA ≤ ε / 4 := by
    rw [div_le_div_iff₀ hCA_pos (by norm_num : (0 : ℝ) < 4)]
    calc C * C_eta * 4 ≤ ε * B := by
          dsimp only [B]; field_simp [hε_pos.ne']; linarith [mul_pos hC hC_eta]
      _ ≤ ε * CA := mul_le_mul_of_nonneg_left (le_max_left _ _) hε_pos.le
  have hbound_R2 : ∀ x_val : ℝ, x_val ≤ C_eta * R⁻¹ ^ 2 * η_val ^ ((1 : ℝ) / 2) →
      C * (z_val ^ (-1 : ℝ) * x_val) < ε / 4 := fun x_val hx_le ↦ by
    have hx_le' : x_val ≤ C_eta * R⁻¹ ^ 2 :=
      hx_le.trans ((mul_le_mul_of_nonneg_left hη_half_le (by positivity)).trans_eq (mul_one _))
    calc C * (z_val ^ (-1 : ℝ) * x_val) ≤ C * (z_val ^ (-1 : ℝ) * (C_eta * R⁻¹ ^ 2)) := by gcongr
      _ < C * ((CA * R⁻¹ ^ 2)⁻¹ * (C_eta * R⁻¹ ^ 2)) := by gcongr
      _ = C * C_eta / CA := by field_simp [hCA_pos.ne', hR.ne']
      _ ≤ ε / 4 := hCA_B
  have hterm1 := hbound_R2 hs_val h1
  have hterm4 := hbound_R2 qη_val h3
  have hterm2 := superlevel_grad_term (CA := CA) (k := (3 - q) / 2) (b := (1 - q) / 2)
    (rfl : B = 4 * C * C_eta / ε * 4) hC hC_eta hε_pos hR hη_pos hη_le
    (by linarith) (by linarith) h2
    (by rw [inv_div]; exact (le_max_right _ _).trans (le_max_right _ _))
    (by rw [inv_div]; exact hz_gt_R3q)
  have hterm3 := superlevel_grad_term (CA := CA) (k := (1 : ℝ) / 2) (b := -((1 : ℝ) / 2))
    (rfl : B = 4 * C * C_eta / ε * 4) hC hC_eta hε_pos hR hη_pos hη_le
    (by norm_num) (by norm_num) h2
    (by rw [show ((1 : ℝ) / 2)⁻¹ = (2 : ℝ) by norm_num, Real.rpow_two]
        exact (le_max_left _ _).trans (le_max_right _ _))
    (by rw [show ((1 : ℝ) / 2)⁻¹ = (2 : ℝ) by norm_num, Real.rpow_neg hR.le,
          ← Real.inv_rpow hR.le, Real.rpow_two]
        exact hz_gt_R2)
  dsimp only [ε] at hterm1 hterm2 hterm3 hterm4; linarith

/-- Local gradient estimate part of **Theorem `theorem:p>N+3,q<1`** (TeX lines 245–255)
in `G_1`, with explicit smallness constant `g1SmallConst N p q`. -/
theorem theorem_G1_estimate {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG1 N p q)
    {M : ℝ} (hM : 0 < M) {α : ℝ} (hα_lo : max (-(3 * (N : ℝ))⁻¹) (-4 / (3 - q)) < α)
    (hα_hi : α < 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
          u x ≤ g1SmallConst N p q * M ^ (2 / (2 * p - (p + 1) * q))) →
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ‖∇ (fun y ↦ u y ^ ((α + 2) / 2)) x‖ ≤
            C * (infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-1 : ℝ) +
              infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(1 / (3 - q)))) := by
  obtain ⟨hN_pos, hp1, hq2, h3q, hE_pos, _⟩ := inG1_params hN hpq
  have hα_props := alpha_range_props hN hq2 hα_lo hα_hi
  obtain ⟨C_ineq, hC_ineq_pos, hineq⟩ := lem_G1_ineq_const hN hpq hM
  obtain ⟨C_eta, hC_eta_pos, hη_bounds⟩ :=
    etaCutoff_bounds (N := N) (a := (1 : ℝ) / 2) (k := 4) (by norm_num) (by norm_num)
  set c := g1SmallConst N p q
  have hc_pos : 0 < c := g1SmallConst_pos hN hpq
  set m := c * M ^ (2 / (2 * p - (p + 1) * q))
  have hm_pos : 0 < m := by positivity
  set β := g1Beta N p q
  have hβ_gt : 1 < β := (g1Ctot_ge_one (N := N) (q := q) hp1).2.2.2
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ_gt
  have hCtot_pos : 0 < g1Ctot N p q :=
    lt_of_lt_of_le zero_lt_one (g1Ctot_ge_one (N := N) (q := q) hp1).2.2.1
  have hβ_eq : β - 1 = 2 / g1Ctot N p q := by dsimp only [β, g1Beta]; ring
  set ε := -(α * (α + 1)) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith [hα_props.2.1]
  set B := 4 * C_ineq * C_eta / ε * 4
  set CA := max B (max (B ^ 2) (B ^ (2 / (3 - q))))
  have hB_pos : 0 < B := by positivity
  have hCA_pos : 0 < CA := lt_of_lt_of_le hB_pos (le_max_left _ _)
  set C_est := ((α + 2) / 2) * (2 * β * m) * √CA
  have hC_est_pos : 0 < C_est := by
    have hα2_pos : 0 < α + 2 := hα_props.1
    have hrt : 0 < √CA := Real.sqrt_pos.2 hCA_pos
    positivity
  refine ⟨C_est, hC_est_pos, fun {Ω u} hΩ_ne hu hu_le x₀ hx₀ ↦ ?_⟩
  have hΩ_set_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ Set.univ := fun h ↦ hΩ_ne (Opens.ext h)
  set R := infDist x₀ (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ
  have hR_pos : 0 < R := EuclideanGeometry.infDist_compl_pos_of_isOpen Ω.isOpen hΩ_set_ne hx₀
  have hcb_sub_Ω : closedBall x₀ (3 * R / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (closedBall_subset_ball (by linarith)).trans Metric.ball_infDist_compl_subset
  have hball34_sub_Ω : ball x₀ (3 * R / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    ball_subset_closedBall.trans hcb_sub_Ω
  set f : ℝ → ℝ := fun s ↦ m * (s + 1) ^ β - 2 * m
  set v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (2 - u y / m) ^ (β⁻¹) - 1
  set η := etaCutoff x₀ R 4
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2
  set z : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y ^ α * w y * η y
  set A := CA * (R⁻¹ ^ 2 + R ^ (-(2 / (3 - q))))
  have hA_pos : 0 < A := by positivity
  have hv_all := v_bounds_and_rel hm_pos hβ_gt hu.contDiffOn hu.pos hu_le
  have hz_cont : ContinuousOn z (closedBall x₀ (3 * R / 4)) := by
    have hua_cont : ContinuousOn (fun y ↦ u y ^ α) Ω :=
      hu.contDiffOn.continuousOn.rpow_const fun y hy ↦ Or.inl (hu.pos y hy).ne'
    have hgrad_v_cont : ContinuousOn (∇ v) Ω :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
        (hv_all.1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
    exact ((hua_cont.mul (hgrad_v_cont.norm.pow 2)).mul
      (continuous_etaCutoff x₀ R 4).continuousOn).mono hcb_sub_Ω
  have hz_bdry : ∀ y ∈ sphere x₀ (3 * R / 4), z y ≤ A := fun y hy ↦ by
    have hη0 : η y = 0 := etaCutoff_eq_zero_of_le_dist hR_pos (by norm_num : 1 ≤ 4)
      (by rw [mem_sphere.1 hy])
    simp [z, hη0, hA_pos.le]
  have hz_c2 : ∀ y ∈ ball x₀ (3 * R / 4), A < z y → ContDiffAt ℝ 2 z y := fun y hy hzy ↦ by
    have hyΩ : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) := hball34_sub_Ω hy
    have hw_pos : 0 < w y := pos_of_mul_pos_right
      (pos_of_mul_pos_left (lt_trans hA_pos hzy) (etaCutoff_pos_of_mem_ball hR_pos 4 hy).le)
      (Real.rpow_pos_of_pos (hu.pos y hyΩ) _).le
    have hf'_pos : 0 < deriv f (v y) := lt_of_lt_of_le (mul_pos hm_pos hβ_pos)
      (f_derivs_and_bounds hm_pos hβ_gt hCtot_pos hβ_eq
        (hv_all.2.1 y hyΩ).1 (hv_all.2.1 y hyΩ).2.1).2.1
    have hgrad_u_nz : ∇ u y ≠ 0 :=
      grad_u_ne_zero_of_w_pos hf'_pos.ne' hw_pos (hv_all.2.2 y hyΩ)
    have hu_c3 : ContDiffAt ℝ 3 u y := (contDiffOn_three_compl_gradZero hu).1.contDiffAt
      ((openComplementGradZero u hu.contDiffOn).isOpen.mem_nhds ⟨hyΩ, hgrad_u_nz⟩)
    have hv_c3 : ContDiffAt ℝ 3 v y := v_contDiffAt_three hm_pos hu_c3 (hu_le y hyΩ)
    have hw_c2 : ContDiffAt ℝ 2 w y := by
      have heq : w = fun t ↦ ⟪∇ v t, ∇ v t⟫_ℝ := funext fun t ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact (hv_c3.gradient_right (by norm_num)).inner ℝ
        (hv_c3.gradient_right (by norm_num))
    have hua_c2 : ContDiffAt ℝ 2 (fun t ↦ u t ^ α) y :=
      (Real.contDiffAt_rpow_const_of_ne (p := α) (hu.pos y hyΩ).ne').comp y
        (hu_c3.of_le (by norm_num))
    exact (hua_c2.mul hw_c2).mul
      (((contDiffOn_etaCutoff hR_pos 4).contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp))
  have hz_pde : ∀ y ∈ ball x₀ (3 * R / 4), A < z y →
      -Δ z y + ⟪driftVec M q α f v y, ∇ z y⟫_ℝ < 0 := fun y hy hzy ↦ by
    have hyΩ : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) := hball34_sub_Ω hy
    have hz_pos : 0 < z y := lt_trans hA_pos hzy
    have hη_pos : 0 < η y := etaCutoff_pos_of_mem_ball hR_pos 4 hy
    have hw_pos : 0 < w y := pos_of_mul_pos_right
      (pos_of_mul_pos_left hz_pos hη_pos.le) (Real.rpow_pos_of_pos (hu.pos y hyΩ) _).le
    have hf'_pos : 0 < deriv f (v y) := lt_of_lt_of_le (mul_pos hm_pos hβ_pos)
      (f_derivs_and_bounds hm_pos hβ_gt hCtot_pos hβ_eq
        (hv_all.2.1 y hyΩ).1 (hv_all.2.1 y hyΩ).2.1).2.1
    have hpt := hineq hα_lo hα_hi hu hu_le hR_pos hball34_sub_Ω (k := 4) y hy
    dsimp only [g1Beta, g1Ctot] at hpt hzy ⊢
    change 0 < u y ^ α * ‖∇ (fun y ↦ (2 - u y / m) ^ (1 + 2 / (g1C1 p q + g1C2 N q + 1))⁻¹ - 1)
      y‖ ^ 2 * etaCutoff x₀ R 4 y at hz_pos
    have hpt' := hpt hz_pos
    have hηb := hη_bounds x₀ hR_pos hy; dsimp only at hηb
    have hstrict := superlevel_strict_neg hq2 hC_ineq_pos hC_eta_pos hR_pos hη_pos
      (etaCutoff_le_one x₀ R 4 y) hε_pos hηb.2.1 hηb.1 hηb.2.2 hzy
    rw [← mul_assoc (z y ^ (-1 : ℝ))] at hstrict
    have hpref_nn : 0 ≤ u y ^ (2 - α) * (deriv f (v y)) ^ (-2 : ℝ) * w y ^ (-2 : ℝ) * (η y)⁻¹ := by
      have hu_y := hu.pos y hyΩ; positivity
    dsimp only [f, v, w, z, η, β, g1Beta, g1Ctot] at hpref_nn hstrict
    exact neg_of_mul_neg_right (hpt'.trans_lt hstrict) hpref_nn
  have hz_x₀ : z x₀ ≤ A := max_principle_superlevel (by positivity : 0 < 3 * R / 4)
    hz_cont hz_bdry hz_c2 hz_pde x₀ (mem_closedBall_self (by positivity))
  have hw_x₀_le : u x₀ ^ α * w x₀ ≤ A := by
    have hη1 : η x₀ = 1 := etaCutoff_self x₀ R 4; simpa [z, hη1] using hz_x₀
  have hu_x₀_pos : 0 < u x₀ := hu.pos x₀ hx₀
  have hu_diff : DifferentiableAt ℝ u x₀ :=
    (hu.contDiffOn.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx₀)
  have hgrad_pow := grad_rpow_add_two_half hu_x₀_pos hu_diff α
  have hf_b₀ := f_derivs_and_bounds hm_pos hβ_gt hCtot_pos hβ_eq
    (hv_all.2.1 x₀ hx₀).1 (hv_all.2.1 x₀ hx₀).2.1
  have hf'_x₀_pos : 0 < deriv f (v x₀) := lt_of_lt_of_le (mul_pos hm_pos hβ_pos) hf_b₀.2.1
  have hnorm_grad : ‖∇ (fun y ↦ u y ^ ((α + 2) / 2)) x₀‖ =
      ((α + 2) / 2) * deriv f (v x₀) * (u x₀ ^ (α / 2) * ‖∇ v x₀‖) := by
    rw [hgrad_pow, hv_all.2.2 x₀ hx₀, smul_smul, norm_smul, Real.norm_eq_abs]
    have hα2_pos : 0 < α + 2 := hα_props.1
    have hnn : 0 ≤ ((α + 2) / 2) * u x₀ ^ (α / 2) * deriv f (v x₀) := by positivity
    rw [show ((α + 2) / 2) * u x₀ ^ (α / 2) * (-deriv f (v x₀)) =
      -(((α + 2) / 2) * u x₀ ^ (α / 2) * deriv f (v x₀)) by ring, abs_neg, abs_of_nonneg hnn]
    ring
  have hroot_le : u x₀ ^ (α / 2) * ‖∇ v x₀‖ ≤ √CA * (R⁻¹ + R ^ (-(1 / (3 - q)))) := by
    have hu_sq : (u x₀ ^ (α / 2)) ^ 2 = u x₀ ^ α := by rw [rpow_sq_two hu_x₀_pos.le]; ring_nf
    have hR_sq : (R ^ (-(1 / (3 - q)))) ^ 2 = R ^ (-(2 / (3 - q))) := by
      rw [rpow_sq_two hR_pos.le]; ring_nf
    have hsum_le : R⁻¹ ^ 2 + R ^ (-(2 / (3 - q))) ≤ (R⁻¹ + R ^ (-(1 / (3 - q)))) ^ 2 := by
      have ha : 0 ≤ R⁻¹ := inv_nonneg.2 hR_pos.le
      have hb : 0 ≤ R ^ (-(1 / (3 - q))) := Real.rpow_nonneg hR_pos.le _
      rw [← hR_sq]; nlinarith
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (u x₀ ^ (α / 2) * ‖∇ v x₀‖) ^ 2
        = (u x₀ ^ (α / 2)) ^ 2 * ‖∇ v x₀‖ ^ 2 := mul_pow _ _ 2
      _ = u x₀ ^ α * w x₀ := by rw [hu_sq]
      _ ≤ A := hw_x₀_le
      _ ≤ CA * (R⁻¹ + R ^ (-(1 / (3 - q)))) ^ 2 := mul_le_mul_of_nonneg_left hsum_le hCA_pos.le
      _ = (√CA * (R⁻¹ + R ^ (-(1 / (3 - q))))) ^ 2 := by rw [mul_pow, Real.sq_sqrt hCA_pos.le]
  rw [hnorm_grad]
  calc ((α + 2) / 2) * deriv f (v x₀) * (u x₀ ^ (α / 2) * ‖∇ v x₀‖)
      ≤ ((α + 2) / 2) * (2 * β * m) * (√CA * (R⁻¹ + R ^ (-(1 / (3 - q))))) := by
        have hα2_pos : 0 < α + 2 := hα_props.1; have := hf_b₀.2.2.1; gcongr
    _ = C_est * (R ^ (-1 : ℝ) + R ^ (-(1 / (3 - q)))) := by rw [← Real.rpow_neg_one R]; ring

/-- Liouville nonexistence part of **Theorem `theorem:p>N+3,q<1`** (TeX lines 245–255)
in `G_1`, with explicit smallness constant `g1SmallConst N p q`. -/
theorem theorem_G1_liouville {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG1 N p q)
    {M : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsWeakSolutionEq1 N M p q ⊤ u)
    (hu_le : ∀ x, u x ≤ g1SmallConst N p q * M ^ (2 / (2 * p - (p + 1) * q))) : False := by
  obtain ⟨_, _, hq2, h3q, _, _⟩ := inG1_params hN hpq
  set L := max (-(3 * (N : ℝ))⁻¹) (-4 / (3 - q))
  have h3N_pos : (0 : ℝ) < 3 * (N : ℝ) := by linarith [(by exact_mod_cast hN : (2 : ℝ) ≤ N)]
  have h3q_pos : 0 < 3 - q := by linarith
  have hL_neg : L < 0 := max_lt (neg_lt_zero.2 (inv_pos.2 h3N_pos))
    (div_neg_of_neg_of_pos (by norm_num) h3q_pos)
  set α := L / 2
  have hα_lo : L < α := by dsimp only [α]; linarith
  have hα_hi : α < 0 := by dsimp only [α]; linarith
  have hα_props := alpha_range_props hN hq2 hα_lo hα_hi
  obtain ⟨C, _, hEst⟩ := theorem_G1_estimate hN hpq hu.M_pos hα_lo hα_hi
  have hgrad_all : ∀ x, ∇ u x = 0 := fun x ↦ by
    have hbound : ∀ R : ℝ, 0 < R →
        ‖∇ (fun y ↦ u y ^ ((α + 2) / 2)) x‖ ≤ C * (R ^ (-1 : ℝ) + R ^ (-(1 / (3 - q)))) := by
      intro R hR
      simpa [infDist_ball_compl (by omega : 0 < N) x hR] using
        hEst (ball_opens_ne_top (by omega : 0 < N) x hR) (hu.mono le_top)
          (fun y _ ↦ hu_le y) x (mem_ball_self hR)
    have ht_rhs : Tendsto (fun R : ℝ ↦ C * (R ^ (-1 : ℝ) + R ^ (-(1 / (3 - q)))))
        atTop (𝓝 (C * (0 + 0))) :=
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop zero_lt_one).add
        (tendsto_rpow_neg_atTop (div_pos zero_lt_one h3q_pos)))
    rw [add_zero, mul_zero] at ht_rhs
    have hnorm_le : ‖∇ (fun y ↦ u y ^ ((α + 2) / 2)) x‖ ≤ 0 :=
      ge_of_tendsto ht_rhs
        (eventually_atTop.2 ⟨1, fun R hR1 ↦ hbound R (lt_of_lt_of_le zero_lt_one hR1)⟩)
    have hgrad_pow0 : ∇ (fun y ↦ u y ^ ((α + 2) / 2)) x = 0 := norm_le_zero_iff.1 hnorm_le
    have hu_x_pos : 0 < u x := hu.pos x trivial
    have hu_diff : DifferentiableAt ℝ u x :=
      (hu.contDiffOn.differentiableOn one_ne_zero).differentiableAt (isOpen_univ.mem_nhds trivial)
    have hgrad_pow := grad_rpow_add_two_half hu_x_pos hu_diff α
    rw [hgrad_pow0, eq_comm, smul_eq_zero] at hgrad_pow
    have hα2_pos : 0 < α + 2 := hα_props.1
    exact hgrad_pow.resolve_left (by positivity)
  exact not_isWeakSolutionEq1_of_grad_eq_zero hu hgrad_all

/-- **Theorem `theorem:p>N+3,q<1`** (TeX lines 245–255): in `G_1`, there exists
`c = c(N, p, q) > 0` such that every positive weak solution `u` of `-Δu = u^p + M |∇u|^q`
satisfying `u ≤ c M^{2/(2p - (p+1)q)}` obeys the interior gradient estimate
`‖∇ (u^{(α+2)/2}) x‖ ≤ C (dist(x, ∂Ω)⁻¹ + dist(x, ∂Ω)^{-1/(3-q)})` on any proper open
domain `Ω ≠ ⊤`, and no such solution exists on `ℝ^N`. -/
theorem theorem_G1 {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG1 N p q) :
    ∃ c : ℝ, 0 < c ∧
      (∀ {M : ℝ}, 0 < M →
        ∀ {α : ℝ}, max (-(3 * (N : ℝ))⁻¹) (-4 / (3 - q)) < α → α < 0 →
          ∃ C : ℝ, 0 < C ∧
            ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
              Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
              (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
                u x ≤ c * M ^ (2 / (2 * p - (p + 1) * q))) →
              ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
                ‖∇ (fun y ↦ u y ^ ((α + 2) / 2)) x‖ ≤
                  C * (infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-1 : ℝ) +
                    infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(1 / (3 - q))))) ∧
      (∀ {M : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        IsWeakSolutionEq1 N M p q ⊤ u →
        (∀ x, u x ≤ c * M ^ (2 / (2 * p - (p + 1) * q))) → False) :=
  ⟨g1SmallConst N p q, g1SmallConst_pos hN hpq,
    fun {_M} hM {_α} hα_lo hα_hi ↦ theorem_G1_estimate hN hpq hM hα_lo hα_hi,
    fun hu hu_le ↦ theorem_G1_liouville hN hpq hu hu_le⟩

end MainTheorems

end Papers.arxiv_2609_13738
