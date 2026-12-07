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


public import Papers.arxiv_2609_29891.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Small-Monomer Dissipation and Logarithmic Entropy Weight Bounds

This module formalizes the uniform dissipation lower bound for small monomer densities (§2.1) and
the analytical properties of the logarithmic entropy weight $l(x) = x \ln^2(x) / (4 \Psi(x))$
(§2.2.1) from Jens Scholten, *Long Time Behaviour of the Two-Component Becker--Döring System*,
`arXiv:2609.29891v2`.

## Main declarations

* `exists_dnlin_ge_of_small_monomer`: uniform lower bound $D^{N,1}(c) \ge 1 / K$
  whenever $\min(c_{1,0}, c_{0,1}) \le \eta$ and at least half of each component mass lies in
  $\Omega_{\le N}$.
* `psiLogWeight`, `strictMonoOn_psiLogWeight`,
  `sq_sqrt_psi_sub_le`, `psiLogWeight_le_mul_rpow`: logarithmic entropy
  weight $l(x)$, its strict monotonicity on $[0, \infty)$, the mean-value bound for
  $(\sqrt{\Psi(x)} - \sqrt{\Psi(y)})^2$, and the power-rescaling bound $l(x) \le y \, l(x^{1/y})$.

## Source correspondence

* Small-monomer dissipation (`dissipationSmallMon`, Theorem 2.2): `DissipationEstimates.tex` §2.1,
  `theorems/dissipationSmallMon.tex`, `proofs/dissipationSmallMon.tex`.
* Logarithmic entropy weight bounds (`derivativeSqrtPsi`, `growthL`, Lemmas 2.9--2.10):
  `LogSobolevInequality.tex` §2.2.1, `lemmas/derivativeSqrtPsi.tex`, `lemmas/growthL.tex`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2609_29891

/-! ### Large Dissipation for Small Monomer Densities -/

private lemma typeIMassTrunc_one (c : ℕ × ℕ → ℝ) : typeIMassTrunc 1 c = c (1, 0) := by
  have hset : omegaLe 1 = {(1, 0), (0, 1)} := by
    ext p
    simp only [mem_omegaLe_iff, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  rw [typeIMassTrunc_def, hset, Finset.sum_pair (by decide)]
  simp

private lemma typeIIMassTrunc_one (c : ℕ × ℕ → ℝ) : typeIIMassTrunc 1 c = c (0, 1) := by
  have hset : omegaLe 1 = {(1, 0), (0, 1)} := by
    ext p
    simp only [mem_omegaLe_iff, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  rw [typeIIMassTrunc_def, hset, Finset.sum_pair (by decide)]
  simp

private lemma tailMass_nonneg {c : ℕ × ℕ → ℝ} (hc : InXPlus c) (M : ℕ) :
    0 ≤ tailMass M c := by
  rw [tailMass_def]
  exact tsum_nonneg fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hc.nonneg (mem_Omega_iff.mpr p.2.1))

private lemma sum_omegaLe_weighted_le_bdNorm {c : ℕ × ℕ → ℝ} (hc : InXPlus c) (N : ℕ) :
    ∑ p ∈ omegaLe N, ((p.1 + p.2 : ℕ) : ℝ) * c p ≤ bdNorm c := by
  have hdecomp := bdNorm_eq_trunc_add_tail hc N
  have htail := tailMass_nonneg hc (N + 1)
  have htrunc : typeIMassTrunc N c + typeIIMassTrunc N c =
      ∑ p ∈ omegaLe N, ((p.1 + p.2 : ℕ) : ℝ) * c p := by
    rw [typeIMassTrunc_def, typeIIMassTrunc_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    push_cast; ring
  linarith

private lemma typeIMassTrunc_eq_monomer_add_shift {N : ℕ} (hN : 2 ≤ N) (c : ℕ × ℕ → ℝ) :
    typeIMassTrunc N c =
      c (1, 0) + ∑ p ∈ omegaLe (N - 1), ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2) := by
  rw [typeIMassTrunc_def]
  have hpart : (omegaLe N).filter (fun q ↦ q.1 ≠ 0) =
      insert (1, 0) ((omegaLe (N - 1)).image (fun p ↦ (p.1 + 1, p.2))) := by
    ext ⟨r, s⟩
    simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq, Finset.mem_insert, Prod.mk.injEq,
      Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨h1, h2⟩, hr⟩
      rcases (by omega : r = 1 ∧ s = 0 ∨ 2 ≤ r + s) with ⟨rfl, rfl⟩ | hge
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨r - 1, s, ⟨by omega, by omega⟩, by omega, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨a, b, ⟨h1, h2⟩, rfl, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hsum_filt : ∑ q ∈ omegaLe N, (q.1 : ℝ) * c q =
      ∑ q ∈ (omegaLe N).filter (fun q ↦ q.1 ≠ 0), (q.1 : ℝ) * c q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q.1 = 0 <;> simp [hq]
  have hnotmem : (1, 0) ∉ (omegaLe (N - 1)).image (fun p ↦ (p.1 + 1, p.2)) := by
    simp only [Finset.mem_image, mem_omegaLe_iff, Prod.exists, Prod.mk.injEq, not_exists]
    rintro a b ⟨⟨h1, _⟩, ha, hb⟩; omega
  rw [hsum_filt, hpart, Finset.sum_insert hnotmem,
    Finset.sum_image (fun p _ q _ h ↦ by simpa [Prod.ext_iff] using h)]
  simp

private lemma sum_shift_fst_weighted_le_bdNorm {c : ℕ × ℕ → ℝ} (hc : InXPlus c) (N : ℕ) :
    ∑ p ∈ omegaLe (N - 1), ((p.1 + p.2 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2) ≤ bdNorm c := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) (omegaLe (N - 1)) :=
    fun _ _ _ _ h ↦ by simpa [Prod.ext_iff] using h
  have hsub : (omegaLe (N - 1)).image (fun p ↦ (p.1 + 1, p.2)) ⊆ omegaLe N := by
    intro q
    simp only [Finset.mem_image, mem_omegaLe_iff, Prod.exists]
    rintro ⟨a, b, ⟨h1, h2⟩, rfl⟩
    exact ⟨by omega, by omega⟩
  calc
    ∑ p ∈ omegaLe (N - 1), ((p.1 + p.2 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2)
        = ∑ q ∈ (omegaLe (N - 1)).image (fun p ↦ (p.1 + 1, p.2)),
            ((q.1 + q.2 : ℕ) : ℝ) * c q := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          congr 2; omega
    _ ≤ ∑ q ∈ omegaLe N, ((q.1 + q.2 : ℕ) : ℝ) * c q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦
            mul_nonneg (Nat.cast_nonneg _) (hc.nonneg (mem_Omega_of_mem_omegaLe hq))
    _ ≤ bdNorm c := sum_omegaLe_weighted_le_bdNorm hc N

private lemma dnlin_ge_of_small_fst {Q : ℕ × ℕ → ℝ} {lam ρ σ : ℝ}
    (hQpos : ∀ p ∈ Omega, 0 < Q p) (hlam : 0 < lam)
    (hCombR : ∀ p ∈ Omega,
      (1 / lam) * ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ Q p / Q (p.1 + 1, p.2))
    (hρ : 0 < ρ) (hσ : 0 < σ) {N : ℕ} {c : ℕ × ℕ → ℝ}
    (hcMass : InXPlusMass ρ σ c) (hTrunc : ρ / 2 ≤ typeIMassTrunc N c)
    (hc10 : c (1, 0) ≤ min (ρ / 8) (ρ / (32 * lam * (ρ + σ)))) :
    ENNReal.ofReal (ρ * Real.log 2 / (16 * lam)) ≤ dnlin Q N c := by
  classical
  obtain ⟨hc, hρ_eq, hσ_eq⟩ := hcMass
  have hnorm : bdNorm c = ρ + σ := by rw [bdNorm_eq_add_masses hc, hρ_eq, hσ_eq]
  have hc10_le8 : c (1, 0) ≤ ρ / 8 := hc10.trans (min_le_left _ _)
  have hc10_le32 : c (1, 0) ≤ ρ / (32 * lam * (ρ + σ)) := hc10.trans (min_le_right _ _)
  have hN : 2 ≤ N := by
    by_contra hlt
    rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl
    · simp [typeIMassTrunc_def] at hTrunc; linarith
    · rw [typeIMassTrunc_one] at hTrunc; linarith
  let ξ : ℝ := ρ / (8 * (ρ + σ))
  let S := (omegaLe (N - 1)).filter
    (fun p ↦ ξ ≤ ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ))
  have hS_compl : ∑ p ∈ (omegaLe (N - 1)).filter
      (fun p ↦ ¬ ξ ≤ ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)),
      ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2) ≤ ρ / 8 := by
    calc
      ∑ p ∈ (omegaLe (N - 1)).filter
          (fun p ↦ ¬ ξ ≤ ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)),
          ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2)
          ≤ ∑ p ∈ omegaLe (N - 1), ξ * (((p.1 + p.2 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hcp := hc.nonneg (succ_fst_mem_Omega p)
            have hden : (0 : ℝ) < ((p.1 + p.2 + 1 : ℕ) : ℝ) := by positivity
            split_ifs with hxi
            · positivity
            · have hlt : ((p.1 + 1 : ℕ) : ℝ) ≤ ξ * ((p.1 + p.2 + 1 : ℕ) : ℝ) :=
                ((div_lt_iff₀ hden).mp (lt_of_not_ge hxi)).le
              calc
                ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2)
                    ≤ (ξ * ((p.1 + p.2 + 1 : ℕ) : ℝ)) * c (p.1 + 1, p.2) :=
                      mul_le_mul_of_nonneg_right hlt hcp
                _ = ξ * (((p.1 + p.2 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2)) := by ring
      _ = ξ * ∑ p ∈ omegaLe (N - 1), ((p.1 + p.2 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2) := by
            rw [Finset.mul_sum]
      _ ≤ ξ * (ρ + σ) := mul_le_mul_of_nonneg_left
            (hnorm ▸ sum_shift_fst_weighted_le_bdNorm hc N) (by positivity)
      _ = ρ / 8 := by dsimp [ξ]; field_simp [(by linarith : ρ + σ ≠ 0)]
  have hS_ge : ρ / 4 ≤ ∑ p ∈ S, ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2) := by
    have htot := typeIMassTrunc_eq_monomer_add_shift hN c
    have hsplit := Finset.sum_filter_add_sum_filter_not (omegaLe (N - 1))
      (fun p ↦ ξ ≤ ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ))
      (fun p ↦ ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2))
    linarith
  let x : ℕ × ℕ → ℝ := fun p ↦ c (1, 0) * c p
  let y : ℕ × ℕ → ℝ := fun p ↦ Q p / Q (p.1 + 1, p.2) * c (p.1 + 1, p.2)
  let Slow := S.filter (fun p ↦ y p ≤ 2 * x p)
  let Shigh := S.filter (fun p ↦ ¬ y p ≤ 2 * x p)
  have hSlow_le : ∑ p ∈ Slow, ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2) ≤ ρ / 8 := by
    have hc10_nn : 0 ≤ c (1, 0) := hc.nonneg one_zero_mem_Omega
    calc
      ∑ p ∈ Slow, ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2)
          ≤ ∑ p ∈ omegaLe (N - 1), 4 * lam * c (1, 0) * (((p.1 + p.2 : ℕ) : ℝ) * c p) := by
            refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg
                ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun p hp _ ↦
                mul_nonneg (by positivity)
                  (mul_nonneg (Nat.cast_nonneg _) (hc.nonneg (mem_Omega_of_mem_omegaLe hp))))
            have hp_om : p ∈ Omega := mem_Omega_of_mem_omegaLe ((Finset.mem_filter.mp
              (Finset.mem_filter.mp hp).1).1)
            have hy_le : y p ≤ 2 * x p := (Finset.mem_filter.mp hp).2
            have hcomb := hCombR p hp_om
            have hden : (0 : ℝ) < ((p.1 + p.2 + 1 : ℕ) : ℝ) := by positivity
            have hcp1 := hc.nonneg (succ_fst_mem_Omega p)
            have h1 : (1 / lam) * ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) *
                c (p.1 + 1, p.2) ≤ 2 * (c (1, 0) * c p) :=
              (mul_le_mul_of_nonneg_right hcomb hcp1).trans hy_le
            have h2 : ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2) ≤
                2 * lam * c (1, 0) * (((p.1 + p.2 + 1 : ℕ) : ℝ) * c p) := by
              have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam.le hden.le)
              have hsimp : lam * ((p.1 + p.2 + 1 : ℕ) : ℝ) *
                  ((1 / lam) * ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) *
                    c (p.1 + 1, p.2)) = ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2) := by
                field_simp [hlam.ne', hden.ne']
              linarith
            have h2p : ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ 2 * ((p.1 + p.2 : ℕ) : ℝ) := by
              have hp1 : 1 ≤ p.1 + p.2 := mem_Omega_iff.mp hp_om
              exact_mod_cast (by omega : p.1 + p.2 + 1 ≤ 2 * (p.1 + p.2))
            calc
              ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2)
                  ≤ 2 * lam * c (1, 0) * (((p.1 + p.2 + 1 : ℕ) : ℝ) * c p) := h2
              _ ≤ 2 * lam * c (1, 0) * (2 * ((p.1 + p.2 : ℕ) : ℝ) * c p) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right h2p (hc.nonneg hp_om)) (by positivity)
              _ = 4 * lam * c (1, 0) * (((p.1 + p.2 : ℕ) : ℝ) * c p) := by ring
      _ = 4 * lam * c (1, 0) * ∑ p ∈ omegaLe (N - 1), ((p.1 + p.2 : ℕ) : ℝ) * c p := by
            rw [Finset.mul_sum]
      _ ≤ 4 * lam * c (1, 0) * (ρ + σ) := mul_le_mul_of_nonneg_left
            (hnorm ▸ sum_omegaLe_weighted_le_bdNorm hc (N - 1)) (by positivity)
      _ ≤ 4 * lam * (ρ / (32 * lam * (ρ + σ))) * (ρ + σ) := by
            gcongr
      _ = ρ / 8 := by field_simp [hlam.ne', (by linarith : ρ + σ ≠ 0)]; ring
  have hShigh_ge : ρ / 8 ≤ ∑ p ∈ Shigh, ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p ↦ y p ≤ 2 * x p)
      (fun p ↦ ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2))
    linarith
  have hterm : ∀ p ∈ Shigh,
      ENNReal.ofReal (Real.log 2 / (2 * lam) * (((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2))) ≤
        ENNReal.ofReal ((p.1 + p.2 + 1 : ℕ) : ℝ) * logDissKernel (x p) (y p) := by
    intro p hp
    have hp_om : p ∈ Omega := mem_Omega_of_mem_omegaLe
      ((Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
    have hgt : 2 * x p < y p := lt_of_not_ge (Finset.mem_filter.mp hp).2
    have hx_nn : 0 ≤ x p := mul_nonneg (hc.nonneg one_zero_mem_Omega) (hc.nonneg hp_om)
    have hQratio_pos : 0 < Q p / Q (p.1 + 1, p.2) :=
      div_pos (hQpos p hp_om) (hQpos (p.1 + 1, p.2) (succ_fst_mem_Omega p))
    have hcp1_pos : 0 < c (p.1 + 1, p.2) := by
      by_contra hle
      have hcp1_zero : c (p.1 + 1, p.2) = 0 :=
        le_antisymm (not_lt.mp hle) (hc.nonneg (succ_fst_mem_Omega p))
      have hy0 : y p = 0 := by simp [y, hcp1_zero]
      linarith
    have hy_pos : 0 < y p := mul_pos hQratio_pos hcp1_pos
    have hn_pos : (0 : ℝ) < ((p.1 + p.2 + 1 : ℕ) : ℝ) := by positivity
    rw [logDissKernel_symm]
    rcases hx_nn.eq_or_lt with hx0 | hx_pos
    · have h1 : ¬ (y p ≤ 0 ∧ x p ≤ 0) := fun h ↦ not_le.mpr hy_pos h.1
      have h2 : ¬ (0 < y p ∧ 0 < x p) := fun h ↦ hx0.not_lt h.2
      rw [logDissKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hn_pos).ne']
      exact le_top
    · have h1 : ¬ (y p ≤ 0 ∧ x p ≤ 0) := fun h ↦ not_le.mpr hy_pos h.1
      rw [logDissKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy_pos, hx_pos⟩ h), ← ENNReal.ofReal_mul hn_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog : Real.log 2 ≤ Real.log (y p / x p) :=
        Real.log_le_log zero_lt_two ((le_div_iff₀ hx_pos).mpr hgt.le)
      have hdiff : y p / 2 ≤ y p - x p := by linarith
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hcomb := hCombR p hp_om
      have hy_lo : (1 / lam) * (((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2)) ≤
          ((p.1 + p.2 + 1 : ℕ) : ℝ) * y p := by
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcomb hcp1_pos.le) hn_pos.le
        have hsimp : ((p.1 + p.2 + 1 : ℕ) : ℝ) *
            ((1 / lam) * ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2)) =
            (1 / lam) * (((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2)) := by
          field_simp [hn_pos.ne']
        linarith
      calc
        Real.log 2 / (2 * lam) * (((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2))
            = (Real.log 2 / 2) * ((1 / lam) * (((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2))) := by ring
        _ ≤ (Real.log 2 / 2) * (((p.1 + p.2 + 1 : ℕ) : ℝ) * y p) :=
              mul_le_mul_of_nonneg_left hy_lo (by positivity)
        _ = ((p.1 + p.2 + 1 : ℕ) : ℝ) * ((y p / 2) * Real.log 2) := by ring
        _ ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) * ((y p - x p) * Real.log (y p / x p)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hdiff hlog hlog2 (by linarith)) hn_pos.le
  have hlog2_nn : 0 ≤ Real.log 2 / (2 * lam) :=
    div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  calc
    ENNReal.ofReal (ρ * Real.log 2 / (16 * lam))
        = ENNReal.ofReal (Real.log 2 / (2 * lam) * (ρ / 8)) := by congr 1; ring
    _ ≤ ENNReal.ofReal (Real.log 2 / (2 * lam) *
          ∑ p ∈ Shigh, ((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hShigh_ge hlog2_nn)
    _ = ∑ p ∈ Shigh, ENNReal.ofReal
          (Real.log 2 / (2 * lam) * (((p.1 + 1 : ℕ) : ℝ) * c (p.1 + 1, p.2))) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun p _ ↦
            mul_nonneg hlog2_nn (mul_nonneg (Nat.cast_nonneg _) (hc.nonneg (succ_fst_mem_Omega p)))]
    _ ≤ ∑ p ∈ Shigh, ENNReal.ofReal ((p.1 + p.2 + 1 : ℕ) : ℝ) * logDissKernel (x p) (y p) :=
          Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ omegaLe (N - 1),
          ENNReal.ofReal ((p.1 + p.2 + 1 : ℕ) : ℝ) * logDissKernel (x p) (y p) :=
          Finset.sum_le_sum_of_subset
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    _ ≤ dnlin Q N c := by
          rw [dnlin_def]
          exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_right le_self_add _

private lemma dnlin_swap (Q : ℕ × ℕ → ℝ) (N : ℕ) (c : ℕ × ℕ → ℝ) :
    dnlin (Q ∘ Prod.swap) N (c ∘ Prod.swap) = dnlin Q N c := by
  rw [dnlin_def, dnlin_def]
  refine Finset.sum_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by
      rcases mem_omegaLe_iff.mp hp with ⟨h1, h2⟩
      exact mem_omegaLe_iff.mpr ⟨by simpa [add_comm] using h1, by simpa [add_comm] using h2⟩)
    (fun p _ q _ h ↦ Prod.swap_injective h)
    (fun p hp ↦ ⟨p.swap, by
      rcases mem_omegaLe_iff.mp hp with ⟨h1, h2⟩
      exact mem_omegaLe_iff.mpr ⟨by simpa [add_comm] using h1, by simpa [add_comm] using h2⟩,
      Prod.swap_swap p⟩)
    fun p _ ↦ ?_
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]
  congr 1
  exact add_comm _ _

/-- Uniform lower bound $D^{N,1}(c) \ge 1 / K$ on the truncated linearly weighted dissipation
whenever at least half of each monomer mass lies in $\Omega_{\le N}$ and $\min(c_{1,0}, c_{0,1})$
is sufficiently small. -/
theorem exists_dnlin_ge_of_small_monomer {Q : ℕ × ℕ → ℝ} {lam mu ρ σ : ℝ}
    (hQpos : ∀ p ∈ Omega, 0 < Q p)
    (hComb : HasBoundaryCombBounds Q lam mu) (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ η > 0, ∃ K > 0, ∀ (N : ℕ) (c : ℕ × ℕ → ℝ),
      InXPlusMass ρ σ c → ρ / 2 ≤ typeIMassTrunc N c → σ / 2 ≤ typeIIMassTrunc N c →
      min (c (1, 0)) (c (0, 1)) ≤ η → ENNReal.ofReal (1 / K) ≤ dnlin Q N c := by
  obtain ⟨hlam, hmu, hCombBounds⟩ := hComb
  let η₁ := min (ρ / 8) (ρ / (32 * lam * (ρ + σ)))
  let η₂ := min (σ / 8) (σ / (32 * mu * (σ + ρ)))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K₁ := 16 * lam / (ρ * Real.log 2)
  let K₂ := 16 * mu / (σ * Real.log 2)
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  have hη₂ : 0 < η₂ := lt_min (by positivity) (by positivity)
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, max K₁ K₂, lt_max_of_lt_left hK₁, ?_⟩
  intro N c hcMass hTruncI hTruncII hmin
  rcases min_le_iff.mp hmin with hc10 | hc01
  · have hlo := dnlin_ge_of_small_fst hQpos hlam (fun p hp ↦ (hCombBounds p hp).1) hρ hσ hcMass
      hTruncI (hc10.trans (min_le_left _ _))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlo
    have hKle : K₁ ≤ max K₁ K₂ := le_max_left _ _
    have hinv : 1 / max K₁ K₂ ≤ 1 / K₁ := one_div_le_one_div_of_le hK₁ hKle
    have h1 : 1 / K₁ = ρ * Real.log 2 / (16 * lam) := by
      dsimp [K₁]; field_simp [hlam.ne', hρ.ne', hlog2.ne']
    linarith
  · have hswap_om : ∀ {q : ℕ × ℕ}, q ∈ Omega → q.swap ∈ Omega :=
      fun {q} hq ↦ mem_Omega_iff.mpr (add_comm q.1 q.2 ▸ mem_Omega_iff.mp hq)
    have hQposSwap : ∀ p ∈ Omega, 0 < (Q ∘ Prod.swap) p :=
      fun _ hp ↦ hQpos _ (hswap_om hp)
    have hcSwap : InXPlusMass σ ρ (c ∘ Prod.swap) := by
      obtain ⟨hc, hρ_eq, hσ_eq⟩ := hcMass
      let eSwap : Omega ≃ Omega :=
        { toFun := fun p ↦ ⟨p.1.swap, hswap_om p.2⟩
          invFun := fun p ↦ ⟨p.1.swap, hswap_om p.2⟩
          left_inv := fun p ↦ Subtype.ext (Prod.swap_swap p.1)
          right_inv := fun p ↦ Subtype.ext (Prod.swap_swap p.1) }
      have hc' : InXPlus (c ∘ Prod.swap) :=
        ⟨fun _ hp ↦ hc.nonneg (hswap_om hp),
          (eSwap.summable_iff.mpr hc.summable_snd).congr (fun _ ↦ rfl),
          (eSwap.summable_iff.mpr hc.summable_fst).congr (fun _ ↦ rfl)⟩
      refine ⟨hc', ?_, ?_⟩
      · rw [typeIMass_def, ← hσ_eq, typeIIMass_def, ← eSwap.tsum_eq]; rfl
      · rw [typeIIMass_def, ← hρ_eq, typeIMass_def, ← eSwap.tsum_eq]; rfl
    have hTruncSwap : σ / 2 ≤ typeIMassTrunc N (c ∘ Prod.swap) := by
      refine hTruncII.trans_eq ?_
      rw [typeIIMassTrunc_def, typeIMassTrunc_def]
      refine Finset.sum_bij (fun p _ ↦ p.swap)
        (fun p hp ↦ by
          rcases mem_omegaLe_iff.mp hp with ⟨h1, h2⟩
          exact mem_omegaLe_iff.mpr ⟨by simpa [add_comm] using h1, by simpa [add_comm] using h2⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun p hp ↦ ⟨p.swap, by
          rcases mem_omegaLe_iff.mp hp with ⟨h1, h2⟩
          exact mem_omegaLe_iff.mpr ⟨by simpa [add_comm] using h1, by simpa [add_comm] using h2⟩,
          Prod.swap_swap p⟩)
        fun _ _ ↦ rfl
    have hCombSwap : ∀ p ∈ Omega,
        (1 / mu) * ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤
          (Q ∘ Prod.swap) p / (Q ∘ Prod.swap) (p.1 + 1, p.2) := by
      intro p hp
      simpa [Function.comp_apply, add_comm p.1 p.2] using (hCombBounds p.swap (hswap_om hp)).2
    have hlo := dnlin_ge_of_small_fst hQposSwap hmu hCombSwap hσ hρ hcSwap hTruncSwap
      (show (c ∘ Prod.swap) (1, 0) ≤ η₂ from hc01.trans (min_le_right _ _))
    rw [dnlin_swap] at hlo
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlo
    have hKle : K₂ ≤ max K₁ K₂ := le_max_right _ _
    have hinv : 1 / max K₁ K₂ ≤ 1 / K₂ := one_div_le_one_div_of_le hK₂ hKle
    have h2 : 1 / K₂ = σ * Real.log 2 / (16 * mu) := by
      dsimp [K₂]; field_simp [hmu.ne', hσ.ne', hlog2.ne']
    linarith


/-! ### Logarithmic Entropy Weight $l(x)$ and Mean-Value Estimates -/

/-- Logarithmic entropy weight $l(x) = \frac{x \ln^2 x}{4 \Psi(x)}$ for $x > 0, x \ne 1$,
continuously extended by $l(1) = 1 / 2$ and $l(x) = 0$ for $x \le 0$. -/
@[expose]
noncomputable def psiLogWeight (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x = 1 then 1 / 2 else x * Real.log x ^ 2 / (4 * psi x)

lemma psiLogWeight_def (x : ℝ) :
    psiLogWeight x =
      if x ≤ 0 then 0 else if x = 1 then 1 / 2 else x * Real.log x ^ 2 / (4 * psi x) := rfl

@[simp, grind =] lemma psiLogWeight_zero : psiLogWeight 0 = 0 := by simp [psiLogWeight]
@[simp, grind =] lemma psiLogWeight_one : psiLogWeight 1 = 1 / 2 := by simp [psiLogWeight]

lemma psiLogWeight_of_nonpos {x : ℝ} (hx : x ≤ 0) : psiLogWeight x = 0 := by
  simp [psiLogWeight, hx]

lemma psiLogWeight_of_pos_ne_one {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    psiLogWeight x = x * Real.log x ^ 2 / (4 * psi x) := by
  rw [psiLogWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx),
    ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma psi_pos_of_ne_one {x : ℝ} (hne : x ≠ 1) : 0 < psi x :=
  lt_of_le_of_ne (psi_nonneg x) (Ne.symm (mt psi_eq_zero_iff.mp hne))

lemma psiLogWeight_pos {x : ℝ} (hx : 0 < x) : 0 < psiLogWeight x := by
  by_cases hne : x = 1
  · subst hne; norm_num
  · rw [psiLogWeight_of_pos_ne_one hx hne]
    have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hne
    have hpsi := psi_pos_of_ne_one hne
    positivity

lemma psiLogWeight_nonneg (x : ℝ) : 0 ≤ psiLogWeight x := by
  by_cases hx : x ≤ 0
  · rw [psiLogWeight_of_nonpos hx]
  · exact (psiLogWeight_pos (lt_of_not_ge hx)).le

private lemma hasDerivAt_psi_raw {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x ↦ x * Real.log x + 1 - x) (Real.log s) s := by
  have h1 : HasDerivAt (fun x ↦ x * Real.log x) (1 * Real.log s + s * s⁻¹) s :=
    (hasDerivAt_id' s).mul (Real.hasDerivAt_log hs.ne')
  exact ((h1.add_const 1).sub (hasDerivAt_id' s)).congr_deriv
    (by field_simp [hs.ne']; ring)

private lemma hasDerivAt_x_log_sq {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x ↦ x * Real.log x ^ 2) (Real.log s ^ 2 + 2 * Real.log s) s := by
  have hlog : HasDerivAt (fun x ↦ Real.log x ^ 2) (2 * Real.log s ^ (2 - 1) * s⁻¹) s :=
    (Real.hasDerivAt_log hs.ne').pow 2
  exact ((hasDerivAt_id' s).mul hlog).congr_deriv (by field_simp [hs.ne']; ring)

private lemma psiLogWeight_cmp_one {x : ℝ} (hx : 0 < x) :
    (x < 1 → psiLogWeight x < 1 / 2) ∧ (1 < x → 1 / 2 < psiLogWeight x) := by
  let h : ℝ → ℝ := fun t ↦ 2 * (t * Real.log t + 1 - t) - t * Real.log t ^ 2
  have hh1 : h 1 = 0 := by simp [h]
  have hdh : ∀ s > 0, HasDerivAt h (-(Real.log s ^ 2)) s := fun s hs ↦
    (((hasDerivAt_psi_raw hs).const_mul 2).sub (hasDerivAt_x_log_sq hs)).congr_deriv (by ring)
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn h (Set.Icc a b) := fun a b ha ↦ by
    have hlog_c : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono fun t ht ↦ (ha.trans_le ht.1).ne'
    exact ((continuousOn_const.mul ((continuousOn_id.mul hlog_c).add continuousOn_const |>.sub
      continuousOn_id)).sub (continuousOn_id.mul (hlog_c.pow 2)))
  constructor
  · intro hlt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun s ↦ -(Real.log s ^ 2)) hlt
      (hcont x 1 hx) fun s hs ↦ hdh s (hx.trans hs.1)
    have hc_pos : 0 < c := hx.trans hc.1
    have hlog_ne : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc_pos hc.2.ne
    have hneg : -(Real.log c ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hlog_ne)
    have hhx_pos : 0 < h x := by
      have hm := mul_lt_mul_of_pos_right (hslope ▸ hneg) (sub_pos.mpr hlt)
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne', zero_mul] at hm
      linarith
    have hpsi_pos := psi_pos_of_ne_one hlt.ne
    rw [psiLogWeight_of_pos_ne_one hx hlt.ne, div_lt_div_iff₀ (by positivity) zero_lt_two]
    dsimp [h] at hhx_pos; rw [psi_of_pos hx]; linarith
  · intro hgt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun s ↦ -(Real.log s ^ 2)) hgt
      (hcont 1 x zero_lt_one) fun s hs ↦ hdh s (zero_lt_one.trans hs.1)
    have hc_pos : 0 < c := zero_lt_one.trans hc.1
    have hlog_ne : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc_pos hc.1.ne'
    have hneg : -(Real.log c ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hlog_ne)
    have hhx_neg : h x < 0 := by
      have hm := mul_lt_mul_of_pos_right (hslope ▸ hneg) (sub_pos.mpr hgt)
      rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne', zero_mul] at hm
      linarith
    have hpsi_pos := psi_pos_of_ne_one hgt.ne'
    rw [psiLogWeight_of_pos_ne_one hx hgt.ne', div_lt_div_iff₀ zero_lt_two (by positivity)]
    dsimp [h] at hhx_neg; rw [psi_of_pos hx]; linarith

private lemma aux_psiLogWeight_num_sign {x : ℝ} (hx : 0 < x) :
    (x < 1 → (x + 1) * Real.log x + 2 - 2 * x < 0) ∧
      (1 < x → 0 < (x + 1) * Real.log x + 2 - 2 * x) := by
  let g : ℝ → ℝ := fun t ↦ (t + 1) * Real.log t + 2 - 2 * t
  have hg1 : g 1 = 0 := by simp [g]
  have hdg : ∀ s > 0, HasDerivAt g (psi s / s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun t ↦ (t + 1) * Real.log t) (1 * Real.log s + (s + 1) * s⁻¹) s :=
      ((hasDerivAt_id' s).add_const 1).mul (Real.hasDerivAt_log hs.ne')
    exact ((h1.add_const 2).sub ((hasDerivAt_id' s).const_mul 2)).congr_deriv
      (by rw [psi_of_pos hs]; field_simp [hs.ne']; ring)
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn g (Set.Icc a b) := fun a b ha ↦ by
    have hlog_c : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono fun t ht ↦ (ha.trans_le ht.1).ne'
    exact (((continuousOn_id.add continuousOn_const).mul hlog_c).add continuousOn_const).sub
      (continuousOn_const.mul continuousOn_id)
  constructor
  · intro hlt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ psi s / s) hlt
      (hcont x 1 hx) fun s hs ↦ hdg s (hx.trans hs.1)
    have hd_pos : 0 < psi c / c := div_pos (psi_pos_of_ne_one hc.2.ne) (hx.trans hc.1)
    have hsub : 0 < g 1 - g x := by
      have hm := mul_lt_mul_of_pos_right (hslope ▸ hd_pos) (sub_pos.mpr hlt)
      rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne', zero_mul] at hm
    dsimp [g] at hg1 hsub; linarith
  · intro hgt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ psi s / s) hgt
      (hcont 1 x zero_lt_one) fun s hs ↦ hdg s (zero_lt_one.trans hs.1)
    have hd_pos : 0 < psi c / c := div_pos (psi_pos_of_ne_one hc.1.ne') (zero_lt_one.trans hc.1)
    have hsub : 0 < g x - g 1 := by
      have hm := mul_lt_mul_of_pos_right (hslope ▸ hd_pos) (sub_pos.mpr hgt)
      rwa [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne', zero_mul] at hm
    dsimp [g] at hg1 hsub; linarith

private lemma hasDerivAt_psiLogWeight_raw {s : ℝ} (hs : 0 < s) (hne : s ≠ 1) :
    HasDerivAt (fun x ↦ x * Real.log x ^ 2 / (4 * (x * Real.log x + 1 - x)))
      (4 * Real.log s * ((s + 1) * Real.log s + 2 - 2 * s) / (4 * psi s) ^ 2) s := by
  have hpsi_eq : s * Real.log s + 1 - s = psi s := (psi_of_pos hs).symm
  have hden_ne : 4 * (s * Real.log s + 1 - s) ≠ 0 := by
    rw [hpsi_eq]; exact mul_ne_zero four_ne_zero (psi_pos_of_ne_one hne).ne'
  have hq := (hasDerivAt_x_log_sq hs).div ((hasDerivAt_psi_raw hs).const_mul 4) hden_ne
  convert hq using 1
  rw [hpsi_eq, psi_of_pos hs]; ring

/-- Strict monotonicity of $l(x)$ on $[0, \infty)$. -/
theorem strictMonoOn_psiLogWeight : StrictMonoOn psiLogWeight (Set.Ici 0) := by
  let raw : ℝ → ℝ := fun x ↦ x * Real.log x ^ 2 / (4 * (x * Real.log x + 1 - x))
  have hraw_eq : ∀ x > 0, x ≠ 1 → psiLogWeight x = raw x := fun x hx hne ↦ by
    rw [psiLogWeight_of_pos_ne_one hx hne, psi_of_pos hx]
  have hraw_cont : ∀ a b : ℝ, 0 < a → (∀ x ∈ Set.Icc a b, x ≠ 1) →
      ContinuousOn raw (Set.Icc a b) := fun a b ha hne ↦ by
    have hlog_c : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono fun t ht ↦ (ha.trans_le ht.1).ne'
    have hden_c : ContinuousOn (fun x ↦ 4 * (x * Real.log x + 1 - x)) (Set.Icc a b) :=
      continuousOn_const.mul (((continuousOn_id.mul hlog_c).add continuousOn_const).sub
        continuousOn_id)
    exact (continuousOn_id.mul (hlog_c.pow 2)).div hden_c fun x hx ↦ by
      have hx_pos := ha.trans_le hx.1
      rw [← psi_of_pos hx_pos]
      exact mul_ne_zero four_ne_zero (psi_pos_of_ne_one (hne x hx)).ne'
  have hmono_same_side : ∀ a b : ℝ, 0 < a → a < b → (b < 1 ∨ 1 < a) →
      psiLogWeight a < psiLogWeight b := by
    intro a b ha hab hside
    have hne_Icc : ∀ x ∈ Set.Icc a b, x ≠ 1 := fun x hx ↦ by
      rcases hside with hb1 | ha1
      · linarith [hx.2]
      · linarith [hx.1]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope raw
      (fun s ↦ 4 * Real.log s * ((s + 1) * Real.log s + 2 - 2 * s) / (4 * psi s) ^ 2) hab
      (hraw_cont a b ha hne_Icc) fun s hs ↦
        hasDerivAt_psiLogWeight_raw (ha.trans hs.1) (hne_Icc s ⟨hs.1.le, hs.2.le⟩)
    have hc_pos : 0 < c := ha.trans hc.1
    have hc_ne : c ≠ 1 := hne_Icc c ⟨hc.1.le, hc.2.le⟩
    have hnum_pos : 0 < 4 * Real.log c * ((c + 1) * Real.log c + 2 - 2 * c) := by
      rcases hside with hb1 | ha1
      · have hc1 : c < 1 := hc.2.trans hb1
        have hl : Real.log c < 0 := Real.log_neg hc_pos hc1
        have hg := (aux_psiLogWeight_num_sign hc_pos).1 hc1
        nlinarith
      · have hc1 : 1 < c := ha1.trans hc.1
        have hl : 0 < Real.log c := Real.log_pos hc1
        have hg := (aux_psiLogWeight_num_sign hc_pos).2 hc1
        positivity
    have hden_pos : 0 < (4 * psi c) ^ 2 :=
      sq_pos_of_pos (mul_pos four_pos (psi_pos_of_ne_one hc_ne))
    have hd_pos : 0 < (raw b - raw a) / (b - a) := hslope ▸ div_pos hnum_pos hden_pos
    have hdiff : 0 < raw b - raw a := (div_pos_iff.mp hd_pos).resolve_right
      (fun hd ↦ not_le.mpr (sub_pos.mpr hab) hd.2.le) |>.1
    rw [hraw_eq a ha (hne_Icc a ⟨le_rfl, hab.le⟩),
      hraw_eq b (ha.trans hab) (hne_Icc b ⟨hab.le, le_rfl⟩)]
    linarith
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  rcases ha0.eq_or_lt with rfl | ha_pos
  · simpa using psiLogWeight_pos hab
  · have hb_pos : 0 < b := ha_pos.trans hab
    rcases lt_trichotomy a 1 with ha1 | rfl | ha1
    · rcases lt_trichotomy b 1 with hb1 | rfl | hb1
      · exact hmono_same_side a b ha_pos hab (Or.inl hb1)
      · simpa using (psiLogWeight_cmp_one ha_pos).1 ha1
      · exact ((psiLogWeight_cmp_one ha_pos).1 ha1).trans ((psiLogWeight_cmp_one hb_pos).2 hb1)
    · simpa using (psiLogWeight_cmp_one hb_pos).2 hab
    · exact hmono_same_side a b ha_pos hab (Or.inr ha1)

/-- Mean-value bound $(\sqrt{\Psi(x)} - \sqrt{\Psi(y)})^2 \le (x - y) \ln(x / y) \, l(\max(x, y))$
for all $x, y > 0$. -/
theorem sq_sqrt_psi_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt (psi x) - Real.sqrt (psi y)) ^ 2 ≤
      (x - y) * Real.log (x / y) * psiLogWeight (max x y) := by
  have hsame_side : ∀ a b : ℝ, 0 < a → a < b → (1 ≤ a ∨ b ≤ 1) →
      (Real.sqrt (psi b) - Real.sqrt (psi a)) ^ 2 ≤
        (b - a) * Real.log (b / a) * psiLogWeight b := by
    intro a b ha hab hside
    let F : ℝ → ℝ := fun s ↦ Real.sqrt (psi s)
    let g₀ : ℝ → ℝ := fun s ↦ (s - a) * (Real.log s - Real.log a)
    let G : ℝ → ℝ := fun s ↦ Real.sqrt (g₀ s)
    have hFc : ContinuousOn F (Set.Icc a b) := by
      have hlog_c : ContinuousOn Real.log (Set.Icc a b) :=
        Real.continuousOn_log.mono fun t ht ↦ (ha.trans_le ht.1).ne'
      have hpsi_c : ContinuousOn (fun s ↦ s * Real.log s + 1 - s) (Set.Icc a b) :=
        ((continuousOn_id.mul hlog_c).add continuousOn_const).sub continuousOn_id
      exact (hpsi_c.congr fun s hs ↦ psi_of_pos (ha.trans_le hs.1)).sqrt
    have hGc : ContinuousOn G (Set.Icc a b) := by
      have hlog_c : ContinuousOn Real.log (Set.Icc a b) :=
        Real.continuousOn_log.mono fun t ht ↦ (ha.trans_le ht.1).ne'
      exact (((continuousOn_id.sub continuousOn_const).mul
        (hlog_c.sub continuousOn_const))).sqrt
    have hFd : ∀ s ∈ Set.Ioo a b, HasDerivAt F (Real.log s / (2 * F s)) s := by
      intro s hs
      have hs_pos : 0 < s := ha.trans hs.1
      have hs_ne1 : s ≠ 1 := by
        rcases hside with ha1 | hb1
        · linarith [hs.1]
        · linarith [hs.2]
      have hpsi_ev : psi =ᶠ[nhds s] fun t ↦ t * Real.log t + 1 - t := by
        filter_upwards [lt_mem_nhds hs_pos] with t ht
        exact psi_of_pos ht
      have hd_psi : HasDerivAt psi (Real.log s) s :=
        (hasDerivAt_psi_raw hs_pos).congr_of_eventuallyEq hpsi_ev
      exact hd_psi.sqrt (psi_pos_of_ne_one hs_ne1).ne'
    have hGd : ∀ s ∈ Set.Ioo a b,
        HasDerivAt G (((Real.log s - Real.log a) + (s - a) * s⁻¹) / (2 * G s)) s := by
      intro s hs
      have hs_pos : 0 < s := ha.trans hs.1
      have hg0_pos : 0 < g₀ s := mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr (Real.log_lt_log ha hs.1))
      have hd_g0 : HasDerivAt g₀ ((Real.log s - Real.log a) + (s - a) * s⁻¹) s :=
        (((hasDerivAt_id' s).sub_const a).mul
          ((Real.hasDerivAt_log hs_pos.ne').sub_const (Real.log a))).congr_deriv (by ring)
      exact hd_g0.sqrt hg0_pos.ne'
    obtain ⟨c, hc, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F
      (fun s ↦ Real.log s / (2 * F s)) hab hFc hFd G
      (fun s ↦ ((Real.log s - Real.log a) + (s - a) * s⁻¹) / (2 * G s)) hGc hGd
    have hc_pos : 0 < c := ha.trans hc.1
    have hc_ne1 : c ≠ 1 := by
      rcases hside with ha1 | hb1
      · linarith [hc.1]
      · linarith [hc.2]
    have hGa : G a = 0 := by simp [G, g₀]
    rw [hGa, sub_zero] at hc_eq
    have hGc_pos : 0 < G c := Real.sqrt_pos.mpr
      (mul_pos (sub_pos.mpr hc.1) (sub_pos.mpr (Real.log_lt_log ha hc.1)))
    have hGd_sq_ge : 1 / c ≤
        (((Real.log c - Real.log a) + (c - a) * c⁻¹) / (2 * G c)) ^ 2 := by
      let u := Real.log c - Real.log a
      let v := (c - a) * c⁻¹
      have hu : 0 < u := sub_pos.mpr (Real.log_lt_log ha hc.1)
      have hv : 0 < v := mul_pos (sub_pos.mpr hc.1) (inv_pos.mpr hc_pos)
      have hg0_eq : g₀ c = c * (u * v) := by
        dsimp [g₀, u, v]; field_simp [hc_pos.ne']
      have hGc_sq : (2 * G c) ^ 2 = 4 * c * (u * v) := by
        calc
          (2 * G c) ^ 2 = 4 * G c ^ 2 := by ring
          _ = 4 * g₀ c := by rw [Real.sq_sqrt (by rw [hg0_eq]; positivity)]
          _ = 4 * c * (u * v) := by rw [hg0_eq]; ring
      rw [div_pow, hGc_sq, div_le_div_iff₀ hc_pos (by positivity)]
      nlinarith [sq_nonneg (u - v)]
    have hFd_sq : (Real.log c / (2 * F c)) ^ 2 = psiLogWeight c / c := by
      have hFc_sq : (2 * F c) ^ 2 = 4 * psi c := by
        calc
          (2 * F c) ^ 2 = 4 * F c ^ 2 := by ring
          _ = 4 * psi c := by rw [Real.sq_sqrt (psi_nonneg c)]
      rw [div_pow, hFc_sq, psiLogWeight_of_pos_ne_one hc_pos hc_ne1]
      field_simp [hc_pos.ne', (psi_pos_of_ne_one hc_ne1).ne']
    have hsq_eq : (((Real.log c - Real.log a) + (c - a) * c⁻¹) / (2 * G c)) ^ 2 *
        (F b - F a) ^ 2 = (Real.log c / (2 * F c)) ^ 2 * G b ^ 2 := by
      have hpow := congrArg (fun t ↦ t ^ 2) hc_eq
      simp only [mul_pow] at hpow
      linarith
    have hGb_sq : G b ^ 2 = (b - a) * Real.log (b / a) := by
      have hpos : 0 ≤ g₀ b :=
        mul_nonneg (sub_pos.mpr hab).le (sub_pos.mpr (Real.log_lt_log ha hab)).le
      rw [Real.sq_sqrt hpos]
      dsimp [g₀]; rw [Real.log_div (ha.trans hab).ne' ha.ne']
    have h1 : (1 / c) * (F b - F a) ^ 2 ≤ (psiLogWeight c / c) * ((b - a) * Real.log (b / a)) := by
      calc
        (1 / c) * (F b - F a) ^ 2
            ≤ (((Real.log c - Real.log a) + (c - a) * c⁻¹) / (2 * G c)) ^ 2 * (F b - F a) ^ 2 :=
              mul_le_mul_of_nonneg_right hGd_sq_ge (sq_nonneg _)
        _ = (psiLogWeight c / c) * ((b - a) * Real.log (b / a)) := by rw [hsq_eq, hFd_sq, hGb_sq]
    have h2 : (F b - F a) ^ 2 ≤ (b - a) * Real.log (b / a) * psiLogWeight c := by
      have hmul := mul_le_mul_of_nonneg_left h1 hc_pos.le
      have hL : c * ((1 / c) * (F b - F a) ^ 2) = (F b - F a) ^ 2 := by field_simp [hc_pos.ne']
      have hR : c * ((psiLogWeight c / c) * ((b - a) * Real.log (b / a))) =
          (b - a) * Real.log (b / a) * psiLogWeight c := by field_simp [hc_pos.ne']
      linarith
    have hmono : psiLogWeight c ≤ psiLogWeight b :=
      strictMonoOn_psiLogWeight.monotoneOn hc_pos.le (ha.trans hab).le hc.2.le
    have hprod_nn : 0 ≤ (b - a) * Real.log (b / a) :=
      mul_nonneg (sub_pos.mpr hab).le (Real.log_nonneg ((one_le_div ha).mpr hab.le))
    exact h2.trans (mul_le_mul_of_nonneg_left hmono hprod_nn)
  have hord : ∀ a b : ℝ, 0 < a → a < b →
      (Real.sqrt (psi b) - Real.sqrt (psi a)) ^ 2 ≤
        (b - a) * Real.log (b / a) * psiLogWeight b := by
    intro a b ha hab
    by_cases h1a : 1 ≤ a
    · exact hsame_side a b ha hab (Or.inl h1a)
    · by_cases hb1 : b ≤ 1
      · exact hsame_side a b ha hab (Or.inr hb1)
      · have ha1 : a < 1 := lt_of_not_ge h1a
        have h1b : 1 < b := lt_of_not_ge hb1
        have hFb_nn : 0 ≤ Real.sqrt (psi b) := Real.sqrt_nonneg _
        have hFa_nn : 0 ≤ Real.sqrt (psi a) := Real.sqrt_nonneg _
        by_cases hcmp : Real.sqrt (psi a) ≤ Real.sqrt (psi b)
        · have hsq_le : (Real.sqrt (psi b) - Real.sqrt (psi a)) ^ 2 ≤
              (Real.sqrt (psi b) - Real.sqrt (psi 1)) ^ 2 := by
            rw [psi_one, Real.sqrt_zero, sub_zero]
            nlinarith
          have hstep := hsame_side 1 b zero_lt_one h1b (Or.inl le_rfl)
          have hba : b - 1 ≤ b - a := by linarith
          have hlog : Real.log (b / 1) ≤ Real.log (b / a) :=
            Real.log_le_log (by positivity)
              (by rw [div_one]; exact (le_div_iff₀ ha).mpr (by nlinarith))
          have hprod : (b - 1) * Real.log (b / 1) ≤ (b - a) * Real.log (b / a) :=
            mul_le_mul hba hlog (Real.log_nonneg (by rw [div_one]; exact h1b.le)) (by linarith)
          exact hsq_le.trans (hstep.trans
            (mul_le_mul_of_nonneg_right hprod (psiLogWeight_nonneg b)))
        · have hsq_le : (Real.sqrt (psi b) - Real.sqrt (psi a)) ^ 2 ≤
              (Real.sqrt (psi 1) - Real.sqrt (psi a)) ^ 2 := by
            rw [psi_one, Real.sqrt_zero, zero_sub, neg_sq]
            nlinarith
          have hstep := hsame_side a 1 ha ha1 (Or.inr le_rfl)
          have h1a' : 1 - a ≤ b - a := by linarith
          have hlog : Real.log (1 / a) ≤ Real.log (b / a) :=
            Real.log_le_log (by positivity) (div_le_div_of_nonneg_right h1b.le ha.le)
          have hprod : (1 - a) * Real.log (1 / a) ≤ (b - a) * Real.log (b / a) :=
            mul_le_mul h1a' hlog (Real.log_nonneg ((one_le_div ha).mpr ha1.le)) (by linarith)
          have hl_mono : psiLogWeight 1 ≤ psiLogWeight b :=
            strictMonoOn_psiLogWeight.monotoneOn zero_le_one (ha.trans hab).le h1b.le
          exact hsq_le.trans (hstep.trans (mul_le_mul hprod hl_mono (psiLogWeight_nonneg 1)
            (mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div ha).mpr hab.le)))))
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · rw [max_eq_left hyx.le]
    exact hord y x hy hyx
  · simp
  · rw [max_eq_right hxy.le, show (Real.sqrt (psi x) - Real.sqrt (psi y)) ^ 2 =
        (Real.sqrt (psi y) - Real.sqrt (psi x)) ^ 2 by ring,
      show (x - y) * Real.log (x / y) = (y - x) * Real.log (y / x) by
        rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne']; ring]
    exact hord x y hx hxy

private lemma rpow_sub_one_ge {t y : ℝ} (ht : 0 < t) (hy : 1 ≤ y) :
    y * (t - 1) ≤ t ^ y - 1 := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ u ^ y)
      (fun u ↦ y * u ^ (y - 1)) hlt
      (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (ht.trans_le hu.1).ne')
      fun u hu ↦ by
        simpa using (hasDerivAt_id u).rpow_const (p := y) (Or.inl (ht.trans hu.1).ne')
    have hc_le1 : c ^ (y - 1) ≤ 1 := Real.rpow_le_one (ht.trans hc.1).le hc.2.le (by linarith)
    have hd_le : y * c ^ (y - 1) ≤ y := by nlinarith
    rw [Real.one_rpow] at hslope
    have hdiv_le : (1 - t ^ y) / (1 - t) ≤ y := hslope ▸ hd_le
    have hmul := (div_le_iff₀ (sub_pos.mpr hlt)).mp hdiv_le
    linarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ u ^ y)
      (fun u ↦ y * u ^ (y - 1)) hgt
      (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (zero_lt_one.trans_le hu.1).ne')
      fun u hu ↦ by
        simpa using (hasDerivAt_id u).rpow_const (p := y) (Or.inl (zero_lt_one.trans hu.1).ne')
    have hc_ge1 : 1 ≤ c ^ (y - 1) := Real.one_le_rpow hc.1.le (by linarith)
    have hd_ge : y ≤ y * c ^ (y - 1) := by nlinarith
    rw [Real.one_rpow] at hslope
    have hdiv_ge : y ≤ (t ^ y - 1) / (t - 1) := hslope ▸ hd_ge
    exact (le_div_iff₀ (sub_pos.mpr hgt)).mp hdiv_ge

/-- Power-rescaling growth bound $l(x) \le y \, l(x^{1/y})$ for all $x \ge 0$ and $y \ge 1$. -/
theorem psiLogWeight_le_mul_rpow {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    psiLogWeight x ≤ y * psiLogWeight (x ^ (1 / y)) := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow (one_div_ne_zero hy_pos.ne'), psiLogWeight_zero, mul_zero]
  · by_cases hx1 : x = 1
    · subst hx1
      rw [Real.one_rpow, psiLogWeight_one]
      linarith
    · let z := x ^ (1 / y)
      have hz_pos : 0 < z := Real.rpow_pos_of_pos hx_pos _
      have hzy : z ^ y = x := by
        dsimp [z]
        rw [← Real.rpow_mul hx_pos.le, one_div_mul_cancel hy_pos.ne', Real.rpow_one]
      have hz_ne1 : z ≠ 1 := by
        intro hz1; apply hx1; rw [← hzy, hz1, Real.one_rpow]
      have hlogx : Real.log x = y * Real.log z := by
        rw [← hzy, Real.log_rpow hz_pos]
      have hbern := rpow_sub_one_ge (inv_pos.mpr hz_pos) hy
      have hinv_pow : z⁻¹ ^ y = x⁻¹ := by
        rw [Real.inv_rpow hz_pos.le, hzy]
      have hpsi_cmp : y * (psi z / z) ≤ psi x / x := by
        have hpz : psi z / z = Real.log z + z⁻¹ - 1 := by
          rw [psi_of_pos hz_pos]; field_simp [hz_pos.ne']
        have hpx : psi x / x = y * Real.log z + x⁻¹ - 1 := by
          rw [psi_of_pos hx_pos, hlogx]; field_simp [hx_pos.ne']
        rw [hpz, hpx, ← hinv_pow]
        linarith
      have hcross : y * x * psi z ≤ z * psi x := by
        have hmul := mul_le_mul_of_nonneg_left hpsi_cmp (mul_pos hx_pos hz_pos).le
        have hL : x * z * (y * (psi z / z)) = y * x * psi z := by field_simp [hz_pos.ne']
        have hR : x * z * (psi x / x) = z * psi x := by field_simp [hx_pos.ne']
        linarith
      have hpsiz_pos := psi_pos_of_ne_one hz_ne1
      have hpsix_pos := psi_pos_of_ne_one hx1
      rw [psiLogWeight_of_pos_ne_one hx_pos hx1, psiLogWeight_of_pos_ne_one hz_pos hz_ne1, hlogx,
        mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hcross
        (show 0 ≤ 4 * y * Real.log z ^ 2 by positivity)
      linarith


end Papers.arxiv_2609_29891
