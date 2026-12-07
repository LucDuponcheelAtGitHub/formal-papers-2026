module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqin Tang, Qing-Long Zhou, "Weak
   Inhomogeneous Poissonian Pair Correlation and Equidistribution", arXiv:2607.10773,
   https://arxiv.org/abs/2607.10773. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10773.Defs
public import Papers.arxiv_2607_10773.InterleavedDiscrepancy
public import Mathlib.Probability.ProductMeasure

import Papers.arxiv_2607_10773.IntegralCriterion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi

/-!
# Proof of Theorem 1.1: Weak Inhomogeneous PPC Does Not Imply Strong Inhomogeneous PPC

This module formalizes the remaining steps of Section 2 (Lemmas 2.3 and 2.4) and the proof of
Theorem 1.1 (`\label{thm1}`) of Tang and Zhou (`arXiv:2607.10773v2`), proved under standard Lean
axioms:

- **Closed-ball grid sandwich**: approximates every closed ball `Metric.closedBall t (s / (2 N^δ))`
  on `UnitAddCircle` from inside and outside by `gridInterval` pairs in `gridPairs s ε δ N` with
  Haar measure within `2 / gridMesh s ε δ N` of `s / N^δ`.
- **Uniform convergence of the local counting function (Lemma 2.3, `\label{uniform}`)**: proves
  that almost surely for the interleaved random sequence `interleavedSeq γ ω`,
  `⨆ t : UnitAddCircle, |localCountFn (interleavedSeq γ ω) t s δ N - s| → 0`.
- **Convergence of the autocorrelation integral (Lemma 2.4, `\label{convergence}`)**: deduces
  almost-sure convergence `localCountIntegral (interleavedSeq γ ω) γ s δ N → s^2`.
- **Separation of weak and strong inhomogeneous PPC (Theorem 1.1, `\label{thm1}`)**: intersects
  the integral convergence over positive rationals, upgrades to all `s > 0` via monotonicity of
  `localCountIntegral`, applies the integral criterion to conclude almost-sure weak `γ`-PPC on
  `UnitAddCircle`, and lifts a witness sequence via `circleLiftSeq` to `ℝ` (taking values in
  `[0, 1)`) satisfying `HasWeakInhomPPC x γ δ ∧ ¬ HasInhomPPC x γ`.

## Main declarations

- `Papers.«arxiv-2607.10773».closedBall_grid_sandwich`
- `Papers.«arxiv-2607.10773».ae_tendsto_iSup_localCountFn`
- `Papers.«arxiv-2607.10773».ae_tendsto_localCountIntegral`
- `Papers.«arxiv-2607.10773».localCountFn_mono_s`
- `Papers.«arxiv-2607.10773».localCountIntegral_mono_s`
- `Papers.«arxiv-2607.10773».ae_circleHasWeakInhomPPC_interleavedSeq`
- `Papers.«arxiv-2607.10773».exists_hasWeakInhomPPC_and_not_hasInhomPPC`

## Source correspondence

- Section 2, Lemma 2.3 (`\label{uniform}`): `closedBall_grid_sandwich`,
  `ae_tendsto_iSup_localCountFn`.
- Section 2, Lemma 2.4 (`\label{convergence}`): `ae_tendsto_localCountIntegral`.
- Section 1.2 & Section 2, Theorem 1.1 (`\label{thm1}`):
  `ae_circleHasWeakInhomPPC_interleavedSeq`, `exists_hasWeakInhomPPC_and_not_hasInhomPPC`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2607_10773

/-! ### Closed-Ball Grid Sandwich on `UnitAddCircle` -/

private lemma norm_coe_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le t 0

private lemma closedBall_eq_coe_Icc_unitAddCircle (t : UnitAddCircle) (r : ℝ) :
    Metric.closedBall t r =
      ((↑) : ℝ → UnitAddCircle) ''
        Set.Icc ((AddCircle.equivIco (1 : ℝ) 0 t : ℝ) - r)
          ((AddCircle.equivIco (1 : ℝ) 0 t : ℝ) + r) := by
  set u : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)
  have hu_coe : (u : UnitAddCircle) = t := AddCircle.coe_equivIco
  ext y
  simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_image, Set.mem_Icc]
  constructor
  · intro hy
    set d : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (y - t) : ℝ)
    have hd_coe : (d : UnitAddCircle) = y - t := AddCircle.coe_equivIoc
    have hd_mem : d ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
      simpa [d, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
        (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (y - t)).2
    have hd_norm : ‖y - t‖ = |d| := by
      rw [← hd_coe, AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero, abs_of_pos zero_lt_one, abs_le]
      exact ⟨by linarith [hd_mem.1], by linarith [hd_mem.2]⟩
    have hd_le : |d| ≤ r := hd_norm ▸ hy
    have hd_abs := abs_le.mp hd_le
    refine ⟨u + d, ⟨by linarith [hd_abs.1], by linarith [hd_abs.2]⟩, ?_⟩
    rw [AddCircle.coe_add, hu_coe, hd_coe]
    abel
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    rw [← hu_coe, ← AddCircle.coe_sub]
    refine (norm_coe_le_abs (w - u)).trans ?_
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma emod_toNat_lt {M : ℕ} (hM : 1 ≤ M) (j : ℤ) : (j % (M : ℤ)).toNat < M := by
  have hMZ : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hcast : ((j % (M : ℤ)).toNat : ℤ) = j % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hMZ.ne')
  exact_mod_cast hcast.symm ▸ Int.emod_lt_of_pos _ hMZ

/-- Every closed ball `Metric.closedBall t (s / (2 N^δ))` on `UnitAddCircle` can be sandwiched
between two grid intervals parametrized by `gridPairs s ε δ N` with Haar measure within
`2 / gridMesh s ε δ N` of `s / N^δ`. -/
theorem closedBall_grid_sandwich (t : UnitAddCircle) {s ε δ : ℝ} (hs : 0 < s)
    (hε0 : 0 < ε) (hε2 : ε < 2 * s) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 2 * s / (N : ℝ) ^ δ < 1) :
    ∃ pLo ∈ gridPairs s ε δ N, ∃ pHi ∈ gridPairs s ε δ N,
      gridInterval (gridMesh s ε δ N) pLo.1 pLo.2 ⊆
        Metric.closedBall t (s / (2 * (N : ℝ) ^ δ)) ∧
      Metric.closedBall t (s / (2 * (N : ℝ) ^ δ)) ⊆
        gridInterval (gridMesh s ε δ N) pHi.1 pHi.2 ∧
      s / (N : ℝ) ^ δ - 2 / (gridMesh s ε δ N : ℝ) ≤
        volume.real (gridInterval (gridMesh s ε δ N) pLo.1 pLo.2) ∧
      volume.real (gridInterval (gridMesh s ε δ N) pHi.1 pHi.2) ≤
        s / (N : ℝ) ^ δ + 2 / (gridMesh s ε δ N : ℝ) := by
  set M : ℕ := gridMesh s ε δ N
  have hM1 : 1 ≤ M := gridMesh_pos hs hε0 hN
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNδpos : (0 : ℝ) < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
  have hinvM : (M : ℝ)⁻¹ ≤ ε / (8 * (N : ℝ) ^ δ) := inv_gridMesh_le hs hε0 hN
  have h1_le : (1 : ℝ) ≤ (M : ℝ) * ε / (8 * (N : ℝ) ^ δ) := by
    have hmul := mul_le_mul_of_nonneg_left hinvM hMpos.le
    rw [mul_inv_cancel₀ hMpos.ne'] at hmul
    simpa [mul_div_assoc'] using hmul
  have hfour_lt : (4 : ℝ) < s * (M : ℝ) / (N : ℝ) ^ δ := by
    have h2_le : (2 : ℝ) ≤ (ε / 4) * (M : ℝ) / (N : ℝ) ^ δ := by
      have hmul := mul_le_mul_of_nonneg_left h1_le zero_le_two
      have heq : 2 * ((M : ℝ) * ε / (8 * (N : ℝ) ^ δ)) = (ε / 4) * (M : ℝ) / (N : ℝ) ^ δ := by
        ring
      linarith
    have hlt : (ε / 4) * (M : ℝ) / (N : ℝ) ^ δ < (s / 2) * (M : ℝ) / (N : ℝ) ^ δ := by
      simpa [mul_div_assoc] using
        mul_lt_mul_of_pos_right (by linarith : ε / 4 < s / 2) (div_pos hMpos hNδpos)
    have heq : (s / 2) * (M : ℝ) / (N : ℝ) ^ δ = (s * (M : ℝ) / (N : ℝ) ^ δ) / 2 := by ring
    linarith
  have htwo_s_lt_M : 2 * s * (M : ℝ) / (N : ℝ) ^ δ < (M : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hsmall hMpos
    have heq : (2 * s / (N : ℝ) ^ δ) * (M : ℝ) = 2 * s * (M : ℝ) / (N : ℝ) ^ δ := by ring
    linarith
  have hdouble : 2 * s * (M : ℝ) / (N : ℝ) ^ δ =
      s * (M : ℝ) / (N : ℝ) ^ δ + s * (M : ℝ) / (N : ℝ) ^ δ := by ring
  set u : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)
  set r : ℝ := s / (2 * (N : ℝ) ^ δ)
  have hr_pos : 0 < r := by positivity
  have h2rM : 2 * r * (M : ℝ) = s * (M : ℝ) / (N : ℝ) ^ δ := by simp only [r]; field_simp
  have hball : Metric.closedBall t r = ((↑) : ℝ → UnitAddCircle) '' Set.Icc (u - r) (u + r) :=
    closedBall_eq_coe_Icc_unitAddCircle t r
  let j_lo : ℤ := ⌈(u - r) * (M : ℝ)⌉
  let j_hi : ℤ := ⌊(u + r) * (M : ℝ)⌋
  let iLo : ℕ := (j_lo % (M : ℤ)).toNat
  let kLo : ℕ := (j_hi - j_lo).toNat
  have hj_le : j_lo ≤ j_hi := by
    have hdiff : ((u + r) * (M : ℝ) - 1) - ((u - r) * (M : ℝ) + 1) =
        2 * r * (M : ℝ) - 2 := by ring
    have hltR : (j_lo : ℝ) < (j_hi : ℝ) := by
      linarith [Int.ceil_lt_add_one ((u - r) * (M : ℝ)), Int.sub_one_lt_floor ((u + r) * (M : ℝ))]
    exact_mod_cast hltR.le
  have hkLo_cast : (kLo : ℤ) = j_hi - j_lo := Int.toNat_of_nonneg (sub_nonneg.mpr hj_le)
  have hkLo_real : (kLo : ℝ) = (j_hi : ℝ) - (j_lo : ℝ) := by exact_mod_cast hkLo_cast
  have hkLo_le_bound : (kLo : ℝ) ≤ 2 * s * (M : ℝ) / (N : ℝ) ^ δ := by
    have hdiff : ((u + r) * (M : ℝ)) - ((u - r) * (M : ℝ)) = 2 * r * (M : ℝ) := by ring
    have hle1 : (kLo : ℝ) ≤ s * (M : ℝ) / (N : ℝ) ^ δ := by
      linarith [Int.le_ceil ((u - r) * (M : ℝ)), Int.floor_le ((u + r) * (M : ℝ))]
    have hnn : 0 ≤ s * (M : ℝ) / (N : ℝ) ^ δ := by positivity
    linarith
  have hpLo_mem : (iLo, kLo) ∈ gridPairs s ε δ N :=
    mem_gridPairs_iff.mpr ⟨emod_toNat_lt hM1 j_lo, Nat.le_floor hkLo_le_bound⟩
  have hkLo_ltM : kLo < M := by exact_mod_cast hkLo_le_bound.trans_lt htwo_s_lt_M
  have hsubLo : gridInterval M iLo kLo ⊆ Metric.closedBall t r := by
    rw [← gridInterval_periodic_add hM1 j_lo, hball]
    refine Set.image_mono fun x hx ↦ ?_
    rw [Set.mem_Icc] at hx ⊢
    have hlo : u - r ≤ (j_lo : ℝ) / (M : ℝ) := by rw [le_div_iff₀ hMpos]; exact Int.le_ceil _
    have hhi : ((j_lo + (kLo : ℤ) : ℤ) : ℝ) / (M : ℝ) ≤ u + r := by
      rw [show j_lo + (kLo : ℤ) = j_hi by rw [hkLo_cast]; omega, div_le_iff₀ hMpos]
      exact Int.floor_le _
    exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩
  have hvolLo : s / (N : ℝ) ^ δ - 2 / (M : ℝ) ≤ volume.real (gridInterval M iLo kLo) := by
    rw [volume_real_gridInterval hM1 hkLo_ltM, le_div_iff₀ hMpos]
    have hk_ge : s * (M : ℝ) / (N : ℝ) ^ δ - 2 ≤ (kLo : ℝ) := by
      have hdiff : ((u + r) * (M : ℝ) - 1) - ((u - r) * (M : ℝ) + 1) =
          2 * r * (M : ℝ) - 2 := by ring
      linarith [Int.ceil_lt_add_one ((u - r) * (M : ℝ)), Int.sub_one_lt_floor ((u + r) * (M : ℝ))]
    have heq : (s / (N : ℝ) ^ δ - 2 / (M : ℝ)) * (M : ℝ) = s * (M : ℝ) / (N : ℝ) ^ δ - 2 := by
      field_simp
    linarith
  let m_lo : ℤ := ⌊(u - r) * (M : ℝ)⌋
  let m_hi : ℤ := ⌈(u + r) * (M : ℝ)⌉
  let iHi : ℕ := (m_lo % (M : ℤ)).toNat
  let kHi : ℕ := (m_hi - m_lo).toNat
  have hm_le : m_lo ≤ m_hi := by
    have hltR : (m_lo : ℝ) < (m_hi : ℝ) := by
      have : (u - r) * (M : ℝ) < (u + r) * (M : ℝ) := by nlinarith
      linarith [Int.floor_le ((u - r) * (M : ℝ)), Int.le_ceil ((u + r) * (M : ℝ))]
    exact_mod_cast hltR.le
  have hkHi_cast : (kHi : ℤ) = m_hi - m_lo := Int.toNat_of_nonneg (sub_nonneg.mpr hm_le)
  have hkHi_real : (kHi : ℝ) = (m_hi : ℝ) - (m_lo : ℝ) := by exact_mod_cast hkHi_cast
  have hkHi_lt_add : (kHi : ℝ) < s * (M : ℝ) / (N : ℝ) ^ δ + 2 := by
    have hdiff : ((u + r) * (M : ℝ) + 1) - ((u - r) * (M : ℝ) - 1) =
        2 * r * (M : ℝ) + 2 := by ring
    linarith [Int.sub_one_lt_floor ((u - r) * (M : ℝ)), Int.ceil_lt_add_one ((u + r) * (M : ℝ))]
  have hkHi_lt_bound : (kHi : ℝ) < 2 * s * (M : ℝ) / (N : ℝ) ^ δ := by linarith
  have hpHi_mem : (iHi, kHi) ∈ gridPairs s ε δ N :=
    mem_gridPairs_iff.mpr ⟨emod_toNat_lt hM1 m_lo, Nat.le_floor hkHi_lt_bound.le⟩
  have hkHi_ltM : kHi < M := by exact_mod_cast hkHi_lt_bound.trans htwo_s_lt_M
  have hsubHi : Metric.closedBall t r ⊆ gridInterval M iHi kHi := by
    rw [← gridInterval_periodic_add hM1 m_lo, hball]
    refine Set.image_mono fun x hx ↦ ?_
    rw [Set.mem_Icc] at hx ⊢
    have hlo : (m_lo : ℝ) / (M : ℝ) ≤ u - r := by rw [div_le_iff₀ hMpos]; exact Int.floor_le _
    have hhi : u + r ≤ ((m_lo + (kHi : ℤ) : ℤ) : ℝ) / (M : ℝ) := by
      rw [show m_lo + (kHi : ℤ) = m_hi by rw [hkHi_cast]; omega, le_div_iff₀ hMpos]
      exact Int.le_ceil _
    exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩
  have hvolHi : volume.real (gridInterval M iHi kHi) ≤ s / (N : ℝ) ^ δ + 2 / (M : ℝ) := by
    rw [volume_real_gridInterval hM1 hkHi_ltM, div_le_iff₀ hMpos]
    have heq : (s / (N : ℝ) ^ δ + 2 / (M : ℝ)) * (M : ℝ) = s * (M : ℝ) / (N : ℝ) ^ δ + 2 := by
      field_simp
    linarith
  exact ⟨(iLo, kLo), hpLo_mem, (iHi, kHi), hpHi_mem, hsubLo, hsubHi, hvolLo, hvolHi⟩

/-! ### Uniform Convergence of the Local Counting Function (Lemma 2.3) -/

private lemma card_filter_le_of_imp (s : Finset ℕ) {P Q : ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ n, P n → Q n) :
    (s.filter P).card ≤ (s.filter Q).card := by
  simp only [Finset.card_filter]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  split_ifs with hP hQ
  · exact le_rfl
  · exact absurd (h n hP) hQ
  · exact Nat.zero_le 1
  · exact le_rfl

private lemma localCountFn_le_div (x : ℕ → UnitAddCircle) (t : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) :
    localCountFn x t s δ N ≤ (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) - δ) := by
  rw [localCountFn_def]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hle : ((Finset.Icc 1 N).filter fun n ↦ ‖x n - t‖ ≤ s / (2 * (N : ℝ) ^ δ)).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by simp
  exact_mod_cast hle

/-- **Lemma 2.3** (`\label{uniform}`): for $\gamma \ne 0$, $\delta \in (0, 1)$, and $s > 0$,
almost surely $\sup_{t \in \mathbb{T}} |F_N(t, s, \delta) - s| \to 0$ as $N \to \infty$ for the
interleaved sequence `interleavedSeq γ ω`. -/
theorem ae_tendsto_iSup_localCountFn {γ : UnitAddCircle} (hγ : γ ≠ 0)
    {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : 0 < s) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)),
      Tendsto (fun N : ℕ ↦ ⨆ t : UnitAddCircle, |localCountFn (interleavedSeq γ ω) t s δ N - s|)
        atTop (nhds 0) := by
  classical
  let εSeq : ℕ → ℝ := fun k ↦ min s (1 / ((k : ℝ) + 1))
  have hε0 : ∀ k : ℕ, 0 < εSeq k := fun k ↦ lt_min hs (by positivity)
  have hε2 : ∀ k : ℕ, εSeq k < 2 * s := fun k ↦ (min_le_left _ _).trans_lt (by linarith)
  have h_all : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)),
      ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ p ∈ gridPairs s (εSeq k) δ N,
        |((@Finset.filter ℕ
            (fun n ↦ interleavedSeq γ ω n ∈
              gridInterval (gridMesh s (εSeq k) δ N) p.1 p.2)
            (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ) -
          (N : ℝ) * volume.real (gridInterval (gridMesh s (εSeq k) δ N) p.1 p.2)| <
            (3 * εSeq k / 4) * (N : ℝ) ^ (1 - δ) :=
    ae_all_iff.mpr fun k ↦ ae_grid_discrepancy hγ hδ0 hδ1 hs (hε0 k) (hε2 k)
  filter_upwards [h_all] with ω hω
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨k, hk_lt⟩ := exists_nat_one_div_lt hη
  let ε : ℝ := εSeq k
  have hεpos : 0 < ε := hε0 k
  have hε2s : ε < 2 * s := hε2 k
  have hε_lt_η : ε < η := (min_le_right _ _).trans_lt hk_lt
  have htend_zero : Tendsto (fun N : ℕ ↦ 2 * s / (N : ℝ) ^ δ) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop)
  have hev_small : ∀ᶠ N : ℕ in atTop, 2 * s / (N : ℝ) ^ δ < 1 :=
    htend_zero.eventually_lt_const one_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (hev_small.and (hω k)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN1, hsmall, hdisc⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNδpos : (0 : ℝ) < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
  have hN1δpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) - δ) := Real.rpow_pos_of_pos hNpos _
  have hinvM : ((gridMesh s ε δ N : ℝ))⁻¹ ≤ ε / (8 * (N : ℝ) ^ δ) :=
    inv_gridMesh_le hs hεpos hN1
  have hN_pow : (N : ℝ) * (s / (N : ℝ) ^ δ) = s * (N : ℝ) ^ ((1 : ℝ) - δ) := by
    rw [Real.rpow_sub hNpos, Real.rpow_one]
    ring
  have hN_mesh :
      (N : ℝ) * (2 / (gridMesh s ε δ N : ℝ)) ≤ (ε / 4) * (N : ℝ) ^ ((1 : ℝ) - δ) := by
    have h2M : 2 / (gridMesh s ε δ N : ℝ) ≤ 2 * (ε / (8 * (N : ℝ) ^ δ)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinvM zero_le_two
    have hmul := mul_le_mul_of_nonneg_left h2M hNpos.le
    have heq :
        (N : ℝ) * (2 * (ε / (8 * (N : ℝ) ^ δ))) = (ε / 4) * (N : ℝ) ^ ((1 : ℝ) - δ) := by
      rw [Real.rpow_sub hNpos, Real.rpow_one]
      ring
    linarith
  have hpt : ∀ t : UnitAddCircle, |localCountFn (interleavedSeq γ ω) t s δ N - s| < ε := by
    intro t
    obtain ⟨pLo, hpLo, pHi, hpHi, hsubLo, hsubHi, hvolLo, hvolHi⟩ :=
      closedBall_grid_sandwich t hs hεpos hε2s hN1 hsmall
    have hdiscLo := abs_lt.mp (hdisc pLo hpLo)
    have hdiscHi := abs_lt.mp (hdisc pHi hpHi)
    let cntBall : ℝ :=
      (((Finset.Icc 1 N).filter fun n ↦
        ‖interleavedSeq γ ω n - t‖ ≤ s / (2 * (N : ℝ) ^ δ)).card : ℝ)
    let cntLo : ℝ :=
      (((@Finset.filter ℕ
          (fun n ↦ interleavedSeq γ ω n ∈ gridInterval (gridMesh s ε δ N) pLo.1 pLo.2)
          (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ))
    let cntHi : ℝ :=
      (((@Finset.filter ℕ
          (fun n ↦ interleavedSeq γ ω n ∈ gridInterval (gridMesh s ε δ N) pHi.1 pHi.2)
          (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ))
    have hleLo : cntLo ≤ cntBall := by
      dsimp only [cntLo, cntBall]
      refine Nat.cast_le.mpr (card_filter_le_of_imp (Finset.Icc 1 N) fun n hn ↦ ?_)
      simpa [Metric.mem_closedBall, dist_eq_norm] using hsubLo hn
    have hleHi : cntBall ≤ cntHi := by
      dsimp only [cntBall, cntHi]
      refine Nat.cast_le.mpr (card_filter_le_of_imp (Finset.Icc 1 N) fun n hn ↦ ?_)
      exact hsubHi (by simpa [Metric.mem_closedBall, dist_eq_norm] using hn)
    have hNvolLo : (s - ε / 4) * (N : ℝ) ^ ((1 : ℝ) - δ) ≤
        (N : ℝ) * volume.real (gridInterval (gridMesh s ε δ N) pLo.1 pLo.2) := by
      have hmul := mul_le_mul_of_nonneg_left hvolLo hNpos.le; rw [mul_sub] at hmul; linarith
    have hNvolHi : (N : ℝ) * volume.real (gridInterval (gridMesh s ε δ N) pHi.1 pHi.2) ≤
        (s + ε / 4) * (N : ℝ) ^ ((1 : ℝ) - δ) := by
      have hmul := mul_le_mul_of_nonneg_left hvolHi hNpos.le; rw [mul_add] at hmul; linarith
    have hcnt_lo : (s - ε) * (N : ℝ) ^ ((1 : ℝ) - δ) < cntBall := by
      have h1 : (s - ε / 4) * (N : ℝ) ^ ((1 : ℝ) - δ) -
          (3 * ε / 4) * (N : ℝ) ^ ((1 : ℝ) - δ) < cntLo := by linarith [hdiscLo.1, hNvolLo]
      linarith
    have hcnt_hi : cntBall < (s + ε) * (N : ℝ) ^ ((1 : ℝ) - δ) := by
      have h1 : cntHi < (s + ε / 4) * (N : ℝ) ^ ((1 : ℝ) - δ) +
          (3 * ε / 4) * (N : ℝ) ^ ((1 : ℝ) - δ) := by linarith [hdiscHi.2, hNvolHi]
      linarith
    have hF_eq :
        localCountFn (interleavedSeq γ ω) t s δ N = cntBall / (N : ℝ) ^ ((1 : ℝ) - δ) :=
      localCountFn_def _ _ _ _ _
    have hF_lo : s - ε < localCountFn (interleavedSeq γ ω) t s δ N := by
      rw [hF_eq, lt_div_iff₀ hN1δpos]; exact hcnt_lo
    have hF_hi : localCountFn (interleavedSeq γ ω) t s δ N < s + ε := by
      rw [hF_eq, div_lt_iff₀ hN1δpos]; exact hcnt_hi
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsup_le : (⨆ t : UnitAddCircle, |localCountFn (interleavedSeq γ ω) t s δ N - s|) ≤ ε :=
    ciSup_le fun t ↦ (hpt t).le
  have hbdd : BddAbove (Set.range fun t : UnitAddCircle ↦
      |localCountFn (interleavedSeq γ ω) t s δ N - s|) :=
    ⟨ε, Set.forall_mem_range.mpr fun t ↦ (hpt t).le⟩
  have hsup_nn : 0 ≤ ⨆ t : UnitAddCircle, |localCountFn (interleavedSeq γ ω) t s δ N - s| :=
    (abs_nonneg _).trans (le_ciSup hbdd 0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  exact hsup_le.trans_lt hε_lt_η

/-! ### Convergence of the Autocorrelation Integral (Lemma 2.4) -/

private lemma integrable_localCountFn_mul_shift (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) :
    Integrable (fun t : UnitAddCircle ↦
      localCountFn x t s δ N * localCountFn x (t - γ) s δ N) volume := by
  have hmeas : Measurable fun t : UnitAddCircle ↦
      localCountFn x t s δ N * localCountFn x (t - γ) s δ N :=
    (measurable_localCountFn x s δ N).mul
      ((measurable_localCountFn x s δ N).comp (measurable_id.sub_const γ))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (((N : ℝ) / (N : ℝ) ^ ((1 : ℝ) - δ)) ^ 2) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (localCountFn_nonneg x t s δ N)
    (localCountFn_nonneg x (t - γ) s δ N)), sq]
  exact mul_le_mul (localCountFn_le_div x t s δ N) (localCountFn_le_div x (t - γ) s δ N)
    (localCountFn_nonneg x (t - γ) s δ N) (by positivity)

/-- **Lemma 2.4** (`\label{convergence}`): for $\gamma \ne 0$, $\delta \in (0, 1)$, and $s > 0$,
almost surely $I_N(\gamma, s, \delta) \to s^2$ as $N \to \infty$ for `interleavedSeq γ ω`. -/
theorem ae_tendsto_localCountIntegral {γ : UnitAddCircle} (hγ : γ ≠ 0)
    {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : 0 < s) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)),
      Tendsto (localCountIntegral (interleavedSeq γ ω) γ s δ) atTop (nhds (s ^ 2)) := by
  filter_upwards [ae_tendsto_iSup_localCountFn hγ hδ0 hδ1 hs] with ω hω
  let F : ℕ → UnitAddCircle → ℝ := fun N t ↦ localCountFn (interleavedSeq γ ω) t s δ N
  let M : ℕ → ℝ := fun N ↦ ⨆ t : UnitAddCircle, |F N t - s|
  have hint_const : ∀ c : ℝ, (∫ _ : UnitAddCircle, c) = c := fun c ↦ by
    rw [integral_const, measureReal_def, UnitAddCircle.measure_univ, ENNReal.toReal_one, one_smul]
  have hbound : ∀ N : ℕ, |localCountIntegral (interleavedSeq γ ω) γ s δ N - s ^ 2| ≤
      M N * (M N + 2 * s) := by
    intro N
    have hbdd : BddAbove (Set.range fun t : UnitAddCircle ↦ |F N t - s|) := by
      refine ⟨(N : ℝ) / (N : ℝ) ^ ((1 : ℝ) - δ) + |s|, Set.forall_mem_range.mpr fun t ↦ ?_⟩
      have h1 : |F N t| ≤ (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) - δ) := by
        rw [abs_of_nonneg (localCountFn_nonneg _ _ _ _ _)]
        exact localCountFn_le_div _ _ _ _ _
      exact (abs_sub (F N t) s).trans (by linarith)
    have hMN_nn : 0 ≤ M N := (abs_nonneg _).trans (le_ciSup hbdd 0)
    have hint_mul := integrable_localCountFn_mul_shift (interleavedSeq γ ω) γ s δ N
    have h_eq : localCountIntegral (interleavedSeq γ ω) γ s δ N - s ^ 2 =
        ∫ t : UnitAddCircle, (F N t * F N (t - γ) - s ^ 2) := by
      dsimp only [F]
      rw [localCountIntegral_def, integral_sub hint_mul (integrable_const (s ^ 2)),
        hint_const (s ^ 2)]
    have hpt : ∀ t : UnitAddCircle, |F N t * F N (t - γ) - s ^ 2| ≤ M N * (M N + 2 * s) := by
      intro t
      have ht1 : |F N t - s| ≤ M N := le_ciSup hbdd t
      have ht2 : |F N (t - γ) - s| ≤ M N := le_ciSup hbdd (t - γ)
      have hid : F N t * F N (t - γ) - s ^ 2 =
          (F N t - s) * (F N (t - γ) - s) + s * (F N t - s) + s * (F N (t - γ) - s) := by
        ring
      rw [hid]
      calc |(F N t - s) * (F N (t - γ) - s) + s * (F N t - s) + s * (F N (t - γ) - s)|
        _ ≤ |(F N t - s) * (F N (t - γ) - s) + s * (F N t - s)| + |s * (F N (t - γ) - s)| :=
            abs_add_le _ _
        _ ≤ |(F N t - s) * (F N (t - γ) - s)| + |s * (F N t - s)| + |s * (F N (t - γ) - s)| := by
            linarith [abs_add_le ((F N t - s) * (F N (t - γ) - s)) (s * (F N t - s))]
        _ = |F N t - s| * |F N (t - γ) - s| + s * |F N t - s| + s * |F N (t - γ) - s| := by
            simp only [abs_mul, abs_of_pos hs]
        _ ≤ M N * M N + s * M N + s * M N := by
            gcongr
        _ = M N * (M N + 2 * s) := by ring
    rw [h_eq]
    calc |∫ t : UnitAddCircle, (F N t * F N (t - γ) - s ^ 2)|
      _ ≤ ∫ t : UnitAddCircle, |F N t * F N (t - γ) - s ^ 2| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t : UnitAddCircle ↦ F N t * F N (t - γ) - s ^ 2)
      _ ≤ ∫ _ : UnitAddCircle, M N * (M N + 2 * s) :=
          integral_mono (hint_mul.sub (integrable_const (s ^ 2))).norm (integrable_const _) hpt
      _ = M N * (M N + 2 * s) := hint_const _
  have htend_rhs : Tendsto (fun N : ℕ ↦ M N * (M N + 2 * s)) atTop (nhds 0) := by
    simpa using hω.mul (hω.add (tendsto_const_nhds (x := 2 * s)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ hbound N) htend_rhs

/-! ### Monotonicity and Theorem 1.1 -/

/-- `localCountFn` is monotone nondecreasing in the window parameter $s$. -/
theorem localCountFn_mono_s (x : ℕ → UnitAddCircle) (t : UnitAddCircle)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (δ : ℝ) (N : ℕ) :
    localCountFn x t s₁ δ N ≤ localCountFn x t s₂ δ N := by
  simp only [localCountFn_def]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hdiv : s₁ / (2 * (N : ℝ) ^ δ) ≤ s₂ / (2 * (N : ℝ) ^ δ) :=
    div_le_div_of_nonneg_right hs (by positivity)
  exact_mod_cast Finset.card_le_card fun n hn ↦ by
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.trans hdiv⟩

/-- `localCountIntegral` is monotone nondecreasing in the window parameter $s$. -/
theorem localCountIntegral_mono_s (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (δ : ℝ) (N : ℕ) :
    localCountIntegral x γ s₁ δ N ≤ localCountIntegral x γ s₂ δ N := by
  simp only [localCountIntegral_def]
  refine integral_mono (integrable_localCountFn_mul_shift x γ s₁ δ N)
    (integrable_localCountFn_mul_shift x γ s₂ δ N) fun t ↦ ?_
  exact mul_le_mul (localCountFn_mono_s x t hs δ N) (localCountFn_mono_s x (t - γ) hs δ N)
    (localCountFn_nonneg x (t - γ) s₁ δ N) (localCountFn_nonneg x t s₂ δ N)

private lemma coe_unitAddCircle_ne_zero_of_Ioc {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (γ : UnitAddCircle) ≠ 0 := by
  intro hzero
  rw [AddCircle.coe_eq_zero_iff] at hzero
  rcases hzero with ⟨k, hk⟩
  rw [zsmul_eq_mul, mul_one] at hk
  rcases le_or_gt k 0 with hk0 | hkpos
  · have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
    linarith
  · have hk1 : (1 : ℤ) ≤ k := Int.add_one_le_of_lt hkpos
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith

/-- **Theorem 1.1** (`\label{thm1}`, circle version): for $\gamma \neq 0$ and $\delta \in (0, 1)$,
the interleaved random sequence `interleavedSeq γ ω` almost surely satisfies weak inhomogeneous
$\gamma$-PPC on `UnitAddCircle`. -/
theorem ae_circleHasWeakInhomPPC_interleavedSeq {γ : UnitAddCircle} (hγ : γ ≠ 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)),
      CircleHasWeakInhomPPC (interleavedSeq γ ω) γ δ := by
  have hq_ae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)),
      ∀ q : ℚ, 0 < q →
        Tendsto (localCountIntegral (interleavedSeq γ ω) γ (q : ℝ) δ) atTop
          (nhds ((q : ℝ) ^ 2)) := by
    refine ae_all_iff.mpr fun q ↦ ?_
    by_cases hq : 0 < q
    · filter_upwards [ae_tendsto_localCountIntegral hγ hδ0 hδ1 (Rat.cast_pos.mpr hq)] with ω hω _
      exact hω
    · exact ae_of_all _ fun _ hq' ↦ absurd hq' hq
  filter_upwards [hq_ae] with ω hω
  rw [tendsto_circleWeakPairCorrFn_iff_tendsto_localCountIntegral _ hγ hδ0]
  intro s hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (s / 2) (ε / (4 * s + 2))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_s : η ≤ s / 2 := min_le_left _ _
  have h_err : 3 * s * η < ε := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * s + 2)).mp (min_le_right _ _ : η ≤ _)
    nlinarith
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self s hη_pos)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right s hη_pos)
  have hq₁_pos : (0 : ℚ) < q₁ := Rat.cast_pos.mp (show (0 : ℝ) < (q₁ : ℝ) by linarith)
  have hq₂_pos : (0 : ℚ) < q₂ := Rat.cast_pos.mp (show (0 : ℝ) < (q₂ : ℝ) by linarith)
  have hq₁_sq : s ^ 2 - ε < (q₁ : ℝ) ^ 2 := by
    have hsq : (s - η) ^ 2 < (q₁ : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hq₂_sq : (q₂ : ℝ) ^ 2 < s ^ 2 + ε := by
    have hsq : (q₂ : ℝ) ^ 2 < (s + η) ^ 2 := by nlinarith
    have hη_sq : η ^ 2 ≤ s * η := by nlinarith
    nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((hω q₁ hq₁_pos).eventually_const_lt hq₁_sq).and
      ((hω q₂ hq₂_pos).eventually_lt_const hq₂_sq))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  have hmono₁ := localCountIntegral_mono_s (interleavedSeq γ ω) γ hq₁_hi.le δ N
  have hmono₂ := localCountIntegral_mono_s (interleavedSeq γ ω) γ hq₂_lo.le δ N
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 1.1** (`\label{thm1}`): for every $\gamma \in (0, 1/2]$ and $\delta \in (0, 1)$,
there exists a real sequence $(x_n)_{n \in \mathbb{N}}$ (constructed in $[0, 1)$ via
`circleLiftSeq`) that satisfies weak inhomogeneous $\gamma$-PPC with parameter $\delta$ but does
not satisfy inhomogeneous $\gamma$-PPC. -/
theorem exists_hasWeakInhomPPC_and_not_hasInhomPPC
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ x : ℕ → ℝ, HasWeakInhomPPC x γ δ ∧ ¬ HasInhomPPC x γ := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hγcoe : (γ : UnitAddCircle) ≠ 0 :=
    coe_unitAddCircle_ne_zero_of_Ioc hγ0 (by linarith)
  have hae := ae_circleHasWeakInhomPPC_interleavedSeq hγcoe hδ0 hδ1
  obtain ⟨ω, hω⟩ := hae.exists
  refine ⟨circleLiftSeq (interleavedSeq (γ : UnitAddCircle) ω), ?_, ?_⟩
  · exact (hasWeakInhomPPC_circleLiftSeq_iff _ γ δ).mpr hω
  · rw [hasInhomPPC_circleLiftSeq_iff]
    exact not_circleHasInhomPPC_interleavedSeq (γ : UnitAddCircle) ω

end Papers.arxiv_2607_10773
