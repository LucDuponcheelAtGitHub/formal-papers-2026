module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2610_39637.Defs

import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Irrational Rotation Plus Logarithmic Drift Construction and Uniform Banach Density

This module formalizes the density foundations, uniform rotation discrepancy lemma, and
uniform-density construction (`\label{KR:thm:main}`(a)) from Section 7 (`sections/kr.tex`) of
Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`):

* **Lower Banach density Fekete limit and normalization bridges**: superadditivity of
  `minPosNatIntervalCount`, Fekete convergence
  `minPosNatIntervalCount A H / H → lowerBanachDensityNat A` (`tendsto_minPosNatIntervalCount_div`),
  comparison `lowerBanachDensityNat A ≤ Dynamics.upperBanachDensityNat A`, exact agreement with the
  two-parameter `liminf_{N - M → ∞} |A ∩ [M, N]| / (N - M)` normalization
  (`liminf_krBanachRatio_eq_lowerBanachDensityNat`), and coincidence of lower and upper Banach
  densities on sets of uniform interval density (`banach_densities_of_uniform_density`).
* **Uniform discrepancy of irrational rotations (`rotDiscrepancy`, `rot_uniform`, `lem_rot`)**:
  convergence `D_L → 0` as `L → ∞` uniformly over phases `γ ∈ ℝ` and intervals `[a, b) ⊆ [0, 1]`.
* **Phase sets `E` and `A'` (`krPhase`, `krSetE`, `krSetA`, `thm_kr_main_a`)**: for irrational `α`,
  `κ > 0`, and `0 < δ < 1 / 4`, uniform interval density `1 / 2 - 2 * δ` of `krSetE α κ δ` and
  uniform interval density `3 / 4 - δ` of `krSetA α κ δ = (2ℕ - 1) ∪ 2E`, yielding
  `lowerBanachDensityNat = Dynamics.upperBanachDensityNat` on both sets (`\label{KR:thm:main}`(a)).

## Main declarations

* `Papers.arxiv_2610_39637.tendsto_minPosNatIntervalCount_div`,
  `Papers.arxiv_2610_39637.lowerBanachDensityNat_le_upperBanachDensityNat`,
  `Papers.arxiv_2610_39637.krBanachFilter`, `Papers.arxiv_2610_39637.krBanachRatio`,
  `Papers.arxiv_2610_39637.liminf_krBanachRatio_eq_lowerBanachDensityNat`: Fekete limit and
  normalization bridges for `lowerBanachDensityNat`.
* `Papers.arxiv_2610_39637.rotDiscrepancy`, `Papers.arxiv_2610_39637.rot_uniform`,
  `Papers.arxiv_2610_39637.lem_rot`: uniform discrepancy of irrational rotations.
* `Papers.arxiv_2610_39637.krPhase`, `Papers.arxiv_2610_39637.krSetE`,
  `Papers.arxiv_2610_39637.krSetA`, `Papers.arxiv_2610_39637.krSetE_uniform_density`,
  `Papers.arxiv_2610_39637.krSetA_uniform_density`,
  `Papers.arxiv_2610_39637.thm_kr_main_a`: phase-set definitions and uniform/Banach density
  identities.

## Source correspondence

* `sections/kr.tex` (`\label{KR:sec:main}`, lines 13–126):
  * Lines 13–18: `tendsto_minPosNatIntervalCount_div`, `krBanachFilter`, `krBanachRatio`,
    `liminf_krBanachRatio_eq_lowerBanachDensityNat`.
  * `\label{KR:lem:rot}` (lines 85–101): `rotDiscrepancy`, `rot_uniform`, `lem_rot`.
  * `\label{KR:thm:main}` (`\label{KR:it:dens}`, lines 36–46, 103–126): `krPhase`, `krSetE`,
    `krSetA`, `krSetE_uniform_density`, `krSetA_uniform_density`, `thm_kr_main_a`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Superadditivity, Fekete Limit, and Normalization Bridges for Lower Banach Density -/

section LowerBanachDensityBridges

/-- Every positive-start window count `|A ∩ [M, M + H)|` (`1 ≤ M`) is bounded below by
`minPosNatIntervalCount A H`. -/
theorem minPosNatIntervalCount_le_ncard {A : Set ℕ} {M : ℕ} (hM : 1 ≤ M) (H : ℕ) :
    minPosNatIntervalCount A H ≤ (A ∩ Set.Ico M (M + H)).ncard := by
  rw [minPosNatIntervalCount_def]
  exact Nat.sInf_le ⟨M, hM, rfl⟩

/-- Discrete attainment of `minPosNatIntervalCount A H` at some positive starting point `M ≥ 1`. -/
theorem exists_ncard_eq_minPosNatIntervalCount (A : Set ℕ) (H : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ (A ∩ Set.Ico M (M + H)).ncard = minPosNatIntervalCount A H := by
  rw [minPosNatIntervalCount_def]
  obtain ⟨M, hM, heq⟩ := Nat.sInf_mem ((Set.nonempty_Ici (a := 1)).image
    (fun M : ℕ ↦ (A ∩ Set.Ico M (M + H)).ncard))
  exact ⟨M, hM, heq⟩

/-- `minPosNatIntervalCount A H` never exceeds the window length `H`. -/
theorem minPosNatIntervalCount_le (A : Set ℕ) (H : ℕ) :
    minPosNatIntervalCount A H ≤ H := by
  refine (minPosNatIntervalCount_le_ncard (le_rfl : 1 ≤ 1) H).trans ?_
  rw [← Dynamics.natIntervalCount_eq_ncard]
  exact Dynamics.natIntervalCount_le A 1 H

/-- Superadditivity of `minPosNatIntervalCount`:
`minPosNatIntervalCount A H₁ + minPosNatIntervalCount A H₂ ≤ minPosNatIntervalCount A (H₁ + H₂)`. -/
theorem minPosNatIntervalCount_add_ge (A : Set ℕ) (H₁ H₂ : ℕ) :
    minPosNatIntervalCount A H₁ + minPosNatIntervalCount A H₂ ≤
      minPosNatIntervalCount A (H₁ + H₂) := by
  obtain ⟨M, hM, heq⟩ := exists_ncard_eq_minPosNatIntervalCount A (H₁ + H₂)
  rw [← heq, ← Dynamics.natIntervalCount_eq_ncard, Dynamics.natIntervalCount_add,
    Dynamics.natIntervalCount_eq_ncard, Dynamics.natIntervalCount_eq_ncard]
  exact Nat.add_le_add (minPosNatIntervalCount_le_ncard hM H₁)
    (minPosNatIntervalCount_le_ncard (by omega : 1 ≤ M + H₁) H₂)

private lemma bddAbove_image_Ici_minPosNatIntervalCount_div (A : Set ℕ) :
    BddAbove ((fun H : ℕ ↦ (minPosNatIntervalCount A H : ℝ) / (H : ℝ)) '' Set.Ici 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨H, hH, rfl⟩
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  rw [div_le_one hHpos]
  exact_mod_cast minPosNatIntervalCount_le A H

/-- For every `H ≥ 1`, `(minPosNatIntervalCount A H : ℝ) / H ≤ lowerBanachDensityNat A`. -/
theorem div_le_lowerBanachDensityNat (A : Set ℕ) {H : ℕ} (hH : 1 ≤ H) :
    (minPosNatIntervalCount A H : ℝ) / (H : ℝ) ≤ lowerBanachDensityNat A := by
  rw [lowerBanachDensityNat_def]
  exact le_csSup (bddAbove_image_Ici_minPosNatIntervalCount_div A) ⟨H, hH, rfl⟩

/-- `lowerBanachDensityNat A` is nonnegative for every `A : Set ℕ`. -/
theorem lowerBanachDensityNat_nonneg (A : Set ℕ) : 0 ≤ lowerBanachDensityNat A :=
  (by positivity : 0 ≤ (minPosNatIntervalCount A 1 : ℝ) / ((1 : ℕ) : ℝ)).trans
    (div_le_lowerBanachDensityNat A le_rfl)

/-- `lowerBanachDensityNat A` is at most `1` for every `A : Set ℕ`. -/
theorem lowerBanachDensityNat_le_one (A : Set ℕ) : lowerBanachDensityNat A ≤ 1 := by
  rw [lowerBanachDensityNat_def]
  refine csSup_le (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨H, hH, rfl⟩
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  rw [div_le_one hHpos]
  exact_mod_cast minPosNatIntervalCount_le A H

/-- **Fekete limit convergence for `lowerBanachDensityNat`**:
`\lim_{H \to \infty} \inf_{M \ge 1} |A \cap [M, M + H)| / H = lowerBanachDensityNat A`. -/
theorem tendsto_minPosNatIntervalCount_div (A : Set ℕ) :
    Filter.Tendsto (fun H : ℕ ↦ (minPosNatIntervalCount A H : ℝ) / (H : ℝ)) Filter.atTop
      (𝓝 (lowerBanachDensityNat A)) := by
  let g : ℕ → ℝ := fun H ↦ (H : ℝ) - (minPosNatIntervalCount A H : ℝ)
  have hg_sub : Subadditive g := fun H₁ H₂ ↦ by
    dsimp only [g]
    have hsup : (minPosNatIntervalCount A H₁ : ℝ) + (minPosNatIntervalCount A H₂ : ℝ) ≤
        (minPosNatIntervalCount A (H₁ + H₂) : ℝ) := by
      exact_mod_cast minPosNatIntervalCount_add_ge A H₁ H₂
    push_cast
    linarith
  have hg_bdd : BddBelow (Set.range fun H : ℕ ↦ g H / (H : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨H, rfl⟩
    have hle : (minPosNatIntervalCount A H : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast minPosNatIntervalCount_le A H
    exact div_nonneg (by dsimp only [g]; linarith) (Nat.cast_nonneg H)
  have hlim_g := hg_sub.tendsto_lim hg_bdd
  have hlim_m : Filter.Tendsto (fun H : ℕ ↦ (minPosNatIntervalCount A H : ℝ) / (H : ℝ))
      Filter.atTop (𝓝 (1 - hg_sub.lim)) := by
    have hsub1 : Filter.Tendsto (fun H : ℕ ↦ 1 - g H / (H : ℝ)) Filter.atTop
        (𝓝 (1 - hg_sub.lim)) := tendsto_const_nhds.sub hlim_g
    refine hsub1.congr' ((Filter.eventually_ge_atTop 1).mono fun H hH ↦ ?_)
    have hHpos : (H : ℝ) ≠ 0 := (Nat.cast_pos.mpr hH).ne'
    dsimp only [g]
    field_simp
    ring
  have heq : 1 - hg_sub.lim = lowerBanachDensityNat A := by
    refine le_antisymm ?_ ?_
    · exact le_of_tendsto hlim_m
        ((Filter.eventually_ge_atTop 1).mono fun H hH ↦ div_le_lowerBanachDensityNat A hH)
    · rw [lowerBanachDensityNat_def]
      refine csSup_le (Set.nonempty_Ici.image _) ?_
      rintro _ ⟨H, hH, rfl⟩
      have hHpos : (H : ℝ) ≠ 0 := (Nat.cast_pos.mpr hH).ne'
      have hle_div := hg_sub.lim_le_div hg_bdd (Nat.pos_iff_ne_zero.mp hH)
      have hdiv_eq : g H / (H : ℝ) = 1 - (minPosNatIntervalCount A H : ℝ) / (H : ℝ) := by
        dsimp only [g]
        field_simp
      linarith
  rwa [heq] at hlim_m

/-- Lower Banach density never exceeds upper Banach density on `ℕ`. -/
theorem lowerBanachDensityNat_le_upperBanachDensityNat (A : Set ℕ) :
    lowerBanachDensityNat A ≤ Dynamics.upperBanachDensityNat A := by
  refine le_of_tendsto_of_tendsto (tendsto_minPosNatIntervalCount_div A)
    (Dynamics.tendsto_posMaxNatIntervalCount_div A) (Filter.Eventually.of_forall fun H ↦ ?_)
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg H)
  calc minPosNatIntervalCount A H
      ≤ (A ∩ Set.Ico 1 (1 + H)).ncard := minPosNatIntervalCount_le_ncard le_rfl H
    _ = Dynamics.natIntervalCount A 1 H := (Dynamics.natIntervalCount_eq_ncard A 1 H).symm
    _ ≤ Dynamics.posMaxNatIntervalCount A H :=
        Dynamics.natIntervalCount_le_posMaxNatIntervalCount le_rfl H

/-- Filter on `(M, N) : ℕ × ℕ` with `1 ≤ M` along which `N - M → ∞` (Kousek–Radić normalization). -/
def krBanachFilter : Filter (ℕ × ℕ) :=
  Filter.comap (fun p : ℕ × ℕ ↦ p.2 - p.1) Filter.atTop ⊓ Filter.principal {p : ℕ × ℕ | 1 ≤ p.1}

lemma krBanachFilter_def :
    krBanachFilter = Filter.comap (fun p : ℕ × ℕ ↦ p.2 - p.1) Filter.atTop ⊓
      Filter.principal {p : ℕ × ℕ | 1 ≤ p.1} :=
  rfl

/-- Closed-window ratio `|A ∩ [M, N]| / (N - M)` from Kousek and Radić (2025). -/
noncomputable def krBanachRatio (A : Set ℕ) (p : ℕ × ℕ) : ℝ :=
  ((A ∩ Set.Icc p.1 p.2).ncard : ℝ) / ((p.2 : ℝ) - (p.1 : ℝ))

lemma krBanachRatio_def (A : Set ℕ) (p : ℕ × ℕ) :
    krBanachRatio A p = ((A ∩ Set.Icc p.1 p.2).ncard : ℝ) / ((p.2 : ℝ) - (p.1 : ℝ)) :=
  rfl

private instance instNeBotKrBanachFilter : krBanachFilter.NeBot := by
  rw [krBanachFilter_def, Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp hU
  obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp ht
  exact ⟨(1, a + 1), hsub (ha (a + 1 - 1) (by omega)), (le_rfl : 1 ≤ (1, a + 1).1)⟩

/-- **Equivalence with the Kousek–Radić closed-window `liminf` normalization**:
`Filter.liminf (krBanachRatio A) krBanachFilter = lowerBanachDensityNat A`. -/
theorem liminf_krBanachRatio_eq_lowerBanachDensityNat (A : Set ℕ) :
    Filter.liminf (krBanachRatio A) krBanachFilter = lowerBanachDensityNat A := by
  have hev_pos : ∀ᶠ p : ℕ × ℕ in krBanachFilter, 1 ≤ p.1 ∧ 1 ≤ p.2 - p.1 := by
    rw [krBanachFilter_def, Filter.eventually_inf_principal]
    refine ((Filter.eventually_ge_atTop 1).comap (fun p : ℕ × ℕ ↦ p.2 - p.1)).mono ?_
    exact fun p hp hp1 ↦ ⟨hp1, hp⟩
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) krBanachFilter (krBanachRatio A) := by
    refine ⟨0, Filter.eventually_map.mpr (hev_pos.mono fun p ⟨_, hp⟩ ↦ ?_)⟩
    rw [krBanachRatio_def]
    have hle : (p.1 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_le.mpr (by omega)
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) krBanachFilter (krBanachRatio A) := by
    refine Filter.isCoboundedUnder_ge_of_eventually_le krBanachFilter (x := 2)
      (hev_pos.mono fun p ⟨_, hp⟩ ↦ ?_)
    obtain ⟨M, N⟩ := p
    dsimp only at hp
    obtain ⟨h, rfl⟩ : ∃ h : ℕ, N = M + h := ⟨N - M, by omega⟩
    rw [Nat.add_sub_cancel_left] at hp
    rw [krBanachRatio_def]
    dsimp only
    have hsub : A ∩ Set.Icc M (M + h) ⊆ Set.Ico M (M + (h + 1)) :=
      fun x ⟨_, hx1, hx2⟩ ↦ ⟨hx1, by omega⟩
    have hcard : (A ∩ Set.Icc M (M + h)).ncard ≤ h + 1 :=
      (Set.ncard_le_ncard hsub (Set.finite_Ico _ _)).trans
        (by rw [← Set.univ_inter (Set.Ico _ _), ← Dynamics.natIntervalCount_eq_ncard,
          Dynamics.natIntervalCount_univ])
    have hden : ((M + h : ℕ) : ℝ) - (M : ℝ) = (h : ℝ) := by push_cast; ring
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hp
    rw [hden, div_le_iff₀ hhpos]
    have hcast : ((A ∩ Set.Icc M (M + h)).ncard : ℝ) ≤ (h : ℝ) + 1 := by exact_mod_cast hcard
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hp
    linarith
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have htend_seq : Filter.Tendsto
        (fun h : ℕ ↦ ((minPosNatIntervalCount A (h + 1) : ℝ) / ((h + 1 : ℕ) : ℝ)) *
          (((h : ℝ) + 1) / (h : ℝ)))
        Filter.atTop (𝓝 (lowerBanachDensityNat A)) := by
      have h1 := (tendsto_minPosNatIntervalCount_div A).comp (tendsto_add_atTop_nat 1)
      have h2 : Filter.Tendsto (fun h : ℕ ↦ ((h : ℝ) + 1) / (h : ℝ)) Filter.atTop (𝓝 1) := by
        have h2' : Filter.Tendsto (fun h : ℕ ↦ (1 : ℝ) + 1 / (h : ℝ)) Filter.atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [add_zero] at h2'
        refine h2'.congr' ((Filter.eventually_ge_atTop 1).mono fun h hh ↦ ?_)
        have hh0 : (h : ℝ) ≠ 0 := (Nat.cast_pos.mpr hh).ne'
        field_simp
      simpa using h1.mul h2
    have hev_lt := htend_seq.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hev_lt
    refine Filter.liminf_le_of_frequently_le ?_ hbdd_below
    rw [Filter.Frequently]
    intro hnot
    rw [krBanachFilter_def, Filter.eventually_inf_principal, Filter.eventually_comap,
      Filter.eventually_atTop] at hnot
    obtain ⟨B, hB⟩ := hnot
    let h : ℕ := max (max H₀ B) 1
    obtain ⟨M, hM, hMeq⟩ := exists_ncard_eq_minPosNatIntervalCount A (h + 1)
    have hnot_pair := hB h (by omega) (M, M + h) (Nat.add_sub_cancel_left M h) hM
    apply hnot_pair
    have hIcc : A ∩ Set.Icc M (M + h) = A ∩ Set.Ico M (M + (h + 1)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, by omega⟩, fun ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, by omega⟩⟩
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [krBanachRatio_def, hIcc, hMeq]
    dsimp only
    rw [show ((M + h : ℕ) : ℝ) - (M : ℝ) = (h : ℝ) by push_cast; ring]
    have hprod_eq : (minPosNatIntervalCount A (h + 1) : ℝ) / (h : ℝ) =
        ((minPosNatIntervalCount A (h + 1) : ℝ) / ((h + 1 : ℕ) : ℝ)) *
          (((h : ℝ) + 1) / (h : ℝ)) := by
      push_cast
      field_simp [hhpos.ne']
    rw [hprod_eq]
    exact (hH₀ h (by omega)).le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_gt := (tendsto_minPosNatIntervalCount_div A).eventually
      (lt_mem_nhds (sub_lt_self (lowerBanachDensityNat A) hε))
    obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hev_gt
    have hev_kr : ∀ᶠ p : ℕ × ℕ in krBanachFilter,
        lowerBanachDensityNat A - ε ≤ krBanachRatio A p := by
      rw [krBanachFilter_def, Filter.eventually_inf_principal]
      refine ((Filter.eventually_ge_atTop (max H₀ 1)).comap
        (fun p : ℕ × ℕ ↦ p.2 - p.1)).mono fun p hp hp1 ↦ ?_
      obtain ⟨M, N⟩ := p
      dsimp only at hp hp1
      obtain ⟨h, rfl⟩ : ∃ h : ℕ, N = M + h := ⟨N - M, by omega⟩
      rw [Nat.add_sub_cancel_left] at hp
      have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub_set : A ∩ Set.Ico M (M + h) ⊆ A ∩ Set.Icc M (M + h) :=
        fun x ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, by omega⟩
      have hmin_le : minPosNatIntervalCount A h ≤ (A ∩ Set.Icc M (M + h)).ncard :=
        (minPosNatIntervalCount_le_ncard hp1 h).trans
          (Set.ncard_le_ncard hsub_set ((Set.finite_Icc _ _).subset Set.inter_subset_right))
      rw [krBanachRatio_def]
      dsimp only
      rw [show ((M + h : ℕ) : ℝ) - (M : ℝ) = (h : ℝ) by push_cast; ring]
      exact (hH₀ h (le_of_max_le_left hp)).le.trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmin_le) hhpos.le)
    have hle := Filter.le_liminf_of_le hcobdd hev_kr
    linarith

/-- If `A : Set ℕ` has uniform interval density `c` across all windows `[M, M + H)` with `M ≥ 1`,
then `lowerBanachDensityNat A = c` and `Dynamics.upperBanachDensityNat A = c`. -/
theorem banach_densities_of_uniform_density {A : Set ℕ} {c : ℝ}
    (hunif : ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ M H : ℕ, 1 ≤ M → H₀ ≤ H →
      |((A ∩ Set.Ico M (M + H)).ncard : ℝ) - c * (H : ℝ)| ≤ ε * (H : ℝ)) :
    lowerBanachDensityNat A = c ∧ Dynamics.upperBanachDensityNat A = c := by
  have htend_min : Filter.Tendsto (fun H : ℕ ↦ (minPosNatIntervalCount A H : ℝ) / (H : ℝ))
      Filter.atTop (𝓝 c) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨H₀, hH₀⟩ := hunif (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop (max H₀ 1)] with H hH
    obtain ⟨M, hM, heq⟩ := exists_ncard_eq_minPosNatIntervalCount A H
    have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hH)
    have hb := hH₀ M H hM (le_of_max_le_left hH)
    rw [heq] at hb
    rw [Real.dist_eq, show (minPosNatIntervalCount A H : ℝ) / (H : ℝ) - c =
        ((minPosNatIntervalCount A H : ℝ) - c * (H : ℝ)) / (H : ℝ) by field_simp,
      abs_div, abs_of_pos hHpos, div_lt_iff₀ hHpos]
    have hlt : (ε / 2) * (H : ℝ) < ε * (H : ℝ) :=
      mul_lt_mul_of_pos_right (half_lt_self hε) hHpos
    linarith
  have htend_max : Filter.Tendsto (fun H : ℕ ↦ (Dynamics.posMaxNatIntervalCount A H : ℝ) / (H : ℝ))
      Filter.atTop (𝓝 c) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨H₀, hH₀⟩ := hunif (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop (max H₀ 1)] with H hH
    have hmem : Dynamics.posMaxNatIntervalCount A H ∈
        (fun M : ℕ ↦ Dynamics.natIntervalCount A M H) '' Set.Ici 1 := by
      rw [Dynamics.posMaxNatIntervalCount_def]
      exact Nat.sSup_mem (Set.nonempty_Ici.image _)
        (Dynamics.bddAbove_image_Ici_natIntervalCount A H)
    obtain ⟨M, hM, heq⟩ := hmem
    dsimp only at heq
    rw [Dynamics.natIntervalCount_eq_ncard] at heq
    have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hH)
    have hb := hH₀ M H hM (le_of_max_le_left hH)
    rw [heq] at hb
    rw [Real.dist_eq, show (Dynamics.posMaxNatIntervalCount A H : ℝ) / (H : ℝ) - c =
        ((Dynamics.posMaxNatIntervalCount A H : ℝ) - c * (H : ℝ)) / (H : ℝ) by field_simp,
      abs_div, abs_of_pos hHpos, div_lt_iff₀ hHpos]
    have hlt : (ε / 2) * (H : ℝ) < ε * (H : ℝ) :=
      mul_lt_mul_of_pos_right (half_lt_self hε) hHpos
    linarith
  exact ⟨tendsto_nhds_unique (tendsto_minPosNatIntervalCount_div A) htend_min,
    tendsto_nhds_unique (Dynamics.tendsto_posMaxNatIntervalCount_div A) htend_max⟩

end LowerBanachDensityBridges

/-! ### 2. Irrational Rotation Discrepancy -/

section IrrationalRotationDiscrepancy

private noncomputable def fractArcIndicator (a b y : ℝ) : ℝ := by
  classical
  exact if Int.fract y ∈ Set.Ico a b then 1 else 0

private lemma fractArcIndicator_nonneg (a b y : ℝ) : 0 ≤ fractArcIndicator a b y := by
  dsimp only [fractArcIndicator]
  split_ifs <;> norm_num

private lemma fractArcIndicator_le_one (a b y : ℝ) : fractArcIndicator a b y ≤ 1 := by
  dsimp only [fractArcIndicator]
  split_ifs <;> norm_num

private lemma fractArcIndicator_add_int (a b y : ℝ) (n : ℤ) :
    fractArcIndicator a b (y + (n : ℝ)) = fractArcIndicator a b y := by
  dsimp only [fractArcIndicator]
  rw [Int.fract_add_intCast]

private lemma floor_sub_eq_ite {y a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ⌊y - a⌋ = ⌊y⌋ - (if a ≤ Int.fract y then 0 else 1) := by
  classical
  have h1 := Int.fract_nonneg y
  have h2 := Int.fract_lt_one y
  have heq := Int.floor_add_fract y
  rw [Int.floor_eq_iff]
  split_ifs with h <;> push_cast <;> constructor <;> linarith

private lemma fractArcIndicator_eq_floor_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (y : ℝ) :
    fractArcIndicator a b y = ((⌊y - a⌋ - ⌊y - b⌋ : ℤ) : ℝ) := by
  classical
  rw [floor_sub_eq_ite ha (hab.trans hb), floor_sub_eq_ite (ha.trans hab) hb]
  dsimp only [fractArcIndicator]
  simp only [Set.mem_Ico]
  by_cases h1 : a ≤ Int.fract y <;> by_cases h2 : b ≤ Int.fract y
  · rw [ite_eq_right (fun h ↦ absurd h.2 (not_lt.mpr h2)), ite_eq_left h1, ite_eq_left h2]
    simp
  · rw [ite_eq_left ⟨h1, lt_of_not_ge h2⟩, ite_eq_left h1, ite_eq_right h2]
    simp
  · exact absurd (hab.trans h2) h1
  · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, ite_eq_right h2]
    simp

private noncomputable def floorApSum (K : ℕ) (s u : ℝ) : ℤ :=
  ∑ i ∈ Finset.range K, ⌊u + (i : ℝ) * s⌋

private lemma floorApSum_mono (K : ℕ) (s : ℝ) {u v : ℝ} (h : u ≤ v) :
    floorApSum K s u ≤ floorApSum K s v :=
  Finset.sum_le_sum fun _ _ ↦ Int.floor_mono (by linarith)

private lemma floorApSum_add_one (K : ℕ) (s u : ℝ) :
    floorApSum K s (u + 1) = floorApSum K s u + (K : ℤ) := by
  dsimp only [floorApSum]
  rw [show (K : ℤ) = ∑ _i ∈ Finset.range K, (1 : ℤ) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show u + 1 + (i : ℝ) * s = (u + (i : ℝ) * s) + 1 by ring, Int.floor_add_one]

private lemma floorApSum_step {K : ℕ} {s : ℝ} (hK : (K : ℝ) * s ≤ 1) (u : ℝ) :
    floorApSum K s (u + s) ≤ floorApSum K s u + 1 := by
  have hdiff : floorApSum K s (u + s) - floorApSum K s u = ⌊u + (K : ℝ) * s⌋ - ⌊u⌋ := by
    have htel := Finset.sum_range_sub (fun i : ℕ ↦ ⌊u + (i : ℝ) * s⌋) K
    simp only [Nat.cast_zero, zero_mul, add_zero] at htel
    rw [← htel]
    dsimp only [floorApSum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    rw [show u + s + (i : ℝ) * s = u + ((i : ℝ) + 1) * s by ring]
  have hle : ⌊u + (K : ℝ) * s⌋ ≤ ⌊u⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith)
  linarith

private lemma floorApSum_add_nsmul {K : ℕ} {s : ℝ} (hK : (K : ℝ) * s ≤ 1) (u : ℝ) (m : ℕ) :
    floorApSum K s (u + (m : ℝ) * s) ≤ floorApSum K s u + (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hst := floorApSum_step hK (u + (m : ℝ) * s)
    rw [show u + (m : ℝ) * s + s = u + ((m + 1 : ℕ) : ℝ) * s by push_cast; ring] at hst
    push_cast at hst ⊢
    linarith

private lemma floorApSum_sub_le {K : ℕ} {s : ℝ} (hs : 0 < s) (hK : (K : ℝ) * s ≤ 1) {u v : ℝ}
    (h : v ≤ u) :
    ((floorApSum K s u - floorApSum K s v : ℤ) : ℝ) ≤ (u - v) / s + 1 := by
  let m : ℕ := ⌈(u - v) / s⌉₊
  have h0 : 0 ≤ (u - v) / s := div_nonneg (by linarith) hs.le
  have h1 : (u - v) / s ≤ (m : ℝ) := Nat.le_ceil _
  have h2 : (m : ℝ) < (u - v) / s + 1 := Nat.ceil_lt_add_one h0
  have h3 : u ≤ v + (m : ℝ) * s := by
    rw [div_le_iff₀ hs] at h1
    linarith
  have h4 := (floorApSum_mono K s h3).trans (floorApSum_add_nsmul hK v m)
  have h5 : (floorApSum K s u : ℝ) ≤ (floorApSum K s v : ℝ) + (m : ℝ) := by exact_mod_cast h4
  push_cast
  linarith

private lemma floorApSum_sub_ge {K : ℕ} {s : ℝ} (hs : 0 < s) (hK : (K : ℝ) * s ≤ 1)
    (hK' : 1 < ((K : ℝ) + 1) * s) {u v : ℝ} (h1 : u ≤ v + 1) :
    (u - v) / s - 2 ≤ ((floorApSum K s u - floorApSum K s v : ℤ) : ℝ) := by
  have h2 := floorApSum_sub_le hs hK h1
  rw [floorApSum_add_one] at h2
  push_cast at h2 ⊢
  have h3 : 1 / s < (K : ℝ) + 1 := by
    rw [div_lt_iff₀ hs]
    linarith
  have heq : (v + 1 - u) / s = 1 / s - (u - v) / s := by ring
  rw [heq] at h2
  linarith

private lemma count_ap_fract_pos {K : ℕ} {s : ℝ} (hs : 0 < s) (hK : (K : ℝ) * s ≤ 1)
    (hK' : 1 < ((K : ℝ) + 1) * s) (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∑ i ∈ Finset.range K, fractArcIndicator a b (x + (i : ℝ) * s) - (b - a) * (K : ℝ)| ≤ 2 := by
  have heq : ∑ i ∈ Finset.range K, fractArcIndicator a b (x + (i : ℝ) * s) =
      ((floorApSum K s (x - a) - floorApSum K s (x - b) : ℤ) : ℝ) := by
    simp only [floorApSum, fractArcIndicator_eq_floor_sub ha hab hb]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show x + (i : ℝ) * s - a = x - a + (i : ℝ) * s by ring,
      show x + (i : ℝ) * s - b = x - b + (i : ℝ) * s by ring]
  rw [heq]
  have hup := floorApSum_sub_le hs hK (show x - b ≤ x - a by linarith)
  have hlo := floorApSum_sub_ge hs hK hK' (u := x - a) (v := x - b) (by linarith)
  rw [show x - a - (x - b) = b - a by ring] at hup hlo
  have h3 : (b - a) * (K : ℝ) ≤ (b - a) / s := by
    rw [le_div_iff₀ hs]
    nlinarith
  have h4 : (b - a) / s ≤ (b - a) * (K : ℝ) + 1 := by
    rw [div_le_iff₀ hs]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

private lemma count_ap_fract {K : ℕ} {s : ℝ} (hs : s ≠ 0) (hK : (K : ℝ) * |s| ≤ 1)
    (hK' : 1 < ((K : ℝ) + 1) * |s|) (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∑ i ∈ Finset.range K, fractArcIndicator a b (x + (i : ℝ) * s) - (b - a) * (K : ℝ)| ≤ 2 := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · rw [abs_of_neg hneg] at hK hK'
    have h := count_ap_fract_pos (neg_pos.mpr hneg) hK hK' (x + ((K : ℝ) - 1) * s) ha hab hb
    have heq : ∑ i ∈ Finset.range K, fractArcIndicator a b (x + ((K : ℝ) - 1) * s + (i : ℝ) * -s) =
        ∑ i ∈ Finset.range K, fractArcIndicator a b (x + (i : ℝ) * s) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have he1 : K - 1 - j + j + 1 = K := by omega
      have he2 : ((K - 1 - j : ℕ) : ℝ) + (j : ℝ) + 1 = (K : ℝ) := by exact_mod_cast he1
      congr 1
      have hcast : ((K - 1 - j : ℕ) : ℝ) = (K : ℝ) - 1 - (j : ℝ) := by linarith
      rw [hcast]
      ring
    rwa [heq] at h
  · rw [abs_of_pos hpos] at hK hK'
    exact count_ap_fract_pos hpos hK hK' x ha hab hb

private def windowRealSum (f : ℕ → ℝ) (M H : ℕ) : ℝ :=
  ∑ n ∈ Finset.range H, f (M + n)

private lemma windowRealSum_add (f : ℕ → ℝ) (M H₁ H₂ : ℕ) :
    windowRealSum f M (H₁ + H₂) = windowRealSum f M H₁ + windowRealSum f (M + H₁) H₂ := by
  simp only [windowRealSum, Finset.sum_range_add, add_assoc]

private lemma windowRealSum_bounds {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n ∧ f n ≤ 1) (M H : ℕ) :
    0 ≤ windowRealSum f M H ∧ windowRealSum f M H ≤ (H : ℝ) := by
  refine ⟨Finset.sum_nonneg fun n _ ↦ (hf (M + n)).1, ?_⟩
  have hle := Finset.sum_le_sum fun n (_ : n ∈ Finset.range H) ↦ (hf (M + n)).2
  simpa [windowRealSum] using hle

private lemma windowRealSum_blocks {f : ℕ → ℝ} {c e : ℝ} {L m₀ : ℕ}
    (hblock : ∀ m : ℕ, m₀ ≤ m → |windowRealSum f m L - c * (L : ℝ)| ≤ e * (L : ℝ)) (k : ℕ) :
    ∀ m : ℕ, m₀ ≤ m →
      |windowRealSum f m (k * L) - c * ((k : ℝ) * (L : ℝ))| ≤ (k : ℝ) * (e * (L : ℝ)) := by
  induction k with
  | zero => intro _ _; simp [windowRealSum]
  | succ k ih =>
    intro m hm
    rw [show (k + 1) * L = k * L + L by ring, windowRealSum_add]
    have h1 := ih m hm
    have h2 := hblock (m + k * L) (by omega)
    rw [show windowRealSum f m (k * L) + windowRealSum f (m + k * L) L -
        c * (((k + 1 : ℕ) : ℝ) * (L : ℝ)) =
        (windowRealSum f m (k * L) - c * ((k : ℝ) * (L : ℝ))) +
          (windowRealSum f (m + k * L) L - c * (L : ℝ)) by push_cast; ring]
    calc |(windowRealSum f m (k * L) - c * ((k : ℝ) * (L : ℝ))) +
            (windowRealSum f (m + k * L) L - c * (L : ℝ))|
        ≤ |windowRealSum f m (k * L) - c * ((k : ℝ) * (L : ℝ))| +
            |windowRealSum f (m + k * L) L - c * (L : ℝ)| := abs_add_le _ _
      _ ≤ (k : ℝ) * (e * (L : ℝ)) + e * (L : ℝ) := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * (e * (L : ℝ)) := by push_cast; ring

private lemma windowRealSum_long_window {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n ∧ f n ≤ 1) {c e : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he : 0 ≤ e) {L m₀ : ℕ} (hL : 0 < L)
    (hblock : ∀ m : ℕ, m₀ ≤ m → |windowRealSum f m L - c * (L : ℝ)| ≤ e * (L : ℝ))
    (M H : ℕ) (hH : m₀ ≤ H) :
    |windowRealSum f M H - c * (H : ℝ)| ≤ e * (H : ℝ) + (L : ℝ) + (m₀ : ℝ) := by
  obtain ⟨H', rfl⟩ : ∃ H' : ℕ, H = m₀ + H' := ⟨H - m₀, by omega⟩
  have hdm := Nat.div_add_mod H' L
  let k : ℕ := H' / L
  let r : ℕ := H' % L
  have hr : r < L := Nat.mod_lt H' hL
  rw [← hdm, windowRealSum_add, windowRealSum_add]
  have h1 := windowRealSum_bounds hf M m₀
  have h3 := windowRealSum_bounds hf (M + m₀ + L * k) r
  have h2 := windowRealSum_blocks hblock k (M + m₀) (by omega)
  rw [show k * L = L * k by ring] at h2
  have hrL : (r : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hr.le
  have hkL : ((L * k : ℕ) : ℝ) ≤ ((m₀ + (L * k + r) : ℕ) : ℝ) := by
    exact_mod_cast (show L * k ≤ m₀ + (L * k + r) by omega)
  have hkL' : (k : ℝ) * (e * (L : ℝ)) = e * ((L * k : ℕ) : ℝ) := by push_cast; ring
  rw [hkL'] at h2
  have h4 : e * ((L * k : ℕ) : ℝ) ≤ e * ((m₀ + (L * k + r) : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hkL he
  have hab := abs_le.mp h2
  have hcm0 : c * (m₀ : ℝ) ≤ (m₀ : ℝ) := by nlinarith [(Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)]
  have hcr : c * (r : ℝ) ≤ (r : ℝ) := by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hcm0' : 0 ≤ c * (m₀ : ℝ) := by positivity
  have hcr' : 0 ≤ c * (r : ℝ) := by positivity
  rw [abs_le]
  push_cast at hab h1 h3 h4 ⊢
  constructor <;> nlinarith

private lemma sum_range_mul_residue (g : ℕ → ℝ) (q K : ℕ) :
    ∑ j ∈ Finset.range (q * K), g j =
      ∑ r ∈ Finset.range q, ∑ i ∈ Finset.range K, g (r + i * q) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show q * (K + 1) = q * K + q by ring, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_comm (q * K) r, mul_comm q K]

private lemma rot_superblock {α : ℝ} {q : ℕ} {p : ℤ} {s : ℝ} (hs : s = (q : ℝ) * α - (p : ℝ))
    (hs0 : s ≠ 0) {K : ℕ} (hK : (K : ℝ) * |s| ≤ 1) (hK' : 1 < ((K : ℝ) + 1) * |s|) (γ : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∑ j ∈ Finset.range (q * K), fractArcIndicator a b ((j : ℝ) * α + γ) -
      (b - a) * ((q : ℝ) * (K : ℝ))| ≤ 2 * (q : ℝ) := by
  rw [sum_range_mul_residue]
  have hinner : ∀ r ∈ Finset.range q,
      ∑ i ∈ Finset.range K, fractArcIndicator a b (((r + i * q : ℕ) : ℝ) * α + γ) =
        ∑ i ∈ Finset.range K, fractArcIndicator a b (((r : ℝ) * α + γ) + (i : ℝ) * s) := by
    intro r _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← fractArcIndicator_add_int a b ((r : ℝ) * α + γ + (i : ℝ) * s) ((i : ℤ) * p)]
    congr 1
    rw [hs]
    push_cast
    ring
  rw [Finset.sum_congr rfl hinner]
  have heq : (b - a) * ((q : ℝ) * (K : ℝ)) = ∑ _r ∈ Finset.range q, (b - a) * (K : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [heq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r ∈ Finset.range q,
        |∑ i ∈ Finset.range K, fractArcIndicator a b (((r : ℝ) * α + γ) + (i : ℝ) * s) -
          (b - a) * (K : ℝ)|
      ≤ ∑ _r ∈ Finset.range q, (2 : ℝ) :=
        Finset.sum_le_sum fun r _ ↦ count_ap_fract hs0 hK hK' ((r : ℝ) * α + γ) ha hab hb
    _ = 2 * (q : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma rot_uniform_sum {α : ℝ} (hα : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ γ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |∑ j ∈ Finset.range L, fractArcIndicator a b ((j : ℝ) * α + γ) - (b - a) * (L : ℝ)| ≤
        ε * (L : ℝ) := by
  let n : ℕ := ⌈4 / ε⌉₊ + 1
  have hn0 : 0 < n := by omega
  have hn4 : 4 / ε < (n : ℝ) := by
    dsimp only [n]
    push_cast
    linarith [Nat.le_ceil (4 / ε)]
  obtain ⟨q, hq, -, hqs⟩ := Real.exists_nat_abs_mul_sub_round_le α hn0
  let s : ℝ := (q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)
  have hs0 : s ≠ 0 := by
    intro h
    exact (hα.natCast_mul hq.ne').ne_int (round ((q : ℝ) * α)) (by dsimp only [s] at h; linarith)
  have hsabs : 0 < |s| := abs_pos.mpr hs0
  let K : ℕ := ⌊1 / |s|⌋₊
  have hK1 : (K : ℝ) ≤ 1 / |s| := Nat.floor_le (by positivity)
  have hK2 : 1 / |s| < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK : (K : ℝ) * |s| ≤ 1 := (le_div_iff₀ hsabs).mp hK1
  have hK' : 1 < ((K : ℝ) + 1) * |s| := (div_lt_iff₀ hsabs).mp hK2
  have hKn : (n : ℝ) + 1 ≤ 1 / |s| := by
    rw [le_div_iff₀ hsabs]
    rw [le_div_iff₀ (by positivity)] at hqs
    dsimp only [s]
    linarith
  have hKn' : (n : ℝ) ≤ (K : ℝ) := by
    have hfl : n + 1 ≤ ⌊1 / |s|⌋₊ + 1 := by
      have hle := Nat.le_floor (show ((n + 1 : ℕ) : ℝ) ≤ 1 / |s| by push_cast; exact hKn)
      omega
    have hnk : n ≤ K := by dsimp only [K]; omega
    exact_mod_cast hnk
  have hεK : 4 ≤ ε * (K : ℝ) := by
    have hlt := (div_lt_iff₀ hε).mp hn4
    nlinarith
  have hKpos : 0 < K := by
    have hKposR : (0 : ℝ) < (K : ℝ) := by nlinarith
    exact_mod_cast hKposR
  let Lb : ℕ := q * K
  have hLb0 : 0 < Lb := Nat.mul_pos hq hKpos
  refine ⟨⌈2 * (Lb : ℝ) / ε⌉₊, fun L hL γ a b ha hab hb ↦ ?_⟩
  let f : ℕ → ℝ := fun j ↦ fractArcIndicator a b ((j : ℝ) * α + γ)
  have hf01 : ∀ j : ℕ, 0 ≤ f j ∧ f j ≤ 1 :=
    fun j ↦ ⟨fractArcIndicator_nonneg a b _, fractArcIndicator_le_one a b _⟩
  have hblock : ∀ m : ℕ, 0 ≤ m →
      |windowRealSum f m Lb - (b - a) * (Lb : ℝ)| ≤ (ε / 2) * (Lb : ℝ) := by
    intro m _
    have hsb := rot_superblock (α := α) (q := q) (p := round ((q : ℝ) * α)) rfl hs0 hK hK'
      (γ + (m : ℝ) * α) ha hab hb
    have heq : windowRealSum f m Lb =
        ∑ j ∈ Finset.range (q * K), fractArcIndicator a b ((j : ℝ) * α + (γ + (m : ℝ) * α)) := by
      dsimp only [windowRealSum, f, Lb]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring_nf
    rw [heq]
    dsimp only [Lb]
    push_cast
    refine hsb.trans ?_
    have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    nlinarith
  have hw := windowRealSum_long_window hf01 (sub_nonneg.mpr hab) (by linarith) (by positivity)
    hLb0 hblock 0 L (Nat.zero_le L)
  have heq : ∑ j ∈ Finset.range L, fractArcIndicator a b ((j : ℝ) * α + γ) =
      windowRealSum f 0 L := by
    simp [windowRealSum, f]
  rw [heq]
  refine hw.trans ?_
  have hL' : 2 * (Lb : ℝ) / ε ≤ (L : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hL)
  rw [div_le_iff₀ hε] at hL'
  push_cast at hw
  linarith

private lemma ncard_Iio_fract_eq_sum_fractArcIndicator (α γ a b : ℝ) (L : ℕ) :
    (((Set.Iio L ∩ {j : ℕ | Int.fract ((j : ℝ) * α + γ) ∈ Set.Ico a b}).ncard : ℕ) : ℝ) =
      ∑ j ∈ Finset.range L, fractArcIndicator a b ((j : ℝ) * α + γ) := by
  classical
  have hset : Set.Iio L ∩ {j : ℕ | Int.fract ((j : ℝ) * α + γ) ∈ Set.Ico a b} =
      (((Finset.range L).filter
        (fun j : ℕ ↦ Int.fract ((j : ℝ) * α + γ) ∈ Set.Ico a b) : Finset ℕ) : Set ℕ) := by
    ext j
    simp
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  rfl

/-- **Uniform equidistribution of an irrational rotation**: for irrational `α : ℝ` and `ε > 0`,
there exists `L₀ : ℕ` such that for every `L ≥ L₀`, every phase `γ : ℝ`, and all `0 ≤ a ≤ b ≤ 1`,
`#{0 ≤ j < L | {j α + γ} ∈ [a, b)}` differs from `(b - a) L` by at most `ε L`. -/
theorem rot_uniform {α : ℝ} (hα : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ γ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |(((Set.Iio L ∩ {j : ℕ | Int.fract ((j : ℝ) * α + γ) ∈ Set.Ico a b}).ncard : ℕ) : ℝ) -
        (b - a) * (L : ℝ)| ≤ ε * (L : ℝ) := by
  obtain ⟨L₀, hL₀⟩ := rot_uniform_sum hα hε
  refine ⟨L₀, fun L hL γ a b ha hab hb ↦ ?_⟩
  rw [ncard_Iio_fract_eq_sum_fractArcIndicator]
  exact hL₀ L hL γ a b ha hab hb

/-- Uniform rotation discrepancy
`D_L = \sup_{γ ∈ ℝ} \sup_{0 ≤ a ≤ b ≤ 1} (1 / L) |#{0 ≤ j < L | {j α + γ} ∈ [a, b)} - (b - a) L|`
at window length `L`. -/
noncomputable def rotDiscrepancy (α : ℝ) (L : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ γ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    d = |(((Set.Iio L ∩ {j : ℕ | Int.fract ((j : ℝ) * α + γ) ∈ Set.Ico a b}).ncard : ℕ) : ℝ) -
      (b - a) * (L : ℝ)| / (L : ℝ)}

lemma rotDiscrepancy_def (α : ℝ) (L : ℕ) :
    rotDiscrepancy α L =
      sSup {d : ℝ | ∃ γ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
        d = |(((Set.Iio L ∩ {j : ℕ | Int.fract ((j : ℝ) * α + γ) ∈ Set.Ico a b}).ncard : ℕ) : ℝ) -
          (b - a) * (L : ℝ)| / (L : ℝ)} :=
  rfl

/-- **Vanishing of irrational rotation discrepancy**: for every irrational `α : ℝ`,
`rotDiscrepancy α L → 0` as `L → ∞`. -/
theorem lem_rot {α : ℝ} (hα : Irrational α) :
    Filter.Tendsto (rotDiscrepancy α) Filter.atTop (𝓝 0) := by
  let S : ℕ → Set ℝ := fun L ↦ {d : ℝ | ∃ γ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    d = |(((Set.Iio L ∩ {j : ℕ | Int.fract ((j : ℝ) * α + γ) ∈ Set.Ico a b}).ncard : ℕ) : ℝ) -
      (b - a) * (L : ℝ)| / (L : ℝ)}
  have hne : ∀ L : ℕ, (S L).Nonempty := fun L ↦ ⟨_, 0, 0, 0, le_rfl, le_rfl, zero_le_one, rfl⟩
  have hbdd : ∀ L : ℕ, BddAbove (S L) := fun L ↦ by
    refine ⟨1, ?_⟩
    rintro _ ⟨γ, a, b, ha, hab, hb, rfl⟩
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · simp
    · have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
      rw [ncard_Iio_fract_eq_sum_fractArcIndicator, div_le_one hLposR, abs_le]
      have h0 : 0 ≤ ∑ j ∈ Finset.range L, fractArcIndicator a b ((j : ℝ) * α + γ) :=
        Finset.sum_nonneg fun j _ ↦ fractArcIndicator_nonneg a b _
      have h1 : ∑ j ∈ Finset.range L, fractArcIndicator a b ((j : ℝ) * α + γ) ≤ (L : ℝ) := by
        have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.range L) ↦
          fractArcIndicator_le_one a b ((j : ℝ) * α + γ)
        simpa using hle
      constructor <;> nlinarith
  have hnn : ∀ L : ℕ, 0 ≤ rotDiscrepancy α L := fun L ↦ by
    rw [rotDiscrepancy_def]
    let d0 : ℝ :=
      |(((Set.Iio L ∩ {j : ℕ | Int.fract ((j : ℝ) * α + 0) ∈ Set.Ico 0 0}).ncard : ℕ) : ℝ) -
        ((0 : ℝ) - 0) * (L : ℝ)| / (L : ℝ)
    have hd0 : d0 ∈ S L := ⟨0, 0, 0, le_rfl, le_rfl, zero_le_one, rfl⟩
    have hd0_nn : 0 ≤ d0 := by dsimp only [d0]; positivity
    exact hd0_nn.trans (le_csSup (hbdd L) hd0)
  have hkey : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop, rotDiscrepancy α L ≤ ε := by
    intro ε hε
    obtain ⟨L₀, hL₀⟩ := rot_uniform hα hε
    filter_upwards [Filter.eventually_ge_atTop (max L₀ 1)] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hL)
    rw [rotDiscrepancy_def]
    refine csSup_le (hne L) ?_
    rintro _ ⟨γ, a, b, ha, hab, hb, rfl⟩
    rw [div_le_iff₀ hLpos]
    exact hL₀ L (le_of_max_le_left hL) γ a b ha hab hb
  rw [tendsto_order]
  refine ⟨fun x hx ↦ Filter.Eventually.of_forall fun L ↦ lt_of_lt_of_le hx (hnn L), fun x hx ↦ ?_⟩
  filter_upwards [hkey (x / 2) (half_pos hx)] with L hL
  linarith

end IrrationalRotationDiscrepancy

/-! ### 3. Phase Construction and Uniform / Banach Densities of `E` and `A'` -/

section PhaseSetConstruction

/-- Logarithmic-drift rotation phase `φ(n) = n α - κ log n`. -/
noncomputable def krPhase (α κ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * α - κ * Real.log (n : ℝ)

lemma krPhase_def (α κ : ℝ) (n : ℕ) :
    krPhase α κ n = (n : ℝ) * α - κ * Real.log (n : ℝ) :=
  rfl

/-- Positive-integer subset `E = {n ∈ ℕ_{≥ 1} | {φ(n)} ∈ [0, 1 / 2 - 2 δ)}`. -/
def krSetE (α κ δ : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ Int.fract (krPhase α κ n) ∈ Set.Ico 0 (1 / 2 - 2 * δ)}

lemma krSetE_def (α κ δ : ℝ) :
    krSetE α κ δ = {n : ℕ | 1 ≤ n ∧ Int.fract (krPhase α κ n) ∈ Set.Ico 0 (1 / 2 - 2 * δ)} :=
  rfl

@[simp, grind =]
lemma mem_krSetE_iff {α κ δ : ℝ} {n : ℕ} :
    n ∈ krSetE α κ δ ↔ 1 ≤ n ∧ Int.fract (krPhase α κ n) ∈ Set.Ico 0 (1 / 2 - 2 * δ) :=
  Iff.rfl

/-- Positive-integer subset `A' = (2ℕ - 1) ∪ 2E`. -/
def krSetA (α κ δ : ℝ) : Set ℕ :=
  {n : ℕ | Odd n} ∪ {n : ℕ | ∃ m ∈ krSetE α κ δ, n = 2 * m}

lemma krSetA_def (α κ δ : ℝ) :
    krSetA α κ δ = {n : ℕ | Odd n} ∪ {n : ℕ | ∃ m ∈ krSetE α κ δ, n = 2 * m} :=
  rfl

@[simp, grind =]
lemma mem_krSetA_iff {α κ δ : ℝ} {n : ℕ} :
    n ∈ krSetA α κ δ ↔ Odd n ∨ ∃ m ∈ krSetE α κ δ, n = 2 * m :=
  Iff.rfl

/-- Every element of `krSetE α κ δ` belongs to `posNatSet`. -/
theorem krSetE_subset_posNatSet (α κ δ : ℝ) : krSetE α κ δ ⊆ posNatSet :=
  fun _ hn ↦ mem_posNatSet_iff.mpr (mem_krSetE_iff.mp hn).1

/-- Every element of `krSetA α κ δ` belongs to `posNatSet`. -/
theorem krSetA_subset_posNatSet (α κ δ : ℝ) : krSetA α κ δ ⊆ posNatSet := by
  rintro n (⟨k, rfl⟩ | ⟨m, hm, rfl⟩)
  · exact mem_posNatSet_iff.mpr (by omega)
  · have hm1 := (mem_krSetE_iff.mp hm).1
    exact mem_posNatSet_iff.mpr (by omega)

private noncomputable def setNatIndicator (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then 1 else 0

private lemma setNatIndicator_bounds (A : Set ℕ) (n : ℕ) :
    0 ≤ setNatIndicator A n ∧ setNatIndicator A n ≤ 1 := by
  dsimp only [setNatIndicator]
  split_ifs <;> norm_num

private lemma ncard_Ico_eq_windowRealSum (A : Set ℕ) (M H : ℕ) :
    ((A ∩ Set.Ico M (M + H)).ncard : ℝ) = windowRealSum (setNatIndicator A) M H := by
  classical
  have hset : A ∩ Set.Ico M (M + H) =
      (((Finset.Ico M (M + H)).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
    ext n
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_Ico_eq_sum_range,
    show M + H - M = H by omega]
  push_cast
  rfl

private lemma fract_add_eq_of_mem_Ico {w e : ℝ} (h0 : 0 ≤ Int.fract w + e)
    (h1 : Int.fract w + e < 1) :
    Int.fract (w + e) = Int.fract w + e :=
  Int.fract_eq_iff.mpr ⟨h0, h1, ⌊w⌋, by rw [← Int.self_sub_fract]; ring⟩

private lemma fract_sub_sandwich {y η e c : ℝ} (hη0 : 0 ≤ η) (hηe : η < e) (hce : c + e ≤ 1) :
    (Int.fract y ∈ Set.Ico e c → Int.fract (y - η) ∈ Set.Ico 0 c) ∧
      (Int.fract (y - η) ∈ Set.Ico 0 c → Int.fract y ∈ Set.Ico 0 (c + e)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hlt1 := Int.fract_lt_one y
    rw [sub_eq_add_neg, fract_add_eq_of_mem_Ico (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hy : y = (y - η) + η := by ring
    rw [hy, fract_add_eq_of_mem_Ico (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith⟩

private lemma ite_le_ite_of_imp {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then (1 : ℝ) else 0) ≤ if Q then 1 else 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left (h hP)]
  · rw [ite_eq_right hP]
    split_ifs <;> norm_num

private lemma windowRealSum_krSetE_uniform {α κ δ : ℝ} (hα : Irrational α) (hκ : 0 < κ)
    (hδ : 0 < δ) (hδ' : δ < 1 / 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ M H : ℕ, H₀ ≤ H →
      |windowRealSum (setNatIndicator (krSetE α κ δ)) M H - (1 / 2 - 2 * δ) * (H : ℝ)| ≤
        ε * (H : ℝ) := by
  classical
  let c : ℝ := 1 / 2 - 2 * δ
  have hc0 : 0 < c := by dsimp only [c]; linarith
  have hc1 : c < 1 / 2 := by dsimp only [c]; linarith
  let e : ℝ := min ε c / 4
  have he0 : 0 < e := div_pos (lt_min hε hc0) (by norm_num)
  have hec : e ≤ c := by dsimp only [e]; linarith [min_le_right ε c]
  have heε : e ≤ ε / 4 := by dsimp only [e]; linarith [min_le_left ε c]
  have hce : c + e ≤ 1 := by linarith
  obtain ⟨L₀, hL₀⟩ := rot_uniform_sum hα he0
  let L : ℕ := max L₀ 1
  have hL : 0 < L := by dsimp only [L]; omega
  let m₀ : ℕ := ⌈κ * (L : ℝ) / e⌉₊ + 1
  let f : ℕ → ℝ := setNatIndicator (krSetE α κ δ)
  have hblock : ∀ m : ℕ, m₀ ≤ m → |windowRealSum f m L - c * (L : ℝ)| ≤ (2 * e) * (L : ℝ) := by
    intro m hm
    let γ : ℝ := (m : ℝ) * α - κ * Real.log (m : ℝ)
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by dsimp only [m₀] at hm; omega)
    have hmκ : κ * (L : ℝ) < e * (m : ℝ) := by
      have h1 : κ * (L : ℝ) / e < (m : ℝ) := by
        have hceil := Nat.le_ceil (κ * (L : ℝ) / e)
        have h2 : ((⌈κ * (L : ℝ) / e⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        push_cast at h2
        linarith
      rwa [div_lt_iff₀ he0, mul_comm (m : ℝ) e] at h1
    have hpt : ∀ j ∈ Finset.range L, fractArcIndicator e c ((j : ℝ) * α + γ) ≤ f (m + j) ∧
        f (m + j) ≤ fractArcIndicator 0 (c + e) ((j : ℝ) * α + γ) := by
      intro j hj
      have hjL : (j : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hj).le
      let η : ℝ := κ * (Real.log ((m : ℝ) + (j : ℝ)) - Real.log (m : ℝ))
      have hmj : (0 : ℝ) < (m : ℝ) + (j : ℝ) := by positivity
      have hlog : Real.log ((m : ℝ) + (j : ℝ)) - Real.log (m : ℝ) ≤ (j : ℝ) / (m : ℝ) := by
        rw [← Real.log_div hmj.ne' hm0.ne']
        have hsub1 := Real.log_le_sub_one_of_pos (div_pos hmj hm0)
        have he1 : ((m : ℝ) + (j : ℝ)) / (m : ℝ) - 1 = (j : ℝ) / (m : ℝ) := by field_simp; ring
        linarith
      have hη0 : 0 ≤ η :=
        mul_nonneg hκ.le (sub_nonneg.mpr (Real.log_le_log hm0 (by linarith)))
      have hηe : η < e := by
        have h1 : η ≤ κ * ((j : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left hlog hκ.le
        have h2 : κ * ((j : ℝ) / (m : ℝ)) ≤ κ * (L : ℝ) / (m : ℝ) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hjL hκ.le) hm0.le
        have h3 : κ * (L : ℝ) / (m : ℝ) < e := by rw [div_lt_iff₀ hm0]; linarith
        linarith
      have hφ : krPhase α κ (m + j) = ((j : ℝ) * α + γ) - η := by
        rw [krPhase_def]
        dsimp only [γ, η]
        push_cast
        ring
      have hmemE : m + j ∈ krSetE α κ δ ↔ Int.fract (krPhase α κ (m + j)) ∈ Set.Ico 0 c := by
        rw [mem_krSetE_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by dsimp only [m₀] at hm; omega, h⟩⟩
      obtain ⟨s1, s2⟩ := fract_sub_sandwich (y := (j : ℝ) * α + γ) hη0 hηe hce
      rw [hφ] at hmemE
      constructor
      · dsimp only [fractArcIndicator, f, setNatIndicator]
        exact ite_le_ite_of_imp fun h ↦ hmemE.mpr (s1 h)
      · dsimp only [fractArcIndicator, f, setNatIndicator]
        exact ite_le_ite_of_imp fun h ↦ s2 (hmemE.mp h)
    have hlo := hL₀ L (le_max_left L₀ 1) γ e c he0.le hec (by linarith)
    have hhi := hL₀ L (le_max_left L₀ 1) γ 0 (c + e) le_rfl (by linarith) hce
    have hsum1 : ∑ j ∈ Finset.range L, fractArcIndicator e c ((j : ℝ) * α + γ) ≤
        windowRealSum f m L := Finset.sum_le_sum fun j hj ↦ (hpt j hj).1
    have hsum2 : windowRealSum f m L ≤
        ∑ j ∈ Finset.range L, fractArcIndicator 0 (c + e) ((j : ℝ) * α + γ) :=
      Finset.sum_le_sum fun j hj ↦ (hpt j hj).2
    rw [abs_le] at hlo hhi ⊢
    constructor <;> linarith [hlo.1, hlo.2, hhi.1, hhi.2]
  refine ⟨max m₀ ⌈2 * ((L : ℝ) + (m₀ : ℝ)) / ε⌉₊, fun M H hH ↦ ?_⟩
  have hw := windowRealSum_long_window (setNatIndicator_bounds _) hc0.le (by linarith)
    (by positivity : (0 : ℝ) ≤ 2 * e) hL hblock M H (le_of_max_le_left hH)
  have hH2 : 2 * ((L : ℝ) + (m₀ : ℝ)) / ε ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_max_le_right hH))
  rw [div_le_iff₀ hε] at hH2
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have h2e : 2 * e * (H : ℝ) ≤ (ε / 2) * (H : ℝ) := by nlinarith
  linarith

private lemma setNatIndicator_krSetA_odd (α κ δ : ℝ) (k : ℕ) :
    setNatIndicator (krSetA α κ δ) (2 * k + 1) = 1 := by
  dsimp only [setNatIndicator]
  rw [ite_eq_left (mem_krSetA_iff.mpr (Or.inl (odd_two_mul_add_one k)))]

private lemma setNatIndicator_krSetA_even (α κ δ : ℝ) (k : ℕ) :
    setNatIndicator (krSetA α κ δ) (2 * k) = setNatIndicator (krSetE α κ δ) k := by
  classical
  have hiff : 2 * k ∈ krSetA α κ δ ↔ k ∈ krSetE α κ δ := by
    rw [mem_krSetA_iff]
    constructor
    · rintro (⟨r, hr⟩ | ⟨m, hm, hm2⟩)
      · omega
      · have hmk : m = k := by omega
        rwa [← hmk]
    · exact fun hk ↦ Or.inr ⟨k, hk, rfl⟩
  dsimp only [setNatIndicator]
  by_cases hk : k ∈ krSetE α κ δ
  · rw [ite_eq_left hk, ite_eq_left (hiff.mpr hk)]
  · rw [ite_eq_right hk, ite_eq_right (fun h' ↦ hk (hiff.mp h'))]

private lemma windowRealSum_krSetA_even (α κ δ : ℝ) (m L : ℕ) :
    windowRealSum (setNatIndicator (krSetA α κ δ)) (2 * m) (2 * L) =
      (L : ℝ) + windowRealSum (setNatIndicator (krSetE α κ δ)) m L := by
  induction L with
  | zero => simp [windowRealSum]
  | succ L ih =>
    rw [show 2 * (L + 1) = 2 * L + 2 by ring, windowRealSum_add, ih]
    have hs2 : windowRealSum (setNatIndicator (krSetA α κ δ)) (2 * m + 2 * L) 2 =
        setNatIndicator (krSetA α κ δ) (2 * (m + L)) +
          setNatIndicator (krSetA α κ δ) (2 * (m + L) + 1) := by
      simp only [windowRealSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      rw [show 2 * m + 2 * L = 2 * (m + L) by ring]
    have hs1 : windowRealSum (setNatIndicator (krSetE α κ δ)) m (L + 1) =
        windowRealSum (setNatIndicator (krSetE α κ δ)) m L +
          setNatIndicator (krSetE α κ δ) (m + L) := by
      rw [windowRealSum_add]
      simp [windowRealSum]
    rw [hs2, hs1, setNatIndicator_krSetA_even, setNatIndicator_krSetA_odd]
    push_cast
    ring

private lemma windowRealSum_krSetA_any (α κ δ : ℝ) (M L : ℕ) :
    |windowRealSum (setNatIndicator (krSetA α κ δ)) M (2 * L) -
      ((L : ℝ) + windowRealSum (setNatIndicator (krSetE α κ δ)) (M / 2) L)| ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' M
  · rw [show 2 * m / 2 = m by omega, windowRealSum_krSetA_even]
    simp
  · rw [show (2 * m + 1) / 2 = m by omega, ← windowRealSum_krSetA_even]
    have h1 := windowRealSum_add (setNatIndicator (krSetA α κ δ)) (2 * m) 1 (2 * L)
    have h2 := windowRealSum_add (setNatIndicator (krSetA α κ δ)) (2 * m) (2 * L) 1
    rw [show 1 + 2 * L = 2 * L + 1 by ring] at h1
    simp only [windowRealSum, Finset.sum_range_one, add_zero] at h1 h2
    change ∑ n ∈ Finset.range (2 * L + 1), _ =
      setNatIndicator (krSetA α κ δ) (2 * m) +
        windowRealSum (setNatIndicator (krSetA α κ δ)) (2 * m + 1) (2 * L) at h1
    change ∑ n ∈ Finset.range (2 * L + 1), _ =
      windowRealSum (setNatIndicator (krSetA α κ δ)) (2 * m) (2 * L) +
        setNatIndicator (krSetA α κ δ) (2 * m + 2 * L) at h2
    have hb1 := setNatIndicator_bounds (krSetA α κ δ) (2 * m)
    have hb2 := setNatIndicator_bounds (krSetA α κ δ) (2 * m + 2 * L)
    rw [abs_le]
    constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]

/-- **Uniform density `1 / 2 - 2 * δ` of `krSetE α κ δ`**: for irrational `α`, `κ > 0`, and
`0 < δ < 1 / 4`, every sufficiently long discrete window `[M, M + H)` meets `krSetE α κ δ` in
`(1 / 2 - 2 * δ) H + o(H)` elements uniformly in `M`. -/
theorem krSetE_uniform_density {α κ δ : ℝ} (hα : Irrational α) (hκ : 0 < κ) (hδ : 0 < δ)
    (hδ' : δ < 1 / 4) :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ M H : ℕ, H₀ ≤ H →
      |((krSetE α κ δ ∩ Set.Ico M (M + H)).ncard : ℝ) - (1 / 2 - 2 * δ) * (H : ℝ)| ≤
        ε * (H : ℝ) := by
  intro ε hε
  obtain ⟨H₀, hH₀⟩ := windowRealSum_krSetE_uniform hα hκ hδ hδ' hε
  exact ⟨H₀, fun M H hH ↦ by rw [ncard_Ico_eq_windowRealSum]; exact hH₀ M H hH⟩

/-- **Uniform density `3 / 4 - δ` of `krSetA α κ δ`**: for irrational `α`, `κ > 0`, and
`0 < δ < 1 / 4`, every sufficiently long discrete window `[M, M + H)` meets `krSetA α κ δ` in
`(3 / 4 - δ) H + o(H)` elements uniformly in `M`. -/
theorem krSetA_uniform_density {α κ δ : ℝ} (hα : Irrational α) (hκ : 0 < κ) (hδ : 0 < δ)
    (hδ' : δ < 1 / 4) :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ M H : ℕ, H₀ ≤ H →
      |((krSetA α κ δ ∩ Set.Ico M (M + H)).ncard : ℝ) - (3 / 4 - δ) * (H : ℝ)| ≤
        ε * (H : ℝ) := by
  intro ε hε
  obtain ⟨H₀, hH₀⟩ := windowRealSum_krSetE_uniform hα hκ hδ hδ' (ε := ε / 8) (by positivity)
  let L : ℕ := max H₀ (⌈8 / ε⌉₊ + 1)
  have hL8 : 8 ≤ ε * (L : ℝ) := by
    have h1 : 8 / ε ≤ (L : ℝ) := by
      have hceil := Nat.le_ceil (8 / ε)
      have h2 : ((⌈8 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (L : ℝ) :=
        Nat.cast_le.mpr (le_max_right H₀ _)
      push_cast at h2
      linarith
    rw [div_le_iff₀ hε, mul_comm] at h1
    exact h1
  have hblock : ∀ m : ℕ, 0 ≤ m →
      |windowRealSum (setNatIndicator (krSetA α κ δ)) m (2 * L) -
        (3 / 4 - δ) * ((2 * L : ℕ) : ℝ)| ≤ (ε / 8) * ((2 * L : ℕ) : ℝ) := by
    intro m _
    have h1 := windowRealSum_krSetA_any α κ δ m L
    have h2 := hH₀ (m / 2) L (le_max_left H₀ _)
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨⌈4 * ((2 * L : ℕ) : ℝ) / ε⌉₊, fun M H hH ↦ ?_⟩
  rw [ncard_Ico_eq_windowRealSum]
  have hw := windowRealSum_long_window (setNatIndicator_bounds _) (c := 3 / 4 - δ)
    (by linarith) (by linarith) (by positivity : (0 : ℝ) ≤ ε / 8)
    (by dsimp only [L]; omega : 0 < 2 * L) hblock M H (Nat.zero_le H)
  have hH2 : 4 * ((2 * L : ℕ) : ℝ) / ε ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hH)
  rw [div_le_iff₀ hε] at hH2
  push_cast at hw hH2
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have h8 : (ε / 8) * (H : ℝ) ≤ (ε / 2) * (H : ℝ) := by nlinarith
  linarith

/-- **Uniform and Banach densities of `krSetE` and `krSetA`**: for irrational `α`, `κ > 0`, and
`0 < δ < 1 / 4`, `krSetE α κ δ` has uniform density `1 / 2 - 2 * δ` with
`lowerBanachDensityNat = Dynamics.upperBanachDensityNat = 1 / 2 - 2 * δ`, and `krSetA α κ δ` has
uniform density `3 / 4 - δ` with
`lowerBanachDensityNat = Dynamics.upperBanachDensityNat = 3 / 4 - δ`. -/
theorem thm_kr_main_a {α κ δ : ℝ} (hα : Irrational α) (hκ : 0 < κ) (hδ : 0 < δ)
    (hδ' : δ < 1 / 4) :
    (∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ M H : ℕ, 1 ≤ M → H₀ ≤ H →
      |((krSetE α κ δ ∩ Set.Ico M (M + H)).ncard : ℝ) - (1 / 2 - 2 * δ) * (H : ℝ)| ≤
        ε * (H : ℝ)) ∧
    lowerBanachDensityNat (krSetE α κ δ) = 1 / 2 - 2 * δ ∧
    Dynamics.upperBanachDensityNat (krSetE α κ δ) = 1 / 2 - 2 * δ ∧
    (∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ M H : ℕ, 1 ≤ M → H₀ ≤ H →
      |((krSetA α κ δ ∩ Set.Ico M (M + H)).ncard : ℝ) - (3 / 4 - δ) * (H : ℝ)| ≤
        ε * (H : ℝ)) ∧
    lowerBanachDensityNat (krSetA α κ δ) = 3 / 4 - δ ∧
    Dynamics.upperBanachDensityNat (krSetA α κ δ) = 3 / 4 - δ := by
  have hunifE : ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ M H : ℕ, 1 ≤ M → H₀ ≤ H →
      |((krSetE α κ δ ∩ Set.Ico M (M + H)).ncard : ℝ) - (1 / 2 - 2 * δ) * (H : ℝ)| ≤
        ε * (H : ℝ) := fun ε hε ↦ by
    obtain ⟨H₀, h⟩ := krSetE_uniform_density hα hκ hδ hδ' ε hε
    exact ⟨H₀, fun M H _ hH ↦ h M H hH⟩
  have hunifA : ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ M H : ℕ, 1 ≤ M → H₀ ≤ H →
      |((krSetA α κ δ ∩ Set.Ico M (M + H)).ncard : ℝ) - (3 / 4 - δ) * (H : ℝ)| ≤
        ε * (H : ℝ) := fun ε hε ↦ by
    obtain ⟨H₀, h⟩ := krSetA_uniform_density hα hκ hδ hδ' ε hε
    exact ⟨H₀, fun M H _ hH ↦ h M H hH⟩
  obtain ⟨hdE_lo, hdE_hi⟩ := banach_densities_of_uniform_density hunifE
  obtain ⟨hdA_lo, hdA_hi⟩ := banach_densities_of_uniform_density hunifA
  exact ⟨hunifE, hdE_lo, hdE_hi, hunifA, hdA_lo, hdA_hi⟩

end PhaseSetConstruction

end Papers.arxiv_2610_39637
