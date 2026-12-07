module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.ResponseSmoothness
public import Papers.arxiv_2602_12534.WarmStartConcentration
public import Papers.arxiv_2602_12534.PositiveOnlySetLearning

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Two-Measure Positive/Unlabeled Set Learning Transfer (`alg:unions`)

Formalizes the two-measure transfer of repaired `alg:unions` from Section 3.2 and Appendix E.1 of
*Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`),
proved under standard Lean axioms:

- `setLearningSampleSize_bounds`: explicit sample-complexity inequalities for
  `setLearningSampleSize`.
- `exists_posCond_goodEvent`: realizable VC concentration on the positive sample supported on
  `SStar`.
- `greedyUnionOfIntervals_symmDiff_le_of_good`: deterministic error guarantee on good positive and
  unlabeled events.
- `measureReal_greedyUnionOfIntervals_twoMeasure_symmDiff_le` and
  `measureReal_greedyUnionOfIntervals_condDom_symmDiff_le`: high-probability two-measure and
  conditional-domination guarantees for `greedyUnionOfIntervals`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Two-Measure Positive/Unlabeled Set Learning -/

section GreedyTwoMeasureTransfer

private lemma finset_downward {q : ℕ} (Pr : Fin q → Prop) [DecidablePred Pr]
    (hd : ∀ {a b : Fin q}, a ≤ b → Pr b → Pr a) :
    (∀ i : Fin q, i.1 < (Finset.univ.filter Pr).card → Pr i) ∧
      (∀ h : (Finset.univ.filter Pr).card < q, ¬ Pr ⟨(Finset.univ.filter Pr).card, h⟩) := by
  let F := Finset.univ.filter Pr
  refine ⟨fun i hi ↦ by_contra fun hni ↦ ?_, fun h hmem ↦ ?_⟩
  · have hc := (Finset.card_le_card_of_injOn Fin.val (s := F) (t := Finset.range i.1)
      (fun s hs ↦ Finset.mem_range.mpr (by
        by_contra! his; exact hni (hd (Fin.mk_le_mk.mpr his) (Finset.mem_filter.mp hs).2)))
      (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range i.1)
    dsimp only [F] at hc; omega
  · have hc := Finset.card_le_card_of_injOn
      (fun j : Fin (F.card + 1) ↦ (⟨j.1, by dsimp only [F]; omega⟩ : Fin q))
      (s := Finset.univ) (t := F) (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hd (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp j.2)) hmem⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    simp only [Finset.card_univ, Fintype.card_fin] at hc; dsimp only [F] at hc; omega

private lemma isUnionOfClosedIntervals_sdiff_gaps' {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ}
    (hy : Monotone y) (S : Finset (Fin (n - 1))) {M : ℕ} (hM : S.card ≤ M) :
    IsUnionOfClosedIntervals (M + 1) (Set.Icc (y ⟨0, hn⟩) (y ⟨n - 1, by omega⟩) \
      ⋃ j ∈ S, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩)) := by
  classical
  let m := S.card; let e := S.orderEmbOfFin rfl
  let L : Fin (m + 1) → ℝ := fun ℓ ↦
    if _ : ℓ.1 = 0 then y ⟨0, hn⟩ else y ⟨(e ⟨ℓ.1 - 1, by omega⟩).1 + 1, by omega⟩
  let R : Fin (m + 1) → ℝ := fun ℓ ↦
    if hm : ℓ.1 < m then y ⟨(e ⟨ℓ.1, hm⟩).1, by omega⟩ else y ⟨n - 1, by omega⟩
  have he_surj {j : Fin (n - 1)} (hj : j ∈ S) : ∃ ℓ : Fin m, e ℓ = j := by
    obtain ⟨ℓ, hℓ⟩ := ((Fintype.bijective_iff_injective_and_card (fun t : Fin m ↦
      (⟨e t, S.orderEmbOfFin_mem rfl t⟩ : ↥S))).mpr
        ⟨fun _ _ h ↦ e.injective (congrArg Subtype.val h), by simp [m]⟩).2 ⟨j, hj⟩
    exact ⟨ℓ, congrArg Subtype.val hℓ⟩
  have hLR_eq : Set.Icc (y ⟨0, hn⟩) (y ⟨n - 1, by omega⟩) \
      ⋃ j ∈ S, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩) =
      ⋃ ℓ : Fin (m + 1), Set.Icc (L ℓ) (R ℓ) := by
    ext x; constructor
    · rintro ⟨⟨hx0, hxn⟩, hxnot⟩
      simp only [mem_iUnion, mem_Ioo, not_exists, not_and] at hxnot
      let Pr : Fin m → Prop := fun t ↦ y ⟨(e t).1 + 1, by omega⟩ ≤ x
      let ℓ₀ := (Finset.univ.filter Pr).card
      have hℓ₀ : ℓ₀ ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
      have ⟨hF_below, hnotF⟩ := finset_downward Pr fun {a b} hab hb ↦
        (hy (Fin.mk_le_mk.mpr (Nat.add_le_add_right (Fin.mk_le_mk.mp (e.monotone hab)) 1))).trans hb
      refine mem_iUnion.mpr ⟨⟨ℓ₀, Nat.lt_succ_of_le hℓ₀⟩, ?_, ?_⟩
      · dsimp [L]; split_ifs with h0
        · exact hx0
        · exact hF_below ⟨ℓ₀ - 1, by dsimp only [ℓ₀] at *; omega⟩ (by dsimp only [ℓ₀] at *; omega)
      · dsimp [R]; split_ifs with hm
        · by_contra! hgt
          exact hxnot _ (S.orderEmbOfFin_mem rfl ⟨ℓ₀, hm⟩) hgt (lt_of_not_ge (hnotF hm))
        · exact hxn
    · rw [mem_iUnion]; rintro ⟨ℓ, hxL, hxR⟩
      have hL0 : y ⟨0, hn⟩ ≤ L ℓ := by
        dsimp [L]; split_ifs <;> exact hy (Fin.mk_le_mk.mpr (by omega))
      have hRn : R ℓ ≤ y ⟨n - 1, by omega⟩ := by
        dsimp [R]; split_ifs <;> exact hy (Fin.mk_le_mk.mpr (by omega))
      refine ⟨⟨hL0.trans hxL, hxR.trans hRn⟩, ?_⟩
      simp only [mem_iUnion, mem_Ioo, not_exists, not_and]; intro j hj h1 h2
      obtain ⟨t, rfl⟩ := he_surj hj
      rcases le_or_gt ℓ.1 t.1 with hlt | hgt
      · have hR_le : R ℓ ≤ y ⟨(e t).1, by omega⟩ := by
          dsimp [R]; split_ifs with hm
          · exact hy (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp (e.monotone hlt)))
          · omega
        exact not_lt.mpr (hxR.trans hR_le) h1
      · have hL_ge : y ⟨(e t).1 + 1, by omega⟩ ≤ L ℓ := by
          dsimp [L]; split_ifs with h0
          · omega
          · exact hy (Fin.mk_le_mk.mpr (Nat.add_le_add_right (Fin.mk_le_mk.mp (e.monotone
              (Fin.le_def.mpr (Nat.le_sub_one_of_lt hgt)))) 1))
        exact not_lt.mpr (hL_ge.trans hxL) h2
  refine ⟨fun i ↦ L ⟨min i.1 m, by omega⟩, fun i ↦ R ⟨min i.1 m, by omega⟩, ?_⟩
  rw [hLR_eq]; ext x; simp only [mem_iUnion]
  exact ⟨fun ⟨ℓ, h⟩ ↦ ⟨⟨ℓ.1, by omega⟩,
    by simpa [Nat.min_eq_left (Nat.lt_succ_iff.mp ℓ.2)] using h⟩,
    fun ⟨i, h⟩ ↦ ⟨⟨min i.1 m, by omega⟩, h⟩⟩

private lemma exists_gap_of_mem_Icc_sdiff_range' {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ}
    (hy : Monotone y) {x : ℝ} (hx_icc : x ∈ Set.Icc (y ⟨0, hn⟩) (y ⟨n - 1, by omega⟩))
    (hx_not : x ∉ Set.range y) :
    ∃ i : Fin (n - 1), x ∈ Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩) := by
  classical
  let Pr : Fin n → Prop := fun m ↦ y m < x; set F := Finset.univ.filter Pr
  have h0F : ⟨0, hn⟩ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_le_of_ne hx_icc.1 fun h ↦ hx_not ⟨⟨0, hn⟩, h⟩⟩
  have hnF : ⟨n - 1, by omega⟩ ∉ F := fun h ↦ by linarith [(Finset.mem_filter.mp h).2, hx_icc.2]
  have hc_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h0F⟩
  have hc_lt : F.card < n := (Finset.card_lt_card
    (Finset.ssubset_univ_iff.mpr fun h ↦ hnF (by rw [h]; exact Finset.mem_univ _))).trans_eq
    (Finset.card_fin n)
  have ⟨hbelow, hnot⟩ := finset_downward Pr fun {a b} hab hb ↦ lt_of_le_of_lt (hy hab) hb
  refine ⟨⟨F.card - 1, by omega⟩, hbelow ⟨F.card - 1, by omega⟩ (Nat.sub_lt hc_pos zero_lt_one), ?_⟩
  convert lt_of_le_of_ne (not_lt.mp (hnot hc_lt)) fun h ↦ hx_not ⟨⟨F.card, hc_lt⟩, h.symm⟩ using 2
  exact Fin.ext (Nat.sub_add_cancel hc_pos)

/-- Deterministic error bound for `greedyUnionOfIntervals`: whenever all positive samples lie in
`SStar`, every consistent hypothesis in `unionOfIntervalsClass k` has small target false-negative
error, and the unlabeled empirical discrepancy is uniformly small on `unionOfIntervalsClass k`, the
output of `greedyUnionOfIntervals` has target symmetric-difference error at most `ε`. -/
theorem greedyUnionOfIntervals_symmDiff_le_of_good (μ μTarget : Measure ℝ)
    [IsFiniteMeasure μTarget] {s q : ℝ} (hsmooth : IsSmoothDistribution s q μ μTarget)
    {k : ℕ} (hk : 1 ≤ k) {SStar : Set ℝ} (hS_int : IsUnionOfIntervals k SStar)
    {ε : ℝ} (hε₀ : 0 < ε) {n : ℕ} (hn_pos : 1 ≤ n) {P U : Fin n → ℝ}
    (hP_range : ∀ i : Fin n, P i ∈ SStar)
    (hP_sdiff : ∀ H ∈ unionOfIntervalsClass k, (∀ i : Fin n, P i ∈ H) →
      μTarget.real (SStar \ H) ≤ ε / (2 * (piuTimeHorizon s q ε : ℝ)))
    (hU_disc : ∀ B : Set ℝ, IsUnionOfIntervals k B →
      μ.real B - empiricalExpectation U (B.indicator (1 : ℝ → ℝ)) ≤ (ε * s / 2) ^ q / 2) :
    μTarget.real (symmDiff (greedyUnionOfIntervals (setLearningNumRemoved k s q ε) P U)
      SStar) ≤ ε ∧
    IsUnionOfClosedIntervals (setLearningNumRemoved k s q ε + 1)
      (greedyUnionOfIntervals (setLearningNumRemoved k s q ε) P U) := by
  classical
  let r := setLearningNumRemoved k s q ε; let T := piuTimeHorizon s q ε
  rcases hsmooth with ⟨hs0, _, hq1, hsm⟩
  have hT_pos : 1 ≤ T := Nat.ceil_pos.mpr (by positivity)
  have hr_le_kT : r ≤ (k - 1) * T := Nat.ceil_le.mpr (by
    calc 2 * ((k - 1 : ℕ) : ℝ) * (2 / (ε * s)) ^ q
        = ((k - 1 : ℕ) : ℝ) * (2 * (2 / (ε * s)) ^ q) := by ring
      _ ≤ ((k - 1 : ℕ) : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
      _ = (((k - 1) * T : ℕ) : ℝ) := by push_cast; ring)
  let Shat := greedyUnionOfIntervals r P U
  have hShat_int := isUnionOfClosedIntervals_greedyUnionOfIntervals r P U
  have hn0 : n ≠ 0 := by omega
  let y := P ∘ Tuple.sort P; have hy := Tuple.monotone_sort P
  let u : Fin (n - 1) → ℕ :=
    fun i ↦ countIn U (Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩))
  let removed := (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image (Tuple.sortDesc u)
  have hShat_eq : Shat = Set.Icc (y ⟨0, hn_pos⟩) (y ⟨n - 1, by omega⟩) \
      ⋃ j ∈ removed, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩) := by
    dsimp only [Shat]; rw [greedyUnionOfIntervals_def]; split_ifs with h
    · exact absurd h hn0
    · rfl
  have hmem_sdiff_gaps (S : Finset (Fin (n - 1))) (i : Fin n) :
      P i ∈ Set.Icc (y ⟨0, hn_pos⟩) (y ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩) \
        ⋃ j ∈ S, Set.Ioo (y ⟨j.1, j.isLt.trans_le (Nat.sub_le n 1)⟩)
          (y ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩) := by
    let idx := (Tuple.sort P).symm i; have hpi : P i = y idx := by simp [y, idx]
    refine ⟨⟨(hy (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans_eq hpi.symm,
      hpi.trans_le (hy (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt idx.2)))⟩, ?_⟩
    simp only [mem_iUnion, mem_Ioo, not_exists, not_and]; intro j _ h1 h2
    rcases le_or_gt idx.1 j.1 with hij | hgt
    · exact not_lt.mpr (hpi.trans_le (hy (Fin.mk_le_mk.mpr hij))) h1
    · exact not_lt.mpr ((hy (Fin.mk_le_mk.mpr hgt)).trans_eq hpi.symm) h2
  have hS_pos_err : μTarget.real (SStar \ Shat) ≤ ε / 2 := by
    let m := removed.card; let e := removed.orderEmbOfFin rfl
    have hm_le : m ≤ (k - 1) * T := (Finset.card_image_le.trans
      ((Finset.card_le_card_of_injOn Fin.val (fun _ hℓ ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp hℓ).2) (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq
          (Finset.card_range r))).trans hr_le_kT
    let block : Fin T → Finset (Fin (n - 1)) := fun t ↦ (Finset.univ.filter fun ℓ : Fin m ↦
      t.1 * (k - 1) ≤ ℓ.1 ∧ ℓ.1 < (t.1 + 1) * (k - 1)).image e
    let H : Fin T → Set ℝ := fun t ↦ Set.Icc (y ⟨0, hn_pos⟩) (y ⟨n - 1, by omega⟩) \
      ⋃ j ∈ block t, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩)
    have hH_mem (t : Fin T) : H t ∈ unionOfIntervalsClass k := by
      have hbc : (block t).card ≤ k - 1 :=
        Finset.card_image_le.trans (((Finset.card_le_card_of_injOn Fin.val
          (t := Finset.Ico (t.1 * (k - 1)) ((t.1 + 1) * (k - 1)))
          (fun _ hℓ ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hℓ).2)
          (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Nat.card_Ico _ _)).trans_eq (by
            rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]))
      exact Nat.sub_add_cancel hk ▸
        (isUnionOfClosedIntervals_sdiff_gaps' hn_pos hy (block t) hbc).isUnionOfIntervals
    have hsub_u : SStar \ Shat ⊆ ⋃ t ∈ (Finset.univ : Finset (Fin T)), (SStar \ H t) :=
      fun x ⟨hxS, hxnot⟩ ↦ by
        by_contra hnot
        simp only [Finset.mem_univ, mem_iUnion, Set.mem_sdiff, not_exists, not_and, not_not,
          true_implies] at hnot
        apply hxnot; rw [hShat_eq]; refine ⟨(hnot ⟨0, hT_pos⟩ hxS).1, ?_⟩
        simp only [mem_iUnion, not_exists]; intro j hj hxj
        obtain ⟨ℓ, rfl⟩ : ∃ ℓ : Fin m, e ℓ = j := by
          obtain ⟨ℓ, hℓ⟩ := ((Fintype.bijective_iff_injective_and_card (fun t : Fin m ↦
            (⟨e t, removed.orderEmbOfFin_mem rfl t⟩ : ↥removed))).mpr
              ⟨fun _ _ h ↦ e.injective (congrArg Subtype.val h), by simp [m]⟩).2 ⟨j, hj⟩
          exact ⟨ℓ, congrArg Subtype.val hℓ⟩
        have hk2 : 0 < k - 1 := Nat.pos_of_ne_zero fun hk0 ↦ by
          rw [hk0, zero_mul] at hm_le; exact absurd ℓ.isLt (by omega)
        exact (hnot ⟨ℓ.1 / (k - 1), Nat.div_lt_of_lt_mul (ℓ.isLt.trans_le hm_le)⟩ hxS).2
          (mem_iUnion₂.mpr ⟨e ℓ, Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.div_mul_le_self _ _,
              by rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hk2⟩), hxj⟩)
    calc μTarget.real (SStar \ Shat)
        ≤ μTarget.real (⋃ t ∈ (Finset.univ : Finset (Fin T)), (SStar \ H t)) :=
          measureReal_mono hsub_u (measure_ne_top μTarget _)
      _ ≤ ∑ t : Fin T, μTarget.real (SStar \ H t) :=
          measureReal_biUnion_finset_le Finset.univ fun t ↦ SStar \ H t
      _ ≤ ∑ _t : Fin T, ε / (2 * (T : ℝ)) := Finset.sum_le_sum fun t _ ↦
          hP_sdiff (H t) (hH_mem t) (hmem_sdiff_gaps (block t))
      _ = ε / 2 := by
          have : (T : ℝ) ≠ 0 := by positivity
          simp [Finset.sum_const, nsmul_eq_mul]; field_simp
  have hS_neg_err : μTarget.real (Shat \ SStar) ≤ ε / 2 := by
    have hy_mem : ∀ i : Fin n, y i ∈ SStar := fun i ↦ hP_range (Tuple.sort P i)
    rcases eq_or_lt_of_le hk with rfl | hk2
    · obtain ⟨I, hI, hEq⟩ := hS_int
      have hsub : Shat ⊆ SStar := fun x hx ↦ by
        rw [hShat_eq] at hx; have h0 := hy_mem ⟨0, hn_pos⟩; have hn1 := hy_mem ⟨n - 1, by omega⟩
        rw [hEq, mem_iUnion] at h0 hn1 ⊢; obtain ⟨i0, h0'⟩ := h0; obtain ⟨i1, hn1'⟩ := hn1
        rw [Subsingleton.elim i0 i1] at h0'; exact ⟨i1, (hI i1).out h0' hn1' hx.1⟩
      rw [Set.sdiff_eq_empty.mpr hsub, measureReal_empty]; positivity
    · by_cases hrn : n - 1 ≤ r
      · have hsub : Shat ⊆ SStar := fun x hx ↦ by
          by_contra hxS; rw [hShat_eq] at hx
          obtain ⟨i, hxi⟩ := exists_gap_of_mem_Icc_sdiff_range' hn_pos hy hx.1
            fun ⟨i, hi⟩ ↦ hxS (hi ▸ hy_mem i)
          exact hx.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_image.mpr ⟨(Tuple.sortDesc u).symm i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le ((Tuple.sortDesc u).symm i).2 hrn⟩, by simp⟩, hxi⟩)
        rw [Set.sdiff_eq_empty.mpr hsub, measureReal_empty]; positivity
      · have hr_lt : r < n - 1 := lt_of_not_ge hrn
        have hr_pos : 0 < r := Nat.ceil_pos.mpr (by
          have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk2
          positivity)
        have hr_card : removed.card = r := by
          rw [Finset.card_image_of_injective _ (Tuple.sortDesc u).injective,
            show Finset.univ.filter (fun ℓ : Fin (n - 1) ↦ ℓ.1 < r) =
              (Finset.univ : Finset (Fin r)).image fun j : Fin r ↦ ⟨j.1, j.2.trans hr_lt⟩ by
              ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h ↦ ⟨⟨ℓ.1, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩,
            Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h),
            Finset.card_univ, Fintype.card_fin]
        obtain ⟨I, hI, hS_eq⟩ := hS_int
        let G := Finset.univ.filter fun i : Fin (n - 1) ↦
          (Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩) \ SStar).Nonempty
        have hG_le : G.card ≤ k - 1 := by
          obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin k, y ⟨0, hn_pos⟩ ∈ I c₀ := by
            have := hy_mem ⟨0, hn_pos⟩; rwa [hS_eq, mem_iUnion] at this
          choose c hc using fun i : Fin (n - 1) ↦ by
            have := hy_mem ⟨i.1 + 1, by omega⟩; rwa [hS_eq, mem_iUnion] at this
          have hc_ne : ∀ i ∈ G, c i ≠ c₀ := fun i hi heq ↦
            let ⟨_, hz_ioo, hz_not⟩ := (Finset.mem_filter.mp hi).2
            hz_not (hS_eq ▸ mem_iUnion.mpr ⟨c₀, (hI c₀).out hc₀ (heq ▸ hc i)
              ⟨(hy (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans hz_ioo.1.le, hz_ioo.2.le⟩⟩)
          have hc_inj : Set.InjOn c G := fun i₁ hi₁ i₂ hi₂ heq ↦ by
            by_contra hne; wlog hlt : i₁ < i₂ generalizing i₁ i₂
            · exact this i₂ hi₂ i₁ hi₁ heq.symm (Ne.symm hne)
                (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
            obtain ⟨_, hz_ioo, hz_not⟩ := (Finset.mem_filter.mp hi₂).2
            exact hz_not (hS_eq ▸ mem_iUnion.mpr ⟨c i₁, (hI (c i₁)).out (hc i₁) (heq ▸ hc i₂)
              ⟨(hy (Fin.mk_le_mk.mpr hlt)).trans hz_ioo.1.le, hz_ioo.2.le⟩⟩)
          have hcard := Finset.card_le_card_of_injOn c
            (fun i hi ↦ Finset.mem_erase.mpr ⟨hc_ne i hi, Finset.mem_univ _⟩) hc_inj
          rwa [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
            Fintype.card_fin] at hcard
        let kept := Finset.univ \ removed
        let B_bad : Set ℝ := ⋃ i ∈ G ∩ kept, Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩)
        have hB_int : IsUnionOfIntervals k B_bad := by
          let F := G ∩ kept; let eF := F.equivFin.symm
          have hFc : F.card ≤ k :=
            (Finset.card_le_card Finset.inter_subset_left).trans (hG_le.trans (Nat.sub_le k 1))
          refine ⟨fun j : Fin k ↦ if hj : j.1 < F.card then
            Set.Ioo (y ⟨(eF ⟨j.1, hj⟩).1.1, by omega⟩) (y ⟨(eF ⟨j.1, hj⟩).1.1 + 1, by omega⟩)
            else ∅, fun j ↦ by dsimp only; split_ifs <;> [exact ordConnected_Ioo;
              exact ordConnected_empty], ?_⟩
          ext x; simp only [B_bad, mem_iUnion, exists_prop]; constructor
          · rintro ⟨i, hi, hxi⟩; let t := F.equivFin ⟨i, hi⟩
            refine ⟨⟨t.1, t.2.trans_le hFc⟩, ?_⟩
            dsimp only; split_ifs with hlt
            · simpa [t, eF, F] using hxi
            · exact absurd t.2 hlt
          · rintro ⟨j, hj⟩; by_cases hlt : j.1 < F.card
            · simp only [hlt, ↓reduceDIte] at hj; exact ⟨_, (eF ⟨j.1, hlt⟩).2, hj⟩
            · simp [hlt] at hj
        have hsub_B : Shat \ SStar ⊆ B_bad := fun x ⟨hxShat, hxS⟩ ↦ by
          rw [hShat_eq] at hxShat
          obtain ⟨i, hxi⟩ := exists_gap_of_mem_Icc_sdiff_range' hn_pos hy hxShat.1
            fun ⟨i, hi⟩ ↦ hxS (hi ▸ hy_mem i)
          exact mem_iUnion₂.mpr ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨x, hxi, hxS⟩⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hrem ↦ hxShat.2 (mem_iUnion₂.mpr ⟨i, hrem, hxi⟩)⟩⟩, hxi⟩
        have hu_le : ∀ i ∈ kept, ∀ j ∈ removed, u i ≤ u j := fun i hi j hj ↦ by
          have hi_ge : r ≤ ((Tuple.sortDesc u).symm i).1 := by
            by_contra! hlt
            exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨(Tuple.sortDesc u).symm i,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp⟩)
          obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hj
          have hanti := Tuple.antitone_sortDesc u
            (Fin.le_def.mpr ((Finset.mem_filter.mp hℓ).2.le.trans hi_ge))
          exact (Equiv.apply_symm_apply (Tuple.sortDesc u) i) ▸ hanti
        have hfilter_eq (A : Set ℝ) [DecidablePred fun j : Fin n ↦ U j ∈ A] :
            (Finset.univ.filter fun j : Fin n ↦ U j ∈ A).card = countIn U A := by
          rw [countIn_def]; exact Finset.card_bij (fun a _ ↦ a) (fun _ h ↦ by simpa using h)
            (fun _ _ _ _ h ↦ h) (fun b hb ↦ ⟨b, by simpa using hb, rfl⟩)
        have hsum_rem : ∑ j ∈ removed, u j ≤ n := by
          let slot : Fin (n - 1) → Finset (Fin n) := fun j ↦ Finset.univ.filter
            fun ℓ : Fin n ↦ U ℓ ∈ Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩)
          have hdisj : Set.PairwiseDisjoint (↑removed : Set (Fin (n - 1))) slot := by
            intro j₁ hj₁ j₂ hj₂ hne; change Disjoint (slot j₁) (slot j₂)
            rw [Finset.disjoint_left]; intro ℓ h1 h2
            wlog hlt : j₁ < j₂ generalizing j₁ j₂
            · exact this hj₂ hj₁ (Ne.symm hne) h2 h1
                (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
            have hm1 := (Finset.mem_filter.mp h1).2; have hm2 := (Finset.mem_filter.mp h2).2
            linarith [hy (show ⟨j₁.1 + 1, by omega⟩ ≤ (⟨j₂.1, by omega⟩ : Fin n) from
              Fin.mk_le_mk.mpr hlt), hm1.2, hm2.1]
          have hcard_eq : ∑ j ∈ removed, u j = (removed.biUnion slot).card := by
            rw [Finset.card_biUnion hdisj]
            exact Finset.sum_congr rfl fun j _ ↦ (hfilter_eq _).symm
          exact hcard_eq ▸ (Finset.card_le_univ _).trans_eq (Finset.card_fin n)
        have hcnt_B : countIn U B_bad ≤ ∑ i ∈ G ∩ kept, u i := by
          rw [← hfilter_eq B_bad]
          refine (Finset.card_le_card fun _ hℓ ↦ ?_).trans
            (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun j _ ↦ hfilter_eq _))
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (Finset.mem_filter.mp hℓ).2
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩⟩
        have hr_mul : r * countIn U B_bad ≤ (k - 1) * n := calc
          r * countIn U B_bad ≤ r * ∑ i ∈ G ∩ kept, u i := Nat.mul_le_mul_left r hcnt_B
          _ = ∑ i ∈ G ∩ kept, removed.card * u i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ hr_card ▸ rfl
          _ ≤ ∑ i ∈ G ∩ kept, ∑ j ∈ removed, u j := Finset.sum_le_sum fun i hi ↦ by
              rw [← smul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_le_sum fun j hj ↦ hu_le i (Finset.mem_inter.mp hi).2 j hj
          _ ≤ ∑ _i ∈ G ∩ kept, n := Finset.sum_le_sum fun _ _ ↦ hsum_rem
          _ = (G ∩ kept).card * n := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (k - 1) * n :=
              Nat.mul_le_mul_right n ((Finset.card_le_card Finset.inter_subset_left).trans hG_le)
        have hemp_B : empiricalExpectation U (B_bad.indicator 1) ≤ (ε * s / 2) ^ q / 2 := by
          have hemp_eq : empiricalExpectation U (B_bad.indicator (1 : ℝ → ℝ)) =
              (n : ℝ)⁻¹ * (countIn U B_bad : ℝ) := by
            rw [empiricalExpectation_def, Fintype.card_fin, ← hfilter_eq B_bad, Finset.card_filter,
              Nat.cast_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : U i ∈ B_bad <;> simp [hi]
          rw [hemp_eq, inv_mul_eq_div, div_le_iff₀ (by exact_mod_cast hn_pos)]
          have hk_le : ((k - 1 : ℕ) : ℝ) ≤ ((ε * s / 2) ^ q / 2) * (r : ℝ) := by
            have hinv : ((ε * s / 2) ^ q / 2) * (2 * ((k - 1 : ℕ) : ℝ) * (2 / (ε * s)) ^ q) =
                ((k - 1 : ℕ) : ℝ) := by
              rw [show ((ε * s / 2) ^ q / 2) * (2 * ((k - 1 : ℕ) : ℝ) * (2 / (ε * s)) ^ q) =
                ((k - 1 : ℕ) : ℝ) * ((ε * s / 2) ^ q * (2 / (ε * s)) ^ q) by ring,
                ← Real.mul_rpow (by positivity) (by positivity),
                show ε * s / 2 * (2 / (ε * s)) = 1 by field_simp, Real.one_rpow, mul_one]
            exact hinv ▸ mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
          exact le_of_mul_le_mul_left (((by exact_mod_cast hr_mul : (r : ℝ) *
            (countIn U B_bad : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (n : ℝ)).trans
            (mul_le_mul_of_nonneg_right hk_le (by positivity))).trans_eq (by ring))
            (by exact_mod_cast hr_pos)
        have hB_mu : μ.real B_bad ≤ (ε * s / 2) ^ q := by linarith [hU_disc B_bad hB_int, hemp_B]
        have hrpow : (μ.real B_bad) ^ (1 / q) ≤ ε * s / 2 :=
          (Real.rpow_le_rpow measureReal_nonneg hB_mu (by positivity)).trans_eq
            (by rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith),
              Real.rpow_one])
        exact (measureReal_mono hsub_B (measure_ne_top μTarget _)).trans
          (((hsm B_bad hB_int.measurableSet).trans
            (mul_le_mul_of_nonneg_left hrpow (by positivity))).trans_eq (by field_simp))
  refine ⟨?_, hShat_int⟩
  rw [symmDiff_def]; exact (measureReal_union_le _ _).trans (by linarith)

private lemma mul_log_two_mul_add_one_add_le' {A B c : ℝ} {n : ℕ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hn : 1 ≤ n)
    (h : (2 / c) * (A * Real.log (6 * A / c + 1) + B) ≤ (n : ℝ)) :
    A * Real.log (2 * (n : ℝ) + 1) + B ≤ c * (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogA : 0 ≤ Real.log (6 * A / c + 1) :=
    Real.log_nonneg (by linarith [show 0 ≤ 6 * A / c by positivity])
  have hBc : B ≤ c * (n : ℝ) / 2 := by
    have h1 : (2 / c) * B ≤ (n : ℝ) := by
      rw [mul_add] at h
      nlinarith [mul_nonneg (by positivity : 0 ≤ (2 / c) * A) hlogA]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c / 2)
    rw [show c / 2 * ((2 / c) * B) = B by field_simp [hc.ne'],
      show c / 2 * (n : ℝ) = c * (n : ℝ) / 2 by ring] at this
    exact this
  have hlog3 : Real.log (2 * (n : ℝ) + 1) ≤ Real.log (3 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  by_cases hbig : 3 * (n : ℝ) ≤ 6 * A / c + 1
  · have hlog_le : Real.log (2 * (n : ℝ) + 1) ≤ Real.log (6 * A / c + 1) :=
      hlog3.trans (Real.log_le_log (by positivity) hbig)
    have h1 : (2 / c) * (A * Real.log (2 * (n : ℝ) + 1) + B) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ A)
      nlinarith [show 0 ≤ 2 / c by positivity]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c / 2)
    rw [show c / 2 * ((2 / c) * (A * Real.log (2 * (n : ℝ) + 1) + B)) =
        A * Real.log (2 * (n : ℝ) + 1) + B by field_simp [hc.ne'],
      show c / 2 * (n : ℝ) = c * (n : ℝ) / 2 by ring] at this
    linarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)]
  · push Not at hbig
    have hD_pos : 0 < 6 * A / c := by positivity
    set u := 3 * (n : ℝ) / (6 * A / c)
    have hu1 : 1 < u := (one_lt_div hD_pos).mpr (by linarith)
    have hlu : Real.log u ≤ u / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < u / 2)
      have h2 := Real.log_two_lt_d9
      have h3 : Real.log u = Real.log (u / 2) + Real.log 2 := by
        rw [← Real.log_mul (by linarith : u / 2 ≠ 0) two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
      linarith
    have hdecomp : Real.log (3 * (n : ℝ)) = Real.log u + Real.log (6 * A / c) := by
      dsimp [u]; rw [Real.log_div (by positivity) hD_pos.ne', sub_add_cancel]
    have hAu : A * (u / 2) = c * (n : ℝ) / 4 := by dsimp [u]; field_simp [hc.ne']; ring
    have hAB : A * Real.log (6 * A / c) + B ≤ c * (n : ℝ) / 2 := by
      have hlt : Real.log (6 * A / c) ≤ Real.log (6 * A / c + 1) :=
        Real.log_le_log hD_pos (by linarith)
      have h1 : (2 / c) * (A * Real.log (6 * A / c) + B) ≤ (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ A)
        nlinarith [show 0 ≤ 2 / c by positivity]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c / 2)
      rw [show c / 2 * ((2 / c) * (A * Real.log (6 * A / c) + B)) =
          A * Real.log (6 * A / c) + B by field_simp [hc.ne'],
        show c / 2 * (n : ℝ) = c * (n : ℝ) / 2 by ring] at h2
      exact h2
    have hA_lu := mul_le_mul_of_nonneg_left hlu (by positivity : 0 ≤ A)
    have hA_l3 := mul_le_mul_of_nonneg_left hlog3 (by positivity : 0 ≤ A)
    rw [hdecomp, mul_add] at hA_l3
    linarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)]

/-- Sample-complexity inequality bounds for `setLearningSampleSize k s q ε δ`: whenever `n ≥
setLearningSampleSize k s q ε δ`, the sample size satisfies the positive VC threshold, exponential
VC tail, unlabeled Rademacher complexity bound, and unlabeled concentration tail bound. -/
theorem setLearningSampleSize_bounds {k : ℕ} (hk : 1 ≤ k) {s q ε δ : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hq1 : 1 ≤ q) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {n : ℕ} (hn : setLearningSampleSize k s q ε δ ≤ n) :
    1 ≤ n ∧
      8 ≤ (n : ℝ) * (ε / (2 * (piuTimeHorizon s q ε : ℝ))) ∧
      2 * (((2 * n + 1 : ℕ) : ℝ) ^ (2 * k)) *
        Real.exp (-(Real.log 2 / 2) * (n : ℝ) * (ε / (2 * (piuTimeHorizon s q ε : ℝ)))) ≤ δ / 2 ∧
      2 * √(2 * ((2 * k : ℕ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) ≤
        (ε * s / 2) ^ q / 4 ∧
      Real.exp (-2 * (n : ℝ) * ((ε * s / 2) ^ q / 4) ^ 2) ≤ δ / 2 := by
  let L : ℝ := (2 / (ε * s)) ^ q
  have hεs : ε * s < 1 / 2 := by nlinarith
  have hL_ge : 2 / (ε * s) ≤ L := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by
      linarith [(lt_div_iff₀ (by positivity : 0 < ε * s)).mpr (by linarith : 4 * (ε * s) < 2)]) hq1)
  have h4L : 4 < L := ((lt_div_iff₀ (by positivity)).mpr (by linarith)).trans_le hL_ge
  have hL_sq : (2 / (ε * s)) ^ (2 * q) = L ^ 2 := by
    dsimp [L]; rw [show 2 * q = q * 2 by ring, Real.rpow_mul (by positivity), Real.rpow_two]
  have hε_ge : 2 / L ≤ ε := (div_le_iff₀ (by positivity)).mpr (by
    have := mul_le_mul_of_nonneg_left hL_ge (by positivity : 0 ≤ ε * s)
    rw [mul_div_cancel₀ _ (by positivity)] at this; nlinarith)
  let T := piuTimeHorizon s q ε
  have hT_lt : (T : ℝ) < 9 / 4 * L := by
    have hceil : (T : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * L)
    linarith
  have hεT_ge : 4 / (9 * L ^ 2) ≤ ε / (2 * (T : ℝ)) := calc
    4 / (9 * L ^ 2) = (2 / L) / (2 * (9 / 4 * L)) := by field_simp
    _ ≤ ε / (2 * (9 / 4 * L)) := div_le_div_of_nonneg_right hε_ge (by positivity)
    _ ≤ ε / (2 * (T : ℝ)) := div_le_div_of_nonneg_left hε₀.le
        (by exact_mod_cast Nat.mul_pos zero_lt_two (Nat.ceil_pos.mpr (by positivity : 0 < 2 * L)))
        (by linarith)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_big : 0 ≤ Real.log (1536 * (k : ℝ) * L ^ 2 + 1) :=
    Real.log_nonneg (by nlinarith [h4L.le])
  have hlog4_pos : 0 < Real.log (4 / δ) := (Real.log_pos (by norm_num : (1 : ℝ) < 4)).trans
    (Real.log_lt_log (by norm_num) ((lt_div_iff₀ hδ₀).mpr (by linarith)))
  have hn_ge_raw : 256 * L ^ 2 *
      (2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * L ^ 2 + 1) + Real.log (4 / δ) + 1) ≤ (n : ℝ) := by
    rw [setLearningSampleSize_def] at hn; rw [hL_sq] at hn
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hn_L2 : 256 * L ^ 2 ≤ (n : ℝ) := (le_mul_of_one_le_right (by positivity)
    (by linarith [mul_nonneg (by positivity : 0 ≤ 2 * (k : ℝ)) hlog_big])).trans hn_ge_raw
  have hL2_16 : 16 ≤ L ^ 2 := by nlinarith
  have hn_pos : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
  let c : ℝ := 1 / (128 * L ^ 2)
  have hkey : (2 * k : ℝ) * Real.log (2 * (n : ℝ) + 1) + Real.log (4 / δ) ≤ c * (n : ℝ) := by
    refine mul_log_two_mul_add_one_add_le' (by linarith) hlog4_pos.le (by positivity) hn_pos ?_
    rw [show 2 / c = 256 * L ^ 2 by dsimp [c]; field_simp; ring,
      show 6 * (2 * k : ℝ) / c + 1 = 1536 * (k : ℝ) * L ^ 2 + 1 by dsimp [c]; field_simp; ring]
    nlinarith [show 0 ≤ 256 * L ^ 2 by positivity]
  have hn_cheb : 8 ≤ (n : ℝ) * (ε / (2 * (T : ℝ))) :=
    (show (8 : ℝ) ≤ (256 * L ^ 2) * (4 / (9 * L ^ 2)) by
      rw [show (256 * L ^ 2) * (4 / (9 * L ^ 2)) = 1024 / 9 by field_simp; ring]; norm_num).trans
      (mul_le_mul hn_L2 hεT_ge (by positivity) (by positivity))
  have hn_exp : 2 * (((2 * n + 1 : ℕ) : ℝ) ^ (2 * k)) *
      Real.exp (-(Real.log 2 / 2) * (n : ℝ) * (ε / (2 * (T : ℝ)))) ≤ δ / 2 := by
    have hlog2 := Real.log_two_gt_d9
    have hc_le : c ≤ (Real.log 2 / 2) * (ε / (2 * (T : ℝ))) := by
      have h1 : c ≤ (0.69 / 2) * (4 / (9 * L ^ 2)) := by
        change 1 / (128 * L ^ 2) ≤ (0.69 / 2) * (4 / (9 * L ^ 2))
        rw [show (0.69 / 2 : ℝ) * (4 / (9 * L ^ 2)) = 1.38 / (9 * L ^ 2) by ring]
        exact div_le_div₀ (by positivity) (by norm_num) (by positivity) (by nlinarith)
      exact h1.trans (mul_le_mul (by linarith) hεT_ge (by positivity) (by positivity))
    have hlog_bound : Real.log (2 * (((2 * n + 1 : ℕ) : ℝ) ^ (2 * k)) *
        Real.exp (-(Real.log 2 / 2) * (n : ℝ) * (ε / (2 * (T : ℝ))))) ≤ Real.log (δ / 2) := by
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
        Real.log_mul two_ne_zero (pow_ne_zero _ (by positivity)), Real.log_pow]; push_cast
      have hlog4_eq : Real.log (4 / δ) = Real.log 2 - Real.log (δ / 2) := by
        rw [show (4 : ℝ) / δ = 2 / (δ / 2) by field_simp; ring,
          Real.log_div two_ne_zero (by positivity)]
      have hcn := (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n)).trans_eq (by ring :
        ((Real.log 2 / 2) * (ε / (2 * (T : ℝ)))) * (n : ℝ) =
          (Real.log 2 / 2) * (n : ℝ) * (ε / (2 * (T : ℝ))))
      linarith
    exact (Real.exp_log (by positivity)).symm.trans_le
      ((Real.exp_le_exp.mpr hlog_bound).trans_eq (Real.exp_log (by positivity)))
  have hLinv : (ε * s / 2) ^ q = L⁻¹ := by
    dsimp [L]; rw [← Real.inv_rpow (by positivity), inv_div]
  have hn_rad : 2 * √(2 * ((2 * k : ℕ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) ≤
      (ε * s / 2) ^ q / 4 := by
    have hlog2_le : Real.log 2 ≤ Real.log (4 / δ) :=
      Real.log_le_log zero_lt_two ((le_div_iff₀ hδ₀).mpr (by linarith))
    have hinner : ((2 * k : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2 ≤ c * (n : ℝ) := by
      push_cast; linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (by linarith : (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 1)) (by positivity : 0 ≤ 2 * (k : ℝ))]
    have hinner_nn :
        0 ≤ 2 * (((2 * k : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ) := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
      have := Real.log_nonneg one_le_two; positivity
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hinner_nn, hLinv, div_pow, inv_pow]
    calc (2 : ℝ) ^ 2 * (2 * (((2 * k : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ))
        = 8 * (((2 * k : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ) := by ring
      _ ≤ 8 * (c * (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinner (by norm_num)) (by positivity)
      _ = (L ^ 2)⁻¹ / 4 ^ 2 := by dsimp [c]; field_simp [(by positivity : (n : ℝ) ≠ 0)]; ring
  have hn_uexp : Real.exp (-2 * (n : ℝ) * ((ε * s / 2) ^ q / 4) ^ 2) ≤ δ / 2 := by
    have hlog2δ_nn : 0 ≤ Real.log (2 / δ) :=
      Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
    have hlog2δ : Real.log (2 / δ) ≤ Real.log (4 / δ) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hδ₀.le)
    have hlog_le_sum : Real.log (2 / δ) ≤
        2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * L ^ 2 + 1) + Real.log (4 / δ) + 1 := by
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * (k : ℝ)) hlog_big]
    have h1 : 256 * L ^ 2 * Real.log (2 / δ) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog_le_sum (by positivity)).trans hn_ge_raw
    have h32 : 32 * (L ^ 2 * Real.log (2 / δ)) ≤ 256 * L ^ 2 * Real.log (2 / δ) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ L ^ 2) hlog2δ_nn]
    have h_div : Real.log (2 / δ) ≤ (n : ℝ) / (8 * L ^ 2) := (le_div_iff₀ (by positivity)).mpr
      (by linarith)
    have hlog_inv : Real.log (δ / 2) = -Real.log (2 / δ) := by rw [← Real.log_inv, inv_div]
    calc Real.exp (-2 * (n : ℝ) * ((ε * s / 2) ^ q / 4) ^ 2)
        = Real.exp (-((n : ℝ) / (8 * L ^ 2))) := by congr 1; rw [hLinv, div_pow, inv_pow]; ring
      _ ≤ Real.exp (Real.log (δ / 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 2 := Real.exp_log (by positivity)
  exact ⟨hn_pos, hn_cheb, hn_exp, hn_rad, hn_uexp⟩

/-- Realizable VC sample-complexity event for positive draws supported on `SStar`: with probability
at least `1 - δ₀`, all `n` draws lie in `SStar` and every hypothesis in `unionOfIntervalsClass k`
consistent with the sample has missing mass `νPos.real (SStar \ H) ≤ ε₀`. -/
theorem exists_posCond_goodEvent (νPos : Measure ℝ) [IsProbabilityMeasure νPos]
    {k n : ℕ} {SStar : Set ℝ} (hS_int : IsUnionOfIntervals k SStar)
    (hS_compl : νPos SStarᶜ = 0) {ε₀ δ₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (hn_pos : 1 ≤ n) (hn_cheb : 8 ≤ (n : ℝ) * ε₀)
    (hn_exp : 2 * (((2 * n + 1 : ℕ) : ℝ) ^ (2 * k)) *
      Real.exp (-(Real.log 2 / 2) * (n : ℝ) * ε₀) ≤ δ₀) :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      1 - δ₀ ≤ (Measure.pi fun _ : Fin n ↦ νPos).real E ∧
      ∀ P ∈ E, (∀ i : Fin n, P i ∈ SStar) ∧
        ∀ H ∈ unionOfIntervalsClass k, (∀ i : Fin n, P i ∈ H) → νPos.real (SStar \ H) ≤ ε₀ := by
  have hS_m := hS_int.measurableSet
  obtain ⟨ℋ₀, hsub, hcnt, hlim⟩ := exists_countable_approx_unionOfIntervalsClass k
  have hvc_diff : HasVCDimLe ((fun H ↦ SStar \ H) '' unionOfIntervalsClass k) (2 * k) := by
    intro A hA hsh
    refine hasVCDimLe_unionOfIntervalsClass k A hA fun T hT ↦ ?_
    have hA_sub : (↑A : Set ℝ) ⊆ SStar := fun a ha ↦ by
      obtain ⟨_, ⟨H', _, rfl⟩, hA_eq⟩ := hsh Subset.rfl
      exact (hA_eq.symm ▸ ha).2.1
    obtain ⟨_, ⟨H, hH, rfl⟩, hs⟩ := hsh (T := ↑A \ T) Set.sdiff_subset
    refine ⟨H, hH, Set.ext fun a ↦ ⟨fun ⟨haA, haH⟩ ↦ ?_, fun haT ↦ ⟨hT haT, ?_⟩⟩⟩
    · by_contra haT
      have hm : a ∈ (↑A : Set ℝ) \ T := ⟨haA, haT⟩
      rw [← hs] at hm; exact hm.2.2 haH
    · by_contra haH
      have hm : a ∈ (↑A : Set ℝ) ∩ (SStar \ H) := ⟨hT haT, hA_sub (hT haT), haH⟩
      rw [hs] at hm; exact hm.2 haT
  obtain ⟨E₀, hE₀_m, hE₀_prob, hE₀_good⟩ := measureReal_realizable_vc_le νPos hvc_diff
    (by rintro _ ⟨H, hH, rfl⟩; exact hS_m.diff (IsUnionOfIntervals.measurableSet hH))
    ⟨(fun H ↦ SStar \ H) '' ℋ₀, Set.image_mono hsub, hcnt.image _, fun C ⟨H, hH, hEq⟩ ↦ by
      obtain ⟨u, hu, hev⟩ := hlim H hH
      exact ⟨fun m ↦ SStar \ u m, fun m ↦ ⟨u m, hu m, rfl⟩, fun z ↦ (hev z).mono fun m hm ↦ by
        rw [← hEq]; exact and_congr_right fun _ ↦ not_congr hm⟩⟩
    hε₀ hε₁ hn_pos hn_cheb hn_exp
  let AllS : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ SStar
  have hAll_m : MeasurableSet AllS := MeasurableSet.univ_pi fun _ ↦ hS_m
  have hAll_one : (Measure.pi fun _ : Fin n ↦ νPos) AllS = 1 := by
    have hS1 : νPos SStar = 1 := by
      have := prob_compl_eq_one_sub hS_m (μ := νPos)
      rw [hS_compl] at this
      exact (tsub_eq_zero_iff_le.mp this.symm |>.antisymm prob_le_one).symm
    rw [Measure.pi_pi, Finset.prod_eq_one fun _ _ ↦ hS1]
  have hAll_compl : (Measure.pi fun _ : Fin n ↦ νPos) AllSᶜ = 0 := by
    rw [prob_compl_eq_one_sub hAll_m, hAll_one, tsub_self]
  refine ⟨E₀ ∩ AllS, hE₀_m.inter hAll_m, ?_, fun P ⟨hP0, hPA⟩ ↦ ⟨fun i ↦ hPA i trivial,
    fun H hH hHP ↦ hE₀_good P hP0 (SStar \ H) ⟨H, hH, rfl⟩
      (Set.disjoint_left.mpr fun _ ⟨_, hxH⟩ ⟨i, hi⟩ ↦ hxH (hi ▸ hHP i))⟩⟩
  have hnull : (Measure.pi fun _ : Fin n ↦ νPos) (E₀ \ (E₀ ∩ AllS)) = 0 :=
    measure_mono_null (t := AllSᶜ) (fun _ hx hxA ↦ hx.2 ⟨hx.1, hxA⟩) hAll_compl
  have heq : (Measure.pi fun _ : Fin n ↦ νPos) (E₀ ∩ AllS) =
      (Measure.pi fun _ : Fin n ↦ νPos) E₀ := by
    have hu := measure_union (μ := Measure.pi fun _ : Fin n ↦ νPos)
      (s₁ := E₀ ∩ AllS) (s₂ := E₀ \ (E₀ ∩ AllS))
      disjoint_sdiff_self_right (hE₀_m.diff (hE₀_m.inter hAll_m))
    rw [Set.union_sdiff_cancel Set.inter_subset_left, hnull, add_zero] at hu; exact hu.symm
  simpa [Measure.real_def, heq] using hE₀_prob

/-- **Two-Measure Positive/Unlabeled Set-Learning Guarantee**:
If $\mu$ is $(s, q)$-smooth with respect to $\mu_{\mathrm{target}}$, $S^\star$ is a union of at
most $k \ge 1$ intervals with $\mu_{\mathrm{pos}}(S^\star) > 0$, and $\mu_{\mathrm{target}}(A)
\le \frac{1}{\alpha} \mu_{\mathrm{pos}}(A)$ for measurable $A \subseteq \mathbb{R}$ ($0 < \alpha
\le 1$), then running `greedyUnionOfIntervals` on $n \ge
\mathrm{setLearningSampleSize}(k, s, q, \alpha \varepsilon, \delta)$ i.i.d. positive draws from
$\mu_{\mathrm{pos}}[\cdot \mid S^\star]$ and $n$ i.i.d. unlabeled draws from $\mu$ with
$r = \mathrm{setLearningNumRemoved}(k, s, q, \varepsilon)$ achieves
$\mu_{\mathrm{target}}(\hat{S} \triangle S^\star) \le \varepsilon$ w.p. $\ge 1 - \delta$. -/
theorem measureReal_greedyUnionOfIntervals_twoMeasure_symmDiff_le
    (μ μPos μTarget : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μPos]
    [IsProbabilityMeasure μTarget] {s q : ℝ} (hsmooth : IsSmoothDistribution s q μ μTarget)
    {k : ℕ} (hk : 1 ≤ k) {SStar : Set ℝ} (hS_int : IsUnionOfIntervals k SStar)
    (hS_pos : 0 < μPos.real SStar) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hdom : ∀ A : Set ℝ, MeasurableSet A → μTarget.real A ≤ (1 / α) * μPos.real A)
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {n : ℕ} (hn : setLearningSampleSize k s q (α * ε) δ ≤ n) :
    ∃ E : Set ((Fin n → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
      1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μPos[|SStar]).prod
        (Measure.pi fun _ : Fin n ↦ μ)).real E ∧
      ∀ p ∈ E,
        μTarget.real (symmDiff (greedyUnionOfIntervals (setLearningNumRemoved k s q ε) p.1 p.2)
          SStar) ≤ ε ∧
        IsUnionOfClosedIntervals (setLearningNumRemoved k s q ε + 1)
          (greedyUnionOfIntervals (setLearningNumRemoved k s q ε) p.1 p.2) := by
  rcases hsmooth with ⟨hs0, hs1, hq1, hsm⟩
  have hS_m := hS_int.measurableSet
  have hS_ne : μPos SStar ≠ 0 := fun h0 ↦ by simp [Measure.real_def, h0] at hS_pos
  have instCond : IsProbabilityMeasure μPos[|SStar] := cond_isProbabilityMeasure hS_ne
  have hαε₀ : 0 < α * ε := mul_pos hα₀ hε₀
  have hαε₁ : α * ε < 1 / 2 := by nlinarith
  obtain ⟨hn_pos, hn_cheb', hn_exp', hn_rad', hn_uexp'⟩ :=
    setLearningSampleSize_bounds hk hs0 hs1 hq1 hαε₀ hαε₁ hδ₀ hδ₁ hn
  let T := piuTimeHorizon s q ε; let T' := piuTimeHorizon s q (α * ε)
  have hT_pos : 1 ≤ T := Nat.ceil_pos.mpr (by positivity)
  have hmul_εs : α * ε * s ≤ ε * s := by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hα₁ (by positivity)).trans_eq (one_mul _)
  have hT_le_T' : (T : ℝ) ≤ (T' : ℝ) := by
    dsimp only [T, T']; rw [piuTimeHorizon_def, piuTimeHorizon_def]
    exact Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left zero_le_two (by positivity) hmul_εs) (by positivity))
      zero_le_two))
  have hε_pos_ge : α * ε / (2 * (T' : ℝ)) ≤ α * ε / (2 * (T : ℝ)) :=
    div_le_div_of_nonneg_left hαε₀.le (by positivity) (by linarith)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  have hε_pos_le1 : α * ε / (2 * (T : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have hexp_mon : Real.exp (-(Real.log 2 / 2) * (n : ℝ) * (α * ε / (2 * (T : ℝ)))) ≤
      Real.exp (-(Real.log 2 / 2) * (n : ℝ) * (α * ε / (2 * (T' : ℝ)))) := by
    refine Real.exp_le_exp.mpr ?_
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    calc -(Real.log 2 / 2) * (n : ℝ) * (α * ε / (2 * (T : ℝ)))
        = -((Real.log 2 / 2) * (n : ℝ) * (α * ε / (2 * (T : ℝ)))) := by ring
      _ ≤ -((Real.log 2 / 2) * (n : ℝ) * (α * ε / (2 * (T' : ℝ)))) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hε_pos_ge (by positivity))
      _ = -(Real.log 2 / 2) * (n : ℝ) * (α * ε / (2 * (T' : ℝ))) := by ring
  obtain ⟨E_P, hEP_m, hEP_prob, hEP_good⟩ := exists_posCond_goodEvent μPos[|SStar] hS_int
    (by rw [ProbabilityTheory.cond_apply hS_m]; simp) (by positivity) hε_pos_le1
    hn_pos (hn_cheb'.trans (mul_le_mul_of_nonneg_left hε_pos_ge (Nat.cast_nonneg n)))
    ((mul_le_mul_of_nonneg_left hexp_mon (by positivity)).trans hn_exp')
  have ht_le : (α * ε * s / 2) ^ q / 4 ≤ (ε * s / 2) ^ q / 4 :=
    div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hmul_εs zero_le_two)
        (by positivity)) (by norm_num)
  obtain ⟨E_U, hEU_m, hEU_prob, hEU_good⟩ :=
    measureReal_forall_unionOfIntervals_abs_empirical_sub_le μ (m := k) hn_pos
      (t := (ε * s / 2) ^ q / 4) (by positivity)
  have hEU_ge : 1 - δ / 2 ≤ (Measure.pi fun _ : Fin n ↦ μ).real E_U := by
    have hexp_le : Real.exp (-2 * (n : ℝ) * ((ε * s / 2) ^ q / 4) ^ 2) ≤ δ / 2 :=
      (Real.exp_le_exp.mpr (by
        have hsq := pow_le_pow_left₀ (by positivity) ht_le 2
        nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans hn_uexp'
    linarith
  refine ⟨E_P ×ˢ E_U, hEP_m.prod hEU_m, ?_, fun ⟨P, U⟩ ⟨hPg, hUg⟩ ↦ ?_⟩
  · rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
      ← Measure.real_def]
    nlinarith [show (0 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ μPos[|SStar]).real E_P from
        measureReal_nonneg,
      show (Measure.pi fun _ : Fin n ↦ μPos[|SStar]).real E_P ≤ 1 from measureReal_le_one,
      show (0 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ μ).real E_U from measureReal_nonneg,
      show (Measure.pi fun _ : Fin n ↦ μ).real E_U ≤ 1 from measureReal_le_one]
  · obtain ⟨hPr, hPs⟩ := hEP_good P hPg
    refine greedyUnionOfIntervals_symmDiff_le_of_good μ μTarget ⟨hs0, hs1, hq1, hsm⟩ hk hS_int
      hε₀ hn_pos hPr (fun H hH hHP ↦ ?_) (fun B hB ↦ ?_)
    · have hHm := IsUnionOfIntervals.measurableSet hH
      have hcond_eq : μPos.real (SStar \ H) =
          μPos.real SStar * (μPos[|SStar]).real (SStar \ H) := by
        rw [Measure.real_def (s := SStar \ H) (μ := μPos[|SStar]),
          ProbabilityTheory.cond_apply hS_m, Set.inter_eq_self_of_subset_right Set.sdiff_subset,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def,
          ← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul]
      have hpos_le : μPos.real (SStar \ H) ≤ α * ε / (2 * (T : ℝ)) := by
        rw [hcond_eq]
        exact (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one).trans (hPs H hH hHP)
      exact ((hdom (SStar \ H) (hS_m.diff hHm)).trans
        (mul_le_mul_of_nonneg_left hpos_le (by positivity))).trans_eq
        (by dsimp [T]; field_simp [hα₀.ne'])
    · have hd := (abs_le.mp (hEU_good U hUg B hB)).1
      linarith [hn_rad', ht_le]

/-- Conditional-domination specialization: when $\mu_{\mathrm{target}}(A) \le \nu_{\mathrm{pos}}(A)$
for every measurable $A \subseteq S^\star$ and $\nu_{\mathrm{pos}}((S^\star)^c) = 0$,
`greedyUnionOfIntervals` achieves error $\le \varepsilon$ w.p. $\ge 1 - \delta$ for
$n \ge \mathrm{setLearningSampleSize}(k, s, q, \varepsilon, \delta)$ with zero $1/\alpha$ loss. -/
theorem measureReal_greedyUnionOfIntervals_condDom_symmDiff_le
    (μ νPos μTarget : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure νPos]
    [IsProbabilityMeasure μTarget] {s q : ℝ} (hsmooth : IsSmoothDistribution s q μ μTarget)
    {k : ℕ} (hk : 1 ≤ k) {SStar : Set ℝ} (hS_int : IsUnionOfIntervals k SStar)
    (hS_compl : νPos SStarᶜ = 0)
    (hdom : ∀ A : Set ℝ, MeasurableSet A → A ⊆ SStar → μTarget.real A ≤ νPos.real A)
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {n : ℕ} (hn : setLearningSampleSize k s q ε δ ≤ n) :
    ∃ E : Set ((Fin n → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
      1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ νPos).prod
        (Measure.pi fun _ : Fin n ↦ μ)).real E ∧
      ∀ p ∈ E,
        μTarget.real (symmDiff (greedyUnionOfIntervals (setLearningNumRemoved k s q ε) p.1 p.2)
          SStar) ≤ ε ∧
        IsUnionOfClosedIntervals (setLearningNumRemoved k s q ε + 1)
          (greedyUnionOfIntervals (setLearningNumRemoved k s q ε) p.1 p.2) := by
  rcases hsmooth with ⟨hs0, hs1, hq1, hsm⟩
  obtain ⟨hn_pos, hn_cheb, hn_exp, hn_rad, hn_uexp⟩ :=
    setLearningSampleSize_bounds hk hs0 hs1 hq1 hε₀ hε₁ hδ₀ hδ₁ hn
  let T := piuTimeHorizon s q ε
  have hT_pos : 1 ≤ T := Nat.ceil_pos.mpr (by positivity)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  have hε_le1 : ε / (2 * (T : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨E_P, hEP_m, hEP_prob, hEP_good⟩ := exists_posCond_goodEvent νPos hS_int hS_compl
    (by positivity) hε_le1 hn_pos hn_cheb hn_exp
  obtain ⟨E_U, hEU_m, hEU_prob, hEU_good⟩ :=
    measureReal_forall_unionOfIntervals_abs_empirical_sub_le μ (m := k) hn_pos
      (t := (ε * s / 2) ^ q / 4) (by positivity)
  refine ⟨E_P ×ˢ E_U, hEP_m.prod hEU_m, ?_, fun ⟨P, U⟩ ⟨hPg, hUg⟩ ↦ ?_⟩
  · have hEU_ge : 1 - δ / 2 ≤ (Measure.pi fun _ : Fin n ↦ μ).real E_U := by linarith
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
      ← Measure.real_def]
    nlinarith [show (0 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ νPos).real E_P from measureReal_nonneg,
      show (Measure.pi fun _ : Fin n ↦ νPos).real E_P ≤ 1 from measureReal_le_one,
      show (0 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ μ).real E_U from measureReal_nonneg,
      show (Measure.pi fun _ : Fin n ↦ μ).real E_U ≤ 1 from measureReal_le_one]
  · obtain ⟨hPr, hPs⟩ := hEP_good P hPg
    exact greedyUnionOfIntervals_symmDiff_le_of_good μ μTarget ⟨hs0, hs1, hq1, hsm⟩ hk hS_int
      hε₀ hn_pos hPr (fun H hH hHP ↦ (hdom (SStar \ H)
        (hS_int.measurableSet.diff (IsUnionOfIntervals.measurableSet hH)) Set.sdiff_subset).trans
        (hPs H hH hHP)) (fun B hB ↦ by linarith [(abs_le.mp (hEU_good U hUg B hB)).1, hn_rad])

end GreedyTwoMeasureTransfer

end Papers.arxiv_2602_12534

end
