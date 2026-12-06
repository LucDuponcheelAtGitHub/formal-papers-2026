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

public import PaperLib.Dynamics.Ergodic.ProgressiveCubeMeasure
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Sums of Blocks from a Density Ramsey Family

This module formalizes Section 10 (`sections/integers_B.tex`) of Shisheng Li
and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), answering Question 3.31 and Question §3.6(a) of Kra, Moreira, Richter, and
Robertson (2024) affirmatively with strictly ordered blocks and simultaneous sum lengths
`1 ≤ m ≤ k`:

* **Upper Banach density equivalence (`ubd_eq_upperBanachDensityNat`)**: exact agreement between
  the window-`limsup` formula `\limsup_{N \to \infty} \sup_{M \ge 0} |A \cap (M, M + N]| / N` and
  canonical `Dynamics.upperBanachDensityNat A`.
* **Følner sequence lemmas (`lem_folner`, `lem_intersect`)**: divergence of `|Φ_N|`, comparison
  `\overline{d}_Φ(K) ≤ d^*(K)`, and Bergelson's intersectivity lemma
  along a Følner sequence.
* **Dynamical input (`prop_dyn`)**: open-box progressive cube return systems derived from the
  Kra–Moreira–Richter–Robertson progressive cube measure theorem
  (`PaperLib.MeasureTheory.kmrr_exists_folner_progressive_system`) and open-box correlation
  progressivity (`PaperLib.MeasureTheory.IsFolnerProgressiveMeasure.liminf_open_box_pos`).
* **Ordered block sums (`thm_dR`, `cor_331`, `question_3_31`, `question_3_6a`)**: inductive
  construction of nested product boxes and density Ramsey blocks, the reverse-index orbit chain
  argument, shift promotion from `t ≥ 0` to `t ≥ 1`, and positive resolutions of Question 3.31 and
  Question §3.6(a).

## Main declarations

* `Papers.arxiv_2610_39637.windowMaxIocCount`,
  `Papers.arxiv_2610_39637.windowUpperBanachDensity`,
  `Papers.arxiv_2610_39637.ubd_eq_upperBanachDensityNat`: bridge from `(M, M + N]` window
  `limsup` to `Dynamics.upperBanachDensityNat`.
* `Papers.arxiv_2610_39637.folnerRelDensity`, `Papers.arxiv_2610_39637.upperFolnerDensity`,
  `Papers.arxiv_2610_39637.lem_folner`, `Papers.arxiv_2610_39637.lem_intersect`: Følner upper
  density bound and Følner intersectivity lemma.
* `Papers.arxiv_2610_39637.shiftSet`, `Papers.arxiv_2610_39637.IsDensityRamsey`,
  `Papers.arxiv_2610_39637.prop_dyn`: shifted positive-integer sets, density Ramsey families,
  and progressive open-box dynamical systems.
* `Papers.arxiv_2610_39637.thm_dR`, `Papers.arxiv_2610_39637.cor_331`,
  `Papers.arxiv_2610_39637.question_3_31`, `Papers.arxiv_2610_39637.question_3_6a`: ordered
  multi-block sums and resolutions of Questions 3.31 and §3.6(a).

## Source correspondence

* `sections/integers_B.tex` (`\label{IB:sec:q331}`, lines 1–306):
  * Lines 18–27: `windowMaxIocCount`, `windowUpperBanachDensity`, `ubd_eq_upperBanachDensityNat`,
    `shiftSet`, `IsDensityRamsey`.
  * `\label{IB:q:331}` (lines 38–44): `question_3_31`.
  * `\label{IB:q:36a}` (lines 49–55): `question_3_6a`.
  * `\label{IB:thm:dR}` (lines 61–70, 239–300): `thm_dR`.
  * `\label{IB:cor:331}` (lines 72–82): `cor_331`, `question_3_31`, `question_3_6a`.
  * `\label{IB:lem:folner}` (lines 107–125): `lem_folner`,
    `upperFolnerDensity_le_upperBanachDensityNat`.
  * `\label{IB:lem:intersect}` (lines 133–155): `lem_intersect`.
  * `\label{IB:prop:dyn}` (lines 163–237): `prop_dyn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Upper Banach Density Bridge and Følner Upper Density -/

section FolnerAndBanachDensity

/-- Maximal cardinality `\sup_{M \ge 0} |A \cap (M, M + N]|` over intervals
`{M + 1, ..., M + N}` of length `N`. -/
noncomputable def windowMaxIocCount (A : Set ℕ) (N : ℕ) : ℕ :=
  sSup (Set.range fun M : ℕ ↦ (A ∩ Set.Ioc M (M + N)).ncard)

lemma windowMaxIocCount_def (A : Set ℕ) (N : ℕ) :
    windowMaxIocCount A N = sSup (Set.range fun M : ℕ ↦ (A ∩ Set.Ioc M (M + N)).ncard) :=
  rfl

/-- Window-`limsup` formulation `\limsup_{N \to \infty} \sup_{M \ge 0} |A \cap (M, M + N]| / N`
of upper Banach density on `ℕ_{≥ 1}`. -/
noncomputable def windowUpperBanachDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (fun N : ℕ ↦ (windowMaxIocCount A N : ℝ) / (N : ℝ)) Filter.atTop

lemma windowUpperBanachDensity_def (A : Set ℕ) :
    windowUpperBanachDensity A =
      Filter.limsup (fun N : ℕ ↦ (windowMaxIocCount A N : ℝ) / (N : ℝ)) Filter.atTop :=
  rfl

/-- Shifting the left endpoint by `1` identifies `(M, M + N]` with `[M + 1, M + 1 + N)`, so
`windowMaxIocCount A N` agrees identically with `Dynamics.posMaxNatIntervalCount A N`. -/
theorem windowMaxIocCount_eq_posMaxNatIntervalCount (A : Set ℕ) (N : ℕ) :
    windowMaxIocCount A N = Dynamics.posMaxNatIntervalCount A N := by
  rw [windowMaxIocCount_def, Dynamics.posMaxNatIntervalCount_def]
  congr 1
  ext c
  simp only [Set.mem_range, Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨M, rfl⟩
    refine ⟨M + 1, by omega, ?_⟩
    rw [Dynamics.natIntervalCount_eq_ncard]
    congr 2
    ext x
    simp only [Set.mem_Ico, Set.mem_Ioc]
    omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k - 1, ?_⟩
    rw [Dynamics.natIntervalCount_eq_ncard]
    congr 2
    ext x
    simp only [Set.mem_Ico, Set.mem_Ioc]
    omega

/-- **Exact upper Banach density bridge**: the `(M, M + N]` window-`limsup` formulation
`windowUpperBanachDensity A` equals `Dynamics.upperBanachDensityNat A` for every `A : Set ℕ`. -/
theorem ubd_eq_upperBanachDensityNat (A : Set ℕ) :
    windowUpperBanachDensity A = Dynamics.upperBanachDensityNat A := by
  rw [windowUpperBanachDensity_def]
  simp_rw [windowMaxIocCount_eq_posMaxNatIntervalCount]
  exact (Dynamics.tendsto_posMaxNatIntervalCount_div A).limsup_eq

/-- Relative density `|K ∩ F| / |F|` of a subset `K : Set ℕ` inside a finite window
`F : Finset ℕ`. -/
noncomputable def folnerRelDensity (F : Finset ℕ) (K : Set ℕ) : ℝ :=
  ((K ∩ (F : Set ℕ)).ncard : ℝ) / (F.card : ℝ)

lemma folnerRelDensity_def (F : Finset ℕ) (K : Set ℕ) :
    folnerRelDensity F K = ((K ∩ (F : Set ℕ)).ncard : ℝ) / (F.card : ℝ) :=
  rfl

/-- Upper density `\overline{d}_Φ(K) = \limsup_{N \to \infty} |K \cap Φ_N| / |Φ_N|` of `K : Set ℕ`
along a sequence `Φ : ℕ → Finset ℕ`. -/
noncomputable def upperFolnerDensity (Φ : ℕ → Finset ℕ) (K : Set ℕ) : ℝ :=
  Filter.limsup (fun N : ℕ ↦ folnerRelDensity (Φ N) K) Filter.atTop

lemma upperFolnerDensity_def (Φ : ℕ → Finset ℕ) (K : Set ℕ) :
    upperFolnerDensity Φ K =
      Filter.limsup (fun N : ℕ ↦ folnerRelDensity (Φ N) K) Filter.atTop :=
  rfl

private lemma ncard_inter_coe_eq_card_filter (F : Finset ℕ) (K : Set ℕ) [DecidablePred (· ∈ K)] :
    (K ∩ (F : Set ℕ)).ncard = (F.filter (· ∈ K)).card := by
  have hset : K ∩ (F : Set ℕ) = (((F.filter (· ∈ K)) : Finset ℕ) : Set ℕ) := by
    ext x
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset]

private lemma folnerRelDensity_nonneg (F : Finset ℕ) (K : Set ℕ) : 0 ≤ folnerRelDensity F K := by
  rw [folnerRelDensity_def]
  positivity

private lemma folnerRelDensity_le_one (F : Finset ℕ) (K : Set ℕ) : folnerRelDensity F K ≤ 1 := by
  classical
  rw [folnerRelDensity_def, ncard_inter_coe_eq_card_filter]
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast Finset.card_filter_le F (· ∈ K)

private lemma isBoundedUnder_le_one {u : ℕ → ℝ} (h : ∀ n : ℕ, u n ≤ 1) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
  Filter.isBoundedUnder_of ⟨1, h⟩

private lemma isCoboundedUnder_nonneg {u : ℕ → ℝ} (h : ∀ n : ℕ, 0 ≤ u n) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
  (Filter.isBoundedUnder_of ⟨0, h⟩).isCoboundedUnder_le

private lemma upperFolnerDensity_nonneg (Φ : ℕ → Finset ℕ) (K : Set ℕ) :
    0 ≤ upperFolnerDensity Φ K := by
  rw [upperFolnerDensity_def]
  exact Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall fun N ↦ folnerRelDensity_nonneg (Φ N) K)
    (isBoundedUnder_le_one fun N ↦ folnerRelDensity_le_one (Φ N) K)

private lemma limsup_le_of_eventually_le_add {u e : ℕ → ℝ} {c : ℝ} (hu0 : ∀ n : ℕ, 0 ≤ u n)
    (h : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ c + e n) (he : Filter.Tendsto e Filter.atTop (𝓝 0)) :
    Filter.limsup u Filter.atTop ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine Filter.limsup_le_of_le (isCoboundedUnder_nonneg hu0) ?_
  filter_upwards [h, he.eventually (gt_mem_nhds hε)] with n h1 h2
  linarith

/-! ### 2. Følner Sequence Divergence and Upper Density Comparison -/

private lemma tendsto_sdiff_div_of_isNatFolnerSeq {Φ : ℕ → Finset ℕ}
    (hΦ : PaperLib.MeasureTheory.IsNatFolnerSeq Φ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((Φ N \ (Φ N).image (· + 1)).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (𝓝 0) := by
  have hsub : Filter.Tendsto
      (fun N : ℕ ↦ 1 - (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hΦ.tendsto_inter_div
  refine hsub.congr fun N ↦ ?_
  have hpos : (0 : ℝ) < ((Φ N).card : ℝ) := Nat.cast_pos.mpr (hΦ.nonempty N).card_pos
  have heq_card := Finset.card_sdiff_add_card_inter (Φ N) ((Φ N).image (· + 1))
  rw [Finset.inter_comm] at heq_card
  have heq_real : ((Φ N \ (Φ N).image (· + 1)).card : ℝ) =
      ((Φ N).card : ℝ) - (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) := by
    have hcast : ((Φ N \ (Φ N).image (· + 1)).card : ℝ) +
        (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) = ((Φ N).card : ℝ) := by
      exact_mod_cast heq_card
    linarith
  rw [heq_real]
  field_simp

private lemma tendsto_inv_card_of_isNatFolnerSeq {Φ : ℕ → Finset ℕ}
    (hΦ : PaperLib.MeasureTheory.IsNatFolnerSeq Φ) :
    Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((Φ N).card : ℝ)) Filter.atTop (𝓝 0) := by
  have hcard := hΦ.tendsto_card_atTop
  exact tendsto_one_div_atTop_nhds_zero_nat.comp hcard

private lemma card_sdiff_image_add_le (F : Finset ℕ) (h : ℕ) :
    (F \ F.image (· + h)).card ≤ h * (F \ F.image (· + 1)).card := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hsub : F \ F.image (· + (h + 1)) ⊆
        (F \ F.image (· + h)) ∪ (F \ F.image (· + 1)).image (· + h) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      by_cases hx' : x ∈ F.image (· + h)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
        refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy, fun hy1 ↦ ?_⟩, rfl⟩)
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy1
        exact hx.2 (Finset.mem_image.mpr ⟨z, hz, by omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx.1, hx'⟩)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    refine (Nat.add_le_add ih Finset.card_image_le).trans ?_
    rw [Nat.add_mul, Nat.one_mul]

private lemma card_filter_le_shift_add_sdiff (F : Finset ℕ) (K : Set ℕ) [DecidablePred (· ∈ K)]
    (h : ℕ) :
    (F.filter (· ∈ K)).card ≤
      (F.filter (fun n ↦ n + h ∈ K)).card + (F \ F.image (· + h)).card := by
  have hsub : F.filter (· ∈ K) ⊆
      (F.filter (fun n ↦ n + h ∈ K)).image (· + h) ∪ (F \ F.image (· + h)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_cases hx' : x ∈ F.image (· + h)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hx.2⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.1, hx'⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le le_rfl))

private lemma sum_card_shift_eq_sum_natIntervalCount (F : Finset ℕ) (K : Set ℕ)
    [DecidablePred (· ∈ K)] (L : ℕ) :
    ∑ h ∈ Finset.Ioc 0 L, (F.filter (fun n ↦ n + h ∈ K)).card =
      ∑ n ∈ F, Dynamics.natIntervalCount K (n + 1) L := by
  have hcnt : ∀ n : ℕ, Dynamics.natIntervalCount K (n + 1) L =
      ((Finset.Ioc 0 L).filter (fun h ↦ n + h ∈ K)).card := fun n ↦ by
    rw [Dynamics.natIntervalCount_def]
    refine Finset.card_bij (fun x _ ↦ x - n) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have heq : n + (x - n) = x := by omega
      rw [heq]
      exact hx.2
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
      omega
    · intro h hh
      rw [Finset.mem_filter, Finset.mem_Ioc] at hh
      refine ⟨n + h, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hh.2⟩
  simp_rw [hcnt, Finset.card_filter]
  exact Finset.sum_comm

private lemma ncard_inter_le_posMaxNatIntervalCount (F : Finset ℕ) (K : Set ℕ) {L : ℕ}
    (hL : 1 ≤ L) :
    ((K ∩ (F : Set ℕ)).ncard : ℝ) ≤
      (F.card : ℝ) * ((Dynamics.posMaxNatIntervalCount K L : ℝ) / (L : ℝ)) +
        (L : ℝ) * ((F \ F.image (· + 1)).card : ℝ) := by
  classical
  rw [ncard_inter_coe_eq_card_filter]
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h1 : (L : ℝ) * ((F.filter (· ∈ K)).card : ℝ) ≤
      ∑ h ∈ Finset.Ioc 0 L,
        (((F.filter (fun n ↦ n + h ∈ K)).card : ℝ) +
          (L : ℝ) * ((F \ F.image (· + 1)).card : ℝ)) := by
    have hlhs : (L : ℝ) * ((F.filter (· ∈ K)).card : ℝ) =
        ∑ _h ∈ Finset.Ioc 0 L, ((F.filter (· ∈ K)).card : ℝ) := by simp
    rw [hlhs]
    refine Finset.sum_le_sum fun h hh ↦ ?_
    have hhL : h ≤ L := (Finset.mem_Ioc.mp hh).2
    have ha : ((F.filter (· ∈ K)).card : ℝ) ≤
        ((F.filter (fun n ↦ n + h ∈ K)).card : ℝ) + ((F \ F.image (· + h)).card : ℝ) := by
      exact_mod_cast card_filter_le_shift_add_sdiff F K h
    have hb : ((F \ F.image (· + h)).card : ℝ) ≤
        (h : ℝ) * ((F \ F.image (· + 1)).card : ℝ) := by
      exact_mod_cast card_sdiff_image_add_le F h
    have hc : (h : ℝ) * ((F \ F.image (· + 1)).card : ℝ) ≤
        (L : ℝ) * ((F \ F.image (· + 1)).card : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhL) (Nat.cast_nonneg _)
    linarith
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ h ∈ Finset.Ioc 0 L, ((F.filter (fun n ↦ n + h ∈ K)).card : ℝ) ≤
      (F.card : ℝ) * (Dynamics.posMaxNatIntervalCount K L : ℝ) := by
    have hsum_eq : ∑ h ∈ Finset.Ioc 0 L, ((F.filter (fun n ↦ n + h ∈ K)).card : ℝ) =
        ∑ n ∈ F, (Dynamics.natIntervalCount K (n + 1) L : ℝ) := by
      exact_mod_cast sum_card_shift_eq_sum_natIntervalCount F K L
    rw [hsum_eq]
    calc ∑ n ∈ F, (Dynamics.natIntervalCount K (n + 1) L : ℝ)
        ≤ ∑ _n ∈ F, (Dynamics.posMaxNatIntervalCount K L : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ Nat.cast_le.mpr
            (Dynamics.natIntervalCount_le_posMaxNatIntervalCount (by omega) L)
      _ = (F.card : ℝ) * (Dynamics.posMaxNatIntervalCount K L : ℝ) := by simp
  have h3 : ∑ _h ∈ Finset.Ioc 0 L, (L : ℝ) * ((F \ F.image (· + 1)).card : ℝ) =
      (L : ℝ) * ((L : ℝ) * ((F \ F.image (· + 1)).card : ℝ)) := by simp
  rw [h3] at h1
  have hmul : (L : ℝ) * ((F.filter (· ∈ K)).card : ℝ) ≤
      (L : ℝ) * ((F.card : ℝ) * ((Dynamics.posMaxNatIntervalCount K L : ℝ) / (L : ℝ)) +
        (L : ℝ) * ((F \ F.image (· + 1)).card : ℝ)) := by
    have hcancel :
        (L : ℝ) * ((F.card : ℝ) * ((Dynamics.posMaxNatIntervalCount K L : ℝ) / (L : ℝ))) =
          (F.card : ℝ) * (Dynamics.posMaxNatIntervalCount K L : ℝ) := by
      field_simp [hLpos.ne']
    linarith
  exact le_of_mul_le_mul_left hmul hLpos

/-- For every Følner sequence `Φ` in `ℕ_{≥ 1}` and every `K : Set ℕ`, the upper density of `K`
along `Φ` is bounded above by `Dynamics.upperBanachDensityNat K`. -/
theorem upperFolnerDensity_le_upperBanachDensityNat {Φ : ℕ → Finset ℕ}
    (hΦ : PaperLib.MeasureTheory.IsNatFolnerSeq Φ) (K : Set ℕ) :
    upperFolnerDensity Φ K ≤ Dynamics.upperBanachDensityNat K := by
  have hL_bound : ∀ L : ℕ, 1 ≤ L →
      upperFolnerDensity Φ K ≤ (Dynamics.posMaxNatIntervalCount K L : ℝ) / (L : ℝ) := by
    intro L hL
    have herr : Filter.Tendsto
        (fun N : ℕ ↦ (L : ℝ) * (((Φ N \ (Φ N).image (· + 1)).card : ℝ) / ((Φ N).card : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_sdiff_div_of_isNatFolnerSeq hΦ).const_mul (L : ℝ)
    refine limsup_le_of_eventually_le_add (fun N ↦ folnerRelDensity_nonneg (Φ N) K)
      (Filter.Eventually.of_forall fun N ↦ ?_) herr
    have hpos : (0 : ℝ) < ((Φ N).card : ℝ) := Nat.cast_pos.mpr (hΦ.nonempty N).card_pos
    have hncard := ncard_inter_le_posMaxNatIntervalCount (Φ N) K hL
    rw [folnerRelDensity_def, div_le_iff₀ hpos]
    calc ((K ∩ (Φ N : Set ℕ)).ncard : ℝ)
        ≤ ((Φ N).card : ℝ) * ((Dynamics.posMaxNatIntervalCount K L : ℝ) / (L : ℝ)) +
            (L : ℝ) * ((Φ N \ (Φ N).image (· + 1)).card : ℝ) := hncard
      _ = ((Dynamics.posMaxNatIntervalCount K L : ℝ) / (L : ℝ) +
            (L : ℝ) * (((Φ N \ (Φ N).image (· + 1)).card : ℝ) / ((Φ N).card : ℝ))) *
            ((Φ N).card : ℝ) := by
          field_simp
  exact ge_of_tendsto (Dynamics.tendsto_posMaxNatIntervalCount_div K)
    ((Filter.eventually_ge_atTop 1).mono hL_bound)

/-- **Følner cardinality divergence and upper Banach density comparison**: if `Φ` is a Følner
sequence in `ℕ_{≥ 1}`, then `(Φ N).card → ∞` as `N → ∞` and
`upperFolnerDensity Φ K ≤ Dynamics.upperBanachDensityNat K` for every `K : Set ℕ`. -/
theorem lem_folner {Φ : ℕ → Finset ℕ} (hΦ : PaperLib.MeasureTheory.IsNatFolnerSeq Φ) :
    Filter.Tendsto (fun N : ℕ ↦ (Φ N).card) Filter.atTop Filter.atTop ∧
      ∀ K : Set ℕ, upperFolnerDensity Φ K ≤ Dynamics.upperBanachDensityNat K :=
  ⟨hΦ.tendsto_card_atTop, upperFolnerDensity_le_upperBanachDensityNat hΦ⟩

end FolnerAndBanachDensity

/-! ### 3. Bergelson's Intersectivity Lemma Along a Følner Sequence -/

section FolnerIntersectivity

private lemma ofReal_folnerRelDensity (F : Finset ℕ) (hF : F.Nonempty) (K : Set ℕ)
    [DecidablePred (· ∈ K)] :
    ENNReal.ofReal (folnerRelDensity F K) =
      (F.card : ℝ≥0∞)⁻¹ * ((F.filter (· ∈ K)).card : ℝ≥0∞) := by
  have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  rw [folnerRelDensity_def, ncard_inter_coe_eq_card_filter, ENNReal.ofReal_div_of_pos hpos,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

private lemma ofReal_upperFolnerDensity (Φ : ℕ → Finset ℕ) (K : Set ℕ) :
    ENNReal.ofReal (upperFolnerDensity Φ K) =
      Filter.limsup (fun N : ℕ ↦ ENNReal.ofReal (folnerRelDensity (Φ N) K)) Filter.atTop := by
  rw [upperFolnerDensity_def]
  exact Monotone.map_limsup_of_continuousAt (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h) _
    ENNReal.continuous_ofReal.continuousAt
    (isBoundedUnder_le_one fun N ↦ folnerRelDensity_le_one (Φ N) K)
    (isCoboundedUnder_nonneg fun N ↦ folnerRelDensity_nonneg (Φ N) K)

/-- **Bergelson's intersectivity lemma along a Følner sequence**: let `(Ω, ν)` be a probability
space, `Φ` a Følner sequence in `ℕ_{≥ 1}`, and `R : Set ℕ` with `δ ≤ upperFolnerDensity Φ R`. If
`O n ⊆ Ω` is measurable with `κ ≤ ν.real (O n)` (`0 < κ`) for every `n ∈ R`, then there exists
`K ⊆ R` with `δ * κ ≤ Dynamics.upperBanachDensityNat K` such that `0 < ν (⋂ n ∈ F, O n)` for every
nonempty finite subset `F ⊆ K`. -/
theorem lem_intersect {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {Φ : ℕ → Finset ℕ} (hΦ : PaperLib.MeasureTheory.IsNatFolnerSeq Φ) {R : Set ℕ} {δ κ : ℝ}
    (hR : δ ≤ upperFolnerDensity Φ R) (O : ℕ → Set Ω) (hOm : ∀ n ∈ R, MeasurableSet (O n))
    (hκ : 0 < κ) (hOκ : ∀ n ∈ R, κ ≤ ν.real (O n)) :
    ∃ K ⊆ R, δ * κ ≤ Dynamics.upperBanachDensityNat K ∧
      ∀ F : Finset ℕ, F.Nonempty → (F : Set ℕ) ⊆ K → 0 < ν (⋂ n ∈ F, O n) := by
  classical
  let Z : Set Ω := ⋃ F : Finset ℕ,
    if (F : Set ℕ) ⊆ R ∧ ν (⋂ n ∈ F, O n) = 0 then ⋂ n ∈ F, O n else ∅
  have hZm : MeasurableSet Z := by
    refine MeasurableSet.iUnion fun F ↦ ?_
    split_ifs with h
    · exact Finset.measurableSet_biInter F fun n hn ↦ hOm n (h.1 hn)
    · exact MeasurableSet.empty
  have hZ0 : ν Z = 0 := by
    refine measure_iUnion_null fun F ↦ ?_
    split_ifs with h
    · exact h.2
    · exact measure_empty
  let Kω : Ω → Set ℕ := fun ω ↦ {n : ℕ | n ∈ R ∧ ω ∈ O n \ Z}
  let f : ℕ → Ω → ℝ≥0∞ := fun N ω ↦
    ((Φ N).card : ℝ≥0∞)⁻¹ * ∑ n ∈ (Φ N).filter (· ∈ R), (O n \ Z).indicator 1 ω
  have hfm : ∀ N : ℕ, Measurable (f N) := fun N ↦
    (Finset.measurable_sum _ fun n hn ↦
      measurable_one.indicator ((hOm n (Finset.mem_filter.mp hn).2).diff hZm)).const_mul _
  have hfK : ∀ (N : ℕ) (ω : Ω), f N ω = ENNReal.ofReal (folnerRelDensity (Φ N) (Kω ω)) := by
    intro N ω
    rw [ofReal_folnerRelDensity (Φ N) (hΦ.nonempty N) (Kω ω)]
    dsimp only [f]
    congr 1
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole, Finset.filter_filter]
    congr 2
  have hf1 : ∀ (N : ℕ) (ω : Ω), f N ω ≤ 1 := fun N ω ↦ by
    rw [hfK, ENNReal.ofReal_le_one]
    exact folnerRelDensity_le_one (Φ N) (Kω ω)
  have hint : ∀ N : ℕ,
      ENNReal.ofReal κ * ENNReal.ofReal (folnerRelDensity (Φ N) R) ≤ ∫⁻ ω, f N ω ∂ν := by
    intro N
    dsimp only [f]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun n hn ↦
      measurable_one.indicator ((hOm n (Finset.mem_filter.mp hn).2).diff hZm)),
      lintegral_finsetSum _ fun n hn ↦
        measurable_one.indicator ((hOm n (Finset.mem_filter.mp hn).2).diff hZm),
      ofReal_folnerRelDensity (Φ N) (hΦ.nonempty N) R]
    have hterm : ∀ n ∈ (Φ N).filter (· ∈ R),
        ENNReal.ofReal κ ≤ ∫⁻ ω, (O n \ Z).indicator 1 ω ∂ν := by
      intro n hn
      have hnR : n ∈ R := (Finset.mem_filter.mp hn).2
      rw [lintegral_indicator_one ((hOm n hnR).diff hZm), measure_sdiff_null hZ0]
      exact ENNReal.ofReal_le_of_le_toReal (hOκ n hnR)
    calc ENNReal.ofReal κ * (((Φ N).card : ℝ≥0∞)⁻¹ * (((Φ N).filter (· ∈ R)).card : ℝ≥0∞))
        = ((Φ N).card : ℝ≥0∞)⁻¹ * ∑ _n ∈ (Φ N).filter (· ∈ R), ENNReal.ofReal κ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ((Φ N).card : ℝ≥0∞)⁻¹ *
            ∑ n ∈ (Φ N).filter (· ∈ R), ∫⁻ ω, (O n \ Z).indicator 1 ω ∂ν := by
          gcongr with n hn
          exact hterm n hn
  have hfatou :
      ENNReal.ofReal (κ * δ) ≤ ∫⁻ ω, Filter.limsup (fun N : ℕ ↦ f N ω) Filter.atTop ∂ν := by
    calc ENNReal.ofReal (κ * δ)
        = ENNReal.ofReal κ * ENNReal.ofReal δ := ENNReal.ofReal_mul hκ.le
      _ ≤ ENNReal.ofReal κ * ENNReal.ofReal (upperFolnerDensity Φ R) := by gcongr
      _ = Filter.limsup
            (fun N : ℕ ↦ ENNReal.ofReal κ * ENNReal.ofReal (folnerRelDensity (Φ N) R))
            Filter.atTop := by
          rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top, ofReal_upperFolnerDensity]
      _ ≤ Filter.limsup (fun N : ℕ ↦ ∫⁻ ω, f N ω ∂ν) Filter.atTop :=
          Filter.limsup_le_limsup (Filter.Eventually.of_forall hint)
      _ ≤ ∫⁻ ω, Filter.limsup (fun N : ℕ ↦ f N ω) Filter.atTop ∂ν :=
          limsup_lintegral_le 1 hfm (fun N ↦ Filter.Eventually.of_forall (hf1 N)) (by simp)
  obtain ⟨ω, hω⟩ : ∃ ω : Ω,
      ENNReal.ofReal (κ * δ) ≤ Filter.limsup (fun N : ℕ ↦ f N ω) Filter.atTop := by
    by_contra hcon
    push Not at hcon
    have hfi : ∫⁻ ω, Filter.limsup (fun N : ℕ ↦ f N ω) Filter.atTop ∂ν ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂ν) (by simp)
        (lintegral_mono fun ω ↦ ?_)
      exact Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun N ↦ hf1 N ω)
    have hlt := lintegral_strict_mono (μ := ν) (IsProbabilityMeasure.ne_zero ν)
      aemeasurable_const hfi (Filter.Eventually.of_forall hcon)
    rw [lintegral_const, measure_univ, mul_one] at hlt
    exact absurd hfatou (not_le.mpr hlt)
  refine ⟨Kω ω, fun n hn ↦ hn.1, ?_, ?_⟩
  · have h1 : ENNReal.ofReal (κ * δ) ≤ ENNReal.ofReal (upperFolnerDensity Φ (Kω ω)) := by
      rw [ofReal_upperFolnerDensity]
      simpa only [hfK] using hω
    rw [ENNReal.ofReal_le_ofReal_iff (upperFolnerDensity_nonneg Φ (Kω ω)), mul_comm] at h1
    exact h1.trans (upperFolnerDensity_le_upperBanachDensityNat hΦ (Kω ω))
  · intro F hF hFK
    rw [pos_iff_ne_zero]
    intro h0
    obtain ⟨n, hn⟩ := hF
    have hωZ : ω ∉ Z := (hFK hn).2.2
    refine hωZ (Set.mem_iUnion.mpr ⟨F, ?_⟩)
    rw [ite_eq_left ⟨fun m hm ↦ (hFK hm).1, h0⟩]
    exact Set.mem_iInter₂.mpr fun m hm ↦ (hFK hm).2.1

end FolnerIntersectivity

/-! ### 4. Density Ramsey Families, Shifted Sets, and Dynamical Input -/

section DynamicalInput

/-- Downward shift `A - t = {n ∈ ℕ_{≥ 1} | n + t ∈ A}` inside the positive integers. -/
def shiftSet (A : Set ℕ) (t : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ n + t ∈ A}

lemma shiftSet_def (A : Set ℕ) (t : ℕ) :
    shiftSet A t = {n : ℕ | 1 ≤ n ∧ n + t ∈ A} :=
  rfl

@[simp, grind =]
lemma mem_shiftSet_iff {A : Set ℕ} {t n : ℕ} :
    n ∈ shiftSet A t ↔ 1 ≤ n ∧ n + t ∈ A :=
  Iff.rfl

/-- A family `𝒟` of nonempty finite subsets of `ℕ_{≥ 1}` has the *density Ramsey property* if
every subset `A ⊆ ℕ_{≥ 1}` with `0 < Dynamics.upperBanachDensityNat A` contains some `X ∈ 𝒟`. -/
def IsDensityRamsey (𝒟 : Set (Finset ℕ)) : Prop :=
  (∀ F ∈ 𝒟, F.Nonempty ∧ ∀ n ∈ F, 1 ≤ n) ∧
    ∀ A : Set ℕ, (∀ n ∈ A, 1 ≤ n) → 0 < Dynamics.upperBanachDensityNat A →
      ∃ X ∈ 𝒟, (X : Set ℕ) ⊆ A

lemma isDensityRamsey_def (𝒟 : Set (Finset ℕ)) :
    IsDensityRamsey 𝒟 =
      ((∀ F ∈ 𝒟, F.Nonempty ∧ ∀ n ∈ F, 1 ≤ n) ∧
        ∀ A : Set ℕ, (∀ n ∈ A, 1 ≤ n) → 0 < Dynamics.upperBanachDensityNat A →
          ∃ X ∈ 𝒟, (X : Set ℕ) ⊆ A) :=
  rfl

@[simp, grind =]
lemma isDensityRamsey_iff {𝒟 : Set (Finset ℕ)} :
    IsDensityRamsey 𝒟 ↔
      (∀ F ∈ 𝒟, F.Nonempty ∧ ∀ n ∈ F, 1 ≤ n) ∧
        ∀ A : Set ℕ, (∀ n ∈ A, 1 ≤ n) → 0 < Dynamics.upperBanachDensityNat A →
          ∃ X ∈ 𝒟, (X : Set ℕ) ⊆ A :=
  Iff.rfl

private lemma natIntervalCount_le_shiftSet_one_add_one (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    Dynamics.natIntervalCount A k N ≤ Dynamics.natIntervalCount (shiftSet A 1) k N + 1 := by
  classical
  rw [Dynamics.natIntervalCount_def, Dynamics.natIntervalCount_def]
  have hsub : (Finset.Ico k (k + N)).filter (· ∈ A) ⊆
      insert k (((Finset.Ico k (k + N)).filter (· ∈ shiftSet A 1)).image (· + 1)) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    rcases eq_or_ne x k with rfl | hxk
    · exact Finset.mem_insert_self x _
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨x - 1, ?_, by omega⟩))
      rw [Finset.mem_filter, Finset.mem_Ico, mem_shiftSet_iff]
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      have heq : x - 1 + 1 = x := by omega
      rw [heq]
      exact hx.2
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))

private lemma posMaxNatIntervalCount_le_shiftSet_one_add_one (A : Set ℕ) (N : ℕ) :
    Dynamics.posMaxNatIntervalCount A N ≤ Dynamics.posMaxNatIntervalCount (shiftSet A 1) N + 1 := by
  rw [Dynamics.posMaxNatIntervalCount_def]
  refine csSup_le (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨k, hk, rfl⟩
  exact (natIntervalCount_le_shiftSet_one_add_one A hk N).trans
    (Nat.add_le_add_right (Dynamics.natIntervalCount_le_posMaxNatIntervalCount hk N) 1)

/-- Shifting `A` downward by `1` inside `ℕ_{≥ 1}` never decreases `Dynamics.upperBanachDensityNat`:
`Dynamics.upperBanachDensityNat A ≤ Dynamics.upperBanachDensityNat (shiftSet A 1)`. -/
theorem upperBanachDensityNat_le_shiftSet_one (A : Set ℕ) :
    Dynamics.upperBanachDensityNat A ≤ Dynamics.upperBanachDensityNat (shiftSet A 1) := by
  have hrhs : Filter.Tendsto
      (fun N : ℕ ↦ (Dynamics.posMaxNatIntervalCount (shiftSet A 1) N : ℝ) / (N : ℝ) +
        1 / (N : ℝ))
      Filter.atTop (𝓝 (Dynamics.upperBanachDensityNat (shiftSet A 1))) := by
    simpa only [add_zero] using
      (Dynamics.tendsto_posMaxNatIntervalCount_div (shiftSet A 1)).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_tendsto_of_tendsto (Dynamics.tendsto_posMaxNatIntervalCount_div A) hrhs
    ((Filter.eventually_ge_atTop 1).mono fun N _ ↦ ?_)
  dsimp only
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  exact_mod_cast posMaxNatIntervalCount_le_shiftSet_one_add_one A N

/-- **Kra–Moreira–Richter–Robertson Open-Box Progressive Dynamical Input**: for every subset
`A ⊆ ℕ_{≥ 1}` with `0 < Dynamics.upperBanachDensityNat A` and every integer `k ≥ 1`, there exist a
compact metric Borel space `Y` with a homeomorphism `T : Y ≃ₜ Y`, a point `a : Y`, an open set
`E ⊆ Y`, a Følner sequence `Φ` in `ℕ_{≥ 1}`, an ergodic `T`-invariant Borel probability measure `μ`
on `Y` for which `a` is generic along `Φ`, a Borel probability measure `σ` on `Fin (k + 1) → Y`,
and a shift `t : ℕ` satisfying (i) `A = {n ≥ 1 | T^[n] a ∈ E}`, (ii) `σ {x | x 0 = a} = 1`,
(iii) `0 < σ {x | ∀ j, T^[t] (x j.succ) ∈ E}`, and (iv) strictly positive lower Følner correlation
averages on every open box `U : Fin k → Set Y` of positive tail `σ`-mass. -/
theorem prop_dyn {A : Set ℕ} (hA1 : ∀ n ∈ A, 1 ≤ n)
    (hAdens : 0 < Dynamics.upperBanachDensityNat A) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (T : Y ≃ₜ Y) (a : Y) (E : Set Y) (Φ : ℕ → Finset ℕ)
      (μ : Measure Y) (σ : Measure (Fin (k + 1) → Y)) (t : ℕ),
      IsOpen E ∧ PaperLib.MeasureTheory.IsNatFolnerSeq Φ ∧ IsProbabilityMeasure μ ∧
        Ergodic T μ ∧ PaperLib.MeasureTheory.IsNatFolnerGeneric T μ Φ a ∧
        IsProbabilityMeasure σ ∧
        A = {n : ℕ | 1 ≤ n ∧ T^[n] a ∈ E} ∧
        σ {x : Fin (k + 1) → Y | x 0 = a} = 1 ∧
        0 < σ {x : Fin (k + 1) → Y | ∀ j : Fin k, T^[t] (x j.succ) ∈ E} ∧
        ∀ U : Fin k → Set Y, (∀ j : Fin k, IsOpen (U j)) →
          0 < σ {x : Fin (k + 1) → Y | ∀ j : Fin k, x j.succ ∈ U j} →
          0 < Filter.liminf (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
            σ.real {x : Fin (k + 1) → Y |
              (∀ j : Fin k, x j.succ ∈ U j) ∧ ∀ j : Fin k, T^[n] (x j.castSucc) ∈ U j})
            Filter.atTop := by
  obtain ⟨Y, mY, cY, msY, bY, T, μ, hμ, a, E, Φ, hΦ, σ, t, herg, hgen, hσ, hAE, hpos⟩ :=
    PaperLib.MeasureTheory.kmrr_exists_folner_progressive_system hA1 hAdens hk
  exact ⟨Y, mY, cY, msY, bY, T, a, (E : Set Y), Φ, μ, σ, t, E.isOpen, hΦ, hμ, herg, hgen,
    hσ.isProbabilityMeasure, hAE, hσ.first_coord_eq, hpos,
    fun U hU hU_pos ↦ hσ.liminf_open_box_pos T.continuous hΦ hU hU_pos⟩

end DynamicalInput

/-! ### 5. Nested Box Construction, Orbit Chain, and Main Theorems -/

section NestedBoxesAndMainTheorems

private def tailBoxSet {Y : Type*} {k : ℕ} (V : Fin k → Set Y) : Set (Fin (k + 1) → Y) :=
  {x : Fin (k + 1) → Y | ∀ j : Fin k, x j.succ ∈ V j}

private def boxReturnSet {Y : Type*} {k : ℕ} (T : Y → Y) (V : Fin k → Set Y) (n : ℕ) :
    Set (Fin (k + 1) → Y) :=
  {x : Fin (k + 1) → Y |
    (∀ j : Fin k, x j.succ ∈ V j) ∧ ∀ j : Fin k, T^[n] (x j.castSucc) ∈ V j}

private lemma isOpen_tailBoxSet {Y : Type*} [TopologicalSpace Y] {k : ℕ} {V : Fin k → Set Y}
    (hV : ∀ j : Fin k, IsOpen (V j)) : IsOpen (tailBoxSet V) := by
  have heq : tailBoxSet V = ⋂ j : Fin k, (fun x : Fin (k + 1) → Y ↦ x j.succ) ⁻¹' V j := by
    ext x
    simp [tailBoxSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ (hV j).preimage (continuous_apply j.succ)

private lemma isOpen_boxReturnSet {Y : Type*} [TopologicalSpace Y] {k : ℕ} {T : Y → Y}
    (hT : Continuous T) {V : Fin k → Set Y} (hV : ∀ j : Fin k, IsOpen (V j)) (n : ℕ) :
    IsOpen (boxReturnSet T V n) := by
  have heq : boxReturnSet T V n =
      tailBoxSet V ∩ ⋂ j : Fin k, (fun x : Fin (k + 1) → Y ↦ T^[n] (x j.castSucc)) ⁻¹' V j := by
    ext x
    simp [boxReturnSet, tailBoxSet]
  rw [heq]
  exact (isOpen_tailBoxSet hV).inter (isOpen_iInter_of_finite fun j ↦
    (hV j).preimage ((hT.iterate n).comp (continuous_apply j.castSucc)))

private lemma exists_block_and_subbox_step {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {k : ℕ}
    (T : Y → Y) (a : Y) (σ : Measure (Fin (k + 1) → Y)) [IsProbabilityMeasure σ]
    (Φ : ℕ → Finset ℕ) {𝒟 : Set (Finset ℕ)} (h𝒟 : IsDensityRamsey 𝒟) (hk : 0 < k)
    (hT : Continuous T) (hΦ : PaperLib.MeasureTheory.IsNatFolnerSeq Φ)
    (ha : σ {x : Fin (k + 1) → Y | x 0 = a} = 1)
    (h4 : ∀ U : Fin k → Set Y, (∀ j : Fin k, IsOpen (U j)) → 0 < σ (tailBoxSet U) →
      0 < Filter.liminf
        (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, σ.real (boxReturnSet T U n)) Filter.atTop)
    (V : Fin k → Set Y) (hVo : ∀ j : Fin k, IsOpen (V j)) (hVpos : 0 < σ (tailBoxSet V))
    (M : ℕ) :
    ∃ (B : Finset ℕ) (W : Fin k → Set Y), B ∈ 𝒟 ∧ (∀ n ∈ B, M < n) ∧
      (∀ j : Fin k, IsOpen (W j)) ∧ 0 < σ (tailBoxSet W) ∧ (∀ j : Fin k, W j ⊆ V j) ∧
      ∀ n ∈ B, T^[n] a ∈ V ⟨0, hk⟩ ∧
        ∀ (j : Fin k) (hj : j.val + 1 < k), ∀ y ∈ W j, T^[n] y ∈ V ⟨j.val + 1, hj⟩ := by
  classical
  let c : ℝ := Filter.liminf
    (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, σ.real (boxReturnSet T V n)) Filter.atTop
  have hcpos : 0 < c := h4 V hVo hVpos
  have hev := Filter.eventually_lt_of_lt_liminf (half_lt_self hcpos)
    (Filter.isBoundedUnder_of ⟨0, fun N ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)⟩)
  let R : Set ℕ := {n : ℕ | M < n ∧ c / 4 ≤ σ.real (boxReturnSet T V n)}
  have hmemR : ∀ n : ℕ, n ∈ R ↔ M < n ∧ c / 4 ≤ σ.real (boxReturnSet T V n) := fun _ ↦ Iff.rfl
  have hRdens : c / 8 ≤ upperFolnerDensity Φ R := by
    have hsmall := ((tendsto_inv_card_of_isNatFolnerSeq hΦ).const_mul ((M : ℝ) + 1)).eventually
      (gt_mem_nhds (show ((M : ℝ) + 1) * 0 < c / 8 by rw [mul_zero]; positivity))
    rw [upperFolnerDensity_def]
    refine Filter.le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
      (isBoundedUnder_le_one fun N ↦ folnerRelDensity_le_one (Φ N) R)
    filter_upwards [hev, hsmall] with N h1 h2
    have hpos : (0 : ℝ) < ((Φ N).card : ℝ) := Nat.cast_pos.mpr (hΦ.nonempty N).card_pos
    have hpt : ∀ n ∈ Φ N, σ.real (boxReturnSet T V n) ≤
        (if n ∈ R then (1 : ℝ) else 0) + c / 4 + (if n ≤ M then (1 : ℝ) else 0) := by
      intro n _
      have hle1 : σ.real (boxReturnSet T V n) ≤ 1 := measureReal_le_one
      by_cases hnR : n ∈ R
      · rw [ite_eq_left hnR]
        split_ifs <;> linarith
      · rw [ite_eq_right hnR]
        by_cases hnM : n ≤ M
        · rw [ite_eq_left hnM]
          linarith
        · rw [ite_eq_right hnM]
          have hnotc : ¬ c / 4 ≤ σ.real (boxReturnSet T V n) :=
            fun hc4 ↦ hnR ((hmemR n).mpr ⟨by omega, hc4⟩)
          linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
      Finset.sum_const, nsmul_eq_mul] at hsum
    have hM : (((Φ N).filter (· ≤ M)).card : ℝ) ≤ (M : ℝ) + 1 := by
      have hsubM : (Φ N).filter (· ≤ M) ⊆ Finset.range (M + 1) := fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_range]
        omega
      have hcardM := Finset.card_le_card hsubM
      rw [Finset.card_range] at hcardM
      exact_mod_cast hcardM
    have he1 : ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, σ.real (boxReturnSet T V n) ≤
        folnerRelDensity (Φ N) R + c / 4 + ((M : ℝ) + 1) * (1 / ((Φ N).card : ℝ)) := by
      rw [folnerRelDensity_def, ncard_inter_coe_eq_card_filter, inv_mul_le_iff₀ hpos]
      calc ∑ n ∈ Φ N, σ.real (boxReturnSet T V n)
          ≤ (((Φ N).filter (· ∈ R)).card : ℝ) + ((Φ N).card : ℝ) * (c / 4) +
              (((Φ N).filter (· ≤ M)).card : ℝ) := hsum
        _ ≤ (((Φ N).filter (· ∈ R)).card : ℝ) + ((Φ N).card : ℝ) * (c / 4) + ((M : ℝ) + 1) := by
          gcongr
        _ = ((Φ N).card : ℝ) * ((((Φ N).filter (· ∈ R)).card : ℝ) / ((Φ N).card : ℝ) + c / 4 +
              ((M : ℝ) + 1) * (1 / ((Φ N).card : ℝ))) := by
          field_simp
    have he2 : ((M : ℝ) + 1) * (1 / ((Φ N).card : ℝ)) < c / 8 := h2
    linarith
  obtain ⟨K, hKR, hKd, hKint⟩ := lem_intersect σ hΦ hRdens (boxReturnSet T V)
    (fun n _ ↦ (isOpen_boxReturnSet hT hVo n).measurableSet) (by positivity : 0 < c / 4)
    (fun n hn ↦ ((hmemR n).mp hn).2)
  have hKpos : 0 < Dynamics.upperBanachDensityNat K := lt_of_lt_of_le (by positivity) hKd
  have h𝒟_iff := isDensityRamsey_iff.mp h𝒟
  obtain ⟨B, hB𝒟, hBK⟩ := h𝒟_iff.2 K
    (fun n hn ↦ by have := ((hmemR n).mp (hKR hn)).1; omega) hKpos
  obtain ⟨hBne, -⟩ := h𝒟_iff.1 B hB𝒟
  have hBM : ∀ n ∈ B, M < n := fun n hn ↦ ((hmemR n).mp (hKR (hBK hn))).1
  let O : Set (Fin (k + 1) → Y) := ⋂ n ∈ B, boxReturnSet T V n
  have hOpos : 0 < σ O := hKint B hBne hBK
  have hOopen : IsOpen O := isOpen_biInter_finset fun n _ ↦ isOpen_boxReturnSet hT hVo n
  obtain ⟨x, hxO, hxs⟩ := Measure.nonempty_inter_support_of_pos hOpos
  have hsupp := (Measure.mem_support_iff_forall x).mp hxs
  have hx0 : x 0 = a := by
    by_contra hne
    have hclosed : IsClosed {y : Fin (k + 1) → Y | y 0 = a} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have hnull : σ {y : Fin (k + 1) → Y | y 0 = a}ᶜ = 0 :=
      (prob_compl_eq_zero_iff hclosed.measurableSet).mpr ha
    have hpos_compl := hsupp _ (hclosed.isOpen_compl.mem_nhds hne)
    rw [hnull] at hpos_compl
    exact lt_irrefl 0 hpos_compl
  have hxOn : ∀ n ∈ B, x ∈ boxReturnSet T V n := fun n hn ↦ Set.mem_iInter₂.mp hxO n hn
  obtain ⟨n0, hn0⟩ := hBne
  obtain ⟨u, hu, hpi⟩ := isOpen_pi_iff'.mp hOopen x hxO
  let W : Fin k → Set Y := fun j ↦ u j.succ ∩ V j
  have hWo : ∀ j : Fin k, IsOpen (W j) := fun j ↦ (hu j.succ).1.inter (hVo j)
  refine ⟨B, W, hB𝒟, hBM, hWo, ?_, fun _ ↦ Set.inter_subset_right, fun n hn ↦ ⟨?_, ?_⟩⟩
  · exact hsupp _ ((isOpen_tailBoxSet hWo).mem_nhds fun j ↦ ⟨(hu j.succ).2, (hxOn n0 hn0).1 j⟩)
  · have hmem := (hxOn n hn).2 ⟨0, hk⟩
    have heq0 : (Fin.castSucc ⟨0, hk⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
    rwa [heq0, hx0] at hmem
  · intro j hj y hy
    let z : Fin (k + 1) → Y := Function.update x j.succ y
    have hzpi : z ∈ Set.univ.pi u := by
      intro i _
      by_cases hi : i = j.succ
      · subst hi
        dsimp only [z]
        rw [Function.update_self]
        exact hy.1
      · dsimp only [z]
        rw [Function.update_of_ne hi]
        exact (hu i).2
    have hzO : z ∈ boxReturnSet T V n := Set.mem_iInter₂.mp (hpi hzpi) n hn
    have hmem := hzO.2 ⟨j.val + 1, hj⟩
    have heqj : (Fin.castSucc ⟨j.val + 1, hj⟩ : Fin (k + 1)) = j.succ := Fin.ext rfl
    rwa [heqj, show z j.succ = y from Function.update_self j.succ y x] at hmem

private lemma orbit_sum_mem_box_chain {Y : Type*} (T : Y → Y) (a : Y) {k : ℕ} (hk : 0 < k)
    (box : ℕ → Fin k → Set Y) (blk : ℕ → Finset ℕ)
    (hanti : ∀ i i' : ℕ, i ≤ i' → ∀ j : Fin k, box i' j ⊆ box i j)
    (hI2 : ∀ i : ℕ, ∀ n ∈ blk i, T^[n] a ∈ box i ⟨0, hk⟩ ∧
      ∀ (j : Fin k) (hj : j.val + 1 < k), ∀ y ∈ box (i + 1) j,
        T^[n] y ∈ box i ⟨j.val + 1, hj⟩) :
    ∀ (m : ℕ) (hm : m < k) (idx : Fin (m + 1) → ℕ), StrictMono idx →
      ∀ b : Fin (m + 1) → ℕ, (∀ l : Fin (m + 1), b l ∈ blk (idx l)) →
        T^[∑ l : Fin (m + 1), b l] a ∈ box (idx 0) ⟨m, hm⟩ := by
  intro m
  induction m with
  | zero =>
    intro _ idx _ b hb
    rw [Fin.sum_univ_one]
    exact (hI2 (idx 0) (b 0) (hb 0)).1
  | succ m ih =>
    intro hm idx hidx b hb
    have htail := ih (by omega) (Fin.tail idx) (hidx.comp Fin.strictMono_succ) (Fin.tail b)
      (fun l ↦ hb l.succ)
    have h01 : idx 0 + 1 ≤ Fin.tail idx 0 := hidx (Fin.succ_pos 0)
    have hsub := hanti (idx 0 + 1) (Fin.tail idx 0) h01 ⟨m, by omega⟩ htail
    have hstep := (hI2 (idx 0) (b 0) (hb 0)).2 ⟨m, by omega⟩ hm _ hsub
    rw [Fin.sum_univ_succ, Function.iterate_add_apply]
    exact hstep

/-- **Ordered Multi-Block Sums from a Density Ramsey Family**: if `𝒟` has the density Ramsey
property, `1 ≤ k`, and `0 < Dynamics.upperBanachDensityNat A`, then there exist a positive shift
`t ≥ 1` and strictly ordered blocks `B : ℕ → Finset ℕ` in `𝒟` (`∀ x ∈ B i, ∀ y ∈ B (i + 1), x < y`)
such that every sum `∑ l, b l` along strictly increasing block indices of length `1 ≤ m ≤ k` belongs
to `shiftSet A t`. -/
theorem thm_dR {𝒟 : Set (Finset ℕ)} (h𝒟 : IsDensityRamsey 𝒟) {k : ℕ} (hk : 1 ≤ k) {A : Set ℕ}
    (hA : 0 < Dynamics.upperBanachDensityNat A) :
    ∃ t : ℕ, 1 ≤ t ∧ ∃ B : ℕ → Finset ℕ, (∀ i : ℕ, B i ∈ 𝒟) ∧
      (∀ i : ℕ, ∀ x ∈ B i, ∀ y ∈ B (i + 1), x < y) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ idx : Fin m → ℕ, StrictMono idx →
        ∀ b : Fin m → ℕ, (∀ l : Fin m, b l ∈ B (idx l)) → ∑ l : Fin m, b l ∈ shiftSet A t := by
  classical
  let A' : Set ℕ := shiftSet A 1
  have hA' : 0 < Dynamics.upperBanachDensityNat A' :=
    hA.trans_le (upperBanachDensityNat_le_shiftSet_one A)
  obtain ⟨Y, _, _, _, _, T, a, E, Φ, _μ, σ, t, hE, hΦ, -, -, -, _hσ, hAE, h2, h3, h4⟩ :=
    prop_dyn (fun n hn ↦ (mem_shiftSet_iff.mp hn).1) hA' hk
  have hk0 : 0 < k := hk
  have hT : Continuous T := T.continuous
  have h4' : ∀ U : Fin k → Set Y, (∀ j : Fin k, IsOpen (U j)) → 0 < σ (tailBoxSet U) →
      0 < Filter.liminf (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ *
        ∑ n ∈ Φ N, σ.real (boxReturnSet (⇑T) U n)) Filter.atTop := h4
  choose! Bf Wf hBW using fun (V : Fin k → Set Y)
    (hV : (∀ j : Fin k, IsOpen (V j)) ∧ 0 < σ (tailBoxSet V)) (M : ℕ) ↦
    exists_block_and_subbox_step (⇑T) a σ Φ h𝒟 hk0 hT hΦ h2 h4' V hV.1 hV.2 M
  let st : ℕ → (Fin k → Set Y) × ℕ := fun i ↦
    Nat.rec ((fun _ ↦ (T : Y → Y)^[t] ⁻¹' E), 0)
      (fun _ p ↦ (Wf p.1 p.2, (Bf p.1 p.2).sup id)) i
  have hst : ∀ i : ℕ, st (i + 1) = (Wf (st i).1 (st i).2, (Bf (st i).1 (st i).2).sup id) :=
    fun _ ↦ rfl
  let box : ℕ → Fin k → Set Y := fun i ↦ (st i).1
  let blk : ℕ → Finset ℕ := fun i ↦ Bf (st i).1 (st i).2
  have hgood : ∀ i : ℕ, (∀ j : Fin k, IsOpen (box i j)) ∧ 0 < σ (tailBoxSet (box i)) := by
    intro i
    induction i with
    | zero => exact ⟨fun _ ↦ hE.preimage (hT.iterate t), h3⟩
    | succ i ih =>
      obtain ⟨-, -, hWo, hWpos, -⟩ := hBW (box i) ih (st i).2
      dsimp only [box]
      rw [hst]
      exact ⟨hWo, hWpos⟩
  have hspec := fun i : ℕ ↦ hBW (box i) (hgood i) (st i).2
  have hanti1 : ∀ (i : ℕ) (j : Fin k), box (i + 1) j ⊆ box i j := by
    intro i j
    dsimp only [box]
    rw [hst]
    exact (hspec i).2.2.2.2.1 j
  have hanti : ∀ i i' : ℕ, i ≤ i' → ∀ j : Fin k, box i' j ⊆ box i j := by
    intro i i' hii'
    induction i', hii' using Nat.le_induction with
    | base => exact fun _ ↦ le_rfl
    | succ i' _ ih => exact fun j ↦ (hanti1 i' j).trans (ih j)
  have hI2 : ∀ i : ℕ, ∀ n ∈ blk i, (T : Y → Y)^[n] a ∈ box i ⟨0, hk0⟩ ∧
      ∀ (j : Fin k) (hj : j.val + 1 < k), ∀ y ∈ box (i + 1) j,
        (T : Y → Y)^[n] y ∈ box i ⟨j.val + 1, hj⟩ := by
    intro i n hn
    have hstep_i := (hspec i).2.2.2.2.2 n hn
    dsimp only [box] at hstep_i ⊢
    rwa [hst]
  have hpos_blk : ∀ i : ℕ, ∀ n ∈ blk i, 1 ≤ n := fun i n hn ↦ by
    have hgt := (hspec i).2.1 n hn
    omega
  refine ⟨t + 1, by omega, blk, fun i ↦ (hspec i).1, ?_, ?_⟩
  · intro i x hx y hy
    have h1 : x ≤ (blk i).sup id := Finset.le_sup (f := id) hx
    have h2 : (st (i + 1)).2 < y := (hspec (i + 1)).2.1 y hy
    rw [hst] at h2
    exact lt_of_le_of_lt h1 h2
  · intro m hm1 hmk idx hidx b hb
    obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
    have hc := orbit_sum_mem_box_chain (⇑T) a hk0 box blk hanti hI2 m' (by omega) idx hidx b hb
    have hc0 : (T : Y → Y)^[∑ l, b l] a ∈ (T : Y → Y)^[t] ⁻¹' E :=
      hanti 0 (idx 0) (Nat.zero_le _) _ hc
    have hsum_pos : 1 ≤ ∑ l, b l :=
      (hpos_blk (idx 0) (b 0) (hb 0)).trans
        (Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))
    have hmem_A' : t + ∑ l, b l ∈ shiftSet A 1 := by
      rw [hAE]
      refine ⟨by omega, ?_⟩
      rw [Function.iterate_add_apply]
      exact hc0
    rw [mem_shiftSet_iff]
    refine ⟨hsum_pos, ?_⟩
    have hmem_A := (mem_shiftSet_iff.mp hmem_A').2
    rwa [show t + ∑ l, b l + 1 = ∑ l, b l + (t + 1) by ring] at hmem_A

private lemma lt_of_consecutively_ordered {B : ℕ → Finset ℕ} (hne : ∀ i : ℕ, (B i).Nonempty)
    (hord : ∀ i : ℕ, ∀ x ∈ B i, ∀ y ∈ B (i + 1), x < y) :
    ∀ i j : ℕ, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact hord i
  | succ j _ ih =>
    intro x hx y hy
    obtain ⟨z, hz⟩ := hne j
    exact (ih x hx z hz).trans (hord j z hz y hy)

private lemma pairwise_disjoint_of_consecutively_ordered {B : ℕ → Finset ℕ}
    (hne : ∀ i : ℕ, (B i).Nonempty)
    (hord : ∀ i : ℕ, ∀ x ∈ B i, ∀ y ∈ B (i + 1), x < y) :
    Pairwise (fun i j : ℕ ↦ Disjoint (B i) (B j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact lt_irrefl x (lt_of_consecutively_ordered hne hord i j hlt x hxi x hxj)
  · exact lt_irrefl x (lt_of_consecutively_ordered hne hord j i hlt x hxj x hxi)

/-- **Strengthened Resolution of Question 3.31**: if `𝒟` has the density Ramsey property and
`0 < Dynamics.upperBanachDensityNat A`, then there exist `t ≥ 1` and strictly ordered blocks
`B : ℕ → Finset ℕ` in `𝒟` (`∀ x ∈ B i, ∀ y ∈ B (i + 1), x < y`) such that `(B i : Set ℕ) ⊆
shiftSet A t` for every `i` and `(B i : Set ℕ) + (B j : Set ℕ) ⊆ shiftSet A t` whenever `i ≠ j`. -/
theorem cor_331 {𝒟 : Set (Finset ℕ)} (h𝒟 : IsDensityRamsey 𝒟) {A : Set ℕ}
    (hA : 0 < Dynamics.upperBanachDensityNat A) :
    ∃ t : ℕ, 1 ≤ t ∧ ∃ B : ℕ → Finset ℕ, (∀ i : ℕ, B i ∈ 𝒟) ∧
      (∀ i : ℕ, ∀ x ∈ B i, ∀ y ∈ B (i + 1), x < y) ∧
      (∀ i : ℕ, (B i : Set ℕ) ⊆ shiftSet A t) ∧
      ∀ i j : ℕ, i ≠ j → (B i : Set ℕ) + (B j : Set ℕ) ⊆ shiftSet A t := by
  obtain ⟨t, ht, B, hB𝒟, hord, hsum⟩ := thm_dR h𝒟 (k := 2) (by norm_num) hA
  refine ⟨t, ht, B, hB𝒟, hord, fun i x hx ↦ ?_, ?_⟩
  · have h1 := hsum 1 le_rfl (by norm_num) (fun _ ↦ i)
      (fun a b hab ↦ absurd hab (by simp [Subsingleton.elim a b]))
      (fun _ ↦ x) (fun _ ↦ hx)
    simpa using h1
  · have hlt_pair : ∀ i j : ℕ, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x + y ∈ shiftSet A t := by
      intro i j hij x hx y hy
      have hmono : StrictMono ![i, j] := by
        rw [Fin.strictMono_iff_lt_succ]
        intro l
        fin_cases l
        simpa using hij
      have h2 := hsum 2 (by norm_num) le_rfl ![i, j] hmono ![x, y]
        (fun l ↦ by fin_cases l <;> simpa)
      simpa [Fin.sum_univ_two] using h2
    intro i j hij
    rw [Set.add_subset_iff]
    intro x hx y hy
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt_pair i j h x hx y hy
    · rw [add_comm]
      exact hlt_pair j i h y hy x hx

/-- **Positive Resolution of Question 3.31** (Kra, Moreira, Richter, and Robertson 2024): if `𝒟`
has the density Ramsey property and `0 < Dynamics.upperBanachDensityNat A`, then there exist `t ≥ 1`
and pairwise disjoint blocks `B : ℕ → Finset ℕ` in `𝒟` such that
`(B i : Set ℕ) + (B j : Set ℕ) ⊆ shiftSet A t` for all `i ≠ j`. -/
theorem question_3_31 {𝒟 : Set (Finset ℕ)} (h𝒟 : IsDensityRamsey 𝒟) {A : Set ℕ}
    (hA : 0 < Dynamics.upperBanachDensityNat A) :
    ∃ t : ℕ, 1 ≤ t ∧ ∃ B : ℕ → Finset ℕ, (∀ i : ℕ, B i ∈ 𝒟) ∧
      Pairwise (fun i j : ℕ ↦ Disjoint (B i) (B j)) ∧
      ∀ i j : ℕ, i ≠ j → (B i : Set ℕ) + (B j : Set ℕ) ⊆ shiftSet A t := by
  obtain ⟨t, ht, B, hB𝒟, hord, -, hsum⟩ := cor_331 h𝒟 hA
  have hne : ∀ i : ℕ, (B i).Nonempty := fun i ↦ ((isDensityRamsey_iff.mp h𝒟).1 (B i) (hB𝒟 i)).1
  exact ⟨t, ht, B, hB𝒟, pairwise_disjoint_of_consecutively_ordered hne hord, hsum⟩

/-- **Positive Resolution of Question §3.6(a)** (Kra, Moreira, Richter, and Robertson 2024): if
`𝒟` has the density Ramsey property, `1 ≤ k`, and `0 < Dynamics.upperBanachDensityNat A`, then there
exist `t ≥ 1` and pairwise disjoint blocks `B : ℕ → Finset ℕ` in `𝒟` such that for every injective
tuple `idx : Fin k → ℕ` of pairwise distinct indices and every choice `b l ∈ B (idx l)`,
`∑ l, b l ∈ shiftSet A t`. -/
theorem question_3_6a {𝒟 : Set (Finset ℕ)} (h𝒟 : IsDensityRamsey 𝒟) {k : ℕ} (hk : 1 ≤ k)
    {A : Set ℕ} (hA : 0 < Dynamics.upperBanachDensityNat A) :
    ∃ t : ℕ, 1 ≤ t ∧ ∃ B : ℕ → Finset ℕ, (∀ i : ℕ, B i ∈ 𝒟) ∧
      Pairwise (fun i j : ℕ ↦ Disjoint (B i) (B j)) ∧
      ∀ idx : Fin k → ℕ, Function.Injective idx →
        ∀ b : Fin k → ℕ, (∀ l : Fin k, b l ∈ B (idx l)) → ∑ l : Fin k, b l ∈ shiftSet A t := by
  obtain ⟨t, ht, B, hB𝒟, hord, hsum⟩ := thm_dR h𝒟 hk hA
  have hne : ∀ i : ℕ, (B i).Nonempty := fun i ↦ ((isDensityRamsey_iff.mp h𝒟).1 (B i) (hB𝒟 i)).1
  refine ⟨t, ht, B, hB𝒟, pairwise_disjoint_of_consecutively_ordered hne hord, ?_⟩
  intro idx hidx b hb
  let p : Equiv.Perm (Fin k) := Tuple.sort idx
  have hmono : StrictMono (idx ∘ p) :=
    (Tuple.monotone_sort idx).strictMono_of_injective (hidx.comp p.injective)
  have hmem := hsum k hk le_rfl (idx ∘ p) hmono (b ∘ p) (fun l ↦ hb (p l))
  rwa [show ∑ l : Fin k, (b ∘ p) l = ∑ l : Fin k, b l from Equiv.sum_comp p b] at hmem

end NestedBoxesAndMainTheorems

end Papers.arxiv_2610_39637
