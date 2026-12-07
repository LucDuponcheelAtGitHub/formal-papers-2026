module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_24675.ChannelModel
public import Papers.arxiv_2609_24675.RandomCoding
public import Papers.arxiv_2609_24675.SecondOrderConverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2609_24675.MidpointAndMoments
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# PPM Warden LLR Concentration and Information-Spectrum Threshold Decoding

This module establishes the Hoeffding concentration bound for the warden log-likelihood ratio
under random pulse-position modulation (PPM) codewords (`arXiv:2609.24675v2`, Section IV.A and
Appendix F; Tahmasbi & Bloch 2019, Lemma 7) together with the information-spectrum threshold
decoder and its per-pair error and random-coding pairwise confusion bounds, proved in Lean under
standard Lean axioms.

## Main declarations

* `ppmWardenJointPMF`, `wardenPPMLLR`, `ppmWarden_llr_hoeffding`,
  `ppmWarden_llr_hoeffding_of_two_le`: joint law of random PPM pulse positions and warden channel
  outputs, the warden PPM log-likelihood ratio, and its Hoeffding concentration bounds.
* `thresholdDecoder`, `lt_channelProdPMF_main_iff_pos_and_lt_mainInfoDensity`,
  `thresholdDecoder_eq_of_unique`: information-spectrum threshold decoder and its exact equivalence
  with positive channel probability and `mainInfoDensity` exceedance.
* `errProb_thresholdDecoder_le`, `random_ppm_pairwise_confusion_le`: per-pair decoding error bound
  for `thresholdDecoder` and expected pairwise confusion bound under random PPM codewords.

## Source correspondence

* Section IV.A and Appendix F (`\label{appendix:proposition6}`, Steps 2–3)
  of `latex_0920.tex` (`arXiv:2609.24675v2`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2609_24675

/-! ### 1. PPM warden joint distribution, LLR, and Hoeffding concentration (Lemma 7) -/

section WardenLLRHoeffding

/-- Joint probability mass function `ppmWardenJointPMF` over random PPM pulse positions
`pos : Fin l → Fin m` and warden channel outputs `z : Fin n → Z`, where `pos` is drawn i.i.d.
uniformly on `Fin m` and `z | pos ~ W_{Z|X}^{⊗ n}(· | ppmCodeword pos)`. -/
noncomputable def ppmWardenJointPMF {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n) :
    PMF ((Fin l → Fin m) × (Fin n → Z)) :=
  (constProdPMF (uniformFinPMF m hm) l).bind fun pos ↦
    (channelProdPMF C.wardenChannel (ppmCodeword n m l hml pos)).map fun z ↦ (pos, z)

/-- Definitional unfolding of `ppmWardenJointPMF`. -/
theorem ppmWardenJointPMF_def {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n) :
    ppmWardenJointPMF C n m l hm hml =
      (constProdPMF (uniformFinPMF m hm) l).bind fun pos ↦
        (channelProdPMF C.wardenChannel (ppmCodeword n m l hml pos)).map fun z ↦ (pos, z) :=
  rfl

/-- Pointwise evaluation of `ppmWardenJointPMF`. -/
@[simp, grind =]
theorem ppmWardenJointPMF_apply {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n)
    (p : (Fin l → Fin m) × (Fin n → Z)) :
    ppmWardenJointPMF C n m l hm hml p =
      constProdPMF (uniformFinPMF m hm) l p.1 *
        channelProdPMF C.wardenChannel (ppmCodeword n m l hml p.1) p.2 := by
  classical
  rw [ppmWardenJointPMF_def, PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2]
    · simp
    · intro z hz
      simp [show p ≠ (p.1, z) from fun h ↦ hz (congrArg Prod.snd h).symm]
  · intro pos hpos
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z ↦ by
      simp [show p ≠ (pos, z) from fun h ↦ hpos (congrArg Prod.fst h).symm], mul_zero]

/-- Real-valued pointwise evaluation of `ppmWardenJointPMF`. -/
theorem toReal_ppmWardenJointPMF_apply {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n)
    (p : (Fin l → Fin m) × (Fin n → Z)) :
    (ppmWardenJointPMF C n m l hm hml p).toReal =
      (constProdPMF (uniformFinPMF m hm) l p.1).toReal *
        (channelProdPMF C.wardenChannel (ppmCodeword n m l hml p.1) p.2).toReal := by
  rw [ppmWardenJointPMF_apply, ENNReal.toReal_mul]

/-- The second marginal of `ppmWardenJointPMF` is `ppmWardenDist`. -/
theorem ppmWardenJointPMF_map_snd {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hl : 0 < l) (hml : m * l ≤ n) :
    (ppmWardenJointPMF C n m l hm hml).map Prod.snd = ppmWardenDist C n m l hm hml := by
  classical
  rw [← ppmInputPMF_bind_wardenChannel C n m l hm hl hml, ppmInputPMF_def, PMF.bind_map]
  ext z
  rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  simp only [Function.comp_apply]
  refine Finset.sum_congr rfl fun pos _ ↦ ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ hz'
    simp [hz'.symm]
  · intro hz
    exact absurd (Finset.mem_univ z) hz

/-- Warden PPM log-likelihood ratio
`log (W_{Z|X}^{⊗ n}(z | ppmCodeword pos) / P_{Z,PPM}^{n, l}(z))`. -/
noncomputable def wardenPPMLLR {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n)
    (pos : Fin l → Fin m) (z : Fin n → Z) : ℝ :=
  Real.log ((channelProdPMF C.wardenChannel (ppmCodeword n m l hml pos) z).toReal /
    (ppmWardenDist C n m l hm hml z).toReal)

/-- Definitional unfolding of `wardenPPMLLR`. -/
theorem wardenPPMLLR_def {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n)
    (pos : Fin l → Fin m) (z : Fin n → Z) :
    wardenPPMLLR C n m l hm hml pos z =
      Real.log ((channelProdPMF C.wardenChannel (ppmCodeword n m l hml pos) z).toReal /
        (ppmWardenDist C n m l hm hml z).toReal) :=
  rfl

private lemma channelProdPMF_warden_ppmCodeword {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hml : m * l ≤ n) (pos : Fin l → Fin m)
    (z : Fin n → Z) :
    channelProdPMF C.wardenChannel (ppmCodeword n m l hml pos) z =
      (∏ i : Fin l, prodPMF (fun j : Fin m ↦ if j = pos i then C.Q₁ else C.Q₀)
        (((ppmCanonicalEquiv n m l hml Z).symm z).1 i)) *
      constProdPMF C.Q₀ (n - m * l) ((ppmCanonicalEquiv n m l hml Z).symm z).2 := by
  rw [channelProdPMF_apply, ← (ppmIndexEquiv n m l hml).prod_comp, Fintype.prod_sum_type,
    Fintype.prod_prod_type, constProdPMF_apply]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [prodPMF_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ppmCodeword_inl, ppmCanonicalEquiv_symm_inl]
    split_ifs with hij
    · simp [hij, BinaryCovertDMC.Q₁_def]
    · simp [hij, BinaryCovertDMC.Q₀_def]
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [ppmCodeword_inr, ppmCanonicalEquiv_symm_inr, BinaryCovertDMC.Q₀_def]

private lemma ppmWardenDist_apply_eq {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n) (z : Fin n → Z) :
    ppmWardenDist C n m l hm hml z =
      ppmBlockProdPMF C.Q₀ C.Q₁ m l hm ((ppmCanonicalEquiv n m l hml Z).symm z).1 *
      constProdPMF C.Q₀ (n - m * l) ((ppmCanonicalEquiv n m l hml Z).symm z).2 := by
  classical
  rw [ppmWardenDist_def, PMF.map_apply, tsum_eq_single ((ppmCanonicalEquiv n m l hml Z).symm z)]
  · simp
  · intro p hp
    have hne : z ≠ ppmCanonicalEquiv n m l hml Z p :=
      fun h ↦ hp ((ppmCanonicalEquiv n m l hml Z).eq_symm_apply.mpr h.symm)
    simp [hne]

private lemma support_Q₁_nonempty {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) :
    (Finset.univ.filter fun z : Z ↦ C.Q₁ z ≠ 0).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
  have h0 : ∑ z : Z, (C.Q₁ z).toReal = 0 := Finset.sum_eq_zero fun z hz ↦ by
    have hz0 : C.Q₁ z = 0 := not_not.mp (h hz)
    simp [hz0]
  linarith [C.Q₁.sum_toReal_eq_one]

private noncomputable def qRatioMin {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) : ℝ :=
  ((Finset.univ.filter fun z : Z ↦ C.Q₁ z ≠ 0).image
    fun z ↦ (C.Q₁ z).toReal / (C.Q₀ z).toReal).min'
    (Finset.Nonempty.image (support_Q₁_nonempty C) _)

private lemma qRatioMin_pos {Y Z : Type*} [Fintype Y] [Fintype Z] (C : BinaryCovertDMC Y Z) :
    0 < qRatioMin C := by
  have hmem := Finset.min'_mem
    ((Finset.univ.filter fun z : Z ↦ C.Q₁ z ≠ 0).image
      fun z ↦ (C.Q₁ z).toReal / (C.Q₀ z).toReal)
    (Finset.Nonempty.image (support_Q₁_nonempty C) _)
  rcases Finset.mem_image.mp hmem with ⟨z, hz, hz_eq⟩
  have hQ₁_ne : C.Q₁ z ≠ 0 := (Finset.mem_filter.mp hz).2
  have hQ₀_ne : C.Q₀ z ≠ 0 := fun h0 ↦ hQ₁_ne (C.warden_ac z h0)
  have hQ₁_pos : 0 < (C.Q₁ z).toReal := ENNReal.toReal_pos hQ₁_ne (C.Q₁.apply_ne_top z)
  have hQ₀_pos : 0 < (C.Q₀ z).toReal := ENNReal.toReal_pos hQ₀_ne (C.Q₀.apply_ne_top z)
  change 0 < ((Finset.univ.filter fun w : Z ↦ C.Q₁ w ≠ 0).image
    fun w ↦ (C.Q₁ w).toReal / (C.Q₀ w).toReal).min' _
  rw [← hz_eq]
  exact div_pos hQ₁_pos hQ₀_pos

private lemma qRatioMin_le_of_ne_zero {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {z : Z} (hz : C.Q₁ z ≠ 0) :
    qRatioMin C ≤ (C.Q₁ z).toReal / (C.Q₀ z).toReal :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩))

private lemma qRatioMin_le_one_add_aMax {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) : qRatioMin C ≤ 1 + aMax C := by
  obtain ⟨z₁, hz₁_mem⟩ := support_Q₁_nonempty C
  have hQ₁_ne : C.Q₁ z₁ ≠ 0 := (Finset.mem_filter.mp hz₁_mem).2
  have hQ₀_ne : C.Q₀ z₁ ≠ 0 := fun h0 ↦ hQ₁_ne (C.warden_ac z₁ h0)
  have hmin : qRatioMin C ≤ (C.Q₁ z₁).toReal / (C.Q₀ z₁).toReal :=
    qRatioMin_le_of_ne_zero C hQ₁_ne
  have hmax := (singleLetterA_mem_Icc_of_ne_zero C hQ₀_ne).2
  rw [singleLetterA_of_ne_zero C hQ₀_ne] at hmax
  linarith

private lemma prodPMF_block_ac {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {m : ℕ} (k : Fin m) {u : Fin m → Z}
    (hu : constProdPMF C.Q₀ m u = 0) :
    prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u = 0 := by
  rw [constProdPMF_apply, Finset.prod_eq_zero_iff] at hu
  obtain ⟨j, _, hj⟩ := hu
  rw [prodPMF_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  split_ifs
  · exact C.warden_ac (u j) hj
  · exact hj

private lemma ppmBlockPMF_warden_ac {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m) (u : Fin m → Z)
    (hu : constProdPMF C.Q₀ m u = 0) :
    ppmBlockPMF C.Q₀ C.Q₁ m hm u = 0 := by
  rw [constProdPMF_apply, Finset.prod_eq_zero_iff] at hu
  obtain ⟨k, _, hk⟩ := hu
  rw [ppmBlockPMF_apply, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjk : j = k
  · have hQ₁ : C.Q₁ (u k) = 0 := C.warden_ac (u k) hk
    rw [hjk, hQ₁, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩) hk, mul_zero]

private lemma ppmBlockPMF_pos_of_prodPMF_ne_zero {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {m : ℕ} (hm : 0 < m) (k : Fin m) {u : Fin m → Z}
    (hW : prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u ≠ 0) :
    0 < (ppmBlockPMF C.Q₀ C.Q₁ m hm u).toReal := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hW_pos : 0 < (prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u).toReal :=
    ENNReal.toReal_pos hW (PMF.apply_ne_top _ _)
  have hterm_eq :
      (prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u).toReal =
        (C.Q₁ (u k)).toReal * ∏ j ∈ Finset.univ.erase k, (C.Q₀ (u j)).toReal := by
    rw [toReal_prodPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [toReal_ppmBlockPMF_apply]
  refine mul_pos (div_pos one_pos hm_pos) (lt_of_lt_of_le hW_pos ?_)
  rw [hterm_eq]
  exact Finset.single_le_sum (f := fun j : Fin m ↦
    (C.Q₁ (u j)).toReal * ∏ i ∈ Finset.univ.erase j, (C.Q₀ (u i)).toReal)
    (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ ↦
      ENNReal.toReal_nonneg)) (Finset.mem_univ k)

private lemma sum_prodPMF_prod_gen {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (g : ι → α → ℝ) :
    ∑ f : ι → α, (prodPMF p f).toReal * ∏ i : ι, g i (f i) =
      ∏ i : ι, ∑ a : α, (p i a).toReal * g i a := by
  have hpt : ∀ f : ι → α,
      (prodPMF p f).toReal * ∏ i : ι, g i (f i) = ∏ i : ι, (p i (f i)).toReal * g i (f i) :=
    fun f ↦ by rw [toReal_prodPMF_apply, Finset.prod_mul_distrib]
  simp_rw [hpt, ← Fintype.prod_sum (fun i a ↦ (p i a).toReal * g i a)]

private lemma sum_prodPMF_single_gen {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (i₀ : ι) (f : α → ℝ) :
    ∑ g : ι → α, (prodPMF p g).toReal * f (g i₀) = ∑ a : α, (p i₀ a).toReal * f a := by
  let h : ι → α → ℝ := fun i a ↦ if i = i₀ then f a else 1
  have hprod : ∀ g : ι → α, ∏ i : ι, h i (g i) = f (g i₀) := fun g ↦ by
    rw [Finset.prod_eq_single i₀]
    · simp [h]
    · intro i _ hi; simp [h, hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  calc ∑ g : ι → α, (prodPMF p g).toReal * f (g i₀)
      = ∑ g : ι → α, (prodPMF p g).toReal * ∏ i : ι, h i (g i) :=
        Finset.sum_congr rfl fun g _ ↦ by rw [hprod g]
    _ = ∏ i : ι, ∑ a : α, (p i a).toReal * h i a := sum_prodPMF_prod_gen p h
    _ = ∑ a : α, (p i₀ a).toReal * f a := by
        rw [Finset.prod_eq_single i₀]
        · simp [h]
        · intro i _ hi; simp [h, hi, (p i).sum_toReal_eq_one]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi

private noncomputable def blockWardenJointPMF {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m) : PMF (Fin m × (Fin m → Z)) :=
  (uniformFinPMF m hm).bind fun k ↦
    (prodPMF fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀).map fun u ↦ (k, u)

private lemma blockWardenJointPMF_apply {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m) (q : Fin m × (Fin m → Z)) :
    blockWardenJointPMF C m hm q =
      uniformFinPMF m hm q.1 *
        prodPMF (fun j : Fin m ↦ if j = q.1 then C.Q₁ else C.Q₀) q.2 := by
  classical
  rw [blockWardenJointPMF, PMF.bind_apply, tsum_eq_single q.1]
  · rw [PMF.map_apply, tsum_eq_single q.2]
    · simp
    · intro u hu
      simp [show q ≠ (q.1, u) from fun h ↦ hu (congrArg Prod.snd h).symm]
  · intro k hk
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun u ↦ by
      simp [show q ≠ (k, u) from fun h ↦ hk (congrArg Prod.fst h).symm], mul_zero]

private noncomputable def blockWardenLLR {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m) (q : Fin m × (Fin m → Z)) : ℝ :=
  Real.log ((prodPMF (fun j : Fin m ↦ if j = q.1 then C.Q₁ else C.Q₀) q.2).toReal /
    (ppmBlockPMF C.Q₀ C.Q₁ m hm q.2).toReal)

private lemma blockWardenLLR_mem_Icc {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m) {q : Fin m × (Fin m → Z)}
    (hq : blockWardenJointPMF C m hm q ≠ 0) :
    blockWardenLLR C m hm q ∈
      Set.Icc (Real.log (qRatioMin C / (1 + aMax C))) (Real.log (m : ℝ)) := by
  rw [blockWardenJointPMF_apply, mul_ne_zero_iff] at hq
  have hW_ne : prodPMF (fun j : Fin m ↦ if j = q.1 then C.Q₁ else C.Q₀) q.2 ≠ 0 := hq.2
  have hQ₀_ne : constProdPMF C.Q₀ m q.2 ≠ 0 := fun h0 ↦ hW_ne (prodPMF_block_ac C q.1 h0)
  have hW_pos : 0 < (prodPMF (fun j : Fin m ↦ if j = q.1 then C.Q₁ else C.Q₀) q.2).toReal :=
    ENNReal.toReal_pos hW_ne (PMF.apply_ne_top _ _)
  have hQ₀_pos : 0 < (constProdPMF C.Q₀ m q.2).toReal :=
    ENNReal.toReal_pos hQ₀_ne ((constProdPMF C.Q₀ m).apply_ne_top q.2)
  have hQ₁_ne : C.Q₁ (q.2 q.1) ≠ 0 := fun h0 ↦ hW_ne <| by
    rw [prodPMF_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ q.1) (by simp [h0])
  have hP_pos : 0 < (ppmBlockPMF C.Q₀ C.Q₁ m hm q.2).toReal :=
    ppmBlockPMF_pos_of_prodPMF_ne_zero C hm q.1 hW_ne
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hupper : (prodPMF (fun j : Fin m ↦ if j = q.1 then C.Q₁ else C.Q₀) q.2).toReal /
      (ppmBlockPMF C.Q₀ C.Q₁ m hm q.2).toReal ≤ (m : ℝ) := by
    have hle_sum :
        (prodPMF (fun j : Fin m ↦ if j = q.1 then C.Q₁ else C.Q₀) q.2).toReal ≤
          (m : ℝ) * (ppmBlockPMF C.Q₀ C.Q₁ m hm q.2).toReal := by
      rw [toReal_ppmBlockPMF_apply, ← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul]
      have hterm_eq :
          (prodPMF (fun j : Fin m ↦ if j = q.1 then C.Q₁ else C.Q₀) q.2).toReal =
            (C.Q₁ (q.2 q.1)).toReal * ∏ k ∈ Finset.univ.erase q.1, (C.Q₀ (q.2 k)).toReal := by
        rw [toReal_prodPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q.1),
          ite_eq_left rfl]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
      rw [hterm_eq]
      exact Finset.single_le_sum (f := fun j : Fin m ↦
        (C.Q₁ (q.2 j)).toReal * ∏ k ∈ Finset.univ.erase j, (C.Q₀ (q.2 k)).toReal)
        (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ ↦
          ENNReal.toReal_nonneg)) (Finset.mem_univ q.1)
    exact (div_le_iff₀ hP_pos).mpr (by linarith)
  have hratio_W :
      (prodPMF (fun j : Fin m ↦ if j = q.1 then C.Q₁ else C.Q₀) q.2).toReal /
        (constProdPMF C.Q₀ m q.2).toReal = (C.Q₁ (q.2 q.1)).toReal / (C.Q₀ (q.2 q.1)).toReal := by
    rw [toReal_prodPMF_apply, constProdPMF_def, toReal_prodPMF_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q.1),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ (C.Q₀ (q.2 k)).toReal) (Finset.mem_univ q.1),
      ite_eq_left rfl]
    have htail_eq :
        ∏ k ∈ Finset.univ.erase q.1, ((if k = q.1 then C.Q₁ else C.Q₀) (q.2 k)).toReal =
          ∏ k ∈ Finset.univ.erase q.1, (C.Q₀ (q.2 k)).toReal := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
    have htail_ne : ∏ k ∈ Finset.univ.erase q.1, (C.Q₀ (q.2 k)).toReal ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
      intro hk0
      apply hQ₀_ne
      rw [constProdPMF_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rwa [ENNReal.toReal_eq_zero_iff, or_iff_left (C.Q₀.apply_ne_top _)] at hk0
    rw [htail_eq, mul_div_mul_right _ _ htail_ne]
  have haMax_pos : 0 < 1 + aMax C := by linarith [(aMin_lt_zero_and_zero_lt_aMax C).2]
  have hlower : qRatioMin C / (1 + aMax C) ≤
      (prodPMF (fun j : Fin m ↦ if j = q.1 then C.Q₁ else C.Q₀) q.2).toReal /
        (ppmBlockPMF C.Q₀ C.Q₁ m hm q.2).toReal := by
    have hnum_ge : qRatioMin C ≤ (C.Q₁ (q.2 q.1)).toReal / (C.Q₀ (q.2 q.1)).toReal :=
      qRatioMin_le_of_ne_zero C hQ₁_ne
    have hden_le : (ppmBlockPMF C.Q₀ C.Q₁ m hm q.2).toReal /
        (constProdPMF C.Q₀ m q.2).toReal ≤ 1 + aMax C := by
      rw [toReal_ppmBlockPMF_div_constProdPMF C hm hQ₀_ne]
      linarith [(blockRatioMean_mem_Icc_of_ne_zero C hm hQ₀_ne).2]
    have hdiv_eq :
        (prodPMF (fun j : Fin m ↦ if j = q.1 then C.Q₁ else C.Q₀) q.2).toReal /
          (ppmBlockPMF C.Q₀ C.Q₁ m hm q.2).toReal =
        ((prodPMF (fun j : Fin m ↦ if j = q.1 then C.Q₁ else C.Q₀) q.2).toReal /
          (constProdPMF C.Q₀ m q.2).toReal) /
          ((ppmBlockPMF C.Q₀ C.Q₁ m hm q.2).toReal / (constProdPMF C.Q₀ m q.2).toReal) := by
      field_simp [hQ₀_pos.ne', hP_pos.ne']
    rw [hdiv_eq, hratio_W]
    have hden_pos : 0 < (ppmBlockPMF C.Q₀ C.Q₁ m hm q.2).toReal /
        (constProdPMF C.Q₀ m q.2).toReal := div_pos hP_pos hQ₀_pos
    exact div_le_div₀ (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      hnum_ge hden_pos hden_le
  exact ⟨Real.log_le_log (div_pos (qRatioMin_pos C) haMax_pos) hlower,
    Real.log_le_log (div_pos hW_pos hP_pos) hupper⟩

private lemma integral_blockWardenLLR_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m) :
    ∫ q : Fin m × (Fin m → Z), blockWardenLLR C m hm q
      ∂(blockWardenJointPMF C m hm).toMeasure ≤ C.D_Q := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [integral_fintype Integrable.of_finite]
  change ∑ q : Fin m × (Fin m → Z),
    (Measure.real (blockWardenJointPMF C m hm).toMeasure {q}) * blockWardenLLR C m hm q ≤ C.D_Q
  simp_rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [Fintype.sum_prod_type]
  have hrew : ∀ (k : Fin m) (u : Fin m → Z),
      (blockWardenJointPMF C m hm (k, u)).toReal * blockWardenLLR C m hm (k, u) =
        (1 / (m : ℝ)) *
          ((prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u).toReal *
            Real.log ((C.Q₁ (u k)).toReal / (C.Q₀ (u k)).toReal)) -
        (1 / (m : ℝ)) *
          ((prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u).toReal *
            Real.log ((ppmBlockPMF C.Q₀ C.Q₁ m hm u).toReal /
              (constProdPMF C.Q₀ m u).toReal)) := fun k u ↦ by
    rw [blockWardenJointPMF_apply, ENNReal.toReal_mul, toReal_uniformFinPMF_apply]
    by_cases hW : prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u = 0
    · simp [hW]
    · have hQ₀_ne : constProdPMF C.Q₀ m u ≠ 0 := fun h0 ↦ hW (prodPMF_block_ac C k h0)
      have hW_pos : 0 < (prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u).toReal :=
        ENNReal.toReal_pos hW (PMF.apply_ne_top _ _)
      have hQ₀_pos : 0 < (constProdPMF C.Q₀ m u).toReal :=
        ENNReal.toReal_pos hQ₀_ne ((constProdPMF C.Q₀ m).apply_ne_top u)
      have hP_pos : 0 < (ppmBlockPMF C.Q₀ C.Q₁ m hm u).toReal :=
        ppmBlockPMF_pos_of_prodPMF_ne_zero C hm k hW
      have hratio_W :
          (prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u).toReal /
            (constProdPMF C.Q₀ m u).toReal = (C.Q₁ (u k)).toReal / (C.Q₀ (u k)).toReal := by
        rw [toReal_prodPMF_apply, constProdPMF_def, toReal_prodPMF_apply,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ (C.Q₀ (u j)).toReal) (Finset.mem_univ k),
          ite_eq_left rfl]
        have htail_eq :
            ∏ j ∈ Finset.univ.erase k, ((if j = k then C.Q₁ else C.Q₀) (u j)).toReal =
              ∏ j ∈ Finset.univ.erase k, (C.Q₀ (u j)).toReal := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
        have htail_ne : ∏ j ∈ Finset.univ.erase k, (C.Q₀ (u j)).toReal ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
          intro hj0
          apply hQ₀_ne
          rw [constProdPMF_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          rwa [ENNReal.toReal_eq_zero_iff, or_iff_left (C.Q₀.apply_ne_top _)] at hj0
        rw [htail_eq, mul_div_mul_right _ _ htail_ne]
      have hlog_sub : blockWardenLLR C m hm (k, u) =
          Real.log ((C.Q₁ (u k)).toReal / (C.Q₀ (u k)).toReal) -
            Real.log ((ppmBlockPMF C.Q₀ C.Q₁ m hm u).toReal /
              (constProdPMF C.Q₀ m u).toReal) := by
        rw [blockWardenLLR, ← hratio_W,
          ← Real.log_div (div_pos hW_pos hQ₀_pos).ne' (div_pos hP_pos hQ₀_pos).ne']
        congr 1
        field_simp [hQ₀_pos.ne', hP_pos.ne']
      rw [hlog_sub]
      ring
  simp_rw [hrew, Finset.sum_sub_distrib]
  have hfirst : ∑ k : Fin m, ∑ u : Fin m → Z, (1 / (m : ℝ)) *
      ((prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u).toReal *
        Real.log ((C.Q₁ (u k)).toReal / (C.Q₀ (u k)).toReal)) = C.D_Q := by
    have hk_eq : ∀ k : Fin m, ∑ u : Fin m → Z, (1 / (m : ℝ)) *
        ((prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u).toReal *
          Real.log ((C.Q₁ (u k)).toReal / (C.Q₀ (u k)).toReal)) = (1 / (m : ℝ)) * C.D_Q :=
      fun k ↦ by
        rw [← Finset.mul_sum,
          sum_prodPMF_single_gen (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) k
            (fun a ↦ Real.log ((C.Q₁ a).toReal / (C.Q₀ a).toReal))]
        simp only [↓reduceIte]
        rfl
    simp_rw [hk_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hsecond : ∑ k : Fin m, ∑ u : Fin m → Z, (1 / (m : ℝ)) *
      ((prodPMF (fun j : Fin m ↦ if j = k then C.Q₁ else C.Q₀) u).toReal *
        Real.log ((ppmBlockPMF C.Q₀ C.Q₁ m hm u).toReal / (constProdPMF C.Q₀ m u).toReal)) =
      klPMF (ppmBlockPMF C.Q₀ C.Q₁ m hm) (constProdPMF C.Q₀ m) := by
    rw [Finset.sum_comm, klPMF_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    rw [toReal_ppmBlockPMF_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [toReal_prodPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [hfirst, hsecond]
  linarith [klPMF_nonneg (ppmBlockPMF C.Q₀ C.Q₁ m hm) (constProdPMF C.Q₀ m)
    (ppmBlockPMF_warden_ac C m hm)]

private lemma ppmWardenJointPMF_map_proj {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n) :
    (ppmWardenJointPMF C n m l hm hml).map
      (fun p : (Fin l → Fin m) × (Fin n → Z) ↦
        fun i : Fin l ↦ (p.1 i, ((ppmCanonicalEquiv n m l hml Z).symm p.2).1 i)) =
      constProdPMF (blockWardenJointPMF C m hm) l := by
  classical
  let e := ppmCanonicalEquiv n m l hml Z
  let proj : (Fin l → Fin m) × (Fin n → Z) → (Fin l → Fin m × (Fin m → Z)) :=
    fun p i ↦ (p.1 i, (e.symm p.2).1 i)
  ext s
  change ((ppmWardenJointPMF C n m l hm hml).map proj) s = _
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun pos _ ↦
    ((e.sum_comp _).symm.trans (Fintype.sum_prod_type _))).trans ?_
  have hpos_split : ∀ (pos : Fin l → Fin m) (zb : Fin l → Fin m → Z)
      (zt : Fin (n - m * l) → Z),
      ppmWardenJointPMF C n m l hm hml (pos, e (zb, zt)) =
        (∏ i : Fin l, blockWardenJointPMF C m hm (pos i, zb i)) *
          constProdPMF C.Q₀ (n - m * l) zt := fun pos zb zt ↦ by
    rw [ppmWardenJointPMF_apply, constProdPMF_apply, channelProdPMF_warden_ppmCodeword,
      e.symm_apply_apply]
    calc (∏ i : Fin l, uniformFinPMF m hm (pos i)) *
          ((∏ i : Fin l, prodPMF (fun j : Fin m ↦ if j = pos i then C.Q₁ else C.Q₀) (zb i)) *
            constProdPMF C.Q₀ (n - m * l) zt)
        = ((∏ i : Fin l, uniformFinPMF m hm (pos i)) *
            (∏ i : Fin l,
              prodPMF (fun j : Fin m ↦ if j = pos i then C.Q₁ else C.Q₀) (zb i))) *
            constProdPMF C.Q₀ (n - m * l) zt := by rw [mul_assoc]
      _ = (∏ i : Fin l, blockWardenJointPMF C m hm (pos i, zb i)) *
            constProdPMF C.Q₀ (n - m * l) zt := by
          congr 1
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact (blockWardenJointPMF_apply C m hm (pos i, zb i)).symm
  have hproj_eq : ∀ (pos : Fin l → Fin m) (zb : Fin l → Fin m → Z) (zt : Fin (n - m * l) → Z),
      proj (pos, e (zb, zt)) = fun i ↦ (pos i, zb i) := fun pos zb zt ↦ by
    ext i <;> simp [proj, e]
  simp_rw [hproj_eq, hpos_split]
  rw [Finset.sum_eq_single (fun i ↦ (s i).1)]
  · rw [Finset.sum_eq_single (fun i ↦ (s i).2)]
    · dsimp only
      simp only [↓reduceIte]
      have hsum1 : ∑ zt : Fin (n - m * l) → Z, constProdPMF C.Q₀ (n - m * l) zt = 1 := by
        rw [← (constProdPMF C.Q₀ (n - m * l)).tsum_coe, tsum_fintype]
      rw [← Finset.mul_sum, hsum1, mul_one, constProdPMF_apply]
    · intro zb _ hzb
      have hne : s ≠ fun i ↦ ((s i).1, zb i) := fun h ↦
        hzb (funext fun i ↦ (congrArg Prod.snd (congrFun h i)).symm)
      dsimp only
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro pos _ hpos
    refine Finset.sum_eq_zero fun zb _ ↦ ?_
    have hne : s ≠ fun i ↦ (pos i, zb i) := fun h ↦
      hpos (funext fun i ↦ (congrArg Prod.fst (congrFun h i)).symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma wardenPPMLLR_eq_sum_block {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n)
    {p : (Fin l → Fin m) × (Fin n → Z)} (hp : ppmWardenJointPMF C n m l hm hml p ≠ 0) :
    wardenPPMLLR C n m l hm hml p.1 p.2 =
      ∑ i : Fin l,
        blockWardenLLR C m hm (p.1 i, ((ppmCanonicalEquiv n m l hml Z).symm p.2).1 i) := by
  let e := ppmCanonicalEquiv n m l hml Z
  rw [ppmWardenJointPMF_apply, mul_ne_zero_iff] at hp
  have hW_ne := hp.2
  rw [wardenPPMLLR_def, channelProdPMF_warden_ppmCodeword, ppmWardenDist_apply_eq,
    ppmBlockProdPMF_apply]
  have htail_ne : constProdPMF C.Q₀ (n - m * l) (e.symm p.2).2 ≠ 0 := by
    intro h0
    apply hW_ne
    rw [channelProdPMF_warden_ppmCodeword]
    exact mul_eq_zero_of_right _ h0
  have hblock_ne : ∀ i : Fin l,
      prodPMF (fun j : Fin m ↦ if j = p.1 i then C.Q₁ else C.Q₀) ((e.symm p.2).1 i) ≠ 0 := by
    intro i hi
    apply hW_ne
    rw [channelProdPMF_warden_ppmCodeword]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) hi) _
  have hppm_block_pos : ∀ i : Fin l,
      0 < (ppmBlockPMF C.Q₀ C.Q₁ m hm ((e.symm p.2).1 i)).toReal :=
    fun i ↦ ppmBlockPMF_pos_of_prodPMF_ne_zero C hm (p.1 i) (hblock_ne i)
  have htail_pos :
      (constProdPMF C.Q₀ (n - m * l) ((ppmCanonicalEquiv n m l hml Z).symm p.2).2).toReal ≠ 0 :=
    (ENNReal.toReal_pos htail_ne ((constProdPMF C.Q₀ (n - m * l)).apply_ne_top _)).ne'
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod,
    mul_div_mul_right _ _ htail_pos, ← Finset.prod_div_distrib, Real.log_prod]
  · rfl
  · intro i _
    exact div_ne_zero
      (ENNReal.toReal_pos (hblock_ne i) (PMF.apply_ne_top _ _)).ne'
      (hppm_block_pos i).ne'

private lemma wardenPPMLLR_one_eq_zero {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n l : ℕ) (hml : 1 * l ≤ n)
    (pos : Fin l → Fin 1) (z : Fin n → Z) :
    wardenPPMLLR C n 1 l Nat.one_pos hml pos z = 0 := by
  rw [wardenPPMLLR_def, channelProdPMF_warden_ppmCodeword, ppmWardenDist_apply_eq]
  have hblock : ∀ i : Fin l,
      prodPMF (fun j : Fin 1 ↦ if j = pos i then C.Q₁ else C.Q₀)
          (((ppmCanonicalEquiv n 1 l hml Z).symm z).1 i) =
        ppmBlockPMF C.Q₀ C.Q₁ 1 Nat.one_pos
          (((ppmCanonicalEquiv n 1 l hml Z).symm z).1 i) := fun i ↦ by
    rw [ppmBlockPMF_apply, prodPMF_apply]
    have hpos_i : pos i = 0 := Subsingleton.elim _ _
    simp [hpos_i]
  have hprod_eq :
      (∏ i : Fin l, prodPMF (fun j : Fin 1 ↦ if j = pos i then C.Q₁ else C.Q₀)
          (((ppmCanonicalEquiv n 1 l hml Z).symm z).1 i)) =
        ppmBlockProdPMF C.Q₀ C.Q₁ 1 l Nat.one_pos
          ((ppmCanonicalEquiv n 1 l hml Z).symm z).1 := by
    rw [ppmBlockProdPMF_def, constProdPMF_def, prodPMF_def]
    exact Finset.prod_congr rfl fun i _ ↦ hblock i
  rw [hprod_eq]
  by_cases h0 : (ppmBlockProdPMF C.Q₀ C.Q₁ 1 l Nat.one_pos
      ((ppmCanonicalEquiv n 1 l hml Z).symm z).1 *
      constProdPMF C.Q₀ (n - 1 * l)
        ((ppmCanonicalEquiv n 1 l hml Z).symm z).2).toReal = 0
  · rw [h0, zero_div, Real.log_zero]
  · rw [div_self h0, Real.log_one]

/-- PPM warden LLR Hoeffding concentration:
for all `0 < m`, `0 < l`, `m * l ≤ n`, and `0 ≤ η`, the upper tail of `wardenPPMLLR` above
`l * D_Q + η` under `ppmWardenJointPMF` is bounded by
`exp(-2 * η^2 / (l * (log m + C_w)^2))` for a channel-dependent constant `C_w > 0`. -/
theorem ppmWarden_llr_hoeffding {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (C : BinaryCovertDMC Y Z) :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ {n m l : ℕ} (hm : 0 < m) (_hl : 0 < l) (hml : m * l ≤ n)
      {η : ℝ}, 0 ≤ η →
      (ppmWardenJointPMF C n m l hm hml).toMeasure.real
          {p | (l : ℝ) * C.D_Q + η ≤ wardenPPMLLR C n m l hm hml p.1 p.2} ≤
        Real.exp (-2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w) ^ 2)) := by
  classical
  have haMax_pos : 0 < 1 + aMax C := by linarith [(aMin_lt_zero_and_zero_lt_aMax C).2]
  have hcmin_pos : 0 < qRatioMin C := qRatioMin_pos C
  let C_w0 : ℝ := Real.log ((1 + aMax C) / qRatioMin C)
  have hCw0_nn : 0 ≤ C_w0 :=
    Real.log_nonneg ((one_le_div hcmin_pos).mpr (qRatioMin_le_one_add_aMax C))
  let C_w : ℝ := C_w0 + 1
  have hCw_pos : 0 < C_w := by linarith
  refine ⟨C_w, hCw_pos, fun {n m l} hm hl hml {η} hη ↦ ?_⟩
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have hempty : {p : (Fin l → Fin 1) × (Fin n → Z) |
        (l : ℝ) * C.D_Q + η ≤ wardenPPMLLR C n 1 l hm hml p.1 p.2} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [wardenPPMLLR_one_eq_zero]
      exact add_pos_of_pos_of_nonneg (mul_pos hl_pos C.D_Q_pos) hη
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · let proj : (Fin l → Fin m) × (Fin n → Z) → (Fin l → Fin m × (Fin m → Z)) :=
      fun p i ↦ (p.1 i, ((ppmCanonicalEquiv n m l hml Z).symm p.2).1 i)
    have hproj_meas : Measurable proj := fun _ _ ↦ (Set.toFinite _).measurableSet
    let μJ := (ppmWardenJointPMF C n m l hm hml).toMeasure
    let μB := (constProdPMF (blockWardenJointPMF C m hm) l).toMeasure
    have hmap : μJ.map proj = μB := by
      dsimp only [μJ, μB]
      rw [PMF.toMeasure_map proj _ hproj_meas, ppmWardenJointPMF_map_proj]
    let a0 : ℝ := Real.log (qRatioMin C / (1 + aMax C))
    let b0 : ℝ := Real.log (m : ℝ)
    let μ_blk : ℝ := ∫ q : Fin m × (Fin m → Z), blockWardenLLR C m hm q
      ∂(blockWardenJointPMF C m hm).toMeasure
    have hμ_blk_le : μ_blk ≤ C.D_Q := integral_blockWardenLLR_le C m hm
    let X : Fin l → (Fin l → Fin m × (Fin m → Z)) → ℝ :=
      fun i s ↦ blockWardenLLR C m hm (s i) - μ_blk
    have hX_indep : iIndepFun X μB := by
      rw [show μB = Measure.pi fun _ : Fin l ↦ (blockWardenJointPMF C m hm).toMeasure from
        constProdPMF_toMeasure _ _]
      exact iIndepFun_pi fun i ↦
        (measurable_of_countable (fun q ↦ blockWardenLLR C m hm q - μ_blk)).aemeasurable
    have hcoord_mem : ∀ i : Fin l, ∀ᵐ s ∂μB,
        blockWardenLLR C m hm (s i) ∈ Set.Icc a0 b0 := by
      intro i
      rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet,
        Set.disjoint_left]
      intro s hs_supp hs_nmem
      change blockWardenLLR C m hm (s i) ∈ Set.Icc a0 b0 → False at hs_nmem
      exact hs_nmem (blockWardenLLR_mem_Icc C m hm (by
        intro h0
        apply (PMF.mem_support_iff _ s).mp hs_supp
        rw [constProdPMF_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0))
    have hcoord_int : ∀ i : Fin l,
        ∫ s : Fin l → Fin m × (Fin m → Z), blockWardenLLR C m hm (s i) ∂μB = μ_blk := by
      intro i
      rw [show μB = Measure.pi fun _ : Fin l ↦ (blockWardenJointPMF C m hm).toMeasure from
        constProdPMF_toMeasure _ _]
      have hm_eval : AEMeasurable (fun s : Fin l → Fin m × (Fin m → Z) ↦ s i)
          (Measure.pi fun _ : Fin l ↦ (blockWardenJointPMF C m hm).toMeasure) :=
        (measurable_pi_apply i).aemeasurable
      have hmp : Measure.map (fun s : Fin l → Fin m × (Fin m → Z) ↦ s i)
          (Measure.pi fun _ : Fin l ↦ (blockWardenJointPMF C m hm).toMeasure) =
          (blockWardenJointPMF C m hm).toMeasure :=
        (measurePreserving_eval (fun _ : Fin l ↦ (blockWardenJointPMF C m hm).toMeasure) i).map_eq
      have ha : AEStronglyMeasurable (blockWardenLLR C m hm)
          (Measure.map (fun s : Fin l → Fin m × (Fin m → Z) ↦ s i)
            (Measure.pi fun _ : Fin l ↦ (blockWardenJointPMF C m hm).toMeasure)) :=
        hmp ▸ (measurable_of_countable (blockWardenLLR C m hm)).aestronglyMeasurable
      rw [← integral_map hm_eval ha, hmp]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have ha0_le_b0 : a0 ≤ b0 := by
      have hratio_le : qRatioMin C / (1 + aMax C) ≤ (m : ℝ) :=
        ((div_le_one haMax_pos).mpr (qRatioMin_le_one_add_aMax C)).trans
          (by exact_mod_cast hm)
      exact Real.log_le_log (div_pos hcmin_pos haMax_pos) hratio_le
    have hwidth : b0 - a0 = Real.log (m : ℝ) + C_w0 := by
      dsimp only [a0, b0, C_w0]
      rw [Real.log_div hcmin_pos.ne' haMax_pos.ne',
        Real.log_div haMax_pos.ne' hcmin_pos.ne']
      ring
    let c0 : ℝ≥0 := (‖b0 - a0‖₊ / 2) ^ 2
    have hc0_val : (c0 : ℝ) = ((Real.log (m : ℝ) + C_w0) / 2) ^ 2 := by
      have hnn : 0 ≤ b0 - a0 := sub_nonneg.mpr ha0_le_b0
      simp only [c0, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        hwidth]
      rw [Real.norm_of_nonneg (hwidth ▸ hnn)]
    have hX_subG : ∀ i ∈ (Finset.univ : Finset (Fin l)), HasSubgaussianMGF (X i) c0 μB :=
      fun i _ ↦ by
        have hsub := hasSubgaussianMGF_of_mem_Icc
          ((measurable_of_countable (blockWardenLLR C m hm)).comp
            (measurable_pi_apply i)).aemeasurable
          (hcoord_mem i)
        have hEq : (fun ω ↦ blockWardenLLR C m hm (ω i) -
            ∫ s, blockWardenLLR C m hm (s i) ∂μB) = X i := by
          ext s
          change blockWardenLLR C m hm (s i) -
              ∫ x, blockWardenLLR C m hm (x i) ∂μB = blockWardenLLR C m hm (s i) - μ_blk
          rw [hcoord_int i]
        rwa [← hEq]
    let ε_H : ℝ := (l : ℝ) * (C.D_Q - μ_blk) + η
    have hε_H_ge : η ≤ ε_H := by
      have hnn : 0 ≤ (l : ℝ) * (C.D_Q - μ_blk) := mul_nonneg hl_pos.le (sub_nonneg.mpr hμ_blk_le)
      linarith
    have hε_H_nn : 0 ≤ ε_H := hη.trans hε_H_ge
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep hX_subG hε_H_nn
    have hset_sub :
        {p : (Fin l → Fin m) × (Fin n → Z) |
            (l : ℝ) * C.D_Q + η ≤ wardenPPMLLR C n m l hm hml p.1 p.2} ⊆
          (proj ⁻¹' {s | ε_H ≤ ∑ i : Fin l, X i s}) ∪
            {p | ppmWardenJointPMF C n m l hm hml p = 0} := by
      intro p hp
      by_cases h0 : ppmWardenJointPMF C n m l hm hml p = 0
      · exact Or.inr h0
      · left
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp ⊢
        rw [wardenPPMLLR_eq_sum_block C n m l hm hml h0] at hp
        have hsum_X : ∑ i : Fin l, X i (proj p) =
            (∑ i : Fin l, blockWardenLLR C m hm (proj p i)) - (l : ℝ) * μ_blk := by
          simp only [X, proj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
        rw [hsum_X]
        dsimp only [ε_H]
        linarith
    have hnull : μJ.real {p | ppmWardenJointPMF C n m l hm hml p = 0} = 0 := by
      rw [measureReal_eq_zero_iff, PMF.toMeasure_apply_eq_zero_iff _
        (Set.toFinite _).measurableSet, Set.disjoint_left]
      intro p hp_supp hp_zero
      exact ((PMF.mem_support_iff _ p).mp hp_supp) hp_zero
    have hmeas_le :
        μJ.real {p | (l : ℝ) * C.D_Q + η ≤ wardenPPMLLR C n m l hm hml p.1 p.2} ≤
          μB.real {s | ε_H ≤ ∑ i : Fin l, X i s} := by
      calc μJ.real {p | (l : ℝ) * C.D_Q + η ≤ wardenPPMLLR C n m l hm hml p.1 p.2}
          ≤ μJ.real ((proj ⁻¹' {s | ε_H ≤ ∑ i : Fin l, X i s}) ∪
              {p | ppmWardenJointPMF C n m l hm hml p = 0}) := measureReal_mono hset_sub
        _ ≤ μJ.real (proj ⁻¹' {s | ε_H ≤ ∑ i : Fin l, X i s}) +
              μJ.real {p | ppmWardenJointPMF C n m l hm hml p = 0} := measureReal_union_le _ _
        _ = μB.real {s | ε_H ≤ ∑ i : Fin l, X i s} := by
            rw [hnull, add_zero, ← hmap, Measure.real, Measure.real,
              Measure.map_apply hproj_meas (Set.toFinite _).measurableSet]
    have hsum_c0 : (2 * ((∑ _i : Fin l, c0 : ℝ≥0) : ℝ)) =
        (l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2 / 2 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
        hc0_val]
      ring
    have hexp_le1 : Real.exp (-ε_H ^ 2 / (2 * ((∑ _i : Fin l, c0 : ℝ≥0) : ℝ))) ≤
        Real.exp (-2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2)) := by
      have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
      have hden_pos : 0 < (l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2 := by positivity
      have hsq : η ^ 2 ≤ ε_H ^ 2 := pow_le_pow_left₀ hη hε_H_ge 2
      rw [Real.exp_le_exp, hsum_c0,
        show -ε_H ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2 / 2) =
          -(2 * ε_H ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2)) by
          field_simp [hden_pos.ne'],
        show -2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2) =
          -(2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2)) by ring,
        neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have hexp_le2 : Real.exp (-2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2)) ≤
        Real.exp (-2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w) ^ 2)) := by
      have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
      have hden0_pos : 0 < (l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2 := by positivity
      have hden_le : (l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2 ≤
          (l : ℝ) * (Real.log (m : ℝ) + C_w) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hl_pos.le
        exact pow_le_pow_left₀ (by linarith) (by dsimp [C_w]; linarith) 2
      rw [Real.exp_le_exp,
        show -2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2) =
          -(2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w0) ^ 2)) by ring,
        show -2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w) ^ 2) =
          -(2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w) ^ 2)) by ring,
        neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hden0_pos hden_le
    exact hmeas_le.trans (hhoeff.trans (hexp_le1.trans hexp_le2))

/-- PPM warden LLR Hoeffding concentration for `2 ≤ m`: simplifies `(log m + C_w)^2 ≤ C * (log m)^2`
to give `exp(-c_G2 * η^2 / (l * (log m)^2))` with `c_G2 > 0` depending only on `C`. -/
theorem ppmWarden_llr_hoeffding_of_two_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (C : BinaryCovertDMC Y Z) :
    ∃ c_G2 : ℝ, 0 < c_G2 ∧ ∀ {n m l : ℕ} (hm : 0 < m) (_hm2 : 2 ≤ m) (_hl : 0 < l)
      (hml : m * l ≤ n) {η : ℝ}, 0 ≤ η →
      (ppmWardenJointPMF C n m l hm hml).toMeasure.real
          {p | (l : ℝ) * C.D_Q + η ≤ wardenPPMLLR C n m l hm hml p.1 p.2} ≤
        Real.exp (-c_G2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ)) ^ 2)) := by
  obtain ⟨C_w, hCw_pos, hhoeff⟩ := ppmWarden_llr_hoeffding C
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c_scale : ℝ := 1 + C_w / Real.log 2
  have hc_scale_pos : 0 < c_scale := by positivity
  let c_G2 : ℝ := 2 / c_scale ^ 2
  have hc_G2_pos : 0 < c_G2 := by positivity
  refine ⟨c_G2, hc_G2_pos, fun {n m l} hm hm2 hl hml {η} hη ↦ ?_⟩
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hlogm_ge : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
  have hlogm_pos : 0 < Real.log (m : ℝ) := hlog2_pos.trans_le hlogm_ge
  have hlin : Real.log (m : ℝ) + C_w ≤ c_scale * Real.log (m : ℝ) := by
    have hCw_le : C_w ≤ (C_w / Real.log 2) * Real.log (m : ℝ) := by
      calc C_w = (C_w / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (C_w / Real.log 2) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_left hlogm_ge (div_nonneg hCw_pos.le hlog2_pos.le)
    dsimp only [c_scale]
    linarith
  have hsq : (Real.log (m : ℝ) + C_w) ^ 2 ≤ c_scale ^ 2 * (Real.log (m : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hlin 2
    rwa [mul_pow] at this
  have hden1 : 0 < (l : ℝ) * (Real.log (m : ℝ) + C_w) ^ 2 := by positivity
  have hden2 : 0 < (l : ℝ) * (c_scale ^ 2 * (Real.log (m : ℝ)) ^ 2) := by positivity
  have hdiv_le : 2 * η ^ 2 / ((l : ℝ) * (c_scale ^ 2 * (Real.log (m : ℝ)) ^ 2)) ≤
      2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ) + C_w) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hden1 (mul_le_mul_of_nonneg_left hsq hl_pos.le)
  have hrew : c_G2 * η ^ 2 / ((l : ℝ) * (Real.log (m : ℝ)) ^ 2) =
      2 * η ^ 2 / ((l : ℝ) * (c_scale ^ 2 * (Real.log (m : ℝ)) ^ 2)) := by
    dsimp only [c_G2]
    field_simp [hc_scale_pos.ne', hl_pos.ne', hlogm_pos.ne']
  refine (hhoeff hm hl hml hη).trans ?_
  rw [Real.exp_le_exp, neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff, hrew]
  exact hdiv_le

end WardenLLRHoeffding

/-! ### 2. Threshold decoder and pairwise confusion bound -/

section ThresholdDecoder

/-- Information-spectrum threshold decoder: returns the unique message `w : Fin M` satisfying
`exp γ * P₀^{⊗ n}(y) < W_{Y|X}^{⊗ n}(y | enc s w)`, or `⟨0, hM⟩` otherwise. -/
noncomputable def thresholdDecoder {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {M K n : ℕ} (hM : 0 < M)
    (enc : Fin K → Fin M → (Fin n → Bool)) (γ : ℝ) (y : Fin n → Y) (s : Fin K) : Fin M :=
  let passes : Fin M → Prop := fun w ↦
    Real.exp γ * (constProdPMF C.P₀ n y).toReal <
      (channelProdPMF C.mainChannel (enc s w) y).toReal
  if h : ∃ w : Fin M, ∀ w' : Fin M, passes w' ↔ w' = w then Classical.choose h else ⟨0, hM⟩

/-- Definitional unfolding of `thresholdDecoder`. -/
theorem thresholdDecoder_def {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {M K n : ℕ} (hM : 0 < M)
    (enc : Fin K → Fin M → (Fin n → Bool)) (γ : ℝ) (y : Fin n → Y) (s : Fin K) :
    thresholdDecoder C hM enc γ y s =
      let passes : Fin M → Prop := fun w ↦
        Real.exp γ * (constProdPMF C.P₀ n y).toReal <
          (channelProdPMF C.mainChannel (enc s w) y).toReal
      if h : ∃ w : Fin M, ∀ w' : Fin M, passes w' ↔ w' = w then Classical.choose h else ⟨0, hM⟩ :=
  rfl

/-- Threshold exceedance `exp γ * P₀^{⊗ n}(y) < W(y | x)` is equivalent to strict positivity
`0 < W(y | x)` together with `γ < mainInfoDensity C x y`. -/
theorem lt_channelProdPMF_main_iff_pos_and_lt_mainInfoDensity {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) (y : Fin n → Y) (γ : ℝ) :
    Real.exp γ * (constProdPMF C.P₀ n y).toReal < (channelProdPMF C.mainChannel x y).toReal ↔
      0 < (channelProdPMF C.mainChannel x y).toReal ∧ γ < mainInfoDensity C x y := by
  constructor
  · intro hlt
    have hpos : 0 < (channelProdPMF C.mainChannel x y).toReal :=
      lt_of_le_of_lt (mul_nonneg (Real.exp_pos γ).le ENNReal.toReal_nonneg) hlt
    obtain ⟨hP₀_pos, hexp⟩ := exp_mainInfoDensity_mul_constProdPMF C x y hpos
    rw [← hexp, mul_lt_mul_iff_left₀ hP₀_pos, Real.exp_lt_exp] at hlt
    exact ⟨hpos, hlt⟩
  · rintro ⟨hpos, hinfo⟩
    obtain ⟨hP₀_pos, hexp⟩ := exp_mainInfoDensity_mul_constProdPMF C x y hpos
    rw [← hexp, mul_lt_mul_iff_left₀ hP₀_pos, Real.exp_lt_exp]
    exact hinfo

/-- When `w` uniquely passes the threshold test at `(y, s)`, `thresholdDecoder` outputs `w`. -/
theorem thresholdDecoder_eq_of_unique {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {M K n : ℕ} (hM : 0 < M)
    (enc : Fin K → Fin M → (Fin n → Bool)) (γ : ℝ) (y : Fin n → Y) (s : Fin K) (w : Fin M)
    (hw_pass : Real.exp γ * (constProdPMF C.P₀ n y).toReal <
      (channelProdPMF C.mainChannel (enc s w) y).toReal)
    (hother : ∀ w' : Fin M, w' ≠ w →
      (channelProdPMF C.mainChannel (enc s w') y).toReal ≤
        Real.exp γ * (constProdPMF C.P₀ n y).toReal) :
    thresholdDecoder C hM enc γ y s = w := by
  rw [thresholdDecoder_def]
  have hex : ∃ u : Fin M, ∀ w' : Fin M,
      (Real.exp γ * (constProdPMF C.P₀ n y).toReal <
        (channelProdPMF C.mainChannel (enc s w') y).toReal) ↔ w' = u := by
    refine ⟨w, fun w' ↦ ⟨fun hpass ↦ ?_, fun h ↦ h ▸ hw_pass⟩⟩
    by_contra hne
    exact absurd hpass (not_lt_of_ge (hother w' hne))
  rw [dite_eq_left hex]
  exact ((Classical.choose_spec hex w).mp hw_pass).symm

private lemma measureReal_pmf_eq_sum_loc {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF α) (E : Set α) [DecidablePred (· ∈ E)] :
    P.toMeasure.real E = ∑ a : α, if a ∈ E then (P a).toReal else 0 := by
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  rw [Measure.real, PMF.toMeasure_apply P hE, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ by by_cases ha : a ∈ E <;> simp [ha, P.apply_ne_top a]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ E <;> simp [ha]

/-- Per-pair error bound for `thresholdDecoder`: the decoding error probability at `(s, w)` is at
most the information-density miss probability plus the sum of pairwise threshold-confusion
probabilities over `w' ≠ w`. -/
theorem errProb_thresholdDecoder_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (C : BinaryCovertDMC Y Z) {M K n : ℕ} (code : CovertCode Y Z M K n) (γ : ℝ)
    (hdec : code.decoder = thresholdDecoder C code.M_pos code.encoder γ)
    (s : Fin K) (w : Fin M) :
    code.errProb C s w ≤
      (channelProdPMF C.mainChannel (code.encoder s w)).toMeasure.real
          {y | mainInfoDensity C (code.encoder s w) y ≤ γ} +
        ∑ w' ∈ Finset.univ.erase w,
          (channelProdPMF C.mainChannel (code.encoder s w)).toMeasure.real
            {y | Real.exp γ * (constProdPMF C.P₀ n y).toReal <
              (channelProdPMF C.mainChannel (code.encoder s w') y).toReal} := by
  classical
  rw [CovertCode.errProb_def, measureReal_pmf_eq_sum_loc]
  simp_rw [measureReal_pmf_eq_sum_loc]
  have hsum_swap :
      (∑ w' ∈ Finset.univ.erase w, ∑ y : Fin n → Y,
        if y ∈ {y' | Real.exp γ * (constProdPMF C.P₀ n y').toReal <
            (channelProdPMF C.mainChannel (code.encoder s w') y').toReal}
        then (channelProdPMF C.mainChannel (code.encoder s w) y).toReal else 0) =
      ∑ y : Fin n → Y, ∑ w' ∈ Finset.univ.erase w,
        if Real.exp γ * (constProdPMF C.P₀ n y).toReal <
            (channelProdPMF C.mainChannel (code.encoder s w') y).toReal
        then (channelProdPMF C.mainChannel (code.encoder s w) y).toReal else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
    simp [Set.mem_ofPred_eq]
  rw [hsum_swap, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hne : code.decoder y s ≠ w
  · rw [ite_eq_left hne]
    by_cases hinfo : mainInfoDensity C (code.encoder s w) y ≤ γ
    · rw [ite_eq_left (by simpa [Set.mem_ofPred_eq] using hinfo)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun w' _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    · rw [ite_eq_right (by simpa [Set.mem_ofPred_eq] using hinfo), zero_add]
      by_cases hW0 : (channelProdPMF C.mainChannel (code.encoder s w) y).toReal = 0
      · rw [hW0]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> exact le_rfl
      · have hW_pos : 0 < (channelProdPMF C.mainChannel (code.encoder s w) y).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hW0)
        have hw_pass : Real.exp γ * (constProdPMF C.P₀ n y).toReal <
            (channelProdPMF C.mainChannel (code.encoder s w) y).toReal :=
          (lt_channelProdPMF_main_iff_pos_and_lt_mainInfoDensity C (code.encoder s w) y γ).mpr
            ⟨hW_pos, lt_of_not_ge hinfo⟩
        have hex_other : ∃ w' ∈ Finset.univ.erase w,
            Real.exp γ * (constProdPMF C.P₀ n y).toReal <
              (channelProdPMF C.mainChannel (code.encoder s w') y).toReal := by
          by_contra hnone
          push Not at hnone
          apply hne
          rw [hdec]
          exact thresholdDecoder_eq_of_unique C code.M_pos code.encoder γ y s w hw_pass
            fun w' hw' ↦ hnone w' (Finset.mem_erase.mpr ⟨hw', Finset.mem_univ w'⟩)
        obtain ⟨w', hw'_mem, hw'_pass⟩ := hex_other
        have hterm := Finset.single_le_sum (f := fun u : Fin M ↦
          if Real.exp γ * (constProdPMF C.P₀ n y).toReal <
              (channelProdPMF C.mainChannel (code.encoder s u) y).toReal
          then (channelProdPMF C.mainChannel (code.encoder s w) y).toReal else 0)
          (fun u _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hw'_mem
        rwa [ite_eq_left hw'_pass] at hterm
  · rw [ite_eq_right hne]
    refine add_nonneg (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])

/-- Expected pairwise threshold-confusion bound: for any fixed PPM codeword `pos₁` and threshold
`γ`, averaging the confusion probability `Pr_{W(· | x₁)}{exp γ * P₀^{⊗ n}(Y) < W(Y | X₂)}` over a
random PPM codeword `X₂` drawn from `ppmInputPMF` yields at most
`exp (-γ + l * χ₂(P₁ ‖ P₀) / m)`. -/
theorem random_ppm_pairwise_confusion_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hl : 0 < l) (hml : m * l ≤ n)
    (pos₁ : Fin l → Fin m) (γ : ℝ) :
    ∑ pos₂ : Fin l → Fin m, (constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
      (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁)).toMeasure.real
        {y | Real.exp γ * (constProdPMF C.P₀ n y).toReal <
          (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y).toReal} ≤
      Real.exp (-γ + (l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ)) := by
  classical
  simp_rw [measureReal_pmf_eq_sum_loc, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpt : ∀ y : Fin n → Y,
      (∑ pos₂ : Fin l → Fin m, (constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
        if y ∈ {y' | Real.exp γ * (constProdPMF C.P₀ n y').toReal <
            (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y').toReal}
        then (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal else 0) ≤
      Real.exp (-γ) *
        ((channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal *
          ((ppmMainDist C n m l hm hml y).toReal / (constProdPMF C.P₀ n y).toReal)) := by
    intro y
    by_cases hP₀ : constProdPMF C.P₀ n y = 0
    · have hW₁ : channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y = 0 := by
        rw [constProdPMF_apply, Finset.prod_eq_zero_iff] at hP₀
        obtain ⟨k, _, hk⟩ := hP₀
        rw [channelProdPMF_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        cases ppmCodeword n m l hml pos₁ k
        · exact hk
        · exact C.main_ac (y k) hk
      simp [hW₁]
    · have hP₀_pos : 0 < (constProdPMF C.P₀ n y).toReal :=
        ENNReal.toReal_pos hP₀ ((constProdPMF C.P₀ n).apply_ne_top y)
      have hterm : ∀ pos₂ : Fin l → Fin m,
          (constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
            (if y ∈ {y' | Real.exp γ * (constProdPMF C.P₀ n y').toReal <
                (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y').toReal}
            then (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal else 0) ≤
          Real.exp (-γ) *
            ((channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal *
              ((constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
                (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y).toReal /
                (constProdPMF C.P₀ n y).toReal)) := fun pos₂ ↦ by
        split_ifs with hy
        · simp only [Set.mem_ofPred_eq] at hy
          have h1 : 1 ≤ Real.exp (-γ) *
              ((channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y).toReal /
                (constProdPMF C.P₀ n y).toReal) := by
            rw [Real.exp_neg, inv_mul_eq_div, div_div,
              one_le_div (mul_pos hP₀_pos (Real.exp_pos γ)), mul_comm]
            exact hy.le
          have hnn : 0 ≤ (constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
              (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal :=
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          calc (constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
                (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal
              ≤ (constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
                  (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal *
                  (Real.exp (-γ) *
                    ((channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y).toReal /
                      (constProdPMF C.P₀ n y).toReal)) := le_mul_of_one_le_right hnn h1
            _ = _ := by ring
        · rw [mul_zero]
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ENNReal.toReal_nonneg
            (div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hP₀_pos.le))
      have havg : (ppmMainDist C n m l hm hml y).toReal =
          ∑ pos₂ : Fin l → Fin m,
            (constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
              (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y).toReal := by
        rw [← ppmInputPMF_bind_mainChannel C n m l hm hl hml, ppmInputPMF_def, PMF.bind_map,
          PMF.bind_apply, tsum_fintype]
        dsimp only [Function.comp_apply]
        rw [ENNReal.toReal_sum fun pos₂ _ ↦ ENNReal.mul_ne_top
          ((constProdPMF (uniformFinPMF m hm) l).apply_ne_top pos₂)
          ((channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂)).apply_ne_top y)]
        refine Finset.sum_congr rfl fun pos₂ _ ↦ ?_
        rw [ENNReal.toReal_mul]
      calc (∑ pos₂ : Fin l → Fin m, (constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
            if y ∈ {y' | Real.exp γ * (constProdPMF C.P₀ n y').toReal <
                (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y').toReal}
            then (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal else 0)
          ≤ ∑ pos₂ : Fin l → Fin m, Real.exp (-γ) *
              ((channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal *
                ((constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
                  (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y).toReal /
                  (constProdPMF C.P₀ n y).toReal)) :=
              Finset.sum_le_sum fun pos₂ _ ↦ hterm pos₂
        _ = Real.exp (-γ) *
              ((channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal *
                ((∑ pos₂ : Fin l → Fin m,
                  (constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
                    (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y).toReal) /
                  (constProdPMF C.P₀ n y).toReal)) := by
              rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
        _ = Real.exp (-γ) *
              ((channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal *
                ((ppmMainDist C n m l hm hml y).toReal / (constProdPMF C.P₀ n y).toReal)) := by
              rw [havg]
  calc (∑ y : Fin n → Y, ∑ pos₂ : Fin l → Fin m,
        (constProdPMF (uniformFinPMF m hm) l pos₂).toReal *
          if y ∈ {y' | Real.exp γ * (constProdPMF C.P₀ n y').toReal <
              (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y').toReal}
          then (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal else 0)
      ≤ ∑ y : Fin n → Y, Real.exp (-γ) *
          ((channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁) y).toReal *
            ((ppmMainDist C n m l hm hml y).toReal / (constProdPMF C.P₀ n y).toReal)) :=
          Finset.sum_le_sum fun y _ ↦ hpt y
    _ = Real.exp (-γ) * (1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ)) ^ l := by
          rw [← Finset.mul_sum, sum_channelProdPMF_mul_ppmMainDist_div]
    _ ≤ Real.exp (-γ) * Real.exp ((l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos (-γ)).le
          have hexp : 1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ) ≤
              Real.exp (chiSqPMF C.P₁ C.P₀ / (m : ℝ)) := by
            linarith [Real.add_one_le_exp (chiSqPMF C.P₁ C.P₀ / (m : ℝ))]
          have hnn : 0 ≤ 1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ) := by
            linarith [div_nonneg (chiSqPMF_nonneg C.P₁ C.P₀) (Nat.cast_nonneg m)]
          calc (1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ)) ^ l
              ≤ (Real.exp (chiSqPMF C.P₁ C.P₀ / (m : ℝ))) ^ l := pow_le_pow_left₀ hnn hexp l
            _ = Real.exp ((l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ)) := by
                rw [← Real.exp_nat_mul]; ring_nf
    _ = Real.exp (-γ + (l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ)) := (Real.exp_add _ _).symm

end ThresholdDecoder

end Papers.arxiv_2609_24675

end
