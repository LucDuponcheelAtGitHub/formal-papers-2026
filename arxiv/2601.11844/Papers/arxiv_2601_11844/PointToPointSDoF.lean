module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.ChannelBasics

import Mathlib.MeasureTheory.Function.Floor
import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.InformationTheory.ChannelCapacity.Converse
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Unconditional Cooperative SDoF Positivity for `1 ≤ r < K`

Establishes `quarter_le_sdof` (`1 / 4 ≤ sdof K r μ`) and `pos_sdof` (`0 < sdof K r μ`) for all
`1 ≤ r < K` under any bounded continuous fading law `IsBoundedFadingLaw H_max μ`, by embedding a
single-link quantized PAM discrete memoryless channel into `CoopBlockCode` and invoking the
channel coding theorem.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators ComplexOrder

private lemma measure_eq_of_singleton_eq_p2p {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ₁ μ₂ : Measure α}
    (hsing : ∀ x : α, μ₁ {x} = μ₂ {x}) : μ₁ = μ₂ := by
  ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ hsing x

private lemma dmcExtend_toMeasure_eq_pi_p2p {X Y : Type*} [Finite Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (l : ℕ) (W : DiscreteChannel X Y) (x : Fin l → X) :
    (dmcExtend l W x).toMeasure = Measure.pi fun b : Fin l ↦ (W (x b)).toMeasure := by
  refine measure_eq_of_singleton_eq_p2p fun y ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), dmcExtend_apply,
    PMF.pi_apply]
  have hs : ({y} : Set (Fin l → Y)) = Set.univ.pi fun b ↦ ({y b} : Set Y) := by
    ext z; simp [Set.mem_pi, funext_iff]
  rw [hs, Measure.pi_pi]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private def p2pGrid (Q : ℕ) (d : ℝ) (i : Fin Q) : ℝ :=
  (2 * (i.1 : ℝ) + 1 - (Q : ℝ)) * d

private lemma abs_p2pGrid_le {Q : ℕ} {d : ℝ} (hd : 0 ≤ d) (i : Fin Q) :
    |p2pGrid Q d i| ≤ (Q : ℝ) * d := by
  rw [p2pGrid, abs_mul, abs_of_nonneg hd]
  refine mul_le_mul_of_nonneg_right ?_ hd
  have hi_lt : (i.1 : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast i.2
  have hi_nn : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

private def p2pDec (Q : ℕ) (hQ : 1 ≤ Q) (d r : ℝ) : Fin Q :=
  ⟨min (Q - 1) (Int.floor ((r / d + (Q : ℝ)) / 2)).toNat,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hQ zero_lt_one)⟩

private lemma measurable_p2pDec (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ) :
    Measurable (p2pDec Q hQ d) := by
  have hcomp : p2pDec Q hQ d =
      (fun n : ℕ ↦ (⟨min (Q - 1) n, Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
        (Nat.sub_lt hQ zero_lt_one)⟩ : Fin Q)) ∘
        Int.toNat ∘ Int.floor ∘ (fun r : ℝ ↦ (r / d + (Q : ℝ)) / 2) :=
    funext fun r ↦ rfl
  rw [hcomp]
  exact Measurable.of_discrete.comp
    (Measurable.of_discrete.comp (Int.measurable_floor.comp (by fun_prop)))

private lemma p2pDec_p2pGrid_add {Q : ℕ} (hQ : 1 ≤ Q) {d : ℝ} (hd : 0 < d)
    (i : Fin Q) {w : ℝ} (hw : |w| < d) : p2pDec Q hQ d (p2pGrid Q d i + w) = i := by
  rw [p2pDec, p2pGrid]
  ext
  dsimp only
  have hdiv : ((2 * (i.1 : ℝ) + 1 - (Q : ℝ)) * d + w) / d =
      2 * (i.1 : ℝ) + 1 - (Q : ℝ) + w / d := by field_simp [hd.ne']
  have h1' : -1 < w / d := (lt_div_iff₀ hd).mpr (by linarith [(abs_lt.mp hw).1])
  have h2' : w / d < 1 := (div_lt_one hd).mpr (abs_lt.mp hw).2
  have hfloor : Int.floor ((((2 * (i.1 : ℝ) + 1 - (Q : ℝ)) * d + w) / d + (Q : ℝ)) / 2) =
      (i.1 : ℤ) := by
    rw [hdiv, Int.floor_eq_iff]
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfloor, Int.toNat_natCast]
  exact min_eq_right (Nat.le_sub_one_of_lt i.2)

private def p2pOut (Q : ℕ) (hQ : 1 ≤ Q) (d δ : ℝ) (x : Fin Q) (h z : ℂ) : Fin Q :=
  if δ < ‖h‖ then p2pDec Q hQ d (((p2pGrid Q d x : ℂ) * h + z) / h).re else ⟨0, hQ⟩

private lemma measurable_p2pOut (Q : ℕ) (hQ : 1 ≤ Q) (d δ : ℝ) (x : Fin Q) :
    Measurable (fun p : ℂ × ℂ ↦ p2pOut Q hQ d δ x p.1 p.2) := by
  refine Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable |>.preimage
    measurable_fst) ?_ measurable_const
  exact (measurable_p2pDec Q hQ d).comp (Complex.continuous_re.measurable.comp (by fun_prop))

private def p2pChannel (Q : ℕ) (hQ : 1 ≤ Q) (d δ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    DiscreteChannel (Fin Q) (Fin Q) :=
  fun x ↦
    let _ : IsProbabilityMeasure (complexFadingMeasure μ) :=
      isProbabilityMeasure_complexFadingMeasure
    (((complexFadingMeasure μ).prod stdComplexGaussian).map
      (fun p ↦ p2pOut Q hQ d δ x p.1 p.2)).toPMF

private lemma p2pChannel_toMeasure (Q : ℕ) (hQ : 1 ≤ Q) (d δ : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (x : Fin Q) :
    (p2pChannel Q hQ d δ μ x).toMeasure =
      ((complexFadingMeasure μ).prod stdComplexGaussian).map
        (fun p ↦ p2pOut Q hQ d δ x p.1 p.2) := by
  let _ : IsProbabilityMeasure (complexFadingMeasure μ) :=
    isProbabilityMeasure_complexFadingMeasure
  rw [p2pChannel, Measure.toPMF_toMeasure]

private lemma integrable_norm_sq_stdComplexGaussian_p2p :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) stdComplexGaussian := by
  let e : (Unit → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique Unit ℂ
  rw [stdComplexGaussian_def, integrable_map_measure (by fun_prop) e.measurable.aemeasurable]
  have h := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ)
    (1 : Matrix Unit Unit ℂ) ()
  simpa [e, Function.comp_def] using h

private lemma integral_norm_sq_stdComplexGaussian_p2p :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂stdComplexGaussian = 1 := by
  let e : (Unit → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique Unit ℂ
  rw [stdComplexGaussian_def, integral_map e.measurable.aemeasurable (by fun_prop)]
  have h := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ)
    (Matrix.PosDef.one (n := Unit) (R := ℂ)).posSemidef ()
  simpa [e] using h

private lemma p2pChannel_diag_ge {Q : ℕ} (hQ : 1 ≤ Q) {δ : ℝ} (hδ : 0 < δ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hbad : (complexFadingMeasure μ).real {z : ℂ | ‖z‖ ≤ δ} ≤ 1 / 4) (x : Fin Q) :
    (1 / 2 : ℝ) ≤ (p2pChannel Q hQ (2 / δ) δ μ x x).toReal := by
  let d : ℝ := 2 / δ
  have hd : 0 < d := by positivity
  let P_H := complexFadingMeasure μ
  let _ : IsProbabilityMeasure P_H := isProbabilityMeasure_complexFadingMeasure
  let P_Z := stdComplexGaussian
  let Wx := p2pChannel Q hQ d δ μ x
  let E_err : Set (ℂ × ℂ) := {p | p2pOut Q hQ d δ x p.1 p.2 ≠ x}
  let E_bad : Set (ℂ × ℂ) := {p | ‖p.1‖ ≤ δ}
  let E_noise : Set (ℂ × ℂ) := {p | δ * d ≤ ‖p.2‖}
  have hsub : E_err ⊆ E_bad ∪ E_noise := fun ⟨h, z⟩ hp ↦ by
    by_cases hgood : δ < ‖h‖
    · refine Or.inr ?_
      by_contra hlt
      change ¬ (δ * d ≤ ‖z‖) at hlt
      rw [not_le] at hlt
      apply hp
      have hh0 : h ≠ 0 := norm_pos_iff.mp (hδ.trans hgood)
      have hdiv_norm : ‖z / h‖ < d := by
        rw [norm_div]
        exact (div_lt_iff₀ (hδ.trans hgood)).mpr (hlt.trans (by
          rw [mul_comm δ d]
          exact mul_lt_mul_of_pos_left hgood hd))
      have hre_abs : |(z / h).re| < d := (Complex.abs_re_le_norm (z / h)).trans_lt hdiv_norm
      have heq_out : p2pOut Q hQ d δ x h z = p2pDec Q hQ d (p2pGrid Q d x + (z / h).re) := by
        rw [p2pOut, ite_eq_left_iff.mpr fun hc ↦ absurd hgood hc]
        congr 1
        have hdiv : ((p2pGrid Q d x : ℂ) * h + z) / h = (p2pGrid Q d x : ℂ) + z / h := by
          field_simp [hh0]
        rw [hdiv, Complex.add_re, Complex.ofReal_re]
      rw [heq_out]
      exact p2pDec_p2pGrid_add hQ hd x hre_abs
    · exact Or.inl (not_lt.mp hgood)
  have hbad_meas : (P_H.prod P_Z).real E_bad = P_H.real {z : ℂ | ‖z‖ ≤ δ} := by
    have hE : E_bad = {z : ℂ | ‖z‖ ≤ δ} ×ˢ Set.univ := by ext ⟨h, z⟩; simp [E_bad]
    rw [Measure.real, hE, Measure.prod_prod, measure_univ, mul_one, Measure.real]
  have hnoise_meas : (P_H.prod P_Z).real E_noise ≤ 1 / 4 := by
    have hE : E_noise = Set.univ ×ˢ {z : ℂ | δ * d ≤ ‖z‖} := by ext ⟨h, z⟩; simp [E_noise]
    rw [Measure.real, hE, Measure.prod_prod, measure_univ, one_mul]
    have hset : {z : ℂ | δ * d ≤ ‖z‖} = {z : ℂ | (δ * d) ^ 2 ≤ ‖z‖ ^ 2} := by
      ext z; exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).symm
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      integrable_norm_sq_stdComplexGaussian_p2p ((δ * d) ^ 2)
    rw [integral_norm_sq_stdComplexGaussian_p2p, ← hset] at hmarkov
    have hdd : (δ * d) ^ 2 = 4 := by
      dsimp only [d]; field_simp [hδ.ne']; norm_num
    rw [hdd] at hmarkov
    change P_Z.real {z : ℂ | δ * d ≤ ‖z‖} ≤ 1 / 4
    linarith
  have herr_prob : (P_H.prod P_Z).real E_err = 1 - (Wx x).toReal := by
    have hmap_compl : Wx.toMeasure ({x}ᶜ : Set (Fin Q)) = (P_H.prod P_Z) E_err := by
      rw [p2pChannel_toMeasure, Measure.map_apply (measurable_p2pOut Q hQ d δ x)
        (measurableSet_singleton x).compl]
      rfl
    have hle1 : Wx.toMeasure {x} ≤ 1 := by
      simpa [measure_univ] using Wx.toMeasure.mono (Set.subset_univ ({x} : Set (Fin Q)))
    rw [Measure.real, ← hmap_compl,
      measure_compl (measurableSet_singleton x) (measure_ne_top Wx.toMeasure _),
      measure_univ (μ := Wx.toMeasure), ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top,
      ENNReal.toReal_one, PMF.toMeasure_apply_singleton Wx x (measurableSet_singleton x)]
  have h1 : (P_H.prod P_Z) E_err ≤ (P_H.prod P_Z) E_bad + (P_H.prod P_Z) E_noise :=
    (measure_mono hsub).trans (measure_union_le E_bad E_noise)
  have hle_sum : (P_H.prod P_Z).real E_err ≤
      (P_H.prod P_Z).real E_bad + (P_H.prod P_Z).real E_noise := by
    rw [Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  linarith

private lemma le_infoCapacity_p2pChannel {Q : ℕ} (hQ : 1 ≤ Q) {δ : ℝ} (hδ : 0 < δ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hbad : (complexFadingMeasure μ).real {z : ℂ | ‖z‖ ≤ δ} ≤ 1 / 4) :
    (1 / 2 : ℝ) * Real.logb 2 (Q : ℝ) - 1 ≤ infoCapacity (p2pChannel Q hQ (2 / δ) δ μ) := by
  let W := p2pChannel Q hQ (2 / δ) δ μ
  let _ : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  let C_id : ChannelBlockCode (Fin Q) (Fin Q) 1 Q :=
    { encoder := fun m _ ↦ m, decoder := fun y ↦ y 0 }
  have hcw : ∀ m : Fin Q, codeWordError W C_id m ≤ 1 / 2 := fun m ↦ by
    rw [codeWordError_def]
    let u := Equiv.funUnique (Fin 1) (Fin Q)
    rw [← u.symm.sum_comp]
    have hterm : ∀ z : Fin Q,
        (if C_id.decoder (u.symm z) ≠ m then
            (dmcExtend 1 W (C_id.encoder m) (u.symm z)).toReal else 0) =
          if z ≠ m then (W m z).toReal else 0 := fun z ↦ by
      have hdec : C_id.decoder (u.symm z) = z := rfl
      have hpi : dmcExtend 1 W (C_id.encoder m) (u.symm z) = W m z := by
        rw [dmcExtend_apply, PMF.pi_apply, Fintype.prod_unique]; rfl
      rw [hdec, hpi]
    simp_rw [hterm]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin Q))
      (fun z ↦ (W m z).toReal) (Finset.mem_univ m)
    rw [PMF.sum_toReal_eq_one (W m)] at hsplit
    have hcompl : (∑ z : Fin Q, if z ≠ m then (W m z).toReal else 0) =
        ∑ z ∈ Finset.univ.erase m, (W m z).toReal := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext z; simp [Finset.mem_erase]) fun _ _ ↦ rfl
    rw [hcompl]
    linarith [p2pChannel_diag_ge hQ hδ hbad m]
  have havg : avgBlockError W C_id ≤ 1 / 2 := by
    rw [avgBlockError_def, div_le_iff₀ (Nat.cast_pos.mpr hQ)]
    exact (Finset.sum_le_sum fun m _ ↦ hcw m).trans_eq (by simp [mul_comm])
  have hfano := one_sub_avgBlockError_mul_logb_le hQ W C_id
  rw [Nat.cast_one, one_mul] at hfano
  have hlog_nn : 0 ≤ Real.logb 2 (Q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hQ)
  have hmul := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - avgBlockError W C_id)
    hlog_nn
  change (1 / 2 : ℝ) * Real.logb 2 (Q : ℝ) - 1 ≤ infoCapacity W
  linarith

private noncomputable def p2pMsgCard {K r : ℕ} [DecidableEq (CoopMsgIdx K r)]
    (M : ℕ) (m₀ m : CoopMsgIdx K r) : ℕ :=
  if m = m₀ then M else 1

private lemma one_le_p2pMsgCard {K r : ℕ} [DecidableEq (CoopMsgIdx K r)]
    {M : ℕ} (hM : 1 ≤ M) (m₀ m : CoopMsgIdx K r) : 1 ≤ p2pMsgCard M m₀ m := by
  dsimp only [p2pMsgCard]
  split_ifs <;> omega

private noncomputable def p2pCoopCode {K r l Q M : ℕ} [DecidableEq (CoopMsgIdx K r)]
    (hQ : 1 ≤ Q) (d δ : ℝ) (m₀ : CoopMsgIdx K r) (t₀ : Fin K) (ht₀ : t₀ ∈ m₀.1.2)
    (hkt : m₀.1.1 ≠ t₀) (hM : 1 ≤ M) (C : ChannelBlockCode (Fin Q) (Fin Q) l M) :
    CoopBlockCode K r l (p2pMsgCard M m₀) where
  enc t loc H s :=
    if ht : t = t₀ then
      if δ < ‖H s ⟨(m₀.1.1, t₀), hkt⟩‖ then
        let w : Fin M := Fin.cast (by simp [p2pMsgCard])
          (loc ⟨m₀, by simpa [ht] using ht₀⟩)
        (p2pGrid Q d (C.encoder w s) : ℂ)
      else 0
    else 0
  measurable_enc t loc := by
    by_cases ht : t = t₀
    · simp only [ht, ↓reduceDIte]
      refine Measurable.of_eval fun s ↦ ?_
      exact Measurable.ite
        ((measurableSet_lt measurable_const continuous_norm.measurable).preimage
          ((measurable_pi_apply (⟨(m₀.1.1, t₀), hkt⟩ : OffDiagPair K)).comp
            (measurable_pi_apply s)))
        measurable_const measurable_const
    · simp only [ht, ↓reduceDIte]
      exact measurable_const
  dec m _loc Y H :=
    if hm : m = m₀ then
      Fin.cast (by simp [hm, p2pMsgCard]) (C.decoder fun s ↦
        if δ < ‖H s ⟨(m₀.1.1, t₀), hkt⟩‖ then
          p2pDec Q hQ d (Y s / H s ⟨(m₀.1.1, t₀), hkt⟩).re
        else ⟨0, hQ⟩)
    else
      ⟨0, one_le_p2pMsgCard hM m₀ m⟩
  measurable_dec m loc := by
    by_cases hm : m = m₀
    · simp only [hm, ↓reduceDIte]
      refine Measurable.of_discrete.comp (Measurable.of_discrete.comp ?_)
      refine measurable_pi_iff.mpr fun s ↦ ?_
      refine Measurable.ite
        ((measurableSet_lt measurable_const continuous_norm.measurable).preimage
          ((measurable_pi_apply (⟨(m₀.1.1, t₀), hkt⟩ : OffDiagPair K)).comp
            ((measurable_pi_apply s).comp measurable_snd))) ?_ measurable_const
      exact (measurable_p2pDec Q hQ d).comp (Complex.continuous_re.measurable.comp
        (((measurable_pi_apply s).comp measurable_fst).div
          ((measurable_pi_apply (⟨(m₀.1.1, t₀), hkt⟩ : OffDiagPair K)).comp
            ((measurable_pi_apply s).comp measurable_snd))))
    · simp only [hm, ↓reduceDIte]
      exact measurable_const

private lemma p2pCoopCode_dec_self {K r l Q M : ℕ} [DecidableEq (CoopMsgIdx K r)]
    (hQ : 1 ≤ Q) (d δ : ℝ) (m₀ : CoopMsgIdx K r) (t₀ : Fin K) (ht₀ : t₀ ∈ m₀.1.2)
    (hkt : m₀.1.1 ≠ t₀) (hM : 1 ≤ M) (C : ChannelBlockCode (Fin Q) (Fin Q) l M)
    (loc : ∀ m' : {m' : CoopMsgIdx K r // m₀.1.1 ∈ m'.1.2}, Fin (p2pMsgCard M m₀ m'.1))
    (Y : Fin l → ℂ) (H : ChannelRealization K l) (hm₀ : p2pMsgCard M m₀ m₀ = M) :
    (p2pCoopCode hQ d δ m₀ t₀ ht₀ hkt hM C).dec m₀ loc Y H =
      Fin.cast hm₀.symm (C.decoder fun s ↦
        if δ < ‖H s ⟨(m₀.1.1, t₀), hkt⟩‖ then p2pDec Q hQ d (Y s / H s ⟨(m₀.1.1, t₀), hkt⟩).re
        else ⟨0, hQ⟩) := by
  dsimp only [p2pCoopCode]
  simp only [↓reduceDIte]

private lemma p2pCoopCode_satisfiesPower {K r l Q M : ℕ} [DecidableEq (CoopMsgIdx K r)]
    (hQ : 1 ≤ Q) {d δ P : ℝ} (hd : 0 ≤ d) (hQd : ((Q : ℝ) * d) ^ 2 ≤ P)
    (m₀ : CoopMsgIdx K r) (t₀ : Fin K) (ht₀ : t₀ ∈ m₀.1.2) (hkt : m₀.1.1 ≠ t₀)
    (hM : 1 ≤ M) (C : ChannelBlockCode (Fin Q) (Fin Q) l M)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (p2pCoopCode hQ d δ m₀ t₀ ht₀ hkt hM C).SatisfiesPower (one_le_p2pMsgCard hM m₀) μ P := by
  let code := p2pCoopCode hQ d δ m₀ t₀ ht₀ hkt hM C
  let ν := coopSampleMeasure l (p2pMsgCard M m₀) (one_le_p2pMsgCard hM m₀) μ
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_coopSampleMeasure l (p2pMsgCard M m₀) (one_le_p2pMsgCard hM m₀)
  have hP0 : 0 ≤ P := le_trans (sq_nonneg _) hQd
  have hpt : ∀ (ω : (∀ m, Fin (p2pMsgCard M m₀ m)) × ChannelRealization K l ×
        (Fin l → Fin K → ℂ)) (t : Fin K) (s : Fin l), ‖code.txSignal ω t s‖ ^ 2 ≤ P :=
    fun ω t s ↦ by
      rw [CoopBlockCode.txSignal_apply]
      dsimp only [code, p2pCoopCode]
      by_cases ht : t = t₀
      · simp only [ht, ↓reduceDIte]
        by_cases hgood : δ < ‖ω.2.1 s ⟨(m₀.1.1, t₀), hkt⟩‖
        · simp only [hgood, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_p2pGrid_le hd _) 2).trans hQd
        · simp only [hgood, ↓reduceIte]
          simpa using hP0
      · simp only [ht, ↓reduceDIte]
        simpa using hP0
  have hint : ∀ (t : Fin K) (s : Fin l),
      Integrable (fun ω ↦ ‖code.txSignal ω t s‖ ^ 2) ν := fun t s ↦ by
    have hm : Measurable (fun ω ↦ ‖code.txSignal ω t s‖ ^ 2) := by
      simp_rw [CoopBlockCode.txSignal_apply]
      have h1 : Measurable (fun p : (∀ m : {m : CoopMsgIdx K r // t ∈ m.1.2},
            Fin (p2pMsgCard M m₀ m.1)) × ChannelRealization K l ↦
          code.enc t p.1 p.2 s) :=
        measurable_from_prod_countable_right fun loc ↦
          (measurable_pi_apply s).comp (code.measurable_enc t loc)
      have h2 : Measurable (fun ω : (∀ m, Fin (p2pMsgCard M m₀ m)) ×
            ChannelRealization K l × (Fin l → Fin K → ℂ) ↦
          ((fun m : {m : CoopMsgIdx K r // t ∈ m.1.2} ↦ ω.1 m.1), ω.2.1)) :=
        (measurable_pi_iff.mpr fun m ↦ (measurable_pi_apply m.1).comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd)
      exact (h1.comp h2).norm.pow_const 2
    exact Integrable.of_mem_Icc 0 P hm.aemeasurable (Filter.Eventually.of_forall fun ω ↦
      ⟨sq_nonneg _, hpt ω t s⟩)
  refine (code.satisfiesPower_iff (one_le_p2pMsgCard hM m₀) μ P).mpr ⟨hP0, hint, fun t ↦ ?_⟩
  calc ∑ s : Fin l, ∫ ω, ‖code.txSignal ω t s‖ ^ 2 ∂ν
      ≤ ∑ _s : Fin l, P := Finset.sum_le_sum fun s _ ↦ by
        calc ∫ ω, ‖code.txSignal ω t s‖ ^ 2 ∂ν
            ≤ ∫ _ω, P ∂ν := integral_mono (hint t s) (integrable_const P) (fun ω ↦ hpt ω t s)
          _ = P := by rw [integral_const, probReal_univ, one_smul]
    _ = (l : ℝ) * P := by simp

private lemma p2pCoopCode_errorProb_eq {K r l Q M : ℕ} [DecidableEq (CoopMsgIdx K r)]
    (hQ : 1 ≤ Q) {d δ : ℝ} (m₀ : CoopMsgIdx K r) (t₀ : Fin K) (ht₀ : t₀ ∈ m₀.1.2)
    (hkt : m₀.1.1 ≠ t₀) (hM : 1 ≤ M) (C : ChannelBlockCode (Fin Q) (Fin Q) l M)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (p2pCoopCode hQ d δ m₀ t₀ ht₀ hkt hM C).errorProb (one_le_p2pMsgCard hM m₀) μ =
      avgBlockError (p2pChannel Q hQ d δ μ) C := by
  let code := p2pCoopCode hQ d δ m₀ t₀ ht₀ hkt hM C
  let ν := coopSampleMeasure l (p2pMsgCard M m₀) (one_le_p2pMsgCard hM m₀) μ
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_coopSampleMeasure l (p2pMsgCard M m₀) (one_le_p2pMsgCard hM m₀)
  let _ : IsProbabilityMeasure (complexFadingMeasure μ) :=
    isProbabilityMeasure_complexFadingMeasure
  let _ : IsProbabilityMeasure (channelFadingMeasure K l μ) :=
    isProbabilityMeasure_channelFadingMeasure K l
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let _ : Nonempty (Fin (p2pMsgCard M m₀ m₀)) := ⟨⟨0, one_le_p2pMsgCard hM m₀ m₀⟩⟩
  let ρ_w : Measure (Fin M) := (@PMF.uniformFintype (Fin M) inferInstance ⟨⟨0, hM⟩⟩).toMeasure
  have : IsProbabilityMeasure ρ_w := PMF.toMeasure.isProbabilityMeasure _
  let ν_hz : Measure (Fin l → ℂ × ℂ) :=
    Measure.pi fun _ : Fin l ↦ (complexFadingMeasure μ).prod stdComplexGaussian
  have hm₀_eq : p2pMsgCard M m₀ m₀ = M := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hmp_w : MeasurePreserving
      (fun msg : ∀ m : CoopMsgIdx K r, Fin (p2pMsgCard M m₀ m) ↦ Fin.cast hm₀_eq (msg m₀))
      (coopMsgMeasure (p2pMsgCard M m₀) (one_le_p2pMsgCard hM m₀)) ρ_w := by
    let eCast : Fin (p2pMsgCard M m₀ m₀) ≃ Fin M := finCongr hm₀_eq
    have hmp1 := measurePreserving_eval (fun m ↦
      (@PMF.uniformFintype (Fin (p2pMsgCard M m₀ m)) inferInstance
        ⟨⟨0, one_le_p2pMsgCard hM m₀ m⟩⟩).toMeasure) m₀
    have hmap_eq : ((@PMF.uniformFintype (Fin (p2pMsgCard M m₀ m₀)) inferInstance
          ⟨⟨0, one_le_p2pMsgCard hM m₀ m₀⟩⟩).toMeasure).map eCast = ρ_w := by
      refine measure_eq_of_singleton_eq_p2p fun x ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x)]
      have hpre : eCast ⁻¹' {x} = {eCast.symm x} := by ext y; simp [Equiv.eq_symm_apply]
      rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin, Fintype.card_fin,
        hm₀_eq]
    have hmp2 : MeasurePreserving eCast
        ((@PMF.uniformFintype (Fin (p2pMsgCard M m₀ m₀)) inferInstance
          ⟨⟨0, one_le_p2pMsgCard hM m₀ m₀⟩⟩).toMeasure) ρ_w :=
      ⟨Measurable.of_discrete, hmap_eq⟩
    rw [coopMsgMeasure_def]
    exact hmp2.comp hmp1
  have hmp_h : MeasurePreserving
      (fun H : ChannelRealization K l ↦ fun s : Fin l ↦ H s ⟨(m₀.1.1, t₀), hkt⟩)
      (channelFadingMeasure K l μ) (Measure.pi fun _ : Fin l ↦ complexFadingMeasure μ) := by
    let φ : Fin l → ChannelRealization K l → ℂ := fun s H ↦ H s ⟨(m₀.1.1, t₀), hkt⟩
    have hmp_s : ∀ s : Fin l, MeasurePreserving (φ s) (channelFadingMeasure K l μ)
        (complexFadingMeasure μ) := fun s ↦ by
      rw [channelFadingMeasure_def]
      exact (measurePreserving_eval (fun _ : OffDiagPair K ↦ complexFadingMeasure μ)
        ⟨(m₀.1.1, t₀), hkt⟩).comp (measurePreserving_eval (fun _ : Fin l ↦
          Measure.pi fun _ : OffDiagPair K ↦ complexFadingMeasure μ) s)
    refine ⟨measurable_pi_iff.mpr fun s ↦ (hmp_s s).measurable, ?_⟩
    refine (Measure.pi_eq fun E hE ↦ ?_).symm
    rw [Measure.map_apply (measurable_pi_iff.mpr fun s ↦ (hmp_s s).measurable)
      (MeasurableSet.univ_pi hE)]
    have hpre : (fun H s ↦ φ s H) ⁻¹' Set.univ.pi E =
        Set.univ.pi fun s ↦ (fun f : OffDiagPair K → ℂ ↦ f ⟨(m₀.1.1, t₀), hkt⟩) ⁻¹' E s := by
      ext H; simp [φ, Set.mem_pi]
    rw [hpre, channelFadingMeasure_def, Measure.pi_pi]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    exact (measurePreserving_eval (fun _ : OffDiagPair K ↦ complexFadingMeasure μ)
      ⟨(m₀.1.1, t₀), hkt⟩).measure_preimage (hE s).nullMeasurableSet
  have hmp_z : MeasurePreserving
      (fun Z : Fin l → Fin K → ℂ ↦ fun s : Fin l ↦ Z s m₀.1.1)
      (channelNoiseMeasure K l) (Measure.pi fun _ : Fin l ↦ stdComplexGaussian) := by
    have hmp_s : ∀ s : Fin l, MeasurePreserving (fun Z : Fin l → Fin K → ℂ ↦ Z s m₀.1.1)
        (channelNoiseMeasure K l) stdComplexGaussian := fun s ↦ by
      rw [channelNoiseMeasure_def]
      exact (measurePreserving_eval (fun _ : Fin K ↦ stdComplexGaussian) m₀.1.1).comp
        (measurePreserving_eval (fun _ : Fin l ↦
          Measure.pi fun _ : Fin K ↦ stdComplexGaussian) s)
    refine ⟨measurable_pi_iff.mpr fun s ↦ (hmp_s s).measurable, ?_⟩
    refine (Measure.pi_eq fun E hE ↦ ?_).symm
    rw [Measure.map_apply (measurable_pi_iff.mpr fun s ↦ (hmp_s s).measurable)
      (MeasurableSet.univ_pi hE)]
    have hpre : (fun (Z : Fin l → Fin K → ℂ) s ↦ Z s m₀.1.1) ⁻¹' Set.univ.pi E =
        Set.univ.pi fun s ↦ (fun f : Fin K → ℂ ↦ f m₀.1.1) ⁻¹' E s := by
      ext Z; simp [Set.mem_pi]
    rw [hpre, channelNoiseMeasure_def, Measure.pi_pi]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    exact (measurePreserving_eval (fun _ : Fin K ↦ stdComplexGaussian) m₀.1.1).measure_preimage
      (hE s).nullMeasurableSet
  have hmp_pair := hmp_w.prod ((measurePreserving_arrowProdEquivProdArrow ℂ ℂ (Fin l)
    (fun _ ↦ complexFadingMeasure μ) (fun _ ↦ stdComplexGaussian)).symm.comp
    (hmp_h.prod hmp_z))
  let π : (∀ m, Fin (p2pMsgCard M m₀ m)) × ChannelRealization K l × (Fin l → Fin K → ℂ) →
      Fin M × (Fin l → ℂ × ℂ) :=
    fun ω ↦ (Fin.cast hm₀_eq (ω.1 m₀), fun s ↦ (ω.2.1 s ⟨(m₀.1.1, t₀), hkt⟩, ω.2.2 s m₀.1.1))
  have hπ_eq :
      Prod.map (fun msg : ∀ m : CoopMsgIdx K r, Fin (p2pMsgCard M m₀ m) ↦ Fin.cast hm₀_eq (msg m₀))
        (⇑(MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (Fin l)).symm ∘
          Prod.map (fun (H : ChannelRealization K l) s ↦ H s ⟨(m₀.1.1, t₀), hkt⟩)
            (fun (Z : Fin l → Fin K → ℂ) s ↦ Z s m₀.1.1)) = π := by
    ext ω <;> rfl
  have hmp_π : MeasurePreserving π ν (ρ_w.prod ν_hz) := by
    dsimp only [ν, ν_hz]
    rw [coopSampleMeasure_def, ← hπ_eq]
    exact hmp_pair
  let S : Set (Fin M × (Fin l → ℂ × ℂ)) :=
    {q | C.decoder (fun s ↦ p2pOut Q hQ d δ (C.encoder q.1 s) (q.2 s).1 (q.2 s).2) ≠ q.1}
  have hS_meas : MeasurableSet S := by
    let f : Fin M × (Fin l → ℂ × ℂ) → Fin M := fun q ↦
      C.decoder fun s ↦ p2pOut Q hQ d δ (C.encoder q.1 s) (q.2 s).1 (q.2 s).2
    have hf_slice : ∀ w : Fin M, Measurable (fun hz : Fin l → ℂ × ℂ ↦ f (w, hz)) := fun w ↦
      Measurable.of_discrete.comp (measurable_pi_iff.mpr fun s ↦
        (measurable_p2pOut Q hQ d δ (C.encoder w s)).comp (measurable_pi_apply s))
    have hf_meas : Measurable f := fun E hE ↦ by
      have hpre : f ⁻¹' E = ⋃ w : Fin M, ({w} : Set (Fin M)) ×ˢ ((fun hz ↦ f (w, hz)) ⁻¹' E) := by
        ext ⟨w, hz⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod,
          Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨w, rfl, h⟩, fun ⟨w', hw', h⟩ ↦ hw' ▸ h⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun w ↦ (measurableSet_singleton w).prod (hf_slice w hE)
    exact (hf_meas.prodMk measurable_fst)
      (MeasurableSet.of_discrete (s := {x : Fin M × Fin M | x.1 ≠ x.2}))
  have hY_fn : ∀ ω, ∀ s : Fin l, code.rxSignal ω m₀.1.1 s =
      (if δ < ‖ω.2.1 s ⟨(m₀.1.1, t₀), hkt⟩‖ then
        (p2pGrid Q d (C.encoder (Fin.cast hm₀_eq (ω.1 m₀)) s) : ℂ) *
          ω.2.1 s ⟨(m₀.1.1, t₀), hkt⟩
      else 0) + ω.2.2 s m₀.1.1 := fun ω s ↦ by
    rw [CoopBlockCode.rxSignal_apply, channelOutput_apply]
    have hsum_single :
        (∑ k' : {k' : Fin K // k' ≠ m₀.1.1},
          ω.2.1 s ⟨(m₀.1.1, k'.1), k'.2.symm⟩ * code.txSignal ω k'.1 s) =
          ω.2.1 s ⟨(m₀.1.1, t₀), hkt⟩ * code.txSignal ω t₀ s := by
      let t₀' : {k' : Fin K // k' ≠ m₀.1.1} := ⟨t₀, hkt.symm⟩
      refine Finset.sum_eq_single t₀' ?_ (by simp)
      intro k' _ hk'
      have hne : k'.1 ≠ t₀ := fun h ↦ hk' (Subtype.ext h)
      rw [CoopBlockCode.txSignal_apply]
      dsimp only [code, p2pCoopCode]
      simp only [hne, ↓reduceDIte, mul_zero]
    rw [hsum_single, CoopBlockCode.txSignal_apply]
    dsimp only [code, p2pCoopCode]
    simp only [↓reduceDIte]
    split_ifs <;> ring
  have hdec_arg : ∀ ω, (fun s ↦ if δ < ‖ω.2.1 s ⟨(m₀.1.1, t₀), hkt⟩‖ then
        p2pDec Q hQ d (code.rxSignal ω m₀.1.1 s / ω.2.1 s ⟨(m₀.1.1, t₀), hkt⟩).re
      else ⟨0, hQ⟩) =
      fun s ↦ p2pOut Q hQ d δ (C.encoder (π ω).1 s) ((π ω).2 s).1 ((π ω).2 s).2 := fun ω ↦ by
    ext s
    rw [hY_fn ω s, p2pOut]
    split_ifs <;> rfl
  have hdec_self : ∀ ω,
      code.dec m₀ (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m₀.1.1) ω.2.1 =
        Fin.cast hm₀_eq.symm (C.decoder fun s ↦
          p2pOut Q hQ d δ (C.encoder (π ω).1 s) ((π ω).2 s).1 ((π ω).2 s).2) := fun ω ↦ by
    rw [p2pCoopCode_dec_self hQ d δ m₀ t₀ ht₀ hkt hM C _ _ _ hm₀_eq, hdec_arg ω]
  have hpre_eq :
      {ω | ∃ m : CoopMsgIdx K r,
          code.dec m (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1 ≠ ω.1 m} =
        π ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    constructor
    · rintro ⟨m, hm⟩
      by_cases hmm : m = m₀
      · subst hmm
        have hcast := hm
        rw [hdec_self ω] at hcast
        intro hEq
        apply hcast
        ext
        simpa [π] using congrArg Fin.val hEq
      · exfalso
        have hcard1 : p2pMsgCard M m₀ m = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hmm
        apply hm
        ext
        have h1 : (code.dec m (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1).1 < 1 :=
          hcard1 ▸ (code.dec m (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1).2
        have h2 : (ω.1 m).1 < 1 := hcard1 ▸ (ω.1 m).2
        omega
    · intro hS
      refine ⟨m₀, ?_⟩
      rw [hdec_self ω]
      intro hEq
      apply hS
      ext
      simpa [π] using congrArg Fin.val hEq
  rw [CoopBlockCode.errorProb_def, show coopSampleMeasure l (p2pMsgCard M m₀)
    (one_le_p2pMsgCard hM m₀) μ = ν from rfl, hpre_eq]
  have hmeas_real : ν.real (π ⁻¹' S) = (ρ_w.prod ν_hz).real S := by
    rw [Measure.real, Measure.real, hmp_π.measure_preimage hS_meas.nullMeasurableSet]
  have hprod_sum : (ρ_w.prod ν_hz).real S =
      ∑ w : Fin M, (M : ℝ)⁻¹ * ν_hz.real {hz | (w, hz) ∈ S} := by
    rw [Measure.real, Measure.prod_apply hS_meas, lintegral_fintype,
      ENNReal.toReal_sum fun w _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ENNReal.toReal_mul, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      mul_comm]
    rfl
  rw [hmeas_real, hprod_sum, avgBlockError_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  let g_w : (Fin l → ℂ × ℂ) → (Fin l → Fin Q) :=
    fun hz s ↦ p2pOut Q hQ d δ (C.encoder w s) (hz s).1 (hz s).2
  have hg_meas : Measurable g_w := Measurable.of_eval fun s ↦
    (measurable_p2pOut Q hQ d δ (C.encoder w s)).comp (measurable_pi_apply s)
  have hmap : ν_hz.map g_w = (dmcExtend l (p2pChannel Q hQ d δ μ) (C.encoder w)).toMeasure := by
    have hmap1 : ν_hz.map g_w = Measure.pi fun s : Fin l ↦
        ((complexFadingMeasure μ).prod stdComplexGaussian).map
          (fun p : ℂ × ℂ ↦ p2pOut Q hQ d δ (C.encoder w s) p.1 p.2) :=
      Measure.pi_map_pi fun s ↦ (measurable_p2pOut Q hQ d δ (C.encoder w s)).aemeasurable
    have hmap2 : (fun s : Fin l ↦
          ((complexFadingMeasure μ).prod stdComplexGaussian).map
            (fun p : ℂ × ℂ ↦ p2pOut Q hQ d δ (C.encoder w s) p.1 p.2)) =
        fun s : Fin l ↦ (p2pChannel Q hQ d δ μ (C.encoder w s)).toMeasure := by
      funext s; exact (p2pChannel_toMeasure Q hQ d δ μ (C.encoder w s)).symm
    rw [hmap1, hmap2, dmcExtend_toMeasure_eq_pi_p2p]
  have hset_dec : {hz : Fin l → ℂ × ℂ | (w, hz) ∈ S} =
      g_w ⁻¹' {y : Fin l → Fin Q | C.decoder y ≠ w} := rfl
  rw [hset_dec, Measure.real, ← Measure.map_apply hg_meas MeasurableSet.of_discrete, hmap,
    ← Set.Finite.coe_toFinset (Set.toFinite {y : Fin l → Fin Q | C.decoder y ≠ w}),
    ← sum_measure_singleton]
  have hsum_finset :
      (∑ y ∈ ({y : Fin l → Fin Q | C.decoder y ≠ w} : Set _).toFinset,
          (dmcExtend l (p2pChannel Q hQ d δ μ) (C.encoder w)).toMeasure {y}).toReal =
        codeWordError (p2pChannel Q hQ d δ μ) C w := by
    rw [ENNReal.toReal_sum fun y _ ↦ measure_ne_top _ _, codeWordError_def, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext y; simp) fun y _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  convert hsum_finset
  ext y
  simp

/-- Unconditional lower bound `1 / 4 ≤ sdof K r μ` for every `1 ≤ r < K` under any
`IsBoundedFadingLaw H_max μ`, obtained via single-link PAM coding. -/
theorem quarter_le_sdof {K r H_max : ℕ} (hr1 : 1 ≤ r) (hrK : r < K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    (1 / 4 : ℝ) ≤ sdof K r μ := by
  classical
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let T₀ : Finset (Fin K) := Finset.univ.image (Fin.castLE hrK.le : Fin r → Fin K)
  have hT₀_mem : T₀ ∈ rSubsets K r := by
    rw [mem_rSubsets_iff, Finset.card_image_of_injective _ (Fin.castLE_injective _),
      Finset.card_univ, Fintype.card_fin]
  let k₀ : Fin K := ⟨r, hrK⟩
  have hk₀ : k₀ ∉ T₀ := by
    simp only [T₀, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have hval := congrArg Fin.val hi
    dsimp [k₀] at hval
    omega
  let t₀ : Fin K := ⟨0, by omega⟩
  have ht₀ : t₀ ∈ T₀ := by
    simp only [T₀, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨0, hr1⟩, rfl⟩
  have hkt : k₀ ≠ t₀ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [k₀, t₀] at hv
    omega
  let m₀ : CoopMsgIdx K r := ⟨(k₀, T₀), hT₀_mem, hk₀⟩
  obtain ⟨δ, hδ, hbad_lt⟩ := hμ.exists_delta_complexFading_norm_le_lt (ε := 1 / 4) (by norm_num)
  let d : ℝ := 2 / δ
  have hd_pos : 0 < d := by positivity
  have hlogP_top : Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 P) Filter.atTop Filter.atTop := by
    simp only [Real.logb]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num)) Real.tendsto_log_atTop
  have hev_P : ∀ᶠ P : ℝ in Filter.atTop, (32 * d) ^ 2 ≤ P ∧ 1 < P :=
    (Filter.eventually_ge_atTop ((32 * d) ^ 2)).and (Filter.eventually_gt_atTop (1 : ℝ))
  have hev_ach : ∀ᶠ P : ℝ in Filter.atTop,
      ((1 / 4 : ℝ) * Real.logb 2 P - (Real.logb 2 (2 * d) / 2 + 2)) ≤
        sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) := by
    filter_upwards [hev_P] with P ⟨hP_32d, hP1⟩
    have hP_pos : 0 < P := by linarith
    let Q : ℕ := Nat.floor (Real.sqrt P / d)
    have hQ_ge32_real : 32 ≤ Real.sqrt P / d := by
      rw [le_div_iff₀ hd_pos]
      calc 32 * d = Real.sqrt ((32 * d) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt P := Real.sqrt_le_sqrt hP_32d
    have hQ_ge32 : 32 ≤ Q := Nat.le_floor (by exact_mod_cast hQ_ge32_real)
    have hQ1 : 1 ≤ Q := le_trans (by decide) hQ_ge32
    let _ : Nonempty (Fin Q) := ⟨⟨0, hQ1⟩⟩
    have hQd_le : ((Q : ℝ) * d) ^ 2 ≤ P := by
      have h1 : (Q : ℝ) ≤ Real.sqrt P / d := Nat.floor_le (by positivity)
      have h2 : (Q : ℝ) * d ≤ Real.sqrt P := (le_div_iff₀ hd_pos).mp h1
      calc ((Q : ℝ) * d) ^ 2 ≤ (Real.sqrt P) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = P := Real.sq_sqrt hP_pos.le
    have hQ_half : Real.sqrt P / (2 * d) ≤ (Q : ℝ) := by
      have hlt : Real.sqrt P / d < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
      have : Real.sqrt P / (2 * d) = (Real.sqrt P / d) / 2 := by ring
      linarith
    have hsqrt_pos : 0 < Real.sqrt P / (2 * d) := by positivity
    have hsqrt_ge16 : 16 ≤ Real.sqrt P / (2 * d) := by
      have : Real.sqrt P / (2 * d) = (Real.sqrt P / d) / 2 := by ring
      linarith
    let r₀ : ℝ := (1 / 2 : ℝ) * Real.logb 2 (Real.sqrt P / (2 * d)) - 2
    have hr₀_nn : 0 ≤ r₀ := by
      have h1 : 4 ≤ Real.logb 2 (Real.sqrt P / (2 * d)) := by
        have h2 : Real.logb 2 (16 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
        linarith [Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hsqrt_ge16]
      dsimp only [r₀]
      linarith
    have hr₀_lt_cap : r₀ < infoCapacity (p2pChannel Q hQ1 d δ μ) := by
      have hcap := le_infoCapacity_p2pChannel hQ1 hδ hbad_lt.le
      have hlog_mono : Real.logb 2 (Real.sqrt P / (2 * d)) ≤ Real.logb 2 (Q : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hsqrt_pos hQ_half
      dsimp only [r₀]
      linarith
    have hach_dmc : IsAchievableAvgRate (p2pChannel Q hQ1 d δ μ) r₀ :=
      isAchievableAvgRate_of_lt_infoCapacity hr₀_nn hr₀_lt_cap
    rcases (isAchievableAvgRate_iff.mp hach_dmc).2 with ⟨M_fn, C_fn, hM_spec, hC_err⟩
    let l_to_n : ℕ → ℕ := fun l ↦ l + 1
    let L_seq : ℕ → CoopMsgIdx K r → ℕ := fun l ↦ p2pMsgCard (M_fn (l + 1)) m₀
    have hL_seq : ∀ l m, 1 ≤ L_seq l m := fun l m ↦
      one_le_p2pMsgCard (hM_spec (l + 1) (Nat.succ_pos l)).1 m₀ m
    let code_seq : ∀ l, CoopBlockCode K r (l_to_n l) (L_seq l) := fun l ↦
      p2pCoopCode hQ1 d δ m₀ t₀ ht₀ hkt (hM_spec (l + 1) (Nat.succ_pos l)).1 (C_fn (l + 1))
    let R : CoopMsgIdx K r → ℝ := fun m ↦ if m = m₀ then r₀ else 0
    have hR_ach : IsAchievableCoopRateTuple K r μ P R := by
      refine isAchievableCoopRateTuple_iff.mpr ⟨fun m ↦ by dsimp [R]; split_ifs <;> linarith,
        l_to_n, L_seq, hL_seq, code_seq, Filter.tendsto_add_atTop_nat 1,
        fun l ↦ Nat.succ_pos l, ?_, ?_, ?_⟩
      · intro l
        exact p2pCoopCode_satisfiesPower hQ1 hd_pos.le hQd_le m₀ t₀ ht₀ hkt
          (hM_spec (l + 1) (Nat.succ_pos l)).1 (C_fn (l + 1)) μ
      · intro m
        by_cases hm : m = m₀
        · subst hm
          have hpt : ∀ l : ℕ, R m₀ ≤ Real.logb 2 (L_seq l m₀ : ℝ) / (l_to_n l : ℝ) := fun l ↦ by
            dsimp only [R, L_seq, p2pMsgCard, l_to_n]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            exact (hM_spec (l + 1) (Nat.succ_pos l)).2
          exact Filter.le_liminf_of_le (by isBoundedDefault)
            (Filter.Eventually.of_forall fun l ↦ EReal.coe_le_coe_iff.mpr (hpt l))
        · dsimp only [R, L_seq, p2pMsgCard]
          simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hm, Nat.cast_one, Real.logb_one,
            zero_div]
          exact Filter.le_liminf_of_le (by isBoundedDefault)
            (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      · have heq_err : (fun l ↦ (code_seq l).errorProb (hL_seq l) μ) =
            fun l ↦ avgBlockError (p2pChannel Q hQ1 d δ μ) (C_fn (l + 1)) := funext fun l ↦
          p2pCoopCode_errorProb_eq hQ1 m₀ t₀ ht₀ hkt
            (hM_spec (l + 1) (Nat.succ_pos l)).1 (C_fn (l + 1)) μ
        rw [heq_err]
        exact hC_err.comp (Filter.tendsto_add_atTop_nat 1)
    have hsum_R : ∑ m : CoopMsgIdx K r, R m = r₀ := by
      dsimp only [R]
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ m₀) h]
    have hr₀_eq : r₀ = (1 / 4 : ℝ) * Real.logb 2 P - (Real.logb 2 (2 * d) / 2 + 2) := by
      dsimp only [r₀]
      rw [Real.logb_div (Real.sqrt_pos.mpr hP_pos).ne' (by positivity),
        Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hP_pos]
      ring
    rw [← hr₀_eq, ← hsum_R]
    exact le_csSup (bddAbove_sum_achievableCoopRates hμ P)
      ⟨R, mem_achievableCoopRates_iff.mpr hR_ach, rfl⟩
  have hlim_lb : Filter.Tendsto
      (fun P : ℝ ↦ ((1 / 4 : ℝ) * Real.logb 2 P - (Real.logb 2 (2 * d) / 2 + 2)) / Real.logb 2 P)
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
    let C₀ : ℝ := Real.logb 2 (2 * d) / 2 + 2
    have hev : ∀ᶠ P : ℝ in Filter.atTop,
        ((1 / 4 : ℝ) * Real.logb 2 P - C₀) / Real.logb 2 P = 1 / 4 - C₀ / Real.logb 2 P := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with P hP1
      have hlogP : Real.logb 2 P ≠ 0 := (Real.logb_pos (by norm_num) hP1).ne'
      field_simp [hlogP]
    have hlim : Filter.Tendsto (fun P : ℝ ↦ (1 / 4 : ℝ) - C₀ / Real.logb 2 P)
        Filter.atTop (nhds (1 / 4 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlogP_top)
    rw [sub_zero] at hlim
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_lb := hlim_lb.eventually (lt_mem_nhds (by linarith : (1 / 4 : ℝ) - ε < 1 / 4))
  have hev_final : ∀ᶠ P : ℝ in Filter.atTop,
      (1 / 4 : ℝ) - ε ≤
        sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) /
          Real.logb 2 P := by
    filter_upwards [hev_ach, hev_lb, Filter.eventually_gt_atTop (1 : ℝ)] with P hach hlb hP1
    have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP1
    exact hlb.le.trans (div_le_div_of_nonneg_right hach hlogP.le)
  have hle_limsup : (1 / 4 : ℝ) - ε ≤ sdof K r μ := by
    rw [sdof_def]
    exact Filter.le_limsup_of_frequently_le hev_final.frequently
      (isBoundedUnder_sdofRatio_le (K := K) (r := r) hμ)
  linarith

/-- Unconditional positivity `0 < sdof K r μ` for every `1 ≤ r < K` under any bounded continuous
fading law `IsBoundedFadingLaw H_max μ`. -/
theorem pos_sdof {K r H_max : ℕ} (hr1 : 1 ≤ r) (hrK : r < K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    0 < sdof K r μ :=
  lt_of_lt_of_le (by norm_num) (quarter_le_sdof hr1 hrK hμ)

end Papers.arxiv_2601_11844
