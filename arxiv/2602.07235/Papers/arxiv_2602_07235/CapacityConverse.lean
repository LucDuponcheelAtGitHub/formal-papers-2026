module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Sajani Vithana, Carol Xuan
   Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon, "ArcMark: Distortion-Free Multi-Byte
   LLM Watermark via Optimal Transport", arXiv:2602.07235 (v2),
   https://arxiv.org/abs/2602.07235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07235.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Converse of the Multi-Bit Watermarking Capacity Theorem

Formalizes the converse half of Theorem 4.1 (`mydraft.tex:368-376`) and
Appendix C (Converse, `mydraft.tex:700-729`) from `arXiv:2602.07235v2`:
every achievable distortion-free watermarking rate `R` satisfies `R ≤ singleLetterCapacity P_Q Q`,
and hence `watermarkOperationalCapacity P_Q Q ≤ singleLetterCapacity P_Q Q`.

## Main declarations

- `mutualInfoRV_prod_assoc`, `mutualInfoRV_prod_le_add`, `mutualInfoRV_prod_le_of_indepFun`:
  arbitrary-measurable-space mutual information chain-rule bounds.
- `le_singleLetterCapacity_of_scheme_family`, `le_singleLetterCapacity_of_isAchievable`,
  `watermarkOperationalCapacity_le_singleLetterCapacity`: watermarking capacity converse bounds.
-/

public section

namespace Papers.arxiv_2602_07235

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped BigOperators ENNReal NNReal

universe u v

-- ## Mutual information chain-rule bounds

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h
  simpa [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)] using measure_univ (μ := μ)

private lemma isProbMap {Ω δ : Type*} [MeasurableSpace Ω] [MeasurableSpace δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → δ} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma klDiv_le_ofReal_log_of_le_smul {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0} (hc : 1 ≤ c) (hle : μ ≤ (c : ℝ≥0∞) • ν) :
    klDiv μ ν ≤ ENNReal.ofReal (Real.log c) := by
  rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨B, hB⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  have hint : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ],
      Integrable (fun x ↦ Real.exp (f x)) ρ := fun ρ _ ↦
    Integrable.of_bound (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable (Real.exp B)
      (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB x))))
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) (Integrable.of_bound hf.aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hB x)) (hint μ)
  have hmono : ∫ x, Real.exp (f x) ∂μ ≤ (c : ℝ) * ∫ x, Real.exp (f x) ∂ν := by
    have h1 := integral_mono_measure (by simpa [Measure.coe_nnreal_smul] using hle : μ ≤ c • ν)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (hint ν).smul_measure_nnreal
    rwa [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h1
  have hpos : 0 < ∫ x, Real.exp (f x) ∂ν := lt_of_lt_of_le (Real.exp_pos _) <| by
    rw [← show ∫ _ : α, Real.exp (-B) ∂ν = Real.exp (-B) by simp]
    exact integral_mono (integrable_const _) (hint ν) fun x ↦
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hB x)).1])
  have hlog := Real.log_le_log (Real.exp_pos _) (hjensen.trans hmono)
  rw [Real.log_exp, Real.log_mul (NNReal.coe_pos.mpr (lt_of_lt_of_le zero_lt_one hc)).ne'
    hpos.ne'] at hlog; linarith

private lemma mutualInfo_le_ofReal_log_card_left {α β : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] : mutualInfo ρ ≤ ENNReal.ofReal (Real.log (Fintype.card α)) := by
  let ν₁ : Measure α := (PMF.uniformFintype α).toMeasure
  have hle_smul : ρ ≤ ((Fintype.card α : ℝ≥0) : ℝ≥0∞) • (ν₁.prod ρ.snd) := by
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    have hρ_le : ρ E ≤ ∑ x : α, ρ.snd (Prod.mk x ⁻¹' E) :=
      (measure_mono (show E ⊆ ⋃ x : α, Prod.fst ⁻¹' {x} ∩ E from fun ⟨a, _⟩ hab ↦
        Set.mem_iUnion.mpr ⟨a, rfl, hab⟩)).trans (((measure_iUnion_le _).trans_eq
          (tsum_fintype _)).trans (Finset.sum_le_sum fun x _ ↦ by
            rw [Measure.snd_apply (hE.preimage (measurable_prodMk_left (x := x)))]
            exact measure_mono fun ⟨_, _⟩ ⟨hx, hab⟩ ↦ hx ▸ hab))
    rw [smul_apply, smul_eq_mul, Measure.prod_apply hE, lintegral_fintype, Finset.mul_sum]
    refine hρ_le.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [show ν₁ {x} = (Fintype.card α : ℝ≥0∞)⁻¹ by simp [ν₁, PMF.toMeasure_apply_singleton _ x],
      mul_comm _ ((Fintype.card α : ℝ≥0∞)⁻¹), ← mul_assoc, ENNReal.coe_natCast,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
  exact (le_self_add.trans_eq (klDiv_prod_snd_eq_mutualInfo_add ρ ν₁).symm).trans (by
    simpa using klDiv_le_ofReal_log_of_le_smul ρ (ν₁.prod ρ.snd)
      (by exact_mod_cast Fintype.card_pos (α := α)) hle_smul)

private lemma mutualInfoRV_le_ofReal_log_card_right {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype β] [Nonempty β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) :
    mutualInfoRV U V P ≤ ENNReal.ofReal (Real.log (Fintype.card β)) := by
  rw [mutualInfoRV_def, ← mutualInfo_swap]
  have := isProbMap (hU.prodMk hV); exact mutualInfo_le_ofReal_log_card_left _

private lemma mutualInfoRV_ne_top_right {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Finite β] [Nonempty β] [MeasurableSpace β] [DiscreteMeasurableSpace β] (U : Ω → α)
    (V : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) : mutualInfoRV U V P ≠ ⊤ := by
  let _ := Fintype.ofFinite β; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (mutualInfoRV_le_ofReal_log_card_right U V P hU hV)

private lemma mutualInfoRV_comp_equiv_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {A : Ω → α} {B : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (e : β ≃ᵐ γ) : mutualInfoRV A (fun ω ↦ e (B ω)) P = mutualInfoRV A B P := by
  refine le_antisymm ?_ ?_
  · simpa [Function.comp_def] using mutualInfoRV_comp_le hA hB measurable_id e.measurable
  · simpa [Function.comp_def] using mutualInfoRV_comp_le hA
      (e.measurable.aemeasurable.comp_aemeasurable hB) measurable_id e.symm.measurable

private lemma mutualInfoRV_subsingleton_right {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Subsingleton β] (A : Ω → α) (B : Ω → β)
    (P : Measure Ω) [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    mutualInfoRV A B P = 0 := by
  rw [mutualInfoRV_eq_zero_iff_indepFun hA hB]; have _ := nonempty_of_isProbabilityMeasure P
  rw [show B = fun _ ↦ B (Classical.arbitrary Ω) from funext fun _ ↦ Subsingleton.elim _ _]
  exact indepFun_const_right A _

/-- Exact `Prod.assoc` KL-divergence chain-rule identity for mutual information on arbitrary
measurable spaces: `I(A; (B, C)) + I(B; C) = I((A, B); C) + I(A; B)`. -/
theorem mutualInfoRV_prod_assoc {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (A : Ω → α) (B : Ω → β) (C : Ω → γ)
    (P : Measure Ω) [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : AEMeasurable C P) :
    mutualInfoRV A (fun ω ↦ (B ω, C ω)) P + mutualInfoRV B C P =
      mutualInfoRV (fun ω ↦ (A ω, B ω)) C P + mutualInfoRV A B P := by
  let P_ABC := P.map fun ω ↦ ((A ω, B ω), C ω)
  let P_ABC' := P.map fun ω ↦ (A ω, (B ω, C ω))
  let P_A := P.map A; let P_B := P.map B; let P_C := P.map C
  have : IsProbabilityMeasure P_ABC := isProbMap ((hA.prodMk hB).prodMk hC)
  have : IsProbabilityMeasure P_ABC' := isProbMap (hA.prodMk (hB.prodMk hC))
  have : IsProbabilityMeasure P_A := isProbMap hA; have : IsProbabilityMeasure P_B := isProbMap hB
  have : IsProbabilityMeasure P_C := isProbMap hC
  let e : (α × β) × γ ≃ᵐ α × (β × γ) := MeasurableEquiv.prodAssoc
  have hkl : klDiv P_ABC ((P_A.prod P_B).prod P_C) = klDiv P_ABC' (P_A.prod (P_B.prod P_C)) := by
    rw [← klDiv_map_measurableEquiv P_ABC ((P_A.prod P_B).prod P_C) e,
      show P_ABC.map e = P_ABC' by
        rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
          ((hA.prodMk hB).prodMk hC)]; rfl,
      (measurePreserving_prodAssoc P_A P_B P_C).map_eq]
  rw [klDiv_prod_eq_mutualInfo_add P_ABC (P_A.prod P_B) P_C,
    klDiv_prod_eq_mutualInfo_add P_ABC' P_A (P_B.prod P_C),
    Measure.fst_map_prodMk₀ (hA.prodMk hB) hC, Measure.snd_map_prodMk₀ (hA.prodMk hB) hC,
    Measure.fst_map_prodMk₀ hA (hB.prodMk hC), Measure.snd_map_prodMk₀ hA (hB.prodMk hC),
    klDiv_self, klDiv_self, add_zero, add_zero] at hkl
  dsimp only [P_ABC, P_ABC', P_A, P_B, P_C] at hkl
  conv_lhs at hkl =>
    rw [← Measure.fst_map_prodMk₀ hA hB, ← Measure.snd_map_prodMk₀ hA hB, ← mutualInfo_def]
  conv_rhs at hkl =>
    rw [← Measure.fst_map_prodMk₀ hB hC, ← Measure.snd_map_prodMk₀ hB hC, ← mutualInfo_def]
  simpa only [mutualInfoRV_def] using hkl.symm

/-- Chain-rule inequality on arbitrary measurable spaces:
`I(A; (B, C)) ≤ I((A, B); C) + I(A; B)`. -/
theorem mutualInfoRV_prod_le_add {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (A : Ω → α) (B : Ω → β) (C : Ω → γ)
    (P : Measure Ω) [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : AEMeasurable C P) : mutualInfoRV A (fun ω ↦ (B ω, C ω)) P ≤
      mutualInfoRV (fun ω ↦ (A ω, B ω)) C P + mutualInfoRV A B P :=
  (le_self_add (a := mutualInfoRV A (fun ω ↦ (B ω, C ω)) P)
    (b := mutualInfoRV B C P)).trans_eq (mutualInfoRV_prod_assoc A B C P hA hB hC)

/-- Independence-simplified chain-rule step: when `B` is independent of `A`,
`I(A; (B, C)) ≤ I((A, B); C)`. -/
theorem mutualInfoRV_prod_le_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (A : Ω → α) (B : Ω → β) (C : Ω → γ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : AEMeasurable C P) (hind : A ⟂ᵢ[P] B) :
    mutualInfoRV A (fun ω ↦ (B ω, C ω)) P ≤ mutualInfoRV (fun ω ↦ (A ω, B ω)) C P := by
  simpa [(mutualInfoRV_eq_zero_iff_indepFun hA hB).mpr hind] using
    mutualInfoRV_prod_le_add A B C P hA hB hC

-- ## Prefix splitting and single-letter channel rules

private abbrev FullOmega (S Ω_Q : Type*) (n M : ℕ) :=
  Fin M × (Fin n → S) × (Fin n → Ω_Q) × (Fin n → unitInterval)

private abbrev RestPi (α : Type*) {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i} → α

private abbrev stepPrefixType (X S : Type*) (n M : ℕ) (i : Fin n) :=
  Fin M × (Fin i.1 → S) × (Fin i.1 → X)

private abbrev stepRuleType (X S : Type u) (n M : ℕ) (i : Fin n) : Type u :=
  Fin M × (Fin i.1 → S) × S × (Fin i.1 → X) × unitInterval

private def piSplitAt {α : Type*} [MeasurableSpace α] (n : ℕ) (i : Fin n) :
    (Fin n → α) ≃ᵐ RestPi α i × α :=
  let _ : Unique {j : Fin n // ¬ (j ≠ i)} :=
    { default := ⟨i, not_not.mpr rfl⟩, uniq := fun ⟨_, hj⟩ ↦ Subtype.ext (not_not.mp hj) }
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ α) (fun j ↦ j ≠ i)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.piUnique _))

private lemma measurePreserving_piSplitAt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (n : ℕ) (i : Fin n) : MeasurePreserving (piSplitAt n i)
      (Measure.pi fun _ : Fin n ↦ μ) ((Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ μ).prod μ) := by
  let _ : Unique {j : Fin n // ¬ (j ≠ i)} :=
    { default := ⟨i, not_not.mpr rfl⟩, uniq := fun ⟨_, hj⟩ ↦ Subtype.ext (not_not.mp hj) }
  exact ((MeasurePreserving.id _).prod (measurePreserving_piUnique _)).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ μ) (fun j ↦ j ≠ i))

private def extendSub {α : Type*} {n : ℕ} (i : Fin n) (a₀ : α)
    (g : RestPi α i) : Fin n → α := fun j ↦ if h : j = i then a₀ else g ⟨j, h⟩

private lemma measurable_extendSub {α : Type*} [MeasurableSpace α] {n : ℕ} (i : Fin n) (a₀ : α) :
    Measurable (extendSub i a₀) := measurable_pi_iff.mpr fun j ↦ by
  by_cases h : j = i <;> simp only [extendSub, h, ↓reduceDIte]
  exacts [measurable_const, measurable_pi_apply (⟨j, h⟩ : {k : Fin n // k ≠ i})]

private lemma extendSub_eq_of_ne {α : Type*} {n : ℕ} (i : Fin n) (a₀ : α) (f : Fin n → α)
    (j : Fin n) (hj : j ≠ i) :
    extendSub i a₀ (fun k : {k : Fin n // k ≠ i} ↦ f k.1) j = f j := by simp [extendSub, hj]

private lemma measurable_prefixFun {α : Type*} [MeasurableSpace α] {n : ℕ} (i : Fin n) :
    Measurable (prefixFun i : (Fin n → α) → Fin i.1 → α) :=
  measurable_pi_iff.mpr fun _ ↦ by simp only [prefixFun_apply]; exact measurable_pi_apply _

private lemma seqTokenSampler_congr_lt {X S : Type*} [Fintype X] [Nonempty X] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (m : Fin M)
    {s₁ s₂ : Fin n → S} {q₁ q₂ : Fin n → PMF X} {r₁ r₂ : Fin n → unitInterval} (k : ℕ)
    (hagree : ∀ t : Fin n, t.1 < k → s₁ t = s₂ t ∧ q₁ t = q₂ t ∧ r₁ t = r₂ t) :
    ∀ t : Fin n, t.1 < k →
      seqTokenSampler scheme m s₁ q₁ r₁ t = seqTokenSampler scheme m s₂ q₂ r₂ t := by
  suffices hgen : ∀ (d : ℕ) (t : Fin n), t.1 = d → t.1 < k →
      seqTokenSampler scheme m s₁ q₁ r₁ t = seqTokenSampler scheme m s₂ q₂ r₂ t from
    fun t ht ↦ hgen t.1 t rfl ht
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro t hd ht; obtain ⟨hs, hq, hr⟩ := hagree t ht
      have hpre_s : prefixFun t s₁ = prefixFun t s₂ := funext fun l ↦ by
        simp only [prefixFun_apply]; exact (hagree ⟨l.1, lt_trans l.2 t.2⟩ (lt_trans l.2 ht)).1
      have hpre_x : prefixFun t (seqTokenSampler scheme m s₁ q₁ r₁) =
          prefixFun t (seqTokenSampler scheme m s₂ q₂ r₂) := by
        ext l; simp only [prefixFun_apply]
        exact ih l.1 (hd ▸ l.2) ⟨l.1, lt_trans l.2 t.2⟩ rfl (lt_trans l.2 ht)
      rw [seqTokenSampler_apply, seqTokenSampler_apply, hpre_s, hs, hpre_x, hq, hr]

private lemma prefixFun_seqTokenSampler_congr {X S : Type*} [Fintype X] [Nonempty X] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (m : Fin M) (i : Fin n) {s₁ s₂ : Fin n → S}
    {q₁ q₂ : Fin n → PMF X} {r₁ r₂ : Fin n → unitInterval}
    (hagree : ∀ t : Fin n, t.1 < i.1 → s₁ t = s₂ t ∧ q₁ t = q₂ t ∧ r₁ t = r₂ t) :
    prefixFun i (seqTokenSampler scheme m s₁ q₁ r₁) =
      prefixFun i (seqTokenSampler scheme m s₂ q₂ r₂) := by
  ext j; simp only [prefixFun_apply]
  exact seqTokenSampler_congr_lt scheme m i.1 hagree ⟨j.1, lt_trans j.2 i.2⟩ j.2

private def histPrefix {X S : Type*} {n : ℕ} (k : ℕ) (hk : k ≤ n) (x_seq : Fin n → X)
    (s_seq : Fin n → S) : (Fin k → X) × (Fin k → S) :=
  (fun j ↦ x_seq ⟨j.1, lt_of_lt_of_le j.2 hk⟩, fun j ↦ s_seq ⟨j.1, lt_of_lt_of_le j.2 hk⟩)

private lemma measurable_histPrefix {X S : Type*} [MeasurableSpace X] [MeasurableSpace S] {n : ℕ}
    (k : ℕ) (hk : k ≤ n) :
    Measurable (fun p : (Fin n → X) × (Fin n → S) ↦ histPrefix k hk p.1 p.2) :=
  (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd)

private def histStepEquiv {X S : Type*} [MeasurableSpace X] [MeasurableSpace S] (k : ℕ) :
    ((Fin (k + 1) → X) × (Fin (k + 1) → S)) ≃ᵐ (((Fin k → X) × (Fin k → S)) × (S × X)) where
  toFun p := ((Fin.init p.1, Fin.init p.2), (p.2 (Fin.last k), p.1 (Fin.last k)))
  invFun q := (Fin.snoc q.1.1 q.2.2, Fin.snoc q.1.2 q.2.1)
  left_inv p := Prod.ext (Fin.snoc_init_self p.1) (Fin.snoc_init_self p.2)
  right_inv q := by ext j <;> simp [Fin.init, Fin.snoc]
  measurable_toFun :=
    ((measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd)).prodMk
      (by fun_prop)
  measurable_invFun := by
    refine (measurable_pi_iff.mpr fun j ↦ ?_).prodMk (measurable_pi_iff.mpr fun j ↦ ?_) <;>
      cases j using Fin.lastCases <;> simp only [Fin.snoc_castSucc, Fin.snoc_last] <;> fun_prop

private lemma measurePreserving_splitMid {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μA : Measure A) (μB : Measure B) (μC : Measure C)
    [SigmaFinite μA] [SigmaFinite μB] [SigmaFinite μC] (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun p : A × (Fin n → B) × C ↦
        ((p.1, (piSplitAt n i p.2.1).1, p.2.2), p.2.1 i))
      (μA.prod ((Measure.pi fun _ : Fin n ↦ μB).prod μC))
      ((μA.prod ((Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ μB).prod μC)).prod μB) := by
  let μB_sub := Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ μB
  convert ((measurePreserving_prodAssoc μA (μB_sub.prod μC) μB).symm).comp
    ((((MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μB_sub μC μB).symm).comp
      ((MeasurePreserving.id μA).prod ((MeasurePreserving.id μB_sub).prod
        (Measure.measurePreserving_swap (μ := μB) (ν := μC))))).comp
      (((MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μB_sub μB μC)).comp
        ((MeasurePreserving.id μA).prod
          ((measurePreserving_piSplitAt μB n i).prod (MeasurePreserving.id μC))))) using 1; rfl

private lemma measurePreserving_splitS {S Ω_Q : Type*} [MeasurableSpace S] [MeasurableSpace Ω_Q]
    (n M : ℕ) [NeZero M] (P_S : Measure S) [IsProbabilityMeasure P_S]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (i : Fin n) :
    MeasurePreserving (fun ω : FullOmega S Ω_Q n M ↦
        ((ω.1, (piSplitAt n i ω.2.1).1, ω.2.2.1, ω.2.2.2), ω.2.1 i))
      (baseProbMeasure n M P_S P_Q)
      (((PMF.uniformFintype (Fin M)).toMeasure.prod ((Measure.pi fun _ : {j : Fin n // j ≠ i} ↦
        P_S).prod ((Measure.pi fun _ : Fin n ↦ P_Q).prod
          (Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval))))).prod P_S) := by
  rw [baseProbMeasure_def]; exact measurePreserving_splitMid _ P_S _ n i

private noncomputable def stepRuleFun {X S : Type u} [Fintype X] [Nonempty X] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (i : Fin n) : stepRuleType X S n M i → PMF X → X :=
  fun w q ↦ samplePMF (scheme.stepDist i w.1 w.2.1 w.2.2.1 w.2.2.2.1 q) w.2.2.2.2

private lemma measurable_from_fin_prod {A B C γ : Type*} [Countable A] [Countable B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace C] [MeasurableSpace γ]
    (g : A → B → C → γ) (hg : ∀ a b, Measurable (g a b)) :
    Measurable (fun p : A × B × C ↦ g p.1 p.2.1 p.2.2) :=
  measurable_from_prod_countable_right (f := fun p : A × B × C ↦ g p.1 p.2.1 p.2.2) fun a ↦
    measurable_from_prod_countable_right (f := fun p : B × C ↦ g a p.1 p.2) fun b ↦ hg a b

private lemma measurable_stepDist_fixed {X S : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace S] {n M : ℕ} (scheme : WatermarkScheme X S n M)
    (P_S : Measure S) (hdf : IsDistortionFree scheme P_S) (i : Fin n) (q : PMF X) (x : X) :
    Measurable (fun p : Fin M × (Fin i.1 → S) × S × (Fin i.1 → X) ↦
      (scheme.stepDist i p.1 p.2.1 p.2.2.1 p.2.2.2 q x).toReal) := by
  rw [isDistortionFree_def] at hdf
  exact (measurable_from_fin_prod (fun m x_prev (c : (Fin i.1 → S) × S) ↦
    (scheme.stepDist i m c.1 c.2 x_prev q x).toReal) (fun m x_prev ↦ (hdf i m x_prev q x).1)).comp
    (by fun_prop : Measurable (fun p : Fin M × (Fin i.1 → S) × S × (Fin i.1 → X) ↦
      (p.1, p.2.2.2, (p.2.1, p.2.2.1))))

private lemma measurable_stepRuleFun_param {X S : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ} (scheme : WatermarkScheme X S n M)
    (Q : Ω_Q → PMF X) (hm : IsMeasurableScheme scheme Q) (i : Fin n) :
    Measurable (fun p : stepRuleType X S n M i × Ω_Q ↦ stepRuleFun scheme i p.1 (Q p.2)) := by
  rw [isMeasurableScheme_def] at hm
  let qf : Fin M × (Fin i.1 → S) × S × (Fin i.1 → X) × Ω_Q → PMF X :=
    fun p ↦ scheme.stepDist i p.1 p.2.1 p.2.2.1 p.2.2.2.1 (Q p.2.2.2.2)
  refine (measurable_samplePMF_param qf fun x ↦
    (measurable_from_fin_prod (fun m x_prev (c : (Fin i.1 → S) × S × Ω_Q) ↦
      (scheme.stepDist i m c.1 c.2.1 x_prev (Q c.2.2) x).toReal)
        (fun m x_prev ↦ hm.1 i m x_prev x)).comp
      (by fun_prop : Measurable (fun p : Fin M × (Fin i.1 → S) × S × (Fin i.1 → X) × Ω_Q ↦
        (p.1, p.2.2.2.1, (p.2.1, p.2.2.1, p.2.2.2.2))))).comp
    (by fun_prop : Measurable (fun p : stepRuleType X S n M i × Ω_Q ↦
      ((p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.2), p.1.2.2.2.2)))

private lemma measurable_stepRuleFun_fixed {X S : Type u} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace S] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (P_S : Measure S) (hdf : IsDistortionFree scheme P_S)
    (i : Fin n) (q : PMF X) :
    Measurable (fun w : stepRuleType X S n M i ↦ stepRuleFun scheme i w q) :=
  (measurable_samplePMF_param _ (measurable_stepDist_fixed scheme P_S hdf i q)).comp
    (by fun_prop : Measurable (fun w : stepRuleType X S n M i ↦
      ((w.1, w.2.1, w.2.2.1, w.2.2.2.1), w.2.2.2.2)))

private lemma map_prod_of_measurePreserving {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {ν₁ : Measure α}
    {ν₂ : Measure β} [IsProbabilityMeasure ν₂] {e : Ω → α × β}
    (he : MeasurePreserving e μ (ν₁.prod ν₂)) {f₀ : α → γ} (hf₀ : Measurable f₀) :
    μ.map (fun ω ↦ (f₀ (e ω).1, (e ω).2)) = (μ.map (fun ω ↦ f₀ (e ω).1)).prod ν₂ := by
  rw [show (fun ω ↦ (f₀ (e ω).1, (e ω).2)) = Prod.map f₀ id ∘ e from rfl,
    ← Measure.map_map (hf₀.prodMap measurable_id) he.measurable, he.map_eq,
    ← Measure.map_prod_map _ _ hf₀ measurable_id, Measure.map_id,
    show (fun ω ↦ f₀ (e ω).1) = (f₀ ∘ Prod.fst) ∘ e from rfl,
    ← Measure.map_map (hf₀.comp measurable_fst) he.measurable, he.map_eq,
    ← Measure.map_map hf₀ measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

private lemma indepFun_of_measurePreserving {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν₁ : Measure α} {ν₂ : Measure β} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] {e : Ω → α × β} (he : MeasurePreserving e μ (ν₁.prod ν₂))
    {f₀ : α → γ} (hf₀ : Measurable f₀) : (fun ω ↦ f₀ (e ω).1) ⟂ᵢ[μ] (fun ω ↦ (e ω).2) := by
  have hf : Measurable (fun ω ↦ f₀ (e ω).1) := hf₀.comp (measurable_fst.comp he.measurable)
  have hg : Measurable (fun ω ↦ (e ω).2) := measurable_snd.comp he.measurable
  refine (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).2 ?_
  rw [map_prod_of_measurePreserving he hf₀, show (fun ω ↦ (e ω).2) = Prod.snd ∘ e from rfl,
    ← Measure.map_map measurable_snd he.measurable, he.map_eq, Measure.map_snd_prod,
    measure_univ, one_smul]

private noncomputable def stepPrefixRV {X S Ω_Q : Type*} [Fintype X] [Nonempty X] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) (Q : Ω_Q → PMF X) (i : Fin n)
    (ω : FullOmega S Ω_Q n M) : stepPrefixType X S n M i :=
  (ω.1, prefixFun i ω.2.1, prefixFun i (seqTokenSampler scheme ω.1 ω.2.1 (Q ∘ ω.2.2.1) ω.2.2.2))

private lemma measurable_stepPrefixRV {X S Ω_Q : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Ω_Q]
    {n M : ℕ} (scheme : WatermarkScheme X S n M) (Q : Ω_Q → PMF X)
    (hm : IsMeasurableScheme scheme Q) (i : Fin n) : Measurable (stepPrefixRV scheme Q i) :=
  measurable_fst.prodMk (((measurable_prefixFun i).comp (by fun_prop)).prodMk
    ((measurable_prefixFun i).comp (measurable_seqTokenSampler scheme Q hm)))

private noncomputable def stepWinRV {X S : Type u} {Ω_Q : Type*} [Fintype X] [Nonempty X]
    {n M : ℕ} (scheme : WatermarkScheme X S n M) (Q : Ω_Q → PMF X) (i : Fin n)
    (ω : FullOmega S Ω_Q n M) : stepRuleType X S n M i :=
  let p := stepPrefixRV scheme Q i ω; (p.1, p.2.1, ω.2.1 i, p.2.2, ω.2.2.2 i)

private lemma measurable_stepWinRV {X S : Type u} {Ω_Q : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Ω_Q]
    {n M : ℕ} (scheme : WatermarkScheme X S n M) (Q : Ω_Q → PMF X)
    (hm : IsMeasurableScheme scheme Q) (i : Fin n) : Measurable (stepWinRV scheme Q i) := by
  have := measurable_stepPrefixRV scheme Q hm i
  change Measurable fun ω ↦
    let p := stepPrefixRV scheme Q i ω; (p.1, p.2.1, ω.2.1 i, p.2.2, ω.2.2.2 i)
  fun_prop

private lemma isValidChannelRule_step {X S : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ} [NeZero M]
    (scheme : WatermarkScheme X S n M) (P_S : Measure S) [IsProbabilityMeasure P_S]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X)
    (hdf : IsDistortionFree scheme P_S) (hm : IsMeasurableScheme scheme Q) (i : Fin n) :
    let μ_n := baseProbMeasure n M P_S P_Q
    IsValidChannelRule (μ_n.map (stepWinRV scheme Q i)) Q (stepRuleFun scheme i) := by
  intro μ_n; have hw_meas := measurable_stepWinRV scheme Q hm i
  have hPW : IsProbabilityMeasure (μ_n.map (stepWinRV scheme Q i)) :=
    isProbMap hw_meas.aemeasurable
  rw [isValidChannelRule_def]
  refine ⟨hPW, measurable_stepRuleFun_param scheme Q hm i, fun q a ↦ ?_⟩
  have hset_meas : MeasurableSet {w : stepRuleType X S n M i | stepRuleFun scheme i w q = a} :=
    (measurableSet_singleton a).preimage (measurable_stepRuleFun_fixed scheme P_S hdf i q)
  refine ⟨hset_meas, ?_⟩; rw [Measure.map_apply hw_meas hset_meas]
  obtain ⟨hs0⟩ := nonempty_of_isProbabilityMeasure P_S
  let prefSub : Fin M × RestPi S i × (Fin n → Ω_Q) × RestPi unitInterval i →
      stepPrefixType X S n M i := fun r ↦
    stepPrefixRV scheme Q i (r.1, extendSub i hs0 r.2.1, r.2.2.1, extendSub i 0 r.2.2.2)
  have hpref_meas : Measurable prefSub := (measurable_stepPrefixRV scheme Q hm i).comp <|
    measurable_fst.prodMk (((measurable_extendSub i hs0).comp (by fun_prop)).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_extendSub i 0).comp (by fun_prop))))
  let μ_M := (PMF.uniformFintype (Fin M)).toMeasure; let μ_R0 : Measure unitInterval := volume
  let μ_S_sub := Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ P_S
  let μ_Q := Measure.pi fun _ : Fin n ↦ P_Q
  let μ_R_sub := Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ μ_R0
  let μ_Rest := μ_M.prod (μ_S_sub.prod (μ_Q.prod μ_R_sub))
  have hSR : MeasurePreserving (fun ω : FullOmega S Ω_Q n M ↦
      (((ω.1, (piSplitAt n i ω.2.1).1, ω.2.2.1, (piSplitAt n i ω.2.2.2).1), ω.2.1 i),
        ω.2.2.2 i)) μ_n ((μ_Rest.prod P_S).prod μ_R0) := by
    have hR : MeasurePreserving (fun r : Fin M × RestPi S i × (Fin n → Ω_Q) ×
        (Fin n → unitInterval) ↦ ((r.1, r.2.1, r.2.2.1, (piSplitAt n i r.2.2.2).1), r.2.2.2 i))
        (μ_M.prod (μ_S_sub.prod (μ_Q.prod (Measure.pi fun _ : Fin n ↦ μ_R0))))
        (μ_Rest.prod μ_R0) := by
      convert ((measurePreserving_prodAssoc _ _ _).symm.comp ((MeasurePreserving.id μ_M).prod
        (measurePreserving_prodAssoc _ _ _).symm)).comp ((MeasurePreserving.id μ_M).prod
          ((MeasurePreserving.id μ_S_sub).prod ((measurePreserving_prodAssoc μ_Q μ_R_sub
            μ_R0).symm.comp ((MeasurePreserving.id μ_Q).prod
              (measurePreserving_piSplitAt μ_R0 n i))))) using 1; rfl
    convert ((measurePreserving_prodAssoc μ_Rest P_S μ_R0).symm).comp
      (((MeasurePreserving.id μ_Rest).prod (Measure.measurePreserving_swap (μ := μ_R0)
        (ν := P_S))).comp ((measurePreserving_prodAssoc μ_Rest μ_R0 P_S).comp
          ((hR.prod (MeasurePreserving.id P_S)).comp
            (measurePreserving_splitS n M P_S P_Q i)))) using 1; rfl
  have : IsProbabilityMeasure (μ_Rest.map prefSub) := isProbMap hpref_meas.aemeasurable
  have hagree : ∀ ω : FullOmega S Ω_Q n M, stepPrefixRV scheme Q i ω =
      prefSub (ω.1, (piSplitAt n i ω.2.1).1, ω.2.2.1, (piSplitAt n i ω.2.2.2).1) := fun ω ↦ by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext j; simp only [prefSub, stepPrefixRV, prefixFun_apply]
      exact (extendSub_eq_of_ne i hs0 ω.2.1 ⟨j.1, lt_trans j.2 i.2⟩ (Fin.ne_of_lt j.2)).symm
    · exact prefixFun_seqTokenSampler_congr scheme ω.1 i fun t ht ↦
        ⟨(extendSub_eq_of_ne i hs0 ω.2.1 t (Fin.ne_of_lt ht)).symm, rfl,
          (extendSub_eq_of_ne i 0 ω.2.2.2 t (Fin.ne_of_lt ht)).symm⟩
  let eSR : FullOmega S Ω_Q n M → (stepPrefixType X S n M i × S) × unitInterval :=
    fun ω ↦ ((stepPrefixRV scheme Q i ω, ω.2.1 i), ω.2.2.2 i)
  have heSR_law : μ_n.map eSR = ((μ_Rest.map prefSub).prod P_S).prod μ_R0 := by
    rw [show eSR = (Prod.map (Prod.map prefSub id) id) ∘ (fun ω ↦ (((ω.1,
          (piSplitAt n i ω.2.1).1, ω.2.2.1, (piSplitAt n i ω.2.2.2).1), ω.2.1 i), ω.2.2.2 i))
        from funext fun ω ↦ by simp [eSR, hagree ω], ← Measure.map_map
        ((hpref_meas.prodMap measurable_id).prodMap measurable_id) hSR.measurable, hSR.map_eq,
      ← Measure.map_prod_map _ _ (hpref_meas.prodMap measurable_id) measurable_id,
      ← Measure.map_prod_map _ _ hpref_meas measurable_id, Measure.map_id, Measure.map_id]
  let E : Set ((stepPrefixType X S n M i × S) × unitInterval) :=
    {z | samplePMF (scheme.stepDist i z.1.1.1 z.1.1.2.1 z.1.2 z.1.1.2.2 q) z.2 = a}
  have hE_meas : MeasurableSet E := hset_meas.preimage (by fun_prop : Measurable (fun z :
    (stepPrefixType X S n M i × S) × unitInterval ↦ (z.1.1.1, z.1.1.2.1, z.1.2, z.1.1.2.2, z.2)))
  rw [show stepWinRV scheme Q i ⁻¹' {w | stepRuleFun scheme i w q = a} = eSR ⁻¹' E from rfl,
    ← Measure.map_apply (by have := measurable_stepPrefixRV scheme Q hm i; fun_prop) hE_meas,
    heSR_law, Measure.prod_apply hE_meas]
  have hfib_r : ∀ ps : stepPrefixType X S n M i × S,
      μ_R0 (Prod.mk ps ⁻¹' E) = scheme.stepDist i ps.1.1 ps.1.2.1 ps.2 ps.1.2.2 q a := fun ps ↦ by
    have hmap := congrArg (fun μ : Measure X ↦ μ {a})
      (map_samplePMF_volume (scheme.stepDist i ps.1.1 ps.1.2.1 ps.2 ps.1.2.2 q))
    rwa [Measure.map_apply (measurable_samplePMF _) (measurableSet_singleton a),
      PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)] at hmap
  have hstep_meas : Measurable (fun ps : stepPrefixType X S n M i × S ↦
      scheme.stepDist i ps.1.1 ps.1.2.1 ps.2 ps.1.2.2 q a) := by
    convert ENNReal.measurable_ofReal.comp ((measurable_stepDist_fixed scheme P_S hdf i q a).comp
      (by fun_prop : Measurable (fun ps : stepPrefixType X S n M i × S ↦ (ps.1.1, ps.1.2.1, ps.2,
        ps.1.2.2)))) using 1; ext ps; exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
  have hfib_s : ∀ p0 : stepPrefixType X S n M i,
      ∫⁻ s, scheme.stepDist i p0.1 p0.2.1 s p0.2.2 q a ∂P_S = q a := fun p0 ↦ by
    rw [show (fun s ↦ scheme.stepDist i p0.1 p0.2.1 s p0.2.2 q a) = fun s ↦ ENNReal.ofReal
        (scheme.stepDist i p0.1 p0.2.1 s p0.2.2 q a).toReal from funext fun _ ↦
        (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound (hdf.measurable_step i p0.1 p0.2.1 p0.2.2 q a).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le
          (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _))))
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
      show ∫ s, (scheme.stepDist i p0.1 p0.2.1 s p0.2.2 q a).toReal ∂P_S = (q a).toReal from
        (by rw [isDistortionFree_def] at hdf; exact (hdf i p0.1 p0.2.2 q a).2 p0.2.1),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp_rw [hfib_r]; rw [lintegral_prod _ hstep_meas.aemeasurable]
  simp_rw [hfib_s, lintegral_const, measure_univ, mul_one]

private lemma singleLetterMI_step_eq {X S : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ} [NeZero M]
    (scheme : WatermarkScheme X S n M) (P_S : Measure S) [IsProbabilityMeasure P_S]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X)
    (hm : IsMeasurableScheme scheme Q) (i : Fin n) :
    let μ_n := baseProbMeasure n M P_S P_Q
    (mutualInfoRV (stepWinRV scheme Q i)
      (fun ω ↦ seqTokenSampler scheme ω.1 ω.2.1 (Q ∘ ω.2.2.1) ω.2.2.2 i) μ_n).toReal /
        Real.log 2 =
      singleLetterMI (μ_n.map (stepWinRV scheme Q i)) P_Q Q (stepRuleFun scheme i) := by
  intro μ_n; obtain ⟨hq0⟩ := nonempty_of_isProbabilityMeasure P_Q
  let wSub : Fin M × (Fin n → S) × RestPi Ω_Q i × (Fin n → unitInterval) →
      stepRuleType X S n M i := fun r ↦
    stepWinRV scheme Q i (r.1, r.2.1, extendSub i hq0 r.2.2.1, r.2.2.2)
  have hwSub_meas : Measurable wSub := (measurable_stepWinRV scheme Q hm i).comp <|
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (((measurable_extendSub i hq0).comp (by fun_prop)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  let μ_M := (PMF.uniformFintype (Fin M)).toMeasure; let μ_S := Measure.pi fun _ : Fin n ↦ P_S
  let μ_R := Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval)
  have hQ : MeasurePreserving (fun ω : FullOmega S Ω_Q n M ↦
      ((ω.1, ω.2.1, (piSplitAt n i ω.2.2.1).1, ω.2.2.2), ω.2.2.1 i)) μ_n ((μ_M.prod (μ_S.prod
        ((Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ P_Q).prod μ_R))).prod P_Q) := by
    rw [show μ_n = baseProbMeasure n M P_S P_Q from rfl, baseProbMeasure_def]
    convert ((measurePreserving_prodAssoc μ_M μ_S _).prod (MeasurePreserving.id P_Q)).comp
      ((measurePreserving_splitMid (μ_M.prod μ_S) P_Q μ_R n i).comp (measurePreserving_prodAssoc
        μ_M μ_S ((Measure.pi fun _ : Fin n ↦ P_Q).prod μ_R)).symm) using 1; rfl
  have hagree : ∀ ω : FullOmega S Ω_Q n M,
      stepWinRV scheme Q i ω = wSub (ω.1, ω.2.1, (piSplitAt n i ω.2.2.1).1, ω.2.2.2) :=
    fun ω ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext
      (prefixFun_seqTokenSampler_congr scheme ω.1 i fun t ht ↦
        ⟨rfl, congrArg Q (extendSub_eq_of_ne i hq0 ω.2.2.1 t (Fin.ne_of_lt ht)).symm, rfl⟩) rfl)))
  have hpair_law : μ_n.map (fun ω ↦ (stepWinRV scheme Q i ω, ω.2.2.1 i)) =
      (μ_n.map (stepWinRV scheme Q i)).prod P_Q := by
    simpa only [← hagree] using map_prod_of_measurePreserving hQ hwSub_meas
  have hx_eq : (fun ω ↦ (stepWinRV scheme Q i ω,
      seqTokenSampler scheme ω.1 ω.2.1 (Q ∘ ω.2.2.1) ω.2.2.2 i)) =
      (fun p : stepRuleType X S n M i × Ω_Q ↦ (p.1, stepRuleFun scheme i p.1 (Q p.2))) ∘
        (fun ω ↦ (stepWinRV scheme Q i ω, ω.2.2.1 i)) :=
    funext fun ω ↦ Prod.ext rfl (by rw [seqTokenSampler_apply]; rfl)
  rw [singleLetterMI_def, mutualInfoRV_def, mutualInfoRV_def, hx_eq,
    ← Measure.map_map (measurable_fst.prodMk (measurable_stepRuleFun_param scheme Q hm i))
      ((measurable_stepWinRV scheme Q hm i).prodMk (by fun_prop)), hpair_law]

private lemma prefixChainBound {X S : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ} [NeZero M]
    (scheme : WatermarkScheme X S n M) (P_S : Measure S) [IsProbabilityMeasure P_S]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X)
    (hm : IsMeasurableScheme scheme Q) :
    let μ_n := baseProbMeasure n M P_S P_Q
    let X_rv := fun ω : FullOmega S Ω_Q n M ↦
      seqTokenSampler scheme ω.1 ω.2.1 (Q ∘ ω.2.2.1) ω.2.2.2
    ∀ (k : ℕ) (hk : k ≤ n),
      mutualInfoRV Prod.fst (fun ω ↦ histPrefix k hk (X_rv ω) ω.2.1) μ_n ≤
        ∑ i : Fin k, mutualInfoRV (stepWinRV scheme Q ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
          (fun ω ↦ X_rv ω ⟨i.1, lt_of_lt_of_le i.2 hk⟩) μ_n := by
  intro μ_n X_rv k
  have hX_meas := measurable_seqTokenSampler scheme Q hm
  have hS_meas : Measurable (fun ω : FullOmega S Ω_Q n M ↦ ω.2.1) := by fun_prop
  induction k with
  | zero =>
      intro hk; rw [Fin.sum_univ_zero]
      exact (mutualInfoRV_subsingleton_right _ _ _ measurable_fst.aemeasurable
        ((measurable_histPrefix 0 hk).comp (hX_meas.prodMk hS_meas)).aemeasurable).le
  | succ k ih =>
      intro hk; let i : Fin n := ⟨k, hk⟩; have hk' : k ≤ n := Nat.le_of_succ_le hk
      let H_k := fun ω ↦ histPrefix k hk' (X_rv ω) ω.2.1
      let H_succ := fun ω ↦ histPrefix (k + 1) hk (X_rv ω) ω.2.1
      have hHk_meas := (measurable_histPrefix k hk').comp (hX_meas.prodMk hS_meas)
      have hHsucc_meas := (measurable_histPrefix (k + 1) hk).comp (hX_meas.prodMk hS_meas)
      have hSi_meas : Measurable (fun ω : FullOmega S Ω_Q n M ↦ ω.2.1 i) := by fun_prop
      have hXi_meas := (measurable_pi_apply i).comp hX_meas
      have hstep_equiv : mutualInfoRV Prod.fst H_succ μ_n =
          mutualInfoRV Prod.fst (fun ω ↦ (H_k ω, (ω.2.1 i, X_rv ω i))) μ_n := by
        rw [show (fun ω ↦ (H_k ω, (ω.2.1 i, X_rv ω i))) = fun ω ↦ histStepEquiv k (H_succ ω) from
          funext fun _ ↦ by ext j <;> rfl]
        exact (mutualInfoRV_comp_equiv_right (P := μ_n) measurable_fst.aemeasurable
          hHsucc_meas.aemeasurable (histStepEquiv k)).symm
      have h1 := mutualInfoRV_prod_le_add Prod.fst H_k (fun ω ↦ (ω.2.1 i, X_rv ω i)) μ_n
        measurable_fst.aemeasurable hHk_meas.aemeasurable (hSi_meas.prodMk hXi_meas).aemeasurable
      have hind_S : (fun ω ↦ (ω.1, H_k ω)) ⟂ᵢ[μ_n] (fun ω ↦ ω.2.1 i) := by
        obtain ⟨hs0⟩ := nonempty_of_isProbabilityMeasure P_S
        let f0 : Fin M × RestPi S i × (Fin n → Ω_Q) × (Fin n → unitInterval) → Fin M ×
            (Fin k → X) × (Fin k → S) := fun r ↦ (r.1, H_k (r.1, extendSub i hs0 r.2.1, r.2.2))
        have hf0_meas : Measurable f0 := (measurable_fst.prodMk hHk_meas).comp <|
          measurable_fst.prodMk (((measurable_extendSub i hs0).comp (by fun_prop)).prodMk
            (measurable_snd.comp measurable_snd))
        rw [show (fun ω ↦ (ω.1, H_k ω)) = fun ω ↦ f0 (ω.1, (piSplitAt n i ω.2.1).1, ω.2.2.1,
            ω.2.2.2) from funext fun ω ↦ Prod.ext rfl (Prod.ext (funext fun j ↦
              seqTokenSampler_congr_lt scheme ω.1 k (fun t ht ↦ ⟨(extendSub_eq_of_ne i hs0
                ω.2.1 t (Fin.ne_of_lt ht)).symm, rfl, rfl⟩) ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ j.2)
            (funext fun j ↦ (extendSub_eq_of_ne i hs0 ω.2.1 ⟨j.1, lt_of_lt_of_le j.2 hk'⟩
              (Fin.ne_of_lt (show j.1 < i.1 from j.2))).symm))]
        exact indepFun_of_measurePreserving (measurePreserving_splitS n M P_S P_Q i) hf0_meas
      have h2 := mutualInfoRV_prod_le_of_indepFun (fun ω ↦ (ω.1, H_k ω)) (fun ω ↦ ω.2.1 i)
        (fun ω ↦ X_rv ω i) μ_n (measurable_fst.prodMk hHk_meas).aemeasurable hSi_meas.aemeasurable
        hXi_meas.aemeasurable hind_S
      have hdpi : mutualInfoRV (fun ω ↦ ((ω.1, H_k ω), ω.2.1 i)) (fun ω ↦ X_rv ω i) μ_n ≤
          mutualInfoRV (stepWinRV scheme Q i) (fun ω ↦ X_rv ω i) μ_n := by
        rw [show (fun ω ↦ ((ω.1, H_k ω), ω.2.1 i)) =
            (fun w : stepRuleType X S n M i ↦ ((w.1, (w.2.2.2.1, w.2.1)), w.2.2.1)) ∘
              stepWinRV scheme Q i from funext fun ω ↦ by
            simp only [H_k, histPrefix, stepWinRV, stepPrefixRV, Function.comp_apply]
            refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl <;>
              (ext j; simp [prefixFun_apply, X_rv])]
        exact mutualInfoRV_comp_le (measurable_stepWinRV scheme Q hm i).aemeasurable
          hXi_meas.aemeasurable (by fun_prop) measurable_id
      rw [hstep_equiv, Fin.sum_univ_castSucc, add_comm]
      simp only [Fin.val_last, Fin.val_castSucc]
      exact (h1.trans (add_le_add h2 (ih hk'))).trans (add_le_add hdpi le_rfl)

-- ## Watermarking capacity converse

private lemma bddAbove_singleLetterMI {X : Type u} {Ω_Q : Type v}
    [Finite X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X) :
    BddAbove {r : ℝ | ∃ (W : Type u) (mW : MeasurableSpace W) (P_W : @Measure W mW)
      (x_rule : W → PMF X → X), @IsValidChannelRule X W Ω_Q _ mW _ P_W Q x_rule ∧
        r = @singleLetterMI X W Ω_Q _ mW _ P_W P_Q Q x_rule} := by
  let _ := Fintype.ofFinite X; refine ⟨Real.logb 2 (Fintype.card X), ?_⟩
  rintro r ⟨W, mW, P_W, x_rule, hvalid, rfl⟩
  rw [isValidChannelRule_def] at hvalid; rcases hvalid with ⟨hPW, hjoint, _⟩
  rw [singleLetterMI_def, Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  simpa [ENNReal.toReal_ofReal (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (mutualInfoRV_le_ofReal_log_card_right Prod.fst
      (fun p : W × Ω_Q ↦ x_rule p.1 (Q p.2)) (P_W.prod P_Q) measurable_fst.aemeasurable
      hjoint.aemeasurable)

private lemma step_mi_le_singleLetterCapacity {X S : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ} [NeZero M]
    (scheme : WatermarkScheme X S n M) (P_S : Measure S) [IsProbabilityMeasure P_S]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X)
    (hdf : IsDistortionFree scheme P_S) (hm : IsMeasurableScheme scheme Q) (i : Fin n) :
    let μ_n := baseProbMeasure n M P_S P_Q
    (mutualInfoRV (stepWinRV scheme Q i)
      (fun ω ↦ seqTokenSampler scheme ω.1 ω.2.1 (Q ∘ ω.2.2.1) ω.2.2.2 i) μ_n).toReal /
        Real.log 2 ≤ singleLetterCapacity P_Q Q := by
  intro μ_n; rw [singleLetterMI_step_eq scheme P_S P_Q Q hm i, singleLetterCapacity_def]
  exact le_csSup (bddAbove_singleLetterMI P_Q Q) ⟨stepRuleType X S n M i, inferInstance,
    μ_n.map (stepWinRV scheme Q i), stepRuleFun scheme i,
    isValidChannelRule_step scheme P_S P_Q Q hdf hm i, rfl⟩

/-- Converse bound for a general family of distortion-free watermarking schemes with message
counts `M : ℕ → ℕ` satisfying `R ≤ Real.logb 2 (M n) / n` and vanishing error probability. -/
theorem le_singleLetterCapacity_of_scheme_family {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X)
    {R : ℝ} (hR : 0 ≤ R) (S : ℕ → Type u) (mS : ∀ n, MeasurableSpace (S n))
    (P_S : ∀ n, Measure (S n)) (hPS : ∀ n, IsProbabilityMeasure (P_S n))
    (M : ℕ → ℕ) (hM : ∀ n, NeZero (M n)) (scheme : ∀ n, WatermarkScheme X (S n) n (M n))
    (hrate : ∀ n, 1 ≤ n → R ≤ Real.logb 2 (M n) / (n : ℝ))
    (hdf : ∀ n, @IsDistortionFree X (S n) (mS n) n (M n) (scheme n) (P_S n))
    (hm : ∀ n, @IsMeasurableScheme X (S n) Ω_Q (mS n) _ n (M n) (scheme n) Q)
    (herr : Filter.Tendsto (fun n ↦ @schemeErrProb X (S n) Ω_Q _ _ (mS n) _ n (M n)
      (hM n) (scheme n) (P_S n) P_Q Q) Filter.atTop (nhds 0)) :
    R ≤ singleLetterCapacity P_Q Q := by
  rcases hR.eq_or_lt with rfl | hRpos
  · let _ := mS 1; let _ := hPS 1; let _ := hM 1
    have h0 := singleLetterMI_nonneg ((baseProbMeasure 1 (M 1) (P_S 1) P_Q).map
      (stepWinRV (scheme 1) Q 0)) P_Q Q (stepRuleFun (scheme 1) 0)
    exact (h0.trans_eq (singleLetterMI_step_eq (scheme 1) (P_S 1) P_Q Q (hm 1) 0).symm).trans
      (step_mi_le_singleLetterCapacity (scheme 1) (P_S 1) P_Q Q (hdf 1) (hm 1) 0)
  · have hbound : ∀ᶠ n : ℕ in Filter.atTop,
        (1 - @schemeErrProb X (S n) Ω_Q _ _ (mS n) _ n (M n) (hM n) (scheme n) (P_S n) P_Q Q) *
          R ≤ 1 / (n : ℝ) + singleLetterCapacity P_Q Q := by
      refine (Filter.eventually_ge_atTop (max 1 (Nat.ceil (1 / R)))).mono fun n hn ↦ ?_
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hRn : 1 ≤ R * (n : ℝ) := (div_le_iff₀' hRpos).mp <|
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
      let _ := mS n; let _ := hPS n; let _ := hM n
      let μ_n := baseProbMeasure n (M n) (P_S n) P_Q
      let pe := schemeErrProb (scheme n) (P_S n) P_Q Q
      have hM_ge2 : 2 ≤ M n := by
        have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (M n) :=
          hRn.trans ((le_div_iff₀ (by exact_mod_cast hn1 : (0 : ℝ) < n)).mp (hrate n hn1))
        by_contra hlt; have hM1 : M n = 1 := by have := NeZero.pos (M n); omega
        simp [hM1] at hlog_ge; linarith
      let X_rv := fun ω : FullOmega (S n) Ω_Q n (M n) ↦
        seqTokenSampler (scheme n) ω.1 ω.2.1 (Q ∘ ω.2.2.1) ω.2.2.2
      let M_hat := fun ω : FullOmega (S n) Ω_Q n (M n) ↦ (scheme n).decoder (X_rv ω) ω.2.1
      have hX_meas := measurable_seqTokenSampler (scheme n) Q (hm n)
      have hS_meas : Measurable (fun ω : FullOmega (S n) Ω_Q n (M n) ↦ ω.2.1) := by fun_prop
      have hMhat_meas : Measurable M_hat :=
        (hm n).measurable_decoder.comp (hX_meas.prodMk hS_meas)
      have hunif : ∀ m : Fin (M n),
          (μ_n.map Prod.fst) {m} = (Fintype.card (Fin (M n)) : ℝ≥0∞)⁻¹ := fun m ↦ by
        simp [μ_n, baseProbMeasure_def]
      have hfano' : Real.log (M n) - (mutualInfoRV Prod.fst M_hat μ_n).toReal ≤
          Real.log 2 + pe * Real.log (M n) := by
        have hq := condEntropyRVReal_sub_log_two_le_mul_error (X := Fin (M n)) (P := μ_n)
          (by simpa using hM_ge2) measurable_fst.aemeasurable hMhat_meas.aemeasurable
          (measurable_id (α := Fin (M n)))
        rw [show μ_n.real {ω | id (M_hat ω) ≠ ω.1} = pe by
            simp [pe, schemeErrProb_def, M_hat, X_rv, μ_n], Fintype.card_fin] at hq
        rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := μ_n) measurable_fst.aemeasurable
          hMhat_meas.aemeasurable, shannonEntropyRVReal_def,
          (shannonEntropyReal_eq_log_card_iff _).2 hunif, Fintype.card_fin]
        linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (sub_pos.mpr
          (by exact_mod_cast hM_ge2 : (1 : ℝ) < M n)) (by linarith : (M n : ℝ) - 1 ≤ M n))
          (schemeErrProb_nonneg (scheme n) (P_S n) P_Q Q)]
      have hdpi_dec : (mutualInfoRV Prod.fst M_hat μ_n).toReal ≤
          (mutualInfoRV Prod.fst (fun ω ↦ (X_rv ω, ω.2.1)) μ_n).toReal := ENNReal.toReal_mono (by
        rw [mutualInfoRV_comm measurable_fst.aemeasurable (hX_meas.prodMk hS_meas).aemeasurable]
        exact mutualInfoRV_ne_top_right _ _ μ_n (hX_meas.prodMk hS_meas).aemeasurable
          measurable_fst.aemeasurable)
        (mutualInfoRV_comp_le (P := μ_n) measurable_fst.aemeasurable
          (hX_meas.prodMk hS_meas).aemeasurable measurable_id (hm n).measurable_decoder)
      have hchain : (mutualInfoRV Prod.fst (fun ω ↦ (X_rv ω, ω.2.1)) μ_n).toReal ≤ ∑ i : Fin n,
          (mutualInfoRV (stepWinRV (scheme n) Q i) (fun ω ↦ X_rv ω i) μ_n).toReal := by
        have hterm_fin : ∀ i : Fin n,
            mutualInfoRV (stepWinRV (scheme n) Q i) (fun ω ↦ X_rv ω i) μ_n ≠ ⊤ := fun i ↦
          mutualInfoRV_ne_top_right _ _ μ_n (measurable_stepWinRV (scheme n) Q (hm n)
            i).aemeasurable ((measurable_pi_apply i).comp hX_meas).aemeasurable
        refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ hterm_fin i) ?_).trans_eq
          (ENNReal.toReal_sum fun i _ ↦ hterm_fin i)
        rw [show (fun ω ↦ (X_rv ω, ω.2.1)) = fun ω ↦ histPrefix n le_rfl (X_rv ω) ω.2.1 from
          funext fun _ ↦ by ext j <;> rfl]
        exact prefixChainBound (scheme n) (P_S n) P_Q Q (hm n) n le_rfl
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsum_cap : ∑ i : Fin n, (mutualInfoRV (stepWinRV (scheme n) Q i)
          (fun ω ↦ X_rv ω i) μ_n).toReal ≤ (n : ℝ) * Real.log 2 * singleLetterCapacity P_Q Q :=
        (Finset.sum_le_sum (g := fun _ : Fin n ↦ Real.log 2 * singleLetterCapacity P_Q Q)
          fun i _ ↦ (mul_comm (Real.log 2) _).symm ▸ (div_le_iff₀ hlog2).mp
            (step_mi_le_singleLetterCapacity (scheme n) (P_S n) P_Q Q (hdf n) (hm n) i)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
      have hdiv := div_le_div_of_nonneg_right (by linarith : (1 - pe) * Real.log (M n) ≤
        Real.log 2 + (n : ℝ) * Real.log 2 * singleLetterCapacity P_Q Q)
        (mul_pos (Nat.cast_pos.mpr hn1) hlog2).le
      rw [show (Real.log 2 + (n : ℝ) * Real.log 2 * singleLetterCapacity P_Q Q) /
          ((n : ℝ) * Real.log 2) = 1 / (n : ℝ) + singleLetterCapacity P_Q Q by field_simp,
        show ((1 - pe) * Real.log (M n)) / ((n : ℝ) * Real.log 2) =
          (1 - pe) * (Real.logb 2 (M n) / (n : ℝ)) by rw [Real.logb]; ring] at hdiv
      exact (mul_le_mul_of_nonneg_left (hrate n hn1)
        (sub_nonneg.mpr (schemeErrProb_le_one (scheme n) (P_S n) P_Q Q))).trans hdiv
    exact le_of_tendsto_of_tendsto
      (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul_const R))
      (by simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add tendsto_const_nhds)
      hbound

/-- Every achievable watermarking rate `R` is at most the single-letter capacity formula
`singleLetterCapacity P_Q Q` (Converse of Theorem 4.1). -/
theorem le_singleLetterCapacity_of_isAchievable {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X)
    {R : ℝ} (h : IsAchievableWatermarkRate P_Q Q R) : R ≤ singleLetterCapacity P_Q Q := by
  rw [isAchievableWatermarkRate_def] at h
  obtain ⟨hR, S, mS, P_S, hPS, k, scheme, hrate, hdf, hm, herr⟩ := h
  exact le_singleLetterCapacity_of_scheme_family P_Q Q hR S mS P_S hPS (fun n ↦ 2 ^ k n)
    (fun _ ↦ inferInstance) scheme (fun n hn ↦ by simpa [Real.logb_pow] using hrate n hn)
    hdf hm herr

/-- Operational multi-bit watermarking capacity is bounded above by the single-letter capacity
formula (`watermarkOperationalCapacity P_Q Q ≤ singleLetterCapacity P_Q Q`). -/
theorem watermarkOperationalCapacity_le_singleLetterCapacity {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X) :
    watermarkOperationalCapacity P_Q Q ≤ singleLetterCapacity P_Q Q := by
  rw [watermarkOperationalCapacity_def]
  by_cases hne : {R : ℝ | IsAchievableWatermarkRate P_Q Q R}.Nonempty
  · exact csSup_le hne fun _ hR ↦ le_singleLetterCapacity_of_isAchievable P_Q Q hR
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, singleLetterCapacity_def]
    exact Real.sSup_nonneg fun _ ⟨_, _, P_W, x_rule, _, hr⟩ ↦
      hr ▸ singleLetterMI_nonneg P_W P_Q Q x_rule

end Papers.arxiv_2602_07235
