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

public import Papers.arxiv_2601_11844.ConverseCombinatorics
public import Papers.arxiv_2601_11844.ConverseNoiseAlign
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Probability.Independence.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Sequential Fano Inequality and Measure/KL Primitives for Section V Converse

Information-theoretic building blocks for the Section V non-cooperative sub-IVA converse in
`arXiv:2601.11844v1`:

1. **Sequential Fano mutual-information inequality**
   (`sum_shannonEntropyReal_le_mutualInfoRV_add_fano`): chains Fano's $q$-ary inequality inductively
   across arbitrary finite sequences of independent discrete messages decoded sequentially from a
   shared channel output and prior observations.
2. **Product measure splits & AWGN KL bounds**: uniform discrete message entropy, message/noise
   tripartite measure-preserving decompositions (`msg_triple_split`, `noise_split`),
   auxiliary-noise dropping, conditional mutual-information measurability, and finite-alphabet
   AWGN KL divergence bounds (`mutualInfoRV_awgn_kl_bound`).

## Main declarations

- `sum_shannonEntropyReal_le_mutualInfoRV_add_fano`
- `integrable_channelFading_norm_sq_txSignal`, `norm_sum_sq_le_card_mul_sum_norm_sq`
- `msg_triple_split`, `shannonEntropyReal_pi_uniform_fin`, `noise_split`
- `mutualInfoRV_drop_snd_noise`, `measurable_mutualInfoRV_comp`, `mutualInfoRV_awgn_kl_bound`

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section V, Lemma 2 (Eq. (41), `isit2026_ver7.tex:833–919`): sequential Fano and AWGN KL
  primitives.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix ComplexOrder

/-! ### 1. Sequential Fano Inequality for Independent Finite Messages -/

private lemma shannonEntropyReal_le_card_sub_one_fano {Ω X Y : Type*}
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X} {V : Ω → Y} (hU : Measurable U) (hV : Measurable V)
    (hmi_fin : mutualInfoRV U V P ≠ ∞)
    (gHat : Y → X) (hg : Measurable gHat) :
    shannonEntropyRVReal U P ≤
      (mutualInfoRV U V P).toReal + Real.log 2 +
        P.real {ω | gHat (V ω) ≠ U ω} * Real.log (Fintype.card X : ℝ) := by
  by_cases hcard : 2 ≤ Fintype.card X
  · have hmi := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P) hU.aemeasurable
      (hg.comp hV).aemeasurable
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P) hcard
      hU.aemeasurable (hg.comp hV).aemeasurable (measurable_id (α := X))
    have hdp_le : mutualInfoRV U (gHat ∘ V) P ≤ mutualInfoRV U V P := by
      change mutualInfoRV (id ∘ U) (gHat ∘ V) P ≤ mutualInfoRV U V P
      exact mutualInfoRV_comp_le hU.aemeasurable hV.aemeasurable measurable_id hg
    have hdp_real : (mutualInfoRV U (gHat ∘ V) P).toReal ≤ (mutualInfoRV U V P).toReal :=
      ENNReal.toReal_mono hmi_fin hdp_le
    have hlog : Real.log ((Fintype.card X : ℝ) - 1) ≤ Real.log (Fintype.card X : ℝ) := by
      apply Real.log_le_log
      · have : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hcard
        linarith
      · linarith
    have herr_nn : 0 ≤ P.real {ω | gHat (V ω) ≠ U ω} := measureReal_nonneg
    have hmul : P.real {ω | gHat (V ω) ≠ U ω} * Real.log ((Fintype.card X : ℝ) - 1) ≤
        P.real {ω | gHat (V ω) ≠ U ω} * Real.log (Fintype.card X : ℝ) :=
      mul_le_mul_of_nonneg_left hlog herr_nn
    simp only [Function.comp_apply, id_eq] at hfano hmi hdp_real
    linarith
  · have hle1 : Fintype.card X ≤ 1 := by omega
    have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hle1
    by_cases hneΩ : Nonempty Ω
    · obtain ⟨ω₀⟩ := hneΩ
      have hconst : U = fun _ ↦ U ω₀ := funext fun ω ↦ Subsingleton.elim _ _
      have hH0 : shannonEntropyRVReal U P = 0 := by rw [hconst, shannonEntropyRVReal_const]
      have hcard1 : (1 : ℝ) ≤ Fintype.card X := by
        have hneX : Nonempty X := ⟨U ω₀⟩
        exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := X))
      have hlog_nn : 0 ≤ Real.log (Fintype.card X : ℝ) := Real.log_nonneg hcard1
      have hmi_nn : 0 ≤ (mutualInfoRV U V P).toReal := ENNReal.toReal_nonneg
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have herr_nn : 0 ≤ P.real {ω | gHat (V ω) ≠ U ω} := measureReal_nonneg
      rw [hH0]
      nlinarith
    · exfalso
      have hemp : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hneΩ)
      have h1 : P Set.univ = 1 := measure_univ
      rw [hemp, measure_empty] at h1
      exact zero_ne_one h1

private lemma klDiv_le_of_smul_le {β : Type*} [MeasurableSpace β]
    (P R : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {c : ℝ≥0} (hc : 0 < c) (hle : (c : ℝ≥0∞) • P ≤ R) :
    klDiv P R ≤ ENNReal.ofReal (-Real.log (c : ℝ)) := by
  have hc_ne0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have h_ac : P ≪ R := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hRs ↦ ?_
    have hmul : (c : ℝ≥0∞) * P s = 0 := by
      have h := hle s
      rw [smul_apply, smul_eq_mul, hRs] at h
      exact le_antisymm h zero_le
    exact (mul_eq_zero.mp hmul).resolve_left hc_ne0
  have h_rn_le : P.rnDeriv R ≤ᵐ[R] fun _ ↦ (c : ℝ≥0∞)⁻¹ := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv P R) ?_
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv h_ac, setLIntegral_const]
    have hs_le : (c : ℝ≥0∞) * P s ≤ R s := by
      simpa [smul_apply, smul_eq_mul] using hle s
    calc P s = (c : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) * P s) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 ENNReal.coe_ne_top, one_mul]
      _ ≤ (c : ℝ≥0∞)⁻¹ * R s := mul_le_mul_of_nonneg_left hs_le zero_le
  have hc_le_one : (c : ℝ) ≤ 1 := by
    have h1 : (c : ℝ≥0∞) ≤ 1 := by simpa [smul_apply, smul_eq_mul] using hle Set.univ
    exact NNReal.coe_le_one.mpr (ENNReal.coe_le_one_iff.mp h1)
  have hlog_nn : 0 ≤ -Real.log (c : ℝ) := neg_nonneg.mpr (Real.log_nonpos hc.le hc_le_one)
  have hkl_lt : klDiv P R < ⊤ := by
    rw [klDiv_eq_lintegral_klFun_of_ac h_ac]
    have h_ae : ∀ᵐ x ∂R,
        ENNReal.ofReal (klFun (P.rnDeriv R x).toReal) ≤
          ENNReal.ofReal (1 + (c : ℝ)⁻¹ * (-Real.log (c : ℝ))) := by
      filter_upwards [h_rn_le] with x hx
      refine ENNReal.ofReal_le_ofReal ?_
      have h_u_le : (P.rnDeriv R x).toReal ≤ (c : ℝ)⁻¹ := by
        have h := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hc_ne0) hx
        simpa [ENNReal.toReal_inv] using h
      have h_u_nn : 0 ≤ (P.rnDeriv R x).toReal := ENNReal.toReal_nonneg
      by_cases hu1 : (P.rnDeriv R x).toReal ≤ 1
      · have hml : (P.rnDeriv R x).toReal * Real.log (P.rnDeriv R x).toReal ≤ 0 := by
          by_cases hu0 : (P.rnDeriv R x).toReal = 0
          · simp [hu0]
          · exact mul_nonpos_of_nonneg_of_nonpos h_u_nn (Real.log_nonpos h_u_nn hu1)
        rw [klFun_apply]
        linarith [mul_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg c)) hlog_nn]
      · have hu_gt : 1 < (P.rnDeriv R x).toReal := lt_of_not_ge hu1
        have hlog_le : Real.log (P.rnDeriv R x).toReal ≤ -Real.log (c : ℝ) := by
          rw [← Real.log_inv]
          exact Real.log_le_log (by positivity) h_u_le
        have hml : (P.rnDeriv R x).toReal * Real.log (P.rnDeriv R x).toReal ≤
            (c : ℝ)⁻¹ * (-Real.log (c : ℝ)) :=
          mul_le_mul h_u_le hlog_le (Real.log_nonneg hu_gt.le) (inv_nonneg.mpr hc.le)
        rw [klFun_apply]
        linarith
    calc ∫⁻ x, ENNReal.ofReal (klFun (P.rnDeriv R x).toReal) ∂R
        ≤ ∫⁻ _x, ENNReal.ofReal (1 + (c : ℝ)⁻¹ * (-Real.log (c : ℝ))) ∂R :=
          lintegral_mono_ae h_ae
      _ = ENNReal.ofReal (1 + (c : ℝ)⁻¹ * (-Real.log (c : ℝ))) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have h_int : Integrable (llr P R) P := (klDiv_ne_top_iff.mp hkl_lt.ne).2
  rw [klDiv_of_ac_of_integrable h_ac h_int]
  simp_rw [probReal_univ, add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  have h_llr_ae : ∀ᵐ x ∂P, llr P R x ≤ -Real.log (c : ℝ) := by
    filter_upwards [h_ac.ae_le h_rn_le, Measure.rnDeriv_pos h_ac] with x hx_le hx_pos
    have hx_top : P.rnDeriv R x ≠ ∞ := (hx_le.trans_lt (ENNReal.inv_ne_top.mpr hc_ne0).lt_top).ne
    have hu_pos : 0 < (P.rnDeriv R x).toReal := ENNReal.toReal_pos hx_pos.ne' hx_top
    have hu_le : (P.rnDeriv R x).toReal ≤ (c : ℝ)⁻¹ := by
      have h := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hc_ne0) hx_le
      simpa [ENNReal.toReal_inv] using h
    rw [llr_def, ← Real.log_inv]
    exact Real.log_le_log hu_pos hu_le
  calc ∫ x, llr P R x ∂P
      ≤ ∫ _x, (-Real.log (c : ℝ)) ∂P := integral_mono_ae h_int (integrable_const _) h_llr_ae
    _ = -Real.log (c : ℝ) := by simp

private lemma mutualInfo_compProd_le_ofReal_shannonEntropyReal {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    mutualInfo (μ ⊗ₘ κ) ≤ ENNReal.ofReal (shannonEntropyReal μ) := by
  rw [mutualInfo_compProd_eq_lintegral_klDiv, lintegral_fintype, shannonEntropyReal_def]
  simp_rw [mul_comm _ (μ _)]
  have hterm : ∀ x : α,
      μ {x} * klDiv (κ x) (κ ∘ₘ μ) ≤ ENNReal.ofReal (Real.negMulLog (μ.real {x})) := by
    intro x
    by_cases hx0 : μ {x} = 0
    · simp [hx0, Measure.real]
    · have hfin : μ {x} ≠ ∞ := measure_ne_top μ {x}
      have hx_pos : 0 < μ.real {x} := ENNReal.toReal_pos hx0 hfin
      let c : ℝ≥0 := Real.toNNReal (μ.real {x})
      have hc_coe : (c : ℝ) = μ.real {x} := Real.coe_toNNReal _ measureReal_nonneg
      have hc_pos : 0 < c := Real.toNNReal_pos.mpr hx_pos
      have hc_eq : (c : ℝ≥0∞) = μ {x} := by
        change ENNReal.ofReal (μ.real {x}) = μ {x}
        exact ENNReal.ofReal_toReal hfin
      have hle : (c : ℝ≥0∞) • κ x ≤ κ ∘ₘ μ := by
        intro s
        rw [smul_apply, smul_eq_mul, hc_eq]
        have hs : MeasurableSet (toMeasurable (κ ∘ₘ μ) s) := measurableSet_toMeasurable _ _
        calc μ {x} * κ x s
            ≤ μ {x} * κ x (toMeasurable (κ ∘ₘ μ) s) :=
              mul_le_mul_of_nonneg_left (measure_mono (subset_toMeasurable _ _)) zero_le
          _ ≤ ∑ y : α, μ {y} * κ y (toMeasurable (κ ∘ₘ μ) s) :=
              Finset.single_le_sum (f := fun y ↦ μ {y} * κ y (toMeasurable (κ ∘ₘ μ) s))
                (fun _ _ ↦ zero_le) (Finset.mem_univ x)
          _ = ∑ y : α, κ y (toMeasurable (κ ∘ₘ μ) s) * μ {y} := by
              refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
          _ = ∫⁻ y, κ y (toMeasurable (κ ∘ₘ μ) s) ∂μ := (lintegral_fintype _).symm
          _ = (κ ∘ₘ μ) (toMeasurable (κ ∘ₘ μ) s) := (Measure.bind_apply hs κ.aemeasurable).symm
          _ = (κ ∘ₘ μ) s := measure_toMeasurable s
      have hkl := klDiv_le_of_smul_le (κ x) (κ ∘ₘ μ) hc_pos hle
      rw [hc_coe] at hkl
      calc μ {x} * klDiv (κ x) (κ ∘ₘ μ)
          ≤ ENNReal.ofReal (μ.real {x}) * ENNReal.ofReal (-Real.log (μ.real {x})) := by
            rw [← ENNReal.ofReal_toReal hfin]
            exact mul_le_mul_of_nonneg_left hkl zero_le
        _ = ENNReal.ofReal (μ.real {x} * (-Real.log (μ.real {x}))) :=
            (ENNReal.ofReal_mul measureReal_nonneg).symm
        _ = ENNReal.ofReal (Real.negMulLog (μ.real {x})) :=
            congrArg ENNReal.ofReal (by rw [Real.negMulLog]; ring)
  calc ∑ x : α, μ {x} * klDiv (κ x) (κ ∘ₘ μ)
      ≤ ∑ x : α, ENNReal.ofReal (Real.negMulLog (μ.real {x})) :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = ENNReal.ofReal (∑ x : α, Real.negMulLog (μ.real {x})) := by
        refine (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ ?_).symm
        exact Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one)

lemma mutualInfoRV_prod_fst_le_ofReal_shannonEntropyReal {α γ β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace γ] [MeasurableSpace β]
    (P_X : Measure α) (P_Z : Measure γ) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z]
    {g : α → γ → β} (hg : Measurable (Function.uncurry g)) :
    mutualInfoRV Prod.fst (fun ω : α × γ ↦ g ω.1 ω.2) (P_X.prod P_Z) ≤
      ENNReal.ofReal (shannonEntropyReal P_X) := by
  let _ : Countable α := Finite.to_countable
  let _ : MeasurableSpace.CountableOrCountablyGenerated α β := inferInstance
  rw [mutualInfoRV_prod_eq_mutualInfo_compProd P_X P_Z hg]
  exact mutualInfo_compProd_le_ofReal_shannonEntropyReal P_X _

theorem sum_shannonEntropyReal_le_mutualInfoRV_add_fano :
    ∀ {N : ℕ} {α : Fin N → Type*} [∀ k, Fintype (α k)]
      [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
      {γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β]
      (μ : ∀ k : Fin N, Measure (α k)) [∀ k, IsProbabilityMeasure (μ k)]
      (P_Z : Measure γ) [IsProbabilityMeasure P_Z]
      (Y : (∀ k : Fin N, α k) → γ → β),
      Measurable (Function.uncurry Y) →
      ∀ (gHat : ∀ k : Fin N, (∀ j : Fin N, j < k → α j) → β → α k),
      (∀ (k : Fin N) (prev : ∀ j : Fin N, j < k → α j), Measurable (gHat k prev)) →
      (∑ k : Fin N, shannonEntropyReal (μ k)) ≤
        (mutualInfoRV Prod.fst (fun ω : (∀ k : Fin N, α k) × γ ↦ Y ω.1 ω.2)
          ((Measure.pi μ).prod P_Z)).toReal +
          ((N : ℝ) * Real.log 2 +
            ∑ k : Fin N, ((Measure.pi μ).prod P_Z).real
              {ω | gHat k (fun j _ ↦ ω.1 j) (Y ω.1 ω.2) ≠ ω.1 k} *
              Real.log (Fintype.card (α k) : ℝ)) := by
  intro N
  induction N with
  | zero =>
    intro α _ _ _ γ β _ _ μ _ P_Z _ Y hY gHat hgHat
    simp
  | succ N ih =>
    intro α _ _ _ γ β _ _ μ _ P_Z _ Y hY gHat hgHat
    let α₀ := α 0
    let α' : Fin N → Type _ := fun j ↦ α j.succ
    let μ' : ∀ j : Fin N, Measure (α' j) := fun j ↦ μ j.succ
    let e_pi : (∀ k : Fin (N + 1), α k) ≃ᵐ α₀ × (∀ j : Fin N, α' j) :=
      MeasurableEquiv.piFinSuccAbove α 0
    have hmp_pi : MeasurePreserving e_pi (Measure.pi μ) ((μ 0).prod (Measure.pi μ')) :=
      measurePreserving_piFinSuccAbove μ 0
    have hmp_prod : MeasurePreserving (e_pi.prodCongr (MeasurableEquiv.refl γ))
        ((Measure.pi μ).prod P_Z) (((μ 0).prod (Measure.pi μ')).prod P_Z) :=
      hmp_pi.prod (MeasurePreserving.id P_Z)
    let Y' : α₀ → (∀ j : Fin N, α' j) → γ → β := fun x₀ rest z ↦ Y (e_pi.symm (x₀, rest)) z
    have hY' : Measurable fun p : (α₀ × (∀ j : Fin N, α' j)) × γ ↦ Y' p.1.1 p.1.2 p.2 :=
      hY.comp (e_pi.symm.measurable.prodMap measurable_id)
    have hmi_eq :
        mutualInfoRV Prod.fst (fun ω : (∀ k : Fin (N + 1), α k) × γ ↦ Y ω.1 ω.2)
            ((Measure.pi μ).prod P_Z) =
          mutualInfoRV Prod.fst (fun ω : (α₀ × (∀ j : Fin N, α' j)) × γ ↦ Y' ω.1.1 ω.1.2 ω.2)
            (((μ 0).prod (Measure.pi μ')).prod P_Z) := by
      have hmap : (((μ 0).prod (Measure.pi μ')).prod P_Z).map
            (fun ω ↦ (ω.1, Y' ω.1.1 ω.1.2 ω.2)) =
          (((Measure.pi μ).prod P_Z).map (fun ω ↦ (ω.1, Y ω.1 ω.2))).map
            (e_pi.prodCongr (MeasurableEquiv.refl β)) := by
        rw [← hmp_prod.map_eq,
          Measure.map_map
            (by fun_prop : Measurable fun ω : (α₀ × _) × γ ↦ (ω.1, Y' ω.1.1 ω.1.2 ω.2))
            (e_pi.prodCongr (MeasurableEquiv.refl γ)).measurable,
          Measure.map_map (e_pi.prodCongr (MeasurableEquiv.refl β)).measurable
            (by fun_prop : Measurable fun ω : (∀ k, α k) × γ ↦ (ω.1, Y ω.1 ω.2))]
        congr 1
        ext ω
        · rfl
        · rfl
        · change Y (e_pi.symm (e_pi ω.1)) ω.2 = Y ω.1 ω.2
          rw [e_pi.symm_apply_apply]
      rw [mutualInfoRV_def, mutualInfoRV_def, hmap, mutualInfo_map_prodCongr]
    let _ : Countable α₀ := Finite.to_countable
    let _ : Countable (∀ j : Fin N, α' j) := Finite.to_countable
    let _ : Countable (α₀ × (∀ j : Fin N, α' j)) := Finite.to_countable
    let _ : MeasurableSpace.CountableOrCountablyGenerated α₀ β := inferInstance
    let _ : MeasurableSpace.CountableOrCountablyGenerated (∀ j : Fin N, α' j) β := inferInstance
    let _ : MeasurableSpace.CountableOrCountablyGenerated (α₀ × (∀ j : Fin N, α' j)) β :=
      inferInstance
    have hchain := mutualInfoRV_prod_chain_rule (μ 0) (Measure.pi μ') P_Z hY'
    have hmi_0_le :
        mutualInfoRV Prod.fst (fun ω : α₀ × ((∀ j : Fin N, α' j) × γ) ↦ Y' ω.1 ω.2.1 ω.2.2)
            ((μ 0).prod ((Measure.pi μ').prod P_Z)) ≤
          ENNReal.ofReal (shannonEntropyReal (μ 0)) := by
      have hmg : Measurable (Function.uncurry (fun x₀ (p : (∀ j : Fin N, α' j) × γ) ↦
          Y' x₀ p.1 p.2)) := hY'.comp MeasurableEquiv.prodAssoc.symm.measurable
      exact mutualInfoRV_prod_fst_le_ofReal_shannonEntropyReal (μ 0) ((Measure.pi μ').prod P_Z) hmg
    have hmi_x_le : ∀ x₀ : α₀,
        mutualInfoRV Prod.fst (fun ω : (∀ j : Fin N, α' j) × γ ↦ Y' x₀ ω.1 ω.2)
            ((Measure.pi μ').prod P_Z) ≤
          ENNReal.ofReal (shannonEntropyReal (Measure.pi μ')) := fun x₀ ↦ by
      have hmg : Measurable (Function.uncurry (fun rest z ↦ Y' x₀ rest z)) :=
        hY'.comp (measurable_prodMk_left.prodMap measurable_id)
      exact mutualInfoRV_prod_fst_le_ofReal_shannonEntropyReal (Measure.pi μ') P_Z hmg
    have hmi_0_ne :
        mutualInfoRV Prod.fst (fun ω : α₀ × ((∀ j : Fin N, α' j) × γ) ↦ Y' ω.1 ω.2.1 ω.2.2)
            ((μ 0).prod ((Measure.pi μ').prod P_Z)) ≠ ∞ :=
      (hmi_0_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hmi_x_ne : ∀ x₀ : α₀,
        mutualInfoRV Prod.fst (fun ω : (∀ j : Fin N, α' j) × γ ↦ Y' x₀ ω.1 ω.2)
            ((Measure.pi μ').prod P_Z) ≠ ∞ := fun x₀ ↦
      ((hmi_x_le x₀).trans_lt ENNReal.ofReal_lt_top).ne
    have hl_fin : (∫⁻ x₀ : α₀, mutualInfoRV Prod.fst
          (fun ω : (∀ j : Fin N, α' j) × γ ↦ Y' x₀ ω.1 ω.2)
          ((Measure.pi μ').prod P_Z) ∂(μ 0)) ≠ ∞ := by
      have hle : (∫⁻ x₀ : α₀, mutualInfoRV Prod.fst
            (fun ω : (∀ j : Fin N, α' j) × γ ↦ Y' x₀ ω.1 ω.2)
            ((Measure.pi μ').prod P_Z) ∂(μ 0)) ≤
          ENNReal.ofReal (shannonEntropyReal (Measure.pi μ')) := by
        calc _ ≤ ∫⁻ _x₀ : α₀, ENNReal.ofReal (shannonEntropyReal (Measure.pi μ')) ∂(μ 0) :=
              lintegral_mono hmi_x_le
          _ = _ := by rw [lintegral_const, measure_univ, mul_one]
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hchain_real :
        (mutualInfoRV Prod.fst (fun ω : (∀ k : Fin (N + 1), α k) × γ ↦ Y ω.1 ω.2)
            ((Measure.pi μ).prod P_Z)).toReal =
          (mutualInfoRV Prod.fst
            (fun ω : α₀ × ((∀ j : Fin N, α' j) × γ) ↦ Y' ω.1 ω.2.1 ω.2.2)
            ((μ 0).prod ((Measure.pi μ').prod P_Z))).toReal +
            ∑ x₀ : α₀, (μ 0).real {x₀} * (mutualInfoRV Prod.fst
              (fun ω : (∀ j : Fin N, α' j) × γ ↦ Y' x₀ ω.1 ω.2)
              ((Measure.pi μ').prod P_Z)).toReal := by
      rw [hmi_eq, hchain, ENNReal.toReal_add hmi_0_ne hl_fin]
      congr 1
      rw [lintegral_fintype, ENNReal.toReal_sum fun x₀ _ ↦
        ENNReal.mul_ne_top (hmi_x_ne x₀) (measure_ne_top (μ 0) {x₀})]
      refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
      rw [ENNReal.toReal_mul, mul_comm, Measure.real]
    have hE_meas : ∀ (k : Fin (N + 1)),
        MeasurableSet {ω : (∀ i : Fin (N + 1), α i) × γ |
          gHat k (fun j _ ↦ ω.1 j) (Y ω.1 ω.2) ≠ ω.1 k} := fun k ↦ by
      let S_prev := ∀ j : Fin (N + 1), j < k → α j
      have heq :
          {ω : (∀ i : Fin (N + 1), α i) × γ |
              gHat k (fun j _ ↦ ω.1 j) (Y ω.1 ω.2) ≠ ω.1 k} =
            ⋃ s : S_prev,
              (⋂ j : Fin (N + 1), ⋂ hj : j < k, {ω | ω.1 j = s j hj}) ∩
                {ω | gHat k s (Y ω.1 ω.2) ≠ ω.1 k} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · intro h
          refine ⟨fun j _ ↦ ω.1 j, ⟨fun _ _ ↦ rfl, h⟩⟩
        · rintro ⟨s, hs, hne⟩
          have hsub : (fun (j : Fin (N + 1)) (_ : j < k) ↦ ω.1 j) = s :=
            funext fun j ↦ funext fun hj ↦ hs j hj
          rwa [hsub]
      rw [heq]
      let _ : Countable S_prev := Finite.to_countable
      refine MeasurableSet.iUnion fun s ↦ MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
        exact measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst) measurable_const
      · exact (measurableSet_eq_fun ((hgHat k s).comp hY)
          ((measurable_pi_apply k).comp measurable_fst)).compl
    have h0_fano :
        shannonEntropyReal (μ 0) ≤
          (mutualInfoRV Prod.fst
            (fun ω : α₀ × ((∀ j : Fin N, α' j) × γ) ↦ Y' ω.1 ω.2.1 ω.2.2)
            ((μ 0).prod ((Measure.pi μ').prod P_Z))).toReal +
            Real.log 2 +
            ((Measure.pi μ).prod P_Z).real
              {ω | gHat 0 (fun j _ ↦ ω.1 j) (Y ω.1 ω.2) ≠ ω.1 0} *
              Real.log (Fintype.card α₀ : ℝ) := by
      let P0 : Measure (α₀ × ((∀ j : Fin N, α' j) × γ)) := (μ 0).prod ((Measure.pi μ').prod P_Z)
      let gHat0 : β → α₀ := fun b ↦ gHat 0 (fun j hj ↦ absurd hj (Fin.not_lt_zero j)) b
      have hgHat0 : Measurable gHat0 := hgHat 0 _
      have hU_law : P0.map Prod.fst = μ 0 := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      have hV_meas : Measurable (fun ω : α₀ × ((∀ j : Fin N, α' j) × γ) ↦ Y' ω.1 ω.2.1 ω.2.2) :=
        hY'.comp MeasurableEquiv.prodAssoc.symm.measurable
      have hfano0 := shannonEntropyReal_le_card_sub_one_fano (P := P0) measurable_fst hV_meas
        hmi_0_ne gHat0 hgHat0
      rw [shannonEntropyRVReal_def, hU_law] at hfano0
      let φ : α₀ × ((∀ j : Fin N, α' j) × γ) ≃ᵐ (∀ k : Fin (N + 1), α k) × γ :=
        MeasurableEquiv.prodAssoc.symm.trans (e_pi.prodCongr (MeasurableEquiv.refl γ)).symm
      have hmp0 : MeasurePreserving φ P0 ((Measure.pi μ).prod P_Z) :=
        hmp_prod.symm.comp (measurePreserving_prodAssoc (μ 0) (Measure.pi μ') P_Z).symm
      let E0 : Set ((∀ k : Fin (N + 1), α k) × γ) :=
        {ω | gHat 0 (fun j _ ↦ ω.1 j) (Y ω.1 ω.2) ≠ ω.1 0}
      have herr_eq :
          P0.real {ω | gHat0 (Y' ω.1 ω.2.1 ω.2.2) ≠ ω.1} =
            ((Measure.pi μ).prod P_Z).real E0 := by
        have hpre : φ ⁻¹' E0 = {ω | gHat0 (Y' ω.1 ω.2.1 ω.2.2) ≠ ω.1} := by
          ext ω
          have hφ1 : (φ ω).1 = e_pi.symm (ω.1, ω.2.1) := rfl
          have hφ2 : (φ ω).2 = ω.2.2 := rfl
          have hsub : (fun (j : Fin (N + 1)) (hj : j < 0) ↦ (φ ω).1 j) =
              fun j hj ↦ absurd hj (Fin.not_lt_zero j) := by
            funext j hj
            exact absurd hj (Fin.not_lt_zero j)
          have h0 : (φ ω).1 0 = ω.1 := by
            rw [hφ1]
            exact Fin.insertNth_apply_same (α := α) 0 ω.1 ω.2.1
          change gHat 0 (fun j _ ↦ (φ ω).1 j) (Y (φ ω).1 (φ ω).2) ≠ (φ ω).1 0 ↔
            gHat0 (Y' ω.1 ω.2.1 ω.2.2) ≠ ω.1
          rw [hsub, h0, hφ1, hφ2]
        rw [← hpre, Measure.real, Measure.real,
          hmp0.measure_preimage (hE_meas 0).nullMeasurableSet]
      rwa [herr_eq] at hfano0
    let gPrev : ∀ (j : Fin N), α₀ → (∀ l : Fin N, l < j → α' l) →
        ∀ i : Fin (N + 1), i < j.succ → α i :=
      fun j x₀ prev i hi ↦
        Fin.cases (motive := fun x ↦ x < j.succ → α x) (fun _ ↦ x₀)
          (fun l hl ↦ prev l (Fin.succ_lt_succ_iff.mp hl)) i hi
    let gHat_x₀ : ∀ (x₀ : α₀) (j : Fin N), (∀ l : Fin N, l < j → α' l) → β → α' j :=
      fun x₀ j prev b ↦ gHat j.succ (gPrev j x₀ prev) b
    have hgHat_x₀ : ∀ (x₀ : α₀) (j : Fin N) (prev : ∀ l : Fin N, l < j → α' l),
        Measurable (gHat_x₀ x₀ j prev) := fun x₀ j prev ↦ hgHat j.succ _
    have hstep_ih : ∀ x₀ : α₀,
        ∑ j : Fin N, shannonEntropyReal (μ' j) ≤
          (mutualInfoRV Prod.fst (fun ω : (∀ j : Fin N, α' j) × γ ↦ Y' x₀ ω.1 ω.2)
            ((Measure.pi μ').prod P_Z)).toReal +
          ((N : ℝ) * Real.log 2 +
            ∑ j : Fin N, ((Measure.pi μ').prod P_Z).real
              {ω | gHat j.succ (fun i _ ↦ (e_pi.symm (x₀, ω.1)) i)
                (Y' x₀ ω.1 ω.2) ≠ ω.1 j} *
              Real.log (Fintype.card (α' j) : ℝ)) := fun x₀ ↦ by
      have hYx₀ : Measurable (Function.uncurry (fun rest z ↦ Y' x₀ rest z)) :=
        hY'.comp (measurable_prodMk_left.prodMap measurable_id)
      have hres := ih μ' P_Z (Y' x₀) hYx₀ (gHat_x₀ x₀) (hgHat_x₀ x₀)
      refine hres.trans_eq ?_
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      ext ω
      have harg : gPrev j x₀ (fun l _ ↦ ω.1 l) =
          (fun i (_ : i < j.succ) ↦ (e_pi.symm (x₀, ω.1)) i) := by
        funext i hi
        refine Fin.cases (motive := fun x ↦ ∀ (hx : x < j.succ),
          gPrev j x₀ (fun l _ ↦ ω.1 l) x hx = (e_pi.symm (x₀, ω.1)) x)
          (fun _ ↦ (Fin.insertNth_apply_same (α := α) 0 x₀ ω.1).symm)
          (fun l _ ↦ (Fin.insertNth_apply_succAbove (α := α) 0 x₀ ω.1 l).symm) i hi
      simp only [Set.mem_ofPred_eq, gHat_x₀, harg]
    have hcond_err : ∀ j : Fin N,
        ∑ x₀ : α₀, (μ 0).real {x₀} *
          ((Measure.pi μ').prod P_Z).real
            {ω | gHat j.succ (fun i _ ↦ (e_pi.symm (x₀, ω.1)) i)
              (Y' x₀ ω.1 ω.2) ≠ ω.1 j} =
          ((Measure.pi μ).prod P_Z).real
            {ω | gHat j.succ (fun i _ ↦ ω.1 i) (Y ω.1 ω.2) ≠ ω.1 j.succ} := fun j ↦ by
      let E : Set ((∀ k : Fin (N + 1), α k) × γ) :=
        {ω | gHat j.succ (fun i _ ↦ ω.1 i) (Y ω.1 ω.2) ≠ ω.1 j.succ}
      let φ : α₀ × ((∀ l : Fin N, α' l) × γ) ≃ᵐ (∀ k : Fin (N + 1), α k) × γ :=
        MeasurableEquiv.prodAssoc.symm.trans (e_pi.prodCongr (MeasurableEquiv.refl γ)).symm
      have hmp0 : MeasurePreserving φ ((μ 0).prod ((Measure.pi μ').prod P_Z))
          ((Measure.pi μ).prod P_Z) :=
        hmp_prod.symm.comp (measurePreserving_prodAssoc (μ 0) (Measure.pi μ') P_Z).symm
      have hE' : ((Measure.pi μ).prod P_Z).real E =
          ((μ 0).prod ((Measure.pi μ').prod P_Z)).real (φ ⁻¹' E) := by
        rw [Measure.real, Measure.real, hmp0.measure_preimage (hE_meas j.succ).nullMeasurableSet]
      have hmeas_pre : MeasurableSet (φ ⁻¹' E) := (hE_meas j.succ).preimage φ.measurable
      rw [hE', Measure.real, Measure.prod_apply hmeas_pre, lintegral_fintype,
        ENNReal.toReal_sum fun x₀ _ ↦ by
          refine ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top (μ 0) {x₀})]
      refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
      rw [ENNReal.toReal_mul, mul_comm, Measure.real, Measure.real]
      refine congrArg (· * (μ 0).real {x₀}) (congrArg ENNReal.toReal (congrArg _ ?_))
      ext ⟨rest, z⟩
      have hφ1 : (φ (x₀, (rest, z))).1 = e_pi.symm (x₀, rest) := rfl
      have hφ2 : (φ (x₀, (rest, z))).2 = z := rfl
      have hsuc : (e_pi.symm (x₀, rest)) j.succ = rest j :=
        Fin.insertNth_apply_succAbove (α := α) 0 x₀ rest j
      change gHat j.succ (fun i _ ↦ (φ (x₀, (rest, z))).1 i)
          (Y (φ (x₀, (rest, z))).1 (φ (x₀, (rest, z))).2) ≠ (φ (x₀, (rest, z))).1 j.succ ↔
        gHat j.succ (fun i _ ↦ (e_pi.symm (x₀, rest)) i) (Y' x₀ rest z) ≠ rest j
      rw [hφ1, hφ2, hsuc]
    have hsum_step :
        ∑ j : Fin N, shannonEntropyReal (μ' j) ≤
          (∑ x₀ : α₀, (μ 0).real {x₀} *
            (mutualInfoRV Prod.fst (fun ω : (∀ j : Fin N, α' j) × γ ↦ Y' x₀ ω.1 ω.2)
              ((Measure.pi μ').prod P_Z)).toReal) +
          ((N : ℝ) * Real.log 2 +
            ∑ j : Fin N, ((Measure.pi μ).prod P_Z).real
              {ω | gHat j.succ (fun i _ ↦ ω.1 i) (Y ω.1 ω.2) ≠ ω.1 j.succ} *
              Real.log (Fintype.card (α' j) : ℝ)) := by
      have havg :
          ∑ x₀ : α₀, (μ 0).real {x₀} * ∑ j : Fin N, shannonEntropyReal (μ' j) ≤
            ∑ x₀ : α₀, (μ 0).real {x₀} *
              ((mutualInfoRV Prod.fst (fun ω : (∀ j : Fin N, α' j) × γ ↦ Y' x₀ ω.1 ω.2)
                ((Measure.pi μ').prod P_Z)).toReal +
              ((N : ℝ) * Real.log 2 +
                ∑ j : Fin N, ((Measure.pi μ').prod P_Z).real
                  {ω | gHat j.succ (fun i _ ↦ (e_pi.symm (x₀, ω.1)) i)
                    (Y' x₀ ω.1 ω.2) ≠ ω.1 j} *
                  Real.log (Fintype.card (α' j) : ℝ))) :=
        Finset.sum_le_sum fun x₀ _ ↦ mul_le_mul_of_nonneg_left (hstep_ih x₀) measureReal_nonneg
      have hprob1 : ∑ x₀ : α₀, (μ 0).real {x₀} = 1 := by
        rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
      have hlhs : ∑ x₀ : α₀, (μ 0).real {x₀} * ∑ j : Fin N, shannonEntropyReal (μ' j) =
          ∑ j : Fin N, shannonEntropyReal (μ' j) := by
        rw [← Finset.sum_mul, hprob1, one_mul]
      have hrhs :
          ∑ x₀ : α₀, (μ 0).real {x₀} *
              ((mutualInfoRV Prod.fst (fun ω : (∀ j : Fin N, α' j) × γ ↦ Y' x₀ ω.1 ω.2)
                ((Measure.pi μ').prod P_Z)).toReal +
              ((N : ℝ) * Real.log 2 +
                ∑ j : Fin N, ((Measure.pi μ').prod P_Z).real
                  {ω | gHat j.succ (fun i _ ↦ (e_pi.symm (x₀, ω.1)) i)
                    (Y' x₀ ω.1 ω.2) ≠ ω.1 j} *
                  Real.log (Fintype.card (α' j) : ℝ))) =
            (∑ x₀ : α₀, (μ 0).real {x₀} *
              (mutualInfoRV Prod.fst (fun ω : (∀ j : Fin N, α' j) × γ ↦ Y' x₀ ω.1 ω.2)
                ((Measure.pi μ').prod P_Z)).toReal) +
            ((N : ℝ) * Real.log 2 +
              ∑ j : Fin N, ((Measure.pi μ).prod P_Z).real
                {ω | gHat j.succ (fun i _ ↦ ω.1 i) (Y ω.1 ω.2) ≠ ω.1 j.succ} *
                Real.log (Fintype.card (α' j) : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hprob1, one_mul, Finset.mul_sum]
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, hcond_err j]
      rw [hlhs, hrhs] at havg
      exact havg
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    change shannonEntropyReal (μ 0) + ∑ i : Fin N, shannonEntropyReal (μ' i) ≤ _
    have hlog2 : ((N + 1 : ℕ) : ℝ) * Real.log 2 = Real.log 2 + (N : ℝ) * Real.log 2 := by
      push_cast
      ring
    rw [hlog2]
    linarith [hchain_real, h0_fano, hsum_step]

/-! ### 2. Single-Block Subsystem Converse Bound -/

private lemma shannonEntropyReal_uniform_fin {L : ℕ} (hL : 1 ≤ L) :
    shannonEntropyReal (@PMF.uniformFintype (Fin L) inferInstance ⟨⟨0, hL⟩⟩).toMeasure =
      Real.log (L : ℝ) := by
  let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
    Fintype.card_fin]

lemma integrable_channelFading_norm_sq_txSignal {K r n : ℕ}
    {L : SubIvaIdx K r → ℕ} (hL : ∀ a, 1 ≤ L a) (code : NonCoopSubIvaCode K r n L)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : ℝ}
    (hP : code.SatisfiesPower hL μ P) (t : Fin K) (s : Fin n) :
    let P_msg := subIvaMsgMeasure L hL
    let P_H := channelFadingMeasure K n μ
    Integrable (fun p : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n ↦
        ‖code.enc t (fun a ↦ p.1 a.1) p.2 s‖ ^ 2) (P_msg.prod P_H) ∧
      ∫ p : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n,
          ‖code.enc t (fun a ↦ p.1 a.1) p.2 s‖ ^ 2 ∂(P_msg.prod P_H) =
        ∫ ω, ‖code.txSignal ω t s‖ ^ 2 ∂nonCoopSampleMeasure n L hL μ := by
  intro P_msg P_H
  let _ : IsProbabilityMeasure P_msg := isProbabilityMeasure_subIvaMsgMeasure L hL
  let _ : IsProbabilityMeasure P_H := isProbabilityMeasure_channelFadingMeasure K n
  have hint_full : Integrable (fun ω : (∀ a, Fin (L a)) × ChannelRealization K n ×
        (Fin n → Fin K → ℂ) ↦ ‖code.enc t (fun a ↦ ω.1 a.1) ω.2.1 s‖ ^ 2)
      (P_msg.prod (P_H.prod (channelNoiseMeasure K n))) := by
    have h := (code.satisfiesPower_iff hL μ P).mp hP |>.2.1 t s
    rw [nonCoopSampleMeasure_def] at h
    simpa [NonCoopSubIvaCode.txSignal_apply] using h
  have hmeas_p : Measurable (fun p : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n ↦
      ‖code.enc t (fun a ↦ p.1 a.1) p.2 s‖ ^ 2) := by
    have h1 : Measurable (fun p : (∀ a : Subtype fun a : SubIvaIdx K r ↦ a.1.2.1 = t, Fin (L a.1)) ×
          ChannelRealization K n ↦ code.enc t p.1 p.2 s) :=
      measurable_from_prod_countable_right fun own ↦
        (measurable_pi_apply s).comp (code.measurable_enc t own)
    have h2 : Measurable (fun p : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n ↦
        ((fun (a : {a : SubIvaIdx K r // a.1.2.1 = t}) ↦ p.1 a.1), p.2)) :=
      (measurable_pi_iff.mpr fun (a : {a : SubIvaIdx K r // a.1.2.1 = t}) ↦
        (measurable_pi_apply a.1).comp measurable_fst).prodMk measurable_snd
    exact (h1.comp h2).norm.pow_const 2
  let φ : ((∀ a, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) →
      ((∀ a, Fin (L a)) × ChannelRealization K n) := fun ω ↦ (ω.1, ω.2.1)
  have hmp : MeasurePreserving φ (P_msg.prod (P_H.prod (channelNoiseMeasure K n)))
      (P_msg.prod P_H) :=
    (MeasurePreserving.id P_msg).prod measurePreserving_fst
  have hint_map : Integrable (fun p : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n ↦
      ‖code.enc t (fun a ↦ p.1 a.1) p.2 s‖ ^ 2) (P_msg.prod P_H) := by
    rw [← hmp.map_eq,
      integrable_map_measure hmeas_p.aestronglyMeasurable hmp.measurable.aemeasurable]
    exact hint_full
  refine ⟨hint_map, ?_⟩
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_p.aestronglyMeasurable,
    nonCoopSampleMeasure_def]
  simp_rw [NonCoopSubIvaCode.txSignal_apply]
  rfl

private lemma mutualInfoRV_awgn_le_log {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    {n : ℕ} (f : α → Fin n → ℂ) (hf : Measurable f)
    {V : ℝ} (hV : 0 ≤ V)
    (hint : ∀ s : Fin n, Integrable (fun x ↦ ‖f x s‖ ^ 2) P_X)
    (hpow : (∑ s : Fin n, ∫ x, ‖f x s‖ ^ 2 ∂P_X) ≤ (n : ℝ) * V) :
    let P_Z : Measure (Fin n → ℂ) := Measure.pi fun _ : Fin n ↦ stdComplexGaussian
    (mutualInfoRV Prod.fst (fun ω : α × (Fin n → ℂ) ↦ fun s ↦ f ω.1 s + ω.2 s)
      (P_X.prod P_Z)).toReal ≤ (n : ℝ) * Real.log (1 + V) := by
  intro P_Z
  let _ : IsProbabilityMeasure stdComplexGaussian := instIsProbabilityMeasureStdComplexGaussian
  let _ : IsProbabilityMeasure P_Z := inferInstance
  let Y : α → (Fin n → ℂ) → Fin n → ℂ := fun x z s ↦ f x s + z s
  have hY : Measurable (Function.uncurry Y) :=
    Measurable.of_eval fun s ↦
      ((measurable_pi_apply s).comp (hf.comp measurable_fst)).add
        ((measurable_pi_apply s).comp measurable_snd)
  let κ : Kernel α (Fin n → ℂ) :=
    (Kernel.deterministic (Function.uncurry Y) hY) ∘ₖ (Kernel.id ×ₖ Kernel.const α P_Z)
  let Q : Measure (Fin n → ℂ) :=
    properComplexGaussianMeasure 0 (((1 + V : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_properComplexGaussianMeasure _ _
  have hκ_apply : ∀ x : α,
      κ x = properComplexGaussianMeasure (f x) (1 : Matrix (Fin n) (Fin n) ℂ) := fun x ↦ by
    have hmap : κ x = P_Z.map (fun z s ↦ f x s + z s) := by
      ext s hs
      dsimp only [κ]
      rw [Kernel.comp_apply' _ _ _ hs]
      simp_rw [Kernel.deterministic_apply' hY _ hs]
      change ∫⁻ y : α × (Fin n → ℂ), (Function.uncurry Y ⁻¹' s).indicator 1 y
          ∂(Kernel.id ×ₖ Kernel.const α P_Z) x = _
      rw [lintegral_indicator_one (hY hs), Kernel.id_prod_apply' _ _ (hY hs), Kernel.const_apply]
      exact (Measure.map_apply (hY.comp measurable_prodMk_left) hs).symm
    have hPZ : P_Z = properComplexGaussianMeasure (0 : Fin n → ℂ) 1 :=
      (properComplexGaussianMeasure_one_eq_pi (ι := Fin n)).symm
    rw [hmap, hPZ]
    have haff := map_affine_properComplexGaussianMeasure (0 : Fin n → ℂ)
      (Matrix.PosDef.one.posSemidef : (1 : Matrix (Fin n) (Fin n) ℂ).PosSemidef)
      (1 : Matrix (Fin n) (Fin n) ℂ) (f x)
    simp only [Matrix.one_mulVec, Matrix.mulVec_zero, zero_add,
      Matrix.conjTranspose_one, Matrix.mul_one] at haff
    convert haff using 2
    ext z s
    rw [add_comm]
    rfl
  have hbound : mutualInfoRV Prod.fst (fun ω : α × (Fin n → ℂ) ↦ Y ω.1 ω.2) (P_X.prod P_Z) ≤
      ∫⁻ x : α, ENNReal.ofReal ((n : ℝ) * Real.log (1 + V) - (n : ℝ) +
        ((n : ℝ) + ∑ s : Fin n, ‖f x s‖ ^ 2) / (1 + V)) ∂P_X := by
    rw [mutualInfoRV_prod_eq_mutualInfo_compProd P_X P_Z hY]
    refine (mutualInfo_compProd_le_lintegral_klDiv P_X κ Q).trans_eq ?_
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hκ_apply x, klDiv_properComplexGaussian_one_diag n (f x) hV]
  have hc_pos : 0 < 1 + V := by linarith
  let g : α → ℝ := fun x ↦ (n : ℝ) * Real.log (1 + V) - (n : ℝ) +
    ((n : ℝ) + ∑ s : Fin n, ‖f x s‖ ^ 2) / (1 + V)
  have hg_nn : ∀ x : α, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    have hsub : (n : ℝ) * (1 - (1 + V)⁻¹) ≤ (n : ℝ) * Real.log (1 + V) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      have hinv := Real.one_sub_inv_le_log_of_pos hc_pos
      linarith
    have hsum_nn : 0 ≤ (∑ s : Fin n, ‖f x s‖ ^ 2) / (1 + V) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hc_pos.le
    rw [add_div]
    have harith : (n : ℝ) * (1 - (1 + V)⁻¹) = (n : ℝ) - (n : ℝ) / (1 + V) := by
      rw [mul_sub, mul_one, ← div_eq_mul_inv]
    linarith
  have hg_int : Integrable g P_X := by
    have hs_int : Integrable (fun x ↦ ∑ s : Fin n, ‖f x s‖ ^ 2) P_X :=
      integrable_finsetSum Finset.univ fun s _ ↦ hint s
    exact ((integrable_const _).add (((integrable_const _).add hs_int).div_const (1 + V)))
  have hlint_eq : ∫⁻ x : α, ENNReal.ofReal (g x) ∂P_X = ENNReal.ofReal (∫ x : α, g x ∂P_X) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn)]
  have hint_g_le : ∫ x : α, g x ∂P_X ≤ (n : ℝ) * Real.log (1 + V) := by
    have hsum_int : ∫ x : α, (∑ s : Fin n, ‖f x s‖ ^ 2) ∂P_X =
        ∑ s : Fin n, ∫ x : α, ‖f x s‖ ^ 2 ∂P_X :=
      integral_finsetSum Finset.univ fun s _ ↦ hint s
    have hlin : ∫ x : α, g x ∂P_X =
        (n : ℝ) * Real.log (1 + V) - (n : ℝ) +
          ((n : ℝ) + ∑ s : Fin n, ∫ x : α, ‖f x s‖ ^ 2 ∂P_X) / (1 + V) := by
      dsimp only [g]
      have h1 : Integrable (fun _ : α ↦ (n : ℝ) * Real.log (1 + V) - (n : ℝ)) P_X :=
        integrable_const _
      have h2 : Integrable (fun x : α ↦ ((n : ℝ) + ∑ s : Fin n, ‖f x s‖ ^ 2) / (1 + V)) P_X :=
        ((integrable_const _).add (integrable_finsetSum Finset.univ fun s _ ↦ hint s)).div_const _
      rw [integral_add h1 h2, integral_const, probReal_univ, one_smul, integral_div,
        integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun s _ ↦ hint s),
        integral_const, probReal_univ, one_smul, hsum_int]
    rw [hlin]
    have hfrac : ((n : ℝ) + ∑ s : Fin n, ∫ x : α, ‖f x s‖ ^ 2 ∂P_X) / (1 + V) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hc_pos]
      nlinarith
    linarith
  have hmi_le : mutualInfoRV Prod.fst (fun ω : α × (Fin n → ℂ) ↦ Y ω.1 ω.2) (P_X.prod P_Z) ≤
      ENNReal.ofReal (∫ x : α, g x ∂P_X) :=
    hbound.trans_eq hlint_eq
  calc (mutualInfoRV Prod.fst (fun ω : α × (Fin n → ℂ) ↦ Y ω.1 ω.2) (P_X.prod P_Z)).toReal
      ≤ (ENNReal.ofReal (∫ x : α, g x ∂P_X)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmi_le
    _ = ∫ x : α, g x ∂P_X := ENNReal.toReal_ofReal (integral_nonneg hg_nn)
    _ ≤ (n : ℝ) * Real.log (1 + V) := hint_g_le

lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := by
    gcongr
    exact norm_sum_le s f
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖f i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  exact h1.trans h2

private lemma prod_filter_eq_subtype {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (f : α → ℝ≥0∞) :
    (∏ a : α with P a, f a) = ∏ a : {a : α // P a}, f a.1 := by
  classical
  rw [← Finset.prod_coe_sort (Finset.univ.filter P)]
  refine Finset.prod_bij (fun a _ ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ _ a₂ _ h ↦ Subtype.ext (congrArg (fun x : {a : α // P a} ↦ x.1) h))
    (fun a _ ↦ ⟨⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

lemma prod_real_eq_integral_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    {E : Set (α × β)} (hE : MeasurableSet E) :
    ∫ x : α, ν.real (Prod.mk x ⁻¹' E) ∂μ = (μ.prod ν).real E := by
  have hmeas : Measurable fun x : α ↦ ν (Prod.mk x ⁻¹' E) := measurable_measure_prodMk_left hE
  have hfin : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' E) < ∞ :=
    Filter.Eventually.of_forall fun x ↦ measure_lt_top ν _
  have h1 := integral_toReal hmeas.aemeasurable hfin
  change ∫ x : α, (ν (Prod.mk x ⁻¹' E)).toReal ∂μ = ((μ.prod ν) E).toReal
  rw [h1, Measure.prod_apply hE]

lemma integrable_prod_real_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (hE : MeasurableSet E) :
    Integrable (fun x : α ↦ ν.real (Prod.mk x ⁻¹' E)) μ := by
  have hmeas : Measurable fun x : α ↦ ν (Prod.mk x ⁻¹' E) := measurable_measure_prodMk_left hE
  refine Integrable.of_mem_Icc (0 : ℝ) 1 hmeas.ennreal_toReal.aemeasurable
    (Filter.Eventually.of_forall fun x ↦ ⟨ENNReal.toReal_nonneg, ?_⟩)
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)

lemma msg_triple_split {K r : ℕ} (L : SubIvaIdx K r → ℕ) (hL : ∀ a, 1 ≤ L a)
    (P1 P2 : Finset (SubIvaIdx K r)) (hdisj : Disjoint P1 P2) :
    let P_msg := subIvaMsgMeasure L hL
    let μ1 : Measure (∀ a : ↥P1, Fin (L a.1)) :=
      Measure.pi fun a ↦ (@PMF.uniformFintype (Fin (L a.1)) inferInstance ⟨⟨0, hL a.1⟩⟩).toMeasure
    let μ2 : Measure (∀ a : ↥P2, Fin (L a.1)) :=
      Measure.pi fun a ↦ (@PMF.uniformFintype (Fin (L a.1)) inferInstance ⟨⟨0, hL a.1⟩⟩).toMeasure
    let μ3 : Measure (∀ a : {a : SubIvaIdx K r // a ∉ P1 ∧ a ∉ P2}, Fin (L a.1)) :=
      Measure.pi fun a ↦ (@PMF.uniformFintype (Fin (L a.1)) inferInstance ⟨⟨0, hL a.1⟩⟩).toMeasure
    let invE : ((∀ a : {a : SubIvaIdx K r // a ∉ P1 ∧ a ∉ P2}, Fin (L a.1)) ×
        ((∀ a : ↥P1, Fin (L a.1)) × (∀ a : ↥P2, Fin (L a.1)))) →
        (∀ a : SubIvaIdx K r, Fin (L a)) := fun t a ↦
      if h1 : a ∈ P1 then t.2.1 ⟨a, h1⟩
      else if h2 : a ∈ P2 then t.2.2 ⟨a, h2⟩
      else t.1 ⟨a, h1, h2⟩
    let e : (∀ a : SubIvaIdx K r, Fin (L a)) ≃ᵐ
        ((∀ a : {a : SubIvaIdx K r // a ∉ P1 ∧ a ∉ P2}, Fin (L a.1)) ×
          ((∀ a : ↥P1, Fin (L a.1)) × (∀ a : ↥P2, Fin (L a.1)))) :=
      { toFun := fun v ↦ (fun a ↦ v a.1, (fun a ↦ v a.1, fun a ↦ v a.1))
        invFun := invE
        left_inv := fun v ↦ funext fun a ↦ by dsimp only [invE]; split_ifs <;> rfl
        right_inv := fun t ↦ by
          refine Prod.ext (funext fun ⟨a, ha1, ha2⟩ ↦ ?_)
            (Prod.ext (funext fun ⟨a, ha1⟩ ↦ ?_) (funext fun ⟨a, ha2⟩ ↦ ?_))
          · simp only [invE, ha1, ↓reduceDIte, ha2]
          · simp only [invE, ha1, ↓reduceDIte]
          · have hnot1 : a ∉ P1 := Finset.disjoint_right.mp hdisj ha2
            simp only [invE, hnot1, ↓reduceDIte, ha2]
        measurable_toFun :=
          (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1).prodMk
            ((measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1).prodMk
              (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1))
        measurable_invFun := measurable_of_finite _ }
    MeasurePreserving e P_msg (μ3.prod (μ1.prod μ2)) := by
  intro P_msg μ1 μ2 μ3 invE e
  let _ : IsProbabilityMeasure μ1 := inferInstance
  let _ : IsProbabilityMeasure μ2 := inferInstance
  let _ : IsProbabilityMeasure μ3 := inferInstance
  let _ : IsProbabilityMeasure P_msg := isProbabilityMeasure_subIvaMsgMeasure L hL
  refine ⟨e.measurable, ?_⟩
  let _ : Countable ((∀ a : {a : SubIvaIdx K r // a ∉ P1 ∧ a ∉ P2}, Fin (L a.1)) ×
      ((∀ a : ↥P1, Fin (L a.1)) × (∀ a : ↥P2, Fin (L a.1)))) := Finite.to_countable
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hpre : e ⁻¹' {y} = {e.symm y} := by ext x; simp [e.eq_symm_apply]
  rw [MeasurableEquiv.map_apply, hpre]
  simp only [P_msg, subIvaMsgMeasure_def]
  have hpi : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
      [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
      (ν : ∀ i, Measure (β i)) [∀ i, SigmaFinite (ν i)] (f : ∀ i, β i),
      (Measure.pi ν) {f} = ∏ i : ι, (ν i) {f i} := fun {ι} _ _ {β} _ _ _ ν _ f ↦ by
    have hset : ({f} : Set (∀ i, β i)) = Set.univ.pi fun i ↦ {f i} := by ext g; simp [funext_iff]
    rw [hset, Measure.pi_pi]
  rw [hpi _ (e.symm y)]
  have hy_set : ({y} : Set _) = ({y.1} : Set _) ×ˢ (({y.2.1} : Set _) ×ˢ ({y.2.2} : Set _)) := by
    ext ⟨a, b, c⟩; simp [Prod.ext_iff]
  rw [hy_set, Measure.prod_prod, Measure.prod_prod, hpi _ y.1, hpi _ y.2.1, hpi _ y.2.2]
  let φ : ({a : SubIvaIdx K r // a ∉ P1 ∧ a ∉ P2} ⊕ (↥P1 ⊕ ↥P2)) ≃ SubIvaIdx K r :=
    { toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
      invFun := fun a ↦
        if h1 : a ∈ P1 then Sum.inr (Sum.inl ⟨a, h1⟩)
        else if h2 : a ∈ P2 then Sum.inr (Sum.inr ⟨a, h2⟩)
        else Sum.inl ⟨a, h1, h2⟩
      left_inv := fun x ↦ by
        rcases x with ⟨a, ha1, ha2⟩ | (⟨a, ha1⟩ | ⟨a, ha2⟩)
        · simp [ha1, ha2]
        · simp [ha1]
        · have hnot1 : a ∉ P1 := Finset.disjoint_right.mp hdisj ha2
          simp [hnot1, ha2]
      right_inv := fun a ↦ by dsimp only; split_ifs <;> rfl }
  let u : ∀ a : SubIvaIdx K r, Measure (Fin (L a)) := fun a ↦
    (@PMF.uniformFintype (Fin (L a)) inferInstance ⟨⟨0, hL a⟩⟩).toMeasure
  have hw1 : (∏ a : {a : SubIvaIdx K r // a ∉ P1 ∧ a ∉ P2}, u a.1 {(e.symm y) a.1}) =
      ∏ a, u a.1 {y.1 a} := Finset.prod_congr rfl fun a _ ↦ congrArg (fun x ↦ u a.1 {x})
    (congrFun (congrArg Prod.fst (e.apply_symm_apply y)) a)
  have hw2 : (∏ a : ↥P1, u a.1 {(e.symm y) a.1}) = ∏ a, u a.1 {y.2.1 a} :=
    Finset.prod_congr rfl fun a _ ↦ congrArg (fun x ↦ u a.1 {x})
      (congrFun (congrArg Prod.fst (congrArg Prod.snd (e.apply_symm_apply y))) a)
  have hw3 : (∏ a : ↥P2, u a.1 {(e.symm y) a.1}) = ∏ a, u a.1 {y.2.2 a} :=
    Finset.prod_congr rfl fun a _ ↦ congrArg (fun x ↦ u a.1 {x})
      (congrFun (congrArg Prod.snd (congrArg Prod.snd (e.apply_symm_apply y))) a)
  rw [← hw1, ← hw2, ← hw3,
    ← Fintype.prod_equiv φ (fun x ↦ u (φ x) {(e.symm y) (φ x)}) (fun a ↦ u a {(e.symm y) a})
      (fun _ ↦ rfl), Fintype.prod_sum_type, Fintype.prod_sum_type]
  rfl

lemma shannonEntropyReal_pi_uniform_fin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) (hM : ∀ i, 1 ≤ M i) :
    shannonEntropyReal (Measure.pi fun i : ι ↦
        (@PMF.uniformFintype (Fin (M i)) inferInstance ⟨⟨0, hM i⟩⟩).toMeasure) =
      ∑ i : ι, Real.log (M i : ℝ) := by
  let μ : ∀ i : ι, Measure (Fin (M i)) := fun i ↦
    (@PMF.uniformFintype (Fin (M i)) inferInstance ⟨⟨0, hM i⟩⟩).toMeasure
  have hpi : ∀ (f : ∀ i : ι, Fin (M i)),
      (Measure.pi μ) {f} = (∏ i : ι, (M i : ℝ≥0∞))⁻¹ := fun f ↦ by
    have hset : ({f} : Set (∀ i, Fin (M i))) = Set.univ.pi fun i ↦ {f i} :=
      by ext g; simp [funext_iff]
    rw [hset, Measure.pi_pi]
    have hterm : ∀ i : ι, μ i {f i} = (M i : ℝ≥0∞)⁻¹ := fun i ↦ by
      let _ : Nonempty (Fin (M i)) := ⟨⟨0, hM i⟩⟩
      dsimp only [μ]
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, Fintype.card_fin]
    simp_rw [hterm]
    exact (ENNReal.prod_inv_distrib fun i _ j _ _ ↦ Or.inr (ENNReal.natCast_ne_top (M j))).symm
  have hreal : ∀ (f : ∀ i : ι, Fin (M i)),
      (Measure.pi μ).real {f} = ((∏ i : ι, M i : ℕ) : ℝ)⁻¹ := fun f ↦ by
    rw [Measure.real, hpi f, ENNReal.toReal_inv, ← Nat.cast_prod, ENNReal.toReal_natCast]
  rw [shannonEntropyReal_def]
  have hsum : (∑ f : ∀ i : ι, Fin (M i), Real.negMulLog ((Measure.pi μ).real {f})) =
      ∑ _f : ∀ i : ι, Fin (M i), Real.negMulLog (((∏ i : ι, M i : ℕ) : ℝ)⁻¹) :=
    Finset.sum_congr rfl fun f _ ↦ congrArg Real.negMulLog (hreal f)
  have hcard : Fintype.card (∀ i : ι, Fin (M i)) = ∏ i : ι, M i := by
    simp [Fintype.card_pi, Fintype.card_fin]
  have hprod_ne : ((∏ i : ι, M i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun i _ ↦ hM i).ne'
  rw [hsum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  have hmul : ((∏ i : ι, M i : ℕ) : ℝ) *
      (-(((∏ i : ι, M i : ℕ) : ℝ)⁻¹) * (-Real.log ((∏ i : ι, M i : ℕ) : ℝ))) =
      Real.log ((∏ i : ι, M i : ℕ) : ℝ) := by
    field_simp [hprod_ne]
  rw [hmul, Nat.cast_prod, Real.log_prod fun i _ ↦ by exact_mod_cast Nat.ne_of_gt (hM i)]

lemma noise_split {K n : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    let t0 : Fin K := σ ⟨0, by omega⟩
    let j0 : Fin K := σ ⟨1, by omega⟩
    let F_set : Finset {p : Fin K // p ≠ t0} := Finset.univ.filter fun p ↦ p.1 ≠ j0
    let P_Z1 : Measure (Fin n → ℂ) := Measure.pi fun _ ↦ stdComplexGaussian
    let P_Z2 : Measure (Fin n → ↥F_set → ℂ) :=
      Measure.pi fun _ ↦ Measure.pi fun _ ↦ stdComplexGaussian
    let P_Z3 : Measure (Fin n → {p : Fin K // p = t0} → ℂ) :=
      Measure.pi fun _ ↦ Measure.pi fun _ ↦ stdComplexGaussian
    let invZ : (((Fin n → ℂ) × (Fin n → ↥F_set → ℂ)) × (Fin n → {p : Fin K // p = t0} → ℂ)) →
        (Fin n → Fin K → ℂ) := fun T s k ↦
      if h1 : k = j0 then T.1.1 s
      else if h2 : k = t0 then T.2 s ⟨k, h2⟩
      else T.1.2 s ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    let e_Z : (Fin n → Fin K → ℂ) ≃ᵐ
        (((Fin n → ℂ) × (Fin n → ↥F_set → ℂ)) × (Fin n → {p : Fin K // p = t0} → ℂ)) :=
      { toFun := fun Z ↦ ((fun s ↦ Z s j0, fun s p ↦ Z s p.1.1), fun s p ↦ Z s p.1)
        invFun := invZ
        left_inv := fun Z ↦ funext fun s ↦ funext fun k ↦ by
          dsimp only [invZ]; split_ifs with h1 <;> [rw [h1]; rfl; rfl]
        right_inv := fun T ↦ by
          have hjt : t0 ≠ j0 := fun heq ↦ by
            have hv := congrArg Fin.val (σ.injective heq); dsimp only at hv; omega
          refine Prod.ext (Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ funext fun p ↦ ?_))
            (funext fun s ↦ funext fun ⟨x, hx⟩ ↦ ?_)
          · dsimp only [invZ]; simp
          · have h1 : p.1.1 ≠ j0 := (Finset.mem_filter.mp p.2).2
            have h2 : p.1.1 ≠ t0 := p.1.2
            dsimp only [invZ]; simp [h1, h2]
          · subst hx; dsimp only [invZ]; simp [hjt]
        measurable_toFun :=
          ((measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply j0).comp
            (measurable_pi_apply s)).prodMk
            (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun p ↦
              (measurable_pi_apply p.1.1).comp (measurable_pi_apply s))).prodMk
            (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun p ↦
              (measurable_pi_apply p.1).comp (measurable_pi_apply s))
        measurable_invFun := measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun k ↦ by
          change Measurable (fun T : (((Fin n → ℂ) × (Fin n → ↥F_set → ℂ)) ×
              (Fin n → {p : Fin K // p = t0} → ℂ)) ↦ invZ T s k)
          dsimp only [invZ]
          split_ifs
          · exact (measurable_pi_apply s).comp (measurable_fst.comp measurable_fst)
          · exact (measurable_pi_apply _).comp ((measurable_pi_apply s).comp measurable_snd)
          · exact (measurable_pi_apply _).comp
              ((measurable_pi_apply s).comp (measurable_snd.comp measurable_fst)) }
    MeasurePreserving e_Z (channelNoiseMeasure K n) ((P_Z1.prod P_Z2).prod P_Z3) := by
  intro t0 j0 F_set P_Z1 P_Z2 P_Z3 invZ e_Z
  have hjt : t0 ≠ j0 := fun heq ↦ by
    have hv := congrArg Fin.val (σ.injective heq); dsimp only at hv; omega
  let _ : IsProbabilityMeasure stdComplexGaussian := instIsProbabilityMeasureStdComplexGaussian
  let _ : IsProbabilityMeasure P_Z1 := inferInstance
  let _ : IsProbabilityMeasure P_Z2 := inferInstance
  let _ : IsProbabilityMeasure P_Z3 := inferInstance
  let invSum : ((ℂ × (↥F_set → ℂ)) × ({p : Fin K // p = t0} → ℂ)) → (Fin K → ℂ) :=
    fun t k ↦
      if h1 : k = j0 then t.1.1
      else if h2 : k = t0 then t.2 ⟨k, h2⟩
      else t.1.2 ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
  let e_sum : (Fin K → ℂ) ≃ᵐ ((ℂ × (↥F_set → ℂ)) × ({p : Fin K // p = t0} → ℂ)) :=
    { toFun := fun v ↦ ((v j0, fun p ↦ v p.1.1), fun p ↦ v p.1)
      invFun := invSum
      left_inv := fun v ↦ funext fun k ↦ by
        dsimp only [invSum]; split_ifs with h1 <;> [rw [h1]; rfl; rfl]
      right_inv := fun t ↦ by
        refine Prod.ext (Prod.ext (by dsimp only [invSum]; simp)
          (funext fun p ↦ ?_)) (funext fun ⟨x, hx⟩ ↦ ?_)
        · have h1 : p.1.1 ≠ j0 := (Finset.mem_filter.mp p.2).2
          have h2 : p.1.1 ≠ t0 := p.1.2
          dsimp only [invSum]; simp [h1, h2]
        · subst hx; dsimp only [invSum]; simp [hjt]
      measurable_toFun :=
        ((measurable_pi_apply j0).prodMk
          (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply p.1.1)).prodMk
          (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply p.1)
      measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
        change Measurable (fun t : ((ℂ × (↥F_set → ℂ)) × ({p : Fin K // p = t0} → ℂ)) ↦
          invSum t k)
        dsimp only [invSum]
        split_ifs
        · exact measurable_fst.comp measurable_fst
        · exact (measurable_pi_apply _).comp measurable_snd
        · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst) }
  let ν0 : Measure (Fin K → ℂ) := Measure.pi fun _ : Fin K ↦ stdComplexGaussian
  let ν1 : Measure (ℂ × (↥F_set → ℂ)) :=
    stdComplexGaussian.prod (Measure.pi fun _ : ↥F_set ↦ stdComplexGaussian)
  let ν2 : Measure ({p : Fin K // p = t0} → ℂ) :=
    Measure.pi fun _ : {p : Fin K // p = t0} ↦ stdComplexGaussian
  have hmp_sum : MeasurePreserving e_sum ν0 (ν1.prod ν2) := by
    refine ⟨e_sum.measurable, ?_⟩
    have hinv : ν0 = (ν1.prod ν2).map e_sum.symm := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply e_sum.symm.measurable (MeasurableSet.univ_pi hs)]
      let s0 : Set ℂ := s j0
      let s1 : Set (↥F_set → ℂ) := Set.univ.pi fun p ↦ s p.1.1
      let s2 : Set ({p : Fin K // p = t0} → ℂ) := Set.univ.pi fun p ↦ s p.1
      have hpre : e_sum.symm ⁻¹' Set.univ.pi s = (s0 ×ˢ s1) ×ˢ s2 := by
        ext t
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
          s0, s1, s2, e_sum, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
        constructor
        · intro h
          refine ⟨⟨by simpa [invSum] using h j0, fun p ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
          · have h1 : p.1.1 ≠ j0 := (Finset.mem_filter.mp p.2).2
            have h2 : p.1.1 ≠ t0 := p.1.2
            simpa [invSum, h1, h2] using h p.1.1
          · subst hx
            simpa [invSum, hjt] using h t0
        · rintro ⟨⟨h0, h1⟩, h2⟩ k
          change (if h1' : k = j0 then t.1.1 else if h2' : k = t0 then t.2 ⟨k, h2'⟩
            else t.1.2 ⟨⟨k, h2'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩⟩) ∈ s k
          split_ifs with hk1 hk2
          · subst hk1; exact h0
          · subst hk2; exact h2 ⟨t0, rfl⟩
          · exact h1 ⟨⟨k, hk2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
      rw [hpre, Measure.prod_prod, Measure.prod_prod]
      simp only [s1, s2, ν2, Measure.pi_pi]
      let g : Fin K → ℝ≥0∞ := fun k ↦ stdComplexGaussian (s k)
      let φ : Unit ⊕ (↥F_set ⊕ {p : Fin K // p = t0}) ≃ Fin K :=
        { toFun := Sum.elim (fun _ ↦ j0) (Sum.elim (fun p ↦ p.1.1) (fun p ↦ p.1))
          invFun := fun k ↦
            if h1 : k = j0 then Sum.inl ()
            else if h2 : k = t0 then Sum.inr (Sum.inr ⟨k, h2⟩)
            else Sum.inr (Sum.inl ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
          left_inv := fun x ↦ by
            rcases x with ⟨⟩ | (p | ⟨x, rfl⟩)
            · simp
            · have h1 : p.1.1 ≠ j0 := (Finset.mem_filter.mp p.2).2
              have h2 : p.1.1 ≠ t0 := p.1.2
              simp [h1, h2]
            · simp [hjt]
          right_inv := fun k ↦ by
            dsimp only; split_ifs with h1 h2
            · exact h1.symm
            · rfl
            · rfl }
      have hprod : (g j0 * ∏ p : ↥F_set, g p.1.1) * (∏ p : {p : Fin K // p = t0}, g p.1) =
          ∏ k : Fin K, g k := by
        rw [← Fintype.prod_equiv φ (fun x ↦ g (φ x)) g (fun _ ↦ rfl),
          Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit),
          mul_assoc]
        rfl
      change (g j0 * ∏ p : ↥F_set, g p.1.1) * (∏ p : {p : Fin K // p = t0}, g p.1) =
        ∏ k : Fin K, g k
      exact hprod
    conv_lhs => rw [hinv]
    rw [Measure.map_map e_sum.measurable e_sum.symm.measurable]
    simp
  have hmp_pi : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n ↦ e_sum)
      (channelNoiseMeasure K n) (Measure.pi fun _ : Fin n ↦ ν1.prod ν2) := by
    rw [channelNoiseMeasure_def]
    refine ⟨(MeasurableEquiv.piCongrRight fun _ : Fin n ↦ e_sum).measurable, ?_⟩
    exact (Measure.pi_map_pi fun _ ↦ e_sum.measurable.aemeasurable).trans
      (congrArg Measure.pi (funext fun _ ↦ hmp_sum.map_eq))
  have hmp_arr1 := measurePreserving_arrowProdEquivProdArrow (ℂ × (↥F_set → ℂ))
    ({p : Fin K // p = t0} → ℂ) (Fin n) (fun _ ↦ ν1) (fun _ ↦ ν2)
  have hmp_arr2 := (measurePreserving_arrowProdEquivProdArrow ℂ (↥F_set → ℂ) (Fin n)
    (fun _ ↦ stdComplexGaussian) (fun _ ↦ Measure.pi fun _ ↦ stdComplexGaussian)).prod
    (MeasurePreserving.id P_Z3)
  have hcomp : ((MeasurableEquiv.arrowProdEquivProdArrow ℂ (↥F_set → ℂ) (Fin n)).prodCongr
        (MeasurableEquiv.refl _)) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow (ℂ × (↥F_set → ℂ)) ({p : Fin K // p = t0} → ℂ)
        (Fin n)) ∘
      (MeasurableEquiv.piCongrRight fun _ : Fin n ↦ e_sum) = e_Z := by
    ext Z <;> rfl
  rw [← hcomp]
  exact hmp_arr2.comp (hmp_arr1.comp hmp_pi)

lemma mutualInfoRV_drop_snd_noise {α γ₁ γ₂ β : Type*}
    [MeasurableSpace α] [MeasurableSpace γ₁] [MeasurableSpace γ₂] [MeasurableSpace β]
    (P_X : Measure α) (P₁ : Measure γ₁) (P₂ : Measure γ₂)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {g : α → γ₁ → β} (hg : Measurable (Function.uncurry g)) :
    mutualInfoRV Prod.fst (fun ω : α × (γ₁ × γ₂) ↦ g ω.1 ω.2.1) (P_X.prod (P₁.prod P₂)) =
      mutualInfoRV Prod.fst (fun ω : α × γ₁ ↦ g ω.1 ω.2) (P_X.prod P₁) := by
  let φ : α × (γ₁ × γ₂) → α × γ₁ := fun ω ↦ (ω.1, ω.2.1)
  have hmp : MeasurePreserving φ (P_X.prod (P₁.prod P₂)) (P_X.prod P₁) :=
    (MeasurePreserving.id P_X).prod measurePreserving_fst
  have hmap : (P_X.prod (P₁.prod P₂)).map (fun ω ↦ (ω.1, g ω.1 ω.2.1)) =
      (P_X.prod P₁).map (fun ω ↦ (ω.1, g ω.1 ω.2)) := by
    have hmeas : Measurable fun ω : α × γ₁ ↦ (ω.1, g ω.1 ω.2) := measurable_fst.prodMk hg
    calc (P_X.prod (P₁.prod P₂)).map (fun ω ↦ (ω.1, g ω.1 ω.2.1))
        = (P_X.prod (P₁.prod P₂)).map ((fun ω : α × γ₁ ↦ (ω.1, g ω.1 ω.2)) ∘ φ) := rfl
      _ = ((P_X.prod (P₁.prod P₂)).map φ).map (fun ω : α × γ₁ ↦ (ω.1, g ω.1 ω.2)) :=
          (Measure.map_map hmeas hmp.measurable).symm
      _ = (P_X.prod P₁).map (fun ω : α × γ₁ ↦ (ω.1, g ω.1 ω.2)) := by rw [hmp.map_eq]
  rw [mutualInfoRV_def, mutualInfoRV_def, hmap]

lemma measurable_mutualInfoRV_comp {α₁ α₂ γ β : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace γ] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α₂ β]
    [MeasurableSpace.CountableOrCountablyGenerated (α₁ × α₂) β]
    (μ₂ : Measure α₂) (P_Z : Measure γ)
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure P_Z]
    {g : α₁ → α₂ → γ → β} (hg : Measurable fun p : (α₁ × α₂) × γ ↦ g p.1.1 p.1.2 p.2) :
    Measurable fun x₁ : α₁ ↦
      mutualInfoRV Prod.fst (fun ω : α₂ × γ ↦ g x₁ ω.1 ω.2) (μ₂.prod P_Z) := by
  let g' : (α₁ × α₂) → γ → β := fun p z ↦ g p.1 p.2 z
  have hg' : Measurable (Function.uncurry g') := hg
  let κ : Kernel (α₁ × α₂) β :=
    (Kernel.deterministic (Function.uncurry g') hg') ∘ₖ
      (Kernel.id ×ₖ Kernel.const (α₁ × α₂) P_Z)
  let κ₁ : Kernel α₁ β := κ ∘ₖ (Kernel.id ×ₖ Kernel.const α₁ μ₂)
  have hg_x₁ : ∀ x₁ : α₁, Measurable (Function.uncurry (g x₁)) := fun x₁ ↦
    hg.comp (measurable_prodMk_left.prodMap measurable_id)
  have hκ_apply : ∀ p : α₁ × α₂, κ p = P_Z.map (fun z ↦ g' p z) := fun p ↦ by
    ext s hs
    dsimp only [κ]
    rw [Kernel.comp_apply' _ _ _ hs]
    simp_rw [Kernel.deterministic_apply' hg' _ hs]
    change ∫⁻ y : (α₁ × α₂) × γ, (Function.uncurry g' ⁻¹' s).indicator 1 y
        ∂(Kernel.id ×ₖ Kernel.const (α₁ × α₂) P_Z) p = _
    rw [lintegral_indicator_one (hg' hs), Kernel.id_prod_apply' _ _ (hg' hs), Kernel.const_apply]
    exact (Measure.map_apply (hg'.comp measurable_prodMk_left) hs).symm
  have hκ₁_apply : ∀ x₁ : α₁,
      κ₁ x₁ = (μ₂.prod P_Z).map (fun ω : α₂ × γ ↦ g x₁ ω.1 ω.2) := fun x₁ ↦ by
    ext s hs
    have hcomp_meas : Measurable (fun ω : α₂ × γ ↦ g x₁ ω.1 ω.2) := hg_x₁ x₁
    dsimp only [κ₁]
    rw [Kernel.comp_apply' _ _ _ hs,
      Kernel.lintegral_id_prod (Kernel.measurable_coe _ hs) (Kernel.const α₁ μ₂) x₁,
      Kernel.const_apply, Measure.map_apply hcomp_meas hs, Measure.prod_apply (hcomp_meas hs)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x₂ ↦ ?_)
    change (κ (x₁, x₂)) s = P_Z (Prod.mk x₂ ⁻¹' ((fun ω ↦ g x₁ ω.1 ω.2) ⁻¹' s))
    rw [hκ_apply (x₁, x₂),
      Measure.map_apply (by fun_prop : Measurable fun z : γ ↦ g' (x₁, x₂) z) hs]
    rfl
  have h_eq : ∀ x₁ : α₁,
      mutualInfoRV Prod.fst (fun ω : α₂ × γ ↦ g x₁ ω.1 ω.2) (μ₂.prod P_Z) =
        ∫⁻ x₂ : α₂, klDiv (κ (x₁, x₂)) (κ₁ x₁) ∂μ₂ := fun x₁ ↦ by
    let κ₂ : Kernel α₂ β := κ.comap (fun x₂ ↦ (x₁, x₂)) measurable_prodMk_left
    have hκ₂ : κ₂ = (Kernel.deterministic (Function.uncurry (g x₁)) (hg_x₁ x₁)) ∘ₖ
        (Kernel.id ×ₖ Kernel.const α₂ P_Z) := by
      ext x₂ s hs
      rw [Kernel.comap_apply, hκ_apply (x₁, x₂)]
      change (P_Z.map (fun z ↦ g x₁ x₂ z)) s = _
      rw [Kernel.comp_apply' _ _ _ hs]
      simp_rw [Kernel.deterministic_apply' (hg_x₁ x₁) _ hs]
      change _ = ∫⁻ y : α₂ × γ, (Function.uncurry (g x₁) ⁻¹' s).indicator 1 y
          ∂(Kernel.id ×ₖ Kernel.const α₂ P_Z) x₂
      rw [lintegral_indicator_one ((hg_x₁ x₁) hs), Kernel.id_prod_apply' _ _ ((hg_x₁ x₁) hs),
        Kernel.const_apply,
        Measure.map_apply (by fun_prop : Measurable fun z : γ ↦ g x₁ x₂ z) hs]
      rfl
    have hcomp_eq : κ₂ ∘ₘ μ₂ = κ₁ x₁ := by
      ext s hs
      have hcomp_meas : Measurable (fun ω : α₂ × γ ↦ g x₁ ω.1 ω.2) := hg_x₁ x₁
      rw [Measure.bind_apply hs κ₂.aemeasurable, hκ₁_apply x₁,
        Measure.map_apply hcomp_meas hs, Measure.prod_apply (hcomp_meas hs)]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun x₂ ↦ ?_)
      change (κ (x₁, x₂)) s = _
      rw [hκ_apply (x₁, x₂),
        Measure.map_apply (by fun_prop : Measurable fun z : γ ↦ g' (x₁, x₂) z) hs]
      rfl
    let _ : IsMarkovKernel κ₂ := by rw [hκ₂]; infer_instance
    rw [mutualInfoRV_prod_eq_mutualInfo_compProd μ₂ P_Z (hg_x₁ x₁), ← hκ₂,
      mutualInfo_compProd_eq_lintegral_klDiv μ₂ κ₂, hcomp_eq]
    rfl
  simp_rw [h_eq]
  have hmeas_kl : Measurable (fun p : α₁ × α₂ ↦ klDiv (κ p) (κ₁ p.1)) := by
    let η : Kernel (α₁ × α₂) β := κ₁.comap Prod.fst measurable_fst
    simpa only [η, Kernel.comap_apply] using ProbabilityTheory.Kernel.measurable_klDiv κ η
  exact hmeas_kl.lintegral_prod_right'

lemma mutualInfoRV_awgn_kl_bound {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    {n : ℕ} (f : α → Fin n → ℂ)
    {V : ℝ} (hV : 0 ≤ V) :
    let P_Z : Measure (Fin n → ℂ) := Measure.pi fun _ : Fin n ↦ stdComplexGaussian
    (mutualInfoRV Prod.fst (fun ω : α × (Fin n → ℂ) ↦ fun s ↦ f ω.1 s + ω.2 s)
      (P_X.prod P_Z)).toReal ≤
      (n : ℝ) * Real.log (1 + V) - (n : ℝ) +
        ((n : ℝ) + ∑ s : Fin n, ∫ x : α, ‖f x s‖ ^ 2 ∂P_X) / (1 + V) := by
  intro P_Z
  let _ : IsProbabilityMeasure stdComplexGaussian := instIsProbabilityMeasureStdComplexGaussian
  let _ : IsProbabilityMeasure P_Z := inferInstance
  let Y : α → (Fin n → ℂ) → Fin n → ℂ := fun x z s ↦ f x s + z s
  have hf : Measurable f := measurable_of_finite f
  have hY : Measurable (Function.uncurry Y) :=
    Measurable.of_eval fun s ↦
      ((measurable_pi_apply s).comp (hf.comp measurable_fst)).add
        ((measurable_pi_apply s).comp measurable_snd)
  let κ : Kernel α (Fin n → ℂ) :=
    (Kernel.deterministic (Function.uncurry Y) hY) ∘ₖ (Kernel.id ×ₖ Kernel.const α P_Z)
  let Q : Measure (Fin n → ℂ) :=
    properComplexGaussianMeasure 0 (((1 + V : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_properComplexGaussianMeasure _ _
  have hκ_apply : ∀ x : α,
      κ x = properComplexGaussianMeasure (f x) (1 : Matrix (Fin n) (Fin n) ℂ) := fun x ↦ by
    have hmap : κ x = P_Z.map (fun z s ↦ f x s + z s) := by
      ext s hs
      dsimp only [κ]
      rw [Kernel.comp_apply' _ _ _ hs]
      simp_rw [Kernel.deterministic_apply' hY _ hs]
      change ∫⁻ y : α × (Fin n → ℂ), (Function.uncurry Y ⁻¹' s).indicator 1 y
          ∂(Kernel.id ×ₖ Kernel.const α P_Z) x = _
      rw [lintegral_indicator_one (hY hs), Kernel.id_prod_apply' _ _ (hY hs), Kernel.const_apply]
      exact (Measure.map_apply (hY.comp measurable_prodMk_left) hs).symm
    have hPZ : P_Z = properComplexGaussianMeasure (0 : Fin n → ℂ) 1 :=
      (properComplexGaussianMeasure_one_eq_pi (ι := Fin n)).symm
    rw [hmap, hPZ]
    have haff := map_affine_properComplexGaussianMeasure (0 : Fin n → ℂ)
      (Matrix.PosDef.one.posSemidef : (1 : Matrix (Fin n) (Fin n) ℂ).PosSemidef)
      (1 : Matrix (Fin n) (Fin n) ℂ) (f x)
    simp only [Matrix.one_mulVec, Matrix.mulVec_zero, zero_add,
      Matrix.conjTranspose_one, Matrix.mul_one] at haff
    convert haff using 2
    ext z s
    rw [add_comm]
    rfl
  let g : α → ℝ := fun x ↦ (n : ℝ) * Real.log (1 + V) - (n : ℝ) +
    ((n : ℝ) + ∑ s : Fin n, ‖f x s‖ ^ 2) / (1 + V)
  have hc_pos : 0 < 1 + V := by linarith
  have hg_nn : ∀ x : α, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    have hsub : (n : ℝ) * (1 - (1 + V)⁻¹) ≤ (n : ℝ) * Real.log (1 + V) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      have hinv := Real.one_sub_inv_le_log_of_pos hc_pos
      linarith
    have hsum_nn : 0 ≤ (∑ s : Fin n, ‖f x s‖ ^ 2) / (1 + V) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hc_pos.le
    rw [add_div]
    have harith : (n : ℝ) * (1 - (1 + V)⁻¹) = (n : ℝ) - (n : ℝ) / (1 + V) := by
      rw [mul_sub, mul_one, ← div_eq_mul_inv]
    linarith
  have hbound : mutualInfoRV Prod.fst (fun ω : α × (Fin n → ℂ) ↦ Y ω.1 ω.2) (P_X.prod P_Z) ≤
      ENNReal.ofReal (∫ x : α, g x ∂P_X) := by
    rw [mutualInfoRV_prod_eq_mutualInfo_compProd P_X P_Z hY]
    refine (mutualInfo_compProd_le_lintegral_klDiv P_X κ Q).trans_eq ?_
    have hint : Integrable g P_X := Integrable.of_finite
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hg_nn)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hκ_apply x, klDiv_properComplexGaussian_one_diag n (f x) hV]
  have hint_s : ∀ s : Fin n, Integrable (fun x : α ↦ ‖f x s‖ ^ 2) P_X := fun _ ↦
    Integrable.of_finite
  have hsum_int : ∫ x : α, (∑ s : Fin n, ‖f x s‖ ^ 2) ∂P_X =
      ∑ s : Fin n, ∫ x : α, ‖f x s‖ ^ 2 ∂P_X :=
    integral_finsetSum Finset.univ fun s _ ↦ hint_s s
  have hlin : ∫ x : α, g x ∂P_X =
      (n : ℝ) * Real.log (1 + V) - (n : ℝ) +
        ((n : ℝ) + ∑ s : Fin n, ∫ x : α, ‖f x s‖ ^ 2 ∂P_X) / (1 + V) := by
    dsimp only [g]
    have h1 : Integrable (fun _ : α ↦ (n : ℝ) * Real.log (1 + V) - (n : ℝ)) P_X :=
      integrable_const _
    have h2 : Integrable (fun x : α ↦ ((n : ℝ) + ∑ s : Fin n, ‖f x s‖ ^ 2) / (1 + V)) P_X :=
      ((integrable_const _).add (integrable_finsetSum Finset.univ fun s _ ↦ hint_s s)).div_const _
    rw [integral_add h1 h2, integral_const, probReal_univ, one_smul, integral_div,
      integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun s _ ↦ hint_s s),
      integral_const, probReal_univ, one_smul, hsum_int]
  calc (mutualInfoRV Prod.fst (fun ω : α × (Fin n → ℂ) ↦ Y ω.1 ω.2) (P_X.prod P_Z)).toReal
      ≤ (ENNReal.ofReal (∫ x : α, g x ∂P_X)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = ∫ x : α, g x ∂P_X := ENNReal.toReal_ofReal (integral_nonneg hg_nn)
    _ = _ := hlin


end Papers.arxiv_2601_11844
