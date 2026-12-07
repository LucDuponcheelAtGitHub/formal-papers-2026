module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "Rendering
   Separoid Information: Rate-Distortion Reconstruction of Convex Apartness Scenes",
   arXiv:2606.18486 (v1), https://arxiv.org/abs/2606.18486v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18486.Viewpoints
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Visual Channel Bounds, Data Processing, and Binary Fano Error Floor

Formalizes Sections 4 and 9 (`sec:channel`, `sec:experiments`) of
*Rendering Separoid Information: Rate--Distortion Reconstruction of Convex Apartness Scenes*
(`arXiv:2606.18486v1`) under standard Lean axioms, and re-exports
`Papers.arxiv_2606_18486.Viewpoints`:

1. **Variational mutual-information lower bound (`eq:mibound`) and normalized information score
   (`eq:infoscore`)**: Barber--Agakov decoder cross-entropy lower bound on `mutualInfoRV Z Y P`
   for general measurable observation spaces `Y` (and finite discrete specialization), together with
   `[0, 1]` normalization `normalizedInfoScore`.
2. **Pipeline data-processing inequality (`eq:dpi`) and binary Fano error floor
   (`sec:experiments`)**: Markov-chain contraction
   `I(S_rv; S_hat) ≤ I(S_rv; Y) ≤ I(S_rv; V) ≤ H(S_rv)` along `S_rv → V → Y → S_hat`, and Fano's
   inverted binary error floor `H_b^{-1}((1 - IS) H(σ)) ≤ p_e` for general measurable observation
   spaces `Y`.

## Main declarations

* `Papers.arxiv_2606_18486.mutualInfoRV_le_ofReal_shannonEntropyRVReal`,
  `Papers.arxiv_2606_18486.variational_mutualInfoRV_le`,
  `Papers.arxiv_2606_18486.variational_mutualInfoRV_le_fintype`,
  `Papers.arxiv_2606_18486.normalizedInfoScore`,
  `Papers.arxiv_2606_18486.normalizedInfoScore_mem_Icc`,
  `Papers.arxiv_2606_18486.mutualInfoRV_div_shannonEntropyRVReal_mem_Icc`.
* `Papers.arxiv_2606_18486.pipeline_data_processing`,
  `Papers.arxiv_2606_18486.invBinEntropy`,
  `Papers.arxiv_2606_18486.binary_apartness_bit_fano`,
  `Papers.arxiv_2606_18486.binary_apartness_bit_fano_infoScore`,
  `Papers.arxiv_2606_18486.binary_apartness_bit_fano_entropy`.

## Source correspondence

* `main.tex` (`arXiv:2606.18486v1`), Section 4 and Section 9 (with Sections 8--9 viewpoint
  selection and circle-arc stabbing re-exported from `Papers.arxiv_2606_18486.Viewpoints`).

## Formalization Notes

* For `variational_mutualInfoRV_le`, `Real.log` in Mathlib is totalized with `Real.log 0 = 0`, so
  for general measurable `Y` the decoder density `q` is assumed positive `P`-almost everywhere on
  observed `(Y ω, Z ω)` with `P`-integrable `ω ↦ Real.log (q (Y ω) (Z ω))`.
-/

public section

namespace Papers.arxiv_2606_18486

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section VisualChannel

private lemma sliceMeasure_le_snd {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (Q : Measure (α × β)) (a : α) :
    (Q.restrict ({a} ×ˢ Set.univ)).snd ≤ Q.snd := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.snd_apply hs, Measure.snd_apply hs]
  exact Measure.restrict_apply_le _ _

private lemma sliceMeasure_univ_eq_fst {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (Q : Measure (α × β)) (a : α) :
    (Q.restrict ({a} ×ˢ Set.univ)).snd Set.univ = Q.fst {a} := by
  rw [Measure.snd_apply MeasurableSet.univ, Measure.fst_apply (measurableSet_singleton a),
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ]
  congr 1
  ext ⟨x, y⟩
  simp

private lemma mutualInfo_le_ofReal_shannonEntropyReal_fst {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    (Q : Measure (α × β)) [IsProbabilityMeasure Q] :
    InformationTheory.mutualInfo Q ≤
      ENNReal.ofReal (InformationTheory.shannonEntropyReal Q.fst) := by
  rw [InformationTheory.mutualInfo_def, TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf ↦ iSup_le fun hbdd ↦ ENNReal.ofReal_le_ofReal ?_
  rcases hbdd with ⟨C, hC⟩
  have hf_int : Integrable f Q := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hC p)
  have hexp_bdd : ∀ p : α × β, ‖Real.exp (f p) - 1‖ ≤ Real.exp C + 1 := fun p ↦ by
    rw [Real.norm_eq_abs]
    have hle : Real.exp (f p) ≤ Real.exp C := Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hC p))
    have hpos : 0 < Real.exp (f p) := Real.exp_pos _
    rw [abs_le]
    constructor <;> linarith
  have hexp_int : Integrable (fun p ↦ Real.exp (f p) - 1) (Q.fst.prod Q.snd) :=
    Integrable.of_bound ((Real.measurable_exp.comp hf).sub measurable_const).aestronglyMeasurable
      (Real.exp C + 1) (ae_of_all _ hexp_bdd)
  have huniv : (Set.univ : Set (α × β)) = ⋃ a ∈ (Finset.univ : Finset α), ({a} ×ˢ Set.univ) := by
    ext ⟨a, b⟩; simp
  have hdisj : (↑(Finset.univ : Finset α) : Set α).PairwiseDisjoint
      fun a : α ↦ ({a} ×ˢ Set.univ : Set (α × β)) := by
    intro a _ a' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    exact hne (hx1.symm.trans hx2)
  have hmeas_slice : ∀ a ∈ (Finset.univ : Finset α),
      MeasurableSet ({a} ×ˢ Set.univ : Set (α × β)) := fun a _ ↦
    (measurableSet_singleton a).prod MeasurableSet.univ
  have hQ_eq : ∫ p, f p ∂Q = ∑ a : α, ∫ p in ({a} ×ˢ Set.univ), f p ∂Q := by
    rw [← setIntegral_univ, huniv,
      integral_biUnion_finset Finset.univ hmeas_slice hdisj fun a _ ↦ hf_int.integrableOn]
  have hprod_eq : ∫ p, (Real.exp (f p) - 1) ∂(Q.fst.prod Q.snd) =
      ∑ a : α, Q.fst.real {a} * ∫ y, (Real.exp (f (a, y)) - 1) ∂Q.snd := by
    rw [integral_prod _ hexp_int, integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
  rw [hQ_eq, hprod_eq, ← Finset.sum_sub_distrib, InformationTheory.shannonEntropyReal_def]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  let μa : Measure β := (Q.restrict ({a} ×ˢ Set.univ)).snd
  have hμa_le : μa ≤ Q.snd := sliceMeasure_le_snd Q a
  have hμa_fin : IsFiniteMeasure μa := isFiniteMeasure_of_le Q.snd hμa_le
  have hμa_univ : μa.real Set.univ = Q.fst.real {a} := by
    simp only [Measure.real, μa, sliceMeasure_univ_eq_fst]
  have hf_slice : ∫ p in ({a} ×ˢ Set.univ), f p ∂Q = ∫ y, f (a, y) ∂μa := by
    have hcongr : Set.EqOn f (fun p : α × β ↦ f (a, p.2)) ({a} ×ˢ Set.univ) := by
      rintro ⟨x, y⟩ ⟨hx, _⟩
      simp only [Set.mem_singleton_iff] at hx
      subst hx; rfl
    rw [setIntegral_congr_fun ((measurableSet_singleton a).prod MeasurableSet.univ) hcongr]
    change ∫ p, f (a, p.2) ∂(Q.restrict ({a} ×ˢ Set.univ)) = _
    have hmeas_fa : AEStronglyMeasurable (fun y : β ↦ f (a, y)) μa :=
      (hf.comp measurable_prodMk_left).aestronglyMeasurable
    exact (integral_map measurable_snd.aemeasurable hmeas_fa).symm
  rw [hf_slice]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := Q.fst) (s := {a})) with ha0 | ha_pos
  · have hμa_zero : μa = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have hreal0 : μa.real Set.univ = 0 := hμa_univ.trans ha0.symm
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal0
      exact hreal0.resolve_right (measure_ne_top μa _)
    simp [hμa_zero, ← ha0]
  · have hf_int_a : Integrable (fun y ↦ f (a, y)) μa :=
      Integrable.of_bound (hf.comp measurable_prodMk_left).aestronglyMeasurable C
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC (a, y))
    have hexp_int_a : Integrable (fun y ↦ Real.exp (f (a, y))) μa :=
      Integrable.of_bound
        (Real.measurable_exp.comp (hf.comp measurable_prodMk_left)).aestronglyMeasurable
        (Real.exp C) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hC (a, y))))
    have hexp_int_snd : Integrable (fun y ↦ Real.exp (f (a, y))) Q.snd :=
      Integrable.of_bound
        (Real.measurable_exp.comp (hf.comp measurable_prodMk_left)).aestronglyMeasurable
        (Real.exp C) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hC (a, y))))
    have hpt : ∀ y : β, f (a, y) + Real.log (Q.fst.real {a}) ≤
        Q.fst.real {a} * Real.exp (f (a, y)) - 1 := fun y ↦ by
      have h1 := Real.add_one_le_exp (f (a, y) + Real.log (Q.fst.real {a}))
      rw [Real.exp_add, Real.exp_log ha_pos, mul_comm (Real.exp (f (a, y)))] at h1
      linarith
    have hint_le : ∫ y, (f (a, y) + Real.log (Q.fst.real {a})) ∂μa ≤
        ∫ y, (Q.fst.real {a} * Real.exp (f (a, y)) - 1) ∂μa :=
      integral_mono (hf_int_a.add (integrable_const _))
        ((hexp_int_a.const_mul _).sub (integrable_const _)) hpt
    have hlhs : ∫ y, (f (a, y) + Real.log (Q.fst.real {a})) ∂μa =
        (∫ y, f (a, y) ∂μa) + Q.fst.real {a} * Real.log (Q.fst.real {a}) := by
      rw [integral_add hf_int_a (integrable_const _), integral_const, smul_eq_mul, hμa_univ]
    have hrhs1 : ∫ y, (Q.fst.real {a} * Real.exp (f (a, y)) - 1) ∂μa =
        Q.fst.real {a} * (∫ y, Real.exp (f (a, y)) ∂μa) - Q.fst.real {a} := by
      rw [integral_sub (hexp_int_a.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, smul_eq_mul, mul_one, hμa_univ]
    have hmono_meas : ∫ y, Real.exp (f (a, y)) ∂μa ≤ ∫ y, Real.exp (f (a, y)) ∂Q.snd :=
      integral_mono_measure hμa_le (ae_of_all _ fun y ↦ (Real.exp_pos _).le) hexp_int_snd
    have hrhs2 : Q.fst.real {a} * (∫ y, Real.exp (f (a, y)) ∂μa) - Q.fst.real {a} ≤
        Q.fst.real {a} * ∫ y, (Real.exp (f (a, y)) - 1) ∂Q.snd := by
      have hsub_snd : ∫ y, (Real.exp (f (a, y)) - 1) ∂Q.snd =
          (∫ y, Real.exp (f (a, y)) ∂Q.snd) - 1 := by
        rw [integral_sub hexp_int_snd (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, mul_one]
      rw [hsub_snd]
      nlinarith
    rw [hlhs, hrhs1] at hint_le
    have hfin := hint_le.trans hrhs2
    rw [Real.negMulLog]
    linarith

/-- **Discrete-input Shannon entropy upper bound on mutual information** for general measurable
observations `Y : Ω → β` (`I_P(Z; Y) ≤ H_{P, ℝ}(Z)`). -/
theorem mutualInfoRV_le_ofReal_shannonEntropyRVReal {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {Z : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV Z Y P ≤
      ENNReal.ofReal (InformationTheory.shannonEntropyRVReal Z P) := by
  rw [InformationTheory.mutualInfoRV_def]
  have : IsProbabilityMeasure (P.map fun ω ↦ (Z ω, Y ω)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hZ.prodMk hY) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  refine (mutualInfo_le_ofReal_shannonEntropyReal_fst _).trans_eq ?_
  rw [Measure.fst_map_prodMk₀ hZ hY, InformationTheory.shannonEntropyRVReal_def]

/-- Finiteness of `mutualInfoRV Z Y P` whenever `Z` takes values in a finite space. -/
theorem mutualInfoRV_ne_top_of_fintype_left {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {Z : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV Z Y P ≠ ∞ := by
  let _ : Fintype α := Fintype.ofFinite α
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (mutualInfoRV_le_ofReal_shannonEntropyRVReal hZ hY)

/-- Real-valued discrete-input entropy upper bound `(I_P(Z; Y))_ℝ ≤ H_{P, ℝ}(Z)` for general
measurable observations `Y : Ω → β`. -/
theorem toReal_mutualInfoRV_le_shannonEntropyRVReal {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {Z : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    (InformationTheory.mutualInfoRV Z Y P).toReal ≤ InformationTheory.shannonEntropyRVReal Z P := by
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact ENNReal.toReal_le_of_le_ofReal (InformationTheory.shannonEntropyReal_nonneg _)
    (mutualInfoRV_le_ofReal_shannonEntropyRVReal hZ hY)

private lemma map_prod_singleton_real {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {Z : Ω → α} {Y : Ω → β} {P : Measure Ω}
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (z : α) (y : β) :
    (P.map fun ω ↦ (Z ω, Y ω)).real {(z, y)} = P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) := by
  rw [Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable (hZ.prodMk hY) (measurableSet_singleton (z, y))]
  congr 2
  ext ω
  simp

/-- **Variational mutual-information lower bound (`eq:mibound`)**: for any discrete source variable
`Z : Ω → α` and general measurable rendered observation `Y : Ω → β` under a probability measure
`P`, and any measurable conditional decoder distribution `q : β → α → ℝ` (`0 ≤ q y z`,
`∑ z, q y z = 1`) that is `P`-a.e. positive on `(Y ω, Z ω)` with `P`-integrable log-likelihood,
`H(Z) + E_{Z, Y}[log q(Z | Y)] ≤ I(Z; Y)`. -/
theorem variational_mutualInfoRV_le {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {Z : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P)
    {q : β → α → ℝ}
    (hq_meas : ∀ z : α, Measurable fun y ↦ q y z)
    (hq_nonneg : ∀ y z, 0 ≤ q y z)
    (hq_sum : ∀ y, ∑ z : α, q y z = 1)
    (hq_pos : ∀ᵐ ω ∂P, 0 < q (Y ω) (Z ω))
    (hq_int : Integrable (fun ω ↦ Real.log (q (Y ω) (Z ω))) P) :
    InformationTheory.shannonEntropyRVReal Z P +
        ∫ ω, Real.log (q (Y ω) (Z ω)) ∂P ≤
      (InformationTheory.mutualInfoRV Z Y P).toReal := by
  by_cases hnonpos :
      InformationTheory.shannonEntropyRVReal Z P + ∫ ω, Real.log (q (Y ω) (Z ω)) ∂P ≤ 0
  · exact hnonpos.trans ENNReal.toReal_nonneg
  have hne_top : InformationTheory.mutualInfoRV Z Y P ≠ ∞ :=
    mutualInfoRV_ne_top_of_fintype_left hZ hY
  rw [← ENNReal.ofReal_le_iff_le_toReal hne_top]
  set ρ : Measure (α × β) := P.map fun ω ↦ (Z ω, Y ω)
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hZ.prodMk hY) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hρ_fst : ρ.fst = P.map Z := Measure.fst_map_prodMk₀ hZ hY
  let pZ : α → ℝ := fun z ↦ ρ.fst.real {z}
  let s : Set (α × β) := {p : α × β | 0 < pZ p.1 ∧ 0 < q p.2 p.1}
  let f : α × β → ℝ := fun p ↦ Real.log (q p.2 p.1) - Real.log (pZ p.1)
  have hq_pair_meas : Measurable fun p : α × β ↦ q p.2 p.1 := by
    classical
    have heq : (fun p : α × β ↦ q p.2 p.1) =
        fun p : α × β ↦ ∑ z : α, if p.1 = z then q p.2 z else 0 := by
      ext ⟨z₀, y₀⟩; simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun z _ ↦ ?_
    exact Measurable.ite ((measurableSet_singleton z).preimage measurable_fst)
      ((hq_meas z).comp measurable_snd) measurable_const
  have hs_meas : MeasurableSet s := by
    have hs1 : MeasurableSet {p : α × β | 0 < pZ p.1} :=
      ((measurable_of_finite pZ).comp measurable_fst) measurableSet_Ioi
    have hs2 : MeasurableSet {p : α × β | 0 < q p.2 p.1} := hq_pair_meas measurableSet_Ioi
    exact hs1.inter hs2
  have hf_meas : Measurable f :=
    (Real.measurable_log.comp hq_pair_meas).sub
      (Real.measurable_log.comp ((measurable_of_finite pZ).comp measurable_fst))
  have hα_ne : (Finset.univ : Finset α).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
    have huniv : (Set.univ : Set Ω) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω _ ↦ h.false (Z ω)
    have h1 : (1 : ℝ≥0∞) = 0 := by rw [← measure_univ (μ := P), huniv, measure_empty]
    exact one_ne_zero h1
  have hs_ae : ∀ᵐ p ∂ρ, p ∈ s := by
    change ∀ᵐ p ∂(P.map fun ω ↦ (Z ω, Y ω)), 0 < pZ p.1 ∧ 0 < q p.2 p.1
    rw [ae_map_iff (hZ.prodMk hY) hs_meas]
    have hpZ_ae : ∀ᵐ ω ∂P, 0 < pZ (Z ω) := by
      have hnull : P (⋃ z : α, if pZ z = 0 then Z ⁻¹' {z} else ∅) = 0 := by
        rw [measure_iUnion_null_iff]
        intro z
        split_ifs with hz
        · have hzero : (P.map Z).real {z} = 0 := by simpa [pZ, hρ_fst] using hz
          rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hzero
          have hmap0 : (P.map Z) {z} = 0 := hzero.resolve_right (measure_ne_top _ _)
          rwa [Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton z)] at hmap0
        · simp
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) hnull
      simp only [Set.mem_ofPred_eq, not_lt] at hω
      have hpZ_le : pZ (Z ω) = 0 := le_antisymm hω measureReal_nonneg
      rw [Set.mem_iUnion]
      exact ⟨Z ω, by simp [hpZ_le]⟩
    filter_upwards [hpZ_ae, hq_pos] with ω h1 h2
    exact ⟨h1, h2⟩
  have hlogpZ_int : Integrable (fun ω ↦ Real.log (pZ (Z ω))) P := by
    let C : ℝ := (Finset.univ : Finset α).sup' hα_ne fun z ↦ |Real.log (pZ z)|
    refine Integrable.of_bound
      ((Real.measurable_log.comp (measurable_of_finite pZ)).comp_aemeasurable
        hZ).aestronglyMeasurable
      C (ae_of_all _ fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using Finset.le_sup' (fun z ↦ |Real.log (pZ z)|)
      (Finset.mem_univ (Z ω))
  have hf_comp_int : Integrable (fun ω ↦ f (Z ω, Y ω)) P := hq_int.sub hlogpZ_int
  have hf_int : Integrable f ρ :=
    (integrable_map_measure hf_meas.aestronglyMeasurable (hZ.prodMk hY)).mpr hf_comp_int
  have hlogpZ_integral : ∫ ω, Real.log (pZ (Z ω)) ∂P =
      -InformationTheory.shannonEntropyRVReal Z P := by
    have heq : ∫ ω, Real.log (pZ (Z ω)) ∂P = ∫ z, Real.log (pZ z) ∂(P.map Z) :=
      (integral_map hZ
        (Real.measurable_log.comp (measurable_of_finite pZ)).aestronglyMeasurable).symm
    rw [heq, integral_fintype Integrable.of_finite, InformationTheory.shannonEntropyRVReal_def,
      InformationTheory.shannonEntropyReal_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [smul_eq_mul, pZ, hρ_fst, Real.negMulLog]
    ring
  have hf_integral : ∫ p, f p ∂ρ =
      InformationTheory.shannonEntropyRVReal Z P + ∫ ω, Real.log (q (Y ω) (Z ω)) ∂P := by
    rw [integral_map (hZ.prodMk hY) hf_meas.aestronglyMeasurable]
    change ∫ ω, (Real.log (q (Y ω) (Z ω)) - Real.log (pZ (Z ω))) ∂P = _
    rw [integral_sub hq_int hlogpZ_int, hlogpZ_integral]
    ring
  have hexp_bdd : ∃ C : ℝ, ∀ p : α × β, ‖s.indicator (fun p ↦ Real.exp (f p)) p‖ ≤ C := by
    let M : ℝ := (Finset.univ : Finset α).sup' hα_ne fun z ↦ (pZ z)⁻¹
    refine ⟨max M 0, fun ⟨z, y⟩ ↦ ?_⟩
    rw [Real.norm_eq_abs]
    by_cases hp : (z, y) ∈ s
    · rw [Set.indicator_of_mem hp]
      rcases hp with ⟨hz_pos, hq_pos'⟩
      have hq_le : q y z ≤ 1 := by
        have hle := Finset.single_le_sum (f := fun z' ↦ q y z') (fun z' _ ↦ hq_nonneg y z')
          (Finset.mem_univ z)
        linarith [hq_sum y]
      have hexp_eq : Real.exp (f (z, y)) = q y z / pZ z := by
        dsimp only [f]
        rw [Real.exp_sub, Real.exp_log hq_pos', Real.exp_log hz_pos]
      rw [hexp_eq, abs_of_pos (div_pos hq_pos' hz_pos)]
      have hdiv_le : q y z / pZ z ≤ (pZ z)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hz_pos.le) hq_le
      exact hdiv_le.trans ((Finset.le_sup' (fun z' ↦ (pZ z')⁻¹) (Finset.mem_univ z)).trans
        (le_max_left M 0))
    · rw [Set.indicator_of_notMem hp, abs_zero]
      exact le_max_right M 0
  rcases hexp_bdd with ⟨C, hC⟩
  have hexp_int : Integrable (s.indicator fun p ↦ Real.exp (f p)) (ρ.fst.prod ρ.snd) :=
    Integrable.of_bound ((Real.measurable_exp.comp hf_meas).indicator hs_meas).aestronglyMeasurable
      C (ae_of_all _ hC)
  have hexp_slice_int : ∀ z : α,
      Integrable (fun y ↦ pZ z * s.indicator (fun p ↦ Real.exp (f p)) (z, y)) ρ.snd :=
    fun z ↦ (Integrable.of_bound
      (((Real.measurable_exp.comp hf_meas).indicator hs_meas).comp
        measurable_prodMk_left).aestronglyMeasurable
      C (ae_of_all _ fun y ↦ hC (z, y))).const_mul (pZ z)
  have hexp_integral_le :
      ∫ p, (s.indicator (fun p ↦ Real.exp (f p)) p - 1) ∂(ρ.fst.prod ρ.snd) ≤ 0 := by
    rw [integral_sub hexp_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      mul_one, sub_nonpos]
    have hprod_eq : ∫ p, s.indicator (fun p ↦ Real.exp (f p)) p ∂(ρ.fst.prod ρ.snd) =
        ∑ z : α, pZ z * ∫ y, (s.indicator (fun p ↦ Real.exp (f p)) (z, y)) ∂ρ.snd := by
      rw [integral_prod _ hexp_int, integral_fintype Integrable.of_finite]
      simp only [smul_eq_mul, pZ]
    have hswap : (∑ z : α, pZ z * ∫ y, s.indicator (fun p ↦ Real.exp (f p)) (z, y) ∂ρ.snd) =
        ∫ y, (∑ z : α, pZ z * s.indicator (fun p ↦ Real.exp (f p)) (z, y)) ∂ρ.snd := by
      simp_rw [← integral_const_mul]
      exact (integral_finsetSum Finset.univ fun z _ ↦ hexp_slice_int z).symm
    have hpt_le : ∀ y : β,
        (∑ z : α, pZ z * s.indicator (fun p ↦ Real.exp (f p)) (z, y)) ≤ 1 := fun y ↦ by
      calc ∑ z : α, pZ z * s.indicator (fun p ↦ Real.exp (f p)) (z, y)
        _ ≤ ∑ z : α, q y z := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            by_cases hp : (z, y) ∈ s
            · rw [Set.indicator_of_mem hp]
              rcases hp with ⟨hz_pos, hq_pos'⟩
              have hexp_eq : Real.exp (f (z, y)) = q y z / pZ z := by
                dsimp only [f]
                rw [Real.exp_sub, Real.exp_log hq_pos', Real.exp_log hz_pos]
              rw [hexp_eq, mul_div_cancel₀ _ hz_pos.ne']
            · rw [Set.indicator_of_notMem hp, mul_zero]
              exact hq_nonneg y z
        _ = 1 := hq_sum y
    rw [hprod_eq, hswap]
    have hint_sum : Integrable
        (fun y ↦ ∑ z : α, pZ z * s.indicator (fun p ↦ Real.exp (f p)) (z, y)) ρ.snd := by
      classical
      have hgen : ∀ S : Finset α, Integrable
          (fun y ↦ ∑ z ∈ S, pZ z * s.indicator (fun p ↦ Real.exp (f p)) (z, y)) ρ.snd := by
        intro S
        induction S using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact integrable_zero β ℝ ρ.snd
        | @insert z S hz ih =>
          simp only [Finset.sum_insert hz]
          exact (hexp_slice_int z).add ih
      exact hgen Finset.univ
    calc ∫ y, (∑ z : α, pZ z * s.indicator (fun p ↦ Real.exp (f p)) (z, y)) ∂ρ.snd
      _ ≤ ∫ _, (1 : ℝ) ∂ρ.snd := integral_mono hint_sum (integrable_const _) hpt_le
      _ = 1 := by simp
  have hdv := TauCeti.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv
    (μ := ρ) (ν := ρ.fst.prod ρ.snd) hs_ae hf_int hexp_int
  rw [hf_integral] at hdv
  have hle_lhs : InformationTheory.shannonEntropyRVReal Z P + ∫ ω, Real.log (q (Y ω) (Z ω)) ∂P ≤
      InformationTheory.shannonEntropyRVReal Z P + ∫ ω, Real.log (q (Y ω) (Z ω)) ∂P -
        ∫ p, (s.indicator (fun p ↦ Real.exp (f p)) p - 1) ∂(ρ.fst.prod ρ.snd) := by
    linarith
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def]
  exact (ENNReal.ofReal_le_ofReal hle_lhs).trans hdv

/-- Finite discrete specialization of `variational_mutualInfoRV_le` written as an explicit finite
sum over `(z, y) : α × β`. -/
theorem variational_mutualInfoRV_le_fintype {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {Z : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P)
    {q : β → α → ℝ} (hq_nonneg : ∀ y z, 0 ≤ q y z) (hq_sum : ∀ y, ∑ z : α, q y z = 1)
    (hsupp : ∀ y z, q y z = 0 → P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) = 0) :
    InformationTheory.shannonEntropyRVReal Z P +
        ∑ z : α, ∑ y : β, P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) * Real.log (q y z) ≤
      (InformationTheory.mutualInfoRV Z Y P).toReal := by
  have hq_meas : ∀ z : α, Measurable fun y : β ↦ q y z := fun _ ↦ measurable_of_finite _
  have hq_pos : ∀ᵐ ω ∂P, 0 < q (Y ω) (Z ω) := by
    have hnull : P (⋃ p : α × β, if q p.2 p.1 = 0 then Z ⁻¹' {p.1} ∩ Y ⁻¹' {p.2} else ∅) = 0 := by
      rw [measure_iUnion_null_iff]
      rintro ⟨z, y⟩
      split_ifs with hq0
      · have h0 := hsupp y z hq0
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top _ _)
      · simp
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hnull
    simp only [Set.mem_ofPred_eq, not_lt] at hω
    have hq0 : q (Y ω) (Z ω) = 0 := le_antisymm hω (hq_nonneg _ _)
    rw [Set.mem_iUnion]
    refine ⟨(Z ω, Y ω), ?_⟩
    simp [hq0]
  have hq_int : Integrable (fun ω ↦ Real.log (q (Y ω) (Z ω))) P := by
    have hne : (Finset.univ : Finset (α × β)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
      have huniv : (Set.univ : Set Ω) = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω _ ↦ h.false (Z ω, Y ω)
      have h1 : (1 : ℝ≥0∞) = 0 := by rw [← measure_univ (μ := P), huniv, measure_empty]
      exact one_ne_zero h1
    let C : ℝ := (Finset.univ : Finset (α × β)).sup' hne fun p ↦ |Real.log (q p.2 p.1)|
    refine Integrable.of_bound
      ((Real.measurable_log.comp
        (measurable_of_finite fun p : β × α ↦ q p.1 p.2)).comp_aemeasurable
        (hY.prodMk hZ)).aestronglyMeasurable
      C (ae_of_all _ fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using Finset.le_sup' (fun p : α × β ↦ |Real.log (q p.2 p.1)|)
      (Finset.mem_univ (Z ω, Y ω))
  have hint_eq : ∫ ω, Real.log (q (Y ω) (Z ω)) ∂P =
      ∑ z : α, ∑ y : β, P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) * Real.log (q y z) := by
    have hmap : ∫ ω, Real.log (q (Y ω) (Z ω)) ∂P =
        ∫ p : α × β, Real.log (q p.2 p.1) ∂(P.map fun ω ↦ (Z ω, Y ω)) :=
      (integral_map (hZ.prodMk hY)
        (Real.measurable_log.comp
          (measurable_of_finite fun p : α × β ↦ q p.2 p.1)).aestronglyMeasurable).symm
    rw [hmap, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_eq_mul, map_prod_singleton_real hZ hY z y]
  rw [← hint_eq]
  exact variational_mutualInfoRV_le hZ hY hq_meas hq_nonneg hq_sum hq_pos hq_int

/-- **Normalized information score (`eq:infoscore`)**: the fraction `(h_sig - h_cond) / h_sig`
of source entropy delivered by the rendered channel. -/
@[expose] noncomputable def normalizedInfoScore (h_sig h_cond : ℝ) : ℝ :=
  (h_sig - h_cond) / h_sig

/-- Definitional unfolding of `normalizedInfoScore`. -/
theorem normalizedInfoScore_def (h_sig h_cond : ℝ) :
    normalizedInfoScore h_sig h_cond = (h_sig - h_cond) / h_sig := rfl

/-- Nonnegativity of `normalizedInfoScore` when `0 < h_sig` and `h_cond ≤ h_sig`. -/
theorem normalizedInfoScore_nonneg {h_sig h_cond : ℝ} (hsig : 0 < h_sig) (hle : h_cond ≤ h_sig) :
    0 ≤ normalizedInfoScore h_sig h_cond :=
  div_nonneg (sub_nonneg.mpr hle) hsig.le

/-- Upper bound `normalizedInfoScore h_sig h_cond ≤ 1` when `0 < h_sig` and `0 ≤ h_cond`. -/
theorem normalizedInfoScore_le_one {h_sig h_cond : ℝ} (hsig : 0 < h_sig) (hcond : 0 ≤ h_cond) :
    normalizedInfoScore h_sig h_cond ≤ 1 :=
  (div_le_one hsig).mpr (by linarith)

/-- The normalized information score lies in `[0, 1]` whenever `0 < h_sig` and
`0 ≤ h_cond ≤ h_sig`. -/
theorem normalizedInfoScore_mem_Icc {h_sig h_cond : ℝ} (hsig : 0 < h_sig)
    (hcond : 0 ≤ h_cond) (hle : h_cond ≤ h_sig) :
    normalizedInfoScore h_sig h_cond ∈ Icc 0 1 :=
  ⟨normalizedInfoScore_nonneg hsig hle, normalizedInfoScore_le_one hsig hcond⟩

/-- For discrete random variables `(S_rv, Y_rv)` with `0 < H(S_rv)`, the normalized information
score `normalizedInfoScore (H(S_rv)) (H(S_rv | Y_rv))` equals `I(S_rv; Y_rv) / H(S_rv)` and lies
in `[0, 1]`. -/
theorem normalizedInfoScore_rv_mem_Icc {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {S_rv : Ω → α} {Y_rv : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S_rv P) (hY : AEMeasurable Y_rv P)
    (hpos : 0 < InformationTheory.shannonEntropyRVReal S_rv P) :
    normalizedInfoScore (InformationTheory.shannonEntropyRVReal S_rv P)
        (InformationTheory.condEntropyRVReal S_rv Y_rv P) =
      (InformationTheory.mutualInfoRV S_rv Y_rv P).toReal /
        InformationTheory.shannonEntropyRVReal S_rv P ∧
      normalizedInfoScore (InformationTheory.shannonEntropyRVReal S_rv P)
        (InformationTheory.condEntropyRVReal S_rv Y_rv P) ∈ Icc 0 1 := by
  refine ⟨?_, normalizedInfoScore_mem_Icc hpos
    (InformationTheory.condEntropyRVReal_nonneg S_rv Y_rv P)
    (InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal hS hY)⟩
  rw [normalizedInfoScore_def, InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hS hY]

/-- For discrete source `S_rv : Ω → α` and general measurable observation `Y_rv : Ω → β` with
`0 < H(S_rv)`, the normalized information score `I(S_rv; Y_rv) / H(S_rv)` lies in `[0, 1]`. -/
theorem mutualInfoRV_div_shannonEntropyRVReal_mem_Icc {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {S_rv : Ω → α} {Y_rv : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S_rv P) (hY : AEMeasurable Y_rv P)
    (hpos : 0 < InformationTheory.shannonEntropyRVReal S_rv P) :
    (InformationTheory.mutualInfoRV S_rv Y_rv P).toReal /
        InformationTheory.shannonEntropyRVReal S_rv P ∈ Icc 0 1 := by
  have hle : (InformationTheory.mutualInfoRV S_rv Y_rv P).toReal ≤
      InformationTheory.shannonEntropyRVReal S_rv P :=
    toReal_mutualInfoRV_le_shannonEntropyRVReal hS hY
  exact ⟨div_nonneg ENNReal.toReal_nonneg hpos.le, (div_le_one hpos).mpr hle⟩

end VisualChannel

section DataProcessingAndFano

private lemma mutualInfoRV_const_right_eq_zero {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) :
    InformationTheory.mutualInfoRV X (fun _ : Ω ↦ ()) P = 0 :=
  (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX aemeasurable_const).2
    (indepFun_const_right X ())

/-- **Pipeline data-processing inequality (`eq:dpi`)**: along the Markov chain
`S_rv → V_rv → Y_rv → S_hat`, encoded by `I(S_rv; Y_rv | V_rv) = 0` and
`I((S_rv, V_rv); S_hat | Y_rv) = 0`, mutual information contracts across every stage:
`I(S_rv; S_hat) ≤ I(S_rv; Y_rv) ≤ I(S_rv; V_rv) ≤ H(S_rv)`. -/
theorem pipeline_data_processing {Ω S V Y S_hat : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [Finite S] [MeasurableSingletonClass S]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace S_hat] [StandardBorelSpace S_hat] [Nonempty S_hat]
    {S_rv : Ω → S} {V_rv : Ω → V} {Y_rv : Ω → Y} {S_hat : Ω → S_hat}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S_rv P) (hV : AEMeasurable V_rv P)
    (hY : AEMeasurable Y_rv P) (hS_hat : AEMeasurable S_hat P)
    (h_markov₁ : InformationTheory.condMutualInfoRV S_rv Y_rv V_rv P = 0)
    (h_markov₂ :
      InformationTheory.condMutualInfoRV (fun ω ↦ (S_rv ω, V_rv ω)) S_hat Y_rv P = 0) :
    InformationTheory.mutualInfoRV S_rv S_hat P ≤
        InformationTheory.mutualInfoRV S_rv Y_rv P ∧
      InformationTheory.mutualInfoRV S_rv Y_rv P ≤
        InformationTheory.mutualInfoRV S_rv V_rv P ∧
      InformationTheory.mutualInfoRV S_rv V_rv P ≤
        InformationTheory.shannonEntropyRV S_rv P := by
  let _ : Fintype S := Fintype.ofFinite S
  have h_markov₂' : InformationTheory.condMutualInfoRV S_rv S_hat Y_rv P = 0 := by
    have hle := InformationTheory.condMutualInfoRV_comp_left_le
      (hS.prodMk hV) hS_hat hY (f := fun p : (S × V) × Y ↦ p.1.1) measurable_fst.fst
    rw [h_markov₂] at hle
    exact le_antisymm hle zero_le
  have h_stage1 :
      InformationTheory.mutualInfoRV S_rv S_hat P ≤
        InformationTheory.mutualInfoRV S_rv Y_rv P := by
    have hchain := InformationTheory.mutualInfoRV_prod_right_eq_add hS hS_hat hY
    rw [h_markov₂', add_zero] at hchain
    rw [← hchain]
    exact InformationTheory.mutualInfoRV_comp_le
      hS (hS_hat.prodMk hY) measurable_id measurable_fst
  have h_stage2 :
      InformationTheory.mutualInfoRV S_rv Y_rv P ≤
        InformationTheory.mutualInfoRV S_rv V_rv P := by
    have hchain := InformationTheory.mutualInfoRV_prod_right_eq_add hS hY hV
    rw [h_markov₁, add_zero] at hchain
    rw [← hchain]
    exact InformationTheory.mutualInfoRV_comp_le
      hS (hY.prodMk hV) measurable_id measurable_fst
  have h_stage3 :
      InformationTheory.mutualInfoRV S_rv V_rv P ≤
        InformationTheory.shannonEntropyRV S_rv P := by
    let Z₀ : Ω → Unit := fun _ ↦ ()
    have hZ₀ : AEMeasurable Z₀ P := aemeasurable_const
    have hchain := InformationTheory.mutualInfoRV_prod_right_eq_add hS hV hZ₀
    have hcomp :
        InformationTheory.mutualInfoRV S_rv V_rv P ≤
          InformationTheory.mutualInfoRV S_rv (fun ω ↦ (V_rv ω, Z₀ ω)) P :=
      InformationTheory.mutualInfoRV_comp_le hS (hV.prodMk hZ₀)
        measurable_id measurable_fst
    rw [hchain, mutualInfoRV_const_right_eq_zero hS, zero_add] at hcomp
    have hbound := InformationTheory.condMutualInfoRV_le_ofReal_shannonEntropyRVReal
      hS hV hZ₀
    have : IsProbabilityMeasure (P.map S_rv) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hS MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    have hsh :
        ENNReal.ofReal (InformationTheory.shannonEntropyRVReal S_rv P) =
          InformationTheory.shannonEntropyRV S_rv P := by
      rw [InformationTheory.shannonEntropyRV_def, InformationTheory.shannonEntropyRVReal_def,
        InformationTheory.shannonEntropy_eq_ofReal_shannonEntropyReal]
    exact hcomp.trans (hbound.trans_eq hsh)
  exact ⟨h_stage1, h_stage2, h_stage3⟩

/-- **Inverse binary entropy** `H_b⁻¹(h)` on `[0, 1/2]`, defined as
`sSup {p ∈ [0, 1/2] | Real.binEntropy p ≤ h}`. -/
@[expose] noncomputable def invBinEntropy (h : ℝ) : ℝ :=
  sSup {p ∈ Icc (0 : ℝ) 2⁻¹ | Real.binEntropy p ≤ h}

/-- Definitional unfolding of `invBinEntropy`. -/
theorem invBinEntropy_def (h : ℝ) :
    invBinEntropy h = sSup {p ∈ Icc (0 : ℝ) 2⁻¹ | Real.binEntropy p ≤ h} := rfl

/-- For `0 ≤ h`, `invBinEntropy h` lies in `[0, 1/2]`. -/
theorem invBinEntropy_mem_Icc {h : ℝ} (hh : 0 ≤ h) :
    invBinEntropy h ∈ Icc (0 : ℝ) 2⁻¹ := by
  let S : Set ℝ := {p ∈ Icc (0 : ℝ) 2⁻¹ | Real.binEntropy p ≤ h}
  have hne : S.Nonempty := ⟨0, ⟨⟨le_rfl, by norm_num⟩, by simpa using hh⟩⟩
  have hbdd : BddAbove S := ⟨2⁻¹, fun _ hp ↦ hp.1.2⟩
  have hclosed : IsClosed S :=
    isClosed_Icc.inter (isClosed_Iic.preimage Real.binEntropy_continuous)
  exact (hclosed.csSup_mem hne hbdd).1

/-- For `h ∈ [0, log 2]`, `Real.binEntropy (invBinEntropy h) = h`. -/
theorem binEntropy_invBinEntropy {h : ℝ} (hh : h ∈ Icc 0 (Real.log 2)) :
    Real.binEntropy (invBinEntropy h) = h := by
  let S : Set ℝ := {p ∈ Icc (0 : ℝ) 2⁻¹ | Real.binEntropy p ≤ h}
  have hne : S.Nonempty := ⟨0, ⟨⟨le_rfl, by norm_num⟩, by simpa using hh.1⟩⟩
  have hbdd : BddAbove S := ⟨2⁻¹, fun _ hp ↦ hp.1.2⟩
  have hclosed : IsClosed S :=
    isClosed_Icc.inter (isClosed_Iic.preimage Real.binEntropy_continuous)
  have hmem : invBinEntropy h ∈ S := hclosed.csSup_mem hne hbdd
  have hivt : h ∈ Real.binEntropy '' Icc 0 2⁻¹ := by
    refine intermediate_value_Icc (by norm_num) Real.binEntropy_continuous.continuousOn ?_
    simpa [Real.binEntropy_zero, Real.binEntropy_two_inv] using hh
  rcases hivt with ⟨p₀, hp₀, hp₀_eq⟩
  have hp₀_mem : p₀ ∈ S := ⟨hp₀, hp₀_eq.le⟩
  have hp₀_le : p₀ ≤ invBinEntropy h := le_csSup hbdd hp₀_mem
  have hge : h ≤ Real.binEntropy (invBinEntropy h) := by
    calc
      h = Real.binEntropy p₀ := hp₀_eq.symm
      _ ≤ Real.binEntropy (invBinEntropy h) :=
        Real.binEntropy_strictMonoOn.monotoneOn hp₀ hmem.1 hp₀_le
  exact le_antisymm hmem.2 hge

/-- Inversion monotonicity: if `h ∈ [0, log 2]`, `p ∈ [0, 1]`, and `h ≤ Real.binEntropy p`, then
`invBinEntropy h ≤ p`. -/
theorem invBinEntropy_le_of_le_binEntropy {h p : ℝ} (hh : h ∈ Icc 0 (Real.log 2))
    (hp : p ∈ Icc 0 1) (hle : h ≤ Real.binEntropy p) :
    invBinEntropy h ≤ p := by
  have hmem := invBinEntropy_mem_Icc hh.1
  rcases le_or_gt p 2⁻¹ with hp_half | hp_gt
  · have hbin : Real.binEntropy (invBinEntropy h) ≤ Real.binEntropy p := by
      rwa [binEntropy_invBinEntropy hh]
    exact (Real.binEntropy_strictMonoOn.le_iff_le hmem ⟨hp.1, hp_half⟩).mp hbin
  · exact hmem.2.trans hp_gt.le

/-- **Uninverted general-observation binary Fano entropy bound (`sec:experiments`)**: for any
binary apartness bit `σ : Ω → Bool`, general measurable rendered observations `Y_rv : Ω → Y`,
and measurable decoder `σ_hat : Y → Bool`,
`H(σ) - I(σ; Y_rv) ≤ H_b(P(σ_hat(Y_rv) ≠ σ))`. -/
theorem binary_apartness_bit_fano_entropy {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {σ : Ω → Bool} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hσ : AEMeasurable σ P) (hY : AEMeasurable Y_rv P)
    {σ_hat : Y → Bool} (hσ_hat : Measurable σ_hat) :
    InformationTheory.shannonEntropyRVReal σ P -
        (InformationTheory.mutualInfoRV σ Y_rv P).toReal ≤
      Real.binEntropy (P.real {ω | σ_hat (Y_rv ω) ≠ σ ω}) := by
  have hdpi : InformationTheory.mutualInfoRV σ (σ_hat ∘ Y_rv) P ≤
      InformationTheory.mutualInfoRV σ Y_rv P :=
    InformationTheory.mutualInfoRV_comp_le hσ hY measurable_id hσ_hat
  have hne_top : InformationTheory.mutualInfoRV σ Y_rv P ≠ ∞ :=
    mutualInfoRV_ne_top_of_fintype_left hσ hY
  have hdpi_real : (InformationTheory.mutualInfoRV σ (σ_hat ∘ Y_rv) P).toReal ≤
      (InformationTheory.mutualInfoRV σ Y_rv P).toReal :=
    ENNReal.toReal_mono hne_top hdpi
  have hmi_eq := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    hσ (hσ_hat.comp_aemeasurable hY)
  have hfano := InformationTheory.condEntropyRVReal_le_binEntropy_of_card_two
    (U := σ) (V := σ_hat ∘ Y_rv) (gHat := id) Fintype.card_bool
    hσ (hσ_hat.comp_aemeasurable hY) measurable_id
  have herr_eq : P.real {ω | id ((σ_hat ∘ Y_rv) ω) ≠ σ ω} =
      P.real {ω | σ_hat (Y_rv ω) ≠ σ ω} := rfl
  rw [herr_eq] at hfano
  linarith

/-- **Binary apartness-bit Fano error floor (`sec:experiments`)**: for any binary apartness bit
`σ : Ω → Bool`, general measurable rendered observations `Y_rv : Ω → Y`, and any measurable
decoder `σ_hat : Y → Bool`, the bit-error probability is bounded below by
`H_b⁻¹(H(σ) - I(σ; Y_rv)) ≤ P(σ_hat(Y_rv) ≠ σ)`. -/
theorem binary_apartness_bit_fano {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {σ : Ω → Bool} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hσ : AEMeasurable σ P) (hY : AEMeasurable Y_rv P)
    {σ_hat : Y → Bool} (hσ_hat : Measurable σ_hat) :
    invBinEntropy (InformationTheory.shannonEntropyRVReal σ P -
        (InformationTheory.mutualInfoRV σ Y_rv P).toReal) ≤
      P.real {ω | σ_hat (Y_rv ω) ≠ σ ω} := by
  have hmi_le : (InformationTheory.mutualInfoRV σ Y_rv P).toReal ≤
      InformationTheory.shannonEntropyRVReal σ P :=
    toReal_mutualInfoRV_le_shannonEntropyRVReal hσ hY
  have hsh_le : InformationTheory.shannonEntropyRVReal σ P ≤ Real.log 2 := by
    have : IsProbabilityMeasure (P.map σ) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hσ MeasurableSet.univ, preimage_univ, measure_univ]⟩
    simpa [InformationTheory.shannonEntropyRVReal_def] using
      InformationTheory.shannonEntropyReal_le_log_card (P.map σ)
  have hgap_mem : InformationTheory.shannonEntropyRVReal σ P -
      (InformationTheory.mutualInfoRV σ Y_rv P).toReal ∈ Icc 0 (Real.log 2) :=
    ⟨sub_nonneg.mpr hmi_le, by
      linarith [ENNReal.toReal_nonneg (a := InformationTheory.mutualInfoRV σ Y_rv P)]⟩
  have herr_mem : P.real {ω | σ_hat (Y_rv ω) ≠ σ ω} ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, by
      have hm := measureReal_mono (μ := P) (Set.subset_univ {ω | σ_hat (Y_rv ω) ≠ σ ω})
      rwa [probReal_univ] at hm⟩
  exact invBinEntropy_le_of_le_binEntropy hgap_mem herr_mem
    (binary_apartness_bit_fano_entropy hσ hY hσ_hat)

/-- **Normalized information-score form of `binary_apartness_bit_fano` (`sec:experiments`)**:
when `0 < H(σ)`, letting `IS = I(σ; Y_rv) / H(σ)`, every measurable decoder `σ_hat : Y → Bool`
incurs bit-error probability at least `H_b⁻¹((1 - IS) * H(σ))`. -/
theorem binary_apartness_bit_fano_infoScore {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {σ : Ω → Bool} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hσ : AEMeasurable σ P) (hY : AEMeasurable Y_rv P)
    (hpos : 0 < InformationTheory.shannonEntropyRVReal σ P)
    {σ_hat : Y → Bool} (hσ_hat : Measurable σ_hat) :
    let infoScore :=
      (InformationTheory.mutualInfoRV σ Y_rv P).toReal /
        InformationTheory.shannonEntropyRVReal σ P
    invBinEntropy ((1 - infoScore) * InformationTheory.shannonEntropyRVReal σ P) ≤
      P.real {ω | σ_hat (Y_rv ω) ≠ σ ω} := by
  dsimp only
  have hrewrite :
      (1 - (InformationTheory.mutualInfoRV σ Y_rv P).toReal /
          InformationTheory.shannonEntropyRVReal σ P) *
        InformationTheory.shannonEntropyRVReal σ P =
      InformationTheory.shannonEntropyRVReal σ P -
        (InformationTheory.mutualInfoRV σ Y_rv P).toReal := by
    field_simp [hpos.ne']
  rw [hrewrite]
  exact binary_apartness_bit_fano hσ hY hσ_hat

end DataProcessingAndFano

end Papers.arxiv_2606_18486
