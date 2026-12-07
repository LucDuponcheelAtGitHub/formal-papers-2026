module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Pitcho, "On the existence of
   Markovian measures on continuous paths", arXiv:2605.29036v2 (v4),
   https://arxiv.org/abs/2605.29036. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2605_29036.VagueRadon

import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
import PaperLib.MeasureTheory.Constructions.OpenSection
import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Compact-Exhaustion Vague Compactness and Disintegration of Radon Measures

Counterexample and interior-bound repair for vague compactness on σ-compact spaces via compact
exhaustions, together with existence, almost-everywhere uniqueness, pushforward functoriality, and
Borel range-selection refinement for disintegrations of Radon measures.

## Main declarations

- **Exhaustion counterexample & repaired vague compactness**: `realSymmetricExhaustion`,
  `not_isClosed_vagueRadon_exhaustion_eq`, `not_isCompact_vagueRadon_exhaustion_eq`,
  `not_isCompact_vagueProb_exhaustion_eq`,
  `exists_subseq_vague_tendsto_of_exhaustion_interior_le`,
  `isClosed_vagueRadon_exhaustion_interior_le`, `isCompact_vagueRadon_exhaustion_interior_le`,
  `isCompact_closure_vagueRadon_of_bdd`, `isCompact_vagueRadon_of_isClosed_of_bdd`.
- **Disintegration of Radon measures**: `IsRadonDisintegration`,
  `IsRadonDisintegration.bind_eq`, `IsRadonDisintegration.lintegral_eq`,
  `IsRadonDisintegration.integral_eq`, `IsRadonDisintegration.map_eq`,
  `IsRadonDisintegration.map`, `exists_isRadonDisintegration`, `IsRadonDisintegration.ae_eq`,
  `exists_borel_section_on_range`, `exists_isRadonDisintegration_on_range`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`).

- Section `\label{subsec_vague_compact}`: counterexamples
  `not_isCompact_vagueRadon_exhaustion_eq`, `not_isCompact_vagueProb_exhaustion_eq` and repaired
  compactness criteria `isCompact_vagueRadon_exhaustion_interior_le`,
  `isCompact_vagueRadon_of_isClosed_of_bdd`.
- Section `\label{subsec_disint}`: `IsRadonDisintegration`, `IsRadonDisintegration.integral_eq`,
  `IsRadonDisintegration.map`, `exists_isRadonDisintegration`,
  `IsRadonDisintegration.ae_eq`, `exists_borel_section_on_range`,
  `exists_isRadonDisintegration_on_range`.

## Formalization Notes

- In `markov_measure_v4.tex`, `{ν ∈ M(X) : ∀ k, ν(A_k) = M_k}` for a
  compact exhaustion `(A_k)` is stated to be vaguely closed and compact. On `ℝ` with
  `A_k = [-(k + 1), k + 1]`, mass at `1 + 1 / (n + 2)` escapes `A_0 = [-1, 1]` for all `n` while
  converging vaguely to mass at `1 ∈ A_0`, refuting closedness and compactness both in
  `VagueRadon ℝ` (`not_isCompact_vagueRadon_exhaustion_eq`) and in `VagueProb ℝ` with `M_k > 0`
  (`not_isCompact_vagueProb_exhaustion_eq`). Replacing equality on `A_k` by upper bounds on
  `interior (A_k)` yields a closed vaguely compact set
  (`isCompact_vagueRadon_exhaustion_interior_le`), and any vaguely closed subset uniformly bounded
  on each `A_k` is vaguely compact (`isCompact_vagueRadon_of_isClosed_of_bdd`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Uniformity

/-! ### 1. Exhaustion Counterexample and Repaired Vague Compactness -/

section ExhaustionCompactness

/-- Symmetric compact exhaustion `k ↦ [-(k + 1), k + 1]` on `ℝ`. -/
def realSymmetricExhaustion : CompactExhaustion ℝ where
  toFun k := Icc (-(k + 1 : ℝ)) (k + 1)
  isCompact' _ := isCompact_Icc
  subset_interior_succ' k x hx := by
    rw [interior_Icc]; push_cast at *; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  iUnion_eq' := by
    ext x; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    exact ⟨k, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

theorem realSymmetricExhaustion_def (k : ℕ) :
    realSymmetricExhaustion k = Icc (-(k + 1 : ℝ)) (k + 1) := rfl

@[simp] theorem realSymmetricExhaustion_apply (k : ℕ) :
    realSymmetricExhaustion k = Icc (-(k + 1 : ℝ)) (k + 1) := rfl

private lemma tendsto_one_add_inv_nat :
    Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp [one_div]; ring
  simpa using tendsto_const_nhds.add h0

private lemma one_add_inv_notMem_zero (n : ℕ) :
    1 + (1 : ℝ) / ((n : ℝ) + 2) ∉ realSymmetricExhaustion 0 := by
  rw [realSymmetricExhaustion_def]; intro h; simp only [Nat.cast_zero, zero_add] at h
  have : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
  linarith [h.2]

private lemma one_add_inv_mem_succ (n m : ℕ) :
    1 + (1 : ℝ) / ((n : ℝ) + 2) ∈ realSymmetricExhaustion (m + 1) := by
  rw [realSymmetricExhaustion_def]
  have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
  have hle1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  push_cast; exact ⟨by linarith, by linarith⟩

/-- Prescribing exact masses `ν(A_k) = M_k` along `realSymmetricExhaustion` does not define a
vaguely closed subset of `VagueRadon ℝ`. -/
theorem not_isClosed_vagueRadon_exhaustion_eq :
    ¬ IsClosed {ν : VagueRadon ℝ |
      ∀ k : ℕ, ν.toMeasure (realSymmetricExhaustion k) = if k = 0 then 0 else 1} := by
  intro hcl
  let x : ℕ → ℝ := fun n ↦ 1 + (1 : ℝ) / ((n : ℝ) + 2)
  let ν : ℕ → VagueRadon ℝ := fun n ↦ VagueRadon.ofMeasure (Measure.dirac (x n))
  have hν_mem : ∀ n, ν n ∈ {ν : VagueRadon ℝ |
      ∀ k : ℕ, ν.toMeasure (realSymmetricExhaustion k) = if k = 0 then 0 else 1} := fun n k ↦ by
    simp only [ν, VagueRadon.toMeasure_ofMeasure]
    rw [Measure.dirac_apply' _ (realSymmetricExhaustion.isCompact k).isClosed.measurableSet]
    cases k with
    | zero => rw [indicator_of_notMem (one_add_inv_notMem_zero n)]; simp
    | succ m => rw [indicator_of_mem (one_add_inv_mem_succ n m)]; simp
  have hν_lim : Tendsto ν atTop (𝓝 (VagueRadon.ofMeasure (Measure.dirac (1 : ℝ)))) := by
    rw [VagueRadon.tendsto_iff]; intro Φ
    have hlim : Tendsto (fun n ↦ Φ (x n)) atTop (𝓝 (Φ 1)) :=
      (Φ.continuous.tendsto 1).comp tendsto_one_add_inv_nat
    simpa [ν, integral_dirac] using hlim
  have hlim_mem := hcl.mem_of_tendsto hν_lim (Eventually.of_forall hν_mem) 0
  simp only [VagueRadon.toMeasure_ofMeasure, ↓reduceIte] at hlim_mem
  rw [Measure.dirac_apply' _ (realSymmetricExhaustion.isCompact 0).isClosed.measurableSet,
    indicator_of_mem (by rw [realSymmetricExhaustion_def]; norm_num)] at hlim_mem
  exact one_ne_zero hlim_mem

/-- Prescribing exact masses `ν(A_k) = M_k` along `realSymmetricExhaustion` does not define a
vaguely compact subset of `VagueRadon ℝ`. -/
theorem not_isCompact_vagueRadon_exhaustion_eq :
    ¬ IsCompact {ν : VagueRadon ℝ |
      ∀ k : ℕ, ν.toMeasure (realSymmetricExhaustion k) = if k = 0 then 0 else 1} :=
  fun hc ↦ not_isClosed_vagueRadon_exhaustion_eq hc.isClosed

/-- Even inside `VagueProb ℝ` with strictly positive masses `M_0 = 1 / 2` and `M_{k+1} = 1`,
prescribing `ν(A_k) = M_k` fails to be vaguely compact. -/
theorem not_isCompact_vagueProb_exhaustion_eq :
    ¬ IsCompact {ν : VagueProb ℝ |
      ∀ k : ℕ, ν.toMeasure (realSymmetricExhaustion k) =
        if k = 0 then (1 / 2 : ℝ≥0∞) else 1} := by
  intro hc
  let x : ℕ → ℝ := fun n ↦ 1 + (1 : ℝ) / ((n : ℝ) + 2)
  have hprob (y : ℝ) : IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac y) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  let mkProb (y : ℝ) : VagueProb ℝ :=
    let _ := hprob y
    VagueProb.ofMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac y)
  have hmk_eq (y : ℝ) : (mkProb y).toMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac y := rfl
  let ν : ℕ → VagueProb ℝ := fun n ↦ mkProb (x n)
  have h0_mem (k : ℕ) : (0 : ℝ) ∈ realSymmetricExhaustion k := by
    rw [realSymmetricExhaustion_def]; exact ⟨by linarith, by linarith⟩
  have hν_mem : ∀ n, ν n ∈ {ν : VagueProb ℝ |
      ∀ k : ℕ, ν.toMeasure (realSymmetricExhaustion k) =
        if k = 0 then (1 / 2 : ℝ≥0∞) else 1} := fun n k ↦ by
    simp only [ν, hmk_eq, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [Measure.dirac_apply' _ (realSymmetricExhaustion.isCompact k).isClosed.measurableSet,
      Measure.dirac_apply' _ (realSymmetricExhaustion.isCompact k).isClosed.measurableSet,
      indicator_of_mem (h0_mem k)]
    cases k with
    | zero => rw [indicator_of_notMem (one_add_inv_notMem_zero n)]; simp
    | succ m =>
      rw [indicator_of_mem (one_add_inv_mem_succ n m)]; simp [ENNReal.inv_two_add_inv_two]
  have hν_lim : Tendsto ν atTop (𝓝 (mkProb 1)) := by
    rw [VagueProb.tendsto_iff]; intro Φ
    have hint (y : ℝ) : ∫ z, Φ z ∂(mkProb y).toMeasure = (1 / 2 : ℝ) * Φ 0 + (1 / 2 : ℝ) * Φ y := by
      have hne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      rw [hmk_eq, integral_add_measure (Φ.integrable.smul_measure hne)
        (Φ.integrable.smul_measure hne), integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]; norm_num
    simp only [ν, hint]
    exact tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((Φ.continuous.tendsto 1).comp tendsto_one_add_inv_nat))
  have hlim_mem := hc.isClosed.mem_of_tendsto hν_lim (Eventually.of_forall hν_mem) 0
  simp only [hmk_eq, ↓reduceIte, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul] at hlim_mem
  rw [Measure.dirac_apply' _ (realSymmetricExhaustion.isCompact 0).isClosed.measurableSet,
    Measure.dirac_apply' _ (realSymmetricExhaustion.isCompact 0).isClosed.measurableSet,
    indicator_of_mem (h0_mem 0), indicator_of_mem (by rw [realSymmetricExhaustion_def]; norm_num)]
    at hlim_mem
  simp only [Pi.one_apply, mul_one, one_div, ENNReal.inv_two_add_inv_two] at hlim_mem
  have hreal := congrArg ENNReal.toReal hlim_mem; norm_num at hreal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private lemma abs_sub_three_le' (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |d - c| := by
  have h1 := abs_sub_le a b d; have h2 := abs_sub_le b c d; rw [abs_sub_comm c d] at h2; linarith

/-- Sequential vague compactness under interior compact-exhaustion bounds: if
`μ n (interior (A k)) ≤ M k < ⊤` for all `k` and `n`, then a subsequence converges vaguely to a
regular measure `ν` satisfying `ν (interior (A k)) ≤ M k` for all `k`. -/
theorem exists_subseq_vague_tendsto_of_exhaustion_interior_le
    (A : CompactExhaustion X) {M : ℕ → ℝ≥0∞} (hM : ∀ k, M k ≠ ⊤)
    (μ : ℕ → Measure X) (hμ : ∀ k n, μ n (interior (A k)) ≤ M k) :
    ∃ (ν : Measure X) (φ : ℕ → ℕ),
      ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (∀ k, ν (interior (A k)) ≤ M k) ∧ StrictMono φ ∧
      ∀ f : C_c(X, ℝ), Tendsto (fun n ↦ ∫ x, f x ∂(μ (φ n))) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hfin (n : ℕ) : IsFiniteMeasureOnCompacts (μ n) := ⟨fun K hK ↦ by
    obtain ⟨m, hm⟩ := A.exists_superset_of_isCompact hK
    exact (measure_mono (hm.trans (A.subset_interior_succ m))).trans_lt
      (lt_of_le_of_lt (hμ (m + 1) n) (hM (m + 1)).lt_top)⟩
  obtain ⟨D, hD⟩ := exists_countable_dense_compactlySupported (α := X)
  choose m_k hm_k using fun k ↦ A.exists_superset_of_isCompact (D k).hasCompactSupport
  let C : ℕ → ℝ := fun k ↦ (M (m_k k + 1)).toReal * ‖(D k).toBoundedContinuousFunction‖
  have hbound (k n : ℕ) : |∫ x, D k x ∂(μ n)| ≤ C k := by
    have h0 := abs_integral_sub_le_of_tsupport_subset (μ := μ n) (A.isCompact (m_k k)) (hm_k k)
      (by rw [CompactlySupportedContinuousMap.coe_zero, tsupport_zero]; exact empty_subset _)
      fun x ↦ by
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.norm_coe_le_norm (D k).toBoundedContinuousFunction x
    have hle : (μ n (A (m_k k))).toReal ≤ (M (m_k k + 1)).toReal :=
      ENNReal.toReal_mono (hM (m_k k + 1))
        ((measure_mono (A.subset_interior_succ (m_k k))).trans (hμ (m_k k + 1) n))
    calc |∫ x, D k x ∂(μ n)|
        = |(∫ x, D k x ∂(μ n)) - (∫ x, (0 : C_c(X, ℝ)) x ∂(μ n))| := by simp
      _ ≤ ‖(D k).toBoundedContinuousFunction‖ * (μ n (A (m_k k))).toReal := h0
      _ ≤ C k := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_univ_pi fun k ↦ isCompact_Icc (a := -C k)
    (b := C k)).tendsto_subseq (x := fun n k ↦ ∫ x, D k x ∂(μ n)) fun n k _ ↦
    abs_le.mp (hbound k n)
  have hD_lim : ∀ k, Tendsto (fun n ↦ ∫ x, D k x ∂(μ (φ n))) atTop (𝓝 (L k)) :=
    tendsto_pi_nhds.mp hφ_lim
  have hcauchy (f : C_c(X, ℝ)) : CauchySeq (fun n ↦ ∫ x, f x ∂(μ (φ n))) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK, hfK, hDf⟩ := hD f
    obtain ⟨m, hm⟩ := A.exists_superset_of_isCompact hK
    let Mval : ℝ := (M (m + 1)).toReal; let δ : ℝ := ε / (3 * (Mval + 1))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨k, hkK, hk_bound⟩ := hDf δ hδ_pos
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hD_lim k).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun n hn r hr ↦ ?_⟩; rw [Real.dist_eq]
    have hK_le (j : ℕ) : (μ j K).toReal ≤ Mval := ENNReal.toReal_mono (hM (m + 1))
      ((measure_mono (hm.trans (A.subset_interior_succ m))).trans (hμ (m + 1) j))
    have herr (j : ℕ) : |(∫ x, f x ∂(μ j)) - (∫ x, D k x ∂(μ j))| ≤ ε / 3 := by
      have h1 := (abs_integral_sub_le_of_tsupport_subset hK hfK hkK hk_bound).trans
        (mul_le_mul_of_nonneg_left (hK_le j) hδ_pos.le)
      have hpos1 : Mval + 1 ≠ 0 := by positivity
      calc _ ≤ δ * Mval := h1
        _ ≤ (ε / (3 * (Mval + 1))) * (Mval + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ_pos.le
        _ = ε / 3 := by field_simp [hpos1]
    have h3 : |(∫ x, D k x ∂(μ (φ n))) - (∫ x, D k x ∂(μ (φ r)))| < ε / 3 := by
      simpa [Real.dist_eq] using hN n hn r hr
    have htri := abs_sub_three_le' (∫ x, f x ∂(μ (φ n))) (∫ x, D k x ∂(μ (φ n)))
      (∫ x, D k x ∂(μ (φ r))) (∫ x, f x ∂(μ (φ r)))
    linarith [herr (φ n), herr (φ r)]
  choose Λfun hΛlim using fun f ↦ cauchySeq_tendsto_of_complete (hcauchy f)
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := Λfun
      map_add' := fun f g ↦ tendsto_nhds_unique (hΛlim (f + g)) <| by
        have heq : (fun n ↦ ∫ x, (f + g) x ∂(μ (φ n))) =
            fun n ↦ (∫ x, f x ∂(μ (φ n))) + (∫ x, g x ∂(μ (φ n))) := by
          ext n; exact integral_add f.integrable g.integrable
        exact heq ▸ (hΛlim f).add (hΛlim g)
      map_smul' := fun c f ↦ by
        have hsmul : Tendsto (fun n ↦ ∫ x, (c • f) x ∂(μ (φ n))) atTop (𝓝 (c * Λfun f)) := by
          have heq : (fun n ↦ ∫ x, (c • f) x ∂(μ (φ n))) =
              fun n ↦ c * (∫ x, f x ∂(μ (φ n))) := by
            ext n; simpa [smul_eq_mul] using integral_const_mul c (fun x ↦ f x) (μ := μ (φ n))
          exact heq ▸ tendsto_const_nhds.mul (hΛlim f)
        simpa [smul_eq_mul] using tendsto_nhds_unique (hΛlim (c • f)) hsmul }
    fun f hf ↦ ge_of_tendsto' (hΛlim f) fun _ ↦ integral_nonneg fun x ↦ hf x
  let ν : Measure X := RealRMK.rieszMeasure Λ
  have hν_reg : ν.Regular := inferInstance
  have hν_exh (k : ℕ) : ν (interior (A k)) ≤ M k := by
    refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨K, hK_sub, hK_comp, hrK⟩ := hν_reg.innerRegular isOpen_interior r hr
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp isOpen_interior hK_sub
    let χ : C_c(X, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
    have h1 : ν K ≤ ENNReal.ofReal (Λ χ) :=
      RealRMK.rieszMeasure_le_of_eq_one Λ (fun x ↦ (hg4 x).1) hK_comp (fun x hx ↦ hg1 hx)
    have h2 : Λ χ ≤ (M k).toReal := le_of_tendsto' (hΛlim χ) fun n ↦
      (integral_le_measureReal_of_cutoff isOpen_interior.measurableSet
        (lt_of_le_of_lt (hμ k (φ n)) (hM k).lt_top).ne hg3 fun x ↦ (hg4 x).2).trans
        (ENNReal.toReal_mono (hM k) (hμ k (φ n)))
    exact hrK.trans_le (h1.trans
      ((ENNReal.ofReal_le_ofReal h2).trans (ENNReal.ofReal_toReal (hM k)).le))
  exact ⟨ν, φ, hν_reg, inferInstance, hν_exh, hφ_mono,
    fun f ↦ by rw [RealRMK.integral_rieszMeasure Λ f]; exact hΛlim f⟩

/-- Vague closedness of `{ν : VagueRadon X | ∀ k, ν(interior (A k)) ≤ M k}` by lower
semicontinuity of open-set evaluation. -/
theorem isClosed_vagueRadon_exhaustion_interior_le
    (A : CompactExhaustion X) {M : ℕ → ℝ≥0∞} (hM : ∀ k, M k ≠ ⊤) :
    IsClosed {ν : VagueRadon X | ∀ k, ν.toMeasure (interior (A k)) ≤ M k} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro ν₀ hν₀; simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hν₀
  obtain ⟨k, hk⟩ := hν₀
  obtain ⟨K, hK_sub, hK_comp, hK_gt⟩ := ν₀.regular.innerRegular isOpen_interior (M k) hk
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp isOpen_interior hK_sub
  let χ : C_c(X, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
  have hχ_gt : (M k).toReal < ∫ x, χ x ∂ν₀.toMeasure := lt_of_lt_of_le
    ((ENNReal.toReal_lt_toReal (hM k) hK_comp.measure_lt_top.ne).mpr hK_gt)
    (measureReal_le_integral_of_cutoff hK_comp hg1 fun x ↦ (hg4 x).1)
  refine mem_nhds_iff.mpr ⟨_, fun ν hν_open hν_in ↦ ?_,
    isOpen_lt continuous_const (VagueRadon.continuous_integral χ), hχ_gt⟩
  have hle : ∫ x, χ x ∂ν.toMeasure ≤ (M k).toReal :=
    (integral_le_measureReal_of_cutoff isOpen_interior.measurableSet
      (lt_of_le_of_lt (hν_in k) (hM k).lt_top).ne hg3 fun x ↦ (hg4 x).2).trans
      (ENNReal.toReal_mono (hM k) (hν_in k))
  exact absurd hν_open (not_lt_of_ge hle)

/-- Vague compactness of `{ν : VagueRadon X | ∀ k, ν(interior (A k)) ≤ M k}` for any compact
exhaustion `A` and finite sequence `M`. -/
theorem isCompact_vagueRadon_exhaustion_interior_le
    (A : CompactExhaustion X) {M : ℕ → ℝ≥0∞} (hM : ∀ k, M k ≠ ⊤) :
    IsCompact {ν : VagueRadon X | ∀ k, ν.toMeasure (interior (A k)) ≤ M k} := by
  have : MetrizableSpace {ν : VagueRadon X // ∀ k, ν.toMeasure (interior (A k)) ≤ M k} :=
    (metrizableSpace_vagueRadon_exhaustion_interior_le A hM).2.1
  rw [isCompact_iff_compactSpace]; refine CompactSpace.mk ?_; rw [isCompact_iff_isSeqCompact]
  intro u _
  obtain ⟨ν, φ, hreg, _, hν_exh, hφ_mono, hlim⟩ :=
    exists_subseq_vague_tendsto_of_exhaustion_interior_le A hM
      (fun n ↦ (u n).1.toMeasure) (fun k n ↦ (u n).2 k)
  refine ⟨⟨⟨ν, inferInstance, hreg⟩, hν_exh⟩, trivial, φ, hφ_mono, ?_⟩
  rw [tendsto_subtype_rng, VagueRadon.tendsto_iff]; exact hlim

/-- Any subset `S ⊆ VagueRadon X` uniformly bounded on each compact `A k` of a compact exhaustion
has vaguely compact closure. -/
theorem isCompact_closure_vagueRadon_of_bdd (A : CompactExhaustion X)
    {S : Set (VagueRadon X)} (hS : ∀ k, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ν ∈ S, ν.toMeasure (A k) ≤ C) :
    IsCompact (closure S) := by
  choose M hM_top hM_bdd using hS
  have hsub : S ⊆ {ν : VagueRadon X | ∀ k, ν.toMeasure (interior (A k)) ≤ M k} :=
    fun ν hν k ↦ (measure_mono interior_subset).trans (hM_bdd k ν hν)
  exact (isCompact_vagueRadon_exhaustion_interior_le A hM_top).of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isClosed_vagueRadon_exhaustion_interior_le A hM_top))

/-- Any vaguely closed subset `S ⊆ VagueRadon X` uniformly bounded on each compact `A k` of a
compact exhaustion is vaguely compact. -/
theorem isCompact_vagueRadon_of_isClosed_of_bdd (A : CompactExhaustion X)
    {S : Set (VagueRadon X)} (hS_closed : IsClosed S)
    (hS_bdd : ∀ k, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ν ∈ S, ν.toMeasure (A k) ≤ C) :
    IsCompact S :=
  hS_closed.closure_eq ▸ isCompact_closure_vagueRadon_of_bdd A hS_bdd

end ExhaustionCompactness

/-! ### 2. Disintegration of Radon Measures -/

section Disintegration

/-- A Markov kernel `κ : Kernel Y X` disintegrates `η : Measure X` with respect to `f : X → Y`
and `μ : Measure Y` if `κ y` concentrates `μ`-almost everywhere on the fiber `f ⁻¹' {y}` and
integrates against `μ` to recover `η` on all measurable sets. -/
def IsRadonDisintegration {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (η : Measure X) (μ : Measure Y) (κ : Kernel Y X) : Prop :=
  IsMarkovKernel κ ∧ (∀ᵐ y ∂μ, κ y (f ⁻¹' {y})ᶜ = 0) ∧
    ∀ B : Set X, MeasurableSet B → ∫⁻ y, κ y B ∂μ = η B

theorem isRadonDisintegration_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (η : Measure X) (μ : Measure Y) (κ : Kernel Y X) :
    IsRadonDisintegration f η μ κ =
      (IsMarkovKernel κ ∧ (∀ᵐ y ∂μ, κ y (f ⁻¹' {y})ᶜ = 0) ∧
        ∀ B : Set X, MeasurableSet B → ∫⁻ y, κ y B ∂μ = η B) := rfl

@[simp, grind =]
theorem isRadonDisintegration_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} {η : Measure X} {μ : Measure Y} {κ : Kernel Y X} :
    IsRadonDisintegration f η μ κ ↔
      IsMarkovKernel κ ∧ (∀ᵐ y ∂μ, κ y (f ⁻¹' {y})ᶜ = 0) ∧
        ∀ B : Set X, MeasurableSet B → ∫⁻ y, κ y B ∂μ = η B := Iff.rfl

section DisintegrationProps

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {f : X → Y} {η : Measure X} {μ : Measure Y} {κ : Kernel Y X}

/-- A Radon disintegration kernel is a Markov kernel. -/
theorem IsRadonDisintegration.isMarkovKernel (h : IsRadonDisintegration f η μ κ) :
    IsMarkovKernel κ := h.1

/-- For `μ`-almost every `y`, `κ y` vanishes outside the fiber `f ⁻¹' {y}`. -/
theorem IsRadonDisintegration.ae_fiber_compl_null (h : IsRadonDisintegration f η μ κ) :
    ∀ᵐ y ∂μ, κ y (f ⁻¹' {y})ᶜ = 0 := h.2.1

/-- Setwise disintegration identity `∫⁻ y, κ y B ∂μ = η B` for measurable `B ⊆ X`. -/
theorem IsRadonDisintegration.lintegral_apply_eq (h : IsRadonDisintegration f η μ κ)
    {B : Set X} (hB : MeasurableSet B) : ∫⁻ y, κ y B ∂μ = η B := h.2.2 B hB

/-- Measure-composition form `κ ∘ₘ μ = η` of a Radon disintegration. -/
theorem IsRadonDisintegration.bind_eq (h : IsRadonDisintegration f η μ κ) : κ ∘ₘ μ = η := by
  ext B hB; rw [Measure.bind_apply hB κ.aemeasurable]; exact h.lintegral_apply_eq hB

/-- Lebesgue integral disintegration identity for nonnegative measurable functions. -/
theorem IsRadonDisintegration.lintegral_eq (h : IsRadonDisintegration f η μ κ)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ x, φ x ∂η = ∫⁻ y, ∫⁻ x, φ x ∂(κ y) ∂μ := by
  conv_lhs => rw [← h.bind_eq]
  exact Measure.lintegral_bind κ.aemeasurable hφ.aemeasurable

/-- Bochner integral disintegration identity for `η`-integrable Banach-space-valued functions. -/
theorem IsRadonDisintegration.integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsRadonDisintegration f η μ κ) {φ : X → E} (hφ : Integrable φ η) :
    ∫ x, φ x ∂η = ∫ y, ∫ x, φ x ∂(κ y) ∂μ := by
  have := h.isMarkovKernel
  have hφ' : Integrable φ ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [Kernel.comp_const, Kernel.const_apply, h.bind_eq]
  simpa only [Kernel.comp_const, Kernel.const_apply, h.bind_eq] using
    Kernel.integral_comp (a := ()) hφ'

/-- Any Radon disintegration of `η` with respect to `f` and `μ` implies `η.map f = μ`. -/
theorem IsRadonDisintegration.map_eq (h : IsRadonDisintegration f η μ κ) (hf : Measurable f) :
    η.map f = μ := by
  ext A hA
  have hA_eq : μ A = ∫⁻ y, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μ := by
    rw [lintegral_indicator hA, setLIntegral_one]
  rw [Measure.map_apply hf hA, ← h.lintegral_apply_eq (hf hA), hA_eq]
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_fiber_compl_null] with y hy
  have := h.isMarkovKernel
  by_cases hyA : y ∈ A
  · rw [indicator_of_mem hyA]
    have hcompl0 : κ y (f ⁻¹' A)ᶜ = 0 := measure_mono_null
      (compl_subset_compl.mpr fun x (hx : x ∈ f ⁻¹' {y}) ↦ by
        have hfx : f x = y := hx; simpa [hfx] using hyA) hy
    have hsum := measure_add_measure_compl (μ := κ y) (hf hA)
    rw [hcompl0, add_zero, measure_univ] at hsum; exact hsum
  · rw [indicator_of_notMem hyA]
    have hsub : f ⁻¹' A ⊆ (f ⁻¹' {y})ᶜ := fun x (hx : x ∈ f ⁻¹' A) (hxy : x ∈ f ⁻¹' {y}) ↦
      hyA ((hxy : f x = y) ▸ hx)
    exact measure_mono_null hsub hy

/-- Pushforward stability of Radon disintegrations under measurable maps intertwining fiber
complements. -/
theorem IsRadonDisintegration.map {X' : Type*} [MeasurableSpace X'] [MeasurableSingletonClass Y]
    (hκ : IsRadonDisintegration f η μ κ) {g : X → X'} (hg : Measurable g)
    {h : X' → Y} (hh : Measurable h)
    (hcompat : ∀ y : Y, g ⁻¹' (h ⁻¹' {y})ᶜ = (f ⁻¹' {y})ᶜ) :
    IsRadonDisintegration h (η.map g) μ (κ.map g) := by
  have := hκ.isMarkovKernel
  refine isRadonDisintegration_iff.mpr ⟨Kernel.IsMarkovKernel.map κ hg, ?_, fun B hB ↦ ?_⟩
  · filter_upwards [hκ.ae_fiber_compl_null] with y hy
    rw [Kernel.map_apply' κ hg y (hh (measurableSet_singleton y)).compl, hcompat y]; exact hy
  · simp_rw [Kernel.map_apply' κ hg _ hB]; rw [Measure.map_apply hg hB]
    exact hκ.lintegral_apply_eq (hg hB)

end DisintegrationProps

section DisintegrationExistence

private lemma measurableSet_fiber_compl_bad {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] {f : X → Y} (hf : Measurable f) (κ : Kernel Y X) [IsSFiniteKernel κ] :
    MeasurableSet {y : Y | κ y (f ⁻¹' {y})ᶜ ≠ 0} := by
  have hneq : MeasurableSet {p : Y × X | p.1 ≠ f p.2} :=
    (measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)).compl
  have hpre (y : Y) : Prod.mk y ⁻¹' {p : Y × X | p.1 ≠ f p.2} = (f ⁻¹' {y})ᶜ :=
    Set.ext fun _ ↦ by simp [eq_comm]
  have hm : Measurable (fun y : Y ↦ κ y (f ⁻¹' {y})ᶜ) := by
    simpa only [hpre] using Kernel.measurable_kernel_prodMk_left (κ := κ) hneq
  exact hm (measurableSet_singleton 0).compl

private lemma piecewise_null_lintegral_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {N : Set Y} [DecidablePred (· ∈ N)] (hNm : MeasurableSet N) {μ : Measure Y} (hN : μ N = 0)
    (η κ₀ : Kernel Y X) {B : Set X} :
    ∫⁻ y, Kernel.piecewise hNm η κ₀ y B ∂μ = ∫⁻ y, κ₀ y B ∂μ :=
  lintegral_congr_ae <| by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with y hy
    simp [Kernel.piecewise_apply, hy]

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Existence of a Radon disintegration Markov kernel `κ : Kernel Y X` when `X` is a nonempty
locally compact second-countable Hausdorff Borel space, `Y` is a second-countable Hausdorff Borel
space, `f : X → Y` is measurable, `μ` is σ-finite, and `η.map f = μ`. -/
theorem exists_isRadonDisintegration [Nonempty X] {f : X → Y} (hf : Measurable f)
    {η : Measure X} {μ : Measure Y} [SigmaFinite μ] (hmap : η.map f = μ) :
    ∃ κ : Kernel Y X, IsRadonDisintegration f η μ κ := by
  have : SigmaFinite (η.map f) := hmap ▸ inferInstance
  obtain ⟨N, κ₀, hdis⟩ := exists_isFiberwiseDisintegration hf η
  classical
  let κ : Kernel Y X :=
    Kernel.piecewise hdis.measurableSet (Kernel.const Y (Measure.dirac (Classical.arbitrary X))) κ₀
  have hmark : IsMarkovKernel κ := ⟨fun y ↦ by
    by_cases hy : y ∈ N
    · simp only [κ, Kernel.piecewise_apply, hy, ite_true, Kernel.const_apply]; infer_instance
    · simp only [κ, Kernel.piecewise_apply, hy, ite_false]
      exact hdis.isProbabilityMeasure_of_notMem hy⟩
  have hN_null : μ N = 0 := hmap ▸ hdis.map_null
  refine ⟨κ, isRadonDisintegration_iff.mpr ⟨hmark, ?_, fun B hB ↦ ?_⟩⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN_null] with y hy
    simp [κ, Kernel.piecewise_apply, hy, hdis.fiber_compl_null_of_notMem hy]
  · rw [piecewise_null_lintegral_eq hdis.measurableSet hN_null
      (Kernel.const Y (Measure.dirac (Classical.arbitrary X))) κ₀, ← hmap]
    exact hdis.lintegral_apply_eq hB

/-- Almost-everywhere uniqueness (`κ₁ =ᵐ[μ] κ₂`) of Radon disintegrations for σ-finite `μ`. -/
theorem IsRadonDisintegration.ae_eq {f : X → Y} (hf : Measurable f)
    {η : Measure X} {μ : Measure Y} [SigmaFinite μ] {κ₁ κ₂ : Kernel Y X}
    (h₁ : IsRadonDisintegration f η μ κ₁) (h₂ : IsRadonDisintegration f η μ κ₂) :
    κ₁ =ᵐ[μ] κ₂ := by
  have hmap : η.map f = μ := h₁.map_eq hf
  have : SigmaFinite (η.map f) := hmap ▸ inferInstance
  let toFib (κ : Kernel Y X) (hκ : IsRadonDisintegration f η μ κ) :
      ∃ (N : Set Y) (κ' : Kernel Y X), IsFiberwiseDisintegration f η N κ' ∧ κ =ᵐ[μ] κ' := by
    have := hκ.isMarkovKernel
    let N : Set Y := {y : Y | κ y (f ⁻¹' {y})ᶜ ≠ 0}
    have hN_meas : MeasurableSet N := measurableSet_fiber_compl_bad hf κ
    have hN_null : μ N = 0 := ae_iff.mp hκ.ae_fiber_compl_null
    classical
    let κ' : Kernel Y X := Kernel.piecewise hN_meas 0 κ
    refine ⟨N, κ', isFiberwiseDisintegration_iff.mpr ⟨hN_meas, hmap.symm ▸ hN_null,
      fun y hy ↦ by simp [κ', Kernel.piecewise_apply, hy], fun y hy ↦ by
        have hκy : κ' y = κ y := by simp [κ', Kernel.piecewise_apply, hy]
        exact hκy ▸ ⟨IsMarkovKernel.isProbabilityMeasure y, inferInstance, inferInstance,
          not_not.mp hy⟩, fun B hB ↦ by
        rw [hmap, piecewise_null_lintegral_eq hN_meas hN_null]; exact hκ.lintegral_apply_eq hB⟩,
      ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN_null] with y hy
    simp [κ', Kernel.piecewise_apply, hy]
  obtain ⟨_, _, hfib₁, hae₁⟩ := toFib κ₁ h₁; obtain ⟨_, _, hfib₂, hae₂⟩ := toFib κ₂ h₂
  exact hae₁.trans ((hmap ▸ hfib₁.ae_eq hf hfib₂).trans hae₂.symm)

omit [SecondCountableTopology Y] in
/-- Kuratowski–Ryll-Nardzewski Borel section over `Set.range f` for a continuous map `f : X → Y`
out of a nonempty locally compact second-countable Hausdorff Borel space. -/
theorem exists_borel_section_on_range [Nonempty X] {f : X → Y} (hf : Continuous f) :
    ∃ sel : Y → X, Measurable sel ∧ ∀ y ∈ Set.range f, f (sel y) = y := by
  classical
  let Φ : Y → Set X := fun y ↦ if y ∈ Set.range f then f ⁻¹' {y} else Set.univ
  have hΦ_ne (y : Y) : (Φ y).Nonempty := by
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hy; exact ⟨x, by simp [Φ]⟩
    · simp only [Φ, hy, ↓reduceIte]; exact ⟨Classical.arbitrary X, trivial⟩
  have hΦ_closed (y : Y) : IsClosed (Φ y) := by
    by_cases hy : y ∈ Set.range f
    · simp only [Φ, hy, ↓reduceIte]; exact isClosed_singleton.preimage hf
    · simp only [Φ, hy, ↓reduceIte]; exact isClosed_univ
  have himage_meas (U : Set X) (hU : IsOpen U) : MeasurableSet (f '' U) := by
    obtain ⟨K, hKc, _, hKU⟩ := exists_compact_iUnion_isOpen hU; rw [← hKU, image_iUnion]
    exact MeasurableSet.iUnion fun n ↦ ((hKc n).image hf).isClosed.measurableSet
  have hrange_meas : MeasurableSet (Set.range f) := image_univ ▸ himage_meas Set.univ isOpen_univ
  have hΦ_effros : IsEffrosMeasurable Φ := by
    rw [isEffrosMeasurable_iff]; intro U hU
    by_cases hUne : U.Nonempty
    · have heq : SetValuedMap.preimage Φ U = (f '' U) ∪ (Set.range f)ᶜ := by
        ext y; simp only [SetValuedMap.mem_preimage_iff, mem_union, mem_image, mem_compl_iff, Φ]
        by_cases hy : y ∈ Set.range f
        · simp only [hy, ↓reduceIte, not_true_eq_false, or_false, Set.Nonempty, mem_inter_iff,
            mem_preimage, mem_singleton_iff]
          exact ⟨fun ⟨x, hfx, hxU⟩ ↦ ⟨x, hxU, hfx⟩, fun ⟨x, hxU, hfx⟩ ↦ ⟨x, hfx, hxU⟩⟩
        · simp only [hy, ↓reduceIte, univ_inter, not_false_eq_true, or_true, iff_true]; exact hUne
      rw [heq]; exact (himage_meas U hU).union hrange_meas.compl
    · simp [Set.not_nonempty_iff_eq_empty.mp hUne]
  obtain ⟨sel, hsel⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable hΦ_ne hΦ_closed hΦ_effros
  rw [isEverywhereMeasurableSelection_iff] at hsel
  refine ⟨sel, hsel.1, fun y hy ↦ ?_⟩
  have hmem := hsel.2 y; simp only [Φ, hy, ↓reduceIte, mem_preimage, mem_singleton_iff] at hmem
  exact hmem

/-- For continuous `f : X → Y`, any Radon disintegration can be chosen to concentrate strictly on
`f ⁻¹' {y}` for every `y ∈ Set.range f` simultaneously. -/
theorem exists_isRadonDisintegration_on_range [Nonempty X] {f : X → Y} (hf : Continuous f)
    {η : Measure X} {μ : Measure Y} [SigmaFinite μ] (hmap : η.map f = μ) :
    ∃ κ : Kernel Y X,
      IsRadonDisintegration f η μ κ ∧ ∀ y ∈ Set.range f, κ y (f ⁻¹' {y})ᶜ = 0 := by
  obtain ⟨κ₀, hdis⟩ := exists_isRadonDisintegration hf.measurable hmap
  obtain ⟨sel, hsel_meas, hsel_inv⟩ := exists_borel_section_on_range hf
  have := hdis.isMarkovKernel; let N : Set Y := {y : Y | κ₀ y (f ⁻¹' {y})ᶜ ≠ 0}
  have hN_meas : MeasurableSet N := measurableSet_fiber_compl_bad hf.measurable κ₀
  have hN_null : μ N = 0 := ae_iff.mp hdis.ae_fiber_compl_null
  classical
  let κ : Kernel Y X := Kernel.piecewise hN_meas (Kernel.deterministic sel hsel_meas) κ₀
  refine ⟨κ, isRadonDisintegration_iff.mpr ⟨Kernel.IsMarkovKernel.piecewise, ?_, fun B hB ↦ ?_⟩,
    fun y hy ↦ ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN_null] with y hy
    simp [κ, Kernel.piecewise_apply, hy, not_not.mp hy]
  · rw [piecewise_null_lintegral_eq hN_meas hN_null (Kernel.deterministic sel hsel_meas) κ₀]
    exact hdis.lintegral_apply_eq hB
  · by_cases hyN : y ∈ N
    · simp only [κ, Kernel.piecewise_apply, hyN, ↓reduceIte, Kernel.deterministic_apply]
      rw [Measure.dirac_apply' _ (hf.measurable (measurableSet_singleton y)).compl]
      simp [hsel_inv y hy]
    · simp [κ, Kernel.piecewise_apply, hyN, not_not.mp hyN]

end DisintegrationExistence

end Disintegration

end Papers.arxiv_2605_29036
