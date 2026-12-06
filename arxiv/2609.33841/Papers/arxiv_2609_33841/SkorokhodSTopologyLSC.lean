module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "Càdlàguity and
   compactness in submetric spaces", arXiv:2609.33841, https://arxiv.org/abs/2609.33841v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33841.SkorokhodSTopologyBV

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Skorokhod's `S`-Topology: Submetrizability and Sequential Lower Semicontinuity

This module constructs Skorokhod's sequential `S`-topology (`sTopology T`) on
`CadlagOnIcc T` (`0 ≤ T`), proves that it is submetrizable and Hausdorff, establishes
the Urysohn subsequence property from `sTopology`-convergence to `sConverges`, and proves
sequential lower semicontinuity of `uniformNormOn`, `upcrossingsOn`, and `oscillationsOn`
as used in Example 4.11 (`Cadlaguity_ArXiv.tex:463–516`) of Adam Jakubowski,
*Càdlàguity and compactness in submetric spaces* (`arXiv:2609.33841v1`).

## Main declarations

- `Papers.arxiv_2609_33841.sConverges`: sequential `S`-convergence on `CadlagOnIcc T`.
- `Papers.arxiv_2609_33841.sTopology`: sequential `S`-topology on `CadlagOnIcc T`.
- `Papers.arxiv_2609_33841.tendsto_eval_top_of_sConverges`,
  `Papers.arxiv_2609_33841.tendsto_integral_mul_of_sConverges`: continuity of endpoint
  evaluation and continuous-weight integral observables under `sConverges` and `sTopology`.
- `Papers.arxiv_2609_33841.isSubmetrizableSpace_sTopology`,
  `Papers.arxiv_2609_33841.t2Space_sTopology`: submetrizability and Hausdorff separation.
- `Papers.arxiv_2609_33841.exists_subseq_sConverges_of_tendsto_sTopology`: subsequence
  extraction from `sTopology` convergence to `sConverges`.
- `Papers.arxiv_2609_33841.isSeqLowerSemicontinuous_uniformNormOn_sTopology`,
  `Papers.arxiv_2609_33841.isSeqLowerSemicontinuous_upcrossingsOn_sTopology`,
  `Papers.arxiv_2609_33841.isSeqLowerSemicontinuous_oscillationsOn_sTopology`:
  sequential lower semicontinuity of the three compactness functionals.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33841

open Filter MeasureTheory TopologicalSpace
open scoped Topology

section STopologyDefinition

/-- Sequential `S`-convergence on `CadlagOnIcc T` (Eqs. (10)–(11),
`Cadlaguity_ArXiv.tex:490–499`). -/
@[nolint defsWithUnderscore]
def sConverges {T : ℝ} (u : ℕ → CadlagOnIcc T) (x₀ : CadlagOnIcc T) : Prop :=
  IsSConvergentOn T (fun n t ↦ u n t) (fun t ↦ x₀ t)

/-- Explicit unfolding of `sConverges`. -/
lemma sConverges_def {T : ℝ} (u : ℕ → CadlagOnIcc T) (x₀ : CadlagOnIcc T) :
    sConverges u x₀ ↔ IsSConvergentOn T (fun n t ↦ u n t) (fun t ↦ x₀ t) :=
  Iff.rfl

/-- `sConverges` is closed under passing to subsequences. -/
lemma sConverges.comp {T : ℝ} {u : ℕ → CadlagOnIcc T} {x₀ : CadlagOnIcc T}
    (hu : sConverges u x₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    sConverges (u ∘ φ) x₀ := by
  rw [sConverges_def, isSConvergentOn_def] at hu ⊢
  intro ε hε
  rcases hu ε hε with ⟨v, v₀, hv_cad, hv₀, huv, hx₀v, hweak⟩
  rw [weakStarBVConvergesOn_def] at hweak
  refine ⟨v ∘ φ, v₀, fun n ↦ hv_cad (φ n), hv₀, fun n ↦ huv (φ n), hx₀v, ?_⟩
  rw [weakStarBVConvergesOn_def]
  exact fun f hf ↦ (hweak f hf).comp hφ.tendsto_atTop

/-- Constant sequences `S`-converge to their value whenever `0 ≤ T`. -/
lemma sConverges_const {T : ℝ} (hT : 0 ≤ T) (x₀ : CadlagOnIcc T) :
    sConverges (fun _ ↦ x₀) x₀ := by
  rw [sConverges_def, isSConvergentOn_def]
  intro ε hε
  rcases exists_stepCadlag_approx hT hε x₀.isCadlagOn with
    ⟨τ, c, _, _, _, _, hclose⟩
  let v₀ := stepCadlag τ c
  have hv₀_cad : IsCadlagOn T v₀ := isCadlagOn_stepCadlag T τ c
  have hv₀_tv : totalVariationOn T v₀ < ⊤ := totalVariationOn_stepCadlag_lt_top T τ c
  have hnorm : uniformNormOn T (fun t ↦ x₀ t - v₀ t) ≤ ε :=
    uniformNormOn_le_of_nonneg hT hclose
  exact ⟨fun _ ↦ v₀, v₀, fun _ ↦ ⟨hv₀_cad, hv₀_tv⟩, ⟨hv₀_cad, hv₀_tv⟩,
    fun _ ↦ hnorm, hnorm, (weakStarBVConvergesOn_def _ _ _).mpr fun _ _ ↦ tendsto_const_nhds⟩

/-- Skorokhod's sequential `S`-topology on `CadlagOnIcc T`: a subset `U` is open iff every
`S`-convergent sequence whose limit lies in `U` eventually belongs to `U`. -/
@[instance_reducible, nolint defsWithUnderscore]
def sTopology (T : ℝ) : TopologicalSpace (CadlagOnIcc T) where
  IsOpen U := ∀ (u : ℕ → CadlagOnIcc T) (x₀ : CadlagOnIcc T),
    sConverges u x₀ → x₀ ∈ U → ∀ᶠ n : ℕ in atTop, u n ∈ U
  isOpen_univ _ _ _ _ := Eventually.of_forall fun _ ↦ trivial
  isOpen_inter _ _ hU hV u x₀ hu hx :=
    (hU u x₀ hu hx.1).and (hV u x₀ hu hx.2)
  isOpen_sUnion _ hS u x₀ hu hx := by
    rcases Set.mem_sUnion.mp hx with ⟨U, hUS, hxU⟩
    exact (hS U hUS u x₀ hu hxU).mono fun _ hn ↦ Set.mem_sUnion.mpr ⟨U, hUS, hn⟩

/-- Explicit characterization of open sets in `sTopology T`. -/
lemma isOpen_sTopology_iff {T : ℝ} {U : Set (CadlagOnIcc T)} :
    @IsOpen (CadlagOnIcc T) (sTopology T) U ↔
      ∀ (u : ℕ → CadlagOnIcc T) (x₀ : CadlagOnIcc T),
        sConverges u x₀ → x₀ ∈ U → ∀ᶠ n : ℕ in atTop, u n ∈ U :=
  Iff.rfl

/-- `S`-convergence implies convergence in `sTopology T`. -/
theorem tendsto_sTopology_of_sConverges {T : ℝ} {u : ℕ → CadlagOnIcc T} {x₀ : CadlagOnIcc T}
    (hu : sConverges u x₀) :
    Tendsto u atTop (@nhds (CadlagOnIcc T) (sTopology T) x₀) := by
  let : TopologicalSpace (CadlagOnIcc T) := sTopology T
  rw [tendsto_nhds]
  intro U hU hx₀
  exact hU u x₀ hu hx₀

/-- Any real-valued function preserving `sConverges` is continuous for `sTopology T`. -/
theorem continuous_of_sConverges {T : ℝ} {h : CadlagOnIcc T → ℝ}
    (hh : ∀ (u : ℕ → CadlagOnIcc T) (x₀ : CadlagOnIcc T),
      sConverges u x₀ → Tendsto (fun n ↦ h (u n)) atTop (𝓝 (h x₀))) :
    @Continuous (CadlagOnIcc T) ℝ (sTopology T) _ h := by
  let : TopologicalSpace (CadlagOnIcc T) := sTopology T
  refine continuous_def.mpr fun V hV ↦ ?_
  intro u x₀ hu hx₀
  exact (hh u x₀ hu).eventually (hV.mem_nhds hx₀)

/-- Any real-valued function that is sequentially lower semicontinuous under `sConverges` is
sequentially lower semicontinuous in `sTopology T`. -/
theorem isSeqLowerSemicontinuous_of_sConverges {T : ℝ} {h : CadlagOnIcc T → ℝ}
    (hh : ∀ (u : ℕ → CadlagOnIcc T) (x₀ : CadlagOnIcc T),
      sConverges u x₀ → ∀ c : ℝ, c < h x₀ → ∀ᶠ n : ℕ in atTop, c < h (u n)) :
    @IsSeqLowerSemicontinuous (CadlagOnIcc T) (sTopology T) h := by
  let : TopologicalSpace (CadlagOnIcc T) := sTopology T
  rw [isSeqLowerSemicontinuous_def]
  intro u x₀ hu c hc
  have hopen : IsOpen {y : CadlagOnIcc T | c < h y} :=
    fun w z₀ hw hz₀ ↦ hh w z₀ hw c hz₀
  exact hu.eventually (hopen.mem_nhds hc)

end STopologyDefinition

section ContinuousObservables

/-- Endpoint evaluation `x ↦ x T` is preserved by `sConverges` (Eq. (9),
`Cadlaguity_ArXiv.tex:484–486`). -/
theorem tendsto_eval_top_of_sConverges {T : ℝ} (hT : 0 ≤ T) {u : ℕ → CadlagOnIcc T}
    {x₀ : CadlagOnIcc T} (hu : sConverges u x₀) :
    Tendsto (fun n : ℕ ↦ u n T) atTop (𝓝 (x₀ T)) := by
  rw [sConverges_def, isSConvergentOn_def] at hu
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  rcases hu (ε / 4) (by positivity) with ⟨v, v₀, hv, hv₀, huv, hx₀v, hweak⟩
  rw [weakStarBVConvergesOn_def] at hweak
  have hlim : Tendsto (fun n : ℕ ↦ v n T) atTop (𝓝 (v₀ T)) := by
    simpa [stieltjesIntegralOn_one] using hweak (fun _ ↦ 1) continuousOn_const
  have hclose_v : ∀ᶠ n : ℕ in atTop, |v n T - v₀ T| < ε / 4 :=
    (Metric.tendsto_nhds.mp hlim (ε / 4) (by positivity)).mono fun n hn ↦ by
      simpa [Real.dist_eq] using hn
  refine hclose_v.mono fun n hn ↦ ?_
  have h1 : |u n T - v n T| ≤ ε / 4 :=
    (abs_le_uniformNormOn_of_isCadlagOn hT
      (isCadlagOn_sub (u n).isCadlagOn (hv n).1) ⟨hT, le_rfl⟩).trans (huv n)
  have h2 : |x₀ T - v₀ T| ≤ ε / 4 :=
    (abs_le_uniformNormOn_of_isCadlagOn hT
      (isCadlagOn_sub x₀.isCadlagOn hv₀.1) ⟨hT, le_rfl⟩).trans hx₀v
  rw [Real.dist_eq]
  have htri : |u n T - x₀ T| ≤ |u n T - v n T| + |v n T - v₀ T| + |x₀ T - v₀ T| := by
    calc |u n T - x₀ T| = |(u n T - v n T) + (v n T - v₀ T) - (x₀ T - v₀ T)| := by ring_nf
      _ ≤ |(u n T - v n T) + (v n T - v₀ T)| + |x₀ T - v₀ T| := abs_sub _ _
      _ ≤ |u n T - v n T| + |v n T - v₀ T| + |x₀ T - v₀ T| :=
          add_le_add (abs_add_le _ _) le_rfl
  linarith

/-- Endpoint evaluation `x ↦ x T` is continuous in `sTopology T`. -/
theorem continuous_eval_top_sTopology {T : ℝ} (hT : 0 ≤ T) :
    @Continuous (CadlagOnIcc T) ℝ (sTopology T) _ (fun x ↦ x T) :=
  continuous_of_sConverges fun _ _ hu ↦ tendsto_eval_top_of_sConverges hT hu

private lemma continuousOn_abs_bound {T : ℝ} (_hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) T)) :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, |g s| ≤ M := by
  have hbdd : BddAbove ((fun s : ℝ ↦ |g s|) '' Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.bddAbove_image hg.abs
  let M₀ := max (sSup ((fun s : ℝ ↦ |g s|) '' Set.Icc (0 : ℝ) T)) 1
  refine ⟨M₀, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s hs ↦ ?_⟩
  exact (le_csSup hbdd ⟨s, hs, rfl⟩).trans (le_max_left _ _)

private lemma intervalIntegrable_mul_of_isCadlagOn {T : ℝ} (hT : 0 ≤ T) {g v : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) T)) (hv : IsCadlagOn T v) :
    IntervalIntegrable (fun s ↦ g s * v s) volume 0 T := by
  obtain ⟨Mg, hMg_pos, hMg_bound⟩ := continuousOn_abs_bound hT hg
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
  have : IsFiniteMeasure μ := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_Ioc_lt_top
  have hv_int : IntervalIntegrable v volume 0 T := intervalIntegrable_of_isCadlagOn hT hv
  have hg_aesm : AEStronglyMeasurable g μ :=
    (hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hv_aesm : AEStronglyMeasurable v μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hv_int).aestronglyMeasurable
  have hbdd : ∀ᵐ s ∂μ, ‖g s * v s‖ ≤ Mg * uniformNormOn T v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMg_bound s hs_Icc) (abs_le_uniformNormOn_of_isCadlagOn hT hv hs_Icc)
      (abs_nonneg _) hMg_pos.le
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (MeasureTheory.Integrable.of_bound (hg_aesm.mul hv_aesm) (Mg * uniformNormOn T v) hbdd)

/-- Integrating against any continuous weight on `[0, T]` is preserved by `sConverges`. -/
theorem tendsto_integral_mul_of_sConverges {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) T)) {u : ℕ → CadlagOnIcc T} {x₀ : CadlagOnIcc T}
    (hu : sConverges u x₀) :
    Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..T, g s * u n s) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, g s * x₀ s)) := by
  rw [sConverges_def, isSConvergentOn_def] at hu
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨Mg, hMg_pos, hMg_bound⟩ := continuousOn_abs_bound hT hg
  let δ := ε / (4 * Mg * (T + 1))
  have hδ_pos : 0 < δ := by positivity
  rcases hu δ hδ_pos with ⟨v, v₀, hv, hv₀, huv, hx₀v, hweak⟩
  rw [weakStarBVConvergesOn_def] at hweak
  obtain ⟨hG_cont, hG_v₀⟩ := stieltjesIntegralOn_integral_tail hT hg hv₀.1
    (lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self) hv₀.2)
  have hlim_v : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..T, g s * v n s) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, g s * v₀ s)) := by
    have hweak_G := hweak (fun t ↦ ∫ s in t..T, g s) hG_cont
    have heq_n : ∀ n : ℕ,
        stieltjesIntegralOn T (fun t ↦ ∫ s in t..T, g s) (v n) =
          ∫ s in (0 : ℝ)..T, g s * v n s := fun n ↦
      (stieltjesIntegralOn_integral_tail hT hg (hv n).1
        (lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self) (hv n).2)).2
    simpa [heq_n, hG_v₀] using hweak_G
  have hclose_v : ∀ᶠ n : ℕ in atTop,
      |(∫ s in (0 : ℝ)..T, g s * v n s) - ∫ s in (0 : ℝ)..T, g s * v₀ s| < ε / 3 :=
    (Metric.tendsto_nhds.mp hlim_v (ε / 3) (by positivity)).mono fun n hn ↦ by
      simpa [Real.dist_eq] using hn
  have hint_diff : ∀ {y w : ℝ → ℝ}, IsCadlagOn T y → IsCadlagOn T w →
      uniformNormOn T (fun t ↦ y t - w t) ≤ δ →
      |(∫ s in (0 : ℝ)..T, g s * y s) - ∫ s in (0 : ℝ)..T, g s * w s| ≤ Mg * δ * T := by
    intro y w hy hw hyw
    have hy_int := intervalIntegrable_mul_of_isCadlagOn hT hg hy
    have hw_int := intervalIntegrable_mul_of_isCadlagOn hT hg hw
    rw [← intervalIntegral.integral_sub hy_int hw_int, ← Real.norm_eq_abs]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (f := fun s ↦ g s * y s - g s * w s) (C := Mg * δ) fun s hs ↦ by
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) T :=
        Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le hT] using hs)
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_mul (hMg_bound s hs_Icc)
        ((abs_le_uniformNormOn_of_isCadlagOn hT (isCadlagOn_sub hy hw) hs_Icc).trans hyw)
        (abs_nonneg _) hMg_pos.le
    simpa [abs_of_nonneg hT] using hbound
  have hMgδT : Mg * δ * T ≤ ε / 4 := by
    dsimp only [δ]
    calc Mg * (ε / (4 * Mg * (T + 1))) * T
        = (ε / 4) * (T / (T + 1)) := by field_simp [hMg_pos.ne']
      _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left
          (div_le_one_of_le₀ (by linarith) (by positivity)) (by positivity)
      _ = ε / 4 := mul_one _
  refine hclose_v.mono fun n hn ↦ ?_
  have h1 := (hint_diff (u n).isCadlagOn (hv n).1 (huv n)).trans hMgδT
  have h2 := (hint_diff x₀.isCadlagOn hv₀.1 hx₀v).trans hMgδT
  rw [Real.dist_eq]
  have htri : |(∫ s in (0 : ℝ)..T, g s * u n s) - ∫ s in (0 : ℝ)..T, g s * x₀ s| ≤
      |(∫ s in (0 : ℝ)..T, g s * u n s) - ∫ s in (0 : ℝ)..T, g s * v n s| +
      |(∫ s in (0 : ℝ)..T, g s * v n s) - ∫ s in (0 : ℝ)..T, g s * v₀ s| +
      |(∫ s in (0 : ℝ)..T, g s * x₀ s) - ∫ s in (0 : ℝ)..T, g s * v₀ s| := by
    calc |(∫ s in (0 : ℝ)..T, g s * u n s) - ∫ s in (0 : ℝ)..T, g s * x₀ s|
        = |((∫ s in (0 : ℝ)..T, g s * u n s) - ∫ s in (0 : ℝ)..T, g s * v n s) +
            ((∫ s in (0 : ℝ)..T, g s * v n s) - ∫ s in (0 : ℝ)..T, g s * v₀ s) -
            ((∫ s in (0 : ℝ)..T, g s * x₀ s) - ∫ s in (0 : ℝ)..T, g s * v₀ s)| := by ring_nf
      _ ≤ |((∫ s in (0 : ℝ)..T, g s * u n s) - ∫ s in (0 : ℝ)..T, g s * v n s) +
            ((∫ s in (0 : ℝ)..T, g s * v n s) - ∫ s in (0 : ℝ)..T, g s * v₀ s)| +
          |(∫ s in (0 : ℝ)..T, g s * x₀ s) - ∫ s in (0 : ℝ)..T, g s * v₀ s| := abs_sub _ _
      _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
  linarith

/-- Integrating against any continuous weight on `[0, T]` is continuous in `sTopology T`. -/
theorem continuous_integral_mul_sTopology {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) T)) :
    @Continuous (CadlagOnIcc T) ℝ (sTopology T) _ (fun x ↦ ∫ s in (0 : ℝ)..T, g s * x s) :=
  continuous_of_sConverges fun _ _ hu ↦ tendsto_integral_mul_of_sConverges hT hg hu

end ContinuousObservables

section NormTentAndSubmetrizability

private noncomputable def normTent (a b s : ℝ) : ℝ :=
  max 0 (1 - |s - a| / b)

private lemma continuous_normTent (a b : ℝ) : Continuous (normTent a b) := by
  unfold normTent
  have h1 : Continuous (fun s : ℝ ↦ 1 - |s - a| / b) :=
    continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const b)
  exact continuous_const.max h1

private lemma normTent_nonneg (a b s : ℝ) : 0 ≤ normTent a b s :=
  le_max_left _ _

private lemma normTent_eq_zero_of_le {a b s : ℝ} (hb : 0 < b) (hs : b ≤ |s - a|) :
    normTent a b s = 0 := by
  unfold normTent
  have h1 : 1 ≤ |s - a| / b := (one_le_div hb).mpr hs
  exact max_eq_left (by linarith)

private lemma normTent_eq_zero_of_notMem_Icc {u w s : ℝ} (huw : u < w) (hs : s ∉ Set.Icc u w) :
    normTent ((u + w) / 2) ((w - u) / 2) s = 0 := by
  refine normTent_eq_zero_of_le (by linarith) ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with hlt | hgt
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

private lemma normTent_ge_half {a b s : ℝ} (hb : 0 < b) (hs : |s - a| ≤ b / 2) :
    1 / 2 ≤ normTent a b s := by
  unfold normTent
  have h1 : |s - a| / b ≤ 1 / 2 := by
    rw [div_le_iff₀ hb]
    linarith
  exact le_trans (by linarith) (le_max_right _ _)

private lemma intervalIntegral_normTent_pos {T u w : ℝ} (huw : u < w) (hu0 : 0 ≤ u) (hwT : w ≤ T) :
    0 < ∫ s in (0 : ℝ)..T, normTent ((u + w) / 2) ((w - u) / 2) s := by
  let c := (u + w) / 2
  let r := (w - u) / 2
  have hr_pos : 0 < r := by positivity
  let g := normTent c r
  have hg_cont : Continuous g := continuous_normTent c r
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    hg_cont.intervalIntegrable a b
  let u₀ := c - r / 2
  let w₀ := c + r / 2
  have hu₀_ge : u ≤ u₀ := by dsimp only [u₀, c, r]; linarith
  have hw₀_le : w₀ ≤ w := by dsimp only [w₀, c, r]; linarith
  have hu₀_w₀ : u₀ < w₀ := by dsimp only [u₀, w₀]; linarith
  have hnonneg₁ : 0 ≤ ∫ s in (0 : ℝ)..u₀, g s :=
    intervalIntegral.integral_nonneg (hu0.trans hu₀_ge) fun s _ ↦ normTent_nonneg c r s
  have hnonneg₂ : 0 ≤ ∫ s in w₀..T, g s :=
    intervalIntegral.integral_nonneg (hw₀_le.trans hwT) fun s _ ↦ normTent_nonneg c r s
  have hmid : (1 / 2 : ℝ) * (w₀ - u₀) ≤ ∫ s in u₀..w₀, g s := by
    have hconst : ∫ _ in u₀..w₀, (1 / 2 : ℝ) = (1 / 2 : ℝ) * (w₀ - u₀) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hu₀_w₀.le intervalIntegrable_const (hg_int u₀ w₀)
      fun s hs ↦ by
        dsimp only [u₀, w₀] at hs
        exact normTent_ge_half hr_pos (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hadd₁ : (∫ s in (0 : ℝ)..u₀, g s) + (∫ s in u₀..w₀, g s) = ∫ s in (0 : ℝ)..w₀, g s :=
    intervalIntegral.integral_add_adjacent_intervals (hg_int 0 u₀) (hg_int u₀ w₀)
  have hadd₂ : (∫ s in (0 : ℝ)..w₀, g s) + (∫ s in w₀..T, g s) = ∫ s in (0 : ℝ)..T, g s :=
    intervalIntegral.integral_add_adjacent_intervals (hg_int 0 w₀) (hg_int w₀ T)
  have hpos_mid : 0 < (1 / 2 : ℝ) * (w₀ - u₀) := by linarith
  dsimp only [g, c, r] at *
  linarith

private lemma abs_integral_normTent_mul_sub_le {T u w η y : ℝ} (huw : u < w) (hu0 : 0 ≤ u)
    (hwT : w ≤ T) (_hη : 0 ≤ η) {x : ℝ → ℝ} (hx : IsCadlagOn T x)
    (hclose : ∀ s ∈ Set.Icc u w, |x s - y| ≤ η) :
    let g := normTent ((u + w) / 2) ((w - u) / 2)
    |(∫ s in (0 : ℝ)..T, g s * x s) - y * ∫ s in (0 : ℝ)..T, g s| ≤
      η * ∫ s in (0 : ℝ)..T, g s := by
  intro g
  have hT : 0 ≤ T := hu0.trans (huw.le.trans hwT)
  have hg_cont : Continuous g := continuous_normTent _ _
  have hgx_int : IntervalIntegrable (fun s ↦ g s * x s) volume 0 T :=
    intervalIntegrable_mul_of_isCadlagOn hT hg_cont.continuousOn hx
  have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable 0 T
  have hgy_int : IntervalIntegrable (fun s ↦ g s * y) volume 0 T := hg_int.mul_const y
  have heq₁ : y * ∫ s in (0 : ℝ)..T, g s = ∫ s in (0 : ℝ)..T, g s * y := by
    rw [intervalIntegral.integral_mul_const]
    ring
  have heq₂ : (∫ s in (0 : ℝ)..T, g s * x s) - ∫ s in (0 : ℝ)..T, g s * y =
      ∫ s in (0 : ℝ)..T, g s * (x s - y) := by
    rw [← intervalIntegral.integral_sub hgx_int hgy_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  have hdiff_int : IntervalIntegrable (fun s ↦ g s * (x s - y)) volume 0 T := by
    have heq' : (fun s ↦ g s * (x s - y)) = fun s ↦ g s * x s - g s * y := by ext s; ring
    rw [heq']
    exact hgx_int.sub hgy_int
  have hηg_int : IntervalIntegrable (fun s ↦ η * g s) volume 0 T := hg_int.const_mul η
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
    (f := fun s ↦ g s * (x s - y)) (a := 0) (b := T) (μ := volume) hT
  have hmono : (∫ s in (0 : ℝ)..T, ‖g s * (x s - y)‖) ≤ ∫ s in (0 : ℝ)..T, η * g s := by
    refine intervalIntegral.integral_mono_on hT hdiff_int.norm hηg_int fun s _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (normTent_nonneg _ _ s)]
    by_cases hs : s ∈ Set.Icc u w
    · calc g s * |x s - y| ≤ g s * η :=
          mul_le_mul_of_nonneg_left (hclose s hs) (normTent_nonneg _ _ s)
        _ = η * g s := mul_comm _ _
    · have hg0 : g s = 0 := normTent_eq_zero_of_notMem_Icc huw hs
      dsimp only [g] at hg0
      rw [show normTent ((u + w) / 2) ((w - u) / 2) s * |x s - y| = 0 by rw [hg0, zero_mul],
        show η * g s = 0 by dsimp only [g]; rw [hg0, mul_zero]]
  rw [heq₁, heq₂]
  have hconst_mul : ∫ s in (0 : ℝ)..T, η * g s = η * ∫ s in (0 : ℝ)..T, g s :=
    intervalIntegral.integral_const_mul η g
  rw [← Real.norm_eq_abs]
  linarith

private lemma eventually_exists_gt_in_Icc_of_sConverges {T u w c : ℝ} (huw : u < w) (hu0 : 0 ≤ u)
    (hwT : w ≤ T) {seq : ℕ → CadlagOnIcc T} {x₀ : CadlagOnIcc T} (hconv : sConverges seq x₀)
    (hmin : ∃ η > 0, ∀ s ∈ Set.Icc u w, c + η ≤ x₀ s) :
    ∀ᶠ n : ℕ in atTop, ∃ s ∈ Set.Icc u w, c < seq n s := by
  have hT : 0 ≤ T := hu0.trans (huw.le.trans hwT)
  rcases hmin with ⟨η, hη, hη_le⟩
  let g := normTent ((u + w) / 2) ((w - u) / 2)
  let I := ∫ s in (0 : ℝ)..T, g s
  have hI_pos : 0 < I := intervalIntegral_normTent_pos huw hu0 hwT
  have hg_cont : Continuous g := continuous_normTent _ _
  have hlim := tendsto_integral_mul_of_sConverges hT hg_cont.continuousOn hconv
  have htarget : (c + η / 2) * I < ∫ s in (0 : ℝ)..T, g s * x₀ s := by
    have hx₀_int := intervalIntegrable_mul_of_isCadlagOn hT hg_cont.continuousOn x₀.isCadlagOn
    have hlow_int : IntervalIntegrable (fun s ↦ (c + η) * g s) volume 0 T :=
      (hg_cont.intervalIntegrable 0 T).const_mul (c + η)
    have hmono : (c + η) * I ≤ ∫ s in (0 : ℝ)..T, g s * x₀ s := by
      have heq : (c + η) * I = ∫ s in (0 : ℝ)..T, (c + η) * g s :=
        (intervalIntegral.integral_const_mul (c + η) g).symm
      rw [heq]
      refine intervalIntegral.integral_mono_on hT hlow_int hx₀_int fun s _ ↦ ?_
      by_cases hs : s ∈ Set.Icc u w
      · calc (c + η) * g s = g s * (c + η) := mul_comm _ _
          _ ≤ g s * x₀ s := mul_le_mul_of_nonneg_left (hη_le s hs) (normTent_nonneg _ _ s)
      · have hg0 : g s = 0 := normTent_eq_zero_of_notMem_Icc huw hs
        rw [hg0, mul_zero, zero_mul]
    nlinarith
  have hev : ∀ᶠ n : ℕ in atTop, (c + η / 2) * I < ∫ s in (0 : ℝ)..T, g s * seq n s :=
    (tendsto_order.mp hlim).1 ((c + η / 2) * I) htarget
  refine hev.mono fun n hn ↦ ?_
  by_contra hnone
  push Not at hnone
  have hyn_int := intervalIntegrable_mul_of_isCadlagOn hT hg_cont.continuousOn (seq n).isCadlagOn
  have hc_int : IntervalIntegrable (fun s ↦ c * g s) volume 0 T :=
    (hg_cont.intervalIntegrable 0 T).const_mul c
  have hle : (∫ s in (0 : ℝ)..T, g s * seq n s) ≤ c * I := by
    have heq : c * I = ∫ s in (0 : ℝ)..T, c * g s := (intervalIntegral.integral_const_mul c g).symm
    rw [heq]
    refine intervalIntegral.integral_mono_on hT hyn_int hc_int fun s _ ↦ ?_
    by_cases hs : s ∈ Set.Icc u w
    · calc g s * seq n s ≤ g s * c := mul_le_mul_of_nonneg_left (hnone s hs) (normTent_nonneg _ _ s)
        _ = c * g s := mul_comm _ _
    · have hg0 : g s = 0 := normTent_eq_zero_of_notMem_Icc huw hs
      rw [hg0, zero_mul, mul_zero]
  nlinarith

private lemma eventually_exists_lt_in_Icc_of_sConverges {T u w d : ℝ} (huw : u < w) (hu0 : 0 ≤ u)
    (hwT : w ≤ T) {seq : ℕ → CadlagOnIcc T} {x₀ : CadlagOnIcc T} (hconv : sConverges seq x₀)
    (hmax : ∃ η > 0, ∀ s ∈ Set.Icc u w, x₀ s ≤ d - η) :
    ∀ᶠ n : ℕ in atTop, ∃ s ∈ Set.Icc u w, seq n s < d := by
  have hT : 0 ≤ T := hu0.trans (huw.le.trans hwT)
  rcases hmax with ⟨η, hη, hη_le⟩
  let g := normTent ((u + w) / 2) ((w - u) / 2)
  let I := ∫ s in (0 : ℝ)..T, g s
  have hI_pos : 0 < I := intervalIntegral_normTent_pos huw hu0 hwT
  have hg_cont : Continuous g := continuous_normTent _ _
  have hlim := tendsto_integral_mul_of_sConverges hT hg_cont.continuousOn hconv
  have htarget : ∫ s in (0 : ℝ)..T, g s * x₀ s < (d - η / 2) * I := by
    have hx₀_int := intervalIntegrable_mul_of_isCadlagOn hT hg_cont.continuousOn x₀.isCadlagOn
    have hhi_int : IntervalIntegrable (fun s ↦ (d - η) * g s) volume 0 T :=
      (hg_cont.intervalIntegrable 0 T).const_mul (d - η)
    have hmono : (∫ s in (0 : ℝ)..T, g s * x₀ s) ≤ (d - η) * I := by
      have heq : (d - η) * I = ∫ s in (0 : ℝ)..T, (d - η) * g s :=
        (intervalIntegral.integral_const_mul (d - η) g).symm
      rw [heq]
      refine intervalIntegral.integral_mono_on hT hx₀_int hhi_int fun s _ ↦ ?_
      by_cases hs : s ∈ Set.Icc u w
      · calc g s * x₀ s ≤ g s * (d - η) :=
            mul_le_mul_of_nonneg_left (hη_le s hs) (normTent_nonneg _ _ s)
          _ = (d - η) * g s := mul_comm _ _
      · have hg0 : g s = 0 := normTent_eq_zero_of_notMem_Icc huw hs
        rw [hg0, zero_mul, mul_zero]
    nlinarith
  have hev : ∀ᶠ n : ℕ in atTop, ∫ s in (0 : ℝ)..T, g s * seq n s < (d - η / 2) * I :=
    (tendsto_order.mp hlim).2 ((d - η / 2) * I) htarget
  refine hev.mono fun n hn ↦ ?_
  by_contra hnone
  push Not at hnone
  have hyn_int := intervalIntegrable_mul_of_isCadlagOn hT hg_cont.continuousOn (seq n).isCadlagOn
  have hd_int : IntervalIntegrable (fun s ↦ d * g s) volume 0 T :=
    (hg_cont.intervalIntegrable 0 T).const_mul d
  have hge : d * I ≤ ∫ s in (0 : ℝ)..T, g s * seq n s := by
    have heq : d * I = ∫ s in (0 : ℝ)..T, d * g s := (intervalIntegral.integral_const_mul d g).symm
    rw [heq]
    refine intervalIntegral.integral_mono_on hT hd_int hyn_int fun s _ ↦ ?_
    by_cases hs : s ∈ Set.Icc u w
    · calc d * g s = g s * d := mul_comm _ _
        _ ≤ g s * seq n s := mul_le_mul_of_nonneg_left (hnone s hs) (normTent_nonneg _ _ s)
    · have hg0 : g s = 0 := normTent_eq_zero_of_notMem_Icc huw hs
      rw [hg0, mul_zero, zero_mul]
  nlinarith

/-- Example 4.11 (`Cadlaguity_ArXiv.tex:490`): `sTopology T` is submetrizable whenever `0 ≤ T`. -/
theorem isSubmetrizableSpace_sTopology {T : ℝ} (hT : 0 ≤ T) :
    @IsSubmetrizableSpace (CadlagOnIcc T) (sTopology T) := by
  let : TopologicalSpace (CadlagOnIcc T) := sTopology T
  rcases exists_surjective_nat (Option (ℚ × ℕ)) with ⟨enum, henum⟩
  let obs : ℕ → CadlagOnIcc T → ℝ := fun k x ↦
    match enum k with
    | none => x T
    | some (q, m) => ∫ s in (0 : ℝ)..T, normTent (q : ℝ) (1 / ((m : ℝ) + 1)) s * x s
  have hcont : ∀ k : ℕ, Continuous (obs k) := by
    intro k
    dsimp only [obs]
    cases enum k with
    | none => exact continuous_eval_top_sTopology hT
    | some p => exact continuous_integral_mul_sTopology hT (continuous_normTent _ _).continuousOn
  have hsep : ∀ ⦃x y : CadlagOnIcc T⦄, (∀ k : ℕ, obs k x = obs k y) → x = y := by
    intro x y hxy
    refine CadlagOnIcc.ext_Icc hT fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.2 with rfl | htT
    · rcases henum none with ⟨k₀, hk₀⟩
      have heq := hxy k₀
      dsimp only [obs] at heq
      rwa [hk₀] at heq
    · by_contra hne
      let η := |x t - y t| / 4
      have hη_pos : 0 < η := by positivity
      have hrcx := ((isCadlagOn_def T x).mp x.isCadlagOn).1 t ⟨ht.1, htT⟩
      have hrcy := ((isCadlagOn_def T y).mp y.isCadlagOn).1 t ⟨ht.1, htT⟩
      have hx_ball : ∀ᶠ s in 𝓝[>] t, |x s - x t| ≤ η :=
        (Metric.tendsto_nhds.mp hrcx.tendsto η hη_pos).mono fun s hs ↦ by
          simpa [Real.dist_eq] using hs.le
      have hy_ball : ∀ᶠ s in 𝓝[>] t, |y s - y t| ≤ η :=
        (Metric.tendsto_nhds.mp hrcy.tendsto η hη_pos).mono fun s hs ↦ by
          simpa [Real.dist_eq] using hs.le
      rcases mem_nhdsGT_iff_exists_Ioo_subset.mp (hx_ball.and hy_ball) with ⟨b, htb, hb⟩
      let b' := min b T
      have htb' : t < b' := lt_min htb htT
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < (b' - t) / 4 by positivity)
      let r : ℝ := 1 / ((m : ℝ) + 1)
      have hr_pos : 0 < r := by positivity
      have hr4 : 4 * r < b' - t := by
        dsimp only [r]
        linarith
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show t + r < t + 2 * r by linarith)
      let u := (q : ℝ) - r
      let w := (q : ℝ) + r
      have huw : u < w := by dsimp only [u, w]; linarith
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith [ht.1]
      have hwT : w ≤ T := by
        have hw_le_b' : w ≤ b' := by dsimp only [w]; linarith
        exact hw_le_b'.trans (min_le_right b T)
      have hcenter : (u + w) / 2 = (q : ℝ) := by dsimp only [u, w]; ring
      have hrad : (w - u) / 2 = r := by dsimp only [u, w]; ring
      have hclose_x : ∀ s ∈ Set.Icc u w, |x s - x t| ≤ η := by
        intro s hs
        have hts : t < s := by dsimp only [u] at hs; linarith [hs.1]
        have hsb : s < b := by dsimp only [w] at hs; linarith [hs.2, min_le_left b T]
        exact (hb ⟨hts, hsb⟩).1
      have hclose_y : ∀ s ∈ Set.Icc u w, |y s - y t| ≤ η := by
        intro s hs
        have hts : t < s := by dsimp only [u] at hs; linarith [hs.1]
        have hsb : s < b := by dsimp only [w] at hs; linarith [hs.2, min_le_left b T]
        exact (hb ⟨hts, hsb⟩).2
      have hbx := abs_integral_normTent_mul_sub_le huw hu0 hwT hη_pos.le x.isCadlagOn hclose_x
      have hby := abs_integral_normTent_mul_sub_le huw hu0 hwT hη_pos.le y.isCadlagOn hclose_y
      have hI_pos := intervalIntegral_normTent_pos huw hu0 hwT
      rw [hcenter, hrad] at hbx hby hI_pos
      rcases henum (some (q, m)) with ⟨k, hk⟩
      have heq := hxy k
      dsimp only [obs] at heq
      rw [hk] at heq
      dsimp only at heq
      dsimp only [r] at hbx hby hI_pos
      let I := ∫ s in (0 : ℝ)..T, normTent (q : ℝ) (1 / ((m : ℝ) + 1)) s
      let Jx := ∫ s in (0 : ℝ)..T, normTent (q : ℝ) (1 / ((m : ℝ) + 1)) s * x s
      let Jy := ∫ s in (0 : ℝ)..T, normTent (q : ℝ) (1 / ((m : ℝ) + 1)) s * y s
      have hI_pos' : 0 < I := hI_pos
      have hbx' : |x t * I - Jx| ≤ η * I := by
        simpa only [I, Jx, abs_sub_comm] using hbx
      have hby' : |Jy - y t * I| ≤ η * I := hby
      have heq' : Jx = Jy := heq
      have hxy_mul : |x t - y t| * I ≤ 2 * η * I := by
        calc |x t - y t| * I
            = |(x t - y t) * I| := by rw [abs_mul, abs_of_pos hI_pos']
          _ = |x t * I - y t * I| := by rw [sub_mul]
          _ ≤ |x t * I - Jx| + |Jx - y t * I| := abs_sub_le _ _ _
          _ = |x t * I - Jx| + |Jy - y t * I| := by rw [heq']
          _ ≤ η * I + η * I := add_le_add hbx' hby'
          _ = 2 * η * I := by ring
      have hle : |x t - y t| ≤ 2 * η := le_of_mul_le_mul_right hxy_mul hI_pos'
      have hpos : 0 < |x t - y t| := abs_sub_pos.mpr hne
      dsimp only [η] at hle
      linarith
  exact isSubmetrizableSpace_of_countable_separating obs hcont hsep

/-- `sTopology T` is Hausdorff whenever `0 ≤ T`. -/
theorem t2Space_sTopology {T : ℝ} (hT : 0 ≤ T) :
    @T2Space (CadlagOnIcc T) (sTopology T) :=
  @IsSubmetrizableSpace.t2Space (CadlagOnIcc T) (sTopology T) (isSubmetrizableSpace_sTopology hT)

/-- Urysohn subsequence lemma for `sTopology T`: every sequence converging in `sTopology T`
admits a subsequence converging in `sConverges`. -/
theorem exists_subseq_sConverges_of_tendsto_sTopology {T : ℝ} (hT : 0 ≤ T)
    {u : ℕ → CadlagOnIcc T} {x₀ : CadlagOnIcc T}
    (hu : Tendsto u atTop (@nhds (CadlagOnIcc T) (sTopology T) x₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ sConverges (u ∘ φ) x₀ := by
  let : TopologicalSpace (CadlagOnIcc T) := sTopology T
  have : T2Space (CadlagOnIcc T) := t2Space_sTopology hT
  by_cases hfreq : ∃ᶠ n : ℕ in atTop, u n = x₀
  · rcases extraction_of_frequently_atTop hfreq with ⟨φ, hφ, hφ_eq⟩
    refine ⟨φ, hφ, ?_⟩
    have hconst : (u ∘ φ) = fun _ ↦ x₀ := funext hφ_eq
    rw [hconst]
    exact sConverges_const hT x₀
  · rw [Filter.not_frequently] at hfreq
    rcases Filter.eventually_atTop.mp hfreq with ⟨N, hN⟩
    let F : Set (CadlagOnIcc T) := u '' Set.Ici N
    by_contra hno
    push Not at hno
    have hFc_open : IsOpen Fᶜ := by
      rw [isOpen_sTopology_iff]
      intro w z₀ hw hz₀
      by_contra hnot_ev
      rw [Filter.not_eventually] at hnot_ev
      have hfreqF : ∃ᶠ k : ℕ in atTop, w k ∈ F := by
        simpa using hnot_ev
      rcases extraction_of_frequently_atTop hfreqF with ⟨ψ, hψ, hψ_mem⟩
      choose m hm_ge hm_eq using fun k ↦ hψ_mem k
      by_cases hm_fin : (Set.range m).Finite
      · have : Finite (Set.range m) := hm_fin.to_subtype
        rcases Finite.exists_infinite_fiber (fun k : ℕ ↦ (⟨m k, ⟨k, rfl⟩⟩ : Set.range m)) with
          ⟨⟨m₀, _⟩, hinf⟩
        have hfreq_m₀ : ∃ᶠ k : ℕ in atTop, m k = m₀ := by
          rw [Filter.frequently_atTop]
          intro a
          by_contra hall
          push Not at hall
          have hsub : ((fun k : ℕ ↦ (⟨m k, ⟨k, rfl⟩⟩ : Set.range m)) ⁻¹' {⟨m₀, ‹_›⟩}) ⊆
              (Finset.range a : Set ℕ) := by
            intro k hk
            rw [Finset.mem_coe, Finset.mem_range]
            by_contra hge
            exact hall k (by omega) (congrArg Subtype.val hk)
          exact (Set.infinite_coe_iff.mp hinf) ((Finset.finite_toSet (Finset.range a)).subset hsub)
        rcases extraction_of_frequently_atTop hfreq_m₀ with ⟨ρ, hρ, hρ_m⟩
        have hlim_const : Tendsto (w ∘ ψ ∘ ρ) atTop (𝓝 (u m₀)) :=
          tendsto_atTop_of_eventually_const (i₀ := 0) fun r _ ↦ by
            simp only [Function.comp_apply, ← hm_eq (ρ r), hρ_m r]
        have hlim_z₀ : Tendsto (w ∘ ψ ∘ ρ) atTop (𝓝 z₀) :=
          (tendsto_sTopology_of_sConverges hw).comp (hψ.comp hρ).tendsto_atTop
        have hz₀_eq : z₀ = u m₀ := tendsto_nhds_unique hlim_z₀ hlim_const
        have hm₀_ge : N ≤ m₀ := by
          have h1 := hm_ge (ρ 0)
          rwa [hρ_m 0] at h1
        exact hz₀ (hz₀_eq ▸ ⟨m₀, hm₀_ge, rfl⟩)
      · rw [Set.not_finite] at hm_fin
        have hunbdd : ∀ B : ℕ, ∃ k : ℕ, B < m k := by
          intro B
          by_contra hall
          push Not at hall
          have hsub : Set.range m ⊆ (Finset.range (B + 1) : Set ℕ) := by
            rintro _ ⟨k, rfl⟩
            rw [Finset.mem_coe, Finset.mem_range]
            have := hall k
            omega
          exact hm_fin ((Finset.finite_toSet (Finset.range (B + 1))).subset hsub)
        have hnext : ∀ prev : ℕ, ∃ k : ℕ, prev < k ∧ m prev < m k := by
          intro prev
          let S_le : Finset ℕ := (Finset.range (prev + 1)).image m
          let M : ℕ := max (m prev) (S_le.sup id)
          rcases hunbdd M with ⟨k, hmk⟩
          have hgt_mp : m prev < m k := lt_of_le_of_lt (le_max_left _ _) hmk
          have hgt_prev : prev < k := by
            by_contra hle
            have hmem : m k ∈ S_le :=
              Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
            have hle_sup : m k ≤ M := (Finset.le_sup (f := id) hmem).trans (le_max_right _ _)
            omega
          exact ⟨k, hgt_prev, hgt_mp⟩
        let ρ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (hnext prev))
        have hρ_succ : ∀ r : ℕ, ρ r < ρ (r + 1) ∧ m (ρ r) < m (ρ (r + 1)) := fun r ↦
          Classical.choose_spec (hnext (ρ r))
        have hρ_mono : StrictMono ρ := strictMono_nat_of_lt_succ fun r ↦ (hρ_succ r).1
        have hmρ_mono : StrictMono (m ∘ ρ) := strictMono_nat_of_lt_succ fun r ↦ (hρ_succ r).2
        have hlim_z₀ : Tendsto (w ∘ ψ ∘ ρ) atTop (𝓝 z₀) :=
          (tendsto_sTopology_of_sConverges hw).comp (hψ.comp hρ_mono).tendsto_atTop
        have hlim_x₀ : Tendsto (u ∘ (m ∘ ρ)) atTop (𝓝 x₀) :=
          hu.comp hmρ_mono.tendsto_atTop
        have heq_seq : w ∘ ψ ∘ ρ = u ∘ (m ∘ ρ) := funext fun r ↦ (hm_eq (ρ r)).symm
        have hz₀_eq : z₀ = x₀ := tendsto_nhds_unique (heq_seq ▸ hlim_z₀) hlim_x₀
        have hsconv : sConverges (u ∘ (m ∘ ρ)) x₀ := by
          rw [← heq_seq, ← hz₀_eq]
          exact hw.comp (hψ.comp hρ_mono)
        exact hno (m ∘ ρ) hmρ_mono hsconv
    have hx₀_Fc : x₀ ∈ Fᶜ := by
      rintro ⟨n, hn, hnx₀⟩
      exact hN n hn hnx₀
    rcases (Filter.eventually_atTop.mp (hu (hFc_open.mem_nhds hx₀_Fc))) with ⟨M, hM⟩
    have hmemF : u (max M N) ∈ F := ⟨max M N, show N ≤ max M N from le_max_right M N, rfl⟩
    exact hM (max M N) (le_max_left M N) hmemF

end NormTentAndSubmetrizability

section LowerSemicontinuity

private lemma exists_small_right_osc {T : ℝ} {x₀ : CadlagOnIcc T} {t δ : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) T) (hδ : 0 < δ) :
    ∃ b ∈ Set.Ioc t T, ∀ s ∈ Set.Icc t b, |x₀ s - x₀ t| ≤ δ := by
  have hrc := ((isCadlagOn_def T x₀).mp x₀.isCadlagOn).1 t ht
  have hball : ∀ᶠ s in 𝓝[>] t, |x₀ s - x₀ t| ≤ δ :=
    (Metric.tendsto_nhds.mp hrc.tendsto δ hδ).mono fun s hs ↦ by
      simpa [Real.dist_eq] using hs.le
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hball with ⟨b₀, htb₀, hb₀⟩
  let b := (t + min b₀ T) / 2
  have htb : t < b := by dsimp only [b]; linarith [lt_min htb₀ ht.2]
  have hbT : b ≤ T := by dsimp only [b]; linarith [min_le_right b₀ T, ht.2]
  have hbb₀ : b < b₀ := by dsimp only [b]; linarith [min_le_left b₀ T, lt_min htb₀ ht.2]
  refine ⟨b, ⟨htb, hbT⟩, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hts
  · simp only [sub_self, abs_zero]; exact hδ.le
  · exact hb₀ ⟨hts, hs.2.trans_lt hbb₀⟩

/-- `uniformNormOn T` is sequentially lower semicontinuous with respect to `sTopology T`
(Example 4.11, `Cadlaguity_ArXiv.tex:512`). -/
theorem isSeqLowerSemicontinuous_uniformNormOn_sTopology {T : ℝ} (hT : 0 ≤ T) :
    @IsSeqLowerSemicontinuous (CadlagOnIcc T) (sTopology T) (fun x ↦ uniformNormOn T x) := by
  refine isSeqLowerSemicontinuous_of_sConverges fun u x₀ hu c hc ↦ ?_
  by_cases hc_neg : c < 0
  · exact Eventually.of_forall fun n ↦
      lt_of_lt_of_le hc_neg (uniformNormOn_nonneg_of_isCadlagOn hT (u n).isCadlagOn)
  · push Not at hc_neg
    rw [uniformNormOn_def] at hc
    obtain ⟨_, ⟨t, ht, rfl⟩, hct⟩ := (lt_csSup_iff
      (bddAbove_abs_image_Icc_of_isCadlagOn hT x₀.isCadlagOn)
      ⟨|x₀ 0|, 0, ⟨le_rfl, hT⟩, rfl⟩).mp hc
    dsimp only at hct
    rcases eq_or_lt_of_le ht.2 with ht_eq | htT
    · rw [ht_eq] at hct
      have heval := tendsto_eval_top_of_sConverges hT hu
      have hnorm : Tendsto (fun n : ℕ ↦ |u n T|) atTop (𝓝 |x₀ T|) :=
        continuous_abs.continuousAt.tendsto.comp heval
      exact ((tendsto_order.mp hnorm).1 c hct).mono fun n hn ↦
        lt_of_lt_of_le hn (abs_le_uniformNormOn_of_isCadlagOn hT (u n).isCadlagOn ⟨hT, le_rfl⟩)
    · let δ := (|x₀ t| - c) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      obtain ⟨b, ⟨htb, hbT⟩, hclose⟩ := exists_small_right_osc (x₀ := x₀) ⟨ht.1, htT⟩ hδ
      rcases le_or_gt 0 (x₀ t) with hxt_nn | hxt_neg
      · rw [abs_of_nonneg hxt_nn] at hct
        have hmin : ∃ η > 0, ∀ s ∈ Set.Icc t b, c + η ≤ x₀ s := by
          refine ⟨δ / 2, by positivity, fun s hs ↦ ?_⟩
          have := (abs_le.mp (hclose s hs)).1
          dsimp only [δ] at *; rw [abs_of_nonneg hxt_nn] at *; linarith
        refine (eventually_exists_gt_in_Icc_of_sConverges htb ht.1 hbT hu hmin).mono
          fun n ⟨s, hs, hcs⟩ ↦ ?_
        have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.trans hs.1, hs.2.trans hbT⟩
        have hc_abs : c < |u n s| := lt_of_lt_of_le hcs (le_abs_self _)
        exact lt_of_lt_of_le hc_abs (abs_le_uniformNormOn_of_isCadlagOn hT (u n).isCadlagOn hs_Icc)
      · rw [abs_of_neg hxt_neg] at hct
        have hmax : ∃ η > 0, ∀ s ∈ Set.Icc t b, x₀ s ≤ (-c) - η := by
          refine ⟨δ / 2, by positivity, fun s hs ↦ ?_⟩
          have := (abs_le.mp (hclose s hs)).2
          dsimp only [δ] at *; rw [abs_of_neg hxt_neg] at *; linarith
        refine (eventually_exists_lt_in_Icc_of_sConverges htb ht.1 hbT hu hmax).mono
          fun n ⟨s, hs, hcs⟩ ↦ ?_
        have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.trans hs.1, hs.2.trans hbT⟩
        have hc_abs : c < |u n s| := lt_of_lt_of_le (by linarith) (neg_le_abs _)
        exact lt_of_lt_of_le hc_abs (abs_le_uniformNormOn_of_isCadlagOn hT (u n).isCadlagOn hs_Icc)

/-- `upcrossingsOn T a b` (`a < b`) is sequentially lower semicontinuous with respect to
`sTopology T` (Example 4.11, `Cadlaguity_ArXiv.tex:512`). -/
theorem isSeqLowerSemicontinuous_upcrossingsOn_sTopology {T a b : ℝ} (hT : 0 ≤ T) (hab : a < b) :
    @IsSeqLowerSemicontinuous (CadlagOnIcc T) (sTopology T)
      (fun x ↦ (upcrossingsOn T a b x : ℝ)) := by
  refine isSeqLowerSemicontinuous_of_sConverges fun u x₀ hu c hc ↦ ?_
  by_cases hc_neg : c < 0
  · exact Eventually.of_forall fun n ↦ lt_of_lt_of_le hc_neg (Nat.cast_nonneg _)
  · push Not at hc_neg
    let k := upcrossingsOn T a b x₀
    have hk_pos : 1 ≤ k := by
      have hk_real : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt hc_neg hc
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp hk_real)
    have hmem_k : HasUpcrossings T a b x₀ k := by
      dsimp only [k]
      rw [upcrossingsOn_def]
      have hne : {m : ℕ | HasUpcrossings T a b x₀ m}.Nonempty := ⟨0, by
        change HasUpcrossings T a b x₀ 0
        rw [hasUpcrossings_def]
        exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩⟩
      exact Nat.sSup_mem hne (bddAbove_hasUpcrossings_of_isCadlagOn hT hab x₀.isCadlagOn)
    rw [hasUpcrossings_def] at hmem_k
    rcases hmem_k with ⟨t, ht_mono, ht_Icc, ht_up⟩
    have hne_fin : (Finset.univ : Finset (Fin (2 * k))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hex_bound : ∀ j : Fin (2 * k), ∃ η > 0,
        (j.1 % 2 = 0 → x₀ (t j) + 2 * η ≤ a) ∧ (j.1 % 2 = 1 → b + 2 * η ≤ x₀ (t j)) := by
      intro j
      rcases Nat.mod_two_eq_zero_or_one j.1 with hj0 | hj1
      · let i : Fin k := ⟨j.1 / 2, by omega⟩
        have hj_eq : t j = t ⟨2 * i.1, by omega⟩ := congrArg t (Fin.ext (by dsimp [i]; omega))
        have hlt := (ht_up i).1
        rw [← hj_eq] at hlt
        exact ⟨(a - x₀ (t j)) / 3, by linarith, fun _ ↦ by linarith, fun h ↦ by omega⟩
      · let i : Fin k := ⟨j.1 / 2, by omega⟩
        have hj_eq : t j = t ⟨2 * i.1 + 1, by omega⟩ := congrArg t (Fin.ext (by dsimp [i]; omega))
        have hgt := (ht_up i).2
        rw [← hj_eq] at hgt
        exact ⟨(x₀ (t j) - b) / 3, by linarith, fun h ↦ by omega, fun _ ↦ by linarith⟩
    choose η_j hη_pos hη_bnd using hex_bound
    let η := Finset.univ.inf' hne_fin η_j
    have hη_pos_all : 0 < η := (Finset.lt_inf'_iff hne_fin).mpr fun j _ ↦ hη_pos j
    have hex_b : ∀ j : Fin (2 * k),
        ∃ bj : ℝ, t j ≤ bj ∧ bj ≤ T ∧ (t j < T → t j < bj) ∧
          (∀ j' : Fin (2 * k), j < j' → bj < t j') ∧
          ∀ s ∈ Set.Icc (t j) bj, |x₀ s - x₀ (t j)| ≤ η := by
      intro j
      by_cases hjT : t j = T
      · refine ⟨T, hjT.le, le_rfl, fun h ↦ absurd hjT h.ne, fun j' hjj' ↦ ?_, fun s hs ↦ ?_⟩
        · exfalso
          have hle := (ht_Icc j').2
          have hlt := ht_mono hjj'
          linarith
        · have hs_eq : s = t j := le_antisymm (hs.2.trans hjT.symm.le) hs.1
          rw [hs_eq, sub_self, abs_zero]
          exact hη_pos_all.le
      · have hj_lt_T : t j < T := lt_of_le_of_ne (ht_Icc j).2 hjT
        obtain ⟨b₁, ⟨htb₁, hb₁T⟩, hclose⟩ :=
          exists_small_right_osc (x₀ := x₀) ⟨(ht_Icc j).1, hj_lt_T⟩ hη_pos_all
        by_cases hj_last : j.1 + 1 < 2 * k
        · let jnext : Fin (2 * k) := ⟨j.1 + 1, hj_last⟩
          have htnext : t j < t jnext := ht_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
          let bj := min b₁ ((t j + t jnext) / 2)
          refine ⟨bj, le_min htb₁.le (by linarith), (min_le_left _ _).trans hb₁T,
            fun _ ↦ lt_min htb₁ (by linarith), fun j' hjj' ↦ ?_, fun s hs ↦ ?_⟩
          · have hle_next : t jnext ≤ t j' := ht_mono.monotone (Fin.mk_le_mk.mpr (by omega))
            have hlt_next : bj < t jnext := lt_of_le_of_lt (min_le_right _ _) (by linarith)
            exact hlt_next.trans_le hle_next
          · exact hclose s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
        · refine ⟨b₁, htb₁.le, hb₁T, fun _ ↦ htb₁, fun j' hjj' ↦ ?_, hclose⟩
          exfalso
          have := j'.2
          omega
    choose bj htj_le hb_T htj_lt hbj_lt hb_close using hex_b
    have hev_j : ∀ j : Fin (2 * k), ∀ᶠ n : ℕ in atTop,
        ∃ s ∈ Set.Icc (t j) (bj j),
          (j.1 % 2 = 0 → u n s < a) ∧ (j.1 % 2 = 1 → b < u n s) := by
      intro j
      have hη_le : η ≤ η_j j := Finset.inf'_le η_j (Finset.mem_univ j)
      by_cases hjT : t j = T
      · rcases Nat.mod_two_eq_zero_or_one j.1 with hj0 | hj1
        · have hlim := tendsto_eval_top_of_sConverges hT hu
          have hxt : x₀ T < a := by
            have h1 := (hη_bnd j).1 hj0
            rw [hjT] at h1
            linarith [hη_pos j]
          exact ((tendsto_order.mp hlim).2 a hxt).mono fun n hn ↦
            ⟨T, ⟨hjT.le, hjT.symm.le.trans (htj_le j)⟩, fun _ ↦ hn, fun h ↦ by omega⟩
        · have hlim := tendsto_eval_top_of_sConverges hT hu
          have hxt : b < x₀ T := by
            have h1 := (hη_bnd j).2 hj1
            rw [hjT] at h1
            linarith [hη_pos j]
          exact ((tendsto_order.mp hlim).1 b hxt).mono fun n hn ↦
            ⟨T, ⟨hjT.le, hjT.symm.le.trans (htj_le j)⟩, fun h ↦ by omega, fun _ ↦ hn⟩
      · have hj_lt_T : t j < T := lt_of_le_of_ne (ht_Icc j).2 hjT
        have htbj : t j < bj j := htj_lt j hj_lt_T
        rcases Nat.mod_two_eq_zero_or_one j.1 with hj0 | hj1
        · have hmax : ∃ η' > 0, ∀ s ∈ Set.Icc (t j) (bj j), x₀ s ≤ a - η' := by
            refine ⟨η, hη_pos_all, fun s hs ↦ ?_⟩
            have h1 := (abs_le.mp (hb_close j s hs)).2
            have h2 := (hη_bnd j).1 hj0
            linarith
          exact (eventually_exists_lt_in_Icc_of_sConverges htbj (ht_Icc j).1 (hb_T j) hu hmax).mono
            fun n ⟨s, hs, hlt⟩ ↦ ⟨s, hs, fun _ ↦ hlt, fun h ↦ by omega⟩
        · have hmin : ∃ η' > 0, ∀ s ∈ Set.Icc (t j) (bj j), b + η' ≤ x₀ s := by
            refine ⟨η, hη_pos_all, fun s hs ↦ ?_⟩
            have h1 := (abs_le.mp (hb_close j s hs)).1
            have h2 := (hη_bnd j).2 hj1
            linarith
          exact (eventually_exists_gt_in_Icc_of_sConverges htbj (ht_Icc j).1 (hb_T j) hu hmin).mono
            fun n ⟨s, hs, hgt⟩ ↦ ⟨s, hs, fun h ↦ by omega, fun _ ↦ hgt⟩
    have hev_all : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (2 * k),
        ∃ s ∈ Set.Icc (t j) (bj j),
          (j.1 % 2 = 0 → u n s < a) ∧ (j.1 % 2 = 1 → b < u n s) :=
      Filter.eventually_all.mpr hev_j
    refine hev_all.mono fun n hn ↦ ?_
    choose s hs_mem hs_val using hn
    have hk_le : k ≤ upcrossingsOn T a b (u n) := by
      rw [upcrossingsOn_def]
      refine le_csSup (bddAbove_hasUpcrossings_of_isCadlagOn hT hab (u n).isCadlagOn) ?_
      change HasUpcrossings T a b (u n) k
      rw [hasUpcrossings_def]
      refine ⟨s, fun j j' hjj' ↦ ?_, fun j ↦ ⟨(ht_Icc j).1.trans (hs_mem j).1,
        (hs_mem j).2.trans (hb_T j)⟩, fun i ↦ ?_⟩
      · exact (hs_mem j).2.trans_lt ((hbj_lt j j' hjj').trans_le (hs_mem j').1)
      · have h1 : (2 * i.1) % 2 = 0 := by omega
        have h2 : (2 * i.1 + 1) % 2 = 1 := by omega
        exact ⟨(hs_val ⟨2 * i.1, by omega⟩).1 h1, (hs_val ⟨2 * i.1 + 1, by omega⟩).2 h2⟩
    have hk_cast : (k : ℝ) ≤ (upcrossingsOn T a b (u n) : ℝ) := Nat.cast_le.mpr hk_le
    linarith

/-- `oscillationsOn T η` (`η > 0`) is sequentially lower semicontinuous with respect to
`sTopology T` (Example 4.11, `Cadlaguity_ArXiv.tex:512`). -/
theorem isSeqLowerSemicontinuous_oscillationsOn_sTopology {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η) :
    @IsSeqLowerSemicontinuous (CadlagOnIcc T) (sTopology T)
      (fun x ↦ (oscillationsOn T η x : ℝ)) := by
  refine isSeqLowerSemicontinuous_of_sConverges fun u x₀ hu c hc ↦ ?_
  by_cases hc_neg : c < 0
  · exact Eventually.of_forall fun n ↦ lt_of_lt_of_le hc_neg (Nat.cast_nonneg _)
  · push Not at hc_neg
    let k := oscillationsOn T η x₀
    have hk_pos : 1 ≤ k := by
      have hk_real : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt hc_neg hc
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp hk_real)
    have hmem_k : HasOscillations T η x₀ k := by
      dsimp only [k]
      rw [oscillationsOn_def]
      have hne : {m : ℕ | HasOscillations T η x₀ m}.Nonempty := ⟨0, by
        change HasOscillations T η x₀ 0
        rw [hasOscillations_def]
        exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩⟩
      exact Nat.sSup_mem hne (bddAbove_hasOscillations_of_isCadlagOn hT hη x₀.isCadlagOn)
    rw [hasOscillations_def] at hmem_k
    rcases hmem_k with ⟨t, ht_mono, ht_Icc, ht_osc⟩
    have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let δ_i : Fin k → ℝ := fun i ↦
      (|x₀ (t ⟨2 * i.1 + 1, by omega⟩) - x₀ (t ⟨2 * i.1, by omega⟩)| - η) / 5
    have hδ_pos : ∀ i : Fin k, 0 < δ_i i := fun i ↦ by
      dsimp only [δ_i]
      linarith [(ht_osc i).2]
    let δ := Finset.univ.inf' hne_k δ_i
    have hδ_all : 0 < δ := (Finset.lt_inf'_iff hne_k).mpr fun i _ ↦ hδ_pos i
    have ht_lt_T : ∀ j : Fin (2 * k), j.1 < 2 * k - 1 → t j < T := by
      intro j hj
      by_cases hj_even : j.1 % 2 = 0
      · let i : Fin k := ⟨j.1 / 2, by omega⟩
        have hj_eq : t j = t ⟨2 * i.1, by omega⟩ := congrArg t (Fin.ext (by dsimp [i]; omega))
        rw [hj_eq]
        exact (ht_osc i).1.trans_le (ht_Icc ⟨2 * i.1 + 1, by omega⟩).2
      · have hi1 : j.1 / 2 + 1 < k := by omega
        let i : Fin k := ⟨j.1 / 2, by omega⟩
        let i1 : Fin k := ⟨j.1 / 2 + 1, hi1⟩
        have hj_eq : t j = t ⟨2 * i.1 + 1, by omega⟩ := congrArg t (Fin.ext (by dsimp [i]; omega))
        have hle : t j ≤ t ⟨2 * i1.1, by omega⟩ := by
          rw [hj_eq]
          exact ht_mono (Fin.mk_le_mk.mpr (by dsimp [i, i1]; omega))
        exact hle.trans_lt ((ht_osc i1).1.trans_le (ht_Icc ⟨2 * i1.1 + 1, by omega⟩).2)
    have hclose_right : ∀ j : Fin (2 * k), t j < T →
        ∃ b > t j, b ≤ T ∧ (∀ s ∈ Set.Icc (t j) b, |x₀ s - x₀ (t j)| ≤ δ) := by
      intro j hjT
      rcases exists_small_right_osc (x₀ := x₀) ⟨(ht_Icc j).1, hjT⟩ hδ_all with ⟨b, ⟨hb1, hb2⟩, hb3⟩
      exact ⟨b, hb1, hb2, hb3⟩
    choose b₀ htb₀ hb₀T hclose₀ using fun j : {j : Fin (2 * k) // t j < T} ↦
      hclose_right j.1 j.2
    -- Choose a uniform small step `r > 0` strictly smaller than every positive `t j' - t j` and
    -- every `b₀ j - t j`.
    let strictPairs := (Finset.univ : Finset (Fin (2 * k) × Fin (2 * k))).filter
      fun p ↦ t p.1 < t p.2
    let candR : Finset ℝ :=
      {1} ∪
      (strictPairs.image fun p ↦ t p.2 - t p.1) ∪
      (((Finset.univ : Finset (Fin (2 * k))).attach.filter fun j ↦ t j.1 < T).image
        fun j ↦ if hj : t j.1 < T then b₀ ⟨j.1, hj⟩ - t j.1 else 1)
    have hcand_ne : candR.Nonempty := ⟨1, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_singleton_self 1))⟩
    have hcand_pos : ∀ x ∈ candR, 0 < x := by
      intro x hx
      simp only [candR, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, Finset.mem_attach, true_and, strictPairs] at hx
      rcases hx with (rfl | ⟨p, hp, rfl⟩) | ⟨j, hj, rfl⟩
      · exact zero_lt_one
      · exact sub_pos.mpr hp
      · simp only [hj, ↓reduceDIte]
        exact sub_pos.mpr (htb₀ ⟨j.1, hj⟩)
    let r := (candR.inf' hcand_ne id) / 2
    have hr_pos : 0 < r := by
      have hinf_pos : 0 < candR.inf' hcand_ne id :=
        (Finset.lt_inf'_iff hcand_ne).mpr fun x hx ↦ hcand_pos x hx
      dsimp only [r]; linarith
    have hr_gap : ∀ {j j' : Fin (2 * k)}, t j < t j' → 2 * r ≤ t j' - t j := by
      intro j j' hlt
      have hmem : t j' - t j ∈ candR := Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(j, j'),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩))
      have hinf := Finset.inf'_le id hmem
      dsimp only [r, id] at *; linarith
    have hr_b₀ : ∀ (j : Fin (2 * k)) (hj : t j < T), t j + 2 * r ≤ b₀ ⟨j, hj⟩ := by
      intro j hj
      have hmem : b₀ ⟨j, hj⟩ - t j ∈ candR := by
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j, Finset.mem_univ j⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hj⟩, ?_⟩)
        simp only [hj, ↓reduceDIte]
      have hinf := Finset.inf'_le id hmem
      dsimp only [r, id] at *; linarith
    let aInt : Fin (2 * k) → ℝ := fun j ↦
      if hj_even : j.1 % 2 = 0 then
        if hpos : 0 < j.1 then
          if t ⟨j.1 - 1, by omega⟩ = t j then t j + r / 2 else t j
        else t j
      else t j
    let bInt : Fin (2 * k) → ℝ := fun j ↦
      if hj_even : j.1 % 2 = 0 then
        if hpos : 0 < j.1 then
          if t ⟨j.1 - 1, by omega⟩ = t j then t j + r else t j + r / 2
        else t j + r / 2
      else
        if t j < T then t j + r / 2 else T
    have ha_ge : ∀ j : Fin (2 * k), t j ≤ aInt j := fun j ↦ by
      dsimp only [aInt]; split_ifs <;> linarith
    have ha_le_b : ∀ j : Fin (2 * k), t j < T → aInt j < bInt j := fun j hjT ↦ by
      dsimp only [aInt, bInt]; split_ifs <;> linarith
    have hb_le_b₀ : ∀ (j : Fin (2 * k)) (hj : t j < T), bInt j ≤ b₀ ⟨j, hj⟩ := fun j hj ↦ by
      have h1 := hr_b₀ j hj
      dsimp only [bInt]; split_ifs <;> linarith
    have hb_le_T : ∀ j : Fin (2 * k), bInt j ≤ T := fun j ↦ by
      by_cases hj : t j < T
      · exact (hb_le_b₀ j hj).trans (hb₀T ⟨j, hj⟩)
      · have hjT : t j = T := le_antisymm (ht_Icc j).2 (not_lt.mp hj)
        have hj_last : j.1 = 2 * k - 1 := by
          by_contra hne
          have hlt := ht_lt_T j (by omega)
          linarith
        have hj_odd : j.1 % 2 = 1 := by omega
        have hj_ne : j.1 % 2 ≠ 0 := by omega
        simp only [bInt, hj_ne, ↓reduceDIte, hj, ↓reduceIte, le_rfl]
    have ha_le_T_last : ∀ j : Fin (2 * k), t j = T → aInt j = T ∧ bInt j = T := fun j hjT ↦ by
      have hj_last : j.1 = 2 * k - 1 := by
        by_contra hne
        exact (ht_lt_T j (by omega)).ne hjT
      have hj_ne : j.1 % 2 ≠ 0 := by omega
      have hnot : ¬ t j < T := by linarith
      simp only [aInt, bInt, hj_ne, ↓reduceDIte]
      exact ⟨hjT, ite_eq_right hnot⟩
    have hclose_Int : ∀ (j : Fin (2 * k)) {s : ℝ}, s ∈ Set.Icc (aInt j) (bInt j) →
        |x₀ s - x₀ (t j)| ≤ δ := by
      intro j s hs
      by_cases hj : t j < T
      · exact hclose₀ ⟨j, hj⟩ s ⟨(ha_ge j).trans hs.1, hs.2.trans (hb_le_b₀ j hj)⟩
      · have hjT : t j = T := le_antisymm (ht_Icc j).2 (not_lt.mp hj)
        rcases ha_le_T_last j hjT with ⟨haT, hbT⟩
        have hsT : s = T := le_antisymm (hbT ▸ hs.2) (haT ▸ hs.1)
        rw [hsT, hjT, sub_self, abs_zero]
        exact hδ_all.le
    have hsep_pair : ∀ (i : Fin k), bInt ⟨2 * i.1, by omega⟩ < aInt ⟨2 * i.1 + 1, by omega⟩ := by
      intro i
      let j₀ : Fin (2 * k) := ⟨2 * i.1, by omega⟩
      let j₁ : Fin (2 * k) := ⟨2 * i.1 + 1, by omega⟩
      have hgap := hr_gap (ht_osc i).1
      have ha₁ : aInt j₁ = t j₁ := by
        have hodd : j₁.1 % 2 ≠ 0 := by dsimp [j₁]; omega
        simp [aInt, hodd]
      have hb₀_le : bInt j₀ ≤ t j₀ + r := by
        dsimp only [bInt]; split_ifs <;> linarith
      rw [ha₁]
      change bInt j₀ < t j₁
      linarith
    have hsep_bridge : ∀ (i : Fin k) (hi : i.1 + 1 < k),
        bInt ⟨2 * i.1 + 1, by omega⟩ ≤ aInt ⟨2 * (i.1 + 1), by omega⟩ := by
      intro i hi
      let j₁ : Fin (2 * k) := ⟨2 * i.1 + 1, by omega⟩
      let j₂ : Fin (2 * k) := ⟨2 * (i.1 + 1), by omega⟩
      have hle : t j₁ ≤ t j₂ := ht_mono (Fin.le_def.mpr (by dsimp [j₁, j₂]; omega))
      have hj₁_lt_T : t j₁ < T := ht_lt_T j₁ (by dsimp [j₁]; omega)
      have hj₁_odd : j₁.1 % 2 ≠ 0 := by dsimp [j₁]; omega
      have hj₂_even : j₂.1 % 2 = 0 := by dsimp [j₂]; omega
      have hj₂_pos : 0 < j₂.1 := by dsimp [j₂]; omega
      have hpred : (⟨j₂.1 - 1, by omega⟩ : Fin (2 * k)) = j₁ :=
        Fin.ext (by dsimp [j₁, j₂]; omega)
      have hb₁_eq : bInt j₁ = t j₁ + r / 2 := by
        simp [bInt, hj₁_odd, hj₁_lt_T]
      by_cases heq : t j₁ = t j₂
      · have ha₂_eq : aInt j₂ = t j₂ + r / 2 := by
          simp only [aInt, hj₂_even, ↓reduceDIte, hj₂_pos, hpred, heq, ↓reduceIte]
        rw [hb₁_eq, ha₂_eq, heq]
      · have hlt : t j₁ < t j₂ := lt_of_le_of_ne hle heq
        have hgap := hr_gap hlt
        have ha₂_eq : aInt j₂ = t j₂ := by
          simp only [aInt, hj₂_even, ↓reduceDIte, hj₂_pos, hpred, heq, ↓reduceIte]
        rw [hb₁_eq, ha₂_eq]
        linarith
    have hdir : ∀ i : Fin k,
        (x₀ (t ⟨2 * i.1, by omega⟩) + η < x₀ (t ⟨2 * i.1 + 1, by omega⟩)) ∨
        (x₀ (t ⟨2 * i.1 + 1, by omega⟩) + η < x₀ (t ⟨2 * i.1, by omega⟩)) := fun i ↦ by
      rcases lt_abs.mp (ht_osc i).2 with hup | hdn
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    let wantLower : Fin (2 * k) → Prop := fun j ↦
      if hj_even : j.1 % 2 = 0 then
        x₀ (t ⟨2 * (j.1 / 2) + 1, by omega⟩) + η < x₀ (t ⟨2 * (j.1 / 2), by omega⟩)
      else
        x₀ (t ⟨2 * (j.1 / 2), by omega⟩) + η < x₀ (t ⟨2 * (j.1 / 2) + 1, by omega⟩)
    have hev_j : ∀ j : Fin (2 * k), ∀ᶠ n : ℕ in atTop,
        ∃ s ∈ Set.Icc (aInt j) (bInt j),
          (wantLower j → x₀ (t j) - 2 * δ < u n s) ∧
          (¬ wantLower j → u n s < x₀ (t j) + 2 * δ) := by
      intro j
      by_cases hj : t j < T
      · have hzero : 0 ≤ aInt j := (ht_Icc j).1.trans (ha_ge j)
        have hab : aInt j < bInt j := ha_le_b j hj
        have hT' : bInt j ≤ T := hb_le_T j
        by_cases hw : wantLower j
        · have hmin : ∃ η' > 0, ∀ s ∈ Set.Icc (aInt j) (bInt j),
              (x₀ (t j) - 2 * δ) + η' ≤ x₀ s := by
            refine ⟨δ, hδ_all, fun s hs ↦ ?_⟩
            have := (abs_le.mp (hclose_Int j hs)).1
            linarith
          exact (eventually_exists_gt_in_Icc_of_sConverges hab hzero hT' hu hmin).mono
            fun n ⟨s, hs, hgt⟩ ↦ ⟨s, hs, fun _ ↦ hgt, fun h ↦ absurd hw h⟩
        · have hmax : ∃ η' > 0, ∀ s ∈ Set.Icc (aInt j) (bInt j),
              x₀ s ≤ (x₀ (t j) + 2 * δ) - η' := by
            refine ⟨δ, hδ_all, fun s hs ↦ ?_⟩
            have := (abs_le.mp (hclose_Int j hs)).2
            linarith
          exact (eventually_exists_lt_in_Icc_of_sConverges hab hzero hT' hu hmax).mono
            fun n ⟨s, hs, hlt⟩ ↦ ⟨s, hs, fun h ↦ absurd h hw, fun _ ↦ hlt⟩
      · have hjT : t j = T := le_antisymm (ht_Icc j).2 (not_lt.mp hj)
        rcases ha_le_T_last j hjT with ⟨haT, hbT⟩
        have hlim := tendsto_eval_top_of_sConverges hT hu
        by_cases hw : wantLower j
        · have hlt : x₀ (t j) - 2 * δ < x₀ T := by rw [hjT]; linarith
          exact ((tendsto_order.mp hlim).1 (x₀ (t j) - 2 * δ) hlt).mono fun n hn ↦
            ⟨T, ⟨haT.le, hbT.symm.le⟩, fun _ ↦ hn, fun h ↦ absurd hw h⟩
        · have hgt : x₀ T < x₀ (t j) + 2 * δ := by rw [hjT]; linarith
          exact ((tendsto_order.mp hlim).2 (x₀ (t j) + 2 * δ) hgt).mono fun n hn ↦
            ⟨T, ⟨haT.le, hbT.symm.le⟩, fun h ↦ absurd h hw, fun _ ↦ hn⟩
    have hev_all : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (2 * k),
        ∃ s ∈ Set.Icc (aInt j) (bInt j),
          (wantLower j → x₀ (t j) - 2 * δ < u n s) ∧
          (¬ wantLower j → u n s < x₀ (t j) + 2 * δ) :=
      Filter.eventually_all.mpr hev_j
    refine hev_all.mono fun n hn ↦ ?_
    choose s hs_mem hs_val using hn
    have hk_le : k ≤ oscillationsOn T η (u n) := by
      rw [oscillationsOn_def]
      refine le_csSup (bddAbove_hasOscillations_of_isCadlagOn hT hη (u n).isCadlagOn) ?_
      change HasOscillations T η (u n) k
      rw [hasOscillations_def]
      have hstep_mono : ∀ j : Fin (2 * k), ∀ hj : j.1 + 1 < 2 * k,
          s j ≤ s ⟨j.1 + 1, hj⟩ := by
        intro j hj
        by_cases hj_even : j.1 % 2 = 0
        · let i : Fin k := ⟨j.1 / 2, by omega⟩
          have hj0 : j = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          have hj1 : (⟨j.1 + 1, hj⟩ : Fin (2 * k)) = ⟨2 * i.1 + 1, by omega⟩ :=
            Fin.ext (by dsimp [i]; omega)
          have hs0 : s j = s ⟨2 * i.1, by omega⟩ := congrArg s hj0
          have hs1 : s ⟨j.1 + 1, hj⟩ = s ⟨2 * i.1 + 1, by omega⟩ := congrArg s hj1
          rw [hs0, hs1]
          exact ((hs_mem ⟨2 * i.1, by omega⟩).2.trans_lt (hsep_pair i)).le.trans
            (hs_mem ⟨2 * i.1 + 1, by omega⟩).1
        · have hi : j.1 / 2 + 1 < k := by omega
          let i : Fin k := ⟨j.1 / 2, by omega⟩
          have hj1 : j = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          have hj2 : (⟨j.1 + 1, hj⟩ : Fin (2 * k)) = ⟨2 * (i.1 + 1), by dsimp [i]; omega⟩ :=
            Fin.ext (by dsimp [i]; omega)
          have hs1 : s j = s ⟨2 * i.1 + 1, by omega⟩ := congrArg s hj1
          have hs2 : s ⟨j.1 + 1, hj⟩ = s ⟨2 * (i.1 + 1), by dsimp [i]; omega⟩ := congrArg s hj2
          rw [hs1, hs2]
          exact ((hs_mem ⟨2 * i.1 + 1, by omega⟩).2.trans (hsep_bridge i hi)).trans
            (hs_mem ⟨2 * (i.1 + 1), by dsimp [i]; omega⟩).1
      have hs_mono : Monotone s := by
        intro a b hab
        have hchain : ∀ d : ℕ, ∀ (a b : Fin (2 * k)), b.1 = a.1 + d → s a ≤ s b := by
          intro d
          induction d with
          | zero => intro a b hba; have h' : b = a := Fin.ext hba; rw [h']
          | succ d ih =>
            intro a b hba
            have hbd : a.1 + d + 1 < 2 * k := by have := b.2; omega
            have h1 := ih a ⟨a.1 + d, by omega⟩ rfl
            have h2 := hstep_mono ⟨a.1 + d, by omega⟩ hbd
            have h' : b = ⟨a.1 + d + 1, hbd⟩ := Fin.ext hba
            rw [h']
            exact h1.trans h2
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
        exact hchain d a b (by omega)
      refine ⟨s, hs_mono, fun j ↦ ⟨(ht_Icc j).1.trans ((ha_ge j).trans (hs_mem j).1),
        (hs_mem j).2.trans (hb_le_T j)⟩, fun i ↦ ?_⟩
      let j₀ : Fin (2 * k) := ⟨2 * i.1, by omega⟩
      let j₁ : Fin (2 * k) := ⟨2 * i.1 + 1, by omega⟩
      refine ⟨(hs_mem j₀).2.trans_lt ((hsep_pair i).trans_le (hs_mem j₁).1), ?_⟩
      have hδ_i : δ ≤ δ_i i := Finset.inf'_le δ_i (Finset.mem_univ i)
      have hj₀_even : j₀.1 % 2 = 0 := by dsimp [j₀]; omega
      have hj₁_odd : j₁.1 % 2 ≠ 0 := by dsimp [j₁]; omega
      have hdiv₀ : j₀.1 / 2 = i.1 := by dsimp [j₀]; omega
      have hdiv₁ : j₁.1 / 2 = i.1 := by dsimp [j₁]; omega
      rcases hdir i with hup | hdn
      · have hw0 : ¬ wantLower j₀ := by
          simp only [wantLower, hj₀_even, ↓reduceDIte, hdiv₀]
          linarith
        have hw1 : wantLower j₁ := by
          simp only [wantLower, hj₁_odd, ↓reduceDIte, hdiv₁]
          exact hup
        have hlo := (hs_val j₀).2 hw0
        have hhi := (hs_val j₁).1 hw1
        have hup' : x₀ (t j₁) - x₀ (t j₀) > η + 4 * δ := by
          dsimp only [δ_i] at hδ_i
          rw [abs_of_pos (by linarith)] at hδ_i
          dsimp only [j₀, j₁]
          linarith
        rw [lt_abs]
        left
        linarith
      · have hw0 : wantLower j₀ := by
          simp only [wantLower, hj₀_even, ↓reduceDIte, hdiv₀]
          exact hdn
        have hw1 : ¬ wantLower j₁ := by
          simp only [wantLower, hj₁_odd, ↓reduceDIte, hdiv₁]
          linarith
        have hlo := (hs_val j₀).1 hw0
        have hhi := (hs_val j₁).2 hw1
        have hdn' : x₀ (t j₀) - x₀ (t j₁) > η + 4 * δ := by
          dsimp only [δ_i] at hδ_i
          rw [abs_of_neg (by linarith)] at hδ_i
          dsimp only [j₀, j₁]
          linarith
        rw [lt_abs]
        right
        linarith
    have hk_cast : (k : ℝ) ≤ (oscillationsOn T η (u n) : ℝ) := Nat.cast_le.mpr hk_le
    linarith

end LowerSemicontinuity

end Papers.arxiv_2609_33841
