module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës,
"An Information Theoretic Proof of the Radon-Nikodym Theorem",
arXiv:2601.09308 (v2), https://arxiv.org/abs/2601.09308.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2601_09308.InformationProjection
public import Papers.arxiv_2601_09308.PointwiseConvergence

import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import PaperLib.MeasureTheory.Measure.Lattice
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Lattice Extrema Divergence Bounds and Almost Sure Radon–Nikodym Convergence

This module completes the formalization of Section IV-A ("Almost sure pointwise convergence") of
Peter Harremoës, *An Information Theoretic Proof of the Radon-Nikodym Theorem*
(`arXiv:2601.09308v2`, `RadonArXiv.tex` lines 659–761) inside `Papers.arxiv_2601_09308`,
building on `Papers.arxiv_2601_09308.PointwiseConvergence` and
`Papers.arxiv_2601_09308.InformationProjection`:

1. **Lattice join and meet of measure sequences (Definition 18 and Theorem 19)**:
   `finsetMeasureSup` ($\bigvee_{j=m}^n \mu_j$), `finsetMeasureInf` ($\bigwedge_{j=m}^n \mu_j$),
   density realizations `finsetMeasureSup_withDensity_ofReal` and
   `finsetMeasureInf_withDensity_ofReal`, and general $\sigma$-finite sub-$\sigma$-algebra
   lattice divergence bounds `klDiv_trim_finsetMeasureSup_le` and
   `klDiv_trim_finsetMeasureInf_le`.
2. **Mixture inequality and $\gamma$-barycenter metric bound**:
   `half_scalarKLDiv_runningMax_add_runningMin_le`, `gammaBarycenterMetricSq` ($m_\gamma^2$), and
   `gammaBarycenterMetricSq_runningMax_runningMin_le`.
3. **Information-theoretic proof of the Radon–Nikodym theorem (Corollary 20)**:
   `tendsto_integral_runningMax_sub_runningMin_trimDensity`,
   `ae_tendsto_trimDensity_of_tendsto_klDiv_finite`, `ae_tendsto_trimDensity_of_tendsto_klDiv`,
   `ae_tendsto_sublatticeDensity_of_tendsto_klDiv`, and
   `exists_radonNikodym_of_measureLatticeKLDiv_ne_top`.

## Main declarations

* `Papers.arxiv_2601_09308.finsetMeasureSup`, `Papers.arxiv_2601_09308.finsetMeasureInf`,
  `Papers.arxiv_2601_09308.finsetMeasureSup_withDensity_ofReal`,
  `Papers.arxiv_2601_09308.finsetMeasureInf_withDensity_ofReal`,
  `Papers.arxiv_2601_09308.klDiv_trim_finsetMeasureSup_le`,
  `Papers.arxiv_2601_09308.klDiv_trim_finsetMeasureInf_le`
* `Papers.arxiv_2601_09308.half_scalarKLDiv_runningMax_add_runningMin_le`,
  `Papers.arxiv_2601_09308.gammaBarycenterMetricSq`,
  `Papers.arxiv_2601_09308.gammaBarycenterMetricSq_runningMax_runningMin_le`
* `Papers.arxiv_2601_09308.tendsto_integral_runningMax_sub_runningMin_trimDensity`,
  `Papers.arxiv_2601_09308.ae_tendsto_trimDensity_of_tendsto_klDiv_finite`,
  `Papers.arxiv_2601_09308.ae_tendsto_trimDensity_of_tendsto_klDiv`,
  `Papers.arxiv_2601_09308.ae_tendsto_sublatticeDensity_of_tendsto_klDiv`,
  `Papers.arxiv_2601_09308.exists_radonNikodym_of_measureLatticeKLDiv_ne_top`

## Source correspondence

* `RadonArXiv.tex` (`arXiv:2601.09308v2`):
  - Section IV-A, Definition 18 (lines 659–673) and Theorem 19 (lines 674–699): finite-horizon
    lattice join and meet of measure sequences and their sub-$\sigma$-algebra divergence bounds.
  - Section IV-A, lines 700–708: mixture inequality and $\gamma$-barycenter metric bound.
  - Section IV-A, Corollary 20 (lines 710–761): almost sure convergence of trimmed
    Radon–Nikodym derivatives and the Radon–Nikodym theorem.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09308

/-! ### 1. Lattice Join and Meet of Measure Sequences (Definition 18 and Theorem 19) -/

section MeasureLatticeExtrema

/-- Finite-horizon lattice join $\bigvee_{j=m}^n \mu_j$ of a measure sequence (`RadonArXiv.tex`
line 661, defaulting to `μ_seq m` when `n < m`). -/
@[expose] noncomputable def finsetMeasureSup {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ_seq : ℕ → @Measure Ω m₀) (m n : ℕ) : @Measure Ω m₀ :=
  if h : m ≤ n then (Finset.Icc m n).sup' (Finset.nonempty_Icc.mpr h) μ_seq else μ_seq m

/-- Finite-horizon lattice meet $\bigwedge_{j=m}^n \mu_j$ of a measure sequence (`RadonArXiv.tex`
line 667, defaulting to `μ_seq m` when `n < m`). -/
@[expose] noncomputable def finsetMeasureInf {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ_seq : ℕ → @Measure Ω m₀) (m n : ℕ) : @Measure Ω m₀ :=
  if h : m ≤ n then (Finset.Icc m n).inf' (Finset.nonempty_Icc.mpr h) μ_seq else μ_seq m

theorem finsetMeasureSup_def {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ_seq : ℕ → @Measure Ω m₀) (m n : ℕ) :
    finsetMeasureSup μ_seq m n =
      if h : m ≤ n then (Finset.Icc m n).sup' (Finset.nonempty_Icc.mpr h) μ_seq else μ_seq m := rfl

theorem finsetMeasureInf_def {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ_seq : ℕ → @Measure Ω m₀) (m n : ℕ) :
    finsetMeasureInf μ_seq m n =
      if h : m ≤ n then (Finset.Icc m n).inf' (Finset.nonempty_Icc.mpr h) μ_seq else μ_seq m := rfl

@[simp, grind =]
theorem finsetMeasureSup_self {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ_seq : ℕ → @Measure Ω m₀) (m : ℕ) : finsetMeasureSup μ_seq m m = μ_seq m := by
  simp [finsetMeasureSup]

@[simp, grind =]
theorem finsetMeasureInf_self {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ_seq : ℕ → @Measure Ω m₀) (m : ℕ) : finsetMeasureInf μ_seq m m = μ_seq m := by
  simp [finsetMeasureInf]

theorem finsetMeasureSup_succ {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ_seq : ℕ → @Measure Ω m₀) {m n : ℕ} (hmn : m ≤ n) :
    finsetMeasureSup μ_seq m (n + 1) = finsetMeasureSup μ_seq m n ⊔ μ_seq (n + 1) := by
  have hmn1 : m ≤ n + 1 := hmn.trans (Nat.le_succ n)
  simp only [finsetMeasureSup, dite_eq_left hmn1, dite_eq_left hmn]
  refine le_antisymm (Finset.sup'_le _ μ_seq fun j hj ↦ ?_)
    (sup_le (Finset.sup'_le _ μ_seq fun j hj ↦ ?_) ?_)
  · rcases Nat.of_le_succ (Finset.mem_Icc.mp hj).2 with hjn | rfl
    · exact (Finset.le_sup' μ_seq (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hjn⟩)).trans
        le_sup_left
    · exact le_sup_right
  · exact Finset.le_sup' μ_seq
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)⟩)
  · exact Finset.le_sup' μ_seq (Finset.mem_Icc.mpr ⟨hmn1, le_rfl⟩)

theorem finsetMeasureInf_succ {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ_seq : ℕ → @Measure Ω m₀) {m n : ℕ} (hmn : m ≤ n) :
    finsetMeasureInf μ_seq m (n + 1) = finsetMeasureInf μ_seq m n ⊓ μ_seq (n + 1) := by
  have hmn1 : m ≤ n + 1 := hmn.trans (Nat.le_succ n)
  simp only [finsetMeasureInf, dite_eq_left hmn1, dite_eq_left hmn]
  refine le_antisymm (le_inf (Finset.le_inf' _ μ_seq fun j hj ↦ ?_) ?_)
    (Finset.le_inf' _ μ_seq fun j hj ↦ ?_)
  · exact Finset.inf'_le μ_seq
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)⟩)
  · exact Finset.inf'_le μ_seq (Finset.mem_Icc.mpr ⟨hmn1, le_rfl⟩)
  · rcases Nat.of_le_succ (Finset.mem_Icc.mp hj).2 with hjn | rfl
    · exact inf_le_left.trans
        (Finset.inf'_le μ_seq (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hjn⟩))
    · exact inf_le_right

/-- Density realization of $\bigvee_{j=m}^n \mu_j$ for $\mathrm{d}\mu_j/\mathrm{d}\nu = Y_j$. -/
theorem finsetMeasureSup_withDensity_ofReal {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ν : @Measure Ω m₀) {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j)) (m n : ℕ) :
    finsetMeasureSup (fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))) m n =
      ν.withDensity (fun ω ↦ ENNReal.ofReal (runningMax Y m n ω)) := by
  by_cases hmn : m ≤ n
  · induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      rw [finsetMeasureSup_succ _ hmk, ih,
        MeasureTheory.Measure.withDensity_sup ν
          (f := fun ω ↦ ENNReal.ofReal (runningMax Y m k ω))
          (g := fun ω ↦ ENNReal.ofReal (Y (k + 1) ω))
          (ENNReal.measurable_ofReal.comp (measurable_runningMax hY_meas m k))
          (ENNReal.measurable_ofReal.comp (hY_meas (k + 1)))]
      congr 1; ext ω
      rw [Pi.sup_apply, runningMax_succ _ hmk]
      rcases le_total (runningMax Y m k ω) (Y (k + 1) ω) with h | h
      · simp [max_eq_right h, sup_of_le_right (ENNReal.ofReal_le_ofReal h)]
      · simp [max_eq_left h, sup_of_le_left (ENNReal.ofReal_le_ofReal h)]
  · simp [finsetMeasureSup, runningMax_def, hmn]

/-- Density realization of $\bigwedge_{j=m}^n \mu_j$ for $\mathrm{d}\mu_j/\mathrm{d}\nu = Y_j$. -/
theorem finsetMeasureInf_withDensity_ofReal {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ν : @Measure Ω m₀) {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j)) (m n : ℕ) :
    finsetMeasureInf (fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))) m n =
      ν.withDensity (fun ω ↦ ENNReal.ofReal (runningMin Y m n ω)) := by
  by_cases hmn : m ≤ n
  · induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      rw [finsetMeasureInf_succ _ hmk, ih,
        MeasureTheory.Measure.withDensity_inf ν
          (f := fun ω ↦ ENNReal.ofReal (runningMin Y m k ω))
          (g := fun ω ↦ ENNReal.ofReal (Y (k + 1) ω))
          (ENNReal.measurable_ofReal.comp (measurable_runningMin hY_meas m k))
          (ENNReal.measurable_ofReal.comp (hY_meas (k + 1)))]
      congr 1; ext ω
      rw [Pi.inf_apply, runningMin_succ _ hmk]
      rcases le_total (runningMin Y m k ω) (Y (k + 1) ω) with h | h
      · simp [min_eq_left h, inf_of_le_left (ENNReal.ofReal_le_ofReal h)]
      · simp [min_eq_right h, inf_of_le_right (ENNReal.ofReal_le_ofReal h)]
  · simp [finsetMeasureInf, runningMin_def, hmn]

private lemma real_withDensity_ofReal_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ν : @Measure Ω m₀) {f : Ω → ℝ} (hf_int : Integrable f ν) (hf_nn : ∀ ω, 0 ≤ f ω)
    {A : Set Ω} (hA : @MeasurableSet Ω m₀ A) :
    (ν.withDensity (fun ω ↦ ENNReal.ofReal (f ω))).real A = ∫ ω in A, f ω ∂ν := by
  rw [Measure.real, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun ω _ ↦ hf_nn ω)]

private lemma isFiniteMeasure_withDensity_ofReal_aux {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ν : @Measure Ω m₀) {f : Ω → ℝ} (hf_int : Integrable f ν) (hf_nn : ∀ ω, 0 ≤ f ω) :
    @IsFiniteMeasure Ω m₀ (ν.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
  exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_restrict_of_ne_top {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : @Measure Ω m₀) {S : Set Ω} (hS : μ S ≠ ⊤) : @IsFiniteMeasure Ω m₀ (μ.restrict S) :=
  ⟨by rw [@Measure.restrict_apply_univ Ω m₀]; exact lt_top_iff_ne_top.mpr hS⟩

private lemma exists_disjoint_exhaustion_of_trim {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ ν : @Measure Ω m₀} (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    [h_sf : @SigmaFinite Ω m (ν.trim hm)] :
    ∃ E : ℕ → Set Ω, (∀ k, MeasurableSet[m] (E k)) ∧ Pairwise (Disjoint on E) ∧
      (⋃ k, E k) = Set.univ ∧ (∀ k, ν (E k) ≠ ⊤) ∧ (∀ k, μ (E k) ≠ ⊤) := by
  let S : ℕ → Set Ω := @spanningSets Ω m (ν.trim hm) h_sf
  let E : ℕ → Set Ω := disjointed S
  have hE_m : ∀ k, MeasurableSet[m] (E k) :=
    @MeasurableSet.disjointed Ω m S (@measurableSet_spanningSets Ω m (ν.trim hm) h_sf)
  have hνE : ∀ k, ν (E k) ≠ ⊤ := fun k ↦ by
    have hle : (ν.trim hm) (E k) ≤ (ν.trim hm) (S k) :=
      measure_mono (μ := ν.trim hm) (disjointed_subset S k)
    rw [← trim_measurableSet_eq hm (hE_m k)]
    exact (hle.trans_lt (@measure_spanningSets_lt_top Ω m (ν.trim hm) h_sf k)).ne
  have hμE : ∀ k, μ (E k) ≠ ⊤ := fun k htop ↦ hνE k
    ((@measure_eq_top_iff_of_measureLatticeKLDiv_ne_top Ω m₀ μ ν hfin (E k)
      (hm _ (hE_m k))).mp htop)
  exact ⟨E, hE_m, disjoint_disjointed S,
    iUnion_disjointed.trans (@iUnion_spanningSets Ω m (ν.trim hm) h_sf), hνE, hμE⟩

private lemma klDiv_restrict_le_aux {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set Ω} (hA : @MeasurableSet Ω m₀ A) :
    klDiv (μ.restrict A) (ν.restrict A) ≤ klDiv μ ν := by
  rw [← @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω m₀ μ ν]
  exact klDiv_restrict_le_measureLatticeKLDiv μ ν hA (measure_ne_top _ _) (measure_ne_top _ _)

private lemma klDiv_trim_eq_add_klDiv_withDensity_aux {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {μ ν : @Measure Ω m₀}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv (μ.trim hm₂) (ν.trim hm₂) ≠ ⊤) :
    let hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
    let μ₁ := ν.withDensity (fun ω ↦ ENNReal.ofReal (trimDensity hm₁ μ ν ω))
    let μ₂ := ν.withDensity (fun ω ↦ ENNReal.ofReal (trimDensity hm₂ μ ν ω))
    klDiv (μ.trim hm₂) (ν.trim hm₂) = klDiv (μ.trim hm₁) (ν.trim hm₁) + klDiv μ₂ μ₁ := by
  intro hm₁ μ₁ μ₂
  have _ := isFiniteMeasure_withDensity_ofReal_aux ν (integrable_trimDensity hm₁ μ ν)
    (trimDensity_nonneg hm₁ μ ν)
  have _ := isFiniteMeasure_withDensity_ofReal_aux ν (integrable_trimDensity hm₂ μ ν)
    (trimDensity_nonneg hm₂ μ ν)
  have hfin₁ : klDiv (μ.trim hm₁) (ν.trim hm₁) ≠ ⊤ := klDiv_trim_ne_top_of_le hm₁₂ hm₂ hfin
  have hμ₂_trim : μ₂.trim hm₁ = μ.trim hm₁ := by
    refine @Measure.ext Ω m₁ _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq hm₁ hA, trim_measurableSet_eq hm₁ hA,
      withDensity_apply _ (hm₁ A hA), ← ofReal_integral_eq_lintegral_ofReal
        (integrable_trimDensity hm₂ μ ν).integrableOn
        (ae_of_all _ (trimDensity_nonneg hm₂ μ ν)),
      setIntegral_trimDensity hm₂ (klDiv_ne_top_iff.mp hfin).1 (hm₁₂ A hA),
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ A)]
  have h1_def : μ₁ = infoProjMeasure hm₁ μ ν := (infoProjMeasure_def hm₁ μ ν).symm
  have h2_def : μ₂ = infoProjMeasure hm₂ μ ν := (infoProjMeasure_def hm₂ μ ν).symm
  have h1 : klDiv μ₁ ν = klDiv (μ.trim hm₁) (ν.trim hm₁) := by
    rw [h1_def]; exact klDiv_infoProj_eq hm₁ μ ν hfin₁
  have h2 : klDiv μ₂ ν = klDiv (μ.trim hm₂) (ν.trim hm₂) := by
    rw [h2_def]; exact klDiv_infoProj_eq hm₂ μ ν hfin
  have hpy := klDiv_eq_add_klDiv_infoProj hm₁ μ ν μ₂ hfin₁ hμ₂_trim
  rw [← h1_def, h1, h2, add_comm] at hpy
  exact hpy

private lemma klDiv_trim_finsetMeasure_extrema_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F)
    (hF : ∀ j, F j ≤ m₀) {m n : ℕ} (hmn : m ≤ n) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    let μ_seq : ℕ → @Measure Ω m₀ := fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))
    klDiv ((μ_seq n).trim (hF m)) ((finsetMeasureSup μ_seq m n).trim (hF m)) ≤
        klDiv (μ_seq n) (μ_seq m) ∧
      klDiv ((μ_seq n).trim (hF m)) ((finsetMeasureInf μ_seq m n).trim (hF m)) ≤
        klDiv (μ_seq n) (μ_seq m) := by
  intro Y μ_seq
  obtain ⟨hμν, _⟩ := klDiv_ne_top_iff.mp hfin
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ measurable_trimDensity (hF j) μ ν
  have hY_nn : ∀ j ω, 0 ≤ Y j ω := fun j ω ↦ trimDensity_nonneg (hF j) μ ν ω
  have hY_int : ∀ j, Integrable (Y j) ν := fun j ↦ integrable_trimDensity (hF j) μ ν
  have hsup_eq := finsetMeasureSup_withDensity_ofReal ν hY_meas m n
  have hinf_eq := finsetMeasureInf_withDensity_ofReal ν hY_meas m n
  have _ := isFiniteMeasure_withDensity_ofReal_aux ν (hY_int n) (hY_nn n)
  have _ := isFiniteMeasure_withDensity_ofReal_aux ν (hY_int m) (hY_nn m)
  have _ : IsFiniteMeasure (finsetMeasureSup μ_seq m n) := hsup_eq ▸
    isFiniteMeasure_withDensity_ofReal_aux ν (integrable_runningMax hY_int m n)
      (runningMax_nonneg hY_nn m n)
  have _ : IsFiniteMeasure (finsetMeasureInf μ_seq m n) := hinf_eq ▸
    isFiniteMeasure_withDensity_ofReal_aux ν (integrable_runningMin hY_int m n)
      (runningMin_nonneg hY_nn m n)
  have hfin_n : klDiv (μ.trim (hF n)) (ν.trim (hF n)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (klDiv_trim_le μ ν (hF n))
  have hkl_nm_fin : klDiv (μ_seq n) (μ_seq m) ≠ ⊤ := by
    rw [klDiv_trim_eq_add_klDiv_withDensity_aux (hF_mono hmn) (hF n) hfin_n] at hfin_n
    exact (WithTop.add_ne_top.mp hfin_n).2
  have hμn_real : ∀ (A : Set Ω), MeasurableSet[F m] A → (μ_seq n).real A = μ.real A :=
    fun A hA ↦ by
      rw [real_withDensity_ofReal_eq ν (hY_int n) (hY_nn n) (hF m A hA),
        setIntegral_trimDensity (hF n) (hμν.trim (hF n)) (hF_mono hmn A hA)]
  have hfiber : ∀ (A : Set Ω) (hA : MeasurableSet[F m] A),
      scalarKLDiv ((μ_seq n).real A) ((finsetMeasureSup μ_seq m n).real A) ≤
          (klDiv ((μ_seq n).restrict A) ((μ_seq m).restrict A)).toReal ∧
        scalarKLDiv ((μ_seq n).real A) ((finsetMeasureInf μ_seq m n).real A) ≤
          (klDiv ((μ_seq n).restrict A) ((μ_seq m).restrict A)).toReal ∧
        ((finsetMeasureSup μ_seq m n) A = 0 → (μ_seq n) A = 0) ∧
        ((finsetMeasureInf μ_seq m n) A = 0 → (μ_seq n) A = 0) := by
    intro A hA
    have hAm₀ : @MeasurableSet Ω m₀ A := (hF m) A hA
    have hae_j : ∀ j, m ≤ j →
        trimDensity (hF j) (μ.restrict A) (ν.restrict A) =ᵐ[ν.restrict A] Y j :=
      fun j hmj ↦ trimDensity_restrict_ae_eq (hF j) μ ν hμν (hF_mono hmj A hA)
        (measure_ne_top _ _) (measure_ne_top _ _)
    have hae_icc : ∀ᵐ ω ∂ν.restrict A, ∀ j ∈ Finset.Icc m n,
        trimDensity (hF j) (μ.restrict A) (ν.restrict A) ω = Y j ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦ hae_j j (Finset.mem_Icc.mp hj).1
    have hae_max : runningMax (fun j ↦ trimDensity (hF j) (μ.restrict A) (ν.restrict A)) m n
        =ᵐ[ν.restrict A] runningMax Y m n := hae_icc.mono fun ω hω ↦ by
      simp only [runningMax_def, dite_eq_left hmn]; exact Finset.sup'_congr _ rfl hω
    have hae_min : runningMin (fun j ↦ trimDensity (hF j) (μ.restrict A) (ν.restrict A)) m n
        =ᵐ[ν.restrict A] runningMin Y m n := hae_icc.mono fun ω hω ↦ by
      simp only [runningMin_def, dite_eq_left hmn]; exact Finset.inf'_congr _ rfl hω
    have hsup_real : (finsetMeasureSup μ_seq m n).real A =
        ∫ ω, runningMax (fun j ↦ trimDensity (hF j) (μ.restrict A) (ν.restrict A)) m n ω
          ∂(ν.restrict A) := by
      rw [hsup_eq, real_withDensity_ofReal_eq ν (integrable_runningMax hY_int m n)
        (runningMax_nonneg hY_nn m n) hAm₀, integral_congr_ae hae_max]
    have hinf_real : (finsetMeasureInf μ_seq m n).real A =
        ∫ ω, runningMin (fun j ↦ trimDensity (hF j) (μ.restrict A) (ν.restrict A)) m n ω
          ∂(ν.restrict A) := by
      rw [hinf_eq, real_withDensity_ofReal_eq ν (integrable_runningMin hY_int m n)
        (runningMin_nonneg hY_nn m n) hAm₀, integral_congr_ae hae_min]
    by_cases hμA : 0 < μ.real A
    · have hfinA : klDiv (μ.restrict A) (ν.restrict A) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (klDiv_restrict_le_aux μ ν hAm₀)
      have hwdA : ∀ r, m ≤ r → (ν.restrict A).withDensity
          (fun ω ↦ ENNReal.ofReal (trimDensity (hF r) (μ.restrict A) (ν.restrict A) ω)) =
          (μ_seq r).restrict A := fun r hmr ↦ by
        rw [withDensity_congr_ae ((hae_j r hmr).mono fun _ hω ↦ congrArg ENNReal.ofReal hω),
          ← restrict_withDensity hAm₀]
      have hμA' : 0 < (μ.restrict A).real Set.univ := by
        rwa [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      have hmaxA := scalarKLDiv_integral_runningMax_trimDensity_le hfinA F hF_mono hF hmn
      have hminA_pos := pos_integral_runningMin_trimDensity_of_pos hfinA hμA' F hF_mono hF hmn
      have hminA := scalarKLDiv_integral_runningMin_trimDensity_le hfinA F hF_mono hF hmn
      simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        at hmaxA hminA
      rw [← Measure.real, ← hμn_real A hA, ← hsup_real, hwdA n hmn, hwdA m le_rfl] at hmaxA
      rw [← Measure.real, ← hμn_real A hA, ← hinf_real, hwdA n hmn, hwdA m le_rfl] at hminA
      dsimp only at hminA_pos
      rw [← hinf_real] at hminA_pos
      refine ⟨hmaxA, hminA, fun hsup0 ↦ ?_, fun hinf0 ↦ ?_⟩
      · have hle_sup : μ_seq m ≤ finsetMeasureSup μ_seq m n := by
          simp only [finsetMeasureSup, dite_eq_left hmn]
          exact Finset.le_sup' μ_seq (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩)
        exact (klDiv_ne_top_iff.mp hkl_nm_fin).1 (le_antisymm ((hle_sup A).trans hsup0.le) bot_le)
      · exact absurd (by simp [Measure.real, hinf0]) hminA_pos.ne'
    · have hμA0 : μ.real A = 0 := le_antisymm (not_lt.mp hμA) measureReal_nonneg
      have hμn0 : (μ_seq n) A = 0 := by
        have hr := hμn_real A hA
        rw [hμA0, Measure.real, ENNReal.toReal_eq_zero_iff] at hr
        exact hr.resolve_right (measure_ne_top _ _)
      have hae_0 : ∀ᵐ ω ∂ν.restrict A, ∀ j ∈ Finset.Icc m n, Y j ω = 0 :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦
          (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (hY_nn j))
            (hY_int j).integrableOn).mp (by
              rw [setIntegral_trimDensity (hF j) (hμν.trim (hF j))
                (hF_mono (Finset.mem_Icc.mp hj).1 A hA), hμA0])
      have hsupA0 : (finsetMeasureSup μ_seq m n).real A = 0 := by
        rw [hsup_real, integral_congr_ae hae_max, integral_congr_ae (g := 0)
          (hae_0.mono fun ω hω ↦ by
            simp only [runningMax_def, dite_eq_left hmn, Pi.zero_apply]
            rw [Finset.sup'_congr _ rfl hω]; simp)]
        simp
      have hinfA0 : (finsetMeasureInf μ_seq m n).real A = 0 := by
        rw [hinf_real, integral_congr_ae hae_min, integral_congr_ae (g := 0)
          (hae_0.mono fun ω hω ↦ by
            simp only [runningMin_def, dite_eq_left hmn, Pi.zero_apply]
            rw [Finset.inf'_congr _ rfl hω]; simp)]
        simp
      rw [hμn_real A hA, hμA0, hsupA0, hinfA0]; simp [hμn0]
  have hbound_side : ∀ (Q_lat : @Measure Ω m₀) [IsFiniteMeasure Q_lat],
      (∀ (A : Set Ω) (hA : MeasurableSet[F m] A),
        scalarKLDiv ((μ_seq n).real A) (Q_lat.real A) ≤
          (klDiv ((μ_seq n).restrict A) ((μ_seq m).restrict A)).toReal) →
      (∀ (A : Set Ω), MeasurableSet[F m] A → Q_lat A = 0 → (μ_seq n) A = 0) →
      klDiv ((μ_seq n).trim (hF m)) (Q_lat.trim (hF m)) ≤ klDiv (μ_seq n) (μ_seq m) := by
    intro Q_lat _ hQ_fib hQ_ac
    rw [@klDiv_eq_iSup_simpleFunc_integral_sub_integral_exp_sub_one Ω (F m)
      ((μ_seq n).trim (hF m)) (Q_lat.trim (hF m))]
    refine iSup_le fun s ↦ ?_
    let f : Ω → ℝ := s; let ι : Finset ℝ := @SimpleFunc.range Ω ℝ (F m) s
    let E : ι → Set Ω := fun v ↦ f ⁻¹' {v.1}
    have hEm : ∀ v : ι, MeasurableSet[F m] (E v) := fun v ↦
      @SimpleFunc.measurableSet_preimage Ω ℝ (F m) s {v.1}
    have hEd : Pairwise (Disjoint on E) := fun _ _ hne ↦
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
    have hEu : (⋃ v : ι, E v) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨⟨f ω, @SimpleFunc.mem_range_self Ω ℝ (F m) s ω⟩, rfl⟩
    let mE : MeasurableSpace Ω := MeasurableSpace.generateFrom (Set.range E)
    have hmE_Fm : mE ≤ F m := MeasurableSpace.generateFrom_le fun _ ⟨v, hv⟩ ↦ hv ▸ hEm v
    have hmE : mE ≤ m₀ := hmE_Fm.trans (hF m)
    have hf_mE : @Measurable Ω ℝ mE _ f := by
      have hf_repr : f = fun ω ↦ ∑ v : ι, (E v).indicator (fun _ ↦ (v : ℝ)) ω := by
        ext ω
        rw [Finset.sum_eq_single (a := (⟨f ω, @SimpleFunc.mem_range_self Ω ℝ (F m) s ω⟩ : ι))
          (fun v _ hv ↦ Set.indicator_of_notMem (fun h ↦ hv (Subtype.ext (Eq.symm h))) _)
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp [E]
      exact hf_repr ▸ Finset.measurable_sum Finset.univ fun v _ ↦
        Measurable.indicator (m := mE) measurable_const
          (MeasurableSpace.measurableSet_generateFrom ⟨v, rfl⟩)
    have hf_Fm : @Measurable Ω ℝ (F m) _ f := @SimpleFunc.measurable Ω ℝ (F m) _ s
    let C : ℝ := (ι.sup fun x : ℝ ↦ ‖x‖₊ : ℝ≥0)
    have hC : ∀ ω, |f ω| ≤ C := fun ω ↦ NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun x : ℝ ↦ ‖x‖₊) (@SimpleFunc.mem_range_self Ω ℝ (F m) s ω))
    have hdv := @TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv Ω mE
      ((μ_seq n).trim hmE) (Q_lat.trim hmE) f
      ⟨by rw [trim_measurableSet_eq hmE MeasurableSet.univ]; exact measure_lt_top _ _⟩
      ⟨by rw [trim_measurableSet_eq hmE MeasurableSet.univ]; exact measure_lt_top _ _⟩
      (.of_bound hf_mE.aestronglyMeasurable C (ae_of_all _ hC))
      (.of_bound hf_mE.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (le_of_abs_le (hC ω))))
    rw [← integral_trim hmE hf_mE.stronglyMeasurable,
      ← integral_trim hmE (hf_mE.exp.sub_const 1).stronglyMeasurable] at hdv
    rw [← integral_trim (μ := μ_seq n) (hF m) hf_Fm.stronglyMeasurable,
      ← integral_trim (μ := Q_lat) (hF m) (hf_Fm.exp.sub_const 1).stronglyMeasurable]
    have _ : @IsFiniteMeasure Ω (F m) ((μ_seq n).trim (hF m)) := isFiniteMeasure_trim (hF m)
    have _ : @IsFiniteMeasure Ω (F m) (Q_lat.trim (hF m)) := isFiniteMeasure_trim (hF m)
    have hpart := @klDiv_trim_generateFrom_partition_eq_sum_klFun Ω (F m) _ _ E hEm hEd hEu hmE_Fm
      ((μ_seq n).trim (hF m)) (Q_lat.trim (hF m)) _ _ fun v hQv ↦ by
        rw [trim_measurableSet_eq (hF m) (hEm v)] at hQv ⊢; exact hQ_ac (E v) (hEm v) hQv
    have hpart_ne_top : klDiv (((μ_seq n).trim (hF m)).trim hmE_Fm)
        ((Q_lat.trim (hF m)).trim hmE_Fm) ≠ ⊤ := hpart ▸ ENNReal.sum_ne_top.mpr fun v _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [trim_trim, trim_trim] at hpart hpart_ne_top
    refine hdv.trans ?_
    rw [← ENNReal.ofReal_toReal hpart_ne_top, ← ENNReal.ofReal_toReal hkl_nm_fin]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hpart, ENNReal.toReal_sum fun v _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Q_lat.trim (hF m)) (E v))]
    have hsum : ∀ v : ι, (ENNReal.ofReal
        (klFun (((μ_seq n).trim (hF m)).real (E v) / (Q_lat.trim (hF m)).real (E v))) *
        (Q_lat.trim (hF m)) (E v)).toReal =
        scalarKLDiv ((μ_seq n).real (E v)) (Q_lat.real (E v)) := fun v ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (klFun_nonneg
        (div_nonneg measureReal_nonneg measureReal_nonneg)), Measure.real,
        trim_measurableSet_eq (hF m) (hEm v), Measure.real,
        trim_measurableSet_eq (hF m) (hEm v), mul_comm]; rfl
    simp_rw [hsum]
    refine (Finset.sum_le_sum fun v _ ↦ hQ_fib (E v) (hEm v)).trans ?_
    obtain ⟨hac_nm, hllr_int⟩ := klDiv_ne_top_iff.mp hkl_nm_fin
    have hllr_eq : ∀ v : ι,
        (klDiv ((μ_seq n).restrict (E v)) ((μ_seq m).restrict (E v))).toReal =
          ∫ ω in E v, klFun (((μ_seq n).rnDeriv (μ_seq m) ω).toReal) ∂(μ_seq m) := fun v ↦ by
      rw [toReal_klDiv_eq_integral_klFun (hac_nm.restrict (E v))]
      exact integral_congr_ae ((rnDeriv_restrict_ae_eq hac_nm (hF m (E v) (hEm v))).mono
        fun ω hω ↦ by dsimp only; rw [hω])
    simp_rw [hllr_eq]
    rw [← integral_biUnion_finset Finset.univ (fun v _ ↦ (hF m) _ (hEm v))
      (hEd.set_pairwise _)
      (fun v _ ↦ ((integrable_klFun_rnDeriv_iff hac_nm).mpr hllr_int).integrableOn)]
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [hEu, setIntegral_univ, ← toReal_klDiv_eq_integral_klFun hac_nm]
  exact ⟨hbound_side (finsetMeasureSup μ_seq m n)
      (fun A hA ↦ (hfiber A hA).1) (fun A hA ↦ (hfiber A hA).2.2.1),
    hbound_side (finsetMeasureInf μ_seq m n)
      (fun A hA ↦ (hfiber A hA).2.1) (fun A hA ↦ (hfiber A hA).2.2.2)⟩

private lemma finsetMeasureSup_restrict {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ_seq : ℕ → @Measure Ω m₀) {S : Set Ω} (hS : @MeasurableSet Ω m₀ S)
    {m n : ℕ} (hmn : m ≤ n) :
    (finsetMeasureSup μ_seq m n).restrict S =
      finsetMeasureSup (fun j ↦ (μ_seq j).restrict S) m n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [finsetMeasureSup_succ _ hmk, finsetMeasureSup_succ _ hmk,
      @Measure.restrict_sup Ω m₀ _ _ S hS, ih]

private lemma finsetMeasureInf_restrict {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ_seq : ℕ → @Measure Ω m₀) {S : Set Ω} (hS : @MeasurableSet Ω m₀ S)
    {m n : ℕ} (hmn : m ≤ n) :
    (finsetMeasureInf μ_seq m n).restrict S =
      finsetMeasureInf (fun j ↦ (μ_seq j).restrict S) m n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [finsetMeasureInf_succ _ hmk, finsetMeasureInf_succ _ hmk,
      @Measure.restrict_inf Ω m₀ _ _ S hS, ih]

private lemma finsetMeasureSup_congr {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ₁ μ₂ : ℕ → @Measure Ω m₀} {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ j, m ≤ j → j ≤ n → μ₁ j = μ₂ j) :
    finsetMeasureSup μ₁ m n = finsetMeasureSup μ₂ m n := by
  simp only [finsetMeasureSup_def, dite_eq_left hmn]
  exact Finset.sup'_congr _ rfl fun j hj ↦ h j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

private lemma finsetMeasureInf_congr {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ₁ μ₂ : ℕ → @Measure Ω m₀} {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ j, m ≤ j → j ≤ n → μ₁ j = μ₂ j) :
    finsetMeasureInf μ₁ m n = finsetMeasureInf μ₂ m n := by
  simp only [finsetMeasureInf_def, dite_eq_left hmn]
  exact Finset.inf'_congr _ rfl fun j hj ↦ h j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

private lemma klDiv_trim_finsetMeasure_extrema_le_general {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F) (hF : ∀ j, F j ≤ m₀)
    {m n : ℕ} (hmn : m ≤ n) [h_sf : @SigmaFinite Ω (F m) (ν.trim (hF m))] :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    let μ_seq : ℕ → @Measure Ω m₀ := fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))
    @measureLatticeKLDiv Ω (F m) ((μ_seq n).trim (hF m))
      ((finsetMeasureSup μ_seq m n).trim (hF m)) ≤
        @measureLatticeKLDiv Ω m₀ (μ_seq n) (μ_seq m) ∧
      @measureLatticeKLDiv Ω (F m) ((μ_seq n).trim (hF m))
          ((finsetMeasureInf μ_seq m n).trim (hF m)) ≤
        @measureLatticeKLDiv Ω m₀ (μ_seq n) (μ_seq m) := by
  intro Y μ_seq
  obtain ⟨E, hE_Fm, hE_disj, hE_union, hνE, hμE⟩ :=
    exists_disjoint_exhaustion_of_trim (hF m) hfin
  have hE_m₀ : ∀ k, @MeasurableSet Ω m₀ (E k) := fun k ↦ hF m _ (hE_Fm k)
  have hac : μ ≪ ν := absolutelyContinuous_of_measureLatticeKLDiv_ne_top hfin
  have hpiece : ∀ k,
      @measureLatticeKLDiv Ω (F m) (((μ_seq n).trim (hF m)).restrict (E k))
          (((finsetMeasureSup μ_seq m n).trim (hF m)).restrict (E k)) ≤
          @measureLatticeKLDiv Ω m₀ ((μ_seq n).restrict (E k)) ((μ_seq m).restrict (E k)) ∧
        @measureLatticeKLDiv Ω (F m) (((μ_seq n).trim (hF m)).restrict (E k))
          (((finsetMeasureInf μ_seq m n).trim (hF m)).restrict (E k)) ≤
          @measureLatticeKLDiv Ω m₀ ((μ_seq n).restrict (E k)) ((μ_seq m).restrict (E k)) := by
    intro k
    let μk := μ.restrict (E k); let νk := ν.restrict (E k)
    have _ := isFiniteMeasure_restrict_of_ne_top μ (hμE k)
    have _ := isFiniteMeasure_restrict_of_ne_top ν (hνE k)
    have hfin_k : @klDiv Ω m₀ μk νk ≠ ⊤ := ne_top_of_le_ne_top hfin
      (klDiv_restrict_le_measureLatticeKLDiv μ ν (hE_m₀ k) (hμE k) (hνE k))
    let Yk : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μk νk
    let μk_seq : ℕ → @Measure Ω m₀ := fun j ↦ νk.withDensity (fun ω ↦ ENNReal.ofReal (Yk j ω))
    have hres_j : ∀ j, m ≤ j → (μ_seq j).restrict (E k) = μk_seq j := fun j hmj ↦ by
      have _ : @SigmaFinite Ω (F j) (ν.trim (hF j)) :=
        sigmaFinite_trim_of_le (hF_mono hmj) (hF j) ν
      have _ : @SigmaFinite Ω (F j) (μ.trim (hF j)) := ⟨⟨⟨E, fun _ ↦ trivial, fun r ↦ by
        rw [trim_measurableSet_eq (hF j) (hF_mono hmj _ (hE_Fm r))]
        exact lt_top_iff_ne_top.mpr (hμE r), hE_union⟩⟩⟩
      have hae_j := trimDensity_restrict_ae_eq (hF j) μ ν hac (hF_mono hmj _ (hE_Fm k))
        (hμE k) (hνE k)
      dsimp [μ_seq, μk_seq, Yk, Y]; rw [restrict_withDensity (hE_m₀ k)]
      exact (withDensity_congr_ae (hae_j.mono fun _ hω ↦ congrArg ENNReal.ofReal hω)).symm
    have hsup_res : (finsetMeasureSup μ_seq m n).restrict (E k) = finsetMeasureSup μk_seq m n :=
      (finsetMeasureSup_restrict μ_seq (hE_m₀ k) hmn).trans
        (finsetMeasureSup_congr hmn fun j hmj _ ↦ hres_j j hmj)
    have hinf_res : (finsetMeasureInf μ_seq m n).restrict (E k) = finsetMeasureInf μk_seq m n :=
      (finsetMeasureInf_restrict μ_seq (hE_m₀ k) hmn).trans
        (finsetMeasureInf_congr hmn fun j hmj _ ↦ hres_j j hmj)
    have hYk_meas : ∀ j, Measurable (Yk j) := fun j ↦ measurable_trimDensity (hF j) μk νk
    have hYk_nn : ∀ j ω, 0 ≤ Yk j ω := fun j ω ↦ trimDensity_nonneg (hF j) μk νk ω
    have hYk_int : ∀ j, Integrable (Yk j) νk := fun j ↦ integrable_trimDensity (hF j) μk νk
    have _ := isFiniteMeasure_withDensity_ofReal_aux νk (hYk_int n) (hYk_nn n)
    have _ := isFiniteMeasure_withDensity_ofReal_aux νk (hYk_int m) (hYk_nn m)
    have _ : @IsFiniteMeasure Ω m₀ (finsetMeasureSup μk_seq m n) :=
      finsetMeasureSup_withDensity_ofReal νk hYk_meas m n ▸
        isFiniteMeasure_withDensity_ofReal_aux νk (integrable_runningMax hYk_int m n)
          (runningMax_nonneg hYk_nn m n)
    have _ : @IsFiniteMeasure Ω m₀ (finsetMeasureInf μk_seq m n) :=
      finsetMeasureInf_withDensity_ofReal νk hYk_meas m n ▸
        isFiniteMeasure_withDensity_ofReal_aux νk (integrable_runningMin hYk_int m n)
          (runningMin_nonneg hYk_nn m n)
    have _ : @IsFiniteMeasure Ω (F m) ((μk_seq n).trim (hF m)) := isFiniteMeasure_trim (hF m)
    have _ : @IsFiniteMeasure Ω (F m) ((finsetMeasureSup μk_seq m n).trim (hF m)) :=
      isFiniteMeasure_trim (hF m)
    have _ : @IsFiniteMeasure Ω (F m) ((finsetMeasureInf μk_seq m n).trim (hF m)) :=
      isFiniteMeasure_trim (hF m)
    rw [← trim_restrict_eq_restrict_trim (hF m) (μ_seq n) (hE_Fm k),
      ← trim_restrict_eq_restrict_trim (hF m) (finsetMeasureSup μ_seq m n) (hE_Fm k),
      ← trim_restrict_eq_restrict_trim (hF m) (finsetMeasureInf μ_seq m n) (hE_Fm k),
      hres_j n hmn, hres_j m le_rfl, hsup_res, hinf_res,
      @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω (F m),
      @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω (F m),
      @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω m₀]
    exact klDiv_trim_finsetMeasure_extrema_le hfin_k F hF_mono hF hmn
  rw [@measureLatticeKLDiv_eq_tsum_restrict Ω (F m) ((μ_seq n).trim (hF m))
      ((finsetMeasureSup μ_seq m n).trim (hF m)) E hE_Fm hE_disj hE_union,
    @measureLatticeKLDiv_eq_tsum_restrict Ω (F m) ((μ_seq n).trim (hF m))
      ((finsetMeasureInf μ_seq m n).trim (hF m)) E hE_Fm hE_disj hE_union,
    @measureLatticeKLDiv_eq_tsum_restrict Ω m₀ (μ_seq n) (μ_seq m) E hE_m₀ hE_disj hE_union]
  exact ⟨tsum_le_tsum fun k ↦ (hpiece k).1, tsum_le_tsum fun k ↦ (hpiece k).2⟩

/-- **Sub-$\sigma$-algebra divergence bound for the join $\bigvee_{j=m}^n \mu_j$ (Theorem 19,
`RadonArXiv.tex` line 681)**. -/
theorem klDiv_trim_finsetMeasureSup_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F)
    (hF : ∀ j, F j ≤ m₀) {m n : ℕ} (hmn : m ≤ n)
    [h_sf : @SigmaFinite Ω (F m) (ν.trim (hF m))] :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    let μ_seq : ℕ → @Measure Ω m₀ := fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))
    @measureLatticeKLDiv Ω (F m) ((μ_seq n).trim (hF m))
        ((finsetMeasureSup μ_seq m n).trim (hF m)) ≤
      @measureLatticeKLDiv Ω m₀ (μ_seq n) (μ_seq m) :=
  (klDiv_trim_finsetMeasure_extrema_le_general hfin F hF_mono hF hmn).1

/-- **Sub-$\sigma$-algebra divergence bound for the meet $\bigwedge_{j=m}^n \mu_j$ (Theorem 19,
`RadonArXiv.tex` line 682)**. -/
theorem klDiv_trim_finsetMeasureInf_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F)
    (hF : ∀ j, F j ≤ m₀) {m n : ℕ} (hmn : m ≤ n)
    [h_sf : @SigmaFinite Ω (F m) (ν.trim (hF m))] :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    let μ_seq : ℕ → @Measure Ω m₀ := fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))
    @measureLatticeKLDiv Ω (F m) ((μ_seq n).trim (hF m))
        ((finsetMeasureInf μ_seq m n).trim (hF m)) ≤
      @measureLatticeKLDiv Ω m₀ (μ_seq n) (μ_seq m) :=
  (klDiv_trim_finsetMeasure_extrema_le_general hfin F hF_mono hF hmn).2

end MeasureLatticeExtrema

/-! ### 2. Mixture Inequality and $\gamma$-Barycenter Metric Bound -/

section MixtureAndBarycenter

/-- **Mixture inequality for running extrema (`RadonArXiv.tex` lines 701–704)**:
$\frac{1}{2} D(k \Vert \int Y_{m,n}^{\max}\,d\nu) + \frac{1}{2} D(k \Vert \int Y_{m,n}^{\min}\,d\nu)
\le D(\mu_n \Vert \mu_m)$. -/
theorem half_scalarKLDiv_runningMax_add_runningMin_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤)
    (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F) (hF : ∀ j, F j ≤ m₀)
    {m n : ℕ} (hmn : m ≤ n) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    let μ_seq : ℕ → @Measure Ω m₀ := fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))
    (1 / 2 : ℝ) * scalarKLDiv (μ.real Set.univ) (∫ ω, runningMax Y m n ω ∂ν) +
      (1 / 2 : ℝ) * scalarKLDiv (μ.real Set.univ) (∫ ω, runningMin Y m n ω ∂ν) ≤
        (klDiv (μ_seq n) (μ_seq m)).toReal := by
  have hmax := scalarKLDiv_integral_runningMax_trimDensity_le hfin F hF_mono hF hmn
  have hmin := scalarKLDiv_integral_runningMin_trimDensity_le hfin F hF_mono hF hmn
  linarith

/-- Squared $\gamma$-barycenter divergence $m_\gamma^2(x, y) = \inf_{z \in [0, \infty]}
\left(\frac{1}{2} D(z \Vert x) + \frac{1}{2} D(z \Vert y)\right)$ via `ennrealScalarKLDiv`
(`RadonArXiv.tex` line 707). -/
@[expose] noncomputable def gammaBarycenterMetricSq (x y : ℝ) : ℝ :=
  (⨅ z : ℝ≥0∞, (2⁻¹ : ℝ≥0∞) * ennrealScalarKLDiv z (ENNReal.ofReal x) +
    (2⁻¹ : ℝ≥0∞) * ennrealScalarKLDiv z (ENNReal.ofReal y)).toReal

theorem gammaBarycenterMetricSq_def (x y : ℝ) :
    gammaBarycenterMetricSq x y =
      (⨅ z : ℝ≥0∞, (2⁻¹ : ℝ≥0∞) * ennrealScalarKLDiv z (ENNReal.ofReal x) +
        (2⁻¹ : ℝ≥0∞) * ennrealScalarKLDiv z (ENNReal.ofReal y)).toReal := rfl

theorem gammaBarycenterMetricSq_nonneg (x y : ℝ) : 0 ≤ gammaBarycenterMetricSq x y :=
  ENNReal.toReal_nonneg

@[simp, grind =]
theorem gammaBarycenterMetricSq_self (x : ℝ) : gammaBarycenterMetricSq x x = 0 := by
  rw [gammaBarycenterMetricSq_def, ENNReal.toReal_eq_zero_iff]; left
  exact nonpos_iff_eq_zero.mp ((iInf_le _ (ENNReal.ofReal x)).trans_eq (by simp))

theorem gammaBarycenterMetricSq_zero_right {x : ℝ} (hx : 0 ≤ x) :
    gammaBarycenterMetricSq x 0 = x / 2 := by
  rcases eq_or_lt_of_le hx with rfl | hxp; · simp
  have h0 : ennrealScalarKLDiv 0 (ENNReal.ofReal x) = ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_zero, ennrealScalarKLDiv_ofReal le_rfl hxp]; simp [klFun_zero]
  have hinf : (⨅ z : ℝ≥0∞, (2⁻¹ : ℝ≥0∞) * ennrealScalarKLDiv z (ENNReal.ofReal x) +
      (2⁻¹ : ℝ≥0∞) * ennrealScalarKLDiv z (ENNReal.ofReal 0)) =
      (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal x :=
    le_antisymm ((iInf_le _ 0).trans_eq (by simp [h0])) (le_iInf fun z ↦ by
      rcases eq_or_ne z 0 with rfl | hz; · simp [h0]
      simp [ennrealScalarKLDiv_def, hz, ENNReal.mul_top])
  rw [gammaBarycenterMetricSq_def, hinf, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring

example : gammaBarycenterMetricSq 1 0 = 1 / 2 := gammaBarycenterMetricSq_zero_right zero_le_one

theorem gammaBarycenterMetricSq_le_half_add_ennreal (x y : ℝ) (z : ℝ≥0∞) :
    ENNReal.ofReal (gammaBarycenterMetricSq x y) ≤
      (2⁻¹ : ℝ≥0∞) * ennrealScalarKLDiv z (ENNReal.ofReal x) +
        (2⁻¹ : ℝ≥0∞) * ennrealScalarKLDiv z (ENNReal.ofReal y) :=
  ENNReal.ofReal_toReal_le.trans (iInf_le _ z)

theorem gammaBarycenterMetricSq_le_half_add {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z) :
    gammaBarycenterMetricSq x y ≤
      (1 / 2 : ℝ) * scalarKLDiv z x + (1 / 2 : ℝ) * scalarKLDiv z y := by
  have h1 := ennrealScalarKLDiv_ofReal hz hx; have h2 := ennrealScalarKLDiv_ofReal hz hy
  have hne : ∀ {a : ℝ}, (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal a ≠ ⊤ :=
    fun {_} ↦ ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono (by rw [h1, h2]; exact ENNReal.add_ne_top.mpr ⟨hne, hne⟩)
    (iInf_le _ (ENNReal.ofReal z))).trans_eq ?_
  simp [h1, h2, ENNReal.toReal_add hne hne, scalarKLDiv_def,
    mul_nonneg hx.le (klFun_nonneg (div_nonneg hz hx.le)),
    mul_nonneg hy.le (klFun_nonneg (div_nonneg hz hy.le))]

/-- **$\gamma$-barycenter metric bound for running extrema (`RadonArXiv.tex` line 707)**:
$m_\gamma^2(\int Y_{m,n}^{\max}\,d\nu, \int Y_{m,n}^{\min}\,d\nu) \le D(\mu_n \Vert \mu_m)$. -/
theorem gammaBarycenterMetricSq_runningMax_runningMin_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤)
    (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F) (hF : ∀ j, F j ≤ m₀)
    {m n : ℕ} (hmn : m ≤ n) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    let μ_seq : ℕ → @Measure Ω m₀ := fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))
    gammaBarycenterMetricSq (∫ ω, runningMax Y m n ω ∂ν) (∫ ω, runningMin Y m n ω ∂ν) ≤
      (klDiv (μ_seq n) (μ_seq m)).toReal := by
  intro Y μ_seq
  have hInt : ∀ j, Integrable (Y j) ν := fun j ↦ integrable_trimDensity (hF j) μ ν
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := Set.univ)) with hk0 | hkpos
  · have hae_icc : ∀ᵐ ω ∂ν, ∀ j ∈ Finset.Icc m n, Y j ω = 0 :=
      (ae_ball_iff (Finset.countable_toSet (Finset.Icc m n))).mpr fun j _ ↦
        (integral_eq_zero_iff_of_nonneg (trimDensity_nonneg (hF j) μ ν) (hInt j)).mp <| by
          rw [integral_trimDensity (hF j) ((klDiv_ne_top_iff.mp hfin).1.trim (hF j)), hk0.symm]
    have hae0 : ∀ᵐ ω ∂ν, runningMax Y m n ω = 0 ∧ runningMin Y m n ω = 0 :=
      hae_icc.mono fun ω hω ↦
        ⟨by simp only [runningMax_def, dite_eq_left hmn]; rw [Finset.sup'_congr _ rfl hω]; simp,
         by simp only [runningMin_def, dite_eq_left hmn]; rw [Finset.inf'_congr _ rfl hω]; simp⟩
    rw [integral_congr_ae (hae0.mono fun _ h ↦ h.1), integral_congr_ae (hae0.mono fun _ h ↦ h.2),
      integral_zero, gammaBarycenterMetricSq_self]; exact ENNReal.toReal_nonneg
  · have hmin_pos := pos_integral_runningMin_trimDensity_of_pos hfin hkpos F hF_mono hF hmn
    have hmax_pos := hmin_pos.trans_le (integral_mono (integrable_runningMin hInt m n)
      (integrable_runningMax hInt m n) fun ω ↦ runningMin_le_runningMax Y hmn ω)
    exact (gammaBarycenterMetricSq_le_half_add hmax_pos hmin_pos hkpos.le).trans
      (half_scalarKLDiv_runningMax_add_runningMin_le hfin F hF_mono hF hmn)

end MixtureAndBarycenter

/-! ### 3. Information-Theoretic Proof of the Radon–Nikodym Theorem (Corollary 20) -/

section RadonNikodymPointwise

private noncomputable def seqSupENN {Ω : Type*} (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ d : ℕ, ENNReal.ofReal (runningMax Y m (m + d) ω)

private noncomputable def seqInfENN {Ω : Type*} (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ d : ℕ, ENNReal.ofReal (runningMin Y m (m + d) ω)

private lemma measurable_seqSupENN {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (m : ℕ) : Measurable (seqSupENN Y m) :=
  Measurable.iSup fun d ↦ ENNReal.measurable_ofReal.comp (measurable_runningMax hY m (m + d))

private lemma measurable_seqInfENN {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (m : ℕ) : Measurable (seqInfENN Y m) :=
  Measurable.iInf fun d ↦ ENNReal.measurable_ofReal.comp (measurable_runningMin hY m (m + d))

private lemma seqSupENN_anti {Ω : Type*} (Y : ℕ → Ω → ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ω : Ω) :
    seqSupENN Y m₂ ω ≤ seqSupENN Y m₁ ω := by
  refine iSup_le fun d ↦ ?_
  have hle := runningMax_anti_left Y hm (Nat.le_add_right m₂ d) ω
  rw [← Nat.add_sub_of_le hm, Nat.add_assoc] at hle ⊢
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (le_iSup (fun d' ↦ ENNReal.ofReal (runningMax Y m₁ (m₁ + d') ω)) (m₂ - m₁ + d))

private lemma seqInfENN_mono {Ω : Type*} (Y : ℕ → Ω → ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ω : Ω) :
    seqInfENN Y m₁ ω ≤ seqInfENN Y m₂ ω := by
  refine le_iInf fun d ↦ ?_
  have hle := runningMin_mono_left Y hm (Nat.le_add_right m₂ d) ω
  rw [← Nat.add_sub_of_le hm, Nat.add_assoc] at hle ⊢
  exact (iInf_le (fun d' ↦ ENNReal.ofReal (runningMin Y m₁ (m₁ + d') ω)) (m₂ - m₁ + d)).trans
    (ENNReal.ofReal_le_ofReal hle)

private lemma seqInfENN_le_seqSupENN {Ω : Type*} (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    seqInfENN Y m ω ≤ seqSupENN Y m ω :=
  (iInf_le (fun d ↦ ENNReal.ofReal (runningMin Y m (m + d) ω)) 0).trans
    ((ENNReal.ofReal_le_ofReal (runningMin_le_runningMax Y (Nat.le_add_right m 0) ω)).trans
      (le_iSup (fun d ↦ ENNReal.ofReal (runningMax Y m (m + d) ω)) 0))

private lemma abs_sub_le_sqrt_of_scalarKLDiv_le {k I ε : ℝ} (hk : 0 ≤ k) (hI : 0 ≤ I)
    (h0 : I = 0 → k = 0) (hε : 0 ≤ ε) (hle : scalarKLDiv k I ≤ ε) :
    |I - k| ≤ Real.sqrt (4 * k * ε + 2 * ε ^ 2) := by
  have h1 := sq_sub_le_four_mul_scalarKLDiv_add_two_mul_sq hk hI h0
  have h2 : 4 * k * scalarKLDiv k I + 2 * (scalarKLDiv k I) ^ 2 ≤ 4 * k * ε + 2 * ε ^ 2 := by
    have hnn := scalarKLDiv_nonneg hk hI
    nlinarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h1.trans h2)

private lemma trimDensity_extrema_oscillation_bound {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F)
    (hF : ∀ j, F j ≤ m₀) {m n : ℕ} (hmn : m ≤ n) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    let ε : ℝ := (klDiv μ ν).toReal - (klDiv (μ.trim (hF m)) (ν.trim (hF m))).toReal
    0 ≤ ε ∧
      0 ≤ ∫ ω, (runningMax Y m n ω - runningMin Y m n ω) ∂ν ∧
      ∫ ω, (runningMax Y m n ω - runningMin Y m n ω) ∂ν ≤
        2 * Real.sqrt (4 * μ.real Set.univ * ε + 2 * ε ^ 2) := by
  intro Y ε
  set k : ℝ := μ.real Set.univ
  have hfin_n : klDiv (μ.trim (hF n)) (ν.trim (hF n)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (klDiv_trim_le μ ν (hF n))
  have hfin_m : klDiv (μ.trim (hF m)) (ν.trim (hF m)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (klDiv_trim_le μ ν (hF m))
  let μ_seq : ℕ → @Measure Ω m₀ := fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))
  have hsplit := klDiv_trim_eq_add_klDiv_withDensity_aux (hF_mono hmn) (hF n) hfin_n
  have hnm_fin : klDiv (μ_seq n) (μ_seq m) ≠ ⊤ :=
    (WithTop.add_ne_top.mp (hsplit ▸ hfin_n)).2
  have hε_nn : 0 ≤ ε := sub_nonneg.mpr (ENNReal.toReal_mono hfin (klDiv_trim_le μ ν (hF m)))
  have hnm_le_ε : (klDiv (μ_seq n) (μ_seq m)).toReal ≤ ε := by
    have htoReal : (klDiv (μ.trim (hF n)) (ν.trim (hF n))).toReal =
        (klDiv (μ.trim (hF m)) (ν.trim (hF m))).toReal + (klDiv (μ_seq n) (μ_seq m)).toReal := by
      rw [hsplit, ENNReal.toReal_add hfin_m hnm_fin]
    have hle_tot := ENNReal.toReal_mono hfin (klDiv_trim_le μ ν (hF n))
    dsimp [ε]; linarith
  have hmax_int := integrable_runningMax (fun j ↦ integrable_trimDensity (hF j) μ ν) m n
  have hmin_int := integrable_runningMin (fun j ↦ integrable_trimDensity (hF j) μ ν) m n
  refine ⟨hε_nn, integral_nonneg fun ω ↦ sub_nonneg.mpr (runningMin_le_runningMax Y hmn ω), ?_⟩
  rw [integral_sub hmax_int hmin_int]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := Set.univ)) with hk0 | hkpos
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp <| by
      have h0 : μ.real Set.univ = 0 := hk0.symm
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top μ Set.univ)
    have hY0 : ∀ j, Y j =ᵐ[ν] 0 := fun j ↦
      (integral_eq_zero_iff_of_nonneg (trimDensity_nonneg (hF j) μ ν)
        (integrable_trimDensity (hF j) μ ν)).mp <| by
        rw [integral_trimDensity (hF j) ((klDiv_ne_top_iff.mp hfin).1.trim (hF j)), hμ0]; simp
    have hae0 : (fun ω ↦ runningMax Y m n ω - runningMin Y m n ω) =ᵐ[ν] 0 :=
      ((ae_ball_iff (Finset.countable_toSet (Finset.Icc m n))).mpr fun j _ ↦ hY0 j).mono
        fun ω hω ↦ by
          simp only [runningMax_def, runningMin_def, dite_eq_left hmn]
          rw [Finset.sup'_congr _ rfl hω, Finset.inf'_congr _ rfl hω]; simp
    rw [← integral_sub (f := runningMax Y m n) (g := runningMin Y m n) hmax_int hmin_int,
      integral_congr_ae hae0]
    simp
  · have hmax_kl := scalarKLDiv_integral_runningMax_trimDensity_le hfin F hF_mono hF hmn
    have hmin_pos := pos_integral_runningMin_trimDensity_of_pos hfin hkpos F hF_mono hF hmn
    have hmin_kl := scalarKLDiv_integral_runningMin_trimDensity_le hfin F hF_mono hF hmn
    have hImax_pos : 0 < ∫ ω, runningMax Y m n ω ∂ν :=
      hmin_pos.trans_le (integral_mono hmin_int hmax_int fun ω ↦ runningMin_le_runningMax Y hmn ω)
    have hb1 := (le_abs_self _).trans (abs_sub_le_sqrt_of_scalarKLDiv_le hkpos.le hImax_pos.le
      (fun h ↦ absurd h hImax_pos.ne') hε_nn (hmax_kl.trans hnm_le_ε))
    have hb2 := (neg_le_abs _).trans (abs_sub_le_sqrt_of_scalarKLDiv_le hkpos.le hmin_pos.le
      (fun h ↦ absurd h hmin_pos.ne') hε_nn (hmin_kl.trans hnm_le_ε))
    rw [neg_sub] at hb2; linarith

private lemma tendsto_oscillation_bound_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀}
    (hfin : klDiv μ ν ≠ ⊤) (F : ℕ → MeasurableSpace Ω) (hF : ∀ j, F j ≤ m₀)
    (htendsto : Tendsto (fun j ↦ klDiv (μ.trim (hF j)) (ν.trim (hF j))) atTop (𝓝 (klDiv μ ν))) :
    Tendsto (fun m ↦
      let ε := (klDiv μ ν).toReal - (klDiv (μ.trim (hF m)) (ν.trim (hF m))).toReal
      2 * Real.sqrt (4 * μ.real Set.univ * ε + 2 * ε ^ 2)) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun m ↦ (klDiv μ ν).toReal - (klDiv (μ.trim (hF m)) (ν.trim (hF m))).toReal
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_const_nhds (x := (klDiv μ ν).toReal)).sub
      ((ENNReal.tendsto_toReal hfin).comp htendsto)
  have hinner : Tendsto (fun m ↦ 4 * μ.real Set.univ * ε m + 2 * (ε m) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hε_tendsto).add ((hε_tendsto.pow 2).const_mul 2)
  simpa [ε] using (Real.continuous_sqrt.tendsto 0 |>.comp hinner).const_mul 2

/-- **Uniform $L^1(\nu)$ oscillation decay of running extrema (`RadonArXiv.tex` lines 740–744)**:
when $D(\mu_{\mid F_n} \Vert \nu_{\mid F_n}) \to D(\mu \Vert \nu) < \infty$, the supremum over
$n \ge m$ of $\int (Y_{m,n}^{\max} - Y_{m,n}^{\min})\,d\nu$ converges to $0$ as $m \to \infty$. -/
theorem tendsto_integral_runningMax_sub_runningMin_trimDensity {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F)
    (hF : ∀ j, F j ≤ m₀)
    (htendsto : Tendsto (fun j ↦ klDiv (μ.trim (hF j)) (ν.trim (hF j))) atTop (𝓝 (klDiv μ ν))) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    Tendsto (fun m ↦ ⨆ d : ℕ, ∫ ω, (runningMax Y m (m + d) ω - runningMin Y m (m + d) ω) ∂ν)
      atTop (𝓝 0) := by
  intro Y
  let B : ℕ → ℝ := fun m ↦
    let ε := (klDiv μ ν).toReal - (klDiv (μ.trim (hF m)) (ν.trim (hF m))).toReal
    2 * Real.sqrt (4 * μ.real Set.univ * ε + 2 * ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_oscillation_bound_zero hfin F hF htendsto)
    (fun m ↦ le_ciSup_of_le ⟨B m, by rintro _ ⟨d, rfl⟩; exact
      (trimDensity_extrema_oscillation_bound hfin F hF_mono hF (Nat.le_add_right m d)).2.2⟩ 0
      (trimDensity_extrema_oscillation_bound hfin F hF_mono hF (Nat.le_add_right m 0)).2.1)
    (fun m ↦ ciSup_le fun d ↦
      (trimDensity_extrema_oscillation_bound hfin F hF_mono hF (Nat.le_add_right m d)).2.2)

private lemma exists_ae_cauchy_trimDensity {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F)
    (hF : ∀ j, F j ≤ m₀)
    (htendsto : Tendsto (fun j ↦ klDiv (μ.trim (hF j)) (ν.trim (hF j))) atTop (𝓝 (klDiv μ ν))) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    ∀ᵐ ω ∂ν, CauchySeq (fun n ↦ Y n ω) := by
  intro Y
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ measurable_trimDensity (hF j) μ ν
  have hY_nn : ∀ j ω, 0 ≤ Y j ω := fun j ω ↦ trimDensity_nonneg (hF j) μ ν ω
  have hY_int : ∀ j, Integrable (Y j) ν := fun j ↦ integrable_trimDensity (hF j) μ ν
  let B : ℕ → ℝ := fun m ↦
    let ε := (klDiv μ ν).toReal - (klDiv (μ.trim (hF m)) (ν.trim (hF m))).toReal
    2 * Real.sqrt (4 * μ.real Set.univ * ε + 2 * ε ^ 2)
  have hB_nn : ∀ m, 0 ≤ B m := fun _ ↦ mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hB_tendsto : Tendsto B atTop (𝓝 0) := tendsto_oscillation_bound_zero hfin F hF htendsto
  have hosc : ∀ m d, ∫ ω, runningMax Y m (m + d) ω ∂ν -
      ∫ ω, runningMin Y m (m + d) ω ∂ν ≤ B m := fun m d ↦ by
    rw [← integral_sub (integrable_runningMax hY_int m (m + d))
      (integrable_runningMin hY_int m (m + d))]
    exact (trimDensity_extrema_oscillation_bound hfin F hF_mono hF (Nat.le_add_right m d)).2.2
  have hU_lint : ∀ m, ∫⁻ ω, seqSupENN Y m ω ∂ν ≤ ENNReal.ofReal (μ.real Set.univ + B m) :=
    fun m ↦ by
      dsimp [seqSupENN]
      rw [lintegral_iSup (f := fun d ω ↦ ENNReal.ofReal (runningMax Y m (m + d) ω))
        (fun d ↦ ENNReal.measurable_ofReal.comp (measurable_runningMax hY_meas m (m + d)))
        (fun _ _ hd ω ↦ ENNReal.ofReal_le_ofReal
          (runningMax_mono_right Y (Nat.le_add_right m _) (Nat.add_le_add_left hd m) ω))]
      refine iSup_le fun d ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_runningMax hY_int m (m + d))
        (ae_of_all _ (runningMax_nonneg hY_nn m (m + d)))]
      have hmin_le : ∫ ω, runningMin Y m (m + d) ω ∂ν ≤ μ.real Set.univ := by
        rw [← integral_trimDensity (hF m) ((klDiv_ne_top_iff.mp hfin).1.trim (hF m))]
        exact integral_mono (integrable_runningMin hY_int m (m + d)) (hY_int m)
          fun ω ↦ runningMin_le Y le_rfl (Nat.le_add_right m d) ω
      exact ENNReal.ofReal_le_ofReal (by linarith [hosc m d])
  have hU_ae_lt : ∀ m, ∀ᵐ ω ∂ν, seqSupENN Y m ω < ⊤ := fun m ↦
    ae_lt_top (measurable_seqSupENN hY_meas m) (lt_of_le_of_lt (hU_lint m) ENNReal.ofReal_lt_top).ne
  have hL_lint : ∀ m, ENNReal.ofReal (μ.real Set.univ - B m) ≤ ∫⁻ ω, seqInfENN Y m ω ∂ν :=
    fun m ↦ by
      dsimp [seqInfENN]
      rw [lintegral_iInf (f := fun d ω ↦ ENNReal.ofReal (runningMin Y m (m + d) ω))
        (fun d ↦ ENNReal.measurable_ofReal.comp (measurable_runningMin hY_meas m (m + d)))
        (fun _ _ hd ω ↦ ENNReal.ofReal_le_ofReal
          (runningMin_anti_right Y (Nat.le_add_right m _) (Nat.add_le_add_left hd m) ω))
        (ne_top_of_le_ne_top (by
          rw [← ofReal_integral_eq_lintegral_ofReal (hY_int m) (ae_of_all _ (hY_nn m))]
          exact ENNReal.ofReal_ne_top) (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
            (runningMin_le Y le_rfl (Nat.le_add_right m 0) ω)))]
      refine le_iInf fun d ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_runningMin hY_int m (m + d))
        (ae_of_all _ (runningMin_nonneg hY_nn m (m + d)))]
      have hk_le_max : μ.real Set.univ ≤ ∫ ω, runningMax Y m (m + d) ω ∂ν := by
        rw [← integral_trimDensity (hF m) ((klDiv_ne_top_iff.mp hfin).1.trim (hF m))]
        exact integral_mono (hY_int m) (integrable_runningMax hY_int m (m + d))
          fun ω ↦ le_runningMax Y le_rfl (Nat.le_add_right m d) ω
      exact ENNReal.ofReal_le_ofReal (by linarith [hosc m d])
  let diff : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ seqSupENN Y m ω - seqInfENN Y m ω
  have hdiff_meas : ∀ m, Measurable (diff m) := fun m ↦
    (measurable_seqSupENN hY_meas m).sub (measurable_seqInfENN hY_meas m)
  have hosc_le : ∀ m, ∫⁻ ω, diff m ω ∂ν ≤ ENNReal.ofReal (2 * B m) := fun m ↦ by
    have hL_fin := ne_top_of_le_ne_top ((hU_lint m).trans_lt ENNReal.ofReal_lt_top).ne
      (lintegral_mono (seqInfENN_le_seqSupENN Y m))
    rw [lintegral_sub (measurable_seqInfENN hY_meas m) hL_fin
      (ae_of_all _ (seqInfENN_le_seqSupENN Y m))]
    refine (tsub_le_tsub (hU_lint m) (hL_lint m)).trans (tsub_le_iff_right.mpr ?_)
    by_cases hsub : 0 ≤ μ.real Set.univ - B m
    · rw [← ENNReal.ofReal_add (by positivity) hsub]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hsub), add_zero]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hae_iInf_zero : ∀ᵐ ω ∂ν, (⨅ m, diff m ω) = 0 :=
    (lintegral_eq_zero_iff (Measurable.iInf hdiff_meas)).mp <| by
      rw [lintegral_iInf hdiff_meas (fun _ _ hm ω ↦
          tsub_le_tsub (seqSupENN_anti Y hm ω) (seqInfENN_mono Y hm ω))
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hosc_le 0))]
      have h2B : Tendsto (fun m ↦ ENNReal.ofReal (2 * B m)) atTop (𝓝 0) :=
        ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
          (by simpa using hB_tendsto.const_mul 2)
      exact le_antisymm (ge_of_tendsto' (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds h2B (fun _ ↦ bot_le) hosc_le) fun m ↦ iInf_le _ m) bot_le
  filter_upwards [hU_ae_lt 0, hae_iInf_zero] with ω hU0 hinf0
  rw [Metric.cauchySeq_iff]
  intro δ hδ
  obtain ⟨m, hm⟩ := iInf_lt_iff.mp (hinf0 ▸ ENNReal.ofReal_pos.mpr hδ)
  have hUm := ne_top_of_lt (lt_of_le_of_lt (seqSupENN_anti Y (Nat.zero_le m) ω) hU0)
  have hsub_lt : (seqSupENN Y m ω).toReal - (seqInfENN Y m ω).toReal < δ := by
    rw [← ENNReal.toReal_sub_of_le (seqInfENN_le_seqSupENN Y m ω) hUm]
    refine (ENNReal.ofReal_lt_ofReal_iff hδ).mp ?_
    rwa [ENNReal.ofReal_toReal (ne_top_of_le_ne_top hUm tsub_le_self)]
  refine ⟨m, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
  have hbounds : ∀ n, m ≤ n →
      (seqInfENN Y m ω).toReal ≤ Y n ω ∧ Y n ω ≤ (seqSupENN Y m ω).toReal := fun n hn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨(ENNReal.toReal_mono ENNReal.ofReal_ne_top ((iInf_le _ d).trans
        (ENNReal.ofReal_le_ofReal (runningMin_le Y (Nat.le_add_right m d) le_rfl ω)))).trans_eq
        (ENNReal.toReal_ofReal (hY_nn (m + d) ω)),
      (ENNReal.toReal_ofReal (hY_nn (m + d) ω)).symm.trans_le (ENNReal.toReal_mono hUm
        ((ENNReal.ofReal_le_ofReal (le_runningMax Y (Nat.le_add_right m d) le_rfl ω)).trans
          (le_iSup (fun d' ↦ ENNReal.ofReal (runningMax Y m (m + d') ω)) d)))⟩
  obtain ⟨hL1, hU1⟩ := hbounds n₁ hn₁; obtain ⟨hL2, hU2⟩ := hbounds n₂ hn₂
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Pointwise almost sure and $L^1(\nu)$ convergence of trimmed Radon–Nikodym derivatives for
finite measures (Corollary 20, `RadonArXiv.tex` lines 710–761)**: when $\mu, \nu$ are finite with
$D(\mu \Vert \nu) < \infty$ and $D(\mu_{\mid F_n} \Vert \nu_{\mid F_n}) \to D(\mu \Vert \nu)$,
$Y_n$ converges $\nu$-a.e. and in $L^1(\nu)$ to a density $\rho$ with
$\mu = \nu.\mathrm{withDensity}(\omega \mapsto \mathrm{ofReal}(\rho(\omega)))$ and
$\rho = (\mathrm{d}\mu/\mathrm{d}\nu).\mathrm{toReal}$ $\nu$-a.e., without a generating-filtration
hypothesis. -/
theorem ae_tendsto_trimDensity_of_tendsto_klDiv_finite {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F)
    (hF : ∀ j, F j ≤ m₀)
    (htendsto : Tendsto (fun j ↦ klDiv (μ.trim (hF j)) (ν.trim (hF j))) atTop (𝓝 (klDiv μ ν))) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    ∃ ρ : Ω → ℝ, Measurable ρ ∧ (∀ ω, 0 ≤ ρ ω) ∧ Integrable ρ ν ∧
      (∀ᵐ ω ∂ν, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (ρ ω))) ∧
      Tendsto (fun n ↦ ∫ ω, |Y n ω - ρ ω| ∂ν) atTop (𝓝 0) ∧
      μ = ν.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω)) ∧
      ∀ᵐ ω ∂ν, ρ ω = (μ.rnDeriv ν ω).toReal := by
  intro Y
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ measurable_trimDensity (hF j) μ ν
  have hY_nn : ∀ j ω, 0 ≤ Y j ω := fun j ω ↦ trimDensity_nonneg (hF j) μ ν ω
  let ρ : Ω → ℝ := fun ω ↦ (⨆ k : ℕ, ⨅ n : ℕ, ⨅ (_ : k ≤ n), ENNReal.ofReal (Y n ω)).toReal
  have hρ_meas : Measurable ρ := (Measurable.iSup fun k ↦ Measurable.iInf fun n ↦
    Measurable.iInf fun _ ↦ ENNReal.measurable_ofReal.comp (hY_meas n)).ennreal_toReal
  have hae_conv : ∀ᵐ ω ∂ν, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (ρ ω)) := by
    filter_upwards [exists_ae_cauchy_trimDensity hfin F hF_mono hF htendsto] with ω hcauchy
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
    have h_liminf := ((ENNReal.continuous_ofReal.tendsto c).comp hc).liminf_eq
    rw [Filter.liminf_eq_iSup_iInf_of_nat] at h_liminf; dsimp only [Function.comp_apply] at h_liminf
    have hρ_eq : ρ ω = c := by
      dsimp [ρ]; rw [h_liminf, ENNReal.toReal_ofReal (ge_of_tendsto' hc fun n ↦ hY_nn n ω)]
    rwa [hρ_eq]
  let T : Ω → ℝ := trimDensity le_rfl μ ν
  have hT_meas : Measurable T := measurable_trimDensity le_rfl μ ν
  have hT_int : Integrable T ν := integrable_trimDensity le_rfl μ ν
  have hL1_top := tendsto_lintegral_abs_trimDensity_sub μ ν hfin hF htendsto
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal |T ω - Y n ω|
  have h_liminf_eq : (fun ω ↦ ENNReal.ofReal |T ω - ρ ω|) =ᵐ[ν]
      fun ω ↦ liminf (fun n ↦ g n ω) atTop := hae_conv.mono fun ω hconv ↦
    ((ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_abs.tendsto _).comp ((tendsto_const_nhds (x := T ω)).sub hconv))).liminf_eq.symm
  have h_lint_g : Tendsto (fun n ↦ ∫⁻ ω, g n ω ∂ν) atTop (𝓝 0) := by
    have h_eq : ∀ n, ∫⁻ ω, g n ω ∂ν = ENNReal.ofReal (∫ ω, |T ω - Y n ω| ∂ν) := fun n ↦
      (ofReal_integral_eq_lintegral_ofReal (hT_int.sub (integrable_trimDensity (hF n) μ ν)).abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
    simp_rw [h_eq]; exact ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal hL1_top
  have h_lint_zero : ∫⁻ ω, ENNReal.ofReal |T ω - ρ ω| ∂ν = 0 := le_antisymm (by
    rw [lintegral_congr_ae h_liminf_eq]
    exact (lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (hT_meas.sub (hY_meas n)))).trans_eq
      h_lint_g.liminf_eq) bot_le
  have hae_T : ∀ᵐ ω ∂ν, ρ ω = T ω :=
    ((lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (hT_meas.sub hρ_meas)))).mp h_lint_zero).mono fun ω hω ↦
      (sub_eq_zero.mp (abs_eq_zero.mp ((ENNReal.ofReal_eq_zero.mp hω).antisymm
        (abs_nonneg _)))).symm
  have hae_rn : ∀ᵐ ω ∂ν, ρ ω = (μ.rnDeriv ν ω).toReal :=
    hae_T.mono fun ω hω ↦ hω.trans (trimDensity_le_refl μ ν ω)
  have hL1_conv : Tendsto (fun n ↦ ∫ ω, |Y n ω - ρ ω| ∂ν) atTop (𝓝 0) :=
    hL1_top.congr fun n ↦ integral_congr_ae (hae_T.mono fun ω (hω : ρ ω =
      trimDensity le_rfl μ ν ω) ↦ by dsimp only [Y]; rw [← hω, abs_sub_comm])
  have hμ_wd : μ = ν.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω)) := by
    rw [← Measure.withDensity_rnDeriv_eq μ ν (klDiv_ne_top_iff.mp hfin).1]
    exact withDensity_congr_ae (by
      filter_upwards [Measure.rnDeriv_ne_top μ ν, hae_rn] with ω hne hρ
      rw [hρ, ENNReal.ofReal_toReal hne])
  exact ⟨ρ, hρ_meas, fun _ ↦ ENNReal.toReal_nonneg, hT_int.congr (hae_T.mono fun _ h ↦ h.symm),
    hae_conv, hL1_conv, hμ_wd, hae_rn⟩

private lemma tendsto_component_of_tsum_le {a : ℕ → ℕ → ℝ≥0∞} {b : ℕ → ℝ≥0∞}
    (hle : ∀ j k, a j k ≤ b k) (hfin : (∑' k, b k) ≠ ⊤)
    (htend : Tendsto (fun j ↦ ∑' k, a j k) atTop (𝓝 (∑' k, b k))) (k₀ : ℕ) :
    Tendsto (fun j ↦ a j k₀) atTop (𝓝 (b k₀)) := by
  have hb_fin : ∀ k, b k ≠ ⊤ := fun k ↦ ne_top_of_le_ne_top hfin (le_tsum b k)
  let b' : ℕ → ℝ≥0∞ := fun k ↦ if k = k₀ then 0 else b k
  let a' : ℕ → ℕ → ℝ≥0∞ := fun j k ↦ if k = k₀ then 0 else a j k
  have hb'_fin : (∑' k, b' k) ≠ ⊤ := ne_top_of_le_ne_top hfin
    (tsum_le_tsum fun k ↦ by dsimp [b']; split_ifs <;> simp)
  have ha'_le : ∀ j, ∑' k, a' j k ≤ ∑' k, b' k := fun j ↦
    tsum_le_tsum fun k ↦ by dsimp [a', b']; split_ifs <;> [exact le_rfl; exact hle j k]
  have ha_fin : ∀ j k, a j k ≠ ⊤ := fun j k ↦ ne_top_of_le_ne_top (hb_fin k) (hle j k)
  have hdiff : ∀ j, 0 ≤ (b k₀).toReal - (a j k₀).toReal ∧
      (b k₀).toReal - (a j k₀).toReal ≤ (∑' k, b k).toReal - (∑' k, a j k).toReal := fun j ↦ by
    have ha'_fin := ne_top_of_le_ne_top hb'_fin (ha'_le j)
    have hsbR := congrArg ENNReal.toReal
      (by convert tsum_eq_add_tsum_ite (f := b) k₀ : ∑' k, b k = b k₀ + ∑' k, b' k)
    have hsaR := congrArg ENNReal.toReal
      (by convert tsum_eq_add_tsum_ite (f := a j) k₀ : ∑' k, a j k = a j k₀ + ∑' k, a' j k)
    rw [ENNReal.toReal_add (hb_fin k₀) hb'_fin] at hsbR
    rw [ENNReal.toReal_add (ha_fin j k₀) ha'_fin] at hsaR
    have hle1 := ENNReal.toReal_mono (hb_fin k₀) (hle j k₀)
    have hle2 := ENNReal.toReal_mono hb'_fin (ha'_le j)
    exact ⟨sub_nonneg.mpr hle1, by linarith⟩
  have hsub_0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using (tendsto_const_nhds (x := (∑' k, b k).toReal)).sub
        ((ENNReal.continuousAt_toReal hfin).tendsto.comp htend))
    (fun j ↦ (hdiff j).1) (fun j ↦ (hdiff j).2)
  have ha_ofReal := ENNReal.tendsto_ofReal (show Tendsto (fun j ↦ (a j k₀).toReal) atTop
    (𝓝 (b k₀).toReal) by simpa using (tendsto_const_nhds (x := (b k₀).toReal)).sub hsub_0)
  rw [ENNReal.ofReal_toReal (hb_fin k₀)] at ha_ofReal
  exact ha_ofReal.congr fun j ↦ ENNReal.ofReal_toReal (ha_fin j k₀)

/-- **Pointwise almost sure convergence of trimmed Radon–Nikodym derivatives for $\sigma$-finite
measures (Corollary 20, `RadonArXiv.tex` lines 710–761)**: when $D(\mu \Vert \nu) < \infty$,
$\nu|_{F_0}$ is $\sigma$-finite, and $D(\mu_{\mid F_n} \Vert \nu_{\mid F_n}) \to D(\mu \Vert \nu)$,
the trimmed densities converge $\nu$-a.e. to a nonnegative measurable density $\rho$ with
$\mu = \nu.\mathrm{withDensity}(\omega \mapsto \mathrm{ofReal}(\rho(\omega)))$ and
$\rho = (\mathrm{d}\mu/\mathrm{d}\nu).\mathrm{toReal}$ $\nu$-a.e. -/
theorem ae_tendsto_trimDensity_of_tendsto_klDiv {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F) (hF : ∀ j, F j ≤ m₀)
    [h_sf : @SigmaFinite Ω (F 0) (ν.trim (hF 0))]
    (htendsto : Tendsto
      (fun j ↦ @measureLatticeKLDiv Ω (F j) (μ.trim (hF j)) (ν.trim (hF j)))
      atTop (𝓝 (@measureLatticeKLDiv Ω m₀ μ ν))) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    ∃ ρ : Ω → ℝ, Measurable ρ ∧ (∀ ω, 0 ≤ ρ ω) ∧
      (∀ᵐ ω ∂ν, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (ρ ω))) ∧
      μ = ν.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω)) ∧
      ∀ᵐ ω ∂ν, ρ ω = (μ.rnDeriv ν ω).toReal := by
  intro Y
  obtain ⟨E, hE_F0, hE_disj, hE_union, hνE, hμE⟩ := exists_disjoint_exhaustion_of_trim (hF 0) hfin
  have hE_Fj : ∀ j k, MeasurableSet[F j] (E k) := fun j k ↦ hF_mono (Nat.zero_le j) _ (hE_F0 k)
  have hE_m₀ : ∀ k, @MeasurableSet Ω m₀ (E k) := fun k ↦ hF 0 _ (hE_F0 k)
  have _ : @SigmaFinite Ω m₀ ν :=
    ⟨⟨⟨E, fun _ ↦ trivial, fun k ↦ lt_top_iff_ne_top.mpr (hνE k), hE_union⟩⟩⟩
  have _ : @SigmaFinite Ω m₀ μ :=
    ⟨⟨⟨E, fun _ ↦ trivial, fun k ↦ lt_top_iff_ne_top.mpr (hμE k), hE_union⟩⟩⟩
  have hac : μ ≪ ν := absolutelyContinuous_of_measureLatticeKLDiv_ne_top hfin
  let ρ : Ω → ℝ := fun ω ↦ (μ.rnDeriv ν ω).toReal
  have hμ_wd : μ = ν.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω)) := by
    rw [← Measure.withDensity_rnDeriv_eq μ ν hac]
    exact withDensity_congr_ae
      ((Measure.rnDeriv_ne_top μ ν).mono fun _ hω ↦ (ENNReal.ofReal_toReal hω).symm)
  let a : ℕ → ℕ → ℝ≥0∞ := fun j k ↦
    @klDiv Ω (F j) ((μ.restrict (E k)).trim (hF j)) ((ν.restrict (E k)).trim (hF j))
  let b : ℕ → ℝ≥0∞ := fun k ↦ klDiv (μ.restrict (E k)) (ν.restrict (E k))
  have hfin_μ : ∀ k, @IsFiniteMeasure Ω m₀ (μ.restrict (E k)) := fun k ↦
    isFiniteMeasure_restrict_of_ne_top μ (hμE k)
  have hfin_ν : ∀ k, @IsFiniteMeasure Ω m₀ (ν.restrict (E k)) := fun k ↦
    isFiniteMeasure_restrict_of_ne_top ν (hνE k)
  have hb_eq : @measureLatticeKLDiv Ω m₀ μ ν = ∑' k, b k := by
    rw [@measureLatticeKLDiv_eq_tsum_restrict Ω m₀ μ ν E hE_m₀ hE_disj hE_union]
    exact tsum_congr fun k ↦ by
      have _ := hfin_μ k; have _ := hfin_ν k
      exact @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω m₀ _ _ _ _
  have ha_eq : ∀ j, @measureLatticeKLDiv Ω (F j) (μ.trim (hF j)) (ν.trim (hF j)) =
      ∑' k, a j k := fun j ↦ by
    rw [@measureLatticeKLDiv_eq_tsum_restrict Ω (F j) (μ.trim (hF j)) (ν.trim (hF j))
      E (hE_Fj j) hE_disj hE_union]
    exact tsum_congr fun k ↦ by
      have _ := hfin_μ k; have _ := hfin_ν k
      have _ : @IsFiniteMeasure Ω (F j) ((μ.restrict (E k)).trim (hF j)) := isFiniteMeasure_trim _
      have _ : @IsFiniteMeasure Ω (F j) ((ν.restrict (E k)).trim (hF j)) := isFiniteMeasure_trim _
      dsimp [a]
      rw [← trim_restrict_eq_restrict_trim (hF j) μ (hE_Fj j k),
        ← trim_restrict_eq_restrict_trim (hF j) ν (hE_Fj j k)]
      exact @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω (F j) _ _ _ _
  have hle_ab : ∀ j k, a j k ≤ b k := fun j k ↦ by
    have _ := hfin_μ k; have _ := hfin_ν k
    simpa only [trim_eq_self] using
      klDiv_trim_mono (hF j) le_rfl (μ.restrict (E k)) (ν.restrict (E k))
  have ht_sum : Tendsto (fun j ↦ ∑' k, a j k) atTop (𝓝 (∑' k, b k)) :=
    hb_eq ▸ htendsto.congr fun j ↦ ha_eq j
  have hae_k : ∀ k, ∀ᵐ ω ∂(ν.restrict (E k)), Tendsto (fun n ↦ Y n ω) atTop (𝓝 (ρ ω)) := fun k ↦ by
    have _ := hfin_μ k; have _ := hfin_ν k
    obtain ⟨ρk, _, _, _, hae_conv_k, _, _, hae_rn_k⟩ :=
      ae_tendsto_trimDensity_of_tendsto_klDiv_finite
      (ne_top_of_le_ne_top (hb_eq ▸ hfin) (le_tsum b k)) F hF_mono hF
      (tendsto_component_of_tsum_le hle_ab (hb_eq ▸ hfin) ht_sum k)
    have hae_all : ∀ᵐ ω ∂(ν.restrict (E k)),
        ∀ n, trimDensity (hF n) (μ.restrict (E k)) (ν.restrict (E k)) ω = Y n ω :=
      ae_all_iff.mpr fun n ↦ by
        have _ : @SigmaFinite Ω (F n) (ν.trim (hF n)) :=
          sigmaFinite_trim_of_le (hF_mono (Nat.zero_le n)) (hF n) ν
        have _ : @SigmaFinite Ω (F n) (μ.trim (hF n)) := ⟨⟨⟨E, fun _ ↦ trivial, fun r ↦ by
          rw [trim_measurableSet_eq (hF n) (hE_Fj n r)]; exact lt_top_iff_ne_top.mpr (hμE r),
          hE_union⟩⟩⟩
        exact trimDensity_restrict_ae_eq (hF n) μ ν hac (hE_Fj n k) (hμE k) (hνE k)
    filter_upwards [hae_conv_k, hae_all, hae_rn_k, rnDeriv_restrict_ae_eq hac (hE_m₀ k)]
      with ω hconv hall hρk hrn
    have hρ_eq : ρk ω = ρ ω := hρk.trans (congrArg ENNReal.toReal hrn)
    rw [← hρ_eq]; exact hconv.congr hall
  have hae_all : ∀ᵐ ω ∂ν, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (ρ ω)) := by
    let N : Set Ω := {ω | ¬ Tendsto (fun n ↦ Y n ω) atTop (𝓝 (ρ ω))}
    have hN_eq : N = ⋃ k, N ∩ E k := by rw [← Set.inter_iUnion, hE_union, Set.inter_univ]
    change ν N = 0; rw [hN_eq]
    exact measure_iUnion_null fun k ↦ by
      rw [← @Measure.restrict_apply' Ω m₀ ν (E k) N (hE_m₀ k)]; exact hae_k k
  exact ⟨ρ, (@Measure.measurable_rnDeriv Ω m₀ μ ν).ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg,
    hae_all, hμ_wd, Eventually.of_forall fun _ ↦ rfl⟩

private lemma sublattice_sup_mem {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K] (hbot : ⊥ ∈ K) :
    let _ := Fintype.ofFinite K
    Finset.univ.sup (fun x : K ↦ x.1) ∈ K := by
  classical
  let _ := Fintype.ofFinite K
  suffices h : ∀ s : Finset K, s.sup (fun x : K ↦ x.1) ∈ K from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => exact hbot
  | @insert a s _ ih => rw [Finset.sup_insert]; exact K.supClosed a.2 ih

private noncomputable abbrev finSublatticeSupSet {Ω : Type*} [MeasurableSpace Ω]
    (K : Sublattice {s : Set Ω // MeasurableSet s}) [Finite K] : Set Ω :=
  let _ := Fintype.ofFinite K; (Finset.univ.sup fun x : K ↦ x.1).1

private lemma finSublattice_exhaustion_props {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    (K : ℕ → Sublattice {s : Set Ω // MeasurableSet s})
    (hK : ∀ n, Finite (K n) ∧ ⊥ ∈ K n ∧ (∀ x ∈ K n, μ x.1 ≠ ⊤) ∧ (∀ x ∈ K n, ν x.1 ≠ ⊤))
    (hK_mono : Monotone K) :
    let S : ℕ → Set Ω := fun n ↦ let _ := (hK n).1; finSublatticeSupSet (K n)
    let m_K : ℕ → MeasurableSpace Ω := fun n ↦
      MeasurableSpace.generateFrom (Set.range fun x : K n ↦ (x.1 : Set Ω))
    (∀ n, MeasurableSet (S n)) ∧ Monotone S ∧ (∀ n, μ (S n) ≠ ⊤) ∧ (∀ n, ν (S n) ≠ ⊤) ∧
      (∀ {a b}, a ≤ b → MeasurableSet[m_K b] (S a)) := by
  intro S m_K
  have hS_mem : ∀ n, let _ := (hK n).1; let _ := Fintype.ofFinite (K n)
      Finset.univ.sup (fun x : K n ↦ x.1) ∈ K n := fun n ↦ by
    have _ := (hK n).1; exact sublattice_sup_mem (K n) (hK n).2.1
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦ by
    have _ := (hK n).1; let _ := Fintype.ofFinite (K n); exact (Finset.univ.sup fun x : K n ↦ x.1).2
  refine ⟨hS_meas, fun a b hab ↦ ?_, fun n ↦ (hK n).2.2.1 _ (hS_mem n),
    fun n ↦ (hK n).2.2.2 _ (hS_mem n), fun {a b} hab ↦ ?_⟩
  · have _ := (hK a).1; have _ := (hK b).1
    let _ := Fintype.ofFinite (K a); let _ := Fintype.ofFinite (K b)
    exact Finset.sup_le (α := {s : Set Ω // MeasurableSet s}) fun x _ ↦
      Finset.le_sup (f := fun y : K b ↦ y.1) (Finset.mem_univ ⟨x.1, hK_mono hab x.2⟩)
  · exact MeasurableSpace.measurableSet_generateFrom
      ⟨⟨⟨S a, hS_meas a⟩, hK_mono hab (hS_mem a)⟩, rfl⟩

private lemma sigmaFinite_restrict_iUnion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : ℕ → Set Ω} (hS_meas : ∀ n, MeasurableSet (S n)) (hS_μ : ∀ n, μ (S n) ≠ ⊤) :
    SigmaFinite (μ.restrict (⋃ n, S n)) := by
  classical
  let B₀ := ⋃ n, S n; have hB₀ := MeasurableSet.iUnion hS_meas
  refine ⟨⟨⟨fun n ↦ B₀ᶜ ∪ S n, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [Measure.restrict_apply (hB₀.compl.union (hS_meas n)), Set.union_inter_distrib_right,
      Set.compl_inter_self, Set.empty_union, Set.inter_eq_left.mpr (Set.subset_iUnion S n)]
    exact lt_top_iff_ne_top.mpr (hS_μ n)
  · ext ω; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    exact if h : ω ∈ B₀ then ⟨(Set.mem_iUnion.mp h).choose,
      Or.inr (Set.mem_iUnion.mp h).choose_spec⟩ else ⟨0, Or.inl h⟩

private lemma tendsto_klDiv_trim_restrict_of_finSublattice {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} (hfin : measureLatticeKLDiv μ ν ≠ ⊤)
    (K : ℕ → Sublattice {s : Set Ω // MeasurableSet s})
    (hK : ∀ n, Finite (K n) ∧ ⊥ ∈ K n ∧ (∀ x ∈ K n, μ x.1 ≠ ⊤) ∧ (∀ x ∈ K n, ν x.1 ≠ ⊤))
    (hK_mono : Monotone K)
    (htend : Tendsto (fun n ↦
      let _ : Finite (K n) := (hK n).1
      let _ : OrderBot (K n) := { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1))
      atTop (𝓝 (measureLatticeKLDiv μ ν)))
    (m : ℕ) :
    let S : ℕ → Set Ω := fun n ↦ let _ := (hK n).1; finSublatticeSupSet (K n)
    let m_K : ℕ → MeasurableSpace Ω := fun n ↦
      MeasurableSpace.generateFrom (Set.range fun x : K n ↦ (x.1 : Set Ω))
    let hm_K : ∀ n, m_K n ≤ ‹_› := fun _ ↦
      MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
    Tendsto (fun n ↦ klDiv ((μ.restrict (S m)).trim (hm_K n)) ((ν.restrict (S m)).trim (hm_K n)))
      atTop (𝓝 (klDiv (μ.restrict (S m)) (ν.restrict (S m)))) := by
  intro S m_K hm_K
  obtain ⟨hS_meas, hS_mono, hS_μ, hS_ν, hSm_mKn⟩ := finSublattice_exhaustion_props K hK hK_mono
  let μm := μ.restrict (S m); let νm := ν.restrict (S m)
  have _ := isFiniteMeasure_restrict_of_ne_top μ (hS_μ m)
  have _ := isFiniteMeasure_restrict_of_ne_top ν (hS_ν m)
  have hfin_m : klDiv μm νm ≠ ⊤ := ne_top_of_le_ne_top hfin
    (klDiv_restrict_le_measureLatticeKLDiv μ ν (hS_meas m) (hS_μ m) (hS_ν m))
  have hsub_le : ∀ n ≥ m, 0 ≤ (klDiv μm νm).toReal -
        (klDiv (μm.trim (hm_K n)) (νm.trim (hm_K n))).toReal ∧
      (klDiv μm νm).toReal - (klDiv (μm.trim (hm_K n)) (νm.trim (hm_K n))).toReal ≤
        (measureLatticeKLDiv μ ν).toReal - (let _ : Finite (K n) := (hK n).1
          let _ : OrderBot (K n) := { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
          finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1)).toReal := by
    intro n hmn; have _ : Finite (K n) := (hK n).1
    let μn' := μ.restrict (S n); let νn' := ν.restrict (S n); let D := S n \ S m
    have hD_meas : MeasurableSet D := (hS_meas n).diff (hS_meas m)
    have hμD : μ D ≠ ⊤ := ne_top_of_le_ne_top (hS_μ n) (measure_mono Set.sdiff_subset)
    have hνD : ν D ≠ ⊤ := ne_top_of_le_ne_top (hS_ν n) (measure_mono Set.sdiff_subset)
    have _ := isFiniteMeasure_restrict_of_ne_top μ (hS_μ n)
    have _ := isFiniteMeasure_restrict_of_ne_top ν (hS_ν n)
    have _ := isFiniteMeasure_restrict_of_ne_top μ hμD
    have _ := isFiniteMeasure_restrict_of_ne_top ν hνD
    have hfin_D := ne_top_of_le_ne_top hfin
      (klDiv_restrict_le_measureLatticeKLDiv μ ν hD_meas hμD hνD)
    have hun : S m ∪ D = S n := Set.union_sdiff_cancel (hS_mono hmn)
    have hsplit0 : klDiv μn' νn' = klDiv μm νm + klDiv (μ.restrict D) (ν.restrict D) := by
      dsimp only [μn', νn']; rw [← hun]
      exact klDiv_restrict_union_disjoint μ ν (hS_meas m) hD_meas disjoint_sdiff_self_right
        (hS_μ m) (hS_ν m) hμD hνD
    have hSm_n := hSm_mKn hmn; have hSn_n := hSm_mKn (a := n) le_rfl
    have hD_n : MeasurableSet[m_K n] D := hSn_n.diff hSm_n
    have hsplit_tr : (let _ : OrderBot (K n) :=
          { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
        finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1)) =
        klDiv (μm.trim (hm_K n)) (νm.trim (hm_K n)) +
          klDiv ((μ.restrict D).trim (hm_K n)) ((ν.restrict D).trim (hm_K n)) := by
      dsimp only
      refine (finDistribLatticeKLDiv_sublattice_eq_klDiv μ ν (K n) (hK n).2.1
        (hK n).2.2.1 (hK n).2.2.2).trans ?_
      have hres : ∀ {T : Set Ω} (_ : MeasurableSet[m_K n] T) (_ : T ⊆ S n) (ρ : Measure Ω),
          ((ρ.restrict (S n)).trim (hm_K n)).restrict T = (ρ.restrict T).trim (hm_K n) :=
        fun hT hTS ρ ↦ by
          rw [← trim_restrict_eq_restrict_trim (hm_K n) (ρ.restrict (S n)) hT,
            Measure.restrict_restrict_of_subset hTS]
      have hres_n : ∀ (ρ : Measure Ω),
          ((ρ.restrict (S n)).trim (hm_K n)).restrict (S m ∪ D) =
            (ρ.restrict (S n)).trim (hm_K n) := fun ρ ↦ by rw [hun]; exact hres hSn_n le_rfl ρ
      have htr_ne : ∀ {T : Set Ω} (_ : MeasurableSet[m_K n] T) (ρ : Measure Ω)
          [IsFiniteMeasure (ρ.restrict (S n))], ((ρ.restrict (S n)).trim (hm_K n)) T ≠ ⊤ :=
        fun hT _ _ ↦ by rw [trim_measurableSet_eq (hm_K n) hT]; exact measure_ne_top _ _
      change klDiv (μn'.trim (hm_K n)) (νn'.trim (hm_K n)) = _
      rw [← hres_n μ, ← hres_n ν, ← hres hSm_n (hS_mono hmn) μ, ← hres hSm_n (hS_mono hmn) ν,
        ← hres hD_n Set.sdiff_subset μ, ← hres hD_n Set.sdiff_subset ν]
      exact @klDiv_restrict_union_disjoint Ω (m_K n) (μn'.trim (hm_K n)) (νn'.trim (hm_K n))
        (S m) D hSm_n hD_n disjoint_sdiff_self_right
        (htr_ne hSm_n μ) (htr_ne hSm_n ν) (htr_ne hD_n μ) (htr_ne hD_n ν)
    have hm_le : klDiv (μm.trim (hm_K n)) (νm.trim (hm_K n)) ≤ klDiv μm νm := by
      simpa only [trim_eq_self] using klDiv_trim_mono (hm_K n) le_rfl μm νm
    have hD_le : klDiv ((μ.restrict D).trim (hm_K n)) ((ν.restrict D).trim (hm_K n)) ≤
        klDiv (μ.restrict D) (ν.restrict D) := by
      simpa only [trim_eq_self] using
        klDiv_trim_mono (hm_K n) le_rfl (μ.restrict D) (ν.restrict D)
    have h0R := congrArg ENNReal.toReal hsplit0; have htrR := congrArg ENNReal.toReal hsplit_tr
    rw [ENNReal.toReal_add hfin_m hfin_D] at h0R
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfin_m hm_le)
      (ne_top_of_le_ne_top hfin_D hD_le)] at htrR
    have hle1 := ENNReal.toReal_mono hfin_m hm_le; have hle2 := ENNReal.toReal_mono hfin_D hD_le
    have hle3 : (klDiv μn' νn').toReal ≤ (measureLatticeKLDiv μ ν).toReal :=
      ENNReal.toReal_mono hfin
      (klDiv_restrict_le_measureLatticeKLDiv μ ν (hS_meas n) (hS_μ n) (hS_ν n))
    exact ⟨sub_nonneg.mpr hle1, by linarith⟩
  have hsub_0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using (tendsto_const_nhds (x := (measureLatticeKLDiv μ ν).toReal)).sub
        ((ENNReal.continuousAt_toReal hfin).tendsto.comp htend))
    ((eventually_ge_atTop m).mono fun n hn ↦ (hsub_le n hn).1)
    ((eventually_ge_atTop m).mono fun n hn ↦ (hsub_le n hn).2)
  have ht_ofReal := ENNReal.tendsto_ofReal (show Tendsto (fun n ↦
      (klDiv (μm.trim (hm_K n)) (νm.trim (hm_K n))).toReal) atTop (𝓝 (klDiv μm νm).toReal) by
    simpa using (tendsto_const_nhds (x := (klDiv μm νm).toReal)).sub hsub_0)
  rw [ENNReal.ofReal_toReal hfin_m] at ht_ofReal
  exact ht_ofReal.congr fun n ↦ ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfin_m (by
    simpa only [trim_eq_self] using klDiv_trim_mono (hm_K n) le_rfl μm νm))

/-- **Pointwise almost sure convergence of sublattice densities for arbitrary measures
(Corollary 20, `RadonArXiv.tex` lines 710–761)**: for completely arbitrary measures $\mu, \nu$
with $D(\mu \Vert \nu) < \infty$ and a monotone sequence of finite sublattices $K_n$ containing
$\emptyset$ on which $\mu, \nu$ are finite with $D(\mu|_{K_n} \Vert \nu|_{K_n}) \to D(\mu \Vert
\nu)$,
`sublatticeDensity μ ν (K n)` converges $\nu$-almost everywhere to a nonnegative measurable
density $\rho$ satisfying $\mu =
  \nu.\mathrm{withDensity}(\omega \mapsto \mathrm{ofReal}(\rho(\omega)))$. -/
theorem ae_tendsto_sublatticeDensity_of_tendsto_klDiv {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    (K : ℕ → Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    (hK : ∀ n, Finite (K n) ∧ ⊥ ∈ K n ∧ (∀ x ∈ K n, μ x.1 ≠ ⊤) ∧ (∀ x ∈ K n, ν x.1 ≠ ⊤))
    (hK_mono : Monotone K)
    (htend : Tendsto (fun n ↦
      let _ : Finite (K n) := (hK n).1
      let _ : OrderBot (K n) := { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1))
      atTop (𝓝 (@measureLatticeKLDiv Ω m₀ μ ν))) :
    ∃ ρ : Ω → ℝ, Measurable ρ ∧ (∀ ω, 0 ≤ ρ ω) ∧
      (∀ᵐ ω ∂ν, Tendsto (fun n ↦
        let _ : Finite (K n) := (hK n).1
        sublatticeDensity μ ν (K n) ω) atTop (𝓝 (ρ ω))) ∧
      μ = ν.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω)) := by
  classical
  let _ : MeasurableSpace Ω := m₀
  let S : ℕ → Set Ω := fun n ↦ let _ := (hK n).1; finSublatticeSupSet (K n)
  let m_K : ℕ → MeasurableSpace Ω := fun n ↦
    MeasurableSpace.generateFrom (Set.range fun x : K n ↦ (x.1 : Set Ω))
  obtain ⟨hS_meas, hS_mono, hS_μ, hS_ν, hSm_mKn⟩ := finSublattice_exhaustion_props K hK hK_mono
  have hm_K : ∀ n, m_K n ≤ m₀ := fun _ ↦ MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  have hm_K_mono : Monotone m_K := fun _ _ hab ↦ MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦
    hx ▸ MeasurableSpace.measurableSet_generateFrom ⟨⟨x.1, hK_mono hab x.2⟩, rfl⟩
  let B₀ : Set Ω := ⋃ n, S n
  have hB₀_meas : MeasurableSet B₀ := MeasurableSet.iUnion hS_meas
  have h_le_B0 : measureLatticeKLDiv μ ν ≤ measureLatticeKLDiv (μ.restrict B₀) (ν.restrict B₀) := by
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have _ : Finite (K n) := (hK n).1
    have _ := isFiniteMeasure_restrict_of_ne_top μ (hS_μ n)
    have _ := isFiniteMeasure_restrict_of_ne_top ν (hS_ν n)
    rw [finDistribLatticeKLDiv_sublattice_eq_klDiv μ ν (K n) (hK n).2.1 (hK n).2.2.1
      (hK n).2.2.2]
    have htr := klDiv_trim_mono (hm_K n) le_rfl (μ.restrict (S n)) (ν.restrict (S n))
    simp only [trim_eq_self] at htr
    refine htr.trans ?_
    rw [← measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure (μ.restrict (S n)) (ν.restrict (S n)),
      ← Measure.restrict_restrict_of_subset (Set.subset_iUnion S n) (μ := μ),
      ← Measure.restrict_restrict_of_subset (Set.subset_iUnion S n) (μ := ν)]
    exact measureLatticeKLDiv_restrict_le (μ.restrict B₀) (ν.restrict B₀) (hS_meas n)
  have hB0c_eq : μ.restrict B₀ᶜ = ν.restrict B₀ᶜ := by
    have hsplit := measureLatticeKLDiv_restrict_add_compl μ ν hB₀_meas
    have hB0_ne_top := ne_top_of_le_ne_top hfin (measureLatticeKLDiv_restrict_le μ ν hB₀_meas)
    refine measureLatticeKLDiv_eq_zero_iff.mp (by_contra fun hne ↦ ?_)
    exact (lt_of_lt_of_le (ENNReal.lt_add_right hB0_ne_top hne) (hsplit ▸ h_le_B0)).false
  let μB := μ.restrict B₀; let νB := ν.restrict B₀
  have _ : SigmaFinite μB := sigmaFinite_restrict_iUnion μ hS_meas hS_μ
  have _ : SigmaFinite νB := sigmaFinite_restrict_iUnion ν hS_meas hS_ν
  have hac : μ ≪ ν := absolutelyContinuous_of_measureLatticeKLDiv_ne_top hfin
  have hac_B : μB ≪ νB := hac.restrict B₀
  let ρ : Ω → ℝ := fun ω ↦ if ω ∈ B₀ then (μB.rnDeriv νB ω).toReal else 1
  have hμ_wd : μ = ν.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω)) := by
    let θ := ν.withDensity fun ω ↦ ENNReal.ofReal (ρ ω)
    have hθ_B : θ.restrict B₀ = μB := by
      have hae : (fun ω ↦ ENNReal.ofReal (ρ ω)) =ᵐ[νB] μB.rnDeriv νB := by
        filter_upwards [ae_restrict_mem hB₀_meas, Measure.rnDeriv_ne_top μB νB] with ω hω hne
        simp only [ρ, ite_eq_left_iff.mpr fun h ↦ absurd hω h, ENNReal.ofReal_toReal hne]
      rw [restrict_withDensity hB₀_meas, withDensity_congr_ae hae,
        Measure.withDensity_rnDeriv_eq μB νB hac_B]
    have hθ_Bc : θ.restrict B₀ᶜ = μ.restrict B₀ᶜ := by
      have hae : (fun ω ↦ ENNReal.ofReal (ρ ω)) =ᵐ[ν.restrict B₀ᶜ] 1 := by
        filter_upwards [ae_restrict_mem hB₀_meas.compl] with ω (hnot : ω ∉ B₀)
        dsimp only [ρ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ENNReal.ofReal_one]; rfl
      rw [restrict_withDensity hB₀_meas.compl, withDensity_congr_ae hae, withDensity_one, hB0c_eq]
    change μ = θ
    rw [← Measure.restrict_add_restrict_compl hB₀_meas (μ := μ),
      ← Measure.restrict_add_restrict_compl hB₀_meas (μ := θ), hθ_B, hθ_Bc]
  have hae_m : ∀ m, ∀ᵐ ω ∂(ν.restrict (S m)), Tendsto (fun n ↦
      let _ : Finite (K n) := (hK n).1
      sublatticeDensity μ ν (K n) ω) atTop (𝓝 (ρ ω)) := fun m ↦ by
    let μm := μ.restrict (S m); let νm := ν.restrict (S m)
    have _ := isFiniteMeasure_restrict_of_ne_top μ (hS_μ m)
    have _ := isFiniteMeasure_restrict_of_ne_top ν (hS_ν m)
    obtain ⟨ρm, _, _, _, hae_conv_m, _, _, hae_rn_m⟩ :=
      ae_tendsto_trimDensity_of_tendsto_klDiv_finite (ne_top_of_le_ne_top hfin
        (klDiv_restrict_le_measureLatticeKLDiv μ ν (hS_meas m) (hS_μ m) (hS_ν m))) m_K
        hm_K_mono hm_K (tendsto_klDiv_trim_restrict_of_finSublattice hfin K hK hK_mono htend m)
    have hae_n : ∀ p : {n : ℕ // m ≤ n}, trimDensity (hm_K p.1) μm νm =ᵐ[νm] fun ω ↦
        let _ : Finite (K p.1) := (hK p.1).1; sublatticeDensity μ ν (K p.1) ω := fun p ↦ by
      have _ : Finite (K p.1) := (hK p.1).1
      have _ := isFiniteMeasure_restrict_of_ne_top μ (hS_μ p.1)
      have _ := isFiniteMeasure_restrict_of_ne_top ν (hS_ν p.1)
      have htrim := trimDensity_restrict_ae_eq (hm_K p.1) (μ.restrict (S p.1))
        (ν.restrict (S p.1)) (hac.restrict (S p.1)) (hSm_mKn p.2)
        (measure_ne_top _ _) (measure_ne_top _ _)
      rw [Measure.restrict_restrict_of_subset (hS_mono p.2),
        Measure.restrict_restrict_of_subset (hS_mono p.2)] at htrim
      filter_upwards [htrim, ae_restrict_mem (hS_meas m)] with ω hω hωm
      rw [hω]; exact (sublatticeDensity_of_mem μ ν (K p.1) (hS_mono p.2 hωm)).symm
    have hae_match : ∀ᵐ ω ∂νm, ∀ n ≥ m, trimDensity (hm_K n) μm νm ω =
        let _ : Finite (K n) := (hK n).1
        sublatticeDensity μ ν (K n) ω :=
      (ae_all_iff.mpr hae_n).mono fun ω hω n hn ↦ hω ⟨n, hn⟩
    have hae_rnB : μm.rnDeriv νm =ᵐ[νm] μB.rnDeriv νB := by
      have h := rnDeriv_restrict_ae_eq (μ := μB) (ν := νB) hac_B (hS_meas m)
      rwa [Measure.restrict_restrict_of_subset (Set.subset_iUnion S m),
        Measure.restrict_restrict_of_subset (Set.subset_iUnion S m)] at h
    filter_upwards [hae_conv_m, hae_match, hae_rn_m, hae_rnB, ae_restrict_mem (hS_meas m)]
      with ω hconv hmatch hρm hrnB hωm
    have hρ_eq : ρm ω = ρ ω := by
      dsimp only [ρ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Set.subset_iUnion S m hωm) h,
        hρm, congrArg ENNReal.toReal hrnB]
    rw [← hρ_eq]; exact hconv.congr' ((eventually_ge_atTop m).mono fun n hn ↦ hmatch n hn)
  have hae_all : ∀ᵐ ω ∂ν, Tendsto (fun n ↦
      let _ : Finite (K n) := (hK n).1
      sublatticeDensity μ ν (K n) ω) atTop (𝓝 (ρ ω)) := by
    let N : Set Ω := {ω | ¬ Tendsto (fun n ↦
      let _ : Finite (K n) := (hK n).1
      sublatticeDensity μ ν (K n) ω) atTop (𝓝 (ρ ω))}
    have hN_sub : N ⊆ B₀ := fun ω hω ↦ by
      by_contra hnot; apply hω
      have hconst : ∀ n, (let _ : Finite (K n) := (hK n).1
          sublatticeDensity μ ν (K n) ω) = 1 := fun n ↦ by
        have _ := (hK n).1
        exact sublatticeDensity_of_not_mem μ ν (K n) fun hmem ↦ hnot (Set.subset_iUnion S n hmem)
      have hρ1 : ρ ω = 1 := by dsimp only [ρ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      simp only [hconst, hρ1]; exact tendsto_const_nhds
    have hN_eq : N = ⋃ m, N ∩ S m := by
      rw [← Set.inter_iUnion]; exact (Set.inter_eq_left.mpr hN_sub).symm
    change ν N = 0; rw [hN_eq]
    exact measure_iUnion_null fun m ↦ by
      rw [← Measure.restrict_apply' (hS_meas m)]; exact hae_m m
  exact ⟨ρ, (Measure.measurable_rnDeriv μB νB).ennreal_toReal.ite hB₀_meas measurable_const,
    fun ω ↦ by dsimp [ρ]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact zero_le_one],
    hae_all, hμ_wd⟩

/-- **Radon–Nikodym theorem for measures of finite lattice divergence (Corollary 20,
`RadonArXiv.tex` lines 710–727, strictly generalizing the $s$-finite assumption)**: whenever
$\mu$ and $\nu$ are arbitrary measures with $D(\mu \Vert \nu) < \infty$, there exist a monotone
sequence of finite sublattices `(K n)` with `finDistribLatticeKLDiv → measureLatticeKLDiv μ ν`
and a nonnegative measurable density `ρ : Ω → ℝ` such that `sublatticeDensity μ ν (K n) → ρ`
$\nu$-almost everywhere and `μ = ν.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω))`. -/
theorem exists_radonNikodym_of_measureLatticeKLDiv_ne_top {Ω : Type*}
    [MeasurableSpace Ω] {μ ν : Measure Ω}
    (hfin : measureLatticeKLDiv μ ν ≠ ⊤) :
    ∃ (K : ℕ → Sublattice {s : Set Ω // MeasurableSet s})
      (hK : ∀ n, Finite (K n) ∧ ⊥ ∈ K n ∧ (∀ x ∈ K n, μ x.1 ≠ ⊤) ∧ (∀ x ∈ K n, ν x.1 ≠ ⊤))
      (ρ : Ω → ℝ),
      Monotone K ∧
      Tendsto (fun n ↦
        let _ : Finite (K n) := (hK n).1
        let _ : OrderBot (K n) :=
          { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
        finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1))
        atTop (𝓝 (measureLatticeKLDiv μ ν)) ∧
      Measurable ρ ∧ (∀ ω, 0 ≤ ρ ω) ∧
      (∀ᵐ ω ∂ν, Tendsto (fun n ↦
        let _ : Finite (K n) := (hK n).1
        sublatticeDensity μ ν (K n) ω) atTop (𝓝 (ρ ω))) ∧
      μ = ν.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω)) := by
  obtain ⟨K, hK, hK_mono, htend⟩ :=
    exists_monotone_finSublattice_seq_of_measureLatticeKLDiv_ne_top hfin
  obtain ⟨ρ, hρ_meas, hρ_nn, hae, hμ_eq⟩ :=
    ae_tendsto_sublatticeDensity_of_tendsto_klDiv hfin K hK hK_mono htend
  exact ⟨K, hK, ρ, hK_mono, htend, hρ_meas, hρ_nn, hae, hμ_eq⟩

end RadonNikodymPointwise

end Papers.arxiv_2601_09308
