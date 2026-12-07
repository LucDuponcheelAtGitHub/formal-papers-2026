module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Papers.arxiv_2609_39144.JointContraction
public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.MarkovChain

/-!
# Construction and Uniqueness of the Invariant Measure (`arxiv-2609.39144`)

Formalization of Appendix E.2 (`app:joint-proof`, `main.tex` L1190--1244),
`\eqref{eq:absorbing-main}` (`L1196`), `\eqref{eq:stationary-support-main}` (`L1213`), and
unscaled `Π_α` (`L147`, `L182`, `L1272`) for Junghoon Seo, *Sharp Stationary Gaussian
Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- **Two-sided chain (`L1192`)**: `twoSidedChainFamily`,
  `isProjectiveMeasureFamily_twoSidedChainFamily`, `twoSidedChainLaw`,
  `twoSidedChainLaw_map_shift`, `twoSidedChainLaw_map_eval`, `twoSidedChainLaw_map_forwardRay`,
  `twoSidedChainLaw_map_prefix_succ`.
- **Pullback construction of `ϖ_α` (`L1193--1218`)**: `pullbackApprox`, `norm_pullbackApprox_le`,
  `norm_pullbackApprox_sub_le`, `pullbackLimit`, `tendsto_pullbackApprox`,
  `measurable_pullbackLimit`, `norm_pullbackLimit_le`, `pullbackLimit_shift`,
  `pullbackJointLaw`, `ae_norm_le_pullbackJointLaw`, `invariant_pullbackJointLaw`.
- **Support and uniqueness (`L1219--1244`)**: `ae_norm_le_of_invariant`,
  `hasFiniteFirstYMoment_of_invariant`, `eq_pi_of_invariant`, `map_snd_eq_of_invariant`,
  `eq_pullbackJointLaw_of_invariant`, `existsUnique_invariant_jointSgdKernel`.
- **Unscaled invariant law `Π_α` (`L147`, `L1272`)**: `unscaleMap`, `unscaledInvariantLaw`,
  `isProbabilityMeasure_unscaledInvariantLaw`, `map_snd_unscaledInvariantLaw`,
  `invariant_unscaledInvariantLaw`, `eq_unscaledInvariantLaw_of_invariant`,
  `existsUnique_invariant_unscaledSgdKernel`.

## Formalization Notes: None. All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Gradient NNReal Topology

namespace Papers.arxiv_2609_39144

private lemma subsingleton_measure_eq {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ (Subsingleton.elim y x) ▸ hx
    simp [hs]

private lemma one_sub_mul_nonneg_of_obj {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hαL : α ≤ L⁻¹) : 0 ≤ 1 - m * α := by
  have hL_pos : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  have hmα1 : m * α ≤ 1 := calc
    m * α ≤ m * L⁻¹ := mul_le_mul_of_nonneg_left hαL hf.hm.le
    _ ≤ L * L⁻¹ := mul_le_mul_of_nonneg_right hf.hmL (inv_nonneg.mpr hL_pos.le)
    _ = 1 := mul_inv_cancel₀ hL_pos.ne'
  linarith

/-! ### 1. Two-Sided Stationary Markov Chain via Kolmogorov's Extension Theorem -/

section TwoSidedChain

/-- Projective family of finite-dimensional marginals on `ℤ` induced by shifting the
one-sided stationary Markov chain law `markovChainLaw π P` to start at `J.min'`. -/
def twoSidedChainFamily {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) :
    ∀ J : Finset ℤ, Measure (J → Z) :=
  fun J ↦
    if hJ : J.Nonempty then
      (TauCeti.Probability.markovChainLaw π P).map
        (fun (ω : ℕ → Z) (j : J) ↦ ω (j.1 - J.min' hJ).toNat)
    else
      Measure.dirac (fun j : J ↦
        (Finset.notMem_empty j.1 (Finset.not_nonempty_iff_eq_empty.mp hJ ▸ j.2)).elim)

/-- Unfolding formula for `twoSidedChainFamily`. -/
theorem twoSidedChainFamily_def {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) :
    twoSidedChainFamily P π = fun J ↦
      if hJ : J.Nonempty then
        (TauCeti.Probability.markovChainLaw π P).map
          (fun (ω : ℕ → Z) (j : J) ↦ ω (j.1 - J.min' hJ).toNat)
      else
        Measure.dirac (fun j : J ↦
          (Finset.notMem_empty j.1 (Finset.not_nonempty_iff_eq_empty.mp hJ ▸ j.2)).elim) := by
  rfl

/-- Evaluation of `twoSidedChainFamily P π J` on a nonempty finite index set `J : Finset ℤ`. -/
@[simp]
theorem twoSidedChainFamily_of_nonempty {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) {J : Finset ℤ} (hJ : J.Nonempty) :
    twoSidedChainFamily P π J =
      (TauCeti.Probability.markovChainLaw π P).map
        (fun (ω : ℕ → Z) (j : J) ↦ ω (j.1 - J.min' hJ).toNat) := by
  simp only [twoSidedChainFamily_def, hJ, ↓reduceDIte]

/-- Evaluation of `twoSidedChainFamily P π J` when `¬ J.Nonempty`. -/
@[simp]
theorem twoSidedChainFamily_of_not_nonempty {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) {J : Finset ℤ} (hJ : ¬ J.Nonempty) :
    twoSidedChainFamily P π J =
      Measure.dirac (fun j : J ↦
        (Finset.notMem_empty j.1 (Finset.not_nonempty_iff_eq_empty.mp hJ ▸ j.2)).elim) := by
  simp only [twoSidedChainFamily_def, hJ, ↓reduceDIte]

/-- Each marginal `twoSidedChainFamily P π J` is a probability measure whenever `π` is a
probability measure. -/
instance instIsProbabilityMeasureTwoSidedChainFamily {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (J : Finset ℤ) : IsProbabilityMeasure (twoSidedChainFamily P π J) := by
  by_cases hJ : J.Nonempty
  · rw [twoSidedChainFamily_of_nonempty P π hJ]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).aemeasurable).mpr inferInstance
  · rw [twoSidedChainFamily_of_not_nonempty P π hJ]; infer_instance

/-- Consistency of `twoSidedChainFamily P π` under finite-set restrictions when `P.Invariant π`.
-/
theorem isProjectiveMeasureFamily_twoSidedChainFamily {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ ↦ Z) (twoSidedChainFamily P π) := by
  intro I J hJI
  by_cases hJ : J.Nonempty
  · have hI : I.Nonempty := hJ.mono hJI
    rw [twoSidedChainFamily_of_nonempty P π hJ, twoSidedChainFamily_of_nonempty P π hI]
    have hmeasI : Measurable (fun (ω : ℕ → Z) (i : I) ↦ ω (i.1 - I.min' hI).toNat) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hmeasJ : Measurable (fun (ω : ℕ → Z) (j : J) ↦ ω (j.1 - J.min' hJ).toNat) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hmin_le : I.min' hI ≤ J.min' hJ := I.min'_le _ (hJI (J.min'_mem hJ))
    let k : ℕ := (J.min' hJ - I.min' hI).toNat
    have hk_eq : (k : ℤ) = J.min' hJ - I.min' hI := Int.toNat_of_nonneg (sub_nonneg.mpr hmin_le)
    have hcomp :
        Finset.restrict₂ (π := fun _ : ℤ ↦ Z) hJI ∘
          (fun (ω : ℕ → Z) (i : I) ↦ ω (i.1 - I.min' hI).toNat) =
        (fun (ω : ℕ → Z) (j : J) ↦ ω (j.1 - J.min' hJ).toNat) ∘
          ((TauCeti.Probability.shift Z)^[k]) := by
      funext ω j
      dsimp only [Function.comp_apply, Finset.restrict₂]
      rw [TauCeti.Probability.shift_iterate_apply]
      have hj_ge : J.min' hJ ≤ j.1 := J.min'_le j.1 j.2
      have h1 : ((j.1 - I.min' hI).toNat : ℤ) = j.1 - I.min' hI :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (hmin_le.trans hj_ge))
      have h2 : ((j.1 - J.min' hJ).toNat : ℤ) = j.1 - J.min' hJ :=
        Int.toNat_of_nonneg (sub_nonneg.mpr hj_ge)
      have hidx : (j.1 - I.min' hI).toNat = (j.1 - J.min' hJ).toNat + k := by omega
      rw [hidx]
    rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℤ ↦ Z) hJI) hmeasI, hcomp,
      ← Measure.map_map hmeasJ (TauCeti.Probability.measurable_shift_iterate k),
      Measure.markovChainLaw_map_shift_iterate π P k, hinv.pow_comp k]
  · have : IsEmpty J := ⟨fun j ↦ hJ ⟨j.1, j.2⟩⟩
    have : Unique (∀ _ : J, Z) := Pi.uniqueOfIsEmpty (fun _ ↦ Z)
    have : IsProbabilityMeasure ((twoSidedChainFamily P π I).map
        (Finset.restrict₂ (π := fun _ : ℤ ↦ Z) hJI)) :=
      (Measure.isProbabilityMeasure_map_iff
        (Finset.measurable_restrict₂ (X := fun _ : ℤ ↦ Z) hJI).aemeasurable).mpr inferInstance
    exact subsingleton_measure_eq _ _

/-- Two-sided stationary Markov chain law on `ℤ → Z` constructed via Kolmogorov's projective
extension theorem (`MeasureTheory.projectiveLimitExtension`). -/
def twoSidedChainLaw {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (hinv : ProbabilityTheory.Kernel.Invariant P π) : Measure (ℤ → Z) :=
  MeasureTheory.projectiveLimitExtension (α := fun _ : ℤ ↦ Z) (twoSidedChainFamily P π)
    (isProjectiveMeasureFamily_twoSidedChainFamily P π hinv)

/-- Unfolding formula for `twoSidedChainLaw`. -/
theorem twoSidedChainLaw_def {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    twoSidedChainLaw P π hinv =
      MeasureTheory.projectiveLimitExtension (α := fun _ : ℤ ↦ Z) (twoSidedChainFamily P π)
        (isProjectiveMeasureFamily_twoSidedChainFamily P π hinv) := by rfl

/-- `twoSidedChainLaw P π hinv` is a probability measure on `ℤ → Z`. -/
instance instIsProbabilityMeasureTwoSidedChainLaw {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    IsProbabilityMeasure (twoSidedChainLaw P π hinv) := by
  rw [twoSidedChainLaw_def]
  exact MeasureTheory.instIsProbabilityMeasureProjectiveLimit (α := fun _ : ℤ ↦ Z)
    (twoSidedChainFamily P π) (isProjectiveMeasureFamily_twoSidedChainFamily P π hinv)

/-- Finite-dimensional marginals of `twoSidedChainLaw P π hinv`. -/
@[simp]
theorem twoSidedChainLaw_map_restrict {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (hinv : ProbabilityTheory.Kernel.Invariant P π) (I : Finset ℤ) :
    (twoSidedChainLaw P π hinv).map (Finset.restrict (π := fun _ : ℤ ↦ Z) I) =
      twoSidedChainFamily P π I := by
  rw [twoSidedChainLaw_def]
  exact MeasureTheory.map_restrict_projectiveLimit (α := fun _ : ℤ ↦ Z) (twoSidedChainFamily P π)
    (isProjectiveMeasureFamily_twoSidedChainFamily P π hinv) I

/-- Shift invariance of `twoSidedChainLaw P π hinv` under `(ω : ℤ → Z) ↦ fun k ↦ ω (k + 1)`. -/
theorem twoSidedChainLaw_map_shift {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    (twoSidedChainLaw P π hinv).map (fun (ω : ℤ → Z) (k : ℤ) ↦ ω (k + 1)) =
      twoSidedChainLaw P π hinv := by
  let shiftZ : (ℤ → Z) → (ℤ → Z) := fun ω k ↦ ω (k + 1)
  have hshift_meas : Measurable shiftZ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hP := isProjectiveMeasureFamily_twoSidedChainFamily P π hinv
  rw [twoSidedChainLaw_def]
  refine MeasureTheory.projectiveLimit_eq_of_isProjectiveLimit (α := fun _ : ℤ ↦ Z)
    (P := twoSidedChainFamily P π) hP fun I ↦ ?_
  by_cases hI : I.Nonempty
  · let f : ℤ ↪ ℤ := ⟨fun k ↦ k + 1, fun _ _ ↦ add_right_cancel⟩
    let I' : Finset ℤ := I.map f
    have hI' : I'.Nonempty := ⟨I.min' hI + 1, Finset.mem_map.mpr ⟨I.min' hI, I.min'_mem hI, rfl⟩⟩
    have hmin_eq : I'.min' hI' = I.min' hI + 1 := by
      refine le_antisymm
        (Finset.min'_le I' _ (Finset.mem_map.mpr ⟨I.min' hI, I.min'_mem hI, rfl⟩))
        (Finset.le_min' I' hI' _ fun x hx ↦ ?_)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      change I.min' hI + 1 ≤ y + 1; linarith [I.min'_le y hy]
    let g : (I' → Z) → (I → Z) := fun u i ↦ u ⟨i.1 + 1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
    have hg_meas : Measurable g := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hcomp : Finset.restrict (π := fun _ : ℤ ↦ Z) I ∘ shiftZ =
        g ∘ Finset.restrict (π := fun _ : ℤ ↦ Z) I' := rfl
    have hmeas_mar : Measurable (fun (η : ℕ → Z) (j : I') ↦ η (j.1 - I'.min' hI').toNat) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    rw [← twoSidedChainLaw_def P π hinv,
      Measure.map_map (Finset.measurable_restrict (X := fun _ : ℤ ↦ Z) I) hshift_meas, hcomp,
      ← Measure.map_map hg_meas (Finset.measurable_restrict (X := fun _ : ℤ ↦ Z) I'),
      twoSidedChainLaw_map_restrict, twoSidedChainFamily_of_nonempty P π hI',
      twoSidedChainFamily_of_nonempty P π hI, Measure.map_map hg_meas hmeas_mar]
    congr 1; funext η i
    simp only [Function.comp_apply, g, hmin_eq, show i.1 + 1 - (I.min' hI + 1) = i.1 - I.min' hI by
      ring]
  · have : IsEmpty I := ⟨fun i ↦ hI ⟨i.1, i.2⟩⟩
    have : Unique (∀ _ : I, Z) := Pi.uniqueOfIsEmpty (fun _ ↦ Z)
    have : IsProbabilityMeasure ((twoSidedChainLaw P π hinv).map shiftZ) :=
      (Measure.isProbabilityMeasure_map_iff hshift_meas.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (((twoSidedChainLaw P π hinv).map shiftZ).map
        (Finset.restrict (π := fun _ : ℤ ↦ Z) I)) :=
      (Measure.isProbabilityMeasure_map_iff
        (Finset.measurable_restrict (X := fun _ : ℤ ↦ Z) I).aemeasurable).mpr inferInstance
    exact subsingleton_measure_eq _ _

/-- Forward-ray compatibility: starting at any time `k : ℤ`, the forward process
`n ↦ ω (k + n)` under `twoSidedChainLaw P π hinv` has law `markovChainLaw π P`. -/
theorem twoSidedChainLaw_map_forwardRay {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (hinv : ProbabilityTheory.Kernel.Invariant P π) (k : ℤ) :
    (twoSidedChainLaw P π hinv).map (fun (ω : ℤ → Z) (n : ℕ) ↦ ω (k + n)) =
      TauCeti.Probability.markovChainLaw π P := by
  let ray : (ℤ → Z) → (ℕ → Z) := fun ω n ↦ ω (k + n)
  have hray_meas : Measurable ray := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have : IsProbabilityMeasure ((twoSidedChainLaw P π hinv).map ray) :=
    (Measure.isProbabilityMeasure_map_iff hray_meas.aemeasurable).mpr inferInstance
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
  cases n with
  | zero =>
    have : Unique (Fin 0 → Z) := Pi.uniqueOfIsEmpty (fun _ ↦ Z)
    have : IsProbabilityMeasure (((twoSidedChainLaw P π hinv).map ray).map (prefixProj Z 0)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_prefixProj 0).aemeasurable).mpr
        inferInstance
    have : IsProbabilityMeasure ((markovChainLaw π P).map (prefixProj Z 0)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_prefixProj 0).aemeasurable).mpr
        inferInstance
    exact subsingleton_measure_eq _ _
  | succ m =>
    let J : Finset ℤ := (Finset.range (m + 1)).image (fun j : ℕ ↦ k + j)
    have hJ : J.Nonempty := ⟨k, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m),
      by simp⟩⟩
    have hmin : J.min' hJ = k := by
      refine le_antisymm (Finset.min'_le J k (Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), by simp⟩))
        (Finset.le_min' J hJ k fun x hx ↦ ?_)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; omega
    let ψ : (J → Z) → (Fin (m + 1) → Z) := fun u i ↦
      u ⟨k + i.1, Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩⟩
    have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hcomp : prefixProj Z (m + 1) ∘ ray = ψ ∘ Finset.restrict (π := fun _ : ℤ ↦ Z) J := rfl
    have hmeas_mar : Measurable (fun (η : ℕ → Z) (j : J) ↦ η (j.1 - J.min' hJ).toNat) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    rw [Measure.map_map (measurable_prefixProj (m + 1)) hray_meas, hcomp,
      ← Measure.map_map hψ_meas (Finset.measurable_restrict (X := fun _ : ℤ ↦ Z) J),
      twoSidedChainLaw_map_restrict, twoSidedChainFamily_of_nonempty P π hJ,
      Measure.map_map hψ_meas hmeas_mar]
    congr 1; funext η i
    simp only [Function.comp_apply, ψ, hmin, prefixProj_apply, add_sub_cancel_left,
      Int.toNat_natCast]

/-- Every single-time marginal `ω ↦ ω k` of `twoSidedChainLaw P π hinv` equals `π`. -/
@[simp]
theorem twoSidedChainLaw_map_eval {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (hinv : ProbabilityTheory.Kernel.Invariant P π) (k : ℤ) :
    (twoSidedChainLaw P π hinv).map (fun ω : ℤ → Z ↦ ω k) = π := by
  have hray := twoSidedChainLaw_map_forwardRay P π hinv k
  have hcomp : (fun ω : ℤ → Z ↦ ω k) =
      (fun η : ℕ → Z ↦ η 0) ∘ (fun (ω : ℤ → Z) (n : ℕ) ↦ ω (k + n)) := by funext ω; simp
  have hmeas_ray : Measurable (fun (ω : ℤ → Z) (n : ℕ) ↦ ω (k + n)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) hmeas_ray, hray,
    TauCeti.Probability.markovChainLaw_map_eval_zero]

/-- One-step Markov disintegration of `twoSidedChainLaw` on the window `{-N, …, 0, 1}`. -/
theorem twoSidedChainLaw_map_prefix_succ {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (hinv : ProbabilityTheory.Kernel.Invariant P π) (N : ℕ) :
    (twoSidedChainLaw P π hinv).map
        (fun ω : ℤ → Z ↦ ((fun i : Fin (N + 1) ↦ ω ((i.1 : ℤ) - N)), ω 1)) =
      ((twoSidedChainLaw P π hinv).map
          (fun (ω : ℤ → Z) (i : Fin (N + 1)) ↦ ω ((i.1 : ℤ) - N))) ⊗ₘ
        P.comap (fun w : Fin (N + 1) → Z ↦ w (Fin.last N)) (measurable_pi_apply (Fin.last N)) := by
  let ray : (ℤ → Z) → (ℕ → Z) := fun ω n ↦ ω (-(N : ℤ) + n)
  have hray_meas : Measurable ray := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hray_law := twoSidedChainLaw_map_forwardRay P π hinv (-(N : ℤ))
  let step : (ℕ → Z) → (Fin (N + 1) → Z) × Z :=
    fun x ↦ ((fun i : Fin (N + 1) ↦ x i.1), x (N + 1))
  have hstep_meas : Measurable step :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply (N + 1))
  have hcomp_step : (fun ω : ℤ → Z ↦ ((fun i : Fin (N + 1) ↦ ω ((i.1 : ℤ) - N)), ω 1)) =
      step ∘ ray := by
    funext ω; ext1
    · funext i; simp only [Function.comp_apply, step, ray]; congr 1; omega
    · simp only [Function.comp_apply, step, ray]; congr 1; omega
  let pref : (ℕ → Z) → (Fin (N + 1) → Z) := fun x i ↦ x i.1
  have hpref_meas : Measurable pref := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hcomp_pref : (fun (ω : ℤ → Z) (i : Fin (N + 1)) ↦ ω ((i.1 : ℤ) - N)) = pref ∘ ray := by
    funext ω i; simp only [Function.comp_apply, pref, ray]; congr 1; omega
  rw [hcomp_step, ← Measure.map_map hstep_meas hray_meas, hray_law,
    TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd π P N]
  congr 1; rw [hcomp_pref, ← Measure.map_map hpref_meas hray_meas, hray_law]

end TwoSidedChain

/-! ### 2. Pullback Trajectories and Stationary Law `ϖ_α` -/

section PullbackLaw

private lemma scaledIter_add {d : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : Z → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (η : ℕ → Z) (a b : ℕ) :
    scaledIter f ξ α y₀ η (a + b) =
      scaledIter f ξ α (scaledIter f ξ α y₀ η a) (fun k ↦ η (a + k)) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, scaledIter_succ, scaledIter_succ, ih]

private lemma norm_scaledIter_sub_same_noise {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) (η : ℕ → Z) (k : ℕ) :
    ‖scaledIter f ξ α y₁ η k - scaledIter f ξ α y₂ η k‖ ≤ (1 - m * α) ^ k * ‖y₁ - y₂‖ := by
  have hmα0 : 0 ≤ 1 - m * α := one_sub_mul_nonneg_of_obj hf hαL
  induction k with
  | zero => simp
  | succ k ih =>
    rw [scaledIter_succ, scaledIter_succ, add_sub_add_right_eq_sub, pow_succ']
    calc ‖scaledStepMap f α (scaledIter f ξ α y₁ η k) -
            scaledStepMap f α (scaledIter f ξ α y₂ η k)‖
        ≤ (1 - m * α) * ‖scaledIter f ξ α y₁ η k - scaledIter f ξ α y₂ η k‖ :=
          norm_scaledStepMap_sub_le hf hα0 hαL _ _
      _ ≤ (1 - m * α) * ((1 - m * α) ^ k * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left ih hmα0
      _ = (1 - m * α) * (1 - m * α) ^ k * ‖y₁ - y₂‖ := by ring

/-- Absorbing-ball / geometric bound along any noise path `η : ℕ → Z`:
`‖Y_k‖ ≤ (1 - m α)^k ‖y₀‖ + b / (m √α)` for `0 < α ≤ L⁻¹`. -/
theorem norm_scaledIter_le_geometric_add {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    (y₀ : EuclideanSpace ℝ (Fin d)) (η : ℕ → Z) (k : ℕ) :
    ‖scaledIter f ξ α y₀ η k‖ ≤ (1 - m * α) ^ k * ‖y₀‖ + b / (m * Real.sqrt α) := by
  have hb0 : 0 ≤ b := (norm_nonneg (ξ (η 0))).trans (hb (η 0))
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hmα0 : 0 ≤ 1 - m * α := one_sub_mul_nonneg_of_obj hf hαL
  have hR_nn : 0 ≤ b / (m * Real.sqrt α) := div_nonneg hb0 (mul_pos hf.hm hsqrt_pos).le
  have hR_fix :
      (1 - m * α) * (b / (m * Real.sqrt α)) + b * Real.sqrt α = b / (m * Real.sqrt α) := by
    have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
    field_simp [hf.hm.ne', hsqrt_pos.ne']; rw [hsq]; ring
  induction k with
  | zero => simp only [scaledIter_zero, pow_zero, one_mul]; linarith
  | succ k ih =>
    have h1 := norm_scaledIter_succ_le hf ξ hb hα0.le hαL y₀ η k
    have h2 := mul_le_mul_of_nonneg_left ih hmα0
    rw [pow_succ']; linarith

/-- Finite-horizon pullback iterate `Y_0^{(N)}` initialized at `0` at time `-N` and driven by the
two-sided Markov noise path `ω : ℤ → Z`. -/
def pullbackApprox {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (ω : ℤ → Z) (N : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  scaledIter f ξ α 0 (fun k ↦ ω ((k : ℤ) - N)) N

/-- Unfolding formula for `pullbackApprox`. -/
theorem pullbackApprox_def {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (ω : ℤ → Z) (N : ℕ) :
    pullbackApprox f ξ α ω N = scaledIter f ξ α 0 (fun k ↦ ω ((k : ℤ) - N)) N := by rfl

/-- At horizon `N = 0`, `pullbackApprox` vanishes. -/
@[simp]
theorem pullbackApprox_zero {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (ω : ℤ → Z) :
    pullbackApprox f ξ α ω 0 = 0 := by
  rw [pullbackApprox_def, scaledIter_zero]

/-- Measurability of `ω ↦ pullbackApprox f ξ α ω N` when `ξ` is measurable. -/
theorem measurable_pullbackApprox {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {ξ : Z → EuclideanSpace ℝ (Fin d)}
    (hξ : Measurable ξ) (α : ℝ) (N : ℕ) :
    Measurable fun ω : ℤ → Z ↦ pullbackApprox f ξ α ω N := by
  have hcomp : (fun ω : ℤ → Z ↦ pullbackApprox f ξ α ω N) =
      (fun η : ℕ → Z ↦ scaledIter f ξ α 0 η N) ∘
        (fun (ω : ℤ → Z) (k : ℕ) ↦ ω ((k : ℤ) - N)) := rfl
  rw [hcomp]
  exact (measurable_scaledIter f hξ α 0 N).comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

/-- Exact shift identity on finite-horizon pullback iterates:
`Y_0^{(N+1)}(θ ω) = 𝒯_α(Y_0^{(N)}(ω)) + √α ξ(ω_0)`. -/
theorem pullbackApprox_shift_succ {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (ω : ℤ → Z) (N : ℕ) :
    pullbackApprox f ξ α (fun k ↦ ω (k + 1)) (N + 1) =
      scaledStepMap f α (pullbackApprox f ξ α ω N) + Real.sqrt α • ξ (ω 0) := by
  rw [pullbackApprox_def, pullbackApprox_def]
  have hnoise : (fun k : ℕ ↦ ω (((k : ℤ) - ↑(N + 1)) + 1)) = fun k : ℕ ↦ ω ((k : ℤ) - N) := by
    funext k; congr 1; omega
  rw [hnoise, scaledIter_succ]; congr 2; simp

/-- Absorbing ball bound: every finite-horizon pullback iterate lies in the deterministic closed
ball of radius `b / (m √α)`. -/
theorem norm_pullbackApprox_le {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹) (ω : ℤ → Z) (N : ℕ) :
    ‖pullbackApprox f ξ α ω N‖ ≤ b / (m * Real.sqrt α) := by
  rw [pullbackApprox_def]
  simpa only [norm_zero, mul_zero, zero_add] using
    norm_scaledIter_le_geometric_add hf ξ hb hα0 hαL 0 (fun k ↦ ω ((k : ℤ) - N)) N

/-- Exponential Cauchy bound: for `N ≤ N'`,
`‖Y_0^{(N')} - Y_0^{(N)}‖ ≤ (1 - m α)^N * (b / (m √α))`. -/
theorem norm_pullbackApprox_sub_le {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹) (ω : ℤ → Z) {N N' : ℕ} (hNN' : N ≤ N') :
    ‖pullbackApprox f ξ α ω N' - pullbackApprox f ξ α ω N‖ ≤
      (1 - m * α) ^ N * (b / (m * Real.sqrt α)) := by
  rw [pullbackApprox_def, pullbackApprox_def]
  let η' : ℕ → Z := fun k ↦ ω ((k : ℤ) - N')
  let η : ℕ → Z := fun k ↦ ω ((k : ℤ) - N)
  have hshift : (fun k : ℕ ↦ η' ((N' - N) + k)) = η := by
    funext k; simp only [η', η]; congr 1; omega
  have hrewrite : scaledIter f ξ α 0 η' N' =
      scaledIter f ξ α (scaledIter f ξ α 0 η' (N' - N)) η N := by
    conv_lhs => rw [(Nat.sub_add_cancel hNN').symm, scaledIter_add, hshift]
  rw [hrewrite]
  have hcont := norm_scaledIter_sub_same_noise hf ξ hα0.le hαL
    (scaledIter f ξ α 0 η' (N' - N)) 0 η N
  have hbound : ‖scaledIter f ξ α 0 η' (N' - N)‖ ≤ b / (m * Real.sqrt α) := by
    simpa only [norm_zero, mul_zero, zero_add] using
      norm_scaledIter_le_geometric_add hf ξ hb hα0 hαL 0 η' (N' - N)
  rw [sub_zero] at hcont
  exact hcont.trans (mul_le_mul_of_nonneg_left hbound
    (pow_nonneg (one_sub_mul_nonneg_of_obj hf hαL) N))

/-- Every trajectory `N ↦ pullbackApprox f ξ α ω N` is Cauchy when `0 < α ≤ L⁻¹`. -/
theorem cauchySeq_pullbackApprox {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹) (ω : ℤ → Z) :
    CauchySeq (pullbackApprox f ξ α ω) := by
  have hb0 : 0 ≤ b := (norm_nonneg (ξ (ω 0))).trans (hb (ω 0))
  have hR0 : 0 ≤ b / (m * Real.sqrt α) :=
    div_nonneg hb0 (mul_pos hf.hm (Real.sqrt_pos.mpr hα0)).le
  have hmα0 : 0 ≤ 1 - m * α := one_sub_mul_nonneg_of_obj hf hαL
  have hmα1 : 1 - m * α < 1 := by linarith [mul_pos hf.hm hα0]
  have htend : Tendsto (fun N : ℕ ↦ (1 - m * α) ^ N * (b / (m * Real.sqrt α))) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hmα0 hmα1).mul_const (b / (m * Real.sqrt α))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨N₀, fun N hN N' hN' ↦ ?_⟩
  wlog hNN' : N ≤ N' generalizing N N'
  · simpa only [dist_comm] using this N' hN' N hN (le_of_not_ge hNN')
  calc dist (pullbackApprox f ξ α ω N) (pullbackApprox f ξ α ω N')
      = ‖pullbackApprox f ξ α ω N' - pullbackApprox f ξ α ω N‖ := by rw [dist_comm, dist_eq_norm]
    _ ≤ (1 - m * α) ^ N * (b / (m * Real.sqrt α)) :=
        norm_pullbackApprox_sub_le hf ξ hb hα0 hαL ω hNN'
    _ ≤ (1 - m * α) ^ N₀ * (b / (m * Real.sqrt α)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hmα0 hmα1.le hN) hR0
    _ < ε := hN₀ N₀ le_rfl

/-- Almost-sure pullback limit `Y_0 = lim_{N → ∞} Y_0^{(N)}` along a two-sided noise path
`ω : ℤ → Z`. -/
def pullbackLimit {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (ω : ℤ → Z) :
    EuclideanSpace ℝ (Fin d) :=
  limUnder Filter.atTop (pullbackApprox f ξ α ω)

/-- Unfolding formula for `pullbackLimit`. -/
theorem pullbackLimit_def {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (ω : ℤ → Z) :
    pullbackLimit f ξ α ω = limUnder Filter.atTop (pullbackApprox f ξ α ω) := by rfl

/-- Convergence of finite-horizon pullback approximations to `pullbackLimit`. -/
theorem tendsto_pullbackApprox {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹) (ω : ℤ → Z) :
    Tendsto (pullbackApprox f ξ α ω) atTop (𝓝 (pullbackLimit f ξ α ω)) :=
  (cauchySeq_pullbackApprox hf ξ hb hα0 hαL ω).tendsto_limUnder

/-- Measurability of `pullbackLimit f ξ α` with respect to the two-sided path `σ`-algebra. -/
theorem measurable_pullbackLimit {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹) :
    Measurable (pullbackLimit f ξ α) :=
  measurable_of_tendsto_metrizable (fun N ↦ measurable_pullbackApprox f hξ α N)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_pullbackApprox hf ξ hb hα0 hαL ω)

/-- Deterministic absorbing-ball bound for the pullback limit:
`‖Y_0(ω)‖ ≤ b / (m √α)`. -/
theorem norm_pullbackLimit_le {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹) (ω : ℤ → Z) :
    ‖pullbackLimit f ξ α ω‖ ≤ b / (m * Real.sqrt α) :=
  le_of_tendsto ((tendsto_pullbackApprox hf ξ hb hα0 hαL ω).norm)
    (Eventually.of_forall fun N ↦ norm_pullbackApprox_le hf ξ hb hα0 hαL ω N)

/-- Exponential tail error bound between `pullbackLimit` and `pullbackApprox ... N`. -/
theorem norm_pullbackLimit_sub_pullbackApprox_le {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹) (ω : ℤ → Z) (N : ℕ) :
    ‖pullbackLimit f ξ α ω - pullbackApprox f ξ α ω N‖ ≤
      (1 - m * α) ^ N * (b / (m * Real.sqrt α)) := by
  have ht : Tendsto (fun N' ↦ ‖pullbackApprox f ξ α ω N' - pullbackApprox f ξ α ω N‖) atTop
      (𝓝 ‖pullbackLimit f ξ α ω - pullbackApprox f ξ α ω N‖) :=
    ((tendsto_pullbackApprox hf ξ hb hα0 hαL ω).sub tendsto_const_nhds).norm
  exact le_of_tendsto ht
    (eventually_atTop.mpr ⟨N, fun _ hNN' ↦ norm_pullbackApprox_sub_le hf ξ hb hα0 hαL ω hNN'⟩)

/-- One-step shift identity for the pullback limit: `Y_0(θ ω) = 𝒯_α(Y_0(ω)) + √α ξ(ω_0)`. -/
theorem pullbackLimit_shift {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹) (ω : ℤ → Z) :
    pullbackLimit f ξ α (fun k ↦ ω (k + 1)) =
      scaledStepMap f α (pullbackLimit f ξ α ω) + Real.sqrt α • ξ (ω 0) := by
  have h1 : Tendsto (fun N ↦ pullbackApprox f ξ α (fun k ↦ ω (k + 1)) (N + 1)) atTop
      (𝓝 (pullbackLimit f ξ α (fun k ↦ ω (k + 1)))) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pullbackApprox hf ξ hb hα0 hαL (fun k ↦ ω (k + 1)))
  have h2 : Tendsto (fun N ↦ scaledStepMap f α (pullbackApprox f ξ α ω N) +
        Real.sqrt α • ξ (ω 0)) atTop
      (𝓝 (scaledStepMap f α (pullbackLimit f ξ α ω) + Real.sqrt α • ξ (ω 0))) :=
    ((continuous_scaledStepMap hf.hf_c2 α).continuousAt.tendsto.comp
      (tendsto_pullbackApprox hf ξ hb hα0 hαL ω)).add tendsto_const_nhds
  rw [show (fun N ↦ pullbackApprox f ξ α (fun k ↦ ω (k + 1)) (N + 1)) =
      fun N ↦ scaledStepMap f α (pullbackApprox f ξ α ω N) + Real.sqrt α • ξ (ω 0) from
    funext fun N ↦ pullbackApprox_shift_succ f ξ α ω N] at h1
  exact tendsto_nhds_unique h1 h2

private lemma ae_norm_le_map_prod {d : ℕ} {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    (μ : Measure Ω) (g : Ω → EuclideanSpace ℝ (Fin d) × Z) (hg : Measurable g) {R : ℝ}
    (hbd : ∀ ω, ‖(g ω).1‖ ≤ R) : ∀ᵐ p ∂(μ.map g), ‖p.1‖ ≤ R := by
  have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × Z | ¬ ‖p.1‖ ≤ R} :=
    (measurableSet_le (continuous_norm.measurable.comp measurable_fst) measurable_const).compl
  rw [ae_iff, Measure.map_apply hg hset]
  have hpre : g ⁻¹' {p : EuclideanSpace ℝ (Fin d) × Z | ¬ ‖p.1‖ ≤ R} = ∅ := by
    ext ω; simp [hbd ω]
  rw [hpre, measure_empty]

/-- Stationary pullback joint law `ϖ_α = Law(Y_0, Z_0)` on `ℝ^d × Z`. -/
def pullbackJointLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    Measure (EuclideanSpace ℝ (Fin d) × Z) :=
  (twoSidedChainLaw P π hinv).map (fun ω ↦ (pullbackLimit f ξ α ω, ω 0))

/-- Unfolding formula for `pullbackJointLaw`. -/
theorem pullbackJointLaw_def {d : ℕ} {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    pullbackJointLaw f P π ξ α hinv =
      (twoSidedChainLaw P π hinv).map (fun ω ↦ (pullbackLimit f ξ α ω, ω 0)) := by rfl

/-- `pullbackJointLaw` is a probability measure for `0 < α ≤ L⁻¹`. -/
theorem isProbabilityMeasure_pullbackJointLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    IsProbabilityMeasure (pullbackJointLaw f P π ξ α hinv) := by
  rw [pullbackJointLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_pullbackLimit hf hξ hb hα0 hαL).prodMk (measurable_pi_apply 0)).aemeasurable).mpr
    inferInstance

/-- The `Z`-marginal of `pullbackJointLaw` equals `π`. -/
theorem map_snd_pullbackJointLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    (pullbackJointLaw f P π ξ α hinv).map Prod.snd = π := by
  rw [pullbackJointLaw_def, Measure.map_map measurable_snd
    ((measurable_pullbackLimit hf hξ hb hα0 hαL).prodMk (measurable_pi_apply 0))]
  exact twoSidedChainLaw_map_eval P π hinv 0

/-- Almost-sure support bound for `ϖ_α`: `‖Y‖ ≤ b / (m √α)` `ϖ_α`-almost everywhere. -/
theorem ae_norm_le_pullbackJointLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    ∀ᵐ p ∂pullbackJointLaw f P π ξ α hinv, ‖p.1‖ ≤ b / (m * Real.sqrt α) :=
  ae_norm_le_map_prod _ _
    ((measurable_pullbackLimit hf hξ hb hα0 hαL).prodMk (measurable_pi_apply 0))
    (fun ω ↦ norm_pullbackLimit_le hf ξ hb hα0 hαL ω)

/-- `pullbackJointLaw` has finite first `Y`-moment. -/
theorem hasFiniteFirstYMoment_pullbackJointLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    HasFiniteFirstYMoment (pullbackJointLaw f P π ξ α hinv) := by
  have : IsProbabilityMeasure (pullbackJointLaw f P π ξ α hinv) :=
    isProbabilityMeasure_pullbackJointLaw hf hξ hb hα0 hαL hinv
  exact hasFiniteFirstYMoment_of_ae_norm_le
    (ae_norm_le_pullbackJointLaw hf hξ hb hα0 hαL hinv)

private def approxExtendPrefix {Z : Type*} (N : ℕ) (w : Fin (N + 1) → Z) (k : ℕ) : Z :=
  if hk : k ≤ N then w ⟨k, Nat.lt_succ_of_le hk⟩ else w ⟨0, Nat.zero_lt_succ N⟩

private lemma measurable_approxExtendPrefix {Z : Type*} [MeasurableSpace Z] (N : ℕ) :
    Measurable (approxExtendPrefix (Z := Z) N) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k ≤ N <;> simp only [approxExtendPrefix, hk, ↓reduceDIte] <;>
    exact measurable_pi_apply _

private lemma scaledIter_approxExtendPrefix {d : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : Z → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : ℕ → Z) :
    ∀ k ≤ N, scaledIter f ξ α y₀ (approxExtendPrefix N fun i : Fin (N + 1) ↦ ω i.1) k =
      scaledIter f ξ α y₀ ω k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k ≤ N := Nat.le_of_succ_le hk
    simp only [scaledIter_succ, ih hlt, approxExtendPrefix, hlt, ↓reduceDIte]

private lemma map_compProd_local {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {Ψ : α × β → γ} (hΨ : Measurable Ψ) :
    (μ ⊗ₘ κ).map Ψ = (fun a ↦ (κ a).map (fun b ↦ Ψ (a, b))) ∘ₘ μ := by
  have hsec : ∀ a, Measurable (fun b ↦ Ψ (a, b)) := fun a ↦ hΨ.comp measurable_prodMk_left
  have hm : Measurable fun a ↦ (κ a).map (fun b ↦ Ψ (a, b)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun a ↦ ((κ a).map (fun b ↦ Ψ (a, b))) s) =
        fun a ↦ κ a (Prod.mk a ⁻¹' (Ψ ⁻¹' s)) := funext fun a ↦ by
      rw [Measure.map_apply (hsec a) hs]; rfl
    rw [hfun]; exact Kernel.measurable_kernel_prodMk_left (hΨ hs)
  ext s hs
  rw [Measure.map_apply hΨ hs, Measure.compProd_apply (hΨ hs),
    Measure.bind_apply hs hm.aemeasurable]
  exact lintegral_congr fun a ↦ by rw [Measure.map_apply (hsec a) hs]; rfl

private def approxJointLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) (N : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d) × Z) :=
  (twoSidedChainLaw P π hinv).map (fun ω ↦ (pullbackApprox f ξ α ω N, ω 0))

private lemma hasFiniteFirstYMoment_approxJointLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) (N : ℕ) :
    HasFiniteFirstYMoment (approxJointLaw f P π ξ α hinv N) := by
  have hmN : Measurable fun ω : ℤ → Z ↦ (pullbackApprox f ξ α ω N, ω 0) :=
    (measurable_pullbackApprox f hξ α N).prodMk (measurable_pi_apply 0)
  have : IsProbabilityMeasure (approxJointLaw f P π ξ α hinv N) :=
    (Measure.isProbabilityMeasure_map_iff hmN.aemeasurable).mpr inferInstance
  exact hasFiniteFirstYMoment_of_ae_norm_le
    (ae_norm_le_map_prod _ _ hmN (fun ω ↦ norm_pullbackApprox_le hf ξ hb hα0 hαL ω N))

private lemma comp_approxJointLaw_eq_succ {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) (α : ℝ)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) (N : ℕ) :
    jointSgdKernel f P ξ α hξ ∘ₘ approxJointLaw f P π ξ α hinv N =
      approxJointLaw f P π ξ α hinv (N + 1) := by
  let pref : (ℤ → Z) → (Fin (N + 1) → Z) := fun ω i ↦ ω ((i.1 : ℤ) - N)
  have hpref_meas : Measurable pref := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  let φ : (Fin (N + 1) → Z) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ scaledIter f ξ α 0 (approxExtendPrefix N w) N
  have hφ_meas : Measurable φ :=
    (measurable_scaledIter f hξ α 0 N).comp (measurable_approxExtendPrefix N)
  have hφ_eq : ∀ ω : ℤ → Z, φ (pref ω) = pullbackApprox f ξ α ω N := fun ω ↦ by
    simpa only [φ, pref, pullbackApprox_def] using
      scaledIter_approxExtendPrefix f ξ α 0 N (fun k ↦ ω ((k : ℤ) - N)) N le_rfl
  let Φ : (Fin (N + 1) → Z) → EuclideanSpace ℝ (Fin d) × Z := fun w ↦ (φ w, w (Fin.last N))
  have hΦ_meas : Measurable Φ := hφ_meas.prodMk (measurable_pi_apply (Fin.last N))
  have happrox_eq : approxJointLaw f P π ξ α hinv N =
      ((twoSidedChainLaw P π hinv).map pref).map Φ := by
    rw [approxJointLaw, Measure.map_map hΦ_meas hpref_meas]
    congr 1; funext ω; ext1
    · exact (hφ_eq ω).symm
    · simp [Φ, pref, Fin.last]
  let Ψ : (Fin (N + 1) → Z) × Z → EuclideanSpace ℝ (Fin d) × Z :=
    fun q ↦ (scaledStepMap f α (φ q.1) + Real.sqrt α • ξ (q.1 (Fin.last N)), q.2)
  have hΨ_meas : Measurable Ψ :=
    (((measurable_scaledStepMap α).comp (hφ_meas.comp measurable_fst)).add
      ((hξ.comp ((measurable_pi_apply (Fin.last N)).comp measurable_fst)).const_smul
        (Real.sqrt α))).prodMk measurable_snd
  have hLHS : jointSgdKernel f P ξ α hξ ∘ₘ approxJointLaw f P π ξ α hinv N =
      (fun w ↦ (P (w (Fin.last N))).map (fun z' ↦ Ψ (w, z'))) ∘ₘ
        ((twoSidedChainLaw P π hinv).map pref) := by
    rw [happrox_eq, Measure.bind_map hΦ_meas.aemeasurable (Kernel.aemeasurable _)]
    refine Measure.bind_congr_right (Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [jointSgdKernel_apply]; simp only [Φ, Ψ, jointSgdStep_def]
  let κp : Kernel (Fin (N + 1) → Z) Z :=
    P.comap (fun w : Fin (N + 1) → Z ↦ w (Fin.last N)) (measurable_pi_apply (Fin.last N))
  have hRHS_compProd : (((twoSidedChainLaw P π hinv).map pref) ⊗ₘ κp).map Ψ =
      (fun w ↦ (P (w (Fin.last N))).map (fun z' ↦ Ψ (w, z'))) ∘ₘ
        ((twoSidedChainLaw P π hinv).map pref) := by
    rw [map_compProd_local _ _ hΨ_meas]
    exact Measure.bind_congr_right
      (Eventually.of_forall fun w ↦ by dsimp only [κp]; rw [Kernel.comap_apply])
  have hLHS' : jointSgdKernel f P ξ α hξ ∘ₘ approxJointLaw f P π ξ α hinv N =
      ((twoSidedChainLaw P π hinv).map (fun ω : ℤ → Z ↦ (pref ω, ω 1))).map Ψ := by
    rw [hLHS, ← hRHS_compProd, ← twoSidedChainLaw_map_prefix_succ P π hinv N]
  rw [hLHS', Measure.map_map hΨ_meas (hpref_meas.prodMk (measurable_pi_apply 1))]
  have hcomp_shift : Ψ ∘ (fun ω : ℤ → Z ↦ (pref ω, ω 1)) =
      (fun ω : ℤ → Z ↦ (pullbackApprox f ξ α ω (N + 1), ω 0)) ∘
        (fun (ω : ℤ → Z) (k : ℤ) ↦ ω (k + 1)) := by
    funext ω; ext1
    · simp only [Function.comp_apply, Ψ, hφ_eq, pullbackApprox_shift_succ,
        show pref ω (Fin.last N) = ω 0 by simp [pref, Fin.last]]
    · simp [Ψ]
  rw [hcomp_shift, ← Measure.map_map
      ((measurable_pullbackApprox f hξ α (N + 1)).prodMk (measurable_pi_apply 0))
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _),
    twoSidedChainLaw_map_shift]; rfl

private lemma norm_jointSgdStep_le {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) (y : EuclideanSpace ℝ (Fin d)) (z z' : Z) :
    ‖(jointSgdStep f ξ α y z z').1‖ ≤ (1 - m * α) * ‖y‖ + b * Real.sqrt α := by
  have h1 := norm_scaledIter_succ_le hf ξ hb hα0 hαL y (fun _ ↦ z) 0
  have h2 : (jointSgdStep f ξ α y z z').1 = scaledIter f ξ α y (fun _ ↦ z) 1 := by
    simp [jointSgdStep_def, scaledIter_succ]
  simpa only [Nat.zero_add, scaledIter_zero, ← h2] using h1

private lemma integrable_of_jointCost_lip_inv {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {α κ : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsProbabilityMeasure μ]
    (hμ : HasFiniteFirstYMoment μ) {h : EuclideanSpace ℝ (Fin d) × Z → ℝ}
    (hh_meas : Measurable h) (hh_lip : ∀ p p', |h p - h p'| ≤ jointCost α κ p p') :
    Integrable h μ := by
  obtain ⟨p₀⟩ := μ.nonempty_of_neZero
  rw [hasFiniteFirstYMoment_iff] at hμ
  let C : ℝ := ‖p₀.1‖ + max (κ * Real.sqrt α) 0 + |h p₀|
  refine (hμ.add (integrable_const C)).mono' hh_meas.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  have hcost : jointCost α κ p p₀ ≤ ‖p.1‖ + (‖p₀.1‖ + max (κ * Real.sqrt α) 0) := by
    rw [jointCost_def]
    have hite : κ * Real.sqrt α * (by classical exact if p.2 = p₀.2 then (0 : ℝ) else 1) ≤
        max (κ * Real.sqrt α) 0 := by split_ifs <;> simp
    linarith [norm_sub_le p.1 p₀.1]
  simpa only [Real.norm_eq_abs, Pi.add_apply] using
    show |h p| ≤ ‖p.1‖ + C by linarith [hh_lip p p₀, hcost, abs_sub_abs_le_abs_sub (h p) (h p₀)]

private lemma hasFiniteFirstYMoment_comp_jointSgdKernel_one {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsFiniteMeasure μ]
    (hμ : HasFiniteFirstYMoment μ) :
    HasFiniteFirstYMoment (jointSgdKernel f P ξ α hξ ∘ₘ μ) := by
  let K := jointSgdKernel f P ξ α hξ
  have hmα1 : 1 - m * α ≤ 1 := by nlinarith [hf.hm, hα0]
  have hstep_bd : ∀ (p : EuclideanSpace ℝ (Fin d) × Z) (z' : Z),
      ‖(jointSgdStep f ξ α p.1 p.2 z').1‖ ≤ ‖p.1‖ + b * Real.sqrt α := fun p z' ↦
    (norm_jointSgdStep_le hf ξ hb hα0 hαL p.1 p.2 z').trans
      (by nlinarith [norm_nonneg p.1])
  let g : EuclideanSpace ℝ (Fin d) × Z → ℝ := fun q ↦ ‖q.1‖
  have hg_meas : Measurable g := continuous_norm.measurable.comp measurable_fst
  have hKg : ∀ p : EuclideanSpace ℝ (Fin d) × Z, Integrable g (K p) := fun p ↦ by
    rw [jointSgdKernel_apply]
    have hm := measurable_jointSgdStep (f := f) ξ α p.1 p.2
    refine (integrable_map_measure hg_meas.aestronglyMeasurable hm.aemeasurable).2
      (Integrable.of_bound (hg_meas.comp hm).aestronglyMeasurable (‖p.1‖ + b * Real.sqrt α)
        (Eventually.of_forall fun z' ↦ by
          dsimp only [Function.comp_apply, g]; rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hstep_bd p z'))
  rw [hasFiniteFirstYMoment_iff]; change Integrable g (K ∘ₘ μ)
  rw [Measure.integrable_comp_iff hg_meas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall hKg, ?_⟩
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ ‖p.1‖ + b * Real.sqrt α) μ :=
    (hasFiniteFirstYMoment_iff μ |>.mp hμ).add (integrable_const _)
  refine hdom.mono' hg_meas.stronglyMeasurable.norm.integral_kernel.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), jointSgdKernel_apply,
    integral_map (measurable_jointSgdStep (f := f) ξ α p.1 p.2).aemeasurable
      hg_meas.norm.aestronglyMeasurable]
  calc ∫ z', ‖g (jointSgdStep f ξ α p.1 p.2 z')‖ ∂(P p.2)
      ≤ ∫ _z', (‖p.1‖ + b * Real.sqrt α) ∂(P p.2) := by
        refine integral_mono (Integrable.of_bound
          (hg_meas.norm.comp (measurable_jointSgdStep (f := f) ξ α p.1 p.2)).aestronglyMeasurable
          (‖p.1‖ + b * Real.sqrt α) (Eventually.of_forall fun u ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; simpa only [g, norm_norm] using hstep_bd p u))
          (integrable_const _) fun z' ↦ by simpa only [g, norm_norm] using hstep_bd p z'
    _ = ‖p.1‖ + b * Real.sqrt α := by rw [integral_const, probReal_univ, one_smul]

private lemma integrable_kernelEval_of_mom {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsFiniteMeasure μ]
    (hμ : HasFiniteFirstYMoment μ)
    {h : EuclideanSpace ℝ (Fin d) × Z → ℝ} (hh_meas : Measurable h)
    (hh_lip : ∀ p p', |h p - h p'| ≤ jointCost α 1 p p') (z₀ : Z) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦
      ∫ q, h q ∂(jointSgdKernel f P ξ α hξ p)) μ := by
  let K := jointSgdKernel f P ξ α hξ
  let Kh : EuclideanSpace ℝ (Fin d) × Z → ℝ := fun p ↦ ∫ q, h q ∂(K p)
  have hKh_meas : Measurable Kh := hh_meas.stronglyMeasurable.integral_kernel.measurable
  let p₀ : EuclideanSpace ℝ (Fin d) × Z := (0, z₀)
  have h_bdd_all : ∀ q : EuclideanSpace ℝ (Fin d) × Z,
      |h q| ≤ |h p₀| + Real.sqrt α + ‖q.1‖ := fun q ↦ by
    have hcost : jointCost α 1 q p₀ ≤ ‖q.1‖ + Real.sqrt α := by
      rw [jointCost_def]; simp only [p₀, sub_zero, one_mul]
      split_ifs <;> linarith [Real.sqrt_nonneg α]
    linarith [hh_lip q p₀, abs_sub_abs_le_abs_sub (h q) (h p₀)]
  have hKh_bdd : ∀ p : EuclideanSpace ℝ (Fin d) × Z,
      ‖Kh p‖ ≤ |h p₀| + Real.sqrt α + (1 - m * α) * ‖p.1‖ + b * Real.sqrt α := fun p ↦ by
    have hstep_int : Integrable (fun z' ↦ h (jointSgdStep f ξ α p.1 p.2 z')) (P p.2) :=
      Integrable.of_bound
        (hh_meas.comp (measurable_jointSgdStep (f := f) ξ α p.1 p.2)).aestronglyMeasurable
        (|h p₀| + Real.sqrt α + ‖scaledStepMap f α p.1 + Real.sqrt α • ξ p.2‖)
        (Eventually.of_forall fun z' ↦ by
          rw [Real.norm_eq_abs]; simpa only [jointSgdStep_def] using h_bdd_all _)
    rw [Real.norm_eq_abs, show Kh p = ∫ z', h (jointSgdStep f ξ α p.1 p.2 z') ∂(P p.2) by
      change ∫ q, h q ∂(K p) = _; rw [jointSgdKernel_apply]
      exact integral_map (measurable_jointSgdStep (f := f) ξ α p.1 p.2).aemeasurable
        hh_meas.aestronglyMeasurable]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ z', |h (jointSgdStep f ξ α p.1 p.2 z')| ∂(P p.2)
        ≤ ∫ _z', (|h p₀| + Real.sqrt α + (1 - m * α) * ‖p.1‖ + b * Real.sqrt α) ∂(P p.2) :=
          integral_mono hstep_int.abs (integrable_const _) fun z' ↦ by
            linarith [h_bdd_all (jointSgdStep f ξ α p.1 p.2 z'),
              norm_jointSgdStep_le hf ξ hb hα0 hαL p.1 p.2 z']
      _ = |h p₀| + Real.sqrt α + (1 - m * α) * ‖p.1‖ + b * Real.sqrt α := by
          rw [integral_const, probReal_univ, one_smul]
  rw [hasFiniteFirstYMoment_iff] at hμ
  refine ((hμ.const_mul (1 - m * α)).add
    (integrable_const (|h p₀| + Real.sqrt α + b * Real.sqrt α))).mono'
    hKh_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  simpa only [Pi.add_apply] using (hKh_bdd p).trans_eq (by ring)

/-- Stationarity of `pullbackJointLaw` under `jointSgdKernel`: for `0 < α ≤ L⁻¹`,
`(jointSgdKernel f P ξ α hξ) ∘ₘ ϖ_α = ϖ_α`. -/
theorem invariant_pullbackJointLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    ProbabilityTheory.Kernel.Invariant (jointSgdKernel f P ξ α hξ)
      (pullbackJointLaw f P π ξ α hinv) := by
  let K := jointSgdKernel f P ξ α hξ
  let ϖ := pullbackJointLaw f P π ξ α hinv
  have : IsProbabilityMeasure ϖ := isProbabilityMeasure_pullbackJointLaw hf hξ hb hα0 hαL hinv
  have hϖ_mom : HasFiniteFirstYMoment ϖ :=
    hasFiniteFirstYMoment_pullbackJointLaw hf hξ hb hα0 hαL hinv
  have hKϖ_mom : HasFiniteFirstYMoment (K ∘ₘ ϖ) :=
    hasFiniteFirstYMoment_comp_jointSgdKernel_one hf hξ hb hα0.le hαL hϖ_mom
  have hw0 : wJoint α 1 (K ∘ₘ ϖ) ϖ = 0 := by
    refine le_antisymm ?_ (wJoint_nonneg α 1 (K ∘ₘ ϖ) ϖ)
    rw [wJoint_def]
    refine Real.sSup_le ?_ le_rfl
    rintro r ⟨h, hh_meas, hh_lip, rfl⟩
    have hmα0 : 0 ≤ 1 - m * α := one_sub_mul_nonneg_of_obj hf hαL
    have hmα1 : 1 - m * α < 1 := by linarith [mul_pos hf.hm hα0]
    let R : ℝ := b / (m * Real.sqrt α)
    obtain ⟨z₀⟩ := MeasureTheory.Measure.nonempty_of_neZero π
    let p₀ : EuclideanSpace ℝ (Fin d) × Z := (0, z₀)
    let Kh : EuclideanSpace ℝ (Fin d) × Z → ℝ := fun p ↦ ∫ q, h q ∂(K p)
    have hKh_meas : Measurable Kh := hh_meas.stronglyMeasurable.integral_kernel.measurable
    have hK_step_int : ∀ (y : EuclideanSpace ℝ (Fin d)) (z : Z),
        Integrable (fun z' ↦ h (jointSgdStep f ξ α y z z')) (P z) := fun y z ↦
      Integrable.of_bound
        (hh_meas.comp (measurable_jointSgdStep ξ α y z)).aestronglyMeasurable
        (|h p₀| + Real.sqrt α + ‖scaledStepMap f α y + Real.sqrt α • ξ z‖)
        (Eventually.of_forall fun z' ↦ by
          have hcost : jointCost α 1 (jointSgdStep f ξ α y z z') p₀ ≤
              ‖scaledStepMap f α y + Real.sqrt α • ξ z‖ + Real.sqrt α := by
            rw [jointCost_def]; simp only [p₀, jointSgdStep_def, sub_zero, one_mul]
            split_ifs <;> linarith [Real.sqrt_nonneg α]
          rw [Real.norm_eq_abs]
          linarith [hh_lip (jointSgdStep f ξ α y z z') p₀,
            abs_sub_abs_le_abs_sub (h (jointSgdStep f ξ α y z z')) (h p₀)])
    have hKh_lip_y : ∀ (y y' : EuclideanSpace ℝ (Fin d)) (z : Z),
        |Kh (y, z) - Kh (y', z)| ≤ (1 - m * α) * ‖y - y'‖ := fun y y' z ↦ by
      have heq (u : EuclideanSpace ℝ (Fin d)) :
          Kh (u, z) = ∫ z', h (jointSgdStep f ξ α u z z') ∂(P z) := by
        change ∫ q, h q ∂(K (u, z)) = _; rw [jointSgdKernel_apply]
        exact integral_map (measurable_jointSgdStep ξ α u z).aemeasurable
          hh_meas.aestronglyMeasurable
      rw [heq y, heq y', ← integral_sub (hK_step_int y z) (hK_step_int y' z)]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ z', |h (jointSgdStep f ξ α y z z') - h (jointSgdStep f ξ α y' z z')| ∂(P z)
          ≤ ∫ _z', (1 - m * α) * ‖y - y'‖ ∂(P z) :=
            integral_mono ((hK_step_int y z).sub (hK_step_int y' z)).abs
              (integrable_const _) fun z' ↦ (hh_lip _ _).trans (by
                rw [jointCost_def]
                simp only [jointSgdStep_def, ↓reduceIte, mul_zero, add_zero,
                  add_sub_add_right_eq_sub]
                exact norm_scaledStepMap_sub_le hf hα0.le hαL y y')
        _ = (1 - m * α) * ‖y - y'‖ := by rw [integral_const, probReal_univ, one_smul]
    have hKϖ_h_int := integrable_of_jointCost_lip_inv hKϖ_mom hh_meas hh_lip
    have hϖ_h_int := integrable_of_jointCost_lip_inv hϖ_mom hh_meas hh_lip
    have hint_Kϖ : ∫ q, h q ∂(K ∘ₘ ϖ) = ∫ p, Kh p ∂ϖ := by
      rw [Measure.comp_eq_comp_const_apply] at hKϖ_h_int ⊢
      exact ProbabilityTheory.Kernel.integral_comp hKϖ_h_int
    have hm_lim : Measurable fun ω : ℤ → Z ↦ (pullbackLimit f ξ α ω, ω 0) :=
      (measurable_pullbackLimit hf hξ hb hα0 hαL).prodMk (measurable_pi_apply 0)
    have hϖ_map_int : Integrable (fun ω ↦ Kh (pullbackLimit f ξ α ω, ω 0))
        (twoSidedChainLaw P π hinv) :=
      (integrable_map_measure hKh_meas.aestronglyMeasurable hm_lim.aemeasurable).1
        (integrable_kernelEval_of_mom hf hξ hb hα0.le hαL hϖ_mom hh_meas hh_lip z₀)
    have hint_ϖ_Kh : ∫ p, Kh p ∂ϖ =
        ∫ ω, Kh (pullbackLimit f ξ α ω, ω 0) ∂(twoSidedChainLaw P π hinv) :=
      integral_map hm_lim.aemeasurable hKh_meas.aestronglyMeasurable
    have hbound_N : ∀ N : ℕ, |∫ q, h q ∂(K ∘ₘ ϖ) - ∫ p, h p ∂ϖ| ≤
        2 * R * (1 - m * α) ^ (N + 1) := fun N ↦ by
      let μN := approxJointLaw f P π ξ α hinv N
      let μN1 := approxJointLaw f P π ξ α hinv (N + 1)
      have hmN : Measurable fun ω : ℤ → Z ↦ (pullbackApprox f ξ α ω N, ω 0) :=
        (measurable_pullbackApprox f hξ α N).prodMk (measurable_pi_apply 0)
      have hmN1 : Measurable fun ω : ℤ → Z ↦ (pullbackApprox f ξ α ω (N + 1), ω 0) :=
        (measurable_pullbackApprox f hξ α (N + 1)).prodMk (measurable_pi_apply 0)
      have : IsProbabilityMeasure μN :=
        (Measure.isProbabilityMeasure_map_iff hmN.aemeasurable).mpr inferInstance
      have : IsProbabilityMeasure μN1 :=
        (Measure.isProbabilityMeasure_map_iff hmN1.aemeasurable).mpr inferInstance
      have hμN_mom := hasFiniteFirstYMoment_approxJointLaw hf P π hξ hb hα0 hαL hinv N
      have hμN1_mom := hasFiniteFirstYMoment_approxJointLaw hf P π hξ hb hα0 hαL hinv (N + 1)
      have hKμN_eq : K ∘ₘ μN = μN1 := comp_approxJointLaw_eq_succ f P π hξ α hinv N
      have hKμN_int : Integrable h (K ∘ₘ μN) := by
        rw [hKμN_eq]; exact integrable_of_jointCost_lip_inv hμN1_mom hh_meas hh_lip
      have hint_KμN : ∫ q, h q ∂(K ∘ₘ μN) = ∫ p, Kh p ∂μN := by
        rw [Measure.comp_eq_comp_const_apply] at hKμN_int ⊢
        exact ProbabilityTheory.Kernel.integral_comp hKμN_int
      have hμN_map_int : Integrable (fun ω ↦ Kh (pullbackApprox f ξ α ω N, ω 0))
          (twoSidedChainLaw P π hinv) :=
        (integrable_map_measure hKh_meas.aestronglyMeasurable hmN.aemeasurable).1
          (integrable_kernelEval_of_mom hf hξ hb hα0.le hαL hμN_mom hh_meas hh_lip z₀)
      have hterm1 : |∫ q, h q ∂(K ∘ₘ ϖ) - ∫ q, h q ∂μN1| ≤ R * (1 - m * α) ^ (N + 1) := by
        rw [← hKμN_eq, hint_Kϖ, hint_KμN, hint_ϖ_Kh]
        dsimp only [μN, approxJointLaw]
        rw [integral_map hmN.aemeasurable hKh_meas.aestronglyMeasurable,
          ← integral_sub hϖ_map_int hμN_map_int]
        refine abs_integral_le_integral_abs.trans
          ((integral_mono (hϖ_map_int.sub hμN_map_int).abs (integrable_const _) fun ω ↦ ?_).trans_eq
            (by rw [integral_const, probReal_univ, one_smul]))
        have h1 := hKh_lip_y (pullbackLimit f ξ α ω) (pullbackApprox f ξ α ω N) (ω 0)
        have h2 := norm_pullbackLimit_sub_pullbackApprox_le hf ξ hb hα0 hαL ω N
        refine h1.trans ((mul_le_mul_of_nonneg_left h2 hmα0).trans_eq ?_)
        rw [pow_succ']; ring
      have hϖ_ω_int : Integrable (fun ω ↦ h (pullbackLimit f ξ α ω, ω 0))
          (twoSidedChainLaw P π hinv) :=
        (integrable_map_measure hh_meas.aestronglyMeasurable hm_lim.aemeasurable).1 hϖ_h_int
      have hμN1_ω_int : Integrable (fun ω ↦ h (pullbackApprox f ξ α ω (N + 1), ω 0))
          (twoSidedChainLaw P π hinv) :=
        (integrable_map_measure hh_meas.aestronglyMeasurable hmN1.aemeasurable).1
          (integrable_of_jointCost_lip_inv hμN1_mom hh_meas hh_lip)
      have hterm2 : |∫ q, h q ∂μN1 - ∫ p, h p ∂ϖ| ≤ R * (1 - m * α) ^ (N + 1) := by
        change |∫ q, h q ∂(approxJointLaw f P π ξ α hinv (N + 1)) -
            ∫ p, h p ∂(pullbackJointLaw f P π ξ α hinv)| ≤ _
        rw [approxJointLaw, pullbackJointLaw_def,
          integral_map hmN1.aemeasurable hh_meas.aestronglyMeasurable,
          integral_map hm_lim.aemeasurable hh_meas.aestronglyMeasurable,
          ← integral_sub hμN1_ω_int hϖ_ω_int]
        refine abs_integral_le_integral_abs.trans
          ((integral_mono (hμN1_ω_int.sub hϖ_ω_int).abs (integrable_const _) fun ω ↦ ?_).trans_eq
            (by rw [integral_const, probReal_univ, one_smul]))
        have h1 := hh_lip (pullbackApprox f ξ α ω (N + 1), ω 0) (pullbackLimit f ξ α ω, ω 0)
        have hcost : jointCost α 1 (pullbackApprox f ξ α ω (N + 1), ω 0)
            (pullbackLimit f ξ α ω, ω 0) =
            ‖pullbackLimit f ξ α ω - pullbackApprox f ξ α ω (N + 1)‖ := by
          rw [jointCost_def, norm_sub_rev]; simp
        exact h1.trans (hcost ▸
          (norm_pullbackLimit_sub_pullbackApprox_le hf ξ hb hα0 hαL ω (N + 1)).trans_eq (by ring))
      exact (abs_sub_le _ _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
    have htend : Tendsto (fun N : ℕ ↦ 2 * R * (1 - m * α) ^ (N + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_pow_atTop_nhds_zero_of_lt_one hmα0 hmα1)).const_mul (2 * R)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound_N)
  exact eq_of_wJoint_eq_zero hα0 zero_lt_one hKϖ_mom hϖ_mom hw0

end PullbackLaw

/-! ### 3. Support and Uniqueness of Invariant Probability Measures -/

section Uniqueness

/-- Support bound: every probability measure invariant under `jointSgdKernel` for `0 < α ≤ L⁻¹`
is supported in the deterministic closed ball of radius `b / (m √α)`. -/
theorem ae_norm_le_of_invariant {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.Kernel.Invariant (jointSgdKernel f P ξ α hξ) μ) :
    ∀ᵐ p ∂μ, ‖p.1‖ ≤ b / (m * Real.sqrt α) := by
  let K := jointSgdKernel f P ξ α hξ
  let R : ℝ := b / (m * Real.sqrt α)
  have hmα0 : 0 ≤ 1 - m * α := one_sub_mul_nonneg_of_obj hf hαL
  have hmα1 : 1 - m * α < 1 := by linarith [mul_pos hf.hm hα0]
  have hS_null : ∀ {ε : ℝ}, 0 < ε → μ {p : EuclideanSpace ℝ (Fin d) × Z | R + ε < ‖p.1‖} = 0 := by
    intro ε hε
    let S : Set (EuclideanSpace ℝ (Fin d) × Z) := {p | R + ε < ‖p.1‖}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_fst)
    rcases eq_or_lt_of_le hmα0 with hmα_zero | hmα_pos
    · have hker0 : ∀ p : EuclideanSpace ℝ (Fin d) × Z, K p S = 0 := fun p ↦ by
        rw [show p = (p.1, p.2) from rfl, ← pow_one K, jointSgdKernel_pow_apply,
          Measure.map_apply ((measurable_scaledIter f hξ α p.1 1).prodMk
            (measurable_pi_apply 1)) hS_meas]
        have hpre : (fun ω : ℕ → Z ↦ (scaledIter f ξ α p.1 ω 1, ω 1)) ⁻¹' S = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false,
            iff_false, not_lt]
          have h1 := norm_scaledIter_le_geometric_add hf ξ hb hα0 hαL p.1 ω 1
          rw [← hmα_zero, pow_one, zero_mul, zero_add] at h1; linarith
        rw [hpre, measure_empty]
      have hinv1 : K ∘ₘ μ = μ := hμ.def
      rw [← hinv1, Measure.bind_apply hS_meas (Kernel.aemeasurable _)]; simp_rw [hker0]; simp
    · let A : ℕ → Set (EuclideanSpace ℝ (Fin d) × Z) :=
        fun k ↦ {p | ε / (1 - m * α) ^ k < ‖p.1‖}
      have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
        measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_fst)
      have hle_A : ∀ k : ℕ, μ S ≤ μ (A k) := fun k ↦ by
        have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × Z, (K ^ k) p S ≤ (A k).indicator 1 p := by
          intro p; by_cases hp : p ∈ A k
          · simp only [Set.indicator_of_mem hp, Pi.one_apply]
            exact (measure_mono (Set.subset_univ _)).trans (by simp)
          · simp only [Set.indicator_of_notMem hp, nonpos_iff_eq_zero]
            have hpow_pos : 0 < (1 - m * α) ^ k := pow_pos hmα_pos k
            have hmul_le : (1 - m * α) ^ k * ‖p.1‖ ≤ ε := by
              have hp_le : ‖p.1‖ ≤ ε / (1 - m * α) ^ k := not_lt.mp hp
              rwa [le_div_iff₀ hpow_pos, mul_comm] at hp_le
            rw [show p = (p.1, p.2) from rfl, jointSgdKernel_pow_apply,
              Measure.map_apply ((measurable_scaledIter f hξ α p.1 k).prodMk
                (measurable_pi_apply k)) hS_meas]
            have hpre : (fun ω : ℕ → Z ↦ (scaledIter f ξ α p.1 ω k, ω k)) ⁻¹' S = ∅ := by
              ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false,
                iff_false, not_lt]
              exact (norm_scaledIter_le_geometric_add hf ξ hb hα0 hαL p.1 ω k).trans (by linarith)
            rw [hpre, measure_empty]
        calc μ S = ((K ^ k : Kernel _ _) ∘ₘ μ) S := by rw [hμ.pow_comp k]
          _ = ∫⁻ p, (K ^ k) p S ∂μ := Measure.bind_apply hS_meas (Kernel.aemeasurable _)
          _ ≤ ∫⁻ p, (A k).indicator 1 p ∂μ := lintegral_mono hpt
          _ = μ (A k) := lintegral_indicator_one (hA_meas k)
      have hA_anti : Antitone A := fun i j hij p hp ↦ by
        simp only [A, Set.mem_ofPred_eq] at hp ⊢
        exact (div_le_div_of_nonneg_left hε.le (pow_pos hmα_pos j)
          (pow_le_pow_of_le_one hmα0 hmα1.le hij)).trans_lt hp
      have hA_inter : (⋂ k, A k) = ∅ := by
        ext p; simp only [Set.mem_iInter, A, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_forall, not_lt]
        have hp1_pos : 0 < ‖p.1‖ + 1 := by positivity
        obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hmα0 hmα1).eventually
          (gt_mem_nhds (div_pos hε hp1_pos))).exists
        refine ⟨k, ?_⟩
        have hpow_pos : 0 < (1 - m * α) ^ k := pow_pos hmα_pos k
        have h1 : (‖p.1‖ + 1) * (1 - m * α) ^ k < ε := by
          rwa [lt_div_iff₀ hp1_pos, mul_comm] at hk
        rw [le_div_iff₀ hpow_pos]; nlinarith [hpow_pos]
      have htend : Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (fun k ↦ (hA_meas k).nullMeasurableSet) hA_anti
          ⟨0, measure_ne_top μ _⟩
        rwa [hA_inter, measure_empty] at h
      exact le_bot_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend
        (Eventually.of_forall hle_A))
  rw [ae_iff]
  have hsub : {p : EuclideanSpace ℝ (Fin d) × Z | ¬ ‖p.1‖ ≤ b / (m * Real.sqrt α)} ⊆
      ⋃ n : ℕ, {p : EuclideanSpace ℝ (Fin d) × Z | R + 1 / ((n : ℝ) + 1) < ‖p.1‖} := fun p hp ↦ by
    simp only [Set.mem_ofPred_eq, not_le] at hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
    exact Set.mem_iUnion.mpr ⟨n, by simp only [Set.mem_ofPred_eq]; linarith⟩
  exact measure_mono_null hsub (measure_iUnion_null fun n ↦ hS_null (by positivity))

/-- Every probability measure invariant under `jointSgdKernel` for `0 < α ≤ L⁻¹` has finite
first `Y`-moment. -/
theorem hasFiniteFirstYMoment_of_invariant {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.Kernel.Invariant (jointSgdKernel f P ξ α hξ) μ) :
    HasFiniteFirstYMoment μ :=
  hasFiniteFirstYMoment_of_ae_norm_le (ae_norm_le_of_invariant hf hξ hb hα0 hαL hμ)

/-- Uniqueness of the invariant probability measure `π` for a uniformly ergodic Markov kernel
`P`. -/
theorem eq_pi_of_invariant {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {ν : Measure Z} [IsProbabilityMeasure ν] (hν : ProbabilityTheory.Kernel.Invariant P ν) :
    ν = π := by
  have hCZ0 : 0 ≤ C_Z := C_Z_nonneg hnoise
  ext s hs
  refine (measureReal_eq_measureReal_iff).mp ?_
  have hbound : ∀ k : ℕ, |ν.real s - π.real s| ≤ C_Z * ρ ^ k := fun k ↦ by
    have hm_meas : Measurable (fun z : Z ↦ ((P ^ k) z).real s) :=
      (Kernel.measurable_coe (P ^ k) hs).ennreal_toReal
    have hint1 : Integrable (fun z ↦ ((P ^ k) z).real s) ν :=
      Integrable.of_bound hm_meas.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans (by simp))
    have hint_eq : ∫ z, ((P ^ k) z).real s ∂ν = ν.real s := by
      have h1 : ENNReal.ofReal (∫ z, ((P ^ k) z).real s ∂ν) =
          ∫⁻ z, ENNReal.ofReal (((P ^ k) z).real s) ∂ν :=
        ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      have h2 : ∫⁻ z, ENNReal.ofReal (((P ^ k) z).real s) ∂ν = ∫⁻ z, (P ^ k) z s ∂ν :=
        lintegral_congr fun z ↦ by rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [h2, ← Measure.bind_apply hs (Kernel.aemeasurable _), hν.pow_comp k] at h1
      have h3 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)] at h3
    rw [show ν.real s - π.real s = ∫ z, (((P ^ k) z).real s - π.real s) ∂ν by
      rw [integral_sub hint1 (integrable_const _), hint_eq, integral_const, probReal_univ,
        one_smul]]
    refine abs_integral_le_integral_abs.trans
      ((integral_mono (hint1.sub (integrable_const _)).abs (integrable_const (C_Z * ρ ^ k))
        fun z ↦ by
          dsimp only [Pi.sub_apply]
          linarith [abs_measureReal_sub_le_half_tvDist (μ := (P ^ k) z) (ν := π) hs,
            hnoise.hTV k z]).trans_eq (by rw [integral_const, probReal_univ, one_smul]))
  have htend : Tendsto (fun k : ℕ ↦ C_Z * ρ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hnoise.hρ.1.le hnoise.hρ.2).const_mul C_Z
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound)))

/-- The `Z`-marginal of every `jointSgdKernel`-invariant probability measure equals `π`. -/
theorem map_snd_eq_of_invariant {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (α : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.Kernel.Invariant (jointSgdKernel f P ξ α hnoise.hξ_meas) μ) :
    μ.map Prod.snd = π := by
  have : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  refine eq_pi_of_invariant hnoise ?_
  change P ∘ₘ (μ.map Prod.snd) = μ.map Prod.snd
  have h1 := map_snd_comp_jointSgdKernel_pow f P ξ α hnoise.hξ_meas 1 μ
  simp only [pow_one] at h1; rw [← h1, hμ.def]

/-- Uniqueness of the invariant probability measure: for `0 < α ≤ blockContractAlpha m L C_Z ρ`,
every `jointSgdKernel`-invariant probability measure equals
`pullbackJointLaw f P π ξ α hnoise.hinv`. -/
theorem eq_pullbackJointLaw_of_invariant {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α : ℝ} (hα0 : 0 < α) (hαc : α ≤ blockContractAlpha m L C_Z ρ)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.Kernel.Invariant (jointSgdKernel f P ξ α hnoise.hξ_meas) μ) :
    μ = pullbackJointLaw f P π ξ α hnoise.hinv := by
  have hαL : α ≤ L⁻¹ := hαc.trans (blockContractAlpha_le_inv m L C_Z ρ)
  let ϖ := pullbackJointLaw f P π ξ α hnoise.hinv
  have : IsProbabilityMeasure ϖ :=
    isProbabilityMeasure_pullbackJointLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv
  have hϖ_inv :=
    invariant_pullbackJointLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv
  have hμ_mom := hasFiniteFirstYMoment_of_invariant hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hμ
  have hϖ_mom :=
    hasFiniteFirstYMoment_pullbackJointLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv
  let n : ℕ := Nat.ceil (blockContractT m / α)
  have hcontr := wJoint_comp_jointSgdKernel_pow_le hf hnoise hα0 hαc hμ_mom hϖ_mom
  rw [hμ.pow_comp n, hϖ_inv.pow_comp n] at hcontr
  exact eq_of_wJoint_eq_zero hα0 (blockContractKappa_pos b C_Z ρ) hμ_mom hϖ_mom
    (le_antisymm (by linarith) (wJoint_nonneg α (blockContractKappa b C_Z ρ) μ ϖ))

/-- Existence and uniqueness (`∃!`) of the invariant probability measure of `jointSgdKernel`
for `0 < α ≤ blockContractAlpha m L C_Z ρ`. -/
theorem existsUnique_invariant_jointSgdKernel {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α : ℝ} (hα0 : 0 < α) (hαc : α ≤ blockContractAlpha m L C_Z ρ) :
    ∃! μ : Measure (EuclideanSpace ℝ (Fin d) × Z),
      IsProbabilityMeasure μ ∧
        ProbabilityTheory.Kernel.Invariant (jointSgdKernel f P ξ α hnoise.hξ_meas) μ := by
  have hαL : α ≤ L⁻¹ := hαc.trans (blockContractAlpha_le_inv m L C_Z ρ)
  refine ⟨pullbackJointLaw f P π ξ α hnoise.hinv,
    ⟨isProbabilityMeasure_pullbackJointLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv,
      invariant_pullbackJointLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv⟩,
    fun μ ⟨hprob, hinv_μ⟩ ↦ ?_⟩
  let : IsProbabilityMeasure μ := hprob
  exact eq_pullbackJointLaw_of_invariant hf hnoise hα0 hαc hinv_μ

end Uniqueness

/-! ### 4. Unscaled Invariant Probability Measure `Π_α` -/

section UnscaledInvariant

/-- Inverse scaling map `(x, z) ↦ ((√α)⁻¹ • (x - x⋆), z)` sending the unscaled SGD state to the
scaled coordinate `(Y, Z)`. -/
def unscaleMap {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) :
    EuclideanSpace ℝ (Fin d) × Z → EuclideanSpace ℝ (Fin d) × Z :=
  fun p ↦ ((Real.sqrt α)⁻¹ • (p.1 - minimizer f), p.2)

/-- Unfolding formula for `unscaleMap`. -/
theorem unscaleMap_def {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × Z) :
    unscaleMap f α p = ((Real.sqrt α)⁻¹ • (p.1 - minimizer f), p.2) := by rfl

/-- Evaluation formula for `unscaleMap`. -/
@[simp]
theorem unscaleMap_apply {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : Z) :
    unscaleMap f α (x, z) = ((Real.sqrt α)⁻¹ • (x - minimizer f), z) := by rfl

/-- Measurability of `unscaleMap f α`. -/
@[fun_prop]
theorem measurable_unscaleMap {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) :
    Measurable (unscaleMap (Z := Z) f α) :=
  ((measurable_fst.sub measurable_const).const_smul (Real.sqrt α)⁻¹).prodMk measurable_snd

/-- Right-inverse identity `scaleMap f α (unscaleMap f α p) = p` for `α > 0`. -/
theorem scaleMap_unscaleMap {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {α : ℝ} (hα : 0 < α) (p : EuclideanSpace ℝ (Fin d) × Z) :
    scaleMap f α (unscaleMap f α p) = p := by
  have hsqrt : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  rw [scaleMap_def, unscaleMap_def]; ext1
  · simp only [smul_smul, mul_inv_cancel₀ hsqrt, one_smul, add_sub_cancel]
  · rfl

/-- Left-inverse identity `unscaleMap f α (scaleMap f α p) = p` for `α > 0`. -/
theorem unscaleMap_scaleMap {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {α : ℝ} (hα : 0 < α) (p : EuclideanSpace ℝ (Fin d) × Z) :
    unscaleMap f α (scaleMap f α p) = p := by
  have hsqrt : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  rw [unscaleMap_def, scaleMap_def]; ext1
  · simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsqrt, one_smul]
  · rfl

/-- Pushing forward `unscaledSgdKernel` along `unscaleMap f α` conjugates it to
`jointSgdKernel` for `α > 0`. -/
theorem map_unscaledSgdKernel_unscaleMap {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 < α) (hξ : Measurable ξ)
    (q : EuclideanSpace ℝ (Fin d) × Z) :
    (unscaledSgdKernel f P ξ α hξ q).map (unscaleMap f α) =
      jointSgdKernel f P ξ α hξ (unscaleMap f α q) := by
  have hsqrt_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hc : (Real.sqrt α)⁻¹ * α = Real.sqrt α := by
    calc (Real.sqrt α)⁻¹ * α = (Real.sqrt α)⁻¹ * (Real.sqrt α * Real.sqrt α) := by
          rw [Real.mul_self_sqrt hα.le]
      _ = Real.sqrt α := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
  rw [unscaledSgdKernel_apply, jointSgdKernel_apply,
    Measure.map_map (measurable_unscaleMap f α) (by fun_prop)]
  congr 1; funext z'
  simp only [Function.comp_apply, unscaleMap_def, jointSgdStep_def, scaledStepMap_def]
  ext1
  · dsimp only
    have hmin : minimizer f + Real.sqrt α • ((Real.sqrt α)⁻¹ • (q.1 - minimizer f)) = q.1 := by
      simp [smul_smul, mul_inv_cancel₀ hsqrt_ne]
    rw [hmin]
    simp only [sub_eq_add_neg, smul_add, smul_neg, smul_smul, hc]
    module
  · rfl

/-- Unique stationary probability measure `Π_α` of the unscaled joint SGD recursion on `ℝ^d × Z`,
defined as the pushforward of `ϖ_α` under `(y, z) ↦ (x⋆ + √α y, z)`. -/
def unscaledInvariantLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    Measure (EuclideanSpace ℝ (Fin d) × Z) :=
  (pullbackJointLaw f P π ξ α hinv).map (scaleMap f α)

/-- Unfolding formula for `unscaledInvariantLaw`. -/
theorem unscaledInvariantLaw_def {d : ℕ} {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    unscaledInvariantLaw f P π ξ α hinv =
      (pullbackJointLaw f P π ξ α hinv).map (scaleMap f α) := by rfl

/-- `unscaledInvariantLaw` is a probability measure for `0 < α ≤ L⁻¹`. -/
theorem isProbabilityMeasure_unscaledInvariantLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    IsProbabilityMeasure (unscaledInvariantLaw f P π ξ α hinv) := by
  have := isProbabilityMeasure_pullbackJointLaw hf hξ hb hα0 hαL hinv
  rw [unscaledInvariantLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_scaleMap f α).aemeasurable).mpr inferInstance

/-- The `Z`-marginal of `unscaledInvariantLaw` equals `π`. -/
theorem map_snd_unscaledInvariantLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    (unscaledInvariantLaw f P π ξ α hinv).map Prod.snd = π := by
  rw [unscaledInvariantLaw_def, Measure.map_map measurable_snd (measurable_scaleMap f α)]
  have hcomp : Prod.snd ∘ (scaleMap (Z := Z) f α) = Prod.snd := by
    funext p; simp [scaleMap_def]
  rw [hcomp]; exact map_snd_pullbackJointLaw hf hξ hb hα0 hαL hinv

/-- Pulling `unscaledInvariantLaw` back along `unscaleMap f α` recovers `pullbackJointLaw`. -/
theorem map_unscaleMap_unscaledInvariantLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 < α)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    (unscaledInvariantLaw f P π ξ α hinv).map (unscaleMap f α) =
      pullbackJointLaw f P π ξ α hinv := by
  rw [unscaledInvariantLaw_def, Measure.map_map (measurable_unscaleMap f α)
    (measurable_scaleMap f α), show (unscaleMap (Z := Z) f α) ∘ (scaleMap f α) = id from
    funext (unscaleMap_scaleMap f hα), Measure.map_id]

private lemma bind_map_of_kernel_conj {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ₁ : Kernel α α) (κ₂ : Kernel β β) (φ : α → β) (hφ : Measurable φ) (μ : Measure α)
    (hconj : ∀ a, (κ₁ a).map φ = κ₂ (φ a)) :
    κ₂ ∘ₘ (μ.map φ) = (κ₁ ∘ₘ μ).map φ := by
  rw [Measure.bind_map hφ.aemeasurable (Kernel.aemeasurable _), Measure.map_comp _ _ hφ]
  refine Measure.bind_congr_right (Eventually.of_forall fun a ↦ ?_)
  rw [Kernel.map_apply _ hφ]; exact (hconj a).symm

/-- Invariance of `unscaledInvariantLaw` under `unscaledSgdKernel`. -/
theorem invariant_unscaledInvariantLaw {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    (hinv : ProbabilityTheory.Kernel.Invariant P π) :
    ProbabilityTheory.Kernel.Invariant (unscaledSgdKernel f P ξ α hξ)
      (unscaledInvariantLaw f P π ξ α hinv) := by
  change unscaledSgdKernel f P ξ α hξ ∘ₘ unscaledInvariantLaw f P π ξ α hinv =
    unscaledInvariantLaw f P π ξ α hinv
  rw [unscaledInvariantLaw_def, bind_map_of_kernel_conj (jointSgdKernel f P ξ α hξ)
      (unscaledSgdKernel f P ξ α hξ) (scaleMap f α) (measurable_scaleMap f α)
      (pullbackJointLaw f P π ξ α hinv) (map_jointSgdKernel_scaleMap f P ξ hα0.le hξ),
    (invariant_pullbackJointLaw hf hξ hb hα0 hαL hinv).def]

/-- Uniqueness of the invariant probability measure of `unscaledSgdKernel`: for
`0 < α ≤ blockContractAlpha m L C_Z ρ`, every `unscaledSgdKernel`-invariant probability measure
equals `unscaledInvariantLaw f P π ξ α hnoise.hinv`. -/
theorem eq_unscaledInvariantLaw_of_invariant {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α : ℝ} (hα0 : 0 < α) (hαc : α ≤ blockContractAlpha m L C_Z ρ)
    {ν : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsProbabilityMeasure ν]
    (hν : ProbabilityTheory.Kernel.Invariant (unscaledSgdKernel f P ξ α hnoise.hξ_meas) ν) :
    ν = unscaledInvariantLaw f P π ξ α hnoise.hinv := by
  have : IsProbabilityMeasure (ν.map (unscaleMap f α)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_unscaleMap f α).aemeasurable).mpr inferInstance
  have hpull_inv : ProbabilityTheory.Kernel.Invariant (jointSgdKernel f P ξ α hnoise.hξ_meas)
      (ν.map (unscaleMap f α)) := by
    change jointSgdKernel f P ξ α hnoise.hξ_meas ∘ₘ (ν.map (unscaleMap f α)) =
      ν.map (unscaleMap f α)
    rw [bind_map_of_kernel_conj (unscaledSgdKernel f P ξ α hnoise.hξ_meas)
        (jointSgdKernel f P ξ α hnoise.hξ_meas) (unscaleMap f α) (measurable_unscaleMap f α) ν
        (map_unscaledSgdKernel_unscaleMap f P ξ hα0 hnoise.hξ_meas),
      hν.def]
  have hpush := congrArg (Measure.map (scaleMap f α))
    (eq_pullbackJointLaw_of_invariant hf hnoise hα0 hαc hpull_inv)
  rwa [Measure.map_map (measurable_scaleMap f α) (measurable_unscaleMap f α),
    show scaleMap (Z := Z) f α ∘ unscaleMap f α = id from funext (scaleMap_unscaleMap f hα0),
    Measure.map_id] at hpush

/-- Existence and uniqueness (`∃!`) of the stationary probability measure `Π_α` of the unscaled
joint SGD recursion. -/
theorem existsUnique_invariant_unscaledSgdKernel {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α : ℝ} (hα0 : 0 < α) (hαc : α ≤ blockContractAlpha m L C_Z ρ) :
    ∃! ν : Measure (EuclideanSpace ℝ (Fin d) × Z),
      IsProbabilityMeasure ν ∧
        ProbabilityTheory.Kernel.Invariant (unscaledSgdKernel f P ξ α hnoise.hξ_meas) ν := by
  have hαL : α ≤ L⁻¹ := hαc.trans (blockContractAlpha_le_inv m L C_Z ρ)
  refine ⟨unscaledInvariantLaw f P π ξ α hnoise.hinv,
    ⟨isProbabilityMeasure_unscaledInvariantLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv,
      invariant_unscaledInvariantLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv⟩,
    fun ν ⟨hprob, hinv_ν⟩ ↦ ?_⟩
  let : IsProbabilityMeasure ν := hprob
  exact eq_unscaledInvariantLaw_of_invariant hf hnoise hα0 hαc hinv_ν

end UnscaledInvariant

end Papers.arxiv_2609_39144
