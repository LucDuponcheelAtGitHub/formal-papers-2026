module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.ColoredDrift
public import TauCeti.Probability.MarkovChain.MarkovProperty

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Component-Size Projection and Coupling-Time Tail Bound

This module constructs the canonical discrete-time Markov trajectory law `coloredChainLaw` on
colored cladograms $\widetilde{\mathcal{C}}_n$ (`ColoredCladogram n`) started from
$\mathrm{AddColors}(x)$, defines the $3$-color hitting time $T$ (`coloredStoppingTime`), proves
that the component-size projection $X_t \mapsto (F_1(X_t), \dots, F_n(X_t))$ (`ColorSizeVec n`) is
an autonomous Markov chain whose law — and hence the law of $T$ — is independent of the initial
cladogram $x \in \mathcal{C}_n$, and establishes the stopped-drift inequality and the tail bound
$\mathbb{P}(T > \beta n^2) \le 1 / \beta$ for every integer $\beta \ge 1$.

## Main declarations

- `stochasticMatrixKernel`, `coloredKernel`, `coloredChainLaw`, `coloredStoppingTime`,
  `ae_absorbed_coloredChainLaw`, `coe_lt_coloredStoppingTime_ae_iff`:
  Markov kernel and trajectory law on `ColoredCladogram n`, hitting time of $3$ active colors,
  and pathwise as well as almost-sure absorption characterizations.
- `ColorSizeVec`, `ColoredCladogram.toColorSizeVec`, `initColorSizeVec`, `colorSizeMatrix`,
  `isStochasticMatrix_colorSizeMatrix`, `sum_coloredMatrix_toColorSizeVec_eq`,
  `colorSizeKernel`, `colorSizeChainLaw`, `coloredChainLaw_map_toColorSizeVec`,
  `coloredChainLaw_map_coloredStoppingTime_eq`, `coloredChainLaw_coloredStoppingTime_gt_eq`:
  projected Markov chain on component-size vectors and independence of the law of $T$ from the
  initial cladogram $x \in \mathcal{C}_n$.
- `stoppedColoredAt`, `stoppedColoredAt_ae_eq`, `integral_phi_succ_sub_eq_expectedPhiDrift`,
  `integral_stoppedPhi_succ_sub_eq_setIntegral`,
  `real_coloredStoppingTime_gt_le_integral_stoppedPhi_sub`, `coloredStoppingTime_tail_le_inv`:
  stopped process $X_{t \wedge T}$, one-step drift expectation identities, and the $1 / \beta$
  tail bound at $\beta n^2$ steps.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`):
- Section 2.3 (lines 2210–2216): `coloredStoppingTime`.
- Section 3.1 (`Projection on component sizes`, lines 2232–2250): `ColorSizeVec`,
  `ColoredCladogram.toColorSizeVec`, `initColorSizeVec`, `colorSizeMatrix`,
  `isStochasticMatrix_colorSizeMatrix`, `sum_coloredMatrix_toColorSizeVec_eq`,
  `colorSizeChainLaw`, `coloredChainLaw_map_toColorSizeVec`,
  `coloredChainLaw_map_coloredStoppingTime_eq`, `coloredChainLaw_coloredStoppingTime_gt_eq`.
- Section 3.3 (`\label{s: bounding the coupling time}`, Lemma 3.2 `\label{lem: drift into proba}`,
  Equation (3.5) `\label{eq: eq inter in lem: drift into proba for each t}`, lines 2335–2355):
  `stoppedColoredAt`, `real_coloredStoppingTime_gt_le_integral_stoppedPhi_sub`,
  `coloredStoppingTime_tail_le_inv`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Finset Matrix NNReal Nat
open Finset Filter MeasureTheory PhylogeneticTree ProbabilityTheory SimpleGraph TauCeti.Probability

namespace Papers.arxiv_2609_16955

/-! ### 1. Finite Stochastic-Matrix Kernels, `coloredChainLaw`, and `coloredStoppingTime` -/

/-- Discrete measurable space structure on `ColoredCladogram n`. -/
instance instMeasurableSpaceColoredCladogram (n : ℕ) :
    MeasurableSpace (ColoredCladogram n) := ⊤

/-- Every subset of `ColoredCladogram n` is measurable. -/
instance instDiscreteMeasurableSpaceColoredCladogram (n : ℕ) :
    DiscreteMeasurableSpace (ColoredCladogram n) := ⟨fun _ ↦ trivial⟩

/-- Markov kernel on a finite discrete measurable space associated with a row-stochastic real
matrix `P`. -/
noncomputable def stochasticMatrixKernel {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ}
    (_hP : IsStochasticMatrix P) : Kernel S S where
  toFun s := ∑ x : S, ENNReal.ofReal (P s x) • Measure.dirac x
  measurable' := measurable_of_countable _

/-- Evaluation of `stochasticMatrixKernel hP s` on an arbitrary set `A`. -/
theorem stochasticMatrixKernel_apply {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (s : S) (A : Set S) :
    stochasticMatrixKernel hP s A =
      ∑ x : S, ENNReal.ofReal (P s x) * A.indicator 1 x := by
  simp [stochasticMatrixKernel]

/-- Singleton mass of `stochasticMatrixKernel hP s` at `x`. -/
@[simp]
theorem stochasticMatrixKernel_apply_singleton {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (s x : S) :
    stochasticMatrixKernel hP s {x} = ENNReal.ofReal (P s x) := by
  classical
  rw [stochasticMatrixKernel_apply]
  have hterm : ∀ y : S,
      ENNReal.ofReal (P s y) * ({x} : Set S).indicator 1 y =
        if y = x then ENNReal.ofReal (P s y) else 0 := fun y ↦ by
    by_cases hyx : y = x <;> simp [hyx]
  simp_rw [hterm]
  simp

/-- `stochasticMatrixKernel hP` is a Markov kernel whenever `hP` is row-stochastic. -/
instance instIsMarkovKernelStochasticMatrixKernel {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) : IsMarkovKernel (stochasticMatrixKernel hP) where
  isProbabilityMeasure s := ⟨by
    rw [stochasticMatrixKernel_apply]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hP.nonneg s x, hP.row_sum s, ENNReal.ofReal_one]⟩

/-- Real-valued singleton mass of `stochasticMatrixKernel hP s` at `x`. -/
@[simp]
theorem stochasticMatrixKernel_real_singleton {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (s x : S) :
    (stochasticMatrixKernel hP s).real {x} = P s x := by
  rw [Measure.real, stochasticMatrixKernel_apply_singleton, ENNReal.toReal_ofReal (hP.nonneg s x)]

/-- Bochner integral against `stochasticMatrixKernel hP s` on a finite state space. -/
theorem integral_stochasticMatrixKernel {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (s : S) (g : S → ℝ) :
    ∫ x, g x ∂(stochasticMatrixKernel hP s) = ∑ x : S, P s x * g x := by
  rw [integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

/-- Exact characterization of kernel pushforward `(stochasticMatrixKernel hP s).map f =
stochasticMatrixKernel hQ (f s)` in terms of fiberwise row sums. -/
theorem stochasticMatrixKernel_map_eq_iff {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace T] [DiscreteMeasurableSpace T]
    {P : Matrix S S ℝ} {Q : Matrix T T ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q) (f : S → T) (s : S) :
    (stochasticMatrixKernel hP s).map f = stochasticMatrixKernel hQ (f s) ↔
      ∀ t : T, (∑ x : S, if f x = t then P s x else 0) = Q (f s) t := by
  have hf : Measurable f := measurable_of_countable f
  have hnonneg : ∀ t : T, 0 ≤ ∑ x : S, if f x = t then P s x else 0 := fun t ↦
    Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hP.nonneg s x; norm_num]
  have hpoint : ∀ t : T,
      ((stochasticMatrixKernel hP s).map f) {t} =
        ENNReal.ofReal (∑ x : S, if f x = t then P s x else 0) := by
    intro t
    rw [Measure.map_apply hf (DiscreteMeasurableSpace.forall_measurableSet _),
      stochasticMatrixKernel_apply,
      ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by split_ifs <;> [exact hP.nonneg s x; norm_num]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hfx : f x = t <;> simp [Set.mem_preimage, hfx]
  constructor
  · intro hmap t
    have ht := congrArg (fun μ : Measure T ↦ μ.real {t}) hmap
    rw [Measure.real, Measure.real, hpoint t, stochasticMatrixKernel_apply_singleton,
      ENNReal.toReal_ofReal (hnonneg t), ENNReal.toReal_ofReal (hQ.nonneg (f s) t)] at ht
    exact ht
  · intro hsum
    refine Measure.ext_of_singleton fun t ↦ ?_
    rw [hpoint t, stochasticMatrixKernel_apply_singleton, hsum t]

/-- One-step Markov transition kernel on `ColoredCladogram n` ($n \ge 4$). -/
noncomputable def coloredKernel {n : ℕ} (hn : 4 ≤ n) :
    Kernel (ColoredCladogram n) (ColoredCladogram n) :=
  stochasticMatrixKernel (isStochasticMatrix_coloredMatrix hn)

/-- `coloredKernel hn` is a Markov kernel. -/
instance instIsMarkovKernelColoredKernel {n : ℕ} (hn : 4 ≤ n) :
    IsMarkovKernel (coloredKernel hn) :=
  instIsMarkovKernelStochasticMatrixKernel (isStochasticMatrix_coloredMatrix hn)

/-- Canonical trajectory law on `ℕ → ColoredCladogram n` started at `addColors hn x` and driven
by `coloredKernel hn`. -/
noncomputable def coloredChainLaw {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    Measure (ℕ → ColoredCladogram n) :=
  markovChainLaw (Measure.dirac (addColors hn x)) (coloredKernel hn)

/-- `coloredChainLaw hn x` is a probability measure. -/
instance instIsProbabilityMeasureColoredChainLaw {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    IsProbabilityMeasure (coloredChainLaw hn x) := by
  unfold coloredChainLaw
  infer_instance

/-- First time $T \in \mathbb{N} \cup \{\infty\}$ at which a trajectory `ω : ℕ → ColoredCladogram n`
reaches $3$ active colors. -/
noncomputable def coloredStoppingTime {n : ℕ} (ω : ℕ → ColoredCladogram n) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | (ω t).numColors = 3})

/-- Definitional unfolding of `coloredStoppingTime`. -/
theorem coloredStoppingTime_def {n : ℕ} (ω : ℕ → ColoredCladogram n) :
    coloredStoppingTime ω = sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | (ω t).numColors = 3}) := rfl

/-- Pathwise characterization of `coloredStoppingTime ω ≤ t`: the trajectory visits a $3$-color
state at some time $s \le t$. -/
theorem coloredStoppingTime_le_coe_iff {n : ℕ} (ω : ℕ → ColoredCladogram n) (t : ℕ) :
    coloredStoppingTime ω ≤ (t : ℕ∞) ↔ ∃ s ≤ t, (ω s).numColors = 3 := by
  rw [coloredStoppingTime_def]
  constructor
  · intro hle
    by_contra! hno
    have hge : ((t + 1 : ℕ) : ℕ∞) ≤
        sInf ((Nat.cast : ℕ → ℕ∞) '' {s : ℕ | (ω s).numColors = 3}) := by
      refine le_sInf ?_
      rintro _ ⟨s, hs3, rfl⟩
      have hgt : t < s := Nat.lt_of_not_ge fun hst ↦ hno s hst hs3
      exact Nat.cast_le.mpr hgt
    have hlt : (t : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self t)
    exact not_lt_of_ge (hge.trans hle) hlt
  · rintro ⟨s, hst, hs3⟩
    exact (sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → ℕ∞) hs3)).trans (Nat.cast_le.mpr hst)

/-- Pathwise characterization of `(t : ℕ∞) < coloredStoppingTime ω`: every state up to time $t$
has at least $4$ active colors. -/
theorem coe_lt_coloredStoppingTime_iff {n : ℕ} (ω : ℕ → ColoredCladogram n) (t : ℕ) :
    (t : ℕ∞) < coloredStoppingTime ω ↔ ∀ s ≤ t, 4 ≤ (ω s).numColors := by
  rw [← not_le, coloredStoppingTime_le_coe_iff]
  push Not
  refine forall₂_congr fun s _ ↦ ?_
  have h3 : 3 ≤ (ω s).numColors := (ω s).three_le_numColors
  omega

/-- Whenever `coloredStoppingTime ω ≤ (t : ℕ∞)`, its `toNat` value is at most $t$ and realizes a
$3$-color state. -/
theorem toNat_coloredStoppingTime_spec {n : ℕ} {ω : ℕ → ColoredCladogram n} {t : ℕ}
    (ht : coloredStoppingTime ω ≤ (t : ℕ∞)) :
    (coloredStoppingTime ω).toNat ≤ t ∧ (ω (coloredStoppingTime ω).toNat).numColors = 3 := by
  have hne_top : coloredStoppingTime ω ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top t) ht
  have hcoe : ((coloredStoppingTime ω).toNat : ℕ∞) = coloredStoppingTime ω :=
    ENat.natCast_toNat hne_top
  have hle : (coloredStoppingTime ω).toNat ≤ t := by
    exact_mod_cast hcoe.le.trans ht
  refine ⟨hle, ?_⟩
  obtain ⟨s, hs_le, hs3⟩ := (coloredStoppingTime_le_coe_iff ω (coloredStoppingTime ω).toNat).mp
    hcoe.symm.le
  have hlt_not : ¬ ((s : ℕ∞) < coloredStoppingTime ω) :=
    not_lt_of_ge (sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → ℕ∞) hs3))
  have hs_eq : s = (coloredStoppingTime ω).toNat := by
    have hge : (coloredStoppingTime ω).toNat ≤ s := by
      rw [← hcoe] at hlt_not
      exact Nat.le_of_not_lt fun h ↦ hlt_not (Nat.cast_lt.mpr h)
    omega
  rwa [← hs_eq]

private lemma measurableSet_coloredStoppingTime_le {n : ℕ} (t : ℕ) :
    MeasurableSet {ω : ℕ → ColoredCladogram n | coloredStoppingTime ω ≤ (t : ℕ∞)} := by
  have heq : {ω : ℕ → ColoredCladogram n | coloredStoppingTime ω ≤ (t : ℕ∞)} =
      ⋃ s ∈ Finset.range (t + 1), {ω : ℕ → ColoredCladogram n | (ω s).numColors = 3} := by
    ext ω
    simp only [Set.mem_ofPred_eq, coloredStoppingTime_le_coe_iff, Set.mem_iUnion,
      Finset.mem_range, Nat.lt_succ_iff, exists_prop]
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun s _ ↦ ?_
  exact (DiscreteMeasurableSpace.forall_measurableSet
    {X : ColoredCladogram n | X.numColors = 3}).preimage (measurable_pi_apply s)

private lemma measurableSet_coloredStoppingTime_eq_coe {n : ℕ} (t : ℕ) :
    MeasurableSet {ω : ℕ → ColoredCladogram n | coloredStoppingTime ω = (t : ℕ∞)} := by
  cases t with
  | zero =>
      have heq : {ω : ℕ → ColoredCladogram n | coloredStoppingTime ω = ((0 : ℕ) : ℕ∞)} =
          {ω : ℕ → ColoredCladogram n | coloredStoppingTime ω ≤ ((0 : ℕ) : ℕ∞)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero]
      rw [heq]
      exact measurableSet_coloredStoppingTime_le 0
  | succ s =>
      have heq : {ω : ℕ → ColoredCladogram n | coloredStoppingTime ω = ((s + 1 : ℕ) : ℕ∞)} =
          {ω : ℕ → ColoredCladogram n | coloredStoppingTime ω ≤ ((s + 1 : ℕ) : ℕ∞)} \
            {ω : ℕ → ColoredCladogram n | coloredStoppingTime ω ≤ (s : ℕ∞)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
        constructor
        · intro h
          rw [h]
          exact ⟨le_rfl, Nat.cast_lt.mpr (Nat.lt_succ_self s)⟩
        · rintro ⟨hle, hgt⟩
          cases hT : coloredStoppingTime ω with
          | top =>
              rw [hT] at hle
              exact absurd hle (not_le_of_gt (ENat.natCast_lt_top _))
          | coe k =>
              rw [hT] at hle hgt
              have hk1 : k ≤ s + 1 := Nat.cast_le.mp hle
              have hk2 : s < k := Nat.cast_lt.mp hgt
              exact congrArg Nat.cast (by omega : k = s + 1)
      rw [heq]
      exact (measurableSet_coloredStoppingTime_le (s + 1)).diff
        (measurableSet_coloredStoppingTime_le s)

/-- `coloredStoppingTime` is measurable with respect to the product $\sigma$-algebra on
`ℕ → ColoredCladogram n`. -/
@[fun_prop]
theorem measurable_coloredStoppingTime {n : ℕ} :
    Measurable (coloredStoppingTime (n := n)) := by
  refine measurable_to_countable' fun a ↦ ?_
  cases a with
  | top =>
      have heq : coloredStoppingTime (n := n) ⁻¹' {⊤} =
          (⋃ t : ℕ, {ω : ℕ → ColoredCladogram n | coloredStoppingTime ω ≤ (t : ℕ∞)})ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq, not_exists]
        cases hT : coloredStoppingTime ω with
        | top => simp
        | coe t =>
            simp only [ENat.natCast_ne_top, false_iff, not_forall, not_not]
            exact ⟨t, le_rfl⟩
      rw [heq]
      exact (MeasurableSet.iUnion measurableSet_coloredStoppingTime_le).compl
  | coe t =>
      exact measurableSet_coloredStoppingTime_eq_coe t

/-- Measurability of the tail event `{(t : ℕ∞) < coloredStoppingTime ω}`. -/
theorem measurableSet_coe_lt_coloredStoppingTime {n : ℕ} (t : ℕ) :
    MeasurableSet {ω : ℕ → ColoredCladogram n | (t : ℕ∞) < coloredStoppingTime ω} := by
  have heq : {ω : ℕ → ColoredCladogram n | (t : ℕ∞) < coloredStoppingTime ω} =
      {ω : ℕ → ColoredCladogram n | coloredStoppingTime ω ≤ (t : ℕ∞)}ᶜ := by
    ext ω
    simp
  rw [heq]
  exact (measurableSet_coloredStoppingTime_le t).compl

private lemma coloredKernel_compl_eq_zero_of_numColors_eq_three {n : ℕ} (hn : 4 ≤ n)
    {X : ColoredCladogram n} (h3 : X.numColors = 3) :
    coloredKernel hn X {Y : ColoredCladogram n | Y ≠ X} = 0 := by
  rw [coloredKernel, stochasticMatrixKernel_apply]
  have hnot4 : ¬ 4 ≤ X.numColors := by omega
  refine Finset.sum_eq_zero fun Y _ ↦ ?_
  by_cases hYX : Y = X
  · simp [hYX]
  · have hzero : coloredMatrix n X Y = 0 := by
      rw [coloredMatrix_apply, coloredStepProb_of_not_four_le hnot4, ite_eq_right (Ne.symm hYX)]
    rw [hzero]
    simp

private lemma coloredChainLaw_step_neq_of_numColors_eq_three {n : ℕ} (hn : 4 ≤ n)
    (x : CladogramN n) (s : ℕ) :
    coloredChainLaw hn x {ω | (ω s).numColors = 3 ∧ ω (s + 1) ≠ ω s} = 0 := by
  let B : Set (ColoredCladogram n × ColoredCladogram n) :=
    {p | p.1.numColors = 3 ∧ p.2 ≠ p.1}
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hmp : Measurable fun ω : ℕ → ColoredCladogram n ↦ (ω s, ω (s + 1)) :=
    (measurable_pi_apply s).prodMk (measurable_pi_apply (s + 1))
  have hpre : {ω : ℕ → ColoredCladogram n | (ω s).numColors = 3 ∧ ω (s + 1) ≠ ω s} =
      (fun ω ↦ (ω s, ω (s + 1))) ⁻¹' B := rfl
  rw [hpre, ← Measure.map_apply hmp hB, coloredChainLaw, markovChainLaw_map_pair_succ,
    Measure.compProd_apply hB]
  have hsec : ∀ X : ColoredCladogram n, coloredKernel hn X (Prod.mk X ⁻¹' B) = 0 := by
    intro X
    by_cases h3 : X.numColors = 3
    · have hset : Prod.mk X ⁻¹' B = {Y : ColoredCladogram n | Y ≠ X} := by
        ext Y
        simp [B, h3]
      rw [hset]
      exact coloredKernel_compl_eq_zero_of_numColors_eq_three hn h3
    · have hset : Prod.mk X ⁻¹' B = ∅ := by
        ext Y
        simp [B, h3]
      simp [hset]
  simp [hsec]

/-- Under `coloredChainLaw hn x`, almost surely the trajectory is absorbed as soon as it reaches
$3$ active colors. -/
theorem ae_absorbed_coloredChainLaw {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    ∀ᵐ ω ∂(coloredChainLaw hn x),
      ∀ ⦃s u : ℕ⦄, s ≤ u → (ω s).numColors = 3 → ω u = ω s := by
  have hstep : ∀ᵐ ω ∂(coloredChainLaw hn x),
      ∀ s : ℕ, (ω s).numColors = 3 → ω (s + 1) = ω s := by
    rw [ae_all_iff]
    intro s
    rw [ae_iff]
    have heq : {ω : ℕ → ColoredCladogram n | ¬ ((ω s).numColors = 3 → ω (s + 1) = ω s)} =
        {ω : ℕ → ColoredCladogram n | (ω s).numColors = 3 ∧ ω (s + 1) ≠ ω s} := by
      ext ω
      simp [not_imp]
    rw [heq]
    exact coloredChainLaw_step_neq_of_numColors_eq_three hn x s
  filter_upwards [hstep] with ω hω s u hsu hs3
  induction u, hsu using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
      have hk3 : (ω k).numColors = 3 := ih ▸ hs3
      exact (hω k hk3).trans ih

/-- Almost everywhere under `coloredChainLaw hn x`, `(t : ℕ∞) < coloredStoppingTime ω` holds if
and only if `4 ≤ (ω t).numColors`. -/
theorem coe_lt_coloredStoppingTime_ae_iff {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) (t : ℕ) :
    ∀ᵐ ω ∂(coloredChainLaw hn x),
      ((t : ℕ∞) < coloredStoppingTime ω ↔ 4 ≤ (ω t).numColors) := by
  filter_upwards [ae_absorbed_coloredChainLaw hn x] with ω habs
  rw [coe_lt_coloredStoppingTime_iff]
  refine ⟨fun h ↦ h t le_rfl, fun ht4 s hst ↦ ?_⟩
  have h3 : 3 ≤ (ω s).numColors := (ω s).three_le_numColors
  by_contra hnot4
  have hs3 : (ω s).numColors = 3 := by omega
  have heq : ω t = ω s := habs hst hs3
  rw [heq, hs3] at ht4
  omega

/-! ### 2. Component-Size Projection and Independence of $T$ from Initial Cladogram -/

/-- State space of component-size vectors $(F_1, \dots, F_n)$ supported on $\{1, \dots, n\}$ with
total leaf sum $n$ and at least $3$ non-zero entries. -/
@[ext]
structure ColorSizeVec (n : ℕ) where
  /-- Leaf count $F_i$ of color $i$. -/
  size : ℕ → ℕ
  /-- Colors outside $\{1, \dots, n\}$ have size $0$. -/
  size_eq_zero_of_notMem : ∀ i ∉ Finset.Icc 1 n, size i = 0
  /-- Total leaf count across $\{1, \dots, n\}$ equals $n$. -/
  sum_size : ∑ i ∈ Finset.Icc 1 n, size i = n
  /-- At least three colors in $\{1, \dots, n\}$ have strictly positive size. -/
  three_le_card_pos : 3 ≤ #((Finset.Icc 1 n).filter fun i ↦ 0 < size i)

namespace ColorSizeVec

/-- Active color set $\{i \in \{1, \dots, n\} \mid F_i > 0\}$ of a component-size vector. -/
def activeColors {n : ℕ} (F : ColorSizeVec n) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun i ↦ 0 < F.size i

/-- Number of active colors $C(F) = |\{i \in \{1, \dots, n\} \mid F_i > 0\}|$. -/
def numActive {n : ℕ} (F : ColorSizeVec n) : ℕ :=
  #F.activeColors

/-- Every `ColorSizeVec n` has at least $3$ active colors. -/
theorem three_le_numActive {n : ℕ} (F : ColorSizeVec n) : 3 ≤ F.numActive :=
  F.three_le_card_pos

/-- Every `ColorSizeVec n` has at most $n$ active colors. -/
theorem numActive_le {n : ℕ} (F : ColorSizeVec n) : F.numActive ≤ n := by
  calc F.numActive ≤ #(Finset.Icc 1 n) := Finset.card_filter_le _ _
    _ = n := by simp

/-- Every coordinate `F.size i` is at most $n$. -/
theorem size_le {n : ℕ} (F : ColorSizeVec n) (i : ℕ) : F.size i ≤ n := by
  by_cases hi : i ∈ Finset.Icc 1 n
  · calc F.size i ≤ ∑ j ∈ Finset.Icc 1 n, F.size j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      _ = n := F.sum_size
  · simp [F.size_eq_zero_of_notMem i hi]

/-- `ColorSizeVec n` is finite for every $n$. -/
instance instFinite (n : ℕ) : Finite (ColorSizeVec n) := by
  refine Finite.of_injective
    (fun (F : ColorSizeVec n) (i : {a : ℕ // a ∈ Finset.Icc 1 n}) ↦
      (⟨F.size i.1, Nat.lt_succ_of_le (F.size_le i.1)⟩ : Fin (n + 1))) ?_
  intro F G h
  ext i
  by_cases hi : i ∈ Finset.Icc 1 n
  · exact Fin.mk.inj (congrFun h ⟨i, hi⟩)
  · rw [F.size_eq_zero_of_notMem i hi, G.size_eq_zero_of_notMem i hi]

/-- Classical `Fintype` instance on `ColorSizeVec n`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (ColorSizeVec n) :=
  Fintype.ofFinite (ColorSizeVec n)

/-- Classical `DecidableEq` instance on `ColorSizeVec n`. -/
noncomputable instance instDecidableEq (n : ℕ) : DecidableEq (ColorSizeVec n) :=
  Classical.decEq (ColorSizeVec n)

end ColorSizeVec

/-- Discrete measurable space structure on `ColorSizeVec n`. -/
instance instMeasurableSpaceColorSizeVec (n : ℕ) :
    MeasurableSpace (ColorSizeVec n) := ⊤

/-- Every subset of `ColorSizeVec n` is measurable. -/
instance instDiscreteMeasurableSpaceColorSizeVec (n : ℕ) :
    DiscreteMeasurableSpace (ColorSizeVec n) := ⟨fun _ ↦ trivial⟩

/-- Component-size projection $X \mapsto (F_1(X), \dots, F_n(X))$ from `ColoredCladogram n` to
`ColorSizeVec n`. -/
def ColoredCladogram.toColorSizeVec {n : ℕ} (X : ColoredCladogram n) : ColorSizeVec n where
  size := X.colorSize
  size_eq_zero_of_notMem i hi :=
    X.colorSize_eq_zero_of_notMem fun hm ↦ hi (X.activeColors_subset hm)
  sum_size := X.sum_colorSize
  three_le_card_pos := by
    have heq : ((Finset.Icc 1 n).filter fun i ↦ 0 < X.colorSize i) = X.activeColors := by
      ext i
      simp only [Finset.mem_filter, X.colorSize_pos_iff, and_iff_right_iff_imp]
      exact fun hi ↦ X.activeColors_subset hi
    rw [heq]
    exact X.three_le_card_activeColors

/-- Coordinates of `X.toColorSizeVec` equal `X.colorSize`. -/
@[simp]
theorem ColoredCladogram.toColorSizeVec_size {n : ℕ} (X : ColoredCladogram n) :
    X.toColorSizeVec.size = X.colorSize := rfl

/-- Active color set of `X.toColorSizeVec` equals `X.activeColors`. -/
@[simp]
theorem ColoredCladogram.toColorSizeVec_activeColors {n : ℕ} (X : ColoredCladogram n) :
    X.toColorSizeVec.activeColors = X.activeColors := by
  ext i
  simp only [ColorSizeVec.activeColors, toColorSizeVec_size, Finset.mem_filter,
    X.colorSize_pos_iff, and_iff_right_iff_imp]
  exact fun hi ↦ X.activeColors_subset hi

/-- Number of active colors of `X.toColorSizeVec` equals `X.numColors`. -/
@[simp]
theorem ColoredCladogram.toColorSizeVec_numActive {n : ℕ} (X : ColoredCladogram n) :
    X.toColorSizeVec.numActive = X.numColors := by
  simp [ColorSizeVec.numActive, ColoredCladogram.numColors_def]

/-- Initial component-size vector $(1, \dots, 1) \in \mathrm{ColorSizeVec}(n)$ ($n \ge 4$). -/
def initColorSizeVec {n : ℕ} (hn : 4 ≤ n) : ColorSizeVec n where
  size i := if i ∈ Finset.Icc 1 n then 1 else 0
  size_eq_zero_of_notMem i hi := by simp [hi]
  sum_size := by simp +contextual
  three_le_card_pos := by
    have heq : ((Finset.Icc 1 n).filter fun i ↦ 0 < if i ∈ Finset.Icc 1 n then 1 else 0) =
        Finset.Icc 1 n := by
      ext i
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hi
      simp [hi]
    rw [heq, Nat.card_Icc]
    omega

/-- Every initial colored cladogram `addColors hn x` projects to `initColorSizeVec hn`,
independently of $x \in \mathcal{C}_n$. -/
@[simp]
theorem toColorSizeVec_addColors {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    (addColors hn x).toColorSizeVec = initColorSizeVec hn := by
  ext i
  change (addColors hn x).colorSize i = if i ∈ Finset.Icc 1 n then 1 else 0
  split_ifs with hi
  · exact colorSize_addColors hn x hi
  · have hiA : i ∉ (addColors hn x).activeColors := by rwa [addColors_activeColors]
    exact (addColors hn x).colorSize_eq_zero_of_notMem hiA

/-- Intermediate component-size vector $F'_k = F_k - \mathbf{1}_{k = i}$ after decrementing color
$i$ in the first half-step. -/
def colorSizeDownVec {n : ℕ} (F : ColorSizeVec n) (i : ℕ) : ℕ → ℕ :=
  fun k ↦ F.size k - if k = i then 1 else 0

private lemma sum_colorSizeDownVec {n : ℕ} {F : ColorSizeVec n} {i : ℕ}
    (hi : i ∈ F.activeColors) :
    ∑ k ∈ Finset.Icc 1 n, colorSizeDownVec F i k = n - 1 := by
  obtain ⟨hi_icc, hi_pos⟩ := Finset.mem_filter.mp hi
  have hadd : (∑ k ∈ Finset.Icc 1 n, colorSizeDownVec F i k) + 1 =
      ∑ k ∈ Finset.Icc 1 n, F.size k := by
    rw [← Finset.sum_erase_add _ _ hi_icc]
    conv_rhs => rw [← Finset.sum_erase_add _ _ hi_icc]
    have hrest : ∑ k ∈ (Finset.Icc 1 n).erase i, colorSizeDownVec F i k =
        ∑ k ∈ (Finset.Icc 1 n).erase i, F.size k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [colorSizeDownVec, hki]
    have hself : colorSizeDownVec F i i + 1 = F.size i := by
      simp only [colorSizeDownVec, ↓reduceIte]
      omega
    omega
  rw [F.sum_size] at hadd
  omega

private lemma three_le_card_pos_colorSizeDownVec {n : ℕ} {F : ColorSizeVec n}
    (h4 : 4 ≤ F.numActive) {i : ℕ} (hi : i ∈ F.activeColors) :
    3 ≤ #((Finset.Icc 1 n).filter fun k ↦ 0 < colorSizeDownVec F i k) := by
  have hsub : F.activeColors.erase i ⊆
      (Finset.Icc 1 n).filter fun k ↦ 0 < colorSizeDownVec F i k := by
    intro k hk
    obtain ⟨hki, hkA⟩ := Finset.mem_erase.mp hk
    obtain ⟨hk_icc, hk_pos⟩ := Finset.mem_filter.mp hkA
    exact Finset.mem_filter.mpr ⟨hk_icc, by simp [colorSizeDownVec, hki, hk_pos]⟩
  have hcard : #(F.activeColors.erase i) = F.numActive - 1 :=
    Finset.card_erase_of_mem hi
  have hle := Finset.card_le_card hsub
  omega

private lemma card_pos_colorSizeDownVec_le_sub_one {n : ℕ} {F : ColorSizeVec n} {i : ℕ}
    (hi : i ∈ F.activeColors) :
    #((Finset.Icc 1 n).filter fun k ↦ 0 < colorSizeDownVec F i k) ≤ n - 1 := by
  let A' := (Finset.Icc 1 n).filter fun k ↦ 0 < colorSizeDownVec F i k
  calc #A' = ∑ _k ∈ A', 1 := by simp
    _ ≤ ∑ k ∈ A', colorSizeDownVec F i k :=
      Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k ∈ Finset.Icc 1 n, colorSizeDownVec F i k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
    _ = n - 1 := sum_colorSizeDownVec hi

/-- Whenever `4 ≤ F.numActive` and `i ∈ F.activeColors`, the decremented vector
`colorSizeDownVec F i` has at least one zero coordinate in `{1, ..., n}`. -/
theorem filter_eq_zero_colorSizeDownVec_nonempty {n : ℕ} {F : ColorSizeVec n}
    (h4 : 4 ≤ F.numActive) {i : ℕ} (hi : i ∈ F.activeColors) :
    ((Finset.Icc 1 n).filter fun k ↦ colorSizeDownVec F i k = 0).Nonempty := by
  have hn4 : 4 ≤ n := h4.trans F.numActive_le
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 n) (fun k ↦ 0 < colorSizeDownVec F i k)
  have hneg : ((Finset.Icc 1 n).filter fun k ↦ ¬ 0 < colorSizeDownVec F i k) =
      (Finset.Icc 1 n).filter fun k ↦ colorSizeDownVec F i k = 0 := by
    ext k
    simp
  rw [hneg, Nat.card_Icc] at hpart
  have hle := card_pos_colorSizeDownVec_le_sub_one hi
  rw [← Finset.card_pos]
  omega

/-- Valid `ColorSizeVec n` obtained from `colorSizeDownVec F i` by incrementing coordinate
`c ∈ {1, ..., n}` by $1$. -/
def colorSizeReinsertVec {n : ℕ} {F : ColorSizeVec n} (h4 : 4 ≤ F.numActive)
    {i : ℕ} (hi : i ∈ F.activeColors) {c : ℕ} (hc : c ∈ Finset.Icc 1 n) : ColorSizeVec n where
  size := Function.update (colorSizeDownVec F i) c (colorSizeDownVec F i c + 1)
  size_eq_zero_of_notMem k hk := by
    have hkc : k ≠ c := fun h ↦ hk (h ▸ hc)
    have hki : k ≠ i := fun h ↦ hk (h ▸ (Finset.mem_filter.mp hi).1)
    simp [Function.update, hkc, colorSizeDownVec, hki, F.size_eq_zero_of_notMem k hk]
  sum_size := by
    have hn4 : 4 ≤ n := h4.trans F.numActive_le
    rw [← Finset.sum_erase_add _ _ hc]
    have hrest :
        ∑ k ∈ (Finset.Icc 1 n).erase c,
          Function.update (colorSizeDownVec F i) c (colorSizeDownVec F i c + 1) k =
        ∑ k ∈ (Finset.Icc 1 n).erase c, colorSizeDownVec F i k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Function.update, (Finset.mem_erase.mp hk).1]
    rw [hrest, Function.update_self]
    have htot := Finset.sum_erase_add (Finset.Icc 1 n) (colorSizeDownVec F i) hc
    have hsum := sum_colorSizeDownVec hi
    omega
  three_le_card_pos := by
    refine (three_le_card_pos_colorSizeDownVec h4 hi).trans (Finset.card_le_card ?_)
    intro k hk
    obtain ⟨hk_icc, hk_pos⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hk_icc, ?_⟩
    by_cases hkc : k = c
    · subst hkc
      simp
    · simpa [Function.update, hkc] using hk_pos

/-- Explicit two-half-step transition matrix on `ColorSizeVec n`: when `4 ≤ F.numActive`, color
`i` is decremented with probability $F_i / n$ and then either an active color $j$ ($F'_j > 0$) is
incremented with probability $(2 F'_j - 1) / (2n - 5)$ or the first zero coordinate in
$\{1, \dots, n\}$ becomes $1$ with probability $(C' - 3) / (2n - 5)$; when `F.numActive = 3`, the
chain is absorbed at `F`. -/
noncomputable def colorSizeMatrix (n : ℕ) : Matrix (ColorSizeVec n) (ColorSizeVec n) ℝ :=
  fun F G ↦
    if h4 : 4 ≤ F.numActive then
      ∑ i ∈ F.activeColors.attach,
        let F' := colorSizeDownVec F i.1
        let A' := (Finset.Icc 1 n).filter fun k ↦ 0 < F' k
        let C' := #A'
        let hne := filter_eq_zero_colorSizeDownVec_nonempty h4 i.2
        have hz_mem := Finset.min'_mem ((Finset.Icc 1 n).filter fun k ↦ F' k = 0) hne
        ((F.size i.1 : ℝ) / (n : ℝ)) *
          ((∑ j ∈ A'.attach, ((2 * F' j.1 - 1 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ) *
              if colorSizeReinsertVec h4 i.2 (Finset.mem_filter.mp j.2).1 = G then 1 else 0) +
            (((C' - 3 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ)) *
              if colorSizeReinsertVec h4 i.2 (Finset.mem_filter.mp hz_mem).1 = G then 1 else 0)
    else
      if F = G then 1 else 0

/-- Coordinate-level characterization of the two reinsertion targets in `colorSizeMatrix`. -/
theorem colorSizeReinsertVec_eq_iff_update {n : ℕ} {F G : ColorSizeVec n} (h4 : 4 ≤ F.numActive)
    {i : ℕ} (hi : i ∈ F.activeColors) {c : ℕ} (hc : c ∈ Finset.Icc 1 n) :
    colorSizeReinsertVec h4 hi hc = G ↔
      Function.update (colorSizeDownVec F i) c (colorSizeDownVec F i c + 1) = G.size :=
  ColorSizeVec.ext_iff

/-- `colorSizeMatrix n` is row-stochastic for every $n \ge 4$. -/
theorem isStochasticMatrix_colorSizeMatrix {n : ℕ} (hn : 4 ≤ n) :
    IsStochasticMatrix (colorSizeMatrix n) := by
  classical
  refine ⟨fun F G ↦ ?_, fun F ↦ ?_⟩
  · dsimp only [colorSizeMatrix]
    split_ifs with h4
    · refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (add_nonneg ?_ ?_)
      · refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) ?_
        split_ifs <;> norm_num
      · refine mul_nonneg (by positivity) ?_
        split_ifs <;> norm_num
    · norm_num
    · norm_num
  · dsimp only [colorSizeMatrix]
    split_ifs with h4
    · rw [Finset.sum_comm]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have h2n5_pos : 0 < 2 * n - 5 := by omega
      have h2n5_ne : ((2 * n - 5 : ℕ) : ℝ) ≠ 0 := by positivity
      have hinner : ∀ i : {a : ℕ // a ∈ F.activeColors},
          (∑ G : ColorSizeVec n,
            let F' := colorSizeDownVec F i.1
            let A' := (Finset.Icc 1 n).filter fun k ↦ 0 < F' k
            let C' := #A'
            let hne := filter_eq_zero_colorSizeDownVec_nonempty h4 i.2
            have hz_mem := Finset.min'_mem ((Finset.Icc 1 n).filter fun k ↦ F' k = 0) hne
            ((F.size i.1 : ℝ) / (n : ℝ)) *
              ((∑ j ∈ A'.attach, ((2 * F' j.1 - 1 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ) *
                  if colorSizeReinsertVec h4 i.2 (Finset.mem_filter.mp j.2).1 = G then 1 else 0) +
                (((C' - 3 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ)) *
                  if colorSizeReinsertVec h4 i.2 (Finset.mem_filter.mp hz_mem).1 = G
                    then 1 else 0)) =
          (F.size i.1 : ℝ) / (n : ℝ) := by
        intro i
        dsimp only
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
        simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
        have hsumA :
            (∑ j ∈ ((Finset.Icc 1 n).filter fun k ↦ 0 < colorSizeDownVec F i.1 k).attach,
              ((2 * colorSizeDownVec F i.1 j.1 - 1 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ)) =
            (2 * ((n - 1 : ℕ) : ℝ) -
              (#((Finset.Icc 1 n).filter fun k ↦ 0 < colorSizeDownVec F i.1 k) : ℝ)) /
              ((2 * n - 5 : ℕ) : ℝ) := by
          rw [Finset.sum_attach _
              (fun j ↦ ((2 * colorSizeDownVec F i.1 j - 1 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ)),
            ← Finset.sum_div]
          congr 1
          have hpt : ∀ j ∈ (Finset.Icc 1 n).filter (fun k ↦ 0 < colorSizeDownVec F i.1 k),
              ((2 * colorSizeDownVec F i.1 j - 1 : ℕ) : ℝ) =
                2 * (colorSizeDownVec F i.1 j : ℝ) - 1 := by
            intro j hj
            have hpos : 1 ≤ colorSizeDownVec F i.1 j := (Finset.mem_filter.mp hj).2
            rw [Nat.cast_sub (by omega)]
            push_cast
            ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub :
              ∑ j ∈ (Finset.Icc 1 n).filter (fun k ↦ 0 < colorSizeDownVec F i.1 k),
                (colorSizeDownVec F i.1 j : ℝ) = ((n - 1 : ℕ) : ℝ) := by
            rw [← sum_colorSizeDownVec i.2]
            norm_cast
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
            have hk0 : ¬ 0 < colorSizeDownVec F i.1 k := fun hp ↦
              hnot (Finset.mem_filter.mpr ⟨hk, hp⟩)
            omega
          rw [hsub]
        rw [hsumA]
        have h3C : 3 ≤ #((Finset.Icc 1 n).filter fun k ↦ 0 < colorSizeDownVec F i.1 k) :=
          three_le_card_pos_colorSizeDownVec h4 i.2
        have hcastC :
            ((#((Finset.Icc 1 n).filter fun k ↦ 0 < colorSizeDownVec F i.1 k) - 3 : ℕ) : ℝ) =
              (#((Finset.Icc 1 n).filter fun k ↦ 0 < colorSizeDownVec F i.1 k) : ℝ) - 3 := by
          rw [Nat.cast_sub h3C]
          push_cast
          ring
        have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        have hcast_2n5 : ((2 * n - 5 : ℕ) : ℝ) = 2 * (n : ℝ) - 5 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        have h2n5_ne' : 2 * (n : ℝ) - 5 ≠ 0 := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [hcastC, hcast_n1, hcast_2n5, ← add_div]
        have hnum_eq :
            2 * ((n : ℝ) - 1) -
              (#((Finset.Icc 1 n).filter fun k ↦ 0 < colorSizeDownVec F i.1 k) : ℝ) +
              ((#((Finset.Icc 1 n).filter fun k ↦ 0 < colorSizeDownVec F i.1 k) : ℝ) - 3) =
            2 * (n : ℝ) - 5 := by ring
        rw [hnum_eq, div_self h2n5_ne', mul_one]
      simp_rw [hinner]
      rw [Finset.sum_attach F.activeColors (fun k ↦ (F.size k : ℝ) / (n : ℝ)), ← Finset.sum_div]
      have hsumF : ∑ i ∈ F.activeColors, (F.size i : ℝ) = (n : ℝ) := by
        have hsub : ∑ i ∈ F.activeColors, F.size i = ∑ i ∈ Finset.Icc 1 n, F.size i := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
          have hi0 : ¬ 0 < F.size i := fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hi, hp⟩)
          omega
        rw [← Nat.cast_sum, hsub, F.sum_size]
      rw [hsumF, div_self hn_ne]
    · simp

/-- Exact Markov lumpability / intertwining between `coloredMatrix n` and `colorSizeMatrix n` along
the component-size projection `ColoredCladogram.toColorSizeVec`. -/
theorem sum_coloredMatrix_toColorSizeVec_eq {n : ℕ} (X : ColoredCladogram n)
    (G : ColorSizeVec n) :
    (∑ Y : ColoredCladogram n, if Y.toColorSizeVec = G then coloredMatrix n X Y else 0) =
      colorSizeMatrix n X.toColorSizeVec G := by
  classical
  let F := X.toColorSizeVec
  have hnum : F.numActive = X.numColors := X.toColorSizeVec_numActive
  by_cases h4 : 4 ≤ X.numColors
  · have h4F : 4 ≤ F.numActive := hnum ▸ h4
    have hn4 : 4 ≤ n := h4.trans X.numColors_le
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have h2n5_pos : 0 < 2 * n - 5 := by omega
    have h2n5_ne : ((2 * n - 5 : ℕ) : ℝ) ≠ 0 := by positivity
    have hLHS :
        (∑ Y : ColoredCladogram n, if Y.toColorSizeVec = G then coloredMatrix n X Y else 0) =
          (1 / ((n : ℝ) * ((2 * n - 5 : ℕ) : ℝ))) *
            ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
              ∑ e : (X.halfStep h4 ℓ).Edge,
                if ((X.halfStep h4 ℓ).insertColorLeaf e).toColorSizeVec = G
                  then (1 : ℝ) else 0 := by
      simp_rw [coloredMatrix_apply, coloredStepProb_of_four_le h4]
      simp only [Nat.cast_mul]
      have hpull : ∀ Y : ColoredCladogram n,
          (if Y.toColorSizeVec = G then
            (1 / ((n : ℝ) * ((2 * n - 5 : ℕ) : ℝ))) *
              ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
                ((Finset.univ.filter fun e : (X.halfStep h4 ℓ).Edge ↦
                  (X.halfStep h4 ℓ).insertColorLeaf e = Y).card : ℝ)
          else 0) =
          (1 / ((n : ℝ) * ((2 * n - 5 : ℕ) : ℝ))) *
            ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
              if Y.toColorSizeVec = G then
                ((Finset.univ.filter fun e : (X.halfStep h4 ℓ).Edge ↦
                  (X.halfStep h4 ℓ).insertColorLeaf e = Y).card : ℝ)
              else 0 := fun Y ↦ by
        split_ifs <;> simp
      simp_rw [hpull, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hsplit := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (X.halfStep h4 ℓ).Edge))
        (t := (Finset.univ : Finset (ColoredCladogram n)))
        (g := fun e ↦ (X.halfStep h4 ℓ).insertColorLeaf e)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun e ↦ if ((X.halfStep h4 ℓ).insertColorLeaf e).toColorSizeVec = G then (1 : ℝ) else 0)
      rw [← hsplit]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      have hcongr :
          ∑ e ∈ Finset.univ.filter (fun e : (X.halfStep h4 ℓ).Edge ↦
            (X.halfStep h4 ℓ).insertColorLeaf e = Y),
            (if ((X.halfStep h4 ℓ).insertColorLeaf e).toColorSizeVec = G then (1 : ℝ) else 0) =
          ∑ _e ∈ Finset.univ.filter (fun e : (X.halfStep h4 ℓ).Edge ↦
            (X.halfStep h4 ℓ).insertColorLeaf e = Y),
            (if Y.toColorSizeVec = G then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [(Finset.mem_filter.mp he).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      split_ifs <;> ring
    rw [hLHS]
    have hleaf_term : ∀ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
        (∑ e : (X.halfStep h4 ℓ).Edge,
          if ((X.halfStep h4 ℓ).insertColorLeaf e).toColorSizeVec = G then (1 : ℝ) else 0) =
        let i : {a : ℕ // a ∈ F.activeColors} :=
          ⟨(X.leafColor ℓ).1, by simp [F, (X.leafColor ℓ).2]⟩
        let F' := colorSizeDownVec F i.1
        let A' := (Finset.Icc 1 n).filter fun k ↦ 0 < F' k
        let C' := #A'
        let hne := filter_eq_zero_colorSizeDownVec_nonempty h4F i.2
        have hz_mem := Finset.min'_mem ((Finset.Icc 1 n).filter fun k ↦ F' k = 0) hne
        ((2 * n - 5 : ℕ) : ℝ) *
          ((∑ j ∈ A'.attach, ((2 * F' j.1 - 1 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ) *
              if colorSizeReinsertVec h4F i.2 (Finset.mem_filter.mp j.2).1 = G then 1 else 0) +
            (((C' - 3 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ)) *
              if colorSizeReinsertVec h4F i.2 (Finset.mem_filter.mp hz_mem).1 = G
                then 1 else 0) := by
      intro ℓ
      let X' := X.halfStep h4 ℓ
      let i : {a : ℕ // a ∈ F.activeColors} :=
        ⟨(X.leafColor ℓ).1, by simp [F, (X.leafColor ℓ).2]⟩
      let F' := colorSizeDownVec F i.1
      have hF'_eq : ∀ k : ℕ, X'.colorSize k = F' k := by
        intro k
        rw [X.colorSize_halfStep h4 ℓ k]
        by_cases hki : k = (X.leafColor ℓ).1
        · simp [F', colorSizeDownVec, F, i, hki]
        · simp [F', colorSizeDownVec, F, i, hki]
      have hA'_eq : X'.activeColors = (Finset.Icc 1 n).filter (fun k ↦ 0 < F' k) := by
        ext k
        simp only [Finset.mem_filter, ← hF'_eq, X'.colorSize_pos_iff]
        exact ⟨fun hk ↦ ⟨X'.activeColors_subset hk, hk⟩, And.right⟩
      have hZ'_eq : Finset.Icc 1 n \ X'.activeColors =
          (Finset.Icc 1 n).filter (fun k ↦ F' k = 0) := by
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_filter, ← hF'_eq, ← X'.colorSize_pos_iff,
          not_lt, Nat.le_zero]
      let hne := filter_eq_zero_colorSizeDownVec_nonempty h4F i.2
      have hmin_eq : X'.nextUnusedColor.1 =
          ((Finset.Icc 1 n).filter fun k ↦ F' k = 0).min' hne := by
        refine le_antisymm ?_ ?_
        · refine Finset.min'_le _ _ ?_
          rw [hZ'_eq]
          exact Finset.min'_mem _ hne
        · refine Finset.min'_le _ _ ?_
          rw [← hZ'_eq]
          exact X'.nextUnusedColor.2
      change (∑ e : X'.Edge, if (X'.insertColorLeaf e).toColorSizeVec = G then (1 : ℝ) else 0) = _
      rw [← Fintype.sum_equiv X'.edgeEquivSum.symm
        (fun e ↦ if (X'.insertColorLeaf (X'.edgeEquivSum.symm e)).toColorSizeVec = G
          then (1 : ℝ) else 0)
        (fun e ↦ if (X'.insertColorLeaf e).toColorSizeVec = G then (1 : ℝ) else 0)
        (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_sigma]
      have hinl : ∀ (j : X'.activeColors) (ej : (X'.coloredTree j).Edge),
          (X'.insertColorLeaf (.inl ⟨j, ej⟩)).toColorSizeVec =
            colorSizeReinsertVec h4F i.2 (X'.activeColors_subset j.2) := by
        intro j ej
        ext k
        simp only [ColoredCladogram.toColorSizeVec_size, X'.colorSize_insertColorLeaf_inl,
          colorSizeReinsertVec, hF'_eq]
        by_cases hkj : k = j.1 <;> simp [Function.update, hkj, F']
      have hz_mem := Finset.min'_mem ((Finset.Icc 1 n).filter fun k ↦ F' k = 0) hne
      have hinr : ∀ e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors,
          (X'.insertColorLeaf (.inr e0)).toColorSizeVec =
            colorSizeReinsertVec h4F i.2 (Finset.mem_filter.mp hz_mem).1 := by
        intro e0
        ext k
        simp only [ColoredCladogram.toColorSizeVec_size, X'.colorSize_insertColorLeaf_inr,
          colorSizeReinsertVec, hF'_eq, hmin_eq]
        have hz0 : colorSizeDownVec F i.1 (((Finset.Icc 1 n).filter fun k ↦ F' k = 0).min' hne) =
            0 :=
          (Finset.mem_filter.mp hz_mem).2
        by_cases hkz : k = ((Finset.Icc 1 n).filter fun k ↦ F' k = 0).min' hne
        · subst hkz
          simp [Function.update, hz0]
        · simp [Function.update, hkz, F']
      have hcol_card : ∀ j : X'.activeColors,
          (Fintype.card (X'.coloredTree j).Edge : ℝ) = ((2 * F' j.1 - 1 : ℕ) : ℝ) := by
        intro j
        have h0 : (0 : ℕ) ∉ X'.leafSet j.1 := fun hm ↦ by
          have hsub := X'.leafSet_subset_icc j.1 hm
          simp only [Finset.mem_Icc] at hsub
          omega
        have hpos : 1 ≤ X'.colorSize j.1 := (X'.colorSize_pos_iff j.1).mpr j.2
        have hnat : Fintype.card (X'.coloredTree j).Edge = 2 * F' j.1 - 1 := by
          rw [Cladogram.card_edge, Finset.card_insert_of_notMem h0, ← hF'_eq]
          change 2 * (X'.colorSize j.1 + 1) - 3 = 2 * X'.colorSize j.1 - 1
          omega
        exact congrArg Nat.cast hnat
      have heqv_inl : ∀ (j : X'.activeColors) (ej : (X'.coloredTree j).Edge),
          X'.edgeEquivSum.symm (.inl ⟨j, ej⟩) = .inl ⟨j, ej⟩ := fun _ _ ↦ rfl
      have heqv_inr : ∀ e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors,
          X'.edgeEquivSum.symm (.inr e0) = .inr e0 := fun _ ↦ rfl
      simp_rw [heqv_inl, heqv_inr, hinl, hinr]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcol_card,
        card_internalSkeletonEdge]
      have hsum_j :
          (∑ j : X'.activeColors, ((2 * F' j.1 - 1 : ℕ) : ℝ) *
            if colorSizeReinsertVec h4F i.2 (X'.activeColors_subset j.2) = G then 1 else 0) =
          ∑ j ∈ ((Finset.Icc 1 n).filter fun k ↦ 0 < F' k).attach,
            ((2 * F' j.1 - 1 : ℕ) : ℝ) *
              if colorSizeReinsertVec h4F i.2 (Finset.mem_filter.mp j.2).1 = G then 1 else 0 := by
        rw [Finset.univ_eq_attach]
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, hA'_eq ▸ j.2⟩)
          (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun b _ ↦ ⟨⟨b.1, hA'_eq.symm ▸ b.2⟩, Finset.mem_attach _ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_j, hA'_eq, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp
        dsimp only [F', i]
        ring
      · field_simp
        dsimp only [F', i]
        ring
    simp_rw [hleaf_term]
    change _ = colorSizeMatrix n F G
    dsimp only [colorSizeMatrix]
    simp only [h4F, ↓reduceDIte]
    let term : {a : ℕ // a ∈ F.activeColors} → ℝ := fun i ↦
      let F' := colorSizeDownVec F i.1
      let A' := (Finset.Icc 1 n).filter fun k ↦ 0 < F' k
      let C' := #A'
      let hne := filter_eq_zero_colorSizeDownVec_nonempty h4F i.2
      have hz_mem := Finset.min'_mem ((Finset.Icc 1 n).filter fun k ↦ F' k = 0) hne
      (∑ j ∈ A'.attach, ((2 * F' j.1 - 1 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ) *
          if colorSizeReinsertVec h4F i.2 (Finset.mem_filter.mp j.2).1 = G then 1 else 0) +
        (((C' - 3 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ)) *
          if colorSizeReinsertVec h4F i.2 (Finset.mem_filter.mp hz_mem).1 = G then 1 else 0
    change (1 / ((n : ℝ) * ((2 * n - 5 : ℕ) : ℝ))) *
        (∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
          ((2 * n - 5 : ℕ) : ℝ) *
            term ⟨(X.leafColor ℓ).1, by simp [F, (X.leafColor ℓ).2]⟩) =
      ∑ i ∈ F.activeColors.attach, ((F.size i.1 : ℝ) / (n : ℝ)) * term i
    rw [← Finset.mul_sum]
    have hfiber :
        (∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
          term ⟨(X.leafColor ℓ).1, by simp [F, (X.leafColor ℓ).2]⟩) =
        ∑ i ∈ F.activeColors.attach, (F.size i.1 : ℝ) * term i := by
      have hsplit := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset {a : ℕ // a ∈ Finset.Icc 1 n}))
        (t := F.activeColors.attach)
        (g := fun ℓ ↦ (⟨(X.leafColor ℓ).1, by simp [F, (X.leafColor ℓ).2]⟩ :
          {a : ℕ // a ∈ F.activeColors}))
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun ℓ ↦ term ⟨(X.leafColor ℓ).1, by simp [F, (X.leafColor ℓ).2]⟩)
      rw [← hsplit]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcongr :
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : {a : ℕ // a ∈ Finset.Icc 1 n} ↦
            (⟨(X.leafColor ℓ).1, by simp [F, (X.leafColor ℓ).2]⟩ :
              {a : ℕ // a ∈ F.activeColors}) = i),
            term ⟨(X.leafColor ℓ).1, by simp [F, (X.leafColor ℓ).2]⟩ =
          ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : {a : ℕ // a ∈ Finset.Icc 1 n} ↦
            (⟨(X.leafColor ℓ).1, by simp [F, (X.leafColor ℓ).2]⟩ :
              {a : ℕ // a ∈ F.activeColors}) = i),
            term i := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [(Finset.mem_filter.mp hℓ).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hiX : i.1 ∈ X.activeColors := by simpa [F] using i.2
      have hcard_eq :
          #(Finset.univ.filter fun ℓ : {a : ℕ // a ∈ Finset.Icc 1 n} ↦
            (⟨(X.leafColor ℓ).1, by simp [F, (X.leafColor ℓ).2]⟩ :
              {a : ℕ // a ∈ F.activeColors}) = i) = F.size i.1 := by
        change _ = #(X.leafSet i.1)
        refine Finset.card_bij (fun (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) _ ↦ ℓ.1)
          (fun ℓ hℓ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ?_)
        · have hli : (X.leafColor ℓ).1 = i.1 :=
            congrArg Subtype.val (Finset.mem_filter.mp hℓ).2
          exact hli ▸ X.mem_leafSet_leafColor ℓ
        · have ha_icc : a ∈ Finset.Icc 1 n := X.leafSet_subset_icc i.1 ha
          refine ⟨⟨a, ha_icc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩, rfl⟩
          exact congrArg (Subtype.val : X.activeColors → ℕ)
            ((X.leafColor_eq_iff ⟨a, ha_icc⟩ ⟨i.1, hiX⟩).mpr ha)
      exact congrArg Nat.cast hcard_eq
    rw [hfiber]
    have hpull_sum :
        (1 / ((n : ℝ) * ((2 * n - 5 : ℕ) : ℝ))) *
          (((2 * n - 5 : ℕ) : ℝ) * ∑ i ∈ F.activeColors.attach, (F.size i.1 : ℝ) * term i) =
        (1 / (n : ℝ)) * ∑ i ∈ F.activeColors.attach, (F.size i.1 : ℝ) * term i := by
      field_simp
    rw [hpull_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · have h4F : ¬ 4 ≤ F.numActive := hnum ▸ h4
    change _ = colorSizeMatrix n F G
    simp_rw [coloredMatrix_apply, coloredStepProb_of_not_four_le h4]
    dsimp only [colorSizeMatrix]
    simp only [h4F, ↓reduceDIte]
    have hterm : ∀ Y : ColoredCladogram n,
        (if Y.toColorSizeVec = G then if X = Y then (1 : ℝ) else 0 else 0) =
          if Y = X then if F = G then (1 : ℝ) else 0 else 0 := fun Y ↦ by
      by_cases hYX : Y = X
      · subst hYX
        simp [F]
      · simp [hYX, Ne.symm hYX]
    simp_rw [hterm]
    simp

/-- One-step Markov kernel on `ColorSizeVec n` ($n \ge 4$). -/
noncomputable def colorSizeKernel {n : ℕ} (hn : 4 ≤ n) :
    Kernel (ColorSizeVec n) (ColorSizeVec n) :=
  stochasticMatrixKernel (isStochasticMatrix_colorSizeMatrix hn)

/-- `colorSizeKernel hn` is a Markov kernel. -/
instance instIsMarkovKernelColorSizeKernel {n : ℕ} (hn : 4 ≤ n) :
    IsMarkovKernel (colorSizeKernel hn) :=
  instIsMarkovKernelStochasticMatrixKernel (isStochasticMatrix_colorSizeMatrix hn)

/-- Canonical trajectory law on `ℕ → ColorSizeVec n` started at `initColorSizeVec hn` and driven by
`colorSizeKernel hn` (manifestly independent of any initial cladogram $x \in \mathcal{C}_n$). -/
noncomputable def colorSizeChainLaw {n : ℕ} (hn : 4 ≤ n) : Measure (ℕ → ColorSizeVec n) :=
  markovChainLaw (Measure.dirac (initColorSizeVec hn)) (colorSizeKernel hn)

/-- `colorSizeChainLaw hn` is a probability measure. -/
instance instIsProbabilityMeasureColorSizeChainLaw {n : ℕ} (hn : 4 ≤ n) :
    IsProbabilityMeasure (colorSizeChainLaw hn) := by
  unfold colorSizeChainLaw
  infer_instance

/-- Kernel intertwining: pushing `coloredKernel hn X` forward along
`ColoredCladogram.toColorSizeVec` yields `colorSizeKernel hn X.toColorSizeVec`. -/
theorem coloredKernel_map_toColorSizeVec {n : ℕ} (hn : 4 ≤ n) (X : ColoredCladogram n) :
    (coloredKernel hn X).map ColoredCladogram.toColorSizeVec =
      colorSizeKernel hn X.toColorSizeVec := by
  rw [coloredKernel, colorSizeKernel, stochasticMatrixKernel_map_eq_iff]
  exact sum_coloredMatrix_toColorSizeVec_eq X

/-- Trajectory-law projection: for every initial cladogram $x \in \mathcal{C}_n$, the component-size
trajectory `t ↦ (ω t).toColorSizeVec` under `coloredChainLaw hn x` has law `colorSizeChainLaw hn`,
independently of $x$. -/
theorem coloredChainLaw_map_toColorSizeVec {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    (coloredChainLaw hn x).map (fun ω t ↦ (ω t).toColorSizeVec) = colorSizeChainLaw hn := by
  have hf : Measurable (ColoredCladogram.toColorSizeVec (n := n)) :=
    measurable_of_countable _
  rw [coloredChainLaw, colorSizeChainLaw,
    Measure.markovChainLaw_map_comp _ (coloredKernel hn) (colorSizeKernel hn) hf
      (coloredKernel_map_toColorSizeVec hn),
    Measure.map_dirac' hf, toColorSizeVec_addColors]

/-- First time at which a `ColorSizeVec n` trajectory reaches $3$ active colors. -/
noncomputable def colorSizeStoppingTime {n : ℕ} (υ : ℕ → ColorSizeVec n) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | (υ t).numActive = 3})

private lemma measurableSet_colorSizeStoppingTime_le {n : ℕ} (t : ℕ) :
    MeasurableSet {υ : ℕ → ColorSizeVec n | colorSizeStoppingTime υ ≤ (t : ℕ∞)} := by
  have heq : {υ : ℕ → ColorSizeVec n | colorSizeStoppingTime υ ≤ (t : ℕ∞)} =
      ⋃ s ∈ Finset.range (t + 1), {υ : ℕ → ColorSizeVec n | (υ s).numActive = 3} := by
    ext υ
    simp only [Set.mem_ofPred_eq, colorSizeStoppingTime, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff]
    constructor
    · intro hle
      by_contra! hno
      have hge : ((t + 1 : ℕ) : ℕ∞) ≤
          sInf ((Nat.cast : ℕ → ℕ∞) '' {s : ℕ | (υ s).numActive = 3}) := by
        refine le_sInf ?_
        rintro _ ⟨s, hs3, rfl⟩
        exact Nat.cast_le.mpr (Nat.lt_of_not_ge fun hst ↦ hno s hst hs3)
      exact not_lt_of_ge (hge.trans hle) (Nat.cast_lt.mpr (Nat.lt_succ_self t))
    · rintro ⟨s, hst, hs3⟩
      exact (sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → ℕ∞) hs3)).trans (Nat.cast_le.mpr hst)
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun s _ ↦ ?_
  exact (DiscreteMeasurableSpace.forall_measurableSet
    {F : ColorSizeVec n | F.numActive = 3}).preimage (measurable_pi_apply s)

/-- `colorSizeStoppingTime` is measurable on `ℕ → ColorSizeVec n`. -/
@[fun_prop]
theorem measurable_colorSizeStoppingTime {n : ℕ} :
    Measurable (colorSizeStoppingTime (n := n)) := by
  refine measurable_to_countable' fun a ↦ ?_
  cases a with
  | top =>
      have heq : colorSizeStoppingTime (n := n) ⁻¹' {⊤} =
          (⋃ t : ℕ, {υ : ℕ → ColorSizeVec n | colorSizeStoppingTime υ ≤ (t : ℕ∞)})ᶜ := by
        ext υ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq, not_exists]
        cases hT : colorSizeStoppingTime υ with
        | top => simp
        | coe t =>
            simp only [ENat.natCast_ne_top, false_iff, not_forall, not_not]
            exact ⟨t, le_rfl⟩
      rw [heq]
      exact (MeasurableSet.iUnion measurableSet_colorSizeStoppingTime_le).compl
  | coe t =>
      change MeasurableSet {υ : ℕ → ColorSizeVec n | colorSizeStoppingTime υ = (t : ℕ∞)}
      cases t with
      | zero =>
          have heq : {υ : ℕ → ColorSizeVec n | colorSizeStoppingTime υ = ((0 : ℕ) : ℕ∞)} =
              {υ : ℕ → ColorSizeVec n | colorSizeStoppingTime υ ≤ ((0 : ℕ) : ℕ∞)} := by
            ext υ
            simp only [Set.mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero]
          rw [heq]
          exact measurableSet_colorSizeStoppingTime_le 0
      | succ s =>
          have heq : {υ : ℕ → ColorSizeVec n | colorSizeStoppingTime υ = ((s + 1 : ℕ) : ℕ∞)} =
              {υ : ℕ → ColorSizeVec n | colorSizeStoppingTime υ ≤ ((s + 1 : ℕ) : ℕ∞)} \
                {υ : ℕ → ColorSizeVec n | colorSizeStoppingTime υ ≤ (s : ℕ∞)} := by
            ext υ
            simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
            constructor
            · intro h
              rw [h]
              exact ⟨le_rfl, Nat.cast_lt.mpr (Nat.lt_succ_self s)⟩
            · rintro ⟨hle, hgt⟩
              cases hT : colorSizeStoppingTime υ with
              | top =>
                  rw [hT] at hle
                  exact absurd hle (not_le_of_gt (ENat.natCast_lt_top _))
              | coe k =>
                  rw [hT] at hle hgt
                  have hk1 : k ≤ s + 1 := Nat.cast_le.mp hle
                  have hk2 : s < k := Nat.cast_lt.mp hgt
                  exact congrArg Nat.cast (by omega : k = s + 1)
          rw [heq]
          exact (measurableSet_colorSizeStoppingTime_le (s + 1)).diff
            (measurableSet_colorSizeStoppingTime_le s)

/-- `coloredStoppingTime` factors through the trajectory projection to `ColorSizeVec n`. -/
theorem coloredStoppingTime_eq_comp_toColorSizeVec {n : ℕ} (ω : ℕ → ColoredCladogram n) :
    coloredStoppingTime ω = colorSizeStoppingTime (fun t ↦ (ω t).toColorSizeVec) := by
  simp [coloredStoppingTime, colorSizeStoppingTime]

/-- The law of `coloredStoppingTime` under `coloredChainLaw hn x` equals the pushforward of
`colorSizeChainLaw hn` under `colorSizeStoppingTime`. -/
theorem coloredChainLaw_map_coloredStoppingTime {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    (coloredChainLaw hn x).map coloredStoppingTime =
      (colorSizeChainLaw hn).map colorSizeStoppingTime := by
  have hproj : Measurable fun (ω : ℕ → ColoredCladogram n) (t : ℕ) ↦ (ω t).toColorSizeVec :=
    measurable_pi_iff.mpr fun t ↦
      (measurable_of_countable ColoredCladogram.toColorSizeVec).comp (measurable_pi_apply t)
  rw [← coloredChainLaw_map_toColorSizeVec hn x,
    Measure.map_map measurable_colorSizeStoppingTime hproj]
  congr 1
  funext ω
  exact coloredStoppingTime_eq_comp_toColorSizeVec ω

/-- The distribution of the $3$-color hitting time `coloredStoppingTime` under
`coloredChainLaw hn x` does not depend on the initial cladogram $x \in \mathcal{C}_n$. -/
theorem coloredChainLaw_map_coloredStoppingTime_eq {n : ℕ} (hn : 4 ≤ n)
    (x y : CladogramN n) :
    (coloredChainLaw hn x).map coloredStoppingTime =
      (coloredChainLaw hn y).map coloredStoppingTime := by
  rw [coloredChainLaw_map_coloredStoppingTime hn x, coloredChainLaw_map_coloredStoppingTime hn y]

/-- Tail probabilities `(coloredChainLaw hn x) {ω | (t : ℕ∞) < coloredStoppingTime ω}` are
independent of the initial cladogram $x \in \mathcal{C}_n$. -/
theorem coloredChainLaw_coloredStoppingTime_gt_eq {n : ℕ} (hn : 4 ≤ n)
    (x y : CladogramN n) (t : ℕ) :
    coloredChainLaw hn x {ω | (t : ℕ∞) < coloredStoppingTime ω} =
      coloredChainLaw hn y {ω | (t : ℕ∞) < coloredStoppingTime ω} := by
  have hset : MeasurableSet (Set.Ioi (t : ℕ∞)) := by
    have heq : Set.Ioi (t : ℕ∞) = (⋃ s ∈ Finset.range (t + 1), ({(s : ℕ∞)} : Set ℕ∞))ᶜ := by
      ext a
      cases a with
      | top => simp
      | coe k =>
          simp only [Set.mem_Ioi, Nat.cast_lt, Set.mem_compl_iff, Set.mem_iUnion,
            Finset.mem_range, Nat.lt_succ_iff, Set.mem_singleton_iff, Nat.cast_inj,
            exists_prop, exists_eq_right']
          omega
    rw [heq]
    exact (Finset.measurableSet_biUnion _ fun s _ ↦ measurableSet_singleton _).compl
  have hpre : ∀ z : CladogramN n,
      coloredChainLaw hn z {ω | (t : ℕ∞) < coloredStoppingTime ω} =
        ((coloredChainLaw hn z).map coloredStoppingTime) (Set.Ioi (t : ℕ∞)) := fun z ↦
    (Measure.map_apply measurable_coloredStoppingTime hset).symm
  rw [hpre x, hpre y, coloredChainLaw_map_coloredStoppingTime_eq hn x y]

/-- Real-valued tail probabilities
`(coloredChainLaw hn x).real {ω | (t : ℕ∞) < coloredStoppingTime ω}` are independent of
$x \in \mathcal{C}_n$. -/
theorem coloredChainLaw_real_coloredStoppingTime_gt_eq {n : ℕ} (hn : 4 ≤ n)
    (x y : CladogramN n) (t : ℕ) :
    (coloredChainLaw hn x).real {ω | (t : ℕ∞) < coloredStoppingTime ω} =
      (coloredChainLaw hn y).real {ω | (t : ℕ∞) < coloredStoppingTime ω} := by
  simp [Measure.real, coloredChainLaw_coloredStoppingTime_gt_eq hn x y t]

/-! ### 3. Stopped Drift and Tail Bound on the Coupling Time -/

/-- Stopped colored cladogram $X_{t \wedge T}(\omega)$ at time $t \in \mathbb{N}$. -/
noncomputable def stoppedColoredAt {n : ℕ} (ω : ℕ → ColoredCladogram n) (t : ℕ) :
    ColoredCladogram n :=
  ω (if coloredStoppingTime ω ≤ (t : ℕ∞) then (coloredStoppingTime ω).toNat else t)

/-- At time $t = 0$, `stoppedColoredAt ω 0 = ω 0` for every trajectory `ω`. -/
@[simp]
theorem stoppedColoredAt_zero {n : ℕ} (ω : ℕ → ColoredCladogram n) :
    stoppedColoredAt ω 0 = ω 0 := by
  dsimp only [stoppedColoredAt]
  split_ifs with h0
  · have hle := (toNat_coloredStoppingTime_spec h0).1
    have heq : (coloredStoppingTime ω).toNat = 0 := by omega
    rw [heq]
  · rfl

/-- `ω ↦ stoppedColoredAt ω t` is measurable for every $t \in \mathbb{N}$. -/
@[fun_prop]
theorem measurable_stoppedColoredAt {n : ℕ} (t : ℕ) :
    Measurable fun ω : ℕ → ColoredCladogram n ↦ stoppedColoredAt ω t := by
  let idx : (ℕ → ColoredCladogram n) → ℕ :=
    fun ω ↦ if coloredStoppingTime ω ≤ (t : ℕ∞) then (coloredStoppingTime ω).toNat else t
  have hidx_set : ∀ k : ℕ, MeasurableSet (idx ⁻¹' {k}) := by
    intro k
    have heq : idx ⁻¹' {k} =
        (if k ≤ t then {ω | coloredStoppingTime ω = (k : ℕ∞)} else ∅) ∪
          (if t = k then {ω | coloredStoppingTime ω ≤ (t : ℕ∞)}ᶜ else ∅) := by
      ext ω
      simp only [idx, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
      by_cases hle : coloredStoppingTime ω ≤ (t : ℕ∞)
      · obtain ⟨hk_le, _⟩ := toNat_coloredStoppingTime_spec hle
        have hne_top : coloredStoppingTime ω ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top t) hle
        have hcoe : ((coloredStoppingTime ω).toNat : ℕ∞) = coloredStoppingTime ω :=
          ENat.natCast_toNat hne_top
        simp only [hle, ↓reduceIte]
        have hright : ω ∉ (if t = k then {ω | coloredStoppingTime ω ≤ (t : ℕ∞)}ᶜ else ∅) := by
          split_ifs <;> simp [hle]
        simp only [hright, or_false]
        by_cases hkt : k ≤ t
        · simp only [hkt, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h ▸ hcoe.symm, fun h ↦ by rw [h, ENat.toNat_natCast]⟩
        · simp only [hkt, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
          omega
      · simp only [hle, ↓reduceIte]
        have hleft : ω ∉ (if k ≤ t then {ω | coloredStoppingTime ω = (k : ℕ∞)} else ∅) := by
          split_ifs with hkt
          · simp only [Set.mem_ofPred_eq]
            exact fun heq_k ↦ hle (heq_k ▸ Nat.cast_le.mpr hkt)
          · simp
        simp only [hleft, false_or]
        by_cases htk : t = k
        · subst htk
          simp [hle]
        · simp [htk]
    rw [heq]
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · exact measurableSet_coloredStoppingTime_eq_coe k
      · exact MeasurableSet.empty
    · split_ifs
      · exact (measurableSet_coloredStoppingTime_le t).compl
      · exact MeasurableSet.empty
  intro A _
  have hpre : (fun ω : ℕ → ColoredCladogram n ↦ stoppedColoredAt ω t) ⁻¹' A =
      ⋃ k : ℕ, idx ⁻¹' {k} ∩ (fun ω ↦ ω k) ⁻¹' A := by
    ext ω
    change ω (idx ω) ∈ A ↔ _
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨idx ω, rfl, h⟩, fun ⟨k, hk, hA⟩ ↦ by rwa [hk]⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (hidx_set k).inter ((DiscreteMeasurableSpace.forall_measurableSet A).preimage
      (measurable_pi_apply k))

/-- Under `coloredChainLaw hn x`, `stoppedColoredAt ω t = ω t` almost everywhere because
`coloredMatrix n` absorbs at $3$ active colors. -/
theorem stoppedColoredAt_ae_eq {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) (t : ℕ) :
    (fun ω ↦ stoppedColoredAt ω t) =ᵐ[coloredChainLaw hn x] fun ω ↦ ω t := by
  filter_upwards [ae_absorbed_coloredChainLaw hn x] with ω habs
  dsimp only [stoppedColoredAt]
  split_ifs with ht
  · obtain ⟨hle, hs3⟩ := toNat_coloredStoppingTime_spec ht
    exact (habs hle hs3).symm
  · rfl

private lemma integrable_comp_fintype {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {μ : Measure Ω} [IsFiniteMeasure μ]
    (g : α → ℝ) {ψ : Ω → α} (hψ : Measurable ψ) :
    Integrable (fun ω ↦ g (ψ ω)) μ :=
  (integrable_map_measure (Integrable.of_finite (f := g) (μ := μ.map ψ)).aestronglyMeasurable
    hψ.aemeasurable).mp Integrable.of_finite

/-- At any $3$-color state $X$ (`¬ 4 ≤ X.numColors`), the expected one-step drift
`expectedPhiDrift X` vanishes. -/
theorem expectedPhiDrift_eq_zero_of_not_four_le {n : ℕ} {X : ColoredCladogram n}
    (h : ¬ 4 ≤ X.numColors) : expectedPhiDrift X = 0 := by
  rw [expectedPhiDrift_def]
  simp_rw [coloredMatrix_apply, coloredStepProb_of_not_four_le h]
  refine Finset.sum_eq_zero fun Y _ ↦ ?_
  by_cases hXY : X = Y
  · subst hXY
    ring
  · simp [hXY]

/-- One-step Markov expectation identity: under `coloredChainLaw hn x`,
$\mathbb{E}[\varphi(X_{t+1}) - \varphi(X_t)] = \mathbb{E}[\mathrm{expectedPhiDrift}(X_t)]$. -/
theorem integral_phi_succ_sub_eq_expectedPhiDrift {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n)
    (t : ℕ) :
    ∫ ω, (((ω (t + 1)).phi : ℝ) - ((ω t).phi : ℝ)) ∂(coloredChainLaw hn x) =
      ∫ ω, expectedPhiDrift (ω t) ∂(coloredChainLaw hn x) := by
  let P := coloredChainLaw hn x
  let g : ColoredCladogram n × ColoredCladogram n → ℝ :=
    fun p ↦ (p.2.phi : ℝ) - (p.1.phi : ℝ)
  have hpair : Measurable fun ω : ℕ → ColoredCladogram n ↦ (ω t, ω (t + 1)) :=
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  have hg_meas : Measurable g :=
    measurable_of_countable g
  calc ∫ ω, (((ω (t + 1)).phi : ℝ) - ((ω t).phi : ℝ)) ∂P
      = ∫ p, g p ∂(P.map (fun ω ↦ (ω t, ω (t + 1)))) :=
        (integral_map hpair.aemeasurable hg_meas.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂((P.map fun ω ↦ ω t) ⊗ₘ coloredKernel hn) := by
        rw [show P = markovChainLaw (Measure.dirac (addColors hn x)) (coloredKernel hn) from rfl,
          markovChainLaw_map_pair_succ]
    _ = ∫ X, (∫ Y, g (X, Y) ∂(coloredKernel hn X)) ∂(P.map fun ω ↦ ω t) :=
        Measure.integral_compProd Integrable.of_finite
    _ = ∫ X, expectedPhiDrift X ∂(P.map fun ω ↦ ω t) := by
        congr 1
        funext X
        rw [coloredKernel, integral_stochasticMatrixKernel]
        rfl
    _ = ∫ ω, expectedPhiDrift (ω t) ∂P :=
        integral_map (measurable_pi_apply t).aemeasurable
          (measurable_of_countable expectedPhiDrift).aestronglyMeasurable

/-- Under `coloredChainLaw hn x`, the expected increment of $\varphi$ along the stopped process
equals the integral of `expectedPhiDrift (ω t)` over `{ω | (t : ℕ∞) < coloredStoppingTime ω}`. -/
theorem integral_stoppedPhi_succ_sub_eq_setIntegral {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n)
    (t : ℕ) :
    ∫ ω, (((stoppedColoredAt ω (t + 1)).phi : ℝ) - ((stoppedColoredAt ω t).phi : ℝ))
        ∂(coloredChainLaw hn x) =
      ∫ ω in {ω | (t : ℕ∞) < coloredStoppingTime ω}, expectedPhiDrift (ω t)
        ∂(coloredChainLaw hn x) := by
  let P := coloredChainLaw hn x
  have hae_diff :
      (fun ω ↦ (((stoppedColoredAt ω (t + 1)).phi : ℝ) - ((stoppedColoredAt ω t).phi : ℝ)))
        =ᵐ[P] fun ω ↦ (((ω (t + 1)).phi : ℝ) - ((ω t).phi : ℝ)) := by
    filter_upwards [stoppedColoredAt_ae_eq hn x t, stoppedColoredAt_ae_eq hn x (t + 1)]
      with ω ht ht1
    rw [ht, ht1]
  rw [integral_congr_ae hae_diff, integral_phi_succ_sub_eq_expectedPhiDrift hn x t,
    ← integral_indicator (measurableSet_coe_lt_coloredStoppingTime t)]
  refine integral_congr_ae ?_
  filter_upwards [coe_lt_coloredStoppingTime_ae_iff hn x t] with ω hiff
  by_cases hlt : (t : ℕ∞) < coloredStoppingTime ω
  · simp [hlt]
  · have hnot4 : ¬ 4 ≤ (ω t).numColors := fun h4 ↦ hlt (hiff.mpr h4)
    simp [hlt, expectedPhiDrift_eq_zero_of_not_four_le hnot4]

/-- Monotonicity and unit-drift lower bound: for every $t \le m$,
$\mathbb{P}(T > m) \le \mathbb{E}[\varphi(X_{(t+1) \wedge T}) - \varphi(X_{t \wedge T})]$. -/
theorem real_coloredStoppingTime_gt_le_integral_stoppedPhi_sub {n : ℕ} (hn : 4 ≤ n)
    (x : CladogramN n) {t m : ℕ} (htm : t ≤ m) :
    (coloredChainLaw hn x).real {ω | (m : ℕ∞) < coloredStoppingTime ω} ≤
      ∫ ω, (((stoppedColoredAt ω (t + 1)).phi : ℝ) - ((stoppedColoredAt ω t).phi : ℝ))
        ∂(coloredChainLaw hn x) := by
  let P := coloredChainLaw hn x
  let Et : Set (ℕ → ColoredCladogram n) := {ω | (t : ℕ∞) < coloredStoppingTime ω}
  let Em : Set (ℕ → ColoredCladogram n) := {ω | (m : ℕ∞) < coloredStoppingTime ω}
  have hsub : Em ⊆ Et := fun ω (hω : (m : ℕ∞) < coloredStoppingTime ω) ↦
    (Nat.cast_le.mpr htm).trans_lt hω
  have hmono : P.real Em ≤ P.real Et := measureReal_mono hsub
  rw [integral_stoppedPhi_succ_sub_eq_setIntegral hn x t]
  refine hmono.trans ?_
  have hint : IntegrableOn (fun ω : ℕ → ColoredCladogram n ↦ expectedPhiDrift (ω t)) Et P :=
    (integrable_comp_fintype (expectedPhiDrift (n := n)) (measurable_pi_apply t)).integrableOn
  have hge := setIntegral_ge_of_const_le_real (measurableSet_coe_lt_coloredStoppingTime t)
    (measure_ne_top P Et)
    (fun ω hω ↦ one_le_expectedPhiDrift (ω t) ((coe_lt_coloredStoppingTime_iff ω t).mp hω t le_rfl))
    hint
  simpa only [one_mul] using hge

/-- **Tail bound for the $3$-color hitting time**: for every $n \ge 4$, initial cladogram
$x \in \mathcal{C}_n$, and integer $\beta \ge 1$,
$$
  \mathbb{P}_x(T > \beta n^2) \le \frac{1}{\beta}.
$$ -/
theorem coloredStoppingTime_tail_le_inv {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n)
    {β : ℕ} (hβ : 1 ≤ β) :
    (coloredChainLaw hn x).real {ω | ((β * n ^ 2 : ℕ) : ℕ∞) < coloredStoppingTime ω} ≤
      1 / (β : ℝ) := by
  let P := coloredChainLaw hn x
  let m := β * n ^ 2
  have hm_pos : 0 < m := by
    have hn2 : 0 < n ^ 2 := by positivity
    exact Nat.mul_pos hβ hn2
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hβ_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr hβ
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hsum_le :
      (m : ℝ) * P.real {ω | (m : ℕ∞) < coloredStoppingTime ω} ≤
        ∑ t ∈ Finset.range m,
          ∫ ω, (((stoppedColoredAt ω (t + 1)).phi : ℝ) - ((stoppedColoredAt ω t).phi : ℝ)) ∂P := by
    have hconst :
        (m : ℝ) * P.real {ω | (m : ℕ∞) < coloredStoppingTime ω} =
          ∑ _t ∈ Finset.range m, P.real {ω | (m : ℕ∞) < coloredStoppingTime ω} := by
      simp
    rw [hconst]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    exact real_coloredStoppingTime_gt_le_integral_stoppedPhi_sub hn x
      (Nat.le_of_lt (Finset.mem_range.mp ht))
  have hint_step : ∀ t : ℕ,
      Integrable (fun ω ↦
        (((stoppedColoredAt ω (t + 1)).phi : ℝ) - ((stoppedColoredAt ω t).phi : ℝ))) P := by
    intro t
    exact (integrable_comp_fintype (fun X : ColoredCladogram n ↦ (X.phi : ℝ))
        (measurable_stoppedColoredAt (t + 1))).sub
      (integrable_comp_fintype (fun X : ColoredCladogram n ↦ (X.phi : ℝ))
        (measurable_stoppedColoredAt t))
  have htele :
      (∑ t ∈ Finset.range m,
        ∫ ω, (((stoppedColoredAt ω (t + 1)).phi : ℝ) - ((stoppedColoredAt ω t).phi : ℝ)) ∂P) ≤
      (n : ℝ) ^ 2 := by
    rw [← integral_finsetSum (Finset.range m) fun t _ ↦ hint_step t]
    have hpt : ∀ ω : ℕ → ColoredCladogram n,
        (∑ t ∈ Finset.range m,
          (((stoppedColoredAt ω (t + 1)).phi : ℝ) - ((stoppedColoredAt ω t).phi : ℝ))) ≤
        (n : ℝ) ^ 2 := by
      intro ω
      rw [Finset.sum_range_sub fun t ↦ ((stoppedColoredAt ω t).phi : ℝ)]
      have hle_n2 : ((stoppedColoredAt ω m).phi : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (stoppedColoredAt ω m).phi_le_sq
      have h0_nonneg : (0 : ℝ) ≤ ((stoppedColoredAt ω 0).phi : ℝ) := Nat.cast_nonneg _
      linarith
    have hint_sum :
        Integrable (fun ω ↦ ∑ t ∈ Finset.range m,
          (((stoppedColoredAt ω (t + 1)).phi : ℝ) - ((stoppedColoredAt ω t).phi : ℝ))) P :=
      integrable_finsetSum (Finset.range m) fun t _ ↦ hint_step t
    calc (∫ ω, (∑ t ∈ Finset.range m,
            (((stoppedColoredAt ω (t + 1)).phi : ℝ) - ((stoppedColoredAt ω t).phi : ℝ))) ∂P)
        ≤ ∫ _ω, (n : ℝ) ^ 2 ∂P :=
          integral_mono hint_sum (integrable_const ((n : ℝ) ^ 2)) hpt
      _ = (n : ℝ) ^ 2 := by simp [P]
  have hmul_le : (m : ℝ) * P.real {ω | (m : ℕ∞) < coloredStoppingTime ω} ≤ (n : ℝ) ^ 2 :=
    hsum_le.trans htele
  have hdiv : P.real {ω | (m : ℕ∞) < coloredStoppingTime ω} ≤ (n : ℝ) ^ 2 / (m : ℝ) :=
    (le_div_iff₀' hm_r_pos).mpr hmul_le
  refine hdiv.trans_eq ?_
  have hm_cast : (m : ℝ) = (β : ℝ) * (n : ℝ) ^ 2 := by simp [m]
  rw [hm_cast]
  field_simp

/-- `ℝ≥0∞`-valued companion to `coloredStoppingTime_tail_le_inv`. -/
theorem coloredStoppingTime_tail_ennreal_le_inv {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n)
    {β : ℕ} (hβ : 1 ≤ β) :
    coloredChainLaw hn x {ω | ((β * n ^ 2 : ℕ) : ℕ∞) < coloredStoppingTime ω} ≤
      ENNReal.ofReal (1 / (β : ℝ)) := by
  have hne : coloredChainLaw hn x {ω | ((β * n ^ 2 : ℕ) : ℕ∞) < coloredStoppingTime ω} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal (coloredStoppingTime_tail_le_inv hn x hβ)

end Papers.arxiv_2609_16955
