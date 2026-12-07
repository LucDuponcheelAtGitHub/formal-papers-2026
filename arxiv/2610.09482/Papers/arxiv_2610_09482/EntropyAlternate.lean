module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriel Lacerda, "Typical expansive measures for
infinite-dimensional maps", arXiv:2610.09482 (v1), https://arxiv.org/abs/2610.09482. Original paper
copyright (c) 2026 Gabriel Lacerda, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Dynamics.Topological.MeasureExpansive.LocalEntropy
public import PaperLib.Dynamics.Topological.MeasureExpansive.ProductShift
public import Papers.arxiv_2610_09482.Defs

import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple

/-!
# Infinite-Entropy Ergodic Measures and Alternate Proof of Hilbert Cube Shift Expansiveness

This module formalizes Subsection 2.1 (*An alternate proof of Theorem A*) of `arXiv:2610.09482v1`.

Specifically, we prove:
1. Exact invariance and $\{0, 1\}$-measure dichotomy of the zero-measure dynamical-ball locus
   $X_\delta = \{x \in X : \mu(\Gamma_\delta(x)) = 0\}$ for ergodic invariant Borel probability
   measures, together with measure-expansiveness of every ergodic invariant Borel probability
   measure with infinite Kolmogorov–Sinai entropy on a compact metric Borel space
   (`Papers.«arxiv-2610.09482».preimage_setOf_measure_twoSidedBowenClosedBall_eq_zero`,
   `Papers.«arxiv-2610.09482».measure_setOf_measure_twoSidedBowenClosedBall_eq_zero_mem_zero_one`,
   `Papers.«arxiv-2610.09482».ergodic_infiniteEntropy_isMeasureExpansive`).
2. The explicit $m$-symbol Bernoulli factor
   $\psi_m : \mathbf{Q} \to \{0, \dots, m - 1\}^{\mathbb{Z}}$
   (`Papers.«arxiv-2610.09482».unitIntervalDigit`,
   `Papers.«arxiv-2610.09482».hilbertCubeBernoulliFactor`) intertwining the Hilbert cube shift
   $\sigma$ with the
   bilateral full shift $\sigma_m$ on `Fin m`, pushing the product Lebesgue measure $\mathfrak{L}$
   forward to the uniform bilateral Bernoulli product measure of Kolmogorov–Sinai entropy $\log m$
   (`Papers.«arxiv-2610.09482».kolmogorovSinaiEntropy_twoSidedShift_fin_uniform`), yielding
   $h_{\mathfrak{L}}(\sigma) \ge \log m$ for every $m$ and hence $h_{\mathfrak{L}}(\sigma) = \infty$
   (`Papers.«arxiv-2610.09482».kolmogorovSinaiEntropy_hilbertCubeShift_lebesgue`, plus
   $h_{\mathfrak{N}}(\sigma) = \infty$ for every Oxtoby–Ulam good measure $\nu$).
3. Strong mixing and ergodicity of $\mathfrak{L}$ (and of $\mathfrak{N} = \nu^{\mathbb{Z}}$ for any
   Oxtoby–Ulam good measure $\nu$) under the Hilbert cube shift $\sigma$
   (`Papers.«arxiv-2610.09482».isStronglyMixing_hilbertCubeShift_lebesgue`,
   `Papers.«arxiv-2610.09482».ergodic_hilbertCubeShift_lebesgue`,
   `IsGoodIntervalMeasure.ergodic_hilbertCubeShift_product`).
4. The resulting ergodic-theoretic alternate proof that $\sigma : \mathbf{Q} \simeq_t \mathbf{Q}$ is
   measure-expansive with respect to $\mathfrak{L}$ (and $\mathfrak{N}$)
   (`isMeasureExpansive_hilbertCubeShift_lebesgue_of_ergodic_infiniteEntropy`,
   `IsGoodIntervalMeasure.isMeasureExpansive_hilbertCubeShift_product_of_ergodic_infiniteEntropy`).

## Main declarations

- `Papers.«arxiv-2610.09482».preimage_setOf_measure_twoSidedBowenClosedBall_eq_zero`,
  `Papers.«arxiv-2610.09482».measure_setOf_measure_twoSidedBowenClosedBall_eq_zero_mem_zero_one`,
  `Papers.«arxiv-2610.09482».ergodic_infiniteEntropy_isMeasureExpansive`.
- `Papers.«arxiv-2610.09482».unitIntervalDigit`,
  `Papers.«arxiv-2610.09482».unitIntervalDigit_eq_iff_of_lt_one`,
  `Papers.«arxiv-2610.09482».unitIntervalDigit_eq_iff_of_succ_lt`,
  `Papers.«arxiv-2610.09482».measurePreserving_unitIntervalDigit`,
  `Papers.«arxiv-2610.09482».hilbertCubeBernoulliFactor`,
  `Papers.«arxiv-2610.09482».semiconj_hilbertCubeBernoulliFactor`,
  `Papers.«arxiv-2610.09482».measurePreserving_hilbertCubeBernoulliFactor`.
- `Papers.«arxiv-2610.09482».log_le_kolmogorovSinaiEntropy_twoSidedShift_fin_uniform`,
  `Papers.«arxiv-2610.09482».kolmogorovSinaiEntropy_twoSidedShift_fin_uniform`,
  `Papers.«arxiv-2610.09482».log_le_kolmogorovSinaiEntropy_hilbertCubeShift_lebesgue`,
  `Papers.«arxiv-2610.09482».kolmogorovSinaiEntropy_hilbertCubeShift_lebesgue`,
  `IsGoodIntervalMeasure.noAtoms`,
  `IsGoodIntervalMeasure.kolmogorovSinaiEntropy_hilbertCubeShift_product`.
- `Papers.«arxiv-2610.09482».isStronglyMixing_hilbertCubeShift_lebesgue`,
  `Papers.«arxiv-2610.09482».tendsto_measure_inter_preimage_hilbertCubeShift_lebesgue`,
  `Papers.«arxiv-2610.09482».ergodic_hilbertCubeShift_lebesgue`,
  `IsGoodIntervalMeasure.isStronglyMixing_hilbertCubeShift_product`,
  `IsGoodIntervalMeasure.ergodic_hilbertCubeShift_product`.
-
  `isMeasureExpansive_hilbertCubeShift_lebesgue_of_ergodic_infiniteEntropy`,
  `IsGoodIntervalMeasure.isMeasureExpansive_hilbertCubeShift_product_of_ergodic_infiniteEntropy`.

## Source correspondence

Corresponds to Gabriel Lacerda, *Typical expansive measures for infinite-dimensional maps*,
`arXiv:2610.09482v1`:

- Subsection 2.1, Lemma 2.2
  (`\label{lemma:ergodic-invariant-measure-infinite-entropy-is-expansive}`):
  `Papers.«arxiv-2610.09482».preimage_setOf_measure_twoSidedBowenClosedBall_eq_zero`,
  `Papers.«arxiv-2610.09482».measure_setOf_measure_twoSidedBowenClosedBall_eq_zero_mem_zero_one`,
  `Papers.«arxiv-2610.09482».ergodic_infiniteEntropy_isMeasureExpansive`.
- Subsection 2.1, Remark 2.4 (`\label{remark:product-lebesgue-measure-infinite-entropy}`):
  `Papers.«arxiv-2610.09482».unitIntervalDigit`,
  `Papers.«arxiv-2610.09482».unitIntervalDigit_eq_iff_of_lt_one`,
  `Papers.«arxiv-2610.09482».unitIntervalDigit_eq_iff_of_succ_lt`,
  `Papers.«arxiv-2610.09482».measurePreserving_unitIntervalDigit`,
  `Papers.«arxiv-2610.09482».hilbertCubeBernoulliFactor`,
  `Papers.«arxiv-2610.09482».semiconj_hilbertCubeBernoulliFactor`,
  `Papers.«arxiv-2610.09482».measurePreserving_hilbertCubeBernoulliFactor`,
  `Papers.«arxiv-2610.09482».log_le_kolmogorovSinaiEntropy_twoSidedShift_fin_uniform`,
  `Papers.«arxiv-2610.09482».kolmogorovSinaiEntropy_twoSidedShift_fin_uniform`,
  `Papers.«arxiv-2610.09482».log_le_kolmogorovSinaiEntropy_hilbertCubeShift_lebesgue`,
  `Papers.«arxiv-2610.09482».kolmogorovSinaiEntropy_hilbertCubeShift_lebesgue`,
  `IsGoodIntervalMeasure.kolmogorovSinaiEntropy_hilbertCubeShift_product`.
- Subsection 2.1, Lemma 2.3 (`\label{lemma:product-lebesgue-measure-ergodic}`):
  `Papers.«arxiv-2610.09482».isStronglyMixing_hilbertCubeShift_lebesgue`,
  `Papers.«arxiv-2610.09482».tendsto_measure_inter_preimage_hilbertCubeShift_lebesgue`,
  `Papers.«arxiv-2610.09482».ergodic_hilbertCubeShift_lebesgue`,
  `IsGoodIntervalMeasure.isStronglyMixing_hilbertCubeShift_product`,
  `IsGoodIntervalMeasure.ergodic_hilbertCubeShift_product`.
- Subsection 2.1, Alternate proof of Theorem A (`\label{theo:shift-map-measure-expansive}`):
  `isMeasureExpansive_hilbertCubeShift_lebesgue_of_ergodic_infiniteEntropy`,
  `IsGoodIntervalMeasure.isMeasureExpansive_hilbertCubeShift_product_of_ergodic_infiniteEntropy`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09482

open Dynamics PaperLib.Dynamics Set Filter Topology MeasureTheory ExpGrowth
open scoped Papers.arxiv_2610_09482 ENNReal NNReal unitInterval

/-! ### Section 1: Zero-measure dynamical-ball locus and infinite-entropy ergodic expansiveness -/

section ErgodicInfiniteEntropy

/-- For any `f`-invariant Borel measure `μ` on a pseudometric space `X` with an opens-measurable
σ-algebra, the zero-measure dynamical-ball locus `{x : X | μ (twoSidedBowenClosedBall f δ x) = 0}`
is strictly invariant under `f⁻¹`. -/
theorem preimage_setOf_measure_twoSidedBowenClosedBall_eq_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X ≃ₜ X} {μ : Measure X}
    (hmp : MeasurePreserving f μ μ) (δ : ℝ) :
    ⇑f ⁻¹' {x : X | μ (twoSidedBowenClosedBall f δ x) = 0} =
      {x : X | μ (twoSidedBowenClosedBall f δ x) = 0} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [← hmp.measure_preimage measurableSet_twoSidedBowenClosedBall.nullMeasurableSet,
    preimage_twoSidedBowenClosedBall]

/-- On a compact pseudometric space with an opens-measurable σ-algebra, if `μ` is an ergodic
`f`-invariant probability measure, then `{x : X | μ (twoSidedBowenClosedBall f δ x) = 0}` has
`μ`-measure either `0` or `1` for every `δ : ℝ`. -/
theorem measure_setOf_measure_twoSidedBowenClosedBall_eq_zero_mem_zero_one {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X ≃ₜ X} {μ : Measure X} [IsProbabilityMeasure μ] (hf : Ergodic f μ) (δ : ℝ) :
    μ {x : X | μ (twoSidedBowenClosedBall f δ x) = 0} ∈ ({0, 1} : Set ℝ≥0∞) := by
  let S : Set X := {x : X | μ (twoSidedBowenClosedBall f δ x) = 0}
  have hS_meas : NullMeasurableSet S μ :=
    measurableSet_setOf_measure_twoSidedBowenClosedBall_eq_zero.nullMeasurableSet
  have hS_ae : (⇑f ⁻¹' S : Set X) =ᵐ[μ] S := by
    rw [preimage_setOf_measure_twoSidedBowenClosedBall_eq_zero hf.toMeasurePreserving δ]
  exact hf.prob_eq_zero_or_one hS_meas hS_ae

/-- On a compact metric Borel space `X`, every ergodic `f`-invariant Borel probability measure `μ`
with infinite Kolmogorov–Sinai entropy (`kolmogorovSinaiEntropy f μ = ⊤`) is measure-expansive for
`f`. -/
theorem ergodic_infiniteEntropy_isMeasureExpansive {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hf : Ergodic f μ) (hent : MeasureTheory.kolmogorovSinaiEntropy f μ = ⊤) :
    IsMeasureExpansive f μ :=
  isMeasureExpansive_of_ergodic_kolmogorovSinaiEntropy_eq_top hf hent

end ErgodicInfiniteEntropy

/-! ### Section 2: Finite Bernoulli shift factors and infinite entropy of the Hilbert cube shift -/

section BernoulliFactorsAndEntropy

/-- Base-$m$ digit discretization of `unitInterval` into `Fin m` (`m ≥ 1`), sending
`t ∈ [i / m, (i + 1) / m)` to `i` on `[0, 1)` and clamping the right endpoint `1` to `m - 1`. -/
noncomputable def unitIntervalDigit (m : ℕ) [NeZero m] (t : unitInterval) : Fin m :=
  ⟨min ⌊(m : ℝ) * (t : ℝ)⌋₊ (m - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one)⟩

/-- Definitional unfolding of `Papers.«arxiv-2610.09482».unitIntervalDigit`. -/
lemma unitIntervalDigit_def (m : ℕ) [NeZero m] (t : unitInterval) :
    unitIntervalDigit m t =
      ⟨min ⌊(m : ℝ) * (t : ℝ)⌋₊ (m - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one)⟩ :=
  rfl

/-- For every `t ∈ [0, 1)` and `i : Fin m`, `unitIntervalDigit m t = i` holds if and only if
`(t : ℝ) ∈ [i / m, (i + 1) / m)`. -/
theorem unitIntervalDigit_eq_iff_of_lt_one {m : ℕ} [NeZero m] {t : unitInterval}
    (ht1 : (t : ℝ) < 1) (i : Fin m) :
    unitIntervalDigit m t = i ↔
      (t : ℝ) ∈ Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)) := by
  have hm_pos_nat : 0 < m := NeZero.pos m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have ht0 : 0 ≤ (t : ℝ) := _root_.unitInterval.nonneg t
  have hmt_nn : 0 ≤ (m : ℝ) * (t : ℝ) := mul_nonneg hm_pos.le ht0
  have hfloor_lt : ⌊(m : ℝ) * (t : ℝ)⌋₊ < m := by
    rw [Nat.floor_lt hmt_nn]
    calc (m : ℝ) * (t : ℝ) < (m : ℝ) * 1 := mul_lt_mul_of_pos_left ht1 hm_pos
      _ = (m : ℝ) := mul_one _
  have hmin : min ⌊(m : ℝ) * (t : ℝ)⌋₊ (m - 1) = ⌊(m : ℝ) * (t : ℝ)⌋₊ :=
    Nat.min_eq_left (by omega)
  rw [Fin.ext_iff, unitIntervalDigit_def]
  change min ⌊(m : ℝ) * (t : ℝ)⌋₊ (m - 1) = i.1 ↔ _
  rw [hmin, Nat.floor_eq_iff hmt_nn, Set.mem_Ico, div_le_iff₀ hm_pos, lt_div_iff₀ hm_pos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- For every non-terminal symbol `i : Fin m` (`i.1 + 1 < m`) and every `t : unitInterval`
(including `t = 1`), `unitIntervalDigit m t = i` holds if and only if
`(t : ℝ) ∈ [i / m, (i + 1) / m)`. -/
theorem unitIntervalDigit_eq_iff_of_succ_lt {m : ℕ} [NeZero m] {i : Fin m} (hi : i.1 + 1 < m)
    (t : unitInterval) :
    unitIntervalDigit m t = i ↔
      (t : ℝ) ∈ Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)) := by
  rcases lt_or_eq_of_le (_root_.unitInterval.le_one t) with ht1 | ht_eq1
  · exact unitIntervalDigit_eq_iff_of_lt_one ht1 i
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have h_not_in : (t : ℝ) ∉ Set.Ico ((i.1 : ℝ) / (m : ℝ)) (((i.1 : ℝ) + 1) / (m : ℝ)) := by
      rw [ht_eq1, Set.mem_Ico]
      intro ⟨_, hlt⟩
      have hi1_lt : (i.1 : ℝ) + 1 < (m : ℝ) := by exact_mod_cast hi
      have hdiv_lt : ((i.1 : ℝ) + 1) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr hi1_lt
      linarith
    have h_ne : unitIntervalDigit m t ≠ i := by
      rw [ne_eq, Fin.ext_iff, unitIntervalDigit_def]
      change min ⌊(m : ℝ) * (t : ℝ)⌋₊ (m - 1) ≠ i.1
      rw [ht_eq1, mul_one, Nat.floor_natCast, Nat.min_eq_right (Nat.sub_le m 1)]
      omega
    exact ⟨fun h ↦ absurd h h_ne, fun h ↦ absurd h h_not_in⟩

private lemma preimage_unitIntervalDigit_singleton (m : ℕ) [NeZero m] (i : Fin m) :
    MeasurableSet (unitIntervalDigit m ⁻¹' {i}) ∧
      MeasureTheory.volume (unitIntervalDigit m ⁻¹' {i}) = (m : ℝ≥0∞)⁻¹ := by
  have hm_pos_nat : 0 < m := NeZero.pos m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  let a : unitInterval :=
    ⟨(i.1 : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hm_pos.le,
      div_le_one_of_le₀ (by exact_mod_cast i.2.le) hm_pos.le⟩
  have hvol_inv : ENNReal.ofReal (1 / (m : ℝ)) = (m : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hm_pos, ENNReal.ofReal_natCast]
  by_cases hi : i.1 + 1 < m
  · let b : unitInterval :=
      ⟨((i.1 : ℝ) + 1) / (m : ℝ), div_nonneg (by positivity) hm_pos.le,
        div_le_one_of_le₀ (by exact_mod_cast hi.le) hm_pos.le⟩
    have hset : unitIntervalDigit m ⁻¹' {i} = Set.Ico a b := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, unitIntervalDigit_eq_iff_of_succ_lt hi,
        Set.mem_Ico]
      rfl
    rw [hset]
    refine ⟨measurableSet_Ico, ?_⟩
    rw [_root_.unitInterval.volume_Ico a b]
    have hdiff : (b : ℝ) - (a : ℝ) = 1 / (m : ℝ) := by
      dsimp only [a, b]; field_simp [hm_pos.ne']; ring
    rw [hdiff, hvol_inv]
  · have hi_eq : i.1 + 1 = m := by omega
    have hset : unitIntervalDigit m ⁻¹' {i} = Set.Ici a := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici]
      rcases lt_or_eq_of_le (_root_.unitInterval.le_one t) with ht1 | ht_eq1
      · rw [unitIntervalDigit_eq_iff_of_lt_one ht1 i, Set.mem_Ico]
        have h1 : ((i.1 : ℝ) + 1) / (m : ℝ) = 1 := by
          have hcast : (i.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hi_eq
          rw [hcast, div_self hm_pos.ne']
        rw [h1]
        exact ⟨fun h ↦ Subtype.coe_le_coe.mp h.1, fun h ↦ ⟨Subtype.coe_le_coe.mpr h, ht1⟩⟩
      · have hdig1 : unitIntervalDigit m t = i := by
          rw [Fin.ext_iff, unitIntervalDigit_def]
          change min ⌊(m : ℝ) * (t : ℝ)⌋₊ (m - 1) = i.1
          rw [ht_eq1, mul_one, Nat.floor_natCast, Nat.min_eq_right (Nat.sub_le m 1)]
          omega
        have ha_le : a ≤ t := Subtype.coe_le_coe.mp (ht_eq1 ▸ _root_.unitInterval.le_one a)
        exact ⟨fun _ ↦ ha_le, fun _ ↦ hdig1⟩
    rw [hset]
    refine ⟨measurableSet_Ici, ?_⟩
    rw [_root_.unitInterval.volume_Ici a]
    have hdiff : 1 - (a : ℝ) = 1 / (m : ℝ) := by
      have hcast : (i.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hi_eq
      dsimp only [a]
      field_simp [hm_pos.ne']
      linarith
    rw [hdiff, hvol_inv]

/-- The digit map `Papers.«arxiv-2610.09482».unitIntervalDigit m` pushes Lebesgue measure on
`unitInterval` forward
to the uniform probability measure `ProbabilityTheory.uniformOn Set.univ` on `Fin m`. -/
theorem measurePreserving_unitIntervalDigit (m : ℕ) [NeZero m] :
    MeasurePreserving (unitIntervalDigit m) MeasureTheory.volume
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) := by
  have hmeas : Measurable (unitIntervalDigit m) := fun s _ ↦ by
    have hs : unitIntervalDigit m ⁻¹' s = ⋃ i ∈ s, unitIntervalDigit m ⁻¹' {i} := by
      ext t; simp
    rw [hs]
    exact (Set.toFinite s).measurableSet_biUnion fun i _ ↦
      (preimage_unitIntervalDigit_singleton m i).1
  refine ⟨hmeas, Measure.ext_of_singleton fun i ↦ ?_⟩
  rw [Measure.map_apply hmeas (measurableSet_singleton i),
    (preimage_unitIntervalDigit_singleton m i).2, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton i, Fintype.card_fin, one_div]

/-- Coordinatewise $m$-symbol Bernoulli factor map
$\psi_m : [0, 1]^{\mathbb{Z}} \to (\mathrm{Fin}\, m)^{\mathbb{Z}}$, applying
`Papers.«arxiv-2610.09482».unitIntervalDigit m` at each integer coordinate. -/
noncomputable def hilbertCubeBernoulliFactor (m : ℕ) [NeZero m] (ξ : ℤ → unitInterval) (n : ℤ) :
    Fin m :=
  unitIntervalDigit m (ξ n)

/-- Definitional unfolding of `Papers.«arxiv-2610.09482».hilbertCubeBernoulliFactor`. -/
lemma hilbertCubeBernoulliFactor_def (m : ℕ) [NeZero m] (ξ : ℤ → unitInterval) (n : ℤ) :
    hilbertCubeBernoulliFactor m ξ n = unitIntervalDigit m (ξ n) := rfl

@[simp, grind =]
lemma hilbertCubeBernoulliFactor_apply (m : ℕ) [NeZero m] (ξ : ℤ → unitInterval) (n : ℤ) :
    hilbertCubeBernoulliFactor m ξ n = unitIntervalDigit m (ξ n) := rfl

/-- `Papers.«arxiv-2610.09482».hilbertCubeBernoulliFactor m` intertwines
`Papers.«arxiv-2610.09482».hilbertCubeShift` with the
bilateral full shift `Dynamics.twoSidedShift (Fin m)`. -/
theorem semiconj_hilbertCubeBernoulliFactor (m : ℕ) [NeZero m] :
    Function.Semiconj (hilbertCubeBernoulliFactor m) hilbertCubeShift (twoSidedShift (Fin m)) :=
  fun _ ↦ funext fun _ ↦ rfl

/-- `Papers.«arxiv-2610.09482».hilbertCubeBernoulliFactor m` pushes
`Papers.«arxiv-2610.09482».hilbertCubeLebesgue` forward to the
bilateral uniform Bernoulli product measure on `ℤ → Fin m`. -/
theorem measurePreserving_hilbertCubeBernoulliFactor (m : ℕ) [NeZero m] :
    MeasurePreserving (hilbertCubeBernoulliFactor m) hilbertCubeLebesgue
      (Measure.infinitePi fun _ : ℤ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) := by
  have hdig := measurePreserving_unitIntervalDigit m
  refine ⟨Measurable.of_eval fun n ↦ hdig.measurable.comp (measurable_pi_apply n), ?_⟩
  have heq : hilbertCubeBernoulliFactor m = fun (ξ : ℤ → unitInterval) (n : ℤ) ↦
      unitIntervalDigit m (ξ n) := rfl
  rw [heq, hilbertCubeLebesgue_def,
    Measure.infinitePi_map_pi (fun _ : ℤ ↦ MeasureTheory.volume) (fun _ ↦ hdig.measurable)]
  simp_rw [hdig.map_eq]

/-- Lower bound `ENNReal.ofReal (Real.log m) ≤ kolmogorovSinaiEntropy` for the bilateral uniform
Bernoulli shift on `ℤ → Fin m`. -/
theorem log_le_kolmogorovSinaiEntropy_twoSidedShift_fin_uniform (m : ℕ) [NeZero m] :
    ENNReal.ofReal (Real.log (m : ℝ)) ≤
      MeasureTheory.kolmogorovSinaiEntropy (twoSidedShift (Fin m))
        (Measure.infinitePi fun _ : ℤ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) := by
  classical
  let ν : Measure (Fin m) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))
  let pts : Finset (Set (Fin m)) := Finset.univ.image (fun i : Fin m ↦ ({i} : Set (Fin m)))
  let P : Finpartition (Set.univ : Set (Fin m)) :=
    { parts := pts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
        exact Set.disjoint_singleton.mpr fun hij ↦ hAB (congrArg _ hij)
      sup_parts := by
        simp only [pts, Finset.sup_image, Function.id_comp, Finset.sup_set_eq_biUnion]
        ext x; simp
      bot_notMem := by simp [pts] }
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hP_ent : MeasureTheory.partitionEntropy ν P = Real.log (m : ℝ) := by
    rw [MeasureTheory.partitionEntropy_def, show P.parts = pts from rfl,
      Finset.sum_image (fun _ _ _ _ h ↦ Set.singleton_injective h)]
    have hpt : ∀ i : Fin m, ν.real {i} = (m : ℝ)⁻¹ := fun i ↦ by
      rw [Measure.real, ProbabilityTheory.uniformOn_univ, Measure.count_singleton i,
        Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
    simp_rw [hpt, Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hm_pos.ne', one_mul]
  rw [← hP_ent]
  exact partitionEntropy_le_kolmogorovSinaiEntropy_twoSidedShift ν
    (fun _ _ ↦ MeasurableSet.of_discrete)

private lemma coverEntropy_twoSidedShift_fin_le_log (m : ℕ) [NeZero m] :
    let _ : MetricSpace (ℤ → Fin m) := twoSidedShiftMetricSpace (Fin m)
    coverEntropy ⇑(twoSidedShift (Fin m)) Set.univ ≤ ENNReal.log (m : ℝ≥0∞) := by
  dsimp only
  let _ : MetricSpace (ℤ → Fin m) := twoSidedShiftMetricSpace (Fin m)
  rw [coverEntropy_eq_sSup_metricSpan]
  refine sSup_le ?_
  rintro _ ⟨ε, hε, rfl⟩
  obtain ⟨M, hM_lt⟩ : ∃ M : ℕ, (1 / 2 : ℝ) ^ M < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  let N : ℕ := (Finset.range M).sup fun r ↦ (intNatEquiv.symm r).natAbs
  have hdist_le : ∀ {x y : ℤ → Fin m},
      (∀ r : ℕ, r < M → x (intNatEquiv.symm r) = y (intNatEquiv.symm r)) →
      dist x y ≤ (1 / 2 : ℝ) ^ M := fun {x y} heq ↦ by
    let _ : MetricSpace (ℕ → Fin m) := oneSidedShiftMetricSpace (Fin m)
    let φ : (ℤ → Fin m) → (ℕ → Fin m) := fun z r ↦ z (intNatEquiv.symm r)
    change dist (φ x) (φ y) ≤ (1 / 2 : ℝ) ^ M
    exact PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr heq)
  have hspan_card : ∀ n : ℕ, 1 ≤ n →
      metricSpanMincard ⇑(twoSidedShift (Fin m)) Set.univ n ε ≤
        ((m ^ (2 * N + 1) * m ^ n : ℕ) : ℕ∞) := fun n _ ↦ by
    classical
    let embed : (Fin (n + (2 * N + 1)) → Fin m) → (ℤ → Fin m) := fun w j ↦
      if hj : -(N : ℤ) ≤ j ∧ j < (n : ℤ) + (N : ℤ) + 1 then
        w ⟨(j + (N : ℤ)).toNat, by omega⟩
      else 0
    let S : Finset (ℤ → Fin m) := Finset.univ.image embed
    have hS_span : IsMetricSpanning ⇑(twoSidedShift (Fin m)) Set.univ n ε (S : Set (ℤ → Fin m)) :=
      fun y _ ↦ by
        let wy : Fin (n + (2 * N + 1)) → Fin m := fun q ↦ y ((q.1 : ℤ) - (N : ℤ))
        refine ⟨embed wy, Finset.mem_coe.mpr (Finset.mem_image_of_mem embed (Finset.mem_univ wy)),
          fun k hk ↦ lt_of_le_of_lt (hdist_le fun r hr ↦ ?_) hM_lt⟩
        rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
        have hr_abs : (intNatEquiv.symm r).natAbs ≤ N :=
          Finset.le_sup (f := fun r ↦ (intNatEquiv.symm r).natAbs) (Finset.mem_range.mpr hr)
        have hbounds : -(N : ℤ) ≤ intNatEquiv.symm r + (k : ℤ) ∧
            intNatEquiv.symm r + (k : ℤ) < (n : ℤ) + (N : ℤ) + 1 := by omega
        dsimp only [embed, wy]
        rw [dite_eq_left hbounds]
        exact congrArg y (by omega)
    calc metricSpanMincard ⇑(twoSidedShift (Fin m)) Set.univ n ε
        ≤ (S.card : ℕ∞) := by
          rw [metricSpanMincard_def]
          exact iInf₂_le S hS_span
      _ ≤ ((Fintype.card (Fin (n + (2 * N + 1)) → Fin m) : ℕ) : ℕ∞) := by
          exact_mod_cast Finset.card_image_le.trans (by simp)
      _ = ((m ^ (2 * N + 1) * m ^ n : ℕ) : ℕ∞) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, mul_comm]
  have hev : ∀ᶠ n : ℕ in atTop,
      (metricSpanMincard ⇑(twoSidedShift (Fin m)) Set.univ n ε : ℝ≥0∞) ≤
        ((m ^ (2 * N + 1) : ℕ) : ℝ≥0∞) * ((m : ℝ≥0∞) ^ n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 := ENat.toENNReal_mono (hspan_card n hn)
    simpa [Nat.cast_mul, Nat.cast_pow] using h1
  exact (expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top _) hev).trans_eq expGrowthSup_pow

/-- Exact Kolmogorov–Sinai entropy of the bilateral uniform Bernoulli shift on `ℤ → Fin m`
(`m ≥ 1`): `kolmogorovSinaiEntropy (twoSidedShift (Fin m)) (uniformOn Set.univ)^ℤ = log m`. -/
theorem kolmogorovSinaiEntropy_twoSidedShift_fin_uniform (m : ℕ) [NeZero m] :
    MeasureTheory.kolmogorovSinaiEntropy (twoSidedShift (Fin m))
        (Measure.infinitePi fun _ : ℤ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) =
      ENNReal.ofReal (Real.log (m : ℝ)) := by
  refine le_antisymm ?_ (log_le_kolmogorovSinaiEntropy_twoSidedShift_fin_uniform m)
  let _ : MetricSpace (ℤ → Fin m) := twoSidedShiftMetricSpace (Fin m)
  let ν : Measure (Fin m) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))
  have _ : Nonempty (Fin m) := ⟨0⟩
  have _ : Nonempty (ℤ → Fin m) := ⟨fun _ ↦ 0⟩
  have hmp : MeasurePreserving (twoSidedShift (Fin m))
      (Measure.infinitePi fun _ : ℤ ↦ ν) (Measure.infinitePi fun _ : ℤ ↦ ν) :=
    measurePreserving_twoSidedShift_infinitePi ν
  have hle_cov :
      (MeasureTheory.kolmogorovSinaiEntropy (twoSidedShift (Fin m))
        (Measure.infinitePi fun _ : ℤ ↦ ν) : EReal) ≤ ENNReal.log (m : ℝ≥0∞) :=
    (kolmogorovSinaiEntropy_le_coverEntropy_metric (twoSidedShift (Fin m)).continuous hmp).trans
      (coverEntropy_twoSidedShift_fin_le_log m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hlog_eq : ENNReal.log (m : ℝ≥0∞) =
      ((ENNReal.ofReal (Real.log (m : ℝ)) : ℝ≥0∞) : EReal) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (by positivity),
      EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg hm_ge1)]
  rw [hlog_eq] at hle_cov
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hle_cov

/-- Factor lower bound `ENNReal.ofReal (Real.log m) ≤ kolmogorovSinaiEntropy` for the Hilbert cube
shift `hilbertCubeShift` with respect to `hilbertCubeLebesgue`, proved via the $m$-symbol Bernoulli
factor `Papers.«arxiv-2610.09482».hilbertCubeBernoulliFactor m`. -/
theorem log_le_kolmogorovSinaiEntropy_hilbertCubeShift_lebesgue (m : ℕ) :
    ENNReal.ofReal (Real.log (m : ℝ)) ≤
      MeasureTheory.kolmogorovSinaiEntropy hilbertCubeShift hilbertCubeLebesgue := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · have hm_nz : NeZero m := ⟨hm_pos.ne'⟩
    rw [← kolmogorovSinaiEntropy_twoSidedShift_fin_uniform m]
    exact (measurePreserving_twoSidedShift_infinitePi
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))).kolmogorovSinaiEntropy_le_of_semiconj
        (measurePreserving_hilbertCubeBernoulliFactor m)
        (semiconj_hilbertCubeBernoulliFactor m)

/-- The product Lebesgue measure `Papers.«arxiv-2610.09482».hilbertCubeLebesgue` has infinite
Kolmogorov–Sinai
entropy (`= ⊤`) with respect to `Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem kolmogorovSinaiEntropy_hilbertCubeShift_lebesgue :
    MeasureTheory.kolmogorovSinaiEntropy hilbertCubeShift hilbertCubeLebesgue = ⊤ := by
  by_contra hne_top
  let h := MeasureTheory.kolmogorovSinaiEntropy hilbertCubeShift hilbertCubeLebesgue
  let m : ℕ := ⌈Real.exp (h.toReal + 1)⌉₊
  have hexp_le : Real.exp (h.toReal + 1) ≤ (m : ℝ) := Nat.le_ceil _
  have h1_lt : h.toReal + 1 ≤ Real.log (m : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have hlog_le : ENNReal.ofReal (Real.log (m : ℝ)) ≤ ENNReal.ofReal h.toReal :=
    (log_le_kolmogorovSinaiEntropy_hilbertCubeShift_lebesgue m).trans_eq
      (ENNReal.ofReal_toReal hne_top).symm
  linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hlog_le]

/-- Every Oxtoby–Ulam good measure on `unitInterval` is atomless (`NullSingletonClass ν`). -/
theorem IsGoodIntervalMeasure.noAtoms {ν : Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    NullSingletonClass ν := by
  obtain ⟨φ, hφ⟩ := hν.exists_homeomorph_apply_eq_volume_image
  exact ⟨fun x ↦ by rw [hφ {x}, Set.image_singleton, measure_singleton]⟩

/-- For every Oxtoby–Ulam good measure `ν` on `unitInterval`, the product measure
`Papers.«arxiv-2610.09482».hilbertCubeProductMeasure ν` has infinite Kolmogorov–Sinai entropy (`=
⊤`) with respect to
`Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem IsGoodIntervalMeasure.kolmogorovSinaiEntropy_hilbertCubeShift_product
    {ν : Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    MeasureTheory.kolmogorovSinaiEntropy hilbertCubeShift (hilbertCubeProductMeasure ν) = ⊤ := by
  have hprob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hno : NullSingletonClass ν := hν.noAtoms
  rw [hilbertCubeShift_def, hilbertCubeProductMeasure_def]
  exact kolmogorovSinaiEntropy_twoSidedShift_infinitePi_eq_top ν

end BernoulliFactorsAndEntropy

/-! ### Section 3: Strong mixing and ergodicity of product measures on the Hilbert cube -/

section MixingAndErgodicity

/-- The Hilbert cube shift `Papers.«arxiv-2610.09482».hilbertCubeShift` is strongly mixing with
respect to the
product Lebesgue measure `Papers.«arxiv-2610.09482».hilbertCubeLebesgue`. -/
theorem isStronglyMixing_hilbertCubeShift_lebesgue :
    MeasureTheory.IsStronglyMixing hilbertCubeShift hilbertCubeLebesgue := by
  rw [hilbertCubeShift_def, hilbertCubeLebesgue_def]
  exact isStronglyMixing_twoSidedShift_infinitePi MeasureTheory.volume

/-- Asymptotic independence `𝔏(E₁ ∩ σ⁻ⁿ(E₂)) → 𝔏(E₁) * 𝔏(E₂)` as `n → ∞` for measurable subsets
`E₁, E₂` of the Hilbert cube under `Papers.«arxiv-2610.09482».hilbertCubeShift` and
`Papers.«arxiv-2610.09482».hilbertCubeLebesgue`.
-/
theorem tendsto_measure_inter_preimage_hilbertCubeShift_lebesgue
    {E₁ E₂ : Set (ℤ → unitInterval)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    Tendsto (fun n : ℕ ↦ hilbertCubeLebesgue (E₁ ∩ (⇑hilbertCubeShift)^[n] ⁻¹' E₂))
      atTop (𝓝 (hilbertCubeLebesgue E₁ * hilbertCubeLebesgue E₂)) := by
  rw [hilbertCubeShift_def, hilbertCubeLebesgue_def]
  exact tendsto_measure_inter_preimage_twoSidedShift_infinitePi MeasureTheory.volume hE₁ hE₂

/-- The product Lebesgue measure `Papers.«arxiv-2610.09482».hilbertCubeLebesgue` is ergodic for the
Hilbert cube
shift `Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem ergodic_hilbertCubeShift_lebesgue :
    Ergodic hilbertCubeShift hilbertCubeLebesgue :=
  isStronglyMixing_hilbertCubeShift_lebesgue.ergodic

/-- For every Oxtoby–Ulam good measure `ν` on `unitInterval`,
`Papers.«arxiv-2610.09482».hilbertCubeShift` is
strongly mixing with respect to `Papers.«arxiv-2610.09482».hilbertCubeProductMeasure ν`. -/
theorem IsGoodIntervalMeasure.isStronglyMixing_hilbertCubeShift_product
    {ν : Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    MeasureTheory.IsStronglyMixing hilbertCubeShift (hilbertCubeProductMeasure ν) := by
  have hprob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [hilbertCubeShift_def, hilbertCubeProductMeasure_def]
  exact isStronglyMixing_twoSidedShift_infinitePi ν

/-- For every Oxtoby–Ulam good measure `ν` on `unitInterval`,
`Papers.«arxiv-2610.09482».hilbertCubeProductMeasure ν`
is ergodic for `Papers.«arxiv-2610.09482».hilbertCubeShift`. -/
theorem IsGoodIntervalMeasure.ergodic_hilbertCubeShift_product
    {ν : Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    Ergodic hilbertCubeShift (hilbertCubeProductMeasure ν) :=
  hν.isStronglyMixing_hilbertCubeShift_product.ergodic

end MixingAndErgodicity

/-! ### Section 4: Ergodic-theoretic alternate proof of Hilbert cube shift expansiveness -/

section AlternateExpansivenessProof

attribute [local instance] hilbertCubeMetricSpace

/-- Ergodic-theoretic proof that `Papers.«arxiv-2610.09482».hilbertCubeShift` is measure-expansive
with respect to
`Papers.«arxiv-2610.09482».hilbertCubeLebesgue`, deduced solely from ergodicity and infinite
Kolmogorov–Sinai
entropy via `Papers.«arxiv-2610.09482».ergodic_infiniteEntropy_isMeasureExpansive`. -/
theorem isMeasureExpansive_hilbertCubeShift_lebesgue_of_ergodic_infiniteEntropy :
    IsMeasureExpansive hilbertCubeShift hilbertCubeLebesgue :=
  ergodic_infiniteEntropy_isMeasureExpansive
    ergodic_hilbertCubeShift_lebesgue
    kolmogorovSinaiEntropy_hilbertCubeShift_lebesgue

/-- Ergodic-theoretic proof that `Papers.«arxiv-2610.09482».hilbertCubeShift` is measure-expansive
with respect to
`Papers.«arxiv-2610.09482».hilbertCubeProductMeasure ν` for every Oxtoby–Ulam good measure `ν`,
deduced solely from
ergodicity and infinite Kolmogorov–Sinai entropy. -/
theorem IsGoodIntervalMeasure.isMeasureExpansive_hilbertCubeShift_product_of_ergodic_infiniteEntropy
    {ν : Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    IsMeasureExpansive hilbertCubeShift (hilbertCubeProductMeasure ν) := by
  have hprob : IsProbabilityMeasure (hilbertCubeProductMeasure ν) :=
    hν.isProbabilityMeasure_hilbertCubeProductMeasure
  exact ergodic_infiniteEntropy_isMeasureExpansive
    hν.ergodic_hilbertCubeShift_product
    hν.kolmogorovSinaiEntropy_hilbertCubeShift_product

end AlternateExpansivenessProof

end Papers.arxiv_2610_09482
