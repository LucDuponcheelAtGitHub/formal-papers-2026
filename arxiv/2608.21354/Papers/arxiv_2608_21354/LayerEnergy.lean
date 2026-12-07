module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Verreault, "Almost sure upper bound
   for sums of random multiplicative functions and critical chaos", arXiv:2608.21354 (v2),
   https://arxiv.org/abs/2608.21354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21354.PrimeMartingale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Layer Maximal Energies, Consecutive Windows, and Short-Interval Clock Decomposition

This module formalizes the layer maximal energy infrastructure and short-interval clock splitting
from Section 3.2 (`main.tex:857-923`) of William Verreault, *"Almost sure upper bound for sums of
random multiplicative functions and critical chaos"* (`arXiv:2608.21354v2`), under standard Lean
axioms:

* Layer jump cutoffs `layerJumpCutoffs`, step-function supremum `layerSupNormSq`
  (`sup_{y_{j-1} ≤ u ≤ y_j} ‖Ψ_f(z, u)‖²`), and normalized `L²(dz/z²)` layer maximal energy
  `layerMaxEnergy` (`𝓤_j`) with its finite-jump `sup'` representation, `primeSigma` measurability,
  and exact discrete series expansion over `z ∈ [n, n + 1)`;
* Near-layer window `nearLayerIndices` (`𝓝_ℓ(x)`) and consecutive-window width `macroWindowWidth`
  (`K_ℓ = 2ℓ + 2`) with consecutive-interval containment `nearLayerIndices_subset_window`;
* Short-interval `z`-averaging decomposition (`eq:clock-split`) splitting `primeQuadraticClock` into
  near-layer, far-layer, and boundary-error terms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_21354

/-! ### Layer maximal energies and finite prime-jump representation -/

/-- Finite set of prime-cutoff jump points `{y_prev} ∪ {p prime : y_prev < p ≤ y_curr}` for
`u ↦ Ψ_f(z, u)` on `[y_prev, y_curr]`. -/
def layerJumpCutoffs (y_prev y_curr : ℝ) : Finset ℝ :=
  insert y_prev
    (((Nat.primesLE ⌊y_curr⌋₊).filter (fun p : ℕ ↦ y_prev < (p : ℝ))).image fun p : ℕ ↦ (p : ℝ))

/-- Definitional equation for `layerJumpCutoffs`. -/
theorem layerJumpCutoffs_apply (y_prev y_curr : ℝ) :
    layerJumpCutoffs y_prev y_curr =
      insert y_prev (((Nat.primesLE ⌊y_curr⌋₊).filter
        (fun p : ℕ ↦ y_prev < (p : ℝ))).image fun p : ℕ ↦ (p : ℝ)) := by rfl

/-- `layerJumpCutoffs y_prev y_curr` is always nonempty (`y_prev` belongs to it). -/
theorem layerJumpCutoffs_nonempty (y_prev y_curr : ℝ) :
    (layerJumpCutoffs y_prev y_curr).Nonempty :=
  ⟨y_prev, Finset.mem_insert_self _ _⟩

/-- Every element of `layerJumpCutoffs y_prev y_curr` lies in `[y_prev, y_curr]` when
`0 ≤ y_curr` and `y_prev ≤ y_curr`. -/
theorem mem_Icc_of_mem_layerJumpCutoffs {y_prev y_curr v : ℝ}
    (hy0 : 0 ≤ y_curr) (hle : y_prev ≤ y_curr) (hv : v ∈ layerJumpCutoffs y_prev y_curr) :
    v ∈ Set.Icc y_prev y_curr := by
  rcases Finset.mem_insert.mp hv with rfl | himg
  · exact ⟨le_rfl, hle⟩
  · rcases Finset.mem_image.mp himg with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_le, hp_gt⟩
    exact ⟨hp_gt.le, (Nat.le_floor_iff hy0).mp (Nat.le_of_mem_primesLE hp_le)⟩

/-- Supremum `sup_{y_prev ≤ u ≤ y_curr} ‖Ψ_f(z, u)(ω)‖²` over a prime-cutoff layer. -/
def layerSupNormSq {Ω : Type*} (f : ℕ → Ω → ℂ) (y_prev y_curr z : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun u : ℝ ↦ ‖RandomMultiplicative.smoothSum f z u ω‖ ^ 2) '' Set.Icc y_prev y_curr)

/-- Definitional equation for `layerSupNormSq`. -/
theorem layerSupNormSq_apply {Ω : Type*} (f : ℕ → Ω → ℂ) (y_prev y_curr z : ℝ) (ω : Ω) :
    layerSupNormSq f y_prev y_curr z ω =
      sSup ((fun u : ℝ ↦ ‖RandomMultiplicative.smoothSum f z u ω‖ ^ 2) ''
        Set.Icc y_prev y_curr) := by rfl

/-- Normalized whole-line maximal layer energy
`𝓤 = (1 / log y_curr) ∫_0^∞ (sup_{y_prev ≤ u ≤ y_curr} ‖Ψ_f(z, u)‖²) dz / z²`. -/
def layerMaxEnergy {Ω : Type*} (f : ℕ → Ω → ℂ) (y_prev y_curr : ℝ) (ω : Ω) : ℝ :=
  (1 / Real.log y_curr) * ∫ z in Set.Ioi (0 : ℝ), layerSupNormSq f y_prev y_curr z ω / z ^ 2

/-- Definitional equation for `layerMaxEnergy`. -/
theorem layerMaxEnergy_apply {Ω : Type*} (f : ℕ → Ω → ℂ) (y_prev y_curr : ℝ) (ω : Ω) :
    layerMaxEnergy f y_prev y_curr ω =
      (1 / Real.log y_curr) *
        ∫ z in Set.Ioi (0 : ℝ), layerSupNormSq f y_prev y_curr z ω / z ^ 2 := by rfl

/-- Layer maximal energy `𝓤_j` for the `j`-th prime layer `(y_{j-1}, y_j]` of macroblock `ℓ`. -/
def macroLayerEnergy {Ω : Type*} (f : ℕ → Ω → ℂ) (ℓ j : ℕ) (ω : Ω) : ℝ :=
  layerMaxEnergy f (layerCutoff ℓ (j - 1)) (layerCutoff ℓ j) ω

/-- Definitional equation for `macroLayerEnergy`. -/
theorem macroLayerEnergy_apply {Ω : Type*} (f : ℕ → Ω → ℂ) (ℓ j : ℕ) (ω : Ω) :
    macroLayerEnergy f ℓ j ω =
      layerMaxEnergy f (layerCutoff ℓ (j - 1)) (layerCutoff ℓ j) ω := by rfl

/-- Step-function reduction: for `1 ≤ y_prev ≤ y_curr`, every `u ∈ [y_prev, y_curr]` agrees on
`smoothSum f z · ω` with an element of the finite set `layerJumpCutoffs y_prev y_curr`. -/
theorem exists_mem_layerJumpCutoffs_smoothSum_eq {Ω : Type*} (f : ℕ → Ω → ℂ)
    {y_prev y_curr u : ℝ} (hy1 : 1 ≤ y_prev) (hu : u ∈ Set.Icc y_prev y_curr) (z : ℝ) (ω : Ω) :
    ∃ v ∈ layerJumpCutoffs y_prev y_curr,
      RandomMultiplicative.smoothSum f z u ω = RandomMultiplicative.smoothSum f z v ω := by
  have hyc0 : 0 ≤ y_curr := by linarith [hu.1, hu.2]
  let S := (layerJumpCutoffs y_prev y_curr).filter (fun v ↦ v ≤ u)
  have hS_ne : S.Nonempty :=
    ⟨y_prev, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hu.1⟩⟩
  let v₀ := S.max' hS_ne
  have hv₀_mem : v₀ ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨hv₀_jump, hv₀_le_u⟩ := Finset.mem_filter.mp hv₀_mem
  have hyp_le_v₀ : y_prev ≤ v₀ :=
    Finset.le_max' S y_prev (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hu.1⟩)
  refine ⟨v₀, hv₀_jump, ?_⟩
  rw [RandomMultiplicative.smoothSum_def, RandomMultiplicative.smoothSum_def]
  congr 1; ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun ⟨hn1, _⟩ ↦ ⟨fun hPu ↦ ?_, fun hPv ↦ hPv.trans hv₀_le_u⟩
  by_cases hn2 : 2 ≤ n
  · set p := RandomMultiplicative.largestPrimeFactor n
    have hp_p : p.Prime := RandomMultiplicative.prime_largestPrimeFactor hn2
    by_cases hgt : y_prev < (p : ℝ)
    · have hp_yc : p ≤ ⌊y_curr⌋₊ := (Nat.le_floor_iff hyc0).mpr (hPu.trans hu.2)
      have hp_jump : (p : ℝ) ∈ layerJumpCutoffs y_prev y_curr :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_yc, hp_p⟩, hgt⟩, rfl⟩)
      exact Finset.le_max' S (p : ℝ) (Finset.mem_filter.mpr ⟨hp_jump, hPu⟩)
    · exact (not_lt.mp hgt).trans hyp_le_v₀
  · have hn_eq1 : n = 1 := by omega
    rw [hn_eq1, RandomMultiplicative.largestPrimeFactor_one, Nat.cast_one]
    exact hy1.trans hyp_le_v₀

/-- Exact finite-jump `sup'` formula for `layerSupNormSq` when `1 ≤ y_prev ≤ y_curr`. -/
theorem layerSupNormSq_eq_sup'_jumpCutoffs {Ω : Type*} (f : ℕ → Ω → ℂ)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr) (z : ℝ) (ω : Ω) :
    layerSupNormSq f y_prev y_curr z ω =
      (layerJumpCutoffs y_prev y_curr).sup' (layerJumpCutoffs_nonempty y_prev y_curr)
        (fun v ↦ ‖RandomMultiplicative.smoothSum f z v ω‖ ^ 2) := by
  have hyc0 : 0 ≤ y_curr := by linarith
  set g : ℝ → ℝ := fun u ↦ ‖RandomMultiplicative.smoothSum f z u ω‖ ^ 2
  set M := (layerJumpCutoffs y_prev y_curr).sup' (layerJumpCutoffs_nonempty y_prev y_curr) g
  have hne_img : (g '' Set.Icc y_prev y_curr).Nonempty :=
    ⟨g y_prev, y_prev, ⟨le_rfl, hle⟩, rfl⟩
  have hbdd : BddAbove (g '' Set.Icc y_prev y_curr) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, heq⟩ := exists_mem_layerJumpCutoffs_smoothSum_eq f hy1 hu z ω
    have hle_v : g v ≤ M := Finset.le_sup' g hv
    dsimp only [g] at hle_v ⊢
    rwa [heq]
  refine le_antisymm (csSup_le hne_img ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, heq⟩ := exists_mem_layerJumpCutoffs_smoothSum_eq f hy1 hu z ω
    have hle_v : g v ≤ M := Finset.le_sup' g hv
    dsimp only [g] at hle_v ⊢
    rwa [heq]
  · refine Finset.sup'_le _ _ fun v hv ↦ ?_
    exact le_csSup hbdd ⟨v, mem_Icc_of_mem_layerJumpCutoffs hyc0 hle hv, rfl⟩

/-- Nonnegativity of `layerSupNormSq` when `1 ≤ y_prev ≤ y_curr`. -/
theorem layerSupNormSq_nonneg {Ω : Type*} (f : ℕ → Ω → ℂ)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr) (z : ℝ) (ω : Ω) :
    0 ≤ layerSupNormSq f y_prev y_curr z ω := by
  rw [layerSupNormSq_eq_sup'_jumpCutoffs f hy1 hle z ω]
  exact (sq_nonneg _).trans
    (Finset.le_sup' (fun v ↦ ‖RandomMultiplicative.smoothSum f z v ω‖ ^ 2)
      (Finset.mem_insert_self _ _))

/-- Pointwise upper bound `‖Ψ_f(z, u)(ω)‖² ≤ layerSupNormSq f y_prev y_curr z ω` for
`u ∈ [y_prev, y_curr]` (`1 ≤ y_prev`). -/
theorem norm_smoothSum_sq_le_layerSupNormSq {Ω : Type*} (f : ℕ → Ω → ℂ)
    {y_prev y_curr u : ℝ} (hy1 : 1 ≤ y_prev) (hu : u ∈ Set.Icc y_prev y_curr) (z : ℝ) (ω : Ω) :
    ‖RandomMultiplicative.smoothSum f z u ω‖ ^ 2 ≤ layerSupNormSq f y_prev y_curr z ω := by
  rw [layerSupNormSq_eq_sup'_jumpCutoffs f hy1 (hu.1.trans hu.2) z ω]
  obtain ⟨v, hv, heq⟩ := exists_mem_layerJumpCutoffs_smoothSum_eq f hy1 hu z ω
  rw [heq]
  exact Finset.le_sup' (fun w ↦ ‖RandomMultiplicative.smoothSum f z w ω‖ ^ 2) hv

/-- Vanishing of `layerSupNormSq` for `z < 1` (`1 ≤ y_prev ≤ y_curr`). -/
theorem layerSupNormSq_of_lt_one {Ω : Type*} (f : ℕ → Ω → ℂ)
    {y_prev y_curr z : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr) (hz : z < 1) (ω : Ω) :
    layerSupNormSq f y_prev y_curr z ω = 0 := by
  rw [layerSupNormSq_eq_sup'_jumpCutoffs f hy1 hle z ω]
  refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦ ?_)
    ((sq_nonneg _).trans (Finset.le_sup' (fun v ↦ ‖RandomMultiplicative.smoothSum f z v ω‖ ^ 2)
      (Finset.mem_insert_self _ _)))
  rw [RandomMultiplicative.smoothSum_of_lt_one f hz v ω, norm_zero, sq]
  norm_num

/-- Step constancy of `z ↦ layerSupNormSq f y_prev y_curr z ω` on `[k, k + 1)`. -/
theorem layerSupNormSq_eq_of_mem_Ico {Ω : Type*} (f : ℕ → Ω → ℂ)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr)
    {k : ℕ} {z : ℝ} (hz : z ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)) (ω : Ω) :
    layerSupNormSq f y_prev y_curr z ω = layerSupNormSq f y_prev y_curr (k : ℝ) ω := by
  rw [layerSupNormSq_eq_sup'_jumpCutoffs f hy1 hle z ω,
    layerSupNormSq_eq_sup'_jumpCutoffs f hy1 hle (k : ℝ) ω]
  refine Finset.sup'_congr (layerJumpCutoffs_nonempty y_prev y_curr) rfl fun v _ ↦ ?_
  rw [RandomMultiplicative.smoothSum_eq_nat_of_mem_Ico f hz v ω]

private lemma measurable_sup'_aux {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (hs : s.Nonempty) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, Measurable (F i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ F i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sup'_singleton]
    exact hF a (Finset.mem_singleton_self a)
  | cons a t hat hst ih =>
    simp only [Finset.sup'_cons hst]
    exact (hF a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))

private lemma measurable_norm_sq_aux {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℂ} (hg : Measurable g) : Measurable (fun ω ↦ ‖g ω‖ ^ 2) :=
  hg.norm.pow_const 2

private lemma measurable_tsum_div_aux {Ω : Type*} [MeasurableSpace Ω]
    (c : ℝ) {g : ℕ → Ω → ℝ} (hg : ∀ k, Measurable (g k))
    (hsum : ∀ ω, Summable (fun k ↦ g k ω)) :
    Measurable (fun ω ↦ c * ∑' k : ℕ, g k ω) := by
  refine Measurable.const_mul ?_ c
  exact measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦ hg k)
    (tendsto_pi_nhds.mpr fun ω ↦ (hsum ω).hasSum.tendsto_sum_nat)

/-- `ω ↦ layerSupNormSq f y_prev y_curr z ω` is `primeSigma f y_curr`-measurable for
`1 ≤ y_prev ≤ y_curr`. -/
theorem measurable_layerSupNormSq_primeSigma {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr) (z : ℝ) :
    Measurable[RandomMultiplicative.primeSigma f y_curr]
      (fun ω ↦ layerSupNormSq f y_prev y_curr z ω) := by
  have hyc0 : 0 ≤ y_curr := by linarith
  have heq : (fun ω ↦ layerSupNormSq f y_prev y_curr z ω) =
      fun ω ↦ (layerJumpCutoffs y_prev y_curr).sup' (layerJumpCutoffs_nonempty y_prev y_curr)
        (fun v ↦ ‖RandomMultiplicative.smoothSum f z v ω‖ ^ 2) :=
    funext (layerSupNormSq_eq_sup'_jumpCutoffs f hy1 hle z)
  rw [heq]
  refine @measurable_sup'_aux Ω ℝ (RandomMultiplicative.primeSigma f y_curr) _ _ _ fun v hv ↦ ?_
  have hv_le : v ≤ y_curr := (mem_Icc_of_mem_layerJumpCutoffs hyc0 hle hv).2
  have hm_v : Measurable[RandomMultiplicative.primeSigma f y_curr]
      (RandomMultiplicative.smoothSum f z v) :=
    (hf.measurable_smoothSum_primeSigma z v).mono
      (RandomMultiplicative.primeSigma_mono f hv_le) le_rfl
  exact @measurable_norm_sq_aux Ω (RandomMultiplicative.primeSigma f y_curr) _ hm_v

/-- Measurability of `z ↦ layerSupNormSq f y_prev y_curr z ω` (`1 ≤ y_prev ≤ y_curr`). -/
theorem measurable_z_layerSupNormSq {Ω : Type*} (f : ℕ → Ω → ℂ)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr) (ω : Ω) :
    Measurable (fun z : ℝ ↦ layerSupNormSq f y_prev y_curr z ω) := by
  have heq : (fun z : ℝ ↦ layerSupNormSq f y_prev y_curr z ω) =
      (fun k : ℕ ↦ (layerJumpCutoffs y_prev y_curr).sup' (layerJumpCutoffs_nonempty y_prev y_curr)
        (fun v ↦ ‖∑ n ∈ (Finset.Icc 1 k).filter
          (fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) ≤ v), f n ω‖ ^ 2)) ∘
        Nat.floor := by
    ext z
    rw [Function.comp_apply, layerSupNormSq_eq_sup'_jumpCutoffs f hy1 hle z ω]
    refine Finset.sup'_congr (layerJumpCutoffs_nonempty y_prev y_curr) rfl fun v _ ↦ ?_
    rw [RandomMultiplicative.smoothSum_def]
  rw [heq]
  exact Measurable.of_discrete.comp (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)

/-- Pathwise integrability of `z ↦ layerSupNormSq f y_prev y_curr z ω / z ^ 2` on `(0, ∞)` for
`1 ≤ y_prev ≤ y_curr`. -/
theorem integrableOn_layerSupNormSq_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr) (ω : Ω) :
    IntegrableOn (fun z : ℝ ↦ layerSupNormSq f y_prev y_curr z ω / z ^ 2) (Set.Ioi 0) := by
  have hyc0 : 0 ≤ y_curr := by linarith
  have hdom : IntegrableOn
      (fun z : ℝ ↦ ∑ v ∈ layerJumpCutoffs y_prev y_curr,
        ‖RandomMultiplicative.smoothSum f z v ω‖ ^ 2 / z ^ 2) (Set.Ioi 0) := by
    refine integrable_finsetSum (layerJumpCutoffs y_prev y_curr) fun v hv ↦ ?_
    have hv1 : 1 ≤ v := hy1.trans (mem_Icc_of_mem_layerJumpCutoffs hyc0 hle hv).1
    exact hf.integrableOn_smoothSum_sq_div_sq hv1 ω
  have hm : Measurable (fun z : ℝ ↦ layerSupNormSq f y_prev y_curr z ω / z ^ 2) :=
    (measurable_z_layerSupNormSq f hy1 hle ω).div (measurable_id.pow_const 2)
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
  rw [Real.norm_of_nonneg (div_nonneg (layerSupNormSq_nonneg f hy1 hle z ω) (sq_nonneg _)),
    layerSupNormSq_eq_sup'_jumpCutoffs f hy1 hle z ω, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact Finset.sup'_le _ _ fun v hv ↦
    Finset.single_le_sum (f := fun w ↦ ‖RandomMultiplicative.smoothSum f z w ω‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hv

private lemma integral_Ico_inv_sq_local {a : ℝ} (ha : 0 < a) :
    ∫ z in Set.Ico a (a + 1), (1 / z ^ 2) = 1 / (a * (a + 1)) := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)]
  have hderiv : ∀ x ∈ Set.uIcc a (a + 1), HasDerivAt (fun z : ℝ ↦ -z⁻¹) (1 / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    convert (hasDerivAt_inv hx_pos.ne').neg using 1
    ring
  have hint : IntervalIntegrable (fun z : ℝ ↦ 1 / z ^ 2) volume a (a + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)]
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    exact (continuousAt_const.div (continuous_id.pow 2).continuousAt (pow_ne_zero 2 hx_pos.ne'))
      |>.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha1 : a + 1 ≠ 0 := by linarith
  field_simp [ha.ne', ha1]
  ring

/-- Summability of the discrete series terms of `layerMaxEnergy` (`1 ≤ y_prev ≤ y_curr`). -/
theorem summable_layerSupNormSq_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr) (ω : Ω) :
    Summable (fun k : ℕ ↦
      layerSupNormSq f y_prev y_curr ((k + 1 : ℕ) : ℝ) ω /
        (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) := by
  have hint := integrableOn_layerSupNormSq_div_sq hf hy1 hle ω
  let S : ℕ → Set ℝ := fun k ↦ Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)
  have hS_sub : (⋃ k : ℕ, S k) ⊆ Set.Ioi (0 : ℝ) := by
    rintro z ⟨_, ⟨k, rfl⟩, hk1, _⟩
    have h1k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact lt_of_lt_of_le zero_lt_one (h1k.trans hk1)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦ by
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ j + 1)
      linarith [hzi.2, hzj.1]
    · exact hij rfl
    · have : ((j + 2 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ i + 1)
      linarith [hzj.2, hzi.1]
  have hhas := MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hS_disj
    (hint.mono_set hS_sub)
  refine hhas.summable.congr fun k ↦ ?_
  rw [show Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) =
      Set.Ico ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1) by congr 1; push_cast; ring]
  have hcongr : Set.EqOn (fun z : ℝ ↦ layerSupNormSq f y_prev y_curr z ω / z ^ 2)
      (fun z : ℝ ↦ layerSupNormSq f y_prev y_curr ((k + 1 : ℕ) : ℝ) ω * (1 / z ^ 2))
      (Set.Ico ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) := fun z hz ↦ by
    dsimp only
    rw [layerSupNormSq_eq_of_mem_Ico f hy1 hle hz ω, div_eq_mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, integral_const_mul,
    integral_Ico_inv_sq_local (by positivity), div_eq_mul_one_div]
  push_cast; ring

/-- **Exact discrete series expansion of `layerMaxEnergy`:** for `1 ≤ y_prev ≤ y_curr`,
`𝓤 = (1 / log y_curr) ∑_{k=0}^∞ layerSupNormSq(k + 1) / ((k + 1)(k + 2))`. -/
theorem layerMaxEnergy_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr) (ω : Ω) :
    layerMaxEnergy f y_prev y_curr ω =
      (1 / Real.log y_curr) * ∑' k : ℕ,
        layerSupNormSq f y_prev y_curr ((k + 1 : ℕ) : ℝ) ω /
          (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
  dsimp [layerMaxEnergy]
  congr 1
  have hint := integrableOn_layerSupNormSq_div_sq hf hy1 hle ω
  have hunion0 : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) := by
    ext z; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun hz ↦ (lt_or_ge z 1).elim (fun h ↦ Or.inl ⟨hz, h⟩) Or.inr,
      fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h1 ↦ zero_lt_one.trans_le h1)⟩
  have hdisj0 : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  rw [hunion0, setIntegral_union hdisj0 measurableSet_Ici
    (hint.mono_set (by rw [hunion0]; exact Set.subset_union_left))
    (hint.mono_set (by rw [hunion0]; exact Set.subset_union_right))]
  have hzero : ∫ z in Set.Ioo (0 : ℝ) 1, layerSupNormSq f y_prev y_curr z ω / z ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [layerSupNormSq_of_lt_one f hy1 hle hz.2 ω, zero_div]
  rw [hzero, zero_add]
  let S : ℕ → Set ℝ := fun k ↦ Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)
  have hIci_eq : Set.Ici (1 : ℝ) = ⋃ k : ℕ, S k := by
    ext z; simp only [Set.mem_Ici, Set.mem_iUnion, S, Set.mem_Ico]
    constructor
    · intro hz1
      have hfl1 : 1 ≤ ⌊z⌋₊ := (Nat.one_le_floor_iff z).mpr hz1
      refine ⟨⌊z⌋₊ - 1, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hfl1]; exact Nat.floor_le (zero_le_one.trans hz1)
      · have h2 : ⌊z⌋₊ - 1 + 2 = ⌊z⌋₊ + 1 := by omega
        rw [h2, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one z
    · rintro ⟨k, hk1, _⟩
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact this.trans hk1
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦ by
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ j + 1)
      linarith [hzi.2, hzj.1]
    · exact hij rfl
    · have : ((j + 2 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ i + 1)
      linarith [hzj.2, hzi.1]
  have hint_Ici :
      IntegrableOn (fun z : ℝ ↦ layerSupNormSq f y_prev y_curr z ω / z ^ 2) (⋃ k : ℕ, S k) := by
    rw [← hIci_eq]
    exact hint.mono_set fun z hz ↦ zero_lt_one.trans_le hz
  rw [hIci_eq, MeasureTheory.integral_iUnion (fun _ ↦ measurableSet_Ico) hS_disj hint_Ici]
  refine tsum_congr fun k ↦ ?_
  rw [show Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) =
      Set.Ico ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1) by congr 1; push_cast; ring]
  have hcongr : Set.EqOn (fun z : ℝ ↦ layerSupNormSq f y_prev y_curr z ω / z ^ 2)
      (fun z : ℝ ↦ layerSupNormSq f y_prev y_curr ((k + 1 : ℕ) : ℝ) ω * (1 / z ^ 2))
      (Set.Ico ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) := fun z hz ↦ by
    dsimp only
    rw [layerSupNormSq_eq_of_mem_Ico f hy1 hle hz ω, div_eq_mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, integral_const_mul,
    integral_Ico_inv_sq_local (by positivity), div_eq_mul_one_div]
  push_cast; ring

/-- Nonnegativity of `layerMaxEnergy` for `1 ≤ y_prev ≤ y_curr` and `1 < y_curr`. -/
theorem layerMaxEnergy_nonneg {Ω : Type*} (f : ℕ → Ω → ℂ)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr) (hyc : 1 < y_curr) (ω : Ω) :
    0 ≤ layerMaxEnergy f y_prev y_curr ω := by
  dsimp [layerMaxEnergy]
  refine mul_nonneg (one_div_nonneg.mpr (Real.log_pos hyc).le) ?_
  exact integral_nonneg fun z ↦ div_nonneg (layerSupNormSq_nonneg f hy1 hle z ω) (sq_nonneg _)

/-- Nonnegativity of `macroLayerEnergy`. -/
theorem macroLayerEnergy_nonneg {Ω : Type*} (f : ℕ → Ω → ℂ) (ℓ j : ℕ) (ω : Ω) :
    0 ≤ macroLayerEnergy f ℓ j ω := by
  have hy_prev : 3 ≤ layerCutoff ℓ (j - 1) := three_le_layerCutoff ℓ (j - 1)
  have hle : layerCutoff ℓ (j - 1) ≤ layerCutoff ℓ j :=
    (layerCutoff_strictMono ℓ).monotone (Nat.sub_le j 1)
  exact layerMaxEnergy_nonneg f (by linarith) hle (by linarith) ω

private lemma measurable_div_const_aux {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℝ} (hg : Measurable g) (c : ℝ) : Measurable (fun ω ↦ g ω / c) :=
  hg.div_const c

/-- `layerMaxEnergy f y_prev y_curr` is `primeSigma f y_curr`-measurable for
`1 ≤ y_prev ≤ y_curr`. -/
theorem measurable_layerMaxEnergy_primeSigma {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr) :
    Measurable[RandomMultiplicative.primeSigma f y_curr] (layerMaxEnergy f y_prev y_curr) := by
  have heq : layerMaxEnergy f y_prev y_curr = fun ω ↦
      (1 / Real.log y_curr) * ∑' k : ℕ,
        layerSupNormSq f y_prev y_curr ((k + 1 : ℕ) : ℝ) ω /
          (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) :=
    funext (layerMaxEnergy_eq_tsum hf hy1 hle)
  rw [heq]
  exact @measurable_tsum_div_aux Ω (RandomMultiplicative.primeSigma f y_curr)
    (1 / Real.log y_curr)
    (fun k ω ↦ layerSupNormSq f y_prev y_curr ((k + 1 : ℕ) : ℝ) ω /
      (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)))
    (fun k ↦ @measurable_div_const_aux Ω (RandomMultiplicative.primeSigma f y_curr) _
      (measurable_layerSupNormSq_primeSigma hf hy1 hle ((k + 1 : ℕ) : ℝ)) _)
    (summable_layerSupNormSq_div hf hy1 hle)

/-! ### Near-layer window `nearLayerIndices` and consecutive interval containment -/

/-- Near-layer index set
`𝓝_ℓ(x) = {1 ≤ j ≤ J_ℓ : y_{j-1} < x ∧ log x / log y_{j-1} ≤ Λ_ℓ²}`. -/
def nearLayerIndices (ℓ : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (macroJ ℓ)).filter fun j ↦
    layerCutoff ℓ (j - 1) < x ∧
      Real.log x / Real.log (layerCutoff ℓ (j - 1)) ≤ (macroLambda ℓ : ℝ) ^ 2

/-- Definitional equation for `nearLayerIndices`. -/
theorem nearLayerIndices_apply (ℓ : ℕ) (x : ℝ) :
    nearLayerIndices ℓ x =
      (Finset.Icc 1 (macroJ ℓ)).filter fun j ↦
        layerCutoff ℓ (j - 1) < x ∧
          Real.log x / Real.log (layerCutoff ℓ (j - 1)) ≤ (macroLambda ℓ : ℝ) ^ 2 := by rfl

/-- Consecutive-window width `K_ℓ = 2ℓ + 2` (`main.tex:883-885`). -/
def macroWindowWidth (ℓ : ℕ) : ℕ :=
  2 * ℓ + 2

/-- Definitional equation for `macroWindowWidth`. -/
theorem macroWindowWidth_apply (ℓ : ℕ) : macroWindowWidth ℓ = 2 * ℓ + 2 := by rfl

/-- Positivity `1 ≤ K_ℓ` for all `ℓ : ℕ`. -/
theorem one_le_macroWindowWidth (ℓ : ℕ) : 1 ≤ macroWindowWidth ℓ := by
  rw [macroWindowWidth_apply]; omega

/-- Linear bound `K_ℓ ≤ 4ℓ` for all `ℓ ≥ 1`. -/
theorem macroWindowWidth_le_four_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : macroWindowWidth ℓ ≤ 4 * ℓ := by
  rw [macroWindowWidth_apply]; omega

/-- **Consecutive-window containment (`main.tex:1044-1047`):** whenever `nearLayerIndices ℓ x` is
nonempty with minimum element `k`, it lies in `Finset.Icc k (min (k + K_ℓ - 1) J_ℓ)` and
`k ∈ Finset.Icc 1 J_ℓ`. -/
theorem nearLayerIndices_subset_window (ℓ : ℕ) (x : ℝ)
    (hne : (nearLayerIndices ℓ x).Nonempty) :
    let k := (nearLayerIndices ℓ x).min' hne
    k ∈ Finset.Icc 1 (macroJ ℓ) ∧
      nearLayerIndices ℓ x ⊆ Finset.Icc k (min (k + macroWindowWidth ℓ - 1) (macroJ ℓ)) := by
  intro k
  have hk_mem : k ∈ nearLayerIndices ℓ x := Finset.min'_mem _ hne
  rw [nearLayerIndices_apply] at hk_mem
  obtain ⟨hk_Icc, hk_lt_x, hk_ratio⟩ := Finset.mem_filter.mp hk_mem
  refine ⟨hk_Icc, fun j hj ↦ ?_⟩
  rw [nearLayerIndices_apply] at hj
  obtain ⟨hj_Icc, hj_lt_x, _⟩ := Finset.mem_filter.mp hj
  have hkj : k ≤ j := Finset.min'_le _ j (by rwa [nearLayerIndices_apply])
  refine Finset.mem_Icc.mpr ⟨hkj, le_min ?_ (Finset.mem_Icc.mp hj_Icc).2⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_Icc).1
  have hy_ge3 : 3 ≤ layerCutoff ℓ (j - 1) := three_le_layerCutoff ℓ (j - 1)
  have hlogx_gt : Real.exp ((layerTau ℓ (j - 1) : ℕ) : ℝ) < Real.log x := by
    have h := Real.log_lt_log (by positivity) hj_lt_x
    rwa [layerCutoff_apply, Real.log_exp] at h
  have hlog_yk : Real.log (layerCutoff ℓ (k - 1)) = Real.exp ((layerTau ℓ (k - 1) : ℕ) : ℝ) := by
    rw [layerCutoff_apply, Real.log_exp]
  rw [hlog_yk] at hk_ratio
  have hexp_diff :
      Real.exp (((layerTau ℓ (j - 1) : ℕ) : ℝ) - ((layerTau ℓ (k - 1) : ℕ) : ℝ)) <
        (macroLambda ℓ : ℝ) ^ 2 := by
    rw [Real.exp_sub]
    exact (div_lt_div_of_pos_right hlogx_gt (Real.exp_pos _)).trans_le hk_ratio
  have hlam_le_2exp : (macroLambda ℓ : ℝ) ≤ 2 * Real.exp (ℓ : ℝ) := by
    have hb := (exp_le_macroLambda_and_le ℓ).2
    have he1 : (1 : ℝ) ≤ Real.exp (ℓ : ℝ) := Real.one_le_exp_iff.mpr (Nat.cast_nonneg ℓ)
    linarith
  have hsq_lt_exp : (macroLambda ℓ : ℝ) ^ 2 < Real.exp (2 * (ℓ : ℝ) + 2) := by
    have he2 : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2 ⊢
      linarith
    calc (macroLambda ℓ : ℝ) ^ 2 ≤ (2 * Real.exp (ℓ : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hlam_le_2exp 2
      _ = 4 * Real.exp (2 * (ℓ : ℝ)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
      _ < Real.exp 2 * Real.exp (2 * (ℓ : ℝ)) :=
          mul_lt_mul_of_pos_right he2 (Real.exp_pos _)
      _ = Real.exp (2 * (ℓ : ℝ) + 2) := by rw [← Real.exp_add]; ring_nf
  have hdiff_lt : ((layerTau ℓ (j - 1) : ℕ) : ℝ) - ((layerTau ℓ (k - 1) : ℕ) : ℝ) <
      2 * (ℓ : ℝ) + 2 :=
    Real.exp_lt_exp.mp (hexp_diff.trans hsq_lt_exp)
  have hnat_diff : ((j - k : ℕ) : ℝ) =
      ((layerTau ℓ (j - 1) : ℕ) : ℝ) - ((layerTau ℓ (k - 1) : ℕ) : ℝ) := by
    rw [layerTau_apply, layerTau_apply]
    have htau_eq : macroTau0 ℓ + (j - 1) = (macroTau0 ℓ + (k - 1)) + (j - k) := by omega
    rw [htau_eq, Nat.cast_add]
    ring
  have hjk_lt_nat : j - k < 2 * ℓ + 2 := by
    rw [← hnat_diff] at hdiff_lt
    exact_mod_cast hdiff_lt
  rw [macroWindowWidth_apply]
  omega

/-! ### Layer prime partition and short-interval clock splitting (`eq:clock-split`) -/

/-- Primes in the `j`-th layer `(y_{j-1}, y_j]` of macroblock `ℓ`. -/
def layerPrimes (ℓ j : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊layerCutoff ℓ j⌋₊).filter fun p : ℕ ↦ layerCutoff ℓ (j - 1) < (p : ℝ)

/-- Definitional equation for `layerPrimes`. -/
theorem layerPrimes_apply (ℓ j : ℕ) :
    layerPrimes ℓ j =
      (Nat.primesLE ⌊layerCutoff ℓ j⌋₊).filter
        fun p : ℕ ↦ layerCutoff ℓ (j - 1) < (p : ℝ) := by rfl

/-- Pairwise disjointness of `layerPrimes ℓ j` across `j ∈ Icc 1 (macroJ ℓ)`. -/
theorem pairwise_disjoint_layerPrimes (ℓ : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 (macroJ ℓ)) : Set ℕ) (layerPrimes ℓ) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (layerPrimes ℓ j₁) (layerPrimes ℓ j₂)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_le, hp₁_gt⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨hp₂_le, hp₂_gt⟩
  have hy₁_pos : 0 ≤ layerCutoff ℓ j₁ := by linarith [three_le_layerCutoff ℓ j₁]
  have hy₂_pos : 0 ≤ layerCutoff ℓ j₂ := by linarith [three_le_layerCutoff ℓ j₂]
  have hp_le₁ : (p : ℝ) ≤ layerCutoff ℓ j₁ :=
    (Nat.le_floor_iff hy₁_pos).mp (Nat.le_of_mem_primesLE hp₁_le)
  have hp_le₂ : (p : ℝ) ≤ layerCutoff ℓ j₂ :=
    (Nat.le_floor_iff hy₂_pos).mp (Nat.le_of_mem_primesLE hp₂_le)
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hmono : layerCutoff ℓ j₁ ≤ layerCutoff ℓ (j₂ - 1) :=
      (layerCutoff_strictMono ℓ).monotone (by omega)
    linarith
  · exact hne rfl
  · have hmono : layerCutoff ℓ j₂ ≤ layerCutoff ℓ (j₁ - 1) :=
      (layerCutoff_strictMono ℓ).monotone (by omega)
    linarith

/-- Partition identity `⋃_{1 ≤ j ≤ J_ℓ} layerPrimes ℓ j = macroPrimes ℓ`. -/
theorem biUnion_layerPrimes_eq_macroPrimes (ℓ : ℕ) :
    (Finset.Icc 1 (macroJ ℓ)).biUnion (layerPrimes ℓ) = macroPrimes ℓ := by
  ext p
  rw [macroPrimes_apply]
  simp only [Finset.mem_biUnion, Finset.mem_Icc, layerPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨_, hjJ⟩, hp_le_j, hp_gt_prev⟩
    have hyJ_nn : 0 ≤ layerCutoff ℓ (macroJ ℓ) := by linarith [three_le_layerCutoff ℓ (macroJ ℓ)]
    have hyj_nn : 0 ≤ layerCutoff ℓ j := by linarith [three_le_layerCutoff ℓ j]
    have hp_p : p.Prime := Nat.prime_of_mem_primesLE hp_le_j
    have hp_le_rj : (p : ℝ) ≤ layerCutoff ℓ j :=
      (Nat.le_floor_iff hyj_nn).mp (Nat.le_of_mem_primesLE hp_le_j)
    have hp_le_rJ : (p : ℝ) ≤ layerCutoff ℓ (macroJ ℓ) :=
      hp_le_rj.trans ((layerCutoff_strictMono ℓ).monotone hjJ)
    have hy0_le_prev : layerCutoff ℓ 0 ≤ layerCutoff ℓ (j - 1) :=
      (layerCutoff_strictMono ℓ).monotone (Nat.zero_le _)
    exact ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hyJ_nn).mpr hp_le_rJ, hp_p⟩,
      hy0_le_prev.trans_lt hp_gt_prev⟩
  · rintro ⟨hp_le_J, hp_gt0⟩
    have hp_p : p.Prime := Nat.prime_of_mem_primesLE hp_le_J
    have hyJ_nn : 0 ≤ layerCutoff ℓ (macroJ ℓ) := by linarith [three_le_layerCutoff ℓ (macroJ ℓ)]
    have hp_le_rJ : (p : ℝ) ≤ layerCutoff ℓ (macroJ ℓ) :=
      (Nat.le_floor_iff hyJ_nn).mp (Nat.le_of_mem_primesLE hp_le_J)
    let cand := (Finset.Icc 1 (macroJ ℓ)).filter fun j ↦ (p : ℝ) ≤ layerCutoff ℓ j
    have hcand_ne : cand.Nonempty :=
      ⟨macroJ ℓ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨one_le_macroJ ℓ, le_rfl⟩, hp_le_rJ⟩⟩
    let j₀ := cand.min' hcand_ne
    obtain ⟨hj₀_Icc, hp_le_j₀⟩ := Finset.mem_filter.mp (Finset.min'_mem cand hcand_ne)
    obtain ⟨hj₀_1, hj₀_J⟩ := Finset.mem_Icc.mp hj₀_Icc
    have hyj₀_nn : 0 ≤ layerCutoff ℓ j₀ := by linarith [three_le_layerCutoff ℓ j₀]
    refine ⟨j₀, ⟨hj₀_1, hj₀_J⟩,
      Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hyj₀_nn).mpr hp_le_j₀, hp_p⟩, ?_⟩
    rcases eq_or_lt_of_le hj₀_1 with h1 | hgt1
    · dsimp only [j₀]; rw [← h1]; simpa using hp_gt0
    · by_contra hnot
      push Not at hnot
      have hmem_pred : j₀ - 1 ∈ cand := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnot⟩
      have hmin := Finset.min'_le cand (j₀ - 1) hmem_pred
      omega

/-- Every sparse-grid index in `macroGridIndices c₀ ℓ` satisfies `2 ≤ i` (`c₀ > 0`). -/
theorem two_le_of_mem_macroGridIndices {c₀ : ℝ} (hc₀ : 0 < c₀) {ℓ i : ℕ}
    (hi : i ∈ macroGridIndices c₀ ℓ) : 2 ≤ i := by
  obtain ⟨hx_gt, _⟩ := (mem_macroGridIndices_iff hc₀).mp hi
  have hX3 : 3 ≤ macroEndpoint ℓ := three_le_macroEndpoint ℓ
  have hxi_gt3 : 3 < (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) := hX3.trans_lt hx_gt
  by_contra hlt2
  interval_cases i
  · rw [RandomMultiplicative.sparseGridPoint_def, Nat.cast_zero, Real.zero_rpow hc₀.ne',
      Real.exp_zero, Nat.floor_one, Nat.cast_one] at hxi_gt3
    linarith
  · rw [RandomMultiplicative.sparseGridPoint_def, Nat.cast_one, Real.one_rpow] at hxi_gt3
    have he_lt3 : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
    have hfl_le : (⌊Real.exp 1⌋₊ : ℝ) ≤ Real.exp 1 := Nat.floor_le (Real.exp_pos 1).le
    linarith

/-- Pairwise disjointness of `macroGridIndices c₀ ℓ` across `ℓ : ℕ` (`c₀ > 0`). -/
theorem pairwise_disjoint_macroGridIndices {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Pairwise (Function.onFun Disjoint (macroGridIndices c₀)) := by
  intro ℓ₁ ℓ₂ hne
  change Disjoint (macroGridIndices c₀ ℓ₁) (macroGridIndices c₀ ℓ₂)
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  obtain ⟨hgt₁, hle₁⟩ := (mem_macroGridIndices_iff hc₀).mp hi₁
  obtain ⟨hgt₂, hle₂⟩ := (mem_macroGridIndices_iff hc₀).mp hi₂
  rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
  · have hmono : macroEndpoint (ℓ₁ + 1) ≤ macroEndpoint ℓ₂ := by
      rw [macroEndpoint_apply, macroEndpoint_apply]
      exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
        (Nat.cast_le.mpr (macroLambda_mono (by omega))))
    linarith
  · exact hne rfl
  · have hmono : macroEndpoint (ℓ₂ + 1) ≤ macroEndpoint ℓ₁ := by
      rw [macroEndpoint_apply, macroEndpoint_apply]
      exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
        (Nat.cast_le.mpr (macroLambda_mono (by omega))))
    linarith

/-- Short-interval smoothing scale `Q = (log x)^{2/c₀}` (`main.tex:904`). -/
@[expose] def clockScale (c₀ x : ℝ) : ℝ :=
  (Real.log x) ^ (2 / c₀)

/-- Open `z`-averaging window `I_p = (x / (p (1 + 1 / Q)), x / p)` (`z = x / t`). -/
@[expose] def clockWindow (c₀ x : ℝ) (p : ℕ) : Set ℝ :=
  Set.Ioo (x / ((p : ℝ) * (1 + 1 / clockScale c₀ x))) (x / (p : ℝ))

/-- Discrete piece weight `c(p, k) = (x Q / p) ∫_{I_p} 1_{[k, k+1)}(z) dz / z²`. -/
@[expose] def clockWeight (c₀ x : ℝ) (p k : ℕ) : ℝ :=
  (x * clockScale c₀ x / (p : ℝ)) *
    ∫ z in clockWindow c₀ x p,
      (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator (fun w ↦ 1 / w ^ 2) z

/-- Single-prime smoothed main term `(x Q / p) ∫_{I_p} ‖Ψ_f'(z, p)‖² dz / z²`. -/
@[expose] def clockMainPrime {Ω : Type*} (f : ℕ → Ω → ℂ) (c₀ x : ℝ) (p : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 0 ⌊x / (p : ℝ)⌋₊,
    clockWeight c₀ x p k * ‖RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2

/-- Single-prime short-interval boundary term
`(x Q / p) ∫_{I_p} ‖Ψ_f'(x/p, p) - Ψ_f'(z, p)‖² dz / z²`. -/
@[expose] def clockBoundaryPrime {Ω : Type*} (f : ℕ → Ω → ℂ) (c₀ x : ℝ) (p : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 0 ⌊x / (p : ℝ)⌋₊,
    clockWeight c₀ x p k *
      ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω -
        RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2

/-- Unfolding equation for `clockScale`. -/
theorem clockScale_apply (c₀ x : ℝ) :
    clockScale c₀ x = (Real.log x) ^ (2 / c₀) := rfl

/-- Unfolding equation for `clockWindow`. -/
theorem clockWindow_apply (c₀ x : ℝ) (p : ℕ) :
    clockWindow c₀ x p =
      Set.Ioo (x / ((p : ℝ) * (1 + 1 / clockScale c₀ x))) (x / (p : ℝ)) := rfl

/-- Unfolding equation for `clockMainPrime`. -/
theorem clockMainPrime_apply {Ω : Type*} (f : ℕ → Ω → ℂ) (c₀ x : ℝ) (p : ℕ) (ω : Ω) :
    clockMainPrime f c₀ x p ω =
      ∑ k ∈ Finset.Icc 0 ⌊x / (p : ℝ)⌋₊,
        clockWeight c₀ x p k *
          ‖RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2 := rfl

/-- Unfolding equation for `clockBoundaryPrime`. -/
theorem clockBoundaryPrime_apply {Ω : Type*} (f : ℕ → Ω → ℂ) (c₀ x : ℝ) (p : ℕ) (ω : Ω) :
    clockBoundaryPrime f c₀ x p ω =
      ∑ k ∈ Finset.Icc 0 ⌊x / (p : ℝ)⌋₊,
        clockWeight c₀ x p k *
          ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω -
            RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2 := rfl

private lemma integral_Ioo_inv_sq_short {x Q : ℝ} {p : ℕ}
    (hx : 0 < x) (hQ : 0 < Q) (hp : 0 < p) :
    (x * Q / (p : ℝ)) *
      ∫ z in Set.Ioo (x / ((p : ℝ) * (1 + 1 / Q))) (x / (p : ℝ)), (1 / z ^ 2) = 1 := by
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  set a := x / ((p : ℝ) * (1 + 1 / Q))
  set b := x / (p : ℝ)
  have h1Q : 1 < 1 + 1 / Q := by linarith [one_div_pos.mpr hQ]
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_lt_b : a < b :=
    div_lt_div_of_pos_left hx hp_r (by have := mul_lt_mul_of_pos_left h1Q hp_r; linarith)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha_lt_b.le]
  have hderiv : ∀ z ∈ Set.uIcc a b, HasDerivAt (fun w : ℝ ↦ -w⁻¹) (1 / z ^ 2) z := by
    intro z hz
    rw [Set.uIcc_of_le ha_lt_b.le] at hz
    have hz_pos : 0 < z := lt_of_lt_of_le ha_pos hz.1
    convert (hasDerivAt_inv hz_pos.ne').neg using 1
    ring
  have hint : IntervalIntegrable (fun z : ℝ ↦ 1 / z ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha_lt_b.le]
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le ha_pos hz.1
    exact (continuousAt_const.div (continuous_id.pow 2).continuousAt (pow_ne_zero 2 hz_pos.ne'))
      |>.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [a, b]
  have h1Q_ne : 1 + 1 / Q ≠ 0 := by positivity
  field_simp [hx.ne', hQ.ne', hp_r.ne', h1Q_ne]
  ring

private lemma integrableOn_Ioo_inv_sq {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℝ ↦ 1 / z ^ 2) (Set.Ioo a b) := by
  refine IntegrableOn.mono_set ?_ Set.Ioo_subset_Icc_self
  refine ContinuousOn.integrableOn_Icc fun z hz ↦ ?_
  have hz_pos : 0 < z := lt_of_lt_of_le ha hz.1
  exact (continuousAt_const.div (continuous_id.pow 2).continuousAt (pow_ne_zero 2 hz_pos.ne'))
    |>.continuousWithinAt

/-- Positivity `1 < clockScale c₀ x` when `c₀ > 0` and `x > 3`. -/
theorem one_lt_clockScale {c₀ x : ℝ} (hc₀ : 0 < c₀) (hx3 : 3 < x) : 1 < clockScale c₀ x := by
  dsimp [clockScale]
  have he3 : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
  have hlogx_gt1 : 1 < Real.log x := (Real.lt_log_iff_exp_lt (by positivity)).mpr (he3.trans hx3)
  exact Real.one_lt_rpow hlogx_gt1 (div_pos zero_lt_two hc₀)

/-- Nonnegativity of `clockWeight c₀ x p k` for `c₀ > 0` and `x > 3`. -/
theorem clockWeight_nonneg {c₀ x : ℝ} (hc₀ : 0 < c₀) (hx3 : 3 < x) (p k : ℕ) :
    0 ≤ clockWeight c₀ x p k := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [clockWeight]
  · have hQ_pos : 0 < clockScale c₀ x := zero_lt_one.trans (one_lt_clockScale hc₀ hx3)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
    refine mul_nonneg (by positivity) (integral_nonneg fun z ↦ ?_)
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) z

/-- Unit-mass identity `∑_{k=0}^{⌊x/p⌋₊} clockWeight c₀ x p k = 1`
(`c₀ > 0`, `x > 3`, `p` prime). -/
theorem clockWeight_sum_eq_one {c₀ x : ℝ} (hc₀ : 0 < c₀) (hx3 : 3 < x) {p : ℕ} (hp : p.Prime) :
    ∑ k ∈ Finset.Icc 0 ⌊x / (p : ℝ)⌋₊, clockWeight c₀ x p k = 1 := by
  have hx_pos : 0 < x := by linarith
  have hQ_pos : 0 < clockScale c₀ x := zero_lt_one.trans (one_lt_clockScale hc₀ hx3)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have ha_pos : 0 < x / ((p : ℝ) * (1 + 1 / clockScale c₀ x)) := by positivity
  have hint_inv : IntegrableOn (fun z : ℝ ↦ 1 / z ^ 2) (clockWindow c₀ x p) :=
    integrableOn_Ioo_inv_sq ha_pos
  have hint_ind : ∀ k : ℕ,
      IntegrableOn ((Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator fun z ↦ 1 / z ^ 2)
        (clockWindow c₀ x p) := fun k ↦ by
    refine hint_inv.mono'
      (((measurable_const.div (measurable_id.pow_const 2)).indicator
        measurableSet_Ico).aestronglyMeasurable) ?_
    filter_upwards with z
    by_cases hzk : z ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)
    · rw [Set.indicator_of_mem hzk, Real.norm_of_nonneg (by positivity)]
    · rw [Set.indicator_of_notMem hzk, norm_zero]; positivity
  dsimp only [clockWeight]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun k _ ↦ hint_ind k)]
  have hcongr : Set.EqOn
      (fun z ↦ ∑ k ∈ Finset.Icc 0 ⌊x / (p : ℝ)⌋₊,
        (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator (fun w ↦ 1 / w ^ 2) z)
      (fun z ↦ 1 / z ^ 2) (clockWindow c₀ x p) := by
    intro z hz
    have hz_nn : 0 ≤ z := (ha_pos.trans hz.1).le
    have hmem_k : ⌊z⌋₊ ∈ Finset.Icc 0 ⌊x / (p : ℝ)⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono hz.2.le⟩
    dsimp only
    rw [Finset.sum_eq_single ⌊z⌋₊]
    · exact Set.indicator_of_mem (Set.mem_Ico.mpr ⟨Nat.floor_le hz_nn, Nat.lt_floor_add_one z⟩) _
    · intro k _ hne
      exact Set.indicator_of_notMem
        (fun hk_mem ↦ hne ((Nat.floor_eq_iff hz_nn).mpr hk_mem).symm) _
    · intro hnot; exact (hnot hmem_k).elim
  dsimp only [clockWindow] at hcongr ⊢
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  exact integral_Ioo_inv_sq_short hx_pos hQ_pos hp.pos

/-- Nonzero `clockWeight c₀ x p k` implies the existence of `z ∈ clockWindow c₀ x p` with
`⌊z⌋₊ = k`. -/
theorem clockWeight_ne_zero_witness {c₀ x : ℝ} {p k : ℕ} (hne : clockWeight c₀ x p k ≠ 0) :
    ∃ z ∈ clockWindow c₀ x p, ⌊z⌋₊ = k := by
  by_contra hno
  push Not at hno
  apply hne
  dsimp only [clockWeight]
  suffices h0 : ∫ z in clockWindow c₀ x p,
      (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator (fun w ↦ 1 / w ^ 2) z = 0 by
    rw [h0, mul_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
  refine Set.indicator_of_notMem (fun hk_mem ↦ ?_) _
  rcases le_or_gt 0 z with hz0 | _
  · exact hno z hz ((Nat.floor_eq_iff hz0).mpr hk_mem)
  · have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hk_mem.1]

/-- Exact `z`-integral representation of `clockMainPrime`. -/
theorem clockMainPrime_eq_integral {Ω : Type*} (f : ℕ → Ω → ℂ)
    {c₀ x : ℝ} (hc₀ : 0 < c₀) (hx3 : 3 < x) {p : ℕ} (hp : p.Prime) (ω : Ω) :
    clockMainPrime f c₀ x p ω =
      (x * clockScale c₀ x / (p : ℝ)) *
        ∫ z in clockWindow c₀ x p,
          ‖RandomMultiplicative.strictSmoothSum f z (p : ℝ) ω‖ ^ 2 / z ^ 2 := by
  have hQ_pos : 0 < clockScale c₀ x := zero_lt_one.trans (one_lt_clockScale hc₀ hx3)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have ha_pos : 0 < x / ((p : ℝ) * (1 + 1 / clockScale c₀ x)) := by positivity
  have hint_inv : IntegrableOn (fun z : ℝ ↦ 1 / z ^ 2) (clockWindow c₀ x p) :=
    integrableOn_Ioo_inv_sq ha_pos
  have hint_term : ∀ k : ℕ, IntegrableOn
      (fun z ↦ (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator (fun w ↦ 1 / w ^ 2) z *
        ‖RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2)
      (clockWindow c₀ x p) := fun k ↦ by
    refine Integrable.mul_const ?_ _
    refine hint_inv.mono'
      (((measurable_const.div (measurable_id.pow_const 2)).indicator
        measurableSet_Ico).aestronglyMeasurable) ?_
    filter_upwards with z
    by_cases hzk : z ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)
    · rw [Set.indicator_of_mem hzk, Real.norm_of_nonneg (by positivity)]
    · rw [Set.indicator_of_notMem hzk, norm_zero]; positivity
  dsimp only [clockMainPrime, clockWeight]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun k _ ↦ hint_term k)]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  have hz_nn : 0 ≤ z := (ha_pos.trans hz.1).le
  have hmem_k : ⌊z⌋₊ ∈ Finset.Icc 0 ⌊x / (p : ℝ)⌋₊ :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono hz.2.le⟩
  rw [Finset.sum_eq_single ⌊z⌋₊]
  · rw [Set.indicator_of_mem (Set.mem_Ico.mpr ⟨Nat.floor_le hz_nn, Nat.lt_floor_add_one z⟩)]
    have hss : RandomMultiplicative.strictSmoothSum f (⌊z⌋₊ : ℝ) (p : ℝ) ω =
        RandomMultiplicative.strictSmoothSum f z (p : ℝ) ω := by
      rw [RandomMultiplicative.strictSmoothSum_def, RandomMultiplicative.strictSmoothSum_def,
        Nat.floor_natCast]
    rw [hss]; ring
  · intro k _ hne
    rw [Set.indicator_of_notMem (fun hk_mem ↦ hne ((Nat.floor_eq_iff hz_nn).mpr hk_mem).symm),
      zero_mul]
  · intro hnot; exact (hnot hmem_k).elim

/-- **Short-interval clock split (`eq:clock-split`, `main.tex:920-922`):** for `c₀ > 0` and
`x > 3`, `V_ℓ(x) ≤ 2 L_{ℓ,near}(x) + 2 L_{ℓ,far}(x) + 2 W_ℓ(x)`. -/
theorem primeQuadraticClock_le_split {Ω : Type*} (f : ℕ → Ω → ℂ)
    {c₀ x : ℝ} (hc₀ : 0 < c₀) (hx3 : 3 < x) (ℓ : ℕ) (ω : Ω) :
    primeQuadraticClock f ℓ x ω ≤
      2 * (∑ j ∈ nearLayerIndices ℓ x, ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ x p ω) +
        2 * (∑ j ∈ (Finset.Icc 1 (macroJ ℓ)) \ nearLayerIndices ℓ x,
          ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ x p ω) +
        2 * (∑ p ∈ macroPrimes ℓ, clockBoundaryPrime f c₀ x p ω) := by
  have hprime_split : ∀ p ∈ macroPrimes ℓ,
      ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω‖ ^ 2 ≤
        2 * clockMainPrime f c₀ x p ω + 2 * clockBoundaryPrime f c₀ x p ω := by
    intro p hp
    rw [macroPrimes_apply] at hp
    have hp_p : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have h1 := clockWeight_sum_eq_one hc₀ hx3 hp_p
    calc ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω‖ ^ 2
        = (∑ k ∈ Finset.Icc 0 ⌊x / (p : ℝ)⌋₊, clockWeight c₀ x p k) *
            ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω‖ ^ 2 := by
            rw [h1, one_mul]
      _ = ∑ k ∈ Finset.Icc 0 ⌊x / (p : ℝ)⌋₊,
            clockWeight c₀ x p k *
              ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω‖ ^ 2 :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ Finset.Icc 0 ⌊x / (p : ℝ)⌋₊,
            (2 * (clockWeight c₀ x p k *
                ‖RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2) +
              2 * (clockWeight c₀ x p k *
                ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω -
                  RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hwt_nn := clockWeight_nonneg hc₀ hx3 p k
            set u := RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω
            set v := RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω - u
            have htri : ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω‖ ≤
                ‖u‖ + ‖v‖ := by
              have heq : RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω =
                  u + v := by dsimp [v]; ring
              rw [heq]; exact norm_add_le u v
            have hsq2 : ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω‖ ^ 2 ≤
                2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
              have hw_nn := norm_nonneg
                (RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω)
              nlinarith [hw_nn, norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]
            nlinarith
      _ = 2 * clockMainPrime f c₀ x p ω + 2 * clockBoundaryPrime f c₀ x p ω := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            rfl
  have hpart_j : Finset.Icc 1 (macroJ ℓ) =
      nearLayerIndices ℓ x ∪ ((Finset.Icc 1 (macroJ ℓ)) \ nearLayerIndices ℓ x) := by
    ext j
    rw [nearLayerIndices_apply]
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hL_sum : ∑ p ∈ macroPrimes ℓ, clockMainPrime f c₀ x p ω =
      (∑ j ∈ nearLayerIndices ℓ x, ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ x p ω) +
        (∑ j ∈ (Finset.Icc 1 (macroJ ℓ)) \ nearLayerIndices ℓ x,
          ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ x p ω) := by
    rw [← biUnion_layerPrimes_eq_macroPrimes ℓ,
      Finset.sum_biUnion (pairwise_disjoint_layerPrimes ℓ)]
    conv_lhs => rw [hpart_j]
    rw [Finset.sum_union Finset.disjoint_sdiff]
  rw [primeQuadraticClock_apply]
  calc ∑ p ∈ macroPrimes ℓ, ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω‖ ^ 2
      ≤ ∑ p ∈ macroPrimes ℓ,
          (2 * clockMainPrime f c₀ x p ω + 2 * clockBoundaryPrime f c₀ x p ω) :=
        Finset.sum_le_sum hprime_split
    _ = 2 * (∑ p ∈ macroPrimes ℓ, clockMainPrime f c₀ x p ω) +
          2 * (∑ p ∈ macroPrimes ℓ, clockBoundaryPrime f c₀ x p ω) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by rw [hL_sum]; ring

end Papers.arxiv_2608_21354

end
