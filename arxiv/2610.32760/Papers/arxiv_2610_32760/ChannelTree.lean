module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharang M. Sriramu, Lampros Gavalakis,
   Ioannis Kontoyiannis, Aaron B. Wagner, "Polarization on Bounded Euclidean Spaces and More
   General Compact Groups", arXiv:2610.32760 (v1), https://arxiv.org/abs/2610.32760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32760.PairwiseTransform
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Convex.Integral
import PaperLib.InformationTheory.Entropy.CompactGroupJump
import PaperLib.InformationTheory.Entropy.ConnectedGroupJump

/-!
# Binary Channel Tree, Negentropy Martingale, and Stepwise Entropy-Jump Bound

This module formalizes the binary channel tree `W_{b^K}`, the i.i.d. uniform Bernoulli random walk
`(I_k)_{k ≥ 0}`, its unconditional martingale and almost-sure convergence property
(`Lemma 3`), and the unconditional quantitative stepwise entropy-jump lower
bound (`Lemma 5`) on every connected, compact, metrizable abelian
topological group `Y`, via `PaperLib.InformationTheory.gavalakisEntropyJumpHypothesis_of_connected`
(under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2610_32760.Channel.step`, `Papers.arxiv_2610_32760.Channel.treeChannel`:
  recursive construction of the binary channel tree `W_{b_1, ..., b_K}` from `W`.
- `Papers.arxiv_2610_32760.bernoulliSeqMeasure`,
  `Papers.arxiv_2610_32760.prefixFiltration`, `Papers.arxiv_2610_32760.negEntropyWalk`:
  infinite i.i.d. uniform Bernoulli sequence measure on `ℕ → Bool`, cylinder filtration `ℱ_k`,
  and negentropy random walk `I_k = -h(W_{B^k})`.
- `Papers.arxiv_2610_32760.martingale_negEntropyWalk`,
  `Papers.arxiv_2610_32760.ae_tendsto_negEntropyWalk`: `Lemma 3` —
  `(I_k)_{k ≥ 0}` is a nonnegative `L¹`-bounded martingale that converges almost surely (under
  standard Lean axioms).
- `Papers.arxiv_2610_32760.Channel.stepwise_negEntropy_jump`,
  `Papers.arxiv_2610_32760.stepwise_bound`: `Lemma 5` — for any
  connected compact metrizable abelian group `Y`, `0 < ε < 1/8`, and `-h(W_{b^K}) ≥ ε`,
  `h(W_{b^K, 0}) - h(W_{b^K}) = h(W_{b^K}) - h(W_{b^K, 1}) ≥ ε^5 / 34`.

## Source correspondence

Corresponds to `template_ITW_2027.tex`, Section IV:
- Binary channel tree (`W_{b^K}`, `I_0`, `I_K`):
  `Papers.arxiv_2610_32760.Channel.treeChannel`, `Papers.arxiv_2610_32760.negEntropyWalk`.
- `Lemma 3`: `Papers.arxiv_2610_32760.martingale_negEntropyWalk`,
  `Papers.arxiv_2610_32760.ae_tendsto_negEntropyWalk`.
- `Lemma 5`: `Papers.arxiv_2610_32760.stepwise_bound`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2610_32760

open scoped Papers.arxiv_2610_32760

universe u v

section ChannelTree

variable {Y : Type v} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Single-bit step of the binary channel tree: `false ↦ W₀`, `true ↦ W₁`. -/
@[nolint defsWithUnderscore]
noncomputable def Channel.step (W : Channel.{u, v} Y) [Nonempty Y] (b : Bool) :
    Channel.{u, v} Y :=
  if b then W.oneChannel else W.zeroChannel

@[simp]
theorem Channel.step_false (W : Channel.{u, v} Y) [Nonempty Y] :
    W.step false = W.zeroChannel := by rfl

@[simp]
theorem Channel.step_true (W : Channel.{u, v} Y) [Nonempty Y] :
    W.step true = W.oneChannel := by rfl

/-- The binary channel tree `W_{b_1, ..., b_K}` indexed by binary strings `b : Fin K → Bool`,
defined recursively by `W_∅ = W` and `W_{b^K, b_{K+1}} = (W_{b^K})_{b_{K+1}}`. -/
@[nolint defsWithUnderscore]
noncomputable def Channel.treeChannel (W : Channel.{u, v} Y) [Nonempty Y] :
    ∀ {K : ℕ}, (Fin K → Bool) → Channel.{u, v} Y
  | 0, _ => W
  | K + 1, b => (W.treeChannel (Fin.init b)).step (b (Fin.last K))

@[simp]
theorem Channel.treeChannel_zero (W : Channel.{u, v} Y) [Nonempty Y] (b : Fin 0 → Bool) :
    W.treeChannel b = W := by rfl

@[simp]
theorem Channel.treeChannel_succ (W : Channel.{u, v} Y) [Nonempty Y] {K : ℕ}
    (b : Fin (K + 1) → Bool) :
    W.treeChannel b = (W.treeChannel (Fin.init b)).step (b (Fin.last K)) := by rfl

theorem Channel.treeChannel_snoc (W : Channel.{u, v} Y) [Nonempty Y] {K : ℕ}
    (b : Fin K → Bool) (bit : Bool) :
    W.treeChannel (Fin.snoc b bit) = (W.treeChannel b).step bit := by
  rw [W.treeChannel_succ]
  simp

theorem Channel.treeChannel_cons (W : Channel.{u, v} Y) [Nonempty Y] {K : ℕ}
    (bit : Bool) (b : Fin K → Bool) :
    W.treeChannel (Fin.cons bit b) = (W.step bit).treeChannel b := by
  induction K with
  | zero =>
    have h0 : Fin.cons bit b = fun _ : Fin 1 ↦ bit := by
      ext i
      rw [Fin.eq_zero i]
      rfl
    rw [h0]
    rfl
  | succ K ih =>
    have hinit : Fin.init (Fin.cons (α := fun _ ↦ Bool) bit b) =
        Fin.cons (α := fun _ ↦ Bool) bit (Fin.init b) := by
      ext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    have hlast : Fin.cons (α := fun _ ↦ Bool) bit b (Fin.last (K + 1)) = b (Fin.last K) := by
      rw [← Fin.succ_last]
      rfl
    change (W.treeChannel (Fin.init (Fin.cons (α := fun _ ↦ Bool) bit b))).step
        (Fin.cons (α := fun _ ↦ Bool) bit b (Fin.last (K + 1))) =
      ((W.step bit).treeChannel (Fin.init b)).step (b (Fin.last K))
    rw [hinit, hlast, ih]

theorem Channel.treeChannel_condKlDiv_ne_top (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.condKlDiv ≠ ⊤) {K : ℕ} (b : Fin K → Bool) :
    (W.treeChannel b).condKlDiv ≠ ⊤ := by
  induction K with
  | zero => exact hfin
  | succ K ih =>
    rw [W.treeChannel_succ]
    cases b (Fin.last K)
    · exact Channel.condKlDiv_zeroChannel_ne_top _ (ih _)
    · exact Channel.condKlDiv_oneChannel_ne_top _ (ih _)

theorem Channel.treeChannel_entropy_ne_bot (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.entropy ≠ ⊥) {K : ℕ} (b : Fin K → Bool) :
    (W.treeChannel b).entropy ≠ ⊥ := by
  rw [Channel.entropy_ne_bot_iff] at hfin ⊢
  exact W.treeChannel_condKlDiv_ne_top hfin b

theorem Channel.sum_treeChannel_negEntropy_snoc (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.condKlDiv ≠ ⊤) {K : ℕ} (b : Fin K → Bool) :
    (W.treeChannel (Fin.snoc b false)).negEntropy +
      (W.treeChannel (Fin.snoc b true)).negEntropy =
      2 * (W.treeChannel b).negEntropy := by
  rw [Channel.treeChannel_snoc, Channel.treeChannel_snoc, Channel.step_false, Channel.step_true]
  exact Channel.negEntropy_zeroChannel_add_oneChannel _ (W.treeChannel_condKlDiv_ne_top hfin b)

end ChannelTree

section BernoulliWalk

/-- Fair Bernoulli probability measure on `Bool` assigning mass `1 / 2` to `false` and `true`. -/
@[nolint defsWithUnderscore]
noncomputable def bernHalf : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

scoped instance isProbabilityMeasure_bernHalf : IsProbabilityMeasure bernHalf := by
  refine ⟨?_⟩
  simp only [bernHalf, smul_apply, add_apply, measure_univ, smul_eq_mul]
  norm_num [ENNReal.inv_mul_cancel]

/-- Product probability measure of an i.i.d. uniform Bernoulli sequence `(B_1, B_2, ...)` on
`ℕ → Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def bernoulliSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernHalf)

scoped instance isProbabilityMeasure_bernoulliSeqMeasure :
    IsProbabilityMeasure bernoulliSeqMeasure := by
  unfold bernoulliSeqMeasure
  infer_instance

/-- Finite prefix projection `ω ↦ (ω_0, ..., ω_{k-1})` from `ℕ → Bool` to `Fin k → Bool`. -/
@[nolint defsWithUnderscore]
def prefixProj (k : ℕ) (ω : ℕ → Bool) : Fin k → Bool :=
  fun i ↦ ω i.1

@[simp]
theorem prefixProj_apply (k : ℕ) (ω : ℕ → Bool) (i : Fin k) :
    prefixProj k ω i = ω i.1 := by rfl

theorem measurable_prefixProj (k : ℕ) : Measurable (prefixProj k) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-- Natural cylinder filtration `(ℱ_k)_{k ≥ 0}` generated by the first `k` Bernoulli outcomes
`(B_1, ..., B_k)`. -/
@[expose, nolint defsWithUnderscore]
def prefixFiltration : Filtration ℕ (@MeasurableSpace.pi ℕ (fun _ ↦ Bool) _) where
  seq k := MeasurableSpace.comap (prefixProj k) MeasurableSpace.pi
  mono' i j hij := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    let restr : (Fin j → Bool) → (Fin i → Bool) :=
      fun b r ↦ b ⟨r.1, lt_of_lt_of_le r.2 hij⟩
    have hrestr : Measurable restr :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (⟨r.1, lt_of_lt_of_le r.2 hij⟩ : Fin j)
    refine ⟨restr ⁻¹' t, ht.preimage hrestr, ?_⟩
    ext ω
    rfl
  le' k := (measurable_prefixProj k).comap_le

private def rangeEquivFin (k : ℕ) : (Finset.range k) ≃ Fin k where
  toFun x := ⟨x.1, Finset.mem_range.mp x.2⟩
  invFun i := ⟨i.1, Finset.mem_range.mpr i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pushing forward `bernoulliSeqMeasure` along `prefixProj k` yields the uniform product
measure on `Fin k → Bool`. -/
theorem map_prefixProj_bernoulliSeqMeasure (k : ℕ) :
    bernoulliSeqMeasure.map (prefixProj k) = Measure.pi (fun _ : Fin k ↦ bernHalf) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ Bool) (rangeEquivFin k)
  have hcomp : (e ∘ (Finset.range k).restrict) = prefixProj k := by
    ext ω i
    rfl
  have h1 : bernoulliSeqMeasure.map (Finset.range k).restrict =
      Measure.pi (fun _ : Finset.range k ↦ bernHalf) :=
    Measure.infinitePi_map_restrict (fun _ : ℕ ↦ bernHalf)
  have h2 : MeasurePreserving e
      (Measure.pi (fun _ : Finset.range k ↦ bernHalf))
      (Measure.pi (fun _ : Fin k ↦ bernHalf)) :=
    measurePreserving_piCongrLeft (fun _ : Fin k ↦ bernHalf) (rangeEquivFin k)
  rw [← hcomp, ← Measure.map_map e.measurable (Finset.measurable_restrict _), h1, h2.map_eq]

theorem pi_bernHalf_singleton (k : ℕ) (b : Fin k → Bool) :
    (Measure.pi (fun _ : Fin k ↦ bernHalf)) {b} = (1 / 2 : ℝ≥0∞) ^ k := by
  have hset : ({b} : Set (Fin k → Bool)) = Set.univ.pi (fun i ↦ {b i}) := by
    ext f
    simp [funext_iff]
  have hsingle : ∀ bit : Bool, bernHalf {bit} = 1 / 2 := by
    intro bit
    cases bit <;> simp [bernHalf]
  rw [hset, Measure.pi_pi]
  simp [hsingle]

theorem pi_bernHalf_apply (k : ℕ) (S : Set (Fin k → Bool)) :
    (Measure.pi (fun _ : Fin k ↦ bernHalf)) S =
      by
        classical
        exact ((Finset.univ.filter (fun b : Fin k → Bool ↦ b ∈ S)).card : ℝ≥0∞) *
          (1 / 2 : ℝ≥0∞) ^ k := by
  classical
  have hdecomp : S = ⋃ b ∈ Finset.univ.filter (fun b : Fin k → Bool ↦ b ∈ S), ({b} : Set _) := by
    ext b
    simp
  conv_lhs => rw [hdecomp]
  rw [measure_biUnion_finset (fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun b _ ↦ measurableSet_singleton b)]
  simp only [pi_bernHalf_singleton, Finset.sum_const, nsmul_eq_mul]

theorem pi_bernHalf_real_apply (k : ℕ) (S : Set (Fin k → Bool)) :
    (Measure.pi (fun _ : Fin k ↦ bernHalf)).real S =
      by
        classical
        exact ((Finset.univ.filter (fun b : Fin k → Bool ↦ b ∈ S)).card : ℝ) / (2 : ℝ) ^ k := by
  classical
  rw [Measure.real, pi_bernHalf_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    one_div, inv_pow, div_eq_mul_inv]

/-- The stochastic process `(I_k)_{k ≥ 0}` defined by `I_0 = -h(W)` and `I_k = -h(W_{B^k})`
for `k ≥ 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def negEntropyWalk {Y : Type v} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (W : Channel.{u, v} Y) [Nonempty Y]
    (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  (W.treeChannel (prefixProj k ω)).negEntropy

@[simp]
theorem negEntropyWalk_apply {Y : Type v} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (W : Channel.{u, v} Y) [Nonempty Y]
    (k : ℕ) (ω : ℕ → Bool) :
    negEntropyWalk W k ω = (W.treeChannel (prefixProj k ω)).negEntropy := by rfl

section MartingaleAndConvergence

variable {Y : Type v} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

theorem stronglyAdapted_negEntropyWalk (W : Channel.{u, v} Y) [Nonempty Y] :
    StronglyAdapted prefixFiltration (negEntropyWalk W) := by
  intro k
  have hmeas_fin : Measurable (fun b : Fin k → Bool ↦ (W.treeChannel b).negEntropy) :=
    Measurable.of_discrete
  exact (hmeas_fin.comp (comap_measurable (prefixProj k))).stronglyMeasurable

theorem integrable_negEntropyWalk (W : Channel.{u, v} Y) [Nonempty Y] (k : ℕ) :
    Integrable (negEntropyWalk W k) bernoulliSeqMeasure := by
  let C : ℝ := ∑ b : Fin k → Bool, |(W.treeChannel b).negEntropy|
  refine Integrable.of_bound
    ((stronglyAdapted_negEntropyWalk W k).mono (prefixFiltration.le k)).aestronglyMeasurable
    C ?_
  refine ae_of_all _ fun ω ↦ ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun b : Fin k → Bool ↦ |(W.treeChannel b).negEntropy|)
    (fun b _ ↦ abs_nonneg _) (Finset.mem_univ (prefixProj k ω))

private lemma integral_bernHalf (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂bernHalf = (f false + f true) / 2 := by
  rw [bernHalf, integral_smul_measure, integral_add_measure
    (Integrable.of_finite (μ := Measure.dirac false))
    (Integrable.of_finite (μ := Measure.dirac true)),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma setIntegral_prefixProj {m : ℕ} (f : (Fin m → Bool) → ℝ) (A : Set (Fin m → Bool)) :
    ∫ ω in prefixProj m ⁻¹' A, f (prefixProj m ω) ∂bernoulliSeqMeasure =
      ∫ b in A, f b ∂(Measure.pi (fun _ : Fin m ↦ bernHalf)) := by
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hmp := map_prefixProj_bernoulliSeqMeasure m
  have hf : AEStronglyMeasurable f (bernoulliSeqMeasure.map (prefixProj m)) :=
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rw [← hmp, setIntegral_map hA hf (measurable_prefixProj m).aemeasurable]

/-- **Lemma 3 (Martingale property)**: the negentropy walk `(I_k)_{k ≥ 0}`
is a martingale with respect to the natural Bernoulli cylinder filtration `(ℱ_k)_{k ≥ 0}`. -/
theorem martingale_negEntropyWalk (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.condKlDiv ≠ ⊤) :
    Martingale (negEntropyWalk W) prefixFiltration bernoulliSeqMeasure := by
  refine martingale_of_setIntegral_eq_succ (stronglyAdapted_negEntropyWalk W)
    (integrable_negEntropyWalk W) fun k s hs ↦ ?_
  rcases hs with ⟨A, _, rfl⟩
  let A' : Set (Fin (k + 1) → Bool) := {b : Fin (k + 1) → Bool | Fin.init b ∈ A}
  have hpre : prefixProj k ⁻¹' A = prefixProj (k + 1) ⁻¹' A' := by
    ext ω
    rfl
  rw [hpre]
  change (∫ ω in prefixProj (k + 1) ⁻¹' A',
      (W.treeChannel (Fin.init (prefixProj (k + 1) ω))).negEntropy ∂bernoulliSeqMeasure) =
    ∫ ω in prefixProj (k + 1) ⁻¹' A',
      (W.treeChannel (prefixProj (k + 1) ω)).negEntropy ∂bernoulliSeqMeasure
  rw [setIntegral_prefixProj (fun b : Fin (k + 1) → Bool ↦ (W.treeChannel (Fin.init b)).negEntropy),
    setIntegral_prefixProj (fun b : Fin (k + 1) → Bool ↦ (W.treeChannel b).negEntropy)]
  let μk1 : Measure (Fin (k + 1) → Bool) := Measure.pi (fun _ : Fin (k + 1) ↦ bernHalf)
  let μk : Measure (Fin k → Bool) := Measure.pi (fun _ : Fin k ↦ bernHalf)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Bool) (Fin.last k)
  have hmp : MeasurePreserving e μk1 (bernHalf.prod μk) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ bernHalf) (Fin.last k)
  have hmp_symm : MeasurePreserving e.symm (bernHalf.prod μk) μk1 := hmp.symm
  have h_eq_snoc : ∀ p : Bool × (Fin k → Bool), e.symm p = Fin.snoc p.2 p.1 := by
    intro ⟨bit, b⟩
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
    · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
  have hpre_A' : e.symm ⁻¹' A' = Set.univ ×ˢ A := by
    ext ⟨bit, b⟩
    simp [A', h_eq_snoc]
  have hL : (∫ b in A', (W.treeChannel (Fin.init b)).negEntropy ∂μk1) =
      ∫ p in Set.univ ×ˢ A, (W.treeChannel p.2).negEntropy ∂(bernHalf.prod μk) := by
    rw [← hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun b ↦ (W.treeChannel (Fin.init b)).negEntropy) A', hpre_A']
    refine setIntegral_congr_fun (MeasurableSet.univ.prod MeasurableSet.of_discrete) fun p _ ↦ ?_
    simp [h_eq_snoc]
  have hR : (∫ b in A', (W.treeChannel b).negEntropy ∂μk1) =
      ∫ p in Set.univ ×ˢ A, (W.treeChannel (Fin.snoc p.2 p.1)).negEntropy ∂(bernHalf.prod μk) := by
    rw [← hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun b ↦ (W.treeChannel b).negEntropy) A', hpre_A']
    refine setIntegral_congr_fun (MeasurableSet.univ.prod MeasurableSet.of_discrete) fun p _ ↦ ?_
    simp [h_eq_snoc]
  rw [hL, hR, setIntegral_prod _ (Integrable.of_finite.integrableOn),
    setIntegral_prod _ (Integrable.of_finite.integrableOn), setIntegral_univ, setIntegral_univ,
    integral_bernHalf, integral_bernHalf]
  congr 1
  rw [← integral_add (Integrable.of_finite.integrableOn) (Integrable.of_finite.integrableOn),
    ← integral_add (Integrable.of_finite.integrableOn) (Integrable.of_finite.integrableOn)]
  refine setIntegral_congr_fun (MeasurableSet.of_discrete (s := A)) fun b _ ↦ ?_
  rw [W.sum_treeChannel_negEntropy_snoc hfin b]
  ring

theorem integral_negEntropyWalk (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.condKlDiv ≠ ⊤) (k : ℕ) :
    ∫ ω, negEntropyWalk W k ω ∂bernoulliSeqMeasure = W.negEntropy := by
  have hm := martingale_negEntropyWalk W hfin
  have hset := hm.setIntegral_eq (Nat.zero_le k)
    (MeasurableSet.univ : MeasurableSet[prefixFiltration 0] Set.univ)
  rw [setIntegral_univ, setIntegral_univ] at hset
  rw [← hset]
  simp [negEntropyWalk, Channel.treeChannel_zero]

/-- **Lemma 3 (Almost-sure convergence)**: the negentropy martingale
`(I_k)_{k ≥ 0}` converges almost surely with respect to `bernoulliSeqMeasure`. -/
theorem ae_tendsto_negEntropyWalk (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.condKlDiv ≠ ⊤) :
    ∀ᵐ ω ∂bernoulliSeqMeasure, ∃ c : ℝ,
      Tendsto (fun k ↦ negEntropyWalk W k ω) atTop (𝓝 c) := by
  have hm := martingale_negEntropyWalk W hfin
  let R : ℝ≥0 := ⟨W.negEntropy, Channel.negEntropy_nonneg W⟩
  refine hm.submartingale.exists_ae_tendsto_of_bdd ?_
  refine lt_of_le_of_lt (iSup_le fun k ↦ ?_) (ENNReal.coe_lt_top : (R : ℝ≥0∞) < ⊤)
  have hnonneg : ∀ ω, 0 ≤ negEntropyWalk W k ω := fun ω ↦ Channel.negEntropy_nonneg _
  rw [eLpNorm_one_eq_lintegral_eNorm
    ((stronglyAdapted_negEntropyWalk W k).mono (prefixFiltration.le k)).aestronglyMeasurable]
  have heq : (∫⁻ ω, ‖negEntropyWalk W k ω‖ₑ ∂bernoulliSeqMeasure) =
      ENNReal.ofReal (∫ ω, negEntropyWalk W k ω ∂bernoulliSeqMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_negEntropyWalk W k) (ae_of_all _ hnonneg)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg ω)]
  rw [heq, integral_negEntropyWalk W hfin k,
    ENNReal.ofReal_eq_coe_nnreal (Channel.negEntropy_nonneg W)]
  exact le_rfl

end MartingaleAndConvergence

end BernoulliWalk

section StepwiseBound

private lemma abs_sub_le_two_mul_avg_sub {a b c : ℝ} (hca : c ≤ a) (hcb : c ≤ b) :
    |a - b| ≤ 2 * ((a + b) / 2 - c) := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith only [hab, hca]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith only [hba, hcb]

private lemma min_sub_min_le_abs (x y c : ℝ) :
    min y c - min x c ≤ |x - y| := by
  rcases le_total x c with hxc | hcx <;> rcases le_total y c with hyc | hcy
  · rw [min_eq_left hxc, min_eq_left hyc]
    exact neg_le_abs (x - y) |>.trans_eq' (by ring)
  · rw [min_eq_left hxc, min_eq_right hcy]
    have h1 : c - x ≤ y - x := by linarith only [hcy]
    exact h1.trans (le_abs_self (y - x) |>.trans_eq (abs_sub_comm y x))
  · rw [min_eq_right hcx, min_eq_left hyc]
    exact le_trans (sub_nonpos.mpr hyc) (abs_nonneg (x - y))
  · rw [min_eq_right hcx, min_eq_right hcy, sub_self]
    exact abs_nonneg (x - y)

private lemma pow_five_sub_ge {u v : ℝ} (hv0 : 0 ≤ v) (hvu : v ≤ u) :
    u ^ 5 - 5 * u ^ 4 * v ≤ (u - v) ^ 5 := by
  have hu0 : 0 ≤ u := le_trans hv0 hvu
  have huv : 0 ≤ u - v := sub_nonneg.mpr hvu
  have h5 : 0 ≤ 5 * u - v := by linarith only [hu0, hvu]
  have hid : (u - v) ^ 5 - (u ^ 5 - 5 * u ^ 4 * v) =
      v ^ 2 * (10 * u ^ 2 * (u - v) + v ^ 2 * (5 * u - v)) := by ring
  have hpos : 0 ≤ v ^ 2 * (10 * u ^ 2 * (u - v) + v ^ 2 * (5 * u - v)) := by positivity
  linarith only [hid, hpos]

private lemma quintic_fixed_point_bound {ε Δ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hΔ0 : 0 ≤ Δ) (hpow : (max 0 (ε - 2 * Δ)) ^ 5 ≤ 33 * Δ) :
    ε ^ 5 / 34 ≤ Δ := by
  by_cases hbig : ε ≤ 2 * Δ
  · have hε1 : ε ≤ 1 := by linarith only [hε8]
    have hpow1 : ε ^ 5 ≤ ε := by
      have h4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
      calc ε ^ 5 = ε * ε ^ 4 := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h4 hε0.le
        _ = ε := mul_one ε
    linarith only [hbig, hpow1, hΔ0]
  · push Not at hbig
    have hmax : max 0 (ε - 2 * Δ) = ε - 2 * Δ := max_eq_right (by linarith only [hbig])
    rw [hmax] at hpow
    have hbern : ε ^ 5 - 10 * ε ^ 4 * Δ ≤ (ε - 2 * Δ) ^ 5 := by
      have h := pow_five_sub_ge (u := ε) (v := 2 * Δ) (by linarith only [hΔ0]) hbig.le
      linarith only [h]
    have hε4 : ε ^ 4 ≤ (1 / 8 : ℝ) ^ 4 := pow_le_pow_left₀ hε0.le hε8 4
    have h10 : 10 * ε ^ 4 ≤ 1 := by linarith only [hε4]
    have h34 : 34 * Δ ≥ (33 + 10 * ε ^ 4) * Δ := by
      nlinarith only [hΔ0, h10]
    linarith only [hpow, hbern, h34]

variable {Y : Type v} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- One-step quantitative entropy-jump lower bound for any channel `W` taking values in a
connected compact metrizable abelian group `Y` with `-h(W) ≥ ε` (`0 < ε ≤ 1 / 8`):
`h(W₀) - h(W) = h(W) - h(W₁) ≥ ε^5 / 34`. -/
theorem Channel.stepwise_negEntropy_jump [ConnectedSpace Y]
    (W : Channel.{u, v} Y)
    (hfin : W.condKlDiv ≠ ⊤) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hW : ε ≤ W.negEntropy) :
    W.negEntropy - W.zeroChannel.negEntropy = W.oneChannel.negEntropy - W.negEntropy ∧
      ε ^ 5 / 34 ≤ W.negEntropy - W.zeroChannel.negEntropy := by
  refine ⟨W.negEntropy_sub_zeroChannel_eq_oneChannel_sub hfin, ?_⟩
  have hY_sb : StandardBorelSpace Y := standardBorelSpace_of_compact_t2_secondCountable Y
  let μZ := W.inputMeasure
  let κ := W.kernel
  let μY := Measure.addHaarProbMeasure Y
  let g : W.Input → ℝ := fun z ↦ (klDiv (κ z) μY).toReal
  let g₀ : W.Input × W.Input → ℝ := fun p ↦ (klDiv (W.zeroChannel.kernel p) μY).toReal
  have hent_fin : condHaarDiffEntropy μZ κ ≠ ⊥ := by
    rw [← Channel.entropy_def, Channel.entropy_ne_bot_iff]
    exact hfin
  have hg_int : Integrable g μZ := by
    have h := integrable_toReal_haarDiffEntropy μZ κ hent_fin
    have heq : (fun z ↦ -(haarDiffEntropy Y (κ z)).toReal) = g := by
      ext z
      rw [toReal_haarDiffEntropy, neg_neg]
    rw [← heq]
    exact h.neg
  have hg_mean : ∫ z, g z ∂μZ = W.negEntropy := by
    have h := integral_toReal_haarDiffEntropy μZ κ hent_fin
    have heq : (fun z ↦ -(haarDiffEntropy Y (κ z)).toReal) = g := by
      ext z
      rw [toReal_haarDiffEntropy, neg_neg]
    rw [← heq, integral_neg, h, ← Channel.entropy_def,
      ← Channel.negEntropy_eq_neg_toReal_entropy]
  have hfin0 : W.zeroChannel.condKlDiv ≠ ⊤ := W.condKlDiv_zeroChannel_ne_top hfin
  have hent_fin0 : condHaarDiffEntropy W.zeroChannel.inputMeasure W.zeroChannel.kernel ≠ ⊥ := by
    rw [← Channel.entropy_def, Channel.entropy_ne_bot_iff]
    exact hfin0
  have hg₀_int : Integrable g₀ (μZ.prod μZ) := by
    have h := integrable_toReal_haarDiffEntropy W.zeroChannel.inputMeasure
      W.zeroChannel.kernel hent_fin0
    have heq : (fun z : W.zeroChannel.Input ↦
        -(haarDiffEntropy Y (W.zeroChannel.kernel z)).toReal) = g₀ := by
      ext z
      rw [toReal_haarDiffEntropy, neg_neg]
    change Integrable g₀ W.zeroChannel.inputMeasure
    rw [← heq]
    exact h.neg
  have hg₀_mean : ∫ p, g₀ p ∂(μZ.prod μZ) = W.zeroChannel.negEntropy := by
    have h := integral_toReal_haarDiffEntropy W.zeroChannel.inputMeasure
      W.zeroChannel.kernel hent_fin0
    have heq : (fun z : W.zeroChannel.Input ↦
        -(haarDiffEntropy Y (W.zeroChannel.kernel z)).toReal) = g₀ := by
      ext z
      rw [toReal_haarDiffEntropy, neg_neg]
    change ∫ z : W.zeroChannel.Input, g₀ z ∂W.zeroChannel.inputMeasure = W.zeroChannel.negEntropy
    rw [← heq, integral_neg, h, ← Channel.entropy_def,
      ← Channel.negEntropy_eq_neg_toReal_entropy]
  have hae1 : ∀ᵐ z ∂μZ, klDiv (κ z) μY ≠ ⊤ := by
    filter_upwards [ae_haarDiffEntropy_ne_bot_of_condHaarDiffEntropy_ne_bot μZ κ hent_fin] with z hz
    exact (haarDiffEntropy_ne_bot_iff (κ z)).mp hz
  have hae_prod : ∀ᵐ p : W.Input × W.Input ∂(μZ.prod μZ),
      klDiv (κ p.1) μY ≠ ⊤ ∧ klDiv (κ p.2) μY ≠ ⊤ := by
    have hzero : μZ {z : W.Input | klDiv (κ z) μY = ⊤} = 0 := by
      simpa [ae_iff] using hae1
    have h1 : ∀ᵐ p : W.Input × W.Input ∂(μZ.prod μZ), klDiv (κ p.1) μY ≠ ⊤ := by
      rw [ae_iff]
      have hsub : {p : W.Input × W.Input | ¬klDiv (κ p.1) μY ≠ ⊤} =
          {z : W.Input | klDiv (κ z) μY = ⊤} ×ˢ Set.univ := by
        ext p
        simp
      rw [hsub, Measure.prod_prod, hzero, zero_mul]
    have h2 : ∀ᵐ p : W.Input × W.Input ∂(μZ.prod μZ), klDiv (κ p.2) μY ≠ ⊤ := by
      rw [ae_iff]
      have hsub : {p : W.Input × W.Input | ¬klDiv (κ p.2) μY ≠ ⊤} =
          Set.univ ×ˢ {z : W.Input | klDiv (κ z) μY = ⊤} := by
        ext p
        simp
      rw [hsub, Measure.prod_prod, hzero, mul_zero]
    exact h1.and h2
  -- Pointwise quintic bound and absolute-difference bound a.e. under `μZ.prod μZ`.
  have hae_quintic : ∀ᵐ p : W.Input × W.Input ∂(μZ.prod μZ),
      (min (g p.1) (1 / 8)) ^ 5 / 33 ≤ (g p.1 + g p.2) / 2 - g₀ p := by
    filter_upwards [hae_prod] with p ⟨hp1, hp2⟩
    have hj :=
      PaperLib.InformationTheory.min_pow_five_div_le_haarDiffEntropy_conv_sub_avg
        (κ p.1) (κ p.2) hp1 hp2
    rw [toReal_haarDiffEntropy, toReal_haarDiffEntropy, toReal_haarDiffEntropy, neg_neg] at hj
    have hker : W.zeroChannel.kernel p = κ p.1 ∗ κ p.2 :=
      W.zeroChannel_kernel_apply p.1 p.2
    change (min (klDiv (κ p.1) μY).toReal (1 / 8)) ^ 5 / 33 ≤
      ((klDiv (κ p.1) μY).toReal + (klDiv (κ p.2) μY).toReal) / 2 -
        (klDiv (W.zeroChannel.kernel p) μY).toReal
    rw [hker]
    linarith only [hj]
  have hae_abs : ∀ᵐ p : W.Input × W.Input ∂(μZ.prod μZ),
      |g p.1 - g p.2| ≤ 2 * ((g p.1 + g p.2) / 2 - g₀ p) := by
    filter_upwards [hae_prod] with p ⟨hp1, hp2⟩
    have hconv1 : klDiv (κ p.1 ∗ κ p.2) μY ≤ klDiv (κ p.1) μY := klDiv_conv_le_left _ _
    have hconv2 : klDiv (κ p.1 ∗ κ p.2) μY ≤ klDiv (κ p.2) μY := klDiv_conv_le_right _ _
    have hker : W.zeroChannel.kernel p = κ p.1 ∗ κ p.2 :=
      W.zeroChannel_kernel_apply p.1 p.2
    have hc1 : g₀ p ≤ g p.1 := by
      dsimp only [g₀, g]
      rw [hker]
      exact ENNReal.toReal_mono hp1 hconv1
    have hc2 : g₀ p ≤ g p.2 := by
      dsimp only [g₀, g]
      rw [hker]
      exact ENNReal.toReal_mono hp2 hconv2
    exact abs_sub_le_two_mul_avg_sub hc1 hc2
  -- Integrate the two pointwise bounds against `μZ.prod μZ`.
  let Δ : ℝ := W.negEntropy - W.zeroChannel.negEntropy
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr (W.negEntropy_zeroChannel_le hfin)
  have hint_g1 : Integrable (fun p : W.Input × W.Input ↦ g p.1) (μZ.prod μZ) :=
    hg_int.comp_fst μZ
  have hint_g2 : Integrable (fun p : W.Input × W.Input ↦ g p.2) (μZ.prod μZ) :=
    hg_int.comp_snd μZ
  have hint_avg : Integrable (fun p : W.Input × W.Input ↦ (g p.1 + g p.2) / 2) (μZ.prod μZ) :=
    (hint_g1.add hint_g2).div_const 2
  have hint_rhs : Integrable (fun p : W.Input × W.Input ↦ (g p.1 + g p.2) / 2 - g₀ p)
      (μZ.prod μZ) :=
    hint_avg.sub hg₀_int
  have hmean_rhs : ∫ p : W.Input × W.Input, ((g p.1 + g p.2) / 2 - g₀ p) ∂(μZ.prod μZ) = Δ := by
    have h_fst : ∫ p : W.Input × W.Input, g p.1 ∂(μZ.prod μZ) = W.negEntropy := by
      rw [integral_prod (fun p : W.Input × W.Input ↦ g p.1) hint_g1]
      simp [hg_mean]
    have h_snd : ∫ p : W.Input × W.Input, g p.2 ∂(μZ.prod μZ) = W.negEntropy := by
      rw [integral_prod (fun p : W.Input × W.Input ↦ g p.2) hint_g2]
      simp [hg_mean]
    rw [integral_sub (f := fun p : W.Input × W.Input ↦ (g p.1 + g p.2) / 2) (g := g₀)
      hint_avg hg₀_int,
      integral_div,
      integral_add (f := fun p : W.Input × W.Input ↦ g p.1)
        (g := fun p : W.Input × W.Input ↦ g p.2) hint_g1 hint_g2,
      h_fst, h_snd, hg₀_mean]
    dsimp only [Δ]
    ring
  let hmin : W.Input → ℝ := fun z ↦ min (g z) (1 / 8)
  have hhmin_meas : Measurable hmin :=
    ((ENNReal.measurable_toReal.comp
      (Kernel.measurable_klDiv κ (Kernel.const W.Input μY))).min measurable_const)
  have hhmin_int : Integrable hmin μZ := by
    refine Integrable.of_bound hhmin_meas.aestronglyMeasurable (1 / 8) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (le_min ENNReal.toReal_nonneg (by norm_num))]
    exact min_le_right _ _
  have hhmin5_int : Integrable (fun z ↦ (hmin z) ^ 5) μZ := by
    refine Integrable.of_bound (hhmin_meas.pow_const 5).aestronglyMeasurable ((1 / 8) ^ 5)
      (ae_of_all _ fun z ↦ ?_)
    have hnn : 0 ≤ hmin z := le_min ENNReal.toReal_nonneg (by norm_num)
    rw [Real.norm_of_nonneg (pow_nonneg hnn 5)]
    exact pow_le_pow_left₀ hnn (min_le_right _ _) 5
  have h_quintic_int : (∫ z, (hmin z) ^ 5 ∂μZ) / 33 ≤ Δ := by
    have h1 : (∫ p : W.Input × W.Input, (hmin p.1) ^ 5 / 33 ∂(μZ.prod μZ)) ≤
        ∫ p : W.Input × W.Input, ((g p.1 + g p.2) / 2 - g₀ p) ∂(μZ.prod μZ) :=
      integral_mono_ae ((hhmin5_int.comp_fst μZ).div_const 33) hint_rhs hae_quintic
    rw [hmean_rhs, integral_div] at h1
    have hprod : ∫ p : W.Input × W.Input, (hmin p.1) ^ 5 ∂(μZ.prod μZ) =
        ∫ z, (hmin z) ^ 5 ∂μZ := by
      rw [integral_prod (fun p : W.Input × W.Input ↦ (hmin p.1) ^ 5) (hhmin5_int.comp_fst μZ)]
      simp
    rw [hprod] at h1
    exact h1
  -- Jensen's inequality for `t ↦ t^5` on `[0, ∞)`.
  have hjensen : (∫ z, hmin z ∂μZ) ^ 5 ≤ ∫ z, (hmin z) ^ 5 ∂μZ := by
    have h := (convexOn_pow 5).map_integral_le (μ := μZ) (continuous_pow 5).continuousOn
      isClosed_Ici (ae_of_all _ fun z ↦ le_min ENNReal.toReal_nonneg (by norm_num))
      hhmin_int hhmin5_int
    exact h
  -- Upper bound `∫ |g z₁ - W.negEntropy| dμZ ≤ 2 * Δ`.
  have habs_int : ∫ z₁, |g z₁ - W.negEntropy| ∂μZ ≤ 2 * Δ := by
    have hint_diff : Integrable (fun p : W.Input × W.Input ↦ |g p.1 - g p.2|) (μZ.prod μZ) :=
      (hint_g1.sub hint_g2).norm
    have h2 : ∫ p : W.Input × W.Input, |g p.1 - g p.2| ∂(μZ.prod μZ) ≤ 2 * Δ := by
      have h := integral_mono_ae hint_diff (hint_rhs.const_mul 2)
        (by filter_upwards [hae_abs] with p hp; exact hp)
      rw [integral_const_mul, hmean_rhs] at h
      exact h
    have hpt : ∀ z₁ : W.Input, |g z₁ - W.negEntropy| ≤ ∫ z₂, |g z₁ - g z₂| ∂μZ := fun z₁ ↦ by
      have hdiff_eq : g z₁ - W.negEntropy = ∫ z₂, (g z₁ - g z₂) ∂μZ := by
        rw [integral_sub (f := fun _ ↦ g z₁) (g := g) (integrable_const (g z₁)) hg_int,
          integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hg_mean]
      rw [hdiff_eq]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z₂ ↦ g z₁ - g z₂)
    have h3 : (∫ z₁, |g z₁ - W.negEntropy| ∂μZ) ≤ ∫ z₁, (∫ z₂, |g z₁ - g z₂| ∂μZ) ∂μZ := by
      refine integral_mono (hg_int.sub (integrable_const W.negEntropy)).norm ?_ hpt
      exact hint_diff.integral_prod_left
    have h4 : (∫ z₁, (∫ z₂, |g z₁ - g z₂| ∂μZ) ∂μZ) =
        ∫ p : W.Input × W.Input, |g p.1 - g p.2| ∂(μZ.prod μZ) :=
      (integral_prod (fun p : W.Input × W.Input ↦ |g p.1 - g p.2|) hint_diff).symm
    linarith only [h2, h3, h4]
  -- Lower bound `∫ hmin z dμZ ≥ max 0 (ε - 2 * Δ)`.
  have hmin_ge : max 0 (ε - 2 * Δ) ≤ ∫ z, hmin z ∂μZ := by
    refine max_le (integral_nonneg fun z ↦ le_min ENNReal.toReal_nonneg (by norm_num)) ?_
    have hpt : ∀ z : W.Input, min W.negEntropy (1 / 8) - |g z - W.negEntropy| ≤ hmin z :=
      fun z ↦ by
        have h := min_sub_min_le_abs (g z) W.negEntropy (1 / 8)
        linarith only [h]
    have hint1 : (∫ z, (min W.negEntropy (1 / 8) - |g z - W.negEntropy|) ∂μZ) ≤
        ∫ z, hmin z ∂μZ :=
      integral_mono ((integrable_const _).sub (hg_int.sub (integrable_const _)).norm) hhmin_int hpt
    rw [integral_sub (f := fun _ ↦ min W.negEntropy (1 / 8))
      (g := fun z ↦ |g z - W.negEntropy|)
      (integrable_const _) (hg_int.sub (integrable_const _)).norm,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint1
    have hmin_eps : ε ≤ min W.negEntropy (1 / 8) := le_min hW hε8
    linarith only [hint1, habs_int, hmin_eps]
  have hpow_le : (max 0 (ε - 2 * Δ)) ^ 5 ≤ 33 * Δ := by
    have h1 : (max 0 (ε - 2 * Δ)) ^ 5 ≤ (∫ z, hmin z ∂μZ) ^ 5 :=
      pow_le_pow_left₀ (le_max_left 0 _) hmin_ge 5
    linarith only [h1, hjensen, h_quintic_int]
  exact quintic_fixed_point_bound hε0 hε8 hΔ0 hpow_le

/-- **Lemma 5**: on any connected compact metrizable abelian
group `Y`, given `0 < ε < 1 / 8` and `b^K ∈ {0, 1}^K` with `-h(W_{b^K}) ≥ ε`, the transformed
channels `(W_{b^K, 0}, W_{b^K, 1}) ← W_{b^K}` satisfy
`h(W_{b^K, 0}) - h(W_{b^K}) = h(W_{b^K}) - h(W_{b^K, 1}) ≥ ε^5 / 34`. -/
theorem stepwise_bound [ConnectedSpace Y]
    (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8) {K : ℕ} (b : Fin K → Bool)
    (hb : ε ≤ (W.treeChannel b).negEntropy) :
    (W.treeChannel b).negEntropy - (W.treeChannel (Fin.snoc b false)).negEntropy =
      (W.treeChannel (Fin.snoc b true)).negEntropy - (W.treeChannel b).negEntropy ∧
      ε ^ 5 / 34 ≤ (W.treeChannel b).negEntropy -
        (W.treeChannel (Fin.snoc b false)).negEntropy := by
  rw [Channel.treeChannel_snoc, Channel.treeChannel_snoc, Channel.step_false, Channel.step_true]
  exact (W.treeChannel b).stepwise_negEntropy_jump (W.treeChannel_condKlDiv_ne_top hfin b)
    hε0 hε8.le hb

end StepwiseBound

end Papers.arxiv_2610_32760
