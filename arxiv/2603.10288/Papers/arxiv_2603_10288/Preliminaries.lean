module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Oliveira Cavalcante, Alexandre
   Galvão Patriota, "Version-Robust Methods for Identifying Minimal Sufficient Statistics",
   arXiv:2603.10288, https://arxiv.org/abs/2603.10288. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10288.SufficiencyInfra

import PaperLib.MeasureTheory.Constructions.CoanalyticSet
import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.MetricSpace.Dilation
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Section 4 Preliminaries: Null Augmentation, Topologies, and Doob–Dynkin Variants

This module formalizes Propositions 4.1–4.9, Corollary 4.1, Proposition (`\label{doob_lemma}`),
Lemma (`\label{lemma_doob}`), and Corollary (`\label{cor_doob}`) of
*Version-Robust Methods for Identifying Minimal Sufficient Statistics* (`arXiv:2603.10288`).

## Main declarations

- **Proposition 4.1 (`prop_4_1`)**: Measurability w.r.t. `nullAugment P m` coincides with agreeing
  `P θ`-a.e. simultaneously for all `θ` with an `m`-measurable function (for standard Borel
  codomains).
- **Proposition 4.2 (`prop_4_2`)**: Halmos–Savage countable equivalent subfamily and weighted
  mixture `Pmix = weightedMixture P c θs` with `Pmix`-a.e. sum Radon–Nikodym identity.
- **Proposition 4.3 (`prop_4_3`)**: Total-variation distance bound and exact `L¹` integral identity:
  `tvDistModel P θ₁ θ₂ = (1 / 2) * ∫ x, |f θ₁ x - f θ₂ x| ∂μ`.
- **Proposition 4.4 (`prop_4_4`) & Corollary 4.1 (`cor_4_1`)**: `initTop P ≤ tvTopology P`, so
  `tvTopology`-density implies `initTop`-density.
- **Proposition (`doob_lemma`)**: Standard Borel Doob–Dynkin lemma (`\label{doob_lemma}`).
- **Proposition 4.5 (`prop_4_5`)**: Minimality of `mY.comap T` lifts to minimal sufficiency of
  `T` when `Y` is a standard Borel space.
- **Proposition 4.7 (`prop_4_7`)**: For an `initTop P`-dense sequence `θs` and positive weights
  `c` summing to `1`, `Pmix = weightedMixture P c θs` satisfies `ModelEquivMeasure P Pmix`, and
  `⨆ n, (borel ℝ).comap (f (θs n))` is a countably generated minimal sufficient sub-sigma-algebra.
- **Propositions 4.8 & 4.9 (`prop_4_8`, `prop_4_9`)**: Analytic Borel Blackwell/Doob–Dynkin
  factorization theorem.
- **Lemma (`lemma_doob`) & Corollary (`cor_doob`)**: Almost-everywhere Doob–Dynkin factorization
  from an analytic Borel space to separable measurable spaces.

## Source correspondence

Source file: `Cavalcante-Patriota.tex` (`arXiv:2603.10288v2`).

- `\label{prop:4.1}`: `prop_4_1`, `prop_4_1_iff`
- `\label{prop:4.2}`: `prop_4_2`
- `\label{prop:4.3}`: `prop_4_3`, `tvDistModel_eq_half_integral_abs_sub`
- `\label{prop:4.4}`: `prop_4_4`
- `\label{cor:4.1}`: `cor_4_1`
- `\label{doob_lemma}`: `doob_lemma`
- `\label{prop:4.5}`: `prop_4_5`
- `\label{prop:4.7}`: `prop_4_7_i`, `prop_4_7_ii`, `prop_4_7`
- `\label{prop:4.8}`: `prop_4_8`
- `\label{prop:4.9}`: `prop_4_9`
- `\label{lemma_doob}`: `lemma_doob`
- `\label{cor_doob}`: `cor_doob`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal symmDiff

namespace Papers.arxiv_2603_10288

universe u₁ u₂ u₃

/-! ### Propositions 4.1–4.4 and Corollary 4.1 -/

section Prop41To44

/-- Approximation helper for Proposition 4.1: any `nullAugment P m`-measurable real-valued
function agrees `P θ`-a.e. simultaneously for all `θ` with an `m`-measurable real function. -/
private lemma prop_4_1_real {X Θ : Type*} {m₀ m : MeasurableSpace X}
    (P : Θ → Measure[m₀] X) (hm : m ≤ m₀) {T : X → ℝ}
    (hT : Measurable[nullAugment P m] T) :
    ∃ g : X → ℝ, Measurable[m] g ∧ ∀ θ : Θ, T =ᵐ[P θ] g := by
  classical
  have hB : ∀ q : ℚ, ∃ B : Set X, MeasurableSet[m] B ∧
      ∃ N ∈ nullSets P, {x : X | (q : ℝ) ≤ T x} = symmDiff B N := by
    intro q
    have hq_meas : MeasurableSet[nullAugment P m] {x : X | (q : ℝ) ≤ T x} :=
      hT (measurableSet_Ici : MeasurableSet (Set.Ici (q : ℝ)))
    exact (measurableSet_nullAugment_iff_exists_symmDiff hm).mp hq_meas
  choose B hBm N hNm hBN using hB
  let Nall : Set X := ⋃ q : ℚ, N q
  have hNall : Nall ∈ nullSets P := iUnion_mem_nullSets hNm
  let stepFn : ℕ → X → ℝ := fun n x ↦
    let M : ℤ := (n : ℤ) * (2 ^ n : ℤ)
    (Finset.Icc (-M) M).sup' (Finset.nonempty_Icc.mpr (by
      have h0 : (0 : ℤ) ≤ (n : ℤ) * (2 ^ n : ℤ) := by positivity
      omega)) fun k ↦
      if x ∈ B ((k : ℚ) / (2 : ℚ) ^ n) then (k : ℝ) / (2 : ℝ) ^ n else -(n : ℝ)
  have hstep_meas : ∀ n : ℕ, Measurable[m] (stepFn n) := by
    intro n
    dsimp only [stepFn]
    set M : ℤ := (n : ℤ) * (2 ^ n : ℤ)
    have hne : (Finset.Icc (-M) M).Nonempty := Finset.nonempty_Icc.mpr (by
      have h0 : (0 : ℤ) ≤ (n : ℤ) * (2 ^ n : ℤ) := by positivity
      omega)
    let _ : MeasurableSpace X := m
    have h_sup : Measurable ((Finset.Icc (-M) M).sup' hne fun k x ↦
        if x ∈ B ((k : ℚ) / (2 : ℚ) ^ n) then (k : ℝ) / (2 : ℝ) ^ n else -(n : ℝ)) := by
      refine Finset.measurable_sup' (δ := X) (α := ℝ) hne fun k _ ↦ ?_
      exact Measurable.ite (hBm ((k : ℚ) / (2 : ℚ) ^ n)) measurable_const measurable_const
    convert h_sup using 1
    ext x
    rw [Finset.sup'_apply]
  let gE : X → EReal := fun x ↦ Filter.liminf (fun n ↦ (stepFn n x : EReal)) Filter.atTop
  have hgE_meas : Measurable[m] gE := by
    let _ : MeasurableSpace X := m
    exact Measurable.liminf (fun n ↦ (hstep_meas n).coe_real_ereal)
  let g : X → ℝ := fun x ↦ (gE x).toReal
  have hg_meas : Measurable[m] g := measurable_ereal_toReal.comp hgE_meas
  refine ⟨g, hg_meas, ?_⟩
  intro θ
  have hNall_null : P θ Nall = 0 := hNall.2 θ
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hNall_null
  by_contra hxN
  have h_mem_B : ∀ q : ℚ, x ∈ B q ↔ (q : ℝ) ≤ T x := fun q ↦ by
    have hxq : x ∉ N q := fun h ↦ hxN (Set.mem_iUnion.mpr ⟨q, h⟩)
    have hmem : (x ∈ {z : X | (q : ℝ) ≤ T z}) ↔ x ∈ symmDiff (B q) (N q) := by
      rw [hBN q]
    simp only [Set.mem_ofPred_eq, Set.mem_symmDiff, hxq, false_and, or_false, not_false_eq_true,
      and_true] at hmem
    exact hmem.symm
  have htend : Filter.Tendsto (fun n ↦ stepFn n x) Filter.atTop (nhds (T x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max |T x| (1 / ε))
    refine ⟨max N0 1, fun n hn ↦ ?_⟩
    have hn_abs : |T x| < (n : ℝ) := by
      have h1 : |T x| ≤ max |T x| (1 / ε) := le_max_left _ _
      have h2 : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
      linarith
    have hn_eps : ε⁻¹ < (n : ℝ) := by
      have h1 : 1 / ε ≤ max |T x| (1 / ε) := le_max_right _ _
      have h2 : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
      rw [one_div] at h1
      have h_max : ε⁻¹ < (N0 : ℝ) := by
        rw [one_div] at hN0
        exact h1.trans_lt hN0
      linarith
    have h2n_ge : (n : ℝ) < (2 : ℝ) ^ n := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast this
    have hinv_lt : (2 : ℝ) ^ (-(n : ℤ)) < ε := by
      rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) hε]
      exact hn_eps.trans h2n_ge
    let k0 : ℤ := Int.floor (T x * (2 : ℝ) ^ n)
    have hk0_le : (k0 : ℝ) ≤ T x * (2 : ℝ) ^ n := Int.floor_le _
    have hk0_lt : T x * (2 : ℝ) ^ n < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hk0_div_le : (k0 : ℝ) / (2 : ℝ) ^ n ≤ T x := (div_le_iff₀ h2n_pos).mpr hk0_le
    have hk0_div_gt : T x - 1 / (2 : ℝ) ^ n < (k0 : ℝ) / (2 : ℝ) ^ n := by
      rw [sub_lt_iff_lt_add]
      calc
        T x < ((k0 : ℝ) + 1) / (2 : ℝ) ^ n := (lt_div_iff₀ h2n_pos).mpr hk0_lt
        _ = (k0 : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := add_div _ _ _
    have hk0_mem : k0 ∈ Finset.Icc (-((n : ℤ) * (2 ^ n : ℤ))) ((n : ℤ) * (2 ^ n : ℤ)) := by
      rw [Finset.mem_Icc]
      have hle_abs : -(n : ℝ) < T x ∧ T x < (n : ℝ) := abs_lt.mp hn_abs
      have hupper : T x * (2 : ℝ) ^ n < ((n : ℤ) * (2 ^ n : ℤ) : ℝ) := by
        push_cast
        exact mul_lt_mul_of_pos_right hle_abs.2 h2n_pos
      have hlower : (-((n : ℤ) * (2 ^ n : ℤ)) : ℝ) < T x * (2 : ℝ) ^ n := by
        push_cast
        nlinarith [hle_abs.1, h2n_pos]
      constructor
      · have h1 : (-((n : ℤ) * (2 ^ n : ℤ)) : ℝ) < (k0 : ℝ) + 1 := hlower.trans hk0_lt
        have h2 : (-((n : ℤ) * (2 ^ n : ℤ))) < k0 + 1 := by exact_mod_cast h1
        omega
      · have h1 : (k0 : ℝ) < ((n : ℤ) * (2 ^ n : ℤ) : ℝ) := hk0_le.trans_lt hupper
        have h2 : k0 < (n : ℤ) * (2 ^ n : ℤ) := by exact_mod_cast h1
        omega
    have hterm_le : ∀ k : ℤ, k ∈ Finset.Icc (-((n : ℤ) * (2 ^ n : ℤ))) ((n : ℤ) * (2 ^ n : ℤ)) →
        (if x ∈ B ((k : ℚ) / (2 : ℚ) ^ n) then (k : ℝ) / (2 : ℝ) ^ n else -(n : ℝ)) ≤ T x := by
      intro k _
      split_ifs with hkx
      · have hq : (((k : ℚ) / (2 : ℚ) ^ n : ℚ) : ℝ) ≤ T x := (h_mem_B _).mp hkx
        push_cast at hq
        exact hq
      · linarith [abs_lt.mp hn_abs]
    have hstep_le : stepFn n x ≤ T x := by
      dsimp only [stepFn]
      exact Finset.sup'_le _ _ hterm_le
    have hk0_B : x ∈ B ((k0 : ℚ) / (2 : ℚ) ^ n) := by
      rw [h_mem_B]
      push_cast
      exact hk0_div_le
    have hstep_ge : (k0 : ℝ) / (2 : ℝ) ^ n ≤ stepFn n x := by
      dsimp only [stepFn]
      have h_ite : (if x ∈ B ((k0 : ℚ) / (2 : ℚ) ^ n) then (k0 : ℝ) / (2 : ℝ) ^ n else -(n : ℝ)) =
          (k0 : ℝ) / (2 : ℝ) ^ n := by
        split_ifs
        rfl
      rw [← h_ite]
      exact Finset.le_sup' (α := ℝ)
        (f := fun k : ℤ ↦ if x ∈ B ((k : ℚ) / (2 : ℚ) ^ n) then (k : ℝ) / (2 : ℝ) ^ n else -(n : ℝ))
        hk0_mem
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hstep_le), neg_sub]
    have hsub_lt : T x - stepFn n x < 1 / (2 : ℝ) ^ n := by linarith
    have h12n : 1 / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_natCast, one_div]
    rw [h12n] at hsub_lt
    exact hsub_lt.trans hinv_lt
  have htendE : Filter.Tendsto (fun n ↦ (stepFn n x : EReal)) Filter.atTop (nhds (T x : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp htend
  have hliminf : gE x = (T x : EReal) := htendE.liminf_eq
  have hgx : g x = T x := by
    simp only [g, hliminf, EReal.toReal_coe]
  exact hx hgx.symm

/-- **Proposition 4.1 (`prop:4.1`)**: Let `P : Θ → Measure[m₀] X` be a statistical model, `m ≤ m₀`
a sub-$\sigma$-algebra, and `T : X → Y` a function into a standard Borel space `(Y, mY)`. If `T`
is `nullAugment P m`-measurable, then there exists an `m`-measurable function `g : X → Y` such
that `T =ᵐ[P θ] g` for every `θ : Θ`. -/
theorem prop_4_1 {X Y Θ : Type*} {m₀ m : MeasurableSpace X} [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Θ → Measure[m₀] X) (hm : m ≤ m₀)
    {T : X → Y} (hT : Measurable[nullAugment P m] T) :
    ∃ g : X → Y, Measurable[m] g ∧ ∀ θ : Θ, T =ᵐ[P θ] g := by
  rcases isEmpty_or_nonempty Y with hY_empty | hY_ne
  · refine ⟨T, fun s _ ↦ ?_, fun θ ↦ EventuallyEq.rfl⟩
    have hs : s = ∅ := Set.eq_empty_of_isEmpty s
    subst hs
    exact @MeasurableSet.empty X m
  · obtain ⟨y₀⟩ := hY_ne
    obtain ⟨s, hs_meas, ⟨e⟩⟩ := MeasureTheory.exists_subset_real_measurableEquiv Y
    let ι : Y → ℝ := fun y ↦ (e y).1
    have hι_emb : MeasurableEmbedding ι :=
      (MeasurableEmbedding.subtype_coe hs_meas).comp e.measurableEmbedding
    have hιT : Measurable[nullAugment P m] (ι ∘ T) := hι_emb.measurable.comp hT
    obtain ⟨g0, hg0_meas, hg0_ae⟩ := prop_4_1_real P hm hιT
    classical
    let invι : ℝ → Y := fun r ↦ if hr : r ∈ s then e.symm ⟨r, hr⟩ else y₀
    have hinvι_meas : Measurable invι :=
      Measurable.dite (f := fun r : s ↦ e.symm r) (g := fun _ ↦ y₀)
        e.symm.measurable measurable_const hs_meas
    have hinvι_left : ∀ y : Y, invι (ι y) = y := fun y ↦ by
      dsimp [invι, ι]
      rw [dite_eq_left (e y).2]
      exact e.symm_apply_apply y
    refine ⟨invι ∘ g0, hinvι_meas.comp hg0_meas, fun θ ↦ ?_⟩
    filter_upwards [hg0_ae θ] with x hx
    simp only [Function.comp_apply] at hx ⊢
    rw [← hx, hinvι_left]

/-- Bidirectional form of Proposition 4.1 (`prop:4.1`). -/
theorem prop_4_1_iff {X Y Θ : Type*} {m₀ m : MeasurableSpace X} [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Θ → Measure[m₀] X) (hm : m ≤ m₀)
    {T : X → Y} (hT0 : Measurable[m₀] T) :
    Measurable[nullAugment P m] T ↔ ∃ g : X → Y, Measurable[m] g ∧ ∀ θ : Θ, T =ᵐ[P θ] g := by
  constructor
  · exact prop_4_1 P hm
  · rintro ⟨g, hg_meas, hg_ae⟩ s hs
    have hN1 : (T ⁻¹' s \ g ⁻¹' s) ∈ nullSets P := by
      refine ⟨(hT0 hs).diff (hm _ (hg_meas hs)), fun θ ↦ ?_⟩
      have h0 : P θ {x : X | T x ≠ g x} = 0 := by
        have h_ae := hg_ae θ
        rwa [EventuallyEq, ae_iff] at h_ae
      refine measure_mono_null (fun x ⟨hxT, hxg⟩ ↦ ?_) h0
      intro heq
      exact hxg (by simpa [heq] using hxT)
    have hN2 : (g ⁻¹' s \ T ⁻¹' s) ∈ nullSets P := by
      refine ⟨(hm _ (hg_meas hs)).diff (hT0 hs), fun θ ↦ ?_⟩
      have h0 : P θ {x : X | T x ≠ g x} = 0 := by
        have h_ae := hg_ae θ
        rwa [EventuallyEq, ae_iff] at h_ae
      refine measure_mono_null (fun x ⟨hxg, hxT⟩ ↦ ?_) h0
      intro heq
      exact hxT (by simpa [← heq] using hxg)
    have hsym : T ⁻¹' s = symmDiff (g ⁻¹' s) (symmDiff (g ⁻¹' s) (T ⁻¹' s)) :=
      (symmDiff_symmDiff_cancel_left (g ⁻¹' s) (T ⁻¹' s)).symm
    have hN : symmDiff (g ⁻¹' s) (T ⁻¹' s) ∈ nullSets P :=
      union_mem_nullSets hN2 hN1
    rw [hsym]
    exact (measurableSet_nullAugment_iff_exists_symmDiff hm).mpr
      ⟨g ⁻¹' s, hg_meas hs, _, hN, rfl⟩

/-- **Proposition 4.2 (`prop:4.2`)**: For a dominated statistical model `P` (`P θ ≪ μ` for
a `σ`-finite measure `μ`), there exists a sequence `θs : ℕ → Θ` such that for any positive weights
`c : ℕ → ℝ` with `HasSum c 1`, the mixture `Pmix := weightedMixture P c θs` is a probability
measure with `ModelEquivMeasure P Pmix`, `Pmix ≪ μ`, and
`(fun x ↦ ∑' n, ENNReal.ofReal (c n) * ENNReal.ofReal (f (θs n) x)) =ᵐ[μ] Pmix.rnDeriv μ`. -/
theorem prop_4_2 {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X) (μ : Measure X)
    [SigmaFinite μ] (hΘ : Nonempty Θ) [∀ θ, IsProbabilityMeasure (P θ)]
    (hdom : ∀ θ : Θ, P θ ≪ μ) :
    ∃ θs : ℕ → Θ, ∀ {c : ℕ → ℝ}, (∀ n, 0 < c n) → HasSum c 1 →
      let Pmix := weightedMixture P c θs
      IsProbabilityMeasure Pmix ∧
      ModelEquivMeasure P Pmix ∧
      Pmix ≪ μ ∧
      (∀ (f : Θ → X → ℝ), (∀ θ, IsDensity (P θ) μ (f θ)) →
        ((fun x ↦ ∑' n : ℕ, ENNReal.ofReal (c n) * ENNReal.ofReal (f (θs n) x)) =ᵐ[μ]
          Pmix.rnDeriv μ)) := by
  obtain ⟨θs, heq⟩ := exists_countable_equiv_probabilityMeasure P μ hΘ hdom
  refine ⟨θs, fun {c} hc_pos hc_sum ↦ ?_⟩
  let Pmix := weightedMixture P c θs
  have hprob : IsProbabilityMeasure Pmix := isProbabilityMeasure_weightedMixture P hc_pos hc_sum θs
  have hmeq : ModelEquivMeasure P Pmix := modelEquivMeasure_weightedMixture hc_pos heq
  have hPmix_ac : Pmix ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hμE ↦ ?_
    rw [hmeq.2 E hE (fun θ ↦ hdom θ hμE)]
  refine ⟨hprob, hmeq, hPmix_ac, fun f hf ↦ ?_⟩
  let g : X → ℝ≥0∞ := fun x ↦ ∑' n : ℕ, ENNReal.ofReal (c n) * ENNReal.ofReal (f (θs n) x)
  have hg_meas : Measurable g :=
    Measurable.tsum fun n ↦ measurable_const.mul (hf (θs n)).measurable.ennreal_ofReal
  have hPmix_wd : Pmix = μ.withDensity g := by
    ext E hE
    rw [weightedMixture_apply, withDensity_apply _ hE]
    have h_l : ∫⁻ x in E, g x ∂μ =
        ∑' n : ℕ, ∫⁻ x in E, ENNReal.ofReal (c n) * ENNReal.ofReal (f (θs n) x) ∂μ :=
      lintegral_tsum fun n ↦
        (measurable_const.mul (hf (θs n)).measurable.ennreal_ofReal).aemeasurable.restrict
    rw [h_l]
    congr 1; ext n
    rw [lintegral_const_mul _ (hf (θs n)).measurable.ennreal_ofReal,
      ← withDensity_apply _ hE, ← (hf (θs n)).withDensity_eq]
  have h_rn : μ.withDensity (Pmix.rnDeriv μ) = μ.withDensity g := by
    rw [Measure.withDensity_rnDeriv_eq Pmix μ hPmix_ac, hPmix_wd]
  exact ((withDensity_eq_iff_of_sigmaFinite (Measure.measurable_rnDeriv Pmix μ).aemeasurable
    hg_meas.aemeasurable).mp h_rn).symm

/-- Exact `L¹` integral identity for total variation distance (`prop:4.3`):
`tvDistModel P θ₁ θ₂ = (1 / 2) * ∫ x, |f₁ x - f₂ x| ∂μ` for any densities `f₁, f₂` of `P θ₁`,
`P θ₂` with respect to a `σ`-finite measure `μ`. -/
theorem tvDistModel_eq_half_integral_abs_sub {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (μ : Measure X)
    [∀ θ, IsProbabilityMeasure (P θ)] {θ₁ θ₂ : Θ} {f₁ f₂ : X → ℝ}
    (hf₁ : IsDensity (P θ₁) μ f₁) (hf₂ : IsDensity (P θ₂) μ f₂) :
    tvDistModel P θ₁ θ₂ = (1 / 2 : ℝ) * ∫ x, |f₁ x - f₂ x| ∂μ := by
  have hdiff_int : Integrable (fun x ↦ f₁ x - f₂ x) μ := hf₁.integrable.sub hf₂.integrable
  have h_diff_zero : ∫ x, (f₁ x - f₂ x) ∂μ = 0 := by
    rw [integral_sub hf₁.integrable hf₂.integrable, hf₁.integral_eq_one, hf₂.integral_eq_one,
      sub_self]
  let A : Set X := {x : X | f₂ x ≤ f₁ x}
  have hA_meas : MeasurableSet A := measurableSet_le hf₂.measurable hf₁.measurable
  have h_pos_neg : ∫ x in A, (f₁ x - f₂ x) ∂μ = ∫ x in Aᶜ, (f₂ x - f₁ x) ∂μ := by
    have h_add := setIntegral_union disjoint_compl_right hA_meas.compl
      hdiff_int.integrableOn hdiff_int.integrableOn
    rw [Set.union_compl_self, setIntegral_univ, h_diff_zero] at h_add
    have h_neg : ∫ x in Aᶜ, (f₁ x - f₂ x) ∂μ = - ∫ x in Aᶜ, (f₂ x - f₁ x) ∂μ := by
      rw [← integral_neg]
      congr 1; ext x; ring
    linarith
  have h_abs : ∫ x, |f₁ x - f₂ x| ∂μ = 2 * ∫ x in A, (f₁ x - f₂ x) ∂μ := by
    rw [← setIntegral_univ, ← Set.union_compl_self A,
      setIntegral_union disjoint_compl_right hA_meas.compl
        hdiff_int.abs.integrableOn hdiff_int.abs.integrableOn]
    have h1 : ∫ x in A, |f₁ x - f₂ x| ∂μ = ∫ x in A, (f₁ x - f₂ x) ∂μ := by
      refine setIntegral_congr_fun hA_meas fun x hx ↦ ?_
      exact abs_of_nonneg (sub_nonneg.mpr hx)
    have h2 : ∫ x in Aᶜ, |f₁ x - f₂ x| ∂μ = ∫ x in Aᶜ, (f₂ x - f₁ x) ∂μ := by
      refine setIntegral_congr_fun hA_meas.compl fun x hx ↦ ?_
      have hlt : f₁ x < f₂ x := not_le.mp hx
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rw [h1, h2, h_pos_neg]
    ring
  have h_eval_A : (P θ₁).real A - (P θ₂).real A = ∫ x in A, (f₁ x - f₂ x) ∂μ := by
    rw [hf₁.measureReal_eq_setIntegral hA_meas, hf₂.measureReal_eq_setIntegral hA_meas,
      ← integral_sub hf₁.integrable.integrableOn hf₂.integrable.integrableOn]
  have h_ub : ∀ E : Set X, MeasurableSet E →
      |(P θ₁).real E - (P θ₂).real E| ≤ ∫ x in A, (f₁ x - f₂ x) ∂μ := by
    intro E hE
    rw [hf₁.measureReal_eq_setIntegral hE, hf₂.measureReal_eq_setIntegral hE,
      ← integral_sub hf₁.integrable.integrableOn hf₂.integrable.integrableOn]
    have h_pos_le : ∫ x in E, (f₁ x - f₂ x) ∂μ ≤ ∫ x in A, (f₁ x - f₂ x) ∂μ := by
      rw [← Set.inter_union_sdiff E A, setIntegral_union
        (Disjoint.mono_left inter_subset_right disjoint_sdiff_self_right) (hE.diff hA_meas)
        hdiff_int.integrableOn hdiff_int.integrableOn]
      have h_le1 : ∫ x in E ∩ A, (f₁ x - f₂ x) ∂μ ≤ ∫ x in A, (f₁ x - f₂ x) ∂μ := by
        refine setIntegral_mono_set hdiff_int.integrableOn ?_
          Set.inter_subset_right.eventuallySubset
        filter_upwards [ae_restrict_mem hA_meas] with x hx
        exact sub_nonneg.mpr hx
      have h_le2 : ∫ x in E \ A, (f₁ x - f₂ x) ∂μ ≤ 0 := by
        refine setIntegral_nonpos (hE.diff hA_meas) fun x hx ↦ ?_
        have hlt : f₁ x < f₂ x := not_le.mp hx.2
        linarith
      linarith
    have h_neg_le : -(∫ x in E, (f₁ x - f₂ x) ∂μ) ≤ ∫ x in A, (f₁ x - f₂ x) ∂μ := by
      rw [h_pos_neg, ← integral_neg]
      have h_eq_E : ∫ x in E, -(f₁ x - f₂ x) ∂μ = ∫ x in E, (f₂ x - f₁ x) ∂μ := by
        refine setIntegral_congr_fun hE fun x _ ↦ by ring
      rw [h_eq_E]
      have h_un := setIntegral_union (s := E ∩ Aᶜ) (t := E \ Aᶜ) (f := fun x ↦ f₂ x - f₁ x)
        (Disjoint.mono_left inter_subset_right disjoint_sdiff_self_right) (hE.diff hA_meas.compl)
        (hf₂.integrable.sub hf₁.integrable).integrableOn
        (hf₂.integrable.sub hf₁.integrable).integrableOn
      rw [Set.inter_union_sdiff E Aᶜ] at h_un
      rw [h_un]
      have h_le1 : ∫ x in E ∩ Aᶜ, (f₂ x - f₁ x) ∂μ ≤ ∫ x in Aᶜ, (f₂ x - f₁ x) ∂μ := by
        refine setIntegral_mono_set (hf₂.integrable.sub hf₁.integrable).integrableOn ?_
          Set.inter_subset_right.eventuallySubset
        filter_upwards [ae_restrict_mem hA_meas.compl] with x hx
        have hlt : f₁ x < f₂ x := not_le.mp (by simpa [A] using hx)
        exact sub_nonneg.mpr hlt.le
      have h_le2 : ∫ x in E \ Aᶜ, (f₂ x - f₁ x) ∂μ ≤ 0 := by
        refine setIntegral_nonpos (hE.diff hA_meas.compl) fun x hx ↦ ?_
        have hxA : f₂ x ≤ f₁ x := not_not.mp (by simpa [A] using hx.2)
        linarith
      linarith
    exact abs_le.mpr ⟨by linarith, h_pos_le⟩
  have h_tv_le : tvDistModel P θ₁ θ₂ ≤ ∫ x in A, (f₁ x - f₂ x) ∂μ := by
    rw [tvDistModel_le_iff]
    refine ⟨?_, h_ub⟩
    refine setIntegral_nonneg hA_meas fun x hx ↦ sub_nonneg.mpr hx
  have h_le_tv : ∫ x in A, (f₁ x - f₂ x) ∂μ ≤ tvDistModel P θ₁ θ₂ := by
    rw [← h_eval_A]
    exact (le_abs_self _).trans (abs_measureReal_sub_le_tvDistModel P hA_meas)
  have h_tv_eq : tvDistModel P θ₁ θ₂ = ∫ x in A, (f₁ x - f₂ x) ∂μ := le_antisymm h_tv_le h_le_tv
  rw [h_tv_eq, h_abs]
  ring

/-- **Proposition 4.3 (`prop:4.3`)**: Total-variation distance equals half the `L¹(μ)` difference
of densities (and in particular `tvDistModel P θ₁ θ₂ = (1 / 2) * ∫ x, |f₁ x - f₂ x| ∂μ`). -/
theorem prop_4_3 {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (μ : Measure X)
    [∀ θ, IsProbabilityMeasure (P θ)] {θ₁ θ₂ : Θ} {f₁ f₂ : X → ℝ}
    (hf₁ : IsDensity (P θ₁) μ f₁) (hf₂ : IsDensity (P θ₂) μ f₂) :
    tvDistModel P θ₁ θ₂ = (1 / 2 : ℝ) * ∫ x, |f₁ x - f₂ x| ∂μ :=
  tvDistModel_eq_half_integral_abs_sub P μ hf₁ hf₂

/-- **Proposition 4.4 (`prop:4.4`)**: The initial topology `initTop P` on parameter space `Θ`
is coarser than the total-variation pseudometric topology `tvTopology P`
(`tvTopology P ≤ initTop P` in Mathlib's `TopologicalSpace` lattice ordering, where `≤` means finer
topology, i.e. every `initTop P`-open set is `tvTopology P`-open). -/
theorem prop_4_4 {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] :
    tvTopology P ≤ initTop P := by
  rw [le_initTop_iff]
  intro E hE
  let _ : PseudoMetricSpace Θ := tvPseudometric P
  rw [Metric.continuous_iff]
  intro θ ε hε
  refine ⟨ε, hε, fun θ' hlt ↦ ?_⟩
  rw [Real.dist_eq]
  change tvDistModel P θ' θ < ε at hlt
  exact (abs_measureReal_sub_le_tvDistModel P hE).trans_lt hlt

/-- **Corollary 4.1 (`cor:4.1`)**: Any subset `Θ₀ ⊆ Θ` dense with respect to `tvTopology P` is
also dense with respect to `initTop P`. -/
theorem cor_4_1 {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] {Θ₀ : Set Θ}
    (hdense : @Dense Θ (tvTopology P) Θ₀) :
    @Dense Θ (initTop P) Θ₀ := by
  refine (@dense_iff_inter_open Θ (initTop P) Θ₀).mpr fun U hU hUne ↦ ?_
  exact (@dense_iff_inter_open Θ (tvTopology P) Θ₀).mp hdense U (prop_4_4 P U hU) hUne

end Prop41To44

/-! ### Propositions 4.5–4.9, Doob–Dynkin, and Analytic Borel Uniformization -/

section Prop45To49

/-- **Doob–Dynkin Lemma (`doob_lemma`)**: For functions `f : X → Y` and `g : X → Z` with `Z`
standard Borel (`Z` nonempty), `(inferInstance : MeasurableSpace Z).comap g ≤ (inferInstance :
MeasurableSpace Y).comap f` if and only if there exists a measurable `h : Y → Z` with
`g = h ∘ f`. -/
theorem doob_lemma {X Y Z : Type*} [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    [Nonempty Z] [StandardBorelSpace Z] {f : X → Y} {g : X → Z} :
    mZ.comap g ≤ mY.comap f ↔ ∃ h : Y → Z, Measurable h ∧ g = h ∘ f :=
  MeasurableSpace.comap_le_comap_iff_exists_measurable_comp

/-- **Proposition 4.5 (`prop:4.5`)**: Let `P : Θ → Measure[m₀] X` be a statistical model and
`T : X → Y` a measurable statistic into a standard Borel space `Y`. If `mY.comap T` is a minimal
sufficient $\sigma$-algebra for `P`, then `T` is a minimal sufficient statistic for `P`. -/
theorem prop_4_5 {X : Type u₁} {Y : Type u₂} {Θ : Type u₃}
    {m₀ : MeasurableSpace X} [mY : MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    (P : Θ → Measure[m₀] X) {T : X → Y} (hT : Measurable T)
    (hmin : IsMinimalSufficientSigma P (mY.comap T)) :
    IsMinimalSufficientStat P T := by
  refine ⟨(isSufficientStat_iff_isSufficientSigma_comap P T).mpr ⟨hT, hmin.1⟩, ?_⟩
  intro S mS U hU
  have hU_sigma : IsSufficientSigma P (mS.comap U) :=
    ((isSufficientStat_iff_isSufficientSigma_comap P U).mp hU).2
  have hle : mY.comap T ≤ nullAugment P (mS.comap U) :=
    hmin.2 _ hU_sigma
  have hT_aug : Measurable[nullAugment P (mS.comap U)] T :=
    measurable_iff_comap_le.mpr hle
  obtain ⟨g, hg_meas, hg_ae⟩ := prop_4_1 P hU.1.comap_le hT_aug
  have hcomap : mY.comap g ≤ mS.comap U :=
    measurable_iff_comap_le.mp hg_meas
  obtain ⟨f, hf_meas, hf_eq⟩ := doob_lemma.mp hcomap
  refine ⟨f, hf_meas, fun θ ↦ ?_⟩
  simpa [hf_eq] using hg_ae θ

/-- **Proposition 4.7, part (i) (`prop:4.7`)**: If `θs : ℕ → Θ` has `initTop P`-dense range and
`c : ℕ → ℝ` satisfies `0 < c n` and `HasSum c 1`, then `Pmix := weightedMixture P c θs` is a
probability measure satisfying `ModelEquivMeasure P Pmix` and `FamilyEquiv P (fun n ↦ P (θs n))`.
-/
theorem prop_4_7_i {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (P θ)] {θs : ℕ → Θ}
    (hdense : @Dense Θ (initTop P) (Set.range θs)) {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hc_sum : HasSum c 1) :
    let Pmix := weightedMixture P c θs
    IsProbabilityMeasure Pmix ∧ ModelEquivMeasure P Pmix ∧ FamilyEquiv P (fun n ↦ P (θs n)) := by
  let _ : TopologicalSpace Θ := initTop P
  have heq : FamilyEquiv P (fun n ↦ P (θs n)) := by
    constructor
    · intro E hE hnull θ
      have hcont : Continuous (fun ϑ ↦ (P ϑ).real E) :=
        continuous_measureReal_initTop P hE
      have h_eq0 : Set.range θs ⊆ {ϑ : Θ | (P ϑ).real E = 0} := by
        rintro _ ⟨n, rfl⟩
        simp [measureReal_def, hnull n]
      have h_closed : IsClosed {ϑ : Θ | (P ϑ).real E = 0} :=
        (isClosed_singleton (x := (0 : ℝ))).preimage hcont
      have h_univ : {ϑ : Θ | (P ϑ).real E = 0} = Set.univ := by
        rw [← Set.univ_subset_iff, ← hdense.closure_eq]
        exact closure_minimal h_eq0 h_closed
      have hreal : (P θ).real E = 0 := by
        have := h_univ ▸ Set.mem_univ θ
        exact this
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
      exact hreal.resolve_right (measure_ne_top (P θ) E)
    · intro E hE hP n
      exact hP (θs n)
  exact ⟨isProbabilityMeasure_weightedMixture P hc_pos hc_sum θs,
    modelEquivMeasure_weightedMixture hc_pos heq, heq⟩

/-- **Proposition 4.7, part (ii) (`prop:4.7`)**: Under the hypotheses of Proposition 4.7(i), for
any choice of densities `f n` of `P (θs n)` with respect to `Pmix := weightedMixture P c θs`, the
generated $\sigma$-algebra `mA := ⨆ n : ℕ, (inferInstance : MeasurableSpace ℝ).comap (f n)` is
countably generated and minimal sufficient for `P`. -/
theorem prop_4_7_ii {X Θ : Type*} [m₀ : MeasurableSpace X] (P : Θ → Measure[m₀] X)
    [∀ θ, IsProbabilityMeasure (P θ)] {θs : ℕ → Θ}
    (hdense : @Dense Θ (initTop P) (Set.range θs)) {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hc_sum : HasSum c 1) {f : ℕ → X → ℝ}
    (hf : ∀ n, IsDensity (P (θs n)) (weightedMixture P c θs) (f n)) :
    let mA : MeasurableSpace X := ⨆ n : ℕ, (inferInstance : MeasurableSpace ℝ).comap (f n)
    @MeasurableSpace.CountablyGenerated X mA ∧ IsMinimalSufficientSigma P mA := by
  let _ : TopologicalSpace Θ := initTop P
  let Pmix : Measure[m₀] X := weightedMixture P c θs
  have _ : IsProbabilityMeasure Pmix := isProbabilityMeasure_weightedMixture P hc_pos hc_sum θs
  obtain ⟨_, hmeq, heq⟩ := prop_4_7_i P hdense hc_pos hc_sum
  let mA : MeasurableSpace X := ⨆ n : ℕ, (inferInstance : MeasurableSpace ℝ).comap (f n)
  let m₀' : MeasurableSpace X := m₀
  have hmA_le : mA ≤ m₀ := by
    refine iSup_le fun n ↦ ?_
    exact (@measurable_iff_comap_le X ℝ m₀ _ (f n)).mp (hf n).measurable
  have hcg : @MeasurableSpace.CountablyGenerated X mA := by
    have hb : ∀ n : ℕ, ∃ C : Set (Set X), C.Countable ∧
        (inferInstance : MeasurableSpace ℝ).comap (f n) = MeasurableSpace.generateFrom C :=
      fun n ↦ (@MeasurableSpace.CountablyGenerated.comap X ℝ (inferInstance : MeasurableSpace ℝ)
        inferInstance (f n)).isCountablyGenerated
    choose C hC_count hC_gen using hb
    have h_gen_eq : MeasurableSpace.generateFrom (⋃ n : ℕ, C n) = mA := by
      have h_eq1 : mA = ⨆ n : ℕ, MeasurableSpace.generateFrom (C n) := iSup_congr fun n ↦ hC_gen n
      rw [h_eq1]
      refine le_antisymm ?_ ?_
      · exact MeasurableSpace.generateFrom_le fun s hs ↦ by
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
          exact le_iSup (fun n ↦ MeasurableSpace.generateFrom (C n)) n s
            (MeasurableSpace.measurableSet_generateFrom hn)
      · exact iSup_le fun n ↦ MeasurableSpace.generateFrom_mono (Set.subset_iUnion C n)
    exact @MeasurableSpace.CountablyGenerated.mk X mA ⟨⋃ n : ℕ, C n, Set.countable_iUnion hC_count,
      h_gen_eq.symm⟩
  have h_dens_all : ∀ θ : Θ, ∃ g : X → ℝ, Measurable[mA] g ∧ IsDensity (P θ) Pmix g := by
    intro θ
    have hP_ac : P θ ≪ Pmix := fun E hE ↦ by
      obtain ⟨N, hEN, hNm, hPN⟩ := exists_measurable_superset_of_null hE
      exact measure_mono_null hEN (hmeq.1 N hNm hPN θ)
    obtain ⟨g₀, hg₀⟩ := exists_isDensity_of_absolutelyContinuous hP_ac
    let g₁ : X → ℝ := condExp mA Pmix g₀
    have hg₁_mA : Measurable[mA] g₁ := (stronglyMeasurable_condExp (m := mA)).measurable
    have hg₁_nn_ae : 0 ≤ᵐ[Pmix] g₁ := condExp_nonneg (m := mA) (Eventually.of_forall hg₀.nonneg)
    let g : X → ℝ := fun x ↦ max 0 (g₁ x)
    have hg_mA : Measurable[mA] g := by
      let _ : MeasurableSpace X := mA
      exact measurable_const.max hg₁_mA
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ le_max_left 0 _
    have hg_ae : g =ᵐ[Pmix] g₁ := by
      filter_upwards [hg₁_nn_ae] with x hx
      exact max_eq_right hx
    have hg_int : Integrable g Pmix := integrable_condExp.congr hg_ae.symm
    refine ⟨g, hg_mA, (isDensity_iff_setIntegral (hg_mA.mono hmA_le le_rfl) hg_nn).mpr
      ⟨hg_int, fun E hE ↦ ?_⟩⟩
    have hcont_int : ∀ (φ : X → ℝ) (C : ℝ), Measurable[m₀] φ → (∀ x, |φ x| ≤ C) →
        Continuous (fun ϑ ↦ ∫ x, φ x ∂(P ϑ)) := by
      intro φ C hφ_m hφ_bdd
      rw [@continuous_iff_continuousAt Θ ℝ (initTop P) _]
      intro ϑ₀
      rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
      intro δ hδ
      have h_simple : ∃ (k : ℕ) (a : Fin k → ℝ) (A : Fin k → Set X),
          (∀ i, MeasurableSet[m₀] (A i)) ∧
          (∀ x, |φ x - ∑ i, a i * (A i).indicator (fun _ ↦ (1 : ℝ)) x| ≤ δ / 3) := by
        let N : ℕ := Nat.ceil (2 * max C 1 / (δ / 3)) + 1
        let M : ℝ := max C 1
        let step : ℝ := 2 * M / N
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
        have hstep_pos : 0 < step := div_pos (mul_pos zero_lt_two hM_pos) hN_pos
        have hstep_le : step ≤ δ / 3 := by
          dsimp [step, M, N]
          rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]
          have hceil := Nat.le_ceil (2 * max C 1 / (δ / 3))
          have h1 : 2 * max C 1 / (δ / 3) ≤ ((Nat.ceil (2 * max C 1 / (δ / 3)) + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          calc
            2 * max C 1 = (δ / 3) * (2 * max C 1 / (δ / 3)) := by field_simp
            _ ≤ (δ / 3) * ((Nat.ceil (2 * max C 1 / (δ / 3)) + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
        let A' : Fin N → Set X := fun i ↦
          {x : X | -M + (i : ℝ) * step ≤ φ x ∧
            (if i.1 + 1 < N then φ x < -M + ((i : ℝ) + 1) * step
              else φ x ≤ -M + ((i : ℝ) + 1) * step)}
        refine ⟨N, fun i ↦ -M + (i : ℝ) * step, A', fun i ↦ ?_, fun x ↦ ?_⟩
        · dsimp [A']
          rw [Set.ofPred_and]
          refine (measurableSet_le measurable_const hφ_m).inter ?_
          split_ifs
          · exact measurableSet_lt hφ_m measurable_const
          · exact measurableSet_le hφ_m measurable_const
        · have hxM : -M ≤ φ x ∧ φ x ≤ M := abs_le.mp ((hφ_bdd x).trans (le_max_left _ _))
          have hN_eq : -M + (N : ℝ) * step = M := by
            dsimp [step]
            field_simp
            ring
          have h_ex : ∃ i0 : Fin N, x ∈ A' i0 := by
            by_cases htop : φ x = M
            · refine ⟨⟨N - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩, ?_⟩
              have hN1 : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel (Nat.succ_pos _)
              have hcast :
                  ((⟨N - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ : Fin N) : ℝ) + 1 = N := by
                norm_cast
              rw [Set.mem_ofPred_eq, htop, hcast, hN_eq]
              have h_neg : ¬ (N - 1) + 1 < N := by omega
              simp only [h_neg, ↓reduceIte]
              refine ⟨?_, le_rfl⟩
              have hle_M : -M + ((N - 1 : ℕ) : ℝ) * step ≤ -M + (N : ℝ) * step := by
                gcongr
                omega
              linarith [hN_eq]
            · have hxlt : φ x < M := lt_of_le_of_ne hxM.2 htop
              let idx_nat := Int.toNat (Int.floor ((φ x + M) / step))
              have h_fl_nn : 0 ≤ Int.floor ((φ x + M) / step) :=
                Int.floor_nonneg.mpr (div_nonneg (by linarith) hstep_pos.le)
              have h_fl_cast : (idx_nat : ℝ) = (Int.floor ((φ x + M) / step) : ℝ) := by
                dsimp [idx_nat]
                exact_mod_cast Int.toNat_of_nonneg h_fl_nn
              have h_fl_lt : (idx_nat : ℝ) < N := by
                rw [h_fl_cast]
                have h1 : (Int.floor ((φ x + M) / step) : ℝ) ≤ (φ x + M) / step := Int.floor_le _
                have h2 : (φ x + M) / step < N := by
                  rw [div_lt_iff₀ hstep_pos]
                  linarith [hN_eq]
                exact h1.trans_lt h2
              have h_idx_lt : idx_nat < N := by exact_mod_cast h_fl_lt
              refine ⟨⟨idx_nat, h_idx_lt⟩, ?_⟩
              rw [Set.mem_ofPred_eq]
              refine ⟨?_, ?_⟩
              · have h1 : (idx_nat : ℝ) ≤ (φ x + M) / step := by
                  rw [h_fl_cast]; exact Int.floor_le _
                have h2 := (le_div_iff₀ hstep_pos).mp h1
                change -M + (idx_nat : ℝ) * step ≤ φ x
                linarith
              · split_ifs
                · have h1 : (φ x + M) / step < (idx_nat : ℝ) + 1 := by
                    rw [h_fl_cast]; exact Int.lt_floor_add_one _
                  have h2 := (div_lt_iff₀ hstep_pos).mp h1
                  change φ x < -M + ((idx_nat : ℝ) + 1) * step
                  linarith
                · have h1 : (φ x + M) / step < (idx_nat : ℝ) + 1 := by
                    rw [h_fl_cast]; exact Int.lt_floor_add_one _
                  have h2 := (div_lt_iff₀ hstep_pos).mp h1
                  change φ x ≤ -M + ((idx_nat : ℝ) + 1) * step
                  linarith
          obtain ⟨i0, hi0⟩ := h_ex
          have h_disj : ∀ i : Fin N, i ≠ i0 → x ∉ A' i := by
            intro i hne hi
            rw [Set.mem_ofPred_eq] at hi0 hi
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · have hi_lt : i.1 + 1 < N := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) i0.2
              simp only [hi_lt, ↓reduceIte] at hi
              have hle_cast : ((i : ℝ) + 1) ≤ (i0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              have hmul : ((i : ℝ) + 1) * step ≤ (i0 : ℝ) * step :=
                mul_le_mul_of_nonneg_right hle_cast hstep_pos.le
              linarith [hi.2, hi0.1]
            · have hi0_lt : i0.1 + 1 < N := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) i.2
              simp only [hi0_lt, ↓reduceIte] at hi0
              have hle_cast : ((i0 : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              have hmul : ((i0 : ℝ) + 1) * step ≤ (i : ℝ) * step :=
                mul_le_mul_of_nonneg_right hle_cast hstep_pos.le
              linarith [hi0.2, hi.1]
          have hsum_eq : (∑ i : Fin N, (-M + (i : ℝ) * step) *
              (A' i).indicator (fun _ ↦ (1 : ℝ)) x) = -M + (i0 : ℝ) * step := by
            rw [Finset.sum_eq_single i0]
            · simp [hi0]
            · intro i _ hne
              simp [h_disj i hne]
            · intro h_abs; exact absurd (Finset.mem_univ i0) h_abs
          rw [hsum_eq]
          rw [Set.mem_ofPred_eq] at hi0
          have hlow : -M + (i0 : ℝ) * step ≤ φ x := hi0.1
          have hhigh : φ x ≤ -M + ((i0 : ℝ) + 1) * step := by
            split_ifs at hi0 <;> linarith [hi0.2]
          rw [abs_le]
          constructor <;> linarith [hstep_le]
      obtain ⟨k, a, A, hA_m, h_approx⟩ := h_simple
      let ψ : X → ℝ := fun x ↦ ∑ i : Fin k, a i * (A i).indicator (fun _ ↦ (1 : ℝ)) x
      have hψ_m : Measurable[m₀] ψ :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (measurable_const.indicator (hA_m i))
      have h_sum_int : ∀ (ϑ' : Θ) (s : Finset (Fin k)),
          Integrable (fun x ↦ ∑ i ∈ s, a i * (A i).indicator (fun _ ↦ (1 : ℝ)) x) (P ϑ') := by
        intro ϑ' s
        refine Finset.induction_on s (integrable_zero X ℝ (P ϑ')) ?_
        intro i t hi ih
        simp_rw [Finset.sum_insert hi]
        exact (((integrable_const (1 : ℝ)).indicator (hA_m i)).const_mul (a i)).add ih
      have hψ_int : ∀ ϑ', Integrable ψ (P ϑ') := fun ϑ' ↦ h_sum_int ϑ' Finset.univ
      have hψ_cont : Continuous (fun ϑ ↦ ∫ x, ψ x ∂(P ϑ)) := by
        have h_eq : (fun ϑ ↦ ∫ x, ψ x ∂(P ϑ)) =
            fun ϑ ↦ ∑ i : Fin k, a i * (P ϑ).real (A i) := by
          ext ϑ
          dsimp [ψ]
          refine Finset.induction_on (Finset.univ : Finset (Fin k)) (by simp) ?_
          intro i s hi ih
          simp_rw [Finset.sum_insert hi]
          rw [integral_add (((integrable_const (1 : ℝ)).indicator (hA_m i)).const_mul (a i))
              (h_sum_int ϑ s),
            ih, integral_const_mul, integral_indicator (hA_m i), setIntegral_const,
            smul_eq_mul, mul_one]
        rw [h_eq]
        refine Finset.induction_on (Finset.univ : Finset (Fin k)) ?_ ?_
        · simp [continuous_const]
        · intro i s hi ih
          simp_rw [Finset.sum_insert hi]
          exact (continuous_const.mul (continuous_measureReal_initTop P (hA_m i))).add ih
      have h_mem : {ϑ | ∫ x, ψ x ∂(P ϑ) ∈ Metric.ball (∫ x, ψ x ∂(P ϑ₀)) (δ / 3)} ∈
          @nhds Θ (initTop P) ϑ₀ :=
        Metric.nhds_basis_ball.tendsto_right_iff.mp (hψ_cont.tendsto ϑ₀) (δ / 3) (by positivity)
      obtain ⟨U, hU_sub, hU_open, hθ₀U⟩ := (@mem_nhds_iff Θ (initTop P) _ _).mp h_mem
      rw [Filter.Eventually, @mem_nhds_iff Θ (initTop P) _ _]
      refine ⟨U, fun ϑ hϑU ↦ ?_, hU_open, hθ₀U⟩
      have hφ_int : ∀ ϑ', Integrable φ (P ϑ') := fun ϑ' ↦
        Integrable.of_bound hφ_m.aestronglyMeasurable C (Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using hφ_bdd x)
      have h1 : |∫ x, φ x ∂(P ϑ) - ∫ x, ψ x ∂(P ϑ)| ≤ δ / 3 := by
        rw [← integral_sub (hφ_int ϑ) (hψ_int ϑ)]
        calc
          |∫ x, (φ x - ψ x) ∂(P ϑ)| ≤ ∫ x, |φ x - ψ x| ∂(P ϑ) := abs_integral_le_integral_abs
          _ ≤ ∫ _, (δ / 3 : ℝ) ∂(P ϑ) := integral_mono (hφ_int ϑ |>.sub (hψ_int ϑ)).abs
              (integrable_const _) h_approx
          _ = δ / 3 := by simp
      have h2 : |∫ x, φ x ∂(P ϑ₀) - ∫ x, ψ x ∂(P ϑ₀)| ≤ δ / 3 := by
        rw [← integral_sub (hφ_int ϑ₀) (hψ_int ϑ₀)]
        calc
          |∫ x, (φ x - ψ x) ∂(P ϑ₀)| ≤ ∫ x, |φ x - ψ x| ∂(P ϑ₀) := abs_integral_le_integral_abs
          _ ≤ ∫ _, (δ / 3 : ℝ) ∂(P ϑ₀) := integral_mono (hφ_int ϑ₀ |>.sub (hψ_int ϑ₀)).abs
              (integrable_const _) h_approx
          _ = δ / 3 := by simp
      have h3 : dist (∫ x, ψ x ∂(P ϑ)) (∫ x, ψ x ∂(P ϑ₀)) < δ / 3 := Metric.mem_ball.mp (hU_sub hϑU)
      rw [Real.dist_eq] at h3
      rw [Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq]
      calc
        |∫ x, φ x ∂(P ϑ) - ∫ x, φ x ∂(P ϑ₀)|
          = |(∫ x, φ x ∂(P ϑ) - ∫ x, ψ x ∂(P ϑ)) +
              (∫ x, ψ x ∂(P ϑ) - ∫ x, ψ x ∂(P ϑ₀)) +
              (∫ x, ψ x ∂(P ϑ₀) - ∫ x, φ x ∂(P ϑ₀))| := by ring_nf
        _ ≤ |∫ x, φ x ∂(P ϑ) - ∫ x, ψ x ∂(P ϑ)| +
              |∫ x, ψ x ∂(P ϑ) - ∫ x, ψ x ∂(P ϑ₀)| +
              |∫ x, ψ x ∂(P ϑ₀) - ∫ x, φ x ∂(P ϑ₀)| := by
            linarith [abs_add_le (∫ x, φ x ∂(P ϑ) - ∫ x, ψ x ∂(P ϑ) +
              (∫ x, ψ x ∂(P ϑ) - ∫ x, ψ x ∂(P ϑ₀)))
              (∫ x, ψ x ∂(P ϑ₀) - ∫ x, φ x ∂(P ϑ₀)),
              abs_add_le (∫ x, φ x ∂(P ϑ) - ∫ x, ψ x ∂(P ϑ))
              (∫ x, ψ x ∂(P ϑ) - ∫ x, ψ x ∂(P ϑ₀))]
        _ = |∫ x, φ x ∂(P ϑ) - ∫ x, ψ x ∂(P ϑ)| +
              |∫ x, ψ x ∂(P ϑ) - ∫ x, ψ x ∂(P ϑ₀)| +
              |∫ x, φ x ∂(P ϑ₀) - ∫ x, ψ x ∂(P ϑ₀)| := by rw [abs_sub_comm (∫ x, ψ x ∂(P ϑ₀))]
        _ < δ / 3 + δ / 3 + δ / 3 := by linarith
        _ = δ := by ring
    let hE1 : X → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
    have hhE1_m0 : Measurable[m₀] hE1 := measurable_const.indicator hE
    have hhE1_int : Integrable hE1 Pmix := (integrable_const (1 : ℝ)).indicator hE
    let κ : X → ℝ := fun x ↦ max 0 (min 1 ((condExp mA Pmix hE1) x))
    have hκ_mA : Measurable[mA] κ := by
      let _ : MeasurableSpace X := mA
      exact measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
    have hκ_m0 : Measurable[m₀] κ := hκ_mA.mono hmA_le le_rfl
    have hκ_bdd : ∀ x, |κ x| ≤ 1 := fun x ↦ by
      rw [abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (min_le_left 1 _)
    have hκ_ae_ce : κ =ᵐ[Pmix] (condExp mA Pmix hE1) := by
      have h0 : 0 ≤ᵐ[Pmix] (condExp mA Pmix hE1) :=
        condExp_nonneg (m := mA) (Eventually.of_forall fun x ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      have hc1 : (condExp mA Pmix (fun _ : X ↦ (1 : ℝ))) =
          fun _ ↦ (1 : ℝ) :=
        condExp_const hmA_le (1 : ℝ)
      have h1' : (condExp mA Pmix hE1) ≤ᵐ[Pmix] (fun _ ↦ (1 : ℝ)) := by
        have hmono := condExp_mono (m := mA) hhE1_int (integrable_const (1 : ℝ))
          (Eventually.of_forall fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
        filter_upwards [hmono] with x hx
        exact hx.trans_eq (congr_fun hc1 x)
      filter_upwards [h0, h1'] with x hx0 hx1
      have hx0' : 0 ≤ (condExp mA Pmix hE1) x := hx0
      have hx1' : (condExp mA Pmix hE1) x ≤ 1 := hx1
      simp [κ, min_eq_right hx1', max_eq_right hx0']
    have h_ce_eval : ∫ x in E, g x ∂Pmix =
        ∫ x, g₀ x * ((condExp mA Pmix hE1) x) ∂Pmix := by
      have h1 : ∫ x in E, g x ∂Pmix = ∫ x, g₁ x * hE1 x ∂Pmix := by
        rw [← integral_indicator hE]
        refine integral_congr_ae ?_
        filter_upwards [hg_ae] with x hx
        by_cases hxE : x ∈ E <;> simp [hE1, hxE, hx]
      have hg₁_h_int : Integrable (g₁ * hE1) Pmix := by
        rw [mul_comm]
        refine integrable_condExp.bdd_mul hhE1_m0.aestronglyMeasurable (c := 1) ?_
        refine Eventually.of_forall fun x ↦ ?_
        dsimp [hE1]; by_cases hx : x ∈ E <;> simp [hx]
      have hce_h_bdd : ∀ᵐ x ∂Pmix, ‖(condExp mA Pmix hE1) x‖ ≤ 1 := by
        have h0 : 0 ≤ᵐ[Pmix] (condExp mA Pmix hE1) :=
          condExp_nonneg (m := mA) (Eventually.of_forall fun x ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        have hc1 : (condExp mA Pmix (fun _ : X ↦ (1 : ℝ))) =
            fun _ ↦ (1 : ℝ) :=
          condExp_const hmA_le (1 : ℝ)
        have h1' : (condExp mA Pmix hE1) ≤ᵐ[Pmix] (fun _ ↦ (1 : ℝ)) := by
          have hmono := condExp_mono (m := mA) hhE1_int (integrable_const (1 : ℝ))
            (Eventually.of_forall fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
          filter_upwards [hmono] with x hx
          exact hx.trans_eq (congr_fun hc1 x)
        filter_upwards [h0, h1'] with x hx0 hx1
        rwa [Real.norm_eq_abs, abs_of_nonneg hx0]
      have hg₀_ce_int : Integrable (g₀ * condExp mA Pmix hE1) Pmix := by
        rw [mul_comm]
        exact hg₀.integrable.bdd_mul
          ((stronglyMeasurable_condExp (m := mA)).mono hmA_le).aestronglyMeasurable hce_h_bdd
      have hp1 : (condExp mA Pmix
          (g₀ * condExp mA Pmix hE1)) =ᵐ[Pmix]
          g₁ * condExp mA Pmix hE1 :=
        condExp_mul_of_stronglyMeasurable_right (stronglyMeasurable_condExp (m := mA)) hg₀_ce_int
          hg₀.integrable
      have hp2 : (condExp mA Pmix (g₁ * hE1)) =ᵐ[Pmix]
          g₁ * condExp mA Pmix hE1 :=
        condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_condExp (m := mA)) hg₁_h_int
          hhE1_int
      calc
        ∫ x in E, g x ∂Pmix = ∫ x, g₁ x * hE1 x ∂Pmix := h1
        _ = ∫ x, (condExp mA Pmix (g₁ * hE1)) x ∂Pmix :=
            (integral_condExp hmA_le).symm
        _ = ∫ x, g₁ x * (condExp mA Pmix hE1) x ∂Pmix :=
            integral_congr_ae hp2
        _ = ∫ x, (condExp mA Pmix
              (g₀ * condExp mA Pmix hE1)) x ∂Pmix :=
            (integral_congr_ae hp1).symm
        _ = ∫ x, g₀ x * (condExp mA Pmix hE1) x ∂Pmix :=
            integral_condExp hmA_le
    have h_vanish_range : ∀ n : ℕ, (P (θs n)).real E = ∫ x, κ x ∂(P (θs n)) := by
      intro n
      have h_ce : ∫ x, κ x ∂(P (θs n)) = ∫ x, (f n x) * κ x ∂Pmix := by
        rw [(hf n).withDensity_eq,
          integral_withDensity_eq_integral_toReal_smul (hf n).measurable.ennreal_ofReal
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) κ]
        refine integral_congr_ae ?_
        filter_upwards with x
        simp [ENNReal.toReal_ofReal ((hf n).nonneg x), smul_eq_mul]
      have hf_mA : Measurable[mA] (f n) :=
        (@measurable_iff_comap_le X ℝ mA _ (f n)).mpr
          (le_iSup (fun k ↦ (inferInstance : MeasurableSpace ℝ).comap (f k)) n)
      have hfn_int : Integrable (f n) Pmix := (hf n).integrable
      have hfn_h_int : Integrable (f n * hE1) Pmix := by
        rw [mul_comm]
        refine hfn_int.bdd_mul hhE1_m0.aestronglyMeasurable (c := 1) ?_
        exact Eventually.of_forall fun x ↦ by dsimp [hE1]; by_cases hx : x ∈ E <;> simp [hx]
      have hp_h : (condExp mA Pmix (f n * hE1)) =ᵐ[Pmix]
          f n * condExp mA Pmix hE1 :=
        condExp_mul_of_stronglyMeasurable_left hf_mA.stronglyMeasurable hfn_h_int hhE1_int
      have h_eval_lhs : (P (θs n)).real E = ∫ x, (f n * hE1) x ∂Pmix := by
        rw [(hf n).measureReal_eq_setIntegral hE, ← integral_indicator hE]
        refine integral_congr_ae ?_
        filter_upwards with x
        dsimp only [Pi.mul_apply]
        by_cases hx : x ∈ E <;> simp [hE1, hx]
      rw [h_eval_lhs, h_ce, ← integral_condExp hmA_le (μ := Pmix) (f := f n * hE1),
        integral_congr_ae hp_h]
      refine integral_congr_ae ?_
      filter_upwards [hκ_ae_ce] with x hx
      simp [hx]
    have h_cont_diff : Continuous (fun ϑ ↦ (P ϑ).real E - ∫ x, κ x ∂(P ϑ)) :=
      (continuous_measureReal_initTop P hE).sub (hcont_int κ 1 hκ_m0 hκ_bdd)
    have h_eq0 : Set.range θs ⊆ {ϑ : Θ | (P ϑ).real E - ∫ x, κ x ∂(P ϑ) = 0} := by
      rintro _ ⟨n, rfl⟩
      simp [h_vanish_range n]
    have h_closed : IsClosed {ϑ : Θ | (P ϑ).real E - ∫ x, κ x ∂(P ϑ) = 0} :=
      (isClosed_singleton (x := (0 : ℝ))).preimage h_cont_diff
    have h_univ : {ϑ : Θ | (P ϑ).real E - ∫ x, κ x ∂(P ϑ) = 0} = Set.univ := by
      rw [← Set.univ_subset_iff, ← hdense.closure_eq]
      exact closure_minimal h_eq0 h_closed
    have h_theta : (P θ).real E = ∫ x, κ x ∂(P θ) := by
      have hmem : θ ∈ {ϑ : Θ | (P ϑ).real E - ∫ x, κ x ∂(P ϑ) = 0} :=
        h_univ.symm ▸ Set.mem_univ θ
      linarith [show (P θ).real E - ∫ x, κ x ∂(P θ) = 0 from hmem]
    have h_ce_g0 : ∫ x, κ x ∂(P θ) =
        ∫ x, g₀ x * ((condExp mA Pmix hE1) x) ∂Pmix := by
      rw [hg₀.withDensity_eq,
        integral_withDensity_eq_integral_toReal_smul hg₀.measurable.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) κ]
      refine integral_congr_ae ?_
      filter_upwards [hκ_ae_ce] with x hx
      simp [ENNReal.toReal_ofReal (hg₀.nonneg x), smul_eq_mul, hx]
    rw [h_theta, h_ce_g0, ← h_ce_eval]
  have hmA_suff : IsSufficientSigma P mA :=
    isSufficientSigma_of_exists_isDensity mA P hmA_le h_dens_all
  refine ⟨hcg, hmA_suff, fun m' hm' ↦ ?_⟩
  let m₀'' : MeasurableSpace X := m₀
  have hm'n : ∀ n : ℕ, ∃ g : X → ℝ, Measurable[m'] g ∧ IsDensity (P (θs n)) Pmix g :=
    fun n ↦ (isSufficientSigma_iff_exists_isDensity m' P hc_pos hc_sum heq hm'.1).mp hm' (θs n)
  choose g hg_m' hg_dens using hm'n
  refine iSup_le fun n ↦ ?_
  rw [← @measurable_iff_comap_le X ℝ (nullAugment P m') _ (f n)]
  refine (prop_4_1_iff P hm'.1 (hf n).measurable).mpr ⟨g n, hg_m' n, fun θ ↦ ?_⟩
  have hae_Pmix : f n =ᵐ[Pmix] g n := (hf n).ae_eq (hg_dens n)
  have h0_Pmix : Pmix {x : X | f n x ≠ g n x} = 0 := by
    rwa [EventuallyEq, ae_iff] at hae_Pmix
  have hmeas_ne : MeasurableSet[m₀] {x : X | f n x ≠ g n x} :=
    (((hf n).measurable.prodMk ((hg_m' n).mono hm'.1 le_rfl)) measurableSet_diagonal).compl
  rw [EventuallyEq, ae_iff]
  exact hmeq.1 _ hmeas_ne h0_Pmix θ

/-- **Proposition 4.7 (`prop:4.7`)**: Combined statement of parts (i) and (ii). -/
theorem prop_4_7 {X Θ : Type*} [m₀ : MeasurableSpace X] (P : Θ → Measure[m₀] X)
    [∀ θ, IsProbabilityMeasure (P θ)] {θs : ℕ → Θ}
    (hdense : @Dense Θ (initTop P) (Set.range θs)) {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hc_sum : HasSum c 1) {f : ℕ → X → ℝ}
    (hf : ∀ n, IsDensity (P (θs n)) (weightedMixture P c θs) (f n)) :
    let Pmix := weightedMixture P c θs
    let mA : MeasurableSpace X := ⨆ n : ℕ, (inferInstance : MeasurableSpace ℝ).comap (f n)
    IsProbabilityMeasure Pmix ∧ @ModelEquivMeasure X Θ m₀ P Pmix ∧
      @MeasurableSpace.CountablyGenerated X mA ∧ @IsMinimalSufficientSigma X Θ m₀ P mA := by
  exact ⟨(@prop_4_7_i X Θ m₀ P _ _ hdense _ hc_pos hc_sum).1,
    (@prop_4_7_i X Θ m₀ P _ _ hdense _ hc_pos hc_sum).2.1,
    @prop_4_7_ii X Θ m₀ P _ _ hdense _ hc_pos hc_sum _ hf⟩

/-- **Proposition 4.8 (`prop:4.8`)**: Let `(X, mX)` be an analytic Borel space, `(Y, mY)` a
separable measurable space, and `(Z, mZ)` a measurable space, with `f : X → Y` and `g : X → Z`
measurable. If `∀ x y, f x = f y → g x = g y`, then `mZ.comap g ≤ mY.comap f`. -/
theorem prop_4_8 {X Y Z : Type*} [mX : MeasurableSpace X] [AnalyticBorelSpace X]
    [mY : MeasurableSpace Y] [SeparableMeasurableSpace Y] [mZ : MeasurableSpace Z]
    {f : X → Y} {g : X → Z} (hf : Measurable f) (hg : Measurable g)
    (hfib : ∀ x y : X, f x = f y → g x = g y) :
    mZ.comap g ≤ mY.comap f := by
  obtain ⟨W, mW, hSBW, φ, hφ_meas, hφ_surj⟩ :=
    AnalyticBorelSpace.exists_surjective_standardBorel (X := X)
  let _ : MeasurableSpace W := mW
  obtain ⟨α, hα_inj, hα_eq⟩ := exists_injective_comap_borel_real Y
  have hα_meas : Measurable α := by rw [hα_eq]; exact comap_measurable α
  intro E hE
  obtain ⟨F, hF_meas, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  have h_disj_img : Disjoint (f '' (g ⁻¹' F)) (f '' (g ⁻¹' F)ᶜ) := by
    rw [Set.disjoint_iff]
    rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx_eq⟩⟩
    exact hx₂ (by simpa [hfib x₁ x₂ hx_eq.symm] using hx₁)
  have h_disj_real : Disjoint ((α ∘ f ∘ φ) '' (φ ⁻¹' (g ⁻¹' F)))
      ((α ∘ f ∘ φ) '' (φ ⁻¹' (g ⁻¹' F)ᶜ)) := by
    rw [Set.disjoint_iff]
    rintro r ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hw_eq⟩⟩
    have hfeq : f (φ w₁) = f (φ w₂) := hα_inj hw_eq.symm
    exact h_disj_img.le_bot ⟨⟨φ w₁, hw₁, rfl⟩, ⟨φ w₂, hw₂, hfeq.symm⟩⟩
  have hA1 : AnalyticSet ((α ∘ f ∘ φ) '' (φ ⁻¹' (g ⁻¹' F))) :=
    (hφ_meas (hg hF_meas)).analyticSet_image ((hα_meas.comp hf).comp hφ_meas)
  have hA2 : AnalyticSet ((α ∘ f ∘ φ) '' (φ ⁻¹' (g ⁻¹' F)ᶜ)) :=
    (hφ_meas (hg hF_meas).compl).analyticSet_image ((hα_meas.comp hf).comp hφ_meas)
  obtain ⟨C, hAC, hBC, hC_meas⟩ := hA1.measurablySeparable hA2 h_disj_real
  refine MeasurableSpace.measurableSet_comap.mpr ⟨α ⁻¹' C, ?_, ?_⟩
  · rw [hα_eq]
    exact MeasurableSpace.measurableSet_comap.mpr ⟨C, Real.borelSpace.measurable_eq ▸ hC_meas, rfl⟩
  · ext x
    obtain ⟨w, rfl⟩ := hφ_surj x
    simp only [mem_preimage]
    constructor
    · intro hCx
      by_contra hxF
      have h_mem : (α ∘ f ∘ φ) w ∈ (α ∘ f ∘ φ) '' (φ ⁻¹' (g ⁻¹' F)ᶜ) := ⟨w, hxF, rfl⟩
      exact hBC.le_bot ⟨h_mem, hCx⟩
    · intro hxF
      exact hAC ⟨w, hxF, rfl⟩

/-- **Proposition 4.9 (`prop:4.9`)**: Four-way equivalence for measurable maps `f : X → Y` and
`g : X → Z` from an analytic Borel space `X` to a separable `Y` and nonempty standard Borel `Z`. -/
theorem prop_4_9 {X Y Z : Type*} [MeasurableSpace X] [AnalyticBorelSpace X]
    [mY : MeasurableSpace Y] [SeparableMeasurableSpace Y]
    [mZ : MeasurableSpace Z] [Nonempty Z] [StandardBorelSpace Z]
    {f : X → Y} {g : X → Z} (hf : Measurable f) (hg : Measurable g) :
    List.TFAE [mZ.comap g ≤ mY.comap f,
      ∃ h : Y → Z, Measurable h ∧ g = h ∘ f,
      ∃ h : Y → Z, g = h ∘ f,
      ∀ x y : X, f x = f y → g x = g y] := by
  tfae_have 1 → 2 := fun hle ↦ doob_lemma.mp hle
  tfae_have 2 → 3 := fun ⟨h, _, heq⟩ ↦ ⟨h, heq⟩
  tfae_have 3 → 4 := by
    rintro ⟨h, rfl⟩ x y hxy
    simp [hxy]
  tfae_have 4 → 1 := prop_4_8 hf hg
  tfae_finish

/-- **Lemma (`lemma_doob`)**: Let `(X, mX, μ)` be a probability space with `X` analytic Borel,
`(Y, mY)` a measurable space (automatically separable under `hα_inj` and `hα_eq`), `f : X → Y`
measurable, and `α : Y → ℝ` injective with `mY = (borel ℝ).comap α`. Then there exists a measurable
`β : ℝ → Y` such that `β ∘ α ∘ f =ᵐ[μ] f`. -/
theorem lemma_doob {X Y : Type*} [mX : MeasurableSpace X] [AnalyticBorelSpace X]
    [mY : MeasurableSpace Y] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) {α : Y → ℝ}
    (hα_inj : Function.Injective α) (hα_eq : mY = (borel ℝ).comap α) :
    ∃ β : ℝ → Y, Measurable β ∧ (β ∘ α ∘ f) =ᵐ[μ] f := by
  rcases isEmpty_or_nonempty Y with hY_empty | hY_ne
  · exfalso
    rcases isEmpty_or_nonempty X with hX_empty | hX_ne
    · have huniv : μ Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set X)]
      have h1 : (1 : ℝ≥0∞) = 0 := by rw [← measure_univ (μ := μ), huniv]
      exact one_ne_zero h1
    · obtain ⟨x₀⟩ := hX_ne
      exact isEmptyElim (f x₀)
  · obtain ⟨y₀⟩ := hY_ne
    have _ : Nonempty Y := ⟨y₀⟩
    obtain ⟨W, mW, hSBW, φ, hφ_meas, hφ_surj⟩ :=
      AnalyticBorelSpace.exists_surjective_standardBorel (X := X)
    let _ : MeasurableSpace W := mW
    have hα_meas : Measurable α := by rw [hα_eq]; exact comap_measurable α
    have hR_ana : AnalyticSet (Set.range (α ∘ f ∘ φ)) := by
      rw [← Set.image_univ]
      exact MeasurableSet.univ.analyticSet_image ((hα_meas.comp hf).comp hφ_meas)
    have hR_img : Set.range (α ∘ f ∘ φ) = Set.range (α ∘ f) := by
      ext r
      simp only [Set.mem_range, Function.comp_apply]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨φ w, hw⟩, fun ⟨x, hx⟩ ↦ let ⟨w, hw⟩ := hφ_surj x; ⟨w, hw.symm ▸ hx⟩⟩
    let ν := μ.map (α ∘ f)
    have hν_prob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (hα_meas.comp hf).aemeasurable).mpr inferInstance
    have hR_nm : NullMeasurableSet (Set.range (α ∘ f)) ν := by
      rw [← hR_img]
      exact hR_ana.nullMeasurableSet ν
    obtain ⟨B, hB_sub, hB_meas, hB_ae⟩ := hR_nm.exists_measurable_subset_ae_eq
    have hB_eq1 : ν B = 1 := by
      rw [measure_congr hB_ae]
      have h_le : ν Set.univ ≤ ν (Set.range (α ∘ f)) := by
        rw [← Set.image_univ]
        calc
          ν Set.univ = μ Set.univ := by rw [measure_univ, measure_univ]
          _ ≤ μ.map (α ∘ f) ((α ∘ f) '' Set.univ) :=
              Measure.le_map_apply_image (hα_meas.comp hf).aemeasurable Set.univ
      have huniv : ν Set.univ = 1 := measure_univ
      exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq huniv) (huniv.symm ▸ h_le)
    have hBc_null : ν Bᶜ = 0 := by
      have huniv : ν Set.univ = 1 := measure_univ
      rw [MeasureTheory.measure_compl hB_meas (measure_ne_top ν B), huniv, hB_eq1, tsub_self]
    classical
    let β : ℝ → Y := fun r ↦ if r ∈ B then Function.invFun α r else y₀
    have hβ_meas : Measurable β := by
      intro E hE
      have hE' : MeasurableSet E := hE
      rw [hα_eq, MeasurableSpace.measurableSet_comap] at hE'
      obtain ⟨A, hA_borel, hA_eq⟩ := hE'
      have hA_real : MeasurableSet A := Real.borelSpace.measurable_eq ▸ hA_borel
      have hpre : β ⁻¹' E = (A ∩ B) ∪ (if y₀ ∈ E then Bᶜ else ∅) := by
        ext r
        simp only [mem_preimage, mem_union, mem_inter_iff]
        by_cases hrB : r ∈ B
        · have hr_ran : r ∈ Set.range α := by
            obtain ⟨x, hx⟩ := hB_sub hrB
            exact ⟨f x, hx⟩
          obtain ⟨y, hy⟩ := hr_ran
          have hinv : Function.invFun α r = y := by
            rw [← hy]
            exact Function.leftInverse_invFun hα_inj y
          have hβr : β r = y := by simp [β, hrB, hinv]
          have hyE : y ∈ E ↔ r ∈ A := by
            rw [← hy, ← hA_eq]
            rfl
          split_ifs <;> simp [hβr, hrB, hyE]
        · have hβr : β r = y₀ := by simp [β, hrB]
          split_ifs with hy0 <;> simp [hβr, hrB, hy0]
      rw [hpre]
      refine (hA_real.inter hB_meas).union ?_
      split_ifs
      · exact hB_meas.compl
      · exact MeasurableSet.empty
    refine ⟨β, hβ_meas, ?_⟩
    have hpre_null : μ ((α ∘ f) ⁻¹' Bᶜ) = 0 := by
      rwa [← Measure.map_apply (hα_meas.comp hf) hB_meas.compl]
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hpre_null
    by_contra h_not
    simp only [mem_preimage, mem_compl_iff, not_not, Function.comp_apply] at h_not
    have hβfx : β (α (f x)) = f x := by
      dsimp [β]
      rw [ite_eq_left h_not, Function.leftInverse_invFun hα_inj (f x)]
    exact hx hβfx

/-- **Corollary (`cor_doob`)**: Let `(X, mX, μ)` be a probability space with `X` analytic Borel,
`Y` and `Z` separable measurable spaces, and `f : X → Y`, `g : X → Z` measurable. If
`∀ x y, f x = f y → g x = g y`, then there exists a measurable `h : Y → Z` such that
`g =ᵐ[μ] h ∘ f`. -/
theorem cor_doob {X Y Z : Type*} [MeasurableSpace X] [AnalyticBorelSpace X]
    [mY : MeasurableSpace Y] [SeparableMeasurableSpace Y]
    [mZ : MeasurableSpace Z] [SeparableMeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y} {g : X → Z}
    (hf : Measurable f) (hg : Measurable g) (hfib : ∀ x y : X, f x = f y → g x = g y) :
    ∃ h : Y → Z, Measurable h ∧ g =ᵐ[μ] (h ∘ f) := by
  obtain ⟨α, hα_inj, hα_eq⟩ := exists_injective_comap_borel_real Z
  have hα_meas : Measurable α := by rw [hα_eq]; exact comap_measurable α
  have hle : (inferInstance : MeasurableSpace ℝ).comap (α ∘ g) ≤ mY.comap f :=
    prop_4_8 hf (hα_meas.comp hg) (fun x y hxy ↦ by simp [hfib x y hxy])
  obtain ⟨h', hh'_meas, hh'_eq⟩ := doob_lemma.mp hle
  obtain ⟨β, hβ_meas, hβ_ae⟩ := lemma_doob μ hg hα_inj hα_eq
  refine ⟨β ∘ h', hβ_meas.comp hh'_meas, ?_⟩
  filter_upwards [hβ_ae] with x hx
  have h1 : (α ∘ g) x = (h' ∘ f) x := congr_fun hh'_eq x
  simp only [Function.comp_apply] at h1 hx ⊢
  rw [← h1]
  exact hx.symm

end Prop45To49

end Papers.arxiv_2603_10288
