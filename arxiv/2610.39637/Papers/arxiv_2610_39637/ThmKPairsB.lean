module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.ThmKPairsA

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Generic Pairs for Relative Products

This module completes the proof of Lemma `\label{K:lem:pairs}`
(`sections/thmK.tex`, lines 683–763) of Shisheng Li and Yong Su,
*Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`), proved
unconditionally under standard Lean axioms:

1. `tendsto_pair_l2` (`\eqref{K:eq:L2conv}`): for `f ∈ C(Y, ℂ)` and bounded Borel `g : Y → ℂ`,
   `𝔼_{γ ∈ Φ_N} f(γ +ᵥ y₀) g(γ +ᵥ y)` converges in `L²(μ)` to
   `∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y₀)`.
2. `exists_subseq_ae_tendsto_zero`: diagonal extraction of a common subsequence along which
   countably many `L²(μ)`-null sequences converge to `0` almost everywhere.
3. `isFolnerGeneric_of_dense_prod`: Stone–Weierstrass extension of generic-point convergence from
   product observables `f ⊗ g` with `f, g ∈ D` (`D` dense in `C(Y, ℝ)`) to all of `C(Y × Y, ℝ)`.
4. `lem_pairs` and `lem_pairs_ae`: unconditional Generic-Pairs Lemma producing a subsequence
   `Φ ∘ φ` and a Borel set `Y₀ ⊆ Y` with `μ Y₀ = 1` such that
   `IsFolnerGeneric (relativeProduct μ π (π y - π y₀)) (Φ ∘ φ) (y₀, y)` for every `y ∈ Y₀`.

## Main declarations

* `Papers.arxiv_2610_39637.tendsto_pair_l2`
* `Papers.arxiv_2610_39637.exists_subseq_ae_tendsto_zero`
* `Papers.arxiv_2610_39637.isFolnerGeneric_of_dense_prod`
* `Papers.arxiv_2610_39637.lem_pairs`, `Papers.arxiv_2610_39637.lem_pairs_ae`

## Source correspondence

* `sections/thmK.tex`:
  * Equation `\eqref{K:eq:L2conv}` (lines 696–755): `tendsto_pair_l2`.
  * Diagonal subsequence & Stone–Weierstrass step (lines 756–763):
    `exists_subseq_ae_tendsto_zero`, `isFolnerGeneric_of_dense_prod`.
  * Lemma `\label{K:lem:pairs}` (lines 683–693): `lem_pairs`, `lem_pairs_ae`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Equation `\eqref{K:eq:L2conv}`: `L²(μ)` convergence of pair averages -/

section PairL2

/-- Equation `\eqref{K:eq:L2conv}` in the proof of Lemma `\label{K:lem:pairs}`: for continuous
`f : C(Y, ℂ)` and bounded Borel `g : Y → ℂ`, `𝔼_{γ ∈ Φ_N} f(γ +ᵥ y₀) g(γ +ᵥ y)` converges in
`L²(μ)` to `∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y₀)`. -/
theorem tendsto_pair_l2 {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    {α : Γ →+ CountableTorus} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [AddAction Γ Y] [ContinuousConstVAdd Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {π : Y → AbelianKroneckerGroup α} (hπc : Continuous π)
    (hπe : ∀ (γ : Γ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ)
    (hπ : IsAbelianKroneckerMap μ α π) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    {y0 : Y} (hy0 : IsFolnerGeneric μ Φ y0) (f : C(Y, ℂ)) {g : Y → ℂ}
    (hg : IsBoundedMeasurable g) :
    Tendsto
      (fun N ↦ ∫ y, ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) * g (γ +ᵥ y)) -
        ∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y0)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hfb : IsBoundedMeasurable fun y ↦ f y := .of_continuous f
  set G := tilde μ π g
  have hGb : IsBoundedMeasurable G := hg.tilde
  have hft : IsBoundedMeasurable (tilde μ π f) := hfb.tilde
  set g₁ : Y → ℂ := fun y ↦ g y - G (π y) with hg₁
  have hg₁b : IsBoundedMeasurable g₁ := hg.sub (hGb.comp hπ.measurable)
  have hwm : IsWeaklyMixingFunction Γ μ g₁ := isWeaklyMixingFunction_sub_tilde hπ hg
  have hJeq : ∀ y : Y,
      ∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y0) =
        ∫ v, tilde μ π f v * G (v + (π y - π y0)) ∂abelianKroneckerHaar α := fun y ↦
    integral_relativeProduct_mul hfb hg (π y - π y0)
  have hJb : IsBoundedMeasurable fun t : AbelianKroneckerGroup α ↦
      ∫ v, tilde μ π f v * G (v + t) ∂abelianKroneckerHaar α := by
    simpa [sub_zero] using hft.integral_translate hGb 0
  have hK := tendsto_weighted_l2 hπc hπe hπ hΦ hy0 f hGb
  have hK' : Tendsto
      (fun N ↦ ∫ y, ‖folnerSumAvg (Φ N)
          (fun γ ↦ f (γ +ᵥ y0) * G (π y + abelianKroneckerHom α γ)) -
        ∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y0)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    refine hK.congr fun N ↦ ?_
    have hm : Measurable fun z : AbelianKroneckerGroup α ↦
        ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) * G (z + abelianKroneckerHom α γ)) -
          ∫ v, tilde μ π f v * G (v + (z - π y0)) ∂abelianKroneckerHaar α‖ ^ 2 :=
      ((IsBoundedMeasurable.folnerSumAvg _ fun _ _ ↦
        (IsBoundedMeasurable.const _).mul (hGb.comp (measurable_add_const _))).sub
        (hft.integral_translate hGb _)).meas.norm.pow_const 2
    have hmap := integral_map (μ := μ) hπ.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hπ.map_eq] at hmap
    rw [hmap]
    congr 1; funext y
    rw [hJeq y]
  set C := ‖f‖ + 1
  have hC0 : 0 < C := by positivity
  have hwml := hwm.tendsto_l2_avg (hg₁b.memLp 2) hΦ (fun _ γ ↦ f (γ +ᵥ y0) / C) fun _ γ ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC0, div_le_one hC0]
    linarith [f.norm_coe_le_norm (γ +ᵥ y0)]
  have hwml' : Tendsto
      (fun N ↦ ∫ y, ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) * g₁ (γ +ᵥ y))‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have hmul := hwml.const_mul (C ^ 2)
    rw [mul_zero] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [← integral_const_mul]
    congr 1; funext y
    have heq : folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) * g₁ (γ +ᵥ y)) =
        (C : ℂ) * folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) / C * g₁ (γ +ᵥ y)) := by
      simp only [folnerSumAvg_def, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hCne : (C : ℂ) ≠ 0 := by exact_mod_cast hC0.ne'
      field_simp
    rw [heq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum := (hK'.const_mul 2).add (hwml'.const_mul 2)
  simp only [mul_zero, add_zero] at hsum
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun N ↦ ?_) hsum
  have hdec : ∀ y,
      folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) * g (γ +ᵥ y)) -
        ∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y0) =
      (folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) * G (π y + abelianKroneckerHom α γ)) -
        ∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y0)) +
        folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) * g₁ (γ +ᵥ y)) := by
    intro y
    have hfun : (fun γ ↦ f (γ +ᵥ y0) * g (γ +ᵥ y)) = fun γ ↦
        f (γ +ᵥ y0) * G (π y + abelianKroneckerHom α γ) + f (γ +ᵥ y0) * g₁ (γ +ᵥ y) := by
      funext γ; simp only [hg₁, hπe]; ring
    rw [hfun, folnerSumAvg_add]; ring
  have hbJ : IsBoundedMeasurable fun y ↦
      ∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y0) := by
    have heq : (fun y ↦ ∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y0)) =
        fun y ↦ ∫ v, tilde μ π f v * G (v + (π y - π y0)) ∂abelianKroneckerHaar α :=
      funext hJeq
    rw [heq]
    exact hJb.comp (hπ.measurable.sub_const _)
  have hb1 : IsBoundedMeasurable fun y ↦
      folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) * G (π y + abelianKroneckerHom α γ)) -
        ∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y0) :=
    (IsBoundedMeasurable.folnerSumAvg _ fun _ _ ↦
      (IsBoundedMeasurable.const _).mul (hGb.comp (hπ.measurable.add_const _))).sub hbJ
  have hb2 : IsBoundedMeasurable fun y ↦
      folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) * g₁ (γ +ᵥ y)) :=
    IsBoundedMeasurable.folnerSumAvg _ fun γ _ ↦
      (IsBoundedMeasurable.const _).mul (hg₁b.comp (measurable_const_vadd γ))
  have hadd := integral_norm_add_sq_le (μ := μ) (hb1.memLp 2) (hb2.memLp 2)
  simp only [← hdec] at hadd
  exact hadd

end PairL2

/-! ### 2. Diagonal subsequence extraction and Stone–Weierstrass extension -/

section SubseqAndExtend

/-- Diagonal subsequence extraction: from countably many measurable sequences converging to `0` in
`L²(μ)`, extract a single strictly increasing subsequence along which all converge to `0`
`μ`-almost everywhere. -/
theorem exists_subseq_ae_tendsto_zero {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (b : ℕ → ℕ → Y → ℂ) (hm : ∀ k N, Measurable (b k N))
    (hint : ∀ k N, Integrable (fun y ↦ ‖b k N y‖ ^ 2) μ)
    (hb : ∀ k, Tendsto (fun N ↦ ∫ y, ‖b k N y‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂μ, ∀ k, Tendsto (fun j ↦ b k (φ j) y) atTop (𝓝 0) := by
  set c : ℕ → ℕ → ℝ := fun k N ↦ ∫ y, ‖b k N y‖ ^ 2 ∂μ with hc
  have hN : ∀ j, ∃ N₀, ∀ N ≥ N₀, ∀ k ∈ Finset.range (j + 1), c k N < (1 / 2) ^ j := by
    intro j
    have hev : ∀ᶠ N in atTop, ∀ k ∈ Finset.range (j + 1), c k N < (1 / 2) ^ j := by
      rw [eventually_all_finset]
      intro k _
      exact (hb k).eventually (gt_mem_nhds (by positivity))
    exact hev.exists_forall_of_atTop
  choose N₀ hN₀ using hN
  set φ : ℕ → ℕ := fun j ↦ Nat.rec (N₀ 0) (fun j acc ↦ max (acc + 1) (N₀ (j + 1))) j
  have hφs : ∀ j, φ (j + 1) = max (φ j + 1) (N₀ (j + 1)) := fun _ ↦ rfl
  have hφmono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
    rw [hφs]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφN : ∀ j, N₀ j ≤ φ j := by
    intro j; cases j with
    | zero => exact le_rfl
    | succ j => rw [hφs]; exact le_max_right _ _
  refine ⟨φ, hφmono, ?_⟩
  rw [ae_all_iff]
  intro k
  have hsum : ∑' j, ENNReal.ofReal (c k (φ j)) ≠ ⊤ := by
    have hle : ∀ j, ENNReal.ofReal (c k (φ j)) ≤
        (if j < k then ENNReal.ofReal (c k (φ j)) else 0) + (2⁻¹ : ℝ≥0∞) ^ j := by
      intro j
      split_ifs with hj
      · exact le_self_add
      · rw [zero_add]
        have hlt := hN₀ j (φ j) (hφN j) k (Finset.mem_range.mpr (by omega))
        have heq : ENNReal.ofReal ((1 / 2 : ℝ) ^ j) = (2⁻¹ : ℝ≥0∞) ^ j := by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos]
          simp
        rw [← heq]
        exact ENNReal.ofReal_le_ofReal hlt.le
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [tsum_add, ENNReal.tsum_geometric]
    refine ENNReal.add_ne_top.mpr ⟨?_, by simp⟩
    rw [tsum_eq_sum (s := Finset.range k) fun j hj ↦ by
      simp only [Finset.mem_range] at hj; simp [hj]]
    exact ENNReal.sum_ne_top.mpr fun j _ ↦ by
      split_ifs
      · simp
      · simp
  have hlint : ∫⁻ y, ∑' j, ENNReal.ofReal (‖b k (φ j) y‖ ^ 2) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (f := fun j y ↦ ENNReal.ofReal (‖b k (φ j) y‖ ^ 2)) fun j ↦
      (ENNReal.measurable_ofReal.comp ((hm k (φ j)).norm.pow_const 2)).aemeasurable]
    convert hsum using 1
    refine tsum_congr fun j ↦ ?_
    rw [hc, ofReal_integral_eq_lintegral_ofReal (hint k (φ j))
      (.of_forall fun _ ↦ by positivity)]
  filter_upwards [ae_lt_top' (Measurable.aemeasurable (Measurable.tsum fun j ↦
    ENNReal.measurable_ofReal.comp ((hm k (φ j)).norm.pow_const 2))) hlint] with y hy
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have h2 : Tendsto (fun j ↦ ‖b k (φ j) y‖ ^ 2) atTop (𝓝 0) := by
    have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at hto
    exact hto.congr fun j ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at hsq
  exact hsq.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)

private def tensorContinuous (Y : Type*) [TopologicalSpace Y] (f g : C(Y, ℝ)) : C(Y × Y, ℝ) :=
  f.comp ⟨Prod.fst, continuous_fst⟩ * g.comp ⟨Prod.snd, continuous_snd⟩

private lemma tensorContinuous_apply {Y : Type*} [TopologicalSpace Y] (f g : C(Y, ℝ))
    (p : Y × Y) : tensorContinuous Y f g p = f p.1 * g p.2 := rfl

/-- If orbit averages along `Ψ` converge to `∫ p, f p.1 * g p.2 ∂ν` for all product test functions
with `f, g ∈ D` for a dense set `D ⊆ C(Y, ℝ)`, then `x` satisfies `IsFolnerGeneric ν Ψ x`. -/
theorem isFolnerGeneric_of_dense_prod {Γ Y : Type*} [AddCommGroup Γ] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [AddAction Γ Y] {ν : Measure (Y × Y)} [IsProbabilityMeasure ν] {Ψ : ℕ → Finset Γ}
    {x : Y × Y} {D : Set C(Y, ℝ)} (hD : Dense D)
    (h : ∀ f ∈ D, ∀ g ∈ D,
      Tendsto (fun N ↦ folnerSumAvg (Ψ N) fun γ ↦ f (γ +ᵥ x.1) * g (γ +ᵥ x.2))
        atTop (𝓝 (∫ p, f p.1 * g p.2 ∂ν))) :
    IsFolnerGeneric ν Ψ x := by
  have hintF : ∀ F : C(Y × Y, ℝ), Integrable (fun p ↦ F p) ν := fun F ↦
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let S : Submodule ℝ C(Y × Y, ℝ) :=
    { carrier := {F | Tendsto (fun N ↦ folnerSumAvg (Ψ N) fun γ ↦ F (γ +ᵥ x))
        atTop (𝓝 (∫ p, F p ∂ν))}
      add_mem' := fun {F G} hF hG ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply] at hF hG ⊢
        rw [integral_add (hintF F) (hintF G)]
        exact (hF.add hG).congr fun _ ↦ (folnerSumAvg_add _ _ _).symm
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, ContinuousMap.zero_apply, integral_zero]
        exact tendsto_const_nhds.congr fun _ ↦ by simp [folnerSumAvg_def]
      smul_mem' := fun c {F} hF ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul] at hF ⊢
        rw [integral_const_mul]
        exact (hF.const_mul c).congr fun _ ↦ by
          simp [folnerSumAvg_def, Finset.mul_sum, mul_left_comm] }
  have hSmem : ∀ F, F ∈ S ↔
      Tendsto (fun N ↦ folnerSumAvg (Ψ N) fun γ ↦ F (γ +ᵥ x)) atTop (𝓝 (∫ p, F p ∂ν)) :=
    fun _ ↦ Iff.rfl
  have hSc : IsClosed (S : Set C(Y × Y, ℝ)) := by
    refine isClosed_of_closure_subset fun F hF ↦ ?_
    rw [SetLike.mem_coe, hSmem, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.mp hF (ε / 3) (by positivity)
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp ((hSmem G).mp hG) (ε / 3) (by positivity)
    refine ⟨N0, fun N hN ↦ ?_⟩
    have hpt : ∀ p, ‖F p - G p‖ ≤ dist F G := fun p ↦ by
      rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist p
    have e1 : ‖(folnerSumAvg (Ψ N) fun γ ↦ F (γ +ᵥ x)) -
        folnerSumAvg (Ψ N) fun γ ↦ G (γ +ᵥ x)‖ ≤ dist F G := by
      rw [← folnerSumAvg_sub]
      exact norm_folnerSumAvg_le_bound _ (fun _ _ ↦ hpt _) dist_nonneg
    have e2 : ‖(∫ p, F p ∂ν) - ∫ p, G p ∂ν‖ ≤ dist F G := by
      rw [← integral_sub (hintF F) (hintF G)]
      simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall hpt)
    have hGN := hN0 N hN
    rw [Real.dist_eq] at hGN ⊢
    rw [Real.norm_eq_abs] at e1 e2
    have h3 : dist F G < ε / 3 := hFG
    have habs1 := abs_sub_le (folnerSumAvg (Ψ N) fun γ ↦ F (γ +ᵥ x))
      (folnerSumAvg (Ψ N) fun γ ↦ G (γ +ᵥ x)) (∫ p, F p ∂ν)
    have habs2 := abs_sub_le (folnerSumAvg (Ψ N) fun γ ↦ G (γ +ᵥ x))
      (∫ p, G p ∂ν) (∫ p, F p ∂ν)
    rw [abs_sub_comm (∫ p, G p ∂ν)] at habs2
    linarith
  have hT : ∀ f g : C(Y, ℝ), tensorContinuous Y f g ∈ S := by
    intro f g
    change tensorContinuous Y f g ∈ (S : Set C(Y × Y, ℝ))
    rw [← hSc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min 1 (ε / (2 * (‖f‖ + ‖g‖ + 2)))
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨d, hd1, hd2⟩ := Metric.dense_iff.mp hD f δ hδ0
    obtain ⟨e, he1, he2⟩ := Metric.dense_iff.mp hD g δ hδ0
    have hfd : dist f d < δ := by rwa [dist_comm]
    have hge : dist g e < δ := by rwa [dist_comm]
    refine ⟨tensorContinuous Y d e, ?_, ?_⟩
    · rw [SetLike.mem_coe, hSmem]
      exact (h d hd2 e he2).congr fun _ ↦ rfl
    · have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδε : δ ≤ ε / (2 * (‖f‖ + ‖g‖ + 2)) := min_le_right _ _
      have he_norm : ‖e‖ ≤ ‖g‖ + 1 := by
        have hsub := norm_sub_norm_le e g
        rw [← dist_eq_norm, dist_comm] at hsub
        linarith
      have hbound : dist (tensorContinuous Y f g) (tensorContinuous Y d e) ≤
          ‖f‖ * δ + δ * (‖g‖ + 1) := by
        refine (ContinuousMap.dist_le (by positivity)).mpr fun p ↦ ?_
        simp only [tensorContinuous_apply, Real.dist_eq]
        have h1 : |f p.1| ≤ ‖f‖ := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
        have h2 : |g p.2 - e p.2| ≤ δ := by
          rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist _).trans hge.le
        have h3 : |f p.1 - d p.1| ≤ δ := by
          rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist _).trans hfd.le
        have h4 : |e p.2| ≤ ‖g‖ + 1 := by
          rw [← Real.norm_eq_abs]; exact (e.norm_coe_le_norm _).trans he_norm
        calc |f p.1 * g p.2 - d p.1 * e p.2|
            = |f p.1 * (g p.2 - e p.2) + (f p.1 - d p.1) * e p.2| := by congr 1; ring
          _ ≤ |f p.1| * |g p.2 - e p.2| + |f p.1 - d p.1| * |e p.2| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ ‖f‖ * δ + δ * (‖g‖ + 1) := by gcongr
      calc dist (tensorContinuous Y f g) (tensorContinuous Y d e)
          ≤ ‖f‖ * δ + δ * (‖g‖ + 1) := hbound
        _ = δ * (‖f‖ + ‖g‖ + 1) := by ring
        _ < ε := by
            calc δ * (‖f‖ + ‖g‖ + 1) ≤ ε / (2 * (‖f‖ + ‖g‖ + 2)) * (‖f‖ + ‖g‖ + 2) :=
                  mul_le_mul hδε (by linarith) (by positivity) (by positivity)
              _ = ε / 2 := by field_simp
              _ < ε := half_lt_self hε
  let A : Subalgebra ℝ C(Y × Y, ℝ) :=
    { carrier := Submodule.span ℝ
        (Set.range fun fg : C(Y, ℝ) × C(Y, ℝ) ↦ tensorContinuous Y fg.1 fg.2)
      mul_mem' := fun {a b} ha hb ↦ by
        have hmul := Submodule.mul_mem_mul ha hb
        rw [Submodule.span_mul_span] at hmul
        refine Submodule.span_mono ?_ hmul
        rintro _ ⟨_, ⟨fg, rfl⟩, _, ⟨fg', rfl⟩, rfl⟩
        exact ⟨(fg.1 * fg'.1, fg.2 * fg'.2), by ext p; simp [tensorContinuous_apply]; ring⟩
      one_mem' := Submodule.subset_span ⟨(1, 1), by ext p; simp [tensorContinuous_apply]⟩
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨(1, 1), by ext p; simp [tensorContinuous_apply]⟩) }
  have hAS : (A : Set C(Y × Y, ℝ)) ⊆ S := by
    intro F hF
    have hsp : Submodule.span ℝ
        (Set.range fun fg : C(Y, ℝ) × C(Y, ℝ) ↦ tensorContinuous Y fg.1 fg.2) ≤ S :=
      Submodule.span_le.mpr (by rintro _ ⟨fg, rfl⟩; exact hT fg.1 fg.2)
    exact hsp hF
  have hsep : A.SeparatesPoints := by
    intro p q hpq
    have hsep1 : ∀ a b : Y, a ≠ b → ∃ f : C(Y, ℝ), f a ≠ f b := by
      intro a b hab
      obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := a)) (isClosed_singleton (x := b))
        (Set.disjoint_singleton.mpr hab)
      refine ⟨f, ?_⟩
      rw [hf0 rfl, hf1 rfl]; norm_num
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      obtain ⟨g, hg⟩ := hsep1 _ _ h2
      refine ⟨_, ⟨tensorContinuous Y 1 g, Submodule.subset_span ⟨(1, g), rfl⟩, rfl⟩, ?_⟩
      simpa [tensorContinuous_apply] using hg
    · obtain ⟨f, hf⟩ := hsep1 _ _ h1
      refine ⟨_, ⟨tensorContinuous Y f 1, Submodule.subset_span ⟨(f, 1), rfl⟩, rfl⟩, ?_⟩
      simpa [tensorContinuous_apply] using hf
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  intro F
  have hF : F ∈ A.topologicalClosure := by rw [htop]; trivial
  have hcl : F ∈ closure (S : Set C(Y × Y, ℝ)) := closure_mono hAS hF
  rwa [hSc.closure_eq] at hcl

end SubseqAndExtend

/-! ### 3. Unconditional Generic-Pairs Lemma (`lem_pairs`) -/

section GenericPairs

private def toComplexMap {Y : Type*} [TopologicalSpace Y] (f : C(Y, ℝ)) : C(Y, ℂ) :=
  ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

private noncomputable def pairErr {Γ Y : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus}
    [TopologicalSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y] [AddAction Γ Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (π : Y → AbelianKroneckerGroup α)
    (Φ : ℕ → Finset Γ) (y0 : Y) (e : ℕ → C(Y, ℝ) × C(Y, ℝ)) (k N : ℕ) (y : Y) : ℂ :=
  folnerSumAvg (Φ N) (fun γ ↦ toComplexMap (e k).1 (γ +ᵥ y0) * ((e k).2 (γ +ᵥ y) : ℂ)) -
    ∫ p, toComplexMap (e k).1 p.1 * ((e k).2 p.2 : ℂ) ∂relativeProduct μ π (π y - π y0)

/-- Almost-everywhere form of Lemma `\label{K:lem:pairs}`: if `π : Y → AbelianKroneckerGroup α`
is a continuous everywhere-equivariant Kronecker map for `μ` and `y₀ ∈ gen(μ, Φ)`, then there is a
strictly increasing subsequence `φ` along which `(y₀, y)` is generic for
`relativeProduct μ π (π y - π y₀)` for `μ`-almost every `y`. -/
theorem lem_pairs_ae {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ] {α : Γ →+ CountableTorus}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ]
    {π : Y → AbelianKroneckerGroup α} (hπc : Continuous π)
    (hπe : ∀ (γ : Γ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ)
    (hπ : IsAbelianKroneckerMap μ α π) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    {y0 : Y} (hy0 : IsFolnerGeneric μ Φ y0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ y ∂μ, IsFolnerGeneric (relativeProduct μ π (π y - π y0)) (Φ ∘ φ) (y0, y) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense C(Y, ℝ)
  have hDne : (D ×ˢ D).Nonempty := by
    obtain ⟨d, hd⟩ := hDd.nonempty
    exact ⟨(d, d), hd, hd⟩
  obtain ⟨e, he⟩ := (hDc.prod hDc).exists_eq_range hDne
  have hbdR : ∀ h : C(Y, ℝ), IsBoundedMeasurable fun y ↦ (h y : ℂ) :=
    fun h ↦ .of_continuous (toComplexMap h)
  have hbb : ∀ k N, IsBoundedMeasurable (pairErr μ π Φ y0 e k N) := fun k N ↦ by
    unfold pairErr
    have hft1 : IsBoundedMeasurable (tilde μ π (toComplexMap (e k).1)) :=
      (hbdR (e k).1).tilde
    have hft2 : IsBoundedMeasurable (tilde μ π (fun y ↦ ((e k).2 y : ℂ))) :=
      (hbdR (e k).2).tilde
    have hJb : IsBoundedMeasurable fun t : AbelianKroneckerGroup α ↦
        ∫ v, tilde μ π (toComplexMap (e k).1) v *
          tilde μ π (fun y ↦ ((e k).2 y : ℂ)) (v + t) ∂abelianKroneckerHaar α := by
      simpa [sub_zero] using hft1.integral_translate hft2 0
    have hJfun : (fun y ↦ ∫ p, toComplexMap (e k).1 p.1 * ((e k).2 p.2 : ℂ)
          ∂relativeProduct μ π (π y - π y0)) =
        fun y ↦ ∫ v, tilde μ π (toComplexMap (e k).1) v *
          tilde μ π (fun y' ↦ ((e k).2 y' : ℂ)) (v + (π y - π y0))
          ∂abelianKroneckerHaar α :=
      funext fun y ↦ integral_relativeProduct_mul (hbdR (e k).1) (hbdR (e k).2) (π y - π y0)
    refine (IsBoundedMeasurable.folnerSumAvg _ fun γ _ ↦
      (IsBoundedMeasurable.const _).mul ((hbdR (e k).2).comp (measurable_const_vadd γ))).sub ?_
    rw [hJfun]
    exact hJb.comp (hπ.measurable.sub_const _)
  obtain ⟨φ, hφ, hae⟩ := exists_subseq_ae_tendsto_zero (pairErr μ π Φ y0 e)
    (fun k N ↦ (hbb k N).meas)
    (fun k N ↦ (memLp_two_iff_integrable_sq_norm (hbb k N).meas.aestronglyMeasurable).mp
      ((hbb k N).memLp 2))
    (fun k ↦ by
      have hp := tendsto_pair_l2 hπc hπe hπ hΦ hy0 (toComplexMap (e k).1) (hbdR (e k).2)
      unfold pairErr
      exact hp)
  refine ⟨φ, hφ, hae.mono fun y hy ↦ ?_⟩
  refine isFolnerGeneric_of_dense_prod (ν := relativeProduct μ π (π y - π y0))
    (Ψ := Φ ∘ φ) (x := (y0, y)) hDd fun f hf g hg ↦ ?_
  have hmem : (f, g) ∈ Set.range e := he ▸ ⟨hf, hg⟩
  obtain ⟨k, hk⟩ := hmem
  have hlim := hy k
  simp only [pairErr, hk] at hlim
  have hJ : (∫ p, toComplexMap f p.1 * (g p.2 : ℂ) ∂relativeProduct μ π (π y - π y0)) =
      ((∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y0) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1; funext p
    simp [toComplexMap]
  rw [hJ] at hlim
  have hav : ∀ j,
      folnerSumAvg (Φ (φ j)) (fun γ ↦ toComplexMap f (γ +ᵥ y0) * (g (γ +ᵥ y) : ℂ)) =
        ((folnerSumAvg (Φ (φ j)) fun γ ↦ f (γ +ᵥ y0) * g (γ +ᵥ y) : ℝ) : ℂ) := fun j ↦ by
    rw [← folnerSumAvg_ofReal]; congr 1; funext γ; simp [toComplexMap]
  simp only [hav] at hlim
  have hlim' : Tendsto
      (fun j ↦ (folnerSumAvg (Φ (φ j)) fun γ ↦ f (γ +ᵥ y0) * g (γ +ᵥ y)) -
        ∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y0))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hlim ⊢
    refine hlim.congr fun _ ↦ ?_
    rw [← Complex.ofReal_sub, Complex.norm_real]
  simpa using hlim'.add_const (∫ p, f p.1 * g p.2 ∂relativeProduct μ π (π y - π y0))

/-- Full Borel-set statement of Lemma `\label{K:lem:pairs}` (Generic pairs): if
`π : Y → AbelianKroneckerGroup α` is a continuous everywhere-equivariant Kronecker map for `μ` and
`y₀ ∈ gen(μ, Φ)`, then there exist a subsequence `Φ ∘ φ` (`StrictMono φ`) and a Borel set `Y₀ ⊆ Y`
with `μ Y₀ = 1` such that `(y₀, y)` is generic for `relativeProduct μ π (π y - π y₀)` along
`Φ ∘ φ` for every `y ∈ Y₀`. -/
theorem lem_pairs {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ] {α : Γ →+ CountableTorus}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ]
    {π : Y → AbelianKroneckerGroup α} (hπc : Continuous π)
    (hπe : ∀ (γ : Γ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ)
    (hπ : IsAbelianKroneckerMap μ α π) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    {y0 : Y} (hy0 : IsFolnerGeneric μ Φ y0) :
    ∃ (φ : ℕ → ℕ) (Y₀ : Set Y),
      StrictMono φ ∧ MeasurableSet Y₀ ∧ μ Y₀ = 1 ∧
        ∀ y ∈ Y₀, IsFolnerGeneric (relativeProduct μ π (π y - π y0)) (Φ ∘ φ) (y0, y) := by
  obtain ⟨φ, hφ, hae⟩ := lem_pairs_ae hπc hπe hπ hΦ hy0
  have hnull : μ {y | ¬ IsFolnerGeneric (relativeProduct μ π (π y - π y0)) (Φ ∘ φ) (y0, y)} = 0 :=
    hae
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null hnull
  refine ⟨φ, Nᶜ, hφ, hNm.compl, ?_, fun y hyN ↦ ?_⟩
  · rw [measure_compl hNm (measure_ne_top _ _), hN0, tsub_zero, measure_univ]
  · by_contra hnot
    exact hyN (hsub hnot)

end GenericPairs

end Papers.arxiv_2610_39637
