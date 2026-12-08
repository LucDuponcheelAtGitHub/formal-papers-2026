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

public import PaperLib.Dynamics.Ergodic.AbelianFolnerSpectral
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Dynamics.Ergodic.DilatedKronecker
import Papers.arxiv_2610_39637.Prerequisites.Dynamics.Ergodic.DilatedSubgridCoupling
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Asymmetric Erdős Progressions in Topological and Ergodic Systems

This module formalizes topological $(\ell, m)$-Erdős progressions, open-neighborhood infinite
ordered return sumset extraction, and the ergodic Kronecker-disintegration theorem producing
shifted asymmetric Erdős progressions in ergodic compact metric Borel $\mathbb{Z}$-systems,
following Ioannis Kousek, *Asymmetric infinite sumsets in large sets of integers*, Forum of
Mathematics, Sigma **14** (2026), Paper No. e7.

## Main results

- `Dynamics.IsAsymmetricErdosProgression`, `Dynamics.isAsymmetricErdosProgression_def`,
  `Dynamics.isAsymmetricErdosProgression_iff`: topological $(\ell, m)$-Erdős progressions
  $(x_0, x_1, x_2)$ under $T : X \to X$ witnessed by $1 \le n(0) < n(1) < \cdots$ with
  $T^{\ell n(i)}(x_0) \to x_1$ and $T^{m n(i)}(x_1) \to x_2$.
- `Dynamics.IsAsymmetricErdosProgression.exists_infinite_orderedDilated_return`: extraction of an
  infinite subset $B \subseteq \mathbb{N}_{\ge 1}$ with $T^{\ell b}(x_0) \in U$ for $b \in B$ and
  $T^{m b_1 + \ell b_2}(x_0) \in V$ whenever $b_1 < b_2$ in $B$.
- `MeasureTheory.exists_injective_asymmetric_orbit_limit`: in any ergodic compact metric Borel
  $\mathbb{Z}$-system $(X, \mu_X)$ with generic point $a \in X$ and open $E \subseteq X$ of
  positive measure, existence of $x_1, x_2 \in X$, $1 \le t \le m + \ell$ with $t +_v x_2 \in E$,
  and an injective sequence $g : \mathbb{N} \to \mathbb{Z}$ with $(\ell g_i) +_v a \to x_1$ and
  $(m g_i) +_v x_1 \to x_2$.
- `MeasureTheory.exists_asymmetricErdosProgression_of_nonneg_returns`: when $\{z \in \mathbb{Z}
  \mid z +_v a \in E\} \subseteq \mathbb{Z}_{\ge 0}$, promotion to a positive-integer asymmetric
  $(\ell, m)$-Erdős progression $(a, x_1, x_2)$ under $T(x) := 1 +_v x$.
-/

@[expose] public section

open Filter Function Set ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### 1. Topological $(\ell, m)$-Erdős Progressions and Open Return Sumsets -/

namespace Dynamics

/-- A triple `(x₀, x₁, x₂)` in a topological space `X` is an **asymmetric `(ℓ, m)`-Erdős
progression** under `T : X → X` if there exists a strictly increasing sequence `n : ℕ → ℕ` of
positive integers (`1 ≤ n i`) such that `T^[ℓ * n i] x₀ → x₁` and `T^[m * n i] x₁ → x₂`. -/
def IsAsymmetricErdosProgression {X : Type*} [TopologicalSpace X] (T : X → X) (ℓ m : ℕ)
    (x₀ x₁ x₂ : X) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i : ℕ, 1 ≤ n i) ∧
    Tendsto (fun i ↦ T^[ℓ * n i] x₀) atTop (𝓝 x₁) ∧
    Tendsto (fun i ↦ T^[m * n i] x₁) atTop (𝓝 x₂)

/-- Definitional unfolding of `Dynamics.IsAsymmetricErdosProgression`. -/
theorem isAsymmetricErdosProgression_def {X : Type*} [TopologicalSpace X] (T : X → X) (ℓ m : ℕ)
    (x₀ x₁ x₂ : X) :
    IsAsymmetricErdosProgression T ℓ m x₀ x₁ x₂ =
      (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i : ℕ, 1 ≤ n i) ∧
        Tendsto (fun i ↦ T^[ℓ * n i] x₀) atTop (𝓝 x₁) ∧
        Tendsto (fun i ↦ T^[m * n i] x₁) atTop (𝓝 x₂)) := rfl

/-- Logical characterization of `Dynamics.IsAsymmetricErdosProgression`. -/
theorem isAsymmetricErdosProgression_iff {X : Type*} [TopologicalSpace X] (T : X → X) (ℓ m : ℕ)
    (x₀ x₁ x₂ : X) :
    IsAsymmetricErdosProgression T ℓ m x₀ x₁ x₂ ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i : ℕ, 1 ≤ n i) ∧
        Tendsto (fun i ↦ T^[ℓ * n i] x₀) atTop (𝓝 x₁) ∧
        Tendsto (fun i ↦ T^[m * n i] x₁) atTop (𝓝 x₂) := Iff.rfl

private structure OpenReturnState {X : Type*} (T : X → X) (ℓ m : ℕ) (x₀ x₁ : X) (U V : Set X) where
  b : ℕ
  S : Finset ℕ
  hb_mem : b ∈ S
  hpos : ∀ s ∈ S, 1 ≤ s
  hU : ∀ s ∈ S, T^[ℓ * s] x₀ ∈ U
  hV1 : ∀ s ∈ S, T^[m * s] x₁ ∈ V
  hmax : ∀ s ∈ S, s ≤ b
  hpair : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ < s₂ → T^[m * s₁ + ℓ * s₂] x₀ ∈ V

/-- **Open-return sumset extraction from an asymmetric `(ℓ, m)`-Erdős progression**: if `T : X → X`
is continuous, `(x₀, x₁, x₂)` is an asymmetric `(ℓ, m)`-Erdős progression under `T`, and `U, V ⊆ X`
are open sets with `x₁ ∈ U` and `x₂ ∈ V`, then there exists an infinite set `B ⊆ ℕ` of positive
integers such that `T^[ℓ * b] x₀ ∈ U` for all `b ∈ B` and `T^[m * b₁ + ℓ * b₂] x₀ ∈ V` whenever
`b₁, b₂ ∈ B` satisfy `b₁ < b₂`. -/
theorem IsAsymmetricErdosProgression.exists_infinite_orderedDilated_return
    {X : Type*} [TopologicalSpace X] {T : X → X} (hT : Continuous T) {ℓ m : ℕ}
    {x₀ x₁ x₂ : X} (hprog : IsAsymmetricErdosProgression T ℓ m x₀ x₁ x₂)
    {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V) (hx₁U : x₁ ∈ U) (hx₂V : x₂ ∈ V) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧ (∀ b ∈ B, T^[ℓ * b] x₀ ∈ U) ∧
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ → T^[m * b₁ + ℓ * b₂] x₀ ∈ V := by
  classical
  obtain ⟨n, hn_mono, hn_pos, hlim1, hlim2⟩ := hprog
  have hstep : ∀ (S : Finset ℕ) (_ : ∀ s ∈ S, T^[m * s] x₁ ∈ V) (M : ℕ),
      ∃ b : ℕ, M < b ∧ 1 ≤ b ∧ T^[ℓ * b] x₀ ∈ U ∧ T^[m * b] x₁ ∈ V ∧
        ∀ s ∈ S, T^[m * s + ℓ * b] x₀ ∈ V := by
    intro S hSV M
    set W : Set X := U ∩ ⋂ s ∈ S, (T^[m * s]) ⁻¹' V
    have hWo : IsOpen W := hUo.inter (isOpen_biInter_finset fun s _ ↦
      hVo.preimage (hT.iterate (m * s)))
    have hx₁W : x₁ ∈ W := ⟨hx₁U, Set.mem_iInter₂.mpr fun s hs ↦ hSV s hs⟩
    have hev1 : ∀ᶠ i in atTop, M < n i := hn_mono.tendsto_atTop.eventually (eventually_gt_atTop M)
    have hev2 : ∀ᶠ i in atTop, T^[ℓ * n i] x₀ ∈ W := hlim1.eventually (hWo.mem_nhds hx₁W)
    have hev3 : ∀ᶠ i in atTop, T^[m * n i] x₁ ∈ V := hlim2.eventually (hVo.mem_nhds hx₂V)
    obtain ⟨i, hiM, hiW, hiV⟩ := (hev1.and (hev2.and hev3)).exists
    refine ⟨n i, hiM, hn_pos i, hiW.1, hiV, fun s hs ↦ ?_⟩
    have hmem : T^[ℓ * n i] x₀ ∈ (T^[m * s]) ⁻¹' V := (Set.mem_iInter₂.mp hiW.2) s hs
    rw [Function.iterate_add_apply]
    exact hmem
  obtain ⟨b₀, _, hb₀_pos, hb₀_U, hb₀_V1, _⟩ := hstep ∅ (by simp) 0
  let st₀ : OpenReturnState T ℓ m x₀ x₁ U V :=
    { b := b₀
      S := {b₀}
      hb_mem := Finset.mem_singleton_self b₀
      hpos := fun s hs ↦ by rw [Finset.mem_singleton.mp hs]; exact hb₀_pos
      hU := fun s hs ↦ by rw [Finset.mem_singleton.mp hs]; exact hb₀_U
      hV1 := fun s hs ↦ by rw [Finset.mem_singleton.mp hs]; exact hb₀_V1
      hmax := fun s hs ↦ by rw [Finset.mem_singleton.mp hs]
      hpair := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
        rw [Finset.mem_singleton.mp hs₁, Finset.mem_singleton.mp hs₂] at hlt
        exact (lt_irrefl _ hlt).elim }
  let nextSt : OpenReturnState T ℓ m x₀ x₁ U V → OpenReturnState T ℓ m x₀ x₁ U V := fun st ↦
    let h := hstep st.S st.hV1 st.b
    let b' := h.choose
    have hb'_gt : st.b < b' := h.choose_spec.1
    have hb'_pos : 1 ≤ b' := h.choose_spec.2.1
    have hb'_U : T^[ℓ * b'] x₀ ∈ U := h.choose_spec.2.2.1
    have hb'_V1 : T^[m * b'] x₁ ∈ V := h.choose_spec.2.2.2.1
    have hb'_pair : ∀ s ∈ st.S, T^[m * s + ℓ * b'] x₀ ∈ V := h.choose_spec.2.2.2.2
    { b := b', S := insert b' st.S, hb_mem := Finset.mem_insert_self b' st.S
      hpos := fun s hs ↦ (Finset.mem_insert.mp hs).elim (fun e ↦ e ▸ hb'_pos) (st.hpos s)
      hU := fun s hs ↦ (Finset.mem_insert.mp hs).elim (fun e ↦ e ▸ hb'_U) (st.hU s)
      hV1 := fun s hs ↦ (Finset.mem_insert.mp hs).elim (fun e ↦ e ▸ hb'_V1) (st.hV1 s)
      hmax := fun s hs ↦ (Finset.mem_insert.mp hs).elim (fun e ↦ e.le)
        (fun hs' ↦ (st.hmax s hs').trans hb'_gt.le)
      hpair := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
        rcases Finset.mem_insert.mp hs₁ with rfl | hs₁'
        · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂'
          · exact (lt_irrefl _ hlt).elim
          · exact absurd (lt_of_lt_of_le hlt (st.hmax s₂ hs₂')) (not_lt_of_gt hb'_gt)
        · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂'
          · exact hb'_pair s₁ hs₁'
          · exact st.hpair s₁ hs₁' s₂ hs₂' hlt }
  let stSeq : ℕ → OpenReturnState T ℓ m x₀ x₁ U V := Nat.rec st₀ (fun _ st ↦ nextSt st)
  have hst_succ : ∀ k : ℕ, stSeq (k + 1) = nextSt (stSeq k) := fun _ ↦ rfl
  have hb_mono : StrictMono (fun k ↦ (stSeq k).b) := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hst_succ]; exact (hstep (stSeq k).S (stSeq k).hV1 (stSeq k).b).choose_spec.1
  have hS_sub : ∀ {j k : ℕ}, j ≤ k → (stSeq j).b ∈ (stSeq k).S := by
    intro j k hjk
    induction k with
    | zero => rcases Nat.eq_zero_of_le_zero hjk with rfl; exact (stSeq 0).hb_mem
    | succ k ih =>
      rcases Nat.of_le_succ hjk with hle | rfl
      · rw [hst_succ]; exact Finset.mem_insert_of_mem (ih hle)
      · exact (stSeq (k + 1)).hb_mem
  refine ⟨Set.range (fun k ↦ (stSeq k).b), Set.infinite_range_of_injective hb_mono.injective,
    ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact (stSeq k).hpos _ (stSeq k).hb_mem
  · rintro _ ⟨k, rfl⟩; exact (stSeq k).hU _ (stSeq k).hb_mem
  · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hlt
    exact (stSeq (max j k)).hpair _ (hS_sub (le_max_left j k)) _ (hS_sub (le_max_right j k)) hlt

end Dynamics

/-! ### 2. Diagonal $L^2$-to-Pointwise Subsequence and Stone--Weierstrass Product Extension -/

namespace MeasureTheory

section Helpers

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact hC x)

private lemma integrable_sum_finset {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (S : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a T)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (S : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ S, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ S, f i x) ∂μ = ∑ i ∈ S, ∫ x, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a T))
      (integrable_sum_finset T fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_folnerSumAvg {W : Type*} [TopologicalSpace W] (S : Finset ℤ)
    {f : ℤ → W → ℝ} (hf : ∀ g ∈ S, Continuous (f g)) :
    Continuous (fun w ↦ folnerSumAvg S (fun g ↦ f g w)) := by
  classical
  simp only [folnerSumAvg_def, smul_eq_mul]
  refine continuous_const.mul ?_
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a T)).add
      (ih fun g hg ↦ hf g (Finset.mem_insert_of_mem hg))

private lemma abs_integral_prob_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hf : ∀ x : α, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf x)
  simpa [Real.norm_eq_abs, measureReal_def] using h

private lemma integral_dilated_coupling_prod {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {α : ℤ →+ CountableTorus} (m : ℕ)
    (ξ η : Kernel (AbelianKroneckerGroup α) Y) [IsMarkovKernel ξ] [IsMarkovKernel η]
    (f₁ f₂ : C(Y, ℝ)) (z₁ : AbelianKroneckerGroup α) :
    ∫ q, f₁ q.1 * f₂ q.2
      ∂((abelianKroneckerHaar α ⊗ₘ Kernel.prod ξ
        (η.comap (fun s ↦ z₁ + m • s)
          (continuous_const.add (continuous_nsmul m)).measurable)).snd) =
      ∫ s, (∫ y, f₁ y ∂(ξ s)) * (∫ y, f₂ y ∂(η (z₁ + m • s))) ∂(abelianKroneckerHaar α) := by
  have hm_fg : Measurable (fun q : Y × Y ↦ f₁ q.1 * f₂ q.2) :=
    ((f₁.continuous.comp continuous_fst).mul (f₂.continuous.comp continuous_snd)).measurable
  have hint_fg : Integrable (fun x : AbelianKroneckerGroup α × (Y × Y) ↦ f₁ x.2.1 * f₂ x.2.2)
      (abelianKroneckerHaar α ⊗ₘ Kernel.prod ξ
        (η.comap (fun s ↦ z₁ + m • s)
          (continuous_const.add (continuous_nsmul m)).measurable)) :=
    integrable_of_abs_le (hm_fg.comp measurable_snd) (‖f₁‖ * ‖f₂‖) fun _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact f₁.norm_coe_le_norm _)
        (by rw [← Real.norm_eq_abs]; exact f₂.norm_coe_le_norm _)
        (abs_nonneg _) (norm_nonneg _)
  change ∫ q, f₁ q.1 * f₂ q.2
    ∂((abelianKroneckerHaar α ⊗ₘ Kernel.prod ξ
      (η.comap (fun s ↦ z₁ + m • s)
        (continuous_const.add (continuous_nsmul m)).measurable)).map Prod.snd) = _
  rw [integral_map measurable_snd.aemeasurable hm_fg.aestronglyMeasurable,
    Measure.integral_compProd hint_fg]
  refine integral_congr_ae (.of_forall fun _ ↦ ?_)
  dsimp only
  rw [Kernel.prod_apply, Kernel.comap_apply, integral_prod_mul]

private lemma exists_injective_tendsto_of_folner_support {W : Type*} [MetricSpace W]
    [CompactSpace W] [MeasurableSpace W] [BorelSpace W] {ν₁ : Measure W} [IsFiniteMeasure ν₁]
    {Φ' : ℕ → Finset ℤ} (hΦ'_fol : AddCommGroup.IsFolnerSeq Φ') {orbPair : ℤ → W} {wStar : W}
    (hgen : ∀ F : C(W, ℝ),
      Tendsto (fun j ↦ folnerSumAvg (Φ' j) (fun g ↦ F (orbPair g))) atTop (𝓝 (∫ q, F q ∂ν₁)))
    (hsupp : wStar ∈ ν₁.support) :
    ∃ g : ℕ → ℤ, Function.Injective g ∧ Tendsto (fun i ↦ orbPair (g i)) atTop (𝓝 wStar) := by
  classical
  have hcard_top := tendsto_folnerSeq_int_card_atTop hΦ'_fol
  have hstep_g : ∀ (S : Finset ℤ) {ε : ℝ} (_ : 0 < ε),
      ∃ g : ℤ, g ∉ S ∧ dist (orbPair g) wStar < ε := by
    intro S ε hε
    let ε' : ℝ := min 1 ε
    have hε'0 : 0 < ε' := lt_min one_pos hε
    let fbump : C(W, ℝ) := ⟨fun q ↦ max 0 (ε' - dist q wStar),
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
    have hfb_nn : ∀ q, 0 ≤ fbump q := fun _ ↦ le_max_left 0 _
    have hfb_le1 : ∀ q, fbump q ≤ 1 := fun q ↦
      max_le zero_le_one (by
        have := dist_nonneg (x := q) (y := wStar)
        linarith [min_le_left 1 ε])
    have hfb_int : Integrable fbump ν₁ :=
      fbump.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace fbump)
    let c : ℝ := ∫ q, fbump q ∂ν₁
    have hc_pos : 0 < c := by
      dsimp only [c]
      rw [integral_pos_iff_support_of_nonneg hfb_nn hfb_int]
      have hball_pos : (0 : ℝ≥0∞) < ν₁ (Metric.ball wStar (ε' / 2)) :=
        (Measure.mem_support_iff_forall wStar).mp hsupp _
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hε'0)))
      refine hball_pos.trans_le (measure_mono fun q hq ↦ ?_)
      rw [Metric.mem_ball] at hq
      rw [Function.mem_support]
      exact (lt_max_of_lt_right (by linarith)).ne'
    have hev_avg := (hgen fbump).eventually (lt_mem_nhds (half_lt_self hc_pos))
    obtain ⟨M_card, hM_card⟩ : ∃ M : ℕ, ((S.card : ℝ) / ((M : ℝ) + 1)) < c / 2 := by
      obtain ⟨M, hM⟩ := exists_nat_gt (2 * (S.card : ℝ) / c)
      refine ⟨M, ?_⟩
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hM1]
      have h1 : 2 * (S.card : ℝ) < (M : ℝ) * c := (div_lt_iff₀ hc_pos).mp hM
      nlinarith
    have hev_card := hcard_top.eventually (eventually_ge_atTop (M_card + 1))
    obtain ⟨j, hj_avg, hj_card⟩ := (hev_avg.and hev_card).exists
    have hpos_j : (0 : ℝ) < ((Φ' j).card : ℝ) := Nat.cast_pos.mpr (hΦ'_fol.nonempty j).card_pos
    have hS_small : ((S.card : ℝ) / ((Φ' j).card : ℝ)) < c / 2 := by
      have hle_M : (M_card : ℝ) + 1 ≤ ((Φ' j).card : ℝ) := by exact_mod_cast hj_card
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hle_M).trans_lt hM_card
    have hex_out : ∃ g ∈ (Φ' j) \ S, 0 < fbump (orbPair g) := by
      by_contra! hall0
      have hsum_le : ∑ g ∈ Φ' j, fbump (orbPair g) ≤ (S.card : ℝ) := by
        have hsplit : ∑ g ∈ Φ' j, fbump (orbPair g) =
            ∑ g ∈ (Φ' j) \ S, fbump (orbPair g) + ∑ g ∈ (Φ' j) ∩ S, fbump (orbPair g) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (Φ' j) S), Finset.sdiff_union_inter]
        have hs1 : ∑ g ∈ (Φ' j) \ S, fbump (orbPair g) ≤ 0 := Finset.sum_nonpos hall0
        have hs2 : ∑ g ∈ (Φ' j) ∩ S, fbump (orbPair g) ≤ (((Φ' j) ∩ S).card : ℝ) :=
          (Finset.sum_le_sum fun _ _ ↦ hfb_le1 _).trans (by simp)
        have hs3 : (((Φ' j) ∩ S).card : ℝ) ≤ (S.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
        linarith
      have havg_le : folnerSumAvg (Φ' j) (fun g ↦ fbump (orbPair g)) ≤
          (S.card : ℝ) / ((Φ' j).card : ℝ) := by
        rw [folnerSumAvg_def, smul_eq_mul, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos_j.le)
      have hj_avg' : c / 2 < folnerSumAvg (Φ' j) (fun g ↦ fbump (orbPair g)) := hj_avg
      linarith
    obtain ⟨g, hg_mem, hg_pos⟩ := hex_out
    rw [Finset.mem_sdiff] at hg_mem
    refine ⟨g, hg_mem.2, ?_⟩
    have hlt_ε' : dist (orbPair g) wStar < ε' := by
      by_contra! hge
      have : fbump (orbPair g) = 0 := max_eq_left (by linarith)
      linarith
    exact hlt_ε'.trans_le (min_le_right 1 ε)
  let gPair : ℕ → Finset ℤ × ℤ := fun r ↦
    Nat.rec (∅, (hstep_g ∅ (by positivity : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1))).choose)
      (fun k prev ↦
        let S' : Finset ℤ := insert prev.2 prev.1
        (S', (hstep_g S' (by positivity : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1))).choose)) r
  have hgPair_succ : ∀ k : ℕ, gPair (k + 1) =
      (insert (gPair k).2 (gPair k).1,
        (hstep_g (insert (gPair k).2 (gPair k).1)
          (by positivity : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1))).choose) := fun _ ↦ rfl
  let g : ℕ → ℤ := fun r ↦ (gPair r).2
  have hg_not_mem : ∀ r : ℕ, g r ∉ (gPair r).1 := fun r ↦ by
    cases r with
    | zero => simp [g, gPair]
    | succ k =>
      exact (hstep_g (insert (gPair k).2 (gPair k).1)
        (by positivity : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1))).choose_spec.1
  have hg_mem_lt : ∀ {j k : ℕ}, j < k → g j ∈ (gPair k).1 := by
    intro j k hjk
    induction k with
    | zero => exact (Nat.not_lt_zero j hjk).elim
    | succ m' ih =>
      rw [hgPair_succ]
      exact (Nat.lt_succ_iff_lt_or_eq.mp hjk).elim
        (fun hlt ↦ Finset.mem_insert_of_mem (ih hlt))
        (fun e ↦ e ▸ Finset.mem_insert_self _ _)
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (hij ▸ hg_mem_lt hlt) (hg_not_mem j)
    · rfl
    · exact absurd (hij.symm ▸ hg_mem_lt hgt) (hg_not_mem i)
  have hg_dist : ∀ r : ℕ, dist (orbPair (g r)) wStar < 1 / ((r : ℝ) + 1) := fun r ↦ by
    cases r with
    | zero => exact (hstep_g ∅ (by positivity : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1))).choose_spec.2
    | succ k =>
      exact (hstep_g (insert (gPair k).2 (gPair k).1)
        (by positivity : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1))).choose_spec.2
  refine ⟨g, hg_inj, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun r ↦ (hg_dist r).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end Helpers

/-! ### 3. Ergodic Existence of Shifted Asymmetric Erdős Progressions -/

section ErgodicProgression

private lemma tendsto_pair_folnerSumAvg_l2 {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction ℤ Y] [ContinuousConstVAdd ℤ Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] [VAddInvariantMeasure ℤ Y μ]
    {α : ℤ →+ CountableTorus} {π : Y → AbelianKroneckerGroup α}
    (hπ_cont : Continuous π)
    (hπ_eqv : ∀ (γ : ℤ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ)
    (hπ_kron : IsAbelianKroneckerMap μ α π)
    {Φ : ℕ → Finset ℤ} (hΦ_fol : AddCommGroup.IsFolnerSeq Φ)
    {μTilde : Measure (Y × AbelianKroneckerGroup α)}
    {y₀ : Y} {m ℓ : ℕ} (hm : 1 ≤ m)
    (hΦ_gen : ∀ F : C(Y × AbelianKroneckerGroup α, ℝ),
      Tendsto (fun k ↦ folnerSumAvg (Φ k)
        (fun g ↦ F (((ℓ : ℤ) * g) +ᵥ y₀, abelianKroneckerHom α g)))
        atTop (𝓝 (∫ q, F q ∂μTilde)))
    (ξ η : Kernel (AbelianKroneckerGroup α) Y) [IsMarkovKernel ξ] [IsMarkovKernel η]
    (hη_dis : abelianKroneckerHaar α ⊗ₘ η = μ.map (fun y ↦ (π y, y)))
    (hξ_dis : abelianKroneckerHaar α ⊗ₘ ξ = μTilde.map Prod.swap)
    (f₁ f₂ : C(Y, ℝ)) :
    Tendsto
      (fun k ↦ ∫ w₁,
        (folnerSumAvg (Φ k) (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * f₂ (((m : ℤ) * g) +ᵥ w₁)) -
          ∫ q, f₁ q.1 * f₂ q.2 ∂((abelianKroneckerHaar α ⊗ₘ Kernel.prod ξ
            (η.comap (fun s ↦ π w₁ + m • s)
              (continuous_const.add (continuous_nsmul m)).measurable)).snd)) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  classical
  let Z := AbelianKroneckerGroup α
  let mZ := abelianKroneckerHaar α
  have hπ_map : μ.map π = mZ := hπ_kron.map_eq
  let ν : Z → Measure (Y × Y) := fun z₁ ↦
    (mZ ⊗ₘ Kernel.prod ξ
      (η.comap (fun s ↦ z₁ + m • s)
        (continuous_const.add (continuous_nsmul m)).measurable)).snd
  let f₁_ξ : Z → ℝ := fun s ↦ ∫ y, f₁ y ∂(ξ s)
  let ft₂ : Z → ℝ := fun z ↦ ∫ y, f₂ y ∂(η z)
  have hf₁_ξ_meas : Measurable f₁_ξ :=
    (f₁.continuous.measurable.stronglyMeasurable.integral_kernel (κ := ξ)).measurable
  have hft₂_meas : Measurable ft₂ :=
    (f₂.continuous.measurable.stronglyMeasurable.integral_kernel (κ := η)).measurable
  have hf₁_ξ_bdd : ∀ s, |f₁_ξ s| ≤ ‖f₁‖ := fun s ↦
    abs_integral_prob_le (ξ s) fun y ↦ by rw [← Real.norm_eq_abs]; exact f₁.norm_coe_le_norm y
  have hft₂_bdd : ∀ z, |ft₂ z| ≤ ‖f₂‖ := fun z ↦
    abs_integral_prob_le (η z) fun y ↦ by rw [← Real.norm_eq_abs]; exact f₂.norm_coe_le_norm y
  have hν_int_eq : ∀ z₁ : Z,
      ∫ q, f₁ q.1 * f₂ q.2 ∂(ν z₁) = ∫ s, f₁_ξ s * ft₂ (z₁ + m • s) ∂mZ :=
    integral_dilated_coupling_prod m ξ η f₁ f₂
  let v : Y → ℝ := fun y ↦ f₂ y - ft₂ (π y)
  have hv_meas : Measurable v := f₂.continuous.measurable.sub (hft₂_meas.comp hπ_cont.measurable)
  have hv_bdd : ∀ y : Y, |v y| ≤ 2 * ‖f₂‖ := fun y ↦ by
    have h1 : |f₂ y| ≤ ‖f₂‖ := by rw [← Real.norm_eq_abs]; exact f₂.norm_coe_le_norm y
    linarith [abs_sub (f₂ y) (ft₂ (π y)), hft₂_bdd (π y)]
  have hv_ortho : ∀ g : Z → ℂ, Measurable g → MemLp (g ∘ π) 2 μ →
      ∫ y, (v y : ℂ) * conj (g (π y)) ∂μ = 0 := by
    intro g hgm hglp
    have hg_mZ : MemLp g 2 mZ := by
      rw [← hπ_map]
      exact (memLp_map_measure_iff hgm.aestronglyMeasurable hπ_cont.measurable.aemeasurable).mpr
        hglp
    have hconj_int : Integrable (fun z ↦ conj (g z)) mZ :=
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hg_mZ).integrable one_le_two
    have hcomp_int : ∀ (H : Y → ℝ) (_ : Measurable H) {B : ℝ} (_ : ∀ y, |H y| ≤ B),
        Integrable (fun q : Z × Y ↦ (H q.2 : ℂ) * conj (g q.1)) (mZ ⊗ₘ η) := by
      intro H hHm B hB
      have h1 : Integrable (fun q : Z × Y ↦ conj (g q.1)) (mZ ⊗ₘ η) := by
        have hfst : (mZ ⊗ₘ η).map Prod.fst = mZ := Measure.fst_compProd mZ η
        rw [← hfst] at hconj_int
        exact (integrable_map_measure
          (Complex.continuous_conj.measurable.comp hgm).aestronglyMeasurable
          measurable_fst.aemeasurable).mp hconj_int
      refine (h1.norm.const_mul B).mono'
        (((Complex.continuous_ofReal.measurable.comp hHm).comp measurable_snd).mul
          ((Complex.continuous_conj.measurable.comp hgm).comp
            measurable_fst)).aestronglyMeasurable
        (.of_forall fun q ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB q.2) (norm_nonneg _)
    have h1 : ∫ y, (f₂ y : ℂ) * conj (g (π y)) ∂μ =
        ∫ z, (ft₂ z : ℂ) * conj (g z) ∂mZ := by
      have hm_p : Measurable (fun q : Z × Y ↦ (f₂ q.2 : ℂ) * conj (g q.1)) :=
        ((Complex.continuous_ofReal.measurable.comp f₂.continuous.measurable).comp
          measurable_snd).mul
          ((Complex.continuous_conj.measurable.comp hgm).comp measurable_fst)
      have hp1 : ∫ y, (f₂ y : ℂ) * conj (g (π y)) ∂μ =
          ∫ q, (f₂ q.2 : ℂ) * conj (g q.1) ∂(mZ ⊗ₘ η) := by
        rw [hη_dis]
        exact (integral_map (hπ_cont.measurable.prodMk measurable_id').aemeasurable
          hm_p.aestronglyMeasurable).symm
      rw [hp1, Measure.integral_compProd (hcomp_int f₂ f₂.continuous.measurable
        fun y ↦ by rw [← Real.norm_eq_abs]; exact f₂.norm_coe_le_norm y)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [integral_mul_const, integral_complex_ofReal]
    have h2 : ∫ y, (ft₂ (π y) : ℂ) * conj (g (π y)) ∂μ =
        ∫ z, (ft₂ z : ℂ) * conj (g z) ∂mZ := by
      have hm_z : Measurable (fun z : Z ↦ (ft₂ z : ℂ) * conj (g z)) :=
        (Complex.continuous_ofReal.measurable.comp hft₂_meas).mul
          (Complex.continuous_conj.measurable.comp hgm)
      rw [← hπ_map]
      exact (integral_map hπ_cont.measurable.aemeasurable hm_z.aestronglyMeasurable).symm
    have hint_f2 : Integrable (fun y : Y ↦ (f₂ y : ℂ) * conj (g (π y))) μ := by
      have hv1 : MemLp (fun y : Y ↦ (f₂ y : ℂ)) 2 μ :=
        MemLp.of_bound (Complex.continuous_ofReal.comp f₂.continuous).aestronglyMeasurable ‖f₂‖
          (.of_forall fun y ↦ by rw [Complex.norm_real]; exact f₂.norm_coe_le_norm y)
      exact hv1.integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hglp)
    have hint_ft2 : Integrable (fun y : Y ↦ (ft₂ (π y) : ℂ) * conj (g (π y))) μ := by
      have hv2 : MemLp (fun y : Y ↦ (ft₂ (π y) : ℂ)) 2 μ :=
        MemLp.of_bound
          (Complex.continuous_ofReal.measurable.comp
            (hft₂_meas.comp hπ_cont.measurable)).aestronglyMeasurable ‖f₂‖
          (.of_forall fun y ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hft₂_bdd (π y))
      exact hv2.integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hglp)
    have hsub_fn : (fun y : Y ↦ (v y : ℂ) * conj (g (π y))) =
        fun y ↦ (f₂ y : ℂ) * conj (g (π y)) - (ft₂ (π y) : ℂ) * conj (g (π y)) := by
      funext y; simp [v, Complex.ofReal_sub, sub_mul]
    rw [hsub_fn, integral_sub hint_f2 hint_ft2, h1, h2, sub_self]
  have hv_l2 : Tendsto
      (fun k ↦ ∫ w₁,
        (folnerSumAvg (Φ k) (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * v (((m : ℤ) * g) +ᵥ w₁))) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    set M₁ : ℝ := ‖f₁‖ + 1
    have hM₁ : 0 < M₁ := by positivity
    have hw := tendsto_l2_dilated_folnerSumAvg_zero hπ_kron hm hv_meas ⟨2 * ‖f₂‖, hv_bdd⟩
      hv_ortho hΦ_fol (fun _ g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) / M₁) (fun _ g ↦ by
        rw [abs_div, abs_of_pos hM₁]
        have h1 : |f₁ (((ℓ : ℤ) * g) +ᵥ y₀)| ≤ ‖f₁‖ := by
          rw [← Real.norm_eq_abs]; exact f₁.norm_coe_le_norm _
        exact (div_le_one hM₁).mpr (by linarith))
    have hscale := hw.const_mul (M₁ ^ 2)
    rw [mul_zero] at hscale
    refine hscale.congr fun k ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w₁ ↦ ?_)
    have havg : folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * v (((m : ℤ) * g) +ᵥ w₁)) =
        M₁ * folnerSumAvg (Φ k)
          (fun g ↦ (f₁ (((ℓ : ℤ) * g) +ᵥ y₀) / M₁) * v (((m : ℤ) * g) +ᵥ w₁)) := by
      simp only [folnerSumAvg_def, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      have : M₁ ≠ 0 := hM₁.ne'
      field_simp
    dsimp only
    rw [havg, mul_pow]
  have hkron_l2 : Tendsto
      (fun k ↦ ∫ z₁,
        (folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (z₁ + m • abelianKroneckerHom α g)) -
          ∫ s, f₁_ξ s * ft₂ (z₁ + m • s) ∂mZ) ^ 2 ∂mZ)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M₁ : ℝ := ‖f₁‖ + 1
    have hM₁_pos : 0 < M₁ := by positivity
    set δ : ℝ := ε / (12 * M₁ ^ 2)
    have hδ_pos : 0 < δ := by positivity
    have hmem2 : MemLp ft₂ 2 mZ :=
      MemLp.of_bound hft₂_meas.aestronglyMeasurable ‖f₂‖
        (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hft₂_bdd z)
    have hdense2 := ContinuousMap.toLp_denseRange ℝ mZ ℝ (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
    obtain ⟨_, ⟨G, rfl⟩, hG_dist⟩ :=
      Metric.mem_closure_iff.mp (hdense2 (hmem2.toLp ft₂))
        (Real.sqrt δ) (Real.sqrt_pos.mpr hδ_pos)
    rw [dist_eq_norm] at hG_dist
    have hG_l2 : ∫ z, (ft₂ z - G z) ^ 2 ∂mZ ≤ δ := by
      let diffLp : Lp ℝ 2 mZ := hmem2.toLp ft₂ - ContinuousMap.toLp 2 mZ ℝ G
      have hcoe : (diffLp : Z → ℝ) =ᵐ[mZ] fun z ↦ ft₂ z - G z := by
        filter_upwards [Lp.coeFn_sub (hmem2.toLp ft₂) (ContinuousMap.toLp 2 mZ ℝ G),
          hmem2.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (μ := mZ) (𝕜 := ℝ) G]
          with z h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hsq_eq : ∫ z, (ft₂ z - G z) ^ 2 ∂mZ = ‖diffLp‖ ^ 2 := by
        have h1 : ‖diffLp‖ ^ 2 = ∫ z, @inner ℝ ℝ _ (diffLp z) (diffLp z) ∂mZ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        rw [h1]
        refine integral_congr_ae (hcoe.mono fun z hz ↦ ?_)
        dsimp only at hz ⊢
        rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [hsq_eq]
      calc ‖diffLp‖ ^ 2 ≤ (Real.sqrt δ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hG_dist.le 2
        _ = δ := Real.sq_sqrt hδ_pos.le
    have hG_dom : Tendsto
        (fun k ↦ ∫ z₁,
          (folnerSumAvg (Φ k)
            (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * G (z₁ + m • abelianKroneckerHom α g)) -
            ∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ) ^ 2 ∂mZ)
        atTop (𝓝 0) := by
      have hpt : ∀ z₁ : Z,
          Tendsto
            (fun k ↦ (folnerSumAvg (Φ k)
              (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * G (z₁ + m • abelianKroneckerHom α g)) -
              ∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ) ^ 2)
            atTop (𝓝 0) := fun z₁ ↦ by
        let Fz : C(Y × Z, ℝ) := ⟨fun q ↦ f₁ q.1 * G (z₁ + m • q.2),
          (f₁.continuous.comp continuous_fst).mul
            (G.continuous.comp (continuous_const.add ((continuous_nsmul m).comp continuous_snd)))⟩
        have hint_Fz : ∫ q, Fz q ∂μTilde = ∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ := by
          have hm_q : Measurable (fun q : Z × Y ↦ f₁ q.2 * G (z₁ + m • q.1)) :=
            (f₁.continuous.measurable.comp measurable_snd).mul
              (G.continuous.measurable.comp
                ((continuous_const.add (continuous_nsmul m)).measurable.comp measurable_fst))
          have hint_q : Integrable (fun q : Z × Y ↦ f₁ q.2 * G (z₁ + m • q.1)) (mZ ⊗ₘ ξ) :=
            integrable_of_abs_le hm_q (‖f₁‖ * ‖G‖) fun _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact f₁.norm_coe_le_norm _)
                (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
                (abs_nonneg _) (norm_nonneg _)
          have hp : ∫ q, Fz q ∂μTilde = ∫ q, f₁ q.2 * G (z₁ + m • q.1) ∂(mZ ⊗ₘ ξ) := by
            rw [hξ_dis]
            exact (integral_map measurable_swap.aemeasurable hm_q.aestronglyMeasurable).symm
          rw [hp, Measure.integral_compProd hint_q]
          refine integral_congr_ae (.of_forall fun _ ↦ ?_)
          dsimp only
          rw [integral_mul_const]
        have h1 := (hΦ_gen Fz).sub_const (∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ)
        rw [hint_Fz, sub_self] at h1
        have h2 := h1.pow 2
        rwa [show (0 : ℝ) ^ 2 = 0 by ring] at h2
      have hG_int_cont : Continuous (fun z₁ : Z ↦ ∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ) :=
        continuous_of_dominated
          (F := fun z₁ s ↦ f₁_ξ s * G (z₁ + m • s))
          (fun _ ↦ (hf₁_ξ_meas.mul
            (G.continuous.measurable.comp
              (continuous_const.add (continuous_nsmul m)).measurable)).aestronglyMeasurable)
          (fun _ ↦ .of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hf₁_ξ_bdd s)
              (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
              (abs_nonneg _) (norm_nonneg _))
          (integrable_const (‖f₁‖ * ‖G‖))
          (.of_forall fun _ ↦ continuous_const.mul
            (G.continuous.comp (continuous_id.add continuous_const)))
      have hdom := tendsto_integral_of_dominated_convergence
        (F := fun k z₁ ↦ (folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * G (z₁ + m • abelianKroneckerHom α g)) -
          ∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ) ^ 2)
        (fun _ : Z ↦ (2 * ‖f₁‖ * ‖G‖) ^ 2)
        (fun k ↦ (((continuous_folnerSumAvg (Φ k) fun _ _ ↦
          continuous_const.mul
            (G.continuous.comp (continuous_id.add continuous_const))).sub
          hG_int_cont).pow 2).aestronglyMeasurable)
        (integrable_const (μ := mZ) ((2 * ‖f₁‖ * ‖G‖) ^ 2))
        (fun k ↦ .of_forall fun z₁ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb1 : |folnerSumAvg (Φ k)
              (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * G (z₁ + m • abelianKroneckerHom α g))| ≤
              ‖f₁‖ * ‖G‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_folnerSumAvg_le_of_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              fun _ _ ↦ by
                rw [norm_mul]
                exact mul_le_mul (f₁.norm_coe_le_norm _) (G.norm_coe_le_norm _)
                  (norm_nonneg _) (norm_nonneg _)
          have hb2 : |∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ| ≤ ‖f₁‖ * ‖G‖ :=
            abs_integral_prob_le mZ fun s ↦ by
              rw [abs_mul]
              exact mul_le_mul (hf₁_ξ_bdd s)
                (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
                (abs_nonneg _) (norm_nonneg _)
          have hdiff : |folnerSumAvg (Φ k)
              (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * G (z₁ + m • abelianKroneckerHom α g)) -
              ∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ| ≤ 2 * ‖f₁‖ * ‖G‖ := by
            linarith [abs_sub (folnerSumAvg (Φ k)
              (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * G (z₁ + m • abelianKroneckerHom α g)))
              (∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ)]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2)
        (.of_forall hpt)
      simpa using hdom
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hG_dom (ε / 12) (by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hGk := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hGk ⊢
    have hd_bdd : ∀ w : Z, |ft₂ w - G w| ≤ ‖f₂‖ + ‖G‖ := fun w ↦ by
      have hGw : |G w| ≤ ‖G‖ := by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm w
      linarith [abs_sub (ft₂ w) (G w), hft₂_bdd w]
    have hf₁_M : ∀ y : Y, |f₁ y| ≤ M₁ := fun y ↦ by
      have : |f₁ y| ≤ ‖f₁‖ := by rw [← Real.norm_eq_abs]; exact f₁.norm_coe_le_norm y
      linarith
    have herr1 : ∫ z₁,
        (folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) *
            (ft₂ (z₁ + m • abelianKroneckerHom α g) -
              G (z₁ + m • abelianKroneckerHom α g)))) ^ 2 ∂mZ ≤ M₁ ^ 2 * δ := by
      have hpt_le : ∀ z₁ : Z,
          (folnerSumAvg (Φ k)
            (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) *
              (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                G (z₁ + m • abelianKroneckerHom α g)))) ^ 2 ≤
            M₁ ^ 2 * folnerSumAvg (Φ k)
              (fun g ↦ (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                G (z₁ + m • abelianKroneckerHom α g)) ^ 2) := fun z₁ ↦ by
        calc (folnerSumAvg (Φ k)
              (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) *
                (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                  G (z₁ + m • abelianKroneckerHom α g)))) ^ 2
            ≤ folnerSumAvg (Φ k)
                (fun g ↦ (f₁ (((ℓ : ℤ) * g) +ᵥ y₀) *
                  (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                    G (z₁ + m • abelianKroneckerHom α g))) ^ 2) :=
              sq_folnerSumAvg_le (Φ k) _
          _ ≤ folnerSumAvg (Φ k)
                (fun g ↦ M₁ ^ 2 * (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                  G (z₁ + m • abelianKroneckerHom α g)) ^ 2) := by
              refine folnerSumAvg_mono fun g _ ↦ ?_
              rw [mul_pow]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hf₁_M _) 2
          _ = M₁ ^ 2 * folnerSumAvg (Φ k)
                (fun g ↦ (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                  G (z₁ + m • abelianKroneckerHom α g)) ^ 2) := by
              simp [folnerSumAvg_def, Finset.mul_sum, mul_left_comm]
      have hint_g : ∀ g : ℤ,
          Integrable (fun z₁ : Z ↦ (ft₂ (z₁ + m • abelianKroneckerHom α g) -
            G (z₁ + m • abelianKroneckerHom α g)) ^ 2) mZ := fun g ↦
        integrable_of_abs_le
          (((hft₂_meas.sub G.continuous.measurable).comp
            (measurable_add_const _)).pow_const 2)
          ((‖f₂‖ + ‖G‖) ^ 2) fun z₁ ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd _) 2
      have hint_rhs : Integrable
          (fun z₁ : Z ↦ M₁ ^ 2 * folnerSumAvg (Φ k)
            (fun g ↦ (ft₂ (z₁ + m • abelianKroneckerHom α g) -
              G (z₁ + m • abelianKroneckerHom α g)) ^ 2)) mZ := by
        simp only [folnerSumAvg_def, smul_eq_mul]
        exact ((integrable_sum_finset (Φ k) fun g _ ↦ hint_g g).const_mul _).const_mul _
      calc ∫ z₁,
            (folnerSumAvg (Φ k)
              (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) *
                (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                  G (z₁ + m • abelianKroneckerHom α g)))) ^ 2 ∂mZ
          ≤ ∫ z₁, M₁ ^ 2 * folnerSumAvg (Φ k)
              (fun g ↦ (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                G (z₁ + m • abelianKroneckerHom α g)) ^ 2) ∂mZ :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hint_rhs (.of_forall hpt_le)
        _ = M₁ ^ 2 * (((Φ k).card : ℝ)⁻¹ *
              ∑ g ∈ Φ k, ∫ z₁, (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                G (z₁ + m • abelianKroneckerHom α g)) ^ 2 ∂mZ) := by
            simp only [folnerSumAvg_def, smul_eq_mul]
            rw [integral_const_mul, integral_const_mul,
              integral_sum_finset (Φ k)
                (f := fun g z₁ ↦ (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                  G (z₁ + m • abelianKroneckerHom α g)) ^ 2)
                fun g _ ↦ hint_g g]
        _ ≤ M₁ ^ 2 * δ := by
            have htr : ∀ g : ℤ,
                ∫ z₁, (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                  G (z₁ + m • abelianKroneckerHom α g)) ^ 2 ∂mZ =
                  ∫ z, (ft₂ z - G z) ^ 2 ∂mZ := fun g ↦
              integral_add_right_abelianKroneckerHaar α
                (fun z ↦ (ft₂ z - G z) ^ 2) (m • abelianKroneckerHom α g)
            simp_rw [htr, Finset.sum_const, nsmul_eq_mul]
            have hne : ((Φ k).card : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (hΦ_fol.nonempty k).card_ne_zero
            rw [inv_mul_cancel_left₀ hne]
            exact mul_le_mul_of_nonneg_left hG_l2 (sq_nonneg _)
    have herr2 : ∫ z₁,
        (∫ s, f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s)) ∂mZ) ^ 2 ∂mZ ≤ M₁ ^ 2 * δ := by
      have hprod_m : Measurable
          (fun q : Z × Z ↦ M₁ ^ 2 * (ft₂ (q.1 + m • q.2) - G (q.1 + m • q.2)) ^ 2) :=
        measurable_const.mul
          (((hft₂_meas.sub G.continuous.measurable).comp
            (measurable_fst.add
              ((continuous_nsmul m).measurable.comp measurable_snd))).pow_const 2)
      have hprod_i : Integrable
          (fun q : Z × Z ↦ M₁ ^ 2 * (ft₂ (q.1 + m • q.2) - G (q.1 + m • q.2)) ^ 2)
          (mZ.prod mZ) :=
        integrable_of_abs_le hprod_m (M₁ ^ 2 * (‖f₂‖ + ‖G‖) ^ 2) fun q ↦ by
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd _) 2
      have hpt_cs : ∀ z₁ : Z,
          (∫ s, f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s)) ∂mZ) ^ 2 ≤
            ∫ s, M₁ ^ 2 * (ft₂ (z₁ + m • s) - G (z₁ + m • s)) ^ 2 ∂mZ := fun z₁ ↦ by
        have hint_lin : Integrable
            (fun s : Z ↦ f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))) mZ :=
          integrable_of_abs_le
            (hf₁_ξ_meas.mul ((hft₂_meas.sub G.continuous.measurable).comp
              (continuous_const.add (continuous_nsmul m)).measurable))
            (M₁ * (‖f₂‖ + ‖G‖)) fun s ↦ by
              rw [abs_mul]
              exact mul_le_mul (by linarith [hf₁_ξ_bdd s]) (hd_bdd _) (abs_nonneg _) hM₁_pos.le
        have hjensen : (∫ s, |f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))| ∂mZ) ^ 2 ≤
            ∫ s, (f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))) ^ 2 ∂mZ := by
          set c₀ := ∫ s, |f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))| ∂mZ
          have hint_sq0 : Integrable
              (fun s : Z ↦ (f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))) ^ 2) mZ :=
            integrable_of_abs_le
              ((hf₁_ξ_meas.mul ((hft₂_meas.sub G.continuous.measurable).comp
                (continuous_const.add (continuous_nsmul m)).measurable)).pow_const 2)
              ((M₁ * (‖f₂‖ + ‖G‖)) ^ 2) fun s ↦ by
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul]
                exact pow_le_pow_left₀ (by positivity)
                  (mul_le_mul (by linarith [hf₁_ξ_bdd s]) (hd_bdd _) (abs_nonneg _) hM₁_pos.le) 2
          have hvar_nn : 0 ≤ ∫ s,
              (|f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))| - c₀) ^ 2 ∂mZ :=
            integral_nonneg fun _ ↦ sq_nonneg _
          have hexp : ∫ s,
              (|f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))| - c₀) ^ 2 ∂mZ =
              (∫ s, (f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))) ^ 2 ∂mZ) - c₀ ^ 2 := by
            have hfun : (fun s : Z ↦
                (|f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))| - c₀) ^ 2) =
                fun s ↦ (f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))) ^ 2 -
                  (2 * c₀ * |f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))| - c₀ ^ 2) := by
              funext s
              have := sq_abs (f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s)))
              linarith [sq (|f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))| - c₀)]
            have hint_sub0 : Integrable
                (fun s ↦ 2 * c₀ * |f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))| - c₀ ^ 2) mZ :=
              (hint_lin.abs.const_mul (2 * c₀)).sub (integrable_const (c₀ ^ 2))
            rw [hfun, integral_sub hint_sq0 hint_sub0,
              integral_sub (hint_lin.abs.const_mul (2 * c₀)) (integrable_const (c₀ ^ 2)),
              integral_const_mul]
            simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
              one_smul]
            change _ - (2 * c₀ * c₀ - c₀ ^ 2) = _
            ring
          linarith
        have habs_sq : (∫ s, f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s)) ∂mZ) ^ 2 ≤
            (∫ s, |f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s))| ∂mZ) ^ 2 := by
          rw [← sq_abs (∫ s, f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s)) ∂mZ)]
          exact pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2
        refine (habs_sq.trans hjensen).trans ?_
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          (integrable_of_abs_le
            (measurable_const.mul
              (((hft₂_meas.sub G.continuous.measurable).comp
                (continuous_const.add (continuous_nsmul m)).measurable).pow_const 2))
            (M₁ ^ 2 * (‖f₂‖ + ‖G‖) ^ 2) fun s ↦ by
              rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd _) 2)
          (.of_forall fun s ↦ ?_)
        dsimp only
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs (f₁_ξ s)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hf₁_ξ_bdd s]) 2
      calc ∫ z₁, (∫ s, f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s)) ∂mZ) ^ 2 ∂mZ
          ≤ ∫ z₁, ∫ s, M₁ ^ 2 * (ft₂ (z₁ + m • s) - G (z₁ + m • s)) ^ 2 ∂mZ ∂mZ :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
              hprod_i.integral_prod_left (.of_forall hpt_cs)
        _ = ∫ s, ∫ z₁, M₁ ^ 2 * (ft₂ (z₁ + m • s) - G (z₁ + m • s)) ^ 2 ∂mZ ∂mZ :=
            integral_integral_swap hprod_i
        _ ≤ M₁ ^ 2 * δ := by
            have htr : ∀ s : Z,
                ∫ z₁, M₁ ^ 2 * (ft₂ (z₁ + m • s) - G (z₁ + m • s)) ^ 2 ∂mZ =
                  M₁ ^ 2 * ∫ z, (ft₂ z - G z) ^ 2 ∂mZ := fun s ↦ by
              rw [integral_const_mul,
                integral_add_right_abelianKroneckerHaar α
                  (fun z ↦ (ft₂ z - G z) ^ 2) (m • s)]
            simp_rw [htr, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
              one_smul]
            exact mul_le_mul_of_nonneg_left hG_l2 (sq_nonneg _)
    let A_fn : Z → ℝ := fun z₁ ↦
      folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) *
          (ft₂ (z₁ + m • abelianKroneckerHom α g) -
            G (z₁ + m • abelianKroneckerHom α g)))
    let B_fn : Z → ℝ := fun z₁ ↦
      folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * G (z₁ + m • abelianKroneckerHom α g)) -
        ∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ
    let C_fn : Z → ℝ := fun z₁ ↦
      ∫ s, f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s)) ∂mZ
    have hA_int : Integrable (fun z₁ ↦ (A_fn z₁) ^ 2) mZ := by
      have hmA : Measurable A_fn := by
        simp only [A_fn, folnerSumAvg_def, smul_eq_mul]
        exact measurable_const.mul (Finset.measurable_sum (Φ k) fun _ _ ↦
          measurable_const.mul ((hft₂_meas.sub G.continuous.measurable).comp
            (measurable_add_const _)))
      refine integrable_of_abs_le (hmA.pow_const 2) ((M₁ * (‖f₂‖ + ‖G‖)) ^ 2) fun z₁ ↦ ?_
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hbA : |A_fn z₁| ≤ M₁ * (‖f₂‖ + ‖G‖) := by
        rw [← Real.norm_eq_abs]
        exact norm_folnerSumAvg_le_of_le (by positivity) fun _ _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hf₁_M _) (hd_bdd _) (abs_nonneg _) hM₁_pos.le
      exact pow_le_pow_left₀ (abs_nonneg _) hbA 2
    have hB_int : Integrable (fun z₁ ↦ (B_fn z₁) ^ 2) mZ := by
      have hmB : Measurable B_fn :=
        (continuous_folnerSumAvg (Φ k) fun _ _ ↦
          continuous_const.mul
            (G.continuous.comp (continuous_id.add continuous_const))).measurable.sub
          (((hf₁_ξ_meas.comp measurable_snd).mul
            (G.continuous.measurable.comp
              (measurable_fst.add ((continuous_nsmul m).measurable.comp
                measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable)
      refine integrable_of_abs_le (hmB.pow_const 2) ((2 * M₁ * ‖G‖) ^ 2) fun z₁ ↦ ?_
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hb1 : |folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * G (z₁ + m • abelianKroneckerHom α g))| ≤
          M₁ * ‖G‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_folnerSumAvg_le_of_le (by positivity) fun _ _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hf₁_M _) (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
            (abs_nonneg _) hM₁_pos.le
      have hb2 : |∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ| ≤ M₁ * ‖G‖ :=
        abs_integral_prob_le mZ fun s ↦ by
          rw [abs_mul]
          exact mul_le_mul (by linarith [hf₁_ξ_bdd s])
            (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
            (abs_nonneg _) hM₁_pos.le
      have hd : |B_fn z₁| ≤ 2 * M₁ * ‖G‖ := by
        dsimp only [B_fn]
        linarith [abs_sub (folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * G (z₁ + m • abelianKroneckerHom α g)))
          (∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have hC_int : Integrable (fun z₁ ↦ (C_fn z₁) ^ 2) mZ := by
      have hmC : Measurable C_fn :=
        ((hf₁_ξ_meas.comp measurable_snd).mul
          ((hft₂_meas.sub G.continuous.measurable).comp
            (measurable_fst.add ((continuous_nsmul m).measurable.comp
              measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable
      refine integrable_of_abs_le (hmC.pow_const 2) ((M₁ * (‖f₂‖ + ‖G‖)) ^ 2) fun z₁ ↦ ?_
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hdC : |C_fn z₁| ≤ M₁ * (‖f₂‖ + ‖G‖) :=
        abs_integral_prob_le mZ fun s ↦ by
          rw [abs_mul]
          exact mul_le_mul (by linarith [hf₁_ξ_bdd s]) (hd_bdd _) (abs_nonneg _) hM₁_pos.le
      exact pow_le_pow_left₀ (abs_nonneg _) hdC 2
    have h3sq : ∀ z₁ : Z,
        (folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (z₁ + m • abelianKroneckerHom α g)) -
          ∫ s, f₁_ξ s * ft₂ (z₁ + m • s) ∂mZ) ^ 2 ≤
          3 * (A_fn z₁) ^ 2 + 3 * (B_fn z₁) ^ 2 + 3 * (C_fn z₁) ^ 2 := fun z₁ ↦ by
      have hdecomp : folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (z₁ + m • abelianKroneckerHom α g)) -
          ∫ s, f₁_ξ s * ft₂ (z₁ + m • s) ∂mZ =
          A_fn z₁ + B_fn z₁ - C_fn z₁ := by
        dsimp only [A_fn, B_fn, C_fn]
        have havg_sub : folnerSumAvg (Φ k)
            (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) *
              (ft₂ (z₁ + m • abelianKroneckerHom α g) -
                G (z₁ + m • abelianKroneckerHom α g))) =
            folnerSumAvg (Φ k)
              (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (z₁ + m • abelianKroneckerHom α g)) -
              folnerSumAvg (Φ k)
                (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * G (z₁ + m • abelianKroneckerHom α g)) := by
          rw [← folnerSumAvg_sub]
          exact folnerSumAvg_congr fun _ _ ↦ mul_sub _ _ _
        have hint_sub : ∫ s, f₁_ξ s * (ft₂ (z₁ + m • s) - G (z₁ + m • s)) ∂mZ =
            ∫ s, f₁_ξ s * ft₂ (z₁ + m • s) ∂mZ - ∫ s, f₁_ξ s * G (z₁ + m • s) ∂mZ := by
          have hi1 : Integrable (fun s ↦ f₁_ξ s * ft₂ (z₁ + m • s)) mZ :=
            integrable_of_abs_le
              (hf₁_ξ_meas.mul (hft₂_meas.comp
                (continuous_const.add (continuous_nsmul m)).measurable))
              (‖f₁‖ * ‖f₂‖) fun s ↦ by
                rw [abs_mul]
                exact mul_le_mul (hf₁_ξ_bdd s) (hft₂_bdd _) (abs_nonneg _) (norm_nonneg _)
          have hi2 : Integrable (fun s ↦ f₁_ξ s * G (z₁ + m • s)) mZ :=
            integrable_of_abs_le
              (hf₁_ξ_meas.mul (G.continuous.measurable.comp
                (continuous_const.add (continuous_nsmul m)).measurable))
              (‖f₁‖ * ‖G‖) fun s ↦ by
                rw [abs_mul]
                exact mul_le_mul (hf₁_ξ_bdd s)
                  (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
                  (abs_nonneg _) (norm_nonneg _)
          rw [← integral_sub hi1 hi2]
          exact integral_congr_ae (.of_forall fun _ ↦ mul_sub _ _ _)
        rw [havg_sub, hint_sub]
        ring
      rw [hdecomp]
      nlinarith [sq_nonneg (A_fn z₁ - B_fn z₁), sq_nonneg (A_fn z₁ + C_fn z₁),
        sq_nonneg (B_fn z₁ + C_fn z₁)]
    have hint_AB : Integrable (fun z₁ ↦ 3 * (A_fn z₁) ^ 2 + 3 * (B_fn z₁) ^ 2) mZ :=
      (hA_int.const_mul 3).add (hB_int.const_mul 3)
    have hint_sum3 : Integrable
        (fun z₁ ↦ 3 * (A_fn z₁) ^ 2 + 3 * (B_fn z₁) ^ 2 + 3 * (C_fn z₁) ^ 2) mZ :=
      hint_AB.add (hC_int.const_mul 3)
    have hle_tot : ∫ z₁,
        (folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (z₁ + m • abelianKroneckerHom α g)) -
          ∫ s, f₁_ξ s * ft₂ (z₁ + m • s) ∂mZ) ^ 2 ∂mZ ≤
        3 * (∫ z₁, (A_fn z₁) ^ 2 ∂mZ) + 3 * (∫ z₁, (B_fn z₁) ^ 2 ∂mZ) +
          3 * (∫ z₁, (C_fn z₁) ^ 2 ∂mZ) := by
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hint_sum3
        (.of_forall h3sq)).trans_eq ?_
      rw [integral_add hint_AB (hC_int.const_mul 3),
        integral_add (hA_int.const_mul 3) (hB_int.const_mul 3),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hδ_val : M₁ ^ 2 * δ = ε / 12 := by
      dsimp only [δ]; field_simp
    dsimp only [A_fn, B_fn, C_fn] at hle_tot
    linarith [hle_tot, herr1, herr2, hGk, hδ_val]
  have hsum_l2 := (hv_l2.const_mul 2).add (hkron_l2.const_mul 2)
  rw [mul_zero, add_zero] at hsum_l2
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsum_l2
  have hpt_2 : ∀ w₁ : Y,
      (folnerSumAvg (Φ k) (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * f₂ (((m : ℤ) * g) +ᵥ w₁)) -
        ∫ q, f₁ q.1 * f₂ q.2 ∂(ν (π w₁))) ^ 2 ≤
      2 * (folnerSumAvg (Φ k) (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * v (((m : ℤ) * g) +ᵥ w₁))) ^ 2 +
        2 * (folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (π w₁ + m • abelianKroneckerHom α g)) -
          ∫ s, f₁_ξ s * ft₂ (π w₁ + m • s) ∂mZ) ^ 2 := fun w₁ ↦ by
    have hdec : folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * f₂ (((m : ℤ) * g) +ᵥ w₁)) -
        ∫ q, f₁ q.1 * f₂ q.2 ∂(ν (π w₁)) =
        folnerSumAvg (Φ k) (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * v (((m : ℤ) * g) +ᵥ w₁)) +
        (folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (π w₁ + m • abelianKroneckerHom α g)) -
          ∫ s, f₁_ξ s * ft₂ (π w₁ + m • s) ∂mZ) := by
      rw [hν_int_eq (π w₁)]
      have havg : folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * f₂ (((m : ℤ) * g) +ᵥ w₁)) =
          folnerSumAvg (Φ k) (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * v (((m : ℤ) * g) +ᵥ w₁)) +
          folnerSumAvg (Φ k)
            (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (π w₁ + m • abelianKroneckerHom α g)) := by
        rw [← folnerSumAvg_add]
        refine folnerSumAvg_congr fun g _ ↦ ?_
        have hπ_m : π (((m : ℤ) * g) +ᵥ w₁) = π w₁ + m • abelianKroneckerHom α g := by
          rw [hπ_eqv, show (m : ℤ) * g = m • g from (nsmul_eq_mul m g).symm, map_nsmul]
        dsimp only [v]
        rw [hπ_m]
        ring
      rw [havg]
      ring
    rw [hdec]
    nlinarith [sq_nonneg
      (folnerSumAvg (Φ k) (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * v (((m : ℤ) * g) +ᵥ w₁)) -
        (folnerSumAvg (Φ k)
          (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (π w₁ + m • abelianKroneckerHom α g)) -
          ∫ s, f₁_ξ s * ft₂ (π w₁ + m • s) ∂mZ))]
  have hm_kron_z : Measurable (fun z₁ : Z ↦
      (folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (z₁ + m • abelianKroneckerHom α g)) -
        ∫ s, f₁_ξ s * ft₂ (z₁ + m • s) ∂mZ) ^ 2) := by
    have hm1 : Measurable (fun z₁ : Z ↦ folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (z₁ + m • abelianKroneckerHom α g))) := by
      simp only [folnerSumAvg_def, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum (Φ k) fun _ _ ↦
        measurable_const.mul (hft₂_meas.comp (measurable_add_const _)))
    have hm2 : Measurable (fun z₁ : Z ↦ ∫ s, f₁_ξ s * ft₂ (z₁ + m • s) ∂mZ) :=
      ((hf₁_ξ_meas.comp measurable_snd).mul
        (hft₂_meas.comp (measurable_fst.add
          ((continuous_nsmul m).measurable.comp
            measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable
    exact (hm1.sub hm2).pow_const 2
  have hi1 : Integrable (fun w₁ : Y ↦
      2 * (folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * v (((m : ℤ) * g) +ᵥ w₁))) ^ 2) μ := by
    have hm_v1 : Measurable (fun w₁ : Y ↦ folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * v (((m : ℤ) * g) +ᵥ w₁))) := by
      simp only [folnerSumAvg_def, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum (Φ k) fun _ _ ↦
        measurable_const.mul (hv_meas.comp (measurable_const_vadd _)))
    refine integrable_of_abs_le ((hm_v1.pow_const 2).const_mul 2)
      (2 * (2 * ‖f₁‖ * ‖f₂‖) ^ 2) fun w₁ ↦ ?_
    rw [abs_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [← sq_abs]
    have hb : |folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * v (((m : ℤ) * g) +ᵥ w₁))| ≤
        2 * ‖f₁‖ * ‖f₂‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_folnerSumAvg_le_of_le (by positivity) fun g _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |f₁ (((ℓ : ℤ) * g) +ᵥ y₀)| ≤ ‖f₁‖ := by
          rw [← Real.norm_eq_abs]; exact f₁.norm_coe_le_norm _
        calc |f₁ (((ℓ : ℤ) * g) +ᵥ y₀)| * |v (((m : ℤ) * g) +ᵥ w₁)|
            ≤ ‖f₁‖ * (2 * ‖f₂‖) :=
              mul_le_mul h1 (hv_bdd _) (abs_nonneg _) (norm_nonneg _)
          _ = 2 * ‖f₁‖ * ‖f₂‖ := by ring
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hi2 : Integrable (fun w₁ : Y ↦
      2 * (folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (π w₁ + m • abelianKroneckerHom α g)) -
        ∫ s, f₁_ξ s * ft₂ (π w₁ + m • s) ∂mZ) ^ 2) μ := by
    refine integrable_of_abs_le ((hm_kron_z.comp hπ_cont.measurable).const_mul 2)
      (2 * (2 * ‖f₁‖ * ‖f₂‖) ^ 2) fun w₁ ↦ ?_
    rw [abs_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [← sq_abs]
    have hb1 : |folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (π w₁ + m • abelianKroneckerHom α g))| ≤
        ‖f₁‖ * ‖f₂‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_folnerSumAvg_le_of_le (by positivity) fun _ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact f₁.norm_coe_le_norm _)
          (hft₂_bdd _) (abs_nonneg _) (norm_nonneg _)
    have hb2 : |∫ s, f₁_ξ s * ft₂ (π w₁ + m • s) ∂mZ| ≤ ‖f₁‖ * ‖f₂‖ :=
      abs_integral_prob_le mZ fun s ↦ by
        rw [abs_mul]
        exact mul_le_mul (hf₁_ξ_bdd s) (hft₂_bdd _) (abs_nonneg _) (norm_nonneg _)
    have hd : |folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (π w₁ + m • abelianKroneckerHom α g)) -
        ∫ s, f₁_ξ s * ft₂ (π w₁ + m • s) ∂mZ| ≤ 2 * ‖f₁‖ * ‖f₂‖ := by
      linarith [abs_sub (folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (π w₁ + m • abelianKroneckerHom α g)))
        (∫ s, f₁_ξ s * ft₂ (π w₁ + m • s) ∂mZ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hpull_mZ : ∫ w₁,
      (folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (π w₁ + m • abelianKroneckerHom α g)) -
        ∫ s, f₁_ξ s * ft₂ (π w₁ + m • s) ∂mZ) ^ 2 ∂μ =
      ∫ z₁,
      (folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (z₁ + m • abelianKroneckerHom α g)) -
        ∫ s, f₁_ξ s * ft₂ (z₁ + m • s) ∂mZ) ^ 2 ∂mZ := by
    have hmap_int := integral_map (μ := μ) hπ_cont.measurable.aemeasurable
      hm_kron_z.aestronglyMeasurable
    rw [hπ_map] at hmap_int
    exact hmap_int.symm
  have hi12 : Integrable (fun w₁ : Y ↦
      2 * (folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * v (((m : ℤ) * g) +ᵥ w₁))) ^ 2 +
      2 * (folnerSumAvg (Φ k)
        (fun g ↦ f₁ (((ℓ : ℤ) * g) +ᵥ y₀) * ft₂ (π w₁ + m • abelianKroneckerHom α g)) -
        ∫ s, f₁_ξ s * ft₂ (π w₁ + m • s) ∂mZ) ^ 2) μ := hi1.add hi2
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hi12
    (.of_forall hpt_2)).trans_eq ?_
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, hpull_mZ]

/-- **Injective asymmetric orbit limits in ergodic `ℤ`-systems**: for any ergodic compact metric
Borel `ℤ`-system `(X, μ_X)`, Følner sequence `Ψ₀` in `ℤ`, `Ψ₀`-generic point `a ∈ X`, open set
`E ⊆ X` with `0 < μ_X E`, and positive integers `1 ≤ m` and `1 ≤ ℓ`, there exist `x₁, x₂ ∈ X`,
`1 ≤ t ≤ m + ℓ`, and an injective sequence `g : ℕ → ℤ` such that `(t : ℤ) +ᵥ x₂ ∈ E`,
`((ℓ : ℤ) * g i) +ᵥ a → x₁`, and `((m : ℤ) * g i) +ᵥ x₁ → x₂`. -/
theorem exists_injective_asymmetric_orbit_limit {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction ℤ X] [ContinuousConstVAdd ℤ X]
    (μ_X : Measure X) [IsProbabilityMeasure μ_X] [ErgodicVAdd ℤ X μ_X]
    {Ψ₀ : ℕ → Finset ℤ} {a : X} (ha : IsFolnerGeneric μ_X Ψ₀ a)
    {E : Set X} (hEo : IsOpen E) (hμE : 0 < μ_X E) {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    ∃ (x₁ x₂ : X) (t : ℕ) (g : ℕ → ℤ),
      1 ≤ t ∧ t ≤ m + ℓ ∧ Function.Injective g ∧ (t : ℤ) +ᵥ x₂ ∈ E ∧
        Tendsto (fun i ↦ ((ℓ : ℤ) * g i) +ᵥ a) atTop (𝓝 x₁) ∧
        Tendsto (fun i ↦ ((m : ℤ) * g i) +ᵥ x₁) atTop (𝓝 x₂) := by
  classical
  obtain ⟨Y, mY, cY, msY, bY, aY, cvY, μ, α, π, p, Ψ, y₀, hprob, herg, hp_cont, hp_eqv,
    hp_map, hp_y₀, hπ_cont, hπ_eqv, hπ_kron, hΨ_fol, hy₀_gen⟩ :=
    exists_continuous_kronecker_lift μ_X ha
  have : Nonempty Y := ⟨y₀⟩
  let Z := AbelianKroneckerGroup α
  let mZ := abelianKroneckerHaar α
  let z₀ : Z := π y₀
  let E_Y : Set Y := p ⁻¹' E
  have hEY_open : IsOpen E_Y := hEo.preimage hp_cont
  have hμ_EY : 0 < μ E_Y := by
    have hm_eq : μ E_Y = μ_X E := by
      rw [← hp_map, Measure.map_apply hp_cont.measurable hEo.measurableSet]
    rwa [hm_eq]
  obtain ⟨Φ, μTilde, hΦ_fol, hμTilde_prob, hΦ_gen, hμTilde_graph, hμTilde_snd, hμ₀_le⟩ :=
    exists_subgrid_folner_kronecker_limit μ hπ_cont hπ_eqv hΨ_fol hy₀_gen hℓ
  let μ₀ : Measure Y := μTilde.map Prod.fst
  let ρ_μ : Measure (Z × Y) := μ.map (fun y ↦ (π y, y))
  have hρ_μ_fst : ρ_μ.fst = mZ := by
    rw [MeasureTheory.Measure.fst,
      Measure.map_map measurable_fst (hπ_cont.measurable.prodMk measurable_id')]
    exact hπ_kron.map_eq
  let η : Kernel Z Y := ρ_μ.condKernel
  have hη_dis : mZ ⊗ₘ η = ρ_μ := by
    have hd := Measure.disintegrate ρ_μ η
    rwa [hρ_μ_fst] at hd
  let ρ_0 : Measure (Z × Y) := μTilde.map Prod.swap
  have hρ_0_fst : ρ_0.fst = mZ := by
    rw [MeasureTheory.Measure.fst, Measure.map_map measurable_fst measurable_swap]
    exact hμTilde_snd
  let ξ : Kernel Z Y := ρ_0.condKernel
  have hξ_dis : mZ ⊗ₘ ξ = ρ_0 := by
    have hd := Measure.disintegrate ρ_0 ξ
    rwa [hρ_0_fst] at hd
  have hξ_fiber : ∀ᵐ s ∂mZ, ∀ᵐ y ∂(ξ s), π y = z₀ + ℓ • s := by
    have hm_set : MeasurableSet {q : Z × Y | π q.2 = z₀ + ℓ • q.1} :=
      (isClosed_eq (hπ_cont.comp continuous_snd)
        (continuous_const.add ((continuous_nsmul ℓ).comp continuous_fst))).measurableSet
    have hp_ae : ∀ᵐ q ∂ρ_0, π q.2 = z₀ + ℓ • q.1 :=
      (ae_map_iff measurable_swap.aemeasurable
        (p := fun q : Z × Y ↦ π q.2 = z₀ + ℓ • q.1) hm_set).mpr hμTilde_graph
    rw [← hξ_dis] at hp_ae
    exact Measure.ae_ae_of_ae_compProd hp_ae
  let ν : Z → Measure (Y × Y) := fun z₁ ↦
    (mZ ⊗ₘ Kernel.prod ξ
      (η.comap (fun s ↦ z₁ + m • s)
        (continuous_const.add (continuous_nsmul m)).measurable)).snd
  let σ : Measure (Y × Y) :=
    (mZ ⊗ₘ Kernel.prod ξ
      (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
        (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)).snd
  have hσ_fst : σ.map Prod.fst = μ₀ := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA,
      MeasureTheory.Measure.snd_apply (hA.preimage measurable_fst),
      Measure.compProd_apply ((hA.preimage measurable_fst).preimage measurable_snd)]
    have hpre : ∀ s₀ : Z,
        Kernel.prod ξ
          (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
            (continuous_const.add (continuous_nsmul (ℓ + m))).measurable) s₀
          (Prod.fst ⁻¹' A) = ξ s₀ A := fun s₀ ↦ by
      have heq : (Prod.fst ⁻¹' A : Set (Y × Y)) = A ×ˢ Set.univ := by ext q; simp
      rw [heq, Kernel.prod_apply, Kernel.comap_apply, Measure.prod_prod, measure_univ, mul_one]
    change ∫⁻ s₀, Kernel.prod ξ
      (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
        (continuous_const.add (continuous_nsmul (ℓ + m))).measurable) s₀
      (Prod.fst ⁻¹' A) ∂mZ = μ₀ A
    simp_rw [hpre]
    have hξ_snd : (mZ ⊗ₘ ξ).snd = μ₀ := by
      rw [hξ_dis, MeasureTheory.Measure.snd, Measure.map_map measurable_snd measurable_swap]
      rfl
    rw [← hξ_snd, MeasureTheory.Measure.snd_apply hA,
      Measure.compProd_apply (hA.preimage measurable_snd)]
    rfl
  obtain ⟨t, ht1, ht_le, hσ_pos⟩ :=
    exists_shift_dilated_kronecker_coupling_pos μ hπ_cont hπ_eqv ξ η hη_dis z₀ hm hℓ
      hEY_open hμ_EY
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense C(Y, ℝ)
  have hDne : (D ×ˢ D).Nonempty := by
    obtain ⟨d, hd⟩ := hDd.nonempty
    exact ⟨(d, d), hd, hd⟩
  obtain ⟨e, he⟩ := (hDc.prod hDc).exists_eq_range hDne
  let errSeq : ℕ → ℕ → Y → ℝ := fun idx k w₁ ↦
    folnerSumAvg (Φ k) (fun g ↦ (e idx).1 (((ℓ : ℤ) * g) +ᵥ y₀) * (e idx).2 (((m : ℤ) * g) +ᵥ w₁)) -
      ∫ q, (e idx).1 q.1 * (e idx).2 q.2 ∂(ν (π w₁))
  have herr_meas : ∀ idx k, Measurable (errSeq idx k) := fun idx k ↦ by
    have hm1 : Measurable (fun w₁ : Y ↦ folnerSumAvg (Φ k)
        (fun g ↦ (e idx).1 (((ℓ : ℤ) * g) +ᵥ y₀) * (e idx).2 (((m : ℤ) * g) +ᵥ w₁))) :=
      (continuous_folnerSumAvg (Φ k) fun _ _ ↦
        continuous_const.mul ((e idx).2.continuous.comp
          (continuous_const_vadd _))).measurable
    have hm_int : Measurable (fun z₁ : Z ↦ ∫ q, (e idx).1 q.1 * (e idx).2 q.2 ∂(ν z₁)) := by
      let f₁x : Z → ℝ := fun s ↦ ∫ y, (e idx).1 y ∂(ξ s)
      let f₂x : Z → ℝ := fun z ↦ ∫ y, (e idx).2 y ∂(η z)
      have hf₁m : Measurable f₁x :=
        ((e idx).1.continuous.measurable.stronglyMeasurable.integral_kernel (κ := ξ)).measurable
      have hf₂m : Measurable f₂x :=
        ((e idx).2.continuous.measurable.stronglyMeasurable.integral_kernel (κ := η)).measurable
      have heq : (fun z₁ : Z ↦ ∫ q, (e idx).1 q.1 * (e idx).2 q.2 ∂(ν z₁)) =
          fun z₁ ↦ ∫ s, f₁x s * f₂x (z₁ + m • s) ∂mZ :=
        funext (integral_dilated_coupling_prod m ξ η (e idx).1 (e idx).2)
      rw [heq]
      exact ((hf₁m.comp measurable_snd).mul
        (hf₂m.comp (measurable_fst.add
          ((continuous_nsmul m).measurable.comp
            measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable
    exact hm1.sub (hm_int.comp hπ_cont.measurable)
  have herr_int : ∀ idx k, Integrable (fun w₁ ↦ (errSeq idx k w₁) ^ 2) μ := fun idx k ↦ by
    refine integrable_of_abs_le ((herr_meas idx k).pow_const 2)
      ((2 * ‖(e idx).1‖ * ‖(e idx).2‖) ^ 2) fun w₁ ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hb1 : |folnerSumAvg (Φ k)
        (fun g ↦ (e idx).1 (((ℓ : ℤ) * g) +ᵥ y₀) * (e idx).2 (((m : ℤ) * g) +ᵥ w₁))| ≤
        ‖(e idx).1‖ * ‖(e idx).2‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_folnerSumAvg_le_of_le (by positivity) fun _ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact (e idx).1.norm_coe_le_norm _)
          (by rw [← Real.norm_eq_abs]; exact (e idx).2.norm_coe_le_norm _)
          (abs_nonneg _) (norm_nonneg _)
    have hb2 : |∫ q, (e idx).1 q.1 * (e idx).2 q.2 ∂(ν (π w₁))| ≤
        ‖(e idx).1‖ * ‖(e idx).2‖ :=
      abs_integral_prob_le (ν (π w₁)) fun _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact (e idx).1.norm_coe_le_norm _)
          (by rw [← Real.norm_eq_abs]; exact (e idx).2.norm_coe_le_norm _)
          (abs_nonneg _) (norm_nonneg _)
    have hd : |errSeq idx k w₁| ≤ 2 * ‖(e idx).1‖ * ‖(e idx).2‖ := by
      dsimp only [errSeq]
      linarith [abs_sub (folnerSumAvg (Φ k)
        (fun g ↦ (e idx).1 (((ℓ : ℤ) * g) +ᵥ y₀) * (e idx).2 (((m : ℤ) * g) +ᵥ w₁)))
        (∫ q, (e idx).1 q.1 * (e idx).2 q.2 ∂(ν (π w₁)))]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  obtain ⟨φ₂, hφ₂, hae_err⟩ := exists_subseq_ae_tendsto_zero_real errSeq herr_meas herr_int
    fun idx ↦ tendsto_pair_folnerSumAvg_l2 hπ_cont hπ_eqv hπ_kron hΦ_fol hm hΦ_gen ξ η hη_dis
      hξ_dis (e idx).1 (e idx).2
  let Φ' : ℕ → Finset ℤ := Φ ∘ φ₂
  have hΦ'_fol : AddCommGroup.IsFolnerSeq Φ' := hΦ_fol.comp hφ₂
  have hae_gen_pair : ∀ᵐ y₁ ∂μ, ∀ F : C(Y × Y, ℝ),
      Tendsto (fun j ↦ folnerSumAvg (Φ' j) (fun g ↦ F (((ℓ : ℤ) * g) +ᵥ y₀, ((m : ℤ) * g) +ᵥ y₁)))
        atTop (𝓝 (∫ q, F q ∂(ν (π y₁)))) := by
    refine hae_err.mono fun y₁ hy₁ ↦ ?_
    refine tendsto_folnerSumAvg_of_dense_prod (ν := ν (π y₁)) (Ψ := Φ')
      (orb₁ := fun g ↦ ((ℓ : ℤ) * g) +ᵥ y₀) (orb₂ := fun g ↦ ((m : ℤ) * g) +ᵥ y₁)
      hDd fun f hf g hg ↦ ?_
    obtain ⟨idx, hidx⟩ : (f, g) ∈ Set.range e := he ▸ ⟨hf, hg⟩
    have hlim := (hy₁ idx).add_const (∫ q, (e idx).1 q.1 * (e idx).2 q.2 ∂(ν (π y₁)))
    simp only [errSeq, hidx, sub_add_cancel, zero_add] at hlim
    exact hlim
  let BadGen : Set Y := {y₁ : Y | ¬ ∀ F : C(Y × Y, ℝ),
    Tendsto (fun j ↦ folnerSumAvg (Φ' j) (fun g ↦ F (((ℓ : ℤ) * g) +ᵥ y₀, ((m : ℤ) * g) +ᵥ y₁)))
      atTop (𝓝 (∫ q, F q ∂(ν (π y₁))))}
  have hBadGen_μ : μ BadGen = 0 := hae_gen_pair
  obtain ⟨N_bad, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hBadGen_μ
  have hσ_bad_gen : σ (N_bad ×ˢ Set.univ) = 0 := by
    have hpre : (Prod.fst ⁻¹' N_bad : Set (Y × Y)) = N_bad ×ˢ Set.univ := by ext q; simp
    rw [← hpre, ← Measure.map_apply measurable_fst hN_meas, hσ_fst]
    have hle := hμ₀_le N_bad
    rw [smul_apply, hN_null, smul_zero, nonpos_iff_eq_zero] at hle
    exact hle
  have hσ_bad_supp : σ {q : Y × Y | q ∉ (ν (π q.1)).support} = 0 :=
    dilated_kronecker_coupling_support_null hm hℓ z₀ π hπ_cont ξ η hξ_fiber
  have hpos_good : (0 : ℝ≥0∞) < σ ((Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)) \
      ((N_bad ×ˢ Set.univ) ∪ {q : Y × Y | q ∉ (ν (π q.1)).support})) := by
    have hunion_null : σ ((N_bad ×ˢ Set.univ) ∪ {q : Y × Y | q ∉ (ν (π q.1)).support}) = 0 :=
      measure_union_null hσ_bad_gen hσ_bad_supp
    calc (0 : ℝ≥0∞) < σ (Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)) := hσ_pos
      _ ≤ σ ((Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)) \
            ((N_bad ×ˢ Set.univ) ∪ {q : Y × Y | q ∉ (ν (π q.1)).support})) +
          σ ((N_bad ×ˢ Set.univ) ∪ {q : Y × Y | q ∉ (ν (π q.1)).support}) :=
            (measure_mono (Set.subset_sdiff_union _ _)).trans (measure_union_le _ _)
      _ = σ ((Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)) \
            ((N_bad ×ˢ Set.univ) ∪ {q : Y × Y | q ∉ (ν (π q.1)).support})) := by
            rw [hunion_null, add_zero]
  obtain ⟨⟨y₁, y₂⟩, hmem_good⟩ := nonempty_of_measure_ne_zero hpos_good.ne'
  rcases hmem_good with ⟨⟨_, hy₂_t⟩, hnot_bad⟩
  rw [Set.mem_union, not_or] at hnot_bad
  have hy₁_gen : ∀ F : C(Y × Y, ℝ),
      Tendsto (fun j ↦ folnerSumAvg (Φ' j) (fun g ↦ F (((ℓ : ℤ) * g) +ᵥ y₀, ((m : ℤ) * g) +ᵥ y₁)))
        atTop (𝓝 (∫ q, F q ∂(ν (π y₁)))) := by
    by_contra hnot
    exact hnot_bad.1 ⟨hN_sub hnot, trivial⟩
  have hy_supp : (y₁, y₂) ∈ (ν (π y₁)).support := by
    by_contra hnot
    exact hnot_bad.2 hnot
  obtain ⟨g, hg_inj, horb_lim⟩ :=
    exists_injective_tendsto_of_folner_support hΦ'_fol hy₁_gen hy_supp
  have hy₁_lim : Tendsto (fun i ↦ ((ℓ : ℤ) * g i) +ᵥ y₀) atTop (𝓝 y₁) :=
    continuous_fst.tendsto (y₁, y₂) |>.comp horb_lim
  have hy₂_lim : Tendsto (fun i ↦ ((m : ℤ) * g i) +ᵥ y₁) atTop (𝓝 y₂) :=
    continuous_snd.tendsto (y₁, y₂) |>.comp horb_lim
  refine ⟨p y₁, p y₂, t, g, ht1, ht_le, hg_inj, ?_, ?_, ?_⟩
  · have hmem : (t : ℤ) +ᵥ y₂ ∈ p ⁻¹' E := hy₂_t
    rw [Set.mem_preimage, hp_eqv] at hmem
    exact hmem
  · refine (hp_cont.tendsto y₁ |>.comp hy₁_lim).congr fun i ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hp_eqv, hp_y₀]
  · refine (hp_cont.tendsto y₂ |>.comp hy₂_lim).congr fun i ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hp_eqv]

private lemma iterate_vadd_int {X : Type*} [AddAction ℤ X] (c : ℤ) (r : ℕ) (x : X) :
    ((fun y : X ↦ c +ᵥ y)^[r]) x = ((r : ℤ) * c) +ᵥ x := by
  induction r generalizing x with
  | zero => simp [zero_vadd]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, ← add_vadd]
    congr 1
    push_cast
    ring

private lemma exists_strictMono_subseq_of_injOn_infinite {S : Set ℕ} (hS : S.Infinite)
    {f : ℕ → ℕ} (hf_inj : Set.InjOn f S) (hf_pos : ∀ i ∈ S, 1 ≤ f i) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ k : ℕ, ψ k ∈ S) ∧ (∀ k : ℕ, 1 ≤ f (ψ k)) ∧
      StrictMono (fun k ↦ f (ψ k)) := by
  have hstep : ∀ M K : ℕ, ∃ i ∈ S, M < i ∧ K < f i := by
    intro M K
    have hfin1 : ({i : ℕ | i ≤ M} ∩ S).Finite :=
      (Set.finite_le_nat M).subset Set.inter_subset_left
    have hfin2 : ({i : ℕ | i ∈ S ∧ f i ≤ K}).Finite := by
      have himg : (f '' {i : ℕ | i ∈ S ∧ f i ≤ K}).Finite :=
        (Set.finite_le_nat K).subset (by rintro _ ⟨i, hi, rfl⟩; exact hi.2)
      exact himg.of_finite_image (hf_inj.mono fun _ hi ↦ hi.1)
    have hfin : (({i : ℕ | i ≤ M} ∩ S) ∪ {i : ℕ | i ∈ S ∧ f i ≤ K}).Finite :=
      hfin1.union hfin2
    obtain ⟨i, hi_mem, hi_not⟩ := (hS.sdiff hfin).nonempty
    rw [Set.mem_union, not_or] at hi_not
    refine ⟨i, hi_mem, ?_, ?_⟩
    · by_contra! hle; exact hi_not.1 ⟨hle, hi_mem⟩
    · by_contra! hle; exact hi_not.2 ⟨hi_mem, hle⟩
  obtain ⟨i₀, hi₀S, -, -⟩ := hstep 0 0
  let ψ : ℕ → ℕ := fun k ↦ Nat.rec i₀ (fun _ prev ↦ (hstep prev (f prev)).choose) k
  have hψ_succ : ∀ k : ℕ, ψ (k + 1) = (hstep (ψ k) (f (ψ k))).choose := fun _ ↦ rfl
  have hψ_mem : ∀ k : ℕ, ψ k ∈ S := fun k ↦ by
    cases k with
    | zero => exact hi₀S
    | succ m' => exact (hstep (ψ m') (f (ψ m'))).choose_spec.1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hψ_succ]; exact (hstep (ψ k) (f (ψ k))).choose_spec.2.1
  have hfψ_mono : StrictMono (fun k ↦ f (ψ k)) := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hψ_succ]; exact (hstep (ψ k) (f (ψ k))).choose_spec.2.2
  exact ⟨ψ, hψ_mono, hψ_mem, fun k ↦ hf_pos (ψ k) (hψ_mem k), hfψ_mono⟩

/-- **Positive-integer promotion under one-sided return sets**: under the hypotheses of
`MeasureTheory.exists_injective_asymmetric_orbit_limit`, if `0 ≤ z` for every `z : ℤ` satisfying
`z +ᵥ a ∈ E`, then there exist `x₁, x₂ ∈ X` and `1 ≤ t ≤ m + ℓ` such that `(t : ℤ) +ᵥ x₂ ∈ E` and
`(a, x₁, x₂)` is an asymmetric `(ℓ, m)`-Erdős progression under the unit shift
`T x := (1 : ℤ) +ᵥ x`. -/
theorem exists_asymmetricErdosProgression_of_nonneg_returns {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [AddAction ℤ X] [ContinuousConstVAdd ℤ X]
    (μ_X : Measure X) [IsProbabilityMeasure μ_X] [ErgodicVAdd ℤ X μ_X]
    {Ψ₀ : ℕ → Finset ℤ} {a : X} (ha : IsFolnerGeneric μ_X Ψ₀ a)
    {E : Set X} (hEo : IsOpen E) (hμE : 0 < μ_X E) {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (hnonneg : ∀ z : ℤ, z +ᵥ a ∈ E → 0 ≤ z) :
    ∃ (x₁ x₂ : X) (t : ℕ),
      1 ≤ t ∧ t ≤ m + ℓ ∧ (t : ℤ) +ᵥ x₂ ∈ E ∧
        Dynamics.IsAsymmetricErdosProgression (fun x : X ↦ (1 : ℤ) +ᵥ x) ℓ m a x₁ x₂ := by
  obtain ⟨x₁, x₂, t, g, ht1, ht_le, hg_inj, htx₂, hlim1, hlim2⟩ :=
    exists_injective_asymmetric_orbit_limit μ_X ha hEo hμE hm hℓ
  set S_neg : Set ℕ := {i : ℕ | g i ≤ -1}
  have hS_neg_fin : S_neg.Finite := by
    by_contra hS_neg_inf
    rw [Set.not_finite] at hS_neg_inf
    let f_neg : ℕ → ℕ := fun i ↦ (-g i).toNat
    have hf_neg_cast : ∀ i ∈ S_neg, (f_neg i : ℤ) = -g i := fun i hi ↦ by
      have : g i ≤ -1 := hi; exact Int.toNat_of_nonneg (by omega)
    have hf_neg_pos : ∀ i ∈ S_neg, 1 ≤ f_neg i := fun i hi ↦ by
      have hcast := hf_neg_cast i hi; have hgi : g i ≤ -1 := hi; omega
    have hf_neg_inj : Set.InjOn f_neg S_neg := fun i hi j hj heq ↦ by
      have hc1 := hf_neg_cast i hi; have hc2 := hf_neg_cast j hj
      exact hg_inj (by omega)
    obtain ⟨ψ, hψ_mono, hψ_mem, hfψ_pos, hfψ_mono⟩ :=
      exists_strictMono_subseq_of_injOn_infinite hS_neg_inf hf_neg_inj hf_neg_pos
    let S_map : X → X := fun x ↦ (-1 : ℤ) +ᵥ x
    have hS_cont : Continuous S_map := continuous_const_vadd (-1 : ℤ)
    have hprog_neg : Dynamics.IsAsymmetricErdosProgression S_map ℓ m a x₁ x₂ := by
      refine ⟨fun k ↦ f_neg (ψ k), hfψ_mono, hfψ_pos, ?_, ?_⟩
      · refine (hlim1.comp hψ_mono.tendsto_atTop).congr fun k ↦ ?_
        dsimp only [Function.comp_apply, S_map]; rw [iterate_vadd_int]; congr 1
        have hc := hf_neg_cast (ψ k) (hψ_mem k); push_cast; rw [hc]; ring
      · refine (hlim2.comp hψ_mono.tendsto_atTop).congr fun k ↦ ?_
        dsimp only [Function.comp_apply, S_map]; rw [iterate_vadd_int]; congr 1
        have hc := hf_neg_cast (ψ k) (hψ_mem k); push_cast; rw [hc]; ring
    obtain ⟨B, hB_inf, hB_pos, -, hB_pair⟩ :=
      hprog_neg.exists_infinite_orderedDilated_return hS_cont isOpen_univ
        (hEo.preimage (continuous_const_vadd (t : ℤ))) (Set.mem_univ x₁) htx₂
    obtain ⟨b₁, hb₁B⟩ := hB_inf.nonempty
    obtain ⟨b₂, hb₂B, hb₂_gt⟩ := hB_inf.exists_gt (max b₁ t)
    have hb₁_lt_b₂ : b₁ < b₂ := (le_max_left b₁ t).trans_lt hb₂_gt
    have ht_lt_b₂ : t < b₂ := (le_max_right b₁ t).trans_lt hb₂_gt
    have hret := hB_pair b₁ hb₁B b₂ hb₂B hb₁_lt_b₂
    rw [Set.mem_preimage] at hret; dsimp only [S_map] at hret
    rw [iterate_vadd_int, ← add_vadd] at hret
    have hge0 := hnonneg ((t : ℤ) + (((m * b₁ + ℓ * b₂ : ℕ) : ℤ) * (-1 : ℤ))) hret
    have hb₁_ge1 : 1 ≤ b₁ := hB_pos b₁ hb₁B
    have hsum_gt : t < m * b₁ + ℓ * b₂ := by nlinarith
    have hsum_gt_int : (t : ℤ) < ((m * b₁ + ℓ * b₂ : ℕ) : ℤ) := Nat.cast_lt.mpr hsum_gt
    linarith
  have hS_zero_fin : ({i : ℕ | g i = 0}).Finite :=
    Set.Subsingleton.finite fun _ hi _ hj ↦ hg_inj (hi.trans hj.symm)
  have hS_le0_fin : ({i : ℕ | g i ≤ 0}).Finite := by
    refine (hS_neg_fin.union hS_zero_fin).subset fun i hi ↦ ?_
    change g i ≤ 0 at hi
    exact (lt_or_eq_of_le hi).elim (fun _ ↦ Or.inl (by change g i ≤ -1; omega)) Or.inr
  set S_pos : Set ℕ := {i : ℕ | 1 ≤ g i}
  have hS_pos_eq : S_pos = ({i : ℕ | g i ≤ 0})ᶜ := by
    ext i; simp only [S_pos, Set.mem_ofPred_eq, Set.mem_compl_iff]; omega
  have hS_pos_inf : S_pos.Infinite := by
    rw [hS_pos_eq]; refine (Set.infinite_univ.sdiff hS_le0_fin).mono ?_; rintro _ ⟨-, hi⟩; exact hi
  let f_pos : ℕ → ℕ := fun i ↦ (g i).toNat
  have hf_pos_cast : ∀ i ∈ S_pos, (f_pos i : ℤ) = g i := fun i hi ↦ by
    have : 1 ≤ g i := hi; exact Int.toNat_of_nonneg (by omega)
  have hf_pos_ge1 : ∀ i ∈ S_pos, 1 ≤ f_pos i := fun i hi ↦ by
    have hc := hf_pos_cast i hi; have hgi : 1 ≤ g i := hi; omega
  have hf_pos_inj : Set.InjOn f_pos S_pos := fun i hi j hj heq ↦ by
    have hc1 := hf_pos_cast i hi; have hc2 := hf_pos_cast j hj
    exact hg_inj (by omega)
  obtain ⟨ψ, hψ_mono, hψ_mem, hfψ_pos, hfψ_mono⟩ :=
    exists_strictMono_subseq_of_injOn_infinite hS_pos_inf hf_pos_inj hf_pos_ge1
  refine ⟨x₁, x₂, t, ht1, ht_le, htx₂, fun k ↦ f_pos (ψ k), hfψ_mono, hfψ_pos, ?_, ?_⟩
  · refine (hlim1.comp hψ_mono.tendsto_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]; rw [iterate_vadd_int]; congr 1
    have hc := hf_pos_cast (ψ k) (hψ_mem k); push_cast; rw [hc]; ring
  · refine (hlim2.comp hψ_mono.tendsto_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]; rw [iterate_vadd_int]; congr 1
    have hc := hf_pos_cast (ψ k) (hψ_mem k); push_cast; rw [hc]; ring

end ErgodicProgression

end MeasureTheory
