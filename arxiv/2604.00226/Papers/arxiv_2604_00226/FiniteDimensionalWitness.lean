module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_00226.ConstrainedRockafellians
public import Papers.arxiv_2604_00226.CorruptedCalculus
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.FiniteDimensionalLp
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2604_00226.CorruptedOptimality
import Papers.arxiv_2604_00226.CorruptedPullback
import Papers.arxiv_2604_00226.FiniteDimensionalCase
import Papers.arxiv_2604_00226.WeakStrongGamma

/-!
# Section 5.1: Non-Degenerate Joint-Hypothesis Witness

This module constructs an explicit unconditional non-degenerate joint-hypothesis non-vacuity
witness `witness_finiteDimensionalCase` for the Section 5.1 specializations of Antil, Bustos,
Carney, and Venegas (`arXiv:2604.00226v2`, `Preprint.tex`, Section 5.1), simultaneously
instantiating:

* `Papers.«arxiv-2604.00226».compact_embeddings_of_le`,
* `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedObj_finiteDim_of_isBounded`,
* `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedRockafellian_finiteDim`,
* `Papers.«arxiv-2604.00226».\
optimality_conditions_smoothedCorruptedRockafellian_finiteDim_paperDomains`,
* `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedCorruptedRockafellian_finiteDim_paperDomains`.

## Main declarations

* `Papers.«arxiv-2604.00226».witness_finiteDimensionalCase`.
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Non-degenerate joint-hypothesis non-vacuity witness for Section 5.1 -/

section Section51Witness

private lemma injective_simpleEnrichedEmbedCLM {Ξ E W : Type*}
    [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {ιW : W →L[ℝ] Lp E r μ} {S_sub : Submodule ℝ (Lp E r μ)}
    (hinj : Injective ιW) (hdisj : Disjoint (LinearMap.range ιW.toLinearMap) S_sub) :
    Injective (simpleEnrichedEmbedCLM μ r ιW S_sub) := by
  refine (injective_iff_map_eq_zero _).mpr fun ⟨w, v⟩ hzero ↦ ?_
  have hwv : ιW w + (v : Lp E r μ) = 0 := by
    simpa [simpleEnrichedEmbedCLM_apply] using hzero
  have hιw0 : ιW w = 0 := (Submodule.disjoint_def.mp hdisj) (ιW w) ⟨w, rfl⟩
    ((eq_neg_of_add_eq_zero_left hwv) ▸ S_sub.neg_mem v.property)
  have hw0 : w = 0 := hinj (by rw [hιw0, map_zero])
  exact Prod.ext hw0 (Subtype.ext (by rw [hιw0, zero_add] at hwv; exact hwv))

private lemma ae_eval_zero_four_pts {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] {μ : Measure Ξ} (p₀ p₁ p₂ p₃ : Ξ)
    (h0 : 0 < μ {p₀}) (h1 : 0 < μ {p₁}) (h2 : 0 < μ {p₂}) (h3 : 0 < μ {p₃})
    {f : Ξ → E} (hf : ∀ᵐ ξ ∂μ, f ξ = 0) :
    f p₀ = 0 ∧ f p₁ = 0 ∧ f p₂ = 0 ∧ f p₃ = 0 := by
  have hpt : ∀ p, 0 < μ {p} → f p = 0 := fun p hp ↦ by
    by_contra hne
    exact hp.not_ge ((measure_mono (singleton_subset_iff.mpr hne)).trans (le_of_eq (ae_iff.mp hf)))
  exact ⟨hpt p₀ h0, hpt p₁ h1, hpt p₂ h2, hpt p₃ h3⟩

private lemma eucl2_cross_points_ne :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
    let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ)
    p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₀ ≠ p₃ ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have := congrFun (congrArg WithLp.ofLp h) 0; norm_num at this
  · have := congrFun (congrArg WithLp.ofLp h) 0; norm_num at this
  · have := congrFun (congrArg WithLp.ofLp h) 0; norm_num at this
  · have := congrFun (congrArg WithLp.ofLp h) 0; norm_num at this
  · have := congrFun (congrArg WithLp.ofLp h) 0; norm_num at this
  · have := congrFun (congrArg WithLp.ofLp h) 1; norm_num at this

private lemma fourPtCross_measure_props (p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp03 : p₀ ≠ p₃)
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 4 : ℝ≥0∞) • (Measure.dirac p₀ + Measure.dirac p₁ + Measure.dirac p₂ + Measure.dirac p₃)
    let S : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂, p₃}
    μ univ = 1 ∧ μ (S : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 ∧
      (∀ x ∈ S, (1 / 4 : ℝ) ≤ (μ {x}).toReal) ∧ (∀ p ∈ S, 0 < μ {p}) := by
  intro μ S
  have huniv : μ univ = 1 := by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul]
    rw [one_div]; norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hSc : μ (S : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 := by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply, Set.indicator_apply, smul_eq_mul]
    simp [S]
  have hsing : ∀ x ∈ S, μ {x} = 1 / 4 := fun x hx ↦ by
    rcases (by simpa [S] using hx : x = p₀ ∨ x = p₁ ∨ x = p₂ ∨
      x = p₃) with rfl | rfl | rfl | rfl <;>
      simp only [μ, smul_apply, add_apply, Measure.dirac_apply, Set.indicator_apply,
        mem_singleton_iff, Pi.one_apply, smul_eq_mul, hp01, hp02, hp03, hp12, hp13, hp23,
        hp01.symm, hp02.symm, hp03.symm, hp12.symm, hp13.symm, hp23.symm, ↓reduceIte,
        add_zero, zero_add, mul_one]
  exact ⟨huniv, hSc, fun x hx ↦ by rw [hsing x hx]; norm_num [ENNReal.toReal_inv],
    fun p hp ↦ by rw [hsing p hp]; exact ENNReal.div_pos one_ne_zero (by norm_num)⟩

private lemma fourPtCross_eval_injective
    (p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    (hSc : μ ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0)
    (hμ_min : ∀ x ∈ ({p₀, p₁, p₂, p₃} : Finset (EuclideanSpace ℝ (Fin 2))),
      (1 / 4 : ℝ) ≤ (μ {x}).toReal)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    let incl := lpExponentInclCLM (E := ℝ) μ (Fact.out : 1 ≤ r)
    let eval : Lp ℝ r μ →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi fun k : Fin 4 ↦
      (weightedSetIntegralCLM μ ⊤ 1 univ
        (Set.indicator ({![p₀, p₁, p₂, p₃] k} : Set _) fun _ ↦ (1 : ℝ))).comp incl
    Injective eval := by
  intro incl eval
  refine (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
  have hk_val : ∀ k : Fin 4, (incl t : _ → ℝ) (![p₀, p₁, p₂, p₃] k) = 0 := fun k ↦ by
    have hw : MemLp (Set.indicator ({![p₀, p₁, p₂, p₃] k} : Set _) fun _ ↦ (1 : ℝ)) ⊤
        (μ.restrict univ) := memLp_top_of_bound
      ((measurable_const.indicator (measurableSet_singleton _)).aestronglyMeasurable) 1
      (Eventually.of_forall fun ξ ↦ by
        by_cases hmem : ξ ∈ ({![p₀, p₁, p₂, p₃] k} : Set _) <;> simp [hmem])
    have h0 : ∫ ξ, (Set.indicator ({![p₀, p₁, p₂, p₃] k} : Set _) fun _ ↦ (1 : ℝ)) ξ *
        (incl t : _ → ℝ) ξ ∂μ = 0 := by
      have heq := weightedSetIntegralCLM_apply (s := ⊤) (r := 1) hw (incl t)
      rw [Measure.restrict_univ] at heq; exact heq.symm.trans (congrFun ht k)
    have h1 : (fun ξ ↦ (Set.indicator ({![p₀, p₁, p₂, p₃] k} : Set _) fun _ ↦ (1 : ℝ)) ξ *
          (incl t : _ → ℝ) ξ) =
        Set.indicator ({![p₀, p₁, p₂, p₃] k} : Set _) (incl t : _ → ℝ) := by
      ext ξ; by_cases hmem : ξ ∈ ({![p₀, p₁, p₂, p₃] k} : Set _) <;> simp [hmem]
    rw [h1, integral_indicator (measurableSet_singleton _), Measure.restrict_singleton,
      integral_smul_measure, integral_dirac, smul_eq_mul] at h0
    have hmemS : ![p₀, p₁, p₂, p₃] k ∈ ({p₀, p₁, p₂, p₃} : Finset _) := by fin_cases k <;> simp
    have hpos : 0 < (μ {![p₀, p₁, p₂, p₃] k}).toReal := by linarith [hμ_min _ hmemS]
    exact (mul_eq_zero.mp h0).resolve_left hpos.ne'
  refine (injective_lpExponentInclCLM μ (Fact.out : 1 ≤ r)) (Lp.ext ?_)
  have h0z : ((incl (0 : Lp ℝ r μ) : Lp ℝ 1 μ) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℝ 1 μ
  filter_upwards [ae_iff.mpr hSc, h0z] with ξ hξ hzero
  change (incl t : _ → ℝ) ξ = (incl 0 : _ → ℝ) ξ
  rw [hzero]
  rcases (by simpa using hξ : ξ = p₀ ∨ ξ = p₁ ∨ ξ = p₂ ∨ ξ = p₃) with rfl | rfl | rfl | rfl
  · exact hk_val 0
  · exact hk_val 1
  · exact hk_val 2
  · exact hk_val 3

private lemma lsc_coerc_of_injective_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] F) (hL : Injective L) {H : F → ℝ} (hH : PenaltyAssump H) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun w ↦ (H (L w) : EReal)) ∧
      TauCeti.IsNormCoercive (fun w ↦ (H (L w) : EReal)) := by
  refine ⟨TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun w u hu ↦
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH.weakLsc
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ by
        simpa using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (φ.comp L)), ?_⟩
  let e := LinearEquiv.ofInjective L.toLinearMap hL
  have : FiniteDimensional ℝ (LinearMap.range L.toLinearMap) := e.finiteDimensional
  obtain ⟨C, hC_pos, hC⟩ := e.symm.toLinearMap.toContinuousLinearMap.bound
  rw [TauCeti.isNormCoercive_iff]; intro t
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (TauCeti.isNormCoercive_iff.mp hH.coercive t)
  refine isBounded_iff_forall_norm_le.mpr ⟨C * R, fun w hw ↦ ?_⟩
  calc ‖w‖ = ‖e.symm ⟨L w, LinearMap.mem_range_self L.toLinearMap w⟩‖ :=
      congrArg norm (e.symm_apply_apply w).symm
    _ ≤ C * ‖(⟨L w, LinearMap.mem_range_self L.toLinearMap w⟩ : LinearMap.range L.toLinearMap)‖ :=
      hC _
    _ ≤ C * R := mul_le_mul_of_nonneg_left (hR (L w) hw) hC_pos.le

private lemma fourPtCross_disjoint_span_idT
    (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (hp01 : p₀ + p₁ = 0) (hp23 : p₂ + p₃ = 0)
    (hae : ∀ {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
      (∀ᵐ ξ ∂μ, f ξ = 0) → f p₀ = 0 ∧ f p₁ = 0 ∧ f p₂ = 0 ∧ f p₃ = 0)
    {f_e₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_vals : f_e₁ p₀ = 1 ∧ f_e₁ p₁ = 1 ∧ f_e₁ p₂ = -1 ∧ f_e₁ p₃ = -1)
    {e₁ : Lp ℝ 3 μ} (he₁_ae : (e₁ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] f_e₁)
    {idT : Lp (EuclideanSpace ℝ (Fin 2)) 3 μ}
    (hidT_ae : (idT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ] id) :
    let h3 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let ιW : ℝ →L[ℝ] Lp ℝ 3 μ := ContinuousLinearMap.toSpanSingleton ℝ e₁
    let ιWb : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 2)) 3 μ :=
      (lpFinrankEquiv μ 3).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ ιW.comp (ContinuousLinearMap.proj i))
    Disjoint (LinearMap.range ιWb.toLinearMap) (Submodule.span ℝ {idT}) := by
  intro h3 ιW ιWb
  rw [Submodule.disjoint_def]; rintro x ⟨v, rfl⟩ hxS
  rcases Submodule.mem_span_singleton.mp hxS with ⟨a, ha⟩
  let Ξ := EuclideanSpace ℝ (Fin 2)
  let i0 : Fin (Module.finrank ℝ Ξ) := ⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩
  let i1 : Fin (Module.finrank ℝ Ξ) := ⟨1, by rw [finrank_euclideanSpace_fin]; norm_num⟩
  let b0 := Module.finBasis ℝ Ξ i0; let b1 := Module.finBasis ℝ Ξ i1
  have hιWb_ae : (ιWb v : Ξ → Ξ) =ᵐ[μ] fun ξ ↦ (v i0 * f_e₁ ξ) • b0 + (v i1 * f_e₁ ξ) • b1 := by
    change (lpFinrankEquiv μ 3 (fun i ↦ ιW (v i)) : Ξ → Ξ) =ᵐ[μ] _
    rw [lpFinrankEquiv_apply, lpBasisEquiv_apply]
    have hfin : (Finset.univ : Finset (Fin (Module.finrank ℝ Ξ))) = {i0, i1} := by
      ext ⟨i, hi⟩
      have hi2 : i < 2 := by rwa [finrank_euclideanSpace_fin] at hi
      interval_cases i <;> simp [i0, i1]
    have hterm : ∀ i, ((ContinuousLinearMap.toSpanSingleton ℝ (Module.finBasis ℝ Ξ i)).compLpL
        3 μ (ιW (v i)) : Ξ → Ξ) =ᵐ[μ] fun ξ ↦ (v i * f_e₁ ξ) • Module.finBasis ℝ Ξ i := fun i ↦ by
      filter_upwards
        [(ContinuousLinearMap.toSpanSingleton ℝ (Module.finBasis ℝ Ξ i)).coeFn_compLpL
          (p := 3) (μ := μ) (ιW (v i)), Lp.coeFn_smul (v i) e₁, he₁_ae] with ξ h1 h2 h3'
      rw [h1, ContinuousLinearMap.toSpanSingleton_apply,
        show (ιW (v i) : Ξ → ℝ) ξ = (v i • e₁ : Lp ℝ 3 μ) ξ from rfl]
      simp only [Pi.smul_apply, smul_eq_mul] at h2; rw [h2, h3', mul_smul]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (Module.finBasis ℝ Ξ i)).compLpL 3 μ (ιW (v i))),
      ae_all_iff.mpr hterm] with ξ hsum hterms
    rw [hsum, hfin, Finset.sum_pair (by simp [i0, i1, Fin.ext_iff]), hterms, hterms]
  have h_ae : (fun ξ ↦ (v i0 * f_e₁ ξ) • b0 + (v i1 * f_e₁ ξ) • b1 - a • id ξ) =ᵐ[μ] 0 := by
    have hz : ((ιWb v - a • idT : Lp Ξ 3 μ) : Ξ → Ξ) =ᵐ[μ] 0 := by
      have heq : ιWb v - a • idT = 0 := sub_eq_zero.mpr ha.symm
      rw [heq]; exact Lp.coeFn_zero Ξ 3 μ
    filter_upwards [hιWb_ae, Lp.coeFn_smul a idT, hidT_ae,
      Lp.coeFn_sub (ιWb v) (a • idT), hz] with ξ h1 h2 h3' h4 h5
    have h0 := h4.symm.trans h5; simp only [Pi.sub_apply, Pi.smul_apply] at h0 h2
    rw [h1, h2, h3'] at h0; exact h0
  have hpt := hae h_ae
  have hbasis : ∀ (c₀ c₁ : ℝ) (x : Ξ), c₀ • b0 + c₁ • b1 - a • x = 0 →
      c₀ = a * (Module.finBasis ℝ Ξ).repr x i0 ∧ c₁ = a * (Module.finBasis ℝ Ξ).repr x i1 :=
    fun c₀ c₁ x hx ↦ by
      have hx' := congrArg ((Module.finBasis ℝ Ξ).repr) hx
      simp only [map_sub, map_add, map_smul, map_zero] at hx'
      have h0c := congrFun (congrArg DFunLike.coe hx') i0
      have h1c := congrFun (congrArg DFunLike.coe hx') i1
      have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_zero,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b0, b1,
        Module.Basis.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne01, Finsupp.single_eq_of_ne hne01.symm] at h0c h1c
      exact ⟨by linarith, by linarith⟩
  have hc_p0 := hbasis _ _ p₀ hpt.1; have hc_p1 := hbasis _ _ p₁ hpt.2.1
  have hc_p2 := hbasis _ _ p₂ hpt.2.2.1; have hc_p3 := hbasis _ _ p₃ hpt.2.2.2
  simp only [hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2, mul_one,
    mul_neg_one] at hc_p0 hc_p1 hc_p2 hc_p3
  have hv0 : v i0 = 0 := by
    have hr : (Module.finBasis ℝ Ξ).repr (p₀ + p₁) i0 = 0 := by rw [hp01, map_zero]; rfl
    rw [map_add, Finsupp.coe_add, Pi.add_apply] at hr
    have h2v : 2 * v i0 = 0 := calc
      2 * v i0 = v i0 + v i0 := two_mul _
      _ = a * (Module.finBasis ℝ Ξ).repr p₀ i0 + a * (Module.finBasis ℝ Ξ).repr p₁ i0 := by
          rw [← hc_p0.1, ← hc_p1.1]
      _ = a * ((Module.finBasis ℝ Ξ).repr p₀ i0 + (Module.finBasis ℝ Ξ).repr p₁ i0) :=
          (mul_add _ _ _).symm
      _ = 0 := by rw [hr, mul_zero]
    linarith
  have hv1 : v i1 = 0 := by
    have hr : (Module.finBasis ℝ Ξ).repr (p₂ + p₃) i1 = 0 := by rw [hp23, map_zero]; rfl
    rw [map_add, Finsupp.coe_add, Pi.add_apply] at hr
    have h2v : -(2 * v i1) = 0 := calc
      -(2 * v i1) = -v i1 + -v i1 := by ring
      _ = a * (Module.finBasis ℝ Ξ).repr p₂ i1 + a * (Module.finBasis ℝ Ξ).repr p₃ i1 := by
          rw [← hc_p2.2, ← hc_p3.2]
      _ = a * ((Module.finBasis ℝ Ξ).repr p₂ i1 + (Module.finBasis ℝ Ξ).repr p₃ i1) :=
          (mul_add _ _ _).symm
      _ = 0 := by rw [hr, mul_zero]
    linarith
  have hv_zero : v = 0 := by
    ext ⟨i, hi⟩
    have hi2 : i < 2 := by simpa [finrank_euclideanSpace_fin] using hi
    interval_cases i
    · exact hv0
    · exact hv1
  rw [hv_zero, map_zero]

private lemma fourPtCross_sq_assumps :
    let Ξ := EuclideanSpace ℝ (Fin 2)
    let f₀_real : ℝ → ℝ := fun z ↦ z ^ 2
    let f₀ : ℝ → EReal := fun z ↦ (f₀_real z : EReal)
    let g : ℝ → ℝ := fun u ↦ u ^ 2
    let A : Ξ →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
    let B : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let s : Ξ → ℝ → ℝ := fun ξ z ↦ A ξ + B z
    SolutionMapAssump s ∧ ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) := by
  refine ⟨⟨fun z ↦ (innerSL ℝ _).continuous.measurable.add measurable_const, fun hξ hz ↦
      tendsto_toWeakSpace_real_iff.mpr
        (((innerSL ℝ _).continuous.tendsto _).comp hξ |>.add (tendsto_toWeakSpace_real_iff.mp hz))⟩,
    { proper_f₀ := TauCeti.isProper_iff.mpr
        ⟨fun z ↦ EReal.coe_ne_bot (z ^ 2), 0, EReal.coe_ne_top ((0 : ℝ) ^ 2)⟩
      weakLsc_f₀ := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hu ↦
        ((EReal.tendsto_coe.mpr ((continuous_pow 2).continuousAt.tendsto.comp
          (tendsto_toWeakSpace_real_iff.mp hu))).liminf_eq).ge
      weakLsc_g := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hv ↦
        ((EReal.tendsto_coe.mpr ((continuous_pow 2).continuousAt.tendsto.comp
          (tendsto_toWeakSpace_real_iff.mp hv))).liminf_eq).ge }⟩

private lemma fourPtCross_H_opt_props
    (p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    (hSc : μ ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0)
    (hμ_min : ∀ x ∈ ({p₀, p₁, p₂, p₃} : Finset (EuclideanSpace ℝ (Fin 2))),
      (1 / 4 : ℝ) ≤ (μ {x}).toReal) :
    let h3 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let h32 : Fact (1 ≤ ((3 : ℝ≥0∞) / 2)) :=
      ⟨ENNReal.le_div_iff_mul_le (Or.inr (by norm_num)) (Or.inl (by norm_num)) |>.mpr (by norm_num)⟩
    let eval_opt : Lp ℝ ((3 : ℝ≥0∞) / 2) μ →L[ℝ] (Fin 4 → ℝ) :=
      ContinuousLinearMap.pi fun k : Fin 4 ↦
        (weightedSetIntegralCLM μ ⊤ 1 univ
          (Set.indicator ({![p₀, p₁, p₂, p₃] k} : Set _) fun _ ↦ (1 : ℝ))).comp
            (lpExponentInclCLM μ h32.out)
    let incl_tb : Lp (EuclideanSpace ℝ (Fin 2)) 3 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 μ :=
      lpExponentInclCLM μ (by norm_num : (2 : ℝ≥0∞) ≤ 3)
    let H_opt : Lp ℝ ((3 : ℝ≥0∞) / 2) μ × Lp (EuclideanSpace ℝ (Fin 2)) 3 μ → ℝ :=
      fun p ↦ (∑ k : Fin 4, (eval_opt p.1 k) ^ 2) + ‖incl_tb p.2‖ ^ 2
    Differentiable ℝ H_opt ∧
      ∀ p : Lp ℝ ((3 : ℝ≥0∞) / 2) μ × Lp (EuclideanSpace ℝ (Fin 2)) 3 μ, p ≠ 0 → 0 < H_opt p := by
  intro h3 h32 eval_opt incl_tb H_opt
  have : InnerProductSpace ℝ (Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) :=
    MeasureTheory.L2.innerProductSpace
  have heval_inj : Injective eval_opt :=
    fourPtCross_eval_injective p₀ p₁ p₂ p₃ μ hSc hμ_min ((3 : ℝ≥0∞) / 2)
  have h1_diff : Differentiable ℝ (fun t : Lp ℝ ((3 : ℝ≥0∞) / 2) μ ↦ ∑ k : Fin 4,
    (eval_opt t k) ^ 2) :=
    Differentiable.fun_sum fun k _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
        eval_opt).differentiable.pow 2
  refine ⟨(h1_diff.comp differentiable_fst).add
      (Differentiable.norm_sq (𝕜 := ℝ) (incl_tb.differentiable.comp differentiable_snd)),
      fun ⟨t, tb⟩ hp ↦ ?_⟩
  have h1_nn : 0 ≤ ∑ k : Fin 4, (eval_opt t k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases ht0 : t = 0
  · have hincl0 : incl_tb tb ≠ 0 := fun h ↦ hp <| Prod.ext ht0 <|
      injective_lpExponentInclCLM μ (by norm_num : (2 : ℝ≥0∞) ≤ 3) (h.trans (map_zero incl_tb).symm)
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hincl0)]
  · have hne : eval_opt t ≠ 0 := fun h ↦
      ht0 (heval_inj (h.trans (map_zero eval_opt).symm))
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    have hk0 : eval_opt t k ≠ 0 := hk
    have hle : (eval_opt t k) ^ 2 ≤ ∑ j : Fin 4, (eval_opt t j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (eval_opt t j)) (Finset.mem_univ k)
    linarith [sq_pos_of_ne_zero hk0, sq_nonneg ‖incl_tb tb‖]

private lemma fourPtCross_span_const_ne
    (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (hae : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ},
      (∀ᵐ ξ ∂μ, f ξ = 0) →
      let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)
      let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
      let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
      let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ)
      f p₀ = 0 ∧ f p₁ = 0 ∧ f p₂ = 0 ∧ f p₃ = 0)
    {r : ℝ≥0∞} {u : Lp ℝ r μ}
    (hu : (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] (fun _ ↦ 1)) :
    Submodule.span ℝ {u} ≠ ⊥ := fun hbot ↦ by
  have hmem : u = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span rfl)
  have hz : (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    rw [hmem]; exact Lp.coeFn_zero ℝ r μ
  have hpt := hae (hu.symm.trans hz)
  norm_num at hpt

private lemma fourPtCross_disjoint_scalar
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    (hae : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ},
      (∀ᵐ ξ ∂μ, f ξ = 0) →
      let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)
      let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
      let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
      let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ)
      f p₀ = 0 ∧ f p₁ = 0 ∧ f p₂ = 0 ∧ f p₃ = 0)
    {f_e₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_vals :
      let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)
      let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
      let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
      let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ)
      f_e₁ p₀ = 1 ∧ f_e₁ p₁ = 1 ∧ f_e₁ p₂ = -1 ∧ f_e₁ p₃ = -1)
    {e₁ : Lp ℝ 3 μ} (he₁_ae : (e₁ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] f_e₁)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hle : r ≤ 3)
    {u : Lp ℝ r μ} (hu : (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun _ ↦ 1) :
    let h3 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let ιW : ℝ →L[ℝ] Lp ℝ 3 μ := ContinuousLinearMap.toSpanSingleton ℝ e₁
    Disjoint (LinearMap.range ((lpExponentInclCLM μ hle).comp ιW).toLinearMap)
      (Submodule.span ℝ {u}) := by
  intro h3 ιW
  rw [Submodule.disjoint_def]; rintro x ⟨c, rfl⟩ hxS
  rcases Submodule.mem_span_singleton.mp hxS with ⟨a, ha⟩
  have h_ae : (fun ξ ↦ c * f_e₁ ξ - a * 1) =ᵐ[μ] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    have hdiff : ((lpExponentInclCLM μ hle).comp ιW c - a • u : Lp ℝ r μ) = 0 :=
      sub_eq_zero.mpr ha.symm
    have hz : (((lpExponentInclCLM μ hle).comp ιW c - a • u : Lp ℝ r μ) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] 0 := by
      rw [hdiff]; exact Lp.coeFn_zero ℝ r μ
    filter_upwards [coeFn_lpExponentInclCLM μ hle (ιW c), Lp.coeFn_smul c e₁, he₁_ae,
      Lp.coeFn_smul a u, hu, Lp.coeFn_sub ((lpExponentInclCLM μ hle).comp ιW c) (a • u), hz]
      with ξ h1 h2 h3' h4 h5 h6 h7
    have h0 := h6.symm.trans h7
    simp only [ContinuousLinearMap.comp_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at h0 h2 h4
    rw [h1, show (ιW c : EuclideanSpace ℝ (Fin 2) → ℝ) ξ = (c • e₁ : Lp ℝ 3 μ) ξ from rfl,
      h2, h3', h4, h5] at h0
    exact h0
  have hpt := hae h_ae
  have hp0 : c * f_e₁ (WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)) - a * 1 = 0 := hpt.1
  have hp2 : c * f_e₁ (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)) - a * 1 = 0 := hpt.2.2.1
  have hv0 : f_e₁ (WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)) = 1 := hf_vals.1
  have hv2 : f_e₁ (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)) = -1 := hf_vals.2.2.1
  rw [hv0, mul_one] at hp0
  rw [hv2, mul_neg_one] at hp2
  have hc0 : c = 0 := by linarith
  simp [hc0]

private lemma fourPtCross_geom_witness_of_measure
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    (hμ_univ : μ univ = 1)
    (hSc :
      let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)
      let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
      let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
      let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ)
      μ (({p₀, p₁, p₂, p₃} : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0)
    (hμ_min :
      let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)
      let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
      let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
      let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ)
      ∀ x ∈ ({p₀, p₁, p₂, p₃} : Finset (EuclideanSpace ℝ (Fin 2))), (1 / 4 : ℝ) ≤ (μ {x}).toReal)
    (hμ_atom :
      let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)
      let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
      let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
      let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ)
      ∀ p ∈ ({p₀, p₁, p₂, p₃} : Finset (EuclideanSpace ℝ (Fin 2))), 0 < μ {p}) :
    let h3 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let h32 : Fact (1 ≤ ((3 : ℝ≥0∞) / 2)) :=
      ⟨ENNReal.le_div_iff_mul_le (Or.inr (by norm_num)) (Or.inl (by norm_num)) |>.mpr (by norm_num)⟩
    let h32_3 : (3 : ℝ≥0∞) / 2 ≤ 3 :=
      ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)) |>.mpr (by norm_num)
    ∃ (C_linf : ℝ), (∀ (f : Lp ℝ 3 μ), ∀ᵐ ξ ∂μ, |f ξ| ≤ C_linf * ‖f‖) ∧
      ∃ (ρ : Lp ℝ 2 μ) (ρ_opt : Lp ℝ ((3 : ℝ≥0∞) / 2) μ)
        (idT : Lp (EuclideanSpace ℝ (Fin 2)) 3 μ) (ιW : ℝ →L[ℝ] Lp ℝ 3 μ),
        let ιW_2 := (lpExponentInclCLM μ (by norm_num : (2 : ℝ≥0∞) ≤ 3)).comp ιW
        let ιWb : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) →L[ℝ]
            Lp (EuclideanSpace ℝ (Fin 2)) 3 μ :=
          (lpFinrankEquiv μ 3).toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i ↦ ιW.comp (ContinuousLinearMap.proj i))
        let ιW_opt := (lpExponentInclCLM μ h32_3).comp ιW
        (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] (fun _ ↦ 1) ∧
        ρ ∈ probDensitySet μ 2 ∧ ρ_opt ∈ probDensitySet μ ((3 : ℝ≥0∞) / 2) ∧
        (idT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ] id ∧
        IsCompactOperator ιW ∧ Injective ιW ∧
        IsCompactOperator ιW_2 ∧ Injective ιW_2 ∧
        Submodule.span ℝ {ρ} ≠ ⊥ ∧
          Disjoint (LinearMap.range ιW_2.toLinearMap) (Submodule.span ℝ {ρ}) ∧
        Submodule.span ℝ {ρ_opt} ≠ ⊥ ∧
        Disjoint (LinearMap.range ιW_opt.toLinearMap) (Submodule.span ℝ {ρ_opt}) ∧
        IsCompactOperator ιWb ∧ Injective ιWb ∧
        Submodule.span ℝ {idT} ≠ ⊥ ∧
        Disjoint (LinearMap.range ιWb.toLinearMap) (Submodule.span ℝ {idT}) := by
  intro h3 h32 h32_3
  let Ξ := EuclideanSpace ℝ (Fin 2)
  let p₀ : Ξ := WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)
  let p₁ : Ξ := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
  let p₂ : Ξ := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
  let p₃ : Ξ := WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ)
  let S : Finset Ξ := {p₀, p₁, p₂, p₃}
  obtain ⟨hp01, hp02, hp03, hp12, hp13, hp23⟩ := eucl2_cross_points_ne
  have hae_eval_zero : ∀ {E : Type} [NormedAddCommGroup E] {f : Ξ → E},
      (∀ᵐ ξ ∂μ, f ξ = 0) → f p₀ = 0 ∧ f p₁ = 0 ∧ f p₂ = 0 ∧ f p₃ = 0 := fun {E _ f} hf ↦
    ae_eval_zero_four_pts p₀ p₁ p₂ p₃
      (hμ_atom p₀ (Finset.mem_insert_self _ _))
      (hμ_atom p₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      (hμ_atom p₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _))))
      (hμ_atom p₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))))
      hf
  obtain ⟨C_linf, -, hC_linf⟩ := linf_bound_of_discrete_support (E := ℝ) μ 3 (by norm_num) S hSc
    (by norm_num : (0 : ℝ) < 1 / 4) hμ_min
  let ρ : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let ρ_opt : Lp ℝ ((3 : ℝ≥0∞) / 2) μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hρ_ae : (ρ : Ξ → ℝ) =ᵐ[μ] fun _ ↦ 1 := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hρ_opt_ae : (ρ_opt : Ξ → ℝ) =ᵐ[μ] fun _ ↦ 1 := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hρ_P2 : ρ ∈ probDensitySet μ 2 := mem_probDensitySet_iff.mpr
    ⟨hρ_ae.mono fun _ h ↦ h ▸ zero_le_one, (memLp_const (1 : ℝ)).ae_eq hρ_ae.symm,
      (Lp.memLp ρ).integrable (by norm_num),
      by rw [integral_congr_ae hρ_ae, integral_const, Measure.real, hμ_univ]; norm_num⟩
  have hρ_opt_P : ρ_opt ∈ probDensitySet μ ((3 : ℝ≥0∞) / 2) := mem_probDensitySet_iff.mpr
    ⟨hρ_opt_ae.mono fun _ h ↦ h ▸ zero_le_one, (memLp_const (1 : ℝ)).ae_eq hρ_opt_ae.symm,
      (Lp.memLp ρ_opt).integrable h32.out,
      by rw [integral_congr_ae hρ_opt_ae, integral_const, Measure.real, hμ_univ]; norm_num⟩
  have hid_mem : MemLp (id : Ξ → Ξ) 3 μ := MemLp.of_bound aestronglyMeasurable_id 1 <|
    (ae_iff.mpr hSc).mono fun ξ hξ ↦ by
      rcases (by simpa [S] using hξ : ξ = p₀ ∨ ξ = p₁ ∨ ξ = p₂ ∨
        ξ = p₃) with rfl | rfl | rfl | rfl <;>
        · rw [id_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, p₀, p₁, p₂, p₃, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.isValue]; norm_num
  let idT : Lp Ξ 3 μ := hid_mem.toLp id
  have hidT_ae : (idT : Ξ → Ξ) =ᵐ[μ] id := MemLp.coeFn_toLp hid_mem
  let f_e₁ : Ξ → ℝ := fun ξ ↦ if ξ = p₂ ∨ ξ = p₃ then -1 else 1
  have hf_e₁_mem : MemLp f_e₁ 3 μ := MemLp.of_bound
    (Measurable.ite ((measurableSet_singleton p₂).union (measurableSet_singleton p₃))
      measurable_const measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ by dsimp only [f_e₁]; split_ifs <;> norm_num)
  let e₁ : Lp ℝ 3 μ := hf_e₁_mem.toLp f_e₁
  have he₁_ae : (e₁ : Ξ → ℝ) =ᵐ[μ] f_e₁ := MemLp.coeFn_toLp hf_e₁_mem
  have he₁_vals : f_e₁ p₀ = 1 ∧ f_e₁ p₁ = 1 ∧ f_e₁ p₂ = -1 ∧ f_e₁ p₃ = -1 :=
    ⟨ite_eq_right_iff.mpr (by rintro (h | h); exacts [absurd h hp02, absurd h hp03]),
      ite_eq_right_iff.mpr (by rintro (h | h); exacts [absurd h hp12, absurd h hp13]),
      ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl rfl)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr rfl)).elim)⟩
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have hz : (e₁ : Ξ → ℝ) =ᵐ[μ] (0 : Ξ → ℝ) := by rw [h0]; exact Lp.coeFn_zero ℝ 3 μ
    linarith [he₁_vals.1, (hae_eval_zero (he₁_ae.symm.trans hz)).1]
  let ιW : ℝ →L[ℝ] Lp ℝ 3 μ := ContinuousLinearMap.toSpanSingleton ℝ e₁
  have hιW_comp : IsCompactOperator ιW :=
    (isCompactOperator_iff_image_closedBall_subset_compact ιW.toLinearMap zero_lt_one).mpr
      ⟨ιW '' Metric.closedBall (0 : ℝ) 1,
        (isCompact_closedBall (0 : ℝ) 1).image ιW.continuous, subset_rfl⟩
  have hιW_inj : Injective ιW := fun c₁ c₂ h ↦ by
    have hs : (c₁ - c₂) • e₁ = 0 := by
      simpa [ιW, ContinuousLinearMap.toSpanSingleton_apply, sub_smul] using sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right he₁_ne)
  obtain ⟨hιW_2_comp, hιW_2_inj, hιWb_comp, hιWb_inj⟩ :=
    compact_embeddings_of_le (Ξ := Ξ) μ (by norm_num : (2 : ℝ≥0∞) ≤ 3) hιW_comp hιW_inj
  have hS_η_ne : Submodule.span ℝ {idT} ≠ ⊥ := fun hbot ↦ by
    have hmem : idT = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span rfl)
    have hz : (idT : Ξ → Ξ) =ᵐ[μ] (0 : Ξ → Ξ) := by rw [hmem]; exact Lp.coeFn_zero Ξ 3 μ
    have hpt := hae_eval_zero (hidT_ae.symm.trans hz)
    have h0 := congrFun (congrArg WithLp.ofLp hpt.2.1) 0; norm_num [p₁] at h0
  exact ⟨C_linf, hC_linf, ρ, ρ_opt, idT, ιW,
    hρ_ae, hρ_P2, hρ_opt_P, hidT_ae, hιW_comp, hιW_inj, hιW_2_comp, hιW_2_inj,
    fourPtCross_span_const_ne μ (fun hf ↦ hae_eval_zero hf) hρ_ae,
    fourPtCross_disjoint_scalar μ (fun hf ↦ hae_eval_zero hf) he₁_vals he₁_ae
      (by norm_num : (2 : ℝ≥0∞) ≤ 3) hρ_ae,
    fourPtCross_span_const_ne μ (fun hf ↦ hae_eval_zero hf) hρ_opt_ae,
    fourPtCross_disjoint_scalar μ (fun hf ↦ hae_eval_zero hf) he₁_vals he₁_ae h32_3 hρ_opt_ae,
    hιWb_comp, hιWb_inj, hS_η_ne,
    fourPtCross_disjoint_span_idT μ p₀ p₁ p₂ p₃
      (by ext i; fin_cases i <;> simp [p₀, p₁]) (by ext i; fin_cases i <;> simp [p₂, p₃])
      (fun hf ↦ hae_eval_zero hf) he₁_vals he₁_ae hidT_ae⟩

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Section 5.1 on the
2-dimensional 4-point probability space `Ξ = EuclideanSpace ℝ (Fin 2)` with
`μ = (1 / 4) • (δ_{p₀} + δ_{p₁} + δ_{p₂} + δ_{p₃})` supported on
`{![-1, 0], ![1, 0], ![0, 1], ![0, -1]}` and `q = 2 < 3 = q'`: simultaneously instantiates
`compact_embeddings_of_le`, existence of minimizers
(`exists_minimizer_smoothedCorruptedObj_finiteDim_of_isBounded` with no `hg_bdd` hypothesis, and
`exists_minimizer_smoothedCorruptedRockafellian_finiteDim`), first-order optimality conditions on
paper domains (`optimality_conditions_smoothedCorruptedRockafellian_finiteDim_paperDomains` at
conjugate exponent `3 / 2` with `q' = 3` and nontrivial quadratic penalty `H_opt`), and
weak-strong `Γ`-convergence on paper domains
(`weakStrongGamma_smoothedCorruptedRockafellian_finiteDim_paperDomains`), with unified quadratic
loss `g u = u ^ 2` and nontrivial disjoint enrichment subspaces `S_ρ` and `S_η`. -/
theorem witness_finiteDimensionalCase : (
    have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    have : Fact (1 ≤ ((3 : ℝ≥0∞) / 2)) :=
      ⟨ENNReal.le_div_iff_mul_le (Or.inr (by norm_num)) (Or.inl (by norm_num)) |>.mpr
        (by norm_num)⟩
    have h32_3 : (3 : ℝ≥0∞) / 2 ≤ 3 :=
      ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)) |>.mpr (by norm_num)
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
    let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 4 : ℝ≥0∞) • (Measure.dirac p₀ + Measure.dirac p₁ + Measure.dirac p₂ + Measure.dirac p₃)
    have : IsFiniteMeasure μ := ⟨by
      simp only [μ, smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul]
      exact ENNReal.mul_lt_top (by norm_num) (by norm_num)⟩
    IsFiniteMeasure μ ∧ 0 < μ univ ∧
    ∃ (ℙ : Measure (EuclideanSpace ℝ (Fin 2)))
      (ρ : Lp ℝ 2 μ)
      (idT : Lp (EuclideanSpace ℝ (Fin 2)) 3 μ)
      (ιW : ℝ →L[ℝ] Lp ℝ 3 μ)
      (H : Lp ℝ 2 μ × Lp (EuclideanSpace ℝ (Fin 2)) 3 μ → ℝ)
      (H_opt : Lp ℝ ((3 : ℝ≥0∞) / 2) μ × Lp (EuclideanSpace ℝ (Fin 2)) 3 μ → ℝ)
      (ρ_opt : Lp ℝ ((3 : ℝ≥0∞) / 2) μ),
      let ιW_2 : ℝ →L[ℝ] Lp ℝ 2 μ :=
        (lpExponentInclCLM μ (by norm_num : (2 : ℝ≥0∞) ≤ 3)).comp ιW
      let ιWb : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin 2)) 3 μ :=
        (lpFinrankEquiv μ 3).toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i ↦ ιW.comp (ContinuousLinearMap.proj i))
      let ιW_opt : ℝ →L[ℝ] Lp ℝ ((3 : ℝ≥0∞) / 2) μ := (lpExponentInclCLM μ h32_3).comp ιW
      let S_ρ : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ {ρ}
      let S_ρ_opt : Submodule ℝ (Lp ℝ ((3 : ℝ≥0∞) / 2) μ) := Submodule.span ℝ {ρ_opt}
      let S_η : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin 2)) 3 μ) := Submodule.span ℝ {idT}
      let T_ε := LinearMap.range ιW_2.toLinearMap ⊔ S_ρ
      let T_opt := LinearMap.range ιW_opt.toLinearMap ⊔ S_ρ_opt
      let Tb_ε := LinearMap.range ιWb.toLinearMap ⊔ S_η
      let D_t := (T_ε : Set (Lp ℝ 2 μ)) ∩ {t | ρ + t ∈ probDensityLpSet μ 2}
      let D_t_opt := (T_opt : Set (Lp ℝ ((3 : ℝ≥0∞) / 2) μ)) ∩
        {t | ρ_opt + t ∈ probDensityLpSet μ ((3 : ℝ≥0∞) / 2)}
      let D_tb := (Tb_ε : Set (Lp (EuclideanSpace ℝ (Fin 2)) 3 μ))
      let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
      let f₀_real : ℝ → ℝ := fun z ↦ z ^ 2
      let f₀ : ℝ → EReal := fun z ↦ (f₀_real z : EReal)
      let g : ℝ → ℝ := fun u ↦ u ^ 2
      let s : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
        fun ξ z ↦ inner ℝ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) ξ + z
      let θ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
      let ρ_n : ℕ → Lp ℝ 2 μ := fun _ ↦ ρ
      let η_n : ℕ → Lp (EuclideanSpace ℝ (Fin 2)) 3 μ := fun n ↦ idT + ((n : ℝ) + 1)⁻¹ • idT
      IsCompactOperator ιW ∧ Injective ιW ∧
      IsCompactOperator ιW_2 ∧ Injective ιW_2 ∧
      S_ρ ≠ ⊥ ∧ Disjoint (LinearMap.range ιW_2.toLinearMap) S_ρ ∧
      S_ρ_opt ≠ ⊥ ∧ Disjoint (LinearMap.range ιW_opt.toLinearMap) S_ρ_opt ∧
      IsCompactOperator ιWb ∧ Injective ιWb ∧
      S_η ≠ ⊥ ∧ Disjoint (LinearMap.range ιWb.toLinearMap) S_η ∧
      MeasureChangeAssump ℙ μ ∧ (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] rnDensity ℙ μ ∧
      ρ ∈ probDensitySet μ 2 ∧ ρ_opt ∈ probDensitySet μ ((3 : ℝ≥0∞) / 2) ∧
      (idT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ] id ∧
      (∃ pStar ∈ Z_ad ×ˢ (univ : Set ℝ),
        IsMinOn (smoothedCorruptedObj μ 2 3 univ chenMangasarianKernel 1 2 f₀ g s ρ idT)
          (Z_ad ×ˢ (univ : Set ℝ)) pStar) ∧
      (∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tStar ∈ D_t, ∃ tbStar ∈ D_tb,
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ 2 μ) (tb : Lp (EuclideanSpace ℝ (Fin 2)) 3 μ),
          smoothedCorruptedRockafellian μ 2 3 univ chenMangasarianKernel 1 2 1
            f₀ g s ρ idT H D_t D_tb ((zStar, γStar), (tStar, tbStar)) ≤
          smoothedCorruptedRockafellian μ 2 3 univ chenMangasarianKernel 1 2 1
            f₀ g s ρ idT H D_t D_tb ((z, γ), (t, tb))) ∧
      (∀ (p : Lp ℝ ((3 : ℝ≥0∞) / 2) μ × Lp (EuclideanSpace ℝ (Fin 2)) 3 μ),
        p ≠ 0 → 0 < H_opt p) ∧
      (∀ {zStar : ℝ} {γStar : ℝ} {tStar : Lp ℝ ((3 : ℝ≥0∞) / 2) μ}
          {tbStar : Lp (EuclideanSpace ℝ (Fin 2)) 3 μ},
        zStar ∈ Z_ad → tStar ∈ D_t_opt → tbStar ∈ D_tb →
        IsMinOn
          (smoothedCorruptedRockafellian μ ((3 : ℝ≥0∞) / 2) 3 univ chenMangasarianKernel
            1 2 1 f₀ g s ρ_opt idT H_opt D_t_opt D_tb)
          ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar)) →
        (∀ z ∈ Z_ad,
          0 ≤ fderiv ℝ f₀_real zStar (z - zStar) +
            2 * ∫ ξ,
              ((ρ_opt + tStar) ξ) *
                smoothingDeriv chenMangasarianKernel 1 (g (s ((idT + tbStar) ξ) zStar) - γStar) *
                ((clmAdjoint (fderivStateZ μ 3 s idT tbStar zStar)
                  (fderivQoi μ 3 3 g
                    (stateLp μ 3 (fun ξ ↦ s ((idT + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
        ((∫ ξ,
            ((ρ_opt + tStar) ξ) *
              smoothingDeriv chenMangasarianKernel 1
                (g (s ((idT + tbStar) ξ) zStar) - γStar) ∂μ) =
          1 / 2) ∧
        (∀ t ∈ D_t_opt,
          0 ≤ 1 * fderiv ℝ H_opt (tStar, tbStar) (t - tStar, 0) +
            2 * ∫ ξ,
              smoothPosPart chenMangasarianKernel 1 (g (s ((idT + tbStar) ξ) zStar) - γStar) *
                (t - tStar) ξ ∂μ) ∧
        (∀ tb ∈ D_tb,
          0 ≤ 1 * fderiv ℝ H_opt (tStar, tbStar) (0, tb - tbStar) +
            2 * ∫ ξ,
              ((ρ_opt + tStar) ξ) *
                smoothingDeriv chenMangasarianKernel 1 (g (s ((idT + tbStar) ξ) zStar) - γStar) *
                ((clmAdjoint (fderivStateTb μ 3 s idT tbStar zStar)
                  (fderivQoi μ 3 3 g
                    (stateLp μ 3 (fun ξ ↦ s ((idT + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ)) ∧
      TendstoWeakStrongGamma
        (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ 2 3 univ chenMangasarianKernel 1 2
          (θ n) f₀ g s (ρ_n n) (η_n n) H
          ((Submodule.span ℝ {ρ} : Set (Lp ℝ 2 μ)) ∩
            {t | ρ_n n + t ∈ probDensitySet μ 2})
          (Submodule.span ℝ {idT, η_n n} : Set (Lp (EuclideanSpace ℝ (Fin 2)) 3 μ)))
        (smoothedRockafellianOn Z_ad ℙ μ 2 3 chenMangasarianKernel 1 2 f₀ g s)) := by
  have h3 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h32 : Fact (1 ≤ ((3 : ℝ≥0∞) / 2)) :=
    ⟨ENNReal.le_div_iff_mul_le (Or.inr (by norm_num)) (Or.inl (by norm_num)) |>.mpr (by norm_num)⟩
  let Ξ := EuclideanSpace ℝ (Fin 2)
  let p₀ : Ξ := WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)
  let p₁ : Ξ := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
  let p₂ : Ξ := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
  let p₃ : Ξ := WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ)
  let μ : Measure Ξ :=
    (1 / 4 : ℝ≥0∞) • (Measure.dirac p₀ + Measure.dirac p₁ + Measure.dirac p₂ + Measure.dirac p₃)
  have hfin : IsFiniteMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) (by norm_num)⟩
  obtain ⟨hp01, hp02, hp03, hp12, hp13, hp23⟩ := eucl2_cross_points_ne
  obtain ⟨hμ_univ, hSc, hμ_min, hμ_atom⟩ :=
    fourPtCross_measure_props p₀ p₁ p₂ p₃ hp01 hp02 hp03 hp12 hp13 hp23
  have hSc_fin : μ (({p₀, p₁, p₂, p₃} : Finset Ξ) : Set Ξ)ᶜ = 0 := hSc
  obtain ⟨C_linf, hC_linf, ρ, ρ_opt, idT, ιW,
    hρ_ae, hρ_P2, hρ_opt_P, hidT_ae, hιW_comp, hιW_inj, hιW_2_comp, hιW_2_inj,
    hS_ρ_ne, hdisj_2, hS_ρ_opt_ne, hdisj_opt, hιWb_comp, hιWb_inj, hS_η_ne, hdisj_b⟩ :=
    fourPtCross_geom_witness_of_measure μ hμ_univ hSc_fin hμ_min hμ_atom
  let ℙ : Measure Ξ := μ.withDensity (fun _ ↦ 1)
  have hρ_rn : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ := by
    filter_upwards [hρ_ae, Measure.rnDeriv_withDensity μ (measurable_const (a := (1 : ℝ≥0∞)))] with
      ξ h1 h2
    rw [h1, rnDensity_def, h2, ENNReal.toReal_one]
  let ιW_2 := (lpExponentInclCLM μ (by norm_num : (2 : ℝ≥0∞) ≤ 3)).comp ιW
  let ιWb : (Fin (Module.finrank ℝ Ξ) → ℝ) →L[ℝ] Lp Ξ 3 μ :=
    (lpFinrankEquiv μ 3).toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ ιW.comp (ContinuousLinearMap.proj i))
  let L_2 := (simpleEnrichedEmbedCLM μ 2 ιW_2 (Submodule.span ℝ {ρ})).prodMap
    (simpleEnrichedEmbedCLM μ 3 ιWb (Submodule.span ℝ {idT}))
  have hL_2_inj : Injective L_2 :=
    (injective_simpleEnrichedEmbedCLM μ 2 hιW_2_inj hdisj_2).prodMap
      (injective_simpleEnrichedEmbedCLM μ 3 hιWb_inj hdisj_b)
  let H : Lp ℝ 2 μ × Lp Ξ 3 μ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
  have hH_pen : PenaltyAssump H := penaltyAssump_norm_sq.add_prod penaltyAssump_norm_sq
  obtain ⟨hH_lsc, hH_coerc⟩ := lsc_coerc_of_injective_clm L_2 hL_2_inj hH_pen
  have hSc_set : μ ({p₀, p₁, p₂, p₃} : Set Ξ)ᶜ = 0 := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hSc
  obtain ⟨hH_opt_diff, hH_opt_pos⟩ := fourPtCross_H_opt_props p₀ p₁ p₂ p₃ μ hSc_set hμ_min
  let Z_ad : Set ℝ := Icc (-1 : ℝ) 1; let V : Set ℝ := Ioo (-2 : ℝ) 2
  let f₀_real : ℝ → ℝ := fun z ↦ z ^ 2; let f₀ : ℝ → EReal := fun z ↦ (f₀_real z : EReal)
  let g : ℝ → ℝ := fun u ↦ u ^ 2
  let A : Ξ →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
  let B : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let s : Ξ → ℝ → ℝ := fun ξ z ↦ A ξ + B z
  obtain ⟨hs, hfg_sq⟩ := fourPtCross_sq_assumps
  have hdiff_opt : DifferentiabilityAssump μ ((3 : ℝ≥0∞) / 2) 3 3 _ f₀_real g s idT Z_ad V :=
    differentiabilityAssump_sq_of_clm_of_linf_bound μ ((3 : ℝ≥0∞) / 2) 3 ⟨C_linf, hC_linf⟩
      hH_opt_diff isOpen_Ioo (Icc_subset_Ioo (by norm_num) (by norm_num))
      (differentiable_pow 2).differentiableOn A B idT
  let θ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1; let ρ_n : ℕ → Lp ℝ 2 μ := fun _ ↦ ρ
  let η_n : ℕ → Lp Ξ 3 μ := fun n ↦ idT + ((n : ℝ) + 1)⁻¹ • idT
  have hθ : Tendsto θ atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hpen : Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0) := by
    have heq : (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) =
        fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ‖idT‖ ^ 2 := by
      ext n; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsub_idT : idT - (idT + ((n : ℝ) + 1)⁻¹ • idT) = -(((n : ℝ) + 1)⁻¹ • idT) := by
        abel
      simp only [θ, ρ_n, η_n, sub_self, H, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, hsub_idT, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow]
      field_simp [hpos.ne']
    rw [heq]; simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (‖idT‖ ^ 2)
  have hμ_pos : 0 < μ univ := by rw [hμ_univ]; exact zero_lt_one
  refine ⟨hfin, hμ_pos, ℙ, ρ, idT, ιW, H, _, ρ_opt, hιW_comp,
    hιW_inj, hιW_2_comp, hιW_2_inj, hS_ρ_ne, hdisj_2, hS_ρ_opt_ne, hdisj_opt,
    hιWb_comp, hιWb_inj, hS_η_ne, hdisj_b, ⟨inferInstance, withDensity_absolutelyContinuous μ _⟩,
    hρ_rn, hρ_P2, hρ_opt_P, hidT_ae,
    exists_minimizer_smoothedCorruptedObj_finiteDim_of_isBounded (q' := 3)
      smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num : (1 : ℝ) < 2)
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ))
      (nonempty_Icc.mpr (by norm_num)) isClosed_Icc (convex_Icc (-1 : ℝ) 1)
      (Metric.isBounded_Icc (-1 : ℝ) 1) hs hfg_sq
      (probDensitySet_subset_probDensityLpSet μ 2 hρ_P2) idT,
    exists_minimizer_smoothedCorruptedRockafellian_finiteDim (by norm_num)
      (by norm_num) smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num : (1 : ℝ) < 2)
      zero_lt_one (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ))
      (nonempty_Icc.mpr (by norm_num)) isClosed_Icc (convex_Icc (-1 : ℝ) 1)
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ)) hs hfg_sq
      (Or.inl (Metric.isBounded_Icc (-1 : ℝ) 1)) ⟨0, fun u ↦ sq_nonneg u⟩
      (probDensitySet_subset_probDensityLpSet μ 2 hρ_P2) idT hιW_2_comp _ hιWb_comp _
      (fun w ↦ hH_pen.nonneg (L_2 w)) hH_lsc hH_coerc,
    hH_opt_pos, fun {zStar γStar tStar tbStar} hzStar htStar htbStar hmin ↦ ?_,
    weakStrongGamma_smoothedCorruptedRockafellian_finiteDim_paperDomains
      smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ))
      isClosed_Icc (convex_Icc (-1 : ℝ) 1) hs hfg_sq hθ hρ_rn hρ_P2 hidT_ae
      (fun _ ↦ Submodule.subset_span rfl) (fun _ ↦ Submodule.subset_span rfl)
      (fun _ ↦ Submodule.subset_span (Set.mem_insert _ _))
      (fun n ↦ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) hH_pen hpen⟩
  have : ENNReal.HolderTriple 3 ((3 : ℝ≥0∞) / 2) 1 := ⟨by
    rw [ENNReal.inv_div (Or.inr (by norm_num)) (Or.inl (by norm_num)), ← one_div,
      ← ENNReal.add_div, show (1 + 2 : ℝ≥0∞) = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num), inv_one]⟩
  exact optimality_conditions_smoothedCorruptedRockafellian_finiteDim_paperDomains
    (ENNReal.div_ne_top (by norm_num) (by norm_num)) smoothingKernelAssump_chenMangasarian
    zero_lt_one (by norm_num) (convex_Icc (-1 : ℝ) 1) _ _ hdiff_opt hzStar htStar htbStar
    (fun _ _ ↦ rfl) hmin

end Section51Witness

end Papers.arxiv_2604_00226
