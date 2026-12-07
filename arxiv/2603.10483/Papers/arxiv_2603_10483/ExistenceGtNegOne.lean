module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2603_10483.ConeMarginShrink
import Papers.arxiv_2603_10483.DiscreteApproximation
public import Papers.arxiv_2603_10483.DiscreteGtNegOne

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Order.Compact

/-!
# Existence of Weak Solutions for $-1 < \kappa < 0$

This module formalizes the existence theorems for the near-field refraction problem with loss of
energy in the regime $-1 < \kappa < 0$ from Section 6.2 (`Theorem 6.2`) and Section 1
(`Theorem 1.2`) of Feida Jiang and Haokun Sui, *Near Field Refraction Problem With Loss of
Energy in Negative Refractive Index Material*, `arXiv:2603.10483v1`, together with a concrete
non-degenerate $\mathbb{R}^3$ witness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_10483.thm6_2_discrete_existence_gt_neg_one`: existence of discrete
  polyhedral-oval weak solutions for finite sums of Dirac masses (`Theorem 6.2`), with exact
  off-anchor energy matching and strict energy surplus at $P_0$.
* `Papers.arxiv_2603_10483.thm1_2_existence_gt_neg_one_with_anchor`,
  `Papers.arxiv_2603_10483.thm1_2_existence_gt_neg_one`: existence of weak solutions for general
  finite Borel measures on $\overline{D}$ (`Theorem 1.2`) directly under `(B4)`, `(B5)`, and
  Fresnel non-degeneracy via cone-radius shrinking (`exists_shrunk_r_strict_or_margin_gt_neg_one`).
* `Papers.arxiv_2603_10483.thm1_2_existence_gt_neg_one_with_anchor_of_hmargin`,
  `Papers.arxiv_2603_10483.thm1_2_existence_gt_neg_one_of_hmargin`: weak-solution existence under
  the refracted-ray margin `(2.7)` directly without shrinking $r_0$.
* `Papers.arxiv_2603_10483.nonvacuity_thm1_2_R3`: concrete non-degenerate $\mathbb{R}^3$
  witness jointly satisfying all admissibility, Fresnel, margin, and non-triviality hypotheses.

## Source correspondence

* `Theorem 6.2`: `thm6_2_discrete_existence_gt_neg_one`.
* `Theorem 1.2`: `thm1_2_existence_gt_neg_one_with_anchor`, `thm1_2_existence_gt_neg_one` (and
  `*_of_hmargin`).
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Discrete Dirac-sum evaluation and single-oval helper -/

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (ω : Set α) :
    (∑ j ∈ s, μ j) ω = ∑ j ∈ s, μ j ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma diracSum_toReal_apply {n m : ℕ} (P : Fin m → EuclideanSpace ℝ (Fin n))
    (g : Fin m → ℝ) (hg : ∀ j, 0 ≤ g j)
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : MeasurableSet ω) :
    ((∑ j : Fin m, ENNReal.ofReal (g j) • Measure.dirac (P j)) ω).toReal =
      ∑ j : Fin m, @ite ℝ (P j ∈ ω) (Classical.propDecidable _) (g j) 0 := by
  classical
  rw [measure_finset_sum_apply]
  have hterm : ∀ j : Fin m,
      (ENNReal.ofReal (g j) • Measure.dirac (P j)) ω =
        if P j ∈ ω then ENNReal.ofReal (g j) else 0 := by
    intro j
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' (P j) hω]
    by_cases hj : P j ∈ ω
    · simp [hj]
    · simp [hj]
  have hfin : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (ENNReal.ofReal (g j) • Measure.dirac (P j)) ω ≠ ⊤ := by
    intro j _
    rw [hterm j]
    split_ifs <;> simp
  rw [ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm j]
  split_ifs with hj
  · exact ENNReal.toReal_ofReal (hg j)
  · rfl

private lemma diracSum_ne_top {n m : ℕ} (P : Fin m → EuclideanSpace ℝ (Fin n))
    (g : Fin m → ℝ) {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : MeasurableSet ω) :
    (∑ j : Fin m, ENNReal.ofReal (g j) • Measure.dirac (P j)) ω ≠ ⊤ := by
  classical
  rw [measure_finset_sum_apply]
  refine ENNReal.sum_ne_top.mpr fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' (P j) hω]
  by_cases hj : P j ∈ ω <;> simp [hj]

private lemma exists_supporting_index_discreteGtNegOne {n m : ℕ} [NeZero m] (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hP_mem : ∀ j, P j ∈ closure D) (hb₁ : ∀ j, κ * ‖P j‖ < b j) (hb₂ : ∀ j, b j < ‖P j‖)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ j : Fin m,
      P j ∈ refractorMapGtNegOne κ Ω D (discreteRefractorProfileGtNegOne κ P b) x := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i ↦ ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) (P i) (b i))
  refine ⟨j, mem_refractorMapGtNegOne_iff.mpr ⟨hP_mem j, b j, ?_⟩⟩
  rw [isSupportingOvalGtNegOne_iff]
  exact ⟨hb₁ j, hb₂ j, fun y _ ↦ by
    rw [discreteRefractorProfileGtNegOne_def]; exact Finset.inf'_le _ (Finset.mem_univ j),
    by rw [discreteRefractorProfileGtNegOne_def, hj]⟩

private lemma discreteRefractor_supporting_at_unique_index {n m : ℕ} [NeZero m]
    {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hP_mem : ∀ j, P j ∈ closure D) (hP_inj : Function.Injective P)
    (hb₁ : ∀ j, κ * ‖P j‖ < b j) (hb₂ : ∀ j, b j < ‖P j‖)
    (hb0 : b 0 ≤ κ * ‖P 0‖ + r₀ * (1 + κ))
    {j : Fin m} {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : x ∈ traceMapGtNegOne κ Ω D (discreteRefractorProfileGtNegOne κ P b) {P j} \
      refractorSingularSet Ω (discreteRefractorProfileGtNegOne κ P b)) :
    IsSupportingOvalGtNegOne κ Ω (discreteRefractorProfileGtNegOne κ P b) x (P j) (b j) := by
  set ρ := discreteRefractorProfileGtNegOne κ P b
  have hρ := (discreteRefractorProfileGtNegOne_isNearFieldRefractor hadm hP_mem hb₁ hb₂ hb0).2.2
  rcases mem_traceMapGtNegOne_iff.mp hx.1 with ⟨hx_cl, Q, hQ, hQ_map⟩
  rw [Set.mem_singleton_iff] at hQ
  subst hQ
  obtain ⟨i, -, hi_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun l ↦ ovalProfileGtNegOne κ x.1 (P l) (b l))
  have hsupp_i : IsSupportingOvalGtNegOne κ Ω ρ x (P i) (b i) := by
    rw [isSupportingOvalGtNegOne_iff]
    refine ⟨hb₁ i, hb₂ i, fun y _ ↦ ?_, ?_⟩
    · dsimp [ρ]; rw [discreteRefractorProfileGtNegOne_def]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    · dsimp [ρ]; rw [discreteRefractorProfileGtNegOne_def, hi_eq]
  have hi_map : P i ∈ refractorMapGtNegOne κ Ω D ρ x :=
    mem_refractorMapGtNegOne_iff.mpr ⟨hP_mem i, b i, hsupp_i⟩
  have hij : i = j := hP_inj <|
    subsingleton_refractorMapGtNegOne_of_notMem_singularSet hadm hρ ⟨hx_cl, hx.2⟩ hi_map hQ_map
  exact hij ▸ hsupp_i

private lemma singleOvalGtNegOne_solution {n : ℕ}
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P₀ : EuclideanSpace ℝ (Fin n)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hμ_fin : μ (closure D) ≠ ⊤)
    (h_int_ge : ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ → (μ (closure D)).toReal ≤
        ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hP₀_mem : P₀ ∈ closure D) (hμ_diff : μ (closure D \ {P₀}) = 0) :
    let b₁ := κ * ‖P₀‖ + r₀ * (1 + κ)
    let ρ := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P₀ b₁
    IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ ∧
      ∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω → P₀ ∉ ω →
        refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω = (μ ω).toReal := by
  intro b₁ ρ
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, hκ₁, hκ₀, _, _, _, _, _, _, _, _, _, hr₀_pos, -⟩
  have h1pk : 0 < 1 + κ := by linarith
  have h1mk : 0 < 1 - κ := by linarith
  have hb₁_lb : κ * ‖P₀‖ < b₁ := by dsimp [b₁]; nlinarith
  have hb₁_lt : b₁ < ‖P₀‖ :=
    (ovalGtNegOne_threshold_bounds hadm hP₀_mem hP₀_mem hb₁_lb le_rfl).1
  have hρ_bounds : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < ρ x ∧ ρ x ≤ r₀ := fun x ↦ by
    have hmin := ovalProfileGtNegOne_ge_min hκ₁ hκ₀ hb₁_lb hb₁_lt x.2
    have hmax := ovalProfileGtNegOne_le_max hκ₁ hκ₀ hb₁_lb hb₁_lt x.2
    have hlb : 0 < (b₁ - κ * ‖P₀‖) / (1 - κ) := div_pos (by linarith) h1mk
    have hub : (b₁ - κ * ‖P₀‖) / (1 + κ) = r₀ := by
      dsimp [b₁]; field_simp [h1pk.ne']; ring
    exact ⟨hlb.trans_le hmin, hmax.trans_eq hub⟩
  have hsupp_all : ∀ x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      IsSupportingOvalGtNegOne κ Ω ρ x₀ P₀ b₁ := fun x₀ ↦
    isSupportingOvalGtNegOne_iff.mpr ⟨hb₁_lb, hb₁_lt, fun _ _ ↦ le_rfl, rfl⟩
  have hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ :=
    isNearFieldRefractorGtNegOne_iff.mpr
      ⟨fun x _ ↦ hρ_bounds x, fun x₀ _ ↦ ⟨P₀, hP₀_mem, b₁, hsupp_all x₀⟩⟩
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  have hnull := measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ
  have h_off : ∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω → P₀ ∉ ω →
      refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω = (μ ω).toReal :=
    fun ω hω_sub _ hP₀_not ↦ by
    have hμ_zero : μ ω = 0 := measure_mono_null
      (fun y hy ↦ Set.mem_sdiff_of_mem (hω_sub hy)
        (fun h ↦ hP₀_not ((Set.mem_singleton_iff.mp h : y = P₀) ▸ hy))) hμ_diff
    have hsub_sing : traceMapGtNegOne κ Ω D ρ ω ⊆ refractorSingularSet Ω ρ := fun x hx ↦ by
      by_contra hx_nsing
      rcases mem_traceMapGtNegOne_iff.mp hx with ⟨hx_cl, Q, hQω, hQ_map⟩
      have hQP := subsingleton_refractorMapGtNegOne_of_notMem_singularSet hadm hρ
        ⟨hx_cl, hx_nsing⟩ hQ_map (mem_refractorMapGtNegOne_iff.mpr ⟨hP₀_mem, b₁, hsupp_all x⟩)
      exact hP₀_not (hQP ▸ hQω)
    rw [refractorMeasureValGtNegOne_def,
      setIntegral_measure_zero _ (measure_mono_null hsub_sing hnull), hμ_zero, ENNReal.toReal_zero]
  refine ⟨(isWeakSolutionGtNegOne_def κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ).mpr
    ⟨hρ, fun ω hω_sub hω_meas ↦ ?_⟩, h_off⟩
  have hμω_fin : μ ω ≠ ⊤ := ne_top_of_le_ne_top hμ_fin (measure_mono hω_sub)
  by_cases hP₀_mem_ω : P₀ ∈ ω
  · have hμ_le : (μ ω).toReal ≤ (μ (closure D)).toReal :=
      ENNReal.toReal_mono hμ_fin (measure_mono hω_sub)
    have hmono : refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P₀} ≤
        refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω :=
      refractorMeasureValGtNegOne_mono hadm hρ hz₁ hz₂ hA hf_int hf_nn
        (measurableSet_singleton _) hω_meas (singleton_subset_iff.mpr hP₀_mem_ω)
    have htrace_P₀ : traceMapGtNegOne κ Ω D ρ {P₀} = closure Ω := by
      ext x
      simp only [mem_traceMapGtNegOne_iff, mem_singleton_iff, exists_eq_left,
        mem_refractorMapGtNegOne_iff]
      exact ⟨And.left, fun hx ↦ ⟨hx, hP₀_mem, b₁, hsupp_all x⟩⟩
    rw [refractorMeasureValGtNegOne_def, htrace_P₀] at hmono
    exact (ENNReal.ofReal_toReal hμω_fin).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hμ_le.trans ((h_int_ge ρ hρ).trans hmono)))
  · exact le_of_eq (by rw [h_off ω hω_sub hω_meas hP₀_mem_ω, ENNReal.ofReal_toReal hμω_fin])

/-! ### Section 2: Discrete existence (`Theorem 6.2`) -/

private lemma thm6_2_core_gt_neg_one {n m : ℕ} [NeZero m]
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp b₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P : Fin m → EuclideanSpace ℝ (Fin n)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {g : Fin m → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hm : 2 ≤ m) (hP_mem : ∀ j, P j ∈ closure D) (hP_inj : Function.Injective P)
    (hg_pos : ∀ j, 0 < g j) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (h_strict_or_margin :
      (∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
        IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ →
        ∑ j : Fin m, g j <
          ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∨
      ∃ ε > 0,
        (∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
          κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
            ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
              (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ) ∧
        ∑ j : Fin m, g j ≤
          (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
            ∫ x in closure Ω, f x
              ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hb₁_lb : κ * ‖P 0‖ < b₁) (hb₁_ub : b₁ ≤ κ * ‖P 0‖ + r₀ * (1 + κ)) :
    ∃ b : Fin m → ℝ,
      let ρ := discreteRefractorProfileGtNegOne κ P b
      b 0 = b₁ ∧
        (∀ j, κ * ‖P j‖ < b j ∧ b j ≤ (τ - κ) * ‖P j‖) ∧
        (∀ x ∈ closure Ω,
          (1 + κ) / (1 - κ) ^ 2 * (b₁ - κ * ‖P 0‖) ≤ ρ x ∧ ρ x ≤ r₀) ∧
        IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ ∧
        (∀ j ≠ 0,
          refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P j} = g j) ∧
        g 0 < refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P 0} ∧
        let μ_disc := ∑ j : Fin m, ENNReal.ofReal (g j) • Measure.dirac (P j)
        IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ_disc ρ ∧
          (∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω → P 0 ∉ ω →
            refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω = (μ_disc ω).toReal) := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨hn, hκ₁, hκ₀, -, -, -, -, -, -, _, _, _, hr₀_pos, -⟩
  obtain ⟨hdist_pos, _, hP_bounds⟩ := infDist_zero_closure_pos_of_admissibleGtNegOne hadm
  have h1pk : 0 < 1 + κ := by linarith
  have h1mk : 0 < 1 - κ := by linarith
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  let δ_lo : Fin m → ℝ := fun j ↦ ovalLowerBoxBoundGtNegOne κ (P 0) (P j) b₁
  let δ_hi : Fin m → ℝ := fun j ↦ (τ - κ) * ‖P j‖
  have hthresh : ∀ j : Fin m, b₁ < ‖P 0‖ ∧ κ * ‖P j‖ < δ_lo j ∧
      δ_lo j < ovalMinThresholdGtNegOne κ (P 0) (P j) b₁ ∧
      ovalMinThresholdGtNegOne κ (P 0) (P j) b₁ < δ_hi j ∧ δ_hi j < ‖P j‖ :=
    fun j ↦ ovalGtNegOne_threshold_bounds hadm (hP_mem 0) (hP_mem j) hb₁_lb hb₁_ub
  let B : Set (Fin m → ℝ) := {b : Fin m → ℝ | b 0 = b₁ ∧ ∀ j, δ_lo j ≤ b j ∧ b j ≤ δ_hi j}
  have hB_eq : B = {b : Fin m → ℝ | b 0 = b₁} ∩
      Set.pi Set.univ fun j ↦ Set.Icc (δ_lo j) (δ_hi j) := by
    ext b; simp [B, Pi.le_def, forall_and]
  have hB_comp : IsCompact B := by
    rw [hB_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left
      (isClosed_eq (continuous_apply 0) continuous_const)
  let φ : Fin m → (Fin m → ℝ) → ℝ := fun j b ↦
    refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f
      (discreteRefractorProfileGtNegOne κ P b) {P j}
  have hφ_cont : ∀ j : Fin m, ContinuousOn (φ j) B := fun j ↦
    lem6_6_continuousOn_refractorMeasureVal_singleton_gt_neg_one hadm hP_mem hP_inj
      (fun i ↦ (hthresh i).2.1) hb₁_lb hb₁_ub hz₁ hz₂ hA hf_int hf_nn j
  let W : Set (Fin m → ℝ) := {b ∈ B | ∀ j ≠ 0, φ j b ≤ g j}
  have hW_eq : W = B ∩ ⋂ j : {j : Fin m // j ≠ 0}, (B ∩ φ j.1 ⁻¹' Set.Iic (g j.1)) := by
    ext b
    simp only [W, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Iic, Subtype.forall]
    exact ⟨fun ⟨hb, h⟩ ↦ ⟨hb, fun j hj ↦ ⟨hb, h j hj⟩⟩, fun ⟨hb, h⟩ ↦ ⟨hb, fun j hj ↦ (h j hj).2⟩⟩
  have hW_closed : IsClosed W := by
    rw [hW_eq]
    exact hB_comp.isClosed.inter (isClosed_iInter fun j ↦
      (hφ_cont j.1).preimage_isClosed_of_isClosed hB_comp.isClosed isClosed_Iic)
  have hW_comp : IsCompact W := hB_comp.of_isClosed_subset hW_closed fun _ hb ↦ hb.1
  have h_int_ge : ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ → ∑ j : Fin m, g j ≤
        ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph := by
    rcases h_strict_or_margin with hstrict | ⟨ε, hε, hmargin, hB5⟩
    · exact fun ρ hρ ↦ (hstrict ρ hρ).le
    · have hsum_nn : 0 ≤ ∑ j : Fin m, g j := Finset.sum_nonneg fun j _ ↦ (hg_pos j).le
      let ν_sum : Measure (EuclideanSpace ℝ (Fin n)) :=
        ENNReal.ofReal (∑ j : Fin m, g j) • Measure.dirac (P 0)
      have hν_val : (ν_sum (closure D)).toReal = ∑ j : Fin m, g j := by
        simp [ν_sum, hP_mem 0, hsum_nn]
      exact fun ρ hρ ↦ hν_val ▸ integral_ge_of_margin_gt_neg_one (μ := ν_sum)
        hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hε hmargin (hν_val.symm ▸ hB5) ρ hρ
  obtain ⟨⟨hb₀_range, hb₀_zero⟩, hlem6_4⟩ := lem6_4_gt_neg_one_of_integral_ge hadm hc₀ hf_lb
    hf_int hz₁ hz₂ hA hm hP_mem hP_inj hg_pos h_int_ge hb₁_lb hb₁_ub
  let b₀ : Fin m → ℝ := fun j ↦ if j = 0 then b₁ else (τ - κ) * ‖P j‖
  have hb₀_0 : ovalMinThresholdGtNegOne κ (P 0) (P 0) b₁ < b₁ := by
    rw [ovalMinThresholdGtNegOne_def]
    have hfac : (1 + κ) / (1 - κ) < 1 := by rw [div_lt_one h1mk]; linarith
    linarith [mul_lt_mul_of_pos_right hfac (sub_pos.mpr hb₁_lb)]
  have hb₀_W : b₀ ∈ W := by
    refine ⟨⟨by simp [b₀], fun j ↦ ?_⟩, fun j hj ↦ (hb₀_zero j hj).1.trans_le (hb₀_zero j hj).2⟩
    by_cases hj : j = 0
    · subst hj
      simp only [b₀, ↓reduceIte]
      exact ⟨((hthresh 0).2.2.1.trans hb₀_0).le, (hb₀_range 0).2⟩
    · simp only [b₀, hj, ↓reduceIte]
      exact ⟨((hthresh j).2.2.1.trans (hthresh j).2.2.2.1).le, le_rfl⟩
  have hsum_cont : Continuous (fun b : Fin m → ℝ ↦ ∑ j : Fin m, b j) := by fun_prop
  obtain ⟨a, ha_W, ha_min⟩ := hW_comp.exists_isMinOn ⟨b₀, hb₀_W⟩ hsum_cont.continuousOn
  have ha_B : a ∈ B := ha_W.1
  have ha_0 : a 0 = b₁ := ha_B.1
  have ha_range : ∀ j, κ * ‖P j‖ < a j ∧ a j ≤ (τ - κ) * ‖P j‖ := fun j ↦
    ⟨(hthresh j).2.1.trans_le (ha_B.2 j).1, (ha_B.2 j).2⟩
  have ha_ub : ∀ j, a j < ‖P j‖ := fun j ↦ (ha_range j).2.trans_lt (hthresh j).2.2.2.2
  obtain ⟨hg₀_le, ha_thresh⟩ := hlem6_4 a ha_0 (fun j ↦ (ha_range j).1) ha_ub ha_W.2
  set ρ := discreteRefractorProfileGtNegOne κ P a
  obtain ⟨_, hρ_C2, hρ⟩ := discreteRefractorProfileGtNegOne_isNearFieldRefractor hadm hP_mem
    (fun j ↦ (ha_range j).1) ha_ub (ha_0 ▸ hb₁_ub)
  have hρ_lb_explicit : ∀ x ∈ closure Ω,
      (1 + κ) / (1 - κ) ^ 2 * (b₁ - κ * ‖P 0‖) ≤ ρ x ∧ ρ x ≤ r₀ := fun x hx ↦ by
    obtain ⟨hC2_le, hle_r0⟩ := hρ_C2 x hx
    refine ⟨le_trans ?_ hC2_le, hle_r0⟩
    rw [Finset.le_inf'_iff]
    intro j _
    have hj := ha_thresh j
    rw [ovalMinThresholdGtNegOne_def] at hj
    have hdiv : (1 + κ) / (1 - κ) * (b₁ - κ * ‖P 0‖) / (1 - κ) ≤ (a j - κ * ‖P j‖) / (1 - κ) :=
      div_le_div_of_nonneg_right (by linarith) h1mk.le
    calc
      (1 + κ) / (1 - κ) ^ 2 * (b₁ - κ * ‖P 0‖)
          = (1 + κ) / (1 - κ) * (b₁ - κ * ‖P 0‖) / (1 - κ) := by field_simp [h1mk.ne']
      _ ≤ (a j - κ * ‖P j‖) / (1 - κ) := hdiv
  have h_eq_off : ∀ j ≠ 0, φ j a = g j := by
    intro k hk_ne
    refine le_antisymm (ha_W.2 k hk_ne) ?_
    by_contra hlt
    push Not at hlt
    have hk_gt : δ_lo k < a k := (hthresh k).2.2.1.trans_le (ha_thresh k)
    have hcont_k : ContinuousWithinAt (φ k) B a := hφ_cont k a ha_B
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.continuousWithinAt_iff.mp hcont_k (g k - φ k a) (by linarith)
    set δ := min ((a k - δ_lo k) / 2) (δ₁ / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (half_pos hδ₁_pos)
    let a' : Fin m → ℝ := Function.update a k (a k - δ)
    have ha'_B : a' ∈ B := by
      refine ⟨?_, fun i ↦ ?_⟩
      · dsimp [a']
        rw [Function.update_of_ne (Ne.symm hk_ne), ha_0]
      · by_cases hik : i = k
        · subst hik
          dsimp [a']
          rw [Function.update_self]
          have h1 : δ ≤ (a i - δ_lo i) / 2 := min_le_left _ _
          exact ⟨by linarith, by linarith [(ha_B.2 i).2]⟩
        · dsimp [a']
          rw [Function.update_of_ne hik]
          exact ha_B.2 i
    have ha'_dist : dist a' a < δ₁ := by
      rw [dist_pi_lt_iff hδ₁_pos]
      intro i
      by_cases hik : i = k
      · subst hik
        dsimp [a']
        rw [Function.update_self, Real.dist_eq, show a i - δ - a i = -δ by ring, abs_neg,
          abs_of_pos hδ_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
      · dsimp [a']
        rw [Function.update_of_ne hik, dist_self]
        exact hδ₁_pos
    have hφ_k_le : φ k a' ≤ g k := by
      have hdiff := hδ₁ ha'_B ha'_dist
      rw [Real.dist_eq] at hdiff
      linarith [(abs_lt.mp hdiff).2]
    have ha'_range : ∀ j, κ * ‖P j‖ < a' j ∧ a' j ≤ (τ - κ) * ‖P j‖ := fun j ↦
      ⟨(hthresh j).2.1.trans_le (ha'_B.2 j).1, (ha'_B.2 j).2⟩
    have ha'_ub : ∀ j, a' j < ‖P j‖ := fun j ↦ (ha'_range j).2.trans_lt (hthresh j).2.2.2.2
    set ρ' := discreteRefractorProfileGtNegOne κ P a'
    obtain ⟨_, _, hρ'⟩ := discreteRefractorProfileGtNegOne_isNearFieldRefractor hadm hP_mem
      (fun j ↦ (ha'_range j).1) ha'_ub (ha'_B.1 ▸ hb₁_ub)
    have hρ'_le : ∀ y, ρ' y ≤ ρ y := fun y ↦ by
      dsimp [ρ', ρ]
      rw [discreteRefractorProfileGtNegOne_def, discreteRefractorProfileGtNegOne_def,
        Finset.le_inf'_iff]
      intro i _
      refine (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
      by_cases hik : i = k
      · subst hik
        have ha'_i : a' i = a i - δ := by simp [a']
        have hlt_i : κ * ‖P i‖ < a i - δ := ha'_i ▸ (ha'_range i).1
        rw [ha'_i]
        exact (strictMono_ovalProfileGtNegOne_b hκ₁ hκ₀ y.2 hlt_i (by linarith) (ha_ub i)).le
      · dsimp [a']
        rw [Function.update_of_ne hik]
    have hφ_j_le : ∀ j ≠ 0, φ j a' ≤ g j := fun j hj_ne ↦ by
      by_cases hjk : j = k
      · exact hjk ▸ hφ_k_le
      · refine le_trans ?_ (ha_W.2 j hj_ne)
        dsimp [φ]
        rw [refractorMeasureValGtNegOne_def, refractorMeasureValGtNegOne_def]
        set E := refractorSingularSet Ω ρ
        set E' := refractorSingularSet Ω ρ'
        set N := toMeasurable μ_sph (E ∪ E')
        have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ_sph (E ∪ E')
        have hN_null : μ_sph N = 0 := by
          rw [measure_toMeasurable]
          exact measure_union_null (measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ)
            (measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ')
        set T' := traceMapGtNegOne κ Ω D ρ' {P j}
        set T := traceMapGtNegOne κ Ω D ρ {P j}
        have hT'_meas : MeasurableSet T' :=
          (isClosed_traceMapGtNegOne_singleton hadm hρ' (P j)).measurableSet
        have hT'_ae : T' =ᵐ[μ_sph] T' \ N := by
          rw [Filter.eventuallyEqSet_iff]
          filter_upwards [compl_mem_ae_iff.mpr hN_null] with x hxN
          exact ⟨fun hx ↦ ⟨hx, hxN⟩, fun hx ↦ hx.1⟩
        have h_sub_and_eq : ∀ x ∈ T' \ N, x ∈ T ∧
            f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ' x =
              f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x := by
          rintro x ⟨hx_T', hx_N⟩
          have hx_nE : x ∉ E := fun h ↦ hx_N (subset_toMeasurable _ _ (Or.inl h))
          have hx_nE' : x ∉ E' := fun h ↦ hx_N (subset_toMeasurable _ _ (Or.inr h))
          have hsupp' := discreteRefractor_supporting_at_unique_index hadm hP_mem hP_inj
            (fun i ↦ (ha'_range i).1) ha'_ub (ha'_B.1 ▸ hb₁_ub) ⟨hx_T', hx_nE'⟩
          have ha'j : a' j = a j := by simp [a', hjk]
          have hx_eq : ρ x = ρ' x := by
            refine le_antisymm ?_ (hρ'_le x)
            have h1 : ρ x ≤ ovalProfileGtNegOne κ x.1 (P j) (a j) := by
              dsimp [ρ]; rw [discreteRefractorProfileGtNegOne_def]
              exact Finset.inf'_le _ (Finset.mem_univ j)
            have h2 : ρ' x = ovalProfileGtNegOne κ x.1 (P j) (a j) := by
              have heq := (isSupportingOvalGtNegOne_iff.mp hsupp').2.2.2
              rwa [ha'j] at heq
            linarith
          have hsupp : IsSupportingOvalGtNegOne κ Ω ρ x (P j) (a j) := by
            rw [isSupportingOvalGtNegOne_iff]
            refine ⟨(ha_range j).1, ha_ub j, fun y _ ↦ ?_, ?_⟩
            · dsimp [ρ]; rw [discreteRefractorProfileGtNegOne_def]
              exact Finset.inf'_le _ (Finset.mem_univ j)
            · rw [hx_eq]
              have heq := (isSupportingOvalGtNegOne_iff.mp hsupp').2.2.2
              rwa [ha'j] at heq
          have hx_cl : x ∈ closure Ω := (mem_traceMapGtNegOne_iff.mp hx_T').1
          have hx_T : x ∈ T := mem_traceMapGtNegOne_iff.mpr
            ⟨hx_cl, P j, Set.mem_singleton _, mem_refractorMapGtNegOne_iff.mpr
              ⟨hP_mem j, a j, hsupp⟩⟩
          have hray' := (regularPoint_snell_and_normal_of_gt_neg_one hadm hρ'
            ⟨hx_cl, hx_nE'⟩ (hP_mem j) hsupp').2.2.2.2.2
          have hray := (regularPoint_snell_and_normal_of_gt_neg_one hadm hρ
            ⟨hx_cl, hx_nE⟩ (hP_mem j) hsupp).2.2.2.2.2
          have hray_eq : refractedRayDir κ ρ' x = refractedRayDir κ ρ x := by
            dsimp only [ρ, ρ'] at hx_eq
            rw [hray', hray, hx_eq.symm]
          have htr_eq : refractorTransmission κ z₁ z₂ A_par A_perp ρ' x =
              refractorTransmission κ z₁ z₂ A_par A_perp ρ x := by
            rw [refractorTransmission_def, refractorTransmission_def,
              refractorReflection_def, refractorReflection_def, hray_eq]
          exact ⟨hx_T, by rw [htr_eq]⟩
        rw [setIntegral_congr_set hT'_ae,
          setIntegral_congr_fun (hT'_meas.diff hN_meas) fun x hx ↦ (h_sub_and_eq x hx).2]
        obtain ⟨_, _, _, _, _, htrans⟩ :=
          exists_refractor_fresnel_bounds_gt_neg_one hadm hρ hz₁ hz₂ hA
        have hT_sub : T ⊆ closure Ω := fun _ hx ↦ (mem_traceMapGtNegOne_iff.mp hx).1
        have hft_int : IntegrableOn
            (fun x ↦ f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x) T μ_sph := by
          refine (hf_int.mono_set hT_sub).mono' ((hf_int.aestronglyMeasurable.mul
            (aestronglyMeasurable_refractorTransmission_of_gt_neg_one
              hadm hρ hz₁ hz₂).1).mono_measure
            (Measure.restrict_mono hT_sub le_rfl)) ?_
          filter_upwards [ae_mono (Measure.restrict_mono hT_sub le_rfl)
              (ae_restrict_mem isClosed_closure.measurableSet),
            ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr
              (measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ))] with x hx₁ hx₂
          obtain ⟨hlb, hub⟩ := htrans x ⟨hx₁, hx₂⟩
          have h0 : 0 ≤ refractorTransmission κ z₁ z₂ A_par A_perp ρ x := by linarith
          simp_rw [Real.norm_eq_abs]
          rw [abs_mul, abs_of_nonneg (hf_nn x hx₁), abs_of_nonneg h0]
          exact mul_le_of_le_one_right (hf_nn x hx₁) hub
        have hft_nn : 0 ≤ᵐ[μ_sph.restrict T]
            fun x ↦ f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x := by
          filter_upwards [ae_mono (Measure.restrict_mono hT_sub le_rfl)
              (ae_restrict_mem isClosed_closure.measurableSet),
            ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr
              (measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ))] with x hx₁ hx₂
          exact mul_nonneg (hf_nn x hx₁) (by linarith [(htrans x ⟨hx₁, hx₂⟩).1])
        exact setIntegral_mono_set hft_int hft_nn
          (Eventually.of_forall fun x hx ↦ (h_sub_and_eq x hx).1)
    have ha'_W : a' ∈ W := ⟨ha'_B, hφ_j_le⟩
    have hsum_lt : (∑ j : Fin m, a' j) < ∑ j : Fin m, a j := by
      dsimp [a']
      rw [Finset.sum_update_of_mem (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ k),
        ← Finset.sdiff_singleton_eq_erase]
      linarith
    exact hsum_lt.not_ge (ha_min ha'_W)
  have hg₀_lt : g 0 < φ 0 a := by
    refine lt_of_le_of_ne hg₀_le ?_
    intro h0_eq
    have h0_eq' : φ 0 a = g 0 := h0_eq.symm
    obtain ⟨_, hsum_eq, _⟩ := discreteRefractorGtNegOne_trace_single_point hadm hP_mem hP_inj
      (fun j ↦ (ha_range j).1) ha_ub (ha_0 ▸ hb₁_ub) hz₁ hz₂ hA hf_int hf_nn
    have hsum_g : ∑ j : Fin m, φ j a = ∑ j : Fin m, g j :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j = 0
        · subst hj; exact h0_eq'
        · exact h_eq_off j hj
    have ⟨ε, hε, hmargin, hB5⟩ := h_strict_or_margin.resolve_left
      fun hstrict ↦ (hstrict ρ hρ).ne (hsum_g.symm.trans hsum_eq)
    set C_ε := fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)
    have hint_le :
        ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph ≤
          ∫ x in closure Ω, f x * (1 - C_ε) ∂μ_sph := by
      rw [← hsum_eq, hsum_g, integral_mul_const, mul_comm]; exact hB5
    obtain ⟨_, _, htrans⟩ := refractor_fresnel_bounds_gt_neg_one hadm hρ hz₁ hz₂ hA hε hmargin
    have hnull := measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ
    let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun x ↦ f x * (refractorTransmission κ z₁ z₂ A_par A_perp ρ x - (1 - C_ε))
    have hψ_nn : 0 ≤ᵐ[μ_sph.restrict (closure Ω)] ψ := by
      filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hnull)] with x hx₁ hx₂
      exact mul_nonneg (hf_nn x hx₁) (sub_nonneg.mpr (htrans x ⟨hx₁, hx₂⟩).2.2.1)
    have hft_int : IntegrableOn
        (fun x ↦ f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x) (closure Ω) μ_sph := by
      refine hf_int.mono' (hf_int.aestronglyMeasurable.mul
        (aestronglyMeasurable_refractorTransmission_of_gt_neg_one hadm hρ hz₁ hz₂).1) ?_
      filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hnull)] with x hx₁ hx₂
      obtain ⟨hlb, _, _, hub⟩ := htrans x ⟨hx₁, hx₂⟩
      have h0 : 0 ≤ refractorTransmission κ z₁ z₂ A_par A_perp ρ x := by linarith
      simp_rw [Real.norm_eq_abs]
      rw [abs_mul, abs_of_nonneg (hf_nn x hx₁), abs_of_nonneg h0]
      exact mul_le_of_le_one_right (hf_nn x hx₁) hub
    have hψ_int : Integrable ψ (μ_sph.restrict (closure Ω)) := by
      have heq : ψ = (fun x ↦ f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x) -
          (fun x ↦ f x * (1 - C_ε)) := by
        ext x; dsimp [ψ]; ring
      rw [heq]
      exact hft_int.sub (hf_int.mul_const _)
    have hψ_zero_int : ∫ x in closure Ω, ψ x ∂μ_sph = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae hψ_nn)
      rw [show ∫ x in closure Ω, ψ x ∂μ_sph =
          ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph -
            ∫ x in closure Ω, f x * (1 - C_ε) ∂μ_sph by
        rw [← integral_sub hft_int (hf_int.mul_const _)]
        congr 1; ext x; dsimp [ψ]; ring]
      linarith
    have hψ_ae : ψ =ᵐ[μ_sph.restrict (closure Ω)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hψ_nn hψ_int).mp hψ_zero_int
    have hae_refl : ∀ᵐ x ∂μ_sph, x ∈ closure Ω →
        refractorReflection κ z₁ z₂ A_par A_perp ρ x = C_ε := by
      rw [Filter.EventuallyEq, ae_restrict_iff' isClosed_closure.measurableSet] at hψ_ae
      refine hψ_ae.mono fun x hx hx_cl ↦ ?_
      have hx_eq := hx hx_cl
      dsimp [ψ] at hx_eq
      have hf_ne : f x ≠ 0 := (hc₀.trans_le (hf_lb x hx_cl)).ne'
      have hsub0 : refractorTransmission κ z₁ z₂ A_par A_perp ρ x - (1 - C_ε) = 0 :=
        (mul_eq_zero.mp hx_eq).resolve_left hf_ne
      rw [refractorTransmission_def] at hsub0
      linarith
    set E := refractorSingularSet Ω ρ
    set S₀ := traceMapGtNegOne κ Ω D ρ {P 0} \ E
    have hS₀_pos : μ_sph S₀ ≠ 0 := by
      intro hS₀_zero
      have hsub : traceMapGtNegOne κ Ω D ρ {P 0} ⊆ S₀ ∪ E := fun x hx ↦ by
        by_cases hxE : x ∈ E <;> [exact Or.inr hxE; exact Or.inl ⟨hx, hxE⟩]
      have hT₀_zero : μ_sph (traceMapGtNegOne κ Ω D ρ {P 0}) = 0 :=
        measure_mono_null hsub (measure_union_null hS₀_zero hnull)
      have h0 : φ 0 a = 0 := by
        dsimp [φ]; rw [refractorMeasureValGtNegOne_def]; exact setIntegral_measure_zero _ hT₀_zero
      linarith [hg_pos 0]
    set S₁ := {x ∈ S₀ | refractorReflection κ z₁ z₂ A_par A_perp ρ x = C_ε}
    have hS₁_pos : μ_sph S₁ ≠ 0 := by
      intro hS₁_zero
      have hdiff_zero : μ_sph (S₀ \ S₁) = 0 := by
        refine measure_mono_null (fun x ⟨hx_S₀, hx_nS₁⟩ ↦ ?_) (ae_iff.mp hae_refl)
        intro h_imp
        exact hx_nS₁ ⟨hx_S₀, h_imp (mem_traceMapGtNegOne_iff.mp hx_S₀.1).1⟩
      have hsub : S₀ ⊆ S₁ ∪ (S₀ \ S₁) := fun x hx ↦ by
        by_cases hx1 : x ∈ S₁ <;> [exact Or.inl hx1; exact Or.inr ⟨hx, hx1⟩]
      exact hS₀_pos (measure_mono_null hsub (measure_union_null hS₁_zero hdiff_zero))
    have hP₀_ne : P 0 ≠ 0 := (hP_bounds (P 0) (hP_mem 0)).2.2.1
    have hP₀_pos : 0 < ‖P 0‖ := norm_pos_iff.mpr hP₀_ne
    have hb₁_lt_P₀ : b₁ < ‖P 0‖ := (hthresh 0).1
    let T_fin : Set ℝ :=
      {t ∈ Set.Icc κ 1 | fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t = C_ε}
    have hT_fin : T_fin.Finite :=
      finite_fresnelReflectionCoeff_eq_of_gt_neg_one hκ₁ hκ₀ hz₁ hz₂ hA C_ε
    let U_oval : ℝ → Set ℝ := fun s₀ ↦
      {u ∈ Set.Icc (-1 : ℝ) 1 | ∃ h > 0,
        h + κ * Real.sqrt (‖P 0‖ ^ 2 - 2 * h * u * ‖P 0‖ + h ^ 2) = b₁ ∧ b₁ ≠ h ∧
        κ * (u * ‖P 0‖ - h) / (b₁ - h) = s₀}
    have hU_fin : ∀ s₀ : ℝ, (U_oval s₀).Finite := fun s₀ ↦
      finite_oval_inner_refracted_eq hκ₀ hκ₁.ne' hP₀_ne hb₁_lt_P₀ s₀
    let F_all : Set ℝ := (fun u : ℝ ↦ u * ‖P 0‖) '' (⋃ s₀ ∈ T_fin, U_oval s₀)
    have hF_fin : F_all.Finite := (hT_fin.biUnion fun s₀ _ ↦ hU_fin s₀).image _
    have hS₁_sub : S₁ ⊆
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ⟪(x : EuclideanSpace ℝ (Fin n)), P 0⟫_ℝ ∈ F_all} := by
      intro x ⟨hx_S₀, hx_refl⟩
      have hsupp := discreteRefractor_supporting_at_unique_index hadm hP_mem hP_inj
        (fun j ↦ (ha_range j).1) ha_ub (ha_0 ▸ hb₁_ub) hx_S₀
      rw [ha_0] at hsupp
      have hx_cl : x ∈ closure Ω := (mem_traceMapGtNegOne_iff.mp hx_S₀.1).1
      have hh_pos : 0 < ρ x := ((isNearFieldRefractorGtNegOne_iff.mp hρ).1 x hx_cl).1
      have hh_le : ρ x ≤ r₀ := ((isNearFieldRefractorGtNegOne_iff.mp hρ).1 x hx_cl).2
      have hρx_eq : ρ x = ovalProfileGtNegOne κ x.1 (P 0) b₁ :=
        (isSupportingOvalGtNegOne_iff.mp hsupp).2.2.2
      have hx_ray := (regularPoint_snell_and_normal_of_gt_neg_one hadm hρ
        ⟨hx_cl, hx_S₀.2⟩ (hP_mem 0) hsupp).2.2.2.2.2
      set h := ρ x
      set m_dir := ‖P 0 - h • x.1‖⁻¹ • (P 0 - h • x.1)
      set s₀ := ⟪x.1, m_dir⟫_ℝ
      set u := ⟪x.1, ‖P 0‖⁻¹ • P 0⟫_ℝ
      have hP₀_sub_ne : P 0 - h • x.1 ≠ 0 := by
        intro h0
        have hn : ‖P 0‖ = h := by
          rw [sub_eq_zero.mp h0, norm_smul, norm_eq_of_mem_sphere x, mul_one,
            Real.norm_of_nonneg hh_pos.le]
        linarith [(hP_bounds (P 0) (hP_mem 0)).2.2.2]
      have hd_pos : 0 < ‖P 0 - h • x.1‖ := norm_pos_iff.mpr hP₀_sub_ne
      have hm_norm : ‖m_dir‖ = 1 := by
        dsimp [m_dir]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
      have hs₀_mem_Icc : s₀ ∈ Set.Icc κ 1 := by
        refine ⟨le_trans (by linarith) (hmargin x hx_cl (P 0) (hP_mem 0) h hh_pos hh_le), ?_⟩
        exact (le_abs_self s₀).trans (by
          simpa [s₀, norm_eq_of_mem_sphere x, hm_norm] using abs_real_inner_le_norm x.1 m_dir)
      have hs₀_refl : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp s₀ = C_ε := by
        rw [← hx_refl, refractorReflection_def, hx_ray]
      have hs₀_mem : s₀ ∈ T_fin := ⟨hs₀_mem_Icc, hs₀_refl⟩
      have hu_mem_Icc : u ∈ Set.Icc (-1 : ℝ) 1 := by
        have h1 : |u| ≤ 1 := by
          have hn_unit : ‖‖P 0‖⁻¹ • P 0‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hP₀_pos.le),
              inv_mul_cancel₀ hP₀_pos.ne']
          simpa [u, norm_eq_of_mem_sphere x, hn_unit] using
            abs_real_inner_le_norm x.1 (‖P 0‖⁻¹ • P 0)
        exact abs_le.mp h1
      have hu_mul : u * ‖P 0‖ = ⟪x.1, P 0⟫_ℝ := by
        dsimp [u]; rw [real_inner_smul_right]; field_simp [hP₀_pos.ne']
      have hinner_comm : ⟪P 0, x.1⟫_ℝ = ⟪x.1, P 0⟫_ℝ := real_inner_comm x.1 (P 0)
      have hnorm_sq : ‖P 0‖ ^ 2 - 2 * h * u * ‖P 0‖ + h ^ 2 = ‖P 0 - h • x.1‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x, mul_one,
          sq_abs, real_inner_smul_right, hinner_comm, ← hu_mul]
        ring
      have hcart : h + κ * Real.sqrt (‖P 0‖ ^ 2 - 2 * h * u * ‖P 0‖ + h ^ 2) = b₁ := by
        rw [hnorm_sq, Real.sqrt_sq (norm_nonneg _), hρx_eq]
        exact ovalProfileGtNegOne_cartesian hκ₁ hκ₀ hb₁_lb hb₁_lt_P₀ x.2
      have hbh_eq : b₁ - h = κ * ‖P 0 - h • x.1‖ := by
        rw [hnorm_sq, Real.sqrt_sq (norm_nonneg _)] at hcart
        linarith
      have hbh_ne : b₁ ≠ h := by
        intro h_eq
        have hk0 : κ * ‖P 0 - h • x.1‖ = 0 := by linarith
        rcases mul_eq_zero.mp hk0 with h1 | h2
        · exact hκ₀.ne h1
        · exact hd_pos.ne' h2
      have hs₀_eq : κ * (u * ‖P 0‖ - h) / (b₁ - h) = s₀ := by
        have hx_self : ⟪x.1, x.1⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
        have hx_dir : s₀ = (u * ‖P 0‖ - h) / ‖P 0 - h • x.1‖ := by
          dsimp [s₀, m_dir]
          rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hx_self, mul_one,
            hu_mul, div_eq_inv_mul]
        rw [hx_dir, hbh_eq, mul_div_mul_left _ _ hκ₀.ne]
      have hu_mem : u ∈ U_oval s₀ := ⟨hu_mem_Icc, h, hh_pos, hcart, hbh_ne, hs₀_eq⟩
      exact ⟨u, Set.mem_biUnion hs₀_mem hu_mem, hu_mul⟩
    exact hS₁_pos (measure_mono_null hS₁_sub (toSphere_mem_finite_inner_eq_zero hn hP₀_ne hF_fin))
  let μ_disc := ∑ j : Fin m, ENNReal.ofReal (g j) • Measure.dirac (P j)
  have h_eval : ∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω →
      refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω =
        ∑ j : Fin m,
          @ite ℝ (P j ∈ ω) (Classical.propDecidable _)
            (refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P j}) 0 := by
    classical
    intro ω _ _
    let J : Finset (Fin m) := Finset.univ.filter fun j ↦ P j ∈ ω
    let S : Set (EuclideanSpace ℝ (Fin n)) := ⋃ j ∈ J, ({P j} : Set (EuclideanSpace ℝ (Fin n)))
    have hE_null := measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ
    have hae : traceMapGtNegOne κ Ω D ρ ω =ᵐ[μ_sph] traceMapGtNegOne κ Ω D ρ S := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [compl_mem_ae_iff.mpr hE_null] with x hxE
      constructor
      · intro hx
        rcases mem_traceMapGtNegOne_iff.mp hx with ⟨hx_cl, Q, hQω, hQ_map⟩
        obtain ⟨j, hj_map⟩ := exists_supporting_index_discreteGtNegOne κ Ω hP_mem
          (fun i ↦ (ha_range i).1) ha_ub x
        have hQP := subsingleton_refractorMapGtNegOne_of_notMem_singularSet hadm hρ
          ⟨hx_cl, hxE⟩ hQ_map hj_map
        have hjω : P j ∈ ω := hQP ▸ hQω
        exact mem_traceMapGtNegOne_iff.mpr ⟨hx_cl, P j,
          Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjω⟩) (Set.mem_singleton _),
          hj_map⟩
      · intro hx
        rcases mem_traceMapGtNegOne_iff.mp hx with ⟨hx_cl, Q, hQS, hQ_map⟩
        have hS_sub : S ⊆ ω := Set.iUnion₂_subset fun j hj ↦
          Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hj).2
        exact mem_traceMapGtNegOne_iff.mpr ⟨hx_cl, Q, hS_sub hQS, hQ_map⟩
    rw [refractorMeasureValGtNegOne_congr_ae κ z₁ z₂ A_par A_perp Ω D f ρ hae,
      refractorMeasureValGtNegOne_biUnion_finset hadm hρ hz₁ hz₂ hA hf_int hf_nn J
        (fun j ↦ ({P j} : Set (EuclideanSpace ℝ (Fin n))))
        (fun _ _ ↦ measurableSet_singleton _)
        (fun _ _ _ _ hij ↦ disjoint_singleton.mpr (hP_inj.ne hij)),
      Finset.sum_filter]
  refine ⟨a, ha_0, ha_range, hρ_lb_explicit, hρ, h_eq_off, hg₀_lt, ?_, ?_⟩
  · refine (isWeakSolutionGtNegOne_def κ r₀ z₁ z₂ A_par A_perp Ω D f μ_disc ρ).mpr
      ⟨hρ, fun ω hω_sub hω_meas ↦ ?_⟩
    refine (ENNReal.ofReal_toReal (diracSum_ne_top P g hω_meas)).symm.trans_le
      (ENNReal.ofReal_le_ofReal ?_)
    rw [diracSum_toReal_apply P g (fun j ↦ (hg_pos j).le) hω_meas, h_eval ω hω_sub hω_meas]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : P j ∈ ω
    · simp only [hj, ↓reduceIte]
      by_cases hj0 : j = 0
      · subst hj0; exact hg₀_lt.le
      · exact (h_eq_off j hj0).ge
    · simp [hj]
  · intro ω hω_sub hω_meas hP₀_not
    rw [diracSum_toReal_apply P g (fun j ↦ (hg_pos j).le) hω_meas, h_eval ω hω_sub hω_meas]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : P j ∈ ω
    · have hj0 : j ≠ 0 := fun h0 ↦ hP₀_not (h0 ▸ hj)
      simp only [hj, ↓reduceIte]
      exact h_eq_off j hj0
    · simp [hj]

/-- Existence of a discrete weak solution for finite sums of Dirac measures in the regime
$-1 < \kappa < 0$ (`Theorem 6.2`): given `(B1)`, `(B2)`, refracted-ray margin `(2.7)`, `(B5)`,
and $b_1 \in (\kappa \|P_0\|, \kappa \|P_0\| + r_0 (1 + \kappa)]$, there exists
$\mathbf{b} \in \mathbb{R}^m$ with $b_0 = b_1$ such that $\rho_{\mathbf{b}}$ is a near-field
refractor achieving exact equality $G(\{P_j\}) = g_j$ for all $j \ne 0$ and strict inequality
$g_0 < G(\{P_0\})$. -/
theorem thm6_2_discrete_existence_gt_neg_one {n m : ℕ} [NeZero m]
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp ε b₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P : Fin m → EuclideanSpace ℝ (Fin n)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {g : Fin m → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hm : 2 ≤ m) (hP_mem : ∀ j, P j ∈ closure D) (hP_inj : Function.Injective P)
    (hg_pos : ∀ j, 0 < g j) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hε : 0 < ε)
    (hmargin : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ)
    (hB5 : ∑ j : Fin m, g j ≤
      (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hb₁_lb : κ * ‖P 0‖ < b₁) (hb₁_ub : b₁ ≤ κ * ‖P 0‖ + r₀ * (1 + κ)) :
    ∃ b : Fin m → ℝ,
      let ρ := discreteRefractorProfileGtNegOne κ P b
      b 0 = b₁ ∧
        (∀ j, κ * ‖P j‖ < b j ∧ b j ≤ (τ - κ) * ‖P j‖) ∧
        (∀ x ∈ closure Ω, (1 + κ) / (1 - κ) ^ 2 * (b₁ - κ * ‖P 0‖) ≤ ρ x ∧ ρ x ≤ r₀) ∧
        IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ ∧
        (∀ j ≠ 0, refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P j} = g j) ∧
        g 0 < refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P 0} ∧
        let μ_disc := ∑ j : Fin m, ENNReal.ofReal (g j) • Measure.dirac (P j)
        IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ_disc ρ ∧
          (∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω → P 0 ∉ ω →
            refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω = (μ_disc ω).toReal) :=
  thm6_2_core_gt_neg_one hadm hc₀ hf_lb hf_int hm hP_mem hP_inj hg_pos hz₁ hz₂ hA
    (Or.inr ⟨ε, hε, hmargin, hB5⟩) hb₁_lb hb₁_ub

/-! ### Section 3: Existence for general finite Borel measures (`Theorem 1.2`) -/

private lemma thm1_2_core_gt_neg_one {n : ℕ}
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P₀ : EuclideanSpace ℝ (Fin n)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hμ_fin : μ (closure D) ≠ ⊤)
    (h_strict_or_margin :
      (∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
        IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ →
        (μ (closure D)).toReal <
          ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∨
      ∃ ε > 0,
        (∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
          κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
            ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
              (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ) ∧
        (μ (closure D)).toReal ≤
          (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
            ∫ x in closure Ω, f x
              ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hP₀_mem : P₀ ∈ closure D) (hP₀_supp : P₀ ∈ (μ.restrict (closure D)).support) :
    ∃ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ ∧
        ∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω → P₀ ∉ ω →
          refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω = (μ ω).toReal := by
  by_cases hdiff : μ (closure D \ {P₀}) = 0
  · have h_int_ge : ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
        IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ → (μ (closure D)).toReal ≤
          ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
      rcases h_strict_or_margin with hstrict | ⟨ε, hε, hmargin, hB5⟩
      · exact fun ρ hρ ↦ (hstrict ρ hρ).le
      · exact integral_ge_of_margin_gt_neg_one hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hε hmargin hB5
    exact ⟨_, singleOvalGtNegOne_solution hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hμ_fin h_int_ge
      hP₀_mem hdiff⟩
  have hμ_diff : 0 < μ (closure D \ {P₀}) := pos_iff_ne_zero.mpr hdiff
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, hκ₁, hκ₀, _, _, _, hD_comp, _, _, _, _, _, hr₀_pos, -⟩
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  let δ : ℕ → ℝ := fun l ↦ 1 / ((l : ℝ) + 1)
  have hδ_pos : ∀ l, 0 < δ l := fun l ↦ by positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose m hm F P hP₀_eq hF_meas hF_sub hF_disj hF_null hP_mem hP_inj hF_pos hF_diam using
    fun l ↦ exists_compact_partition_of_measure_pos hD_comp hμ_fin hP₀_mem hP₀_supp hμ_diff
      (hδ_pos l)
  have hNeZero : ∀ l, NeZero (m l) := fun l ↦ ⟨by have := hm l; omega⟩
  have hP₀_zero : ∀ l, @OfNat.ofNat (Fin (m l)) 0 Zero.toOfNat0 =
      ⟨0, Nat.lt_of_lt_of_le Nat.two_pos (hm l)⟩ := fun _ ↦ Fin.ext (by simp)
  have hP₀' : ∀ l, P l (@OfNat.ofNat (Fin (m l)) 0 Zero.toOfNat0) = P₀ := fun l ↦ by
    rw [hP₀_zero l, hP₀_eq l]
  let g : ∀ l, Fin (m l) → ℝ := fun l j ↦ (μ (F l j)).toReal
  have hg_pos : ∀ l j, 0 < g l j := fun l j ↦
    ENNReal.toReal_pos (hF_pos l j).ne' (ne_top_of_le_ne_top hμ_fin (measure_mono (hF_sub l j)))
  have h_sum_le : ∀ l, ∑ j : Fin (m l), g l j ≤ (μ (closure D)).toReal := fun l ↦ by
    have hfin : ∀ j ∈ (Finset.univ : Finset (Fin (m l))), μ (F l j) ≠ ⊤ := fun j _ ↦
      ne_top_of_le_ne_top hμ_fin (measure_mono (hF_sub l j))
    have hsum_le : ∑ j : Fin (m l), μ (F l j) ≤ μ (closure D) := by
      rw [← measure_biUnion_finset ((hF_disj l).set_pairwise _) (fun j _ ↦ hF_meas l j)]
      exact measure_mono (Set.iUnion₂_subset fun j _ ↦ hF_sub l j)
    rw [← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono hμ_fin hsum_le
  have h_strict_or_margin_l : ∀ l,
      (∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
        IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ → ∑ j : Fin (m l), g l j <
          ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph) ∨
      ∃ ε > 0,
        (∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
          κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
            ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
              (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ) ∧
        ∑ j : Fin (m l), g l j ≤
          (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
            ∫ x in closure Ω, f x ∂μ_sph := fun l ↦ by
    rcases h_strict_or_margin with hstrict | ⟨ε, hε, hmargin, hB5⟩
    · exact Or.inl fun ρ hρ ↦ (h_sum_le l).trans_lt (hstrict ρ hρ)
    · exact Or.inr ⟨ε, hε, hmargin, (h_sum_le l).trans hB5⟩
  let b₁ : ℝ := κ * ‖P₀‖ + r₀ * (1 + κ)
  have hb₁_lb : ∀ l, κ * ‖P l (@OfNat.ofNat (Fin (m l)) 0 Zero.toOfNat0)‖ < b₁ := fun l ↦ by
    rw [hP₀' l]; dsimp [b₁]; nlinarith
  have hb₁_ub : ∀ l, b₁ ≤ κ * ‖P l (@OfNat.ofNat (Fin (m l)) 0 Zero.toOfNat0)‖ +
      r₀ * (1 + κ) := fun l ↦ by rw [hP₀' l]
  choose b _ _ hρ_bounds hρ_near _ _ hsol h_off using fun l ↦
    @thm6_2_core_gt_neg_one n (m l) (hNeZero l)
      κ τ r₀ c₀ z₁ z₂ A_par A_perp b₁ Ω D (P l) f (g l)
      hadm hc₀ hf_lb hf_int (hm l) (fun j ↦ hF_sub l j (hP_mem l j)) (hP_inj l) (hg_pos l)
      hz₁ hz₂ hA (h_strict_or_margin_l l) (hb₁_lb l) (hb₁_ub l)
  let ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun l ↦ @discreteRefractorProfileGtNegOne n (m l) (hNeZero l) κ (P l) (b l)
  let C₂ : ℝ := (1 + κ) / (1 - κ) ^ 2 * (b₁ - κ * ‖P₀‖)
  have hC₂_pos : 0 < C₂ := by
    have hb₁_pos : 0 < b₁ - κ * ‖P₀‖ := by dsimp [b₁]; nlinarith
    exact mul_pos (div_pos (by linarith) (sq_pos_of_pos (by linarith))) hb₁_pos
  have hρ_C2 : ∀ l, ∀ x ∈ closure Ω, C₂ ≤ ρ l x ∧ ρ l x ≤ r₀ := fun l x hx ↦ by
    have h := hρ_bounds l x hx
    rwa [hP₀' l] at h
  obtain ⟨L, hlip_all⟩ := exists_lipschitzOnWith_of_admissibleGtNegOne hadm
  obtain ⟨ρ₀, φ, hφ_mono, hunif⟩ := exists_subseq_tendstoUniformlyOn_closure hr₀_pos (L := L)
    (fun l x hx ↦ ⟨hC₂_pos.le.trans (hρ_C2 l x hx).1, (hρ_C2 l x hx).2⟩)
    (fun l ↦ hlip_all (ρ l) (hρ_near l))
  have hpt : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ (φ k) x) atTop (𝓝 (ρ₀ x)) :=
    fun _ hx ↦ hunif.tendsto_at hx
  have hρ₀ := (isNearFieldRefractorGtNegOne_of_tendstoUniformlyOn hadm (fun k ↦ hρ_near (φ k))
    hC₂_pos (fun k x hx ↦ (hρ_C2 (φ k) x hx).1) hunif).1
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ refractorMeasureGtNegOne hadm (hρ_near (φ k)) z₁ z₂ A_par A_perp f
  let ν₀ : Measure (EuclideanSpace ℝ (Fin n)) :=
    refractorMeasureGtNegOne hadm hρ₀ z₁ z₂ A_par A_perp f
  have hν_fin : ∀ k, IsFiniteMeasure (ν k) := fun k ↦
    (isFiniteMeasure_refractorMeasureGtNegOne hadm (hρ_near (φ k)) hz₁ hz₂ hA hf_int hf_nn).1
  have hν_conc : ∀ k, ν k (closure D)ᶜ = 0 := fun k ↦
    (isFiniteMeasure_refractorMeasureGtNegOne hadm (hρ_near (φ k)) hz₁ hz₂ hA hf_int hf_nn).2
  have hν₀_fin : IsFiniteMeasure ν₀ :=
    (isFiniteMeasure_refractorMeasureGtNegOne hadm hρ₀ hz₁ hz₂ hA hf_int hf_nn).1
  have hν₀_conc : ν₀ (closure D)ᶜ = 0 :=
    (isFiniteMeasure_refractorMeasureGtNegOne hadm hρ₀ hz₁ hz₂ hA hf_int hf_nn).2
  have hν_bdd : ∀ k, (ν k univ).toReal ≤ ∫ x in closure Ω, f x ∂μ_sph := fun k ↦ by
    rw [refractorMeasureGtNegOne_toReal_eq hadm (hρ_near (φ k)) hz₁ hz₂ hA hf_int hf_nn
        MeasurableSet.univ,
      refractorMeasureValGtNegOne_def, ← traceMapGtNegOne_inter_closure_eq, Set.univ_inter,
      ← refractorMeasureValGtNegOne_def]
    exact (weakSolution_total_energy_bounds_gt_neg_one hadm (hsol (φ k)) hz₁ hz₂ hA hf_int
      hf_nn).2.2.1
  have happrox := @measure_le_of_discrete_approx n (closure D) hD_comp P₀ hP₀_mem μ hμ_fin
    ν hν_fin hν_conc (∫ x in closure Ω, f x ∂μ_sph) hν_bdd ν₀ hν₀_fin hν₀_conc
    (fun k ↦ m (φ k)) (fun k ↦ hNeZero (φ k))
    (fun k ↦ F (φ k)) (fun k ↦ P (φ k)) (fun k ↦ δ (φ k))
    (fun k ↦ hδ_pos (φ k)) (hδ_lim.comp hφ_mono.tendsto_atTop)
    (fun k j ↦ hF_meas (φ k) j) (fun k j ↦ hF_sub (φ k) j) (fun k ↦ hF_disj (φ k))
    (fun k ↦ hF_null (φ k)) (fun k j ↦ hP_mem (φ k) j) (fun k ↦ hP₀' (φ k))
    (fun k j ↦ hF_diam (φ k) j)
    (fun k S hS_sub hS_meas ↦ by
      rw [refractorMeasureGtNegOne_toReal_eq hadm (hρ_near (φ k)) hz₁ hz₂ hA hf_int hf_nn
        hS_meas]
      have hle := ENNReal.toReal_le_of_le_ofReal
        (refractorMeasureValGtNegOne_nonneg hadm (hρ_near (φ k)) hz₁ hz₂ hA hf_nn S)
        (((isWeakSolutionGtNegOne_def κ r₀ z₁ z₂ A_par A_perp Ω D f _ _).mp
          (hsol (φ k))).2 S hS_sub hS_meas)
      rwa [diracSum_toReal_apply (P (φ k)) (g (φ k)) (fun j ↦ (hg_pos (φ k) j).le) hS_meas]
        at hle)
    (fun k S hS_sub hS_meas hP₀_not ↦ by
      have hPφ₀ : P (φ k) 0 ∉ S := by rwa [hP₀' (φ k)]
      rw [refractorMeasureGtNegOne_toReal_eq hadm (hρ_near (φ k)) hz₁ hz₂ hA hf_int hf_nn
        hS_meas, h_off (φ k) S hS_sub hS_meas hPφ₀,
        diracSum_toReal_apply (P (φ k)) (g (φ k)) (fun j ↦ (hg_pos (φ k) j).le) hS_meas])
    (fun C hC_comp hC_sub ↦ by
      dsimp only [ν, ν₀]
      simp_rw [fun k ↦ refractorMeasureGtNegOne_toReal_eq hadm (hρ_near (φ k)) hz₁ hz₂ hA
        hf_int hf_nn hC_comp.isClosed.measurableSet,
        refractorMeasureGtNegOne_toReal_eq hadm hρ₀ hz₁ hz₂ hA hf_int hf_nn
          hC_comp.isClosed.measurableSet]
      exact limsup_refractorMeasureValGtNegOne_le hadm (fun k ↦ hρ_near (φ k)) hC₂_pos
        (fun k x hx ↦ (hρ_C2 (φ k) x hx).1) hpt hz₁ hz₂ hA hf_int hf_nn hC_comp hC_sub)
    (fun G hG_open ↦ by
      dsimp only [ν, ν₀]
      simp_rw [fun k ↦ refractorMeasureGtNegOne_toReal_eq hadm (hρ_near (φ k)) hz₁ hz₂ hA
        hf_int hf_nn hG_open.measurableSet,
        refractorMeasureGtNegOne_toReal_eq hadm hρ₀ hz₁ hz₂ hA hf_int hf_nn
          hG_open.measurableSet]
      exact refractorMeasureValGtNegOne_le_liminf hadm (fun k ↦ hρ_near (φ k)) hC₂_pos
        (fun k x hx ↦ (hρ_C2 (φ k) x hx).1) hpt hz₁ hz₂ hA hf_int hf_nn
        (isClosed_closure.sdiff hG_open))
  refine ⟨ρ₀, (isWeakSolutionGtNegOne_def κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ₀).mpr
    ⟨hρ₀, fun ω hω_sub hω_meas ↦ ?_⟩, fun ω hω_sub hω_meas hP₀_not ↦ ?_⟩
  · refine (ENNReal.ofReal_toReal (ne_top_of_le_ne_top hμ_fin (measure_mono hω_sub))).symm.trans_le
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← refractorMeasureGtNegOne_toReal_eq hadm hρ₀ hz₁ hz₂ hA hf_int hf_nn hω_meas]
    exact happrox.1 ω hω_sub hω_meas
  · rw [← refractorMeasureGtNegOne_toReal_eq hadm hρ₀ hz₁ hz₂ hA hf_int hf_nn hω_meas]
    exact happrox.2 ω hω_sub hω_meas hP₀_not

/-- Anchored weak-solution existence for $-1 < \kappa < 0$ under the uniform refracted-ray
margin `(2.7)` without shrinking $r_0$. -/
theorem thm1_2_existence_gt_neg_one_with_anchor_of_hmargin {n : ℕ}
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp ε : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P₀ : EuclideanSpace ℝ (Fin n)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) (hε : 0 < ε)
    (hmargin : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ)
    (hμ_fin : μ (closure D) ≠ ⊤)
    (hB5 : (μ (closure D)).toReal ≤
      (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hP₀_mem : P₀ ∈ closure D) (hP₀_supp : P₀ ∈ (μ.restrict (closure D)).support) :
    ∃ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ ∧
        ∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω → P₀ ∉ ω →
          refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω = (μ ω).toReal :=
  thm1_2_core_gt_neg_one hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hμ_fin
    (Or.inr ⟨ε, hε, hmargin, hB5⟩) hP₀_mem hP₀_supp

/-- Existence of a weak solution for any finite Borel measure $\mu$ on $\overline{D}$ with a
prescribed anchor point $P_0 \in \mathrm{supp}(\mu|_{\overline{D}})$ in the regime
$-1 < \kappa < 0$ (`Theorem 1.2`), directly under `(B4)`, `(B5)`, and Fresnel non-degeneracy,
satisfying exact energy equality $G_{\mathcal{R}}(\omega) = \mu(\omega)$ on all Borel sets
$\omega \subseteq \overline{D}$ avoiding $P_0$. -/
theorem thm1_2_existence_gt_neg_one_with_anchor {n : ℕ}
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp ε : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P₀ : EuclideanSpace ℝ (Fin n)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) (hε : 0 < ε)
    (hB4 : ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ)
    (hμ_fin : μ (closure D) ≠ ⊤)
    (hB5 : (μ (closure D)).toReal ≤
      (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (h_nondeg :
      (μ (closure D)).toReal <
        (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
          ∫ x in closure Ω, f x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ∨
      fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 <
        fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε) ∨
      fresnelReflectionCoeff κ z₁ z₂ A_par A_perp (κ + ε) <
        fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε) ∨
      ∃ δ > 0, ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
        κ + ε + δ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ)
    (hP₀_mem : P₀ ∈ closure D) (hP₀_supp : P₀ ∈ (μ.restrict (closure D)).support) :
    ∃ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ ∧
        ∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω → P₀ ∉ ω →
          refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω = (μ ω).toReal := by
  obtain ⟨r', _, hr', hadm', h_alt⟩ := exists_shrunk_r_strict_or_margin_gt_neg_one
    hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hε hB4 hB5 h_nondeg
  obtain ⟨ρ, hsol, h_off⟩ :=
    thm1_2_core_gt_neg_one hadm' hc₀ hf_lb hf_int hz₁ hz₂ hA hμ_fin h_alt hP₀_mem hP₀_supp
  exact ⟨ρ, isWeakSolutionGtNegOne_mono_r0 hr' hsol, h_off⟩

private lemma thm1_2_no_anchor_core_gt_neg_one {n : ℕ}
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hμ_fin : μ (closure D) ≠ ⊤)
    (h_strict_or_margin :
      (∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
        IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ → (μ (closure D)).toReal <
          ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∨
      ∃ ε > 0,
        (∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
          κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
            ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
              (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ) ∧
        (μ (closure D)).toReal ≤
          (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
            ∫ x in closure Ω, f x
              ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∃ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ := by
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, _, _, _, _, _, hD_comp, ⟨P₀_any, hP₀_any⟩, -⟩
  by_cases hμ_zero : μ (closure D) = 0
  · have h_int_ge : ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
        IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ → (μ (closure D)).toReal ≤
          ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
      rcases h_strict_or_margin with hstrict | ⟨ε, hε, hmargin, hB5⟩
      · exact fun ρ hρ ↦ (hstrict ρ hρ).le
      · exact integral_ge_of_margin_gt_neg_one hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hε hmargin hB5
    exact ⟨_, (singleOvalGtNegOne_solution hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hμ_fin h_int_ge
      hP₀_any (measure_mono_null Set.sdiff_subset hμ_zero)).1⟩
  · have hμ_pos : 0 < μ (closure D) := pos_iff_ne_zero.mpr hμ_zero
    have hsupp_ne : ((μ.restrict (closure D)).support ∩ closure D).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have hcov : ∀ P ∈ closure D, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
          IsOpen U ∧ P ∈ U ∧ (μ.restrict (closure D)) U = 0 := fun P hP ↦ by
        have hnot : P ∉ (μ.restrict (closure D)).support :=
          fun h ↦ Set.notMem_empty P (h_empty ▸ ⟨h, hP⟩)
        rw [Measure.notMem_support_iff, Filter.eventually_smallSets] at hnot
        obtain ⟨V, hV_nhds, hV_zero⟩ := hnot
        obtain ⟨U, hUV, hU_open, hPU⟩ := _root_.mem_nhds_iff.mp hV_nhds
        exact ⟨U, hU_open, hPU, hV_zero U hUV⟩
      choose U hU_open hPU hU_zero using hcov
      classical
      let U' : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
        fun P ↦ if h : P ∈ closure D then U P h else (closure D)ᶜ
      have hU'_open : ∀ P, IsOpen (U' P) := fun P ↦ by
        dsimp [U']; split_ifs with h
        · exact hU_open P h
        · exact isClosed_closure.isOpen_compl
      have hU'_zero : ∀ P, (μ.restrict (closure D)) (U' P) = 0 := fun P ↦ by
        dsimp [U']; split_ifs with h
        · exact hU_zero P h
        · rw [Measure.restrict_apply' isClosed_closure.measurableSet, compl_inter_self,
            measure_empty]
      obtain ⟨t, ht⟩ := hD_comp.elim_finite_subcover U' hU'_open
        (fun P hP ↦ Set.mem_iUnion.mpr ⟨P, by dsimp [U']; split_ifs; exact hPU P hP⟩)
      have hzero : μ (closure D) = 0 := by
        rw [← Measure.restrict_apply_self μ (closure D)]
        exact le_antisymm ((measure_mono ht).trans ((measure_biUnion_finset_le _ _).trans
          (by simp [hU'_zero]))) zero_le
      exact hμ_pos.ne' hzero
    obtain ⟨P₀, hP₀_supp, hP₀_mem⟩ := hsupp_ne
    obtain ⟨ρ, hsol, -⟩ := thm1_2_core_gt_neg_one hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hμ_fin
      h_strict_or_margin hP₀_mem hP₀_supp
    exact ⟨ρ, hsol⟩

/-- Existence of a weak solution for any finite Borel measure $\mu$ on $\overline{D}$ in the
regime $-1 < \kappa < 0$ under the uniform refracted-ray margin `(2.7)` without shrinking $r_0$. -/
theorem thm1_2_existence_gt_neg_one_of_hmargin {n : ℕ}
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp ε : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) (hε : 0 < ε)
    (hmargin : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ)
    (hμ_fin : μ (closure D) ≠ ⊤)
    (hB5 : (μ (closure D)).toReal ≤
      (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∃ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ :=
  thm1_2_no_anchor_core_gt_neg_one hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hμ_fin
    (Or.inr ⟨ε, hε, hmargin, hB5⟩)

/-- Existence of a weak solution for any finite Borel measure $\mu$ on $\overline{D}$ in the
regime $-1 < \kappa < 0$ (`Theorem 1.2`), directly under `(B4)`, `(B5)`, and Fresnel
non-degeneracy. -/
theorem thm1_2_existence_gt_neg_one {n : ℕ}
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp ε : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) (hε : 0 < ε)
    (hB4 : ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ)
    (hμ_fin : μ (closure D) ≠ ⊤)
    (hB5 : (μ (closure D)).toReal ≤
      (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (h_nondeg :
      (μ (closure D)).toReal <
        (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
          ∫ x in closure Ω, f x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ∨
      fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 <
        fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε) ∨
      fresnelReflectionCoeff κ z₁ z₂ A_par A_perp (κ + ε) <
        fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε) ∨
      ∃ δ > 0, ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
        κ + ε + δ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ) :
    ∃ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ := by
  obtain ⟨r', _, hr', hadm', h_alt⟩ := exists_shrunk_r_strict_or_margin_gt_neg_one
    hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hε hB4 hB5 h_nondeg
  obtain ⟨ρ, hsol⟩ :=
    thm1_2_no_anchor_core_gt_neg_one hadm' hc₀ hf_lb hf_int hz₁ hz₂ hA hμ_fin h_alt
  exact ⟨ρ, isWeakSolutionGtNegOne_mono_r0 hr' hsol⟩

/-! ### Section 4: Concrete non-degenerate $\mathbb{R}^3$ witness -/

/-- Joint non-vacuity witness in $\mathbb{R}^3$ instantiating all hypotheses of the anchored
weak-solution existence theorem for $-1 < \kappa < 0$ with an open cap $\Omega \subset S^2$,
non-singleton compact $D \subset \mathbb{R}^3$, $z_1 \ne z_2$, $A_\parallel \ne 0$,
$A_\perp \ne 0$, and $0 < \mu(\overline{D} \setminus \{P_0\})$. -/
theorem nonvacuity_thm1_2_R3 :
    ∃ (κ τ r₀ c₀ z₁ z₂ A_par A_perp ε : ℝ)
      (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (D : Set (EuclideanSpace ℝ (Fin 3)))
      (P₀ : EuclideanSpace ℝ (Fin 3))
      (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
      (μ : Measure (EuclideanSpace ℝ (Fin 3)))
      (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ),
      AdmissibleDomainsGtNegOne κ τ r₀ Ω D ∧
      z₁ ≠ z₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧ A_par ≠ 0 ∧ A_perp ≠ 0 ∧
      ¬ D.Subsingleton ∧ IsCompact D ∧
      0 < c₀ ∧ (∀ x ∈ closure Ω, c₀ ≤ f x) ∧
      IntegrableOn f (closure Ω)
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ∧
      0 < ε ∧ (∀ x ∈ closure Ω, ∀ Q ∈ closure D,
        κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), ‖Q‖⁻¹ • Q⟫_ℝ) ∧
      μ (closure D) ≠ ⊤ ∧
      (μ (closure D)).toReal <
        (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
          ∫ x in closure Ω, f x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ∧
      P₀ ∈ closure D ∧
      P₀ ∈ (μ.restrict (closure D)).support ∧
      0 < μ (closure D \ {P₀}) ∧
      IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ ∧
      (∀ ω : Set (EuclideanSpace ℝ (Fin 3)), ω ⊆ closure D → MeasurableSet ω → P₀ ∉ ω →
        refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω = (μ ω).toReal) := by
  let κ : ℝ := -1 / 2
  let τ : ℝ := 1 / 10
  let r₀ : ℝ := 1 / 30
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let P₀ : EuclideanSpace ℝ (Fin 3) := e₀
  let P₁ : EuclideanSpace ℝ (Fin 3) := (4 / 5 : ℝ) • e₀ + (3 / 5 : ℝ) • e₁
  have hP₀_norm : ‖P₀‖ = 1 := by simp [P₀, e₀]
  have hP₁_norm : ‖P₁‖ = 1 := by
    have hsq : ‖P₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, P₁, e₀, e₁]; norm_num
    nlinarith [norm_nonneg P₁]
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP₀_norm; norm_num at hP₀_norm
  have hP_ne : P₀ ≠ P₁ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [P₀, P₁, e₀, e₁] at h0; norm_num at h0
  let Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {x | (99 / 100 : ℝ) < ⟪x.1, P₀⟫_ℝ}
  let x_ref : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨P₀, by rw [mem_sphere_zero_iff_norm, hP₀_norm]⟩
  have hx_ref_mem : x_ref ∈ Ω := by
    simp only [Ω, Set.mem_ofPred_eq, x_ref]
    rw [real_inner_self_eq_norm_sq, hP₀_norm, one_pow]; norm_num
  have hΩ_open : IsOpen Ω :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hcl_sub : closure Ω ⊆ {x | (99 / 100 : ℝ) ≤ ⟪x.1, P₀⟫_ℝ} := closure_minimal
    (fun _ (hx : (99 / 100 : ℝ) < _) ↦ hx.le)
    (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const))
  have hfront_zero :
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (frontier Ω) = 0 := by
    refine measure_mono_null (fun x ⟨hx_cl, hx_nint⟩ ↦ ?_)
      (toSphere_hyperplane_eq_zero (by decide) hP₀_ne (99 / 100))
    rw [hΩ_open.interior_eq] at hx_nint
    exact le_antisymm (not_lt.mp hx_nint) (hcl_sub hx_cl)
  let D : Set (EuclideanSpace ℝ (Fin 3)) := {P₀, P₁}
  have hD_fin : D.Finite := by simp [D]
  have hD_closed : IsClosed D := hD_fin.isClosed
  have hD_comp : IsCompact D := hD_fin.isCompact
  have hD_nonsing : ¬ D.Subsingleton := fun hs ↦ hP_ne (hs (by simp [D]) (by simp [D]))
  have hang : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, (τ - κ) * ‖Q‖ ≤ ⟪x.1, Q⟫_ℝ := fun x hx Q hQ ↦ by
    have hx₀_ge : (99 / 100 : ℝ) ≤ x.1 0 := by simpa [PiLp.inner_apply, P₀, e₀] using hcl_sub hx
    have hnorm_sq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have hsq : ‖x.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at hsq
    have hx₁_ge : -(3 / 20 : ℝ) ≤ x.1 1 :=
      (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x.1 2)]) (by norm_num)).1
    rw [hD_closed.closure_eq] at hQ
    rcases hQ with rfl | rfl
    · rw [hP₀_norm, show ⟪x.1, P₀⟫_ℝ = x.1 0 by simp [PiLp.inner_apply, P₀, e₀]]
      dsimp [τ, κ]; linarith
    · rw [hP₁_norm, show ⟪x.1, P₁⟫_ℝ = 4 / 5 * x.1 0 + 3 / 5 * x.1 1 by
        simp [PiLp.inner_apply, P₁, e₀, e₁, Fin.sum_univ_three]]
      dsimp [τ, κ]; linarith
  have hinfDist : Metric.infDist 0 (closure D) = 1 := by
    rw [hD_closed.closure_eq]
    refine le_antisymm ?_ ((Metric.le_infDist ⟨P₀, by simp [D]⟩).mpr fun w hw ↦ ?_)
    · exact (Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin 3))) (y := P₀)
        (by simp [D])).trans_eq (by rw [dist_zero_left, hP₀_norm])
    · rcases hw with rfl | rfl <;> rw [dist_zero_left] <;> [rw [hP₀_norm]; rw [hP₁_norm]]
  have huniq : IsRayTargetUnique Ω D r₀ := by
    rw [isRayTargetUnique_def, hD_closed.closure_eq]
    intro z hz m _ w₁ hw₁ w₂ hw₂
    rcases mem_truncatedCone_iff.mp hz with ⟨x, _, t, ht_pos, ht_le, rfl⟩
    rcases hw₁ with ⟨hw₁D, t₁, -, rfl⟩; rcases hw₂ with ⟨hw₂D, t₂, -, rfl⟩
    let v : EuclideanSpace ℝ (Fin 3) := (3 : ℝ) • e₀ + (1 : ℝ) • e₁
    have hvP₀ : ⟪v, P₀⟫_ℝ = 3 := by simp [PiLp.inner_apply, v, P₀, e₀, e₁]
    have hvP₁ : ⟪v, P₁⟫_ℝ = 3 := by
      simp [PiLp.inner_apply, v, P₁, e₀, e₁, Fin.sum_univ_three]; norm_num
    have hvw₁ : ⟪v, t • x.1 + t₁ • m⟫_ℝ = 3 := by rcases hw₁D with h | h <;> rw [h] <;> assumption
    have hvw₂ : ⟪v, t • x.1 + t₂ • m⟫_ℝ = 3 := by rcases hw₂D with h | h <;> rw [h] <;> assumption
    by_cases ht12 : t₁ = t₂
    · rw [ht12]
    · have hsub : (t₁ - t₂) * ⟪v, m⟫_ℝ = 0 := by
        have h1 : ⟪v, t • x.1 + t₁ • m⟫_ℝ - ⟪v, t • x.1 + t₂ • m⟫_ℝ = 0 := by linarith
        simp only [inner_add_right, real_inner_smul_right] at h1; linarith
      have hvm := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht12)
      simp only [inner_add_right, real_inner_smul_right, hvm, mul_zero, add_zero] at hvw₁
      have hv_norm : ‖v‖ ^ 2 = 10 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, v, e₀, e₁]; norm_num
      have hcs : |⟪v, x.1⟫_ℝ| ≤ ‖v‖ := by
        simpa [norm_eq_of_mem_sphere x] using abs_real_inner_le_norm v x.1
      have h1 : |t * ⟪v, x.1⟫_ℝ| ≤ r₀ * ‖v‖ := by
        rw [abs_mul, abs_of_pos ht_pos]
        exact mul_le_mul ht_le hcs (abs_nonneg _) (by dsimp [r₀]; norm_num)
      have hsq_bad : (t * ⟪v, x.1⟫_ℝ) ^ 2 ≤ (r₀ * ‖v‖) ^ 2 :=
        sq_le_sq' (by linarith [abs_le.mp h1]) (by linarith [abs_le.mp h1])
      have hnum : (3 : ℝ) ^ 2 ≤ r₀ ^ 2 * 10 := by nlinarith [hvw₁, hv_norm, hsq_bad]
      dsimp [r₀] at hnum; norm_num at hnum
  have hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D := by
    rw [admissibleDomainsGtNegOne_def]
    refine ⟨by decide, by dsimp [κ]; norm_num, by dsimp [κ]; norm_num, hΩ_open,
      ⟨x_ref, hx_ref_mem⟩, hfront_zero, ?_, ?_, ?_, by dsimp [τ]; norm_num,
      by dsimp [τ, κ]; norm_num, hang, by dsimp [r₀]; norm_num,
      by rw [hinfDist]; dsimp [τ, κ, r₀]; norm_num, huniq⟩
    · rw [hD_closed.closure_eq]; exact hD_comp
    · rw [hD_closed.closure_eq]; exact ⟨P₀, by simp [D]⟩
    · rw [hD_closed.closure_eq]; rintro (h0 | h0)
      · exact hP₀_ne h0.symm
      · have h1 := congrArg norm h0; rw [norm_zero, hP₁_norm] at h1; norm_num at h1
  let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun _ ↦ 1
  have hf_int : IntegrableOn f (closure Ω) μ_sph := by
    change Integrable (fun _ ↦ (1 : ℝ)) (μ_sph.restrict (closure Ω)); exact integrable_const 1
  have hμ_pos : 0 < μ_sph.real (closure Ω) := ENNReal.toReal_pos
    ((toSphere_pos_of_isOpen_nonempty (by decide) hΩ_open ⟨x_ref, hx_ref_mem⟩).trans_le
      (measure_mono subset_closure)).ne' (measure_ne_top μ_sph (closure Ω))
  have hB4 : ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
      κ + (1 / 2 : ℝ) ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), ‖Q‖⁻¹ • Q⟫_ℝ := fun x hx Q hQ ↦ by
    have hQ_norm : ‖Q‖ = 1 := by
      rw [hD_closed.closure_eq] at hQ; rcases hQ with rfl | rfl <;> assumption
    have h1 := hang x hx Q hQ
    rw [hQ_norm, mul_one] at h1; rw [hQ_norm, inv_one, one_smul]
    dsimp [τ, κ] at h1 ⊢; linarith
  let c_mass : ℝ := (1 / 4 : ℝ) * μ_sph.real (closure Ω)
  have hc_pos : 0 < c_mass := mul_pos (by norm_num) hμ_pos
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    ENNReal.ofReal c_mass • Measure.dirac P₀ + ENNReal.ofReal c_mass • Measure.dirac P₁
  have hP₀_cl : P₀ ∈ closure D := by rw [hD_closed.closure_eq]; simp [D]
  have hP₁_cl : P₁ ∈ closure D := by rw [hD_closed.closure_eq]; simp [D]
  have hμ_cl : μ (closure D) = ENNReal.ofReal c_mass + ENNReal.ofReal c_mass := by simp [μ, D]
  have hμ_fin : μ (closure D) ≠ ⊤ := by rw [hμ_cl]; simp
  have hB5_lt : (μ (closure D)).toReal <
      (1 - fresnelUpperBound κ 1 2 1 1 (κ + (1 / 2 : ℝ))) * ∫ x in closure Ω, f x ∂μ_sph := by
    have hf_val : ∫ x in closure Ω, f x ∂μ_sph = μ_sph.real (closure Ω) := by
      simp [f, smul_eq_mul]
    have hC : fresnelUpperBound κ 1 2 1 1 (κ + (1 / 2 : ℝ)) = 53 / 225 := by
      simp only [fresnelUpperBound_def, fresnelP_def, fresnelQ_def]; dsimp [κ]; norm_num
    have hμ_real : (μ (closure D)).toReal = 2 * c_mass := by
      rw [hμ_cl, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hc_pos.le, two_mul]
    rw [hμ_real, hC, hf_val]; dsimp [c_mass]; linarith
  have hP₀_supp : P₀ ∈ (μ.restrict (closure D)).support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rw [Measure.restrict_apply' isClosed_closure.measurableSet]
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc_pos) ?_
    calc ENNReal.ofReal c_mass = (ENNReal.ofReal c_mass • Measure.dirac P₀) {P₀} := by simp
      _ ≤ μ {P₀} := le_self_add
      _ ≤ μ (U ∩ closure D) :=
        measure_mono (Set.singleton_subset_iff.mpr ⟨mem_of_mem_nhds hU, hP₀_cl⟩)
  have hμ_diff : 0 < μ (closure D \ {P₀}) := by
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc_pos) ?_
    calc ENNReal.ofReal c_mass = (ENNReal.ofReal c_mass • Measure.dirac P₁) {P₁} := by simp
      _ ≤ μ {P₁} := le_add_self
      _ ≤ μ (closure D \ {P₀}) := measure_mono
          (Set.singleton_subset_iff.mpr ⟨hP₁_cl, fun h ↦ hP_ne h.symm⟩)
  obtain ⟨ρ, hsol, h_off⟩ := thm1_2_existence_gt_neg_one_with_anchor hadm
    (by norm_num : (0 : ℝ) < 1) (fun _ _ ↦ le_rfl) hf_int (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hB4 hμ_fin hB5_lt.le (Or.inl hB5_lt) hP₀_cl hP₀_supp
  exact ⟨κ, τ, r₀, 1, 1, 2, 1, 1, 1 / 2, Ω, D, P₀, f, μ, ρ, hadm, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hD_nonsing, hD_comp, by norm_num, fun _ _ ↦ le_rfl,
    hf_int, by norm_num, hB4, hμ_fin, hB5_lt, hP₀_cl, hP₀_supp, hμ_diff, hsol, h_off⟩

end

end Papers.arxiv_2603_10483
