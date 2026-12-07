module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Subham Pal,
   "Characterisation of Convergence, Boundedness and Unboundedness in Solutions of Second Order
   Linear Differential Equations", arXiv:2603.25545v1, https://arxiv.org/abs/2603.25545v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25545.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Uniform Convergence of the Iterated Sliding Integral Functional (`arXiv:2603.25545`)

This module formalizes Section 5 of Appleby and Pal (`arXiv:2603.25545`), proving:
- **Lemma 13** (`iteratedAvg_add_left`, `iteratedAvg_add_right`): the decomposition identity
  $F_{\Theta + \delta e_k}(t) = F_\Theta(t) + F_{\Theta_\delta}(t - \theta_k)$ for
  $\Theta = (\theta_1, \theta_2) \in [0, 1]^2$, $\delta \ge 0$, and $t \ge 2 + 2\delta$;
- Joint continuity (`continuousOn_iteratedAvg`) of $(\theta_1, \theta_2) \mapsto
  F_{(\theta_1, \theta_2)}(t)$ on $[0, 1]^2$ for each $t \ge 0$;
- **Theorem 12** (`uniform_tendsto_iteratedAvg_zero`, `tendsto_sSup_iteratedAvg_zero`,
  `limsupSupIteratedAvg_eq_zero_of_pointwise`): pointwise convergence $F_\Theta(t) \to 0$ as
  $t \to \infty$ for all $\Theta \in [0, 1]^2$ implies uniform convergence on $[0, 1]^2$,
  established via the Baire Category Theorem, box shifting, and $N$-subdivision under standard
  Lean axioms.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2603_25545

/-! ### 1. Primitive Representation, Joint Continuity, and Lemma 13 (Decomposition Identity) -/

private noncomputable def prim1 (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f s

private lemma ii_of_loc {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f volume a b := by
  have hint : ∀ c ≥ (0 : ℝ), IntervalIntegrable f volume 0 c := fun c hc ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc).mpr
      ((hf.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
  exact (hint a ha).symm.trans (hint b hb)

private lemma ii_of_contOn {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable h volume a b :=
  (hh.mono (Set.Icc_subset_Ici_self.trans
    (Set.Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc hab

private lemma integral_eq_prim1_sub {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ s in a..b, f s) = prim1 f b - prim1 f a := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (ii_of_loc hf le_rfl ha) (ii_of_loc hf ha hb)
  simp only [prim1] at *; linarith

private lemma continuousOn_prim1 {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    ContinuousOn (prim1 f) (Set.Ici 0) := by
  intro s hs
  have hT : 0 ≤ s + 1 := by linarith [show (0 : ℝ) ≤ s from hs]
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (ii_of_loc hf le_rfl hT) left_mem_uIcc
  rw [Set.uIcc_of_le hT] at hprim
  exact (hprim.continuousWithinAt ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Set.Iio (s + 1), isOpen_Iio, lt_add_one s,
      fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩)

private lemma movingAvg_eq_prim1_sub {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {θ t : ℝ} (ht : 0 ≤ t) :
    movingAvg f θ t = prim1 f t - prim1 f (max (t - θ) 0) := by
  rw [movingAvg_def]; exact integral_eq_prim1_sub hf (le_max_right (t - θ) 0) ht

private lemma continuousOn_movingAvg_prod {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    ContinuousOn (fun p : ℝ × ℝ ↦ movingAvg f p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  have hprim := continuousOn_prim1 hf
  exact ((hprim.comp continuous_snd.continuousOn
      (fun _ (hp : _ ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ↦ hp.2)).sub
    (hprim.comp ((continuous_snd.sub continuous_fst).max continuous_const).continuousOn
      (fun _ _ ↦ le_max_right _ _))).congr
    fun _ (hp : _ ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ↦ movingAvg_eq_prim1_sub hf hp.2

private lemma continuousOn_movingAvg_right {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) (θ : ℝ) :
    ContinuousOn (fun s ↦ movingAvg f θ s) (Set.Ici 0) :=
  ((continuousOn_prim1 hf).sub ((continuousOn_prim1 hf).comp
    ((continuous_id.sub continuous_const).max continuous_const).continuousOn
    fun _ _ ↦ le_max_right _ _)).congr fun _ hs ↦ movingAvg_eq_prim1_sub hf hs

private lemma locallyIntegrableOn_movingAvg {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) (θ : ℝ) :
    LocallyIntegrableOn (fun s ↦ movingAvg f θ s) (Set.Ici 0) volume :=
  (continuousOn_movingAvg_right hf θ).locallyIntegrableOn measurableSet_Ici

/-- Joint continuity of `(θ₁, θ₂) ↦ iteratedAvg f θ₁ θ₂ t` on `[0, 1]²` for fixed `t ≥ 0`. -/
theorem continuousOn_iteratedAvg {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedAvg f p.1 p.2 t)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  have hg_ucont : UniformContinuousOn (fun q : ℝ × ℝ ↦ movingAvg f q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) t) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((continuousOn_movingAvg_prod hf).mono
        (Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self))
  have hη_pos : 0 < ε / (2 * (t + 1)) := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.uniformContinuousOn_iff.mp hg_ucont
    (ε / (2 * (t + 1))) hη_pos
  obtain ⟨δ₂, hδ₂, hδ₂_bound⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_prim1 (locallyIntegrableOn_movingAvg hf p.2) (max (t - p.1) 0) (le_max_right _ _))
    (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hdist ↦ ?_⟩
  have hq1_mem : max (t - q.1) 0 ∈ Set.Ici (0 : ℝ) := le_max_right _ _
  have ha_le : max (t - q.1) 0 ≤ t := max_le (sub_le_self t hq.1.1) ht
  have hterm1 : |iteratedAvg f q.1 q.2 t - iteratedAvg f q.1 p.2 t| < ε / 2 := by
    rw [iteratedAvg_eq_movingAvg, iteratedAvg_eq_movingAvg, movingAvg_def, movingAvg_def,
      ← intervalIntegral.integral_sub
        (ii_of_loc (locallyIntegrableOn_movingAvg hf q.2) hq1_mem ht)
        (ii_of_loc (locallyIntegrableOn_movingAvg hf p.2) hq1_mem ht)]
    have hpt : ∀ s ∈ Set.uIoc (max (t - q.1) 0) t,
        ‖movingAvg f q.2 s - movingAvg f p.2 s‖ ≤ ε / (2 * (t + 1)) := by
      intro s hs; rw [Set.uIoc_of_le ha_le] at hs
      have hs_mem : s ∈ Set.Icc (0 : ℝ) t := ⟨hq1_mem.trans hs.1.le, hs.2⟩
      have hqd : dist (q.2, s) (p.2, s) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact (by rw [Prod.dist_eq]; exact le_max_right _ _ : dist q.2 p.2 ≤ dist q p).trans_lt
          (hdist.trans_le (min_le_left δ₁ δ₂))
      exact (hδ₁_bound (q.2, s) ⟨hq.2, hs_mem⟩ (p.2, s) ⟨hp.2, hs_mem⟩ hqd).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hnorm
    calc |∫ s in max (t - q.1) 0..t, (movingAvg f q.2 s - movingAvg f p.2 s)|
      _ ≤ ε / (2 * (t + 1)) * |t - max (t - q.1) 0| := hnorm
      _ ≤ ε / (2 * (t + 1)) * t := by
          rw [abs_of_nonneg (sub_nonneg.mpr ha_le)]
          exact mul_le_mul_of_nonneg_left (sub_le_self t hq1_mem) hη_pos.le
      _ < ε / (2 * (t + 1)) * (t + 1) := mul_lt_mul_of_pos_left (lt_add_one t) hη_pos
      _ = ε / 2 := by field_simp
  have hterm2 : |iteratedAvg f q.1 p.2 t - iteratedAvg f p.1 p.2 t| < ε / 2 := by
    rw [iteratedAvg_eq_movingAvg, iteratedAvg_eq_movingAvg,
      movingAvg_eq_prim1_sub (locallyIntegrableOn_movingAvg hf p.2) ht,
      movingAvg_eq_prim1_sub (locallyIntegrableOn_movingAvg hf p.2) ht,
      show prim1 (movingAvg f p.2) t - prim1 (movingAvg f p.2) (max (t - q.1) 0) -
        (prim1 (movingAvg f p.2) t - prim1 (movingAvg f p.2) (max (t - p.1) 0)) =
        -(prim1 (movingAvg f p.2) (max (t - q.1) 0) -
          prim1 (movingAvg f p.2) (max (t - p.1) 0)) by ring,
      abs_neg, ← Real.dist_eq]
    have hlip : dist (max (t - q.1) 0) (max (t - p.1) 0) ≤ dist q.1 p.1 := by
      rw [Real.dist_eq, Real.dist_eq]
      calc |max (t - q.1) 0 - max (t - p.1) 0|
        _ ≤ |(t - q.1) - (t - p.1)| := (abs_max_sub_max_le_max _ _ _ _).trans_eq (by simp)
        _ = |q.1 - p.1| := by rw [show (t - q.1) - (t - p.1) = -(q.1 - p.1) by ring, abs_neg]
    have hd1 : dist q.1 p.1 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_left _ _
    exact hδ₂_bound hq1_mem (hlip.trans_lt (hd1.trans_lt (hdist.trans_le (min_le_right δ₁ δ₂))))
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hterm1 hterm2).trans_eq (add_halves ε))

/-- **Lemma 13 (Decomposition Identity, `k = 1`)**: for `θ₁, θ₂ ∈ [0, 1]`, `δ ≥ 0`, and
`t ≥ 2 + 2 * δ`, `F_{(θ₁ + δ, θ₂)}(t) = F_{(θ₁, θ₂)}(t) + F_{(δ, θ₂)}(t - θ₁)`. -/
theorem iteratedAvg_add_left {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {θ₁ θ₂ δ t : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (_hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 ≤ δ) (ht : 2 + 2 * δ ≤ t) :
    iteratedAvg f (θ₁ + δ) θ₂ t = iteratedAvg f θ₁ θ₂ t + iteratedAvg f δ θ₂ (t - θ₁) := by
  have hg := locallyIntegrableOn_movingAvg hf θ₂
  have ht1 : 0 ≤ t - θ₁ - δ := by linarith [hθ₁.2]
  have ht2 : 0 ≤ t - θ₁ := by linarith [hθ₁.2]
  rw [iteratedAvg_eq_movingAvg, iteratedAvg_eq_movingAvg, iteratedAvg_eq_movingAvg,
    movingAvg_def, movingAvg_def, movingAvg_def,
    max_eq_left (by linarith), max_eq_left ht2, max_eq_left ht1,
    show t - (θ₁ + δ) = t - θ₁ - δ by ring, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (ii_of_loc hg ht1 ht2) (ii_of_loc hg ht2 (by linarith))).symm

/-- **Lemma 13 (Decomposition Identity, `k = 2`)**: for `θ₁, θ₂ ∈ [0, 1]`, `δ ≥ 0`, and
`t ≥ 2 + 2 * δ`, `F_{(θ₁, θ₂ + δ)}(t) = F_{(θ₁, θ₂)}(t) + F_{(θ₁, δ)}(t - θ₂)`. -/
theorem iteratedAvg_add_right {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {θ₁ θ₂ δ t : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 ≤ δ) (ht : 2 + 2 * δ ≤ t) :
    iteratedAvg f θ₁ (θ₂ + δ) t = iteratedAvg f θ₁ θ₂ t + iteratedAvg f θ₁ δ (t - θ₂) := by
  have ht1 : 0 ≤ t - θ₁ := by linarith [hθ₁.2]
  have ht2 : 0 ≤ t := by linarith
  have ht3 : 0 ≤ t - θ₂ - θ₁ := by linarith [hθ₁.2, hθ₂.2]
  have ht4 : 0 ≤ t - θ₂ := by linarith [hθ₂.2]
  have hinner : ∀ s ∈ Set.uIcc (t - θ₁) t,
      movingAvg f (θ₂ + δ) s = movingAvg f θ₂ s + movingAvg f δ (s - θ₂) := by
    intro s hs; rw [Set.uIcc_of_le (by linarith [hθ₁.1])] at hs
    have hs1 : 0 ≤ s - θ₂ - δ := by linarith [hs.1, hθ₁.2, hθ₂.2]
    have hs2 : 0 ≤ s - θ₂ := by linarith [hs.1, hθ₁.2, hθ₂.2]
    rw [movingAvg_def, movingAvg_def, movingAvg_def,
      max_eq_left (by linarith), max_eq_left hs2, max_eq_left hs1,
      show s - (θ₂ + δ) = s - θ₂ - δ by ring, add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (ii_of_loc hf hs1 hs2) (ii_of_loc hf hs2 (ht1.trans hs.1))).symm
  have hg2 : IntervalIntegrable (fun s ↦ movingAvg f δ (s - θ₂)) volume (t - θ₁) t := by
    have hcomp := (ii_of_loc (locallyIntegrableOn_movingAvg hf δ) ht3 ht4).comp_sub_right θ₂
    rwa [show t - θ₂ - θ₁ + θ₂ = t - θ₁ by ring, sub_add_cancel] at hcomp
  rw [iteratedAvg_eq_movingAvg, iteratedAvg_eq_movingAvg, iteratedAvg_eq_movingAvg,
    movingAvg_def, movingAvg_def, movingAvg_def, max_eq_left ht1, max_eq_left ht3,
    intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_add (ii_of_loc (locallyIntegrableOn_movingAvg hf θ₂) ht1 ht2) hg2]
  congr 1
  have hshift := intervalIntegral.integral_comp_sub_right (fun u ↦ movingAvg f δ u) θ₂
    (a := t - θ₁) (b := t)
  rwa [show t - θ₁ - θ₂ = t - θ₂ - θ₁ by ring] at hshift

/-! ### 2. Baire Category Theorem, Box Shift, and `N`-Subdivision Bound -/

private def paramSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private lemma exists_box_of_pointwise_tendsto {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hpt : ∀ p ∈ paramSquare, Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m₀ : ℕ) (α₁ β₁ α₂ β₂ : ℝ),
      0 ≤ α₁ ∧ α₁ < β₁ ∧ β₁ ≤ 1 ∧ 0 ≤ α₂ ∧ α₂ < β₂ ∧ β₂ ≤ 1 ∧
      ∀ p ∈ Set.Icc α₁ β₁ ×ˢ Set.Icc α₂ β₂, ∀ t ≥ (m₀ : ℝ), |iteratedAvg f p.1 p.2 t| ≤ ε := by
  let E : ℕ → Set paramSquare := fun m ↦ {x | ∀ t ≥ (m : ℝ), |iteratedAvg f x.1.1 x.1.2 t| ≤ ε}
  have hE_closed : ∀ m : ℕ, IsClosed (E m) := fun m ↦ by
    rw [show E m = ⋂ (t : {t : ℝ // (m : ℝ) ≤ t}),
      {x : paramSquare | |iteratedAvg f x.1.1 x.1.2 t.1| ≤ ε} by ext x; simp [E]]
    exact isClosed_iInter fun t ↦
      isClosed_le ((continuousOn_iteratedAvg hf ((Nat.cast_nonneg m).trans t.2)).domRestrict).norm
        continuous_const
  have hE_cover : (⋃ m : ℕ, E m) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, E]
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hpt x.1 x.2) ε hε
    obtain ⟨m, hm⟩ := exists_nat_ge T
    exact ⟨m, fun t ht ↦ by simpa only [Real.dist_eq, sub_zero] using (hT t (hm.trans ht)).le⟩
  have hS_baire : BaireSpace paramSquare :=
    (isClosed_Icc.prod isClosed_Icc).isGδ.baireSpace_of_t2Space_locallyCompactSpace
  have hex_int : ∃ m₀ : ℕ, (interior (E m₀)).Nonempty := by
    by_contra! hemp
    have h0 := @interior_iUnion_eq_empty_of_isClosed_nat paramSquare _ hS_baire E hE_closed
      fun m ↦ by rw [IsNowhereDense, (hE_closed m).closure_eq]; exact hemp m
    rw [hE_cover, interior_univ] at h0
    have h00 : (⟨((0 : ℝ), (0 : ℝ)), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩ :
        paramSquare) ∈ (Set.univ : Set paramSquare) := trivial
    rwa [h0] at h00
  obtain ⟨m₀, x₀, hx₀⟩ := hex_int
  rw [mem_interior_iff_mem_nhds, nhds_subtype_eq_comap, Filter.mem_comap] at hx₀
  obtain ⟨U, hU_nhds, hU_sub⟩ := hx₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨m₀, max 0 (x₀.1.1 - r / 2), min 1 (x₀.1.1 + r / 2),
    max 0 (x₀.1.2 - r / 2), min 1 (x₀.1.2 + r / 2),
    le_max_left _ _, ?_, min_le_left _ _, le_max_left _ _, ?_, min_le_left _ _, ?_⟩
  · exact max_lt (lt_min zero_lt_one (by linarith [x₀.2.1.1]))
      (lt_min (by linarith [x₀.2.1.2]) (by linarith))
  · exact max_lt (lt_min zero_lt_one (by linarith [x₀.2.2.1]))
      (lt_min (by linarith [x₀.2.2.2]) (by linarith))
  · intro p hp t ht
    have hpS : p ∈ paramSquare :=
      ⟨⟨(le_max_left _ _).trans hp.1.1, hp.1.2.trans (min_le_left _ _)⟩,
       ⟨(le_max_left _ _).trans hp.2.1, hp.2.2.trans (min_le_left _ _)⟩⟩
    refine @hU_sub ⟨p, hpS⟩ (hball ?_) t ht
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [(le_max_right (0 : ℝ) (x₀.1.1 - r / 2)).trans hp.1.1],
            by linarith [hp.1.2.trans (min_le_right (1 : ℝ) (x₀.1.1 + r / 2))]⟩,
           ⟨by linarith [(le_max_right (0 : ℝ) (x₀.1.2 - r / 2)).trans hp.2.1],
            by linarith [hp.2.2.trans (min_le_right (1 : ℝ) (x₀.1.2 + r / 2))]⟩⟩

/-- Uniform boundedness of `iteratedAvg f p.1 p.2 t` on `[0, 1]² × [0, ∞)` when
`iteratedAvg f p.1 p.2 t → 0` pointwise on `[0, 1]²`, proved via the Baire Category Theorem,
two-coordinate box shifting, and `N`-subdivision. -/
theorem uniform_bound_iteratedAvg_of_tendsto {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ≥ (0 : ℝ), ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      |iteratedAvg f p.1 p.2 t| ≤ M := by
  obtain ⟨m₀, α₁, β₁, α₂, β₂, hα₁0, hα₁β₁, hβ₁1, hα₂0, hα₂β₂, hβ₂1, hbox⟩ :=
    exists_box_of_pointwise_tendsto hf hpt zero_lt_one
  set δ := min (β₁ - α₁) (β₂ - α₂)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hα₁β₁) (sub_pos.mpr hα₂β₂)
  have hδ_one : δ ≤ 1 := (min_le_left _ _).trans (by linarith)
  set T₀ := max (m₀ : ℝ) (2 + 2 * δ)
  have hstep2a : ∀ {φ₁ x₂ τ : ℝ}, φ₁ ∈ Set.Icc 0 δ → x₂ ∈ Set.Icc α₂ β₂ → T₀ ≤ τ →
      |iteratedAvg f φ₁ x₂ τ| ≤ 2 := by
    intro φ₁ x₂ τ hφ₁ hx₂ hτ
    have hdecomp := iteratedAvg_add_left (t := τ + α₁) hf ⟨hα₁0, hα₁β₁.le.trans hβ₁1⟩
      ⟨hα₂0.trans hx₂.1, hx₂.2.trans hβ₂1⟩ hφ₁.1
      (by linarith [hφ₁.2, hτ, hα₁0, le_max_right (m₀ : ℝ) (2 + 2 * δ)])
    rw [add_sub_cancel_right] at hdecomp
    have hτ' : (m₀ : ℝ) ≤ τ + α₁ :=
      ((le_max_left (m₀ : ℝ) (2 + 2 * δ)).trans hτ).trans (by linarith)
    rw [show iteratedAvg f φ₁ x₂ τ =
      iteratedAvg f (α₁ + φ₁) x₂ (τ + α₁) - iteratedAvg f α₁ x₂ (τ + α₁) by linarith]
    exact (abs_sub _ _).trans ((add_le_add
      (hbox (α₁ + φ₁, x₂) ⟨⟨by linarith [hφ₁.1],
        by linarith [hφ₁.2, min_le_left (β₁ - α₁) (β₂ - α₂)]⟩, hx₂⟩ (τ + α₁) hτ')
      (hbox (α₁, x₂) ⟨⟨le_rfl, hα₁β₁.le⟩, hx₂⟩ (τ + α₁) hτ')).trans_eq (by norm_num))
  have hstep2b : ∀ {φ₁ φ₂ τ : ℝ}, φ₁ ∈ Set.Icc 0 δ → φ₂ ∈ Set.Icc 0 δ → T₀ ≤ τ →
      |iteratedAvg f φ₁ φ₂ τ| ≤ 4 := by
    intro φ₁ φ₂ τ hφ₁ hφ₂ hτ
    have hdecomp := iteratedAvg_add_right (t := τ + α₂) hf ⟨hφ₁.1, hφ₁.2.trans hδ_one⟩
      ⟨hα₂0, hα₂β₂.le.trans hβ₂1⟩ hφ₂.1
      (by linarith [hφ₂.2, hτ, hα₂0, le_max_right (m₀ : ℝ) (2 + 2 * δ)])
    rw [add_sub_cancel_right] at hdecomp
    have hτ' : T₀ ≤ τ + α₂ := hτ.trans (by linarith)
    rw [show iteratedAvg f φ₁ φ₂ τ =
      iteratedAvg f φ₁ (α₂ + φ₂) (τ + α₂) - iteratedAvg f φ₁ α₂ (τ + α₂) by linarith]
    exact (abs_sub _ _).trans ((add_le_add
      (hstep2a hφ₁ ⟨by linarith [hφ₂.1],
        by linarith [hφ₂.2, min_le_right (β₁ - α₁) (β₂ - α₂)]⟩ hτ')
      (hstep2a hφ₁ ⟨le_rfl, hα₂β₂.le⟩ hτ')).trans_eq (by norm_num))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (1 / δ)
  set N : ℕ := max 1 N₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 N₀))
  have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 N₀)
  set δ' : ℝ := 1 / (N : ℝ)
  have hδ'_le : δ' ≤ δ := by
    rw [div_le_iff₀ hN_pos]
    exact ((show (1 : ℝ) = (1 / δ) * δ by field_simp).trans_le
      (mul_le_mul_of_nonneg_right (hN₀.trans (Nat.cast_le.mpr (le_max_right 1 N₀)))
        hδ_pos.le)).trans_eq (mul_comm _ _)
  have hdiv_mem : ∀ {θ : ℝ}, θ ∈ Set.Icc (0 : ℝ) 1 → θ / (N : ℝ) ∈ Set.Icc 0 δ' := fun hθ ↦
    ⟨div_nonneg hθ.1 hN_pos.le, div_le_div_of_nonneg_right hθ.2 hN_pos.le⟩
  have hkφ_le1 : ∀ {k : ℕ} {φ : ℝ}, k ≤ N → φ ∈ Set.Icc 0 δ' → (k : ℝ) * φ ≤ 1 := fun hk hφ ↦
    (mul_le_mul (Nat.cast_le.mpr hk) hφ.2 hφ.1 (by positivity)).trans_eq
      (mul_one_div_cancel hN_pos.ne')
  have hcoord1 : ∀ (k : ℕ), k ≤ N → ∀ {φ₁ φ₂ t : ℝ},
      φ₁ ∈ Set.Icc 0 δ' → φ₂ ∈ Set.Icc 0 δ' → T₀ + 2 * (N : ℝ) ≤ t →
      |iteratedAvg f ((k : ℝ) * φ₁) φ₂ t| ≤ 4 * (k : ℝ) := by
    intro k; induction k with
    | zero =>
      intro _ _ _ t _ _ ht
      simp [show 0 ≤ t by linarith [le_max_right (m₀ : ℝ) (2 + 2 * δ)]]
    | succ k ih =>
      intro hk φ₁ φ₂ t hφ₁ hφ₂ ht
      have hk_le1 := hkφ_le1 (Nat.le_of_succ_le hk) hφ₁
      have hφ₁δ : φ₁ ∈ Set.Icc 0 δ := ⟨hφ₁.1, hφ₁.2.trans hδ'_le⟩
      have hφ₂δ : φ₂ ∈ Set.Icc 0 δ := ⟨hφ₂.1, hφ₂.2.trans hδ'_le⟩
      have hdecomp := iteratedAvg_add_left (t := t) hf
        ⟨mul_nonneg (Nat.cast_nonneg k) hφ₁.1, hk_le1⟩
        ⟨hφ₂.1, hφ₂δ.2.trans hδ_one⟩ hφ₁.1
        (by linarith [hφ₁δ.2, ht, le_max_right (m₀ : ℝ) (2 + 2 * δ), h1N])
      rw [show (((k + 1 : ℕ) : ℝ)) * φ₁ = (k : ℝ) * φ₁ + φ₁ by push_cast; ring, hdecomp]
      exact (abs_add_le _ _).trans ((add_le_add (ih (Nat.le_of_succ_le hk) hφ₁ hφ₂ ht)
        (hstep2b hφ₁δ hφ₂δ (by linarith [hk_le1, h1N]))).trans_eq (by push_cast; ring))
  have hcoord2 : ∀ (k : ℕ), k ≤ N → ∀ {θ₁ φ₂ t : ℝ},
      θ₁ ∈ Set.Icc (0 : ℝ) 1 → φ₂ ∈ Set.Icc 0 δ' → T₀ + 3 * (N : ℝ) ≤ t →
      |iteratedAvg f θ₁ ((k : ℝ) * φ₂) t| ≤ 4 * (N : ℝ) * (k : ℝ) := by
    intro k; induction k with
    | zero =>
      intro _ _ _ t _ _ ht
      simp [show 0 ≤ t by linarith [le_max_right (m₀ : ℝ) (2 + 2 * δ)]]
    | succ k ih =>
      intro hk θ₁ φ₂ t hθ₁ hφ₂ ht
      have hk_le1 := hkφ_le1 (Nat.le_of_succ_le hk) hφ₂
      have hφ₂δ : φ₂ ∈ Set.Icc 0 δ := ⟨hφ₂.1, hφ₂.2.trans hδ'_le⟩
      have hdecomp := iteratedAvg_add_right (t := t) hf hθ₁
        ⟨mul_nonneg (Nat.cast_nonneg k) hφ₂.1, hk_le1⟩ hφ₂.1
        (by linarith [hφ₂δ.2, ht, le_max_right (m₀ : ℝ) (2 + 2 * δ), h1N])
      rw [show (((k + 1 : ℕ) : ℝ)) * φ₂ = (k : ℝ) * φ₂ + φ₂ by push_cast; ring, hdecomp]
      have h1_bound : |iteratedAvg f θ₁ φ₂ (t - (k : ℝ) * φ₂)| ≤ 4 * (N : ℝ) := by
        simpa only [mul_div_cancel₀ θ₁ hN_pos.ne'] using
          hcoord1 N le_rfl (hdiv_mem hθ₁) hφ₂ (by linarith [hk_le1, h1N])
      exact (abs_add_le _ _).trans ((add_le_add
        (ih (Nat.le_of_succ_le hk) hθ₁ hφ₂ ht) h1_bound).trans_eq (by push_cast; ring))
  set T₁ := max (T₀ + 3 * (N : ℝ)) 0
  have hT₁_nn : 0 ≤ T₁ := le_max_right _ _
  set I₁ := ∫ u in (0 : ℝ)..T₁, ‖f u‖
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg hT₁_nn fun _ _ ↦ norm_nonneg _
  refine ⟨4 * (N : ℝ) ^ 2 + T₁ * I₁ + 1, by positivity, fun t ht p hp ↦ ?_⟩
  rcases le_total t T₁ with ht_le | ht_ge
  · have hmov_le : ∀ s ∈ Set.Icc (0 : ℝ) T₁, |movingAvg f p.2 s| ≤ I₁ := fun s hs ↦ by
      rw [movingAvg_def, ← Real.norm_eq_abs]
      have has : max (s - p.2) 0 ≤ s := max_le (sub_le_self s hp.2.1) hs.1
      exact (intervalIntegral.norm_integral_le_integral_norm has).trans
        (intervalIntegral.integral_mono_interval (le_max_right _ _) has hs.2
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (ii_of_loc hf le_rfl hT₁_nn).norm)
    have ha0 : 0 ≤ max (t - p.1) 0 := le_max_right _ _
    have hat : max (t - p.1) 0 ≤ t := max_le (sub_le_self t hp.1.1) ht
    rw [iteratedAvg_def, ← Real.norm_eq_abs]
    have hpt_le : ∀ s ∈ Set.uIoc (max (t - p.1) 0) t, ‖movingAvg f p.2 s‖ ≤ I₁ := by
      intro s hs; rw [Set.uIoc_of_le hat] at hs; rw [Real.norm_eq_abs]
      exact hmov_le s ⟨ha0.trans hs.1.le, hs.2.trans ht_le⟩
    calc ‖∫ s in max (t - p.1) 0..t, movingAvg f p.2 s‖
      _ ≤ I₁ * |t - max (t - p.1) 0| := intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
      _ ≤ I₁ * T₁ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hat)]
          exact mul_le_mul_of_nonneg_left ((sub_le_self t ha0).trans ht_le) hI₁_nn
      _ ≤ 4 * (N : ℝ) ^ 2 + T₁ * I₁ + 1 := by nlinarith [sq_nonneg (N : ℝ)]
  · have hbound := hcoord2 N le_rfl hp.1 (hdiv_mem hp.2) ((le_max_left _ _).trans ht_ge)
    rw [mul_div_cancel₀ p.2 hN_pos.ne'] at hbound
    exact hbound.trans (by nlinarith [mul_nonneg hT₁_nn hI₁_nn])

/-! ### 3. Kernel Identification (`a = 2, b = 1`), `y₂(t) → 0`, and Theorem 12 -/

private lemma kernelK_two_one_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    kernelK 2 1 t = t * Real.exp (-t) := by
  let w : ℝ → ℝ := fun s ↦ s * Real.exp (-s)
  let v : ℝ → ℝ := fun s ↦ (1 - s) * Real.exp (-s)
  have hexp_d : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := fun s ↦
    (HasDerivAt.exp (hasDerivAt_id s).neg).congr_deriv (by simp [mul_comm])
  have hw_d : ∀ s : ℝ, HasDerivAt w (v s) s := fun s ↦
    ((hasDerivAt_id s).mul (hexp_d s)).congr_deriv (by dsimp [w, v]; ring)
  have hv_d : ∀ s : ℝ, HasDerivAt v (-1 * w s - 2 * v s) s := fun s ↦
    (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul (hexp_d s)).congr_deriv
      (by dsimp [w, v]; ring)
  let e₁ : StateSpace := EuclideanSpace.single (Sum.inl ()) (1 : ℝ)
  let e₂ : StateSpace := EuclideanSpace.single (Sum.inr ()) (1 : ℝ)
  have hZ_eq : ∀ s : ℝ, stateVec w v s = w s • e₁ + v s • e₂ := fun s ↦ by
    ext i; rcases i with u | u <;> cases u <;>
      simp [stateVec_apply_inl, stateVec_apply_inr, e₁, e₂, EuclideanSpace.single]
  have hZ_d : ∀ s : ℝ,
      HasDerivAt (stateVec w v) (companionCLM 2 1 (stateVec w v s) + forcingVec 0 s) s := by
    intro s
    have hd : HasDerivAt (fun r ↦ w r • e₁ + v r • e₂) (v s • e₁ + (-1 * w s - 2 * v s) • e₂) s :=
      ((hw_d s).smul_const e₁).add ((hv_d s).smul_const e₂)
    rw [show (fun r ↦ w r • e₁ + v r • e₂) = stateVec w v from
      funext fun r ↦ (hZ_eq r).symm] at hd
    refine hd.congr_deriv ?_
    ext i; rcases i with u | u
    · cases u; simp [e₁, e₂, EuclideanSpace.single, companionCLM_apply_inl, forcingVec_apply_inl,
        stateVec_apply_inr]
    · cases u; simp [e₁, e₂, EuclideanSpace.single, companionCLM_apply_inr, forcingVec_apply_inr,
        stateVec_apply_inl, stateVec_apply_inr]
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun s ↦ (hw_d s).continuousAt
  have hZ_cont : Continuous (stateVec w v) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hZ_d s).continuousAt
  have hZ_sol :
      ODE.IsLinearCaratheodorySolFrom (companionCLM 2 1) (forcingVec 0) 0 (stateVec w v) := by
    rw [ODE.isLinearCaratheodorySolFrom_iff]
    have hf0 : forcingVec 0 = fun _ ↦ (0 : StateSpace) := funext fun _ ↦ by
      ext i; cases i <;> rfl
    refine ⟨hZ_cont.continuousOn, fun T _ ↦ ⟨?_, fun s _ ↦ ?_⟩⟩
    · rw [hf0]; exact intervalIntegrable_const
    · have hrhs_cont : Continuous fun r ↦ companionCLM 2 1 (stateVec w v r) + forcingVec 0 r := by
        rw [hf0]; exact ((companionCLM 2 1).continuous.comp hZ_cont).add continuous_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hZ_d r)
        (hrhs_cont.intervalIntegrable 0 s)]
      abel
  have hsol : IsSecondOrderCaratheodorySol 2 1 0 0 1 w :=
    ⟨by simp [w], hw_cont.continuousOn, v, by simp [v], fun s _ ↦ (hw_d s).hasDerivWithinAt, hZ_sol⟩
  have hcan := (eqOn_canonicalSol_of_isSecondOrderCaratheodorySol hsol ht).symm
  rw [canonicalSol_def, homSol_def, zeroInitSol_def] at hcan
  simpa [w, kernelK_def] using hcan

private lemma zeroInitSol_two_one_eq_y2 {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    zeroInitSol 2 1 f t = y2 f t := by
  rw [zeroInitSol_def, y2_def]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs; rw [kernelK_two_one_of_nonneg (sub_nonneg.mpr hs.2)]

private lemma integrableOn_prod_ioc {f₁ f₂ : ℝ → ℝ} {a b c d : ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Ioc a b) volume) (hf₂ : IntegrableOn f₂ (Set.Ioc c d) volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2) (Set.Ioc a b ×ˢ Set.Ioc c d) volume := by
  have h2 := MeasureTheory.Integrable.smul_prod hf₁ hf₂
  rwa [Measure.prod_restrict, ← Measure.volume_eq_prod,
    show (fun p : ℝ × ℝ ↦ f₁ p.1 • f₂ p.2) = fun p ↦ f₁ p.1 * f₂ p.2 by ext; simp] at h2

private lemma swap_indicator_ioc {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {ψ g : ℝ → ℝ}
    (hprod : IntegrableOn (fun p : ℝ × ℝ ↦ ψ p.1 * g p.2) (Set.Ioc 0 a ×ˢ Set.Ioc 0 t) volume) :
    (∫ s in (0 : ℝ)..a, ∫ u in (0 : ℝ)..t,
      S.indicator (fun p : ℝ × ℝ ↦ ψ p.1 * g p.2) (s, u)) =
      ∫ u in Set.Ioc (0 : ℝ) t, ∫ s in Set.Ioc (0 : ℝ) a,
        S.indicator (fun p : ℝ × ℝ ↦ ψ p.1 * g p.2) (s, u) := by
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap (by
    rw [Set.uIoc_of_le ha, Set.uIoc_of_le ht]
    exact hprod.indicator hS),
    intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ intervalIntegral.integral_of_le ha

private lemma deltaAvg_integral_eq {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (g s - movingAvg g 1 s)) = ∫ θ in (0 : ℝ)..1, movingAvg g θ t := by
  have hg_ioc : IntegrableOn g (Set.Ioc 0 t) volume :=
    ((hg.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have h1_ioc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 t) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h1_unit : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 1) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  let S1 : Set (ℝ × ℝ) := {p | max (p.1 - 1) 0 < p.2 ∧ p.2 ≤ p.1}
  have hS1 : MeasurableSet S1 :=
    (measurableSet_lt ((measurable_fst.sub measurable_const).max measurable_const)
      measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  have hswap1 : (∫ s in (0 : ℝ)..t, movingAvg g 1 s) =
      ∫ u in (0 : ℝ)..t, (min (u + 1) t - u) * g u := by
    have hrew : (∫ s in (0 : ℝ)..t, movingAvg g 1 s) =
        ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, S1.indicator (fun p : ℝ × ℝ ↦ 1 * g p.2) (s, u) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs
        have hfun : (fun u ↦ S1.indicator (fun p : ℝ × ℝ ↦ (1 : ℝ) * g p.2) (s, u)) =
            (Set.Ioc (max (s - 1) 0) s).indicator g := by ext u; simp [S1, Set.indicator]
        rw [movingAvg_def,
          intervalIntegral.integral_of_le (max_le (sub_le_self s zero_le_one) hs.1),
          intervalIntegral.integral_of_le ht, hfun, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc (le_max_right _ _) hs.2)]
    rw [hrew, swap_indicator_ioc ht ht hS1 (integrableOn_prod_ioc h1_ioc hg_ioc),
      intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [integral_Ioc_eq_integral_Ioo]
    have hslice : Set.EqOn (fun s ↦ S1.indicator (fun p : ℝ × ℝ ↦ (1 : ℝ) * g p.2) (s, u))
        ((Set.Ico u (min (u + 1) t)).indicator (fun _ ↦ g u)) (Set.Ioo 0 t) := by
      intro s hs; by_cases hmem : s ∈ Set.Ico u (min (u + 1) t)
      · have hmem' : (s, u) ∈ S1 :=
          ⟨max_lt (by linarith [(lt_min_iff.mp hmem.2).1]) hu.1, hmem.1⟩
        simp [hmem, hmem']
      · have hnot : (s, u) ∉ S1 := fun hmem' ↦ hmem
          ⟨hmem'.2, lt_min (by linarith [(max_lt_iff.mp hmem'.1).1]) hs.2⟩
        simp [hmem, hnot]
    have hsub_ico : Set.Ico u (min (u + 1) t) ⊆ Set.Ioo 0 t :=
      fun s hs ↦ ⟨hu.1.trans_le hs.1, hs.2.trans_le (min_le_right _ _)⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hslice, setIntegral_indicator measurableSet_Ico,
      Set.inter_eq_right.mpr hsub_ico, setIntegral_const, Measure.real, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (le_min (by linarith) hu.2)), smul_eq_mul]
  let S2 : Set (ℝ × ℝ) := {p | max (t - p.1) 0 < p.2 ∧ p.2 ≤ t}
  have hS2 : MeasurableSet S2 :=
    (measurableSet_lt ((measurable_const.sub measurable_fst).max measurable_const)
      measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  have hswap2 : (∫ θ in (0 : ℝ)..1, movingAvg g θ t) =
      ∫ u in (0 : ℝ)..t, max (1 - max (t - u) 0) 0 * g u := by
    have hrew : (∫ θ in (0 : ℝ)..1, movingAvg g θ t) =
        ∫ θ in (0 : ℝ)..1, ∫ u in (0 : ℝ)..t, S2.indicator (fun p : ℝ × ℝ ↦ 1 * g p.2) (θ, u) :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hθ
        have hfun : (fun u ↦ S2.indicator (fun p : ℝ × ℝ ↦ (1 : ℝ) * g p.2) (θ, u)) =
            (Set.Ioc (max (t - θ) 0) t).indicator g := by ext u; simp [S2, Set.indicator]
        rw [movingAvg_def, intervalIntegral.integral_of_le (max_le (sub_le_self t hθ.1) ht),
          intervalIntegral.integral_of_le ht, hfun, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc (le_max_right _ _) le_rfl)]
    rw [hrew, swap_indicator_ioc zero_le_one ht hS2 (integrableOn_prod_ioc h1_unit hg_ioc),
      intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hslice : Set.EqOn (fun θ ↦ S2.indicator (fun p : ℝ × ℝ ↦ (1 : ℝ) * g p.2) (θ, u))
        ((Set.Ioc (max (t - u) 0) 1).indicator (fun _ ↦ g u)) (Set.Ioc 0 1) := by
      intro θ hθ; by_cases hmem : θ ∈ Set.Ioc (max (t - u) 0) 1
      · have hmem' : (θ, u) ∈ S2 :=
          ⟨max_lt (by linarith [(max_lt_iff.mp hmem.1).1]) hu.1, hu.2⟩
        simp [hmem, hmem']
      · have hnot : (θ, u) ∉ S2 := fun hmem' ↦ hmem
          ⟨max_lt (by linarith [(max_lt_iff.mp hmem'.1).1]) hθ.1, hθ.2⟩
        simp [hmem, hnot]
    rw [setIntegral_congr_fun measurableSet_Ioc hslice, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc (le_max_right _ _) le_rfl),
      setIntegral_const, Measure.real, Real.volume_Ioc, smul_eq_mul]
    rcases le_total (max (t - u) 0) 1 with hle | hge
    · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hge), ENNReal.toReal_zero,
        max_eq_right (sub_nonpos.mpr hge)]
  have hsub_int : IntervalIntegrable (fun u ↦ (min (u + 1) t - u) * g u) volume 0 t :=
    (ii_of_loc hg le_rfl ht).continuousOn_mul
      ((continuous_id.add continuous_const).min continuous_const |>.sub continuous_id).continuousOn
  rw [intervalIntegral.integral_sub (ii_of_loc hg le_rfl ht)
    (ii_of_loc (locallyIntegrableOn_movingAvg hg 1) le_rfl ht),
    hswap1, hswap2, ← intervalIntegral.integral_sub (ii_of_loc hg le_rfl ht) hsub_int]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le ht] at hu
  have hcoeff : 1 - (min (u + 1) t - u) = max (1 - max (t - u) 0) 0 := by
    rw [max_eq_left (sub_nonneg.mpr hu.2)]
    rcases le_total t (u + 1) with hle | hge
    · rw [min_eq_right hle, max_eq_left (by linarith)]
    · rw [min_eq_left hge, max_eq_right (by linarith)]; ring
  calc g u - (min (u + 1) t - u) * g u = (1 - (min (u + 1) t - u)) * g u := by ring
    _ = max (1 - max (t - u) 0) 0 * g u := by rw [hcoeff]

private lemma movingAvg_integral_unit_eq {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {φ s : ℝ} (hφ : 0 ≤ φ) (hs : 0 ≤ s) :
    movingAvg (fun r ↦ ∫ θ in (0 : ℝ)..1, movingAvg f θ r) φ s =
      ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s := by
  have ha0 : 0 ≤ max (s - φ) 0 := le_max_right _ _
  have has : max (s - φ) 0 ≤ s := max_le (sub_le_self s hφ) hs
  have hg_prod : IntegrableOn (fun p : ℝ × ℝ ↦ movingAvg f p.2 p.1)
      (Set.Ioc (max (s - φ) 0) s ×ˢ Set.Ioc 0 1) volume :=
    (((continuousOn_movingAvg_prod hf).comp continuous_swap.continuousOn
      (fun _ (hp : _ ∈ Set.Icc (max (s - φ) 0) s ×ˢ Set.Icc 0 1) ↦
        ⟨hp.2.1, ha0.trans hp.1.1⟩)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [movingAvg_def, MeasureTheory.intervalIntegral_intervalIntegral_swap (by
    rw [Set.uIoc_of_le has, Set.uIoc_of_le zero_le_one]; exact hg_prod)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [iteratedAvg_eq_movingAvg, movingAvg_def]

private lemma integral_deriv_mul_avg_eq {g ψ ψ' : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume)
    (hψ_d : ∀ r : ℝ, HasDerivAt ψ (ψ' r) r) (hψ'_cont : Continuous ψ')
    (hψ0 : ψ 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ψ' (t - s) * (∫ θ in (0 : ℝ)..1, movingAvg g θ s)) =
      ∫ u in (0 : ℝ)..t, ψ (t - u) * (g u - movingAvg g 1 u) := by
  let h : ℝ → ℝ := fun u ↦ g u - movingAvg g 1 u
  have hh_ioc : IntegrableOn h (Set.Ioc 0 t) volume :=
    (((hg.sub (locallyIntegrableOn_movingAvg hg 1)).mono_set
      Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have h1_ioc : IntegrableOn (fun s ↦ ψ' (t - s)) (Set.Ioc 0 t) volume :=
    (hψ'_cont.comp (continuous_const.sub continuous_id)).integrableOn_Ioc
  let S : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hrew : (∫ s in (0 : ℝ)..t, ψ' (t - s) * (∫ θ in (0 : ℝ)..1, movingAvg g θ s)) =
      ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, S.indicator (fun p : ℝ × ℝ ↦ ψ' (t - p.1) * h p.2)
        (s, u) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs
      have hfun : (fun u ↦ S.indicator (fun p : ℝ × ℝ ↦ ψ' (t - p.1) * h p.2) (s, u)) =
          (Set.Ioc 0 s).indicator (fun u ↦ ψ' (t - s) * h u) := by ext u; simp [S, Set.indicator]
      rw [← deltaAvg_integral_eq hg hs.1, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le ht, hfun,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc le_rfl hs.2)]
  rw [hrew, swap_indicator_ioc ht ht hS (integrableOn_prod_ioc h1_ioc hh_ioc),
    intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hslice : Set.EqOn (fun s ↦ S.indicator (fun p : ℝ × ℝ ↦ ψ' (t - p.1) * h p.2) (s, u))
      ((Set.Icc u t).indicator (fun s ↦ ψ' (t - s) * h u)) (Set.Ioc 0 t) := by
    intro s hs; by_cases hmem : s ∈ Set.Icc u t
    · have hmem' : (s, u) ∈ S := ⟨hu.1, hmem.1⟩; simp [hmem, hmem']
    · have hnot : (s, u) ∉ S := fun hmem' ↦ hmem ⟨hmem'.2, hs.2⟩; simp [hmem, hnot]
  rw [setIntegral_congr_fun measurableSet_Ioc hslice, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Ioc_iff hu.2 |>.mpr ⟨hu.1, le_rfl⟩),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2,
    intervalIntegral.integral_mul_const]
  have hd : ∀ s ∈ Set.uIcc u t, HasDerivAt (fun r ↦ -ψ (t - r)) (ψ' (t - s)) s := fun s _ ↦
    ((hψ_d (t - s)).comp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))).neg.congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hψ'_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable u t),
    sub_self, hψ0]
  ring

private lemma y2_eq_iteratedAvg_conv {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    y2 f t =
      (∫ s in (0 : ℝ)..t, kernelK 2 1 (t - s) * iteratedAvg f 1 1 s) +
      (∫ s in (0 : ℝ)..t, deriv (kernelK 2 1) (t - s) *
        (∫ φ in (0 : ℝ)..1, iteratedAvg f φ 1 s)) +
      (∫ s in (0 : ℝ)..t, deriv (kernelK 2 1) (t - s) *
        (∫ θ in (0 : ℝ)..1, iteratedAvg f 1 θ s)) +
      (∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ t) +
      (∫ s in (0 : ℝ)..t, deriv (deriv (kernelK 2 1)) (t - s) *
        (∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s)) := by
  let k : ℝ → ℝ := kernelK 2 1
  have hk_d : ∀ r : ℝ, HasDerivAt k (deriv k r) r := fun r ↦ by
    rw [deriv_kernelK 2 1 r]; exact hasDerivAt_kernelK 2 1 r
  have hk_cont0 : Continuous k := (contDiff_kernelK 2 1 1).continuous
  have hdk_cont0 : Continuous (deriv k) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_deriv_kernelK 2 1 s).continuousAt
  have hddk_cont0 : Continuous (deriv (deriv k)) := by
    rw [show deriv (deriv k) = fun s ↦ -2 * deriv k s - 1 * k s from
      funext fun s ↦ (hasDerivAt_deriv_kernelK 2 1 s).deriv]
    exact (continuous_const.mul hdk_cont0).sub (continuous_const.mul hk_cont0)
  let f1 : ℝ → ℝ := movingAvg f 1
  have hf1_loc : LocallyIntegrableOn f1 (Set.Ici 0) volume := locallyIntegrableOn_movingAvg hf 1
  have hf_sub_loc : LocallyIntegrableOn (fun u ↦ f u - f1 u) (Set.Ici 0) volume := hf.sub hf1_loc
  let b : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..1, movingAvg f θ s
  have hb_loc : LocallyIntegrableOn b (Set.Ici 0) volume :=
    ((continuousOn_prim1 hf_sub_loc).congr
      (fun s hs ↦ (deltaAvg_integral_eq hf hs).symm)).locallyIntegrableOn measurableSet_Ici
  have hk_cont : Continuous (fun s ↦ k (t - s)) :=
    hk_cont0.comp (continuous_const.sub continuous_id)
  have hdk_cont : Continuous (fun s ↦ deriv k (t - s)) :=
    hdk_cont0.comp (continuous_const.sub continuous_id)
  have step1 : y2 f t = (∫ s in (0 : ℝ)..t, k (t - s) * f1 s) +
      ∫ s in (0 : ℝ)..t, k (t - s) * (f s - f1 s) := by
    rw [← zeroInitSol_two_one_eq_y2 ht, zeroInitSol_def,
      ← intervalIntegral.integral_add
        ((ii_of_loc hf1_loc le_rfl ht).continuousOn_mul hk_cont.continuousOn)
        ((ii_of_loc hf_sub_loc le_rfl ht).continuousOn_mul hk_cont.continuousOn)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have step2 : (∫ s in (0 : ℝ)..t, k (t - s) * f1 s) =
      (∫ s in (0 : ℝ)..t, k (t - s) * iteratedAvg f 1 1 s) +
      ∫ s in (0 : ℝ)..t, deriv k (t - s) * (∫ φ in (0 : ℝ)..1, iteratedAvg f φ 1 s) := by
    have hsplit : (∫ s in (0 : ℝ)..t, k (t - s) * f1 s) =
        (∫ s in (0 : ℝ)..t, k (t - s) * movingAvg f1 1 s) +
        ∫ s in (0 : ℝ)..t, k (t - s) * (f1 s - movingAvg f1 1 s) := by
      rw [← intervalIntegral.integral_add
        ((ii_of_loc (locallyIntegrableOn_movingAvg hf1_loc 1) le_rfl ht).continuousOn_mul
          hk_cont.continuousOn)
        (((ii_of_loc hf1_loc le_rfl ht).sub
          (ii_of_loc (locallyIntegrableOn_movingAvg hf1_loc 1) le_rfl ht)).continuousOn_mul
          hk_cont.continuousOn)]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hsplit, ← integral_deriv_mul_avg_eq hf1_loc hk_d hdk_cont0 (kernelK_zero 2 1) ht]
    rfl
  have step3 : (∫ s in (0 : ℝ)..t, k (t - s) * (f s - f1 s)) =
      ∫ s in (0 : ℝ)..t, deriv k (t - s) * b s :=
    (integral_deriv_mul_avg_eq hf hk_d hdk_cont0 (kernelK_zero 2 1) ht).symm
  have hbphi_eq : ∀ s ≥ (0 : ℝ), (∫ φ in (0 : ℝ)..1, movingAvg b φ s) =
      ∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s := fun s hs ↦
    intervalIntegral.integral_congr fun φ hφ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hφ; exact movingAvg_integral_unit_eq hf hφ.1 hs
  have step4 : (∫ s in (0 : ℝ)..t, deriv k (t - s) * b s) =
      (∫ s in (0 : ℝ)..t, deriv k (t - s) * (∫ θ in (0 : ℝ)..1, iteratedAvg f 1 θ s)) +
      (∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ t) +
      (∫ s in (0 : ℝ)..t, deriv (deriv k) (t - s) *
        (∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s)) := by
    let ψ : ℝ → ℝ := fun r ↦ deriv k r - 1
    have hψ_d : ∀ r : ℝ, HasDerivAt ψ (deriv (deriv k) r) r := fun r ↦ by
      rw [(hasDerivAt_deriv_kernelK 2 1 r).deriv]
      exact (hasDerivAt_deriv_kernelK 2 1 r).sub_const (1 : ℝ)
    have hibp := integral_deriv_mul_avg_eq hb_loc hψ_d hddk_cont0 (by simp [ψ, k]) ht
    have h1 : (∫ s in (0 : ℝ)..t, deriv (deriv k) (t - s) * (∫ φ in (0 : ℝ)..1, movingAvg b φ s)) =
        ∫ s in (0 : ℝ)..t, deriv (deriv k) (t - s) *
          (∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs; rw [hbphi_eq s hs.1]
    have h2 : (∫ u in (0 : ℝ)..t, ψ (t - u) * (b u - movingAvg b 1 u)) =
        (∫ u in (0 : ℝ)..t, deriv k (t - u) * b u) -
        (∫ u in (0 : ℝ)..t, deriv k (t - u) * movingAvg b 1 u) -
        (∫ u in (0 : ℝ)..t, (b u - movingAvg b 1 u)) := by
      have hi1 := (ii_of_loc hb_loc le_rfl ht).continuousOn_mul hdk_cont.continuousOn
      have hi2 := (ii_of_loc (locallyIntegrableOn_movingAvg hb_loc 1) le_rfl ht).continuousOn_mul
        hdk_cont.continuousOn
      rw [← intervalIntegral.integral_sub hi1 hi2,
        ← intervalIntegral.integral_sub (hi1.sub hi2) ((ii_of_loc hb_loc le_rfl ht).sub
          (ii_of_loc (locallyIntegrableOn_movingAvg hb_loc 1) le_rfl ht))]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [ψ]; ring
    have h3 : (∫ u in (0 : ℝ)..t, deriv k (t - u) * movingAvg b 1 u) =
        ∫ s in (0 : ℝ)..t, deriv k (t - s) * (∫ θ in (0 : ℝ)..1, iteratedAvg f 1 θ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs; rw [movingAvg_integral_unit_eq hf zero_le_one hs.1]
    have h4 : (∫ u in (0 : ℝ)..t, (b u - movingAvg b 1 u)) =
        ∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ t := by
      rw [deltaAvg_integral_eq hb_loc ht, hbphi_eq t ht]
    linarith
  linarith

private lemma abs_integral_unit_le {g : ℝ → ℝ} {M : ℝ}
    (hg : ∀ x ∈ Set.Ioc (0 : ℝ) 1, |g x| ≤ M) :
    |∫ x in (0 : ℝ)..1, g x| ≤ M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun x hx ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hx; rw [Real.norm_eq_abs]; exact hg x hx
  rwa [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h

private lemma tendsto_unitInterval_integral_zero {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH_meas : ∀ᶠ s in (Filter.atTop : Filter ℝ),
      AEStronglyMeasurable (H s) (volume.restrict (Set.Ioc 0 1)))
    (hH_bound : ∀ᶠ s in (Filter.atTop : Filter ℝ), ∀ θ ∈ Set.Ioc (0 : ℝ) 1, |H s θ| ≤ M)
    (hH_lim : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun s ↦ H s θ) atTop (𝓝 0)) :
    Tendsto (fun s ↦ ∫ θ in (0 : ℝ)..1, H s θ) atTop (𝓝 0) := by
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (F := H) (f := fun _ ↦ (0 : ℝ))
    (l := (Filter.atTop : Filter ℝ)) (μ := volume.restrict (Set.Ioc 0 1)) (fun _ ↦ M)
    hH_meas
    (hH_bound.mono fun s hs ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [Real.norm_eq_abs]; exact hs θ hθ)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hH_lim))
  exact (by simpa using hdct : Tendsto (fun s ↦ ∫ θ in Set.Ioc (0 : ℝ) 1, H s θ) atTop (𝓝 0)).congr'
    (Filter.Eventually.of_forall fun _ ↦ (intervalIntegral.integral_of_le zero_le_one).symm)

private lemma tendsto_y2_zero_of_uniform_bound {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hpt : ∀ p ∈ paramSquare, Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0))
    {M : ℝ}
    (hM : ∀ t ≥ (0 : ℝ), ∀ p ∈ paramSquare, |iteratedAvg f p.1 p.2 t| ≤ M) :
    Tendsto (y2 f) atTop (𝓝 0) := by
  have h11_mem : ((1 : ℝ), (1 : ℝ)) ∈ paramSquare := ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have hmeas_Slice1 : ∀ {θ₂ : ℝ}, θ₂ ∈ Set.Icc (0 : ℝ) 1 → ∀ (s : ℝ), 0 ≤ s →
      AEStronglyMeasurable (fun φ ↦ iteratedAvg f φ θ₂ s) (volume.restrict (Set.Ioc 0 1)) :=
    fun hθ₂ _ hs ↦ ((continuousOn_iteratedAvg hf hs).comp
      ((continuous_id.prodMk continuous_const).continuousOn (s := Set.Ioc 0 1))
      (fun _ hφ ↦ ⟨⟨hφ.1.le, hφ.2⟩, hθ₂⟩)).aestronglyMeasurable measurableSet_Ioc
  have hmeas_Slice2 : ∀ {θ₁ : ℝ}, θ₁ ∈ Set.Icc (0 : ℝ) 1 → ∀ (s : ℝ), 0 ≤ s →
      AEStronglyMeasurable (fun θ ↦ iteratedAvg f θ₁ θ s) (volume.restrict (Set.Ioc 0 1)) :=
    fun hθ₁ _ hs ↦ ((continuousOn_iteratedAvg hf hs).comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := Set.Ioc 0 1))
      (fun _ hθ ↦ ⟨hθ₁, ⟨hθ.1.le, hθ.2⟩⟩)).aestronglyMeasurable measurableSet_Ioc
  let gφ1 : ℝ → ℝ := fun s ↦ ∫ φ in (0 : ℝ)..1, iteratedAvg f φ 1 s
  have hgφ1_loc : LocallyIntegrableOn gφ1 (Set.Ici 0) volume :=
    ((continuousOn_prim1 ((locallyIntegrableOn_movingAvg hf 1).sub
      (locallyIntegrableOn_movingAvg (locallyIntegrableOn_movingAvg hf 1) 1))).congr
      fun s hs ↦ (deltaAvg_integral_eq (locallyIntegrableOn_movingAvg hf 1) hs).symm
      ).locallyIntegrableOn measurableSet_Ici
  have hgφ1_lim : Tendsto gφ1 atTop (𝓝 0) :=
    tendsto_unitInterval_integral_zero
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono
        fun s hs ↦ hmeas_Slice1 ⟨zero_le_one, le_rfl⟩ s hs)
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs φ hφ ↦
        hM s hs (φ, 1) ⟨⟨hφ.1.le, hφ.2⟩, ⟨zero_le_one, le_rfl⟩⟩)
      (fun φ hφ ↦ hpt (φ, 1) ⟨⟨hφ.1.le, hφ.2⟩, ⟨zero_le_one, le_rfl⟩⟩)
  let b : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..1, movingAvg f θ s
  have hb_loc : LocallyIntegrableOn b (Set.Ici 0) volume :=
    (continuousOn_prim1 (hf.sub (locallyIntegrableOn_movingAvg hf 1))).congr
      (fun s hs ↦ (deltaAvg_integral_eq hf hs).symm) |>.locallyIntegrableOn measurableSet_Ici
  let g1θ : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..1, iteratedAvg f 1 θ s
  have hg1θ_loc : LocallyIntegrableOn g1θ (Set.Ici 0) volume :=
    ((continuousOn_movingAvg_right hb_loc 1).congr
      fun _ hr ↦ (movingAvg_integral_unit_eq hf zero_le_one hr).symm).locallyIntegrableOn
      measurableSet_Ici
  have hg1θ_lim : Tendsto g1θ atTop (𝓝 0) :=
    tendsto_unitInterval_integral_zero
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono
        fun s hs ↦ hmeas_Slice2 ⟨zero_le_one, le_rfl⟩ s hs)
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs θ hθ ↦
        hM s hs (1, θ) ⟨⟨zero_le_one, le_rfl⟩, ⟨hθ.1.le, hθ.2⟩⟩)
      (fun θ hθ ↦ hpt (1, θ) ⟨⟨zero_le_one, le_rfl⟩, ⟨hθ.1.le, hθ.2⟩⟩)
  let gφθ : ℝ → ℝ := fun s ↦ ∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s
  have hgφθ_loc : LocallyIntegrableOn gφθ (Set.Ici 0) volume := by
    have heq : Set.EqOn gφθ (prim1 (fun u ↦ b u - movingAvg b 1 u)) (Set.Ici 0) := by
      intro s hs; dsimp only [prim1]; rw [deltaAvg_integral_eq hb_loc hs]
      exact intervalIntegral.integral_congr fun φ hφ ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hφ; exact (movingAvg_integral_unit_eq hf hφ.1 hs).symm
    exact ((continuousOn_prim1 (hb_loc.sub (locallyIntegrableOn_movingAvg hb_loc 1))).congr
      heq).locallyIntegrableOn measurableSet_Ici
  have hgφθ_lim : Tendsto gφθ atTop (𝓝 0) := by
    refine tendsto_unitInterval_integral_zero
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ ?_)
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs φ hφ ↦ abs_integral_unit_le fun θ hθ ↦
        hM s hs (φ, θ) ⟨⟨hφ.1.le, hφ.2⟩, ⟨hθ.1.le, hθ.2⟩⟩)
      (fun φ hφ ↦ tendsto_unitInterval_integral_zero
        (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ hmeas_Slice2 ⟨hφ.1.le, hφ.2⟩ s hs)
        (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs θ hθ ↦
          hM s hs (φ, θ) ⟨⟨hφ.1.le, hφ.2⟩, ⟨hθ.1.le, hθ.2⟩⟩)
        (fun θ hθ ↦ hpt (φ, θ) ⟨⟨hφ.1.le, hφ.2⟩, ⟨hθ.1.le, hθ.2⟩⟩))
    have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ iteratedAvg f p.1 p.2 s)
        (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) volume :=
      ((continuousOn_iteratedAvg hf hs).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hprod' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ iteratedAvg f p.1 p.2 s)
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
      have h1 := hprod.aestronglyMeasurable
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    rw [show (fun φ ↦ ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s) =
      fun φ ↦ ∫ θ in Set.Ioc (0 : ℝ) 1, iteratedAvg f φ θ s from
      funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one]
    exact hprod'.integral_prod_right'
  have hc1 := tendsto_halfLineConv_zero_of_bdd
    (integrableOn_kernelK (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1))
    (locallyIntegrableOn_movingAvg (locallyIntegrableOn_movingAvg hf 1) 1)
    ⟨M, fun s hs ↦ hM s hs (1, 1) h11_mem⟩ (hpt (1, 1) h11_mem)
  have hc2 := tendsto_halfLineConv_zero_of_bdd
    (integrableOn_deriv_kernelK (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)) hgφ1_loc
    ⟨M, fun s hs ↦ abs_integral_unit_le fun φ hφ ↦
      hM s hs (φ, 1) ⟨⟨hφ.1.le, hφ.2⟩, ⟨zero_le_one, le_rfl⟩⟩⟩ hgφ1_lim
  have hc3 := tendsto_halfLineConv_zero_of_bdd
    (integrableOn_deriv_kernelK (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)) hg1θ_loc
    ⟨M, fun s hs ↦ abs_integral_unit_le fun θ hθ ↦
      hM s hs (1, θ) ⟨⟨zero_le_one, le_rfl⟩, ⟨hθ.1.le, hθ.2⟩⟩⟩ hg1θ_lim
  have hc5 := tendsto_halfLineConv_zero_of_bdd
    (integrableOn_second_deriv_kernelK (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1))
    hgφθ_loc ⟨M, fun s hs ↦ abs_integral_unit_le fun φ hφ ↦ abs_integral_unit_le fun θ hθ ↦
      hM s hs (φ, θ) ⟨⟨hφ.1.le, hφ.2⟩, ⟨hθ.1.le, hθ.2⟩⟩⟩ hgφθ_lim
  have hsum : Tendsto (fun t ↦
      (∫ s in (0 : ℝ)..t, kernelK 2 1 (t - s) * iteratedAvg f 1 1 s) +
      (∫ s in (0 : ℝ)..t, deriv (kernelK 2 1) (t - s) * gφ1 s) +
      (∫ s in (0 : ℝ)..t, deriv (kernelK 2 1) (t - s) * g1θ s) + gφθ t +
      (∫ s in (0 : ℝ)..t, deriv (deriv (kernelK 2 1)) (t - s) * gφθ s)) atTop (𝓝 0) := by
    simpa only [add_zero, iteratedAvg_eq_movingAvg] using
      (((hc1.add hc2).add hc3).add hgφθ_lim).add hc5
  exact hsum.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
    (y2_eq_iteratedAvg_conv hf ht).symm)

/-! ### 4. Representation in Terms of `y₂` (`eq.Frepy2`) and Theorem 12 (`thm:uniformity`) -/

private lemma intervalIntegrable_shift_sub {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Ici 0)) {a b c : ℝ} (hab : a ≤ b) (hac : 0 ≤ a - c) :
    IntervalIntegrable (fun s ↦ h (s - c)) volume a b := by
  have hc := (ii_of_contOn hh hac (sub_le_sub_right hab c)).comp_sub_right c
  simpa only [sub_add_cancel] using hc

private lemma iteratedAvg_eq_y2 {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {θ₁ θ₂ t : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1) (ht : 2 ≤ t) :
    iteratedAvg f θ₁ θ₂ t =
      y2 f t - y2 f (t - θ₁) - y2 f (t - θ₂) + y2 f (t - θ₁ - θ₂) +
        2 * (∫ s in (t - θ₁)..t, (y2 f s - y2 f (s - θ₂))) +
        ∫ s in (t - θ₁)..t, ∫ u in (s - θ₂)..s, y2 f u := by
  obtain ⟨_, hy_cont, v, _, hv_deriv, hsol⟩ := zeroInitSol_isSecondOrderCaratheodorySol 2 1 hf
  have hy_eq : Set.EqOn (zeroInitSol 2 1 f) (y2 f) (Set.Ici 0) :=
    fun _ hs ↦ zeroInitSol_two_one_eq_y2 hs
  have hy2_cont : ContinuousOn (y2 f) (Set.Ici 0) := hy_cont.congr hy_eq.symm
  let eval2 : StateSpace →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (Sum.inr ()) (1 : ℝ))
  have heval2 : ∀ z : StateSpace, eval2 z = z (Sum.inr ()) := fun z ↦ by
    simp [eval2, EuclideanSpace.inner_single_left]
  have hv_cont : ContinuousOn v (Set.Ici 0) :=
    (eval2.continuous.comp_continuousOn hsol.continuousOn).congr fun s _ ↦
      ((heval2 (stateVec (zeroInitSol 2 1 f) v s)).trans (stateVec_apply_inr _ _ s)).symm
  have hv_int_eq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → (∫ u in a..b, v u) = y2 f b - y2 f a := by
    intro a b ha hab
    rw [← hy_eq ha, ← hy_eq (ha.trans hab)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hy_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha)))
      (fun u (hu : u ∈ Set.Ioo a b) ↦ (hv_deriv u (ha.trans hu.1.le)).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioi.mem_nhds (lt_of_le_of_lt ha hu.1))
          Set.Ioi_subset_Ici_self))
      (ii_of_contOn hv_cont ha hab)
  have hf_int_eq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      (∫ u in a..b, f u) = (v b - v a) + 2 * (y2 f b - y2 f a) + ∫ u in a..b, y2 f u := by
    intro a b ha hab
    have hb : 0 ≤ b := ha.trans hab
    have hZ_b := congrArg eval2 (hsol.eq_add_intervalIntegral hb)
    have hZ_a := congrArg eval2 (hsol.eq_add_intervalIntegral ha)
    rw [map_add, ← eval2.intervalIntegral_comp_comm (hsol.intervalIntegrable_rhs hb)] at hZ_b
    rw [map_add, ← eval2.intervalIntegral_comp_comm (hsol.intervalIntegrable_rhs ha)] at hZ_a
    simp only [heval2, stateVec_apply_inr] at hZ_b hZ_a
    have hdiff : v b - v a =
        (∫ u in (0 : ℝ)..b, (-1 * zeroInitSol 2 1 f u - 2 * v u + f u)) -
        (∫ u in (0 : ℝ)..a, (-1 * zeroInitSol 2 1 f u - 2 * v u + f u)) := by
      have hc : ∀ u : ℝ, (companionCLM 2 1 (stateVec (zeroInitSol 2 1 f) v u) +
          forcingVec f u) (Sum.inr ()) = -1 * zeroInitSol 2 1 f u - 2 * v u + f u := fun u ↦ by simp
      simp only [hc] at hZ_b hZ_a; linarith
    have hrhs_ii : IntervalIntegrable (fun u ↦ -1 * zeroInitSol 2 1 f u - 2 * v u + f u)
        volume 0 b :=
      (((ii_of_contOn hy_cont le_rfl hb).const_mul (-1)).sub
        ((ii_of_contOn hv_cont le_rfl hb).const_mul 2)).add (ii_of_loc hf le_rfl hb)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hrhs_ii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ha hab)))
      (hrhs_ii.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ha hab) Set.right_mem_uIcc))
    have hab_eq : v b - v a = ∫ u in a..b, (-1 * y2 f u - 2 * v u + f u) := by
      rw [hdiff, ← hsplit, add_sub_cancel_left]
      exact intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu; rw [hy_eq (ha.trans hu.1)]
    have hy_ii := ii_of_contOn hy2_cont ha hab
    have hv_ii := ii_of_contOn hv_cont ha hab
    rw [intervalIntegral.integral_add ((hy_ii.const_mul (-1)).sub (hv_ii.const_mul 2))
        (ii_of_loc hf ha hb),
      intervalIntegral.integral_sub (hy_ii.const_mul (-1)) (hv_ii.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hv_int_eq ha hab] at hab_eq
    linarith
  have ht1 : 0 ≤ t - θ₁ := by linarith [hθ₁.2]
  have ht12 : 0 ≤ t - θ₂ - θ₁ := by linarith [hθ₁.2, hθ₂.2]
  have hab1 : t - θ₁ ≤ t := sub_le_self t hθ₁.1
  have houter : ∀ s ∈ Set.uIcc (t - θ₁) t,
      movingAvg f θ₂ s = (v s - v (s - θ₂)) + 2 * (y2 f s - y2 f (s - θ₂)) +
        ∫ u in (s - θ₂)..s, y2 f u := fun s hs ↦ by
    rw [Set.uIcc_of_le hab1] at hs
    have hs2 : 0 ≤ s - θ₂ := by linarith [hs.1, hθ₁.2, hθ₂.2]
    rw [movingAvg_def, max_eq_left hs2]; exact hf_int_eq hs2 (sub_le_self s hθ₂.1)
  have hdv_ii : IntervalIntegrable (fun s ↦ v s - v (s - θ₂)) volume (t - θ₁) t :=
    (ii_of_contOn hv_cont ht1 hab1).sub (intervalIntegrable_shift_sub hv_cont hab1 (by linarith))
  have hdy_ii : IntervalIntegrable (fun s ↦ 2 * (y2 f s - y2 f (s - θ₂))) volume (t - θ₁) t :=
    ((ii_of_contOn hy2_cont ht1 hab1).sub
      (intervalIntegrable_shift_sub hy2_cont hab1 (by linarith))).const_mul 2
  have hiy_ii : IntervalIntegrable (fun s ↦ ∫ u in (s - θ₂)..s, y2 f u) volume (t - θ₁) t := by
    have hp := continuousOn_prim1 (hy2_cont.locallyIntegrableOn measurableSet_Ici)
    have hp_cont : ContinuousOn (fun s ↦ prim1 (y2 f) s - prim1 (y2 f) (s - θ₂))
        (Set.Icc (t - θ₁) t) :=
      (hp.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht1))).sub
        (hp.comp (continuous_id.sub continuous_const).continuousOn
          fun s hs ↦ show 0 ≤ s - θ₂ by linarith [ht12, hs.1])
    refine (hp_cont.intervalIntegrable_of_Icc hab1).congr fun s hs ↦ ?_
    have hs_icc : s ∈ Set.Icc (t - θ₁) t := by
      have hmem := Set.uIoc_subset_uIcc hs; rwa [Set.uIcc_of_le hab1] at hmem
    exact (integral_eq_prim1_sub (hy2_cont.locallyIntegrableOn measurableSet_Ici)
      (by linarith [ht12, hs_icc.1]) (ht1.trans hs_icc.1)).symm
  have hdv_eval : (∫ s in (t - θ₁)..t, (v s - v (s - θ₂))) =
      (y2 f t - y2 f (t - θ₁)) - (y2 f (t - θ₂) - y2 f (t - θ₁ - θ₂)) := by
    rw [intervalIntegral.integral_sub (ii_of_contOn hv_cont ht1 hab1)
      (intervalIntegrable_shift_sub hv_cont hab1 (by linarith)),
      hv_int_eq ht1 hab1, intervalIntegral.integral_comp_sub_right v θ₂,
      show t - θ₁ - θ₂ = t - θ₂ - θ₁ by ring, hv_int_eq ht12 (sub_le_self (t - θ₂) hθ₁.1)]
  rw [iteratedAvg_eq_movingAvg, movingAvg_def, max_eq_left ht1,
    intervalIntegral.integral_congr houter,
    intervalIntegral.integral_add (hdv_ii.add hdy_ii) hiy_ii,
    intervalIntegral.integral_add hdv_ii hdy_ii, hdv_eval, intervalIntegral.integral_const_mul]
  ring

private lemma abs_integral_sub_unit_le {g : ℝ → ℝ} {a θ C : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hg : ∀ u ∈ Set.Ioc (a - θ) a, |g u| ≤ C) :
    |∫ u in (a - θ)..a, g u| ≤ C := by
  rw [← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun u hu ↦ by
    rw [Set.uIoc_of_le (sub_le_self a hθ.1)] at hu; rw [Real.norm_eq_abs]; exact hg u hu
  exact hnorm.trans ((mul_le_mul_of_nonneg_left
    ((abs_of_nonneg (sub_nonneg.mpr (sub_le_self a hθ.1))).trans_le
      (by linarith [hθ.2])) hC).trans_eq (mul_one C))

/-- **Theorem 12 (`thm:uniformity`, ε–T form)**: if `f ∈ L¹_loc([0, ∞))` and
`iteratedAvg f p.1 p.2 t → 0` as `t → ∞` for every `p ∈ [0, 1]²`, then the convergence is uniform
in `p ∈ [0, 1]²`. -/
theorem uniform_tendsto_iteratedAvg_zero {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ t ≥ T,
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |iteratedAvg f p.1 p.2 t| < ε := by
  obtain ⟨M, _, hM⟩ := uniform_bound_iteratedAvg_of_tendsto hf hpt
  have hy2_lim := tendsto_y2_zero_of_uniform_bound hf hpt hM
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hy2_lim (ε / 10) (by positivity)
  refine ⟨max T₀ 0 + 2, by linarith [le_max_right T₀ 0], fun t ht p hp ↦ ?_⟩
  have hy2_small : ∀ r ≥ t - 2, |y2 f r| ≤ ε / 10 := fun r hr ↦ by
    simpa only [Real.dist_eq, sub_zero] using (hT₀ r (by linarith [le_max_left T₀ 0])).le
  rw [iteratedAvg_eq_y2 hf hp.1 hp.2 (by linarith [le_max_right T₀ 0])]
  have hb1 : |y2 f t - y2 f (t - p.1) - y2 f (t - p.2) + y2 f (t - p.1 - p.2)| ≤ 4 * (ε / 10) := by
    calc |y2 f t - y2 f (t - p.1) - y2 f (t - p.2) + y2 f (t - p.1 - p.2)|
      _ ≤ |y2 f t - y2 f (t - p.1) - y2 f (t - p.2)| + |y2 f (t - p.1 - p.2)| := abs_add_le _ _
      _ ≤ |y2 f t| + |y2 f (t - p.1)| + |y2 f (t - p.2)| + |y2 f (t - p.1 - p.2)| := by
          gcongr; exact (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ 4 * (ε / 10) := by
          linarith [hy2_small t (by linarith), hy2_small (t - p.1) (by linarith [hp.1.2]),
            hy2_small (t - p.2) (by linarith [hp.2.2]),
            hy2_small (t - p.1 - p.2) (by linarith [hp.1.2, hp.2.2])]
  have hb2 : |2 * ∫ s in (t - p.1)..t, (y2 f s - y2 f (s - p.2))| ≤ 4 * (ε / 10) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hinner := abs_integral_sub_unit_le (C := 2 * (ε / 10)) (a := t) hp.1 (by positivity)
      fun s hs ↦ (abs_sub _ _).trans ((add_le_add (hy2_small s (by linarith [hs.1.le, hp.1.2]))
        (hy2_small (s - p.2) (by linarith [hs.1.le, hp.1.2, hp.2.2]))).trans_eq (by ring))
    linarith
  have hb3 : |∫ s in (t - p.1)..t, ∫ u in (s - p.2)..s, y2 f u| ≤ ε / 10 :=
    abs_integral_sub_unit_le (a := t) hp.1 (by positivity) fun s hs ↦
      abs_integral_sub_unit_le (a := s) hp.2 (by positivity) fun u hu ↦
        hy2_small u (by linarith [hs.1.le, hu.1.le, hp.1.2, hp.2.2])
  have htri : |y2 f t - y2 f (t - p.1) - y2 f (t - p.2) + y2 f (t - p.1 - p.2) +
        2 * (∫ s in (t - p.1)..t, (y2 f s - y2 f (s - p.2))) +
        ∫ s in (t - p.1)..t, ∫ u in (s - p.2)..s, y2 f u| ≤
      |y2 f t - y2 f (t - p.1) - y2 f (t - p.2) + y2 f (t - p.1 - p.2)| +
        |2 * (∫ s in (t - p.1)..t, (y2 f s - y2 f (s - p.2)))| +
        |∫ s in (t - p.1)..t, ∫ u in (s - p.2)..s, y2 f u| :=
    (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
  linarith

/-- **Theorem 12 (`thm:uniformity`)**: if `f ∈ L¹_loc([0, ∞))` and `F_{(θ₁, θ₂)}(t) → 0` as
`t → ∞` for every `(θ₁, θ₂) ∈ [0, 1]²`, then
`lim_{t → ∞} sup_{(θ₁, θ₂) ∈ [0, 1]²} |F_{(θ₁, θ₂)}(t)| = 0`. -/
theorem tendsto_sSup_iteratedAvg_zero {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0)) :
    Tendsto
      (fun t ↦ sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, _, hT⟩ := uniform_tendsto_iteratedAvg_zero hf hpt (ε / 2) (half_pos hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hne : ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨|iteratedAvg f 0 0 t|, ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩⟩
  have hnonneg : 0 ≤ sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _
  have hle : sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ≤ ε / 2 :=
    csSup_le hne fun _ ⟨p, hp, hx⟩ ↦ hx ▸ (hT t ht p hp).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- Corollary of Theorem 12 in terms of `limsupSupIteratedAvg`: pointwise convergence of
`iteratedAvg f p.1 p.2 t` to `0` on `[0, 1]²` implies `limsupSupIteratedAvg f = 0`. -/
theorem limsupSupIteratedAvg_eq_zero_of_pointwise {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0)) :
    limsupSupIteratedAvg f = 0 := by
  have hlim := limsupAbs_eq_zero_iff.mpr (tendsto_sSup_iteratedAvg_zero hf hpt)
  rw [limsupSupIteratedAvg_def]
  rw [limsupAbs_def] at hlim
  have habs : ∀ t : ℝ,
      |sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))| =
      sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := fun _ ↦
    abs_of_nonneg (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _)
  simpa only [habs] using hlim

end Papers.arxiv_2603_25545

end
