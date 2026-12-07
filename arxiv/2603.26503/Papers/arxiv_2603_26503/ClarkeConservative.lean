module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness
   or uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26503.DefinableConservative
public import Papers.arxiv_2603_26503.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clarke Subdifferential Bounds and Dini Derivatives for Conservative Fields

Establishes `C¹` singleton gradient conservativity, the inclusion of the Clarke generalized
gradient inside the convex hull of any conservative field (`[Bolte–Pauwels 2021, Corollary 1]`),
Dini directional derivative bounds (Remark 2.5(iv), `paper.tex:496–500`), and the partial-to-joint
Clarke subdifferential projection (`[Clarke 1983, Proposition 2.3.16]`) for `arXiv:2603.26503`
(2026-04-22 snapshot) under standard Lean axioms.

## Main declarations

- `isPaperConservativeField_gradient_of_contDiff`: `C¹` singleton gradient conservativity.
- `clarkeGradSubdiff_subset_convexHull_of_conservative`: Clarke inclusion `∂^c f(x) ⊆ conv D(x)`.
- `dini_deriv_bounds_of_conservative`: Dini directional derivative sandwich bounds.
- `partialClarkeSubdiff_subset_partialField_clarkeGradSubdiff`: partial Clarke inclusion in joint
  projection.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Definition 3.1 (`paper.tex:592–599`), Remark 2.5(iv) (`paper.tex:496–500`), Example 4.10
    (`paper.tex:847–850`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal ENNReal

namespace Papers.arxiv_2603_26503

section ClarkeConservative

/-- Every `C¹` function `f : E → ℝ` on a complete real Hilbert space admits the singleton gradient
map `x ↦ {gradient f x}` as a conservative set-valued field. -/
theorem isPaperConservativeField_gradient_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    IsPaperConservativeField f (fun x ↦ {gradient f x}) := by
  have hcont_grad : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hloc_lip : LocallyLipschitz f := hf.locallyLipschitz
  have hbdd : IsLocallyBoundedMap (fun x ↦ {gradient f x}) := by
    rw [isLocallyBoundedMap_iff]
    intro x
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_grad.continuousAt 1 zero_lt_one
    refine ⟨ball x δ, ball_mem_nhds x hδ, ‖gradient f x‖ + 1, by positivity, fun y hy w hw ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hw
    subst hw
    have hlt := hball (mem_ball.mp hy)
    rw [dist_eq_norm] at hlt
    linarith [norm_sub_norm_le (gradient f y) (gradient f x)]
  have hcl : HasClosedGraphMap (fun x ↦ {gradient f x}) := by
    rw [hasClosedGraphMap_iff]
    have heq : {p : E × E | p.2 ∈ ({gradient f p.1} : Set E)} =
        {p : E × E | p.2 = gradient f p.1} := rfl
    rw [heq]
    exact isClosed_eq continuous_snd (hcont_grad.comp continuous_fst)
  rw [isPaperConservativeField_iff]
  refine ⟨hloc_lip, hbdd, hcl, fun x ↦ Set.singleton_nonempty _, fun u v hv hrep ↦ ?_⟩
  filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt zero_le_one hv hrep]
    with t hdt d hd
  rw [Set.mem_singleton_iff] at hd
  subst hd
  have hgrad : HasGradientAt f (gradient f (u t)) (u t) :=
    (hf.differentiable one_ne_zero (u t)).hasGradientAt
  have hcomp := hgrad.hasFDerivAt.comp_hasDerivAt t hdt
  simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hcomp

private lemma exists_nhds_inner_le_sSup_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {D : E → Set E}
    (hbdd : IsLocallyBoundedMap D) (hcl : HasClosedGraphMap D)
    (x v : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ ball x δ, ∀ w ∈ D y,
      ⟪w, v⟫_ℝ ≤ sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) + ε := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ y w : E, y ∈ ball x (1 / ((n : ℝ) + 1)) ∧ w ∈ D y ∧
      sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) + ε < ⟪w, v⟫_ℝ := by
    intro n
    obtain ⟨y, hy, w, hw, hlt⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨y, w, hy, hw, hlt⟩
  choose ySeq wSeq hy_ball hw_mem hw_gt using hex
  have hy_lim : Tendsto ySeq atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun n hn ↦ (mem_ball.mp (hy_ball n)).trans_le ?_⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div (by positivity) (by positivity)).mpr hle |>.trans hN.le
  rw [isLocallyBoundedMap_iff] at hbdd
  obtain ⟨U, hU, M, _, hM⟩ := hbdd x
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hy_lim.eventually hU)
  have hw_in_ball : ∀ n : ℕ, wSeq (n + N₀) ∈ closedBall (0 : E) M := fun n ↦ by
    simpa using hM _ (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) _ (hw_mem (n + N₀))
  obtain ⟨wLim, _, φ, hφ, hw_lim⟩ := (isCompact_closedBall (0 : E) M).tendsto_subseq hw_in_ball
  have hy_sub : Tendsto (fun n ↦ ySeq (φ n + N₀)) atTop (𝓝 x) :=
    hy_lim.comp (tendsto_add_atTop_nat N₀ |>.comp hφ.tendsto_atTop)
  rw [hasClosedGraphMap_iff] at hcl
  have hwLim_mem : wLim ∈ D x :=
    hcl.mem_of_tendsto (hy_sub.prodMk_nhds hw_lim) (Eventually.of_forall fun n ↦ hw_mem (φ n + N₀))
  have hinner_lim : Tendsto (fun n ↦ ⟪wSeq (φ n + N₀), v⟫_ℝ) atTop (𝓝 ⟪wLim, v⟫_ℝ) :=
    (continuous_id.inner (𝕜 := ℝ) continuous_const).tendsto wLim |>.comp hw_lim
  have hge : sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) + ε ≤ ⟪wLim, v⟫_ℝ :=
    ge_of_tendsto hinner_lim (Eventually.of_forall fun n ↦ (hw_gt (φ n + N₀)).le)
  have hDx_cpt : IsCompact (D x) :=
    Metric.isCompact_of_isClosed_isBounded
      (hcl.preimage (continuous_const.prodMk continuous_id))
      (isBounded_iff_forall_norm_le.mpr ⟨M, fun g hg ↦ hM x (mem_of_mem_nhds hU) g hg⟩)
  have hbdd_above : BddAbove ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) :=
    (hDx_cpt.image (continuous_id.inner (𝕜 := ℝ) continuous_const)).bddAbove
  have hle : ⟪wLim, v⟫_ℝ ≤ sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) :=
    le_csSup hbdd_above ⟨wLim, hwLim_mem, rfl⟩
  linarith

private lemma segment_diff_quotient_bounds_of_conservative {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {D : E → Set E}
    (hfD : IsPaperConservativeField f D) (x v : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, ∃ δ₂ > 0, ∀ y ∈ ball x δ₁, ∀ t ∈ Set.Ioo 0 δ₂,
      sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) - ε ≤ (f (y + t • v) - f y) / t ∧
        (f (y + t • v) - f y) / t ≤ sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) + ε := by
  have hfD_copy := hfD
  rw [isPaperConservativeField_iff] at hfD_copy
  obtain ⟨hf_lip, hbdd, hcl, hne, hchain⟩ := hfD_copy
  obtain ⟨δ_up, hδ_up_pos, h_up⟩ := exists_nhds_inner_le_sSup_add hbdd hcl x v hε
  obtain ⟨δ_lo, hδ_lo_pos, h_lo⟩ := exists_nhds_inner_le_sSup_add hbdd hcl x (-v) hε
  obtain ⟨L, U_lip, hU_lip, hL⟩ := hf_lip x
  obtain ⟨δ_lip, hδ_lip_pos, hsub_lip⟩ := Metric.mem_nhds_iff.mp hU_lip
  let δ := min δ_lip (min δ_up δ_lo)
  have hδ_pos : 0 < δ := lt_min hδ_lip_pos (lt_min hδ_up_pos hδ_lo_pos)
  let δ₁ := δ / 2
  let δ₂ := δ / (2 * (‖v‖ + 1))
  refine ⟨δ₁, half_pos hδ_pos, δ₂, by positivity, fun y hy t ht ↦ ?_⟩
  obtain ⟨ht_pos, ht_lt⟩ := ht
  let u : ℝ → E := fun s ↦ y + (t * s) • v
  let w : ℝ → E := fun _ ↦ t • v
  have hu_in_δ : ∀ s ∈ Set.Icc (0 : ℝ) 1, u s ∈ ball x δ := by
    intro s hs
    rw [mem_ball, dist_eq_norm]
    have hyx : ‖y - x‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm, δ₁] using hy
    have hts : ‖(t * s) • v‖ < δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht_pos.le hs.1)]
      have hsv : s * ‖v‖ ≤ ‖v‖ + 1 := by
        have h1 : s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
        linarith
      have h1 : t * s * ‖v‖ ≤ t * (‖v‖ + 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsv ht_pos.le
      have h2 : t * (‖v‖ + 1) < δ / 2 := by
        have hpos : 0 < ‖v‖ + 1 := by positivity
        calc t * (‖v‖ + 1) < (δ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
              mul_lt_mul_of_pos_right ht_lt hpos
          _ = δ / 2 := by field_simp
      exact h1.trans_lt h2
    calc ‖u s - x‖ = ‖(y - x) + (t * s) • v‖ := by dsimp [u]; congr 1; abel
      _ ≤ ‖y - x‖ + ‖(t * s) • v‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hyx hts
      _ = δ := add_halves δ
  have hw_int : IntervalIntegrable w volume 0 1 := intervalIntegrable_const
  have hu_rep : ∀ s ∈ Set.Icc (0 : ℝ) 1, u s = u 0 + ∫ _ in (0 : ℝ)..s, t • v := by
    intro s _
    simp [u, mul_smul]
  have hu_lip : LipschitzOnWith ⟨t * ‖v‖, mul_nonneg ht_pos.le (norm_nonneg v)⟩
      u (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ _ s₂ _ ↦ ?_
    dsimp only [u]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_sub,
      abs_mul, abs_of_pos ht_pos, mul_assoc, mul_comm |s₁ - s₂| ‖v‖, ← mul_assoc, Real.dist_eq]
    exact le_rfl
  have hcomp_ac : AbsolutelyContinuousOnInterval (f ∘ u) 0 1 := by
    have hcomp_lip : LipschitzOnWith (L * ⟨t * ‖v‖, mul_nonneg ht_pos.le (norm_nonneg v)⟩)
        (f ∘ u) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (hL.mono hsub_lip).comp hu_lip fun s hs ↦
        ball_subset_ball (min_le_left _ _) (hu_in_δ s hs)
    exact hcomp_lip.absolutelyContinuousOnInterval
  have hftc : f (y + t • v) - f y = ∫ s in (0 : ℝ)..1, deriv (f ∘ u) s := by
    have h := hcomp_ac.integral_deriv_eq_sub
    simpa [u] using h.symm
  have hDx_cpt : IsCompact (D x) := isCompact_of_isLocallyBounded_hasClosedGraph hbdd hcl x
  have hsSup_neg : sSup ((fun g : E ↦ ⟪g, -v⟫_ℝ) '' D x) =
      -sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) := by
    have hcont_v : Continuous (fun g : E ↦ ⟪g, v⟫_ℝ) :=
      continuous_id.inner (𝕜 := ℝ) continuous_const
    have hleast := (hDx_cpt.image hcont_v).isLeast_sInf ((hne x).image (fun g : E ↦ ⟪g, v⟫_ℝ))
    obtain ⟨g₀, hg₀, hg₀_eq⟩ := hleast.1
    have hmax : IsGreatest ((fun g : E ↦ ⟪g, -v⟫_ℝ) '' D x)
        (-sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x)) := by
      refine ⟨⟨g₀, hg₀, by simp [inner_neg_right, hg₀_eq]⟩, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      have hle : sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) ≤ ⟪g, v⟫_ℝ := hleast.2 ⟨g, hg, rfl⟩
      dsimp only
      rw [inner_neg_right]
      linarith
    exact hmax.csSup_eq
  have hae_bounds : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      t * (sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) - ε) ≤ deriv (f ∘ u) s ∧
        deriv (f ∘ u) s ≤ t * (sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) + ε) := by
    filter_upwards [hchain u w hw_int hu_rep, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    obtain ⟨d, hd⟩ := hne (u s)
    have hderiv_eq : deriv (f ∘ u) s = t * ⟪d, v⟫_ℝ := by
      have hd_at := hs d hd
      dsimp only [w] at hd_at
      rw [real_inner_smul_left, real_inner_comm] at hd_at
      exact hd_at.deriv
    have hus_up : u s ∈ ball x δ_up :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hu_in_δ s hs_mem)
    have hus_lo : u s ∈ ball x δ_lo :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hu_in_δ s hs_mem)
    have h1 := h_up (u s) hus_up d hd
    have h2 := h_lo (u s) hus_lo d hd
    rw [inner_neg_right, hsSup_neg] at h2
    rw [hderiv_eq]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) ht_pos.le,
      mul_le_mul_of_nonneg_left h1 ht_pos.le⟩
  have hint_lo : t * (sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) - ε) ≤
      ∫ s in (0 : ℝ)..1, deriv (f ∘ u) s := by
    have hconst : ∫ _ in (0 : ℝ)..1, t * (sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) - ε) =
        t * (sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) - ε) := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_ae_restrict zero_le_one
      intervalIntegrable_const hcomp_ac.intervalIntegrable_deriv (hae_bounds.mono fun _ h ↦ h.1)
  have hint_up : ∫ s in (0 : ℝ)..1, deriv (f ∘ u) s ≤
      t * (sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) + ε) := by
    have hconst : ∫ _ in (0 : ℝ)..1, t * (sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) + ε) =
        t * (sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) + ε) := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_ae_restrict zero_le_one
      hcomp_ac.intervalIntegrable_deriv intervalIntegrable_const (hae_bounds.mono fun _ h ↦ h.2)
  rw [← hftc] at hint_lo hint_up
  exact ⟨(le_div_iff₀ ht_pos).mpr (by linarith), (div_le_iff₀ ht_pos).mpr (by linarith)⟩

/-- Every conservative set-valued field `D` for `f` contains the Clarke generalized gradient in its
pointwise convex hull: `∂^c f(x) ⊆ conv D(x)` (`[Bolte–Pauwels 2021, Corollary 1]`). -/
theorem clarkeGradSubdiff_subset_convexHull_of_conservative {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {D : E → Set E}
    (hfD : IsPaperConservativeField f D) (x : E) :
    VariationalAnalysis.clarkeGradSubdiff f x ⊆ _root_.convexHull ℝ (D x) := by
  have hfD_conv := hfD.convexHull
  rw [isPaperConservativeField_iff] at hfD_conv
  obtain ⟨_, _, hcl_conv, _, _⟩ := hfD_conv
  have hclosed_conv : IsClosed (_root_.convexHull ℝ (D x)) :=
    hasClosedGraphMap_isClosed_apply hcl_conv x
  have hfD_raw := hfD
  rw [isPaperConservativeField_iff] at hfD_raw
  obtain ⟨_, hbdd, hcl, hne, _⟩ := hfD_raw
  have hDx_cpt : IsCompact (D x) := isCompact_of_isLocallyBounded_hasClosedGraph hbdd hcl x
  intro g hg
  by_contra hg_not
  obtain ⟨φ, u, hφ_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ (D x)) hclosed_conv hg_not
  let v : E := (InnerProductSpace.toDual ℝ E).symm φ
  have hφ_eq : ∀ z : E, φ z = ⟪z, v⟫_ℝ := fun z ↦ by
    change φ z = ⟪z, (InnerProductSpace.toDual ℝ E).symm φ⟫_ℝ
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hsup_lt : sSup ((fun w : E ↦ ⟪w, v⟫_ℝ) '' D x) < u := by
    have hcont_v : Continuous (fun w : E ↦ ⟪w, v⟫_ℝ) :=
      continuous_id.inner (𝕜 := ℝ) continuous_const
    have hmax := (hDx_cpt.image hcont_v).isGreatest_sSup ((hne x).image (fun w : E ↦ ⟪w, v⟫_ℝ))
    obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hmax.1
    dsimp only at hw₀_eq
    rw [← hw₀_eq, ← hφ_eq w₀]
    exact hφ_lt w₀ (subset_convexHull ℝ (D x) hw₀_mem)
  have hgv_le : ⟪g, v⟫_ℝ ≤ sSup ((fun w : E ↦ ⟪w, v⟫_ℝ) '' D x) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hbounds⟩ :=
      segment_diff_quotient_bounds_of_conservative hfD x v hε
    have hev : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) ≤
          ((sSup ((fun w : E ↦ ⟪w, v⟫_ℝ) '' D x) + ε : ℝ) : EReal) := by
      filter_upwards [prod_mem_prod (ball_mem_nhds x hδ₁) (Ioo_mem_nhdsGT hδ₂)] with p hp
      exact EReal.coe_le_coe_iff.mpr (hbounds p.1 hp.1 p.2 hp.2).2
    have hcd : VariationalAnalysis.clarkeDirDeriv f x v ≤
        ((sSup ((fun w : E ↦ ⟪w, v⟫_ℝ) '' D x) + ε : ℝ) : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      exact Filter.limsup_le_of_le (by isBoundedDefault) hev
    have hinner_le :=
      (VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hg v).trans hcd
    exact EReal.coe_le_coe_iff.mp hinner_le
  rw [hφ_eq g] at hu_lt
  linarith

/-- Dini directional derivative bounds for a conservative field `D` of `f` (Remark 2.5(iv),
`paper.tex:496–500`): `D x` is nonempty and compact, `sInf` and `sSup` of `g ↦ ⟪g, v⟫_ℝ` on
`D x` are attained as minimum and maximum, and sandwich the lower and upper right Dini directional
derivatives at `x` in direction `v`. -/
theorem dini_deriv_bounds_of_conservative {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {D : E → Set E}
    (hfD : IsPaperConservativeField f D) (x v : E) :
    (D x).Nonempty ∧ IsCompact (D x) ∧
      IsLeast ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) (sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x)) ∧
      IsGreatest ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) (sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x)) ∧
      sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) ≤
        Filter.liminf (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0) ∧
      Filter.liminf (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0) ≤
        Filter.limsup (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0) ∧
      Filter.limsup (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0) ≤
        sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) := by
  have hfD_raw := hfD
  rw [isPaperConservativeField_iff] at hfD_raw
  obtain ⟨_, hbdd, hcl, hne, _⟩ := hfD_raw
  have hDx_cpt : IsCompact (D x) := isCompact_of_isLocallyBounded_hasClosedGraph hbdd hcl x
  have himg_cpt : IsCompact ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) :=
    hDx_cpt.image (continuous_id.inner (𝕜 := ℝ) continuous_const)
  have himg_ne : ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x).Nonempty := (hne x).image _
  have hleast : IsLeast ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x)
      (sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x)) :=
    himg_cpt.isLeast_sInf himg_ne
  have hgreatest : IsGreatest ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x)
      (sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x)) :=
    himg_cpt.isGreatest_sSup himg_ne
  let q : ℝ → ℝ := fun t ↦ (f (x + t • v) - f x) / t
  obtain ⟨δ₁_1, hδ₁_1, δ₂_1, hδ₂_1, hb_1⟩ :=
    segment_diff_quotient_bounds_of_conservative hfD x v zero_lt_one
  have hb_up : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) q := by
    refine ⟨sSup ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) + 1, ?_⟩
    rw [eventually_map]
    filter_upwards [Ioo_mem_nhdsGT hδ₂_1] with t ht
    exact (hb_1 x (mem_ball_self hδ₁_1) t ht).2
  have hb_lo : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) q := by
    refine ⟨sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) - 1, ?_⟩
    rw [eventually_map]
    filter_upwards [Ioo_mem_nhdsGT hδ₂_1] with t ht
    exact (hb_1 x (mem_ball_self hδ₁_1) t ht).1
  have hcob_up : IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) q := hb_lo.isCobounded_le
  have hcob_lo : IsCoboundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) q := hb_up.isCobounded_ge
  refine ⟨hne x, hDx_cpt, hleast, hgreatest, ?_,
    Filter.liminf_le_limsup hb_up hb_lo, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hb⟩ := segment_diff_quotient_bounds_of_conservative hfD x v hε
    have hle : sInf ((fun g : E ↦ ⟪g, v⟫_ℝ) '' D x) - ε ≤ Filter.liminf q (𝓝[>] 0) := by
      refine Filter.le_liminf_of_le hcob_lo ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₂] with t ht
      exact (hb x (mem_ball_self hδ₁) t ht).1
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hb⟩ := segment_diff_quotient_bounds_of_conservative hfD x v hε
    refine Filter.limsup_le_of_le hcob_up ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₂] with t ht
    exact (hb x (mem_ball_self hδ₁) t ht).2

/-- Clarke partial subdifferential inclusion (`[Clarke 1983, Proposition 2.3.16]`,
Example 4.10, `paper.tex:847–850`): for a locally Lipschitz function `F : JointSpace n q → ℝ`,
the partial Clarke subdifferential with respect to `x` is contained in the `x`-projection of the
joint Clarke subdifferential. -/
theorem partialClarkeSubdiff_subset_partialField_clarkeGradSubdiff {n q : ℕ}
    {F : JointSpace n q → ℝ} (hF : LocallyLipschitz F)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    partialClarkeSubdiff F x θ ⊆
      partialField (VariationalAnalysis.clarkeGradSubdiff F) x θ := by
  obtain ⟨K, hK⟩ := (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hF)
    (toJoint x θ)
  let proj₁ : JointSpace n q →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin q))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin q))).toContinuousLinearMap
  have hS_eq : partialField (VariationalAnalysis.clarkeGradSubdiff F) x θ =
      proj₁ '' VariationalAnalysis.clarkeGradSubdiff F (toJoint x θ) := by
    ext v
    rw [mem_partialField_iff, Set.mem_image]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨toJoint v w, hw, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      have hg_eq : toJoint (proj₁ g) g.snd = g := rfl
      exact ⟨g.snd, hg_eq.symm ▸ hg⟩
  have hS_conv : Convex ℝ (partialField (VariationalAnalysis.clarkeGradSubdiff F) x θ) := by
    rw [hS_eq]
    exact (VariationalAnalysis.convex_clarkeGradSubdiff F (toJoint x θ)).linear_image
      proj₁.toLinearMap
  have hS_closed : IsClosed (partialField (VariationalAnalysis.clarkeGradSubdiff F) x θ) := by
    rw [hS_eq]
    exact (hK.isCompact_clarkeGradSubdiff.image proj₁.continuous).isClosed
  intro v hv
  rw [mem_partialClarkeSubdiff_iff] at hv
  by_contra hv_not
  obtain ⟨φ, u, hφ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hv_not
  let d : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
  have hφ_eq : ∀ z : EuclideanSpace ℝ (Fin n), φ z = ⟪z, d⟫_ℝ := fun z ↦ by
    change φ z = ⟪z, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ⟫_ℝ
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  let Ψ : EuclideanSpace ℝ (Fin n) × ℝ → JointSpace n q × ℝ :=
    fun p ↦ (toJoint p.1 θ, p.2)
  have hΨ_lim : Tendsto Ψ (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (toJoint x θ) ×ˢ 𝓝[>] (0 : ℝ)) := by
    refine Tendsto.prodMk ?_ tendsto_snd
    have hcont : Continuous (fun x' : EuclideanSpace ℝ (Fin n) ↦ toJoint x' θ) := by
      have heq : (fun x' ↦ toJoint x' θ) = (fun x' ↦ toJoint 0 θ + inlJoint n q x') := by
        ext x'; rw [inlJoint_apply, ← toJoint_add, zero_add, add_zero]
      rw [heq]
      exact continuous_const.add (inlJoint n q).continuous
    exact (hcont.tendsto x).comp tendsto_fst
  have hcd_le : VariationalAnalysis.clarkeDirDeriv (fun x' ↦ F (toJoint x' θ)) x d ≤
      VariationalAnalysis.clarkeDirDeriv F (toJoint x θ) (toJoint d 0) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
    let g_quot : JointSpace n q × ℝ → EReal := fun p ↦
      (((F (p.1 + p.2 • toJoint d 0) - F p.1) / p.2 : ℝ) : EReal)
    have hcomp : Filter.limsup (fun p ↦ g_quot (Ψ p)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ≤
        Filter.limsup g_quot (𝓝 (toJoint x θ) ×ˢ 𝓝[>] (0 : ℝ)) := by
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun _ ha ↦ hΨ_lim.eventually ha
    refine le_of_eq_of_le ?_ hcomp
    congr 1
    ext p
    dsimp only [g_quot, Ψ]
    rw [← toJoint_smul, smul_zero, ← toJoint_add, add_zero]
  obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := hK.exists_mem_clarkeGradSubdiff_inner_eq (toJoint d 0)
  have hv_le_g₀ : (⟪v, d⟫_ℝ : EReal) ≤ (⟪g₀, toJoint d 0⟫_ℝ : EReal) :=
    ((VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hv d).trans hcd_le).trans
      hg₀_eq.symm.le
  have hreal_le : ⟪v, d⟫_ℝ ≤ ⟪g₀.fst, d⟫_ℝ := by
    have h1 := EReal.coe_le_coe_iff.mp hv_le_g₀
    have h2 : ⟪g₀, toJoint d 0⟫_ℝ = ⟪g₀.fst, d⟫_ℝ := by
      conv_lhs => rw [← toJoint_fst_snd g₀, toJoint_inner, inner_zero_right, add_zero]
    linarith
  have hg₀_fst_mem : g₀.fst ∈ partialField (VariationalAnalysis.clarkeGradSubdiff F) x θ := by
    rw [mem_partialField_iff]
    exact ⟨g₀.snd, by simpa only [toJoint_fst_snd] using hg₀_mem⟩
  have hlt1 := hφ_lt g₀.fst hg₀_fst_mem
  rw [hφ_eq g₀.fst] at hlt1
  rw [hφ_eq v] at hu_lt
  linarith

end ClarkeConservative

end Papers.arxiv_2603_26503
