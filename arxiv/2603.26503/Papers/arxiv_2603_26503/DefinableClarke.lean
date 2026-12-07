module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness or
   uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26503.Defs

import PaperLib.Analysis.AnalyticOMinimality.CellGeometry
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2603_26503.ClarkeConservative
import Papers.arxiv_2603_26503.DefinableChainRule
import Papers.arxiv_2603_26503.DefinableConservative
import Papers.arxiv_2603_26503.DefinableToolkit

/-!
# Definability and Conservativity of the Clarke Generalized Gradient

Establishes that for any o-minimal definable scalar function `f` on a finite-dimensional Euclidean
space, its Clarke generalized gradient `VariationalAnalysis.clarkeGradSubdiff f` is o-minimal
definable (`isDefinableSetValuedIn_clarkeGradSubdiff`), and whenever `f` is locally Lipschitz it
is a conservative field for `f` (`clarkeGradSubdiff_isPaperConservativeField`, matching
Example 4.10, `paper.tex:847–850`, citing `[Davis et al. 2020]`) for `arXiv:2603.26503`
(2026-04-22 snapshot) under standard Lean axioms.

## Main declarations

- `isDefinableSetValuedIn_clarkeGradSubdiff`: o-minimal definability of `clarkeGradSubdiff f`.
- `clarkeGradSubdiff_isPaperConservativeField`: conservativity of `clarkeGradSubdiff f` for locally
  Lipschitz o-minimal definable functions (Example 4.10, `paper.tex:847–850`).

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Definition 3.1 (`paper.tex:592–599`), Definition 3.4 (`paper.tex:639–643`), Example 4.10
    (`paper.tex:847–850`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal ENNReal

namespace Papers.arxiv_2603_26503

section DefinableClarke

private lemma contDiffAt_of_e_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {W : Set (Fin d → ℝ)} (hWo : IsOpen W) {f : E → ℝ}
    (hW_cd : ContDiffOn ℝ 1 (fun u ↦ f (e.symm u)) W) {z : E} (hzW : e z ∈ W) :
    ContDiffAt ℝ 1 f z := by
  have h1 : ContDiffOn ℝ 1 (fun w : E ↦ f (e.symm (e w))) (e ⁻¹' W) :=
    hW_cd.comp e.contDiff.contDiffOn (fun _ hw ↦ hw)
  exact (h1.congr fun _ _ ↦ by simp).contDiffAt ((hWo.preimage e.continuous).mem_nhds hzW)

private lemma isDefinableFun_inner_eucl {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {O : Real.OMinimalStructure} {n d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {U : Set (Fin n → ℝ)} {a b : (Fin n → ℝ) → (Fin d → ℝ)}
    (ha : O.IsDefinableMap U a) (hb : O.IsDefinableMap U b) :
    O.IsDefinableFun U (fun u ↦ ⟪e.symm (a u), e.symm (b u)⟫_ℝ) := by
  have hsum : O.IsDefinableFun U (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
      (a u i * b u j) * ⟪e.symm (Pi.single i 1), e.symm (Pi.single j 1)⟫_ℝ) :=
    isDefinableFun_finset_sum ha.1 Finset.univ fun i _ ↦
      isDefinableFun_finset_sum ha.1 Finset.univ fun j _ ↦
        ((ha.2 i).mul (hb.2 j)).mul (Real.OMinimalStructure.IsDefinableFun.const ha.1 _)
  refine hsum.congr fun u _ ↦ ?_
  have hdec : ∀ w : Fin d → ℝ, e.symm w = ∑ i : Fin d, w i • e.symm (Pi.single i 1) := by
    intro w
    have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul]
  conv_rhs => rw [hdec (a u), hdec (b u)]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (e.symm (Pi.single j 1)) (e.symm (Pi.single i 1))]; ring

private lemma le_limsup_coe_iff {α : Type*} {ℱ : Filter α} [ℱ.NeBot]
    {h : α → ℝ} {r : ℝ} :
    (r : EReal) ≤ Filter.limsup (fun p ↦ (h p : EReal)) ℱ ↔
      ∀ ε > 0, ∀ U ∈ ℱ, ∃ p ∈ U, r - ε < h p := by
  constructor
  · intro hr ε hε U hU
    by_contra hnone
    push Not at hnone
    have hle : Filter.limsup (fun p ↦ (h p : EReal)) ℱ ≤ ((r - ε : ℝ) : EReal) := by
      rw [Filter.limsup_eq]
      exact sInf_le (Filter.eventually_of_mem hU fun p hp ↦
        EReal.coe_le_coe_iff.mpr (hnone p hp))
    have hcontr := EReal.coe_le_coe_iff.mp (hr.trans hle)
    linarith
  · intro H
    rw [Filter.limsup_eq]
    refine le_sInf fun a ha ↦ ?_
    induction a with
    | bot =>
      obtain ⟨p, hp⟩ := ha.exists
      exact absurd (le_bot_iff.mp hp) (EReal.coe_ne_bot _)
    | top => exact le_top
    | coe b =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      obtain ⟨p, hpU, hp_gt⟩ :=
        H (r - b) (sub_pos.mpr hlt) {p | (h p : EReal) ≤ (b : EReal)} ha
      have hp_le : h p ≤ b := EReal.coe_le_coe_iff.mp hpU
      linarith

private lemma mem_clarkeGradSubdiff_coord_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    {f : E → ℝ} {x g : E} :
    g ∈ VariationalAnalysis.clarkeGradSubdiff f x ↔
      ∀ (v : Fin d → ℝ) (ε : ℝ), 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ (y : Fin d → ℝ) (t : ℝ),
          (∀ i : Fin d, |y i - e x i| < δ) ∧ 0 < t ∧ t < δ ∧
            (⟪g, e.symm v⟫_ℝ - ε) * t < f (e.symm (y + t • v)) - f (e.symm y) := by
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
  constructor
  · intro hg v ε hε δ hδ
    have hdir := hg (e.symm v)
    rw [VariationalAnalysis.clarkeDirDeriv_def, le_limsup_coe_iff] at hdir
    have hU₁ : e ⁻¹' Metric.ball (e x) δ ∈ 𝓝 x :=
      e.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (e x) hδ)
    have hU₂ : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
    obtain ⟨⟨y', t⟩, ⟨hy', ht⟩, hquot⟩ :=
      hdir ε hε ((e ⁻¹' Metric.ball (e x) δ) ×ˢ Set.Ioo (0 : ℝ) δ) (prod_mem_prod hU₁ hU₂)
    refine ⟨e y', t, fun i ↦ ?_, ht.1, ht.2, ?_⟩
    · have hpi := (dist_pi_lt_iff hδ).mp (Metric.mem_ball.mp hy') i
      simpa [Real.dist_eq] using hpi
    · have hmul := (lt_div_iff₀ ht.1).mp hquot
      simpa [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply] using hmul
  · intro H v'
    rw [VariationalAnalysis.clarkeDirDeriv_def, le_limsup_coe_iff]
    intro ε hε U hU
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hU
    have hA_pre : e.symm ⁻¹' A ∈ 𝓝 (e x) :=
      e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hA)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hA_pre
    obtain ⟨δ₂, hδ₂_pos, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hB
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂_pos
    obtain ⟨y, t, hy_pi, ht₀, htδ, hineq⟩ := H (e v') ε hε δ hδ
    have hy_ball : y ∈ Metric.ball (e x) δ₁ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ₁]
      intro i
      simpa [Real.dist_eq] using (hy_pi i).trans_le (min_le_left _ _)
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) δ₂ := ⟨ht₀, htδ.trans_le (min_le_right _ _)⟩
    refine ⟨(e.symm y, t), hAB ⟨hball hy_ball, hIoo ht_Ioo⟩, ?_⟩
    rw [lt_div_iff₀ ht₀]
    simpa [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply] using hineq

/-- O-minimal definability of the Clarke generalized gradient
`VariationalAnalysis.clarkeGradSubdiff` for any definable function `f` on a finite-dimensional
real inner product space. -/
theorem isDefinableSetValuedIn_clarkeGradSubdiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {O : Real.OMinimalStructure} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {f : E → ℝ} (hf : IsDefinableFunIn O e f) :
    IsDefinableSetValuedIn O e e (VariationalAnalysis.clarkeGradSubdiff f) := by
  rw [isDefinableFunIn_iff] at hf
  rw [isDefinableSetValuedIn_iff]
  let P₀ := d + d
  let P₁ := P₀ + d
  let P₂ := P₁ + 1
  let P₃ := P₂ + 1
  let P₄ := P₃ + d
  let N := P₄ + 1
  have hU := Real.OMinimalStructure.IsDefinable.univ O N
  let xIdx : Fin d → Fin N := fun i ↦
    (Fin.castAdd d (Fin.castAdd d (Fin.castAdd d i)).castSucc.castSucc).castSucc
  let gIdx : Fin d → Fin N := fun i ↦
    (Fin.castAdd d (Fin.castAdd d (Fin.natAdd d i)).castSucc.castSucc).castSucc
  let vIdx : Fin d → Fin N := fun i ↦ (Fin.castAdd d (Fin.natAdd P₀ i).castSucc.castSucc).castSucc
  let epsIdx : Fin N := (Fin.castAdd d (Fin.last P₁).castSucc).castSucc
  let deltaIdx : Fin N := (Fin.castAdd d (Fin.last P₂)).castSucc
  let yIdx : Fin d → Fin N := fun i ↦ (Fin.natAdd P₃ i).castSucc
  let tIdx : Fin N := Fin.last P₄
  let xPart : (Fin N → ℝ) → Fin d → ℝ := fun u i ↦ u (xIdx i)
  let gPart : (Fin N → ℝ) → Fin d → ℝ := fun u i ↦ u (gIdx i)
  let vPart : (Fin N → ℝ) → Fin d → ℝ := fun u i ↦ u (vIdx i)
  let yPart : (Fin N → ℝ) → Fin d → ℝ := fun u i ↦ u (yIdx i)
  let gMap : O.IsDefinableMap Set.univ gPart :=
    ⟨hU, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj hU (gIdx i)⟩
  let vMap : O.IsDefinableMap Set.univ vPart :=
    ⟨hU, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj hU (vIdx i)⟩
  let yMap : O.IsDefinableMap Set.univ yPart :=
    ⟨hU, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj hU (yIdx i)⟩
  have hinner_def : O.IsDefinableFun Set.univ
      (fun u : Fin N → ℝ ↦ ⟪e.symm (gPart u), e.symm (vPart u)⟫_ℝ) :=
    isDefinableFun_inner_eucl e gMap vMap
  have hmap_ytv : O.IsDefinableMap Set.univ (fun u : Fin N → ℝ ↦ yPart u + u tIdx • vPart u) :=
    ⟨hU, fun i ↦ (yMap.2 i).add
      ((Real.OMinimalStructure.IsDefinableFun.proj hU tIdx).mul (vMap.2 i))⟩
  have hf_ytv : O.IsDefinableFun Set.univ
      (fun u : Fin N → ℝ ↦ f (e.symm (yPart u + u tIdx • vPart u))) :=
    hf.comp_map hmap_ytv (Set.mapsTo_univ _ _)
  have hf_y : O.IsDefinableFun Set.univ (fun u : Fin N → ℝ ↦ f (e.symm (yPart u))) :=
    hf.comp_map yMap (Set.mapsTo_univ _ _)
  have hcoord_abs : O.IsDefinable
      {u : Fin N → ℝ | ∀ i : Fin d, |yPart u i - xPart u i| < u deltaIdx} :=
    (Real.OMinimalStructure.IsDefinable.iInter_fin (k := d) fun i ↦
      Real.OMinimalStructure.IsDefinable.lt_fun
        ((yMap.2 i).sub (Real.OMinimalStructure.IsDefinableFun.proj hU (xIdx i))).abs
        (Real.OMinimalStructure.IsDefinableFun.proj hU deltaIdx)).of_eq
      (by ext u; simp [xPart, yPart])
  have ht0 : O.IsDefinable {u : Fin N → ℝ | (0 : ℝ) < u tIdx} :=
    Real.OMinimalStructure.IsDefinable.const_lt_coord O 0 tIdx
  have htd : O.IsDefinable {u : Fin N → ℝ | u tIdx < u deltaIdx} :=
    Real.OMinimalStructure.IsDefinable.lt_coord O tIdx deltaIdx
  have hquot : O.IsDefinable {u : Fin N → ℝ |
      (⟪e.symm (gPart u), e.symm (vPart u)⟫_ℝ - u epsIdx) * u tIdx <
        f (e.symm (yPart u + u tIdx • vPart u)) - f (e.symm (yPart u))} :=
    (Real.OMinimalStructure.IsDefinable.lt_fun
      ((hinner_def.sub (Real.OMinimalStructure.IsDefinableFun.proj hU epsIdx)).mul
        (Real.OMinimalStructure.IsDefinableFun.proj hU tIdx))
      (hf_ytv.sub hf_y)).of_eq (by ext u; simp)
  have hS_t := (hcoord_abs.inter (ht0.inter (htd.inter hquot))).exists_snoc
  have hS_y := hS_t.exists_append
  have hS_delta :=
    ((Real.OMinimalStructure.IsDefinable.const_lt_coord O 0 (Fin.last P₂)).compl.union
      hS_y).forall_snoc
  have hS_eps := ((Real.OMinimalStructure.IsDefinable.const_lt_coord O 0
    (Fin.last P₁)).compl.union hS_delta).forall_snoc
  have hS_v := hS_eps.forall_append
  refine hS_v.of_eq (Set.ext fun z ↦ ?_)
  simp only [P₀, P₁, P₂, P₃, P₄, N, mem_ofPred_eq, mem_union, mem_compl_iff, Fin.snoc_last,
    imp_iff_not_or.symm, mem_inter_iff]
  rw [mem_clarkeGradSubdiff_coord_iff e]
  refine forall₃_congr fun v ε hε ↦ forall₂_congr fun δ hδ ↦ exists₂_congr fun y t ↦ ?_
  let w : Fin N → ℝ := Fin.snoc (Fin.append (Fin.snoc (Fin.snoc (Fin.append z v) ε) δ) y) t
  have hx_eq : xPart w = fun j ↦ z (Fin.castAdd d j) := by
    ext i; dsimp only [w, xPart, xIdx]
    rw [Fin.snoc_castSucc, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_left]
  have hg_eq : gPart w = fun j ↦ z (Fin.natAdd d j) := by
    ext i; dsimp only [w, gPart, gIdx]
    rw [Fin.snoc_castSucc, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_left]
  have hv_eq : vPart w = v := by
    ext i; dsimp only [w, vPart, vIdx]
    rw [Fin.snoc_castSucc, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc,
      Fin.append_right]
  have hy_eq : yPart w = y := by
    ext i; dsimp only [w, yPart, yIdx]; rw [Fin.snoc_castSucc, Fin.append_right]
  have heps_eq : w epsIdx = ε := by
    dsimp only [w, epsIdx]
    rw [Fin.snoc_castSucc, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_last]
  have hdel_eq : w deltaIdx = δ := by
    dsimp only [w, deltaIdx]; rw [Fin.snoc_castSucc, Fin.append_left, Fin.snoc_last]
  have ht_eq : w tIdx = t := by dsimp only [w, tIdx]; rw [Fin.snoc_last]
  change (∀ i, |yPart w i - xPart w i| < w deltaIdx) ∧ 0 < w tIdx ∧ w tIdx < w deltaIdx ∧
      (⟪e.symm (gPart w), e.symm (vPart w)⟫_ℝ - w epsIdx) * w tIdx <
        f (e.symm (yPart w + w tIdx • vPart w)) - f (e.symm (yPart w)) ↔ _
  rw [hx_eq, hg_eq, hv_eq, hy_eq, heps_eq, hdel_eq, ht_eq]
  simp only [ContinuousLinearEquiv.apply_symm_apply, real_inner_comm (e.symm v)]

private def limitingGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (W : Set (Fin d → ℝ)) (f : E → ℝ)
    (x : E) : Set E :=
  {g : E | ∀ δ > 0, ∃ z : E, e z ∈ W ∧ ‖z - x‖ < δ ∧ ‖gradient f z - g‖ < δ}

private lemma norm_gradient_le_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {K : ℝ≥0} {U : Set E} {z : E}
    (hU : U ∈ 𝓝 z) (hLip : LipschitzOnWith K f U) (hf : DifferentiableAt ℝ f z) :
    ‖gradient f z‖ ≤ K := by
  have hbd : ∀ v : E, |⟪gradient f z, v⟫_ℝ| ≤ (K : ℝ) * ‖v‖ := by
    intro v
    have hd : HasDerivAt (fun t : ℝ ↦ f (z + t • v)) ⟪gradient f z, v⟫_ℝ 0 := by
      have hg : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f z)) (z + (0 : ℝ) • v) := by
        simpa using hf.hasGradientAt.hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      exact (hg.comp_hasDerivAt 0 hline).congr_deriv (by simp)
    have hlim : Tendsto (fun t : ℝ ↦ |(f (z + t • v) - f z) / t|) (𝓝[≠] (0 : ℝ))
        (𝓝 |⟪gradient f z, v⟫_ℝ|) := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).norm
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field, Real.norm_eq_abs, div_eq_inv_mul]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |(f (z + t • v) - f z) / t| ≤ (K : ℝ) * ‖v‖ := by
      have hsub : Metric.ball (0 : ℝ) (r / (‖v‖ + 1)) ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (div_pos hr (by positivity))
      filter_upwards [nhdsWithin_le_nhds hsub, self_mem_nhdsWithin] with t ht ht0
      have hmem : z + t • v ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have htr : |t| < r / (‖v‖ + 1) := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        calc |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
          _ < (r / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_right htr (by positivity)
          _ = r := by field_simp
      have hzU : z ∈ U := hball (Metric.mem_ball_self hr)
      have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hLip) (z + t • v) hmem z hzU
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hdist
      rw [abs_div, div_le_iff₀ (abs_pos.mpr ht0)]
      exact hdist.trans_eq (by ring)
    exact le_of_tendsto hlim hev
  have hsq := hbd (gradient f z)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hsq
  rcases eq_or_lt_of_le (norm_nonneg (gradient f z)) with h0 | hpos
  · rw [← h0]; exact K.coe_nonneg
  · exact le_of_mul_le_mul_right hsq hpos

private lemma limitingGrad_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {W : Set (Fin d → ℝ)} (hWo : IsOpen W) (hW_int : interior Wᶜ = ∅)
    {f : E → ℝ} (hfl : LocallyLipschitz f) (hW_cd : ContDiffOn ℝ 1 (fun u ↦ f (e.symm u)) W)
    (x : E) : (limitingGrad e W f x).Nonempty := by
  have hW_dense : Dense W := dense_iff_closure_eq.mpr (by
    rw [closure_eq_compl_interior_compl, hW_int, compl_empty])
  have hex : ∀ n : ℕ, ∃ z : E, e z ∈ W ∧ ‖z - x‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hr : 0 < 1 / (((n : ℝ) + 1) * (‖e.symm.toContinuousLinearMap‖ + 1)) := by positivity
    obtain ⟨u, huW, hu_dist⟩ := Metric.mem_closure_iff.mp (hW_dense (e x)) _ hr
    refine ⟨e.symm u, by simpa using huW, ?_⟩
    rw [dist_comm] at hu_dist
    have hnorm : ‖e.symm u - x‖ = ‖e.symm (u - e x)‖ := by
      rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
    rw [hnorm]
    calc ‖e.symm (u - e x)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖u - e x‖ :=
          e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.symm.toContinuousLinearMap‖ *
            (1 / (((n : ℝ) + 1) * (‖e.symm.toContinuousLinearMap‖ + 1))) :=
          mul_le_mul_of_nonneg_left hu_dist.le (norm_nonneg _)
      _ < 1 / ((n : ℝ) + 1) := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show (0 : ℝ) < (n : ℝ) + 1 from by positivity]
  choose zSeq hzW hz_dist using hex
  obtain ⟨K, U, hU, hLip⟩ := hfl x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (half_pos hr)
  have hbdd : ∀ k : ℕ, gradient f (zSeq (k + N₀)) ∈ closedBall (0 : E) K := fun k ↦ by
    have hk_ball : zSeq (k + N₀) ∈ Metric.ball x (r / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      refine (hz_dist (k + N₀)).trans_le ?_
      have hle : (N₀ : ℝ) + 1 ≤ ((k + N₀ : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.le_add_left N₀ k) 1
      exact (one_div_le_one_div (by positivity) (by positivity)).mpr hle |>.trans hN₀.le
    have hU_nhds : U ∈ 𝓝 (zSeq (k + N₀)) := mem_interior_iff_mem_nhds.mp
      (interior_maximal hball isOpen_ball (Metric.ball_subset_ball (half_le_self hr.le) hk_ball))
    have hf_cd : ContDiffAt ℝ 1 f (zSeq (k + N₀)) :=
      contDiffAt_of_e_mem e hWo hW_cd (hzW (k + N₀))
    simpa [Metric.mem_closedBall, dist_zero_right] using
      norm_gradient_le_of_lipschitzOn hU_nhds hLip (hf_cd.differentiableAt one_ne_zero)
  obtain ⟨g, _, φ, hφ, hg_lim⟩ := (isCompact_closedBall (0 : E) (K : ℝ)).tendsto_subseq hbdd
  refine ⟨g, fun δ hδ ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hδ
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hg_lim δ hδ
  let k := max k₁ K₂
  have hk_ge : k₁ ≤ φ k + N₀ :=
    (le_max_left k₁ K₂).trans ((hφ.id_le k).trans (Nat.le_add_right _ _))
  have h1 : ‖zSeq (φ k + N₀) - x‖ < δ := by
    refine (hz_dist (φ k + N₀)).trans ?_
    have hle : (k₁ : ℝ) + 1 ≤ ((φ k + N₀ : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hk_ge 1
    exact ((one_div_le_one_div (by positivity) (by positivity)).mpr hle).trans_lt hk₁
  have h2 : ‖gradient f (zSeq (φ k + N₀)) - g‖ < δ := by
    simpa [dist_eq_norm] using hK₂ k (le_max_right k₁ K₂)
  exact ⟨zSeq (φ k + N₀), hzW _, h1, h2⟩

private lemma limitingGrad_isLocallyBoundedMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    {W : Set (Fin d → ℝ)} (hWo : IsOpen W) {f : E → ℝ} (hfl : LocallyLipschitz f)
    (hW_cd : ContDiffOn ℝ 1 (fun u ↦ f (e.symm u)) W) :
    IsLocallyBoundedMap (limitingGrad e W f) := by
  rw [isLocallyBoundedMap_iff]
  intro x
  obtain ⟨K, U, hU, hLip⟩ := hfl x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball x (r / 2), Metric.ball_mem_nhds x (half_pos hr), (K : ℝ) + 1,
    by positivity, ?_⟩
  intro y hy g hg
  obtain ⟨z, hzW, hzy, hgz⟩ := hg (min (r / 2) 1) (lt_min (half_pos hr) one_pos)
  have hz_ball : z ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hmin : min (r / 2) 1 ≤ r / 2 := min_le_left _ _
    have hzx : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - y) (y - x)
    linarith
  have hz_nhds : U ∈ 𝓝 z :=
    mem_interior_iff_mem_nhds.mp (interior_maximal hball isOpen_ball hz_ball)
  have hf_cd : ContDiffAt ℝ 1 f z := contDiffAt_of_e_mem e hWo hW_cd hzW
  have hgrad_le := norm_gradient_le_of_lipschitzOn hz_nhds hLip (hf_cd.differentiableAt one_ne_zero)
  have hgz' : ‖g - gradient f z‖ < 1 := by
    rw [norm_sub_rev]; exact hgz.trans_le (min_le_right _ _)
  calc ‖g‖ = ‖gradient f z + (g - gradient f z)‖ := by congr 1; abel
    _ ≤ ‖gradient f z‖ + ‖g - gradient f z‖ := norm_add_le _ _
    _ ≤ (K : ℝ) + 1 := add_le_add hgrad_le hgz'.le

private lemma limitingGrad_hasClosedGraphMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (W : Set (Fin d → ℝ)) (f : E → ℝ) :
    HasClosedGraphMap (limitingGrad e W f) := by
  rw [hasClosedGraphMap_iff, ← isSeqClosed_iff_isClosed]
  intro p q hp hlim δ hδ
  rw [Prod.tendsto_iff] at hlim
  have hev : ∀ᶠ n in atTop, ‖(p n).1 - q.1‖ < δ / 2 ∧ ‖(p n).2 - q.2‖ < δ / 2 := by
    have h1 := Metric.tendsto_nhds.mp hlim.1 (δ / 2) (half_pos hδ)
    have h2 := Metric.tendsto_nhds.mp hlim.2 (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2] with n hn1 hn2
    simpa [dist_eq_norm] using And.intro hn1 hn2
  obtain ⟨n, hn1, hn2⟩ := hev.exists
  obtain ⟨z, hzW, hzn, hgn⟩ := hp n (δ / 2) (half_pos hδ)
  refine ⟨z, hzW, ?_, ?_⟩
  · calc ‖z - q.1‖ = ‖(z - (p n).1) + ((p n).1 - q.1)‖ := by congr 1; abel
      _ ≤ ‖z - (p n).1‖ + ‖(p n).1 - q.1‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hzn hn1
      _ = δ := add_halves δ
  · calc ‖gradient f z - q.2‖ = ‖(gradient f z - (p n).2) + ((p n).2 - q.2)‖ := by
          congr 1; abel
      _ ≤ ‖gradient f z - (p n).2‖ + ‖(p n).2 - q.2‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hgn hn2
      _ = δ := add_halves δ

private lemma hasDerivAt_update_coord {d : ℕ} (u : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ Function.update u i t) (Pi.single i (1 : ℝ)) (u i) := by
  have hupd : (fun t : ℝ ↦ Function.update u i t) =
      fun t : ℝ ↦ Function.update u i 0 + t • Pi.single i (1 : ℝ) := by
    ext t k
    by_cases hik : k = i
    · subst hik; simp [Function.update_self, Pi.single_eq_same]
    · simp [Function.update_of_ne hik, Pi.single_eq_of_ne hik]
  rw [hupd]
  simpa using ((hasDerivAt_id (u i)).smul_const (Pi.single i (1 : ℝ))).const_add
    (Function.update u i 0)

private lemma isDefinableMap_gradient_on_open {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {O : Real.OMinimalStructure} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {W : Set (Fin d → ℝ)} (hWo : IsOpen W)
    (hW_def : O.IsDefinable W) {f : E → ℝ} (hf : IsDefinableFunIn O e f)
    (hW_cd : ContDiffOn ℝ 1 (fun u ↦ f (e.symm u)) W) :
    O.IsDefinableMap W (fun u ↦ e (gradient f (e.symm u))) := by
  rw [isDefinableFunIn_iff] at hf
  let fC : (Fin d → ℝ) → ℝ := fun u ↦ f (e.symm u)
  have hderiv_line : ∀ u ∈ W, ∀ i : Fin d,
      HasDerivAt (fun t : ℝ ↦ fC (Function.update u i t))
        (fderiv ℝ fC u (Pi.single i 1)) (u i) := by
    intro u hu i
    have hfC_da : DifferentiableAt ℝ fC u :=
      (hW_cd.contDiffAt (hWo.mem_nhds hu)).differentiableAt one_ne_zero
    have hfdu : HasFDerivAt fC (fderiv ℝ fC u) (Function.update u i (u i)) := by
      simpa [Function.update_eq_self] using hfC_da.hasFDerivAt
    exact hfdu.comp_hasDerivAt (u i) (hasDerivAt_update_coord u i)
  have hpd_eq : ∀ u ∈ W, ∀ i : Fin d,
      fderiv ℝ fC u (Pi.single i 1) =
        ⟪gradient f (e.symm u), e.symm (Pi.single i 1)⟫_ℝ := by
    intro u hu i
    have hf_da : DifferentiableAt ℝ f (e.symm u) :=
      (contDiffAt_of_e_mem e hWo hW_cd (by simpa using hu)).differentiableAt one_ne_zero
    have h2 : fderiv ℝ fC u = (fderiv ℝ f (e.symm u)).comp e.symm.toContinuousLinearMap :=
      (hf_da.hasFDerivAt.comp u e.symm.hasFDerivAt).fderiv
    rw [h2, ContinuousLinearMap.comp_apply, hf_da.hasGradientAt.hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply]
    rfl
  have hpd_def : ∀ i : Fin d,
      O.IsDefinableFun W (fun u ↦ ⟪gradient f (e.symm u), e.symm (Pi.single i 1)⟫_ℝ) := by
    intro i
    rw [Real.OMinimalStructure.isDefinableFun_iff (D := O)]
    have hgraph := Real.OMinimalStructure.IsDefinable.hasPartialDerivAt_graph isOpen_univ hf i
    refine ((hW_def.preimage_coord Fin.castSucc).inter hgraph).of_eq (Set.ext fun z ↦ ?_)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hinit : z ∘ Fin.castSucc = Fin.init z := rfl
    rw [hinit]
    constructor
    · rintro ⟨hzW, _, hhd⟩
      exact ⟨hzW, (HasDerivAt.unique hhd (hderiv_line _ hzW i)).trans (hpd_eq _ hzW i)⟩
    · rintro ⟨hzW, hval⟩
      refine ⟨hzW, Set.mem_univ _, ?_⟩
      rw [hval, ← hpd_eq _ hzW i]
      exact hderiv_line _ hzW i
  refine ⟨hW_def, fun j ↦ ?_⟩
  let v_j : E := (InnerProductSpace.toDual ℝ E).symm
    ((ContinuousLinearMap.proj (R := ℝ) j).comp e.toContinuousLinearMap)
  have hsum : O.IsDefinableFun W (fun u ↦
      ∑ i : Fin d, e v_j i * ⟪gradient f (e.symm u), e.symm (Pi.single i 1)⟫_ℝ) :=
    isDefinableFun_finset_sum hW_def Finset.univ fun i _ ↦
      (Real.OMinimalStructure.IsDefinableFun.const hW_def (e v_j i)).mul (hpd_def i)
  refine hsum.congr fun u _ ↦ ?_
  have hv_dec : v_j = ∑ i : Fin d, e v_j i • e.symm (Pi.single i 1) := by
    apply e.injective
    have hev : e v_j = ∑ i : Fin d, e v_j i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hev]
    simp only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have hej : e (gradient f (e.symm u)) j = ⟪gradient f (e.symm u), v_j⟫_ℝ := by
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  dsimp only
  rw [hej]
  conv_rhs => rw [hv_dec]
  simp only [inner_sum, real_inner_smul_right]

private lemma isDefinableSetValuedIn_limitingGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {O : Real.OMinimalStructure} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {W : Set (Fin d → ℝ)} (hWo : IsOpen W)
    (hW_def : O.IsDefinable W) {f : E → ℝ} (hf : IsDefinableFunIn O e f)
    (hW_cd : ContDiffOn ℝ 1 (fun u ↦ f (e.symm u)) W) :
    IsDefinableSetValuedIn O e e (limitingGrad e W f) := by
  have hgrad := isDefinableMap_gradient_on_open e hWo hW_def hf hW_cd
  rw [isDefinableSetValuedIn_iff]
  let P := (d + d) + 1
  let N := P + d
  let xIdx : Fin d → Fin N := fun i ↦ Fin.castAdd d ((Fin.castAdd d i).castSucc)
  let gIdx : Fin d → Fin N := fun i ↦ Fin.castAdd d ((Fin.natAdd d i).castSucc)
  let deltaIdx : Fin N := Fin.castAdd d (Fin.last (d + d))
  let uIdx : Fin d → Fin N := fun i ↦ Fin.natAdd P i
  let xPart : (Fin N → ℝ) → Fin d → ℝ := fun w i ↦ w (xIdx i)
  let gPart : (Fin N → ℝ) → Fin d → ℝ := fun w i ↦ w (gIdx i)
  let uPart : (Fin N → ℝ) → Fin d → ℝ := fun w i ↦ w (uIdx i)
  let UW : Set (Fin N → ℝ) := {w | uPart w ∈ W}
  have hUW : O.IsDefinable UW := (hW_def.preimage_coord uIdx).of_eq (by ext w; rfl)
  have hx_map : O.IsDefinableMap UW xPart :=
    ⟨hUW, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj hUW (xIdx i)⟩
  have hg_map : O.IsDefinableMap UW gPart :=
    ⟨hUW, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj hUW (gIdx i)⟩
  have hu_map : O.IsDefinableMap UW uPart :=
    ⟨hUW, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj hUW (uIdx i)⟩
  have hgrad_u : O.IsDefinableMap UW (fun w ↦ e (gradient f (e.symm (uPart w)))) :=
    hgrad.comp hu_map fun _ hw ↦ hw
  have hux_map : O.IsDefinableMap UW (fun w ↦ uPart w - xPart w) :=
    ⟨hUW, fun i ↦ (hu_map.2 i).sub (hx_map.2 i)⟩
  have hgg_map : O.IsDefinableMap UW (fun w ↦ e (gradient f (e.symm (uPart w))) - gPart w) :=
    ⟨hUW, fun i ↦ (hgrad_u.2 i).sub (hg_map.2 i)⟩
  have hdel_sq : O.IsDefinableFun UW (fun w ↦ w deltaIdx * w deltaIdx) :=
    (Real.OMinimalStructure.IsDefinableFun.proj hUW deltaIdx).mul
      (Real.OMinimalStructure.IsDefinableFun.proj hUW deltaIdx)
  have hlt1 : O.IsDefinable {w : Fin N → ℝ |
      uPart w ∈ W ∧ ⟪e.symm (uPart w - xPart w), e.symm (uPart w - xPart w)⟫_ℝ <
        w deltaIdx * w deltaIdx} :=
    (Real.OMinimalStructure.IsDefinable.lt_fun
      (isDefinableFun_inner_eucl e hux_map hux_map) hdel_sq).of_eq (by ext w; rfl)
  have hlt2 : O.IsDefinable {w : Fin N → ℝ |
      uPart w ∈ W ∧
      ⟪e.symm (e (gradient f (e.symm (uPart w))) - gPart w),
        e.symm (e (gradient f (e.symm (uPart w))) - gPart w)⟫_ℝ <
        w deltaIdx * w deltaIdx} :=
    (Real.OMinimalStructure.IsDefinable.lt_fun
      (isDefinableFun_inner_eucl e hgg_map hgg_map) hdel_sq).of_eq (by ext w; rfl)
  have hex_u := (hlt1.inter hlt2).exists_append
  have hall_d := (((Real.OMinimalStructure.IsDefinable.const_lt_coord O 0
    (Fin.last (d + d))).compl).union hex_u).forall_snoc
  refine hall_d.of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.snoc_last, imp_iff_not_or.symm,
    mem_inter_iff]
  refine forall₂_congr fun δ hδ ↦ ?_
  have hx_eq : ∀ u, xPart (Fin.append (Fin.snoc z δ) u) = fun i ↦ z (Fin.castAdd d i) :=
    fun u ↦ by ext i; simp [xPart, xIdx, Fin.append_left, Fin.snoc_castSucc]
  have hg_eq : ∀ u, gPart (Fin.append (Fin.snoc z δ) u) = fun i ↦ z (Fin.natAdd d i) :=
    fun u ↦ by ext i; simp [gPart, gIdx, Fin.append_left, Fin.snoc_castSucc]
  have hd_eq : ∀ u, Fin.append (Fin.snoc z δ) u deltaIdx = δ :=
    fun u ↦ by simp [deltaIdx, Fin.append_left, Fin.snoc_last]
  have hu_eq : ∀ u, uPart (Fin.append (Fin.snoc z δ) u) = u :=
    fun u ↦ by ext i; simp [uPart, uIdx, Fin.append_right]
  have hsq_lt : ∀ a : E, ⟪a, a⟫_ℝ < δ * δ ↔ ‖a‖ < δ := fun a ↦ by
    rw [real_inner_self_eq_norm_sq, ← sq]
    exact ⟨fun h ↦ by
      have h' := sq_lt_sq.mp h
      rwa [abs_of_nonneg (norm_nonneg a), abs_of_pos hδ] at h',
      fun h ↦ sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg a), abs_of_pos hδ])⟩
  constructor
  · rintro ⟨u, ⟨huW, h1⟩, ⟨_, h2⟩⟩
    rw [hu_eq] at huW
    rw [hu_eq, hx_eq, hd_eq, map_sub, hsq_lt] at h1
    rw [hu_eq, hg_eq, hd_eq, map_sub, e.symm_apply_apply, hsq_lt] at h2
    exact ⟨e.symm u, by simpa using huW, h1, h2⟩
  · rintro ⟨z', hz'W, h1, h2⟩
    refine ⟨e z', ?_, ?_⟩
    · refine ⟨by simpa [hu_eq] using hz'W, ?_⟩
      rw [hu_eq, hx_eq, hd_eq, map_sub, e.symm_apply_apply, hsq_lt]
      exact h1
    · refine ⟨by simpa [hu_eq] using hz'W, ?_⟩
      rw [hu_eq, hg_eq, hd_eq, map_sub, e.symm_apply_apply, e.symm_apply_apply, hsq_lt]
      exact h2

private lemma tendsto_of_norm_sub_lt_one_div {E : Type*} [NormedAddCommGroup E]
    {s : ℕ → E} {x : E} (hs : ∀ n : ℕ, ‖s n - x‖ < 1 / ((n : ℝ) + 1)) :
    Tendsto s atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro r hr
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine (hs n).trans_le ?_
  have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  exact ((one_div_le_one_div (by positivity) (by positivity)).mpr hle).trans hN.le

private lemma limitingGrad_subset_clarkeGradSubdiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {W : Set (Fin d → ℝ)} (hWo : IsOpen W) {f : E → ℝ}
    (hfl : LocallyLipschitz f) (hW_cd : ContDiffOn ℝ 1 (fun u ↦ f (e.symm u)) W) (x : E) :
    limitingGrad e W f x ⊆ VariationalAnalysis.clarkeGradSubdiff f x := by
  intro g hg
  have hex : ∀ n : ℕ, ∃ z : E,
      e z ∈ W ∧ ‖z - x‖ < 1 / ((n : ℝ) + 1) ∧ ‖gradient f z - g‖ < 1 / ((n : ℝ) + 1) :=
    fun n ↦ hg (1 / ((n : ℝ) + 1)) (by positivity)
  choose zSeq hzW hzx hzg using hex
  have hz_lim : Tendsto zSeq atTop (𝓝 x) := tendsto_of_norm_sub_lt_one_div hzx
  have hg_lim : Tendsto (fun n ↦ gradient f (zSeq n)) atTop (𝓝 g) :=
    tendsto_of_norm_sub_lt_one_div hzg
  have hmem : ∀ n : ℕ, gradient f (zSeq n) ∈ VariationalAnalysis.clarkeGradSubdiff f (zSeq n) := by
    intro n
    have hcd : ContDiffAt ℝ 1 f (zSeq n) := contDiffAt_of_e_mem e hWo hW_cd (hzW n)
    have heq : fderiv ℝ f (zSeq n) = innerSL ℝ (gradient f (zSeq n)) := by
      ext v
      rw [(hcd.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt.fderiv,
        InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    have hstrict : HasStrictFDerivAt f (innerSL ℝ (gradient f (zSeq n))) (zSeq n) :=
      (hcd.hasStrictFDerivAt_fderiv one_ne_zero).congr_fderiv heq
    rw [hstrict.clarkeGradSubdiff_eq_singleton]
    exact Set.mem_singleton _
  exact VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hfl x)
    hz_lim hg_lim (Eventually.of_forall hmem)

private lemma cell_dim_zero_const {O : Real.OMinimalStructure}
    {τ₀ : Real.OMinimalStructure.CellType 1} {B : Set (Fin 1 → ℝ)}
    (hB : O.IsSmoothCell 1 τ₀ B) (hdim : τ₀.dim = 0) :
    ∃ t₀ : ℝ, ∀ q ∈ B, q 0 = t₀ := by
  cases hB with
  | @graph _ _ _ f₀ _ _ =>
    refine ⟨f₀ Fin.elim0, fun q hq ↦ ?_⟩
    have hq2 : q (Fin.last 0) = f₀ (Fin.init q) := hq.2
    rwa [show Fin.init q = Fin.elim0 from Subsingleton.elim _ _] at hq2
  | bandOpen _ => simp at hdim
  | bandLower _ _ => simp at hdim
  | bandUpper _ _ => simp at hdim
  | bandBounded _ _ _ _ => simp at hdim

private lemma cell_dim_lt_two_dichotomy {O : Real.OMinimalStructure}
    {τ : Real.OMinimalStructure.CellType 2} {C : Set (Fin 2 → ℝ)}
    (hC : O.IsSmoothCell 1 τ C) (hdim : τ.dim < 2) :
    (∃ t₀ : ℝ, ∀ p ∈ C, p 0 = t₀) ∨
      ∀ t : ℝ, ({δ : ℝ | ![t, δ] ∈ C}).Subsingleton := by
  cases hC with
  | @graph _ _ B f _ _ =>
    right
    intro t δ₁ h₁ δ₂ h₂
    have h1eq : δ₁ = f (Fin.init ![t, δ₁]) := h₁.2
    have h2eq : δ₂ = f (Fin.init ![t, δ₂]) := h₂.2
    have hinit : Fin.init ![t, δ₁] = Fin.init ![t, δ₂] := by ext i; fin_cases i; rfl
    rw [h1eq, h2eq, hinit]
  | @bandOpen _ τ₀ B hB =>
    obtain ⟨t₀, ht₀⟩ := cell_dim_zero_const hB (by simp at hdim; omega)
    exact Or.inl ⟨t₀, fun p hp ↦ ht₀ (Fin.init p) hp⟩
  | @bandLower _ τ₀ B _ hB _ =>
    obtain ⟨t₀, ht₀⟩ := cell_dim_zero_const hB (by simp at hdim; omega)
    exact Or.inl ⟨t₀, fun p hp ↦ ht₀ (Fin.init p) hp.1⟩
  | @bandUpper _ τ₀ B _ hB _ =>
    obtain ⟨t₀, ht₀⟩ := cell_dim_zero_const hB (by simp at hdim; omega)
    exact Or.inl ⟨t₀, fun p hp ↦ ht₀ (Fin.init p) hp.1⟩
  | @bandBounded _ τ₀ B _ _ hB _ _ _ =>
    obtain ⟨t₀, ht₀⟩ := cell_dim_zero_const hB (by simp at hdim; omega)
    exact Or.inl ⟨t₀, fun p hp ↦ ht₀ (Fin.init p) hp.1⟩

private lemma exists_Ioo_subset_of_finite_cover {ι : Type*} (s : Finset ι)
    {F : ι → Set ℝ} (hF : ∀ i ∈ s, (F i).IsFiniteUnionOfPointsAndIntervals)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hcov : Set.Ioo 0 δ₁ ⊆ ⋃ i ∈ s, F i) :
    ∃ i ∈ s, ∃ δ₂ : ℝ, 0 < δ₂ ∧ Set.Ioo 0 δ₂ ⊆ F i := by
  classical
  let seq : ℕ → ℝ := fun n ↦ δ₁ / ((n : ℝ) + 2)
  have hseq_inj : Function.Injective seq := fun m n hmn ↦ by
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have heq := (div_eq_div_iff hm.ne' hn.ne').mp hmn
    exact Nat.cast_injective (by nlinarith : (m : ℝ) = n)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo 0 δ₁ := fun n ↦
    ⟨div_pos hδ₁ (by positivity),
      div_lt_self hδ₁ (by linarith [show (0 : ℝ) ≤ n from n.cast_nonneg])⟩
  have hcov_nat : (Set.univ : Set ℕ) ⊆ ⋃ i ∈ s, {n : ℕ | seq n ∈ F i} := fun n _ ↦ by
    simpa using hcov (hseq_mem n)
  obtain ⟨i, his, hi_inf⟩ : ∃ i ∈ s, ({n : ℕ | seq n ∈ F i}).Infinite := by
    by_contra hnone; push Not at hnone
    exact Set.infinite_univ ((s.finite_toSet.biUnion hnone).subset hcov_nat)
  rcases hF i his with ⟨P, ℐ, hP, hℐ, hI_open, hF_eq⟩
  have hP_fin : ({n : ℕ | seq n ∈ P}).Finite := hP.preimage hseq_inj.injOn
  have hI_cov : ({n : ℕ | seq n ∈ F i} \ {n : ℕ | seq n ∈ P}) ⊆
      ⋃ I ∈ hℐ.toFinset, {n : ℕ | seq n ∈ I} := fun n ⟨hnF, hnP⟩ ↦ by
    rw [hF_eq] at hnF
    rcases hnF with h | ⟨I, hI, hnI⟩
    · exact absurd h hnP
    · exact Set.mem_iUnion₂.mpr ⟨I, hℐ.mem_toFinset.mpr hI, hnI⟩
  obtain ⟨I, hI_fin, hI_inf⟩ : ∃ I ∈ hℐ.toFinset, ({n : ℕ | seq n ∈ I}).Infinite := by
    by_contra hnone; push Not at hnone
    exact (hi_inf.sdiff hP_fin) ((hℐ.toFinset.finite_toSet.biUnion hnone).subset hI_cov)
  have hI : I ∈ ℐ := hℐ.mem_toFinset.mp hI_fin
  have hsub_F : I ⊆ F i := by
    rw [hF_eq]; exact (Set.subset_sUnion_of_mem hI).trans Set.subset_union_right
  have ha_le : ∀ a : ℝ, ({n : ℕ | a < seq n}).Infinite → a ≤ 0 := fun a ha_inf ↦ by
    by_contra ha_pos; push Not at ha_pos
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos ha_pos hδ₁)
    have hfin : ({n : ℕ | a < seq n}).Finite := (Set.finite_lt_nat N).subset fun n hn ↦ by
      by_contra hge; simp only [Set.mem_ofPred_eq, not_lt] at hge
      have h1 : seq n ≤ δ₁ / ((N : ℝ) + 1) := by
        refine div_le_div_of_nonneg_left hδ₁.le (by positivity) ?_
        have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hge; linarith
      have h2 : δ₁ / ((N : ℝ) + 1) < a := by
        have hmul := mul_lt_mul_of_pos_left hN hδ₁
        rwa [mul_one_div, mul_div_cancel₀ a hδ₁.ne'] at hmul
      linarith [show a < seq n from hn]
    exact ha_inf hfin
  rcases hI_open I hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact absurd hI_inf (by simp)
  · exact ⟨i, his, 1, one_pos, (Set.subset_univ _).trans hsub_F⟩
  · obtain ⟨n, hn⟩ := hI_inf.nonempty
    have hn' : seq n < b := hn
    exact ⟨i, his, b, (hseq_mem n).1.trans hn', Set.Subset.trans (fun _ hx ↦ hx.2) hsub_F⟩
  · have ha : a ≤ 0 := ha_le a hI_inf
    exact ⟨i, his, 1, one_pos, Set.Subset.trans (fun _ hx ↦ ha.trans_lt hx.1) hsub_F⟩
  · have hsub_a : {n : ℕ | seq n ∈ Set.Ioo a b} ⊆ {n : ℕ | a < seq n} :=
      fun n (hn : seq n ∈ Set.Ioo a b) ↦ hn.1
    have ha : a ≤ 0 := ha_le a (hI_inf.mono hsub_a)
    obtain ⟨n, hn⟩ := hI_inf.nonempty
    have hn' : seq n ∈ Set.Ioo a b := hn
    exact ⟨i, his, b, (hseq_mem n).1.trans hn'.2,
      Set.Subset.trans (fun x (hx : x ∈ Set.Ioo 0 b) ↦ Set.mem_Ioo.mpr ⟨ha.trans_lt hx.1, hx.2⟩)
        hsub_F⟩

private lemma isDefinable_delta_strip_from_cell {O : Real.OMinimalStructure}
    {C : Set (Fin 2 → ℝ)} (hCdef : O.IsDefinable C) :
    O.IsDefinable {w : Fin 2 → ℝ | 0 < w 1 ∧ ∀ δ : ℝ, 0 < δ → δ < w 1 → ![w 0, δ] ∈ C} := by
  have hmap : O.IsDefinable {z : Fin 3 → ℝ | ![z 0, z 2] ∈ C} :=
    (hCdef.preimage_coord ![0, 2]).of_eq (by
      ext z
      simp only [Set.mem_ofPred_eq]
      have hz : z ∘ ![0, 2] = ![z 0, z 2] := by ext k; fin_cases k <;> rfl
      change z ∘ ![0, 2] ∈ C ↔ _; rw [hz])
  have himp : O.IsDefinable {z : Fin 3 → ℝ | 0 < z 2 → z 2 < z 1 → ![z 0, z 2] ∈ C} := by
    have h0 := Real.OMinimalStructure.IsDefinable.const_lt_coord O 0 (2 : Fin 3)
    have h1 := Real.OMinimalStructure.IsDefinable.lt_coord O (2 : Fin 3) (1 : Fin 3)
    exact (h0.compl.union (h1.compl.union hmap)).of_eq (by
      ext z; simp [imp_iff_not_or])
  have hall := himp.forall_snoc
  have hpos := Real.OMinimalStructure.IsDefinable.const_lt_coord O 0 (1 : Fin 2)
  refine (hpos.inter hall).of_eq (Set.ext fun w ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ forall_congr' fun δ ↦ ?_
  have h0 : (Fin.snoc w δ : Fin 3 → ℝ) 0 = w 0 := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]
  have h1 : (Fin.snoc w δ : Fin 3 → ℝ) 1 = w 1 := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]
  have h2 : (Fin.snoc w δ : Fin 3 → ℝ) 2 = δ := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  rw [h0, h1, h2]

private lemma exists_rect_subset_cell {O : Real.OMinimalStructure}
    {a b : ℝ} (hab : a < b) {𝒟 : Finset (Set (Fin 2 → ℝ))}
    (h𝒟 : O.IsSmoothCellPartition 1 𝒟)
    (hcompat : ∀ C ∈ 𝒟,
      C ⊆ {p : Fin 2 → ℝ | a < p 0 ∧ p 0 < b ∧ 0 < p 1 ∧ p 1 < 1} ∨
      Disjoint C {p : Fin 2 → ℝ | a < p 0 ∧ p 0 < b ∧ 0 < p 1 ∧ p 1 < 1}) :
    ∃ (C : Set (Fin 2 → ℝ)) (τ : Real.OMinimalStructure.CellType 2),
      C ∈ 𝒟 ∧ O.IsSmoothCell 1 τ C ∧ τ.dim = 2 ∧
      ∃ t₁ t₂ δ_star : ℝ, a < t₁ ∧ t₁ < t₂ ∧ t₂ < b ∧ 0 < δ_star ∧
        ∀ t ∈ Set.Icc t₁ t₂, ∀ δ ∈ Set.Ioo 0 δ_star, ![t, δ] ∈ C := by
  classical
  let U_strip : Set (Fin 2 → ℝ) := {p | a < p 0 ∧ p 0 < b ∧ 0 < p 1 ∧ p 1 < 1}
  let 𝒟₂ : Finset (Set (Fin 2 → ℝ)) :=
    𝒟.filter fun C ↦ C ⊆ U_strip ∧ ∃ τ : Real.OMinimalStructure.CellType 2,
      O.IsSmoothCell 1 τ C ∧ τ.dim = 2
  let F_bad : Set ℝ := ⋃ C ∈ 𝒟, {t : ℝ | ∀ p ∈ C, p 0 = t}
  have hF_bad : F_bad.Finite := by
    refine 𝒟.finite_toSet.biUnion fun C hC ↦ ?_
    obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC
    obtain ⟨p₀, hp₀⟩ := hCcell.nonempty
    exact Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ (ht₁ p₀ hp₀).symm.trans (ht₂ p₀ hp₀)
  let A_C : Set (Fin 2 → ℝ) → Set (Fin 1 → ℝ) := fun C ↦
    {u | a < u 0 ∧ u 0 < b ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ![u 0, δ] ∈ C}
  have hAC_def : ∀ C ∈ 𝒟₂, O.IsDefinable (A_C C) := fun C hC ↦ by
    obtain ⟨τ, hCcell⟩ := h𝒟.1 C (Finset.mem_filter.mp hC).1
    have hex := (isDefinable_delta_strip_from_cell hCcell.isDefinable).exists_snoc
    have hab_def := (Real.OMinimalStructure.IsDefinable.const_lt_coord O a (0 : Fin 1)).inter
      (Real.OMinimalStructure.IsDefinable.coord_lt_const O (0 : Fin 1) b)
    refine (hab_def.inter hex).of_eq (Set.ext fun u ↦ ?_)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A_C, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun δ₀ ↦ ?_
    have h0 : (Fin.snoc u δ₀ : Fin 2 → ℝ) 0 = u 0 := by
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc]
    have h1 : (Fin.snoc u δ₀ : Fin 2 → ℝ) 1 = δ₀ := by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
    rw [h0, h1]
  have hcov_t : ∀ t ∈ Set.Ioo a b \ F_bad, ∃ C ∈ 𝒟₂, ![t] ∈ A_C C := by
    intro t ⟨ht_Ioo, ht_not⟩
    let S_pts : Set ℝ := ⋃ C ∈ 𝒟 \ 𝒟₂, {δ : ℝ | δ ∈ Set.Ioo 0 1 ∧ ![t, δ] ∈ C}
    have hS_pts : S_pts.Finite := by
      refine (𝒟 \ 𝒟₂).finite_toSet.biUnion fun C hC ↦ ?_
      have hCD : C ∈ 𝒟 := (Finset.mem_sdiff.mp hC).1
      have hC_not : C ∉ 𝒟₂ := (Finset.mem_sdiff.mp hC).2
      rcases hcompat C hCD with hCU | hdisj
      · obtain ⟨τ, hCcell⟩ := h𝒟.1 C hCD
        have hdim : τ.dim < 2 := lt_of_le_of_ne τ.dim_le fun heq ↦
          hC_not (Finset.mem_filter.mpr ⟨hCD, hCU, τ, hCcell, heq⟩)
        rcases cell_dim_lt_two_dichotomy hCcell hdim with ⟨t₀, ht₀⟩ | hsub
        · have hemp : {δ : ℝ | δ ∈ Set.Ioo 0 1 ∧ ![t, δ] ∈ C} = ∅ := by
            ext δ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro _ hmem
            exact ht_not (Set.mem_iUnion₂.mpr
              ⟨C, hCD, fun p hp ↦ (ht₀ p hp).trans (ht₀ ![t, δ] hmem).symm⟩)
          rw [hemp]; exact Set.finite_empty
        · exact (hsub t).finite.subset fun _ h ↦ h.2
      · have hemp : {δ : ℝ | δ ∈ Set.Ioo 0 1 ∧ ![t, δ] ∈ C} = ∅ := by
          ext δ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hδ hmem
          exact Set.disjoint_left.mp hdisj hmem ⟨ht_Ioo.1, ht_Ioo.2, hδ.1, hδ.2⟩
        rw [hemp]; exact Set.finite_empty
    obtain ⟨δ₁, hδ₁, hδ₁_le, hδ₁_avoid⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧
        ∀ δ ∈ Set.Ioo 0 δ₁, δ ∉ S_pts := by
      by_cases hne : S_pts.Nonempty
      · let F_fin := hS_pts.toFinset
        have hF_ne : F_fin.Nonempty :=
          let ⟨x, hx⟩ := hne; ⟨x, hS_pts.mem_toFinset.mpr hx⟩
        let m := F_fin.min' hF_ne
        have hm_mem : m ∈ S_pts := hS_pts.mem_toFinset.mp (Finset.min'_mem F_fin hF_ne)
        obtain ⟨_, _, hm_Ioo, _⟩ := Set.mem_iUnion₂.mp hm_mem
        refine ⟨m, hm_Ioo.1, hm_Ioo.2.le, fun δ hδ hδS ↦ ?_⟩
        have hle := Finset.min'_le F_fin δ (hS_pts.mem_toFinset.mpr hδS)
        linarith [hδ.2]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, one_pos, le_rfl, fun δ _ hδS ↦ by rw [hne] at hδS; exact hδS⟩
    have hcov_δ : Set.Ioo 0 δ₁ ⊆ ⋃ C ∈ 𝒟₂, {δ : ℝ | ![t, δ] ∈ C} := by
      intro δ hδ
      have hδ01 : δ ∈ Set.Ioo 0 1 := ⟨hδ.1, hδ.2.trans_le hδ₁_le⟩
      have hu : ![t, δ] ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2 ▸ Set.mem_univ _
      obtain ⟨C, hCD, hC_mem⟩ := Set.mem_iUnion₂.mp hu
      by_cases hC2 : C ∈ 𝒟₂
      · exact Set.mem_iUnion₂.mpr ⟨C, hC2, hC_mem⟩
      · exact False.elim (hδ₁_avoid δ hδ (Set.mem_iUnion₂.mpr
          ⟨C, Finset.mem_sdiff.mpr ⟨hCD, hC2⟩, hδ01, hC_mem⟩))
    have hF_fin : ∀ C ∈ 𝒟₂, ({δ : ℝ | ![t, δ] ∈ C}).IsFiniteUnionOfPointsAndIntervals := by
      intro C hC
      obtain ⟨τ, hCcell⟩ := h𝒟.1 C (Finset.mem_filter.mp hC).1
      have hfib :=
        Real.OMinimalStructure.IsDefinable.fiber_left (p := 1) (n := 1) hCcell.isDefinable ![t]
      convert hfib.isFiniteUnionOfPointsAndIntervals_fin_one using 1
      ext δ
      have happ : Fin.append ![t] ![δ] = ![t, δ] := by ext k; fin_cases k <;> rfl
      simp [happ]
    obtain ⟨C, hC2, δ₀, hδ₀, hsub⟩ := exists_Ioo_subset_of_finite_cover 𝒟₂ hF_fin hδ₁ hcov_δ
    exact ⟨C, hC2, ht_Ioo.1, ht_Ioo.2, δ₀, hδ₀, fun δ h1 h2 ↦ hsub ⟨h1, h2⟩⟩
  have hinf_cov : ∃ C ∈ 𝒟₂, ({t : ℝ | ![t] ∈ A_C C}).Infinite := by
    by_contra hnone; push Not at hnone
    have hsub_fin : (Set.Ioo a b \ F_bad) ⊆ ⋃ C ∈ 𝒟₂, {t : ℝ | ![t] ∈ A_C C} :=
      fun t ht ↦ let ⟨C, hC2, hmem⟩ := hcov_t t ht; Set.mem_iUnion₂.mpr ⟨C, hC2, hmem⟩
    exact ((Set.Ioo_infinite hab).sdiff hF_bad)
      ((𝒟₂.finite_toSet.biUnion hnone).subset hsub_fin)
  obtain ⟨C, hC2, hC_inf⟩ := hinf_cov
  have hC_fupi : ({t : ℝ | ![t] ∈ A_C C}).IsFiniteUnionOfPointsAndIntervals :=
    (hAC_def C hC2).isFiniteUnionOfPointsAndIntervals_fin_one
  obtain ⟨a₁, b₁, ha₁b₁, hIoo_sub⟩ := hC_fupi.infinite_iff_exists_Ioo_subset.mp hC_inf
  obtain ⟨hCD, _, τ, hCcell, hdim⟩ := Finset.mem_filter.mp hC2
  let S_sk : Set (Fin 2 → ℝ) := {w |
    (a₁ < w 0 ∧ w 0 < b₁) → (0 < w 1 ∧ ∀ δ : ℝ, 0 < δ → δ < w 1 → ![w 0, δ] ∈ C)}
  have hS_sk_def : O.IsDefinable S_sk := by
    have hstrip := isDefinable_delta_strip_from_cell hCcell.isDefinable
    have hcond := (Real.OMinimalStructure.IsDefinable.const_lt_coord O a₁ (0 : Fin 2)).inter
      (Real.OMinimalStructure.IsDefinable.coord_lt_const O (0 : Fin 2) b₁)
    exact (hcond.compl.union hstrip).of_eq (by ext w; simp [S_sk, imp_iff_not_or])
  obtain ⟨δ_fun, hδ_fun_def, hδ_sel⟩ := Real.OMinimalStructure.exists_definableFun_skolem hS_sk_def
  have hδ_fun1 : O.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ δ_fun ![x 0]) :=
    hδ_fun_def.congr fun x _ ↦ by congr 1; ext i; fin_cases i; rfl
  let S_nd : Set ℝ := {t : ℝ | ¬ ContinuousAt (fun s : ℝ ↦ δ_fun ![s]) t}
  have hS_nd_fin : S_nd.Finite :=
    (Real.OMinimalStructure.finite_not_continuousAt_of_isDefinableFun isOpen_univ
      hδ_fun1).subset fun t ht ↦ ⟨Set.mem_univ _, ht⟩
  have hIoo_fupi : (Set.Ioo a₁ b₁ \ S_nd).IsFiniteUnionOfPointsAndIntervals :=
    (Set.IsFiniteUnionOfPointsAndIntervals.Ioo a₁ b₁).sdiff
      (Set.IsFiniteUnionOfPointsAndIntervals.of_finite hS_nd_fin)
  obtain ⟨a₂, b₂, ha₂b₂, hsub₂⟩ :=
    hIoo_fupi.infinite_iff_exists_Ioo_subset.mp ((Set.Ioo_infinite ha₁b₁).sdiff hS_nd_fin)
  let t₁ : ℝ := (2 * a₂ + b₂) / 3
  let t₂ : ℝ := (a₂ + 2 * b₂) / 3
  have ht₁₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
  have hIcc_sub : Set.Icc t₁ t₂ ⊆ Set.Ioo a₂ b₂ := fun s hs ↦
    ⟨by dsimp [t₁] at hs; linarith [hs.1], by dsimp [t₂] at hs; linarith [hs.2]⟩
  have hcont_δ : ContinuousOn (fun s : ℝ ↦ δ_fun ![s]) (Set.Icc t₁ t₂) := fun s hs ↦ by
    have hnot : s ∉ S_nd := (hsub₂ (hIcc_sub hs)).2
    simp only [S_nd, Set.mem_ofPred_eq, not_not] at hnot
    exact hnot.continuousWithinAt
  obtain ⟨t_min, ht_min, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t₁, left_mem_Icc.mpr ht₁₂.le⟩ hcont_δ
  have hδ_prop : ∀ t ∈ Set.Ioo a₁ b₁,
      0 < δ_fun ![t] ∧ ∀ δ : ℝ, 0 < δ → δ < δ_fun ![t] → ![t, δ] ∈ C := by
    intro t ht
    obtain ⟨_, _, δ₀, hδ₀, hmem⟩ := hIoo_sub ht
    exact hδ_sel ![t] ⟨δ₀, fun _ ↦ ⟨hδ₀, hmem⟩⟩ ht
  refine ⟨C, τ, hCD, hCcell, hdim, t₁, t₂, δ_fun ![t_min],
    (hIoo_sub (hsub₂ (hIcc_sub (left_mem_Icc.mpr ht₁₂.le))).1).1, ht₁₂,
    (hIoo_sub (hsub₂ (hIcc_sub (right_mem_Icc.mpr ht₁₂.le))).1).2.1,
    (hδ_prop t_min (hsub₂ (hIcc_sub ht_min)).1).1, fun t ht δ hδ ↦ ?_⟩
  exact (hδ_prop t (hsub₂ (hIcc_sub ht)).1).2 δ hδ.1 (hδ.2.trans_le (hmin ht))

private lemma definable_curve_selection_chainRule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {O : Real.OMinimalStructure} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {W : Set (Fin d → ℝ)}
    (hWo : IsOpen W) (hW_def : O.IsDefinable W) {f : E → ℝ} (hfl : LocallyLipschitz f)
    (hf_def : IsDefinableFunIn O e f) (hW_cd : ContDiffOn ℝ 1 (fun u ↦ f (e.symm u)) W)
    {γ : ℝ → E} (hγ_cd : ContDiff ℝ 1 γ)
    (hγ_def : IsDefinableMapIn O (euclToFin 1) e
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ γ (z.ofLp 0)))
    {g : ℝ → E} (hg_def : IsDefinableMapIn O (euclToFin 1) e
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z.ofLp 0)))
    (hg_mem : ∀ t : ℝ, g t ∈ limitingGrad e W f (γ t)) :
    ∀ᵐ t : ℝ ∂volume, HasDerivAt (f ∘ γ) ⟪deriv γ t, g t⟫_ℝ t := by
  have hgrad_def := isDefinableMap_gradient_on_open e hWo hW_def hf_def hW_cd
  rw [isDefinableFunIn_iff] at hf_def
  rw [isDefinableMapIn_iff] at hγ_def hg_def
  have hγ_fin : O.IsDefinableMap Set.univ (fun u : Fin 1 → ℝ ↦ e (γ (u 0))) :=
    ⟨hγ_def.1, fun j ↦ (hγ_def.2 j).congr fun u _ ↦ by simp⟩
  have hg_fin : O.IsDefinableMap Set.univ (fun u : Fin 1 → ℝ ↦ e (g (u 0))) :=
    ⟨hg_def.1, fun j ↦ (hg_def.2 j).congr fun u _ ↦ by simp⟩
  have hfg_fin : O.IsDefinableFun Set.univ (fun u : Fin 1 → ℝ ↦ (f ∘ γ) (u 0)) :=
    (hf_def.comp_map hγ_fin (Set.mapsTo_univ _ _)).congr fun u _ ↦ by simp
  have hS_fg : {t : ℝ | ¬ ContDiffAt ℝ 1 (f ∘ γ) t}.Finite :=
    (Real.OMinimalStructure.finite_not_contDiffAt_one_of_isDefinableFun isOpen_univ
      hfg_fin).subset fun t ht ↦ ⟨Set.mem_univ _, ht⟩
  have hS_g : {t : ℝ | ¬ ContinuousAt g t}.Finite := by
    refine (Set.finite_iUnion fun j ↦
      Real.OMinimalStructure.finite_not_continuousAt_of_isDefinableFun
        (f := fun s ↦ e (g s) j) isOpen_univ (hg_fin.2 j)).subset fun t ht ↦ ?_
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, true_and, not_exists,
      not_not] at hnot
    exact ht (by simpa only [Function.comp_def, e.symm_apply_apply] using
      e.symm.continuous.continuousAt.comp (continuousAt_pi.mpr hnot))
  let B_bad : Set ℝ := {t : ℝ | ¬ ContDiffAt ℝ 1 (f ∘ γ) t} ∪ {t : ℝ | ¬ ContinuousAt g t}
  have hB_fin : B_bad.Finite := hS_fg.union hS_g
  have hB_null : volume B_bad = 0 := hB_fin.measure_zero volume
  by_cases hdiff_ex : ∃ t₀ ∉ B_bad, deriv (f ∘ γ) t₀ ≠ ⟪deriv γ t₀, g t₀⟫_ℝ
  · exfalso
    obtain ⟨t₀, ht₀_good, ht₀_ne⟩ := hdiff_ex
    have hU_good_open : IsOpen B_badᶜ := hB_fin.isClosed.isOpen_compl
    have hdγ_cont : Continuous (deriv γ) := by
      rw [show deriv γ = fun s ↦ fderiv ℝ γ s 1 from funext fun s ↦ fderiv_apply_one_eq_deriv.symm]
      exact (hγ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    let Δ : ℝ → ℝ := fun t ↦ deriv (f ∘ γ) t - ⟪deriv γ t, g t⟫_ℝ
    have hΔ_cont : ContinuousAt Δ t₀ := by
      have hfg_cd : ContDiffAt ℝ 1 (f ∘ γ) t₀ := by_contra fun hnot ↦ ht₀_good (Or.inl hnot)
      have hg_ca : ContinuousAt g t₀ := by_contra fun hnot ↦ ht₀_good (Or.inr hnot)
      have hderiv_fg : ContinuousAt (deriv (f ∘ γ)) t₀ := by
        rw [show deriv (f ∘ γ) = fun s ↦ fderiv ℝ (f ∘ γ) s 1 from
          funext fun s ↦ fderiv_apply_one_eq_deriv.symm]
        exact (hfg_cd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
      exact hderiv_fg.sub (hdγ_cont.continuousAt.inner hg_ca)
    have hΔ₀_ne : Δ t₀ ≠ 0 := sub_ne_zero.mpr ht₀_ne
    let η : ℝ := |Δ t₀| / 2
    have hη : 0 < η := half_pos (abs_pos.mpr hΔ₀_ne)
    obtain ⟨K_f, U_lip, hU_lip, hK_f⟩ := hfl (γ t₀)
    obtain ⟨r_lip, hr_lip, hball_lip⟩ := Metric.mem_nhds_iff.mp hU_lip
    obtain ⟨r₀, hr₀, hball_Δ⟩ := Metric.continuousAt_iff.mp hΔ_cont η hη
    obtain ⟨r₁, hr₁, hball_U⟩ := Metric.isOpen_iff.mp hU_good_open t₀ ht₀_good
    obtain ⟨r₂, hr₂, hball_γ⟩ :=
      Metric.continuousAt_iff.mp hγ_cd.continuous.continuousAt (r_lip / 2) (half_pos hr_lip)
    let r := min r₀ (min r₁ r₂)
    have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
    let a : ℝ := t₀ - r
    let b : ℝ := t₀ + r
    have hab : a < b := by dsimp [a, b]; linarith
    have hIoo_ball : ∀ s ∈ Set.Ioo a b, dist s t₀ < r := fun s hs ↦ by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by dsimp [a] at hs; linarith [hs.1], by dsimp [b] at hs; linarith [hs.2]⟩
    have hIoo_U : Set.Ioo a b ⊆ B_badᶜ := fun s hs ↦
      hball_U ((hIoo_ball s hs).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hγ_ball : ∀ s ∈ Set.Ioo a b, dist (γ s) (γ t₀) < r_lip / 2 := fun s hs ↦
      hball_γ ((hIoo_ball s hs).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hΔ_sign : (∀ s ∈ Set.Ioo a b, η ≤ Δ s) ∨ (∀ s ∈ Set.Ioo a b, Δ s ≤ -η) := by
      have hbd : ∀ s ∈ Set.Ioo a b, |Δ s - Δ t₀| < η := fun s hs ↦ by
        simpa [Real.dist_eq] using hball_Δ ((hIoo_ball s hs).trans_le (min_le_left _ _))
      rcases lt_or_gt_of_ne hΔ₀_ne with hneg | hpos
      · refine Or.inr fun s hs ↦ ?_
        have := (abs_lt.mp (hbd s hs)).2
        dsimp [η] at *; rw [abs_of_neg hneg] at *; linarith
      · refine Or.inl fun s hs ↦ ?_
        have := (abs_lt.mp (hbd s hs)).1
        dsimp [η] at *; rw [abs_of_pos hpos] at *; linarith
    let P := 2 + d
    let tIdx : Fin P := ⟨0, by omega⟩
    let dIdx : Fin P := ⟨1, by omega⟩
    let uPart : (Fin P → ℝ) → Fin d → ℝ := fun w i ↦ w ⟨2 + i.1, by omega⟩
    let UW : Set (Fin P → ℝ) := {w | uPart w ∈ W}
    have hUW : O.IsDefinable UW :=
      (hW_def.preimage_coord (fun i : Fin d ↦ (⟨2 + i.1, by omega⟩ : Fin P))).of_eq
        (by ext w; rfl)
    have hu_map : O.IsDefinableMap UW uPart :=
      ⟨hUW, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj hUW ⟨2 + i.1, by omega⟩⟩
    have hgrad_u : O.IsDefinableMap UW (fun w ↦ e (gradient f (e.symm (uPart w)))) :=
      hgrad_def.comp hu_map fun _ hw ↦ hw
    have ht_map : O.IsDefinableMap UW (fun w : Fin P → ℝ ↦ ![w tIdx]) :=
      ⟨hUW, fun i ↦ (Real.OMinimalStructure.IsDefinableFun.proj hUW tIdx).congr fun w _ ↦ by
        fin_cases i; rfl⟩
    have hγ_pull : O.IsDefinableMap UW (fun w ↦ e (γ (w tIdx))) :=
      hγ_fin.comp ht_map (Set.mapsTo_univ _ _)
    have hg_pull : O.IsDefinableMap UW (fun w ↦ e (g (w tIdx))) :=
      hg_fin.comp ht_map (Set.mapsTo_univ _ _)
    have hdiff1 : O.IsDefinableMap UW (fun w ↦ uPart w - e (γ (w tIdx))) :=
      ⟨hUW, fun i ↦ (hu_map.2 i).sub (hγ_pull.2 i)⟩
    have hdiff2 :
        O.IsDefinableMap UW (fun w ↦ e (gradient f (e.symm (uPart w))) - e (g (w tIdx))) :=
      ⟨hUW, fun i ↦ (hgrad_u.2 i).sub (hg_pull.2 i)⟩
    have hdel_sq : O.IsDefinableFun UW (fun w ↦ w dIdx * w dIdx) :=
      (Real.OMinimalStructure.IsDefinableFun.proj hUW dIdx).mul
        (Real.OMinimalStructure.IsDefinableFun.proj hUW dIdx)
    have hsqDef (m : (Fin P → ℝ) → Fin d → ℝ) (hm : O.IsDefinableMap UW m) :
        O.IsDefinable {w : Fin P → ℝ | uPart w ∈ W ∧
          ⟪e.symm (m w), e.symm (m w)⟫_ℝ < w dIdx * w dIdx} :=
      (Real.OMinimalStructure.IsDefinable.lt_fun
        (isDefinableFun_inner_eucl e hm hm) hdel_sq).of_eq (by ext w; rfl)
    let R_sk : Set (Fin P → ℝ) :=
      {w | 0 < w dIdx → (uPart w ∈ W ∧
        ⟪e.symm (uPart w - e (γ (w tIdx))), e.symm (uPart w - e (γ (w tIdx)))⟫_ℝ <
          w dIdx * w dIdx ∧
        ⟪e.symm (e (gradient f (e.symm (uPart w))) - e (g (w tIdx))),
          e.symm (e (gradient f (e.symm (uPart w))) - e (g (w tIdx)))⟫_ℝ <
          w dIdx * w dIdx)}
    have hR_sk : O.IsDefinable R_sk := by
      have hpos := Real.OMinimalStructure.IsDefinable.const_lt_coord O 0 dIdx
      exact (hpos.compl.union ((hsqDef _ hdiff1).inter (hsqDef _ hdiff2))).of_eq (by
        ext w; simp only [R_sk, mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq,
          imp_iff_not_or.symm]; tauto)
    obtain ⟨Z_coord, hZ_def, hZ_sel⟩ := Real.OMinimalStructure.exists_definableMap_skolem hR_sk
    let Z : ℝ → ℝ → E := fun t δ ↦ e.symm (Z_coord ![t, δ])
    have happ_u : ∀ (t δ : ℝ) (u : Fin d → ℝ),
        uPart (Fin.append ![t, δ] u) = u ∧
        Fin.append ![t, δ] u tIdx = t ∧ Fin.append ![t, δ] u dIdx = δ := fun t δ u ↦ by
      refine ⟨?_, ?_, ?_⟩
      · ext i; dsimp only [uPart]
        rw [show (⟨2 + i.1, by omega⟩ : Fin P) = Fin.natAdd 2 i from Fin.ext rfl,
          Fin.append_right]
      · rw [show tIdx = Fin.castAdd d (0 : Fin 2) from Fin.ext rfl, Fin.append_left]; rfl
      · rw [show dIdx = Fin.castAdd d (1 : Fin 2) from Fin.ext rfl, Fin.append_left]; rfl
    have hZ_spec : ∀ t δ : ℝ, 0 < δ →
        Z_coord ![t, δ] ∈ W ∧ ‖Z t δ - γ t‖ < δ ∧ ‖gradient f (Z t δ) - g t‖ < δ := by
      intro t δ hδ
      have hsq_lt : ∀ x : E, ‖x‖ < δ → ⟪x, x⟫_ℝ < δ * δ := fun x hx ↦ by
        rw [real_inner_self_eq_norm_sq, ← sq]
        exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg x), abs_of_pos hδ])
      have hex_u : ∃ u : Fin d → ℝ, Fin.append ![t, δ] u ∈ R_sk := by
        obtain ⟨z, hzW, hz1, hz2⟩ := hg_mem t δ hδ
        refine ⟨e z, fun _ ↦ ?_⟩
        obtain ⟨huc, ht_eq, hd_eq⟩ := happ_u t δ (e z)
        rw [huc, ht_eq, hd_eq]
        exact ⟨by simpa using hzW,
          by simpa [map_sub, e.symm_apply_apply] using hsq_lt _ hz1,
          by simpa [map_sub, e.symm_apply_apply] using hsq_lt _ hz2⟩
      obtain ⟨huc, ht_eq, hd_eq⟩ := happ_u t δ (Z_coord ![t, δ])
      have hspec := hZ_sel ![t, δ] hex_u (by rwa [hd_eq])
      rw [huc, ht_eq, hd_eq] at hspec
      have hsq_rt : ∀ x : E, ⟪x, x⟫_ℝ < δ * δ → ‖x‖ < δ := fun x hx ↦ by
        rw [real_inner_self_eq_norm_sq, ← sq] at hx
        have h' := sq_lt_sq.mp hx
        rwa [abs_of_nonneg (norm_nonneg x), abs_of_pos hδ] at h'
      exact ⟨hspec.1,
        hsq_rt _ (by simpa [Z, map_sub, e.apply_symm_apply] using hspec.2.1),
        hsq_rt _ (by simpa [Z, map_sub, e.apply_symm_apply] using hspec.2.2)⟩
    have hZ_in_lip : ∀ t ∈ Set.Ioo a b, ∀ δ ∈ Set.Ioo 0 (r_lip / 2),
        Z t δ ∈ Metric.ball (γ t₀) r_lip := fun t ht δ hδ ↦ by
      rw [Metric.mem_ball]
      calc dist (Z t δ) (γ t₀) ≤ dist (Z t δ) (γ t) + dist (γ t) (γ t₀) :=
            dist_triangle _ _ _
        _ < δ + r_lip / 2 := by
            rw [dist_eq_norm]
            exact add_lt_add (hZ_spec t δ hδ.1).2.1 (hγ_ball t ht)
        _ < r_lip := by linarith [hδ.2]
    have hgrad_Z_bd : ∀ t ∈ Set.Ioo a b, ∀ δ ∈ Set.Ioo 0 (r_lip / 2),
        ‖gradient f (Z t δ)‖ ≤ K_f := fun t ht δ hδ ↦ by
      have hnhds : U_lip ∈ 𝓝 (Z t δ) :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds (hZ_in_lip t ht δ hδ)) hball_lip
      have hf_cd : ContDiffAt ℝ 1 f (Z t δ) :=
        contDiffAt_of_e_mem e hWo hW_cd (e.apply_symm_apply _ ▸ (hZ_spec t δ hδ.1).1)
      exact norm_gradient_le_of_lipschitzOn hnhds hK_f (hf_cd.differentiableAt one_ne_zero)
    let η' : ℝ := η / (4 * ((K_f : ℝ) + 1) * (‖e.symm.toContinuousLinearMap‖ + 1))
    have hη' : 0 < η' := by positivity
    let U_strip : Set (Fin 2 → ℝ) := {p | a < p 0 ∧ p 0 < b ∧ 0 < p 1 ∧ p 1 < 1}
    have hU_strip : O.IsDefinable U_strip :=
      ((Real.OMinimalStructure.IsDefinable.const_lt_coord O a 0).inter
        (Real.OMinimalStructure.IsDefinable.coord_lt_const O 0 b)).inter
        ((Real.OMinimalStructure.IsDefinable.const_lt_coord O 0 1).inter
          (Real.OMinimalStructure.IsDefinable.coord_lt_const O 1 1)) |>.of_eq (by
        ext p; simp [U_strip, and_assoc])
    let h_diff : Fin d → (Fin 2 → ℝ) → ℝ := fun i p ↦ Z_coord p i - e (γ (p 0)) i
    have hh_def : ∀ i : Fin d, O.IsDefinableFun Set.univ (h_diff i) := fun i ↦ by
      have hU2 := Real.OMinimalStructure.IsDefinable.univ O 2
      have hmap : O.IsDefinableMap Set.univ (fun p : Fin 2 → ℝ ↦ ![p 0]) :=
        ⟨hU2, fun j ↦ (Real.OMinimalStructure.IsDefinableFun.proj hU2 0).congr fun p _ ↦ by
          fin_cases j; rfl⟩
      exact (hZ_def.2 i).sub ((hγ_fin.2 i).comp_map hmap (Set.mapsTo_univ _ _))
    let G_der : Fin d → Set (Fin 3 → ℝ) := fun i ↦ {z | Fin.init z ∈ Set.univ ∧
      HasDerivAt (fun s : ℝ ↦ h_diff i (Function.update (Fin.init z) 0 s)) (z (Fin.last 2))
        (Fin.init z 0)}
    have hG_der : ∀ i : Fin d, O.IsDefinable (G_der i) := fun i ↦
      Real.OMinimalStructure.IsDefinable.hasPartialDerivAt_graph isOpen_univ (hh_def i) 0
    let B_sign : ℝ → Fin d → Set (Fin 2 → ℝ) := fun sgn i ↦
      {p | ∃ v : ℝ, Fin.snoc p v ∈ G_der i ∧ η' ≤ sgn * v}
    have hB_sign : ∀ (sgn : ℝ) (i : Fin d), O.IsDefinable (B_sign sgn i) := fun sgn i ↦ by
      have hU3 := Real.OMinimalStructure.IsDefinable.univ O 3
      have hsgn : O.IsDefinable {z : Fin 3 → ℝ | η' ≤ sgn * z (Fin.last 2)} :=
        (Real.OMinimalStructure.IsDefinable.le_fun
          (Real.OMinimalStructure.IsDefinableFun.const hU3 η')
          ((Real.OMinimalStructure.IsDefinableFun.const hU3 sgn).mul
            (Real.OMinimalStructure.IsDefinableFun.proj hU3 (Fin.last 2)))).of_eq
          (by ext z; simp [Set.mem_ofPred_eq])
      refine ((hG_der i).inter hsgn).exists_snoc.of_eq (Set.ext fun p ↦ exists_congr fun v ↦ ?_)
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [Fin.snoc_last]
    let 𝒜 : Finset (Set (Fin 2 → ℝ)) :=
      insert U_strip (Finset.univ.image (B_sign 1) ∪ Finset.univ.image (B_sign (-1)))
    have h𝒜 : ∀ A ∈ 𝒜, O.IsDefinable A := fun A hA ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact hU_strip
      · rcases Finset.mem_union.mp hA' with h1 | h2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; exact hB_sign 1 i
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2; exact hB_sign (-1) i
    obtain ⟨𝒟, h𝒟, hcompatA, _, hcell_funs⟩ :=
      O.exists_cellPartition_smooth_fin (k := 1) (hk := by omega) 𝒜 h𝒜
        (fun _ : Fin d ↦ Set.univ) (fun i p ↦ Z_coord p i) hZ_def.2
    have hcompatU : ∀ C ∈ 𝒟, C ⊆ U_strip ∨ Disjoint C U_strip := fun C hC ↦
      hcompatA C hC U_strip (Finset.mem_insert_self _ _)
    obtain ⟨C, τ, hCD, hCcell, hdim, t₁, t₂, δ_star, ht₁_gt, ht₁₂, ht₂_lt, hδ_star, hrect⟩ :=
      exists_rect_subset_cell hab h𝒟 hcompatU
    have hC_open : IsOpen C := hCcell.isOpen_of_dim_eq hdim
    have hZ_cd_C : ContDiffOn ℝ 1 Z_coord C := by
      refine contDiffOn_pi.mpr fun i ↦ ?_
      obtain ⟨_, gi, hgi_cd, hgi_eq⟩ := hcell_funs C hCD τ hCcell i (Set.subset_univ C)
      have hcomp : ContDiffOn ℝ 1 (gi ∘ τ.openProj) C := by
        simpa only [Nat.cast_one] using
          hgi_cd.comp (τ.contDiff_openProj.of_le le_top).contDiffOn (Set.mapsTo_image _ _)
      exact hcomp.congr fun p hp ↦ hgi_eq p hp
    have hZ_t_cd : ∀ δ ∈ Set.Ioo 0 δ_star, ∀ t ∈ Set.Icc t₁ t₂,
        ContDiffAt ℝ 1 (fun s : ℝ ↦ Z s δ) t := by
      intro δ hδ t ht
      have hline : ContDiff ℝ 1 (fun s : ℝ ↦ ![s, δ]) :=
        contDiff_pi.mpr fun j ↦ by fin_cases j <;> [exact contDiff_id; exact contDiff_const]
      have hZc : ContDiffAt ℝ 1 Z_coord ![t, δ] :=
        hZ_cd_C.contDiffAt (hC_open.mem_nhds (hrect t ht δ hδ))
      exact e.symm.contDiff.contDiffAt.comp t (hZc.comp t hline.contDiffAt)
    have hnot_sign : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ i : Fin d, ¬ C ⊆ B_sign sgn i := by
      intro sgn hsgn i hsub
      let δ₀ : ℝ :=
        min (δ_star / 2) (η' * (t₂ - t₁) / (4 * (‖e.toContinuousLinearMap‖ + 1)))
      have hδ₀ : 0 < δ₀ := lt_min (half_pos hδ_star)
        (div_pos (mul_pos hη' (sub_pos.mpr ht₁₂)) (by positivity))
      have hδ₀_star : δ₀ ∈ Set.Ioo 0 δ_star :=
        ⟨hδ₀, (min_le_left _ _).trans_lt (half_lt_self hδ_star)⟩
      have hdiff_s : ∀ s ∈ Set.Icc t₁ t₂,
          HasDerivAt (fun r : ℝ ↦ h_diff i ![r, δ₀])
            (deriv (fun r : ℝ ↦ h_diff i ![r, δ₀]) s) s ∧
            η' ≤ sgn * deriv (fun r : ℝ ↦ h_diff i ![r, δ₀]) s := by
        intro s hs
        obtain ⟨v, hvG, hv_ge⟩ := hsub (hrect s hs δ₀ hδ₀_star)
        have hupd : (fun r : ℝ ↦ h_diff i (Function.update ![s, δ₀] 0 r)) =
            fun r : ℝ ↦ h_diff i ![r, δ₀] := by
          ext r; congr 1; ext k; fin_cases k <;> simp [Function.update]
        have hhd : HasDerivAt (fun r : ℝ ↦ h_diff i ![r, δ₀]) v s := by
          have hd := hvG.2
          rw [Fin.init_snoc, hupd] at hd
          simpa [Fin.snoc_last] using hd
        have hv_eq : v = deriv (fun r : ℝ ↦ h_diff i ![r, δ₀]) s := hhd.deriv.symm
        rw [hv_eq] at hhd hv_ge
        exact ⟨hhd, hv_ge⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ h_diff i ![r, δ₀])
        (fun r : ℝ ↦ deriv (fun r' : ℝ ↦ h_diff i ![r', δ₀]) r) ht₁₂
        (fun s hs ↦ (hdiff_s s hs).1.continuousAt.continuousWithinAt)
        fun s hs ↦ (hdiff_s s (Set.Ioo_subset_Icc_self hs)).1
      have hge_slope : η' * (t₂ - t₁) ≤
          sgn * (h_diff i ![t₂, δ₀] - h_diff i ![t₁, δ₀]) := by
        rw [((eq_div_iff (sub_ne_zero.mpr ht₁₂.ne')).mp hslope).symm]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (hdiff_s c (Set.Ioo_subset_Icc_self hc)).2 (sub_nonneg.mpr ht₁₂.le)
      have hbd_end : ∀ s : ℝ, |h_diff i ![s, δ₀]| ≤ ‖e.toContinuousLinearMap‖ * δ₀ := fun s ↦ by
        rw [show h_diff i ![s, δ₀] = e (Z s δ₀ - γ s) i by
          simp [h_diff, Z, map_sub, e.apply_symm_apply]]
        exact (norm_le_pi_norm _ i).trans ((e.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hZ_spec s δ₀ hδ₀).2.1.le (norm_nonneg _)))
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hle_2 : sgn * (h_diff i ![t₂, δ₀] - h_diff i ![t₁, δ₀]) ≤
          2 * ‖e.toContinuousLinearMap‖ * δ₀ := calc
        sgn * (h_diff i ![t₂, δ₀] - h_diff i ![t₁, δ₀])
            ≤ |sgn * (h_diff i ![t₂, δ₀] - h_diff i ![t₁, δ₀])| := le_abs_self _
        _ = |sgn| * |h_diff i ![t₂, δ₀] - h_diff i ![t₁, δ₀]| := abs_mul _ _
        _ ≤ 1 * (|h_diff i ![t₂, δ₀]| + |h_diff i ![t₁, δ₀]|) := by
              rw [hsgn_abs]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_one
        _ ≤ 2 * ‖e.toContinuousLinearMap‖ * δ₀ := by linarith [hbd_end t₁, hbd_end t₂]
      have h1' : 2 * ‖e.toContinuousLinearMap‖ * δ₀ ≤ η' * (t₂ - t₁) / 2 := calc
        2 * ‖e.toContinuousLinearMap‖ * δ₀
            ≤ 2 * (‖e.toContinuousLinearMap‖ + 1) *
                (η' * (t₂ - t₁) / (4 * (‖e.toContinuousLinearMap‖ + 1))) :=
              mul_le_mul (by linarith [norm_nonneg e.toContinuousLinearMap]) (min_le_right _ _)
                hδ₀.le (by positivity)
        _ = η' * (t₂ - t₁) / 2 := by field_simp; ring
      linarith [mul_pos hη' (sub_pos.mpr ht₁₂)]
    have hZ_deriv_bd : ∀ δ ∈ Set.Ioo 0 δ_star, ∀ t ∈ Set.Icc t₁ t₂,
        ‖deriv (fun s : ℝ ↦ Z s δ) t - deriv γ t‖ ≤
          ‖e.symm.toContinuousLinearMap‖ * η' := by
      intro δ hδ t ht
      have hcoord_bd : ∀ i : Fin d, |e (deriv (fun s : ℝ ↦ Z s δ) t - deriv γ t) i| ≤ η' := by
        intro i
        have hdisj_pos : Disjoint C (B_sign 1 i) :=
          (hcompatA C hCD (B_sign 1 i) (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))))).resolve_left
            (hnot_sign 1 (Or.inl rfl) i)
        have hdisj_neg : Disjoint C (B_sign (-1) i) :=
          (hcompatA C hCD (B_sign (-1) i) (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))))).resolve_left
            (hnot_sign (-1) (Or.inr rfl) i)
        have hder_diff : HasDerivAt (fun s : ℝ ↦ h_diff i ![s, δ])
            (e (deriv (fun s : ℝ ↦ Z s δ) t - deriv γ t) i) t := by
          rw [show (fun s : ℝ ↦ h_diff i ![s, δ]) = fun s : ℝ ↦ e (Z s δ - γ s) i from
            funext fun s ↦ by simp [h_diff, Z, map_sub, e.apply_symm_apply]]
          exact ((ContinuousLinearMap.proj (R := ℝ) i).comp
            e.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
            (((hZ_t_cd δ hδ t ht).differentiableAt one_ne_zero).hasDerivAt.sub
              (hγ_cd.differentiable one_ne_zero t).hasDerivAt)
        have hder_G : Fin.snoc ![t, δ] (e (deriv (fun s : ℝ ↦ Z s δ) t - deriv γ t) i) ∈
            G_der i := by
          refine ⟨Set.mem_univ _, ?_⟩
          rw [Fin.init_snoc, show (fun s : ℝ ↦ h_diff i (Function.update ![t, δ] 0 s)) =
              fun s : ℝ ↦ h_diff i ![s, δ] from funext fun s ↦ by
                congr 1; ext k; fin_cases k <;> simp [Function.update]]
          simpa [Fin.snoc_last] using hder_diff
        have hnot1 : ¬ η' ≤ 1 * e (deriv (fun s : ℝ ↦ Z s δ) t - deriv γ t) i := fun hle ↦
          Set.disjoint_left.mp hdisj_pos (hrect t ht δ hδ) ⟨_, hder_G, hle⟩
        have hnot2 : ¬ η' ≤ (-1) * e (deriv (fun s : ℝ ↦ Z s δ) t - deriv γ t) i := fun hle ↦
          Set.disjoint_left.mp hdisj_neg (hrect t ht δ hδ) ⟨_, hder_G, hle⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc ‖deriv (fun s : ℝ ↦ Z s δ) t - deriv γ t‖
          = ‖e.symm (e (deriv (fun s : ℝ ↦ Z s δ) t - deriv γ t))‖ := by
              rw [e.symm_apply_apply]
        _ ≤ ‖e.symm.toContinuousLinearMap‖ *
              ‖e (deriv (fun s : ℝ ↦ Z s δ) t - deriv γ t)‖ :=
              e.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * η' :=
              mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hη'.le).mpr hcoord_bd)
                (norm_nonneg _)
    obtain ⟨M_γ, hM_γ_nn, hM_γ⟩ : ∃ M_γ : ℝ, 0 ≤ M_γ ∧ ∀ s ∈ Set.Icc t₁ t₂, ‖deriv γ s‖ ≤ M_γ := by
      obtain ⟨M, hM⟩ := (isCompact_Icc.image hdγ_cont.norm).bddAbove
      exact ⟨max 0 M, le_max_left _ _, fun s hs ↦ (hM ⟨s, hs, rfl⟩).trans (le_max_right _ _)⟩
    let δ : ℝ := min (δ_star / 2) (min (r_lip / 4)
      (min (η / (4 * (M_γ + 1))) (η * (t₂ - t₁) / (8 * ((K_f : ℝ) + 1)))))
    have hδ_pos : 0 < δ := lt_min (half_pos hδ_star) (lt_min (by positivity)
      (lt_min (div_pos hη (by positivity))
        (div_pos (mul_pos hη (sub_pos.mpr ht₁₂)) (by positivity))))
    have hδ_star_mem : δ ∈ Set.Ioo 0 δ_star :=
      ⟨hδ_pos, (min_le_left _ _).trans_lt (half_lt_self hδ_star)⟩
    have hδ_lip : δ ∈ Set.Ioo 0 (r_lip / 2) :=
      ⟨hδ_pos, ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)⟩
    have hline : ContDiff ℝ 1 (fun s : ℝ ↦ ![s, δ]) :=
      contDiff_pi.mpr fun j ↦ by fin_cases j <;> [exact contDiff_id; exact contDiff_const]
    have hgrad_Z_cont : ContinuousOn (fun s : ℝ ↦ gradient f (Z s δ)) (Set.Icc t₁ t₂) := by
      have hfC_cont : ContinuousOn (fderiv ℝ (fun u ↦ f (e.symm u))) W :=
        (hW_cd.continuousOn_fderivWithin hWo.uniqueDiffOn le_rfl).congr fun u hu ↦
          (fderivWithin_of_isOpen hWo hu).symm
      have hgrad_eq : ∀ u ∈ W, gradient f (e.symm u) = (InnerProductSpace.toDual ℝ E).symm
          ((fderiv ℝ (fun v ↦ f (e.symm v)) u).comp e.toContinuousLinearMap) := fun u hu ↦ by
        apply (InnerProductSpace.toDual ℝ E).injective
        rw [LinearIsometryEquiv.apply_symm_apply]
        ext v
        have hda : DifferentiableAt ℝ f (e.symm u) :=
          (contDiffAt_of_e_mem e hWo hW_cd (by simpa using hu)).differentiableAt one_ne_zero
        have hcomp := (hda.hasFDerivAt.comp u e.symm.hasFDerivAt).fderiv
        rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left]
        change fderiv ℝ f (e.symm u) v = fderiv ℝ (f ∘ e.symm) u (e v)
        rw [hcomp]; simp
      have h1 : ContinuousOn (fun u : Fin d → ℝ ↦ gradient f (e.symm u)) W :=
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
          (hfC_cont.clm_comp continuousOn_const)).congr fun u hu ↦ hgrad_eq u hu
      exact h1.comp (hZ_cd_C.continuousOn.comp hline.continuous.continuousOn
        fun s hs ↦ hrect s hs δ hδ_star_mem) fun s hs ↦ (hZ_spec s δ hδ_pos).1
    have hderiv_Z_cont : ContinuousOn (fun s : ℝ ↦ deriv (fun r : ℝ ↦ Z r δ) s)
        (Set.Icc t₁ t₂) := by
      rw [show (fun s : ℝ ↦ deriv (fun r : ℝ ↦ Z r δ) s) =
          fun r ↦ fderiv ℝ (fun u ↦ Z u δ) r 1 from
        funext fun r ↦ fderiv_apply_one_eq_deriv.symm]
      exact fun s hs ↦ (((hZ_t_cd δ hδ_star_mem s hs).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
    have hZ_int : IntervalIntegrable
        (fun s : ℝ ↦ ⟪gradient f (Z s δ), deriv (fun r : ℝ ↦ Z r δ) s⟫_ℝ) volume t₁ t₂ :=
      ContinuousOn.intervalIntegrable
        (by rw [uIcc_of_le ht₁₂.le]; exact hgrad_Z_cont.inner hderiv_Z_cont)
    have hZ_ftc : ∫ s in t₁..t₂, ⟪gradient f (Z s δ), deriv (fun r : ℝ ↦ Z r δ) s⟫_ℝ =
        f (Z t₂ δ) - f (Z t₁ δ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ f (Z r δ))
        (fun s hs ↦ ?_) hZ_int
      rw [uIcc_of_le ht₁₂.le] at hs
      have hf_cd : ContDiffAt ℝ 1 f (Z s δ) :=
        contDiffAt_of_e_mem e hWo hW_cd (e.apply_symm_apply _ ▸ (hZ_spec s δ hδ_pos).1)
      have hg_d := (hf_cd.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
      have hZd := ((hZ_t_cd δ hδ_star_mem s hs).differentiableAt one_ne_zero).hasDerivAt
      exact (hg_d.comp_hasDerivAt s hZd).congr_deriv (by simp)
    have hfg_cd : ∀ s ∈ Set.Icc t₁ t₂, ContDiffAt ℝ 1 (f ∘ γ) s := fun s hs ↦ by_contra fun hnot ↦
      hIoo_U ⟨ht₁_gt.trans_le hs.1, hs.2.trans_lt ht₂_lt⟩ (Or.inl hnot)
    have hfg_int : IntervalIntegrable (deriv (f ∘ γ)) volume t₁ t₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht₁₂.le, show deriv (f ∘ γ) = fun r ↦ fderiv ℝ (f ∘ γ) r 1 from
        funext fun r ↦ fderiv_apply_one_eq_deriv.symm]
      exact fun s hs ↦ (((hfg_cd s hs).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
    have hfg_ftc : ∫ s in t₁..t₂, deriv (f ∘ γ) s = f (γ t₂) - f (γ t₁) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ γ) (fun s hs ↦ ?_) hfg_int
      rw [uIcc_of_le ht₁₂.le] at hs
      exact ((hfg_cd s hs).differentiableAt one_ne_zero).hasDerivAt
    have hintegrand_err : ∀ s ∈ Set.Icc t₁ t₂,
        |⟪gradient f (Z s δ), deriv (fun r : ℝ ↦ Z r δ) s⟫_ℝ - ⟪deriv γ s, g s⟫_ℝ| ≤ η / 2 := by
      intro s hs
      have hdiff_inner :
          ⟪gradient f (Z s δ), deriv (fun r : ℝ ↦ Z r δ) s⟫_ℝ - ⟪deriv γ s, g s⟫_ℝ =
            ⟪gradient f (Z s δ) - g s, deriv γ s⟫_ℝ +
              ⟪gradient f (Z s δ), deriv (fun r : ℝ ↦ Z r δ) s - deriv γ s⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right, real_inner_comm (g s) (deriv γ s)]; ring
      rw [hdiff_inner]
      have h1 : |⟪gradient f (Z s δ) - g s, deriv γ s⟫_ℝ| ≤ δ * M_γ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hZ_spec s δ hδ_pos).2.2.le (hM_γ s hs) (norm_nonneg _) hδ_pos.le)
      have h2 : |⟪gradient f (Z s δ), deriv (fun r : ℝ ↦ Z r δ) s - deriv γ s⟫_ℝ| ≤
          (K_f : ℝ) * (‖e.symm.toContinuousLinearMap‖ * η') :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul
          (hgrad_Z_bd s ⟨ht₁_gt.trans_le hs.1, hs.2.trans_lt ht₂_lt⟩ δ hδ_lip)
          (hZ_deriv_bd δ hδ_star_mem s hs) (norm_nonneg _) K_f.coe_nonneg)
      have h1' : δ * M_γ ≤ η / 4 := (mul_le_mul
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        (by linarith : M_γ ≤ M_γ + 1) hM_γ_nn (by positivity)).trans_eq (by field_simp)
      have h2' : (K_f : ℝ) * (‖e.symm.toContinuousLinearMap‖ * η') ≤ η / 4 := by
        have hle : (K_f : ℝ) * ‖e.symm.toContinuousLinearMap‖ ≤
            ((K_f : ℝ) + 1) * (‖e.symm.toContinuousLinearMap‖ + 1) := by
          nlinarith [K_f.coe_nonneg, norm_nonneg e.symm.toContinuousLinearMap]
        rw [← mul_assoc]
        refine (mul_le_mul_of_nonneg_right hle hη'.le).trans_eq ?_
        dsimp only [η']; field_simp
      exact (abs_add_le _ _).trans (by linarith)
    have hend_err : ∀ s ∈ Set.Icc t₁ t₂, |f (Z s δ) - f (γ s)| ≤ (K_f : ℝ) * δ := by
      intro s hs
      have hs_ab : s ∈ Set.Ioo a b := ⟨ht₁_gt.trans_le hs.1, hs.2.trans_lt ht₂_lt⟩
      have hlip := (lipschitzOnWith_iff_dist_le_mul.mp hK_f) (Z s δ)
        (hball_lip (hZ_in_lip s hs_ab δ hδ_lip)) (γ s)
        (hball_lip ((hγ_ball s hs_ab).trans (half_lt_self hr_lip)))
      rw [Real.dist_eq, dist_eq_norm] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left (hZ_spec s δ hδ_pos).2.1.le K_f.coe_nonneg)
    have hKδ_lt : (K_f : ℝ) * δ < η * (t₂ - t₁) / 8 := by
      have hle : δ ≤ η * (t₂ - t₁) / (8 * ((K_f : ℝ) + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h1 := mul_le_mul_of_nonneg_left hle K_f.coe_nonneg
      have h2 : (K_f : ℝ) * (η * (t₂ - t₁) / (8 * ((K_f : ℝ) + 1))) <
          ((K_f : ℝ) + 1) * (η * (t₂ - t₁) / (8 * ((K_f : ℝ) + 1))) :=
        mul_lt_mul_of_pos_right (by linarith)
          (div_pos (mul_pos hη (sub_pos.mpr ht₁₂)) (by positivity))
      exact (h1.trans_lt h2).trans_eq (by field_simp)
    have he1 := hend_err t₁ (left_mem_Icc.mpr ht₁₂.le)
    have he2 := hend_err t₂ (right_mem_Icc.mpr ht₁₂.le)
    have hcontra_sign : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        (∀ s ∈ Set.Icc t₁ t₂,
          sgn * ⟪gradient f (Z s δ), deriv (fun r : ℝ ↦ Z r δ) s⟫_ℝ + η / 2 ≤
            sgn * deriv (f ∘ γ) s) → False := by
      intro sgn hsgn hpt
      have hint_mono :
          ∫ s in t₁..t₂, (sgn * ⟪gradient f (Z s δ), deriv (fun r : ℝ ↦ Z r δ) s⟫_ℝ + η / 2) ≤
            ∫ s in t₁..t₂, sgn * deriv (f ∘ γ) s :=
        intervalIntegral.integral_mono_on ht₁₂.le
          ((hZ_int.const_mul sgn).add intervalIntegrable_const) (hfg_int.const_mul sgn) hpt
      rw [intervalIntegral.integral_add (hZ_int.const_mul sgn) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, hZ_ftc, hfg_ftc] at hint_mono
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hdiff_bd : |sgn * (f (γ t₂) - f (γ t₁)) - sgn * (f (Z t₂ δ) - f (Z t₁ δ))| ≤
          2 * ((K_f : ℝ) * δ) := by
        rw [show sgn * (f (γ t₂) - f (γ t₁)) - sgn * (f (Z t₂ δ) - f (Z t₁ δ)) =
            sgn * ((f (γ t₂) - f (Z t₂ δ)) - (f (γ t₁) - f (Z t₁ δ))) from by ring,
          abs_mul, hsgn_abs, one_mul]
        refine (abs_sub _ _).trans ?_
        rw [abs_sub_comm (f (γ t₂)), abs_sub_comm (f (γ t₁))]
        linarith [he1, he2]
      have hgap : sgn * (f (γ t₂) - f (γ t₁)) - sgn * (f (Z t₂ δ) - f (Z t₁ δ)) ≤
          2 * ((K_f : ℝ) * δ) := (le_abs_self _).trans hdiff_bd
      linarith [hKδ_lt, mul_pos hη (sub_pos.mpr ht₁₂)]
    rcases hΔ_sign with hpos | hneg
    · exact hcontra_sign 1 (Or.inl rfl) fun s hs ↦ by
        have h1 := (abs_le.mp (hintegrand_err s hs)).2
        have h2 := hpos s ⟨ht₁_gt.trans_le hs.1, hs.2.trans_lt ht₂_lt⟩
        dsimp only [Δ] at h2; linarith
    · exact hcontra_sign (-1) (Or.inr rfl) fun s hs ↦ by
        have h1 := (abs_le.mp (hintegrand_err s hs)).1
        have h2 := hneg s ⟨ht₁_gt.trans_le hs.1, hs.2.trans_lt ht₂_lt⟩
        dsimp only [Δ] at h2; linarith
  · push Not at hdiff_ex
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hB_null] with t ht
    have hfg_cd : ContDiffAt ℝ 1 (f ∘ γ) t := by_contra fun hnot ↦ ht (Or.inl hnot)
    rw [← hdiff_ex t ht]
    exact (hfg_cd.differentiableAt one_ne_zero).hasDerivAt

private lemma limitingGrad_isPaperConservativeField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    {O : Real.OMinimalStructure} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {W : Set (Fin d → ℝ)}
    (hWo : IsOpen W) (hW_def : O.IsDefinable W) {f : E → ℝ} (hfl : LocallyLipschitz f)
    (hf_def : IsDefinableFunIn O e f) (hW_cd : ContDiffOn ℝ 1 (fun u ↦ f (e.symm u)) W)
    (hbdd : IsLocallyBoundedMap (limitingGrad e W f))
    (hcl : HasClosedGraphMap (limitingGrad e W f))
    (hne : ∀ x : E, (limitingGrad e W f x).Nonempty)
    (hD_def : IsDefinableSetValuedIn O e e (limitingGrad e W f)) :
    IsPaperConservativeField f (limitingGrad e W f) := by
  have hD_cpt : ∀ x : E, IsCompact (limitingGrad e W f x) :=
    isCompact_of_isLocallyBounded_hasClosedGraph hbdd hcl
  obtain ⟨V, hV_def, hV_mem, hV_dense⟩ := exists_definable_castaing e e hD_def hD_cpt hne
  refine isPaperConservativeField_of_definable_curve_chainRule O e hfl hf_def hbdd hcl hne hD_def ?_
  intro γ hγ_cd hγ_def
  have hV_ae : ∀ ℓ : ℕ, ∀ᵐ t : ℝ ∂volume,
      HasDerivAt (f ∘ γ) ⟪deriv γ t, V ℓ (γ t)⟫_ℝ t := fun ℓ ↦
    definable_curve_selection_chainRule e hWo hW_def hfl hf_def hW_cd hγ_cd hγ_def
      ((hV_def ℓ).comp hγ_def) (fun t ↦ hV_mem ℓ (γ t))
  filter_upwards [ae_all_iff.mpr hV_ae] with t ht d₀ hd₀
  have hd_val : HasDerivAt (f ∘ γ) (deriv (f ∘ γ) t) t := by
    have h0 := ht 0
    rw [h0.deriv]
    exact h0
  have heq : ⟪deriv γ t, d₀⟫_ℝ = deriv (f ∘ γ) t := by
    rw [hV_dense (γ t), Metric.mem_closure_iff] at hd₀
    have hcont : Continuous (fun w : E ↦ ⟪deriv γ t, w⟫_ℝ) :=
      continuous_const.inner (𝕜 := ℝ) continuous_id
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := d₀)) ε hε
    obtain ⟨w, ⟨ℓ, rfl⟩, hwd⟩ := hd₀ δ hδ_pos
    have hle : dist ⟪deriv γ t, V ℓ (γ t)⟫_ℝ ⟪deriv γ t, d₀⟫_ℝ ≤ ε :=
      (hδ (by rwa [dist_comm] at hwd)).le
    rw [← (ht ℓ).deriv, dist_comm] at hle
    exact hle
  rwa [heq]

/-- Conservativity of the Clarke generalized gradient (Example 4.10, `paper.tex:847–850`): for any
locally Lipschitz scalar function `f : E → ℝ` definable in an o-minimal structure `O` on a
finite-dimensional Euclidean space `E`, `VariationalAnalysis.clarkeGradSubdiff f` is a conservative
set-valued field for `f`. -/
theorem clarkeGradSubdiff_isPaperConservativeField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (O : Real.OMinimalStructure) {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {f : E → ℝ} (hfl : LocallyLipschitz f)
    (hf_def : IsDefinableFunIn O e f) :
    IsPaperConservativeField f (VariationalAnalysis.clarkeGradSubdiff f) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hf_coord : O.IsDefinableFun Set.univ (fun u ↦ f (e.symm u)) := by
    simpa [isDefinableFunIn_iff] using hf_def
  obtain ⟨W, hWo, hW_def, _, hW_cd_top, hW_int⟩ :=
    O.exists_open_dense_contDiffOn isOpen_univ hf_coord (k := 1) (by omega)
  have hW_cd : ContDiffOn ℝ 1 (fun u ↦ f (e.symm u)) W := by
    simpa only [Nat.cast_one] using hW_cd_top
  have hW_int' : interior Wᶜ = ∅ := by simpa [Set.compl_eq_univ_sdiff] using hW_int
  let D₀ := limitingGrad e W f
  have hne : ∀ x : E, (D₀ x).Nonempty := limitingGrad_nonempty e hWo hW_int' hfl hW_cd
  have hbdd : IsLocallyBoundedMap D₀ := limitingGrad_isLocallyBoundedMap e hWo hfl hW_cd
  have hcl : HasClosedGraphMap D₀ := limitingGrad_hasClosedGraphMap e W f
  have hD₀_def : IsDefinableSetValuedIn O e e D₀ :=
    isDefinableSetValuedIn_limitingGrad e hWo hW_def hf_def hW_cd
  have hsub : ∀ x : E, D₀ x ⊆ VariationalAnalysis.clarkeGradSubdiff f x :=
    limitingGrad_subset_clarkeGradSubdiff e hWo hfl hW_cd
  have hcons_D₀ : IsPaperConservativeField f D₀ :=
    limitingGrad_isPaperConservativeField e hWo hW_def hfl hf_def hW_cd hbdd hcl hne hD₀_def
  have hsup : ∀ x : E, VariationalAnalysis.clarkeGradSubdiff f x ⊆ _root_.convexHull ℝ (D₀ x) :=
    clarkeGradSubdiff_subset_convexHull_of_conservative hcons_D₀
  have hcons_conv := hcons_D₀.convexHull
  rw [isPaperConservativeField_iff] at hcons_conv ⊢
  obtain ⟨_, hbdd_conv, _, _, hchain_conv⟩ := hcons_conv
  have hbdd_cl : IsLocallyBoundedMap (VariationalAnalysis.clarkeGradSubdiff f) := by
    rw [isLocallyBoundedMap_iff] at hbdd_conv ⊢
    intro x
    obtain ⟨U, hU, M, hM0, hM⟩ := hbdd_conv x
    exact ⟨U, hU, M, hM0, fun y hy v hv ↦ hM y hy v (hsup y hv)⟩
  have hcl_cl : HasClosedGraphMap (VariationalAnalysis.clarkeGradSubdiff f) := by
    rw [hasClosedGraphMap_iff, ← isSeqClosed_iff_isClosed]
    intro p q hp hlim
    rw [Prod.tendsto_iff] at hlim
    exact VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto
      (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hfl q.1)
      hlim.1 hlim.2 (Eventually.of_forall hp)
  have hne_cl : ∀ x : E, (VariationalAnalysis.clarkeGradSubdiff f x).Nonempty := fun x ↦
    (hne x).mono (hsub x)
  refine ⟨hfl, hbdd_cl, hcl_cl, hne_cl, fun u v hv hrep ↦ ?_⟩
  exact (hchain_conv u v hv hrep).mono fun t ht d₀ hd₀ ↦ ht d₀ (hsup (u t) hd₀)

end DefinableClarke

end Papers.arxiv_2603_26503
