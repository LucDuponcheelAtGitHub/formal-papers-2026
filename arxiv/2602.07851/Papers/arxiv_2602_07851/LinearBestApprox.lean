module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851v2,
   https://arxiv.org/abs/2602.07851v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2602_07851.LinearControlSets

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Best Approximation Pairs, Problem `(Pf)`, Hilbert Projection, and Componentwise Controllability

Formalization of Sections 2.2–2.4 (lines 247–333) of Burachik--Caldwell--Kaya--Moursi
(*Best Approximation Optimal Control for Infeasible Double Integrator and Douglas--Rachford
Algorithm*, `arXiv:2602.07851v2`):

1. Best approximation pairs (eq. (9)), gap vector `v = u_A - u_B` (eq. (10)),
   and exact equivalence with the gap optimal control problem `(Pf)`
   (`isBestApproxPair_iff_isGapProblemOptimal`).
2. Unconditional existence of a best approximation pair (`exists_isBestApproxPair`), uniqueness of
   the gap vector (`gap_eq_of_isBestApproxPair`), and Hilbert projection characterizations
   `u_A = P_{\mathcal{A}}(u_B)` (`nearestPointProj_controlAffineSet_eq`, Corollary 2 / eq. (15))
   and `u_B = P_{\mathcal{B}}(u_A)`.
3. Componentwise controllability (`IsComponentwiseControllableOn`, eq. (11)), Kalman
   controllability matrix rank criterion for time-invariant systems
   (`isComponentwiseControllableOn_const_of_rank_eq`), and adjoint observability
   (`eq_zero_of_inner_col_adjoint_eq_zero`).

## Main declarations

* `Papers.arxiv_2602_07851.IsBestApproxPair`,
  `Papers.arxiv_2602_07851.IsGapProblemFeasible`,
  `Papers.arxiv_2602_07851.isBestApproxPair_iff_isGapProblemOptimal`,
  `Papers.arxiv_2602_07851.exists_isBestApproxPair_of_closed_convex_bounded`,
  `Papers.arxiv_2602_07851.exists_isBestApproxPair`,
  `Papers.arxiv_2602_07851.gap_eq_of_isBestApproxPair`,
  `Papers.arxiv_2602_07851.nearestPointProj_controlAffineSet_eq`,
  `Papers.arxiv_2602_07851.nearestPointProj_controlBoxSet_eq`
* `Papers.arxiv_2602_07851.IsComponentwiseControllableOn`,
  `Papers.arxiv_2602_07851.kalmanColMatrix`,
  `Papers.arxiv_2602_07851.isControllable_replicateCol_iff_rank_eq`,
  `Papers.arxiv_2602_07851.isComponentwiseControllableOn_const_of_isControllable`,
  `Papers.arxiv_2602_07851.isComponentwiseControllableOn_const_of_rank_eq`,
  `Papers.arxiv_2602_07851.eq_zero_of_inner_col_adjoint_eq_zero`

## Source correspondence

* `infeasible_DI.tex`, Sections 2.2–2.4 (lines 247–333):
  eqs. (9)–(10), Problem `(Pf)`, Section 2.3 (eq. (11)), and Corollary 2 (eq. (15)).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2602_07851

/-! ### 1. Best Approximation Pairs, Problem `(Pf)`, and Hilbert Projection -/

section BestApproximation

/-- A pair `(uA, uB) ∈ A × B` is a **best approximation pair** (eq. (9)) if
`uA ∈ A`, `uB ∈ B`, and `(1 / 2) * ‖uA - uB‖² ≤ (1 / 2) * ‖wA - wB‖²` for all `wA ∈ A, wB ∈ B`. -/
def IsBestApproxPair {E : Type*} [SeminormedAddCommGroup E] (A_set B_set : Set E) (uA uB : E) :
    Prop :=
  uA ∈ A_set ∧ uB ∈ B_set ∧
    ∀ wA ∈ A_set, ∀ wB ∈ B_set, (1 / 2 : ℝ) * ‖uA - uB‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖wA - wB‖ ^ 2

lemma isBestApproxPair_def {E : Type*} [SeminormedAddCommGroup E] (A_set B_set : Set E)
    (uA uB : E) :
    IsBestApproxPair A_set B_set uA uB =
      (uA ∈ A_set ∧ uB ∈ B_set ∧
        ∀ wA ∈ A_set, ∀ wB ∈ B_set, (1 / 2 : ℝ) * ‖uA - uB‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖wA - wB‖ ^ 2) := by
  unfold IsBestApproxPair; rfl

@[grind =]
lemma isBestApproxPair_iff {E : Type*} [SeminormedAddCommGroup E] {A_set B_set : Set E}
    {uA uB : E} :
    IsBestApproxPair A_set B_set uA uB ↔
      uA ∈ A_set ∧ uB ∈ B_set ∧
        ∀ wA ∈ A_set, ∀ wB ∈ B_set, (1 / 2 : ℝ) * ‖uA - uB‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖wA - wB‖ ^ 2 := by
  unfold IsBestApproxPair; rfl

lemma isBestApproxPair_iff_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {A_set B_set : Set E} {uA uB : E} :
    IsBestApproxPair A_set B_set uA uB ↔
      uA ∈ A_set ∧ uB ∈ B_set ∧ ∀ wA ∈ A_set, ∀ wB ∈ B_set, ‖uA - uB‖ ≤ ‖wA - wB‖ := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun wA _ ↦
    forall₂_congr fun wB _ ↦ ?_
  constructor
  · intro h
    have hsq : ‖uA - uB‖ ^ 2 ≤ ‖wA - wB‖ ^ 2 := by linarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · intro h
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by norm_num)

/-- Feasibility predicate for the gap optimal control problem `(Pf)`: `uB ∈ controlBoxSet aLo aHi`
and `x ∈ W^{1,2}` solves `x'(t) = A(t)x(t) + ∑ i, b_i(t) (v_i(t) + u_{B,i}(t))` a.e. with
`φ(x(0), x(1)) = 0`. -/
def IsGapProblemFeasible {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r))
    (aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)) (v uB : L2Control m) : Prop :=
  uB ∈ controlBoxSet aLo aHi ∧
    ∃ x : SobolevW12 n,
      (∀ᵐ t ∂unitIntervalMeasure,
        x.derivLp t = (A t).toEuclideanLin (x t) +
          ∑ i : Fin m, (v t i + uB t i) • matrixColVec (B t) i) ∧
      φ (x 0, x 1) = 0

lemma isGapProblemFeasible_iff {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r)}
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)} {v uB : L2Control m} :
    IsGapProblemFeasible A B φ aLo aHi v uB ↔
      (v + uB) ∈ controlAffineSet A B φ ∧ uB ∈ controlBoxSet aLo aHi := by
  constructor
  · rintro ⟨huB, x, hode, hbc⟩
    refine ⟨?_, huB⟩
    rw [mem_controlAffineSet_iff]
    refine ⟨x, ?_, hbc⟩
    filter_upwards [hode, Lp.coeFn_add v uB] with t ht hadd
    rw [ht, toEuclideanLin_apply_eq_sum_smul_matrixColVec,
      toEuclideanLin_apply_eq_sum_smul_matrixColVec]
    simp only [hadd, Pi.add_apply, PiLp.add_apply]
  · rintro ⟨hmem, huB⟩
    rw [mem_controlAffineSet_iff] at hmem
    obtain ⟨x, hode, hbc⟩ := hmem
    refine ⟨huB, x, ?_, hbc⟩
    filter_upwards [hode, Lp.coeFn_add v uB] with t ht hadd
    rw [ht, toEuclideanLin_apply_eq_sum_smul_matrixColVec,
      toEuclideanLin_apply_eq_sum_smul_matrixColVec]
    simp only [hadd, Pi.add_apply, PiLp.add_apply]

/-- Equivalence between best approximation pairs (eq. (9)) and optimal solutions of
Problem `(Pf)` under the change of variables `v = uA - uB` (eq. (10)). -/
theorem isBestApproxPair_iff_isGapProblemOptimal {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r)}
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)} {uA uB : L2Control m} :
    IsBestApproxPair (controlAffineSet A B φ) (controlBoxSet aLo aHi) uA uB ↔
      IsGapProblemFeasible A B φ aLo aHi (uA - uB) uB ∧
      ∀ v wB : L2Control m, IsGapProblemFeasible A B φ aLo aHi v wB →
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ‖(uA - uB) t‖ ^ 2 ≤
          (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 := by
  simp only [isBestApproxPair_iff, isGapProblemFeasible_iff, sub_add_cancel,
    ← l2Control_norm_sq_eq_intervalIntegral]
  refine ⟨fun ⟨huA, huB, hmin⟩ ↦ ⟨⟨huA, huB⟩, fun v wB ⟨hwA, hwB⟩ ↦ ?_⟩,
    fun ⟨⟨huA, huB⟩, hmin⟩ ↦ ⟨huA, huB, fun wA hwA wB hwB ↦ ?_⟩⟩
  · simpa only [add_sub_cancel_right] using hmin (v + wB) hwA wB hwB
  · simpa only [sub_add_cancel] using hmin (wA - wB) wB ⟨by simpa using hwA, hwB⟩

/-- General Hilbert-space existence of a best approximation pair between a nonempty closed convex
set `A_set` and a nonempty closed bounded convex set `B_set`. -/
theorem exists_isBestApproxPair_of_closed_convex_bounded {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A_set B_set : Set H}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    (hB_bdd : Bornology.IsBounded B_set) :
    ∃ uA uB : H, IsBestApproxPair A_set B_set uA uB := by
  let D : Set H := A_set - B_set
  have hD_ne : D.Nonempty := by
    obtain ⟨a, ha⟩ := hA_ne
    obtain ⟨b, hb⟩ := hB_ne
    exact ⟨a - b, a, ha, b, hb, rfl⟩
  have hD_conv : Convex ℝ D := hA_conv.sub hB_conv
  have hD_closed : IsClosed D := by
    rw [← isSeqClosed_iff_isClosed]
    intro f v hf hlim
    choose u hu_mem w hw_mem hfw using fun k ↦ hf k
    have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
      intro Φ
      let toD : H →L[ℝ] StrongDual ℝ H :=
        (InnerProductSpace.toDual ℝ H).toLinearIsometry.toContinuousLinearMap
      let x : H := (InnerProductSpace.toDual ℝ H).symm (Φ.comp toD)
      refine ⟨x, ?_⟩
      ext ψ
      let y : H := (InnerProductSpace.toDual ℝ H).symm ψ
      have hy : InnerProductSpace.toDual ℝ H y = ψ :=
        (InnerProductSpace.toDual ℝ H).apply_symm_apply ψ
      calc
        NormedSpace.inclusionInDoubleDual ℝ H x ψ = ψ x := rfl
        _ = InnerProductSpace.toDual ℝ H y x := by rw [hy]
        _ = ⟪y, x⟫_ℝ := rfl
        _ = ⟪x, y⟫_ℝ := real_inner_comm x y
        _ = InnerProductSpace.toDual ℝ H x y := rfl
        _ = (Φ.comp toD) y := by
          dsimp only [x]
          rw [(InnerProductSpace.toDual ℝ H).apply_symm_apply]
        _ = Φ (InnerProductSpace.toDual ℝ H y) := rfl
        _ = Φ ψ := by rw [hy]
    have hB_wcomp : IsCompact (toWeakSpace ℝ H '' B_set) :=
      TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
        hrefl hB_closed hB_conv hB_bdd
    have hB_seq : IsSeqCompact (toWeakSpace ℝ H '' B_set) :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact hB_wcomp
    obtain ⟨y, hy_mem, σ, hσ_mono, hσ_lim⟩ :=
      hB_seq (fun k ↦ mem_image_of_mem _ (hw_mem k))
    obtain ⟨wLim, hwLim_mem, hy_eq⟩ := hy_mem
    have hw_lim : Tendsto (fun k ↦ toWeakSpace ℝ H (w (σ k))) atTop
        (𝓝 (toWeakSpace ℝ H wLim)) :=
      hy_eq ▸ hσ_lim
    have hf_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (f (σ k))) atTop (𝓝 (toWeakSpace ℝ H v)) :=
      (toWeakSpaceCLM ℝ H).continuous.tendsto v |>.comp (hlim.comp hσ_mono.tendsto_atTop)
    have hu_lim : Tendsto (fun k ↦ toWeakSpace ℝ H (u (σ k))) atTop
        (𝓝 (toWeakSpace ℝ H (v + wLim))) := by
      have hadd := hf_weak.add hw_lim
      refine hadd.congr' (Eventually.of_forall fun k ↦ ?_)
      change (toWeakSpaceCLM ℝ H) (f (σ k)) + (toWeakSpaceCLM ℝ H) (w (σ k)) =
        (toWeakSpaceCLM ℝ H) (u (σ k))
      rw [← map_add, ← hfw (σ k), sub_add_cancel]
    have hu_mem_weak : toWeakSpace ℝ H (v + wLim) ∈ closure (toWeakSpace ℝ H '' A_set) :=
      mem_closure_of_tendsto hu_lim (Eventually.of_forall fun k ↦ mem_image_of_mem _ (hu_mem (σ k)))
    have hA_wclosed : closure (toWeakSpace ℝ H '' A_set) = toWeakSpace ℝ H '' A_set := by
      rw [← hA_conv.toWeakSpace_closure ℝ, hA_closed.closure_eq]
    rw [hA_wclosed] at hu_mem_weak
    obtain ⟨aLim, haLim_mem, haLim_eq⟩ := hu_mem_weak
    have heq_vw : aLim = v + wLim := (toWeakSpace ℝ H).injective haLim_eq
    refine ⟨aLim, haLim_mem, wLim, hwLim_mem, ?_⟩
    dsimp only
    rw [heq_vw, add_sub_cancel_right]
  have hunp : (0 : H) ∈ Metric.unpSet D := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hD_ne hD_closed hD_conv]
    exact mem_univ 0
  let vStar := Metric.nearestPointProj D 0
  have hvStar_mem : vStar ∈ D := Metric.nearestPointProj_mem_of_mem_unpSet hunp
  obtain ⟨uA, huA, uB, huB, huv⟩ := hvStar_mem
  refine ⟨uA, uB, isBestApproxPair_iff_norm_le.mpr ⟨huA, huB, fun wA hwA wB hwB ↦ ?_⟩⟩
  have hle := Metric.dist_nearestPointProj_le (Metric.metricProjSet_nonempty_of_mem_unpSet hunp)
    (show wA - wB ∈ D from ⟨wA, hwA, wB, hwB, rfl⟩)
  dsimp only at huv
  rw [dist_zero_left, dist_zero_left] at hle
  rw [huv]
  exact hle

/-- Existence of a best approximation pair for the linear control sets `controlAffineSet A B φ` and
`controlBoxSet aLo aHi`. -/
theorem exists_isBestApproxPair {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1))
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r))
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)}
    (haLo : ContinuousOn aLo (Icc 0 1)) (haHi : ContinuousOn aHi (Icc 0 1))
    (hbounds : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin m, aLo t i ≤ aHi t i)
    (hAne : (controlAffineSet A B φ).Nonempty) :
    ∃ uA uB : L2Control m,
      IsBestApproxPair (controlAffineSet A B φ) (controlBoxSet aLo aHi) uA uB :=
  exists_isBestApproxPair_of_closed_convex_bounded hAne (isClosed_controlAffineSet hA hB φ)
    (convex_controlAffineSet A B φ) (nonempty_controlBoxSet haLo hbounds)
    (isClosed_controlBoxSet aLo aHi) (convex_controlBoxSet aLo aHi)
    (isBounded_controlBoxSet haLo haHi)

/-- Uniqueness of the gap vector `uA - uB` across all best approximation pairs between convex
sets in an inner product space. -/
theorem gap_eq_of_isBestApproxPair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A_set B_set : Set H} (hA_conv : Convex ℝ A_set) (hB_conv : Convex ℝ B_set)
    {uA₁ uB₁ uA₂ uB₂ : H}
    (h₁ : IsBestApproxPair A_set B_set uA₁ uB₁)
    (h₂ : IsBestApproxPair A_set B_set uA₂ uB₂) :
    uA₁ - uB₁ = uA₂ - uB₂ := by
  have h1 := isBestApproxPair_iff_norm_le.mp h₁
  have h2 := isBestApproxPair_iff_norm_le.mp h₂
  have hnorm : ‖uA₁ - uB₁‖ = ‖uA₂ - uB₂‖ :=
    le_antisymm (h1.2.2 uA₂ h2.1 uB₂ h2.2.1) (h2.2.2 uA₁ h1.1 uB₁ h1.2.1)
  have huA_mid : (1 / 2 : ℝ) • uA₁ + (1 / 2 : ℝ) • uA₂ ∈ A_set :=
    hA_conv h1.1 h2.1 (by norm_num) (by norm_num) (by norm_num)
  have huB_mid : (1 / 2 : ℝ) • uB₁ + (1 / 2 : ℝ) • uB₂ ∈ B_set :=
    hB_conv h1.2.1 h2.2.1 (by norm_num) (by norm_num) (by norm_num)
  have hmid := h1.2.2 _ huA_mid _ huB_mid
  have hmid_eq : ((1 / 2 : ℝ) • uA₁ + (1 / 2 : ℝ) • uA₂) -
      ((1 / 2 : ℝ) • uB₁ + (1 / 2 : ℝ) • uB₂) =
      (1 / 2 : ℝ) • ((uA₁ - uB₁) + (uA₂ - uB₂)) := by
    module
  rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid
  have hpar := parallelogram_law_with_norm ℝ (uA₁ - uB₁) (uA₂ - uB₂)
  have hsq1 : ‖uA₁ - uB₁‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 * ‖(uA₁ - uB₁) + (uA₂ - uB₂)‖ ^ 2 := by
    have h4 : 2 * ‖uA₁ - uB₁‖ ≤ ‖(uA₁ - uB₁) + (uA₂ - uB₂)‖ := by linarith
    have h4sq := pow_le_pow_left₀ (by positivity) h4 2
    linarith
  have hdiff0 : ‖(uA₁ - uB₁) - (uA₂ - uB₂)‖ ^ 2 ≤ 0 := by
    rw [hnorm] at hsq1 hpar
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg ((uA₁ - uB₁) - (uA₂ - uB₂))]) (norm_nonneg _)))

lemma inner_sub_le_zero_of_isBestApproxPair_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A_set B_set : Set H} (hA_conv : Convex ℝ A_set)
    {uA uB : H} (h : IsBestApproxPair A_set B_set uA uB) {wA : H} (hwA : wA ∈ A_set) :
    ⟪uB - uA, wA - uA⟫_ℝ ≤ 0 := by
  have h1 := isBestApproxPair_iff_norm_le.mp h
  have hproj : uA ∈ Metric.metricProjSet A_set uB := by
    rw [Metric.mem_metricProjSet_iff_norm]
    exact ⟨h1.1, fun w hw ↦ by
      rw [norm_sub_rev uB uA, norm_sub_rev uB w]
      exact h1.2.2 w hw uB h1.2.1⟩
  exact ((Metric.mem_metricProjSet_iff_inner_le_zero hA_conv).mp hproj).2 wA hwA

lemma inner_sub_le_zero_of_isBestApproxPair_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A_set B_set : Set H} (hB_conv : Convex ℝ B_set)
    {uA uB : H} (h : IsBestApproxPair A_set B_set uA uB) {wB : H} (hwB : wB ∈ B_set) :
    ⟪uA - uB, wB - uB⟫_ℝ ≤ 0 := by
  have h1 := isBestApproxPair_iff_norm_le.mp h
  have hproj : uB ∈ Metric.metricProjSet B_set uA := by
    rw [Metric.mem_metricProjSet_iff_norm]
    exact ⟨h1.2.1, fun w hw ↦ h1.2.2 uA h1.1 w hw⟩
  exact ((Metric.mem_metricProjSet_iff_inner_le_zero hB_conv).mp hproj).2 wB hwB

/-- **Corollary 2 (eq. (15))** from Section 2.4: for any best approximation pair
`(uA, uB)`, `uA` is the Hilbert metric projection of `uB` onto `controlAffineSet A B φ`. -/
theorem nearestPointProj_controlAffineSet_eq {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1))
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r))
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)} {uA uB : L2Control m}
    (hbest : IsBestApproxPair (controlAffineSet A B φ) (controlBoxSet aLo aHi) uA uB) :
    uA = Metric.nearestPointProj (controlAffineSet A B φ) uB := by
  have hAne : (controlAffineSet A B φ).Nonempty := ⟨uA, hbest.1⟩
  have hunp : uB ∈ Metric.unpSet (controlAffineSet A B φ) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hAne (isClosed_controlAffineSet hA hB φ)
      (convex_controlAffineSet A B φ)]
    exact mem_univ uB
  refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_controlAffineSet A B φ)]
  exact ⟨hbest.1, fun w hw ↦ inner_sub_le_zero_of_isBestApproxPair_left
    (convex_controlAffineSet A B φ) hbest hw⟩

theorem nearestPointProj_controlBoxSet_eq {m : ℕ} {A_set : Set (L2Control m)}
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)} {uA uB : L2Control m}
    (hbest : IsBestApproxPair A_set (controlBoxSet aLo aHi) uA uB) :
    uB = Metric.nearestPointProj (controlBoxSet aLo aHi) uA := by
  have hBne : (controlBoxSet aLo aHi).Nonempty := ⟨uB, hbest.2.1⟩
  have hunp : uA ∈ Metric.unpSet (controlBoxSet aLo aHi) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hBne (isClosed_controlBoxSet aLo aHi)
      (convex_controlBoxSet aLo aHi)]
    exact mem_univ uA
  refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_controlBoxSet aLo aHi)]
  exact ⟨hbest.2.1, fun w hw ↦ inner_sub_le_zero_of_isBestApproxPair_right
    (convex_controlBoxSet aLo aHi) hbest hw⟩

end BestApproximation

/-! ### 2. Componentwise Controllability and Kalman Rank Criterion -/

section ComponentwiseControllability

/-- Componentwise controllability (Section 2.3, eq. (11)):
for every initial state `x₀`, there exists a continuous scalar control `w` on `[t₀, t₁]` steering
the solution of `x'(t) = A(t) x(t) + b(t) w(t)` from `x(t₀) = x₀` to `x(t₁) = 0`. -/
def IsComponentwiseControllableOn {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ t₁ : ℝ) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ (Fin n),
    ∃ (w : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)),
      ContinuousOn w (Icc t₀ t₁) ∧ ContinuousOn x (Icc t₀ t₁) ∧
      x t₀ = x₀ ∧ x t₁ = 0 ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x ((A t).toEuclideanLin (x t) + w t • b t) (Icc t₀ t₁) t

lemma isComponentwiseControllableOn_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ t₁ : ℝ) :
    IsComponentwiseControllableOn A b t₀ t₁ =
      (∀ x₀ : EuclideanSpace ℝ (Fin n),
        ∃ (w : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)),
          ContinuousOn w (Icc t₀ t₁) ∧ ContinuousOn x (Icc t₀ t₁) ∧
          x t₀ = x₀ ∧ x t₁ = 0 ∧
          ∀ t ∈ Icc t₀ t₁,
            HasDerivWithinAt x ((A t).toEuclideanLin (x t) + w t • b t) (Icc t₀ t₁) t) := by
  unfold IsComponentwiseControllableOn; rfl

/-- Single-input Kalman controllability matrix `[b | A b | ... | A^(n-1) b]`. -/
def kalmanColMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j (k : Fin n) ↦ (A ^ (k : ℕ) *ᵥ b.ofLp) j

lemma kalmanColMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    kalmanColMatrix A b = Matrix.of fun j (k : Fin n) ↦ (A ^ (k : ℕ) *ᵥ b.ofLp) j := by
  unfold kalmanColMatrix; rfl

@[simp, grind =]
lemma kalmanColMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (j k : Fin n) :
    kalmanColMatrix A b j k = (A ^ (k : ℕ) *ᵥ b.ofLp) j := by
  unfold kalmanColMatrix; rfl

theorem isControllable_replicateCol_iff_rank_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    Matrix.IsControllable A (Matrix.replicateCol (Fin 1) b.ofLp) ↔
      Matrix.rank (kalmanColMatrix A b) = n := by
  let B₁ : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) b.ofLp
  have hspan : LinearMap.range (kalmanColMatrix A b).mulVecLin =
      Matrix.reachableSubmoduleUpTo A B₁ (Fintype.card (Fin n)) := by
    rw [Matrix.reachableSubmoduleUpTo_def]
    apply le_antisymm
    · rintro y ⟨v, rfl⟩
      have hsum : kalmanColMatrix A b *ᵥ v = ∑ k : Fin n, v k • (A ^ (k : ℕ) *ᵥ b.ofLp) := by
        ext j
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [Matrix.mulVecLin_apply, hsum]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.mem_iSup_of_mem (k : ℕ) (Submodule.mem_iSup_of_mem
        (Finset.mem_range.mpr (by simp)) ?_)
      refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
      ext j
      simp [B₁, Matrix.mulVec, dotProduct]
    · refine iSup₂_le fun k hk ↦ ?_
      rintro y ⟨v, rfl⟩
      have hk_lt : k < Fintype.card (Fin n) := Finset.mem_range.mp hk
      let kFin : Fin n := ⟨k, by simpa using hk_lt⟩
      refine ⟨fun j ↦ if j = kFin then v 0 else 0, ?_⟩
      ext j
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single kFin (fun t _ ht ↦ by simp [ht])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [B₁, Matrix.mulVec, dotProduct, kFin, Finset.mul_sum, mul_left_comm, mul_comm]
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, ← hspan]
  change LinearMap.range (kalmanColMatrix A b).mulVecLin = ⊤ ↔
    Module.finrank ℝ (LinearMap.range (kalmanColMatrix A b).mulVecLin) = n
  constructor
  · intro htop
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · intro hrank
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem isComponentwiseControllableOn_const_of_isControllable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A (Matrix.replicateCol (Fin 1) b.ofLp))
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    IsComponentwiseControllableOn (fun _ ↦ A) (fun _ ↦ b) t₀ t₁ := by
  let B₁ : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) b.ofLp
  let W : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.weightedControllabilityGramian A B₁ (fun _ ↦ 1) t₀ t₁
  have hW_unit : IsUnit W :=
    Matrix.isUnit_weightedControllabilityGramian_of_isControllable hctrl ht continuousOn_const
      (fun _ _ ↦ zero_le_one) ⟨(t₀ + t₁) / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩
  have hW_mul : W * W⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hW_unit)
  have hexp_neg : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • M) :=
    fun M ↦
      (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_exp_smul_const M t).continuousAt).comp continuous_neg
  intro x₀
  let η : Fin n → ℝ := -(W⁻¹ *ᵥ (NormedSpace.exp ((-t₀) • A) *ᵥ x₀.ofLp))
  let u : ℝ → Fin 1 → ℝ := fun s ↦ B₁ᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)
  let w : ℝ → ℝ := fun s ↦ u s 0
  let xVec : ℝ → Fin n → ℝ := Matrix.linearVariationOfConstants A (fun s ↦ B₁ *ᵥ u s) t₀ x₀.ofLp
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ WithLp.toLp 2 (xVec t)
  have hu_cont : Continuous u := by
    have hexp := hexp_neg Aᵀ
    refine continuous_pi fun i ↦ ?_
    change Continuous fun s ↦ (B₁ᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)) i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hf_cont : Continuous fun s ↦ B₁ *ᵥ u s := by
    refine continuous_pi fun j ↦ ?_
    change Continuous fun s ↦ (B₁ *ᵥ u s) j
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hxVec_cont : ContinuousOn xVec (Icc t₀ t₁) :=
    Matrix.continuousOn_linearVariationOfConstants A x₀.ofLp ht.le
      (hf_cont.intervalIntegrable t₀ t₁)
  have hx_cont : ContinuousOn x (Icc t₀ t₁) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn hxVec_cont
  have hBu : ∀ s : ℝ, WithLp.toLp 2 (B₁ *ᵥ u s) = w s • b := fun s ↦ by
    ext j
    simp [B₁, w, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨w, x, (continuous_apply 0 |>.comp hu_cont).continuousOn, hx_cont, ?_, ?_, ?_⟩
  · ext j; simp [x, xVec]
  · have hW_int : W *ᵥ η = -(NormedSpace.exp ((-t₀) • A) *ᵥ x₀.ofLp) := by
      dsimp only [η]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hW_mul, Matrix.one_mulVec]
    have hW_formula :
        (∫ s in t₀..t₁, NormedSpace.exp ((-s) • A) *ᵥ (B₁ *ᵥ u s)) = W *ᵥ η := by
      let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ M *ᵥ η
            map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ η
            map_smul' := fun c M ↦ Matrix.smul_mulVec c M η }
      have hint_M : IntervalIntegrable
          (fun s ↦ (1 : ℝ) • (NormedSpace.exp ((-s) • A) * B₁ * B₁ᵀ * NormedSpace.exp ((-s) • Aᵀ)))
          volume t₀ t₁ := by
        have hcont : Continuous fun s : ℝ ↦
            (1 : ℝ) • (NormedSpace.exp ((-s) • A) * B₁ * B₁ᵀ * NormedSpace.exp ((-s) • Aᵀ)) := by
          have h1 := hexp_neg A
          have h2 := hexp_neg Aᵀ
          have hprod : Continuous fun s : ℝ ↦
              NormedSpace.exp ((-s) • A) * (B₁ * B₁ᵀ) * NormedSpace.exp ((-s) • Aᵀ) :=
            (h1.mul continuous_const).mul h2
          simpa only [one_smul, Matrix.mul_assoc] using hprod
        exact hcont.intervalIntegrable t₀ t₁
      have hcomm := (L.intervalIntegral_comp_comm hint_M).symm
      rw [show L (∫ s in t₀..t₁, (1 : ℝ) • (NormedSpace.exp ((-s) • A) * B₁ * B₁ᵀ *
          NormedSpace.exp ((-s) • Aᵀ))) = W *ᵥ η from rfl] at hcomm
      rw [hcomm]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change NormedSpace.exp ((-s) • A) *ᵥ (B₁ *ᵥ (B₁ᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η))) =
        ((1 : ℝ) • (NormedSpace.exp ((-s) • A) * B₁ * B₁ᵀ * NormedSpace.exp ((-s) • Aᵀ))) *ᵥ η
      simp only [one_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hxVec_t1 : xVec t₁ = 0 := by
      dsimp only [xVec]
      rw [Matrix.linearVariationOfConstants_def]
      have hfac : ∀ s : ℝ, NormedSpace.exp ((t₁ - s) • A) *ᵥ (B₁ *ᵥ u s) =
          NormedSpace.exp (t₁ • A) *ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (B₁ *ᵥ u s)) := by
        intro s
        rw [sub_eq_add_neg, add_smul,
          Matrix.exp_add_of_commute (t₁ • A) ((-s) • A)
            (((Commute.refl A).smul_left t₁).smul_right (-s)),
          ← Matrix.mulVec_mulVec]
      have hint_exp : IntervalIntegrable
          (fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B₁ *ᵥ u s)) volume t₀ t₁ := by
        have h1 := hexp_neg A
        refine Continuous.intervalIntegrable ?_ t₀ t₁
        refine continuous_pi fun j ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      have hpull : (∫ s in t₀..t₁, NormedSpace.exp ((t₁ - s) • A) *ᵥ (B₁ *ᵥ u s)) =
          NormedSpace.exp (t₁ • A) *ᵥ
            (∫ s in t₀..t₁, NormedSpace.exp ((-s) • A) *ᵥ (B₁ *ᵥ u s)) := by
        have hcomm :=
          ((NormedSpace.exp (t₁ • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm
            hint_exp).symm
        change (∫ s in t₀..t₁, NormedSpace.exp ((t₁ - s) • A) *ᵥ (B₁ *ᵥ u s)) =
          (LinearMap.toContinuousLinearMap (NormedSpace.exp (t₁ • A)).mulVecLin)
            (∫ s in t₀..t₁, NormedSpace.exp ((-s) • A) *ᵥ (B₁ *ᵥ u s))
        rw [hcomm]
        exact intervalIntegral.integral_congr fun s _ ↦ hfac s
      rw [hpull, hW_formula, hW_int, Matrix.mulVec_neg, sub_eq_add_neg, add_smul,
        Matrix.exp_add_of_commute (t₁ • A) ((-t₀) • A)
          (((Commute.refl A).smul_left t₁).smul_right (-t₀)),
        Matrix.mulVec_mulVec, add_neg_cancel]
    ext j
    simp [x, hxVec_t1]
  · intro t ht_mem
    let xExt : ℝ → Fin n → ℝ := fun s ↦ xVec (projIcc t₀ t₁ ht.le s)
    have hxExt_cont : Continuous xExt :=
      hxVec_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s ↦ (projIcc t₀ t₁ ht.le s).2
    let gExt : ℝ → Fin n → ℝ := fun s ↦ A *ᵥ xExt s + B₁ *ᵥ u s
    have hgExt_cont : Continuous gExt := by
      have hAx : Continuous fun s ↦ A *ᵥ xExt s := by
        refine continuous_pi fun j ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      exact hAx.add hf_cont
    have hderiv_int :
        HasDerivAt (fun s ↦ x₀.ofLp + ∫ r in t₀..s, gExt r) (gExt t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable t₀ t)
        (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgExt_cont.continuousAt).const_add _
    have hxVec_eq : ∀ s ∈ Icc t₀ t₁, xVec s = x₀.ofLp + ∫ r in t₀..s, gExt r := by
      intro s hs
      dsimp only [xVec]
      rw [Matrix.integralEq_linearVariationOfConstants A x₀.ofLp ht.le
        (hf_cont.intervalIntegrable t₀ t₁) s hs]
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hs.1] at hr
      have hr_icc : r ∈ Icc t₀ t₁ := ⟨hr.1, hr.2.trans hs.2⟩
      dsimp only [gExt, xExt, xVec]
      rw [projIcc_of_mem ht.le hr_icc]
    have hgExt_t : gExt t = A *ᵥ xVec t + B₁ *ᵥ u t := by
      simp [gExt, xExt, projIcc_of_mem ht.le ht_mem]
    have hderiv_vec : HasDerivWithinAt xVec (A *ᵥ xVec t + B₁ *ᵥ u t) (Icc t₀ t₁) t := by
      rw [← hgExt_t]
      exact hderiv_int.hasDerivWithinAt.congr hxVec_eq (hxVec_eq t ht_mem)
    have hderiv_lp :
        HasDerivWithinAt x (WithLp.toLp 2 (A *ᵥ xVec t + B₁ *ᵥ u t)) (Icc t₀ t₁) t :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivWithinAt
        t hderiv_vec
    have hrhs : WithLp.toLp 2 (A *ᵥ xVec t + B₁ *ᵥ u t) =
        A.toEuclideanLin (x t) + w t • b := by
      have hadd : WithLp.toLp 2 (A *ᵥ xVec t + B₁ *ᵥ u t) =
          WithLp.toLp 2 (A *ᵥ xVec t) + WithLp.toLp 2 (B₁ *ᵥ u t) := rfl
      rw [hadd, hBu t]
      rfl
    rwa [hrhs] at hderiv_lp

theorem isComponentwiseControllableOn_const_of_rank_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (hrank : Matrix.rank (kalmanColMatrix A b) = n) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    IsComponentwiseControllableOn (fun _ ↦ A) (fun _ ↦ b) t₀ t₁ :=
  isComponentwiseControllableOn_const_of_isControllable
    ((isControllable_replicateCol_iff_rank_eq A b).mpr hrank) ht

/-- Adjoint observability under componentwise controllability: if `λ` solves `λ' = -A(t)ᵀ λ`
on `[t₀, t₁]` and `⟪b(t), λ(t)⟫ = 0` on `[t₀, t₁]`, then `λ(t₀) = 0`. -/
theorem eq_zero_of_inner_col_adjoint_eq_zero {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hctrl : IsComponentwiseControllableOn A b t₀ t₁)
    {lam : ℝ → EuclideanSpace ℝ (Fin n)}
    (hlam_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt lam (-((A t)ᵀ.toEuclideanLin (lam t))) (Icc t₀ t₁) t)
    (horth : ∀ t ∈ Icc t₀ t₁, ⟪b t, lam t⟫_ℝ = 0) :
    lam t₀ = 0 := by
  refine ext_inner_right ℝ fun x₀ ↦ ?_
  obtain ⟨w, x, hw_cont, hx_cont, hx₀, hx₁, hx_deriv⟩ := hctrl x₀
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [← hx₀, hx₁]
  · let φ : ℝ → ℝ := fun t ↦ ⟪lam t, x t⟫_ℝ
    have hφ_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt φ 0 (Icc t₀ t₁) t := by
      intro t ht_mem
      have hd := HasDerivWithinAt.inner ℝ (hlam_deriv t ht_mem) (hx_deriv t ht_mem)
      have hzero : ⟪lam t, (A t).toEuclideanLin (x t) + w t • b t⟫_ℝ +
          ⟪-((A t)ᵀ.toEuclideanLin (lam t)), x t⟫_ℝ = 0 := by
        have hadj : ⟪(A t)ᵀ.toEuclideanLin (lam t), x t⟫_ℝ =
            ⟪lam t, (A t).toEuclideanLin (x t)⟫_ℝ := by
          rw [← matrixCLM_apply, ← matrixCLM_apply, ← adjoint_matrixCLM,
            ContinuousLinearMap.adjoint_inner_left]
        rw [inner_add_right, inner_smul_right, inner_neg_left, hadj,
          real_inner_comm (b t) (lam t), horth t ht_mem, mul_zero, add_zero, add_neg_cancel]
      rwa [hzero] at hd
    have h01 : φ t₀ = φ t₁ :=
      Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (r := t₀) (s := t₁))
        (fun t ht_mem ↦ (hφ_deriv t ht_mem).differentiableWithinAt)
        (fun t ht_mem ↦ by
          have huniq : UniqueDiffWithinAt ℝ (Icc t₀ t₁) t := uniqueDiffOn_Icc hlt t ht_mem
          have hderiv := (hφ_deriv t ht_mem).hasFDerivWithinAt
          rw [hderiv.fderivWithin huniq]
          ext; simp)
        (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    have hφ_eq : φ t₀ = 0 := by
      rw [h01]
      simp [φ, hx₁]
    simpa [φ, hx₀] using hφ_eq

end ComponentwiseControllability

end Papers.arxiv_2602_07851
