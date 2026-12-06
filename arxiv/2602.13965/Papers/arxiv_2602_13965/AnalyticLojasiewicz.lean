module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Son Pham, "The local minimality of
   differentiable functions", arXiv:2602.13965, https://arxiv.org/abs/2602.13965v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.LojasiewiczExponent
public import Papers.arxiv_2602_13965.TaylorFlatness

import PaperLib.Analysis.AnalyticOMinimality.AnalyticPowerField
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Real-Analytic Łojasiewicz Inequalities and Infinite-Flat Smooth Primitives

This module formalizes under standard Lean axioms two analytic ingredients required by Tien-Son
Pham, *"The local minimality of differentiable functions"*, `arXiv:2602.13965v1`:

1. **Bierstone–Milman real-analytic Łojasiewicz distance and gradient inequalities** on
   `EuclideanSpace ℝ (Fin n)`, proved via the geometric o-minimal structure
   `toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real` and Miller's power-law
   valuation theorem (`exists_unique_power_asymptotics_of_isPolynomiallyBounded` combined with
   `Real.isPolynomiallyBounded_restrictedAnalytic`).
2. **Smoothness (`C^∞`), infinite flatness, non-analyticity, and Taylor-vanishing properties** of
   Cauchy's flat smooth function `Real.cauchyFlatExp` and coordinate-power flat products on
   `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Real-analytic Łojasiewicz inequalities on `EuclideanSpace ℝ (Fin n)`**:
  - `Papers.arxiv_2602_13965.exists_analyticAt_zero_dist_lojasiewicz_nat_le`,
    `Papers.arxiv_2602_13965.exists_analyticAt_zero_dist_lojasiewicz_nat`,
    `Papers.arxiv_2602_13965.exists_analyticAt_zero_dist_lojasiewicz`: local zero-distance
    Łojasiewicz inequalities `c * Metric.infDist x {y ∈ Metric.closedBall xBar δ | G y = 0} ^ α ≤
    |G x|` (with natural exponent `N ≥ 1` and real exponent `α > 0`) for any real-analytic function
    `G` at `xBar` with `G xBar = 0`.
  - `Papers.arxiv_2602_13965.exists_analyticAt_gradient_lojasiewicz`,
    `Papers.arxiv_2602_13965.exists_analyticAt_gradient_lojasiewicz_rpow_and_nat`,
    `Papers.arxiv_2602_13965.exists_analyticAt_gradient_lojasiewicz_nat`,
    `Papers.arxiv_2602_13965.exists_analyticAt_gradient_lojasiewicz_of_isLocalMin`,
    `Papers.arxiv_2602_13965.exists_analyticAt_gradient_lojasiewicz_edist`: real-analytic
    gradient Łojasiewicz inequalities `c * Metric.infDist x «Σ» ^ α ≤ ‖gradient f x‖` and their
    degree-`r` (`r ≥ α + 1` / `m + 1 ≤ r`) and `edistToSet` consequences when
    `{x ∈ V | gradient f x = 0} ⊆ «Σ»`.
- **Smoothness, infinite flatness, and relative Taylor vanishing of `Real.cauchyFlatExp`**:
  - `Papers.arxiv_2602_13965.iteratedDeriv_cauchyFlatExp_zero`,
    `Papers.arxiv_2602_13965.contDiff_cauchyFlatExp`,
    `Papers.arxiv_2602_13965.not_analyticAt_cauchyFlatExp_zero`: `C^∞` regularity, vanishing of
    all iterated derivatives at `0`, and failure of `AnalyticAt` at `0` for `Real.cauchyFlatExp`.
  - `Papers.arxiv_2602_13965.taylorPoly_eq_zero_of_isLittleO`: general `o(‖y - z‖ ^ r)` criterion
    forcing `taylorPoly r f z` to vanish identically.
  - `Papers.arxiv_2602_13965.contDiff_cauchyFlatExp_comp_coord`,
    `Papers.arxiv_2602_13965.taylorPoly_cauchyFlatExp_comp_coord_eq_zero`,
    `Papers.arxiv_2602_13965.cauchyFlatExp_comp_coord_mem_flatPerturbSet`: smoothness, full
    Taylor vanishing along `{z | z i = 0}`, and `flatPerturbSet` membership for
    `x ↦ Real.cauchyFlatExp (x i)`.
  - `Papers.arxiv_2602_13965.taylorPoly_coord_pow_succ_mul_eq_zero`,
    `Papers.arxiv_2602_13965.coord_pow_succ_mul_mem_flatPerturbSet`,
    `Papers.arxiv_2602_13965.coord_pow_succ_mul_cauchyFlatExp_mem_flatPerturbSet`: vanishing of
    `taylorPoly r` along `{z | z i = 0}` and `flatPerturbSet` membership for products
    `y ↦ (y i) ^ (r + 1) * h y`.

## Source correspondence

- Section 1, Example 1.1(i) (lines 93–101): `contDiff_cauchyFlatExp`,
  `iteratedDeriv_cauchyFlatExp_zero`, `not_analyticAt_cauchyFlatExp_zero`,
  `taylorPoly_cauchyFlatExp_comp_coord_eq_zero`, `cauchyFlatExp_comp_coord_mem_flatPerturbSet`.
- Section 3, Remark 3.3(iii) (lines 436–441, citing Bierstone & Milman 1988):
  `exists_analyticAt_zero_dist_lojasiewicz`, `exists_analyticAt_zero_dist_lojasiewicz_nat`,
  `exists_analyticAt_gradient_lojasiewicz`, `exists_analyticAt_gradient_lojasiewicz_rpow_and_nat`,
  `exists_analyticAt_gradient_lojasiewicz_nat`,
  `exists_analyticAt_gradient_lojasiewicz_of_isLocalMin`,
  `exists_analyticAt_gradient_lojasiewicz_edist`.
- Section 3, Example 3.7(i) (lines 550–563): `taylorPoly_coord_pow_succ_mul_eq_zero`,
  `coord_pow_succ_mul_mem_flatPerturbSet`,
  `coord_pow_succ_mul_cauchyFlatExp_mem_flatPerturbSet`.
- Section 3, Example 3.7(ii) (lines 565–570): `contDiff_cauchyFlatExp_comp_coord`,
  `taylorPoly_cauchyFlatExp_comp_coord_eq_zero`, `cauchyFlatExp_comp_coord_mem_flatPerturbSet`.

## Formalization Notes

None.
-/

public section

open Filter Set Asymptotics Metric FirstOrder.Language Real.OMinimalStructure
open scoped Topology NNReal ContDiff InnerProductSpace ENNReal

namespace Papers.arxiv_2602_13965

/-! ### Part 1: Bierstone–Milman Real-Analytic Łojasiewicz Inequalities -/

private lemma toLp_mem_closedBall_iff_sum_sq_le {n : ℕ}
    (xBar : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (hδ : 0 ≤ δ) (u : Fin n → ℝ) :
    WithLp.toLp 2 u ∈ Metric.closedBall xBar δ ↔
      ∑ i : Fin n, (u i - xBar i) ^ 2 ≤ δ ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖WithLp.toLp 2 u - xBar‖ ^ 2 = ∑ i : Fin n, (u i - xBar i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [← hsq]
  exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
    fun h ↦ le_of_sq_le_sq h hδ⟩

private lemma isClosed_sublevel_on_compact {α : Type*} [TopologicalSpace α] [T2Space α]
    {E : Set α} (hE : IsCompact E) {f : α → ℝ} (hf : ContinuousOn f E) (c : ℝ) :
    IsCompact {u ∈ E | f u ≤ c} := by
  let S : Set α := {u ∈ E | f u ≤ c}
  have hsub : S ⊆ E := fun _ h ↦ h.1
  refine hE.of_isClosed_subset (closure_subset_iff_isClosed.mp fun x hx ↦ ?_) hsub
  have hxE : x ∈ E := hE.isClosed.closure_subset (closure_mono hsub hx)
  have hne : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact ⟨hxE, le_of_tendsto ((hf x hxE).mono hsub) (eventually_nhdsWithin_of_forall fun _ h ↦ h.2)⟩

private lemma isCompact_zeroLocus_on_compact {α : Type*} [TopologicalSpace α] [T2Space α]
    {E : Set α} (hE : IsCompact E) {f : α → ℝ} (hf : ContinuousOn f E)
    (hnn : ∀ u ∈ E, 0 ≤ f u) :
    IsCompact {u ∈ E | f u = 0} := by
  have heq : {u ∈ E | f u = 0} = {u ∈ E | f u ≤ 0} := by
    ext u
    exact ⟨fun ⟨hu, h0⟩ ↦ ⟨hu, h0.le⟩, fun ⟨hu, hle⟩ ↦ ⟨hu, le_antisymm hle (hnn u hu)⟩⟩
  rw [heq]
  exact isClosed_sublevel_on_compact hE hf 0

private lemma analyticAt_norm_gradient_sq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hf : AnalyticAt ℝ f xBar) :
    AnalyticAt ℝ (fun x ↦ ‖gradient f x‖ ^ 2) xBar := by
  have hcoord : ∀ i : Fin n,
      AnalyticAt ℝ (fun x ↦ (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) ^ 2) xBar := by
    intro i
    let ev_i : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
    exact ((ev_i.analyticAt (fderiv ℝ f xBar)).comp hf.fderiv).pow 2
  have hsum : ∀ s : Finset (Fin n),
      AnalyticAt ℝ (fun x ↦ ∑ i ∈ s, (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) ^ 2)
        xBar := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (analyticAt_const : AnalyticAt ℝ (fun _ ↦ (0 : ℝ)) xBar)
    | @insert a s ha ih =>
      have hadd := (hcoord a).add ih
      refine hadd.congr (Eventually.of_forall fun x ↦ ?_)
      simp [Finset.sum_insert ha]
  refine (hsum Finset.univ).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgi : (gradient f x) i = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
    calc (gradient f x) i
        = ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
            rw [EuclideanSpace.inner_single_right]; simp
      _ = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := inner_gradient_left
  rw [hgi]

/-- **Radius-bounded natural-exponent zero-distance Łojasiewicz inequality.**
For any real-analytic function `G : EuclideanSpace ℝ (Fin n) → ℝ` at `xBar` with `G xBar = 0` and
any radius bound `R > 0`, there exist `c > 0`, `δ > 0` with `δ ≤ R`, and `N : ℕ` with `1 ≤ N`
such that `c * Metric.infDist x {y ∈ Metric.closedBall xBar δ | G y = 0} ^ N ≤ |G x|` for all
`x ∈ Metric.closedBall xBar δ`. -/
theorem exists_analyticAt_zero_dist_lojasiewicz_nat_le {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hG : AnalyticAt ℝ G xBar) (hG0 : G xBar = 0) {R : ℝ} (hR : 0 < R) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ R ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ x ∈ Metric.closedBall xBar δ,
        c * Metric.infDist x {y ∈ Metric.closedBall xBar δ | G y = 0} ^ N ≤ |G x| := by
  let toEuc : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  let u₀ : Fin n → ℝ := fun i ↦ xBar i
  have htoEuc_u₀ : toEuc u₀ = xBar := by
    ext i; rfl
  let F : (Fin n → ℝ) → ℝ := fun u ↦ (G (toEuc u)) ^ 2
  have hF_an : AnalyticAt ℝ F u₀ := by
    have hg_an : AnalyticAt ℝ (fun u ↦ G (toEuc u)) u₀ := by
      rw [← htoEuc_u₀] at hG
      exact hG.comp (toEuc.analyticAt u₀)
    exact hg_an.pow 2
  have hF0 : F u₀ = 0 := by
    dsimp [F]
    rw [htoEuc_u₀, hG0, zero_pow two_ne_zero]
  have hF_nn : ∀ u, 0 ≤ F u := fun u ↦ sq_nonneg _
  obtain ⟨r₀, hr₀, hball_an⟩ := Metric.mem_nhds_iff.mp hF_an.eventually_analyticAt
  let δ : ℝ := min (min (r₀ / 2) (1 / 2)) R
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hr₀) (by norm_num)) hR
  have hδ_le_R : δ ≤ R := min_le_right _ _
  have hδ_le_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_r₀ : δ < r₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀)
  let aBox : Fin n → ℝ := fun i ↦ u₀ i - δ
  let bBox : Fin n → ℝ := fun i ↦ u₀ i + δ
  let B : Set (Fin n → ℝ) := Real.compactBox aBox bBox
  have hab : ∀ i : Fin n, aBox i < bBox i := fun i ↦ by dsimp [aBox, bBox]; linarith
  have hB_sub_ball : B ⊆ Metric.ball u₀ r₀ := fun u hu ↦ by
    rw [Real.mem_compactBox_iff] at hu
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀]
    intro i
    rw [Real.dist_eq, abs_lt]
    have hi := hu i
    dsimp [aBox, bBox] at hi
    exact ⟨by linarith, by linarith⟩
  have hF_on_ball : AnalyticOnNhd ℝ F (Metric.ball u₀ r₀) := fun y hy ↦ hball_an hy
  let D : Real.OMinimalStructure :=
    toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have hExp : D.IsExpansion Real.restrictedAnalyticFamily :=
    isExpansion_toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have hF_B : D.IsDefinableFun B F :=
    isDefinableFun_compactBox_of_analyticOnNhd hExp hab Metric.isOpen_ball hB_sub_ball hF_on_ball
  let E : Set (Fin n → ℝ) := {u : Fin n → ℝ | ∑ i : Fin n, (u i - u₀ i) ^ 2 ≤ δ ^ 2}
  have hEB : E ⊆ B := fun u hu ↦ by
    rw [Real.mem_compactBox_iff]
    intro i
    have hi_sq : (u i - u₀ i) ^ 2 ≤ δ ^ 2 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j - u₀ j)) (Finset.mem_univ i)).trans hu
    have hi_le := abs_le_of_sq_le_sq' hi_sq hδ_pos.le
    dsimp [aBox, bBox]
    exact ⟨by linarith [hi_le.1], by linarith [hi_le.2]⟩
  have hE_def : D.IsDefinable E := by
    let P_E : MvPolynomial (Fin n) ℝ :=
      ∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (u₀ i)) ^ 2
    refine (IsDefinable.poly_le D P_E (MvPolynomial.C (δ ^ 2))).of_eq (Set.ext fun u ↦ ?_)
    simp [E, P_E, map_sum, map_pow, map_sub]
  have hB_compact : IsCompact B := by
    dsimp only [B]
    rw [Real.compactBox_def]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hE_closed : IsClosed E :=
    isClosed_le (by fun_prop : Continuous fun u : Fin n → ℝ ↦ ∑ i : Fin n, (u i - u₀ i) ^ 2)
      continuous_const
  have hE_compact : IsCompact E := hB_compact.of_isClosed_subset hE_closed hEB
  have hu₀_E : u₀ ∈ E := by
    change ∑ i : Fin n, (u₀ i - u₀ i) ^ 2 ≤ δ ^ 2
    simp [sq_nonneg δ]
  have hF_cont_E : ContinuousOn F E :=
    hF_on_ball.continuousOn.mono (hEB.trans hB_sub_ball)
  have hF_E : D.IsDefinableFun E F := hF_B.mono hE_def hEB
  let Z : Set (Fin n → ℝ) := {u ∈ E | F u = 0}
  have hu₀_Z : u₀ ∈ Z := ⟨hu₀_E, hF0⟩
  have hZ_ne : Z.Nonempty := ⟨u₀, hu₀_Z⟩
  have hZ_compact : IsCompact Z :=
    isCompact_zeroLocus_on_compact hE_compact hF_cont_E (fun u _ ↦ hF_nn u)
  have hZ_def : D.IsDefinable Z :=
    IsDefinable.eq_fun hF_E (IsDefinableFun.const hE_def 0)
  let Z_euc : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ Metric.closedBall xBar δ | G y = 0}
  have hxBar_Zeuc : xBar ∈ Z_euc := ⟨Metric.mem_closedBall_self hδ_pos.le, hG0⟩
  have hZeuc_ne : Z_euc.Nonempty := ⟨xBar, hxBar_Zeuc⟩
  have hZeuc_eq_image : toEuc '' Z = Z_euc := by
    ext y
    constructor
    · rintro ⟨u, ⟨huE, hFu⟩, rfl⟩
      have hy_cb : toEuc u ∈ Metric.closedBall xBar δ :=
        (toLp_mem_closedBall_iff_sum_sq_le xBar δ hδ_pos.le u).mpr huE
      exact ⟨hy_cb, sq_eq_zero_iff.mp hFu⟩
    · rintro ⟨hy_cb, hGy⟩
      refine ⟨fun i ↦ y i, ⟨?_, ?_⟩, ?_⟩
      · exact (toLp_mem_closedBall_iff_sum_sq_le xBar δ hδ_pos.le (fun i ↦ y i)).mp hy_cb
      · dsimp [F]
        have hy_eq : toEuc (fun i ↦ y i) = y := by ext i; rfl
        rw [hy_eq, hGy, zero_pow two_ne_zero]
      · ext i; rfl
  let dSq : (Fin n → ℝ) → ℝ := fun u ↦ Metric.infDist (toEuc u) Z_euc ^ 2
  have hdSq_cont : Continuous dSq :=
    ((Metric.continuous_infDist_pt Z_euc).comp toEuc.continuous).pow 2
  have hdSq_nn : ∀ u, 0 ≤ dSq u := fun u ↦ sq_nonneg _
  have hdSq_u₀ : dSq u₀ = 0 := by
    dsimp [dSq]
    rw [htoEuc_u₀, Metric.infDist_zero_of_mem hxBar_Zeuc, zero_pow two_ne_zero]
  have hdSq_iff : ∀ (u : Fin n → ℝ) (y : ℝ),
      y = dSq u ↔
        (∃ z ∈ Z, ∑ i : Fin n, (u i - z i) ^ 2 = y) ∧
        (∀ z ∈ Z, y ≤ ∑ i : Fin n, (u i - z i) ^ 2) := by
    intro u y
    have hdist_sq : ∀ z : Fin n → ℝ,
        dist (toEuc u) (toEuc z) ^ 2 = ∑ i : Fin n, (u i - z i) ^ 2 := fun z ↦ by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      rfl
    have hcont_z : ContinuousOn (fun z : Fin n → ℝ ↦ ∑ i : Fin n, (u i - z i) ^ 2) Z :=
      (by fun_prop : Continuous fun z : Fin n → ℝ ↦ ∑ i : Fin n, (u i - z i) ^ 2).continuousOn
    obtain ⟨z₀, hz₀Z, hz₀_min⟩ := hZ_compact.exists_isMinOn hZ_ne hcont_z
    have hdSq_eq : dSq u = ∑ i : Fin n, (u i - z₀ i) ^ 2 := by
      apply le_antisymm
      · have hz₀_mem : toEuc z₀ ∈ Z_euc := hZeuc_eq_image ▸ ⟨z₀, hz₀Z, rfl⟩
        have hle : Metric.infDist (toEuc u) Z_euc ≤ dist (toEuc u) (toEuc z₀) :=
          Metric.infDist_le_dist_of_mem hz₀_mem
        exact (pow_le_pow_left₀ Metric.infDist_nonneg hle 2).trans_eq (hdist_sq z₀)
      · have hle_inf : dist (toEuc u) (toEuc z₀) ≤ Metric.infDist (toEuc u) Z_euc := by
          refine (Metric.le_infDist hZeuc_ne).mpr fun w hw ↦ ?_
          rw [← hZeuc_eq_image] at hw
          obtain ⟨z, hzZ, rfl⟩ := hw
          have hsq_le : dist (toEuc u) (toEuc z₀) ^ 2 ≤ dist (toEuc u) (toEuc z) ^ 2 := by
            rw [hdist_sq z₀, hdist_sq z]
            exact hz₀_min hzZ
          exact le_of_sq_le_sq hsq_le dist_nonneg
        exact (hdist_sq z₀).symm.trans_le (pow_le_pow_left₀ dist_nonneg hle_inf 2)
    constructor
    · rintro rfl
      exact ⟨⟨z₀, hz₀Z, hdSq_eq.symm⟩, fun z hz ↦ hdSq_eq ▸ hz₀_min hz⟩
    · rintro ⟨⟨z₁, hz₁Z, rfl⟩, hall⟩
      exact le_antisymm (hdSq_eq ▸ hall z₀ hz₀Z) (hdSq_eq ▸ hz₀_min hz₁Z)
  have hdSq_def : D.IsDefinableFun E dSq := by
    rw [isDefinableFun_iff]
    let P_dist : MvPolynomial (Fin ((n + 1) + n)) ℝ :=
      ∑ i : Fin n,
        (MvPolynomial.X (Fin.castAdd n i.castSucc) - MvPolynomial.X (Fin.natAdd (n + 1) i)) ^ 2
    let P_y : MvPolynomial (Fin ((n + 1) + n)) ℝ :=
      MvPolynomial.X (Fin.castAdd n (Fin.last n))
    have hZ_right : D.IsDefinable {q : Fin ((n + 1) + n) → ℝ | splitRight q ∈ Z} :=
      hZ_def.preimage_splitRight
    have hex : D.IsDefinable {w : Fin (n + 1) → ℝ |
        ∃ z : Fin n → ℝ, z ∈ Z ∧ ∑ i : Fin n, (Fin.init w i - z i) ^ 2 = w (Fin.last n)} := by
      refine (hZ_right.inter (IsDefinable.poly_zero D (P_dist - P_y))).exists_append.of_eq
        (Set.ext fun w ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff, splitRight_append, P_dist, P_y,
        map_sub, map_sum, map_pow, MvPolynomial.eval_X, Fin.append_left, Fin.append_right,
        sub_eq_zero]
      rfl
    have hall : D.IsDefinable {w : Fin (n + 1) → ℝ |
        ∀ z : Fin n → ℝ, z ∈ Z → w (Fin.last n) ≤ ∑ i : Fin n, (Fin.init w i - z i) ^ 2} := by
      refine (hZ_right.compl.union (IsDefinable.poly_le D P_y P_dist)).forall_append.of_eq
        (Set.ext fun w ↦ ?_)
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, splitRight_append, P_dist, P_y,
        map_sum, map_pow, map_sub, MvPolynomial.eval_X, Fin.append_left, Fin.append_right,
        or_iff_not_imp_left, not_not]
      rfl
    refine ((hE_def.preimage_coord Fin.castSucc).inter (hex.inter hall)).of_eq (Set.ext fun w ↦ ?_)
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact and_congr_right fun _ ↦ (hdSq_iff (Fin.init w) (w (Fin.last n))).symm
  let K : ℝ → Set (Fin n → ℝ) := fun t ↦ {u ∈ E | t * F u ≤ 1}
  have hK_ne : ∀ t : ℝ, (K t).Nonempty := fun t ↦
    ⟨u₀, hu₀_E, by rw [hF0, mul_zero]; exact zero_le_one⟩
  have hK_compact : ∀ t : ℝ, IsCompact (K t) := fun t ↦
    isClosed_sublevel_on_compact hE_compact (continuousOn_const.mul hF_cont_E) 1
  let φ : ℝ → ℝ := fun t ↦ sSup (dSq '' K t)
  have hφ_iff : ∀ (t y : ℝ),
      y = φ t ↔
        (∃ u ∈ E, t * F u ≤ 1 ∧ dSq u = y) ∧
        (∀ u ∈ E, t * F u ≤ 1 → dSq u ≤ y) := by
    intro t y
    obtain ⟨u_max, hu_max, hmax⟩ :=
      (hK_compact t).exists_isMaxOn (hK_ne t) hdSq_cont.continuousOn
    have hbdd : BddAbove (dSq '' K t) := ((hK_compact t).image hdSq_cont).bddAbove
    have hφ_eq : φ t = dSq u_max := by
      apply le_antisymm
      · exact csSup_le ((hK_ne t).image dSq) (by rintro _ ⟨u, hu, rfl⟩; exact hmax hu)
      · exact le_csSup hbdd ⟨u_max, hu_max, rfl⟩
    constructor
    · rintro rfl
      exact ⟨⟨u_max, hu_max.1, hu_max.2, hφ_eq.symm⟩,
        fun u huE hle ↦ hφ_eq ▸ hmax ⟨huE, hle⟩⟩
    · rintro ⟨⟨u₁, hu₁E, hle₁, rfl⟩, hall⟩
      exact le_antisymm (hφ_eq ▸ hmax ⟨hu₁E, hle₁⟩) (hφ_eq ▸ hall u_max hu_max.1 hu_max.2)
  have hφ_mem_le : ∀ {t : ℝ} {u : Fin n → ℝ}, u ∈ K t → dSq u ≤ φ t := by
    intro t u hu
    exact ((hφ_iff t (φ t)).mp rfl).2 u hu.1 hu.2
  have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦
    hdSq_u₀ ▸ hφ_mem_le ⟨hu₀_E, by rw [hF0, mul_zero]; exact zero_le_one⟩
  have hφ_ev : D.IsEventuallyDefinableFun φ := by
    rw [isEventuallyDefinableFun_iff]
    refine ⟨0, ?_⟩
    have hdomQ : D.IsDefinable {q : Fin (2 + n) → ℝ | splitRight q ∈ E} :=
      hE_def.preimage_splitRight
    have hmap_u : D.IsDefinableMap {q : Fin (2 + n) → ℝ | splitRight q ∈ E} splitRight :=
      ⟨hdomQ, fun j ↦ IsDefinableFun.proj hdomQ (Fin.natAdd 2 j)⟩
    have hf_t := IsDefinableFun.proj hdomQ (Fin.castAdd n 0)
    have hf_y := IsDefinableFun.proj hdomQ (Fin.castAdd n 1)
    have hf_F := hF_E.comp_map hmap_u (fun _ h ↦ h)
    have hf_dSq := hdSq_def.comp_map hmap_u (fun _ h ↦ h)
    let Q_K : Set (Fin (2 + n) → ℝ) :=
      {q | splitRight q ∈ E ∧ q (Fin.castAdd n 0) * F (splitRight q) ≤ 1}
    have hQ_K : D.IsDefinable Q_K :=
      IsDefinable.le_fun (hf_t.mul hf_F) (IsDefinableFun.const hdomQ 1)
    have hQ_eq : D.IsDefinable
        {q : Fin (2 + n) → ℝ | splitRight q ∈ E ∧ dSq (splitRight q) = q (Fin.castAdd n 1)} :=
      IsDefinable.eq_fun hf_dSq hf_y
    have hQ_le : D.IsDefinable
        {q : Fin (2 + n) → ℝ | splitRight q ∈ E ∧ dSq (splitRight q) ≤ q (Fin.castAdd n 1)} :=
      IsDefinable.le_fun hf_dSq hf_y
    have hex_w : D.IsDefinable {w : Fin 2 → ℝ |
        ∃ u : Fin n → ℝ, u ∈ E ∧ w 0 * F u ≤ 1 ∧ dSq u = w 1} := by
      refine (hQ_K.inter hQ_eq).exists_append.of_eq (Set.ext fun w ↦ ?_)
      simp only [Q_K, mem_ofPred_eq, mem_inter_iff, splitRight_append, Fin.append_left]
      exact exists_congr fun _ ↦ ⟨fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h1, h3⟩⟩
    have hall_w : D.IsDefinable {w : Fin 2 → ℝ |
        ∀ u : Fin n → ℝ, u ∈ E → w 0 * F u ≤ 1 → dSq u ≤ w 1} := by
      refine (hQ_K.compl.union hQ_le).forall_append.of_eq (Set.ext fun w ↦ ?_)
      simp only [Q_K, mem_ofPred_eq, mem_union, mem_compl_iff, splitRight_append,
        Fin.append_left]
      refine forall_congr' fun u ↦ ?_
      tauto
    have hgraph_univ : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ φ (x 0)) := by
      rw [isDefinableFun_iff]
      refine (hex_w.inter hall_w).of_eq (Set.ext fun w ↦ ?_)
      simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, true_and, Fin.init,
        Fin.castSucc_zero, show (Fin.last 1 : Fin 2) = 1 from rfl]
      exact (hφ_iff (w 0) (w 1)).symm
    exact hgraph_univ.mono (IsDefinable.const_lt_coord D 0 0) (subset_univ _)
  have hφ_tendsto_zero : Tendsto φ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C_ε : Set (Fin n → ℝ) := E ∩ {u | ε ≤ dSq u}
    have hC_compact : IsCompact C_ε :=
      hE_compact.inter_right (isClosed_le continuous_const hdSq_cont)
    by_cases hC_ne : C_ε.Nonempty
    · obtain ⟨u_star, hu_star, hu_min⟩ :=
        hC_compact.exists_isMinOn hC_ne (hF_cont_E.mono inter_subset_left)
      have hFu_pos : 0 < F u_star := by
        rcases eq_or_lt_of_le (hF_nn u_star) with h0 | hpos
        · exfalso
          have hz_mem : toEuc u_star ∈ Z_euc :=
            hZeuc_eq_image ▸ ⟨u_star, ⟨hu_star.1, h0.symm⟩, rfl⟩
          have hd0 : dSq u_star = 0 := by
            dsimp [dSq]
            rw [Metric.infDist_zero_of_mem hz_mem, zero_pow two_ne_zero]
          have hε_le : ε ≤ dSq u_star := hu_star.2
          linarith
        · exact hpos
      refine ⟨(F u_star)⁻¹ + 1, fun t ht ↦ ?_⟩
      obtain ⟨⟨u_m, hu_mE, htm_le, hdm_eq⟩, _⟩ := (hφ_iff t (φ t)).mp rfl
      have hlt_ε : dSq u_m < ε := by
        by_contra hge
        have hu_mC : u_m ∈ C_ε := ⟨hu_mE, not_lt.mp hge⟩
        have hF_ge : F u_star ≤ F u_m := hu_min hu_mC
        have ht_gt : (F u_star)⁻¹ < t := by linarith
        have hmul_gt : 1 < t * F u_m := by
          calc (1 : ℝ) = (F u_star)⁻¹ * F u_star := (inv_mul_cancel₀ hFu_pos.ne').symm
            _ < t * F u_star := mul_lt_mul_of_pos_right ht_gt hFu_pos
            _ ≤ t * F u_m :=
              mul_le_mul_of_nonneg_left hF_ge (le_trans (inv_nonneg.mpr hFu_pos.le) ht_gt.le)
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ_nn t), ← hdm_eq]
      exact hlt_ε
    · refine ⟨1, fun t _ ↦ ?_⟩
      obtain ⟨⟨u_m, hu_mE, _, hdm_eq⟩, _⟩ := (hφ_iff t (φ t)).mp rfl
      have hlt_ε : dSq u_m < ε := by
        by_contra hge
        exact hC_ne ⟨u_m, hu_mE, not_lt.mp hge⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ_nn t), ← hdm_eq]
      exact hlt_ε
  have hd_le_one : ∀ u ∈ E, Metric.infDist (toEuc u) Z_euc ≤ 1 := fun u huE ↦ by
    have hcb : toEuc u ∈ Metric.closedBall xBar δ :=
      (toLp_mem_closedBall_iff_sum_sq_le xBar δ hδ_pos.le u).mpr huE
    calc Metric.infDist (toEuc u) Z_euc
        ≤ dist (toEuc u) xBar := Metric.infDist_le_dist_of_mem hxBar_Zeuc
      _ ≤ δ := Metric.mem_closedBall.mp hcb
      _ ≤ 1 := hδ_le_half.trans (by norm_num)
  by_cases hex0 : ∃ t₀ > (0 : ℝ), φ t₀ = 0
  · obtain ⟨t₀, ht₀_pos, hφ_t₀⟩ := hex0
    let c : ℝ := (Real.sqrt t₀)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr ht₀_pos)
    refine ⟨c, hc_pos, δ, hδ_pos, hδ_le_R, 1, le_rfl, fun x hx ↦ ?_⟩
    let u : Fin n → ℝ := fun i ↦ x i
    have hx_eq : toEuc u = x := by ext i; rfl
    have hlp_eq : WithLp.toLp 2 u = x := by ext i; rfl
    have huE : u ∈ E := (toLp_mem_closedBall_iff_sum_sq_le xBar δ hδ_pos.le u).mp (hlp_eq.symm ▸ hx)
    have hd_sq_le : dSq u ≤ t₀ * F u := by
      by_cases hle : t₀ * F u ≤ 1
      · have h0 : dSq u ≤ 0 := hφ_t₀ ▸ hφ_mem_le ⟨huE, hle⟩
        exact h0.trans (mul_nonneg ht₀_pos.le (hF_nn u))
      · push Not at hle
        have hd1 : dSq u ≤ 1 := by
          dsimp [dSq]
          exact (pow_le_one₀ Metric.infDist_nonneg (hd_le_one u huE))
        exact hd1.trans hle.le
    have hsq_ineq :
        Metric.infDist x Z_euc ^ 2 ≤ (Real.sqrt t₀ * |G x|) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht₀_pos.le, sq_abs]
      simpa [dSq, F, hx_eq] using hd_sq_le
    have hlin : Metric.infDist x Z_euc ≤ Real.sqrt t₀ * |G x| :=
      le_of_sq_le_sq hsq_ineq (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    rw [pow_one]
    exact (inv_mul_le_iff₀ (Real.sqrt_pos.mpr ht₀_pos)).mpr hlin
  · push Not at hex0
    have hφ_pos : ∀ t > (0 : ℝ), 0 < φ t := fun t ht ↦
      lt_of_le_of_ne (hφ_nn t) (hex0 t ht).symm
    have hφ_ev_ne : ∀ᶠ t in atTop, φ t ≠ 0 :=
      (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hφ_pos t ht).ne'
    obtain ⟨_, _, _, _, _, e_φ, ⟨c_φ, ⟨_, hc_φ_ne, hφ_pow, _, _⟩, _⟩, _⟩ :=
      exists_unique_power_asymptotics_of_isPolynomiallyBounded
        Real.isPolynomiallyBounded_restrictedAnalytic hφ_ev hφ_ev_ne
    have he_φ_neg : e_φ < 0 := by
      by_contra hge
      have hnn : 0 ≤ e_φ := not_lt.mp hge
      rcases eq_or_lt_of_le hnn with rfl | hpos
      · have h1 : Tendsto (fun t ↦ φ t * t ^ (-(0 : ℝ))) atTop (𝓝 0) := by
          simpa using hφ_tendsto_zero
        exact hc_φ_ne (tendsto_nhds_unique hφ_pow h1)
      · have hrpow0 : Tendsto (fun t : ℝ ↦ t ^ (-e_φ)) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop hpos
        have hprod0 : Tendsto (fun t ↦ φ t * t ^ (-e_φ)) atTop (𝓝 (0 * 0)) :=
          hφ_tendsto_zero.mul hrpow0
        rw [zero_mul] at hprod0
        exact hc_φ_ne (tendsto_nhds_unique hφ_pow hprod0)
    let β : ℝ := -e_φ
    have hβ_pos : 0 < β := neg_pos.mpr he_φ_neg
    let C₀ : ℝ := |c_φ| + 1
    have hC₀_pos : 0 < C₀ := by positivity
    have hev_le : ∀ᶠ t in atTop, φ t * t ^ β ≤ C₀ := by
      have hlt_C₀ : c_φ < C₀ := (le_abs_self c_φ).trans_lt (lt_add_one _)
      exact (hφ_pow.eventually (Iio_mem_nhds hlt_C₀)).mono fun _ h ↦ h.le
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev_le
    let T₀ : ℝ := max T₁ 1
    have hT₀_ge_one : 1 ≤ T₀ := le_max_right _ _
    have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀_ge_one
    let M : ℕ := Nat.ceil β⁻¹ + 1
    have hM_ge_one : 1 ≤ M := Nat.succ_pos _
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hinv_le_β : (M : ℝ)⁻¹ ≤ β := by
      have hceil : β⁻¹ < (M : ℝ) := by
        dsimp [M]
        push_cast
        exact (Nat.le_ceil β⁻¹).trans_lt (lt_add_one _)
      have hinv := inv_strictAnti₀ (inv_pos.mpr hβ_pos) hceil
      rw [inv_inv] at hinv
      exact hinv.le
    have hφ_pow_bound : ∀ t ≥ T₀, (φ t) ^ M ≤ C₀ ^ M * t⁻¹ := fun t ht ↦ by
      have ht_ge_one : 1 ≤ t := hT₀_ge_one.trans ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge_one
      have hmul_le : φ t * t ^ β ≤ C₀ := hT₁ t ((le_max_left T₁ 1).trans ht)
      have hφ_le_β : φ t ≤ C₀ * t ^ (-β) := by
        have hpos_β : 0 < t ^ β := Real.rpow_pos_of_pos ht_pos β
        calc φ t = (φ t * t ^ β) * (t ^ β)⁻¹ := by field_simp [hpos_β.ne']
          _ ≤ C₀ * (t ^ β)⁻¹ := mul_le_mul_of_nonneg_right hmul_le (inv_nonneg.mpr hpos_β.le)
          _ = C₀ * t ^ (-β) := by rw [← Real.rpow_neg ht_pos.le β]
      have hrpow_le : t ^ (-β) ≤ t ^ (-(M : ℝ)⁻¹) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge_one (neg_le_neg hinv_le_β)
      have hφ_le_M : φ t ≤ C₀ * t ^ (-(M : ℝ)⁻¹) :=
        hφ_le_β.trans (mul_le_mul_of_nonneg_left hrpow_le hC₀_pos.le)
      calc (φ t) ^ M
          ≤ (C₀ * t ^ (-(M : ℝ)⁻¹)) ^ M := pow_le_pow_left₀ (hφ_nn t) hφ_le_M M
        _ = C₀ ^ M * (t ^ (-(M : ℝ)⁻¹)) ^ M := mul_pow _ _ M
        _ = C₀ ^ M * t⁻¹ := by
            rw [← Real.rpow_natCast (t ^ _) M, ← Real.rpow_mul ht_pos.le,
              neg_mul, inv_mul_cancel₀ hM_pos.ne', Real.rpow_neg_one]
    let K_const : ℝ := max (C₀ ^ M) T₀
    have hK_pos : 0 < K_const := hT₀_pos.trans_le (le_max_right _ _)
    let c : ℝ := (Real.sqrt K_const)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hK_pos)
    refine ⟨c, hc_pos, δ, hδ_pos, hδ_le_R, M, hM_ge_one, fun x hx ↦ ?_⟩
    let u : Fin n → ℝ := fun i ↦ x i
    have hx_eq : toEuc u = x := by ext i; rfl
    have hlp_eq : WithLp.toLp 2 u = x := by ext i; rfl
    have huE : u ∈ E := (toLp_mem_closedBall_iff_sum_sq_le xBar δ hδ_pos.le u).mp (hlp_eq.symm ▸ hx)
    have hd_pow_le : (dSq u) ^ M ≤ K_const * F u := by
      rcases eq_or_lt_of_le (hF_nn u) with hFu0 | hFu_pos
      · have hz_mem : toEuc u ∈ Z_euc := hZeuc_eq_image ▸ ⟨u, ⟨huE, hFu0.symm⟩, rfl⟩
        have hd0 : dSq u = 0 := by
          dsimp [dSq]
          rw [Metric.infDist_zero_of_mem hz_mem, zero_pow two_ne_zero]
        rw [hd0, zero_pow (Nat.ne_of_gt hM_ge_one), ← hFu0, mul_zero]
      · by_cases hFu_small : F u ≤ T₀⁻¹
        · have ht_ge : T₀ ≤ (F u)⁻¹ := by
            have := inv_anti₀ hFu_pos hFu_small
            rwa [inv_inv] at this
          have huK : u ∈ K (F u)⁻¹ := ⟨huE, by rw [inv_mul_cancel₀ hFu_pos.ne']⟩
          have hd_le_φ : dSq u ≤ φ (F u)⁻¹ := hφ_mem_le huK
          calc (dSq u) ^ M
              ≤ (φ (F u)⁻¹) ^ M := pow_le_pow_left₀ (hdSq_nn u) hd_le_φ M
            _ ≤ C₀ ^ M * ((F u)⁻¹)⁻¹ := hφ_pow_bound (F u)⁻¹ ht_ge
            _ = C₀ ^ M * F u := by rw [inv_inv]
            _ ≤ K_const * F u := mul_le_mul_of_nonneg_right (le_max_left _ _) hFu_pos.le
        · push Not at hFu_small
          have hd1 : (dSq u) ^ M ≤ 1 := by
            have hdSq1 : dSq u ≤ 1 := pow_le_one₀ Metric.infDist_nonneg (hd_le_one u huE)
            exact pow_le_one₀ (hdSq_nn u) hdSq1
          have h1_lt : 1 < T₀ * F u := by
            calc (1 : ℝ) = T₀ * T₀⁻¹ := (mul_inv_cancel₀ hT₀_pos.ne').symm
              _ < T₀ * F u := mul_lt_mul_of_pos_left hFu_small hT₀_pos
          exact hd1.trans (h1_lt.le.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hFu_pos.le))
    have hsq_ineq :
        (Metric.infDist x Z_euc ^ M) ^ 2 ≤ (Real.sqrt K_const * |G x|) ^ 2 := by
      have hlhs : (Metric.infDist x Z_euc ^ M) ^ 2 = (dSq u) ^ M := by
        dsimp [dSq]
        rw [hx_eq, ← pow_mul, ← pow_mul, mul_comm]
      rw [hlhs, mul_pow, Real.sq_sqrt hK_pos.le, sq_abs]
      simpa [F, hx_eq] using hd_pow_le
    have hlin : Metric.infDist x Z_euc ^ M ≤ Real.sqrt K_const * |G x| :=
      le_of_sq_le_sq hsq_ineq (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    exact (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hK_pos)).mpr hlin

/-- **Natural-exponent zero-distance Łojasiewicz inequality for real-analytic functions.**
For any real-analytic function `G : EuclideanSpace ℝ (Fin n) → ℝ` at `xBar` with `G xBar = 0`,
there exist `c > 0`, `δ > 0`, and `N : ℕ` (`1 ≤ N`) such that
`c * Metric.infDist x {y ∈ Metric.closedBall xBar δ | G y = 0} ^ N ≤ |G x|` for all
`x ∈ Metric.closedBall xBar δ`. -/
theorem exists_analyticAt_zero_dist_lojasiewicz_nat {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hG : AnalyticAt ℝ G xBar) (hG0 : G xBar = 0) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ N : ℕ, 1 ≤ N ∧
      ∀ x ∈ Metric.closedBall xBar δ,
        c * Metric.infDist x {y ∈ Metric.closedBall xBar δ | G y = 0} ^ N ≤ |G x| := by
  obtain ⟨c, hc, δ, hδ, _, N, hN, hbd⟩ :=
    exists_analyticAt_zero_dist_lojasiewicz_nat_le hG hG0 zero_lt_one
  exact ⟨c, hc, δ, hδ, N, hN, hbd⟩

/-- **Real-exponent zero-distance Łojasiewicz inequality for real-analytic functions.**
For any real-analytic function `G : EuclideanSpace ℝ (Fin n) → ℝ` at `xBar` with `G xBar = 0`,
there exist `c > 0`, `δ > 0`, and `α > 0` such that
`c * Metric.infDist x {y ∈ Metric.closedBall xBar δ | G y = 0} ^ α ≤ |G x|` for all
`x ∈ Metric.closedBall xBar δ`. -/
theorem exists_analyticAt_zero_dist_lojasiewicz {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hG : AnalyticAt ℝ G xBar) (hG0 : G xBar = 0) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ,
        c * Metric.infDist x {y ∈ Metric.closedBall xBar δ | G y = 0} ^ α ≤ |G x| := by
  obtain ⟨c, hc, δ, hδ, N, hN, hbd⟩ := exists_analyticAt_zero_dist_lojasiewicz_nat hG hG0
  refine ⟨c, hc, δ, hδ, (N : ℝ), by positivity, fun x hx ↦ ?_⟩
  rw [Real.rpow_natCast]
  exact hbd x hx

private lemma exists_analyticAt_gradient_lojasiewicz_of_grad_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {V «Σ» : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticAt ℝ f xBar) (hgrad0 : gradient f xBar = 0) (hV : V ∈ 𝓝 xBar)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ N : ℕ, 1 ≤ N ∧
      (∀ x ∈ Metric.closedBall xBar δ,
        c * Metric.infDist x «Σ» ^ ((N : ℝ) / 2) ≤ ‖gradient f x‖) ∧
      (∀ r : ℕ, (N : ℝ) / 2 + 1 ≤ (r : ℝ) → ∀ x ∈ Metric.closedBall xBar δ,
        c * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖) := by
  obtain ⟨r_V, hr_V, hball_V⟩ := Metric.mem_nhds_iff.mp hV
  let R : ℝ := min (r_V / 2) (1 / 2)
  have hR_pos : 0 < R := lt_min (half_pos hr_V) (by norm_num)
  have hG_an : AnalyticAt ℝ (fun x ↦ ‖gradient f x‖ ^ 2) xBar :=
    analyticAt_norm_gradient_sq hf
  have hG0 : ‖gradient f xBar‖ ^ 2 = 0 := by rw [hgrad0, norm_zero, zero_pow two_ne_zero]
  obtain ⟨c₀, hc₀, δ, hδ, hδ_le_R, N, hN, hbd⟩ :=
    exists_analyticAt_zero_dist_lojasiewicz_nat_le hG_an hG0 hR_pos
  have hcb_V : Metric.closedBall xBar δ ⊆ V :=
    (Metric.closedBall_subset_ball
      (hδ_le_R.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_V)))).trans hball_V
  have hδ_le_one : δ ≤ 1 := hδ_le_R.trans ((min_le_right _ _).trans (by norm_num))
  let Z_δ : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ Metric.closedBall xBar δ | ‖gradient f y‖ ^ 2 = 0}
  have hxBar_Zδ : xBar ∈ Z_δ := ⟨Metric.mem_closedBall_self hδ.le, hG0⟩
  have hZδ_sub : Z_δ ⊆ «Σ» := fun y ⟨hy_cb, hy0⟩ ↦
    hcrit ⟨hcb_V hy_cb, norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)⟩
  have hxBar_S : xBar ∈ «Σ» := hZδ_sub hxBar_Zδ
  let c : ℝ := Real.sqrt c₀
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hc₀
  let α : ℝ := (N : ℝ) / 2
  have hmain : ∀ x ∈ Metric.closedBall xBar δ,
      c * Metric.infDist x «Σ» ^ α ≤ ‖gradient f x‖ := fun x hx ↦ by
    have hd_le : Metric.infDist x «Σ» ≤ Metric.infDist x Z_δ :=
      Metric.infDist_le_infDist_of_subset hZδ_sub ⟨xBar, hxBar_Zδ⟩
    have hd_pow : Metric.infDist x «Σ» ^ N ≤ Metric.infDist x Z_δ ^ N :=
      pow_le_pow_left₀ Metric.infDist_nonneg hd_le N
    have hsq_bd : c₀ * Metric.infDist x «Σ» ^ N ≤ ‖gradient f x‖ ^ 2 := by
      calc c₀ * Metric.infDist x «Σ» ^ N
          ≤ c₀ * Metric.infDist x Z_δ ^ N := mul_le_mul_of_nonneg_left hd_pow hc₀.le
        _ ≤ |‖gradient f x‖ ^ 2| := hbd x hx
        _ = ‖gradient f x‖ ^ 2 := abs_of_nonneg (sq_nonneg _)
    have hlhs_sq : (c * Metric.infDist x «Σ» ^ α) ^ 2 = c₀ * Metric.infDist x «Σ» ^ N := by
      rw [mul_pow, Real.sq_sqrt hc₀.le, ← Real.rpow_natCast (_ ^ α) 2,
        ← Real.rpow_mul Metric.infDist_nonneg]
      have hexp : α * ((2 : ℕ) : ℝ) = (N : ℝ) := by dsimp [α]; ring
      rw [hexp, Real.rpow_natCast]
    exact le_of_sq_le_sq (hlhs_sq ▸ hsq_bd) (norm_nonneg _)
  refine ⟨c, hc_pos, δ, hδ, N, hN, hmain, fun r hr x hx ↦ ?_⟩
  have hN2_pos : (0 : ℝ) < (N : ℝ) / 2 := by positivity
  have hr_ge2 : 2 ≤ r := by
    have h1 : (1 : ℝ) < (r : ℝ) := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast h1)
  have hr1_pos : 1 ≤ r - 1 := by omega
  have hexp_ge : α ≤ ((r - 1 : ℕ) : ℝ) := by
    dsimp [α]
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    linarith
  have hd_le_one : Metric.infDist x «Σ» ≤ 1 := by
    calc Metric.infDist x «Σ»
        ≤ dist x xBar := Metric.infDist_le_dist_of_mem hxBar_S
      _ ≤ δ := Metric.mem_closedBall.mp hx
      _ ≤ 1 := hδ_le_one
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := «Σ»)) with hd0 | hd_pos
  · rw [← hd0, zero_pow (Nat.ne_of_gt hr1_pos), mul_zero]
    exact norm_nonneg _
  · have hrpow_le : Metric.infDist x «Σ» ^ (r - 1) ≤ Metric.infDist x «Σ» ^ α := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le_one hexp_ge
    exact (mul_le_mul_of_nonneg_left hrpow_le hc_pos.le).trans (hmain x hx)

/-- **Combined real-analytic gradient Łojasiewicz inequality and degree-`r` specialization.**
If `f : EuclideanSpace ℝ (Fin n) → ℝ` is real-analytic at `xBar`, `V ∈ 𝓝 xBar`, and
`{x ∈ V | gradient f x = 0} ⊆ «Σ»`, then there exist positive constants `c, δ, α > 0` such that
`c * Metric.infDist x «Σ» ^ α ≤ ‖gradient f x‖` on `Metric.closedBall xBar δ`, and consequently
for every natural degree `r : ℕ` with `α + 1 ≤ (r : ℝ)`, there exist `c' > 0` and `δ' > 0` with
`c' * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖` on `Metric.closedBall xBar δ'`. -/
theorem exists_analyticAt_gradient_lojasiewicz_rpow_and_nat {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {V «Σ» : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticAt ℝ f xBar) (hV : V ∈ 𝓝 xBar)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ α > (0 : ℝ),
      (∀ x ∈ Metric.closedBall xBar δ, c * Metric.infDist x «Σ» ^ α ≤ ‖gradient f x‖) ∧
      (∀ r : ℕ, α + 1 ≤ (r : ℝ) → ∃ c' > (0 : ℝ), ∃ δ' > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xBar δ', c' * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖) := by
  by_cases hgrad0 : gradient f xBar = 0
  · obtain ⟨c, hc, δ, hδ, N, hN, hmain, hdeg⟩ :=
      exists_analyticAt_gradient_lojasiewicz_of_grad_eq_zero hf hgrad0 hV hcrit
    exact ⟨c, hc, δ, hδ, (N : ℝ) / 2, by positivity, hmain, fun r hr ↦ ⟨c, hc, δ, hδ, hdeg r hr⟩⟩
  · have hcont : ContinuousAt (fun x ↦ ‖gradient f x‖) xBar := by
      have hgrad_cont : ContinuousAt (gradient f) xBar :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt.comp
          hf.fderiv.continuousAt
      exact continuous_norm.continuousAt.comp hgrad_cont
    let η : ℝ := ‖gradient f xBar‖ / 2
    have hη_pos : 0 < η := half_pos (norm_pos_iff.mpr hgrad0)
    have hη_lt : η < ‖gradient f xBar‖ := half_lt_self (norm_pos_iff.mpr hgrad0)
    obtain ⟨r₁, hr₁, hball⟩ :=
      Metric.mem_nhds_iff.mp (hcont.eventually (Ioi_mem_nhds hη_lt))
    let δ : ℝ := r₁ / 2
    have hδ_pos : 0 < δ := half_pos hr₁
    have hη_le : ∀ x ∈ Metric.closedBall xBar δ, η ≤ ‖gradient f x‖ := fun x hx ↦
      (hball (Metric.closedBall_subset_ball (half_lt_self hr₁) hx)).le
    let D₀ : ℝ := Metric.infDist xBar «Σ» + δ + 1
    have hD₀_pos : 0 < D₀ := by
      have : 0 ≤ Metric.infDist xBar «Σ» := Metric.infDist_nonneg
      dsimp [D₀]; linarith
    have hd_le_D₀ : ∀ x ∈ Metric.closedBall xBar δ, Metric.infDist x «Σ» ≤ D₀ := fun x hx ↦ by
      by_cases hS : «Σ».Nonempty
      · have htri : Metric.infDist x «Σ» ≤ Metric.infDist xBar «Σ» + dist x xBar :=
          Metric.infDist_le_infDist_add_dist
        have hxd : dist x xBar ≤ δ := Metric.mem_closedBall.mp hx
        dsimp [D₀]; linarith
      · rw [Set.not_nonempty_iff_eq_empty.mp hS, Metric.infDist_empty]
        exact hD₀_pos.le
    refine ⟨η / D₀, div_pos hη_pos hD₀_pos, δ, hδ_pos, 1, zero_lt_one,
      fun x hx ↦ ?_, fun r _ ↦ ⟨η / D₀ ^ (r - 1), div_pos hη_pos (pow_pos hD₀_pos _),
        δ, hδ_pos, fun x hx ↦ ?_⟩⟩
    · rw [Real.rpow_one]
      calc (η / D₀) * Metric.infDist x «Σ»
          ≤ (η / D₀) * D₀ :=
            mul_le_mul_of_nonneg_left (hd_le_D₀ x hx) (div_nonneg hη_pos.le hD₀_pos.le)
        _ = η := div_mul_cancel₀ η hD₀_pos.ne'
        _ ≤ ‖gradient f x‖ := hη_le x hx
    · calc (η / D₀ ^ (r - 1)) * Metric.infDist x «Σ» ^ (r - 1)
          ≤ (η / D₀ ^ (r - 1)) * D₀ ^ (r - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ Metric.infDist_nonneg (hd_le_D₀ x hx) (r - 1))
              (div_nonneg hη_pos.le (pow_nonneg hD₀_pos.le _))
        _ = η := div_mul_cancel₀ η (pow_ne_zero _ hD₀_pos.ne')
        _ ≤ ‖gradient f x‖ := hη_le x hx

/-- **Bierstone–Milman real-analytic gradient Łojasiewicz inequality.**
If `f : EuclideanSpace ℝ (Fin n) → ℝ` is real-analytic at `xBar`, `V ∈ 𝓝 xBar`, and
`{x ∈ V | gradient f x = 0} ⊆ «Σ»`, then there exist positive constants `c > 0`, `δ > 0`, and
`α > 0` such that `c * Metric.infDist x «Σ» ^ α ≤ ‖gradient f x‖` for all
`x ∈ Metric.closedBall xBar δ`. -/
theorem exists_analyticAt_gradient_lojasiewicz {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {V «Σ» : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticAt ℝ f xBar) (hV : V ∈ 𝓝 xBar)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ,
        c * Metric.infDist x «Σ» ^ α ≤ ‖gradient f x‖ := by
  obtain ⟨c, hc, δ, hδ, α, hα, hbd, _⟩ :=
    exists_analyticAt_gradient_lojasiewicz_rpow_and_nat hf hV hcrit
  exact ⟨c, hc, δ, hδ, α, hα, hbd⟩

/-- **Natural-degree threshold form of the real-analytic gradient Łojasiewicz inequality.**
If `f : EuclideanSpace ℝ (Fin n) → ℝ` is real-analytic at `xBar`, `V ∈ 𝓝 xBar`, and
`{x ∈ V | gradient f x = 0} ⊆ «Σ»`, then there exists `m : ℕ` (`1 ≤ m`) such that for every
`r : ℕ` with `m + 1 ≤ r`, there exist `c > 0` and `δ > 0` satisfying
`c * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖` for all `x ∈ Metric.closedBall xBar δ`. -/
theorem exists_analyticAt_gradient_lojasiewicz_nat {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {V «Σ» : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticAt ℝ f xBar) (hV : V ∈ 𝓝 xBar)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ r : ℕ, m + 1 ≤ r →
      ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xBar δ,
          c * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖ := by
  obtain ⟨_, _, _, _, α, _, _, hr_imp⟩ :=
    exists_analyticAt_gradient_lojasiewicz_rpow_and_nat hf hV hcrit
  refine ⟨Nat.ceil α + 1, Nat.succ_pos _, fun r hr ↦ hr_imp r ?_⟩
  have hceil : α ≤ (Nat.ceil α : ℝ) := Nat.le_ceil α
  have hr_cast : ((Nat.ceil α + 1 + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  push_cast at hr_cast
  linarith

/-- **Uniform real-analytic gradient Łojasiewicz inequality at a local minimum.**
When `xBar` is a local minimum of a real-analytic function `f : EuclideanSpace ℝ (Fin n) → ℝ`
and `{x ∈ V | gradient f x = 0} ⊆ «Σ»` on `V ∈ 𝓝 xBar`, there exist uniform positive constants
`c > 0`, `δ > 0`, and `m : ℕ` (`1 ≤ m`) such that for every `r : ℕ` with `m + 1 ≤ r` and all
`x ∈ Metric.closedBall xBar δ`, `c * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖`. -/
theorem exists_analyticAt_gradient_lojasiewicz_of_isLocalMin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {V «Σ» : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticAt ℝ f xBar) (hmin : IsLocalMin f xBar) (hV : V ∈ 𝓝 xBar)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ m : ℕ, 1 ≤ m ∧
      ∀ r : ℕ, m + 1 ≤ r → ∀ x ∈ Metric.closedBall xBar δ,
        c * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖ := by
  have hgrad0 : gradient f xBar = 0 := by rw [gradient, hmin.fderiv_eq_zero, map_zero]
  obtain ⟨c, hc, δ, hδ, N, hN, _, hdeg⟩ :=
    exists_analyticAt_gradient_lojasiewicz_of_grad_eq_zero hf hgrad0 hV hcrit
  refine ⟨c, hc, δ, hδ, N, hN, fun r hr ↦ hdeg r ?_⟩
  have hr_cast : ((N + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  push_cast at hr_cast
  linarith

/-- **Extended-real (`edistToSet`) real-analytic gradient Łojasiewicz inequality.**
Under `hS_ne : «Σ».Nonempty`, `hf : AnalyticAt ℝ f xBar`, `hV : V ∈ 𝓝 xBar`, and
`{x ∈ V | gradient f x = 0} ⊆ «Σ»`, there exists `m : ℕ` (`1 ≤ m`) such that for every `r : ℕ`
with `m + 1 ≤ r`, there exist `c > 0` and `δ > 0` with
`ENNReal.ofReal c * edistToSet x «Σ» ^ (r - 1) ≤ ENNReal.ofReal ‖gradient f x‖` on
`Metric.closedBall xBar δ`. -/
theorem exists_analyticAt_gradient_lojasiewicz_edist {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {V «Σ» : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticAt ℝ f xBar) (hV : V ∈ 𝓝 xBar)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») (hS_ne : «Σ».Nonempty) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ r : ℕ, m + 1 ≤ r →
      ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xBar δ,
          ENNReal.ofReal c * edistToSet x «Σ» ^ (r - 1) ≤ ENNReal.ofReal ‖gradient f x‖ := by
  obtain ⟨m, hm, hr_imp⟩ := exists_analyticAt_gradient_lojasiewicz_nat hf hV hcrit
  refine ⟨m, hm, fun r hr ↦ ?_⟩
  obtain ⟨c, hc, δ, hδ, hbd⟩ := hr_imp r hr
  refine ⟨c, hc, δ, hδ, fun x hx ↦ ?_⟩
  rw [edistToSet_of_nonempty x hS_ne, ← ENNReal.ofReal_pow Metric.infDist_nonneg,
    ← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal (hbd x hx)

/-! ### Part 2: Smoothness, Infinite Flatness, and Taylor Vanishing of `Real.cauchyFlatExp` -/

private noncomputable def cauchyFlatPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 =>
      -Polynomial.X ^ 2 * Polynomial.derivative (cauchyFlatPoly m) +
        2 * Polynomial.X ^ 3 * cauchyFlatPoly m

private lemma hasDerivAt_polynomial_eval (P : Polynomial ℝ) (u : ℝ) :
    HasDerivAt (fun z : ℝ ↦ P.eval z) ((Polynomial.derivative P).eval u) u := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsum := hp.add hq
    rw [← Polynomial.eval_add, ← Polynomial.derivative_add] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply]
      exact Polynomial.eval_add)
  | monomial d a =>
    have hpow := (hasDerivAt_pow d u).const_mul a
    refine (hpow.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      dsimp only
      exact Polynomial.eval_monomial)
    rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
    ring

private lemma hasDerivAt_eval_inv_mul_exp_of_ne_zero (P : Polynomial ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ if y = 0 then 0 else P.eval y⁻¹ * Real.exp (-(y ^ 2)⁻¹))
      (((-Polynomial.X ^ 2 * Polynomial.derivative P + 2 * Polynomial.X ^ 3 * P).eval x⁻¹) *
        Real.exp (-(x ^ 2)⁻¹)) x := by
  have hd_P : HasDerivAt (fun y : ℝ ↦ P.eval y⁻¹)
      ((Polynomial.derivative P).eval x⁻¹ * (-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_polynomial_eval P x⁻¹).comp x (hasDerivAt_inv hx)
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2)⁻¹))
      (2 / x ^ 3 * Real.exp (-(x ^ 2)⁻¹)) x := by
    refine (Real.hasDerivAt_cauchyFlatExp_of_ne_zero hx).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (Real.cauchyFlatExp_of_ne_zero hy).symm
  have hmul := hd_P.mul hd_exp
  have hval :
      (Polynomial.derivative P).eval x⁻¹ * (-(x ^ 2)⁻¹) * Real.exp (-(x ^ 2)⁻¹) +
          P.eval x⁻¹ * (2 / x ^ 3 * Real.exp (-(x ^ 2)⁻¹)) =
        ((-Polynomial.X ^ 2 * Polynomial.derivative P + 2 * Polynomial.X ^ 3 * P).eval x⁻¹) *
          Real.exp (-(x ^ 2)⁻¹) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    field_simp [hx]
  rw [hval] at hmul
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact ite_eq_right hy

private lemma hasDerivAt_eval_inv_mul_exp_zero (P : Polynomial ℝ) :
    HasDerivAt (fun y : ℝ ↦ if y = 0 then 0 else P.eval y⁻¹ * Real.exp (-(y ^ 2)⁻¹)) 0 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsum := hp.add hq
    rw [add_zero] at hsum
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    by_cases hy : y = 0
    · simp [hy]
    · simp [hy, Polynomial.eval_add, add_mul]
  | monomial d a =>
    rw [hasDerivAt_iff_tendsto_slope]
    let B : ℝ := |a| * (((d + 1).factorial : ℝ))
    refine squeeze_zero_norm (a := fun x : ℝ ↦ B * |x| ^ (d + 1)) (fun x ↦ ?_) ?_
    · rw [slope_def_field, Real.norm_eq_abs]
      by_cases hx : x = 0
      · simp [hx, zero_pow (Nat.succ_ne_zero d)]
      · simp only [hx, ↓reduceIte, sub_zero, Polynomial.eval_monomial]
        rw [← Real.cauchyFlatExp_of_ne_zero hx, abs_div, abs_mul, abs_mul,
          abs_of_pos (Real.cauchyFlatExp_pos_of_ne_zero hx), abs_pow, abs_inv]
        have hbd := Real.cauchyFlatExp_le_factorial_mul_pow (d + 1) x
        have hx_even : x ^ (2 * (d + 1)) = |x| ^ (2 * (d + 1)) := by
          rw [pow_mul, pow_mul, sq_abs]
        rw [hx_even] at hbd
        have hpos_x : 0 < |x| := abs_pos.mpr hx
        rw [div_le_iff₀ hpos_x]
        calc |a| * |x|⁻¹ ^ d * Real.cauchyFlatExp x
            ≤ |a| * |x|⁻¹ ^ d * (((d + 1).factorial : ℝ) * |x| ^ (2 * (d + 1))) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = B * (|x|⁻¹ ^ d * |x| ^ (2 * (d + 1))) := by dsimp [B]; ring
          _ = B * |x| ^ (d + 1) * |x| := by
              have hsplit : 2 * (d + 1) = d + ((d + 1) + 1) := by omega
              rw [hsplit, pow_add, pow_succ, ← mul_assoc, ← mul_assoc, mul_assoc B,
                inv_pow, inv_mul_cancel₀ (pow_ne_zero d hpos_x.ne'), mul_one]
              ring
    · have hc : Continuous (fun x : ℝ ↦ B * |x| ^ (d + 1)) := by fun_prop
      simpa [zero_pow (Nat.succ_ne_zero d)] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma iteratedDeriv_cauchyFlatExp_eq (m : ℕ) :
    iteratedDeriv m Real.cauchyFlatExp =
      fun x : ℝ ↦
        if x = 0 then 0 else (cauchyFlatPoly m).eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) := by
  induction m with
  | zero =>
    ext x
    rw [iteratedDeriv_zero, Real.cauchyFlatExp_def]
    by_cases hx : x = 0 <;> simp [hx, cauchyFlatPoly]
  | succ m ih =>
    ext x
    rw [iteratedDeriv_succ, ih]
    by_cases hx : x = 0
    · subst hx
      simpa using (hasDerivAt_eval_inv_mul_exp_zero (cauchyFlatPoly m)).deriv
    · simpa [hx, cauchyFlatPoly] using
        (hasDerivAt_eval_inv_mul_exp_of_ne_zero (cauchyFlatPoly m) hx).deriv

/-- Every iterated derivative `iteratedDeriv m Real.cauchyFlatExp` vanishes at `0`. -/
@[simp, grind =]
theorem iteratedDeriv_cauchyFlatExp_zero (m : ℕ) :
    iteratedDeriv m Real.cauchyFlatExp 0 = 0 := by
  rw [iteratedDeriv_cauchyFlatExp_eq m]
  simp

/-- Cauchy's flat exponential `Real.cauchyFlatExp` is `C^∞`-smooth on all of `ℝ`. -/
theorem contDiff_cauchyFlatExp : ContDiff ℝ ∞ Real.cauchyFlatExp := by
  refine contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞)) fun m _ x ↦ ?_
  rw [iteratedDeriv_cauchyFlatExp_eq m]
  by_cases hx : x = 0
  · subst hx
    exact (hasDerivAt_eval_inv_mul_exp_zero (cauchyFlatPoly m)).differentiableAt
  · exact (hasDerivAt_eval_inv_mul_exp_of_ne_zero (cauchyFlatPoly m) hx).differentiableAt

/-- Cauchy's flat exponential `Real.cauchyFlatExp` is not real-analytic at `0`. -/
theorem not_analyticAt_cauchyFlatExp_zero : ¬ AnalyticAt ℝ Real.cauchyFlatExp 0 := fun h ↦ by
  obtain ⟨θ, _, hθ⟩ := h.exists_hasLocalLojasiewiczGradientAt
  exact Real.not_hasLocalLojasiewiczGradientAt_cauchyFlatExp_zero θ hθ

private lemma poly_coeff_eq_zero_of_isLittleO {r : ℕ} (a : ℕ → ℝ)
    (ho : (fun t : ℝ ↦ ∑ j ∈ Finset.range (r + 1), a j * t ^ j) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ r)) :
    ∀ k ≤ r, a k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hak
    have hε_pos : 0 < |a k| / 2 := half_pos (abs_pos.mpr hak)
    have hev := (Asymptotics.isLittleO_iff.mp ho hε_pos).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
    let rem : ℝ → ℝ := fun t ↦ ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ k < j),
      a j * t ^ (j - k)
    have hrem_cont : Continuous rem := by
      dsimp only [rem]
      fun_prop
    have hrem0 : rem 0 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hkj : j - k ≠ 0 := by
        have := (Finset.mem_filter.mp hj).2
        omega
      rw [zero_pow hkj, mul_zero]
    have hrem_small : ∀ᶠ t in 𝓝[Set.Ioo (0 : ℝ) 1] 0, |rem t| < |a k| / 2 := by
      have hlim : Tendsto (fun t ↦ |rem t|) (𝓝 0) (𝓝 0) := by
        simpa [hrem0] using hrem_cont.abs.tendsto 0
      exact (hlim.eventually (Iio_mem_nhds hε_pos)).filter_mono nhdsWithin_le_nhds
    have hmem_Ioo : ∀ᶠ t in 𝓝[Set.Ioo (0 : ℝ) 1] 0, t ∈ Set.Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
    have hne_bot : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    obtain ⟨t, ⟨ht_bd, ht_rem⟩, ht_Ioo⟩ := ((hev.and hrem_small).and hmem_Ioo).exists
    have ht_pos : 0 < t := ht_Ioo.1
    have ht_lt1 : t < 1 := ht_Ioo.2
    have hsplit_sum :
        (∑ j ∈ Finset.range (r + 1), a j * t ^ j) = (a k + rem t) * t ^ k := by
      have hlow_zero : ∀ j ∈ (Finset.range (r + 1)).filter (fun j ↦ ¬ k < j),
          a j * t ^ j = if j = k then a k * t ^ k else 0 := by
        intro j hj
        obtain ⟨_, hnot_gt⟩ := Finset.mem_filter.mp hj
        have hj_le : j ≤ k := not_lt.mp hnot_gt
        rcases eq_or_lt_of_le hj_le with rfl | hj_lt
        · simp
        · rw [ih j hj_lt (hj_lt.le.trans hk), zero_mul, ite_eq_right hj_lt.ne]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun j ↦ k < j)]
      have hsecond :
          (∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ ¬ k < j), a j * t ^ j) =
            a k * t ^ k := by
        have hk_mem : k ∈ (Finset.range (r + 1)).filter (fun j ↦ ¬ k < j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), lt_irrefl k⟩
        rw [Finset.sum_congr rfl hlow_zero, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun hnot ↦ (hnot hk_mem).elim]
      have hfirst :
          (∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ k < j), a j * t ^ j) =
            rem t * t ^ k := by
        dsimp [rem]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hkj : k ≤ j := (Finset.mem_filter.mp hj).2.le
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkj]
      rw [hfirst, hsecond]
      ring
    simp only [Real.norm_eq_abs, abs_pow, abs_abs] at ht_bd
    rw [hsplit_sum, abs_mul, abs_pow, abs_of_pos ht_pos] at ht_bd
    have ht_rk : t ^ r ≤ t ^ k := pow_le_pow_of_le_one ht_pos.le ht_lt1.le hk
    have hmul_le : |a k + rem t| * t ^ k ≤ (|a k| / 2) * t ^ k :=
      ht_bd.trans (mul_le_mul_of_nonneg_left ht_rk hε_pos.le)
    have habs_le : |a k + rem t| ≤ |a k| / 2 :=
      le_of_mul_le_mul_right hmul_le (pow_pos ht_pos k)
    have htri : |a k| ≤ |a k + rem t| + |rem t| := by
      have := abs_sub (a k + rem t) (rem t)
      simpa using this
    linarith

/-- **Asymptotic uniqueness of vanishing Taylor polynomials.**
If `f : EuclideanSpace ℝ (Fin n) → ℝ` is `C^r` at `z` and satisfies `f y = o(‖y - z‖ ^ r)` as
`y → z`, then `taylorPoly r f z x = 0` for every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem taylorPoly_eq_zero_of_isLittleO {n r : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ r f z)
    (ho : f =o[𝓝 z] (fun y ↦ ‖y - z‖ ^ r)) (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r f z x = 0 := by
  have hT_littleO : (fun y ↦ taylorPoly r f z y) =o[𝓝 z] (fun y ↦ ‖y - z‖ ^ r) := by
    have hsub := ho.sub (taylorPoly_isLittleO_remainder hf)
    refine hsub.congr' (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    ring
  let v : EuclideanSpace ℝ (Fin n) := x - z
  let a : ℕ → ℝ := fun j ↦ (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z (fun _ ↦ v)
  have hray_cont : Continuous (fun t : ℝ ↦ z + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hray_lim : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝 0) (𝓝 z) := by
    simpa using hray_cont.tendsto 0
  have hcomp_o :
      (fun t : ℝ ↦ taylorPoly r f z (z + t • v)) =o[𝓝 0]
        (fun t : ℝ ↦ ‖(z + t • v) - z‖ ^ r) :=
    hT_littleO.comp_tendsto hray_lim
  have hpoly_eq : ∀ t : ℝ,
      taylorPoly r f z (z + t • v) = ∑ j ∈ Finset.range (r + 1), a j * t ^ j := fun t ↦ by
    rw [taylorPoly_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_sub_cancel_left]
    have hsmul : iteratedFDeriv ℝ j f z (fun _ ↦ t • v) =
        t ^ j * iteratedFDeriv ℝ j f z (fun _ ↦ v) := by
      simpa [smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ j f z).map_smul_univ (fun _ : Fin j ↦ t) (fun _ : Fin j ↦ v)
    rw [hsmul]
    dsimp [a]
    ring
  have hrhs_O : (fun t : ℝ ↦ ‖(z + t • v) - z‖ ^ r) =O[𝓝 0] (fun t : ℝ ↦ |t| ^ r) := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖v‖ ^ r, Eventually.of_forall fun t ↦ ?_⟩
    have hnorm : ‖(z + t • v) - z‖ = |t| * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [hnorm,
      Real.norm_of_nonneg (pow_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) r),
      Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) r), mul_pow, mul_comm]
  have h1d_o : (fun t : ℝ ↦ ∑ j ∈ Finset.range (r + 1), a j * t ^ j) =o[𝓝 0]
      (fun t : ℝ ↦ |t| ^ r) :=
    ((hcomp_o.congr' (Eventually.of_forall hpoly_eq)
      (Eventually.of_forall fun _ ↦ rfl)).trans_isBigO hrhs_O)
  have ha0 : ∀ k ≤ r, a k = 0 := poly_coeff_eq_zero_of_isLittleO a h1d_o
  have hx_eq : z + (1 : ℝ) • v = x := by simp [v]
  rw [← hx_eq, hpoly_eq 1]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [ha0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_mul]

/-- Coordinate composition `x ↦ Real.cauchyFlatExp (x i)` on `EuclideanSpace ℝ (Fin n)` is
`C^∞`-smooth. -/
theorem contDiff_cauchyFlatExp_comp_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.cauchyFlatExp (x i)) :=
  contDiff_cauchyFlatExp.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- For any `z : EuclideanSpace ℝ (Fin n)` with `z i = 0`, the degree-`r` Taylor polynomial of
`y ↦ Real.cauchyFlatExp (y i)` at `z` vanishes identically. -/
theorem taylorPoly_cauchyFlatExp_comp_coord_eq_zero {n r : ℕ} (i : Fin n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z i = 0) (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cauchyFlatExp (y i)) z x = 0 := by
  have hcd : ContDiffAt ℝ r (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cauchyFlatExp (y i)) z :=
    ((contDiff_cauchyFlatExp_comp_coord i).of_le (by simp)).contDiffAt
  refine taylorPoly_eq_zero_of_isLittleO hcd ?_ x
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let B : ℝ := ((r + 1).factorial : ℝ)
  have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ B * ‖y - z‖ ^ (r + 2)) (𝓝 z) (𝓝 0) := by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ B * ‖y - z‖ ^ (r + 2)) := by fun_prop
    simpa [zero_pow (by positivity : r + 2 ≠ 0)] using hc.tendsto z
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.cauchyFlatExp_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) r)]
  have hcoord_le : |y i| ≤ ‖y - z‖ := by
    have h := PiLp.norm_apply_le (y - z) i
    simpa [hz, Real.norm_eq_abs] using h
  have hbd := Real.cauchyFlatExp_le_factorial_mul_pow (r + 1) (y i)
  have heven : (y i) ^ (2 * (r + 1)) = |y i| ^ (2 * (r + 1)) := by
    rw [pow_mul, pow_mul, sq_abs]
  rw [heven] at hbd
  calc Real.cauchyFlatExp (y i)
      ≤ B * |y i| ^ (2 * (r + 1)) := hbd
    _ ≤ B * ‖y - z‖ ^ (2 * (r + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcoord_le _) (by positivity)
    _ = (B * ‖y - z‖ ^ (r + 2)) * ‖y - z‖ ^ r := by
        rw [show 2 * (r + 1) = (r + 2) + r by omega, pow_add, mul_assoc]
    _ ≤ ε * ‖y - z‖ ^ r :=
        mul_le_mul_of_nonneg_right hy.le (pow_nonneg (norm_nonneg _) r)

/-- For any subset `«Σ» ⊆ {y | y i = 0}`, the coordinate-flat function
`y ↦ Real.cauchyFlatExp (y i)` belongs to `flatPerturbSet «Σ» r xBar`. -/
theorem cauchyFlatExp_comp_coord_mem_flatPerturbSet {n r : ℕ} (i : Fin n)
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} (hS : «Σ» ⊆ {y | y i = 0})
    (xBar : EuclideanSpace ℝ (Fin n)) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cauchyFlatExp (y i)) ∈ flatPerturbSet «Σ» r xBar := by
  rw [mem_flatPerturbSet_iff]
  refine ⟨Set.univ, isOpen_univ, mem_univ xBar,
    ((contDiff_cauchyFlatExp_comp_coord i).of_le (by simp)).contDiffOn, fun z hz x ↦ ?_⟩
  exact taylorPoly_cauchyFlatExp_comp_coord_eq_zero i (hS hz.1) x

/-- For any `h : EuclideanSpace ℝ (Fin n) → ℝ` that is `C^r` at `z` and any coordinate `i : Fin n`
with `z i = 0`, the degree-`r` Taylor polynomial of `y ↦ (y i) ^ (r + 1) * h y` at `z` vanishes
identically. -/
theorem taylorPoly_coord_pow_succ_mul_eq_zero {n r : ℕ} (i : Fin n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hh : ContDiffAt ℝ r h z) (hz : z i = 0) (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ (r + 1) * h y) z x = 0 := by
  have hcoord_cd : ContDiffAt ℝ r (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ (r + 1)) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow (r + 1)).contDiffAt
  refine taylorPoly_eq_zero_of_isLittleO (hcoord_cd.mul hh) ?_ x
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ |y i * h y|) (𝓝 z) (𝓝 0) := by
    have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ |y i * h y|) z :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt).mul hh.continuousAt).abs
    simpa [hz] using hc.tendsto
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with y hy
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) r)]
  have hcoord_le : |y i| ≤ ‖y - z‖ := by
    have hbd := PiLp.norm_apply_le (y - z) i
    simpa [hz, Real.norm_eq_abs] using hbd
  calc |(y i) ^ (r + 1) * h y|
      = |y i * h y| * |y i| ^ r := by
        rw [pow_succ, mul_assoc, abs_mul, abs_pow, mul_comm (|y i| ^ r)]
    _ ≤ |y i * h y| * ‖y - z‖ ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcoord_le r) (abs_nonneg _)
    _ ≤ ε * ‖y - z‖ ^ r :=
        mul_le_mul_of_nonneg_right hy.le (pow_nonneg (norm_nonneg _) r)

/-- For any `C^r` function `h : EuclideanSpace ℝ (Fin n) → ℝ` and any subset `«Σ» ⊆ {y | y i = 0}`,
the coordinate-power product `y ↦ (y i) ^ (r + 1) * h y` belongs to `flatPerturbSet «Σ» r xBar`. -/
theorem coord_pow_succ_mul_mem_flatPerturbSet {n r : ℕ} (i : Fin n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ r h)
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} (hS : «Σ» ⊆ {y | y i = 0})
    (xBar : EuclideanSpace ℝ (Fin n)) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ (r + 1) * h y) ∈ flatPerturbSet «Σ» r xBar := by
  rw [mem_flatPerturbSet_iff]
  have hprod_cd : ContDiff ℝ r (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ (r + 1) * h y) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow (r + 1)).mul hh
  refine ⟨Set.univ, isOpen_univ, mem_univ xBar, hprod_cd.contDiffOn, fun z hz x ↦ ?_⟩
  exact taylorPoly_coord_pow_succ_mul_eq_zero i hh.contDiffAt (hS hz.1) x

/-- For any coordinates `i j : Fin n` and `«Σ» ⊆ {y | y i = 0}`, the smooth perturbation
`y ↦ (y i) ^ (r + 1) * Real.cauchyFlatExp (y j)` belongs to `flatPerturbSet «Σ» r xBar`. -/
theorem coord_pow_succ_mul_cauchyFlatExp_mem_flatPerturbSet {n r : ℕ} (i j : Fin n)
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} (hS : «Σ» ⊆ {y | y i = 0})
    (xBar : EuclideanSpace ℝ (Fin n)) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ (r + 1) * Real.cauchyFlatExp (y j)) ∈
      flatPerturbSet «Σ» r xBar :=
  coord_pow_succ_mul_mem_flatPerturbSet i
    ((contDiff_cauchyFlatExp_comp_coord j).of_le (by simp)) hS xBar

end Papers.arxiv_2602_13965
