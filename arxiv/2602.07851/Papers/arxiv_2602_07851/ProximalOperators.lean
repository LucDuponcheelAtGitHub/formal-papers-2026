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

public import PaperLib.Optimization.VariationalAnalysis.UniformConvexity

import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Proximal Operators, Quadratically Regularized Indicators, and Relaxed DR Operators

Hilbert-space proximal minimization, quadratically regularized indicator calculus, and relaxed
Douglas--Rachford (DR) operator identities from Section 4 (lines 736–763) of
Burachik--Caldwell--Kaya--Moursi (*Best Approximation Optimal Control for Infeasible Double
Integrator and Douglas--Rachford Algorithm*, `arXiv:2602.07851v2`):

1. Unit-step proximal minimization (eq. (42)): `eq_proximalOp_one_iff_isMinOn`,
   `proximalOp_one_isMinOn`, `existsUnique_isMinOn_proximalOp_one`.
2. Quadratically regularized indicator `halfSqIndicatorEReal`, uniform convexity, and closed-form
   proximal evaluations (eqs. (44)–(45)).
3. Reflected proximal `reflectedProx` and relaxed DR operators `relaxedDROp`, `relaxedDROpOne`,
   nonexpansiveness, and closed-form specializations for both `(f, g)` and `(g, f)` orders.

## Main declarations

* `Papers.arxiv_2602_07851.eq_proximalOp_one_iff_isMinOn`,
  `Papers.arxiv_2602_07851.proximalOp_one_isMinOn`,
  `Papers.arxiv_2602_07851.existsUnique_isMinOn_proximalOp_one`
* `Papers.arxiv_2602_07851.halfSqIndicatorEReal`,
  `Papers.arxiv_2602_07851.isUniformlyConvex_halfSqIndicatorEReal`,
  `Papers.arxiv_2602_07851.proximalOp_indicatorEReal_eq_nearestPointProj`,
  `Papers.arxiv_2602_07851.proximalOp_halfSqIndicatorEReal_eq_nearestPointProj`,
  `Papers.arxiv_2602_07851.proximalOp_coe_mul_halfSqIndicatorEReal_one`
* `Papers.arxiv_2602_07851.reflectedProx`, `Papers.arxiv_2602_07851.relaxedDROp`,
  `Papers.arxiv_2602_07851.relaxedDROpOne`,
  `Papers.arxiv_2602_07851.relaxedDROp_indicator_halfSq_eq`,
  `Papers.arxiv_2602_07851.relaxedDROp_halfSq_indicator_eq`

## Source correspondence

* `infeasible_DI.tex`, Section 4 (lines 736–763):
  eq. (42), eq. (44), eq. (45), and the relaxed DR operator $T$.
-/

public section

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2602_07851

/-! ### 1. Unit-Step Proximal Minimization and Quadratically Regularized Indicators -/

section ProximalCharacterization

private lemma unit_penalty_eq_edist_div {X : Type*} [NormedAddCommGroup X] (u z : X) :
    ((‖z - u‖ ^ 2 / 2 : ℝ) : EReal) =
      ((edist u z ^ 2 / (2 * ((1 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) : EReal) := by
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one u z, dist_comm u z, dist_eq_norm]
  norm_num

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Unit-step proximal minimization characterization: a point `p` equals `proximalOp φ 1 u` if
and only if `p` globally minimizes `y ↦ φ y + ((‖y - u‖ ^ 2 / 2 : ℝ) : EReal)`. -/
theorem eq_proximalOp_one_iff_isMinOn {φ : X → EReal}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {p : X × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (u p : X) :
    p = proximalOp φ 1 u ↔
      IsMinOn (fun y : X ↦ φ y + ((‖y - u‖ ^ 2 / 2 : ℝ) : EReal)) Set.univ p := by
  rw [eq_proximalOp_iff_mem_moreauYosidaResolvent hφ hconv hlsc zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
  refine ⟨fun hmin z hz ↦ ?_, fun hmin z hz ↦ ?_⟩
  · simpa only [unit_penalty_eq_edist_div u] using hmin hz
  · simpa only [← unit_penalty_eq_edist_div u] using hmin hz

/-- `proximalOp φ 1 u` globally minimizes `y ↦ φ y + ((‖y - u‖ ^ 2 / 2 : ℝ) : EReal)`. -/
theorem proximalOp_one_isMinOn {φ : X → EReal}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {p : X × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (u : X) :
    IsMinOn (fun y : X ↦ φ y + ((‖y - u‖ ^ 2 / 2 : ℝ) : EReal)) Set.univ (proximalOp φ 1 u) :=
  (eq_proximalOp_one_iff_isMinOn hφ hconv hlsc u (proximalOp φ 1 u)).mp rfl

/-- `proximalOp φ 1 u` is the unique global minimizer of
`y ↦ φ y + ((‖y - u‖ ^ 2 / 2 : ℝ) : EReal)`. -/
theorem existsUnique_isMinOn_proximalOp_one {φ : X → EReal}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {p : X × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (u : X) :
    ∃! p : X, IsMinOn (fun y : X ↦ φ y + ((‖y - u‖ ^ 2 / 2 : ℝ) : EReal)) Set.univ p :=
  ⟨proximalOp φ 1 u, proximalOp_one_isMinOn hφ hconv hlsc u,
    fun p hp ↦ (eq_proximalOp_one_iff_isMinOn hφ hconv hlsc u p).mpr hp⟩

end ProximalCharacterization

section HalfSqIndicatorDef

/-- The quadratically regularized extended-real indicator of a set `B_set`:
`x ↦ indicatorEReal B_set x + ((‖x‖ ^ 2 / 2 : ℝ) : EReal)`. -/
noncomputable def halfSqIndicatorEReal {X : Type*} [Norm X] (B_set : Set X) (x : X) : EReal :=
  MonotoneOperator.indicatorEReal B_set x + ((‖x‖ ^ 2 / 2 : ℝ) : EReal)

/-- Definitional unfolding of `halfSqIndicatorEReal`. -/
theorem halfSqIndicatorEReal_def {X : Type*} [Norm X] (B_set : Set X) (x : X) :
    halfSqIndicatorEReal B_set x =
      MonotoneOperator.indicatorEReal B_set x + ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  unfold halfSqIndicatorEReal; rfl

/-- Evaluation of `halfSqIndicatorEReal B_set` on points inside `B_set`. -/
@[simp] theorem halfSqIndicatorEReal_of_mem {X : Type*} [Norm X] {B_set : Set X} {x : X}
    (hx : x ∈ B_set) : halfSqIndicatorEReal B_set x = ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  rw [halfSqIndicatorEReal_def, MonotoneOperator.indicatorEReal_of_mem hx, zero_add]

/-- Evaluation of `halfSqIndicatorEReal B_set` on points outside `B_set`. -/
@[simp] theorem halfSqIndicatorEReal_of_notMem {X : Type*} [Norm X] {B_set : Set X} {x : X}
    (hx : x ∉ B_set) : halfSqIndicatorEReal B_set x = ⊤ := by
  rw [halfSqIndicatorEReal_def, MonotoneOperator.indicatorEReal_of_notMem hx,
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

/-- Agreement of `halfSqIndicatorEReal B_set` with `MonotoneOperator.quadIndicator 1 B_set`. -/
theorem halfSqIndicatorEReal_eq_quadIndicator {X : Type*} [Norm X] (B_set : Set X) :
    halfSqIndicatorEReal B_set = MonotoneOperator.quadIndicator 1 B_set := by
  classical
  funext x
  by_cases hx : x ∈ B_set
  · rw [halfSqIndicatorEReal_of_mem hx, MonotoneOperator.quadIndicator_of_mem hx]
    congr 1; ring
  · rw [halfSqIndicatorEReal_of_notMem hx, MonotoneOperator.quadIndicator_of_notMem hx]

end HalfSqIndicatorDef

section RegularityAndUniformConvexity

/-- The extended-real indicator `MonotoneOperator.indicatorEReal C` of a nonempty set `C` is a
proper potential. -/
theorem isProperPotential_indicatorEReal {X : Type*} {C : Set X} (hC : C.Nonempty) :
    IsProperPotential (MonotoneOperator.indicatorEReal C) := by
  classical
  refine ⟨fun z ↦ ?_, let ⟨x₀, hx₀⟩ := hC; ⟨x₀, by simp [hx₀]⟩⟩
  by_cases hz : z ∈ C <;> simp [hz]

/-- If `C` is convex, then `MonotoneOperator.indicatorEReal C` has convex real epigraph. -/
theorem convex_epigraph_indicatorEReal {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {C : Set X} (hC : Convex ℝ C) :
    Convex ℝ {p : X × ℝ | MonotoneOperator.indicatorEReal C p.1 ≤ p.2} := by
  classical
  have hconvOn := (convexOn_const (0 : ℝ) hC)
  rw [TauCeti.convexOn_iff_convex_epigraph_ite] at hconvOn
  convert hconvOn using 1; ext ⟨z, r⟩; by_cases hz : z ∈ C <;> simp [hz]

/-- If `C` is closed, then `MonotoneOperator.indicatorEReal C` is lower semicontinuous. -/
theorem lowerSemicontinuous_indicatorEReal {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : IsClosed C) : LowerSemicontinuous (MonotoneOperator.indicatorEReal C) := by
  classical
  intro x a ha
  by_cases hx : x ∈ C
  · rw [MonotoneOperator.indicatorEReal_of_mem hx] at ha
    refine Eventually.of_forall fun y ↦ ha.trans_le ?_
    by_cases hy : y ∈ C
    · rw [MonotoneOperator.indicatorEReal_of_mem hy]
    · rw [MonotoneOperator.indicatorEReal_of_notMem hy]; exact le_top
  · filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
    rw [MonotoneOperator.indicatorEReal_of_notMem hy]
    rw [MonotoneOperator.indicatorEReal_of_notMem hx] at ha; exact ha

/-- The quadratically regularized indicator `halfSqIndicatorEReal B_set` of a nonempty set is a
proper potential. -/
theorem isProperPotential_halfSqIndicatorEReal {X : Type*} [Norm X]
    {B_set : Set X} (hB : B_set.Nonempty) : IsProperPotential (halfSqIndicatorEReal B_set) := by
  classical
  refine ⟨fun z ↦ ?_, let ⟨x₀, hx₀⟩ := hB; ⟨x₀, by simp [hx₀]⟩⟩
  by_cases hz : z ∈ B_set
  · rw [halfSqIndicatorEReal_of_mem hz]; exact EReal.coe_ne_bot _
  · rw [halfSqIndicatorEReal_of_notMem hz]; simp

/-- If `B_set` is convex, then `halfSqIndicatorEReal B_set` has convex real epigraph. -/
theorem convex_epigraph_halfSqIndicatorEReal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {B_set : Set X} (hB : Convex ℝ B_set) :
    Convex ℝ {p : X × ℝ | halfSqIndicatorEReal B_set p.1 ≤ p.2} := by
  classical
  have hconvOn : ConvexOn ℝ B_set (fun x : X ↦ ‖x‖ ^ 2 / 2) := by
    refine ⟨hB, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  rw [TauCeti.convexOn_iff_convex_epigraph_ite] at hconvOn
  convert hconvOn using 1; ext ⟨z, r⟩; by_cases hz : z ∈ B_set <;> simp [hz]

/-- If `B_set` is closed, then `halfSqIndicatorEReal B_set` is lower semicontinuous. -/
theorem lowerSemicontinuous_halfSqIndicatorEReal {X : Type*} [NormedAddCommGroup X]
    {B_set : Set X} (hB : IsClosed B_set) : LowerSemicontinuous (halfSqIndicatorEReal B_set) := by
  classical
  intro x a ha
  by_cases hx : x ∈ B_set
  · rw [halfSqIndicatorEReal_of_mem hx] at ha
    have hcont : Continuous (fun y : X ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr ((continuous_norm.pow 2).div_const 2)
    filter_upwards [(hcont.tendsto x).eventually (isOpen_Ioi.mem_nhds ha)] with y hy
    refine hy.trans_le ?_
    by_cases hmem : y ∈ B_set
    · rw [halfSqIndicatorEReal_of_mem hmem]
    · rw [halfSqIndicatorEReal_of_notMem hmem]; exact le_top
  · filter_upwards [hB.isOpen_compl.mem_nhds hx] with y hy
    rw [halfSqIndicatorEReal_of_notMem hy]
    rw [halfSqIndicatorEReal_of_notMem hx] at ha; exact ha

/-- If `B_set` is nonempty and convex, then `halfSqIndicatorEReal B_set` is uniformly convex. -/
theorem isUniformlyConvex_halfSqIndicatorEReal {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {B_set : Set X} (hB_ne : B_set.Nonempty) (hB_conv : Convex ℝ B_set) :
    IsUniformlyConvex (halfSqIndicatorEReal B_set) := by
  classical
  refine ⟨isProperPotential_halfSqIndicatorEReal hB_ne,
    fun t ↦ ENNReal.ofReal (t ^ 2 / 2), isIncreasingModulus_half_sq.1, ?_⟩
  intro x y lam hlam
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam.2
  by_cases hx : x ∈ B_set
  · by_cases hy : y ∈ B_set
    · rw [halfSqIndicatorEReal_of_mem (hB_conv hx hy h1m.le hlam.1.le (sub_add_cancel 1 lam)),
        halfSqIndicatorEReal_of_mem hx, halfSqIndicatorEReal_of_mem hy]
      exact isUniformlyConvexWith_half_norm_sq hlam
    · rw [halfSqIndicatorEReal_of_notMem hy, EReal.coe_mul_add_coe_mul_eq_top h1m hlam.1
        ((isProperPotential_halfSqIndicatorEReal hB_ne).ne_bot x) (by simp) (.inr rfl)]
      exact le_top
  · rw [halfSqIndicatorEReal_of_notMem hx, EReal.coe_mul_add_coe_mul_eq_top h1m hlam.1 (by simp)
      ((isProperPotential_halfSqIndicatorEReal hB_ne).ne_bot y) (.inl rfl)]
    exact le_top

/-- Positive scalar multiplication preserves `IsProperPotential`. -/
theorem isProperPotential_coe_mul_of_pos {X : Type*} {φ : X → EReal}
    (hφ : IsProperPotential φ) {c : ℝ} (hc : 0 < c) :
    IsProperPotential (fun x ↦ (c : EReal) * φ x) := by
  refine ⟨fun z ↦ ?_, ?_⟩
  · dsimp only
    induction hz : φ z with
    | bot => exact absurd hz (hφ.ne_bot z)
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.coe_mul_top_of_pos hc]; simp
  · obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
    refine ⟨z₀, ?_⟩
    dsimp only
    rw [← EReal.coe_toReal hz₀ (hφ.ne_bot z₀), ← EReal.coe_mul]
    exact EReal.coe_ne_top _

/-- Positive scalar multiplication preserves `LowerSemicontinuous`. -/
theorem lowerSemicontinuous_coe_mul_of_pos {X : Type*} [TopologicalSpace X] {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) {c : ℝ} (hc : 0 < c) :
    LowerSemicontinuous (fun x ↦ (c : EReal) * φ x) := by
  intro x a ha
  induction a with
  | bot =>
    have hx_bot : ⊥ < φ x := bot_lt_iff_ne_bot.mpr fun hx ↦ by
      dsimp only at ha
      rw [hx, EReal.coe_mul_bot_of_pos hc] at ha
      exact lt_irrefl ⊥ ha
    filter_upwards [hlsc x ⊥ hx_bot] with y hy
    simp only [gt_iff_lt, bot_lt_iff_ne_bot] at hy ⊢
    intro hyb
    induction hy0 : φ y with
    | bot => exact hy hy0
    | coe r => rw [hy0, ← EReal.coe_mul] at hyb; exact EReal.coe_ne_bot _ hyb
    | top => rw [hy0, EReal.coe_mul_top_of_pos hc] at hyb; simp at hyb
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    have hlt : ((r / c : ℝ) : EReal) < φ x := by
      by_contra! hle
      have hmul := (EReal.coe_mul_le_coe_mul_iff hc (φ x) ((r / c : ℝ) : EReal)).mpr hle
      rw [← EReal.coe_mul, mul_div_cancel₀ r hc.ne'] at hmul
      exact not_lt_of_ge hmul ha
    filter_upwards [hlsc x _ hlt] with y hy
    by_contra! hle
    have hmul := (EReal.coe_mul_le_coe_mul_iff (inv_pos.mpr hc) ((c : EReal) * φ y)
      (r : EReal)).mpr hle
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul,
      ← EReal.coe_mul, inv_mul_eq_div] at hmul
    exact not_lt_of_ge hmul hy

/-- Positive scalar multiplication preserves `IsUniformlyConvex`. -/
theorem isUniformlyConvex_coe_mul_of_pos {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {φ : X → EReal} (hφ : IsUniformlyConvex φ) {c : ℝ} (hc : 0 < c) :
    IsUniformlyConvex (fun x ↦ (c : EReal) * φ x) := by
  obtain ⟨hprop, ψ, hψ, huc⟩ := hφ
  refine ⟨isProperPotential_coe_mul_of_pos hprop hc,
    fun t ↦ ENNReal.ofReal c * ψ t, hψ.const_mul (ENNReal.ofReal_pos.mpr hc).ne', ?_⟩
  intro x y lam hlam
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hprod : 0 < lam * (1 - lam) := mul_pos hlam.1 h1m
  have hprop_c := isProperPotential_coe_mul_of_pos hprop hc
  rcases eq_or_ne (φ x) ⊤ with hx | hx
  · rw [EReal.coe_mul_add_coe_mul_eq_top h1m hlam.1 (hprop_c.ne_bot x) (hprop_c.ne_bot y)
      (.inl (hx ▸ EReal.coe_mul_top_of_pos hc))]
    exact le_top
  rcases eq_or_ne (φ y) ⊤ with hy | hy
  · rw [EReal.coe_mul_add_coe_mul_eq_top h1m hlam.1 (hprop_c.ne_bot x) (hprop_c.ne_bot y)
      (.inr (hy ▸ EReal.coe_mul_top_of_pos hc))]
    exact le_top
  set z : X := (1 - lam) • x + lam • y
  have hxy := huc hlam (x := x) (y := y)
  have hfx : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal hx (hprop.ne_bot x)).symm
  have hfy : φ y = ((φ y).toReal : EReal) := (EReal.coe_toReal hy (hprop.ne_bot y)).symm
  have hrhs_eq : ((1 - lam : ℝ) : EReal) * φ x + (lam : EReal) * φ y =
      (((1 - lam) * (φ x).toReal + lam * (φ y).toReal : ℝ) : EReal) := by
    conv_lhs => rw [hfx, hfy]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  rw [hrhs_eq] at hxy
  have hψ_fin : ψ ‖x - y‖ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hprod,
      EReal.add_top_of_ne_bot (hprop.ne_bot z)] at hxy
    exact EReal.coe_ne_top _ (top_le_iff.mp hxy)
  have hz_fin : φ z ≠ ⊤ := fun htop ↦ by
    have hnb : ((lam * (1 - lam) : ℝ) : EReal) * (ψ ‖x - y‖ : EReal) ≠ ⊥ := by
      rw [← EReal.coe_ennreal_toReal hψ_fin, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    rw [htop, EReal.top_add_of_ne_bot hnb] at hxy
    exact EReal.coe_ne_top _ (top_le_iff.mp hxy)
  have hfz : φ z = ((φ z).toReal : EReal) := (EReal.coe_toReal hz_fin (hprop.ne_bot z)).symm
  have hψz : (ψ ‖x - y‖ : EReal) = ((ψ ‖x - y‖).toReal : EReal) := by
    rw [EReal.coe_ennreal_toReal hψ_fin]
  have hreal : (φ z).toReal + (lam * (1 - lam)) * (ψ ‖x - y‖).toReal ≤
      (1 - lam) * (φ x).toReal + lam * (φ y).toReal := by
    rw [hfz, hψz, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hxy; exact hxy
  have hfz_mul : (c : EReal) * φ z = ((c * (φ z).toReal : ℝ) : EReal) := by
    conv_lhs => rw [hfz]; rw [← EReal.coe_mul]
  have hfx_mul : (c : EReal) * φ x = ((c * (φ x).toReal : ℝ) : EReal) := by
    conv_lhs => rw [hfx]; rw [← EReal.coe_mul]
  have hfy_mul : (c : EReal) * φ y = ((c * (φ y).toReal : ℝ) : EReal) := by
    conv_lhs => rw [hfy]; rw [← EReal.coe_mul]
  dsimp only
  rw [hfz_mul, hfx_mul, hfy_mul, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
    max_eq_left hc.le, hψz]
  repeat rw [← EReal.coe_mul]
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith [mul_le_mul_of_nonneg_left hreal hc.le]

end RegularityAndUniformConvexity

/-! ### 2. Exact Proximal Evaluation Formulas (Eqs. (44) and (45)) -/

section ProximalFormulas

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Subdifferential scaling equivalence for positive real multiples of a potential. -/
theorem mem_subdifferential_coe_mul_iff {φ : X → EReal} {c : ℝ} (hc : 0 < c) {p w : X} :
    w ∈ TauCeti.subdifferential (innerₗ X) (fun x ↦ (c : EReal) * φ x) p ↔
      c⁻¹ • w ∈ TauCeti.subdifferential (innerₗ X) φ p := by
  simp only [TauCeti.mem_subdifferential_iff, innerₗ_apply_apply, real_inner_smul_right]
  have hbot_iff : ∀ z, (c : EReal) * φ z ≠ ⊥ ↔ φ z ≠ ⊥ := fun z ↦ by
    induction hz : φ z with
    | bot => simp [EReal.coe_mul_bot_of_pos hc]
    | coe r => simp [← EReal.coe_mul]
    | top => simp [EReal.coe_mul_top_of_pos hc]
  have htop_iff : ∀ z, (c : EReal) * φ z ≠ ⊤ ↔ φ z ≠ ⊤ := fun z ↦ by
    induction hz : φ z with
    | bot => simp [EReal.coe_mul_bot_of_pos hc]
    | coe r => simp [← EReal.coe_mul]
    | top => simp [EReal.coe_mul_top_of_pos hc]
  rw [hbot_iff p, htop_iff p]
  refine and_congr_right fun hnb ↦ and_congr_right fun hnt ↦ forall_congr' fun x' ↦ ?_
  have hfp : φ p = ((φ p).toReal : EReal) := (EReal.coe_toReal hnt hnb).symm
  have hcfp : (c : EReal) * φ p = ((c * (φ p).toReal : ℝ) : EReal) := by
    conv_lhs => rw [hfp]; rw [← EReal.coe_mul]
  cases hx' : φ x' with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hc]
    refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim ?_⟩
    · rw [hcfp, ← EReal.coe_add] at h; exact EReal.coe_ne_bot _ (le_bot_iff.mp h)
    · rw [hfp, ← EReal.coe_add] at h; exact EReal.coe_ne_bot _ (le_bot_iff.mp h)
  | top => rw [EReal.coe_mul_top_of_pos hc]; simp
  | coe r =>
    rw [hcfp, hfp, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h
    · calc (φ p).toReal + c⁻¹ * ⟪x' - p, w⟫_ℝ
          = c⁻¹ * (c * (φ p).toReal + ⟪x' - p, w⟫_ℝ) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * (c * r) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
        _ = r := by field_simp [hc.ne']
    · calc c * (φ p).toReal + ⟪x' - p, w⟫_ℝ
          = c * ((φ p).toReal + c⁻¹ * ⟪x' - p, w⟫_ℝ) := by field_simp [hc.ne']
        _ ≤ c * r := mul_le_mul_of_nonneg_left h hc.le

/-- Unit-step proximal evaluation of `(τ : EReal) * φ` equals `proximalOp φ τ`. -/
theorem proximalOp_coe_mul_one {φ : X → EReal}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {p : X × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ) (u : X) :
    proximalOp (fun x ↦ (τ : EReal) * φ x) 1 u = proximalOp φ τ u := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  rw [show (fun x ↦ (τ : EReal) * φ x) = (fun x ↦ ((τ : ℝ) : EReal) * φ x) from rfl]
  symm
  rw [eq_proximalOp_iff_mem_subdifferential (isProperPotential_coe_mul_of_pos hφ hτ_pos)
    ((TauCeti.convex_epigraph_coe_mul_iff hτ_pos φ).mpr hconv)
    (lowerSemicontinuous_coe_mul_of_pos hlsc hτ_pos) zero_lt_one,
    NNReal.coe_one, inv_one, one_smul, mem_subdifferential_coe_mul_iff hτ_pos]
  exact smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ u

/-- Proximal operator of the indicator `MonotoneOperator.indicatorEReal A_set` equals
`Metric.nearestPointProj A_set`. -/
theorem proximalOp_indicatorEReal_eq_nearestPointProj {A_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    {τ : ℝ≥0} (hτ : 0 < τ) (u : X) :
    proximalOp (MonotoneOperator.indicatorEReal A_set) τ u = Metric.nearestPointProj A_set u := by
  rw [← MonotoneOperator.resolvent_subdifferential_eq_proximalOp
      (isProperPotential_indicatorEReal hA_ne) (convex_epigraph_indicatorEReal hA_conv)
      (lowerSemicontinuous_indicatorEReal hA_closed) hτ u,
    MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hA_ne hA_closed hA_conv
      (NNReal.coe_pos.2 hτ) u]

/-- Unit-step proximal operator of `(τ : EReal) * MonotoneOperator.indicatorEReal A_set` equals
`Metric.nearestPointProj A_set`. -/
theorem proximalOp_coe_mul_indicatorEReal_one {A_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    {τ : ℝ≥0} (hτ : 0 < τ) (u : X) :
    proximalOp (fun x ↦ (τ : EReal) * MonotoneOperator.indicatorEReal A_set x) 1 u =
      Metric.nearestPointProj A_set u := by
  rw [proximalOp_coe_mul_one (isProperPotential_indicatorEReal hA_ne)
      (convex_epigraph_indicatorEReal hA_conv) (lowerSemicontinuous_indicatorEReal hA_closed) hτ u,
    proximalOp_indicatorEReal_eq_nearestPointProj hA_ne hA_closed hA_conv hτ u]

/-- Proximal operator of `halfSqIndicatorEReal B_set` at step `τ > 0` equals
`Metric.nearestPointProj B_set (γ • u)` with `γ = 1 / ((τ : ℝ) + 1)`. -/
theorem proximalOp_halfSqIndicatorEReal_eq_nearestPointProj {B_set : Set X}
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {τ : ℝ≥0} (hτ : 0 < τ) {γ : ℝ} (hγ : γ = 1 / ((τ : ℝ) + 1)) (u : X) :
    proximalOp (halfSqIndicatorEReal B_set) τ u = Metric.nearestPointProj B_set (γ • u) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hc_pos : 0 < (τ : ℝ)⁻¹ * ((τ : ℝ) + 1) := by positivity
  symm
  rw [eq_proximalOp_iff_mem_subdifferential (isProperPotential_halfSqIndicatorEReal hB_ne)
      (convex_epigraph_halfSqIndicatorEReal hB_conv)
      (lowerSemicontinuous_halfSqIndicatorEReal hB_closed) hτ,
    halfSqIndicatorEReal_eq_quadIndicator,
    MonotoneOperator.subdifferential_quadIndicator_eq hB_conv zero_le_one,
    MonotoneOperator.mem_opAdd_iff]
  set p : X := Metric.nearestPointProj B_set (γ • u)
  refine ⟨(1 : ℝ) • p, MonotoneOperator.mem_ofFun_iff.mpr rfl,
    (τ : ℝ)⁻¹ • (u - p) - p, ?_, by rw [one_smul]; exact add_sub_cancel p ((τ : ℝ)⁻¹ • (u - p))⟩
  have hnorm := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
    hB_ne hB_closed hB_conv (γ • u)
  have heq : (τ : ℝ)⁻¹ • (u - p) - p = ((τ : ℝ)⁻¹ * ((τ : ℝ) + 1)) • (γ • u - p) := by
    rw [hγ]; simp only [smul_sub, smul_smul]
    rw [show (τ : ℝ)⁻¹ * ((τ : ℝ) + 1) * (1 / ((τ : ℝ) + 1)) = (τ : ℝ)⁻¹ by
      field_simp [hτ_pos.ne'], show (τ : ℝ)⁻¹ * ((τ : ℝ) + 1) = (τ : ℝ)⁻¹ + 1 by
      field_simp [hτ_pos.ne']; ring, add_smul, one_smul]
    abel
  rw [heq]; exact VariationalAnalysis.smul_mem_convexNormalCone hc_pos.le hnorm

/-- Unit-step proximal operator of `(τ : EReal) * halfSqIndicatorEReal B_set` equals
`Metric.nearestPointProj B_set (γ • u)` with `γ = 1 / ((τ : ℝ) + 1)`. -/
theorem proximalOp_coe_mul_halfSqIndicatorEReal_one {B_set : Set X}
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {τ : ℝ≥0} (hτ : 0 < τ) {γ : ℝ} (hγ : γ = 1 / ((τ : ℝ) + 1)) (u : X) :
    proximalOp (fun x ↦ (τ : EReal) * halfSqIndicatorEReal B_set x) 1 u =
      Metric.nearestPointProj B_set (γ • u) := by
  rw [proximalOp_coe_mul_one (isProperPotential_halfSqIndicatorEReal hB_ne)
      (convex_epigraph_halfSqIndicatorEReal hB_conv)
      (lowerSemicontinuous_halfSqIndicatorEReal hB_closed) hτ u,
    proximalOp_halfSqIndicatorEReal_eq_nearestPointProj hB_ne hB_closed hB_conv hτ hγ u]

/-- Identification of the unit-step proximal operator of `(τ : EReal) * halfSqIndicatorEReal B_set`
with `proximalOp (MonotoneOperator.indicatorEReal B_set) τ (γ • u)`. -/
theorem proximalOp_coe_mul_halfSqIndicatorEReal_one_eq_proximalOp {B_set : Set X}
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {τ : ℝ≥0} (hτ : 0 < τ) {γ : ℝ} (hγ : γ = 1 / ((τ : ℝ) + 1)) (u : X) :
    proximalOp (fun x ↦ (τ : EReal) * halfSqIndicatorEReal B_set x) 1 u =
      proximalOp (MonotoneOperator.indicatorEReal B_set) τ (γ • u) := by
  rw [proximalOp_coe_mul_halfSqIndicatorEReal_one hB_ne hB_closed hB_conv hτ hγ u,
    proximalOp_indicatorEReal_eq_nearestPointProj hB_ne hB_closed hB_conv hτ (γ • u)]

end ProximalFormulas

/-! ### 3. Reflected Proximal and Relaxed Douglas–Rachford Operators -/

section ReflectedAndRelaxedDR

/-- Reflected proximal operator `R_{τ h}(u) = 2 • prox_{τ h}(u) - u`. -/
noncomputable def reflectedProx {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : X → EReal) (τ : ℝ≥0) (u : X) : X :=
  (2 : ℝ) • proximalOp h τ u - u

/-- Definitional unfolding of `reflectedProx`. -/
theorem reflectedProx_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : X → EReal) (τ : ℝ≥0) (u : X) :
    reflectedProx h τ u = (2 : ℝ) • proximalOp h τ u - u := by
  unfold reflectedProx; rfl

/-- Pointwise evaluation formula for `reflectedProx`. -/
@[simp, grind =] theorem reflectedProx_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : X → EReal) (τ : ℝ≥0) (u : X) :
    reflectedProx h τ u = (2 : ℝ) • proximalOp h τ u - u := by
  unfold reflectedProx; rfl

/-- The relaxed Douglas–Rachford operator
`T(u) = (1 - lam) • u + lam • reflectedProx g τ (reflectedProx f τ u)`. -/
noncomputable def relaxedDROp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X → EReal) (τ : ℝ≥0) (lam : ℝ) (u : X) : X :=
  (1 - lam) • u + lam • reflectedProx g τ (reflectedProx f τ u)

/-- Definitional unfolding of `relaxedDROp`. -/
theorem relaxedDROp_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X → EReal) (τ : ℝ≥0) (lam : ℝ) (u : X) :
    relaxedDROp f g τ lam u = (1 - lam) • u + lam • reflectedProx g τ (reflectedProx f τ u) := by
  unfold relaxedDROp; rfl

/-- Pointwise evaluation formula for `relaxedDROp`. -/
@[simp, grind =] theorem relaxedDROp_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X → EReal) (τ : ℝ≥0) (lam : ℝ) (u : X) :
    relaxedDROp f g τ lam u = (1 - lam) • u + lam • reflectedProx g τ (reflectedProx f τ u) := by
  unfold relaxedDROp; rfl

/-- The unit-step (`τ = 1`) relaxed Douglas–Rachford operator. -/
noncomputable def relaxedDROpOne {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X → EReal) (lam : ℝ) (u : X) : X :=
  relaxedDROp f g 1 lam u

/-- Definitional unfolding of `relaxedDROpOne`. -/
theorem relaxedDROpOne_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X → EReal) (lam : ℝ) (u : X) :
    relaxedDROpOne f g lam u = relaxedDROp f g 1 lam u := by
  unfold relaxedDROpOne; rfl

/-- Pointwise evaluation formula for `relaxedDROpOne`. -/
@[simp, grind =] theorem relaxedDROpOne_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X → EReal) (lam : ℝ) (u : X) :
    relaxedDROpOne f g lam u = relaxedDROp f g 1 lam u := by
  unfold relaxedDROpOne; rfl

/-- Expanded Douglas–Rachford shadow-difference formula:
`relaxedDROp f g τ lam u = u + (2 * lam) • (proximalOp g τ (2 • proximalOp f τ u - u) -
proximalOp f τ u)`. -/
theorem relaxedDROp_eq_add_smul_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X → EReal) (τ : ℝ≥0) (lam : ℝ) (u : X) :
    relaxedDROp f g τ lam u =
      u + (2 * lam) • (proximalOp g τ ((2 : ℝ) • proximalOp f τ u - u) - proximalOp f τ u) := by
  simp only [relaxedDROp_apply, reflectedProx_apply]; module

/-- Convex combination of `id` and a `1`-Lipschitz map is `1`-Lipschitz for `lam ∈ [0, 1]`. -/
theorem lipschitzWith_one_convexCombo {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : X → X} (hN : LipschitzWith 1 N) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    LipschitzWith 1 (fun u ↦ (1 - lam) • u + lam • N u) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hdiff : ((1 - lam) • x + lam • N x) - ((1 - lam) • y + lam • N y) =
      (1 - lam) • (x - y) + lam • (N x - N y) := by rw [smul_sub, smul_sub]; abel
  have hN_le : ‖N x - N y‖ ≤ ‖x - y‖ := by
    simpa only [← dist_eq_norm, NNReal.coe_one, one_mul] using hN.dist_le_mul x y
  have h1m_nn : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  rw [hdiff]
  calc ‖(1 - lam) • (x - y) + lam • (N x - N y)‖
      ≤ ‖(1 - lam) • (x - y)‖ + ‖lam • (N x - N y)‖ := norm_add_le _ _
    _ = (1 - lam) * ‖x - y‖ + lam * ‖N x - N y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1m_nn, Real.norm_of_nonneg hlam0]
    _ ≤ (1 - lam) * ‖x - y‖ + lam * ‖x - y‖ := by linarith [mul_le_mul_of_nonneg_left hN_le hlam0]
    _ = ‖x - y‖ := by ring

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `reflectedProx h τ` for proper convex lsc `h`
and `τ > 0`. -/
theorem lipschitzWith_one_reflectedProx {h : X → EReal}
    (hh : IsProperPotential h) (hconv : Convex ℝ {p : X × ℝ | h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous h) {τ : ℝ≥0} (hτ : 0 < τ) :
    LipschitzWith 1 (reflectedProx h τ) := by
  have hlip := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
    (isFirmlyNonexpansive_proximalOp hh hconv hlsc hτ)
  rw [show reflectedProx h τ = fun x ↦ (2 : ℝ) • proximalOp h τ x - x from
    funext (reflectedProx_def h τ)]
  exact hlip

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `relaxedDROp f g τ lam` when `lam ∈ [0, 1]`. -/
theorem lipschitzWith_one_relaxedDROp {f g : X → EReal}
    (hf : IsProperPotential f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : IsProperPotential g) (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ : ℝ≥0} (hτ : 0 < τ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    LipschitzWith 1 (relaxedDROp f g τ lam) := by
  have hRf := lipschitzWith_one_reflectedProx hf hf_conv hf_lsc hτ
  have hRg := lipschitzWith_one_reflectedProx hg hg_conv hg_lsc hτ
  have hcomp : LipschitzWith 1 (fun u ↦ reflectedProx g τ (reflectedProx f τ u)) := by
    change LipschitzWith 1 (reflectedProx g τ ∘ reflectedProx f τ)
    simpa only [mul_one] using (hRg.comp hRf : LipschitzWith (1 * 1) _)
  rw [show relaxedDROp f g τ lam =
      fun u ↦ (1 - lam) • u + lam • reflectedProx g τ (reflectedProx f τ u) from
      funext (relaxedDROp_def f g τ lam)]
  exact lipschitzWith_one_convexCombo hcomp hlam0 hlam1

/-- Specialization of `relaxedDROp` to `(indicatorEReal A_set, halfSqIndicatorEReal B_set)` in
`(f, g)` order. -/
theorem relaxedDROp_indicator_halfSq_eq {A_set B_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {τ : ℝ≥0} (hτ : 0 < τ) {γ : ℝ} (hγ : γ = 1 / ((τ : ℝ) + 1)) (lam : ℝ) (u : X) :
    relaxedDROp (MonotoneOperator.indicatorEReal A_set) (halfSqIndicatorEReal B_set) τ lam u =
      u + (2 * lam) • (Metric.nearestPointProj B_set
        (γ • ((2 : ℝ) • Metric.nearestPointProj A_set u - u)) -
        Metric.nearestPointProj A_set u) := by
  rw [relaxedDROp_eq_add_smul_sub,
    proximalOp_indicatorEReal_eq_nearestPointProj hA_ne hA_closed hA_conv hτ u,
    proximalOp_halfSqIndicatorEReal_eq_nearestPointProj hB_ne hB_closed hB_conv hτ hγ]

/-- Unit-step specialization of `relaxedDROpOne` to scaled `(indicatorEReal A_set,
halfSqIndicatorEReal B_set)` in `(f, g)` order. -/
theorem relaxedDROpOne_coe_mul_indicator_halfSq_eq {A_set B_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {τ : ℝ≥0} (hτ : 0 < τ) {γ : ℝ} (hγ : γ = 1 / ((τ : ℝ) + 1)) (lam : ℝ) (u : X) :
    relaxedDROpOne (fun x ↦ (τ : EReal) * MonotoneOperator.indicatorEReal A_set x)
        (fun x ↦ (τ : EReal) * halfSqIndicatorEReal B_set x) lam u =
      u + (2 * lam) • (Metric.nearestPointProj B_set
        (γ • ((2 : ℝ) • Metric.nearestPointProj A_set u - u)) -
        Metric.nearestPointProj A_set u) := by
  rw [relaxedDROpOne_apply, relaxedDROp_eq_add_smul_sub,
    proximalOp_coe_mul_indicatorEReal_one hA_ne hA_closed hA_conv hτ u,
    proximalOp_coe_mul_halfSqIndicatorEReal_one hB_ne hB_closed hB_conv hτ hγ]

/-- Swapped specialization of `relaxedDROp` to `(halfSqIndicatorEReal B_set, indicatorEReal A_set)`
matching the projection order of Algorithm 1. -/
theorem relaxedDROp_halfSq_indicator_eq {A_set B_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {τ : ℝ≥0} (hτ : 0 < τ) {γ : ℝ} (hγ : γ = 1 / ((τ : ℝ) + 1)) (lam : ℝ) (u : X) :
    relaxedDROp (halfSqIndicatorEReal B_set) (MonotoneOperator.indicatorEReal A_set) τ lam u =
      u + (2 * lam) • (Metric.nearestPointProj A_set
        ((2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u) -
        Metric.nearestPointProj B_set (γ • u)) := by
  rw [relaxedDROp_eq_add_smul_sub,
    proximalOp_halfSqIndicatorEReal_eq_nearestPointProj hB_ne hB_closed hB_conv hτ hγ u,
    proximalOp_indicatorEReal_eq_nearestPointProj hA_ne hA_closed hA_conv hτ]

/-- Swapped unit-step specialization of `relaxedDROpOne` to scaled `(halfSqIndicatorEReal B_set,
indicatorEReal A_set)` matching the projection order of Algorithm 1. -/
theorem relaxedDROpOne_coe_mul_halfSq_indicator_eq {A_set B_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {τ : ℝ≥0} (hτ : 0 < τ) {γ : ℝ} (hγ : γ = 1 / ((τ : ℝ) + 1)) (lam : ℝ) (u : X) :
    relaxedDROpOne (fun x ↦ (τ : EReal) * halfSqIndicatorEReal B_set x)
        (fun x ↦ (τ : EReal) * MonotoneOperator.indicatorEReal A_set x) lam u =
      u + (2 * lam) • (Metric.nearestPointProj A_set
        ((2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u) -
        Metric.nearestPointProj B_set (γ • u)) := by
  rw [relaxedDROpOne_apply, relaxedDROp_eq_add_smul_sub,
    proximalOp_coe_mul_halfSqIndicatorEReal_one hB_ne hB_closed hB_conv hτ hγ u,
    proximalOp_coe_mul_indicatorEReal_one hA_ne hA_closed hA_conv hτ]

end ReflectedAndRelaxedDR

end Papers.arxiv_2602_07851
