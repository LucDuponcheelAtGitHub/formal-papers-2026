module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2604_00714.MultidimBoxKernel

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinatewise and Multidimensional Riemann–Liouville Operators on $C([a, T], \mathbb{R})$

This module constructs and analyzes coordinatewise (`coordRLCont`) and multidimensional
(`multidimRLCont`) Riemann–Liouville fractional integral operators on continuous functions
$C([a, T], \mathbb{R})$ for *Characterizations of fractional operators via integral transforms*
(`arXiv:2604.00714v2`) by Daniel Cao Labora and Marc Jornet, proved in Lean with standard axioms.
-/

@[expose] public section

namespace Papers.arxiv_2604_00714

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Coordinatewise and Multidimensional Operators on $C([a, T], \mathbb{R})$ -/

/-- Coordinatewise clamping onto $[a, b]$. -/
noncomputable def clampCoord {a b : ℝ} (u : ℝ) : ℝ :=
  max a (min b u)

lemma clampCoord_mem_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    clampCoord (a := a) (b := b) u ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma clampCoord_eq_self {a b u : ℝ} (hu : u ∈ Set.Icc a b) :
    clampCoord (a := a) (b := b) u = u := by
  simp [clampCoord, min_eq_right hu.2, max_eq_right hu.1]

/-- Coordinatewise clamping of $x \in \mathbb{R}^n$ onto `closedBox a T`. -/
noncomputable def clampToClosedBox {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j ≤ T j)
    (x : Fin n → ℝ) : closedBox a T :=
  ⟨fun j ↦ clampCoord (a := a j) (b := T j) (x j),
    mem_closedBox_iff.mpr fun j ↦ clampCoord_mem_Icc (haT j) (x j)⟩

@[simp]
lemma clampToClosedBox_apply {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j ≤ T j)
    (x : Fin n → ℝ) (j : Fin n) :
    (clampToClosedBox haT x).1 j = clampCoord (a := a j) (b := T j) (x j) := rfl

lemma continuous_clampToClosedBox {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j ≤ T j) :
    Continuous (clampToClosedBox haT) :=
  Continuous.subtype_mk
    (continuous_pi fun j ↦ continuous_const.max (continuous_const.min (continuous_apply j))) _

lemma clampToClosedBox_eq_self {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j ≤ T j)
    {x : Fin n → ℝ} (hx : x ∈ closedBox a T) :
    (clampToClosedBox haT x).1 = x :=
  funext fun j ↦ clampCoord_eq_self (mem_closedBox_iff.mp hx j)

lemma clampBox_mem_closedBox {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    (x : closedBox a T) (i : Fin n) (u : ℝ) :
    Function.update x.1 i (clampCoord (a := a i) (b := T i) u) ∈ closedBox a T := by
  rw [mem_closedBox_iff]; intro j
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact clampCoord_mem_Icc (haT j) u
  · simp only [Function.update_of_ne hji]; exact mem_closedBox_iff.mp x.2 j

private lemma continuous_clampBox_one {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j ≤ T j)
    (x : closedBox a T) (i : Fin n) :
    Continuous (fun u : ℝ ↦
      (⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) u),
        clampBox_mem_closedBox haT x i u⟩ : closedBox a T)) :=
  Continuous.subtype_mk (continuous_pi fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp only [Function.update_self, clampCoord]
      exact continuous_const.max (continuous_const.min continuous_id)
    · simp only [Function.update_of_ne hki]; exact continuous_const) _

lemma continuous_coordRLCont_aux {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j ≤ T j)
    (i : Fin n) {β : ℝ} (hβ : 0 < β) (f : C(closedBox a T, ℝ)) :
    Continuous (fun x : closedBox a T ↦
      ∫ u in Ioo (a i) (x.1 i),
        ((x.1 i - u) ^ (β - 1) / Real.Gamma β) *
          f ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) u),
            clampBox_mem_closedBox haT x i u⟩) := by
  rcases eq_or_lt_of_le (haT i) with h_eq | h_lt
  · refine continuous_zero.congr fun x ↦ ?_
    have hx := mem_closedBox_iff.mp x.2 i
    rw [show x.1 i = a i by linarith]; simp
  · let μ : Measure ℝ := volume.restrict (Ioo 0 (T i - a i))
    let gCont : C(closedBox a T × ℝ, ℝ) :=
      f.comp
        { toFun := fun p ↦ ⟨Function.update p.1.1 i (clampCoord (a := a i) (b := T i) p.2),
            clampBox_mem_closedBox haT p.1 i p.2⟩
          continuous_toFun := Continuous.subtype_mk
            (continuous_pi fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp only [Function.update_self]
                exact continuous_const.max (continuous_const.min continuous_snd)
              · simp only [Function.update_of_ne hji]
                exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)) _ }
    let F : closedBox a T → ℝ → ℝ := fun x w ↦
      (Ioo 0 (x.1 i - a i)).indicator
        (fun w ↦ (w ^ (β - 1) / Real.Gamma β) * gCont (x, x.1 i - w)) w
    have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hdom : Integrable (fun w : ℝ ↦ (‖f‖ / Real.Gamma β) * w ^ (β - 1)) μ := by
      have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ (β - 1)) volume 0 (T i - a i) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le
        (sub_pos.mpr h_lt).le).mp h0).const_mul _
    have hcontF : Continuous (fun x : closedBox a T ↦ ∫ w, F x w ∂μ) := by
      rw [continuous_iff_continuousAt]; intro x₀
      refine continuousAt_of_dominated ?_ ?_ hdom ?_
      · exact Eventually.of_forall fun x ↦ AEStronglyMeasurable.indicator
          ((((measurable_id.pow_const (β - 1)).div_const _).aestronglyMeasurable).mul
            (gCont.continuous.comp
              (continuous_const.prodMk (continuous_const.sub continuous_id))).aestronglyMeasurable)
          measurableSet_Ioo
      · refine Eventually.of_forall fun x ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        by_cases hwx : w ∈ Ioo 0 (x.1 i - a i)
        · simp only [F, indicator_of_mem hwx, norm_mul, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos hw.1 _), abs_of_pos hG]
          have hfg : |gCont (x, x.1 i - w)| ≤ ‖f‖ := by
            simpa [gCont, Real.norm_eq_abs] using f.norm_coe_le_norm
              ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) (x.1 i - w)),
                clampBox_mem_closedBox haT x i (x.1 i - w)⟩
          calc w ^ (β - 1) / Real.Gamma β * |gCont (x, x.1 i - w)|
              ≤ w ^ (β - 1) / Real.Gamma β * ‖f‖ :=
                mul_le_mul_of_nonneg_left hfg (div_nonneg (Real.rpow_nonneg hw.1.le _) hG.le)
            _ = ‖f‖ / Real.Gamma β * w ^ (β - 1) := by ring
        · simp only [F, indicator_of_notMem hwx, norm_zero]
          exact mul_nonneg (div_nonneg (norm_nonneg f) hG.le) (Real.rpow_nonneg hw.1.le _)
      · have hne : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ x₀.1 i - a i := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with w hw hne'
        have hxi_cont : Continuous fun x : closedBox a T ↦ x.1 i :=
          (continuous_apply i).comp continuous_subtype_val
        rcases lt_or_gt_of_ne hne' with hlt_w | hgt_w
        · have hcont_pt : ContinuousAt
              (fun x : closedBox a T ↦ (w ^ (β - 1) / Real.Gamma β) * gCont (x, x.1 i - w)) x₀ :=
            continuousAt_const.mul (gCont.continuous.continuousAt.comp
              (continuousAt_id.prodMk (hxi_cont.continuousAt.sub continuousAt_const)))
          refine hcont_pt.congr ?_
          filter_upwards [(isOpen_lt continuous_const hxi_cont).mem_nhds
            (show w + a i < x₀.1 i by linarith)] with x hx
          have hx' : w + a i < x.1 i := hx
          dsimp only [F]
          rw [indicator_of_mem (s := Ioo 0 (x.1 i - a i)) ⟨hw.1, by linarith⟩]
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isOpen_lt hxi_cont continuous_const).mem_nhds
            (show x₀.1 i < w + a i by linarith)] with x hx
          have hx' : x.1 i < w + a i := hx
          dsimp only [F]
          rw [indicator_of_notMem (s := Ioo 0 (x.1 i - a i)) fun hm ↦ by linarith [hm.2]]
    refine hcontF.congr fun x ↦ ?_
    have hx := mem_closedBox_iff.mp x.2 i
    have hsub_set : Ioo 0 (x.1 i - a i) ⊆ Ioo 0 (T i - a i) :=
      fun w hw ↦ ⟨hw.1, hw.2.trans_le (by linarith)⟩
    have hind : ∫ w, F x w ∂μ =
        ∫ w in Ioo 0 (x.1 i - a i), (w ^ (β - 1) / Real.Gamma β) * gCont (x, x.1 i - w) := by
      dsimp only [μ, F]
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left hsub_set]
    rw [hind]
    rcases eq_or_lt_of_le hx.1 with h_eq' | h_lt'
    · rw [← h_eq']; simp
    · rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (sub_pos.mpr h_lt').le,
        ← intervalIntegral.integral_of_le hx.1]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun w ↦ (w ^ (β - 1) / Real.Gamma β) * gCont (x, x.1 i - w)) (x.1 i)
        (a := a i) (b := x.1 i)
      rw [sub_self] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [gCont, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [sub_sub_cancel]

/-- Coordinatewise Riemann–Liouville fractional integral operator along coordinate $i$ of order
$\beta \ge 0$ on $C([a, T], \mathbb{R})$, mapping to the identity when $\beta = 0$. -/
noncomputable def coordRLCont {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (i : Fin n) (β : ℝ) (hβ : 0 ≤ β) :
    C(closedBox a T, ℝ) →L[ℝ] C(closedBox a T, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        if hβ0 : β = 0 then f
        else
          { toFun := fun x ↦
              ∫ u in Ioo (a i) (x.1 i),
                ((x.1 i - u) ^ (β - 1) / Real.Gamma β) *
                  f ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) u),
                    clampBox_mem_closedBox (fun j ↦ (haT j).le) x i u⟩
            continuous_toFun :=
              continuous_coordRLCont_aux (fun j ↦ (haT j).le) i
                (lt_of_le_of_ne hβ (Ne.symm hβ0)) f }
      map_add' := fun f₁ f₂ ↦ by
        by_cases hβ0 : β = 0
        · simp [hβ0]
        · have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
          simp only [hβ0, ↓reduceDIte]
          ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
          have hint : ∀ g : C(closedBox a T, ℝ), IntegrableOn
              (fun u ↦ ((x.1 i - u) ^ (β - 1) / Real.Gamma β) *
                g ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) u),
                  clampBox_mem_closedBox (fun j ↦ (haT j).le) x i u⟩)
              (Ioo (a i) (x.1 i)) volume := fun g ↦ by
            have hfc := g.continuous.comp (continuous_clampBox_one (fun j ↦ (haT j).le) x i)
            simpa [smul_eq_mul] using
              ContinuousOn.riemannLiouvilleIntegrable hβpos hfc.continuousOn (x := x.1 i)
          exact integral_add (hint f₁) (hint f₂)
      map_smul' := fun c f ↦ by
        by_cases hβ0 : β = 0
        · simp [hβ0]
        · simp only [hβ0, ↓reduceDIte, RingHom.id_apply]
          ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring }
    (if β = 0 then 1 else (T i - a i) ^ β / Real.Gamma (β + 1))
    (fun f ↦ by
      by_cases hβ0 : β = 0
      · simp [hβ0]
      · have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
        simp only [hβ0, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte]
        refine ContinuousMap.norm_le _ (mul_nonneg
          (div_nonneg (Real.rpow_nonneg (sub_pos.mpr (haT i)).le _)
            (Real.Gamma_pos_of_pos (by linarith)).le) (norm_nonneg f)) |>.mpr fun x ↦ ?_
        have hx := mem_closedBox_iff.mp x.2 i
        have hrl := norm_riemannLiouvilleIntegral_le (α := β) (a := a i) (x := x.1 i) (M := ‖f‖)
          (f := fun u ↦ f ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) u),
            clampBox_mem_closedBox (fun j ↦ (haT j).le) x i u⟩)
          hβpos hx.1 (fun _ _ ↦ f.norm_coe_le_norm _)
        simp only [riemannLiouvilleIntegral_def, smul_eq_mul] at hrl
        refine hrl.trans ?_
        have hG : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
        have hrpow : (x.1 i - a i) ^ β ≤ (T i - a i) ^ β :=
          Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (sub_le_sub_right hx.2 _) hβpos.le
        calc ‖f‖ * (x.1 i - a i) ^ β / Real.Gamma (β + 1)
            ≤ ‖f‖ * (T i - a i) ^ β / Real.Gamma (β + 1) := by gcongr
          _ = (T i - a i) ^ β / Real.Gamma (β + 1) * ‖f‖ := by ring)

/-- At order $\beta = 0$, `coordRLCont` is the identity continuous linear map. -/
@[simp, grind =]
lemma coordRLCont_zero {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j) (i : Fin n) :
    coordRLCont haT i 0 le_rfl = ContinuousLinearMap.id ℝ C(closedBox a T, ℝ) := by
  ext f x; simp [coordRLCont]

/-- Congruence of `coordRLCont` in the order parameter. -/
lemma coordRLCont_congr_order {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (i : Fin n) {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₂ : 0 ≤ β₂) (h : β₁ = β₂) :
    coordRLCont haT i β₁ h₁ = coordRLCont haT i β₂ h₂ := by
  subst h; rfl

/-- Pointwise evaluation of `coordRLCont` for strictly positive order $\beta > 0$. -/
lemma coordRLCont_apply_of_pos {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (i : Fin n) {β : ℝ} (hβ : 0 < β) (f : C(closedBox a T, ℝ)) (x : closedBox a T) :
    coordRLCont haT i β hβ.le f x =
      ∫ u in Ioo (a i) (x.1 i),
        ((x.1 i - u) ^ (β - 1) / Real.Gamma β) *
          f ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) u),
            clampBox_mem_closedBox (fun j ↦ (haT j).le) x i u⟩ := by
  simp only [coordRLCont, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    hβ.ne', ↓reduceDIte, ContinuousMap.coe_mk]

/-- Semigroup law along a single coordinate on $C([a, T], \mathbb{R})$:
$I_i^\alpha \circ I_i^\beta = I_i^{\alpha + \beta}$ for $\alpha, \beta \ge 0$. -/
theorem coordRLCont_comp_same {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (i : Fin n) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (coordRLCont haT i α hα).comp (coordRLCont haT i β hβ) =
      coordRLCont haT i (α + β) (add_nonneg hα hβ) := by
  rcases eq_or_lt_of_le hα with rfl | hαpos
  · rw [coordRLCont_zero, ContinuousLinearMap.id_comp]
    exact coordRLCont_congr_order haT i hβ _ (zero_add β).symm
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · rw [coordRLCont_zero, ContinuousLinearMap.comp_id]
    exact coordRLCont_congr_order haT i hα _ (add_zero α).symm
  ext f x
  have hx := mem_closedBox_iff.mp x.2 i
  let g : ℝ → ℝ := fun u ↦ f ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) u),
    clampBox_mem_closedBox (fun j ↦ (haT j).le) x i u⟩
  have hg_cont : Continuous g :=
    f.continuous.comp (continuous_clampBox_one (fun j ↦ (haT j).le) x i)
  have hlhs : coordRLCont haT i α hα (coordRLCont haT i β hβ f) x =
      riemannLiouvilleIntegral α (a i) (riemannLiouvilleIntegral β (a i) g) (x.1 i) := by
    rw [coordRLCont_apply_of_pos haT i hαpos, riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_mem : u ∈ Icc (a i) (T i) := ⟨hu.1.le, (hu.2.trans_le hx.2).le⟩
    rw [smul_eq_mul, coordRLCont_apply_of_pos haT i hβpos, riemannLiouvilleIntegral_def]
    congr 1; simp only [clampCoord_eq_self hu_mem, Function.update_self]
    exact setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by simp [g, smul_eq_mul]
  have hrhs : coordRLCont haT i (α + β) (add_nonneg hα hβ) f x =
      riemannLiouvilleIntegral (α + β) (a i) g (x.1 i) := by
    rw [coordRLCont_apply_of_pos haT i (add_pos hαpos hβpos), riemannLiouvilleIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by simp [g, smul_eq_mul]
  rw [ContinuousLinearMap.comp_apply, hlhs, hrhs]
  exact riemannLiouvilleIntegral_riemannLiouvilleIntegral hαpos hβpos
    (b := T i) hg_cont.continuousOn hx

/-- Commutativity of coordinatewise Riemann–Liouville operators along distinct coordinates on
$C([a, T], \mathbb{R})$. -/
theorem coordRLCont_comm {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (i j : Fin n) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (coordRLCont haT i α hα).comp (coordRLCont haT j β hβ) =
      (coordRLCont haT j β hβ).comp (coordRLCont haT i α hα) := by
  by_cases hij : i = j
  · subst hij; rw [coordRLCont_comp_same, coordRLCont_comp_same]
    exact coordRLCont_congr_order haT i _ _ (add_comm α β)
  rcases eq_or_lt_of_le hα with rfl | hαpos
  · ext f x; simp
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · ext f x; simp
  ext f x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    coordRLCont_apply_of_pos haT i hαpos, coordRLCont_apply_of_pos haT j hβpos]
  let G : ℝ → ℝ → ℝ := fun u v ↦
    ((x.1 i - u) ^ (α - 1) / Real.Gamma α) * (((x.1 j - v) ^ (β - 1) / Real.Gamma β) *
      f ⟨Function.update (Function.update x.1 i (clampCoord (a := a i) (b := T i) u))
          j (clampCoord (a := a j) (b := T j) v),
        clampBox_mem_closedBox (fun k ↦ (haT k).le)
          ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) u),
            clampBox_mem_closedBox (fun k ↦ (haT k).le) x i u⟩ j v⟩)
  have h1 : (∫ u in Ioo (a i) (x.1 i), ((x.1 i - u) ^ (α - 1) / Real.Gamma α) *
      coordRLCont haT j β hβ f ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) u),
        clampBox_mem_closedBox (fun k ↦ (haT k).le) x i u⟩) =
      ∫ u in Ioo (a i) (x.1 i), ∫ v in Ioo (a j) (x.1 j), G u v := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [coordRLCont_apply_of_pos haT j hβpos]
    simp only [Function.update_of_ne (Ne.symm hij), ← integral_const_mul, G]
  have h2 : (∫ v in Ioo (a j) (x.1 j), ((x.1 j - v) ^ (β - 1) / Real.Gamma β) *
      coordRLCont haT i α hα f ⟨Function.update x.1 j (clampCoord (a := a j) (b := T j) v),
        clampBox_mem_closedBox (fun k ↦ (haT k).le) x j v⟩) =
      ∫ v in Ioo (a j) (x.1 j), ∫ u in Ioo (a i) (x.1 i), G u v := by
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
    rw [coordRLCont_apply_of_pos haT i hαpos]
    simp only [Function.update_of_ne hij, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hsub_eq : (⟨Function.update (Function.update x.1 j (clampCoord (a := a j) (b := T j) v))
          i (clampCoord (a := a i) (b := T i) u),
        clampBox_mem_closedBox (fun k ↦ (haT k).le)
          ⟨Function.update x.1 j (clampCoord (a := a j) (b := T j) v),
            clampBox_mem_closedBox (fun k ↦ (haT k).le) x j v⟩ i u⟩ : closedBox a T) =
        ⟨Function.update (Function.update x.1 i (clampCoord (a := a i) (b := T i) u))
          j (clampCoord (a := a j) (b := T j) v),
        clampBox_mem_closedBox (fun k ↦ (haT k).le)
          ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) u),
            clampBox_mem_closedBox (fun k ↦ (haT k).le) x i u⟩ j v⟩ :=
      Subtype.ext (Function.update_comm (Ne.symm hij) _ _ _)
    dsimp only [G]; rw [hsub_eq]; ring
  rw [h1, h2]
  have hker_int : ∀ (k : Fin n) {γ : ℝ}, 0 < γ →
      Integrable (fun u : ℝ ↦ (x.1 k - u) ^ (γ - 1) / Real.Gamma γ)
        (volume.restrict (Ioo (a k) (x.1 k))) := fun k {γ} hγ ↦ by
    have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ (γ - 1)) volume 0 (x.1 k - a k) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun u : ℝ ↦ (x.1 k - u) ^ (γ - 1)) volume (a k) (x.1 k) := by
      simpa [sub_self] using (h0.comp_sub_left (x.1 k)).symm
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le
      (mem_closedBox_iff.mp x.2 k).1).mp h1).div_const _
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ G p.1 p.2)
      ((volume.restrict (Ioo (a i) (x.1 i))).prod (volume.restrict (Ioo (a j) (x.1 j)))) := by
    let μ_prod :=
      (volume.restrict (Ioo (a i) (x.1 i))).prod (volume.restrict (Ioo (a j) (x.1 j)))
    have hdom := ((hker_int i hαpos).mul_prod (hker_int j hβpos)).mul_const ‖f‖
    have hcont_f : Continuous fun p : ℝ × ℝ ↦
        f ⟨Function.update (Function.update x.1 i (clampCoord (a := a i) (b := T i) p.1))
            j (clampCoord (a := a j) (b := T j) p.2),
          clampBox_mem_closedBox (fun k ↦ (haT k).le)
            ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) p.1),
              clampBox_mem_closedBox (fun k ↦ (haT k).le) x i p.1⟩ j p.2⟩ :=
      f.continuous.comp (Continuous.subtype_mk (continuous_pi fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self, clampCoord]
          exact continuous_const.max (continuous_const.min continuous_snd)
        · simp only [Function.update_of_ne hkj]
          by_cases hki : k = i
          · subst hki; simp only [Function.update_self, clampCoord]
            exact continuous_const.max (continuous_const.min continuous_fst)
          · simp only [Function.update_of_ne hki]; exact continuous_const) _)
    have hm1 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (x.1 i - p.1) ^ (α - 1) / Real.Gamma α) μ_prod :=
      ((((measurable_const (a := x.1 i)).sub measurable_fst).pow_const
        (α - 1)).div_const _).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (x.1 j - p.2) ^ (β - 1) / Real.Gamma β) μ_prod :=
      ((((measurable_const (a := x.1 j)).sub measurable_snd).pow_const
        (β - 1)).div_const _).aestronglyMeasurable
    refine hdom.mono' (hm1.mul (hm2.mul hcont_f.aestronglyMeasurable)) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p ⟨hpi, hpj⟩
    have h1_pos : 0 < (x.1 i - p.1) ^ (α - 1) / Real.Gamma α :=
      div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hpi.2) _) (Real.Gamma_pos_of_pos hαpos)
    have h2_pos : 0 < (x.1 j - p.2) ^ (β - 1) / Real.Gamma β :=
      div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hpj.2) _) (Real.Gamma_pos_of_pos hβpos)
    dsimp only [G]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg h1_pos.le, Real.norm_of_nonneg h2_pos.le,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (mul_pos h1_pos h2_pos).le
  exact integral_integral_swap hint_prod

/-- Auxiliary composition of coordinatewise operators along a list of coordinates. -/
noncomputable def coordRLContList {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) :
    List (Fin n) → C(closedBox a T, ℝ) →L[ℝ] C(closedBox a T, ℝ)
  | [] => ContinuousLinearMap.id ℝ C(closedBox a T, ℝ)
  | i :: l => (coordRLCont haT i (α i) (hα i)).comp (coordRLContList haT α hα l)

@[simp]
lemma coordRLContList_nil {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) :
    coordRLContList haT α hα [] = ContinuousLinearMap.id ℝ C(closedBox a T, ℝ) := rfl

@[simp]
lemma coordRLContList_cons {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) (i : Fin n) (l : List (Fin n)) :
    coordRLContList haT α hα (i :: l) =
      (coordRLCont haT i (α i) (hα i)).comp (coordRLContList haT α hα l) := rfl

private lemma coordRLContList_comm_head {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (i : Fin n) {β : ℝ} (hβ : 0 ≤ β) (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) :
    ∀ l : List (Fin n),
      (coordRLCont haT i β hβ).comp (coordRLContList haT α hα l) =
        (coordRLContList haT α hα l).comp (coordRLCont haT i β hβ)
  | [] => by ext f x; simp [coordRLContList]
  | j :: l => by
      simp only [coordRLContList]
      rw [← ContinuousLinearMap.comp_assoc, coordRLCont_comm haT i j hβ (hα j),
        ContinuousLinearMap.comp_assoc, coordRLContList_comm_head haT i hβ α hα l,
        ← ContinuousLinearMap.comp_assoc]

private lemma coordRLContList_perm {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) {l₁ l₂ : List (Fin n)} (hp : l₁.Perm l₂) :
    coordRLContList haT α hα l₁ = coordRLContList haT α hα l₂ := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [coordRLContList, ih]
  | swap i j _ =>
      simp only [coordRLContList, ← ContinuousLinearMap.comp_assoc,
        coordRLCont_comm haT j i (hα j) (hα i)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Multidimensional Riemann–Liouville fractional integral operator
$I^\alpha = I_1^{\alpha_1} \circ \dots \circ I_n^{\alpha_n}$ on $C([a, T], \mathbb{R})$ for
nonnegative multi-order $\alpha \in [0, \infty)^n$. -/
noncomputable def multidimRLCont {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) :
    C(closedBox a T, ℝ) →L[ℝ] C(closedBox a T, ℝ) :=
  coordRLContList haT α hα (List.finRange n)

/-- Unfolding equality for `multidimRLCont`. -/
lemma multidimRLCont_def {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) :
    multidimRLCont haT α hα = coordRLContList haT α hα (List.finRange n) := rfl

/-- At multi-order $\alpha = 0$, `multidimRLCont` is the identity operator on
$C([a, T], \mathbb{R})$. -/
@[simp, grind =]
theorem multidimRLCont_zero {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j) :
    multidimRLCont haT 0 (fun _ ↦ le_rfl) = ContinuousLinearMap.id ℝ C(closedBox a T, ℝ) := by
  rw [multidimRLCont_def]
  have haux : ∀ l : List (Fin n), coordRLContList haT (0 : Fin n → ℝ) (fun _ ↦ le_rfl) l =
      ContinuousLinearMap.id ℝ C(closedBox a T, ℝ) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [coordRLContList, Pi.zero_apply, coordRLCont_zero, ih]; ext; rfl
  exact haux _

/-- For a standard basis vector $\beta \cdot e_i$, `multidimRLCont` coincides with `coordRLCont`. -/
theorem multidimRLCont_stdBasisVec {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (i : Fin n) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_vec : ∀ j, 0 ≤ (β • stdBasisVec i) j := fun j ↦ by
      simp only [Pi.smul_apply, stdBasisVec_apply, smul_eq_mul]; split_ifs <;> linarith) :
    multidimRLCont haT (β • stdBasisVec i) hβ_vec = coordRLCont haT i β hβ := by
  rw [multidimRLCont_def]
  have hp : (List.finRange n).Perm (i :: (List.finRange n).erase i) :=
    List.perm_cons_erase (List.mem_finRange i)
  rw [coordRLContList_perm haT _ _ hp]
  simp only [coordRLContList]
  have hi_not : i ∉ (List.finRange n).erase i :=
    (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange n))).1
  have herase_id : ∀ l : List (Fin n), i ∉ l →
      coordRLContList haT (β • stdBasisVec i) hβ_vec l =
        ContinuousLinearMap.id ℝ C(closedBox a T, ℝ) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j l ih =>
      intro hl
      rw [List.mem_cons, not_or] at hl
      rcases hl with ⟨hij, hjl⟩
      simp only [coordRLContList, ih hjl]
      have hj0 : (β • stdBasisVec i) j = 0 := by simp [stdBasisVec_apply, Ne.symm hij]
      ext f x; simp [coordRLCont, hj0]
  rw [herase_id _ hi_not]
  have hi_eq : (β • stdBasisVec i) i = β := by simp [stdBasisVec_apply]
  ext f x; simp [coordRLCont, hi_eq]

/-- Semigroup law for multidimensional Riemann–Liouville operators on $C([a, T], \mathbb{R})$:
$I^\alpha \circ I^\beta = I^{\alpha + \beta}$ for $\alpha, \beta \in [0, \infty)^n$. -/
theorem multidimRLCont_comp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j) :
    (multidimRLCont haT α hα).comp (multidimRLCont haT β hβ) =
      multidimRLCont haT (α + β) (fun j ↦ add_nonneg (hα j) (hβ j)) := by
  rw [multidimRLCont_def, multidimRLCont_def, multidimRLCont_def]
  have haux : ∀ l : List (Fin n),
      (coordRLContList haT α hα l).comp (coordRLContList haT β hβ l) =
        coordRLContList haT (α + β) (fun j ↦ add_nonneg (hα j) (hβ j)) l := by
    intro l
    induction l with
    | nil => ext f x; simp [coordRLContList]
    | cons i l ih =>
      simp only [coordRLContList]
      rw [ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc (coordRLContList haT α hα l),
        ← coordRLContList_comm_head haT i (hβ i) α hα l,
        ← ContinuousLinearMap.comp_assoc (coordRLCont haT i (α i) (hα i)),
        ← ContinuousLinearMap.comp_assoc (coordRLCont haT i (α i) (hα i)),
        coordRLCont_comp_same haT i (hα i) (hβ i),
        ContinuousLinearMap.comp_assoc, ih]
      rfl
  exact haux _

/-- When every component satisfies $\alpha_i > 0$, `multidimRLCont haT α hα` agrees with the
causal box convolution `boxConv a (multidimRLKernel α)` against any extension of $f$. -/
theorem multidimRLCont_apply_eq_boxConv {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {α : Fin n → ℝ} (hα : ∀ j, 0 < α j) (f : C(closedBox a T, ℝ))
    (F : (Fin n → ℝ) → ℝ) (hF : ∀ y : closedBox a T, F y.1 = f y) (x : closedBox a T) :
    multidimRLCont haT α (fun j ↦ (hα j).le) f x =
      boxConv a (multidimRLKernel α) F x.1 := by
  let extendBox : C(closedBox a T, ℝ) → (Fin n → ℝ) → ℝ := fun g s ↦
    g (clampToClosedBox (fun j ↦ (haT j).le) s)
  have hext_eq : ∀ (g : C(closedBox a T, ℝ)) (y : closedBox a T), extendBox g y.1 = g y :=
    fun g y ↦ congrArg g (Subtype.ext (clampToClosedBox_eq_self (fun j ↦ (haT j).le) y.2))
  have hbox_congr : boxConv a (multidimRLKernel α) (extendBox f) x.1 =
      boxConv a (multidimRLKernel α) F x.1 := by
    rw [boxConv_apply, boxConv_apply]
    refine setIntegral_congr_fun (measurableSet_openBox a x.1) fun s hs ↦ ?_
    have hs_mem : s ∈ closedBox a T := mem_closedBox_iff.mpr fun j ↦
      ⟨(mem_openBox_iff.mp hs j).1.le,
        (mem_openBox_iff.mp hs j).2.le.trans (mem_closedBox_iff.mp x.2 j).2⟩
    rw [hext_eq f ⟨s, hs_mem⟩, hF ⟨s, hs_mem⟩]
  rw [← hbox_congr, multidimRLCont_def]
  have hlist : ∀ (l : List (Fin n)), l.Nodup → ∀ (y : closedBox a T),
      coordRLContList haT α (fun j ↦ (hα j).le) l f y =
        ∫ s : (l.toFinset → ℝ) in
          (Set.pi Set.univ fun j : l.toFinset ↦ Ioo (a j.1) (y.1 j.1)),
          (∏ j : l.toFinset, ((y.1 j.1 - s j) ^ (α j.1 - 1) / Real.Gamma (α j.1))) *
            extendBox f (fun k ↦ if hk : k ∈ l.toFinset then s ⟨k, hk⟩ else y.1 k) := by
    intro l hl
    induction l with
    | nil =>
      intro y
      simp only [coordRLContList, ContinuousLinearMap.id_apply]
      let _ : IsEmpty (([] : List (Fin n)).toFinset) := ⟨fun ⟨_, hk⟩ ↦ by simp at hk⟩
      have huniv : (Set.pi Set.univ fun j : ([] : List (Fin n)).toFinset ↦ Ioo (a j.1) (y.1 j.1)) =
          Set.univ := Set.eq_univ_of_forall fun _ j _ ↦ isEmptyElim j
      rw [huniv, Measure.restrict_univ, MeasureTheory.Measure.volume_pi_eq_dirac 0, integral_dirac]
      have hprod1 : (∏ j : ([] : List (Fin n)).toFinset,
          ((y.1 j.1 - (0 : ([] : List (Fin n)).toFinset → ℝ) j) ^ (α j.1 - 1) /
            Real.Gamma (α j.1))) = 1 :=
        Finset.prod_eq_one fun j _ ↦ isEmptyElim j
      have harg_y : (fun k ↦ if hk : k ∈ ([] : List (Fin n)).toFinset
          then (0 : ([] : List (Fin n)).toFinset → ℝ) ⟨k, hk⟩ else y.1 k) = y.1 := by
        ext k; simp
      rw [hprod1, one_mul, harg_y, hext_eq f y]
    | cons i l ih =>
      rcases List.nodup_cons.mp hl with ⟨hi_not_mem, hl_nd⟩
      intro y
      simp only [coordRLContList, ContinuousLinearMap.comp_apply]
      rw [coordRLCont_apply_of_pos haT i (hα i)]
      have hi_fs : i ∉ l.toFinset := by simpa using hi_not_mem
      let S_cons : Finset (Fin n) := (i :: l).toFinset
      have hmem_S_iff : ∀ k, k ∈ S_cons ↔ k = i ∨ k ∈ l.toFinset := by
        intro k; simp [S_cons]
      let eqvType : S_cons ≃ Option l.toFinset :=
        { toFun := fun j ↦ if hji : j.1 = i then none
            else some ⟨j.1, ((hmem_S_iff j.1).mp j.2).resolve_left hji⟩
          invFun := fun o ↦ match o with
            | none => ⟨i, (hmem_S_iff i).mpr (Or.inl rfl)⟩
            | some j => ⟨j.1, (hmem_S_iff j.1).mpr (Or.inr j.2)⟩
          left_inv := fun j ↦ by
            dsimp only; split_ifs with hji <;> [exact Subtype.ext hji.symm; rfl]
          right_inv := fun o ↦ by
            cases o with
            | none => simp
            | some j =>
              have hne : j.1 ≠ i := fun h ↦ hi_fs (h ▸ j.2)
              simp [hne] }
      let eMeas : (l.toFinset → ℝ) × ℝ ≃ᵐ (S_cons → ℝ) :=
        (MeasurableEquiv.piOptionEquivProd (fun _ : Option l.toFinset ↦ ℝ)).symm.trans
          (MeasurableEquiv.piCongrLeft (fun _ : S_cons ↦ ℝ) eqvType.symm)
      let μ_l : Measure (l.toFinset → ℝ) :=
        Measure.pi fun j : l.toFinset ↦ volume.restrict (Ioo (a j.1) (y.1 j.1))
      let μ_i : Measure ℝ := volume.restrict (Ioo (a i) (y.1 i))
      let μ_S : Measure (S_cons → ℝ) :=
        Measure.pi fun j : S_cons ↦ volume.restrict (Ioo (a j.1) (y.1 j.1))
      have hmp : MeasurePreserving eMeas (μ_l.prod μ_i) μ_S := by
        let ν_opt : Option l.toFinset → Measure ℝ := Option.elim' μ_i
          (fun j : l.toFinset ↦ volume.restrict (Ioo (a j.1) (y.1 j.1)))
        let _ : ∀ o : Option l.toFinset, SigmaFinite (ν_opt o) := fun o ↦ by
          cases o <;> dsimp [ν_opt, Option.elim', μ_i] <;> infer_instance
        have h1 : MeasurePreserving
            (MeasurableEquiv.piOptionEquivProd (fun _ : Option l.toFinset ↦ ℝ)).symm
            (μ_l.prod μ_i) (Measure.pi ν_opt) :=
          ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable,
            Measure.pi_map_piOptionEquivProd ν_opt⟩
        have h2 : MeasurePreserving
            (MeasurableEquiv.piCongrLeft (fun _ : S_cons ↦ ℝ) eqvType.symm)
            (Measure.pi ν_opt) μ_S := by
          have heq_ν : ν_opt = fun o ↦
              volume.restrict (Ioo (a (eqvType.symm o).1) (y.1 (eqvType.symm o).1)) := by
            ext o; cases o <;> rfl
          rw [heq_ν]
          exact measurePreserving_piCongrLeft
            (fun j : S_cons ↦ volume.restrict (Ioo (a j.1) (y.1 j.1))) eqvType.symm
        exact h2.comp h1
      have heMeas_symm : ∀ (p : (l.toFinset → ℝ) × ℝ) (o : Option l.toFinset),
          eMeas p (eqvType.symm o) = match o with | none => p.2 | some j' => p.1 j' := fun p o ↦ by
        change MeasurableEquiv.piCongrLeft (fun _ : S_cons ↦ ℝ) eqvType.symm
          ((MeasurableEquiv.piOptionEquivProd (fun _ : Option l.toFinset ↦ ℝ)).symm p)
          (eqvType.symm o) = _
        rw [MeasurableEquiv.piCongrLeft_apply_apply]
        cases o <;> rfl
      have heMeas_i : ∀ p : (l.toFinset → ℝ) × ℝ,
          eMeas p ⟨i, (hmem_S_iff i).mpr (Or.inl rfl)⟩ = p.2 := fun p ↦
        heMeas_symm p none
      have heMeas_l : ∀ (p : (l.toFinset → ℝ) × ℝ) (j : l.toFinset),
          eMeas p ⟨j.1, (hmem_S_iff j.1).mpr (Or.inr j.2)⟩ = p.1 j := fun p j ↦
        heMeas_symm p (some j)
      have hlhs : (∫ u in Ioo (a i) (y.1 i),
          ((y.1 i - u) ^ (α i - 1) / Real.Gamma (α i)) *
            coordRLContList haT α (fun j ↦ (hα j).le) l f
              ⟨Function.update y.1 i (clampCoord (a := a i) (b := T i) u),
                clampBox_mem_closedBox (fun j ↦ (haT j).le) y i u⟩) =
          ∫ u, ∫ s, (((y.1 i - u) ^ (α i - 1) / Real.Gamma (α i)) *
            (∏ j : l.toFinset, ((y.1 j.1 - s j) ^ (α j.1 - 1) / Real.Gamma (α j.1))) *
            extendBox f (fun k ↦
              if hk : k ∈ S_cons then eMeas (s, u) ⟨k, hk⟩ else y.1 k)) ∂μ_l ∂μ_i := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [ih hl_nd]
        have hu_mem : u ∈ Icc (a i) (T i) := ⟨hu.1.le, hu.2.le.trans (mem_closedBox_iff.mp y.2 i).2⟩
        have hμ_eq : (volume.restrict
            (Set.pi Set.univ fun j : l.toFinset ↦
              Ioo (a j.1) (Function.update y.1 i (clampCoord (a := a i) (b := T i) u) j.1))) =
            μ_l := by
          rw [volume_pi, Measure.restrict_pi_pi]; congr 1; ext j
          simp [show j.1 ≠ i from fun h ↦ hi_fs (h ▸ j.2)]
        rw [hμ_eq, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        have hprod_eq : (∏ j : l.toFinset,
            ((Function.update y.1 i (clampCoord (a := a i) (b := T i) u) j.1 - s j) ^
              (α j.1 - 1) / Real.Gamma (α j.1))) =
            ∏ j : l.toFinset, ((y.1 j.1 - s j) ^ (α j.1 - 1) / Real.Gamma (α j.1)) :=
          Finset.prod_congr rfl fun j _ ↦ by simp [show j.1 ≠ i from fun h ↦ hi_fs (h ▸ j.2)]
        have harg_eq : (fun k ↦
            if hk : k ∈ l.toFinset then s ⟨k, hk⟩
            else Function.update y.1 i (clampCoord (a := a i) (b := T i) u) k) =
            (fun k ↦ if hk : k ∈ S_cons then eMeas (s, u) ⟨k, hk⟩ else y.1 k) := by
          ext k
          by_cases hkl : k ∈ l.toFinset
          · have hkS : k ∈ S_cons := (hmem_S_iff k).mpr (Or.inr hkl)
            simp [hkl, hkS, heMeas_l (s, u) ⟨k, hkl⟩]
          · by_cases hki : k = i
            · subst hki; have hkS : k ∈ S_cons := (hmem_S_iff k).mpr (Or.inl rfl)
              simp [hkl, hkS, heMeas_i, clampCoord_eq_self hu_mem]
            · have hkS : k ∉ S_cons := by simp [hmem_S_iff, hki, hkl]
              simp [hkl, hkS, hki]
        rw [hprod_eq, harg_eq, mul_assoc]
      have hS_int : Integrable
          (fun w : S_cons → ℝ ↦
            (∏ j : S_cons, ((y.1 j.1 - w j) ^ (α j.1 - 1) / Real.Gamma (α j.1))) *
              extendBox f (fun k ↦ if hk : k ∈ S_cons then w ⟨k, hk⟩ else y.1 k))
          μ_S := by
        have hker : Integrable
            (fun w : S_cons → ℝ ↦
              ∏ j : S_cons, ((y.1 j.1 - w j) ^ (α j.1 - 1) / Real.Gamma (α j.1))) μ_S := by
          refine Integrable.fintype_prod
            (f := fun (j : S_cons) v ↦ (y.1 j.1 - v) ^ (α j.1 - 1) / Real.Gamma (α j.1))
            (μ := fun j : S_cons ↦ volume.restrict (Ioo (a j.1) (y.1 j.1))) fun j ↦ ?_
          have h0 : IntervalIntegrable (fun r : ℝ ↦ r ^ (α j.1 - 1)) volume 0 (y.1 j.1 - a j.1) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith [hα j.1])
          have h1 : IntervalIntegrable (fun v : ℝ ↦ (y.1 j.1 - v) ^ (α j.1 - 1)) volume
              (a j.1) (y.1 j.1) := by simpa [sub_self] using (h0.comp_sub_left (y.1 j.1)).symm
          exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le
            (mem_closedBox_iff.mp y.2 j.1).1).mp h1).div_const _
        have hcont_ext : Continuous fun w : S_cons → ℝ ↦
            extendBox f (fun k ↦ if hk : k ∈ S_cons then w ⟨k, hk⟩ else y.1 k) :=
          f.continuous.comp ((continuous_clampToClosedBox _).comp
            (continuous_pi fun k ↦ by
              by_cases hk : k ∈ S_cons
              · simp only [hk, ↓reduceDIte]; exact continuous_apply (⟨k, hk⟩ : S_cons)
              · simp only [hk, ↓reduceDIte]; exact continuous_const))
        refine (hker.norm.mul_const ‖f‖).mono'
          (hker.aestronglyMeasurable.mul hcont_ext.aestronglyMeasurable)
          (Eventually.of_forall fun w ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
      have hprod_split : ∀ p : (l.toFinset → ℝ) × ℝ,
          (∏ j : S_cons, ((y.1 j.1 - eMeas p j) ^ (α j.1 - 1) / Real.Gamma (α j.1))) =
            ((y.1 i - p.2) ^ (α i - 1) / Real.Gamma (α i)) *
              ∏ j : l.toFinset, ((y.1 j.1 - p.1 j) ^ (α j.1 - 1) / Real.Gamma (α j.1)) := by
        intro p; rw [← eqvType.symm.prod_comp]; simp only [Fintype.prod_option]
        congr 1
        · change ((y.1 i - eMeas p (eqvType.symm none)) ^ (α i - 1) / Real.Gamma (α i)) = _
          rw [heMeas_symm]
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          change ((y.1 j.1 - eMeas p (eqvType.symm (some j))) ^ (α j.1 - 1) /
            Real.Gamma (α j.1)) = _
          rw [heMeas_symm]
      have hprod_int : Integrable
          (fun p : (l.toFinset → ℝ) × ℝ ↦
            ((y.1 i - p.2) ^ (α i - 1) / Real.Gamma (α i)) *
              (∏ j : l.toFinset, ((y.1 j.1 - p.1 j) ^ (α j.1 - 1) / Real.Gamma (α j.1))) *
              extendBox f (fun k ↦ if hk : k ∈ S_cons then eMeas p ⟨k, hk⟩ else y.1 k))
          (μ_l.prod μ_i) := by
        have hp_int := (hmp.integrable_comp_emb eMeas.measurableEmbedding).mpr hS_int
        exact hp_int.congr (Eventually.of_forall fun p ↦ by
          change (∏ j : S_cons, _) * _ = _; rw [hprod_split])
      rw [hlhs, ← integral_prod_symm _ hprod_int,
        show ∫ p, (((y.1 i - p.2) ^ (α i - 1) / Real.Gamma (α i)) *
            (∏ j : l.toFinset, ((y.1 j.1 - p.1 j) ^ (α j.1 - 1) / Real.Gamma (α j.1))) *
            extendBox f (fun k ↦ if hk : k ∈ S_cons then eMeas p ⟨k, hk⟩ else y.1 k))
            ∂(μ_l.prod μ_i) =
          ∫ w, ((∏ j : S_cons, ((y.1 j.1 - w j) ^ (α j.1 - 1) / Real.Gamma (α j.1))) *
            extendBox f (fun k ↦ if hk : k ∈ S_cons then w ⟨k, hk⟩ else y.1 k)) ∂μ_S by
          rw [← hmp.integral_comp eMeas.measurableEmbedding]
          exact integral_congr_ae (Eventually.of_forall fun p ↦ by
            change _ = (∏ j : S_cons, _) * _; rw [hprod_split])]
      dsimp only [μ_S, S_cons]
      rw [volume_pi, Measure.restrict_pi_pi]
  rw [hlist (List.finRange n) (List.nodup_finRange n) x]
  let eqvUniv : (List.finRange n).toFinset ≃ Fin n :=
    { toFun := Subtype.val, invFun := fun k ↦ ⟨k, by simp⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eFin : ((List.finRange n).toFinset → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) eqvUniv
  have hmp_fin : MeasurePreserving eFin
      (volume.restrict (Set.pi Set.univ fun j : (List.finRange n).toFinset ↦ Ioo (a j.1) (x.1 j.1)))
      (volume.restrict (openBox a x.1)) := by
    rw [openBox_def, volume_pi, volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    exact measurePreserving_piCongrLeft
      (fun k : Fin n ↦ volume.restrict (Ioo (a k) (x.1 k))) eqvUniv
  rw [boxConv_apply, ← hmp_fin.integral_comp eFin.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only [multidimRLKernel_apply, Pi.sub_apply]
  have heFin_apply : ∀ k : Fin n, eFin s k = s ⟨k, by simp⟩ := fun k ↦ by
    change MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) eqvUniv s (eqvUniv ⟨k, by simp⟩) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  congr 1
  · rw [← eqvUniv.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change _ = ((x.1 j.1 - eFin s j.1) ^ (α j.1 - 1) / Real.Gamma (α j.1))
    rw [heFin_apply]
  · congr 1; ext k; have hk : k ∈ (List.finRange n).toFinset := by simp
    simp only [hk, ↓reduceDIte, heFin_apply]

/-- Evaluation of `multidimRLCont` on the constant function $1 \in C([a, T], \mathbb{R})$. -/
theorem multidimRLCont_one {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (x : closedBox a T) :
    multidimRLCont haT α hα 1 x =
      ∏ i : Fin n, (x.1 i - a i) ^ (α i) / Real.Gamma (α i + 1) := by
  rw [multidimRLCont_def]
  have haux : ∀ (l : List (Fin n)), l.Nodup → ∀ (y : closedBox a T),
      coordRLContList haT α hα l 1 y =
        ∏ j ∈ l.toFinset, (y.1 j - a j) ^ (α j) / Real.Gamma (α j + 1) := by
    intro l hl
    induction l with
    | nil => intro y; simp [coordRLContList]
    | cons i l ih =>
      rcases List.nodup_cons.mp hl with ⟨hi_not_mem, hl_nd⟩
      have hi_fs : i ∉ l.toFinset := by simpa using hi_not_mem
      intro y
      simp only [coordRLContList, ContinuousLinearMap.comp_apply, List.toFinset_cons,
        Finset.prod_insert hi_fs]
      rcases eq_or_lt_of_le (hα i) with hα0 | hαpos
      · have h0 : α i = 0 := hα0.symm
        have hid : coordRLCont haT i (α i) (hα i) =
            ContinuousLinearMap.id ℝ C(closedBox a T, ℝ) := by
          ext g z; simp [coordRLCont, h0]
        rw [hid, ContinuousLinearMap.id_apply, ih hl_nd y, h0]
        simp [Real.Gamma_one]
      · rw [coordRLCont_apply_of_pos haT i hαpos]
        have heq_int : (∫ u in Ioo (a i) (y.1 i),
            ((y.1 i - u) ^ (α i - 1) / Real.Gamma (α i)) *
              coordRLContList haT α hα l 1
                ⟨Function.update y.1 i (clampCoord (a := a i) (b := T i) u),
                  clampBox_mem_closedBox (fun j ↦ (haT j).le) y i u⟩) =
            (∏ j ∈ l.toFinset, (y.1 j - a j) ^ (α j) / Real.Gamma (α j + 1)) *
              riemannLiouvilleIntegral (α i) (a i) (fun _ ↦ (1 : ℝ)) (y.1 i) := by
          rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          rw [ih hl_nd, smul_eq_mul, mul_one, mul_comm]
          congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp [show j ≠ i from fun h ↦ hi_fs (h ▸ hj)]
        rw [heq_int, riemannLiouvilleIntegral_const hαpos (mem_closedBox_iff.mp y.2 i).1,
          smul_eq_mul, mul_one, mul_comm]
  rw [haux (List.finRange n) (List.nodup_finRange n) x,
    show (List.finRange n).toFinset = Finset.univ by ext; simp]

/-- Evaluation of `multidimRLCont` at $a = 0$ on normalized monomials `multidimMonomialCont T m`:
$I^\alpha(g_{m + 1})(t) = g_{\alpha + m + 1}(t)$ for $\alpha \in [0, \infty)^n$. -/
theorem multidimRLCont_multidimMonomialCont {n : ℕ} {T : Fin n → ℝ} (hT : ∀ j, 0 < T j)
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (m : Fin n → ℕ) (x : closedBox 0 T) :
    multidimRLCont hT α hα (multidimMonomialCont T m) x =
      multidimRLKernel (fun i ↦ α i + (m i : ℝ) + 1) x.1 := by
  have hm_nonneg : ∀ j, 0 ≤ (m j : ℝ) := fun j ↦ Nat.cast_nonneg (m j)
  have hmon_eq : multidimMonomialCont T m =
      multidimRLCont hT (fun j ↦ (m j : ℝ)) hm_nonneg 1 := by
    ext y
    rw [multidimMonomialCont_apply, multidimRLCont_one hT hm_nonneg y, multidimRLKernel_nat_add_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [sub_zero, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
  rw [hmon_eq, ← ContinuousLinearMap.comp_apply, multidimRLCont_comp hT hα hm_nonneg,
    multidimRLCont_one hT _ x, multidimRLKernel_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, sub_zero]
  congr 2; ring

/-- Supremum-norm operator bound for `multidimRLCont haT α hα` on $C([a, T], \mathbb{R})$. -/
theorem opNorm_multidimRLCont_le {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) :
    ‖multidimRLCont haT α hα‖ ≤
      ∏ i : Fin n, (T i - a i) ^ (α i) / Real.Gamma (α i + 1) := by
  have h_list : ∀ l : List (Fin n),
      ‖coordRLContList haT α hα l‖ ≤
        (l.map fun i ↦ (T i - a i) ^ (α i) / Real.Gamma (α i + 1)).prod := by
    intro l
    induction l with
    | nil =>
      simp only [coordRLContList, List.map_nil, List.prod_nil]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simp
    | cons i l ih =>
      simp only [coordRLContList, List.map_cons, List.prod_cons]
      have hcoord : ‖coordRLCont haT i (α i) (hα i)‖ ≤
          (T i - a i) ^ (α i) / Real.Gamma (α i + 1) := by
        rcases eq_or_lt_of_le (hα i) with h0 | hpos
        · have h0' : α i = 0 := h0.symm
          have hid : coordRLCont haT i (α i) (hα i) = ContinuousLinearMap.id ℝ _ := by
            ext f x; simp [coordRLCont, h0']
          rw [hid, h0']; simp only [Real.rpow_zero, zero_add, Real.Gamma_one, div_one]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simp
        · refine (LinearMap.mkContinuous_norm_le _
            (by rw [ite_eq_right hpos.ne']
                exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr (haT i)).le _)
                  (Real.Gamma_pos_of_pos (by linarith)).le) _).trans_eq ?_
          rw [ite_eq_right hpos.ne']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hcoord ih
        (norm_nonneg _) (div_nonneg (Real.rpow_nonneg (sub_pos.mpr (haT i)).le _)
          (Real.Gamma_pos_of_pos (by linarith [hα i])).le))
  rw [multidimRLCont_def]
  refine (h_list (List.finRange n)).trans_eq ?_
  rw [← List.ofFn_eq_map, Fin.prod_ofFn]

/-- Operator-norm continuity of $\beta \mapsto \text{coordRLCont}(i, \beta)$ on $(0, \infty)$. -/
theorem continuousOn_coordRLCont_Ioi {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (i : Fin n) :
    ContinuousOn (fun β : ℝ ↦ coordRLCont haT i (max β 0) (le_max_right _ _)) (Ioi 0) := by
  intro β₀ hβ₀
  rw [mem_Ioi] at hβ₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt,
    tendsto_iff_norm_sub_tendsto_zero (E := C(closedBox a T, ℝ) →L[ℝ] C(closedBox a T, ℝ)),
    Metric.tendsto_nhds_nhds]
  intro ε hε
  let δ₀ : ℝ := β₀ / 2
  have hδ₀ : 0 < δ₀ := half_pos hβ₀
  have hδ₀_lt : δ₀ < β₀ := half_lt_self hβ₀
  let b : ℝ := T i - a i
  have hb : 0 < b := sub_pos.mpr (haT i)
  let kFun : ℝ → ℝ → ℝ := fun β w ↦ w ^ (β - 1) / Real.Gamma β
  have hL1_tendsto : Tendsto (fun β : ℝ ↦ ∫ w in Ioo 0 b, |kFun β w - kFun β₀ w|) (𝓝 β₀) (𝓝 0) := by
    have hrpow_dom : ∀ β ∈ Icc δ₀ (β₀ + 1), ∀ (w : ℝ), 0 < w →
        w ^ (β - 1) ≤ w ^ (δ₀ - 1) + w ^ β₀ := by
      intro β hβ w hw
      rcases le_or_gt w 1 with hw1 | hw1
      · linarith [Real.rpow_le_rpow_of_exponent_ge hw hw1 (by linarith [hβ.1] : δ₀ - 1 ≤ β - 1),
          Real.rpow_pos_of_pos hw β₀]
      · linarith [Real.rpow_le_rpow_of_exponent_le hw1.le (by linarith [hβ.2] : β - 1 ≤ β₀),
          Real.rpow_pos_of_pos hw (δ₀ - 1)]
    obtain ⟨γ_min, hγ_mem, hγ_min⟩ := isCompact_Icc.exists_isMinOn (f := Real.Gamma)
      (s := Icc δ₀ (β₀ + 1)) (nonempty_Icc.mpr (by linarith))
      (fun γ hγ ↦ (Real.differentiableAt_Gamma fun m ↦
        by linarith [hγ.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt)
    have hΓ_min_pos : 0 < Real.Gamma γ_min := Real.Gamma_pos_of_pos (by linarith [hγ_mem.1])
    let MΓ : ℝ := (Real.Gamma γ_min)⁻¹
    let bound : ℝ → ℝ := fun w ↦ 2 * MΓ * (w ^ (δ₀ - 1) + w ^ β₀)
    have hbound_int : IntegrableOn bound (Ioo 0 b) volume := by
      have h1 : IntervalIntegrable (fun w : ℝ ↦ w ^ (δ₀ - 1)) volume 0 b :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h2 : IntervalIntegrable (fun w : ℝ ↦ w ^ β₀) volume 0 b :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp h1).add
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp h2)).const_mul (2 * MΓ)
    have htend : Tendsto (fun β : ℝ ↦ ∫ w in Ioo 0 b, |kFun β w - kFun β₀ w|) (𝓝 β₀)
        (𝓝 (∫ _ in Ioo 0 b, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · filter_upwards [Ioo_mem_nhds hδ₀_lt (by linarith : β₀ < β₀ + 1)] with β _
        exact ((((measurable_id.pow_const (β - 1)).div_const _).sub
          ((measurable_id.pow_const (β₀ - 1)).div_const _)).norm).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhds hδ₀_lt (by linarith : β₀ < β₀ + 1)] with β hβ
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have hβ_Icc : β ∈ Icc δ₀ (β₀ + 1) := ⟨hβ.1.le, hβ.2.le⟩
        have hβ₀_Icc : β₀ ∈ Icc δ₀ (β₀ + 1) := ⟨hδ₀_lt.le, by linarith⟩
        have hΓβ_pos : 0 < Real.Gamma β := Real.Gamma_pos_of_pos (by linarith [hβ.1])
        have hΓβ₀_pos : 0 < Real.Gamma β₀ := Real.Gamma_pos_of_pos hβ₀
        have hw_sum_pos : 0 ≤ w ^ (δ₀ - 1) + w ^ β₀ :=
          add_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg hw.1.le _)
        rw [Real.norm_eq_abs, abs_abs]
        calc |kFun β w - kFun β₀ w| ≤ |kFun β w| + |kFun β₀ w| := abs_sub _ _
          _ = w ^ (β - 1) * (Real.Gamma β)⁻¹ + w ^ (β₀ - 1) * (Real.Gamma β₀)⁻¹ := by
              dsimp only [kFun]
              rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos hw.1 _) hΓβ_pos),
                abs_of_pos (div_pos (Real.rpow_pos_of_pos hw.1 _) hΓβ₀_pos),
                div_eq_mul_inv, div_eq_mul_inv]
          _ ≤ (w ^ (δ₀ - 1) + w ^ β₀) * MΓ + (w ^ (δ₀ - 1) + w ^ β₀) * MΓ :=
              add_le_add
                (mul_le_mul (hrpow_dom β hβ_Icc w hw.1) (inv_anti₀ hΓ_min_pos (hγ_min hβ_Icc))
                  (inv_nonneg.mpr hΓβ_pos.le) hw_sum_pos)
                (mul_le_mul (hrpow_dom β₀ hβ₀_Icc w hw.1) (inv_anti₀ hΓ_min_pos (hγ_min hβ₀_Icc))
                  (inv_nonneg.mpr hΓβ₀_pos.le) hw_sum_pos)
          _ = bound w := by dsimp [bound]; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have hcont_k : ContinuousAt (fun β : ℝ ↦ kFun β w) β₀ := by
          dsimp only [kFun]
          exact ((Real.continuousAt_const_rpow hw.1.ne').comp
            (continuousAt_id.sub continuousAt_const)).div
            (Real.differentiableAt_Gamma fun m ↦
              by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
            (Real.Gamma_pos_of_pos hβ₀).ne'
        have ht : Tendsto (fun β : ℝ ↦ |kFun β w - kFun β₀ w|) (𝓝 β₀)
            (𝓝 |kFun β₀ w - kFun β₀ w|) :=
          ((hcont_k.sub (continuousAt_const (y := kFun β₀ w))).norm).tendsto
        simpa using ht
    simpa using htend
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.tendsto_nhds_nhds.mp hL1_tendsto ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun {β} hβ_dist ↦ ?_⟩
  have hβ_pos : 0 < β := by
    have h1 : |β - β₀| < δ₀ := (Real.dist_eq β β₀ ▸ hβ_dist).trans_le (min_le_left _ _)
    rw [abs_lt] at h1; dsimp [δ₀] at h1; linarith
  have hL1_lt : ∫ w in Ioo 0 b, |kFun β w - kFun β₀ w| < ε := by
    have hd := hδ₁_bound (hβ_dist.trans_le (min_le_right _ _))
    rw [dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)] at hd
    exact hd
  simp only [max_eq_left hβ_pos.le, max_eq_left hβ₀.le, dist_zero_right, Real.norm_eq_abs]
  rw [abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
  refine lt_of_le_of_lt ?_ hL1_lt
  refine ContinuousLinearMap.opNorm_le_bound _
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _) fun f ↦ ?_
  refine ContinuousMap.norm_le _
    (mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _) (norm_nonneg f))
    |>.mpr fun x ↦ ?_
  rw [sub_apply, ContinuousMap.sub_apply,
    coordRLCont_apply_of_pos haT i hβ_pos, coordRLCont_apply_of_pos haT i hβ₀]
  have hx := mem_closedBox_iff.mp x.2 i
  rcases eq_or_lt_of_le hx.1 with h_eq | h_lt
  · rw [← h_eq]; simp only [Ioo_self, setIntegral_empty, sub_self, norm_zero]
    exact mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _) (norm_nonneg f)
  · let g : ℝ → ℝ := fun u ↦ f ⟨Function.update x.1 i (clampCoord (a := a i) (b := T i) u),
      clampBox_mem_closedBox (fun j ↦ (haT j).le) x i u⟩
    have hg_cont : Continuous g :=
      f.continuous.comp (continuous_clampBox_one (fun j ↦ (haT j).le) x i)
    have hint1 : IntegrableOn (fun u ↦ kFun β (x.1 i - u) * g u) (Ioo (a i) (x.1 i)) volume := by
      simpa [kFun, smul_eq_mul] using
        ContinuousOn.riemannLiouvilleIntegrable hβ_pos hg_cont.continuousOn (x := x.1 i)
    have hint2 : IntegrableOn (fun u ↦ kFun β₀ (x.1 i - u) * g u) (Ioo (a i) (x.1 i)) volume := by
      simpa [kFun, smul_eq_mul] using
        ContinuousOn.riemannLiouvilleIntegrable hβ₀ hg_cont.continuousOn (x := x.1 i)
    change ‖(∫ u in Ioo (a i) (x.1 i), kFun β (x.1 i - u) * g u) -
        ∫ u in Ioo (a i) (x.1 i), kFun β₀ (x.1 i - u) * g u‖ ≤ _
    rw [← integral_sub hint1 hint2]
    have hdiff_b : IntegrableOn (fun w ↦ |kFun β w - kFun β₀ w|) (Ioo 0 b) volume := by
      have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ (β - 1)) volume 0 b :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h0' : IntervalIntegrable (fun w : ℝ ↦ w ^ (β₀ - 1)) volume 0 b :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp h0).div_const _).sub
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp h0').div_const _)).norm
    have hdiff_int : IntegrableOn (fun u ↦ |kFun β (x.1 i - u) - kFun β₀ (x.1 i - u)|)
        (Ioo (a i) (x.1 i)) volume := by
      have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ (β - 1)) volume 0 (x.1 i - a i) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntervalIntegrable (fun u : ℝ ↦ (x.1 i - u) ^ (β - 1)) volume (a i) (x.1 i) := by
        simpa [sub_self] using (h0.comp_sub_left (x.1 i)).symm
      have h0' : IntervalIntegrable (fun w : ℝ ↦ w ^ (β₀ - 1)) volume 0 (x.1 i - a i) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1' : IntervalIntegrable (fun u : ℝ ↦ (x.1 i - u) ^ (β₀ - 1)) volume (a i) (x.1 i) := by
        simpa [sub_self] using (h0'.comp_sub_left (x.1 i)).symm
      exact ((((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp h1).div_const _).sub
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp h1').div_const _)).norm
    calc ‖∫ u in Ioo (a i) (x.1 i), (kFun β (x.1 i - u) * g u - kFun β₀ (x.1 i - u) * g u)‖
        ≤ ∫ u in Ioo (a i) (x.1 i), |kFun β (x.1 i - u) - kFun β₀ (x.1 i - u)| * ‖f‖ := by
          refine norm_integral_le_of_norm_le (hdiff_int.mul_const ‖f‖) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
          rw [← sub_mul, norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)
      _ = (∫ w in Ioo 0 (x.1 i - a i), |kFun β w - kFun β₀ w|) * ‖f‖ := by
          rw [integral_mul_const]
          congr 1
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hx.1,
            ← intervalIntegral.integral_of_le (sub_pos.mpr h_lt).le]
          have hsub := intervalIntegral.integral_comp_sub_left
            (fun w ↦ |kFun β w - kFun β₀ w|) (x.1 i) (a := a i) (b := x.1 i)
          rwa [sub_self] at hsub
      _ ≤ (∫ w in Ioo 0 b, |kFun β w - kFun β₀ w|) * ‖f‖ :=
          mul_le_mul_of_nonneg_right
            (setIntegral_mono_set hdiff_b (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun w hw ↦ ⟨hw.1, hw.2.trans_le (sub_le_sub_right hx.2 _)⟩))
            (norm_nonneg f)

/-- Operator-norm continuity of $\alpha \mapsto I^\alpha$ on `posOrthant n` in
$C([a, T], \mathbb{R}) \to_L C([a, T], \mathbb{R})$. -/
theorem continuousOn_multidimRLCont_posOrthant {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j) :
    ContinuousOn
      (fun α : Fin n → ℝ ↦ multidimRLCont haT (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _))
      (posOrthant n) := by
  have h_list : ∀ l : List (Fin n), ContinuousOn
      (fun α : Fin n → ℝ ↦ coordRLContList haT (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _) l)
      (posOrthant n) := by
    intro l
    induction l with
    | nil => exact continuousOn_const
    | cons i l ih =>
      exact ((continuousOn_coordRLCont_Ioi haT i).comp (continuous_apply i).continuousOn
        fun _ hα ↦ mem_posOrthant_iff.mp hα i).clm_comp ih
  simpa only [multidimRLCont_def] using h_list (List.finRange n)


end Papers.arxiv_2604_00714
