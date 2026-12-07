module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Sharp refined-direction Kakeya estimates in finite Heisenberg groups",
   arXiv:2608.14059v1, https://arxiv.org/abs/2608.14059v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_14059.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Papers.arxiv_2608_14059.PhaseGeometry
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Finite-Domain Riesz-Thorin Interpolation, Selector Linearization, and Critical-Exponent Convexity

This module provides finite-domain discrete $\ell^p$ norm comparisons, selector linearization
bridges, complex Riesz-Thorin interpolation on segments and triangles, and convexity of the
reciprocal critical exponent $\widetilde{A}_n^{\mathrm{rd}}(\alpha, \beta)$ on $[0, 1]^2$ under
standard Lean axioms.

## Main declarations

- `piLp_norm_le_of_le`, `piLp_norm_le_card_rpow_mul_norm`: finite-domain norm monotonicity and
  Hölder comparison $\|\psi\|_{\ell^v} \le \|\psi\|_{\ell^u} \le |\mathcal{X}|^{1/u - 1/v}
  \|\psi\|_{\ell^v}$ for $1 \le u \le v \le \infty$.
- `norm_toLp_selectorOp_le_refinedMaximalOp`, `norm_toLp_abs_complex_eq`,
  `refinedMaximalOp_le_of_forall_selectorOp`: $\ell^v$ selector domination and maximizing-selector
  reduction of maximal-operator bounds to uniform selector-operator bounds.
- `piLp_riesz_thorin`, `piLp_riesz_thorin_reciprocal`, `piLp_riesz_thorin_segment_affine`,
  `piLp_riesz_thorin_three_reciprocal`: Riesz-Thorin interpolation in standard and reciprocal
  coordinates, with affine-exponent segment and triangle wrappers.
- `convexOn_tildeCriticalExponent`, `tildeCriticalExponent_finset_sum_le`,
  `tildeCriticalExponent_le_affine_on_convexHull`: convexity of $\widetilde{A}_n^{\mathrm{rd}}$ on
  $[0, 1]^2$, finite convex-combination inequality, and affine upper bounds on convex hulls.

## Source correspondence

- Section 2 (`eq:selector-dominated`, `eq:max-selector`, `eq:finite-norm-comparison`, Riesz-Thorin
  principles): `norm_toLp_selectorOp_le_refinedMaximalOp`, `norm_toLp_abs_complex_eq`,
  `refinedMaximalOp_le_of_forall_selectorOp`, `piLp_norm_le_of_le`,
  `piLp_norm_le_card_rpow_mul_norm`, `piLp_riesz_thorin`, `piLp_riesz_thorin_reciprocal`,
  `piLp_riesz_thorin_segment_affine`, `piLp_riesz_thorin_three_reciprocal`.
- Section 2, Lemma 2.3 (`lem:convexity`) and Section 9 (`thm:main` cell interpolation):
  `convexOn_tildeCriticalExponent`, `tildeCriticalExponent_finset_sum_le`,
  `tildeCriticalExponent_le_affine_on_convexHull`.
-/

public section

namespace Papers.arxiv_2608_14059

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Counting-measure bridge and finite-domain norm comparisons -/

section NormComparisons

private lemma eLpNorm_count_eq_enorm_toLp {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : α → ℂ) :
    eLpNorm f p Measure.count = ‖WithLp.toLp p f‖ₑ := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_count_top]
    cases isEmpty_or_nonempty α
    · have hzero : WithLp.toLp ∞ f = 0 := Subsingleton.elim _ _
      rw [hzero, eNorm_zero, iSup_of_empty, bot_eq_zero]
    · rw [eNorm_eq_nnNorm, PiLp.nnNorm_eq_ciSup, ENNReal.coe_iSup (Finite.bddAbove_range _)]
      simp [eNorm_eq_nnNorm]
  · have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [eLpNorm_count_eq_tsum hp0 hp_top, tsum_fintype, eNorm_eq_nnNorm,
      PiLp.nnNorm_eq_sum hp_top, ENNReal.coe_rpow_of_nonneg _ (by positivity)]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.coe_rpow_of_nonneg _ hp'.le, eNorm_eq_nnNorm]

/-- Monotonicity $\|\psi\|_{\ell^v} \le \|\psi\|_{\ell^u}$ of finite-domain $\ell^p$ norms for
$1 \le u \le v \le \infty$. -/
theorem piLp_norm_le_of_le {α : Type*} [Fintype α] {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (huv : u ≤ v) (ψ : α → ℂ) :
    ‖WithLp.toLp v ψ‖ ≤ ‖WithLp.toLp u ψ‖ := by
  have : Fact (1 ≤ u) := ⟨hu⟩
  have : Fact (1 ≤ v) := ⟨hu.trans huv⟩
  rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp u ψ)) with h0 | hpos
  · have hψ : ψ = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp h0.symm)
    simp [hψ]
  · rcases eq_or_ne v ∞ with rfl | hv_top
    · rw [PiLp.norm_toLp]
      exact (pi_norm_le_iff_of_nonneg hpos.le).mpr fun x ↦
        PiLp.norm_apply_le (WithLp.toLp u ψ) x
    · have hu_top : u ≠ ∞ := ne_top_of_le_ne_top hv_top huv
      have hu_pos : 0 < u.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hu).ne' hu_top
      have hv_pos : 0 < v.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (hu.trans huv)).ne' hv_top
      have huv_real : u.toReal ≤ v.toReal := ENNReal.toReal_mono hv_top huv
      set N : ℝ := ‖WithLp.toLp u ψ‖
      have hsum_div : ∑ x : α, (‖ψ x‖ / N) ^ v.toReal ≤ 1 := by
        calc
          ∑ x : α, (‖ψ x‖ / N) ^ v.toReal
            ≤ ∑ x : α, (‖ψ x‖ / N) ^ u.toReal := Finset.sum_le_sum fun x _ ↦
                Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (norm_nonneg _) hpos.le)
                  (div_le_one_of_le₀ (PiLp.norm_apply_le (WithLp.toLp u ψ) x) hpos.le)
                  hu_pos.le huv_real
          _ = (∑ x : α, ‖ψ x‖ ^ u.toReal) / N ^ u.toReal := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun x _ ↦ Real.div_rpow (norm_nonneg _) hpos.le _
          _ = 1 := by
              have hN : N ^ u.toReal = ∑ x : α, ‖ψ x‖ ^ u.toReal := by
                dsimp [N]
                rw [PiLp.norm_eq_sum hu_pos,
                  ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
                    Real.rpow_nonneg (norm_nonneg _) _),
                  one_div_mul_cancel hu_pos.ne', Real.rpow_one]
              rw [← hN, div_self (Real.rpow_pos_of_pos hpos _).ne']
      have hsum : ∑ x : α, ‖ψ x‖ ^ v.toReal ≤ N ^ v.toReal := by
        have hmul := mul_le_mul_of_nonneg_right hsum_div (Real.rpow_nonneg hpos.le v.toReal)
        rw [one_mul, Finset.sum_mul] at hmul
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans_le hmul
        rw [Real.div_rpow (norm_nonneg _) hpos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos _).ne']
      rw [PiLp.norm_eq_sum hv_pos]
      calc
        (∑ x : α, ‖(WithLp.toLp v ψ) x‖ ^ v.toReal) ^ (1 / v.toReal)
          ≤ (N ^ v.toReal) ^ (1 / v.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hsum (by positivity)
        _ = N := by rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hv_pos.ne', Real.rpow_one]

private lemma piLp_norm_le_card_rpow_mul_norm_discrete {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (huv : u ≤ v) (ψ : α → ℂ) :
    ‖WithLp.toLp u ψ‖ ≤
      (Fintype.card α : ℝ) ^ ((u⁻¹).toReal - (v⁻¹).toReal) * ‖WithLp.toLp v ψ‖ := by
  have : Fact (1 ≤ u) := ⟨hu⟩
  have : Fact (1 ≤ v) := ⟨hu.trans huv⟩
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := (Measure.count : Measure α))
    (f := ψ) huv (zero_lt_one.trans_le hu)
  rw [eLpNorm_count_eq_enorm_toLp ψ, eLpNorm_count_eq_enorm_toLp ψ,
    Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe] at hle
  have hcard_pos : (0 : ℝ≥0∞) < (Fintype.card α : ℝ≥0∞) := Nat.cast_pos.mpr Fintype.card_pos
  have hrhs_ne_top :
      ‖WithLp.toLp v ψ‖ₑ * (Fintype.card α : ℝ≥0∞) ^ (1 / u.toReal - 1 / v.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top eNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg' hcard_pos (ENNReal.natCast_ne_top _))
  have hreal := ENNReal.toReal_mono hrhs_ne_top hle
  rw [toReal_eNorm, ENNReal.toReal_mul, toReal_eNorm, ← ENNReal.toReal_rpow,
    ENNReal.toReal_natCast, mul_comm, one_div, one_div, ← ENNReal.toReal_inv,
    ← ENNReal.toReal_inv] at hreal
  exact hreal

/-- Finite-domain Hölder comparison $\|\psi\|_{\ell^u(\mathcal{X})} \le
|\mathcal{X}|^{1/u - 1/v} \|\psi\|_{\ell^v(\mathcal{X})}$ for $1 \le u \le v \le \infty$. -/
theorem piLp_norm_le_card_rpow_mul_norm {α : Type*} [Fintype α] {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (huv : u ≤ v) (ψ : α → ℂ) :
    ‖WithLp.toLp u ψ‖ ≤
      (Fintype.card α : ℝ) ^ ((u⁻¹).toReal - (v⁻¹).toReal) * ‖WithLp.toLp v ψ‖ := by
  have : Fact (1 ≤ u) := ⟨hu⟩
  have : Fact (1 ≤ v) := ⟨hu.trans huv⟩
  cases isEmpty_or_nonempty α
  · have hu0 : WithLp.toLp u ψ = 0 := Subsingleton.elim _ _
    have hv0 : WithLp.toLp v ψ = 0 := Subsingleton.elim _ _
    simp [hu0, hv0]
  · exact @piLp_norm_le_card_rpow_mul_norm_discrete α _ _ ⊤
      (@MeasurableSingletonClass.mk α ⊤ fun _ ↦ trivial) u v hu huv ψ

end NormComparisons

/-! ### Finite-domain Riesz-Thorin interpolation -/

section RieszThorin

private lemma piLp_riesz_thorin_discrete {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) {u₀ u₁ u v₀ v₁ v : ℝ≥0∞}
    (hu₀ : 1 ≤ u₀) (hu₁ : 1 ≤ u₁) (hv₀ : 1 ≤ v₀) (hv₁ : 1 ≤ v₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u⁻¹ = ENNReal.ofReal (1 - θ) * u₀⁻¹ + ENNReal.ofReal θ * u₁⁻¹)
    (hv : v⁻¹ = ENNReal.ofReal (1 - θ) * v₀⁻¹ + ENNReal.ofReal θ * v₁⁻¹)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f : α → ℂ, ‖WithLp.toLp v₀ (T f)‖ ≤ M₀ * ‖WithLp.toLp u₀ f‖)
    (h₁ : ∀ f : α → ℂ, ‖WithLp.toLp v₁ (T f)‖ ≤ M₁ * ‖WithLp.toLp u₁ f‖)
    (f : α → ℂ) :
    ‖WithLp.toLp v (T f)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp u f‖ := by
  have huv_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ
  have hu_ge : 1 ≤ u := TauCeti.one_le_of_inv_eq hu₀ hu₁ huv_Icc hu
  have hv_ge : 1 ≤ v := TauCeti.one_le_of_inv_eq hv₀ hv₁ huv_Icc hv
  have : Fact (1 ≤ u) := ⟨hu_ge⟩
  have : Fact (1 ≤ v) := ⟨hv_ge⟩
  let ν : Measure β := Measure.count
  let μ : Measure α := Measure.count
  let U : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
    { toFun := fun s ↦ AEEqFun.mk (T s) Measurable.of_discrete.aestronglyMeasurable
      map_add' := fun s₁ s₂ ↦ by
        rw [AEEqFun.mk_add_mk]
        refine AEEqFun.mk_eq_mk.mpr (Filter.Eventually.of_forall fun y ↦ ?_)
        change T (⇑s₁ + ⇑s₂) y = (T s₁ + T s₂) y
        rw [T.map_add]
      map_smul' := fun c s ↦ by
        change AEEqFun.mk _ _ = c • AEEqFun.mk _ _
        rw [AEEqFun.smul_mk]
        refine AEEqFun.mk_eq_mk.mpr (Filter.Eventually.of_forall fun y ↦ ?_)
        change T (c • ⇑s) y = (c • T s) y
        rw [T.map_smul] }
  let M₀_nn : ℝ≥0 := ⟨M₀, hM₀⟩
  let M₁_nn : ℝ≥0 := ⟨M₁, hM₁⟩
  have hU_ae : ∀ s : SimpleFunc α ℂ, (U s : β → ℂ) =ᵐ[ν] T s := fun s ↦
    AEEqFun.coeFn_mk (T s) _
  have hU₀ : ∀ s : SimpleFunc α ℂ, eLpNorm (U s) v₀ ν ≤ M₀_nn * eLpNorm s u₀ μ := fun s ↦ by
    have : Fact (1 ≤ u₀) := ⟨hu₀⟩
    have : Fact (1 ≤ v₀) := ⟨hv₀⟩
    have hM₀_eq : (M₀_nn : ℝ≥0∞) = ENNReal.ofReal M₀ := (ENNReal.ofReal_eq_coe_nnreal hM₀).symm
    rw [eLpNorm_congr_ae (hU_ae s), eLpNorm_count_eq_enorm_toLp (T s),
      eLpNorm_count_eq_enorm_toLp (⇑s), ← ofReal_norm, ← ofReal_norm,
      hM₀_eq, ← ENNReal.ofReal_mul hM₀]
    exact ENNReal.ofReal_le_ofReal (h₀ s)
  have hU₁ : ∀ s : SimpleFunc α ℂ, eLpNorm (U s) v₁ ν ≤ M₁_nn * eLpNorm s u₁ μ := fun s ↦ by
    have : Fact (1 ≤ u₁) := ⟨hu₁⟩
    have : Fact (1 ≤ v₁) := ⟨hv₁⟩
    have hM₁_eq : (M₁_nn : ℝ≥0∞) = ENNReal.ofReal M₁ := (ENNReal.ofReal_eq_coe_nnreal hM₁).symm
    rw [eLpNorm_congr_ae (hU_ae s), eLpNorm_count_eq_enorm_toLp (T s),
      eLpNorm_count_eq_enorm_toLp (⇑s), ← ofReal_norm, ← ofReal_norm,
      hM₁_eq, ← ENNReal.ofReal_mul hM₁]
    exact ENNReal.ofReal_le_ofReal (h₁ s)
  let sf : SimpleFunc α ℂ := SimpleFunc.ofFinite f
  have hrt := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm hv₀ hv₁ hθ hu hv hU₀ hU₁ sf
  have hcoe_sf : (⇑sf : α → ℂ) = f := rfl
  rw [eLpNorm_congr_ae (hU_ae sf), hcoe_sf, eLpNorm_count_eq_enorm_toLp (T f),
    eLpNorm_count_eq_enorm_toLp f] at hrt
  have hrhs_ne_top : (↑(M₀_nn ^ (1 - θ) * M₁_nn ^ θ) : ℝ≥0∞) * ‖WithLp.toLp u f‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top
  have hreal := ENNReal.toReal_mono hrhs_ne_top hrt
  rw [toReal_eNorm, ENNReal.toReal_mul, toReal_eNorm, ENNReal.coe_toReal, NNReal.coe_mul,
    NNReal.coe_rpow, NNReal.coe_rpow] at hreal
  exact hreal

/-- Finite-domain Riesz-Thorin interpolation for complex linear maps $T : \mathbb{C}^\alpha \to
\mathbb{C}^\beta$ across all $\theta \in [0, 1]$ and $1 \le u_i, v_i \le \infty$. -/
theorem piLp_riesz_thorin {α β : Type*} [Fintype α] [Fintype β]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) {u₀ u₁ u v₀ v₁ v : ℝ≥0∞}
    (hu₀ : 1 ≤ u₀) (hu₁ : 1 ≤ u₁) (hv₀ : 1 ≤ v₀) (hv₁ : 1 ≤ v₁)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hu : u⁻¹ = ENNReal.ofReal (1 - θ) * u₀⁻¹ + ENNReal.ofReal θ * u₁⁻¹)
    (hv : v⁻¹ = ENNReal.ofReal (1 - θ) * v₀⁻¹ + ENNReal.ofReal θ * v₁⁻¹)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f : α → ℂ, ‖WithLp.toLp v₀ (T f)‖ ≤ M₀ * ‖WithLp.toLp u₀ f‖)
    (h₁ : ∀ f : α → ℂ, ‖WithLp.toLp v₁ (T f)‖ ≤ M₁ * ‖WithLp.toLp u₁ f‖)
    (f : α → ℂ) :
    ‖WithLp.toLp v (T f)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp u f‖ := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · simp only [sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul, add_zero,
      inv_inj] at hu hv
    subst hu hv
    simpa only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] using h₀ f
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
    · simp only [sub_self, ENNReal.ofReal_zero, zero_mul, ENNReal.ofReal_one, one_mul, zero_add,
        inv_inj] at hu hv
      subst hu hv
      simpa only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul] using h₁ f
    · exact @piLp_riesz_thorin_discrete α β _ _
        ⊤ (@MeasurableSingletonClass.mk α ⊤ fun _ ↦ trivial)
        ⊤ (@MeasurableSingletonClass.mk β ⊤ fun _ ↦ trivial)
        T u₀ u₁ u v₀ v₁ v hu₀ hu₁ hv₀ hv₁ θ ⟨hθ0, hθ1⟩ hu hv M₀ M₁ hM₀ hM₁ h₀ h₁ f

/-- Reciprocal-exponent convenience wrapper for `piLp_riesz_thorin` on $[0, 1]^2$. -/
theorem piLp_riesz_thorin_reciprocal {α β : Type*} [Fintype α] [Fintype β]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) {x₀ x₁ : ℝ × ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f : α → ℂ,
      ‖WithLp.toLp (ENNReal.ofReal x₀.2)⁻¹ (T f)‖ ≤
        M₀ * ‖WithLp.toLp (ENNReal.ofReal x₀.1)⁻¹ f‖)
    (h₁ : ∀ f : α → ℂ,
      ‖WithLp.toLp (ENNReal.ofReal x₁.2)⁻¹ (T f)‖ ≤
        M₁ * ‖WithLp.toLp (ENNReal.ofReal x₁.1)⁻¹ f‖)
    (f : α → ℂ) :
    ‖WithLp.toLp (ENNReal.ofReal ((1 - θ) • x₀ + θ • x₁).2)⁻¹ (T f)‖ ≤
      M₀ ^ (1 - θ) * M₁ ^ θ *
        ‖WithLp.toLp (ENNReal.ofReal ((1 - θ) • x₀ + θ • x₁).1)⁻¹ f‖ := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have hone_le : ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ (ENNReal.ofReal a)⁻¹ := fun ha ↦
    ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr ha.2)
  have hinv_lin : ∀ {a₀ a₁ : ℝ}, 0 ≤ a₀ → 0 ≤ a₁ →
      ((ENNReal.ofReal ((1 - θ) * a₀ + θ * a₁))⁻¹)⁻¹ =
        ENNReal.ofReal (1 - θ) * ((ENNReal.ofReal a₀)⁻¹)⁻¹ +
          ENNReal.ofReal θ * ((ENNReal.ofReal a₁)⁻¹)⁻¹ := fun ha₀ ha₁ ↦ by
    simp only [inv_inv]
    rw [ENNReal.ofReal_add (mul_nonneg h1θ ha₀) (mul_nonneg hθ.1 ha₁),
      ENNReal.ofReal_mul h1θ, ENNReal.ofReal_mul hθ.1]
  exact piLp_riesz_thorin T (hone_le hx₀.1) (hone_le hx₁.1) (hone_le hx₀.2) (hone_le hx₁.2) hθ
    (hinv_lin hx₀.1.1 hx₁.1.1) (hinv_lin hx₀.2.1 hx₁.2.1) hM₀ hM₁ h₀ h₁ f

private lemma one_le_inv_ofReal_of_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (ENNReal.ofReal a)⁻¹ :=
  ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr ha.2)

private lemma rpow_one_sub_mul_rpow_self {C s : ℝ} (hC : 0 ≤ C) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    C ^ (1 - s) * C ^ s = C := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    · rw [Real.zero_rpow hs_pos.ne', mul_zero]
  · rw [← Real.rpow_add hC_pos, sub_add_cancel, Real.rpow_one]

private lemma rpow_interp_const_eq {C₀ C₁ q a₀ a₁ s : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hq : 0 < q) : (C₀ * q ^ a₀) ^ (1 - s) * (C₁ * q ^ a₁) ^ s =
      C₀ ^ (1 - s) * C₁ ^ s * q ^ ((1 - s) * a₀ + s * a₁) := by
  rw [Real.mul_rpow hC₀ (Real.rpow_pos_of_pos hq _).le,
    Real.mul_rpow hC₁ (Real.rpow_pos_of_pos hq _).le,
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, mul_mul_mul_comm, ← Real.rpow_add hq]
  congr 2; ring

/-- Two-point reciprocal Riesz-Thorin interpolation on $[0, 1]^2$ for an affine exponent
functional $\psi(y) = c_0 + c_1 y_1 + c_2 y_2$. -/
theorem piLp_riesz_thorin_segment_affine {α β : Type*} [Fintype α] [Fintype β]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) {x₀ x₁ : ℝ × ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {ψ : ℝ × ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hψ : ∀ y : ℝ × ℝ, ψ y = c₀ + c₁ * y.1 + c₂ * y.2)
    {C₀ C₁ q : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hq : 0 < q)
    (h₀ : ∀ f : α → ℂ, ‖WithLp.toLp (ENNReal.ofReal x₀.2)⁻¹ (T f)‖ ≤
      C₀ * q ^ ψ x₀ * ‖WithLp.toLp (ENNReal.ofReal x₀.1)⁻¹ f‖)
    (h₁ : ∀ f : α → ℂ, ‖WithLp.toLp (ENNReal.ofReal x₁.2)⁻¹ (T f)‖ ≤
      C₁ * q ^ ψ x₁ * ‖WithLp.toLp (ENNReal.ofReal x₁.1)⁻¹ f‖) (f : α → ℂ) :
    ‖WithLp.toLp (ENNReal.ofReal ((1 - s) • x₀ + s • x₁).2)⁻¹ (T f)‖ ≤
      max C₀ C₁ * q ^ ψ ((1 - s) • x₀ + s • x₁) *
        ‖WithLp.toLp (ENNReal.ofReal ((1 - s) • x₀ + s • x₁).1)⁻¹ f‖ := by
  have : Fact (1 ≤ (ENNReal.ofReal ((1 - s) • x₀ + s • x₁).1)⁻¹) :=
    ⟨one_le_inv_ofReal_of_mem_Icc
      (convex_Icc (0 : ℝ) 1 hx₀.1 hx₁.1 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s))⟩
  have hrt := piLp_riesz_thorin_reciprocal T hx₀ hx₁ hs
    (mul_nonneg hC₀ (Real.rpow_pos_of_pos hq _).le)
    (mul_nonneg hC₁ (Real.rpow_pos_of_pos hq _).le) h₀ h₁ f
  rw [rpow_interp_const_eq hC₀ hC₁ hq] at hrt
  have hψ_eq : (1 - s) * ψ x₀ + s * ψ x₁ = ψ ((1 - s) • x₀ + s • x₁) := by
    rw [hψ x₀, hψ x₁, hψ ((1 - s) • x₀ + s • x₁)]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hC_le : C₀ ^ (1 - s) * C₁ ^ s ≤ max C₀ C₁ :=
    (mul_le_mul (Real.rpow_le_rpow hC₀ (le_max_left _ _) (sub_nonneg.mpr hs.2))
      (Real.rpow_le_rpow hC₁ (le_max_right _ _) hs.1) (Real.rpow_nonneg hC₁ _)
      (Real.rpow_nonneg (hC₀.trans (le_max_left _ _)) _)).trans_eq
      (rpow_one_sub_mul_rpow_self (hC₀.trans (le_max_left _ _)) hs)
  rw [hψ_eq] at hrt
  exact hrt.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_le (Real.rpow_pos_of_pos hq _).le) (norm_nonneg _)

/-- Three-point reciprocal Riesz-Thorin interpolation on $\mathrm{conv}\{V_0, V_1, V_2\} \subseteq
[0, 1]^2$ for an affine exponent functional $\psi(y) = c_0 + c_1 y_1 + c_2 y_2$. -/
theorem piLp_riesz_thorin_three_reciprocal {α β : Type*} [Fintype α] [Fintype β]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) {V₀ V₁ V₂ x : ℝ × ℝ}
    (hV₀ : V₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hV₁ : V₁ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hV₂ : V₂ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (hx : x ∈ convexHull ℝ {V₀, V₁, V₂})
    {ψ : ℝ × ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hψ : ∀ y : ℝ × ℝ, ψ y = c₀ + c₁ * y.1 + c₂ * y.2)
    {C₀ C₁ C₂ q : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hq : 0 < q)
    (h₀ : ∀ f : α → ℂ, ‖WithLp.toLp (ENNReal.ofReal V₀.2)⁻¹ (T f)‖ ≤
      C₀ * q ^ ψ V₀ * ‖WithLp.toLp (ENNReal.ofReal V₀.1)⁻¹ f‖)
    (h₁ : ∀ f : α → ℂ, ‖WithLp.toLp (ENNReal.ofReal V₁.2)⁻¹ (T f)‖ ≤
      C₁ * q ^ ψ V₁ * ‖WithLp.toLp (ENNReal.ofReal V₁.1)⁻¹ f‖)
    (h₂ : ∀ f : α → ℂ, ‖WithLp.toLp (ENNReal.ofReal V₂.2)⁻¹ (T f)‖ ≤
      C₂ * q ^ ψ V₂ * ‖WithLp.toLp (ENNReal.ofReal V₂.1)⁻¹ f‖) (f : α → ℂ) :
    ‖WithLp.toLp (ENNReal.ofReal x.2)⁻¹ (T f)‖ ≤
      max C₀ (max C₁ C₂) * q ^ ψ x * ‖WithLp.toLp (ENNReal.ofReal x.1)⁻¹ f‖ := by
  have hsq := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hx_sq := convexHull_min (t := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (by rintro y (rfl | rfl | rfl) <;> assumption) hsq hx
  have : Fact (1 ≤ (ENNReal.ofReal x.1)⁻¹) := ⟨one_le_inv_ofReal_of_mem_Icc hx_sq.1⟩
  by_cases hxV₀ : x = V₀
  · subst hxV₀; exact (h₀ f).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hq _).le) (norm_nonneg _)
  · rcases exists_segment_interp_of_mem_convexHull_three_ne hx hxV₀ with
      ⟨s, hs, hxs⟩ | ⟨t, ht, s, hs, hxs⟩
    · have hseg := piLp_riesz_thorin_segment_affine T hV₁ hV₂ hs hψ hC₁ hC₂ hq h₁ h₂ f
      rw [← hxs] at hseg; exact hseg.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hq _).le)
        (norm_nonneg _)
    · have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
      have hseg := piLp_riesz_thorin_segment_affine T
        (hsq hV₀ hV₁ (sub_nonneg.mpr ht_Icc.2) ht_Icc.1 (sub_add_cancel 1 t))
        (hsq hV₀ hV₂ (sub_nonneg.mpr ht_Icc.2) ht_Icc.1 (sub_add_cancel 1 t)) hs hψ
        (hC₀.trans (le_max_left _ _)) (hC₀.trans (le_max_left _ _)) hq
        (piLp_riesz_thorin_segment_affine T hV₀ hV₁ ht_Icc hψ hC₀ hC₁ hq h₀ h₁)
        (piLp_riesz_thorin_segment_affine T hV₀ hV₂ ht_Icc hψ hC₀ hC₂ hq h₀ h₂) f
      rw [← hxs] at hseg
      have hmax : max (max C₀ C₁) (max C₀ C₂) ≤ max C₀ (max C₁ C₂) :=
        max_le (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
          (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
      exact hseg.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmax (Real.rpow_pos_of_pos hq _).le) (norm_nonneg _)

end RieszThorin

/-! ### Selector linearization bridges -/

private lemma piLp_norm_le_of_norm_le {ι E₁ E₂ : Type*} [Fintype ι] [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {v : ℝ≥0∞} (hv : 1 ≤ v) {g₁ : ι → E₁} {g₂ : ι → E₂}
    (hle : ∀ i, ‖g₁ i‖ ≤ ‖g₂ i‖) : ‖WithLp.toLp v g₁‖ ≤ ‖WithLp.toLp v g₂‖ := by
  have : Fact (1 ≤ v) := ⟨hv⟩
  rcases eq_or_ne v ∞ with rfl | hv_top
  · rw [PiLp.norm_toLp, PiLp.norm_toLp]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg g₂)).mpr fun i ↦
      (hle i).trans (norm_le_pi_norm g₂ i)
  · have hv_pos : 0 < v.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hv).ne' hv_top
    rw [PiLp.norm_eq_sum hv_pos, PiLp.norm_eq_sum hv_pos]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hle i) hv_pos.le)
      (by positivity)

/-- Pointwise domination $|T_{\mathcal{S}} f| \le \mathcal{M}^{\mathrm{rd}}(|f|)$ implies
$\|T_{\mathcal{S}} f\|_{\ell^v} \le \|\mathcal{M}^{\mathrm{rd}} f\|_{\ell^v}$ for every selector
$\mathcal{S}$ and $1 \le v \le \infty$. -/
theorem norm_toLp_selectorOp_le_refinedMaximalOp {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {v : ℝ≥0∞} (hv : 1 ≤ v) (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ) :
    ‖WithLp.toLp v (selectorOp 𝒮 f)‖ ≤ ‖WithLp.toLp v (refinedMaximalOp f)‖ :=
  piLp_norm_le_of_norm_le hv fun ϑ ↦ (norm_selectorOp_le_refinedMaximalOp 𝒮 f ϑ).trans_eq
    (Real.norm_of_nonneg (refinedMaximalOp_nonneg f ϑ)).symm

/-- Replacing $F : \alpha \to \mathbb{C}$ by its complexified pointwise modulus $p \mapsto |F(p)|$
preserves the discrete $\ell^u$ norm for every $u \in [0, \infty]$. -/
theorem norm_toLp_abs_complex_eq {α : Type*} [Fintype α] (u : ℝ≥0∞) (F : α → ℂ) :
    ‖WithLp.toLp u (fun p ↦ (‖F p‖ : ℂ))‖ = ‖WithLp.toLp u F‖ := by
  rcases u.trichotomy with rfl | rfl | hu_pos
  · rw [PiLp.norm_eq_card, PiLp.norm_eq_card]; congr 2; ext p; simp
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]; congr 1; ext p; simp
  · rw [PiLp.norm_eq_sum hu_pos, PiLp.norm_eq_sum hu_pos]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ by simp

/-- Uniform $\ell^u \to \ell^v$ bounds across all selector operators $T_{\mathcal{S}}$ imply the
same $\ell^u \to \ell^v$ bound for $\mathcal{M}^{\mathrm{rd}}$ when $1 \le v \le \infty$. -/
theorem refinedMaximalOp_le_of_forall_selectorOp {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {u v : ℝ≥0∞} (hv : 1 ≤ v) {M : ℝ}
    (h : ∀ 𝒮 : Selector n 𝔽, ∀ f : HeisenbergN n 𝔽 → ℂ,
      ‖WithLp.toLp v (selectorOp 𝒮 f)‖ ≤ M * ‖WithLp.toLp u f‖)
    (F : HeisenbergN n 𝔽 → ℂ) : ‖WithLp.toLp v (refinedMaximalOp F)‖ ≤ M * ‖WithLp.toLp u F‖ := by
  obtain ⟨𝒮, h𝒮⟩ := exists_maximizing_selector F
  refine (piLp_norm_le_of_norm_le hv fun ϑ ↦ ?_).trans
    ((h 𝒮 (fun p ↦ (‖F p‖ : ℂ))).trans_eq (by rw [norm_toLp_abs_complex_eq]))
  rw [Real.norm_of_nonneg (refinedMaximalOp_nonneg F ϑ), h𝒮 ϑ]

/-! ### Convexity of the reciprocal critical exponent on `[0, 1]²` -/

private lemma add_pos_mem_admissibleExponents {n : ℕ} {y : ℝ × ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    tildeCriticalExponent n y.1 y.2 + ε ∈
      admissibleExponents n (ENNReal.ofReal y.1)⁻¹ (ENNReal.ofReal y.2)⁻¹ := by
  have hlt : sInf (admissibleExponents n (ENNReal.ofReal y.1)⁻¹ (ENNReal.ofReal y.2)⁻¹) <
      tildeCriticalExponent n y.1 y.2 + ε := by
    rw [← criticalExponent_def, ← tildeCriticalExponent_def]; linarith
  obtain ⟨c, hc_mem, hc_lt⟩ := exists_lt_of_csInf_lt
    (admissibleExponents_nonempty (one_le_inv_ofReal_of_mem_Icc hy.1)
      (one_le_inv_ofReal_of_mem_Icc hy.2)) hlt
  exact admissibleExponents_mono hc_mem hc_lt.le

/-- The reciprocal critical exponent $(\alpha, \beta) \mapsto
\widetilde{A}_n^{\mathrm{rd}}(\alpha, \beta)$ is convex on the unit square $[0, 1]^2$. -/
theorem convexOn_tildeCriticalExponent (n : ℕ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun x : ℝ × ℝ ↦ tildeCriticalExponent n x.1 x.2) := by
  have hsq : Convex ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  refine ⟨hsq, fun x₀ hx₀ x₁ hx₁ a θ ha hθ haθ ↦ ?_⟩
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ, by linarith⟩
  have hxθ := hsq hx₀ hx₁ (sub_nonneg.mpr hθ_mem.2) hθ_mem.1 (sub_add_cancel 1 θ)
  rw [eq_sub_of_add_eq haθ]; simp only [smul_eq_mul]
  have ha₀_nn : 0 ≤ tildeCriticalExponent n x₀.1 x₀.2 := by
    rw [tildeCriticalExponent_def]; exact criticalExponent_nonneg _ _ _
  have ha₁_nn : 0 ≤ tildeCriticalExponent n x₁.1 x₁.2 := by
    rw [tildeCriticalExponent_def]; exact criticalExponent_nonneg _ _ _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [tildeCriticalExponent_def]; refine criticalExponent_le ?_
  rcases (mem_admissibleExponents_iff.mp (add_pos_mem_admissibleExponents hx₀ hε)).2 with
    ⟨C₀, hC₀, hB₀⟩
  rcases (mem_admissibleExponents_iff.mp (add_pos_mem_admissibleExponents hx₁ hε)).2 with
    ⟨C₁, hC₁, hB₁⟩
  rw [mem_admissibleExponents_iff]
  refine ⟨by nlinarith [hθ_mem.1, hθ_mem.2], C₀ ^ (1 - θ) * C₁ ^ θ,
    mul_pos (Real.rpow_pos_of_pos hC₀ _) (Real.rpow_pos_of_pos hC₁ _), fun 𝔽 _ _ hq_odd F ↦ ?_⟩
  refine refinedMaximalOp_le_of_forall_selectorOp (one_le_inv_ofReal_of_mem_Icc hxθ.2)
    (fun 𝒮 f ↦ ?_) F
  have hq : 0 < (Fintype.card 𝔽 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrt := piLp_riesz_thorin_reciprocal (selectorOp 𝒮) hx₀ hx₁ hθ_mem
    (mul_nonneg hC₀.le (Real.rpow_pos_of_pos hq _).le)
    (mul_nonneg hC₁.le (Real.rpow_pos_of_pos hq _).le)
    (fun g ↦ (norm_toLp_selectorOp_le_refinedMaximalOp
      (one_le_inv_ofReal_of_mem_Icc hx₀.2) 𝒮 g).trans (hB₀ 𝔽 hq_odd g))
    (fun g ↦ (norm_toLp_selectorOp_le_refinedMaximalOp
      (one_le_inv_ofReal_of_mem_Icc hx₁.2) 𝒮 g).trans (hB₁ 𝔽 hq_odd g)) f
  rw [rpow_interp_const_eq hC₀.le hC₁.le hq] at hrt
  have hexp : (1 - θ) * (tildeCriticalExponent n x₀.1 x₀.2 + ε) +
      θ * (tildeCriticalExponent n x₁.1 x₁.2 + ε) =
      (1 - θ) * tildeCriticalExponent n x₀.1 x₀.2 +
        θ * tildeCriticalExponent n x₁.1 x₁.2 + ε := by ring
  rwa [hexp] at hrt

/-- Jensen convex-combination inequality for $\widetilde{A}_n^{\mathrm{rd}}$ over arbitrary finite
convex combinations in $[0, 1]^2$. -/
theorem tildeCriticalExponent_finset_sum_le (n : ℕ) {ι : Type*} (t : Finset ι)
    (w : ι → ℝ) (z : ι → ℝ × ℝ) (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1)
    (hz : ∀ i ∈ t, z i ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    tildeCriticalExponent n (∑ i ∈ t, w i • z i).1 (∑ i ∈ t, w i • z i).2 ≤
      ∑ i ∈ t, w i * tildeCriticalExponent n (z i).1 (z i).2 := by
  simpa only [smul_eq_mul] using (convexOn_tildeCriticalExponent n).map_sum_le hw₀ hw₁ hz

/-- If $\widetilde{A}_n^{\mathrm{rd}} \le \psi$ holds on $S \subseteq [0, 1]^2$ for an affine
functional $\psi(y) = c_0 + c_1 y_1 + c_2 y_2$, then $\widetilde{A}_n^{\mathrm{rd}} \le \psi$ holds
throughout $\mathrm{conv}(S)$. -/
theorem tildeCriticalExponent_le_affine_on_convexHull {n : ℕ} {S : Set (ℝ × ℝ)}
    (hS : S ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    {ψ : ℝ × ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hψ : ∀ y : ℝ × ℝ, ψ y = c₀ + c₁ * y.1 + c₂ * y.2)
    (hle : ∀ y ∈ S, tildeCriticalExponent n y.1 y.2 ≤ ψ y) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S) :
    tildeCriticalExponent n x.1 x.2 ≤ ψ x := by
  let K : Set (ℝ × ℝ) := {y : ℝ × ℝ | y ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
    tildeCriticalExponent n y.1 y.2 ≤ ψ y}
  have hsub : S ⊆ K := fun y hy ↦ ⟨hS hy, hle y hy⟩
  have hconv : Convex ℝ K := by
    rintro y₀ ⟨hy₀_sq, hy₀_le⟩ y₁ ⟨hy₁_sq, hy₁_le⟩ a b ha hb hab
    refine ⟨(convexOn_tildeCriticalExponent n).1 hy₀_sq hy₁_sq ha hb hab, ?_⟩
    have hcvx := (convexOn_tildeCriticalExponent n).2 hy₀_sq hy₁_sq ha hb hab
    simp only [smul_eq_mul] at hcvx
    refine hcvx.trans ((add_le_add (mul_le_mul_of_nonneg_left hy₀_le ha)
      (mul_le_mul_of_nonneg_left hy₁_le hb)).trans_eq ?_)
    rw [eq_sub_of_add_eq hab, hψ y₀, hψ y₁, hψ ((1 - b) • y₀ + b • y₁)]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  exact (convexHull_min hsub hconv hx).2

end Papers.arxiv_2608_14059
