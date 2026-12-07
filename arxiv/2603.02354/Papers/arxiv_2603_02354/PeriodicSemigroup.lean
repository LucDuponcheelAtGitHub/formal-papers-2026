module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru F. Radu, "Uniqueness in Lorentz
   Spaces of the 2d Navier-Stokes equation", arXiv:2603.02354v1, https://arxiv.org/abs/2603.02354.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Papers.arxiv_2603_02354.PeriodicTorus
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Periodic Bochner Tiling Identity, Torus `L²` / `L¹ → L²` Convolution, and Heat Semigroup on `𝕋²`

This module proves the Bochner tiling identity `integral_periodize2D` on `𝕋²`, periodization
commutativity with spatial convolution (`convolution_periodize2D_of_bound`), uniform lattice
summability of the 2D heat kernel (`exists_periodicHeatKernel_bound`), constructs the `L²(𝕋²)`
convolution operator `convT2` (together with its pointwise representative `coeFn_convT2`), the
`L¹(𝕋²) → L²(𝕋²)` convolution operator `convL1ToL2T2` for `L∞` kernels, and the periodic heat
semigroup `heatSemigroupT2`, establishing contractivity (`norm_heatSemigroupT2_apply_le`), the
semigroup law (`heatSemigroupT2_add`), constant invariance (`heatSemigroupT2_const`), and the
short-time `L² → L∞` smoothing estimate (`exists_eLpNormEssSup_heatSemigroupT2_le`).

## Main declarations

* `Papers.arxiv_2603_02354.integral_periodize2D`:
  Bochner tiling identity `∫ x : Torus2, periodize2D h x ∂μT2 = ∫ z : Vec2, h z`.
* `Papers.arxiv_2603_02354.convolution_periodize2D_of_bound`:
  commutativity of `periodize2D` with spatial convolution on `ℝ²` and `𝕋²`.
* `Papers.arxiv_2603_02354.exists_periodicHeatKernel_bound`,
  `Papers.arxiv_2603_02354.memLp_top_periodicHeatKernel`:
  uniform `ℤ²`-summability and `L∞(𝕋²)` membership of `periodicHeatKernel r` for `r > 0`.
* `Papers.arxiv_2603_02354.convT2`, `Papers.arxiv_2603_02354.convT2_apply`,
  `Papers.arxiv_2603_02354.convT2_of_not_integrable`, `Papers.arxiv_2603_02354.norm_convT2_le`,
  `Papers.arxiv_2603_02354.coeFn_convT2`, `Papers.arxiv_2603_02354.convT2_convolution`,
  `Papers.arxiv_2603_02354.compLpL_comp_convT2`:
  `L²(𝕋²)` convolution with an `L¹(𝕋²)` kernel, Young's bound, pointwise representative,
  associativity, and CLM intertwining.
* `Papers.arxiv_2603_02354.convL1ToL2T2`, `Papers.arxiv_2603_02354.convL1ToL2T2_of_not_memLp`,
  `Papers.arxiv_2603_02354.norm_convL1ToL2T2_le`,
  `Papers.arxiv_2603_02354.coeFn_convL1ToL2T2`, `Papers.arxiv_2603_02354.convL1ToL2T2_const`,
  `Papers.arxiv_2603_02354.compLpL_comp_convL1ToL2T2`,
  `Papers.arxiv_2603_02354.convL1ToL2T2_toL1_eq_convT2`,
  `Papers.arxiv_2603_02354.memLp_top_convolution`,
  `Papers.arxiv_2603_02354.convT2_comp_convL1ToL2T2`:
  `L¹(𝕋²) → L²(𝕋²)` convolution with an `L∞(𝕋²)` kernel and compatibility with `convT2`.
* `Papers.arxiv_2603_02354.heatSemigroupT2`,
  `Papers.arxiv_2603_02354.heatSemigroupT2_zero`,
  `Papers.arxiv_2603_02354.heatSemigroupT2_of_pos`,
  `Papers.arxiv_2603_02354.norm_heatSemigroupT2_le`,
  `Papers.arxiv_2603_02354.norm_heatSemigroupT2_apply_le`,
  `Papers.arxiv_2603_02354.periodicHeatKernel_convolution`,
  `Papers.arxiv_2603_02354.heatSemigroupT2_add`,
  `Papers.arxiv_2603_02354.heatSemigroupT2_const`,
  `Papers.arxiv_2603_02354.exists_eLpNormEssSup_heatSemigroupT2_le`:
  the periodic heat semigroup on `L²(𝕋²; ℝ²)`, `L²` contractivity, semigroup law, constant
  invariance, and short-time `L² → L∞` smoothing estimate (`Eq. (6)` / `eq:heat-L2-Linfty`).

## Source correspondence

* `Uniqueness_in_Lorentz_Spaces_of_the_2d_NSE_tex_file.tex`
  (`arXiv:2603.02354v1`, Section 2.2):
  * Heat semigroup `(e^{tΔ})_{t ≥ 0}`, `L²` contractivity, semigroup identity
    `e^{tΔ} = e^{(t-T₀)Δ} e^{T₀Δ}` for `Eq. (9)` (`eq:mild-restart-prelim`), constant invariance,
    and `L² → L∞` estimate `Eq. (6)` (`eq:heat-L2-Linfty`):
    `heatSemigroupT2`, `norm_heatSemigroupT2_apply_le`, `heatSemigroupT2_add`,
    `heatSemigroupT2_const`, `exists_eLpNormEssSup_heatSemigroupT2_le`.

-/

public section

noncomputable section

namespace Papers.arxiv_2603_02354

open ContinuousLinearMap Filter MeasureTheory Metric Module Set
open scoped Convolution ENNReal NNReal Real

/-! ### Section 1: Bochner tiling identity and periodization of convolutions on `𝕋²` -/

private lemma integral_periodize2D_of_nonneg {φ : Vec2 → ℝ} (hφ_meas : Measurable φ)
    (hφ_nonneg : ∀ z : Vec2, 0 ≤ φ z) (hφ_int : Integrable φ volume) :
    ∫ x : Torus2, periodize2D φ x ∂μT2 = ∫ z : Vec2, φ z := by
  have hper_nonneg (x : Torus2) : 0 ≤ periodize2D φ x := by
    rw [periodize2D_apply]
    exact tsum_nonneg fun _ ↦ hφ_nonneg _
  have habs : ∫ x : Torus2, |periodize2D φ x| ∂μT2 ≤ ∫ z : Vec2, |φ z| :=
    integral_abs_periodize2D_le hφ_meas hφ_int
  rw [integral_congr_ae (ae_of_all _ fun x ↦ abs_of_nonneg (hper_nonneg x)),
    integral_congr_ae (ae_of_all _ fun z ↦ abs_of_nonneg (hφ_nonneg z))] at habs
  have hge : ∫ z : Vec2, φ z ≤ ∫ x : Torus2, periodize2D φ x ∂μT2 := by
    have hterm_int (n : Fin 2 → ℤ) :
        ∫ x : Torus2, φ (repVec2 x + latticeVec2 n) ∂μT2 =
          (∫⁻ x : Torus2, ENNReal.ofReal (φ (repVec2 x + latticeVec2 n)) ∂μT2).toReal := by
      have hm : Measurable (fun x : Torus2 ↦ φ (repVec2 x + latticeVec2 n)) :=
        hφ_meas.comp (measurable_repVec2.add measurable_const)
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x ↦ hφ_nonneg _) hm.aestronglyMeasurable]
    have htile_eq :
        (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
          ENNReal.ofReal (φ (repVec2 x + latticeVec2 n)) ∂μT2) =
        ∫⁻ z : Vec2, ENNReal.ofReal (φ z) := by
      have hm_all : Measurable (fun z : Vec2 ↦ ENNReal.ofReal (φ z)) :=
        hφ_meas.ennreal_ofReal
      have hlt_comm := lintegral_tsum (μ := μT2)
        (f := fun (n : Fin 2 → ℤ) (x : Torus2) ↦
          ENNReal.ofReal (φ (repVec2 x + latticeVec2 n))) fun n ↦
        (hφ_meas.comp (measurable_repVec2.add measurable_const)).ennreal_ofReal.aemeasurable
      exact hlt_comm.symm.trans (lintegral_tsum_tile_eq hm_all)
    have hlt_top :
        (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
          ENNReal.ofReal (φ (repVec2 x + latticeVec2 n)) ∂μT2) < ∞ := by
      rw [htile_eq]
      have hfin : ∫⁻ z : Vec2, ‖φ z‖ₑ < ∞ := hφ_int.hasFiniteIntegral
      simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nonneg _)] using hfin
    have hint_n (n : Fin 2 → ℤ) :
        Integrable (fun x : Torus2 ↦ φ (repVec2 x + latticeVec2 n)) μT2 := by
      refine ⟨(hφ_meas.comp (measurable_repVec2.add measurable_const)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hle_n : ∫⁻ x : Torus2, ‖φ (repVec2 x + latticeVec2 n)‖ₑ ∂μT2 ≤
          ∑' m : Fin 2 → ℤ, ∫⁻ x : Torus2,
            ENNReal.ofReal (φ (repVec2 x + latticeVec2 m)) ∂μT2 := by
        have heq_n : ∫⁻ x : Torus2, ‖φ (repVec2 x + latticeVec2 n)‖ₑ ∂μT2 =
            ∫⁻ x : Torus2, ENNReal.ofReal (φ (repVec2 x + latticeVec2 n)) ∂μT2 := by
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nonneg _)]
        rw [heq_n]
        exact le_tsum (fun m : Fin 2 → ℤ ↦ ∫⁻ x : Torus2,
          ENNReal.ofReal (φ (repVec2 x + latticeVec2 m)) ∂μT2) n
      exact hle_n.trans_lt hlt_top
    have hne_top :
        (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2, ‖φ (repVec2 x + latticeVec2 n)‖ₑ ∂μT2) ≠ ∞ := by
      have heq_enorm :
          (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2, ‖φ (repVec2 x + latticeVec2 n)‖ₑ ∂μT2) =
          ∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
            ENNReal.ofReal (φ (repVec2 x + latticeVec2 n)) ∂μT2 := by
        refine tsum_congr fun n ↦ lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nonneg _)]
      rw [heq_enorm]
      exact hlt_top.ne
    have hsum_eq :
        (∑' n : Fin 2 → ℤ, ∫ x : Torus2, φ (repVec2 x + latticeVec2 n) ∂μT2) =
        ∫ x : Torus2, periodize2D φ x ∂μT2 := by
      have hp_eq : periodize2D φ = fun x : Torus2 ↦ ∑' n : Fin 2 → ℤ,
          φ (repVec2 x + latticeVec2 n) := funext fun x ↦ periodize2D_apply φ x
      rw [hp_eq]
      exact (integral_tsum (fun n ↦ (hint_n n).aestronglyMeasurable) hne_top).symm
    have hz_eq : ∫ z : Vec2, φ z =
        (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
          ENNReal.ofReal (φ (repVec2 x + latticeVec2 n)) ∂μT2).toReal := by
      rw [htile_eq, ← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun z ↦ hφ_nonneg z) hφ_meas.aestronglyMeasurable]
    have htsum_toReal :
        (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
          ENNReal.ofReal (φ (repVec2 x + latticeVec2 n)) ∂μT2).toReal =
        ∑' n : Fin 2 → ℤ, ∫ x : Torus2, φ (repVec2 x + latticeVec2 n) ∂μT2 := by
      rw [ENNReal.tsum_toReal_eq fun n ↦ ?_]
      · exact tsum_congr fun n ↦ (hterm_int n).symm
      · have hle_n : ∫⁻ x : Torus2,
            ENNReal.ofReal (φ (repVec2 x + latticeVec2 n)) ∂μT2 ≤
            ∑' m : Fin 2 → ℤ, ∫⁻ x : Torus2,
              ENNReal.ofReal (φ (repVec2 x + latticeVec2 m)) ∂μT2 :=
          le_tsum (fun m : Fin 2 → ℤ ↦ ∫⁻ x : Torus2,
            ENNReal.ofReal (φ (repVec2 x + latticeVec2 m)) ∂μT2) n
        exact (hle_n.trans_lt hlt_top).ne
    exact (le_of_eq (hz_eq.trans htsum_toReal)).trans_eq hsum_eq
  linarith

private lemma max_zero_sub_max_neg_zero_real (x : ℝ) :
    max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with hx | hx
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.2 hx)]
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.2 hx)]

/-- Bochner tiling identity on `𝕋²`: `∫ x : Torus2, periodize2D h x ∂μT2 = ∫ z : Vec2, h z`
for every Borel-measurable `Integrable` function `h : Vec2 → ℝ`. -/
theorem integral_periodize2D {h : Vec2 → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h volume) :
    ∫ x : Torus2, periodize2D h x ∂μT2 = ∫ z : Vec2, h z := by
  let hp : Vec2 → ℝ := fun z ↦ max (h z) 0
  let hm : Vec2 → ℝ := fun z ↦ max (-h z) 0
  have hhp_meas : Measurable hp := hh_meas.max measurable_const
  have hhm_meas : Measurable hm := hh_meas.neg.max measurable_const
  have hhp_int : Integrable hp volume := hh_int.pos_part
  have hhm_int : Integrable hm volume := hh_int.neg_part
  have hdecomp : h = fun z ↦ hp z - hm z := by
    ext z; simp only [hp, hm]; exact (max_zero_sub_max_neg_zero_real (h z)).symm
  have hae_fin : ∀ᵐ x ∂μT2,
      ∑' n : Fin 2 → ℤ, ENNReal.ofReal |h (repVec2 x + latticeVec2 n)| < ∞ := by
    refine ae_lt_top (Measurable.tsum fun n ↦
      (hh_meas.comp (measurable_repVec2.add measurable_const)).norm.ennreal_ofReal) ?_
    have hm_abs : Measurable (fun z : Vec2 ↦ ENNReal.ofReal |h z|) :=
      hh_meas.norm.ennreal_ofReal
    rw [lintegral_tsum_tile_eq hm_abs]
    have hfin : ∫⁻ z : Vec2, ‖h z‖ₑ < ∞ := hh_int.hasFiniteIntegral
    simpa only [Real.eNorm_eq_ofReal_abs] using hfin.ne
  have hper_ae : (fun x : Torus2 ↦ periodize2D h x) =ᵐ[μT2]
      fun x ↦ periodize2D hp x - periodize2D hm x := by
    filter_upwards [hae_fin] with x hx
    have hsum_abs : Summable (fun n : Fin 2 → ℤ ↦ |h (repVec2 x + latticeVec2 n)|) := by
      have hs := ENNReal.summable_toReal hx.ne
      refine hs.congr fun n ↦ ?_
      exact ENNReal.toReal_ofReal (abs_nonneg _)
    have hsum_p : Summable (fun n : Fin 2 → ℤ ↦ hp (repVec2 x + latticeVec2 n)) :=
      Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
        (fun n ↦ max_le (le_abs_self _) (abs_nonneg _)) hsum_abs
    have hsum_m : Summable (fun n : Fin 2 → ℤ ↦ hm (repVec2 x + latticeVec2 n)) :=
      Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
        (fun n ↦ max_le (neg_le_abs _) (abs_nonneg _)) hsum_abs
    rw [periodize2D_apply, periodize2D_apply, periodize2D_apply, ← hsum_p.tsum_sub hsum_m]
    refine tsum_congr fun n ↦ ?_
    simp only [hp, hm, max_zero_sub_max_neg_zero_real]
  rw [integral_congr_ae hper_ae,
    integral_sub (integrable_periodize2D hhp_meas hhp_int)
      (integrable_periodize2D hhm_meas hhm_int),
    integral_periodize2D_of_nonneg hhp_meas (fun _ ↦ le_max_right _ _) hhp_int,
    integral_periodize2D_of_nonneg hhm_meas (fun _ ↦ le_max_right _ _) hhm_int,
    ← integral_sub hhp_int hhm_int]
  congr 1; exact hdecomp.symm

private lemma exists_repVec2_sub_eq_add_lattice (x y : Torus2) :
    ∃ c : Fin 2 → ℤ, repVec2 x - repVec2 y = repVec2 (x - y) + latticeVec2 c := by
  have hcoord (i : Fin 2) : ∃ k : ℤ,
      (repVec2 x).ofLp i - (repVec2 y).ofLp i - (repVec2 (x - y)).ofLp i = (k : ℝ) := by
    have hx : (((repVec2 x).ofLp i : ℝ) : UnitAddCircle) = x i := by
      rw [repVec2_apply]; exact AddCircle.coe_equivIoc
    have hy : (((repVec2 y).ofLp i : ℝ) : UnitAddCircle) = y i := by
      rw [repVec2_apply]; exact AddCircle.coe_equivIoc
    have hxy : (((repVec2 (x - y)).ofLp i : ℝ) : UnitAddCircle) = (x - y) i := by
      rw [repVec2_apply]; exact AddCircle.coe_equivIoc
    have hzero : (((repVec2 x).ofLp i - (repVec2 y).ofLp i -
        (repVec2 (x - y)).ofLp i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, hx, hy, hxy, Pi.sub_apply]
      abel
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hzero
    obtain ⟨k, hk⟩ := hzero
    refine ⟨k, ?_⟩
    simpa only [zsmul_eq_mul, mul_one] using hk.symm
  refine ⟨fun i ↦ Classical.choose (hcoord i), ?_⟩
  ext i
  have hk := Classical.choose_spec (hcoord i)
  simp only [PiLp.sub_apply, PiLp.add_apply, latticeVec2_apply]
  linarith

private lemma exists_vec2_eq_repVec2_add_lattice (w : Vec2) :
    ∃ (y : Torus2) (m : Fin 2 → ℤ), w = repVec2 y + latticeVec2 m := by
  let y : Torus2 := fun i ↦ (w.ofLp i : UnitAddCircle)
  have hcoord (i : Fin 2) : ∃ k : ℤ,
      w.ofLp i - (repVec2 y).ofLp i = (k : ℝ) := by
    have hy : (((repVec2 y).ofLp i : ℝ) : UnitAddCircle) = y i := by
      rw [repVec2_apply]; exact AddCircle.coe_equivIoc
    have hzero : ((w.ofLp i - (repVec2 y).ofLp i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hy]
      exact sub_self (y i)
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hzero
    obtain ⟨k, hk⟩ := hzero
    refine ⟨k, ?_⟩
    simpa only [zsmul_eq_mul, mul_one] using hk.symm
  refine ⟨y, fun i ↦ Classical.choose (hcoord i), ?_⟩
  ext i
  have hk := Classical.choose_spec (hcoord i)
  simp only [PiLp.add_apply, latticeVec2_apply]
  linarith

private lemma periodize2D_sub (g : Vec2 → ℝ) (x y : Torus2) :
    periodize2D g (x - y) = ∑' n : Fin 2 → ℤ, g (repVec2 x - repVec2 y + latticeVec2 n) := by
  obtain ⟨c, hc⟩ := exists_repVec2_sub_eq_add_lattice x y
  rw [periodize2D_apply]
  refine (tsum_congr fun n ↦ ?_).trans ((Equiv.subRight c).tsum_eq
    (fun m ↦ g (repVec2 x - repVec2 y + latticeVec2 m)))
  congr 1; ext i
  simp only [Equiv.subRight_apply, hc, PiLp.add_apply, latticeVec2_apply,
    Pi.sub_apply, Int.cast_sub]
  ring

private lemma measurePreserving_sub_left_μT2 (x : Torus2) :
    MeasurePreserving (fun y : Torus2 ↦ x - y) μT2 μT2 := by
  have hcoord (i : Fin 2) :
      MeasurePreserving (fun yi : UnitAddCircle ↦ x i - yi)
        AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    have h := (measurePreserving_add_left AddCircle.haarAddCircle (x i)).comp
      (Measure.measurePreserving_neg AddCircle.haarAddCircle)
    simpa only [Function.comp_def, ← sub_eq_add_neg] using h
  refine ⟨by fun_prop, ?_⟩
  rw [μT2_eq_pi]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin 2 ↦ AddCircle.haarAddCircle)
    (fun i ↦ (hcoord i).measurable.aemeasurable)
  simp only [(hcoord _).map_eq] at hpi
  simpa only [Pi.sub_def] using hpi

private lemma integral_count_vec2 {f : (Fin 2 → ℤ) → ℝ} (hf : Integrable f Measure.count) :
    ∫ x : Fin 2 → ℤ, f x ∂Measure.count = ∑' x : Fin 2 → ℤ, f x := by
  simpa using integral_countable hf

private lemma integrable_count_prod_aux {ψ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ}
    (hψ : ∑' m : Fin 2 → ℤ, ∑' n : Fin 2 → ℤ, ENNReal.ofReal |ψ m n| < ∞) :
    Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦ |ψ p.1 p.2|) ∧
    (∀ m : Fin 2 → ℤ, Integrable (fun n : Fin 2 → ℤ ↦ ψ m n) Measure.count) ∧
    Integrable (fun m : Fin 2 → ℤ ↦ ∫ n : Fin 2 → ℤ, ψ m n ∂Measure.count) Measure.count := by
  have hy_prod : ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), ENNReal.ofReal |ψ p.1 p.2| < ∞ := by
    rwa [tsum_prod']
  have habs_sum : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦ |ψ p.1 p.2|) :=
    (ENNReal.summable_toReal hy_prod.ne).congr fun p ↦ ENNReal.toReal_ofReal (abs_nonneg _)
  have hm_abs (m : Fin 2 → ℤ) : Summable (fun n : Fin 2 → ℤ ↦ |ψ m n|) :=
    habs_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
  have hm_int (m : Fin 2 → ℤ) : Integrable (fun n : Fin 2 → ℤ ↦ ψ m n) Measure.count := by
    rw [integrable_count_iff]
    simpa only [Real.norm_eq_abs] using hm_abs m
  refine ⟨habs_sum, hm_int, ?_⟩
  rw [integrable_count_iff]
  have hdom_m : Summable (fun m : Fin 2 → ℤ ↦ ∑' n : Fin 2 → ℤ, |ψ m n|) := by
    refine (ENNReal.summable_toReal hψ.ne).congr fun m ↦ ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (hm_abs m),
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ abs_nonneg _)]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom_m
  rw [integral_count_vec2 (hm_int m), Real.norm_eq_abs]
  have hns : Summable (fun n : Fin 2 → ℤ ↦ ‖ψ m n‖) := by
    simpa only [Real.norm_eq_abs] using hm_abs m
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns

/-- Periodization commutes with spatial convolution on `ℝ²` and `𝕋²` when the left factor
has uniformly bounded summable periodized absolute series. -/
theorem convolution_periodize2D_of_bound {f g : Vec2 → ℝ} (hf_meas : Measurable f)
    (hg_meas : Measurable g) (hg_int : Integrable g volume)
    (hf_sum : ∀ y : Torus2, Summable (fun m : Fin 2 → ℤ ↦ |f (repVec2 y + latticeVec2 m)|))
    {M : ℝ}
    (hf_bnd : ∀ y : Torus2, ∑' m : Fin 2 → ℤ, |f (repVec2 y + latticeVec2 m)| ≤ M)
    (x : Torus2) :
    (periodize2D f ⋆[lsmul ℝ ℝ, μT2] periodize2D g) x =
      periodize2D (f ⋆[lsmul ℝ ℝ, volume] g) x := by
  rw [convolution_lsmul, periodize2D_apply]
  simp only [smul_eq_mul]
  let ν := (μT2.prod (Measure.count : Measure (Fin 2 → ℤ))).prod
    (Measure.count : Measure (Fin 2 → ℤ))
  let Φ : (Torus2 × (Fin 2 → ℤ)) × (Fin 2 → ℤ) → ℝ := fun q ↦
    f (repVec2 q.1.1 + latticeVec2 q.1.2) * g (repVec2 x - repVec2 q.1.1 + latticeVec2 q.2)
  have hΦ_meas : Measurable Φ := by
    have hlat : Measurable latticeVec2 := measurable_of_countable latticeVec2
    have h1 : Measurable (fun q : (Torus2 × (Fin 2 → ℤ)) × (Fin 2 → ℤ) ↦
        repVec2 q.1.1 + latticeVec2 q.1.2) :=
      (measurable_repVec2.comp (measurable_fst.comp measurable_fst)).add
        (hlat.comp (measurable_snd.comp measurable_fst))
    have h2 : Measurable (fun q : (Torus2 × (Fin 2 → ℤ)) × (Fin 2 → ℤ) ↦
        repVec2 x - repVec2 q.1.1 + latticeVec2 q.2) :=
      (measurable_const.sub (measurable_repVec2.comp (measurable_fst.comp measurable_fst))).add
        (hlat.comp measurable_snd)
    exact (hf_meas.comp h1).mul (hg_meas.comp h2)
  have hsub_mp : MeasurePreserving (fun y : Torus2 ↦ x - y) μT2 μT2 :=
    measurePreserving_sub_left_μT2 x
  have hΦ_lintegral_lt : ∫⁻ q, ‖Φ q‖ₑ ∂ν < ∞ := by
    rw [lintegral_prod _ hΦ_meas.eNorm.aemeasurable,
      lintegral_prod _ (hΦ_meas.eNorm.lintegral_prod_right').aemeasurable]
    have hinner (y : Torus2) :
        (∫⁻ m : Fin 2 → ℤ, ∫⁻ n : Fin 2 → ℤ,
          ‖Φ ((y, m), n)‖ₑ ∂Measure.count ∂Measure.count) ≤
        ENNReal.ofReal M *
          ∑' n : Fin 2 → ℤ, ENNReal.ofReal |g (repVec2 (x - y) + latticeVec2 n)| := by
      simp only [lintegral_count, Φ, Real.eNorm_eq_ofReal_abs, abs_mul,
        ENNReal.ofReal_mul (abs_nonneg _)]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
      refine mul_le_mul' ?_ ?_
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (hf_sum y)]
        exact ENNReal.ofReal_le_ofReal (hf_bnd y)
      · obtain ⟨c, hc⟩ := exists_repVec2_sub_eq_add_lattice x y
        have h1 :
            (∑' n : Fin 2 → ℤ, ENNReal.ofReal |g (repVec2 (x - y) + latticeVec2 n)|) =
            ∑' n : Fin 2 → ℤ, ENNReal.ofReal |g (repVec2 x - repVec2 y + latticeVec2 (n - c))| := by
          refine tsum_congr fun n ↦ ?_
          congr 3; ext i
          simp only [hc, PiLp.add_apply, latticeVec2_apply, Pi.sub_apply, Int.cast_sub]
          ring
        have h2 := (Equiv.subRight c).tsum_eq
          (fun m : Fin 2 → ℤ ↦ ENNReal.ofReal |g (repVec2 x - repVec2 y + latticeVec2 m)|)
        exact le_of_eq (h1.trans h2).symm
    refine (lintegral_mono hinner).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hshift :
        (∫⁻ y : Torus2, ∑' n : Fin 2 → ℤ,
          ENNReal.ofReal |g (repVec2 (x - y) + latticeVec2 n)| ∂μT2) =
        ∫⁻ z : Vec2, ENNReal.ofReal |g z| := by
      have hsub := hsub_mp.lintegral_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding
        (fun z : Torus2 ↦ ∑' n : Fin 2 → ℤ, ENNReal.ofReal |g (repVec2 z + latticeVec2 n)|)
      change (∫⁻ y : Torus2, ∑' n : Fin 2 → ℤ,
        ENNReal.ofReal |g (repVec2 (x - y) + latticeVec2 n)| ∂μT2) =
        ∫⁻ z : Torus2, ∑' n : Fin 2 → ℤ, ENNReal.ofReal |g (repVec2 z + latticeVec2 n)| ∂μT2 at hsub
      simpa only [Real.norm_eq_abs] using
        hsub.trans (lintegral_tsum_tile_eq (hg_meas.norm.ennreal_ofReal))
    rw [hshift]
    have hfin_g : ∫⁻ z : Vec2, ‖g z‖ₑ < ∞ := hg_int.hasFiniteIntegral
    simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_g
  have hΦ_int : Integrable Φ ν := ⟨hΦ_meas.aestronglyMeasurable, hΦ_lintegral_lt⟩
  have hΦ_lt_y :
      (∫⁻ y : Torus2, ∑' m : Fin 2 → ℤ, ∑' n : Fin 2 → ℤ,
        ENNReal.ofReal |Φ ((y, m), n)| ∂μT2) < ∞ := by
    have h := hΦ_lintegral_lt
    rw [lintegral_prod _ hΦ_meas.eNorm.aemeasurable,
      lintegral_prod _ (hΦ_meas.eNorm.lintegral_prod_right').aemeasurable] at h
    simpa only [lintegral_count, Real.eNorm_eq_ofReal_abs] using h
  have hae_lt : ∀ᵐ y ∂μT2,
      ∑' m : Fin 2 → ℤ, ∑' n : Fin 2 → ℤ, ENNReal.ofReal |Φ ((y, m), n)| < ∞ := by
    refine ae_lt_top (Measurable.tsum fun m ↦ Measurable.tsum fun n ↦ ?_) hΦ_lt_y.ne
    exact (hΦ_meas.comp ((measurable_id.prodMk measurable_const).prodMk
      measurable_const)).norm.ennreal_ofReal
  have hae_slice (y : Torus2)
      (hy : ∑' m : Fin 2 → ℤ, ∑' n : Fin 2 → ℤ, ENNReal.ofReal |Φ ((y, m), n)| < ∞) :=
    integrable_count_prod_aux (ψ := fun m n ↦ Φ ((y, m), n)) hy
  have hlhs : ∫ q, Φ q ∂ν =
      ∫ y : Torus2, periodize2D f y * periodize2D g (x - y) ∂μT2 := by
    rw [integral_prod _ hΦ_int, integral_prod _ hΦ_int.integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [hae_lt] with y hy
    obtain ⟨_, hm_int, houter_int⟩ := hae_slice y hy
    rw [integral_count_vec2 houter_int]
    simp_rw [integral_count_vec2 (hm_int _)]
    dsimp only [Φ]
    have hsum_m : Summable (fun m : Fin 2 → ℤ ↦ f (repVec2 y + latticeVec2 m)) :=
      (hf_sum y).of_abs
    by_cases hs_g : Summable (fun n : Fin 2 → ℤ ↦ g (repVec2 x - repVec2 y + latticeVec2 n))
    · simp_rw [tsum_mul_left]
      rw [tsum_mul_right, periodize2D_apply, periodize2D_sub]
    · rw [periodize2D_sub, tsum_eq_zero_of_not_summable hs_g, mul_zero]
      have hzero_term (m : Fin 2 → ℤ) :
          (∑' n : Fin 2 → ℤ, f (repVec2 y + latticeVec2 m) *
            g (repVec2 x - repVec2 y + latticeVec2 n)) = 0 := by
        by_cases hfm : f (repVec2 y + latticeVec2 m) = 0
        · simp [hfm]
        · have hns_mg : ¬Summable (fun n : Fin 2 → ℤ ↦
              f (repVec2 y + latticeVec2 m) * g (repVec2 x - repVec2 y + latticeVec2 n)) := by
            intro hs_mg
            have h := hs_mg.mul_left (f (repVec2 y + latticeVec2 m))⁻¹
            refine hs_g (h.congr fun n ↦ ?_)
            simp [inv_mul_cancel_left₀ hfm]
          exact tsum_eq_zero_of_not_summable hns_mg
      simp [hzero_term]
  have hf_pt_bnd (w : Vec2) : |f w| ≤ M := by
    obtain ⟨y, m, rfl⟩ := exists_vec2_eq_repVec2_add_lattice w
    exact ((hf_sum y).le_tsum m fun _ _ ↦ abs_nonneg _).trans (hf_bnd y)
  have hrhs : ∫ q, Φ q ∂ν =
      ∑' k : Fin 2 → ℤ, ∫ w : Vec2, f w * g ((repVec2 x + latticeVec2 k) - w) := by
    rw [integral_prod _ hΦ_int, integral_prod _ hΦ_int.integral_prod_left]
    let e : (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
      { toFun := fun p ↦ (p.1, p.2 - p.1)
        invFun := fun p ↦ (p.1, p.1 + p.2)
        left_inv := fun ⟨m, k⟩ ↦ by ext <;> simp
        right_inv := fun ⟨m, n⟩ ↦ by ext <;> simp }
    have hcongr_y :
        (fun y : Torus2 ↦ ∫ m : Fin 2 → ℤ, ∫ n : Fin 2 → ℤ, Φ ((y, m), n)
          ∂Measure.count ∂Measure.count) =ᵐ[μT2]
        fun y ↦ ∑' k : Fin 2 → ℤ,
          periodize2D (fun w : Vec2 ↦ f w * g ((repVec2 x + latticeVec2 k) - w)) y := by
      filter_upwards [hae_lt] with y hy
      obtain ⟨habs_sum, hm_int, houter_int⟩ := hae_slice y hy
      have hy_sum : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦ Φ ((y, p.1), p.2)) :=
        habs_sum.of_abs
      rw [integral_count_vec2 houter_int]
      simp_rw [integral_count_vec2 (hm_int _)]
      rw [← hy_sum.tsum_prod]
      have he_sum : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦ Φ ((y, (e p).1), (e p).2)) :=
        e.summable_iff.2 hy_sum
      rw [← e.tsum_eq (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦ Φ ((y, p.1), p.2)),
        he_sum.tsum_prod,
        ← he_sum.tsum_comm (f := fun m k ↦ Φ ((y, (e (m, k)).1), (e (m, k)).2))]
      refine tsum_congr fun k ↦ ?_
      rw [periodize2D_apply]
      refine tsum_congr fun m ↦ ?_
      simp only [e, Equiv.coe_fn_mk, Φ]
      congr 2; ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, latticeVec2_apply, Pi.sub_apply, Int.cast_sub]
      ring
    rw [integral_congr_ae hcongr_y]
    have hint_k (k : Fin 2 → ℤ) :
        Integrable (fun w : Vec2 ↦ f w * g ((repVec2 x + latticeVec2 k) - w)) volume :=
      (hg_int.comp_sub_left (repVec2 x + latticeVec2 k)).bdd_mul
        hf_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ hf_pt_bnd w)
    have hmeas_k (k : Fin 2 → ℤ) :
        Measurable (fun w : Vec2 ↦ f w * g ((repVec2 x + latticeVec2 k) - w)) :=
      hf_meas.mul (hg_meas.comp (measurable_const.sub measurable_id))
    have hne_top_k :
        (∑' k : Fin 2 → ℤ, ∫⁻ y : Torus2,
          ‖periodize2D (fun w : Vec2 ↦ f w * g ((repVec2 x + latticeVec2 k) - w)) y‖ₑ ∂μT2) ≠
        ∞ := by
      have hterm_le (k : Fin 2 → ℤ) :
          (∫⁻ y : Torus2,
            ‖periodize2D (fun w : Vec2 ↦ f w * g ((repVec2 x + latticeVec2 k) - w)) y‖ₑ ∂μT2) ≤
          ∫⁻ y : Torus2, ∑' m : Fin 2 → ℤ, ‖Φ ((y, m), k - m)‖ₑ ∂μT2 := by
        refine lintegral_mono fun y ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, periodize2D_apply]
        have hstep (m : Fin 2 → ℤ) :
            ENNReal.ofReal |f (repVec2 y + latticeVec2 m) *
              g ((repVec2 x + latticeVec2 k) - (repVec2 y + latticeVec2 m))| =
            ‖Φ ((y, m), k - m)‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs]
          congr 2; simp only [Φ]; congr 2; ext i
          simp only [PiLp.sub_apply, PiLp.add_apply, latticeVec2_apply, Pi.sub_apply, Int.cast_sub]
          ring
        simp_rw [← hstep]
        by_cases hs_m : Summable (fun m : Fin 2 → ℤ ↦
            |f (repVec2 y + latticeVec2 m) *
              g ((repVec2 x + latticeVec2 k) - (repVec2 y + latticeVec2 m))|)
        · have hs_norm : Summable (fun m : Fin 2 → ℤ ↦
              ‖f (repVec2 y + latticeVec2 m) *
                g ((repVec2 x + latticeVec2 k) - (repVec2 y + latticeVec2 m))‖) := by
            simpa only [Real.norm_eq_abs] using hs_m
          have hts : |∑' m, f (repVec2 y + latticeVec2 m) *
                g ((repVec2 x + latticeVec2 k) - (repVec2 y + latticeVec2 m))| ≤
              ∑' m, |f (repVec2 y + latticeVec2 m) *
                g ((repVec2 x + latticeVec2 k) - (repVec2 y + latticeVec2 m))| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
          exact (ENNReal.ofReal_le_ofReal hts).trans
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs_m).le
        · have hns : ¬Summable (fun m : Fin 2 → ℤ ↦
              f (repVec2 y + latticeVec2 m) *
                g ((repVec2 x + latticeVec2 k) - (repVec2 y + latticeVec2 m))) :=
            fun h ↦ hs_m h.abs
          rw [tsum_eq_zero_of_not_summable hns, abs_zero, ENNReal.ofReal_zero]
          exact zero_le
      have htot_eq :
          (∑' k : Fin 2 → ℤ, ∫⁻ y : Torus2, ∑' m : Fin 2 → ℤ, ‖Φ ((y, m), k - m)‖ₑ ∂μT2) =
          ∫⁻ q, ‖Φ q‖ₑ ∂ν := by
        rw [lintegral_prod _ hΦ_meas.eNorm.aemeasurable,
          lintegral_prod _ (hΦ_meas.eNorm.lintegral_prod_right').aemeasurable]
        simp only [lintegral_count]
        have hlt_swap := lintegral_tsum (μ := μT2)
          (f := fun (k : Fin 2 → ℤ) (y : Torus2) ↦ ∑' m : Fin 2 → ℤ, ‖Φ ((y, m), k - m)‖ₑ)
          fun k ↦ (Measurable.tsum fun m ↦
            (hΦ_meas.comp ((measurable_id.prodMk measurable_const).prodMk
              measurable_const)).eNorm).aemeasurable
        rw [← hlt_swap]
        refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        let e' := (Equiv.prodComm _ _).trans e
        calc ∑' i : Fin 2 → ℤ, ∑' m : Fin 2 → ℤ, ‖Φ ((y, m), i - m)‖ₑ
            = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), ‖Φ ((y, (e' p).1), (e' p).2)‖ₑ :=
                (tsum_prod' (f := fun p ↦ ‖Φ ((y, (e' p).1), (e' p).2)‖ₑ)).symm
          _ = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), ‖Φ ((y, p.1), p.2)‖ₑ :=
                e'.tsum_eq (fun p ↦ ‖Φ ((y, p.1), p.2)‖ₑ)
          _ = ∑' m : Fin 2 → ℤ, ∑' n : Fin 2 → ℤ, ‖Φ ((y, m), n)‖ₑ :=
                tsum_prod' (f := fun p ↦ ‖Φ ((y, p.1), p.2)‖ₑ)
      have hlt := (tsum_le_tsum hterm_le).trans_lt (htot_eq.trans_lt hΦ_lintegral_lt)
      exact hlt.ne
    rw [integral_tsum (fun k ↦ (integrable_periodize2D (hmeas_k k) (hint_k k)).aestronglyMeasurable)
      hne_top_k]
    exact tsum_congr fun k ↦ integral_periodize2D (hmeas_k k) (hint_k k)
  exact hlhs.symm.trans hrhs

/-- Uniform `ℤ²`-summability and upper bound for the periodized 2D heat kernel at time `r > 0`. -/
theorem exists_periodicHeatKernel_bound {r : ℝ} (hr : 0 < r) :
    (∀ y : Torus2, Summable (fun m : Fin 2 → ℤ ↦
      |TauCeti.heatKernel r (repVec2 y + latticeVec2 m)|)) ∧
    ∃ M > 0, ∀ y : Torus2,
      ∑' m : Fin 2 → ℤ, |TauCeti.heatKernel r (repVec2 y + latticeVec2 m)| ≤ M := by
  have hpt (z : Vec2) :
      |TauCeti.heatKernel r z| ≤
        (8 * max ((4 * π * r)⁻¹ * r ^ (3 / 2 : ℝ))
          (32 * (4 * π * r)⁻¹ * r ^ (3 / 2 : ℝ))) * (‖z‖ + Real.sqrt r) ^ (-3 : ℝ) := by
    rw [abs_of_pos (TauCeti.heatKernel_pos hr z)]
    set A : ℝ := (4 * π * r)⁻¹
    have hA : 0 < A := by positivity
    rcases le_total ‖z‖ (Real.sqrt r) with hz | hz
    · have h1 : TauCeti.heatKernel r z ≤ A := by
        have h := TauCeti.heatKernel_le (E := Vec2) hr z
        simpa [A, Real.rpow_neg_one] using h
      have h2sq : (2 * Real.sqrt r) ^ (-3 : ℝ) = (8 : ℝ)⁻¹ * r ^ (-3 / 2 : ℝ) := by
        rw [Real.mul_rpow zero_le_two (Real.sqrt_nonneg r), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hr.le, show (1 / 2 : ℝ) * (-3) = -3 / 2 by norm_num,
          Real.rpow_neg zero_le_two]
        norm_num
      have hr_id : r ^ (3 / 2 : ℝ) * r ^ (-3 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hr, show (3 / 2 : ℝ) + -3 / 2 = 0 by norm_num, Real.rpow_zero]
      calc TauCeti.heatKernel r z ≤ A := h1
        _ = A * (r ^ (3 / 2 : ℝ) * r ^ (-3 / 2 : ℝ)) := by rw [hr_id, mul_one]
        _ = 8 * (A * r ^ (3 / 2 : ℝ)) * ((8 : ℝ)⁻¹ * r ^ (-3 / 2 : ℝ)) := by ring
        _ = 8 * (A * r ^ (3 / 2 : ℝ)) * (2 * Real.sqrt r) ^ (-3 : ℝ) := by rw [h2sq]
        _ ≤ 8 * max (A * r ^ (3 / 2 : ℝ)) (32 * A * r ^ (3 / 2 : ℝ)) *
              (2 * Real.sqrt r) ^ (-3 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
              (by positivity)
        _ ≤ 8 * max (A * r ^ (3 / 2 : ℝ)) (32 * A * r ^ (3 / 2 : ℝ)) *
              (‖z‖ + Real.sqrt r) ^ (-3 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
              (by positivity)
    · have hzpos : 0 < ‖z‖ := (Real.sqrt_pos.mpr hr).trans_le hz
      have h2z : (2 * ‖z‖) ^ (-3 : ℝ) = (8 : ℝ)⁻¹ * ‖z‖ ^ (-3 : ℝ) := by
        rw [Real.mul_rpow zero_le_two hzpos.le, Real.rpow_neg zero_le_two]; norm_num
      set u : ℝ := ‖z‖ ^ 2 / (4 * r); have hu : 0 < u := by positivity
      have hexp_le : Real.exp (-u) ≤ 2 * u ^ (-2 : ℝ) := by
        have hpoly : u ^ 2 / 2 ≤ Real.exp u := by
          have h := Real.sum_le_exp_of_nonneg hu.le 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
        rw [Real.exp_neg, Real.rpow_neg hu.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, inv_le_iff_one_le_mul₀' (Real.exp_pos u)]
        have hdiv : 1 ≤ Real.exp u / (u ^ 2 / 2) := (one_le_div (by positivity)).mpr hpoly
        have heq : Real.exp u / (u ^ 2 / 2) = Real.exp u * (2 * (u ^ 2)⁻¹) := by
          field_simp [hu.ne']
        linarith
      have hu2 : u ^ (-2 : ℝ) = 16 * r ^ (2 : ℝ) * ‖z‖ ^ (-4 : ℝ) := by
        simp only [u]
        rw [Real.div_rpow (sq_nonneg ‖z‖) (by positivity),
          Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4) hr.le,
          ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hzpos.le,
          show ((2 : ℕ) : ℝ) * (-2 : ℝ) = -4 by norm_num,
          show (4 : ℝ) ^ (-2 : ℝ) = (16 : ℝ)⁻¹ by rw [Real.rpow_neg (by positivity)]; norm_num,
          Real.rpow_neg hr.le]
        field_simp [(Real.rpow_pos_of_pos hr (2 : ℝ)).ne']
      have hsqr_le : r ^ (1 / 2 : ℝ) ≤ ‖z‖ := by
        simpa only [Real.sqrt_eq_rpow] using hz
      have hr_split : r ^ (2 : ℝ) = r ^ (3 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hr]; norm_num
      have hz_comb : ‖z‖ * ‖z‖ ^ (-4 : ℝ) = ‖z‖ ^ (-3 : ℝ) := by
        calc ‖z‖ * ‖z‖ ^ (-4 : ℝ) = ‖z‖ ^ (1 : ℝ) * ‖z‖ ^ (-4 : ℝ) := by rw [Real.rpow_one]
          _ = ‖z‖ ^ (-3 : ℝ) := by rw [← Real.rpow_add hzpos]; norm_num
      have hhk : TauCeti.heatKernel r z = A * Real.exp (-u) := by
        rw [TauCeti.heatKernel_apply]
        simp only [A, u, finrank_euclideanSpace, Fintype.card_fin]
        norm_num [Real.rpow_neg_one, neg_div]
      calc TauCeti.heatKernel r z = A * Real.exp (-u) := hhk
        _ ≤ A * (2 * u ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hA.le
        _ = 32 * A * r ^ (3 / 2 : ℝ) * (r ^ (1 / 2 : ℝ) * ‖z‖ ^ (-4 : ℝ)) := by
            rw [hu2, hr_split]; ring
        _ ≤ 32 * A * r ^ (3 / 2 : ℝ) * (‖z‖ * ‖z‖ ^ (-4 : ℝ)) := by gcongr
        _ = 32 * A * r ^ (3 / 2 : ℝ) * ‖z‖ ^ (-3 : ℝ) := by rw [hz_comb]
        _ = 8 * (32 * A * r ^ (3 / 2 : ℝ)) * (2 * ‖z‖) ^ (-3 : ℝ) := by rw [h2z]; ring
        _ ≤ 8 * max (A * r ^ (3 / 2 : ℝ)) (32 * A * r ^ (3 / 2 : ℝ)) *
              (2 * ‖z‖) ^ (-3 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
              (by positivity)
        _ ≤ 8 * max (A * r ^ (3 / 2 : ℝ)) (32 * A * r ^ (3 / 2 : ℝ)) *
              (‖z‖ + Real.sqrt r) ^ (-3 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
              (by positivity)
  set C_pt := 8 * max ((4 * π * r)⁻¹ * r ^ (3 / 2 : ℝ))
    (32 * (4 * π * r)⁻¹ * r ^ (3 / 2 : ℝ))
  have hC_pt : 0 < C_pt := by positivity
  set M := C_pt * (r ^ (-3 / 2 : ℝ) + latticeCubicTailBound)
  have := latticeCubicTailBound_pos
  have hM : 0 < M := by positivity
  refine ⟨fun y ↦ ?_, M, hM, fun y ↦ ?_⟩
  · let g : (Fin 2 → ℤ) → ℝ := fun n ↦
      if n = 0 then C_pt * r ^ (-3 / 2 : ℝ)
      else C_pt * ‖repVec2 y + latticeVec2 n‖ ^ (-3 : ℝ)
    have h0 : Summable (fun n : Fin 2 → ℤ ↦ if n = 0 then C_pt * r ^ (-3 / 2 : ℝ) else 0) :=
      (hasSum_ite_eq (0 : Fin 2 → ℤ) (C_pt * r ^ (-3 / 2 : ℝ))).summable
    have h1 : Summable (fun n : Fin 2 → ℤ ↦
        if n = 0 then (0 : ℝ) else C_pt * ‖repVec2 y + latticeVec2 n‖ ^ (-3 : ℝ)) := by
      simpa only [mul_ite, mul_zero] using
        (summable_norm_repVec2_add_latticeVec2_rpow_neg_three y).mul_left C_pt
    have hg : Summable g := (h0.add h1).congr fun n ↦ by by_cases hn : n = 0 <;> simp [g, hn]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hg
    refine (hpt (repVec2 y + latticeVec2 n)).trans ?_
    by_cases hn : n = 0
    · subst hn; simp only [g, ↓reduceIte, latticeVec2_zero, add_zero]
      have hsqr : (Real.sqrt r) ^ (-3 : ℝ) = r ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]; norm_num
      rw [← hsqr]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hr)
          (le_add_of_nonneg_left (norm_nonneg _)) (by norm_num)) hC_pt.le
    · simp only [g, hn, ↓reduceIte]
      have hpos : 0 < ‖repVec2 y + latticeVec2 n‖ := by
        have hhalf := half_max_abs_le_norm_repVec2_add_latticeVec2 y n
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
        have h1 : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
        have hmax : (1 : ℝ) ≤ max |(n 0 : ℝ)| |(n 1 : ℝ)| := by
          fin_cases i
          · exact h1.trans (le_max_left _ _)
          · exact h1.trans (le_max_right _ _)
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hpos
          (le_add_of_nonneg_right (Real.sqrt_nonneg r)) (by norm_num)) hC_pt.le
  · let g : (Fin 2 → ℤ) → ℝ := fun n ↦
      if n = 0 then C_pt * r ^ (-3 / 2 : ℝ)
      else C_pt * ‖repVec2 y + latticeVec2 n‖ ^ (-3 : ℝ)
    have h0 : Summable (fun n : Fin 2 → ℤ ↦ if n = 0 then C_pt * r ^ (-3 / 2 : ℝ) else 0) :=
      (hasSum_ite_eq (0 : Fin 2 → ℤ) (C_pt * r ^ (-3 / 2 : ℝ))).summable
    have h1 : Summable (fun n : Fin 2 → ℤ ↦
        if n = 0 then (0 : ℝ) else C_pt * ‖repVec2 y + latticeVec2 n‖ ^ (-3 : ℝ)) := by
      simpa only [mul_ite, mul_zero] using
        (summable_norm_repVec2_add_latticeVec2_rpow_neg_three y).mul_left C_pt
    have hg : Summable g := (h0.add h1).congr fun n ↦ by by_cases hn : n = 0 <;> simp [g, hn]
    have hle_g (n : Fin 2 → ℤ) : |TauCeti.heatKernel r (repVec2 y + latticeVec2 n)| ≤ g n := by
      refine (hpt (repVec2 y + latticeVec2 n)).trans ?_
      by_cases hn : n = 0
      · subst hn; simp only [g, ↓reduceIte, latticeVec2_zero, add_zero]
        have hsqr : (Real.sqrt r) ^ (-3 : ℝ) = r ^ (-3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]; norm_num
        rw [← hsqr]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hr)
            (le_add_of_nonneg_left (norm_nonneg _)) (by norm_num)) hC_pt.le
      · simp only [g, hn, ↓reduceIte]
        have hpos : 0 < ‖repVec2 y + latticeVec2 n‖ := by
          have hhalf := half_max_abs_le_norm_repVec2_add_latticeVec2 y n
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
          have h1 : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
          have hmax : (1 : ℝ) ≤ max |(n 0 : ℝ)| |(n 1 : ℝ)| := by
            fin_cases i
            · exact h1.trans (le_max_left _ _)
            · exact h1.trans (le_max_right _ _)
          linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hpos
            (le_add_of_nonneg_right (Real.sqrt_nonneg r)) (by norm_num)) hC_pt.le
    have habs_s : Summable (fun n : Fin 2 → ℤ ↦
        |TauCeti.heatKernel r (repVec2 y + latticeVec2 n)|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle_g hg
    refine (Summable.tsum_le_tsum hle_g habs_s hg).trans ?_
    have heq : g = fun n : Fin 2 → ℤ ↦
        (if n = 0 then C_pt * r ^ (-3 / 2 : ℝ) else 0) +
          (if n = 0 then (0 : ℝ) else C_pt * ‖repVec2 y + latticeVec2 n‖ ^ (-3 : ℝ)) := by
      ext n; by_cases hn : n = 0 <;> simp [g, hn]
    rw [heq, Summable.tsum_add h0 h1,
      tsum_ite_eq (0 : Fin 2 → ℤ) (fun _ ↦ C_pt * r ^ (-3 / 2 : ℝ))]
    have hmul : (fun n : Fin 2 → ℤ ↦
        if n = 0 then (0 : ℝ) else C_pt * ‖repVec2 y + latticeVec2 n‖ ^ (-3 : ℝ)) =
        fun n : Fin 2 → ℤ ↦
          C_pt * (if n = 0 then (0 : ℝ) else ‖repVec2 y + latticeVec2 n‖ ^ (-3 : ℝ)) := by
      ext n; split_ifs <;> ring
    rw [hmul, tsum_mul_left]
    have htail := tsum_norm_repVec2_add_latticeVec2_rpow_neg_three_le y
    dsimp only [M]
    nlinarith

/-! ### Section 2: `L²(𝕋²)` convolution operator and periodic heat semigroup on `L²(𝕋²; ℝ²)` -/

private lemma integrable_smul_translateLpT2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Torus2 → ℝ} (hk : Integrable k μT2) (f : Lp F 2 μT2) :
    Integrable (fun y : Torus2 ↦ k y • μT2.translateLp 2 (-y) f) μT2 :=
  hk.smul_of_top_left <| memLp_top_of_bound
    ((Measure.continuous_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f).comp
      continuous_neg).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun _ ↦ (LinearIsometryEquiv.norm_map _ f).le)

/-- Convolution with a real kernel `k` on `𝕋²` as a bounded linear operator on `L²(𝕋²; F)`
(`0` when `k` is not integrable). -/
@[nolint defsWithUnderscore]
def convT2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : Torus2 → ℝ) :
    Lp F 2 μT2 →L[ℝ] Lp F 2 μT2 := by
  classical
  exact if hk : Integrable k μT2 then
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ y : Torus2, k y • μT2.translateLp 2 (-y) f ∂μT2
        map_add' := fun f g ↦ by
          simp only [map_add, smul_add]
          exact integral_add (integrable_smul_translateLpT2 hk f)
            (integrable_smul_translateLpT2 hk g)
        map_smul' := fun c f ↦ by
          simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply] }
      (∫ y : Torus2, ‖k y‖ ∂μT2) fun f ↦ by
        refine (norm_integral_le_of_norm_le (hk.norm.mul_const ‖f‖)
          (ae_of_all _ fun y ↦ ?_)).trans (integral_mul_const _ _).le
        rw [norm_smul, LinearIsometryEquiv.norm_map]
  else 0

/-- Bochner integral formula for `convT2` when `k` is integrable on `𝕋²`. -/
theorem convT2_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Torus2 → ℝ} (hk : Integrable k μT2) (f : Lp F 2 μT2) :
    convT2 k f = ∫ y : Torus2, k y • μT2.translateLp 2 (-y) f ∂μT2 := by
  classical
  simp only [convT2, hk, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- `convT2` vanishes when `k` is not integrable. -/
theorem convT2_of_not_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Torus2 → ℝ} (hk : ¬Integrable k μT2) :
    convT2 (F := F) k = 0 := by
  classical
  simp only [convT2, hk, ↓reduceDIte]

/-- Young's `L¹(𝕋²) * L²(𝕋²) → L²(𝕋²)` operator norm bound for `convT2`. -/
theorem norm_convT2_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : Torus2 → ℝ) :
    ‖convT2 (F := F) k‖ ≤ ∫ y : Torus2, ‖k y‖ ∂μT2 := by
  classical
  by_cases hk : Integrable k μT2
  · simp only [convT2, hk, ↓reduceDIte]
    exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _
  · rw [convT2_of_not_integrable hk, norm_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Associativity of convolution on `L²(𝕋²; F)` for integrable kernels `k₁, k₂ : Torus2 → ℝ`. -/
theorem convT2_convolution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k₁ k₂ : Torus2 → ℝ} (hk₁ : Integrable k₁ μT2) (hk₂ : Integrable k₂ μT2) :
    convT2 (F := F) (k₁ ⋆[lsmul ℝ ℝ, μT2] k₂) =
      (convT2 k₁).comp (convT2 k₂) := by
  ext1 f
  set τ : Torus2 → Lp F 2 μT2 := fun y ↦ μT2.translateLp 2 (-y) f with hτ
  have hτc : Continuous τ :=
    (Measure.continuous_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f).comp continuous_neg
  have hint : Integrable (Function.uncurry fun w y ↦ (k₁ y * k₂ (w - y)) • τ w) (μT2.prod μT2) := by
    have hconv := hk₁.convolution_integrand (lsmul ℝ ℝ) hk₂
    simp only [lsmul_apply, smul_eq_mul] at hconv
    exact hconv.smul_of_top_left <| memLp_top_of_bound
      (hτc.comp continuous_fst).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun _ ↦ (LinearIsometryEquiv.norm_map _ f).le)
  rw [convT2_apply (hk₁.integrable_convolution (lsmul ℝ ℝ) hk₂), comp_apply,
    convT2_apply hk₂, convT2_apply hk₁]
  calc ∫ w, (k₁ ⋆[lsmul ℝ ℝ, μT2] k₂) w • τ w ∂μT2
      = ∫ w, ∫ y, (k₁ y * k₂ (w - y)) • τ w ∂μT2 ∂μT2 := by
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        simp only [convolution_lsmul, smul_eq_mul, integral_smul_const]
    _ = ∫ y, ∫ w, (k₁ y * k₂ (w - y)) • τ w ∂μT2 ∂μT2 := integral_integral_swap hint
    _ = ∫ y, k₁ y • μT2.translateLp 2 (-y) (∫ z, k₂ z • τ z ∂μT2) ∂μT2 := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        refine (integral_add_right_eq_self (μ := μT2)
          (fun w ↦ (k₁ y * k₂ (w - y)) • τ w) y).symm.trans ?_
        beta_reduce
        rw [← LinearIsometryEquiv.coe_toLinearIsometry, ← LinearIsometry.integral_comp_comm,
          ← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [hτ, LinearIsometryEquiv.coe_toLinearIsometry, map_smul, smul_smul]
        rw [add_sub_cancel_right, ← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add,
          neg_add, add_comm (-z) (-y)]

/-- Postcomposition with a continuous linear map commutes with `convT2`. -/
theorem compLpL_comp_convT2 {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : F →L[ℝ] G) (k : Torus2 → ℝ) :
    (L.compLpL (2 : ℝ≥0∞) μT2).comp (convT2 k) =
      (convT2 k).comp (L.compLpL (2 : ℝ≥0∞) μT2) := by
  by_cases hk : Integrable k μT2
  · ext1 f
    simp only [comp_apply]
    rw [convT2_apply hk, convT2_apply hk,
      ← (L.compLpL (2 : ℝ≥0∞) μT2).integral_comp_comm (integrable_smul_translateLpT2 hk f)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [map_smul, L.compLpL_translateLp (-y) f]
  · simp [convT2_of_not_integrable hk]

/-- The periodic heat semigroup `(e^{tΔ})_{t ≥ 0}` acting on `L²(𝕋²; ℝ²)` via spatial convolution
with `periodicHeatKernel t` for `t > 0` and the identity operator at `t = 0`. -/
@[nolint defsWithUnderscore]
def heatSemigroupT2 (t : ℝ) : Lp Vec2 2 μT2 →L[ℝ] Lp Vec2 2 μT2 :=
  if 0 < t then
    convT2 (periodicHeatKernel t)
  else ContinuousLinearMap.id ℝ (Lp Vec2 2 μT2)

/-- At `t = 0`, `heatSemigroupT2 0` is the identity operator on `L²(𝕋²; ℝ²)`. -/
@[simp]
theorem heatSemigroupT2_zero :
    heatSemigroupT2 0 = ContinuousLinearMap.id ℝ (Lp Vec2 2 μT2) := by
  simp [heatSemigroupT2]

/-- For `t > 0`, `heatSemigroupT2 t` is convolution with `periodicHeatKernel t`. -/
theorem heatSemigroupT2_of_pos {t : ℝ} (ht : 0 < t) :
    heatSemigroupT2 t = convT2 (periodicHeatKernel t) := by
  simp [heatSemigroupT2, ht]

/-- `L²(𝕋²)` operator norm contractivity `‖heatSemigroupT2 t‖ ≤ 1` for `t ≥ 0`. -/
theorem norm_heatSemigroupT2_le {t : ℝ} (ht : 0 ≤ t) :
    ‖heatSemigroupT2 t‖ ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [heatSemigroupT2_zero]
    exact ContinuousLinearMap.norm_id_le
  · rw [heatSemigroupT2_of_pos hpos]
    refine (norm_convT2_le _).trans ?_
    have habs : ∫ y : Torus2, ‖periodicHeatKernel t y‖ ∂μT2 =
        ∫ y : Torus2, periodicHeatKernel t y ∂μT2 := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (periodicHeatKernel_nonneg hpos y)]
    rw [habs, integral_periodicHeatKernel hpos]

/-- `L²(𝕋²)` contractivity `‖heatSemigroupT2 t u‖ ≤ ‖u‖` for `t ≥ 0`. -/
theorem norm_heatSemigroupT2_apply_le {t : ℝ} (ht : 0 ≤ t) (u : Lp Vec2 2 μT2) :
    ‖heatSemigroupT2 t u‖ ≤ ‖u‖ :=
  (le_opNorm (heatSemigroupT2 t) u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (norm_heatSemigroupT2_le ht))

/-- Convolution identity for the periodic heat kernel:
`periodicHeatKernel t ⋆ periodicHeatKernel s = periodicHeatKernel (t + s)` for `t, s > 0`. -/
theorem periodicHeatKernel_convolution {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    periodicHeatKernel t ⋆[lsmul ℝ ℝ, μT2] periodicHeatKernel s =
      periodicHeatKernel (t + s) := by
  ext x
  obtain ⟨hsum, M, hM, hbnd⟩ := exists_periodicHeatKernel_bound ht
  have hpk (r : ℝ) : periodicHeatKernel r = periodize2D (TauCeti.heatKernel r) :=
    funext (periodicHeatKernel_apply r)
  rw [hpk t, hpk s, hpk (t + s),
    convolution_periodize2D_of_bound (TauCeti.contDiff_heatKernel (k := 0) t).continuous.measurable
      (TauCeti.contDiff_heatKernel (k := 0) s).continuous.measurable
      (TauCeti.integrable_heatKernel hs) hsum hbnd x,
    TauCeti.heatKernel_convolution_heatKernel ht hs]

/-- Semigroup property `heatSemigroupT2 (t + s) = (heatSemigroupT2 t).comp (heatSemigroupT2 s)`
for all `t, s ≥ 0`. -/
theorem heatSemigroupT2_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    heatSemigroupT2 (t + s) = (heatSemigroupT2 t).comp (heatSemigroupT2 s) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · rcases eq_or_lt_of_le hs with rfl | hspos
    · simp
    · rw [heatSemigroupT2_of_pos (add_pos htpos hspos), heatSemigroupT2_of_pos htpos,
        heatSemigroupT2_of_pos hspos, ← periodicHeatKernel_convolution htpos hspos]
      exact convT2_convolution (integrable_periodicHeatKernel htpos)
        (integrable_periodicHeatKernel hspos)

/-! ### Section 3: Pointwise `convT2`, `L¹ → L²` convolution `convL1ToL2T2`, and `L² →
  L∞` heat smoothing -/

private lemma integral_sub_left_smul_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Torus2 → ℝ) (f : Torus2 → F) (x : Torus2) :
    ∫ y : Torus2, k (x - y) • f y ∂μT2 = ∫ y : Torus2, k y • f (x - y) ∂μT2 := by
  have h := (measurePreserving_sub_left_μT2 x).integral_comp
    (MeasurableEquiv.subLeft x).measurableEmbedding (fun z : Torus2 ↦ k z • f (x - z))
  simpa only [sub_sub_cancel] using h

private def smulBilinear (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ℝ →L[ℝ] F →L[ℝ] F :=
  (LinearMap.lsmul ℝ F).mkContinuous₂ 1 fun c x ↦ by rw [one_mul]; exact (norm_smul c x).le

private lemma integrable_convT2_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Torus2 → ℝ} (hk : Integrable k μT2) (f : Lp F 2 μT2) :
    Integrable (Function.uncurry fun x y : Torus2 ↦ k y • f (x - y)) (μT2.prod μT2) := by
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun x y : Torus2 ↦ k y • f (x - y)) (μT2.prod μT2) :=
    hk.aestronglyMeasurable.convolution_integrand (smulBilinear F) (Lp.aestronglyMeasurable f)
  refine (integrable_prod_iff' hmeas).2 ⟨ae_of_all _ fun y ↦
    (((Lp.memLp f).comp_measurePreserving (measurePreserving_sub_right μT2 y)).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).smul (k y), ?_⟩
  refine (hk.norm.mul_const (∫ x : Torus2, ‖f x‖ ∂μT2)).mono'
    hmeas.prod_swap.norm.integral_prod_right' (ae_of_all _ fun y ↦ ?_)
  simp only [Function.uncurry_apply_pair]
  have hinner : ∫ x : Torus2, ‖k y • f (x - y)‖ ∂μT2 = ‖k y‖ * ∫ x : Torus2, ‖f x‖ ∂μT2 := by
    have heq : (fun x : Torus2 ↦ ‖k y • f (x - y)‖) =
        fun x : Torus2 ↦ ‖k y‖ * ‖f (x - y)‖ := funext fun x ↦ norm_smul (k y) (f (x - y))
    rw [heq, integral_const_mul,
      integral_sub_right_eq_self (μ := μT2) (fun x : Torus2 ↦ ‖f x‖) y]
  rw [hinner, Real.norm_of_nonneg
    (mul_nonneg (norm_nonneg (k y)) (integral_nonneg fun x ↦ norm_nonneg (f x)))]

/-- Almost-everywhere pointwise convolution formula for `convT2 k f` when `k ∈ L¹(𝕋²)`. -/
theorem coeFn_convT2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : Torus2 → ℝ} (hk : Integrable k μT2) (f : Lp F 2 μT2) :
    ⇑(convT2 k f) =ᵐ[μT2] fun x : Torus2 ↦ ∫ y : Torus2, k (x - y) • f y ∂μT2 := by
  have hint_prod := integrable_convT2_prod hk f
  have hrhs_int : Integrable (fun x : Torus2 ↦ ∫ y : Torus2, k (x - y) • f y ∂μT2) μT2 :=
    hint_prod.integral_prod_left.congr
      (ae_of_all _ fun x ↦ (integral_sub_left_smul_eq k f x).symm)
  have hlhs_int : Integrable (⇑(convT2 k f)) μT2 :=
    (Lp.memLp (convT2 k f)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq _ _ hlhs_int hrhs_int
    fun s hs _ ↦ ?_
  set S := Set.setIntegralLp (𝕜 := ℝ) (F := F) (p := 2) s (measure_lt_top μT2 s)
  have hrest : Integrable (Function.uncurry fun x y : Torus2 ↦ k y • f (x - y))
      ((μT2.restrict s).prod μT2) :=
    hint_prod.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  calc ∫ x in s, (convT2 k f) x ∂μT2
      = S (convT2 k f) := (Set.setIntegralLp_apply s (measure_lt_top μT2 s) _).symm
    _ = ∫ y : Torus2, k y • S (μT2.translateLp 2 (-y) f) ∂μT2 := by
        rw [convT2_apply hk, ← S.integral_comp_comm (integrable_smul_translateLpT2 hk f)]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; rw [map_smul]
    _ = ∫ y : Torus2, k y • ∫ x in s, f (x - y) ∂μT2 ∂μT2 := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
        rw [Set.setIntegralLp_apply]
        congr 1
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [Measure.coeFn_translateLp (mu := μT2) (p := 2) (-y) f] with x hx
        rw [hx, Function.comp_apply, ← sub_eq_add_neg]
    _ = ∫ y : Torus2, ∫ x in s, k y • f (x - y) ∂μT2 ∂μT2 := by simp only [integral_smul]
    _ = ∫ x in s, ∫ y : Torus2, k y • f (x - y) ∂μT2 ∂μT2 := (integral_integral_swap hrest).symm
    _ = ∫ x in s, ∫ y : Torus2, k (x - y) • f y ∂μT2 ∂μT2 :=
        setIntegral_congr_fun hs fun x _ ↦ (integral_sub_left_smul_eq k f x).symm

/-- Spatial `L∞(𝕋²)` membership of `periodicHeatKernel r` for `r > 0`. -/
theorem memLp_top_periodicHeatKernel {r : ℝ} (hr : 0 < r) :
    MemLp (periodicHeatKernel r) ∞ μT2 := by
  obtain ⟨hsum, M, _, hbnd⟩ := exists_periodicHeatKernel_bound hr
  refine memLp_top_of_bound (integrable_periodicHeatKernel hr).aestronglyMeasurable M
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (periodicHeatKernel_nonneg hr x),
    periodicHeatKernel_apply, periodize2D_apply]
  exact (Summable.tsum_le_tsum (fun n ↦ le_abs_self _) (hsum x).of_abs (hsum x)).trans (hbnd x)

private lemma ae_norm_sub_left_le_essSup {k : Torus2 → ℝ} (hk : MemLp k ∞ μT2) (x : Torus2) :
    ∀ᵐ y ∂μT2, ‖k (x - y)‖ ≤ (eLpNormEssSup k μT2).toReal := by
  have hlt := hk.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hk.aestronglyMeasurable] at hlt
  have hae : ∀ᵐ y ∂μT2, ‖k (x - y)‖ₑ ≤ eLpNormEssSup k μT2 :=
    (measurePreserving_sub_left_μT2 x).quasiMeasurePreserving.ae ae_le_eLpNormEssSup
  filter_upwards [hae] with y hy
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hlt.ne hy

private lemma integrable_convL1_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Torus2 → ℝ} (hk : MemLp k ∞ μT2) (f : Lp F 1 μT2) (x : Torus2) :
    Integrable (fun y : Torus2 ↦ k (x - y) • f y) μT2 := by
  have hf1 : Integrable (⇑f) μT2 := memLp_one_iff_integrable.mp (Lp.memLp f)
  have hmeas : AEStronglyMeasurable (fun y : Torus2 ↦ k (x - y) • f y) μT2 :=
    (hk.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_sub_left_μT2 x)).smul (Lp.aestronglyMeasurable f)
  refine (hf1.norm.const_mul (eLpNormEssSup k μT2).toReal).mono' hmeas ?_
  filter_upwards [ae_norm_sub_left_le_essSup hk x] with y hy
  rw [norm_smul (k (x - y)) (f y)]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg (f y))

private lemma aestronglyMeasurable_convL1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Torus2 → ℝ} (hk : MemLp k ∞ μT2) (f : Lp F 1 μT2) :
    AEStronglyMeasurable (fun x : Torus2 ↦ ∫ y : Torus2, k (x - y) • f y ∂μT2) μT2 :=
  ((Lp.aestronglyMeasurable f).convolution_integrand
    (smulBilinear F).flip hk.aestronglyMeasurable).integral_prod_right'

private lemma norm_convL1_integral_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Torus2 → ℝ} (hk : MemLp k ∞ μT2) (f : Lp F 1 μT2) (x : Torus2) :
    ‖∫ y : Torus2, k (x - y) • f y ∂μT2‖ ≤ (eLpNormEssSup k μT2).toReal * ‖f‖ := by
  set M : ℝ := (eLpNormEssSup k μT2).toReal
  have hf1 : Integrable (⇑f) μT2 := memLp_one_iff_integrable.mp (Lp.memLp f)
  calc ‖∫ y : Torus2, k (x - y) • f y ∂μT2‖
      ≤ ∫ y : Torus2, ‖k (x - y) • f y‖ ∂μT2 := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Torus2, M * ‖f y‖ ∂μT2 := by
        refine integral_mono_ae (integrable_convL1_slice hk f x).norm (hf1.norm.const_mul M) ?_
        filter_upwards [ae_norm_sub_left_le_essSup hk x] with y hy
        rw [norm_smul (k (x - y)) (f y)]
        exact mul_le_mul_of_nonneg_right hy (norm_nonneg (f y))
    _ = M * ‖f‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]

private lemma memLp_convL1ToL2T2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Torus2 → ℝ} (hk : MemLp k ∞ μT2) (f : Lp F 1 μT2) :
    MemLp (fun x : Torus2 ↦ ∫ y : Torus2, k (x - y) • f y ∂μT2) 2 μT2 :=
  (memLp_top_of_bound (aestronglyMeasurable_convL1 hk f)
    ((eLpNormEssSup k μT2).toReal * ‖f‖)
    (ae_of_all _ fun x ↦ norm_convL1_integral_le hk f x)).mono_exponent le_top

private lemma norm_toLp_convL1ToL2T2_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Torus2 → ℝ} (hk : MemLp k ∞ μT2) (f : Lp F 1 μT2) :
    ‖(memLp_convL1ToL2T2 hk f).toLp _‖ ≤ (eLpNormEssSup k μT2).toReal * ‖f‖ := by
  set M : ℝ := (eLpNormEssSup k μT2).toReal
  have hle : eLpNorm (fun x : Torus2 ↦ ∫ y : Torus2, k (x - y) • f y ∂μT2) 2 μT2 ≤
      ENNReal.ofReal (M * ‖f‖) := by
    calc eLpNorm (fun x : Torus2 ↦ ∫ y : Torus2, k (x - y) • f y ∂μT2) 2 μT2
        ≤ eLpNorm (fun x : Torus2 ↦ ∫ y : Torus2, k (x - y) • f y ∂μT2) ∞ μT2 :=
          eLpNorm_le_eLpNorm_of_exponent_le le_top
      _ = eLpNormEssSup (fun x : Torus2 ↦ ∫ y : Torus2, k (x - y) • f y ∂μT2) μT2 :=
          eLpNorm_exponent_top (aestronglyMeasurable_convL1 hk f)
      _ ≤ ENNReal.ofReal (M * ‖f‖) :=
          eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ norm_convL1_integral_le hk f x)
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg f)))

/-- Convolution with a real kernel `k` on `𝕋²` as a bounded linear operator
`L¹(𝕋²; F) →L[ℝ] L²(𝕋²; F)` (`0` when `k ∉ L∞(𝕋²)`). -/
@[nolint defsWithUnderscore]
def convL1ToL2T2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Torus2 → ℝ) : Lp F 1 μT2 →L[ℝ] Lp F 2 μT2 := by
  classical
  exact if hk : MemLp k ∞ μT2 then
    LinearMap.mkContinuous
      { toFun := fun f ↦ (memLp_convL1ToL2T2 hk f).toLp _
        map_add' := fun f g ↦ by
          apply Lp.ext
          filter_upwards [(memLp_convL1ToL2T2 hk (f + g)).coeFn_toLp,
            Lp.coeFn_add ((memLp_convL1ToL2T2 hk f).toLp _) ((memLp_convL1ToL2T2 hk g).toLp _),
            (memLp_convL1ToL2T2 hk f).coeFn_toLp,
            (memLp_convL1ToL2T2 hk g).coeFn_toLp] with x hfg hadd hf hg
          simp only [hfg, hadd, Pi.add_apply, hf, hg]
          rw [← integral_add (integrable_convL1_slice hk f x) (integrable_convL1_slice hk g x)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f g] with y hy
          simp only [hy, Pi.add_apply, smul_add]
        map_smul' := fun c f ↦ by
          apply Lp.ext
          filter_upwards [(memLp_convL1ToL2T2 hk (c • f)).coeFn_toLp,
            Lp.coeFn_smul c ((memLp_convL1ToL2T2 hk f).toLp _),
            (memLp_convL1ToL2T2 hk f).coeFn_toLp] with x hcf hc hf
          simp only [hcf, hc, Pi.smul_apply, hf, RingHom.id_apply]
          rw [← integral_smul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c f] with y hy
          simp only [hy, Pi.smul_apply, smul_comm _ c] }
      (eLpNormEssSup k μT2).toReal (fun f ↦ norm_toLp_convL1ToL2T2_le hk f)
  else 0

/-- `convL1ToL2T2` vanishes when `k ∉ L∞(𝕋²)`. -/
theorem convL1ToL2T2_of_not_memLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Torus2 → ℝ} (hk : ¬MemLp k ∞ μT2) :
    convL1ToL2T2 (F := F) k = 0 := by
  classical
  simp only [convL1ToL2T2, hk, ↓reduceDIte]

/-- Operator norm bound `‖convL1ToL2T2 k‖ ≤ (eLpNormEssSup k μT2).toReal`. -/
theorem norm_convL1ToL2T2_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Torus2 → ℝ) :
    ‖convL1ToL2T2 (F := F) k‖ ≤ (eLpNormEssSup k μT2).toReal := by
  classical
  by_cases hk : MemLp k ∞ μT2
  · simp only [convL1ToL2T2, hk, ↓reduceDIte]
    exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _
  · rw [convL1ToL2T2_of_not_memLp hk, norm_zero]; exact ENNReal.toReal_nonneg

/-- Almost-everywhere pointwise convolution formula for `convL1ToL2T2 k f` when `k ∈ L∞(𝕋²)`. -/
theorem coeFn_convL1ToL2T2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Torus2 → ℝ} (hk : MemLp k ∞ μT2) (f : Lp F 1 μT2) :
    ⇑(convL1ToL2T2 k f) =ᵐ[μT2] fun x : Torus2 ↦ ∫ y : Torus2, k (x - y) • f y ∂μT2 := by
  classical
  simp only [convL1ToL2T2, hk, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact (memLp_convL1ToL2T2 hk f).coeFn_toLp

/-- `convL1ToL2T2 k` maps a constant `L¹` function to a constant `L²` function scaled by `∫ k`. -/
theorem convL1ToL2T2_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : Torus2 → ℝ} (hk : MemLp k ∞ μT2) (c : F) :
    convL1ToL2T2 k (Lp.const 1 μT2 c) = Lp.const 2 μT2 ((∫ y : Torus2, k y ∂μT2) • c) := by
  apply Lp.ext
  filter_upwards [coeFn_convL1ToL2T2 hk (Lp.const 1 μT2 c),
    Lp.coeFn_const 2 μT2 ((∫ y : Torus2, k y ∂μT2) • c)] with x hx hconst
  rw [hx, hconst]; simp only [Function.const_apply]
  have h1 : ∫ y : Torus2, k (x - y) • (Lp.const 1 μT2 c) y ∂μT2 =
      ∫ y : Torus2, k (x - y) • c ∂μT2 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 1 μT2 c] with y hy; simp only [hy, Function.const_apply]
  have hsub := (measurePreserving_sub_left_μT2 x).integral_comp
    (MeasurableEquiv.subLeft x).measurableEmbedding k
  rw [h1, integral_smul_const, hsub]

/-- Postcomposition with a continuous linear map commutes with `convL1ToL2T2`. -/
theorem compLpL_comp_convL1ToL2T2 {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : F →L[ℝ] G) (k : Torus2 → ℝ) :
    (L.compLpL (2 : ℝ≥0∞) μT2).comp (convL1ToL2T2 k) =
      (convL1ToL2T2 k).comp (L.compLpL (1 : ℝ≥0∞) μT2) := by
  by_cases hk : MemLp k ∞ μT2
  · ext1 f; apply Lp.ext
    filter_upwards [L.coeFn_compLpL (convL1ToL2T2 k f), coeFn_convL1ToL2T2 hk f,
      coeFn_convL1ToL2T2 hk (L.compLpL (1 : ℝ≥0∞) μT2 f)] with x h1 h2 h3
    simp only [comp_apply] at h1 h3 ⊢
    rw [h1, h2, h3, ← L.integral_comp_comm (integrable_convL1_slice hk f x)]
    refine integral_congr_ae ?_
    filter_upwards [L.coeFn_compLpL f] with y hy; rw [map_smul, hy]
  · simp [convL1ToL2T2_of_not_memLp hk]

/-- Restricting `convL1ToL2T2 k` along `lp2ToLp1 : L² → L¹` recovers `convT2 k`. -/
theorem convL1ToL2T2_toL1_eq_convT2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {k : Torus2 → ℝ} (hk : MemLp k ∞ μT2) (f : Lp F 2 μT2) :
    convL1ToL2T2 k (lp2ToLp1 F f) = convT2 k f := by
  apply Lp.ext
  filter_upwards [coeFn_convL1ToL2T2 hk (lp2ToLp1 F f),
    coeFn_convT2 (hk.integrable le_top) f] with x hx1 hx2
  rw [hx1, hx2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lp2ToLp1 f] with y hy; rw [hy]

/-- Convolution of an `L¹(𝕋²)` kernel with an `L∞(𝕋²)` kernel lies in `L∞(𝕋²)`. -/
theorem memLp_top_convolution {k₁ k₂ : Torus2 → ℝ} (hk₁ : Integrable k₁ μT2)
    (hk₂ : MemLp k₂ ∞ μT2) :
    MemLp (k₁ ⋆[lsmul ℝ ℝ, μT2] k₂) ∞ μT2 := by
  have hmeas : AEStronglyMeasurable (k₁ ⋆[lsmul ℝ ℝ, μT2] k₂) μT2 :=
    (hk₁.integrable_convolution (lsmul ℝ ℝ) (hk₂.integrable le_top)).aestronglyMeasurable
  set M₂ : ℝ := (eLpNormEssSup k₂ μT2).toReal
  refine memLp_top_of_bound hmeas ((∫ y : Torus2, ‖k₁ y‖ ∂μT2) * M₂) (ae_of_all _ fun x ↦ ?_)
  have hint_slice : Integrable (fun y : Torus2 ↦ k₁ y * k₂ (x - y)) μT2 :=
    (hk₁.smul_of_top_right (hk₂.comp_measurePreserving (measurePreserving_sub_left_μT2 x))).congr
      (ae_of_all _ fun y ↦ mul_comm _ _)
  calc ‖(k₁ ⋆[lsmul ℝ ℝ, μT2] k₂) x‖
      = ‖∫ y : Torus2, k₁ y * k₂ (x - y) ∂μT2‖ := by simp [convolution_lsmul]
    _ ≤ ∫ y : Torus2, ‖k₁ y * k₂ (x - y)‖ ∂μT2 := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Torus2, ‖k₁ y‖ * M₂ ∂μT2 := by
        refine integral_mono_ae hint_slice.norm (hk₁.norm.mul_const M₂) ?_
        filter_upwards [ae_norm_sub_left_le_essSup hk₂ x] with y hy
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    _ = (∫ y : Torus2, ‖k₁ y‖ ∂μT2) * M₂ := integral_mul_const _ _

private lemma integrable_convT2_convL1_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k₁ k₂ : Torus2 → ℝ} (hk₁ : Integrable k₁ μT2) (hk₂ : MemLp k₂ ∞ μT2) (f : Lp F 1 μT2)
    (x : Torus2) :
    Integrable (Function.uncurry fun y z : Torus2 ↦ (k₁ (x - y) * k₂ (y - z)) • f z)
      (μT2.prod μT2) := by
  have hk₁x : Integrable (fun y : Torus2 ↦ k₁ (x - y)) μT2 :=
    ((measurePreserving_sub_left_μT2 x).integrable_comp_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hk₁
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun y z : Torus2 ↦ (k₁ (x - y) * k₂ (y - z)) • f z) (μT2.prod μT2) :=
    ((hk₁x.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).smul
      ((Lp.aestronglyMeasurable f).convolution_integrand
        (smulBilinear F).flip hk₂.aestronglyMeasurable)).congr
      (ae_of_all _ fun p ↦ by simp only [mul_smul]; rfl)
  set M₂ : ℝ := (eLpNormEssSup k₂ μT2).toReal
  refine (integrable_prod_iff hmeas).2 ⟨ae_of_all _ fun y ↦
    ((integrable_convL1_slice hk₂ f y).smul (k₁ (x - y))).congr
      (ae_of_all _ fun z ↦ by simp only [Function.uncurry_apply_pair, Pi.smul_apply, mul_smul]),
    ?_⟩
  refine (hk₁x.norm.mul_const (M₂ * ‖f‖)).mono' hmeas.norm.integral_prod_right'
    (ae_of_all _ fun y ↦ ?_)
  simp only [Function.uncurry_apply_pair]
  have hinner : ∫ z : Torus2, ‖(k₁ (x - y) * k₂ (y - z)) • f z‖ ∂μT2 =
      ‖k₁ (x - y)‖ * ∫ z : Torus2, ‖k₂ (y - z) • f z‖ ∂μT2 := by
    have heq : (fun z : Torus2 ↦ ‖(k₁ (x - y) * k₂ (y - z)) • f z‖) =
        fun z : Torus2 ↦ ‖k₁ (x - y)‖ * ‖k₂ (y - z) • f z‖ :=
      funext fun z ↦ by rw [mul_smul, norm_smul (k₁ (x - y)) (k₂ (y - z) • f z)]
    rw [heq, integral_const_mul]
  rw [Real.norm_of_nonneg (integral_nonneg fun z ↦
    norm_nonneg ((k₁ (x - y) * k₂ (y - z)) • f z)), hinner]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (k₁ (x - y)))
  have hf1 : Integrable (⇑f) μT2 := memLp_one_iff_integrable.mp (Lp.memLp f)
  calc ∫ z : Torus2, ‖k₂ (y - z) • f z‖ ∂μT2
      ≤ ∫ z : Torus2, M₂ * ‖f z‖ ∂μT2 := by
        refine integral_mono_ae (integrable_convL1_slice hk₂ f y).norm (hf1.norm.const_mul M₂) ?_
        filter_upwards [ae_norm_sub_left_le_essSup hk₂ y] with z hz
        rw [norm_smul (k₂ (y - z)) (f z)]
        exact mul_le_mul_of_nonneg_right hz (norm_nonneg (f z))
    _ = M₂ * ‖f‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]

/-- Associativity `(convT2 k₁).comp (convL1ToL2T2 k₂) = convL1ToL2T2 (k₁ ⋆ k₂)` for `k₁ ∈ L¹(𝕋²)`
and `k₂ ∈ L∞(𝕋²)`. -/
theorem convT2_comp_convL1ToL2T2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {k₁ k₂ : Torus2 → ℝ} (hk₁ : Integrable k₁ μT2)
    (hk₂ : MemLp k₂ ∞ μT2) :
    (convT2 (F := F) k₁).comp (convL1ToL2T2 (F := F) k₂) =
      convL1ToL2T2 (F := F) (k₁ ⋆[lsmul ℝ ℝ, μT2] k₂) := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_convT2 hk₁ (convL1ToL2T2 k₂ f),
    coeFn_convL1ToL2T2 (memLp_top_convolution hk₁ hk₂) f] with x hx1 hx2
  simp only [comp_apply] at hx1 ⊢
  rw [hx1, hx2]
  have hprod := integrable_convT2_convL1_prod hk₁ hk₂ f x
  calc ∫ y : Torus2, k₁ (x - y) • (convL1ToL2T2 k₂ f) y ∂μT2
      = ∫ y : Torus2, k₁ (x - y) • ∫ z : Torus2, k₂ (y - z) • f z ∂μT2 ∂μT2 := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_convL1ToL2T2 hk₂ f] with y hy; rw [hy]
    _ = ∫ y : Torus2, ∫ z : Torus2, (k₁ (x - y) * k₂ (y - z)) • f z ∂μT2 ∂μT2 := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
        rw [← integral_smul (k₁ (x - y))]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; rw [mul_smul]
    _ = ∫ z : Torus2, ∫ y : Torus2, (k₁ (x - y) * k₂ (y - z)) • f z ∂μT2 ∂μT2 :=
        integral_integral_swap hprod
    _ = ∫ z : Torus2, (k₁ ⋆[lsmul ℝ ℝ, μT2] k₂) (x - z) • f z ∂μT2 := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
        rw [(integral_add_right_eq_self (μ := μT2)
          (fun y : Torus2 ↦ (k₁ (x - y) * k₂ (y - z)) • f z) z).symm]
        have hsimpl : (fun w : Torus2 ↦ (k₁ (x - (w + z)) * k₂ ((w + z) - z)) • f z) =
            fun w : Torus2 ↦ (k₁ ((x - z) - w) * k₂ w) • f z :=
          funext fun w ↦ by rw [sub_add_eq_sub_sub_swap, add_sub_cancel_right]
        rw [hsimpl, integral_smul_const]
        congr 1
        have hsub := (measurePreserving_sub_left_μT2 (x - z)).integral_comp
          (MeasurableEquiv.subLeft (x - z)).measurableEmbedding
          (fun w : Torus2 ↦ k₁ w * k₂ ((x - z) - w))
        simpa only [sub_sub_cancel, convolution_lsmul, smul_eq_mul] using hsub

/-- Constant invariance `heatSemigroupT2 t (Lp.const 2 μT2 c) = Lp.const 2 μT2 c` for `t ≥ 0`. -/
theorem heatSemigroupT2_const {t : ℝ} (ht : 0 ≤ t) (c : Vec2) :
    heatSemigroupT2 t (Lp.const 2 μT2 c) = Lp.const 2 μT2 c := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · rw [heatSemigroupT2_of_pos hpos,
      ← convL1ToL2T2_toL1_eq_convT2 (memLp_top_periodicHeatKernel hpos),
      lp2ToLp1_const, convL1ToL2T2_const (memLp_top_periodicHeatKernel hpos),
      integral_periodicHeatKernel hpos, one_smul]

private lemma periodicHeatKernel_le_const_mul_inv {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (y : Torus2) :
    periodicHeatKernel t y ≤
      ((4 * π)⁻¹ + 64 * (4 * π)⁻¹ * latticeCubicTailBound) * t⁻¹ := by
  set C_ker : ℝ := (4 * π)⁻¹ + 64 * (4 * π)⁻¹ * latticeCubicTailBound
  let g : (Fin 2 → ℤ) → ℝ := fun m ↦
    if m = 0 then (4 * π)⁻¹ * t⁻¹
    else 64 * (4 * π)⁻¹ * t⁻¹ * ‖repVec2 y + latticeVec2 m‖ ^ (-3 : ℝ)
  have h0 : Summable (fun m : Fin 2 → ℤ ↦ if m = 0 then (4 * π)⁻¹ * t⁻¹ else 0) :=
    (hasSum_ite_eq (0 : Fin 2 → ℤ) ((4 * π)⁻¹ * t⁻¹)).summable
  have h1 : Summable (fun m : Fin 2 → ℤ ↦
      if m = 0 then (0 : ℝ) else 64 * (4 * π)⁻¹ * t⁻¹ *
        ‖repVec2 y + latticeVec2 m‖ ^ (-3 : ℝ)) := by
    simpa only [mul_ite, mul_zero] using
      (summable_norm_repVec2_add_latticeVec2_rpow_neg_three y).mul_left (64 * (4 * π)⁻¹ * t⁻¹)
  have hg : Summable g := (h0.add h1).congr fun m ↦ by by_cases hm : m = 0 <;> simp [g, hm]
  have hle_g (m : Fin 2 → ℤ) : TauCeti.heatKernel t (repVec2 y + latticeVec2 m) ≤ g m := by
    by_cases hm : m = 0
    · subst hm; simp only [g, ↓reduceIte, latticeVec2_zero, add_zero]
      have h := TauCeti.heatKernel_le (E := Vec2) ht0 (repVec2 y)
      simp only [finrank_euclideanSpace, Fintype.card_fin] at h
      have hrew : ((4 * π * t) ^ (-((2 : ℕ) : ℝ) / 2)) = (4 * π)⁻¹ * t⁻¹ := by
        rw [show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one, mul_inv]
      rwa [hrew] at h
    · simp only [g, hm, ↓reduceIte]
      set z : Vec2 := repVec2 y + latticeVec2 m
      have hhalf_z : (1 / 2 : ℝ) ≤ ‖z‖ := by
        have hhalf := half_max_abs_le_norm_repVec2_add_latticeVec2 y m
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
        have h1i : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
        have hmax : (1 : ℝ) ≤ max |(m 0 : ℝ)| |(m 1 : ℝ)| := by
          fin_cases i
          · exact h1i.trans (le_max_left _ _)
          · exact h1i.trans (le_max_right _ _)
        linarith
      have hzpos : 0 < ‖z‖ := by linarith
      set u : ℝ := ‖z‖ ^ 2 / (4 * t)
      have hu : 0 < u := by positivity
      have hexp_le : Real.exp (-u) ≤ 2 * u ^ (-2 : ℝ) := by
        have hpoly : u ^ 2 / 2 ≤ Real.exp u := by
          have h := Real.sum_le_exp_of_nonneg hu.le 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
        rw [Real.exp_neg, Real.rpow_neg hu.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, inv_le_iff_one_le_mul₀' (Real.exp_pos u)]
        have hdiv : 1 ≤ Real.exp u / (u ^ 2 / 2) := (one_le_div (by positivity)).mpr hpoly
        have heq : Real.exp u / (u ^ 2 / 2) = Real.exp u * (2 * (u ^ 2)⁻¹) := by field_simp [hu.ne']
        linarith
      have hu2 : u ^ (-2 : ℝ) = 16 * t ^ (2 : ℝ) * ‖z‖ ^ (-4 : ℝ) := by
        simp only [u]
        rw [Real.div_rpow (sq_nonneg ‖z‖) (by positivity),
          Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4) ht0.le,
          ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hzpos.le,
          show ((2 : ℕ) : ℝ) * (-2 : ℝ) = -4 by norm_num,
          show (4 : ℝ) ^ (-2 : ℝ) = (16 : ℝ)⁻¹ by rw [Real.rpow_neg (by positivity)]; norm_num,
          Real.rpow_neg ht0.le]
        field_simp [(Real.rpow_pos_of_pos ht0 (2 : ℝ)).ne']
      have ht_le_inv : t ≤ t⁻¹ := ht1.trans ((one_le_inv₀ ht0).mpr ht1)
      have hz4_le : ‖z‖ ^ (-4 : ℝ) ≤ 2 * ‖z‖ ^ (-3 : ℝ) := by
        have hsplit : ‖z‖ ^ (-4 : ℝ) = ‖z‖ ^ (-1 : ℝ) * ‖z‖ ^ (-3 : ℝ) := by
          rw [← Real.rpow_add hzpos]; norm_num
        have hzinv : ‖z‖ ^ (-1 : ℝ) ≤ 2 := by
          rw [Real.rpow_neg_one]
          exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hhalf_z)
        rw [hsplit]; exact mul_le_mul_of_nonneg_right hzinv (by positivity)
      have hhk : TauCeti.heatKernel t z = ((4 * π)⁻¹ * t⁻¹) * Real.exp (-u) := by
        rw [TauCeti.heatKernel_apply]
        simp only [u, finrank_euclideanSpace, Fintype.card_fin]
        norm_num [Real.rpow_neg_one, neg_div, mul_inv]; ring
      calc TauCeti.heatKernel t z
          = ((4 * π)⁻¹ * t⁻¹) * Real.exp (-u) := hhk
        _ ≤ ((4 * π)⁻¹ * t⁻¹) * (2 * u ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 32 * (4 * π)⁻¹ * (t⁻¹ * t ^ (2 : ℝ)) * ‖z‖ ^ (-4 : ℝ) := by rw [hu2]; ring
        _ = 32 * (4 * π)⁻¹ * t * ‖z‖ ^ (-4 : ℝ) := by
            have htp : t⁻¹ * t ^ (2 : ℝ) = t := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp [ht0.ne']
            rw [htp]
        _ ≤ 32 * (4 * π)⁻¹ * t⁻¹ * (2 * ‖z‖ ^ (-3 : ℝ)) := by gcongr
        _ = 64 * (4 * π)⁻¹ * t⁻¹ * ‖z‖ ^ (-3 : ℝ) := by ring
  have hsum_hk : Summable (fun m : Fin 2 → ℤ ↦
      TauCeti.heatKernel t (repVec2 y + latticeVec2 m)) :=
    ((exists_periodicHeatKernel_bound ht0).1 y).of_abs
  rw [periodicHeatKernel_apply, periodize2D_apply]
  refine (Summable.tsum_le_tsum hle_g hsum_hk hg).trans ?_
  have heq : g = fun m : Fin 2 → ℤ ↦
      (if m = 0 then (4 * π)⁻¹ * t⁻¹ else 0) +
        (if m = 0 then (0 : ℝ) else 64 * (4 * π)⁻¹ * t⁻¹ *
          ‖repVec2 y + latticeVec2 m‖ ^ (-3 : ℝ)) := by
    ext m; by_cases hm : m = 0 <;> simp [g, hm]
  rw [heq, Summable.tsum_add h0 h1,
    tsum_ite_eq (0 : Fin 2 → ℤ) (fun _ ↦ (4 * π)⁻¹ * t⁻¹)]
  have hmul : (fun m : Fin 2 → ℤ ↦ if m = 0 then (0 : ℝ) else
      64 * (4 * π)⁻¹ * t⁻¹ * ‖repVec2 y + latticeVec2 m‖ ^ (-3 : ℝ)) =
      fun m : Fin 2 → ℤ ↦ 64 * (4 * π)⁻¹ * t⁻¹ *
        (if m = 0 then (0 : ℝ) else ‖repVec2 y + latticeVec2 m‖ ^ (-3 : ℝ)) := by
    ext m; split_ifs <;> ring
  rw [hmul, tsum_mul_left]
  have htail := tsum_norm_repVec2_add_latticeVec2_rpow_neg_three_le y
  dsimp only [C_ker]; nlinarith [show (0 : ℝ) < 64 * (4 * π)⁻¹ * t⁻¹ by positivity]

private lemma integral_sq_periodicHeatKernel_sub_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (x : Torus2) :
    ∫ y : Torus2, (periodicHeatKernel t (x - y)) ^ (2 : ℝ) ∂μT2 ≤
      ((4 * π)⁻¹ + 64 * (4 * π)⁻¹ * latticeCubicTailBound) * t⁻¹ := by
  set C_ker : ℝ := (4 * π)⁻¹ + 64 * (4 * π)⁻¹ * latticeCubicTailBound
  have hshift := (measurePreserving_sub_left_μT2 x).integral_comp
    (MeasurableEquiv.subLeft x).measurableEmbedding
    (fun y : Torus2 ↦ (periodicHeatKernel t y) ^ (2 : ℝ))
  rw [hshift]
  have hint_sq : Integrable (fun y : Torus2 ↦ (periodicHeatKernel t y) ^ (2 : ℝ)) μT2 := by
    refine ((integrable_periodicHeatKernel ht0).const_mul (C_ker * t⁻¹)).mono'
      (((integrable_periodicHeatKernel ht0).aestronglyMeasurable.pow 2).congr
        (ae_of_all _ fun y ↦ by norm_cast))
      (ae_of_all _ fun y ↦ ?_)
    have hnn := periodicHeatKernel_nonneg ht0 y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn 2),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq, mul_comm (C_ker * t⁻¹)]
    exact mul_le_mul_of_nonneg_left (periodicHeatKernel_le_const_mul_inv ht0 ht1 y) hnn
  calc ∫ y : Torus2, (periodicHeatKernel t y) ^ (2 : ℝ) ∂μT2
      ≤ ∫ y : Torus2, (C_ker * t⁻¹) * periodicHeatKernel t y ∂μT2 := by
        refine integral_mono hint_sq ((integrable_periodicHeatKernel ht0).const_mul _) fun y ↦ ?_
        have hnn := periodicHeatKernel_nonneg ht0 y
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq,
          mul_comm (C_ker * t⁻¹)]
        exact mul_le_mul_of_nonneg_left (periodicHeatKernel_le_const_mul_inv ht0 ht1 y) hnn
    _ = (C_ker * t⁻¹) * ∫ y : Torus2, periodicHeatKernel t y ∂μT2 := integral_const_mul _ _
    _ = C_ker * t⁻¹ := by rw [integral_periodicHeatKernel ht0, mul_one]

/-- Short-time `L²(𝕋²) → L∞(𝕋²)` smoothing estimate (`Eq. (6)` / `eq:heat-L2-Linfty`):
there exists `C > 0` such that `‖e^{tΔ} f‖_{L∞(𝕋²)} ≤ C t⁻¹/² ‖f‖_{L²(𝕋²)}` for `0 < t ≤ 1`. -/
theorem exists_eLpNormEssSup_heatSemigroupT2_le :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ f : Lp Vec2 2 μT2,
      eLpNormEssSup ((heatSemigroupT2 t f : Lp Vec2 2 μT2) : Torus2 → Vec2) μT2 ≤
        ENNReal.ofReal (C * t ^ (-1 / 2 : ℝ) * ‖f‖) := by
  set C_ker : ℝ := (4 * π)⁻¹ + 64 * (4 * π)⁻¹ * latticeCubicTailBound
  have hC_ker : 0 < C_ker := by have := latticeCubicTailBound_pos; positivity
  refine ⟨Real.sqrt C_ker, Real.sqrt_pos.mpr hC_ker, fun {t} ht0 ht1 f ↦ ?_⟩
  have hconv_ae : ∀ᵐ x ∂μT2, (heatSemigroupT2 t f) x =
      ∫ y : Torus2, periodicHeatKernel t (x - y) • f y ∂μT2 := by
    rw [heatSemigroupT2_of_pos ht0]
    exact coeFn_convT2 (integrable_periodicHeatKernel ht0) f
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [hconv_ae] with x hx
  rw [hx]
  have hmem_k : MemLp (fun y : Torus2 ↦ periodicHeatKernel t (x - y)) (ENNReal.ofReal 2) μT2 := by
    have h := (memLp_top_periodicHeatKernel ht0 |>.comp_measurePreserving
      (measurePreserving_sub_left_μT2 x)).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)
    dsimp only [Function.comp_def] at h
    simpa only [ENNReal.ofReal_ofNat] using h
  have hmem_f : MemLp (fun y : Torus2 ↦ ‖f y‖) (ENNReal.ofReal 2) μT2 := by
    simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp f).norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun y ↦ periodicHeatKernel_nonneg ht0 (x - y))
    (ae_of_all _ fun y ↦ norm_nonneg (f y)) hmem_k hmem_f
  have hnorm_f : (∫ y : Torus2, ‖f y‖ ^ (2 : ℝ) ∂μT2) ^ (1 / 2 : ℝ) = ‖f‖ := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h1 := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [h2] at h1
    rw [Lp.norm_def, h1, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg (f y)) 2) _)]
    norm_num
  have hnorm_k : (∫ y : Torus2, (periodicHeatKernel t (x - y)) ^ (2 : ℝ) ∂μT2) ^ (1 / 2 : ℝ) ≤
      Real.sqrt C_ker * t ^ (-1 / 2 : ℝ) := by
    calc (∫ y : Torus2, (periodicHeatKernel t (x - y)) ^ (2 : ℝ) ∂μT2) ^ (1 / 2 : ℝ)
        ≤ (C_ker * t⁻¹) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun y ↦
            Real.rpow_nonneg (periodicHeatKernel_nonneg ht0 (x - y)) 2)
            (integral_sq_periodicHeatKernel_sub_le ht0 ht1 x) (by norm_num)
      _ = Real.sqrt C_ker * t ^ (-1 / 2 : ℝ) := by
          rw [Real.mul_rpow hC_ker.le (inv_nonneg.mpr ht0.le), Real.sqrt_eq_rpow,
            ← Real.rpow_neg_one, ← Real.rpow_mul ht0.le]
          norm_num
  calc ‖∫ y : Torus2, periodicHeatKernel t (x - y) • f y ∂μT2‖
      ≤ ∫ y : Torus2, ‖periodicHeatKernel t (x - y) • f y‖ ∂μT2 := norm_integral_le_integral_norm _
    _ = ∫ y : Torus2, periodicHeatKernel t (x - y) * ‖f y‖ ∂μT2 := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
        rw [norm_smul (periodicHeatKernel t (x - y)) (f y),
          Real.norm_of_nonneg (periodicHeatKernel_nonneg ht0 (x - y))]
    _ ≤ (∫ y : Torus2, (periodicHeatKernel t (x - y)) ^ (2 : ℝ) ∂μT2) ^ (1 / 2 : ℝ) *
          (∫ y : Torus2, ‖f y‖ ^ (2 : ℝ) ∂μT2) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (Real.sqrt C_ker * t ^ (-1 / 2 : ℝ)) * ‖f‖ := by
        rw [hnorm_f]; exact mul_le_mul_of_nonneg_right hnorm_k (norm_nonneg f)

end Papers.arxiv_2603_02354
