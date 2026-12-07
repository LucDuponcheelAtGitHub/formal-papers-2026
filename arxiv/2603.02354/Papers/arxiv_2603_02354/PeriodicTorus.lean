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

public import Papers.arxiv_2603_02354.PrelimSpaces
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fundamental-Domain Tiling, `ℤ²`-Periodization, and Periodic Heat Kernel on `𝕋²`

This module defines the canonical fundamental-domain lift `repVec2 : Torus2 → Vec2`, the
`ℤ²`-periodization operator `periodize2D`, the tiling `lintegral` identity `lintegral_tsum_tile_eq`,
the `L¹(𝕋²)` periodization bound `integral_abs_periodize2D_le`, and the periodic heat kernel
`periodicHeatKernel` on `𝕋²` together with its nonnegativity, integrability, and unit mass.

## Main declarations

* `Papers.arxiv_2603_02354.repVec2`, `Papers.arxiv_2603_02354.latticeVec2`,
  `Papers.arxiv_2603_02354.periodize2D`:
  canonical fundamental-domain lift `𝕋² → ℝ²`, lattice embedding `ℤ² → ℝ²`, and `ℤ²`-periodization.
* `Papers.arxiv_2603_02354.latticeCubicTailBound`,
  `Papers.arxiv_2603_02354.tsum_norm_repVec2_add_latticeVec2_rpow_neg_three_le`:
  uniform off-diagonal cubic lattice tail bound on `𝕋²`.
* `Papers.arxiv_2603_02354.lintegral_tsum_tile_eq`,
  `Papers.arxiv_2603_02354.integrable_periodize2D`,
  `Papers.arxiv_2603_02354.integral_abs_periodize2D_le`:
  fundamental-domain tiling `lintegral` identity and `L¹(𝕋²)` periodization bounds.
* `Papers.arxiv_2603_02354.periodicHeatKernel`,
  `Papers.arxiv_2603_02354.periodicHeatKernel_nonneg`,
  `Papers.arxiv_2603_02354.integrable_periodicHeatKernel`,
  `Papers.arxiv_2603_02354.integral_periodicHeatKernel`:
  the periodic heat kernel on `𝕋²`, its nonnegativity, `L¹(𝕋²)` integrability, and unit mass.

## Source correspondence

* `Uniqueness_in_Lorentz_Spaces_of_the_2d_NSE_tex_file.tex`
  (`arXiv:2603.02354v1`, Section 2.2–2.3):
  periodization `∑_{n ∈ ℤ²} K(t, x + n)` and periodic heat kernel on `𝕋²`.

-/

public section

noncomputable section

namespace Papers.arxiv_2603_02354

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Real

/-! ### Section 1: Fundamental-domain lift, tiling integral, and `ℤ²`-periodization on `𝕋²` -/

/-- The canonical fundamental-domain lift `repVec2 : Torus2 → Vec2` into `(-1/2, 1/2]²`. -/
@[nolint defsWithUnderscore]
def repVec2 (x : Torus2) : Vec2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦ (AddCircle.equivIoc 1 (-1 / 2 : ℝ) (x i)).1

/-- Embedding of a 2D integer lattice vector `n : Fin 2 → ℤ` into `Vec2`. -/
@[nolint defsWithUnderscore]
def latticeVec2 (n : Fin 2 → ℤ) : Vec2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦ (n i : ℝ)

/-- The zero lattice vector maps to `0 : Vec2`. -/
@[simp]
theorem latticeVec2_zero : latticeVec2 0 = 0 := by
  ext i; simp [latticeVec2]

/-- Coordinate formula for `repVec2 x`. -/
theorem repVec2_apply (x : Torus2) (i : Fin 2) :
    (repVec2 x).ofLp i = (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (x i)).1 := by
  simp [repVec2]

/-- Coordinate formula for `latticeVec2 n`. -/
theorem latticeVec2_apply (n : Fin 2 → ℤ) (i : Fin 2) :
    (latticeVec2 n).ofLp i = (n i : ℝ) := by
  simp [latticeVec2]

/-- Every coordinate of `repVec2 x` lies in `(-1/2, 1/2]`. -/
theorem repVec2_mem_Ioc (x : Torus2) (i : Fin 2) :
    (repVec2 x).ofLp i ∈ Ioc (-1 / 2 : ℝ) (1 / 2) := by
  have h := (AddCircle.equivIoc 1 (-1 / 2 : ℝ) (x i)).2
  simpa [repVec2, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h

/-- Cubic distance lower bound `max(|n₀|, |n₁|) / 2 ≤ ‖repVec2 x + latticeVec2 n‖`. -/
theorem half_max_abs_le_norm_repVec2_add_latticeVec2 (x : Torus2) (n : Fin 2 → ℤ) :
    (max |(n 0 : ℝ)| |(n 1 : ℝ)|) / 2 ≤ ‖repVec2 x + latticeVec2 n‖ := by
  have hcoord (i : Fin 2) : |(n i : ℝ)| / 2 ≤ ‖repVec2 x + latticeVec2 n‖ := by
    by_cases hni : n i = 0
    · simp [hni, norm_nonneg]
    · have hrep := repVec2_mem_Ioc x i
      rw [mem_Ioc] at hrep
      have h1 : |(n i : ℝ)| / 2 ≤ |(repVec2 x).ofLp i + (n i : ℝ)| := by
        rcases le_or_gt (0 : ℤ) (n i) with hpos | hneg
        · have hp : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n i by omega)
          rw [abs_of_nonneg (by linarith [hrep.1]), abs_of_nonneg (by linarith)]
          linarith [hrep.1]
        · have hm : (n i : ℝ) ≤ -1 := by exact_mod_cast (show n i ≤ (-1 : ℤ) by omega)
          rw [abs_of_nonpos (by linarith [hrep.2]), abs_of_nonpos (by linarith)]
          linarith [hrep.2]
      have hnorm_i := PiLp.norm_apply_le (p := 2) (repVec2 x + latticeVec2 n) i
      change |(repVec2 x).ofLp i + (n i : ℝ)| ≤ ‖repVec2 x + latticeVec2 n‖ at hnorm_i
      exact h1.trans hnorm_i
  exact div_le_iff₀ zero_lt_two |>.2 (max_le ((div_le_iff₀ zero_lt_two).1 (hcoord 0))
    ((div_le_iff₀ zero_lt_two).1 (hcoord 1)))

/-- 1D summability of `(1 + |(k : ℝ)|) ^ (-3 / 2 : ℝ)` over `k : ℤ`. -/
theorem summable_one_add_abs_int_rpow_neg_three_halves :
    Summable (fun k : ℤ ↦ (1 + |(k : ℝ)|) ^ (-3 / 2 : ℝ)) := by
  have hnat : Summable (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-3 / 2 : ℝ)) := by
    have hp : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)
    have hp' : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      hp.comp_injective (fun _ _ h ↦ Nat.succ.inj h)
    refine hp'.congr fun m ↦ ?_
    push_cast
    rw [add_comm (m : ℝ) 1, ← Real.rpow_neg (by positivity),
      show -(3 / 2 : ℝ) = -3 / 2 by norm_num]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using hnat
  · refine hnat.congr fun m ↦ ?_
    simp [abs_neg]

private lemma summable_lattice_pair_bound :
    Summable (fun n : Fin 2 → ℤ ↦
      64 * ((1 + |(n 0 : ℝ)|) ^ (-3 / 2 : ℝ) * (1 + |(n 1 : ℝ)|) ^ (-3 / 2 : ℝ))) := by
  have h1d := summable_one_add_abs_int_rpow_neg_three_halves
  have h2d : Summable (fun p : ℤ × ℤ ↦
      64 * ((1 + |(p.1 : ℝ)|) ^ (-3 / 2 : ℝ) * (1 + |(p.2 : ℝ)|) ^ (-3 / 2 : ℝ))) :=
    (Summable.mul_of_nonneg h1d h1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left 64
  let hequiv : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun n ↦ (n 0, n 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun n ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact (hequiv.summable_iff).2 h2d

private lemma norm_repVec2_add_latticeVec2_rpow_neg_three_le (x : Torus2) {n : Fin 2 → ℤ}
    (hn0 : n ≠ 0) :
    ‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ) ≤
      64 * ((1 + |(n 0 : ℝ)|) ^ (-3 / 2 : ℝ) * (1 + |(n 1 : ℝ)|) ^ (-3 / 2 : ℝ)) := by
  set a : ℝ := |(n 0 : ℝ)|
  set b : ℝ := |(n 1 : ℝ)|
  set M : ℝ := max a b
  have hM1 : 1 ≤ M := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn0
    have h1 : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    fin_cases i
    · exact h1.trans (le_max_left a b)
    · exact h1.trans (le_max_right a b)
  have hM_pos : 0 < M / 2 := by linarith
  have hle := half_max_abs_le_norm_repVec2_add_latticeVec2 x n
  have ha2 : 1 + a ≤ 2 * M := by linarith [le_max_left a b]
  have hb2 : 1 + b ≤ 2 * M := by linarith [le_max_right a b]
  have hsq : (1 + a) * (1 + b) ≤ (2 * M) ^ 2 := by
    calc (1 + a) * (1 + b) ≤ (2 * M) * (2 * M) :=
          mul_le_mul ha2 hb2 (by positivity) (by positivity)
      _ = (2 * M) ^ 2 := (sq (2 * M)).symm
  have hprod_le : (2 * M) ^ (-3 : ℝ) ≤ (1 + a) ^ (-3 / 2 : ℝ) * (1 + b) ^ (-3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (2 * M) ^ (-3 : ℝ) = ((2 * M) ^ 2) ^ (-3 / 2 : ℝ) by
        rw [← Real.rpow_natCast (2 * M) 2, ← Real.rpow_mul (by positivity)]; norm_num]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
  calc ‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ)
      ≤ (M / 2) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_nonpos hM_pos hle (by norm_num)
    _ = 64 * (2 * M) ^ (-3 : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow zero_le_two (by positivity), Real.inv_rpow zero_le_two]
        have h2 : (2 : ℝ) ^ (-3 : ℝ) = (8 : ℝ)⁻¹ := by norm_num
        rw [h2]; ring
    _ ≤ 64 * ((1 + a) ^ (-3 / 2 : ℝ) * (1 + b) ^ (-3 / 2 : ℝ)) := by nlinarith

/-- Summability of `‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ)` for `n ≠ 0` uniformly in `x`. -/
theorem summable_norm_repVec2_add_latticeVec2_rpow_neg_three (x : Torus2) :
    Summable (fun n : Fin 2 → ℤ ↦
      if n = 0 then (0 : ℝ) else ‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    summable_lattice_pair_bound
  split_ifs with hn0
  · positivity
  · exact norm_repVec2_add_latticeVec2_rpow_neg_three_le x hn0

/-- Uniform off-diagonal cubic lattice constant dominating
`∑'_{n ≠ 0} ‖repVec2 x + latticeVec2 n‖⁻³`. -/
@[nolint defsWithUnderscore]
def latticeCubicTailBound : ℝ :=
  ∑' n : Fin 2 → ℤ,
    64 * ((1 + |(n 0 : ℝ)|) ^ (-3 / 2 : ℝ) * (1 + |(n 1 : ℝ)|) ^ (-3 / 2 : ℝ))

/-- Positivity of `latticeCubicTailBound`. -/
theorem latticeCubicTailBound_pos : 0 < latticeCubicTailBound :=
  summable_lattice_pair_bound.tsum_pos (fun _ ↦ by positivity) 0 (by norm_num)

/-- Off-diagonal cubic sum bound uniform in `x : Torus2`. -/
theorem tsum_norm_repVec2_add_latticeVec2_rpow_neg_three_le (x : Torus2) :
    (∑' n : Fin 2 → ℤ,
      if n = 0 then (0 : ℝ) else ‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ)) ≤
      latticeCubicTailBound := by
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (summable_norm_repVec2_add_latticeVec2_rpow_neg_three x) summable_lattice_pair_bound
  split_ifs with hn0
  · positivity
  · exact norm_repVec2_add_latticeVec2_rpow_neg_three_le x hn0

/-- `ℤ²`-periodization of a function `f : Vec2 → ℝ` onto `Torus2`. -/
@[nolint defsWithUnderscore]
def periodize2D (f : Vec2 → ℝ) (x : Torus2) : ℝ :=
  ∑' n : Fin 2 → ℤ, f (repVec2 x + latticeVec2 n)

/-- Definitional unfolding of `periodize2D`. -/
theorem periodize2D_apply (f : Vec2 → ℝ) (x : Torus2) :
    periodize2D f x = ∑' n : Fin 2 → ℤ, f (repVec2 x + latticeVec2 n) := by
  rw [periodize2D]

/-- Measurability of `repVec2 : Torus2 → Vec2`. -/
@[fun_prop]
theorem measurable_repVec2 : Measurable repVec2 := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc 1 (-1 / 2 : ℝ)).measurable.comp (measurable_pi_apply i))

/-- Local Haar `MeasureSpace` instance on `UnitAddCircle` for Fubini integration over `𝕋²`. -/
@[nolint defsWithUnderscore]
local instance instMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircle :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Tiling `lintegral` identity: for any measurable `g : Vec2 → ℝ≥0∞`,
`∫⁻ x : Torus2, ∑' n : Fin 2 → ℤ, g (repVec2 x + latticeVec2 n) ∂μT2 = ∫⁻ z : Vec2, g z`. -/
theorem lintegral_tsum_tile_eq {g : Vec2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Torus2, (∑' n : Fin 2 → ℤ, g (repVec2 x + latticeVec2 n)) ∂μT2 =
      ∫⁻ z : Vec2, g z := by
  have hmeas_n (n : Fin 2 → ℤ) : Measurable (fun x : Torus2 ↦ g (repVec2 x + latticeVec2 n)) :=
    hg.comp (measurable_repVec2.add measurable_const)
  rw [lintegral_tsum fun n ↦ (hmeas_n n).aemeasurable]
  let Q : (Fin 2 → ℤ) → Set (Fin 2 → ℝ) :=
    fun n ↦ Set.univ.pi fun i ↦ Ioc (-1 / 2 + (n i : ℝ)) (1 / 2 + (n i : ℝ))
  have hQ_meas (n : Fin 2 → ℤ) : MeasurableSet (Q n) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hQ_disj : Pairwise fun m n ↦ Disjoint (Q m) (Q n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro y hym hyn
    apply hmn; ext i
    simp only [Q, Set.mem_univ_pi, mem_Ioc] at hym hyn
    have hm := hym i; have hn := hyn i
    have hlt1 : (m i : ℝ) < (n i : ℝ) + 1 := by linarith [hm.1, hn.2]
    have hlt2 : (n i : ℝ) < (m i : ℝ) + 1 := by linarith [hn.1, hm.2]
    have hi1 : m i < n i + 1 := by exact_mod_cast hlt1
    have hi2 : n i < m i + 1 := by exact_mod_cast hlt2
    omega
  have hQ_union : (⋃ n : Fin 2 → ℤ, Q n) = Set.univ := by
    ext y
    simp only [Q, mem_iUnion, Set.mem_univ_pi, mem_Ioc, mem_univ, iff_true]
    refine ⟨fun i ↦ ⌈y i - 1 / 2⌉, fun i ↦ ?_⟩
    have hle : y i - 1 / 2 ≤ (⌈y i - 1 / 2⌉ : ℝ) := Int.le_ceil (y i - 1 / 2)
    have hlt : (⌈y i - 1 / 2⌉ : ℝ) < y i - 1 / 2 + 1 := Int.ceil_lt_add_one (y i - 1 / 2)
    have h1 : (-1 / 2 : ℝ) + (⌈y i - 1 / 2⌉ : ℝ) < y i := by
      have hid : (-1 / 2 : ℝ) + (y i - 1 / 2 + 1) = y i := by ring
      linarith
    have h2 : y i ≤ (1 / 2 : ℝ) + (⌈y i - 1 / 2⌉ : ℝ) := by
      have hid : (1 / 2 : ℝ) + (y i - 1 / 2) = y i := by ring
      linarith
    exact ⟨h1, h2⟩
  have hvol_eq : (volume : Measure Torus2) = μT2 := by
    rw [μT2_eq_pi]
    rfl
  have hterm (n : Fin 2 → ℤ) :
      ∫⁻ x : Torus2, g (repVec2 x + latticeVec2 n) ∂μT2 =
        ∫⁻ y : Fin 2 → ℝ in Q n, g (WithLp.toLp 2 y) := by
    rw [← hvol_eq, UnitAddTorus.lintegral_preimage _ (fun _ ↦ (-1 / 2 : ℝ))]
    have hset_eq : {y : Fin 2 → ℝ | ∀ i, y i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =
        Set.univ.pi fun _ ↦ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
      ext y; simp
    have hcongr : ∫⁻ y : Fin 2 → ℝ in {y : Fin 2 → ℝ | ∀ i, y i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
        g (repVec2 (fun i ↦ (y i : UnitAddCircle)) + latticeVec2 n) =
        ∫⁻ y : Fin 2 → ℝ in {y : Fin 2 → ℝ | ∀ i, y i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
          g (WithLp.toLp 2 (y + fun i ↦ (n i : ℝ))) := by
      rw [hset_eq]
      refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
        fun y hy ↦ ?_
      simp only [Set.mem_univ_pi] at hy
      congr 1; ext i
      have heq := AddCircle.equivIoc_coe_eq (p := 1) (a := (-1 / 2 : ℝ)) (hy i)
      simp [repVec2, latticeVec2, heq]
    rw [hcongr]
    let tr : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.addRight (fun i ↦ (n i : ℝ))
    have hmp : MeasurePreserving tr (volume : Measure (Fin 2 → ℝ)) volume :=
      measurePreserving_add_right volume (fun i ↦ (n i : ℝ))
    have hpre : tr ⁻¹' Q n = {y : Fin 2 → ℝ | ∀ i, y i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} := by
      ext y; simp only [tr, MeasurableEquiv.coe_addRight, mem_preimage, Q, Set.mem_univ_pi,
        Set.mem_ofPred_eq, Pi.add_apply, mem_Ioc]
      refine forall_congr' fun i ↦ ?_
      constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [← hpre, ← lintegral_indicator (hQ_meas n),
      ← hmp.lintegral_comp_emb tr.measurableEmbedding ((Q n).indicator fun z ↦ g (WithLp.toLp 2 z))]
    simp only [← Set.indicator_comp_right]
    rw [lintegral_indicator ((hQ_meas n).preimage tr.measurable)]
    rfl
  simp_rw [hterm]
  rw [← lintegral_iUnion hQ_meas hQ_disj, hQ_union, setLIntegral_univ]
  exact (PiLp.volume_preserving_toLp (ι := Fin 2)).lintegral_comp hg

private lemma lintegral_ofReal_abs_periodize2D_le {f : Vec2 → ℝ} (hf : Measurable f) :
    ∫⁻ x : Torus2, ENNReal.ofReal |periodize2D f x| ∂μT2 ≤
      ∫⁻ z : Vec2, ENNReal.ofReal |f z| := by
  have hpt (x : Torus2) :
      ENNReal.ofReal |periodize2D f x| ≤
        ∑' n : Fin 2 → ℤ, ENNReal.ofReal |f (repVec2 x + latticeVec2 n)| := by
    rw [periodize2D]
    by_cases hs : Summable (fun n ↦ |f (repVec2 x + latticeVec2 n)|)
    · have hs_norm : Summable (fun n ↦ ‖f (repVec2 x + latticeVec2 n)‖) := by
        simpa only [Real.norm_eq_abs] using hs
      have htsum_abs :
          |∑' n, f (repVec2 x + latticeVec2 n)| ≤ ∑' n, |f (repVec2 x + latticeVec2 n)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
      calc ENNReal.ofReal |∑' n, f (repVec2 x + latticeVec2 n)|
          ≤ ENNReal.ofReal (∑' n, |f (repVec2 x + latticeVec2 n)|) :=
            ENNReal.ofReal_le_ofReal htsum_abs
        _ = ∑' n, ENNReal.ofReal |f (repVec2 x + latticeVec2 n)| :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs
    · have hns : ¬Summable (fun n ↦ f (repVec2 x + latticeVec2 n)) := fun h ↦ hs h.abs
      rw [tsum_eq_zero_of_not_summable hns, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hmeas_abs : Measurable (fun z : Vec2 ↦ ENNReal.ofReal |f z|) := by
    simpa only [Real.norm_eq_abs] using hf.norm.ennreal_ofReal
  exact (lintegral_mono hpt).trans (lintegral_tsum_tile_eq hmeas_abs).le

/-- `L¹(𝕋²)` integrability for `periodize2D f`. -/
theorem integrable_periodize2D {f : Vec2 → ℝ} (hf : Measurable f) (hint : Integrable f volume) :
    Integrable (periodize2D f) μT2 := by
  have hmeas_per : Measurable (periodize2D f) :=
    Measurable.tsum fun n ↦ hf.comp (measurable_repVec2.add measurable_const)
  have hfin_rhs : ∫⁻ z : Vec2, ENNReal.ofReal |f z| < ∞ := by
    have h2 := hint.2
    rw [HasFiniteIntegral] at h2
    simpa only [Real.eNorm_eq_ofReal_abs] using h2
  refine ⟨hmeas_per.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hlt := (lintegral_ofReal_abs_periodize2D_le hf).trans_lt hfin_rhs
  simpa only [Real.eNorm_eq_ofReal_abs] using hlt

/-- `L¹(𝕋²)` norm bound `∫ x, |periodize2D f x| ∂μT2 ≤ ∫ z : Vec2, |f z|`. -/
theorem integral_abs_periodize2D_le {f : Vec2 → ℝ} (hf : Measurable f)
    (hint : Integrable f volume) :
    ∫ x : Torus2, |periodize2D f x| ∂μT2 ≤ ∫ z : Vec2, |f z| := by
  have hmeas_per : Measurable (periodize2D f) :=
    Measurable.tsum fun n ↦ hf.comp (measurable_repVec2.add measurable_const)
  have hfin_rhs : ∫⁻ z : Vec2, ENNReal.ofReal |f z| ≠ ∞ := by
    have h2 := hint.2
    rw [HasFiniteIntegral] at h2
    simpa only [Real.eNorm_eq_ofReal_abs] using h2.ne
  have h1 := integral_norm_eq_lintegral_eNorm (μ := μT2) hmeas_per.aestronglyMeasurable
  have h2 := integral_norm_eq_lintegral_eNorm (μ := volume) hf.aestronglyMeasurable
  simp only [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs] at h1 h2
  rw [h1, h2]
  exact ENNReal.toReal_mono hfin_rhs (lintegral_ofReal_abs_periodize2D_le hf)

/-! ### Section 2: Periodic heat kernel on `𝕋²` -/

/-- The periodic heat kernel `G_t(x) = ∑_{n ∈ ℤ²} (4πt)⁻¹ exp(-‖rep(x) + n‖² / (4t))` on `𝕋²`. -/
@[nolint defsWithUnderscore]
def periodicHeatKernel (t : ℝ) (x : Torus2) : ℝ :=
  periodize2D (TauCeti.heatKernel t) x

/-- Definitional unfolding of `periodicHeatKernel`. -/
theorem periodicHeatKernel_apply (t : ℝ) (x : Torus2) :
    periodicHeatKernel t x = periodize2D (TauCeti.heatKernel t) x := by
  simp [periodicHeatKernel]

/-- Nonnegativity of `periodicHeatKernel t x` for `t > 0`. -/
theorem periodicHeatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : Torus2) :
    0 ≤ periodicHeatKernel t x :=
  tsum_nonneg fun _ ↦ (TauCeti.heatKernel_pos ht _).le

/-- Spatial `L¹(𝕋²)` integrability of `periodicHeatKernel t` for `t > 0`. -/
theorem integrable_periodicHeatKernel {t : ℝ} (ht : 0 < t) :
    Integrable (periodicHeatKernel t) μT2 :=
  integrable_periodize2D (TauCeti.contDiff_heatKernel (k := 0) t).continuous.measurable
    (TauCeti.integrable_heatKernel ht)

/-- Unit-mass normalization `∫ x : Torus2, periodicHeatKernel t x ∂μT2 = 1` for `t > 0`. -/
theorem integral_periodicHeatKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : Torus2, periodicHeatKernel t x ∂μT2 = 1 := by
  have hint := integrable_periodicHeatKernel ht
  have habs : ∫ x : Torus2, |periodicHeatKernel t x| ∂μT2 ≤
      ∫ z : Vec2, |TauCeti.heatKernel t z| :=
    integral_abs_periodize2D_le (TauCeti.contDiff_heatKernel (k := 0) t).continuous.measurable
      (TauCeti.integrable_heatKernel ht)
  rw [integral_congr_ae (ae_of_all _ fun x ↦ abs_of_nonneg (periodicHeatKernel_nonneg ht x)),
    integral_congr_ae (ae_of_all _ fun z ↦ abs_of_nonneg (TauCeti.heatKernel_pos ht z).le),
    TauCeti.integral_heatKernel ht] at habs
  have hge : 1 ≤ ∫ x : Torus2, periodicHeatKernel t x ∂μT2 := by
    have hterm_int (n : Fin 2 → ℤ) :
        ∫ x : Torus2, TauCeti.heatKernel t (repVec2 x + latticeVec2 n) ∂μT2 =
          (∫⁻ x : Torus2,
            ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 n)) ∂μT2).toReal := by
      have hm : Measurable (fun x : Torus2 ↦
          TauCeti.heatKernel t (repVec2 x + latticeVec2 n)) :=
        (TauCeti.contDiff_heatKernel (k := 0) t).continuous.measurable.comp
          (measurable_repVec2.add measurable_const)
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x ↦ (TauCeti.heatKernel_pos ht _).le) hm.aestronglyMeasurable]
    have htile_eq :
        (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
          ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 n)) ∂μT2) =
        ∫⁻ z : Vec2, ENNReal.ofReal (TauCeti.heatKernel t z) := by
      have hm_all : Measurable (fun z : Vec2 ↦ ENNReal.ofReal (TauCeti.heatKernel t z)) :=
        (TauCeti.contDiff_heatKernel (k := 0) t).continuous.measurable.ennreal_ofReal
      have hlt_comm := lintegral_tsum (μ := μT2)
        (f := fun (n : Fin 2 → ℤ) (x : Torus2) ↦
          ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 n))) fun n ↦
        ((TauCeti.contDiff_heatKernel (k := 0) t).continuous.measurable.comp
          (measurable_repVec2.add measurable_const)).ennreal_ofReal.aemeasurable
      exact hlt_comm.symm.trans (lintegral_tsum_tile_eq hm_all)
    have hlt_top :
        (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
          ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 n)) ∂μT2) < ∞ := by
      rw [htile_eq]
      have hfin : ∫⁻ z : Vec2, ‖TauCeti.heatKernel t z‖ₑ < ∞ :=
        (TauCeti.integrable_heatKernel ht).hasFiniteIntegral
      simpa only [Real.eNorm_eq_ofReal_abs, abs_of_pos (TauCeti.heatKernel_pos ht _)] using hfin
    have hint_n (n : Fin 2 → ℤ) :
        Integrable (fun x : Torus2 ↦ TauCeti.heatKernel t (repVec2 x + latticeVec2 n)) μT2 := by
      refine ⟨((TauCeti.contDiff_heatKernel (k := 0) t).continuous.measurable.comp
        (measurable_repVec2.add measurable_const)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hle_n : ∫⁻ x : Torus2,
          ‖TauCeti.heatKernel t (repVec2 x + latticeVec2 n)‖ₑ ∂μT2 ≤
          ∑' m : Fin 2 → ℤ, ∫⁻ x : Torus2,
            ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 m)) ∂μT2 := by
        have heq_n : ∫⁻ x : Torus2,
            ‖TauCeti.heatKernel t (repVec2 x + latticeVec2 n)‖ₑ ∂μT2 =
            ∫⁻ x : Torus2,
              ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 n)) ∂μT2 := by
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (TauCeti.heatKernel_pos ht _)]
        rw [heq_n]
        exact le_tsum (fun m : Fin 2 → ℤ ↦ ∫⁻ x : Torus2,
          ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 m)) ∂μT2) n
      exact hle_n.trans_lt hlt_top
    have hne_top :
        (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
          ‖TauCeti.heatKernel t (repVec2 x + latticeVec2 n)‖ₑ ∂μT2) ≠ ∞ := by
      have heq_enorm :
          (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
            ‖TauCeti.heatKernel t (repVec2 x + latticeVec2 n)‖ₑ ∂μT2) =
          ∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
            ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 n)) ∂μT2 := by
        refine tsum_congr fun n ↦ lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (TauCeti.heatKernel_pos ht _)]
      rw [heq_enorm]
      exact hlt_top.ne
    have hsum_eq :
        (∑' n : Fin 2 → ℤ, ∫ x : Torus2,
          TauCeti.heatKernel t (repVec2 x + latticeVec2 n) ∂μT2) =
        ∫ x : Torus2, periodicHeatKernel t x ∂μT2 :=
      (integral_tsum (fun n ↦ (hint_n n).aestronglyMeasurable) hne_top).symm
    have h1_eq : (1 : ℝ) =
        (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
          ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 n)) ∂μT2).toReal := by
      rw [htile_eq, ← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun z ↦ (TauCeti.heatKernel_pos ht z).le)
        (TauCeti.contDiff_heatKernel (k := 0) t).continuous.aestronglyMeasurable,
        TauCeti.integral_heatKernel ht]
    have htsum_toReal :
        (∑' n : Fin 2 → ℤ, ∫⁻ x : Torus2,
          ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 n)) ∂μT2).toReal =
        ∑' n : Fin 2 → ℤ, ∫ x : Torus2,
          TauCeti.heatKernel t (repVec2 x + latticeVec2 n) ∂μT2 := by
      rw [ENNReal.tsum_toReal_eq fun n ↦ ?_]
      · exact tsum_congr fun n ↦ (hterm_int n).symm
      · have hle_n : ∫⁻ x : Torus2,
            ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 n)) ∂μT2 ≤
            ∑' m : Fin 2 → ℤ, ∫⁻ x : Torus2,
              ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 m)) ∂μT2 :=
          le_tsum (fun m : Fin 2 → ℤ ↦ ∫⁻ x : Torus2,
            ENNReal.ofReal (TauCeti.heatKernel t (repVec2 x + latticeVec2 m)) ∂μT2) n
        exact (hle_n.trans_lt hlt_top).ne
    exact (le_of_eq (h1_eq.trans htsum_toReal)).trans_eq hsum_eq
  linarith

end Papers.arxiv_2603_02354
