module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2609_25457.Basic
public import Papers.arxiv_2609_25457.LatticeWindow
public import Papers.arxiv_2609_25457.Constants

import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Pi

/-!
# $\ell_q$ Unit-Ball Volumes and Coset Capacity Bounds

Formalizes the Lebesgue volume formula for $\ell_q$-balls in $\mathbb{R}^d$
and Lemma `\label{lem:capacity}` (lattice point counting sandwich, $O_d(R^{d-1})$ asymptotic,
coset capacity estimate, unit-ball volume bounds, and uniqueness for $m > 2R$) from Section 1
and Section 3.1 of Francesco Cellarosi, *Density of large holes among power-free lattice points*
(`arXiv:2609.25457v2`, `power_free_lattice_holes_v56.tex`),
under standard Lean axioms.

## Main declarations

- **$\ell_q$-ball volume**: `lqNorm_smul`, `volume_lqBall`, `volume_lqBall_toReal`,
  `unitBallVol_le_two_pow`, `two_pow_div_factorial_le_unitBallVol`.
- **Coset capacity & lattice counting**: `deltaConst`, `half_le_deltaConst`,
  `deltaConst_le_half_dim`, `lqNorm_le_deltaConst`, `cosetWindowFinset`,
  `mem_cosetWindowFinset_iff`, `cosetWindow_card_le`, `le_cosetWindow_card`, `lattice_sandwich`,
  `exists_abs_windowCount_sub_le`, `exists_abs_cosetWindow_card_sub_le`,
  `card_cosetWindowFinset_le_one_of_lt`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{eq:volumes}` (L329–333): `volume_lqBall`, `volume_lqBall_toReal`.
- `\label{lem:capacity}` (`\label{eq:lattice-sandwich}`, L1082–1135): `deltaConst`,
  `cosetWindowFinset`, `cosetWindow_card_le`,
  `le_cosetWindow_card`, `lattice_sandwich`, `unitBallVol_le_two_pow`,
  `two_pow_div_factorial_le_unitBallVol`, `half_le_deltaConst`, `deltaConst_le_half_dim`,
  `exists_abs_windowCount_sub_le`, `exists_abs_cosetWindow_card_sub_le`,
  `card_cosetWindowFinset_le_one_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory Set
open scoped ENNReal Pointwise

/-! ### Scaling and volume of $\ell_q$-balls -/

section Volume

private lemma abs_apply_le_lqNorm {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ lqNorm d q x := by
  have htop := lqNorm_top_le_lqNorm hq x
  rw [lqNorm_top] at htop
  exact (le_ciSup (Set.finite_range _).bddAbove i).trans htop

/-- Homogeneity of the $\ell_q$ norm under scalar multiplication ($1 \le q \le \infty$). -/
theorem lqNorm_smul {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (c : ℝ) (x : Fin d → ℝ) :
    lqNorm d q (c • x) = |c| * lqNorm d q x := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  rw [lqNorm_def, lqNorm_def]
  change ‖c • WithLp.toLp q x‖ = |c| * ‖WithLp.toLp q x‖
  rw [norm_smul, Real.norm_eq_abs]

private lemma lqNorm_ball_eq_smul {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {ρ : ℝ} (hρ : 0 < ρ) :
    {x : Fin d → ℝ | lqNorm d q x ≤ ρ} = ρ • {x : Fin d → ℝ | lqNorm d q x ≤ 1} := by
  ext y; simp only [Set.mem_smul_set, Set.mem_ofPred_eq]
  refine ⟨fun hy ↦ ⟨ρ⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]⟩, ?_⟩
  · rw [lqNorm_smul hq, abs_of_pos (inv_pos.mpr hρ)]
    exact (mul_le_mul_of_nonneg_left hy (inv_pos.mpr hρ).le).trans_eq (inv_mul_cancel₀ hρ.ne')
  · rintro ⟨x, hx, rfl⟩
    rw [lqNorm_smul hq, abs_of_pos hρ]
    exact (mul_le_mul_of_nonneg_left hx hρ.le).trans_eq (mul_one ρ)

private lemma integrableOn_exp_neg_rpow_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ r)) (Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ r)) :=
    Real.continuous_exp.comp (Real.continuous_rpow_const hr.le).neg
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ r)) (Ioc 0 1) :=
    (hcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  let k : ℕ := Nat.ceil (2 / r)
  have hk_mul : (2 : ℝ) ≤ (k : ℝ) * r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hmaj : IntegrableOn (fun t : ℝ ↦ (k.factorial : ℝ) * t ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ r)) (Ioi 1) := by
    refine hmaj.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) ≤ t := (mem_Ioi.mp ht).le
    have htr_ge : 1 ≤ t ^ r := Real.one_le_rpow ht1 hr.le
    have hpow_le : t ^ (2 : ℝ) ≤ (t ^ r) ^ k := by
      calc t ^ (2 : ℝ) ≤ t ^ ((k : ℝ) * r) := Real.rpow_le_rpow_of_exponent_le ht1 hk_mul
        _ = (t ^ r) ^ (k : ℝ) := by rw [mul_comm, Real.rpow_mul (zero_le_one.trans ht1)]
        _ = (t ^ r) ^ k := Real.rpow_natCast _ k
    have hexp := Real.pow_div_factorial_le_exp (t ^ r) (zero_le_one.trans htr_ge) k
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_neg (by linarith), ← div_eq_mul_inv,
      Real.exp_neg]
    calc (Real.exp (t ^ r))⁻¹ ≤ ((t ^ r) ^ k / (k.factorial : ℝ))⁻¹ :=
          inv_anti₀ (div_pos (pow_pos (zero_lt_one.trans_le htr_ge) _) (by positivity)) hexp
      _ = (k.factorial : ℝ) / (t ^ r) ^ k := inv_div _ _
      _ ≤ (k.factorial : ℝ) / t ^ (2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) _) hpow_le
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact h1.union h2

private lemma lintegral_exp_neg_rpow_Ioi {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t ^ r)) =
      ENNReal.ofReal (Real.Gamma (1 / r + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_rpow_Ioi hr)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_exp_neg_rpow hr]

private lemma lintegral_exp_neg_abs_rpow {p : ℝ} (hp : 0 < p) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-|t| ^ p)) =
      ENNReal.ofReal (2 * Real.Gamma (1 + 1 / p)) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-|t| ^ p))
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
    ((Real.continuous_rpow_const hp.le).comp continuous_abs).neg).measurable
  have hpos : ∫⁻ t in Ioi (0 : ℝ), g t = ENNReal.ofReal (Real.Gamma (1 / p + 1)) := by
    have hcongr : ∫⁻ t in Ioi (0 : ℝ), g t =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t ^ p)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        simp only [g, abs_of_pos (Set.mem_Ioi.mp ht)]
    exact hcongr.trans (lintegral_exp_neg_rpow_Ioi hp)
  have hneg : ∫⁻ t in (Ioi (0 : ℝ))ᶜ, g t = ∫⁻ t in Ioi (0 : ℝ), g t := by
    rw [compl_Ioi, ← restrict_Iio_eq_restrict_Iic,
      show Iio (0 : ℝ) = Neg.neg ⁻¹' Ioi 0 from by ext t; simp]
    simpa [g, abs_neg] using
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
        (s := Ioi (0 : ℝ)) measurableSet_Ioi hg_meas
  have hsum := lintegral_add_compl (μ := (volume : Measure ℝ)) g (measurableSet_Ioi (a := (0 : ℝ)))
  rw [hneg, hpos, ← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul zero_le_two, add_comm] at hsum
  exact hsum.symm

private lemma lintegral_exp_neg_eq_Ioo {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S : α → ℝ} (hS_nn : ∀ x, 0 ≤ S x) (hS_m : Measurable S) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-S x)) ∂μ =
      ∫⁻ u in Ioo (0 : ℝ) 1, μ {x | u ≤ Real.exp (-S x)} := by
  have hmeas : Measurable (fun x ↦ Real.exp (-S x)) := Real.continuous_exp.measurable.comp hS_m.neg
  have hlayer := lintegral_eq_lintegral_meas_le μ
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hmeas.aemeasurable
  have hIoi1 : ∫⁻ u in Ioi (1 : ℝ), μ {x | u ≤ Real.exp (-S x)} = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi fun u hu ↦ ?_
    have hemp : {x | u ≤ Real.exp (-S x)} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hS_nn x))).trans_lt (mem_Ioi.mp hu)
    simp [hemp]
  rw [hlayer, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, hIoi1, add_zero,
    ← restrict_Ioo_eq_restrict_Ioc]

private lemma lintegral_Ioo_neg_log_rpow {a : ℝ} (ha : 0 < a) :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log u) ^ a) =
      ENNReal.ofReal (Real.Gamma (1 + a)) := by
  let r : ℝ := 1 / a
  have hr : 0 < r := one_div_pos.mpr ha
  let S : ℝ → ℝ := fun t ↦ (max t 0) ^ r
  have hS_m : Measurable S :=
    ((Real.continuous_rpow_const hr.le).comp (continuous_id.max continuous_const)).measurable
  have hS_nn : ∀ t, 0 ≤ S t := fun t ↦ Real.rpow_nonneg (le_max_right t 0) r
  have hlayer := lintegral_exp_neg_eq_Ioo (volume.restrict (Ioi (0 : ℝ))) hS_nn hS_m
  have hLHS : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-S t)) =
      ENNReal.ofReal (Real.Gamma (1 + a)) := by
    have hcongr : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-S t)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t ^ r)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        simp only [S, max_eq_left (Set.mem_Ioi.mp ht).le]
    simpa [r, one_div_one_div, add_comm] using hcongr.trans (lintegral_exp_neg_rpow_Ioi hr)
  have hRHS : ∫⁻ u in Ioo (0 : ℝ) 1,
        (volume.restrict (Ioi (0 : ℝ))) {t | u ≤ Real.exp (-S t)} =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log u) ^ a) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rcases mem_Ioo.mp hu with ⟨hu0, hu1⟩
    have hlog_pos : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu0 hu1)
    have hset : {t : ℝ | u ≤ Real.exp (-S t)} ∩ Ioi 0 = Ioc 0 ((-Real.log u) ^ a) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioc]
      rw [← Real.log_le_iff_le_exp hu0, le_neg]
      refine ⟨fun ⟨hle, ht0⟩ ↦ ⟨ht0, ?_⟩, fun ⟨ht0, htle⟩ ↦ ⟨?_, ht0⟩⟩
      · have hle' : t ^ r ≤ -Real.log u := by simpa [S, max_eq_left ht0.le] using hle
        calc t = (t ^ r) ^ a := by rw [← Real.rpow_mul ht0.le]; simp [r, ha.ne']
          _ ≤ (-Real.log u) ^ a := Real.rpow_le_rpow (Real.rpow_nonneg ht0.le _) hle' ha.le
      · simp only [S, max_eq_left ht0.le]
        calc t ^ r ≤ ((-Real.log u) ^ a) ^ r := Real.rpow_le_rpow ht0.le htle hr.le
          _ = -Real.log u := by rw [← Real.rpow_mul hlog_pos.le]; simp [r, ha.ne']
    have hm_set : MeasurableSet {t : ℝ | u ≤ Real.exp (-S t)} :=
      measurableSet_le measurable_const (Real.continuous_exp.measurable.comp hS_m.neg)
    simp only [Measure.restrict_apply hm_set, hset, Real.volume_Ioc, sub_zero]
  exact hRHS.symm.trans (hlayer.symm.trans hLHS)

private lemma volume_lqBall_unit {d : ℕ} (hd : 1 ≤ d) {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    volume {x : Fin d → ℝ | lqNorm d q x ≤ 1} = ENNReal.ofReal (unitBallVol d q) := by
  let p : ℝ := q.toReal
  have hp_pos : 0 < p := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hqt
  let B₁ : Set (Fin d → ℝ) := {x | lqNorm d q x ≤ 1}
  let S : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i : Fin d, |x i| ^ p
  have hS_cont : Continuous S := by
    suffices ∀ s : Finset (Fin d), Continuous (fun x : Fin d → ℝ ↦ ∑ i ∈ s, |x i| ^ p) from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      refine (((Real.continuous_rpow_const hp_pos.le).comp
        (continuous_abs.comp (continuous_apply a))).add ih).congr fun x ↦ ?_
      simp [Finset.sum_insert ha]
  have hS_eq : ∀ x : Fin d → ℝ, S x = (lqNorm d q x) ^ p := fun x ↦ by
    rw [lqNorm_of_ne_top (lt_of_lt_of_le zero_lt_one hq) hqt x, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hprod : ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (Real.exp (-S x)) =
      ENNReal.ofReal ((2 * Real.Gamma (1 + 1 / p)) ^ d) := by
    let f : Fin d → ℝ → ℝ≥0∞ := fun _ t ↦ ENNReal.ofReal (Real.exp (-|t| ^ p))
    have hsplit : ∀ x : Fin d → ℝ, ENNReal.ofReal (Real.exp (-S x)) = ∏ i : Fin d, f i (x i) :=
      fun x ↦ by
        simp only [S, ← Finset.sum_neg_distrib, Real.exp_sum, f]
        exact ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le
    simp_rw [hsplit]
    rw [MeasureTheory.volume_pi,
      TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin d ↦ (volume : Measure ℝ)) (f := f)
        fun _ ↦ ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
          ((Real.continuous_rpow_const hp_pos.le).comp continuous_abs).neg).measurable]
    simp only [f, Finset.prod_const, Finset.card_fin, lintegral_exp_neg_abs_rpow hp_pos]
    rw [← ENNReal.ofReal_pow (mul_nonneg zero_le_two (Real.Gamma_pos_of_pos (by positivity)).le)]
  have hlayer := lintegral_exp_neg_eq_Ioo (volume : Measure (Fin d → ℝ))
    (fun x ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hS_cont.measurable
  have hcongr : ∫⁻ u in Ioo (0 : ℝ) 1, volume {x : Fin d → ℝ | u ≤ Real.exp (-S x)} =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log u) ^ ((d : ℝ) / p)) * volume B₁ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rcases mem_Ioo.mp hu with ⟨hu0, hu1⟩
    have hlog_pos : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu0 hu1)
    let ρ : ℝ := (-Real.log u) ^ (1 / p)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hlog_pos _
    have hset : {x : Fin d → ℝ | u ≤ Real.exp (-S x)} = {x : Fin d → ℝ | lqNorm d q x ≤ ρ} := by
      ext x; simp only [Set.mem_ofPred_eq]
      have hnn := lqNorm_nonneg d q x
      rw [← Real.log_le_iff_le_exp hu0, le_neg, hS_eq]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · calc lqNorm d q x = ((lqNorm d q x) ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul hnn]; simp [hp_pos.ne']
          _ ≤ (-Real.log u) ^ (1 / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h (one_div_nonneg.mpr hp_pos.le)
      · calc (lqNorm d q x) ^ p ≤ ρ ^ p := Real.rpow_le_rpow hnn h hp_pos.le
          _ = -Real.log u := by
              simp only [ρ]; rw [← Real.rpow_mul hlog_pos.le]; simp [hp_pos.ne']
    rw [hset, lqNorm_ball_eq_smul hq hρ_pos, Measure.addHaar_smul_of_nonneg volume hρ_pos.le,
      Module.finrank_fin_fun]
    congr 2
    simp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le, one_div_mul_eq_div]
  have hB₁_lt : volume B₁ ≠ ⊤ := by
    have hsub : B₁ ⊆ Set.Icc (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ 1) := fun x hx ↦
      ⟨fun i ↦ (abs_le.mp ((abs_apply_le_lqNorm hq x i).trans hx)).1,
       fun i ↦ (abs_le.mp ((abs_apply_le_lqNorm hq x i).trans hx)).2⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Real.volume_Icc_pi]
    exact (ENNReal.prod_lt_top (fun _ _ ↦ ENNReal.ofReal_lt_top)).ne
  have heq : ENNReal.ofReal (Real.Gamma (1 + (d : ℝ) / p)) * volume B₁ =
      ENNReal.ofReal ((2 * Real.Gamma (1 + 1 / p)) ^ d) := by
    calc ENNReal.ofReal (Real.Gamma (1 + (d : ℝ) / p)) * volume B₁
        = ∫⁻ u in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((-Real.log u) ^ ((d : ℝ) / p)) * volume B₁ := by
          rw [lintegral_mul_const' _ _ hB₁_lt,
            lintegral_Ioo_neg_log_rpow (div_pos (Nat.cast_pos.mpr hd) hp_pos)]
      _ = ENNReal.ofReal ((2 * Real.Gamma (1 + 1 / p)) ^ d) :=
          hcongr.symm.trans (hlayer.symm.trans hprod)
  have hG_pos : 0 < Real.Gamma (1 + (d : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
  rw [unitBallVol_of_ne_top d hqt, ENNReal.ofReal_div_of_pos hG_pos,
    ENNReal.eq_div_iff (ENNReal.ofReal_ne_zero_iff.mpr hG_pos) ENNReal.ofReal_ne_top]
  exact heq

private lemma unitBallVol_zero_dim (q : ℝ≥0∞) : unitBallVol 0 q = 1 := by
  rcases eq_or_ne q ⊤ with rfl | hqt
  · simp
  · rw [unitBallVol_of_ne_top 0 hqt]; simp

/-- The Lebesgue volume of the closed $\ell_q$-ball $\{x \in \mathbb{R}^d : \|x\|_q \le \rho\}$
for $1 \le q \le \infty$ and $\rho \ge 0$ equals $v_{d,q} \rho^d$. -/
theorem volume_lqBall {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume {x : Fin d → ℝ | lqNorm d q x ≤ ρ} = ENNReal.ofReal (unitBallVol d q * ρ ^ d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : {x : Fin 0 → ℝ | lqNorm 0 q x ≤ ρ} = Set.univ := by
      ext x; have hx0 : x = 0 := Subsingleton.elim x 0
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; rw [hx0, lqNorm_zero]; exact hρ
    have hvol1 : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by
      have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ ↦ Set.univ := by ext; simp
      rw [hpi, MeasureTheory.volume_pi_pi]; simp
    rw [huniv, hvol1, unitBallVol_zero_dim q, pow_zero, mul_one, ENNReal.ofReal_one]
  · rcases eq_or_ne q ⊤ with rfl | hqt
    · have hbox : {x : Fin d → ℝ | lqNorm d ⊤ x ≤ ρ} =
          Set.Icc (fun _ : Fin d ↦ -ρ) (fun _ : Fin d ↦ ρ) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, lqNorm_top, Pi.le_def]
        have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        rw [ciSup_le_iff (Set.finite_range _).bddAbove]; simp only [abs_le]; exact forall_and
      rw [hbox, Real.volume_Icc_pi, Finset.prod_const, Finset.card_fin,
        show ρ - -ρ = 2 * ρ by ring, ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hρ),
        unitBallVol_top, ← mul_pow]
    · rcases eq_or_lt_of_le hρ with rfl | hρ_pos
      · have hzero : {x : Fin d → ℝ | lqNorm d q x ≤ 0} = Set.Icc (0 : Fin d → ℝ) 0 := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
          refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [le_antisymm h2 h1, lqNorm_zero]⟩
          have hx0 : ∀ i : Fin d, x i = 0 := fun i ↦
            abs_eq_zero.mp (le_antisymm ((abs_apply_le_lqNorm hq x i).trans hx) (abs_nonneg _))
          exact ⟨fun i ↦ (hx0 i).ge, fun i ↦ (hx0 i).le⟩
        rw [hzero, Real.volume_Icc_pi]; simp [hd.ne']
      · rw [lqNorm_ball_eq_smul hq hρ_pos, Measure.addHaar_smul_of_nonneg volume hρ_pos.le,
          Module.finrank_fin_fun, volume_lqBall_unit hd hq hqt,
          ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le _), mul_comm (ρ ^ d)]

/-- Real-valued Lebesgue volume of the closed $\ell_q$-ball
$\{x \in \mathbb{R}^d : \|x\|_q \le \rho\}$ for $1 \le q \le \infty$ and $\rho \ge 0$. -/
theorem volume_lqBall_toReal {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (volume {x : Fin d → ℝ | lqNorm d q x ≤ ρ}).toReal = unitBallVol d q * ρ ^ d := by
  rw [volume_lqBall hq hρ, ENNReal.toReal_ofReal
    (mul_nonneg (unitBallVol_pos d q).le (pow_nonneg hρ d))]

/-- Upper bound $v_{d,q} \le 2^d$ for all $d \in \mathbb{N}$ and $1 \le q \le \infty$. -/
theorem unitBallVol_le_two_pow (d : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    unitBallVol d q ≤ (2 : ℝ) ^ d := by
  have hsub : {x : Fin d → ℝ | lqNorm d q x ≤ 1} ⊆ {x : Fin d → ℝ | lqNorm d ⊤ x ≤ 1} :=
    fun x hx ↦ (lqNorm_top_le_lqNorm hq x).trans hx
  have hvol := measure_mono (μ := (volume : Measure (Fin d → ℝ))) hsub
  rw [volume_lqBall hq zero_le_one, volume_lqBall le_top zero_le_one,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (unitBallVol_pos d ⊤).le (by simp))] at hvol
  simpa [unitBallVol_top] using hvol

/-- Lower bound $2^d / d! \le v_{d,q}$ for all $d \in \mathbb{N}$ and $1 \le q \le \infty$. -/
theorem two_pow_div_factorial_le_unitBallVol (d : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    (2 : ℝ) ^ d / (Nat.factorial d : ℝ) ≤ unitBallVol d q := by
  have hsub : {x : Fin d → ℝ | lqNorm d 1 x ≤ 1} ⊆ {x : Fin d → ℝ | lqNorm d q x ≤ 1} :=
    fun x hx ↦ (lqNorm_le_one hq x).trans hx
  have hvol := measure_mono (μ := (volume : Measure (Fin d → ℝ))) hsub
  rw [volume_lqBall le_rfl zero_le_one, volume_lqBall hq zero_le_one,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (unitBallVol_pos d q).le (by simp))] at hvol
  simpa [unitBallVol_one] using hvol

end Volume

/-! ### Coset capacity and lattice point counting -/

section Capacity

/-- Half the $\ell_q$-diameter of a unit cube: $\delta_{d,q} = d^{1/q}/2$ for $q < \infty$ and
$\delta_{d,\infty} = 1/2$. -/
noncomputable def deltaConst (d : ℕ) (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then 1 / 2 else (d : ℝ) ^ (1 / q.toReal) / 2

theorem deltaConst_def (d : ℕ) (q : ℝ≥0∞) :
    deltaConst d q = if q = ⊤ then 1 / 2 else (d : ℝ) ^ (1 / q.toReal) / 2 := rfl

@[simp]
theorem deltaConst_top (d : ℕ) : deltaConst d ⊤ = 1 / 2 := by simp [deltaConst]

theorem deltaConst_of_ne_top (d : ℕ) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    deltaConst d q = (d : ℝ) ^ (1 / q.toReal) / 2 := by simp [deltaConst, hq]

theorem deltaConst_nonneg (d : ℕ) (q : ℝ≥0∞) : 0 ≤ deltaConst d q := by
  rcases eq_or_ne q ⊤ with rfl | hqt
  · norm_num [deltaConst]
  · rw [deltaConst_of_ne_top d hqt]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) zero_le_two

/-- Lower bound $\frac{1}{2} \le \delta_{d,q}$ for $d \ge 1$ and $1 \le q \le \infty$. -/
theorem half_le_deltaConst {d : ℕ} (hd : 1 ≤ d) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    1 / 2 ≤ deltaConst d q := by
  rcases eq_or_ne q ⊤ with rfl | hqt
  · simp
  · rw [deltaConst_of_ne_top d hqt]
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hqt
    have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpow : 1 ≤ (d : ℝ) ^ (1 / q.toReal) :=
      Real.one_le_rpow hd_one (one_div_nonneg.mpr hq_pos.le)
    linarith

/-- Upper bound $\delta_{d,q} \le \frac{d}{2}$ for $d \ge 1$ and $1 \le q \le \infty$. -/
theorem deltaConst_le_half_dim {d : ℕ} (hd : 1 ≤ d) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    deltaConst d q ≤ (d : ℝ) / 2 := by
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rcases eq_or_ne q ⊤ with rfl | hqt
  · rw [deltaConst_top]; linarith
  · rw [deltaConst_of_ne_top d hqt]
    have hq_one : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
    have hexp : 1 / q.toReal ≤ 1 := div_le_one_of_le₀ hq_one (by positivity)
    have hpow : (d : ℝ) ^ (1 / q.toReal) ≤ (d : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hd_one hexp
    linarith

/-- Any vector in $[-1/2, 1/2]^d$ has $\ell_q$-norm at most $\delta_{d,q}$
($1 \le q \le \infty$). -/
theorem lqNorm_le_deltaConst {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {z : Fin d → ℝ}
    (hz : ∀ i : Fin d, |z i| ≤ 1 / 2) : lqNorm d q z ≤ deltaConst d q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim z 0, lqNorm_zero]; exact deltaConst_nonneg 0 q
  · rcases eq_or_ne q ⊤ with rfl | hqt
    · rw [deltaConst_top, lqNorm_top]
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact ciSup_le hz
    · rw [deltaConst_of_ne_top d hqt,
        lqNorm_of_ne_top (lt_of_lt_of_le zero_lt_one hq) hqt z]
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hqt
      have hsum : ∑ i : Fin d, |z i| ^ q.toReal ≤ (d : ℝ) * (1 / 2 : ℝ) ^ q.toReal := by
        calc ∑ i : Fin d, |z i| ^ q.toReal
            ≤ ∑ _ : Fin d, (1 / 2 : ℝ) ^ q.toReal := Finset.sum_le_sum fun i _ ↦
              Real.rpow_le_rpow (abs_nonneg _) (hz i) hq_pos.le
          _ = (d : ℝ) * (1 / 2 : ℝ) ^ q.toReal := by simp
      calc (∑ i : Fin d, |z i| ^ q.toReal) ^ (1 / q.toReal)
          ≤ ((d : ℝ) * (1 / 2 : ℝ) ^ q.toReal) ^ (1 / q.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              hsum (one_div_nonneg.mpr hq_pos.le)
        _ = (d : ℝ) ^ (1 / q.toReal) * ((1 / 2 : ℝ) ^ q.toReal) ^ (1 / q.toReal) :=
            Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg (by norm_num) _)
        _ = (d : ℝ) ^ (1 / q.toReal) / 2 := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
              mul_one_div_cancel hq_pos.ne', Real.rpow_one, mul_one_div]

/-- The finite intersection $(v + (m\mathbb{Z})^d) \cap P_{d,q}(R)$ of a coset of
$(m\mathbb{Z})^d$ with the $\ell_q$-ball window $P_{d,q}(R)$. -/
noncomputable def cosetWindowFinset (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (m : ℕ) (v : Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  (windowFinset d q R).filter (fun n ↦ ∀ i : Fin d, (n i : ZMod m) = (v i : ZMod m))

theorem cosetWindowFinset_def (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (m : ℕ) (v : Fin d → ℤ) :
    cosetWindowFinset d q R m v =
      (windowFinset d q R).filter (fun n ↦ ∀ i : Fin d, (n i : ZMod m) = (v i : ZMod m)) := rfl

@[simp, grind =]
theorem mem_cosetWindowFinset_iff {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} {m : ℕ}
    {v n : Fin d → ℤ} :
    n ∈ cosetWindowFinset d q R m v ↔
      lqNorm d q (fun i ↦ (n i : ℝ)) ≤ R ∧ ∀ i : Fin d, (n i : ZMod m) = (v i : ZMod m) := by
  simp only [cosetWindowFinset, Finset.mem_filter, mem_windowFinset_iff hq]

@[simp]
theorem cosetWindowFinset_one_zero (d : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    cosetWindowFinset d q R 1 0 = windowFinset d q R := by
  ext n
  simp only [cosetWindowFinset, Finset.mem_filter, and_iff_left_iff_imp]
  intro _ i
  exact Subsingleton.elim _ _

private noncomputable def scaledUnitCube (d m : ℕ) (n : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i : Fin d ↦
    Set.Ico ((n i : ℝ) / (m : ℝ) - 1 / 2) ((n i : ℝ) / (m : ℝ) + 1 / 2)

private lemma volume_scaledUnitCube (d m : ℕ) (n : Fin d → ℤ) :
    volume (scaledUnitCube d m n) = 1 := by
  simp only [scaledUnitCube, Real.volume_pi_Ico]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  ring_nf
  exact ENNReal.ofReal_one

private lemma measurableSet_scaledUnitCube (d m : ℕ) (n : Fin d → ℤ) :
    MeasurableSet (scaledUnitCube d m n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma lqNorm_div_nat {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {m : ℕ} (hm : 0 < (m : ℝ))
    (n : Fin d → ℤ) :
    lqNorm d q (fun i ↦ (n i : ℝ) / (m : ℝ)) = lqNorm d q (fun i ↦ (n i : ℝ)) / (m : ℝ) := by
  rw [show (fun i ↦ (n i : ℝ) / (m : ℝ)) = (1 / (m : ℝ)) • (fun i ↦ (n i : ℝ)) from
      funext fun i ↦ by simp [div_eq_inv_mul],
    lqNorm_smul hq, abs_of_pos (one_div_pos.mpr hm), one_div_mul_eq_div]

private lemma lqNorm_sub_center_le {d m : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {n : Fin d → ℤ}
    {y : Fin d → ℝ} (hy : y ∈ scaledUnitCube d m n) :
    lqNorm d q (y - fun i ↦ (n i : ℝ) / (m : ℝ)) ≤ deltaConst d q := by
  refine lqNorm_le_deltaConst hq fun i ↦ ?_
  have hyi := Set.mem_Ico.mp (hy i (Set.mem_univ i))
  rw [Pi.sub_apply]
  exact abs_le.mpr ⟨by linarith [hyi.1], by linarith [hyi.2]⟩

private lemma exists_coord_abs_sub_ge_of_mem_cosetWindow {d : ℕ} {q : ℝ≥0∞} {R : ℝ} {m : ℕ}
    {v x y : Fin d → ℤ} (hx : x ∈ cosetWindowFinset d q R m v)
    (hy : y ∈ cosetWindowFinset d q R m v) (hxy : x ≠ y) :
    ∃ i : Fin d, (m : ℝ) ≤ |(x i : ℝ) - (y i : ℝ)| := by
  have hne : ∃ i : Fin d, x i ≠ y i := by
    by_contra hall; push Not at hall; exact hxy (funext hall)
  rcases hne with ⟨i, hi⟩
  have heq_mod : (x i : ZMod m) = (y i : ZMod m) :=
    ((Finset.mem_filter.mp hx).2 i).trans ((Finset.mem_filter.mp hy).2 i).symm
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) m).mp heq_mod
  have hk_ne : k ≠ 0 := fun hk0 ↦ hi (by rw [hk0, mul_zero, sub_eq_zero] at hk; exact hk.symm)
  refine ⟨i, ?_⟩
  have hkR : (y i : ℝ) - (x i : ℝ) = (m : ℝ) * (k : ℝ) := by exact_mod_cast hk
  rw [abs_sub_comm, hkR, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg m)
    (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk_ne)

private lemma pairwiseDisjoint_scaledUnitCube {d : ℕ} (q : ℝ≥0∞) (R : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (v : Fin d → ℤ) :
    Set.PairwiseDisjoint (cosetWindowFinset d q R m v : Set (Fin d → ℤ)) (scaledUnitCube d m) := by
  intro n₁ hn₁ n₂ hn₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨i, hi⟩ := exists_coord_abs_sub_ge_of_mem_cosetWindow hn₁ hn₂ hne
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 := Set.mem_Ico.mp (hy₁ i (Set.mem_univ i))
  have h2 := Set.mem_Ico.mp (hy₂ i (Set.mem_univ i))
  have hlt : |(n₁ i : ℝ) / (m : ℝ) - (n₂ i : ℝ) / (m : ℝ)| < 1 :=
    abs_lt.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  rw [← sub_div, abs_div, abs_of_pos hm_pos, div_lt_one hm_pos] at hlt
  linarith

/-- Upper capacity bound: $\#((v + (m\mathbb{Z})^d) \cap P_{d,q}(R)) \le
v_{d,q} (R/m + \delta_{d,q})^d$ for $1 \le q \le \infty$, $R \ge 0$, $m \ge 1$. -/
theorem cosetWindow_card_le {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R)
    {m : ℕ} (hm : 1 ≤ m) (v : Fin d → ℤ) :
    ((cosetWindowFinset d q R m v).card : ℝ) ≤
      unitBallVol d q * (R / (m : ℝ) + deltaConst d q) ^ d := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_nn : 0 ≤ R / (m : ℝ) + deltaConst d q :=
    add_nonneg (div_nonneg hR hm_pos.le) (deltaConst_nonneg d q)
  have hsub : (⋃ n ∈ cosetWindowFinset d q R m v, scaledUnitCube d m n) ⊆
      {y : Fin d → ℝ | lqNorm d q y ≤ R / (m : ℝ) + deltaConst d q} := by
    intro y hy
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hy ⊢
    rcases hy with ⟨n, hn, hy_cube⟩
    have hn_mem := (mem_cosetWindowFinset_iff hq).mp hn
    let c : Fin d → ℝ := fun i ↦ (n i : ℝ) / (m : ℝ)
    have hc_norm : lqNorm d q c ≤ R / (m : ℝ) := by
      rw [lqNorm_div_nat hq hm_pos]
      exact div_le_div_of_nonneg_right hn_mem.1 hm_pos.le
    calc lqNorm d q y = lqNorm d q (c + (y - c)) := by rw [add_sub_cancel]
      _ ≤ lqNorm d q c + lqNorm d q (y - c) := lqNorm_add_le hq c (y - c)
      _ ≤ R / (m : ℝ) + deltaConst d q := add_le_add hc_norm (lqNorm_sub_center_le hq hy_cube)
  have hvol := measure_mono (μ := (volume : Measure (Fin d → ℝ))) hsub
  rw [measure_biUnion_finset (pairwiseDisjoint_scaledUnitCube q R hm v)
      (fun n _ ↦ measurableSet_scaledUnitCube d m n),
    Finset.sum_congr rfl (fun n _ ↦ volume_scaledUnitCube d m n),
    Finset.sum_const, nsmul_eq_mul, mul_one, volume_lqBall hq hr_nn] at hvol
  have hcast : ((cosetWindowFinset d q R m v).card : ℝ≥0∞) =
      ENNReal.ofReal ((cosetWindowFinset d q R m v).card : ℝ) := by simp
  rw [hcast, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (unitBallVol_pos d q).le (pow_nonneg hr_nn d))] at hvol
  exact hvol

/-- Lower capacity bound: $v_{d,q} \max(0, R/m - \delta_{d,q})^d \le
\#((v + (m\mathbb{Z})^d) \cap P_{d,q}(R))$ for $1 \le q \le \infty$, $R \ge 0$, $m \ge 1$. -/
theorem le_cosetWindow_card {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R)
    {m : ℕ} (hm : 1 ≤ m) (v : Fin d → ℤ) :
    unitBallVol d q * (max 0 (R / (m : ℝ) - deltaConst d q)) ^ d ≤
      ((cosetWindowFinset d q R m v).card : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rcases le_or_gt (R / (m : ℝ) - deltaConst d q) 0 with hneg | hpos
  · rw [max_eq_left hneg]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h0 : (0 : Fin 0 → ℤ) ∈ cosetWindowFinset 0 q R m v := by
        rw [mem_cosetWindowFinset_iff hq]
        have hx0 : (fun i : Fin 0 ↦ (((0 : Fin 0 → ℤ) i : ℤ) : ℝ)) = 0 := Subsingleton.elim _ 0
        exact ⟨by rw [hx0, lqNorm_zero]; exact hR, fun i ↦ i.elim0⟩
      rw [unitBallVol_zero_dim q, pow_zero, mul_one]
      exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
    · rw [zero_pow hd.ne', mul_zero]
      exact Nat.cast_nonneg _
  · rw [max_eq_right hpos.le]
    let r : ℝ := R / (m : ℝ) - deltaConst d q
    have hsub : {y : Fin d → ℝ | lqNorm d q y ≤ r} ⊆
        ⋃ n ∈ cosetWindowFinset d q R m v, scaledUnitCube d m n := by
      intro y hy
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hy ⊢
      let k : Fin d → ℤ := fun i ↦ ⌊y i - (v i : ℝ) / (m : ℝ) + 1 / 2⌋
      let n : Fin d → ℤ := fun i ↦ v i + (m : ℤ) * k i
      let c : Fin d → ℝ := fun i ↦ (n i : ℝ) / (m : ℝ)
      have hc_eq : ∀ i : Fin d, c i = (v i : ℝ) / (m : ℝ) + (k i : ℝ) := fun i ↦ by
        simp only [c, n, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        rw [add_div, mul_div_cancel_left₀ _ hm_pos.ne']
      have hy_cube : y ∈ scaledUnitCube d m n := fun i _ ↦ by
        have hk_lo : (k i : ℝ) ≤ y i - (v i : ℝ) / (m : ℝ) + 1 / 2 := Int.floor_le _
        have hk_hi : y i - (v i : ℝ) / (m : ℝ) + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
        change c i - 1 / 2 ≤ y i ∧ y i < c i + 1 / 2
        rw [hc_eq i]
        exact ⟨by linarith, by linarith⟩
      have hdiff_norm : lqNorm d q (c - y) ≤ deltaConst d q := by
        rw [show c - y = -(y - c) from (neg_sub _ _).symm, lqNorm_neg]
        exact lqNorm_sub_center_le hq hy_cube
      have hc_norm : lqNorm d q c ≤ R / (m : ℝ) := by
        calc lqNorm d q c = lqNorm d q (y + (c - y)) := by rw [add_sub_cancel]
          _ ≤ lqNorm d q y + lqNorm d q (c - y) := lqNorm_add_le hq y (c - y)
          _ ≤ r + deltaConst d q := add_le_add hy hdiff_norm
          _ = R / (m : ℝ) := by simp [r]
      have hn_norm : lqNorm d q (fun i ↦ (n i : ℝ)) ≤ R := by
        rw [lqNorm_div_nat hq hm_pos] at hc_norm
        exact (div_le_div_iff_of_pos_right hm_pos).mp hc_norm
      exact ⟨n, (mem_cosetWindowFinset_iff hq).mpr ⟨hn_norm, fun i ↦ by simp [n]⟩, hy_cube⟩
    have hbound := (measure_mono (μ := (volume : Measure (Fin d → ℝ))) hsub).trans
      (measure_biUnion_finset_le _ _)
    rw [Finset.sum_congr rfl (fun n _ ↦ volume_scaledUnitCube d m n), Finset.sum_const,
      nsmul_eq_mul, mul_one, volume_lqBall hq hpos.le] at hbound
    have hcast : ((cosetWindowFinset d q R m v).card : ℝ≥0∞) =
        ENNReal.ofReal ((cosetWindowFinset d q R m v).card : ℝ) := by simp
    rw [hcast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hbound
    exact hbound

/-- Lattice-point counting sandwich (`eq:lattice-sandwich`):
$v_{d,q}(R - \delta_{d,q})_+^d \le N_{d,q}(R) \le v_{d,q}(R + \delta_{d,q})^d$. -/
theorem lattice_sandwich {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) :
    unitBallVol d q * (max 0 (R - deltaConst d q)) ^ d ≤ (windowCount d q R : ℝ) ∧
      (windowCount d q R : ℝ) ≤ unitBallVol d q * (R + deltaConst d q) ^ d := by
  have hlo := le_cosetWindow_card hq hR le_rfl (0 : Fin d → ℤ)
  have hhi := cosetWindow_card_le hq hR le_rfl (0 : Fin d → ℤ)
  simpa [cosetWindowFinset_one_zero, windowCount_def] using And.intro hlo hhi

private lemma pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ d : ℕ, 1 ≤ d → b ^ d - a ^ d ≤ (b - a) * (d : ℝ) * b ^ (d - 1)
  | 0, hd => absurd hd (by omega)
  | 1, _ => by simp
  | d + 2, _ => by
    have ih := pow_sub_pow_le ha hab (d + 1) (by omega)
    have hb : 0 ≤ b := ha.trans hab
    have hsplit : b ^ (d + 2) - a ^ (d + 2) =
        (b - a) * b ^ (d + 1) + a * (b ^ (d + 1) - a ^ (d + 1)) := by ring
    rw [hsplit]
    have hstep : a * (b ^ (d + 1) - a ^ (d + 1)) ≤
        b * ((b - a) * ((d + 1 : ℕ) : ℝ) * b ^ d) := by
      calc a * (b ^ (d + 1) - a ^ (d + 1))
          ≤ b * (b ^ (d + 1) - a ^ (d + 1)) :=
            mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _))
        _ ≤ b * ((b - a) * ((d + 1 : ℕ) : ℝ) * b ^ d) := mul_le_mul_of_nonneg_left ih hb
    calc (b - a) * b ^ (d + 1) + a * (b ^ (d + 1) - a ^ (d + 1))
        ≤ (b - a) * b ^ (d + 1) + b * ((b - a) * ((d + 1 : ℕ) : ℝ) * b ^ d) := by linarith
      _ = (b - a) * ((d + 2 : ℕ) : ℝ) * b ^ (d + 1) := by push_cast; ring

/-- Uniform coset capacity estimate (`eq:capacity`):
$\#((v + (m\mathbb{Z})^d) \cap P_{d,q}(R)) = \frac{v_{d,q} R^d}{m^d} +
O_d\bigl((R/m)^{d-1} + 1\bigr)$ uniformly for $1 \le q \le \infty$, $R \ge 0$, $m \ge 1$,
and $v \in \mathbb{Z}^d$. -/
theorem exists_abs_cosetWindow_card_sub_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (R : ℝ), 0 ≤ R → ∀ (m : ℕ), 1 ≤ m →
      ∀ (v : Fin d → ℤ),
        |((cosetWindowFinset d q R m v).card : ℝ) - unitBallVol d q * R ^ d / (m : ℝ) ^ d| ≤
          C * ((R / (m : ℝ)) ^ (d - 1) + 1) := by
  let K : ℝ := (d : ℝ) ^ 2 / 2 * (1 + (d : ℝ) / 2) ^ (d - 1)
  let C : ℝ := (2 : ℝ) ^ d * K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨C, by positivity, fun q hq R hR m hm v ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let x : ℝ := R / (m : ℝ)
  have hx : 0 ≤ x := div_nonneg hR hm_pos.le
  let δ : ℝ := deltaConst d q
  have hδ_nn : 0 ≤ δ := deltaConst_nonneg d q
  have hδ_le : δ ≤ (d : ℝ) / 2 := deltaConst_le_half_dim hd hq
  have hvol_le : unitBallVol d q ≤ (2 : ℝ) ^ d := unitBallVol_le_two_pow d hq
  rw [show unitBallVol d q * R ^ d / (m : ℝ) ^ d = unitBallVol d q * x ^ d by
    simp only [x, div_pow]; ring]
  have hpow_hi : (x + δ) ^ d - x ^ d ≤ K * (x ^ (d - 1) + 1) := by
    have hdiff := pow_sub_pow_le hx (le_add_of_nonneg_right hδ_nn) d hd
    rw [add_sub_cancel_left] at hdiff
    have hbase : x + δ ≤ (1 + (d : ℝ) / 2) * max x 1 := by
      rcases le_total x 1 with hx1 | hx1
      · rw [max_eq_right hx1]; linarith
      · rw [max_eq_left hx1]; nlinarith
    have hpow_base : (x + δ) ^ (d - 1) ≤ (1 + (d : ℝ) / 2) ^ (d - 1) * (x ^ (d - 1) + 1) := by
      calc (x + δ) ^ (d - 1) ≤ ((1 + (d : ℝ) / 2) * max x 1) ^ (d - 1) :=
            pow_le_pow_left₀ (add_nonneg hx hδ_nn) hbase _
        _ = (1 + (d : ℝ) / 2) ^ (d - 1) * (max x 1) ^ (d - 1) := mul_pow _ _ _
        _ ≤ (1 + (d : ℝ) / 2) ^ (d - 1) * (x ^ (d - 1) + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total x 1 with hx1 | hx1
            · rw [max_eq_right hx1, one_pow]; linarith [pow_nonneg hx (d - 1)]
            · rw [max_eq_left hx1]; linarith
    calc (x + δ) ^ d - x ^ d ≤ δ * (d : ℝ) * (x + δ) ^ (d - 1) := hdiff
      _ ≤ ((d : ℝ) / 2) * (d : ℝ) * ((1 + (d : ℝ) / 2) ^ (d - 1) * (x ^ (d - 1) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hδ_le (Nat.cast_nonneg d))
            hpow_base (pow_nonneg (add_nonneg hx hδ_nn) _) (by positivity)
      _ = K * (x ^ (d - 1) + 1) := by simp only [K]; ring
  have hpow_lo : x ^ d - (max 0 (x - δ)) ^ d ≤ K * (x ^ (d - 1) + 1) := by
    have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hfac_ge : (1 : ℝ) ≤ (1 + (d : ℝ) / 2) ^ (d - 1) := one_le_pow₀ (by linarith)
    have hpre : x ^ d - (max 0 (x - δ)) ^ d ≤ ((d : ℝ) ^ 2 / 2) * x ^ (d - 1) := by
      rcases le_or_gt x δ with hxδ | hxδ
      · rw [max_eq_left (sub_nonpos.mpr hxδ), zero_pow (by omega : d ≠ 0), sub_zero]
        have hxd : x ^ d = x * x ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        rw [hxd]
        calc x * x ^ (d - 1) ≤ δ * x ^ (d - 1) := mul_le_mul_of_nonneg_right hxδ (pow_nonneg hx _)
          _ ≤ ((d : ℝ) / 2) * x ^ (d - 1) := mul_le_mul_of_nonneg_right hδ_le (pow_nonneg hx _)
          _ ≤ ((d : ℝ) ^ 2 / 2) * x ^ (d - 1) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hx _)
      · rw [max_eq_right (sub_nonneg.mpr hxδ.le)]
        have hdiff := pow_sub_pow_le (sub_nonneg.mpr hxδ.le) (sub_le_self x hδ_nn) d hd
        rw [sub_sub_cancel] at hdiff
        exact hdiff.trans (mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hx _))
    calc x ^ d - (max 0 (x - δ)) ^ d ≤ ((d : ℝ) ^ 2 / 2) * x ^ (d - 1) := hpre
      _ ≤ K * (x ^ (d - 1) + 1) := by
          refine mul_le_mul ?_ (by linarith) (pow_nonneg hx _) (by positivity)
          simpa only [K] using le_mul_of_one_le_right (by positivity) hfac_ge
  have hlo := le_cosetWindow_card hq hR hm v
  have hhi := cosetWindow_card_le hq hR hm v
  have hC_eq : (2 : ℝ) ^ d * (K * (x ^ (d - 1) + 1)) = C * (x ^ (d - 1) + 1) := by
    simp only [C]; ring
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : unitBallVol d q * x ^ d - ((cosetWindowFinset d q R m v).card : ℝ) ≤
        unitBallVol d q * (x ^ d - (max 0 (x - δ)) ^ d) := by linarith
    have h2 := mul_le_mul hvol_le hpow_lo
      (sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left _ _) (max_le hx (sub_le_self x hδ_nn)) _))
      (by positivity)
    linarith
  · have h1 : ((cosetWindowFinset d q R m v).card : ℝ) - unitBallVol d q * x ^ d ≤
        unitBallVol d q * ((x + δ) ^ d - x ^ d) := by linarith
    have h2 := mul_le_mul hvol_le hpow_hi
      (sub_nonneg.mpr (pow_le_pow_left₀ hx (le_add_of_nonneg_right hδ_nn) _)) (by positivity)
    linarith

/-- Uniform lattice-point count (`eq:lattice-count`):
$N_{d,q}(R) = v_{d,q} R^d + O_d(R^{d-1})$ uniformly for $1 \le q \le \infty$ and $R \ge 1$. -/
theorem exists_abs_windowCount_sub_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (R : ℝ), 1 ≤ R →
      |(windowCount d q R : ℝ) - unitBallVol d q * R ^ d| ≤ C * R ^ (d - 1) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_cosetWindow_card_sub_le hd
  refine ⟨2 * C₀, mul_pos two_pos hC₀_pos, fun q hq R hR ↦ ?_⟩
  have hbound := hC₀ q hq R (zero_le_one.trans hR) 1 le_rfl (0 : Fin d → ℤ)
  simp only [cosetWindowFinset_one_zero, ← windowCount_def, Nat.cast_one, one_pow,
    div_one] at hbound
  have hRpow : 1 ≤ R ^ (d - 1) := one_le_pow₀ hR
  calc |(windowCount d q R : ℝ) - unitBallVol d q * R ^ d|
      ≤ C₀ * (R ^ (d - 1) + 1) := hbound
    _ ≤ C₀ * (R ^ (d - 1) + R ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hRpow _) hC₀_pos.le
    _ = 2 * C₀ * R ^ (d - 1) := by ring

/-- When $m > 2R$, any coset of $(m\mathbb{Z})^d$ meets $P_{d,q}(R)$ in at most one point. -/
theorem card_cosetWindowFinset_le_one_of_lt {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ}
    {m : ℕ} (hRm : 2 * R < (m : ℝ)) (v : Fin d → ℤ) :
    (cosetWindowFinset d q R m v).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  by_contra hxy
  obtain ⟨i, hi⟩ := exists_coord_abs_sub_ge_of_mem_cosetWindow hx hy hxy
  have hx_le : |(x i : ℝ)| ≤ R :=
    (abs_apply_le_lqNorm hq _ i).trans ((mem_cosetWindowFinset_iff hq).mp hx).1
  have hy_le : |(y i : ℝ)| ≤ R :=
    (abs_apply_le_lqNorm hq _ i).trans ((mem_cosetWindowFinset_iff hq).mp hy).1
  linarith [abs_sub (x i : ℝ) (y i : ℝ)]

end Capacity

end Papers.arxiv_2609_25457
