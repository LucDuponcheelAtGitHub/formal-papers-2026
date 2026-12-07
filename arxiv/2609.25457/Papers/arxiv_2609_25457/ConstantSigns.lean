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

public import Papers.arxiv_2609_25457.Constants

import PaperLib.Analysis.SpecialFunctions.SincLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Papers.arxiv_2609_25457.Capacity
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Signs, Monotonicity, and Zero Thresholds of $\Upsilon_{d,r,q}$ and $\Lambda_{d,r,q}$

Formalizes Appendix A (`\label{app:constants}`, lines 4132–4354) and the sign remark following
Corollary `\label{cor:fixed-norms}` (lines 442–453) of Francesco Cellarosi, *Density of large
holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- **Rewrites & norm monotonicity**: `UpsilonConst_eq_rewrite`, `LambdaConst_div_r_eq_rewrite`,
  `UpsilonConst_one_dim`, `LambdaConst_one_dim`, `unitBallVol_eq_inv_toReal`,
  `continuousOn_unitBallVol`, `tendsto_unitBallVol_nhdsGT_one`, `tendsto_unitBallVol_atTop`,
  `strictMonoOn_unitBallVol`, `continuousOn_UpsilonConst`, `strictAntiOn_UpsilonConst`,
  `continuousOn_LambdaConst`, `strictAntiOn_LambdaConst`.
- **Fixed-norm visible values & signs (`\label{eq:visible-diamond-constant-values}`–
  `\label{eq:visible-box-constant-values}`)**: `UpsilonConst_two_one_one`,
  `UpsilonConst_two_one_one_pos`, `LambdaConst_two_one_one`, `LambdaConst_two_one_one_pos`,
  `UpsilonConst_two_one_two`, `UpsilonConst_two_one_two_neg`, `LambdaConst_two_one_two`,
  `LambdaConst_two_one_two_pos`, `UpsilonConst_two_one_top`, `UpsilonConst_two_one_top_neg`,
  `LambdaConst_two_one_top`, `LambdaConst_two_one_top_neg`.
- **Sign classification of $\Upsilon_{d,r,q}$**: `auxC`,
  `auxC_pos`, `UpsilonConst_eq_auxC`, `antitoneOn_auxC`, `convexOn_auxC`, `auxC_le_auxC_two`,
  `UpsilonConst_one_dim_pos`, `UpsilonConst_top_neg`, `UpsilonConst_one_pos_iff`,
  `UpsilonConst_neg_of_cases`, `UpsilonConst_eq_zero_iff_unitBallVol`,
  `existsUnique_UpsilonConst_eq_zero`, `existsUnique_UpsilonConst_two_one_eq_zero`.
- **Sign classification of $\Lambda_{d,r,q}$**:
  `LambdaConst_one_dim_pos`, `LambdaConst_one_pos`, `LambdaConst_top_neg`,
  `LambdaConst_eq_zero_iff_unitBallVol`, `existsUnique_LambdaConst_eq_zero`,
  `existsUnique_LambdaConst_two_one_eq_zero`.
- **One-dimensional gap constants**:
  `upsilonHat_eq_UpsilonConst_add_all_q`, `lambdaHat_eq_LambdaConst_add_all_q`,
  `gap_constants_pos`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- Remark (`\label{eq:visible-diamond-constant-values}`–`\label{eq:visible-box-constant-values}`,
  L442–453): `UpsilonConst_two_one_one`, `LambdaConst_two_one_one`, `UpsilonConst_two_one_two`,
  `LambdaConst_two_one_two`, `UpsilonConst_two_one_top`, `LambdaConst_two_one_top`, and signs.
- Appendix A preamble (`\label{eq:constant-Upsilon-rewrite}`,
  L4132–4156): `UpsilonConst_eq_rewrite`, `LambdaConst_div_r_eq_rewrite`,
  `continuousOn_unitBallVol`, `strictMonoOn_unitBallVol`, `continuousOn_UpsilonConst`,
  `strictAntiOn_UpsilonConst`, `continuousOn_LambdaConst`, `strictAntiOn_LambdaConst`.
- `\label{prop:Upsilon-signs}` (L4158–4279): `auxC`, `antitoneOn_auxC`, `convexOn_auxC`,
  `UpsilonConst_one_dim_pos`, `UpsilonConst_top_neg`, `UpsilonConst_one_pos_iff`,
  `UpsilonConst_neg_of_cases`, `UpsilonConst_eq_zero_iff_unitBallVol`,
  `existsUnique_UpsilonConst_eq_zero`, `existsUnique_UpsilonConst_two_one_eq_zero`.
- `\label{prop:Lambda-signs}` (L4281–4343): `LambdaConst_one_dim_pos`, `LambdaConst_one_pos`,
  `LambdaConst_top_neg`, `LambdaConst_eq_zero_iff_unitBallVol`,
  `existsUnique_LambdaConst_eq_zero`, `existsUnique_LambdaConst_two_one_eq_zero`.
- Remark (`\label{eq:gap-constants-positive}`, L4345–4354):
  `upsilonHat_eq_UpsilonConst_add_all_q`, `lambdaHat_eq_LambdaConst_add_all_q`, `gap_constants_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-! ### Rewrites, continuity, and strict monotonicity in $q$ -/

section Monotonicity

/-- Rewrite `\label{eq:constant-Upsilon-rewrite}` for $\Upsilon_{d,r,q}$. -/
theorem UpsilonConst_eq_rewrite {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) :
    UpsilonConst d r q =
      (((d * r : ℕ) : ℝ) - 1) * (1 - Real.log (unitBallVol d q / zetaReal ((d * r : ℕ) : ℝ))) +
        ((d * r : ℕ) : ℝ) * Real.log (Iconst ((d * r : ℕ) : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdr
  have hI_pos := Iconst_pos (by exact_mod_cast hdr : (1 : ℝ) < ((d * r : ℕ) : ℝ))
  rw [UpsilonConst_eq_beta_sub hdr q, betaconst_def, aConst_def,
    Real.log_div hI_pos.ne' hd_pos.ne']
  ring

/-- Rewrite `\label{eq:constant-Lambda-rewrite}` for $\frac{1}{r}\Lambda_{d,r,q}$. -/
theorem LambdaConst_div_r_eq_rewrite {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) :
    LambdaConst d r q / (r : ℝ) =
      1 + bconst ((d * r : ℕ) : ℝ) +
        Real.log (Iconst ((d * r : ℕ) : ℝ) * zetaReal ((d * r : ℕ) : ℝ) /
          ((d : ℝ) * unitBallVol d q)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdr
  have hz_pos := zetaReal_pos (by exact_mod_cast hdr : (1 : ℝ) < ((d * r : ℕ) : ℝ))
  have hv_pos := unitBallVol_pos d q
  rw [LambdaConst_eq_r_mul hdr q, mul_div_cancel_left₀ _ hr_pos.ne', aConst_def]
  congr 2; field_simp [hz_pos.ne', hv_pos.ne']

theorem UpsilonConst_one_dim (r : ℕ) (q : ℝ≥0∞) : UpsilonConst 1 r q = UpsilonConst 1 r 1 := by
  simp [UpsilonConst_def, aConst_def, unitBallVol_one_dim]

theorem LambdaConst_one_dim (r : ℕ) (q : ℝ≥0∞) : LambdaConst 1 r q = LambdaConst 1 r 1 := by
  simp [LambdaConst_def, aConst_def, unitBallVol_one_dim]

/-- Unified Gamma formula for $v_{d,q}$ on $[1, \infty]$ using `(q⁻¹).toReal`. -/
theorem unitBallVol_eq_inv_toReal (d : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    unitBallVol d q =
      (2 * Real.Gamma (1 + (q⁻¹).toReal)) ^ d / Real.Gamma (1 + (d : ℝ) * (q⁻¹).toReal) := by
  rcases eq_or_ne q ⊤ with rfl | hqt
  · simp [unitBallVol_top]
  · rw [unitBallVol_of_ne_top d hqt, ENNReal.toReal_inv, one_div, div_eq_mul_inv (d : ℝ)]

/-- Continuity of $q \mapsto v_{d,q}$ on $[1, \infty]$. -/
theorem continuousOn_unitBallVol (d : ℕ) :
    ContinuousOn (unitBallVol d) (Set.Ici (1 : ℝ≥0∞)) := by
  refine ContinuousOn.congr (f := fun q : ℝ≥0∞ ↦
      (2 * Real.Gamma (1 + (q⁻¹).toReal)) ^ d / Real.Gamma (1 + (d : ℝ) * (q⁻¹).toReal))
    ?_ (fun q hq ↦ unitBallVol_eq_inv_toReal d hq)
  have hinv_cont : ContinuousOn (fun q : ℝ≥0∞ ↦ (q⁻¹).toReal) (Set.Ici (1 : ℝ≥0∞)) :=
    ENNReal.continuousOn_toReal.comp continuous_inv.continuousOn fun q hq ↦
      ENNReal.inv_ne_top.mpr (lt_of_lt_of_le zero_lt_one hq).ne'
  have hG : ∀ {t : ℝ}, 0 < t → ContinuousAt Real.Gamma t := fun {t} ht ↦
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hpos1 : ∀ q : ℝ≥0∞, 0 < 1 + (q⁻¹).toReal := fun _ ↦
    add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg
  have hpos2 : ∀ q : ℝ≥0∞, 0 < 1 + (d : ℝ) * (q⁻¹).toReal := fun _ ↦
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  have harg1 : ContinuousOn (fun q : ℝ≥0∞ ↦ 1 + (q⁻¹).toReal) (Set.Ici (1 : ℝ≥0∞)) :=
    continuousOn_const.add hinv_cont
  have harg2 : ContinuousOn (fun q : ℝ≥0∞ ↦ 1 + (d : ℝ) * (q⁻¹).toReal) (Set.Ici (1 : ℝ≥0∞)) :=
    continuousOn_const.add (continuousOn_const.mul hinv_cont)
  refine ((ContinuousOn.mul continuousOn_const fun q hq ↦
      (hG (hpos1 q)).comp_continuousWithinAt (f := fun r : ℝ≥0∞ ↦ 1 + (r⁻¹).toReal)
        (harg1 q hq)).pow d).div
    (fun q hq ↦ (hG (hpos2 q)).comp_continuousWithinAt
      (f := fun r : ℝ≥0∞ ↦ 1 + (d : ℝ) * (r⁻¹).toReal) (harg2 q hq))
    fun q _ ↦ (Real.Gamma_pos_of_pos (hpos2 q)).ne'

/-- Right-hand limit $\lim_{q \to 1^+} v_{d,q} = v_{d,1} = 2^d / d!$. -/
theorem tendsto_unitBallVol_nhdsGT_one (d : ℕ) :
    Tendsto (fun q : ℝ ↦ unitBallVol d (ENNReal.ofReal q)) (𝓝[>] 1) (𝓝 (unitBallVol d 1)) := by
  have hcont := (continuousOn_unitBallVol d 1 (le_rfl : (1 : ℝ≥0∞) ≤ 1)).tendsto
  refine hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
  · simpa [ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact ENNReal.one_le_ofReal.mpr (Set.mem_Ioi.mp hq).le

/-- Limit at infinity $\lim_{q \to \infty} v_{d,q} = v_{d,\infty} = 2^d$. -/
theorem tendsto_unitBallVol_atTop (d : ℕ) :
    Tendsto (fun q : ℝ ↦ unitBallVol d (ENNReal.ofReal q)) atTop (𝓝 (unitBallVol d ⊤)) := by
  have hcont := (continuousOn_unitBallVol d ⊤ (le_top : (1 : ℝ≥0∞) ≤ ⊤)).tendsto
  refine hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
  · rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro b
    filter_upwards [eventually_gt_atTop (b : ℝ)] with q hq
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt b.2 hq)).mpr hq
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
    exact ENNReal.one_le_ofReal.mpr hq

private lemma continuous_lqNorm (d : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    Continuous (fun x : Fin d → ℝ ↦ lqNorm d q x) := by
  rcases eq_or_ne q ⊤ with rfl | hqt
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : (fun x : Fin 0 → ℝ ↦ lqNorm 0 ⊤ x) = fun _ ↦ 0 :=
        funext fun x ↦ by simp [lqNorm_top]
      rw [this]; exact continuous_const
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have heq : (fun x : Fin d → ℝ ↦ lqNorm d ⊤ x) =
          fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ |x i|) := by
        ext x; rw [lqNorm_top]
        refine le_antisymm (ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ |x j|) (mem_univ i)) ?_
        exact Finset.sup'_le _ _ fun i _ ↦
          le_ciSup (f := fun j : Fin d ↦ |x j|) (Set.finite_range _).bddAbove i
      rw [heq]
      suffices ∀ (s : Finset (Fin d)) (hs : s.Nonempty),
          Continuous (fun x : Fin d → ℝ ↦ s.sup' hs (fun i ↦ |x i|)) from
        this Finset.univ Finset.univ_nonempty
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        exact (continuous_abs.comp (continuous_apply a)).congr fun x ↦ by simp
      | @cons a s hne ha ih =>
        refine ((continuous_abs.comp (continuous_apply a)).max ih).congr fun x ↦ ?_
        simp only [Function.comp_apply, Finset.cons_eq_insert, Finset.sup'_insert ha]
  · have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hp : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqt
    have heq : (fun x : Fin d → ℝ ↦ lqNorm d q x) =
        fun x ↦ (∑ i : Fin d, |x i| ^ q.toReal) ^ (1 / q.toReal) :=
      funext (lqNorm_of_ne_top hq0 hqt)
    rw [heq]
    refine (Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).comp ?_
    suffices ∀ s : Finset (Fin d), Continuous (fun x : Fin d → ℝ ↦ ∑ i ∈ s, |x i| ^ q.toReal) from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      refine (((Real.continuous_rpow_const hp.le).comp
        (continuous_abs.comp (continuous_apply a))).add ih).congr fun x ↦ by
        simp [Finset.sum_insert ha]

/-- Strict monotonicity of $q \mapsto v_{d,q}$ on $[1, \infty]$ for $d \ge 2$. -/
theorem strictMonoOn_unitBallVol {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (unitBallVol d) (Set.Ici (1 : ℝ≥0∞)) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hq₁_ne_top : q₁ ≠ ⊤ := ne_top_of_lt hlt
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le zero_lt_one hq₁
  have hp₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁_pos.ne' hq₁_ne_top
  let B₁ : Set (Fin d → ℝ) := {x | lqNorm d q₁ x ≤ 1}
  let B₂ : Set (Fin d → ℝ) := {x | lqNorm d q₂ x ≤ 1}
  let a : ℝ := (2 : ℝ) ^ (-(1 / q₁.toReal))
  let b : ℝ := if q₂ = ⊤ then 1 else (2 : ℝ) ^ (-(1 / q₂.toReal))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos two_pos _
  have hab : a < b := by
    dsimp only [a, b]
    split_ifs with hq₂_top
    · simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (neg_lt_zero.mpr (one_div_pos.mpr hp₁_pos))
    · have hp₂_pos : 0 < q₂.toReal :=
        ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq₂).ne' hq₂_top
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (neg_lt_neg (one_div_lt_one_div_of_lt hp₁_pos
          ((ENNReal.toReal_lt_toReal hq₁_ne_top hq₂_top).mpr hlt)))
  let t : ℝ := (a + b) / 2
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ha_lt_t : a < t := by dsimp only [t]; linarith
  have ht_lt_b : t < b := by dsimp only [t]; linarith
  let x₀ : Fin d → ℝ := fun i ↦ if i.1 < 2 then t else 0
  have hsum_x₀ : ∀ {p : ℝ}, 0 < p → (∑ i : Fin d, |x₀ i| ^ p) = 2 * t ^ p := fun {p} hp ↦ by
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    have hrest : ∀ i ∈ (Finset.univ : Finset (Fin d)), i ∉ ({i0, i1} : Finset (Fin d)) →
        |x₀ i| ^ p = 0 := fun i _ hi ↦ by
      have hge2 : ¬ i.1 < 2 := fun hlt2 ↦ by
        have hne0 : i ≠ i0 := fun h ↦ hi (by simp [h])
        have hne1 : i ≠ i1 := fun h ↦ hi (by simp [h])
        have h0 : i.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
        have h1 : i.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
        omega
      simp only [x₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hge2), abs_zero, Real.zero_rpow hp.ne']
    rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) hrest, Finset.sum_pair hi01]
    simp [x₀, i0, i1, abs_of_pos ht_pos, two_mul]
  have hnorm₁ : 1 < lqNorm d q₁ x₀ := by
    rw [lqNorm_of_ne_top hq₁_pos hq₁_ne_top, hsum_x₀ hp₁_pos,
      Real.mul_rpow two_pos.le (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_mul ht_pos.le, mul_one_div_cancel hp₁_pos.ne', Real.rpow_one]
    have hmul : (2 : ℝ) ^ (1 / q₁.toReal) * a = 1 := by
      dsimp only [a]; rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    nlinarith [Real.rpow_pos_of_pos two_pos (1 / q₁.toReal)]
  have hnorm₂ : lqNorm d q₂ x₀ < 1 := by
    rcases eq_or_ne q₂ ⊤ with rfl | hq₂_top
    · rw [lqNorm_top]
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      have hle : (⨆ i : Fin d, |x₀ i|) ≤ t := ciSup_le fun i ↦ by
        dsimp only [x₀]; split_ifs <;> simp [abs_of_pos ht_pos, ht_pos.le]
      exact hle.trans_lt (by simpa [b] using ht_lt_b)
    · have hq₂_pos : 0 < q₂ := lt_of_lt_of_le zero_lt_one hq₂
      have hp₂_pos : 0 < q₂.toReal := ENNReal.toReal_pos hq₂_pos.ne' hq₂_top
      rw [lqNorm_of_ne_top hq₂_pos hq₂_top, hsum_x₀ hp₂_pos,
        Real.mul_rpow two_pos.le (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le, mul_one_div_cancel hp₂_pos.ne', Real.rpow_one]
      have hb_eq : b = (2 : ℝ) ^ (-(1 / q₂.toReal)) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hq₂_top
      have hmul : (2 : ℝ) ^ (1 / q₂.toReal) * b = 1 := by
        rw [hb_eq, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
      nlinarith [Real.rpow_pos_of_pos two_pos (1 / q₂.toReal)]
  let U : Set (Fin d → ℝ) := {x | 1 < lqNorm d q₁ x ∧ lqNorm d q₂ x < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_lqNorm d hq₁)).inter
      (isOpen_lt (continuous_lqNorm d hq₂) continuous_const)
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x₀, hnorm₁, hnorm₂⟩
  have hdisj : Disjoint B₁ U := Set.disjoint_left.mpr fun x hx₁ hxU ↦ not_lt_of_ge hx₁ hxU.1
  have hunion : B₁ ∪ U ⊆ B₂ := Set.union_subset
    (fun x hx ↦ (lqNorm_antitone hq₁ hlt.le x).trans hx) (fun x hx ↦ hx.2.le)
  have hvol₁ : volume B₁ = ENNReal.ofReal (unitBallVol d q₁) := by
    simpa [B₁] using volume_lqBall hq₁ zero_le_one
  have hvol₂ : volume B₂ = ENNReal.ofReal (unitBallVol d q₂) := by
    simpa [B₂] using volume_lqBall hq₂ zero_le_one
  have hlt_vol : volume B₁ < volume B₂ := calc
    volume B₁ < volume B₁ + volume U :=
      ENNReal.lt_add_right (hvol₁ ▸ ENNReal.ofReal_ne_top) hU_pos.ne'
    _ = volume (B₁ ∪ U) := (measure_union hdisj hU_open.measurableSet).symm
    _ ≤ volume B₂ := measure_mono hunion
  rw [hvol₁, hvol₂] at hlt_vol
  exact (ENNReal.ofReal_lt_ofReal_iff (unitBallVol_pos d q₂)).mp hlt_vol

/-- Continuity of $q \mapsto \Upsilon_{d,r,q}$ on $[1, \infty]$ for $dr > 1$. -/
theorem continuousOn_UpsilonConst {d r : ℕ} (hdr : 1 < d * r) :
    ContinuousOn (UpsilonConst d r) (Set.Ici (1 : ℝ≥0∞)) := by
  have hz_pos := zetaReal_pos (by exact_mod_cast hdr : (1 : ℝ) < ((d * r : ℕ) : ℝ))
  refine ContinuousOn.congr ?_ (fun q _ ↦ UpsilonConst_eq_rewrite hdr q)
  have hlog := ((continuousOn_unitBallVol d).div_const _).log fun q _ ↦
    (div_pos (unitBallVol_pos d q) hz_pos).ne'
  exact (continuousOn_const.mul (continuousOn_const.sub hlog)).add continuousOn_const

/-- Strict antitonicity of $q \mapsto \Upsilon_{d,r,q}$ on $[1, \infty]$ for $d \ge 2, r \ge 1$. -/
theorem strictAntiOn_UpsilonConst {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    StrictAntiOn (UpsilonConst d r) (Set.Ici (1 : ℝ≥0∞)) := by
  have hdr : 1 < d * r := by nlinarith
  have hs_gt : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hz_pos := zetaReal_pos hs_gt
  intro q₁ hq₁ q₂ hq₂ hlt
  rw [UpsilonConst_eq_rewrite hdr q₁, UpsilonConst_eq_rewrite hdr q₂]
  have hlog_lt := Real.log_lt_log (div_pos (unitBallVol_pos d q₁) hz_pos)
    (div_lt_div_of_pos_right (strictMonoOn_unitBallVol hd hq₁ hq₂ hlt) hz_pos)
  nlinarith

/-- Continuity of $q \mapsto \Lambda_{d,r,q}$ on $[1, \infty]$ for $dr > 1$. -/
theorem continuousOn_LambdaConst {d r : ℕ} (hdr : 1 < d * r) :
    ContinuousOn (LambdaConst d r) (Set.Ici (1 : ℝ≥0∞)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdr
  have hz_pos := zetaReal_pos (by exact_mod_cast hdr : (1 : ℝ) < ((d * r : ℕ) : ℝ))
  have hI_pos := Iconst_pos (by exact_mod_cast hdr : (1 : ℝ) < ((d * r : ℕ) : ℝ))
  refine ContinuousOn.congr ?_ fun q _ ↦
    ((div_eq_iff hr_pos.ne').mp (LambdaConst_div_r_eq_rewrite hdr q)).trans (mul_comm _ _)
  have hfrac : ContinuousOn
      (fun q : ℝ≥0∞ ↦ Iconst ((d * r : ℕ) : ℝ) * zetaReal ((d * r : ℕ) : ℝ) /
        ((d : ℝ) * unitBallVol d q)) (Set.Ici (1 : ℝ≥0∞)) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_unitBallVol d))
      fun q _ ↦ (mul_pos hd_pos (unitBallVol_pos d q)).ne'
  exact continuousOn_const.mul (continuousOn_const.add (hfrac.log fun q _ ↦
    (div_pos (mul_pos hI_pos hz_pos) (mul_pos hd_pos (unitBallVol_pos d q))).ne'))

/-- Strict antitonicity of $q \mapsto \Lambda_{d,r,q}$ on $[1, \infty]$ for $d \ge 2, r \ge 1$. -/
theorem strictAntiOn_LambdaConst {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    StrictAntiOn (LambdaConst d r) (Set.Ici (1 : ℝ≥0∞)) := by
  have hdr : 1 < d * r := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_gt : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hz_pos := zetaReal_pos hs_gt
  have hI_pos := Iconst_pos hs_gt
  intro q₁ hq₁ q₂ hq₂ hlt
  have h1 := LambdaConst_div_r_eq_rewrite hdr q₁
  have h2 := LambdaConst_div_r_eq_rewrite hdr q₂
  have hfrac_lt := div_lt_div_of_pos_left (mul_pos hI_pos hz_pos)
    (mul_pos hd_pos (unitBallVol_pos d q₁))
    (mul_lt_mul_of_pos_left (strictMonoOn_unitBallVol hd hq₁ hq₂ hlt) hd_pos)
  have hlog_lt := Real.log_lt_log
    (div_pos (mul_pos hI_pos hz_pos) (mul_pos hd_pos (unitBallVol_pos d q₂))) hfrac_lt
  exact (div_lt_div_iff_of_pos_right hr_pos).mp (by linarith)

end Monotonicity

/-! ### Exact values and signs for visible planar points ($d = 2, r = 1, q \in \{1, 2, \infty\}$) -/

section VisibleFixedNorms

private lemma Iconst_two : Iconst 2 = Real.pi / 2 := by
  rw [Iconst_def, Real.sin_pi_div_two, mul_one]

private lemma bconst_two : bconst 2 = 0 := by
  rw [bconst_def, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero]

private lemma UpsilonConst_two_one_formula (q : ℝ≥0∞) :
    UpsilonConst 2 1 q = 1 + Real.log (Real.pi ^ 4 / (96 * unitBallVol 2 q)) := by
  have hv_pos := unitBallVol_pos 2 q
  rw [UpsilonConst_eq_rewrite (by norm_num : 1 < 2 * 1) q]
  simp only [mul_one, Nat.cast_ofNat, zetaReal_two, Iconst_two]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, show (Real.pi / 2 / 2 : ℝ) = Real.pi / 4 by ring]
  have hlog1 : -Real.log (unitBallVol 2 q / (Real.pi ^ 2 / 6)) =
      Real.log (Real.pi ^ 2 / (6 * unitBallVol 2 q)) := by
    rw [← Real.log_inv, inv_div]; congr 1; field_simp [hv_pos.ne']
  have hlog2 : (2 : ℝ) * Real.log (Real.pi / 4) = Real.log ((Real.pi / 4) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have hprod : Real.log (Real.pi ^ 2 / (6 * unitBallVol 2 q)) + Real.log ((Real.pi / 4) ^ 2) =
      Real.log (Real.pi ^ 4 / (96 * unitBallVol 2 q)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [hv_pos.ne']; ring
  linarith [hlog1, hlog2, hprod]

private lemma LambdaConst_two_one_formula (q : ℝ≥0∞) :
    LambdaConst 2 1 q = 1 + Real.log (Real.pi ^ 3 / (24 * unitBallVol 2 q)) := by
  have hv_pos := unitBallVol_pos 2 q
  have h := LambdaConst_div_r_eq_rewrite (by norm_num : 1 < 2 * 1) q
  simp only [mul_one, Nat.cast_one, div_one, Nat.cast_ofNat, bconst_two, add_zero, Iconst_two,
    zetaReal_two] at h
  rw [h]; congr 2; field_simp [hv_pos.ne']; ring

private lemma one_add_log_pos_of_gt {x : ℝ} (hx : 0 < x) (h : 1 < Real.exp 1 * x) :
    0 < 1 + Real.log x := by
  have h1 : Real.exp (-1) < x := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) hx, inv_lt_iff_one_lt_mul₀ hx]
    linarith
  linarith [(Real.lt_log_iff_exp_lt hx).mpr h1]

private lemma one_add_log_neg_of_lt {x : ℝ} (hx : 0 < x) (h : Real.exp 1 * x < 1) :
    1 + Real.log x < 0 := by
  have h1 : x < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ hx (Real.exp_pos 1), ← one_div, lt_div_iff₀ hx]
    linarith
  linarith [(Real.log_lt_iff_lt_exp hx).mpr h1]

private lemma pi_sq_gt : (9.86 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
private lemma pi_sq_lt : Real.pi ^ 2 < 9.87 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
private lemma pi_cube_gt : (30.9 : ℝ) < Real.pi ^ 3 := by nlinarith [pi_sq_gt, Real.pi_gt_d4]
private lemma pi_cube_lt : Real.pi ^ 3 < 31.01 := by
  nlinarith [pi_sq_lt, Real.pi_lt_d4, Real.pi_pos]
private lemma pi_pow4_gt : (97 : ℝ) < Real.pi ^ 4 := by nlinarith [pi_sq_gt]
private lemma pi_pow4_lt : Real.pi ^ 4 < 97.42 := by nlinarith [pi_sq_lt, sq_nonneg Real.pi]

/-- `\label{eq:visible-diamond-constant-values}`: $\Upsilon_{2,1,1} = 1 + \log(\pi^4/192) > 0$. -/
theorem UpsilonConst_two_one_one :
    UpsilonConst 2 1 1 = 1 + Real.log (Real.pi ^ 4 / 192) := by
  rw [UpsilonConst_two_one_formula, unitBallVol_one]; norm_num

theorem UpsilonConst_two_one_one_pos : 0 < UpsilonConst 2 1 1 := by
  rw [UpsilonConst_two_one_one]
  exact one_add_log_pos_of_gt (by positivity) (by nlinarith [Real.exp_one_gt_d9, pi_pow4_gt])

/-- `\label{eq:visible-diamond-constant-values}`: $\Lambda_{2,1,1} = 1 + \log(\pi^3/48) > 0$. -/
theorem LambdaConst_two_one_one :
    LambdaConst 2 1 1 = 1 + Real.log (Real.pi ^ 3 / 48) := by
  rw [LambdaConst_two_one_formula, unitBallVol_one]; norm_num

theorem LambdaConst_two_one_one_pos : 0 < LambdaConst 2 1 1 := by
  rw [LambdaConst_two_one_one]
  exact one_add_log_pos_of_gt (by positivity) (by nlinarith [Real.exp_one_gt_d9, pi_cube_gt])

/-- `\label{eq:visible-disc-constant-values}`: $\Upsilon_{2,1,2} = 1 + \log(\pi^3/96) < 0$. -/
theorem UpsilonConst_two_one_two :
    UpsilonConst 2 1 2 = 1 + Real.log (Real.pi ^ 3 / 96) := by
  rw [UpsilonConst_two_one_formula, unitBallVol_two_two]; congr 2; field_simp [Real.pi_pos.ne']

theorem UpsilonConst_two_one_two_neg : UpsilonConst 2 1 2 < 0 := by
  rw [UpsilonConst_two_one_two]
  exact one_add_log_neg_of_lt (by positivity)
    (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, pi_cube_lt])

/-- `\label{eq:visible-disc-constant-values}`: $\Lambda_{2,1,2} = 1 + \log(\pi^2/24) > 0$. -/
theorem LambdaConst_two_one_two :
    LambdaConst 2 1 2 = 1 + Real.log (Real.pi ^ 2 / 24) := by
  rw [LambdaConst_two_one_formula, unitBallVol_two_two]; congr 2; field_simp [Real.pi_pos.ne']

theorem LambdaConst_two_one_two_pos : 0 < LambdaConst 2 1 2 := by
  rw [LambdaConst_two_one_two]
  exact one_add_log_pos_of_gt (by positivity) (by nlinarith [Real.exp_one_gt_d9, pi_sq_gt])

/-- `\label{eq:visible-box-constant-values}`: $\Upsilon_{2,1,\infty} = 1 + \log(\pi^4/384) < 0$. -/
theorem UpsilonConst_two_one_top :
    UpsilonConst 2 1 ⊤ = 1 + Real.log (Real.pi ^ 4 / 384) := by
  rw [UpsilonConst_two_one_formula, unitBallVol_top]; norm_num

theorem UpsilonConst_two_one_top_neg : UpsilonConst 2 1 ⊤ < 0 := by
  rw [UpsilonConst_two_one_top]
  exact one_add_log_neg_of_lt (by positivity)
    (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, pi_pow4_lt])

/-- `\label{eq:visible-box-constant-values}`: $\Lambda_{2,1,\infty} = 1 + \log(\pi^3/96) < 0$. -/
theorem LambdaConst_two_one_top :
    LambdaConst 2 1 ⊤ = 1 + Real.log (Real.pi ^ 3 / 96) := by
  rw [LambdaConst_two_one_formula, unitBallVol_top]; norm_num

theorem LambdaConst_two_one_top_neg : LambdaConst 2 1 ⊤ < 0 := by
  rw [LambdaConst_two_one_top, ← UpsilonConst_two_one_two]; exact UpsilonConst_two_one_two_neg

end VisibleFixedNorms

/-! ### Auxiliary function $C(s)$ and elementary numerical bounds -/

section AuxC

/-- The auxiliary function $C(s) = (s - 1)\log\zeta(s) + s \log I_s$ from Appendix A. -/
noncomputable def auxC (s : ℝ) : ℝ :=
  (s - 1) * Real.log (zetaReal s) + s * Real.log (Iconst s)

theorem auxC_def (s : ℝ) :
    auxC s = (s - 1) * Real.log (zetaReal s) + s * Real.log (Iconst s) := by rfl

theorem auxC_pos {s : ℝ} (hs : 1 < s) : 0 < auxC s := by
  rw [auxC_def]
  exact add_pos (mul_pos (sub_pos.mpr hs) (Real.log_pos (one_lt_zetaReal hs)))
    (mul_pos (zero_lt_one.trans hs) (Real.log_pos (one_lt_Iconst hs)))

/-- Rewrite `\label{eq:Upsilon-C-rewrite}` expressing $\Upsilon_{d,r,q}$ via $C(s)$. -/
theorem UpsilonConst_eq_auxC {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) :
    UpsilonConst d r q =
      ((d * r : ℕ) : ℝ) * (1 - Real.log ((d : ℝ) * unitBallVol d q)) +
        Real.log (unitBallVol d q) - 1 + auxC ((d * r : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdr
  have hv_pos := unitBallVol_pos d q
  have hz_pos := zetaReal_pos (by exact_mod_cast hdr : (1 : ℝ) < ((d * r : ℕ) : ℝ))
  have hI_pos := Iconst_pos (by exact_mod_cast hdr : (1 : ℝ) < ((d * r : ℕ) : ℝ))
  rw [UpsilonConst_eq_rewrite hdr q, auxC_def, Real.log_div hv_pos.ne' hz_pos.ne',
    Real.log_div hI_pos.ne' hd_pos.ne', Real.log_mul hd_pos.ne' hv_pos.ne']
  ring

private lemma summable_neg_log_one_sub_prime_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes ↦ -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) := by
  have hf_sum : Summable (fun p : Nat.Primes ↦ -(((p : ℕ) : ℝ) ^ (-s))) :=
    ((Real.summable_nat_rpow_inv.mpr hs).subtype (fun n : ℕ ↦ n.Prime)).neg.congr fun p ↦ by
      simp [Real.rpow_neg (Nat.cast_nonneg _)]
  exact (Real.summable_log_one_add_of_summable hf_sum).neg.congr fun p ↦ by
    simp [sub_eq_add_neg]

private lemma log_zetaReal_eq_tsum_prime {s : ℝ} (hs : 1 < s) :
    Real.log (zetaReal s) = ∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) := by
  have hf_pos : ∀ p : Nat.Primes, 0 < 1 + (-((p : ℕ) : ℝ) ^ (-s)) := fun p ↦ by
    have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlt : ((p : ℕ) : ℝ) ^ (-s) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hp (by linarith : -s < 0)
    linarith
  have hlog_sum : Summable (fun p : Nat.Primes ↦ Real.log (1 + (-((p : ℕ) : ℝ) ^ (-s)))) := by
    simpa [sub_eq_add_neg] using (summable_neg_log_one_sub_prime_rpow hs).neg
  have hexp := Real.rexp_tsum_eq_tprod hf_pos hlog_sum
  have heq : (∏' p : Nat.Primes, (1 + -((p : ℕ) : ℝ) ^ (-s))) = (zetaReal s)⁻¹ := by
    simpa [sub_eq_add_neg] using tprod_inv_zetaReal hs
  rw [heq] at hexp
  have h1 := congrArg Real.log hexp
  rw [Real.log_exp, Real.log_inv] at h1
  have h2 := congrArg Neg.neg h1
  rw [neg_neg, ← tsum_neg] at h2
  simpa [sub_eq_add_neg] using h2.symm

private lemma hasSum_sub_one_mul_neg_log_prime (p : Nat.Primes) {s : ℝ} (hs : 1 < s) :
    HasSum (fun k : ℕ ↦
        ((k + 1 : ℝ)⁻¹) * ((s - 1) * Real.exp (-((k + 1 : ℝ) * Real.log (p : ℝ)) * s)))
      ((s - 1) * (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  have hx_lt1 : ((p : ℕ) : ℝ) ^ (-s) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hp_gt1 (by linarith : -s < 0)
  have hmer := Real.hasSum_pow_div_log_of_abs_lt_one (x := ((p : ℕ) : ℝ) ^ (-s))
    (by rw [abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]; exact hx_lt1)
  refine (hmer.mul_left (s - 1)).congr_fun fun k ↦ ?_
  have hpow : (((p : ℕ) : ℝ) ^ (-s)) ^ (k + 1) =
      Real.exp (-((k + 1 : ℝ) * Real.log (p : ℝ)) * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Real.rpow_def_of_pos hp_pos]
    push_cast; congr 1; ring
  rw [hpow]; ring

private lemma antitoneOn_exp_factor {a : ℝ} (ha : Real.log 2 ≤ a) :
    AntitoneOn (fun s : ℝ ↦ (s - 1) * Real.exp (-a * s)) (Set.Ici 3) := by
  have h2a : 1 < 2 * a := by linarith [Real.log_two_gt_d9]
  let f : ℝ → ℝ := fun s ↦ (s - 1) * Real.exp (-a * s)
  let f' : ℝ → ℝ := fun s ↦ (1 - a * (s - 1)) * Real.exp (-a * s)
  have hderiv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    have h1 := (hasDerivAt_id s).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (Real.exp (-a * s) * (-a)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).exp
    exact (h1.mul h2).congr_deriv (by dsimp only [f', id]; ring)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 3)
    (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) fun s hs ↦ ?_
  rw [interior_Ici] at hs
  have hs3 : (3 : ℝ) < s := Set.mem_Ioi.mp hs
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le

private lemma convexOn_exp_factor {a : ℝ} (ha : Real.log 2 ≤ a) :
    ConvexOn ℝ (Set.Ici 4) (fun s : ℝ ↦ (s - 1) * Real.exp (-a * s)) := by
  have ha_pos : 0 < a := (Real.log_pos one_lt_two).trans_le ha
  have h3a : 2 < 3 * a := by linarith [Real.log_two_gt_d9]
  let f : ℝ → ℝ := fun s ↦ (s - 1) * Real.exp (-a * s)
  let f' : ℝ → ℝ := fun s ↦ (1 - a * (s - 1)) * Real.exp (-a * s)
  let f'' : ℝ → ℝ := fun s ↦ a * (a * (s - 1) - 2) * Real.exp (-a * s)
  have hd1 : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    have h1 := (hasDerivAt_id s).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (Real.exp (-a * s) * (-a)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).exp
    exact (h1.mul h2).congr_deriv (by dsimp only [f', id]; ring)
  have hd2 : ∀ s : ℝ, HasDerivAt f' (f'' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - a * (x - 1)) (-a) s := by
      have h0 : HasDerivAt (fun x : ℝ ↦ 1 - a * (x - 1)) (0 - a * 1) s :=
        (hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_id s).sub_const 1).const_mul a)
      rwa [zero_sub, mul_one] at h0
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (Real.exp (-a * s) * (-a)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).exp
    exact (h1.mul h2).congr_deriv (by dsimp only [f'']; ring)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 4)
    (fun s _ ↦ (hd1 s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd1 s).hasDerivWithinAt) (fun s _ ↦ (hd2 s).hasDerivWithinAt) fun s hs ↦ ?_
  rw [interior_Ici] at hs
  have hs4 : (4 : ℝ) < s := Set.mem_Ioi.mp hs
  exact mul_nonneg (mul_nonneg ha_pos.le (by nlinarith)) (Real.exp_pos _).le

private lemma log_two_le_mul_log_prime (p : Nat.Primes) (k : ℕ) :
    Real.log 2 ≤ (k + 1 : ℝ) * Real.log (p : ℝ) := by
  have hlogp : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log two_pos (by exact_mod_cast p.prop.two_le)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith [Real.log_pos one_lt_two]

private lemma antitoneOn_sub_one_mul_log_zetaReal :
    AntitoneOn (fun s : ℝ ↦ (s - 1) * Real.log (zetaReal s)) (Set.Ici 3) := by
  intro s₁ hs₁ s₂ hs₂ hle
  dsimp only
  have hs₁_gt : 1 < s₁ := by linarith [Set.mem_Ici.mp hs₁]
  have hs₂_gt : 1 < s₂ := by linarith [Set.mem_Ici.mp hs₂]
  rw [log_zetaReal_eq_tsum_prime hs₁_gt, log_zetaReal_eq_tsum_prime hs₂_gt,
    ← tsum_mul_left, ← tsum_mul_left]
  refine ((summable_neg_log_one_sub_prime_rpow hs₂_gt).mul_left (s₂ - 1)).tsum_le_tsum
    (fun p ↦ ?_) ((summable_neg_log_one_sub_prime_rpow hs₁_gt).mul_left (s₁ - 1))
  rw [← (hasSum_sub_one_mul_neg_log_prime p hs₁_gt).tsum_eq,
    ← (hasSum_sub_one_mul_neg_log_prime p hs₂_gt).tsum_eq]
  refine (hasSum_sub_one_mul_neg_log_prime p hs₂_gt).summable.tsum_le_tsum (fun k ↦ ?_)
    (hasSum_sub_one_mul_neg_log_prime p hs₁_gt).summable
  exact mul_le_mul_of_nonneg_left
    (antitoneOn_exp_factor (log_two_le_mul_log_prime p k) hs₁ hs₂ hle) (by positivity)

private lemma convexOn_sub_one_mul_log_zetaReal :
    ConvexOn ℝ (Set.Ici 4) (fun s : ℝ ↦ (s - 1) * Real.log (zetaReal s)) := by
  refine ⟨convex_Ici 4, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  have hs_comb : a • s₁ + b • s₂ ∈ Set.Ici (4 : ℝ) := convex_Ici 4 hs₁ hs₂ ha hb hab
  have hs₁_gt : 1 < s₁ := by linarith [Set.mem_Ici.mp hs₁]
  have hs₂_gt : 1 < s₂ := by linarith [Set.mem_Ici.mp hs₂]
  have hsc_gt : 1 < a * s₁ + b * s₂ := by
    have := Set.mem_Ici.mp hs_comb; simp only [smul_eq_mul] at this; linarith
  simp only [smul_eq_mul]
  rw [log_zetaReal_eq_tsum_prime hs₁_gt, log_zetaReal_eq_tsum_prime hs₂_gt,
    log_zetaReal_eq_tsum_prime hsc_gt, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_left, ← tsum_mul_left]
  have hsum1 := ((summable_neg_log_one_sub_prime_rpow hs₁_gt).mul_left (s₁ - 1)).mul_left a
  have hsum2 := ((summable_neg_log_one_sub_prime_rpow hs₂_gt).mul_left (s₂ - 1)).mul_left b
  have hsumc := (summable_neg_log_one_sub_prime_rpow hsc_gt).mul_left (a * s₁ + b * s₂ - 1)
  rw [← hsum1.tsum_add hsum2]
  refine hsumc.tsum_le_tsum (fun p ↦ ?_) (hsum1.add hsum2)
  rw [← (hasSum_sub_one_mul_neg_log_prime p hs₁_gt).tsum_eq,
    ← (hasSum_sub_one_mul_neg_log_prime p hs₂_gt).tsum_eq,
    ← (hasSum_sub_one_mul_neg_log_prime p hsc_gt).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  have hk1 := (hasSum_sub_one_mul_neg_log_prime p hs₁_gt).summable.mul_left a
  have hk2 := (hasSum_sub_one_mul_neg_log_prime p hs₂_gt).summable.mul_left b
  rw [← hk1.tsum_add hk2]
  refine (hasSum_sub_one_mul_neg_log_prime p hsc_gt).summable.tsum_le_tsum (fun k ↦ ?_)
    (hk1.add hk2)
  have hconv := (convexOn_exp_factor (log_two_le_mul_log_prime p k)).2 hs₁ hs₂ ha hb hab
  simp only [smul_eq_mul] at hconv
  have hinv_nn : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
  nlinarith

/-- $C(s)$ is antitone on $[3, \infty)$. -/
theorem antitoneOn_auxC : AntitoneOn auxC (Set.Ici 3) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hs₁' : 3 ≤ s₁ := hs₁
  have hs₂' : 3 ≤ s₂ := hs₂
  rw [auxC_def, auxC_def]
  have h1 : (s₂ - 1) * Real.log (zetaReal s₂) ≤ (s₁ - 1) * Real.log (zetaReal s₁) :=
    antitoneOn_sub_one_mul_log_zetaReal hs₁ hs₂ hle
  have h2 : s₂ * Real.log (Iconst s₂) ≤ s₁ * Real.log (Iconst s₁) := by
    simp only [Iconst_def]
    exact Real.strictAntiOn_mul_log_pi_div_mul_sin.antitoneOn
      (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hle
  linarith

/-- $C(s)$ is convex on $[4, \infty)$. -/
theorem convexOn_auxC : ConvexOn ℝ (Set.Ici 4) auxC := by
  have h2 : ConvexOn ℝ (Set.Ici 4) (fun s : ℝ ↦ s * Real.log (Iconst s)) := by
    simpa only [Iconst_def] using
      Real.convexOn_mul_log_pi_div_mul_sin.subset
        (fun s hs ↦ Set.mem_Ioi.mpr (by have : 4 ≤ s := hs; linarith)) (convex_Ici 4)
  exact convexOn_sub_one_mul_log_zetaReal.add h2

theorem auxC_two : auxC 2 = Real.log (Real.pi ^ 4 / 24) := by
  rw [auxC_def, zetaReal_two, Iconst_two, show (2 : ℝ) - 1 = 1 by norm_num, one_mul,
    show (2 : ℝ) * Real.log (Real.pi / 2) = Real.log ((Real.pi / 2) ^ 2) by
      rw [Real.log_pow]; norm_num,
    ← Real.log_mul (by positivity) (by positivity)]
  congr 1; ring

private lemma zetaReal_four : zetaReal 4 = Real.pi ^ 4 / 90 := by
  rw [zetaReal_def, show ((4 : ℝ) : ℂ) = 4 by norm_num, riemannZeta_four,
    show ((Real.pi : ℂ) ^ 4 / 90 : ℂ) = ((Real.pi ^ 4 / 90 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

private lemma zetaReal_tail_le {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 1 < s) :
    ∑' i : ℕ, (((i + m : ℕ) : ℝ) + 1) ^ (-s) ≤ (m : ℝ) ^ (1 - s) / (s - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-s)) (Set.Ici (m : ℝ)) :=
    fun a ha b hb hab ↦ Real.rpow_le_rpow_of_nonpos (hm_pos.trans_le ha) hab (by linarith)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-s)) (Set.Ioi (m : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hm_pos
  have hnn : ∀ t ∈ Set.Ioi (m : ℝ), 0 ≤ t ^ (-s) :=
    fun t ht ↦ Real.rpow_nonneg (hm_pos.trans ht).le _
  have hcomp := hanti.tsum_comp_add_le_integral m hint hnn
  rw [integral_Ioi_rpow_of_lt (by linarith) hm_pos, show -s + 1 = 1 - s by ring,
    ← neg_div_neg_eq, neg_neg, neg_sub] at hcomp
  exact (le_of_eq (tsum_congr fun i ↦ by push_cast; ring_nf)).trans hcomp

private lemma zetaReal_three_lt : zetaReal 3 < 5 / 4 := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by norm_num : (1 : ℝ) < 3)
  rw [zetaReal_def, ← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add 3]
  have hhead : ∑ i ∈ Finset.range 3, ((i : ℝ) + 1) ^ (-(3 : ℝ)) = 1 + 1 / 8 + 1 / 27 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  have htail := zetaReal_tail_le (m := 3) (by omega) (s := 3) (by norm_num)
  have hval : ((3 : ℕ) : ℝ) ^ (1 - (3 : ℝ)) / ((3 : ℝ) - 1) = 1 / 18 := by
    rw [Nat.cast_ofNat, show (1 - (3 : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
    norm_num
  linarith [hhead, htail, hval]

private lemma Iconst_three : Iconst 3 = 2 * Real.pi / (3 * √3) := by
  rw [Iconst_def, Real.sin_pi_div_three]; field_simp

private lemma bconst_three : bconst 3 = Real.pi / (3 * √3) := by
  rw [bconst_def, Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  field_simp

private lemma sqrt_three_gt : (1.73 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
private lemma sqrt_three_lt : √3 < (1.733 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma auxC_three_lt_auxC_two : auxC 3 < auxC 2 := by
  rw [auxC_def, auxC_two, Iconst_three, show (3 : ℝ) - 1 = 2 by norm_num,
    show (2 : ℝ) * Real.log (zetaReal 3) = Real.log (zetaReal 3 ^ 2) by
      rw [Real.log_pow]; norm_num,
    show (3 : ℝ) * Real.log (2 * Real.pi / (3 * √3)) = Real.log ((2 * Real.pi / (3 * √3)) ^ 3) by
      rw [Real.log_pow]; norm_num,
    ← Real.log_mul (pow_pos (zetaReal_pos (by norm_num)) 2).ne' (by positivity)]
  refine Real.log_lt_log (mul_pos (pow_pos (zetaReal_pos (by norm_num)) 2) (by positivity)) ?_
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : zetaReal 3 ^ 2 < (5 / 4 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ zetaReal_three_lt (zetaReal_pos (by norm_num)).le two_ne_zero
  have h2 : (2 * Real.pi / (3 * √3)) ^ 3 = 8 * Real.pi ^ 3 / (81 * √3) := by
    rw [div_pow, mul_pow, mul_pow, show (√3 : ℝ) ^ 3 = (√3) ^ 2 * √3 by ring, hsq]; ring
  rw [h2]
  have hcoeff : (5 / 4 : ℝ) ^ 2 * (8 / (81 * √3)) < Real.pi / 24 := by
    rw [show (5 / 4 : ℝ) ^ 2 * (8 / (81 * √3)) = 25 / (162 * √3) by ring,
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sqrt_three_gt, Real.pi_gt_d4]
  calc zetaReal 3 ^ 2 * (8 * Real.pi ^ 3 / (81 * √3))
      < (5 / 4 : ℝ) ^ 2 * (8 * Real.pi ^ 3 / (81 * √3)) :=
        mul_lt_mul_of_pos_right h1 (by positivity)
    _ = ((5 / 4 : ℝ) ^ 2 * (8 / (81 * √3))) * Real.pi ^ 3 := by ring
    _ < (Real.pi / 24) * Real.pi ^ 3 := mul_lt_mul_of_pos_right hcoeff (by positivity)
    _ = Real.pi ^ 4 / 24 := by ring

/-- $C(s) \le C(2) = \log(\pi^4/24)$ for every integer $s \ge 2$. -/
theorem auxC_le_auxC_two {s : ℕ} (hs : 2 ≤ s) : auxC (s : ℝ) ≤ auxC 2 := by
  rcases eq_or_lt_of_le hs with rfl | hs3
  · norm_num
  · have hs3' : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
    exact (antitoneOn_auxC le_rfl hs3' hs3').trans auxC_three_lt_auxC_two.le

private lemma log_three_halves_bounds :
    (0.405464 : ℝ) < Real.log (3 / 2) ∧ Real.log (3 / 2) < 0.405466 := by
  have hmer := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 3 : ℝ)) (by norm_num)
  have hlog : Real.log (3 / 2) = ∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by
    rw [hmer.tsum_eq, show (1 - 1 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [hlog]
  have hsplit := hmer.summable.sum_add_tsum_nat_add 10
  have hhead_gt : (0.405464 : ℝ) < ∑ n ∈ Finset.range 10, (1 / 3 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hhead_lt : ∑ n ∈ Finset.range 10, (1 / 3 : ℝ) ^ (n + 1) / (n + 1 : ℝ) < 0.405465 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have htail_nn : 0 ≤ ∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 10 + 1) / ((n + 10 : ℕ) + 1 : ℝ) :=
    tsum_nonneg fun _ ↦ by positivity
  have hgeom : Summable (fun n : ℕ ↦ ((1 / 3 : ℝ) ^ 11 / 11) * (1 / 3 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_le : ∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 10 + 1) / ((n + 10 : ℕ) + 1 : ℝ) ≤
      ((1 / 3 : ℝ) ^ 11 / 11) * (1 - 1 / 3)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (by norm_num) (by norm_num), ← tsum_mul_left]
    refine ((summable_nat_add_iff 10).mpr hmer.summable).tsum_le_tsum (fun n ↦ ?_) hgeom
    have hpow : (1 / 3 : ℝ) ^ (n + 10 + 1) = (1 / 3 : ℝ) ^ 11 * (1 / 3 : ℝ) ^ n := by
      rw [← pow_add]; congr 1; omega
    have hden : (11 : ℝ) ≤ ((n + 10 : ℕ) + 1 : ℝ) := by exact_mod_cast (by omega : 11 ≤ n + 10 + 1)
    calc (1 / 3 : ℝ) ^ (n + 10 + 1) / ((n + 10 : ℕ) + 1 : ℝ)
        = ((1 / 3 : ℝ) ^ 11 * (1 / 3 : ℝ) ^ n) / ((n + 10 : ℕ) + 1 : ℝ) := by rw [hpow]
      _ ≤ ((1 / 3 : ℝ) ^ 11 * (1 / 3 : ℝ) ^ n) / 11 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = ((1 / 3 : ℝ) ^ 11 / 11) * (1 / 3 : ℝ) ^ n := by ring
  have htail_lt : ((1 / 3 : ℝ) ^ 11 / 11) * (1 - 1 / 3 : ℝ)⁻¹ < 0.000001 := by norm_num
  constructor <;> linarith

private lemma log_eight_thirds_eq : Real.log (8 / 3) = 2 * Real.log 2 - Real.log (3 / 2) := by
  rw [show (8 / 3 : ℝ) = (2 : ℝ) ^ 2 / (3 / 2 : ℝ) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num

private lemma log_two_thirds_eq : Real.log (2 / 3) = -Real.log (3 / 2) := by
  rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]

private lemma zetaReal_72_le : zetaReal 72 ≤ 1 + 1 / 1000000 := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by norm_num : (1 : ℝ) < 72)
  rw [zetaReal_def, ← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add 2]
  have hhead : ∑ i ∈ Finset.range 2, ((i : ℝ) + 1) ^ (-(72 : ℝ)) = 1 + (2 : ℝ) ^ (-(72 : ℝ)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  have htail := zetaReal_tail_le (m := 2) (by omega) (s := 72) (by norm_num)
  have hpow72 : (2 : ℝ) ^ (-(72 : ℝ)) ≤ 1 / 2000000 := by
    rw [show (-(72 : ℝ)) = -((72 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]; norm_num
  have hpow71 : ((2 : ℕ) : ℝ) ^ (1 - (72 : ℝ)) / ((72 : ℝ) - 1) ≤ 1 / 2000000 := by
    rw [Nat.cast_ofNat, show (1 - (72 : ℝ)) = -((71 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  linarith

private lemma auxC_four_lt : auxC 4 < 0.72 := by
  have hI4 : Iconst 4 = Real.pi / (2 * √2) := by
    rw [Iconst_def, Real.sin_pi_div_four]; field_simp; ring
  rw [auxC_def, zetaReal_four, hI4, show (4 : ℝ) - 1 = 3 by norm_num,
    show (3 : ℝ) * Real.log (Real.pi ^ 4 / 90) = Real.log ((Real.pi ^ 4 / 90) ^ 3) by
      rw [Real.log_pow]; norm_num,
    show (4 : ℝ) * Real.log (Real.pi / (2 * √2)) = Real.log ((Real.pi / (2 * √2)) ^ 4) by
      rw [Real.log_pow]; norm_num,
    ← Real.log_mul (by positivity) (by positivity)]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hI4_pow : (Real.pi / (2 * √2)) ^ 4 = Real.pi ^ 4 / 64 := by
    rw [div_pow, mul_pow, show (√2 : ℝ) ^ 4 = ((√2) ^ 2) ^ 2 by ring, hsq2]; ring
  rw [hI4_pow]
  have hprod_lt : (Real.pi ^ 4 / 90) ^ 3 * (Real.pi ^ 4 / 64) < 2 := by
    have h1 : (Real.pi ^ 4 / 90) ^ 3 < (97.42 / 90 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith [pi_pow4_lt]) (by positivity) (by norm_num)
    have h2 : Real.pi ^ 4 / 64 < 97.42 / 64 := by linarith [pi_pow4_lt]
    exact (mul_lt_mul'' h1 h2 (by positivity) (by positivity)).trans (by norm_num)
  linarith [Real.log_lt_log (by positivity) hprod_lt, Real.log_two_lt_d9]

end AuxC

/-! ### Proposition `\label{prop:Upsilon-signs}` -/

section UpsilonSigns

/-- For $d = 1$ and $r \ge 2$, $\Upsilon_{1,r,q} > 0$ for every $q$. -/
theorem UpsilonConst_one_dim_pos {r : ℕ} (hr : 2 ≤ r) (q : ℝ≥0∞) : 0 < UpsilonConst 1 r q := by
  have hr_gt : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hz := one_lt_zetaReal hr_gt
  have hI := one_lt_Iconst hr_gt
  rw [UpsilonConst_eq_rewrite (by omega : 1 < 1 * r) q]
  simp only [Nat.one_mul, Nat.cast_one, div_one, unitBallVol_one_dim]
  rw [Real.log_div two_ne_zero (zero_lt_one.trans hz).ne']
  exact add_pos
    (mul_pos (sub_pos.mpr hr_gt) (by linarith [Real.log_pos hz, Real.log_two_lt_d9]))
    (mul_pos (zero_lt_one.trans hr_gt) (Real.log_pos hI))

/-- For $d \ge 2$ and $r \ge 1$, $\Upsilon_{d,r,\infty} < 0$. -/
theorem UpsilonConst_top_neg {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) : UpsilonConst d r ⊤ < 0 := by
  have hdr : 1 < d * r := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs_ge_d : (d : ℝ) ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right d hr
  rw [UpsilonConst_eq_auxC hdr ⊤, unitBallVol_top]
  have hlog_prod : Real.log ((d : ℝ) * (2 : ℝ) ^ d) = Real.log (d : ℝ) + (d : ℝ) * Real.log 2 := by
    rw [Real.log_mul hd_pos.ne' (by positivity), Real.log_pow]
  have hlog_pow : Real.log ((2 : ℝ) ^ d) = (d : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have hlog2 := Real.log_two_gt_d9
  have hlogd_ge : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log two_pos hd_ge2
  have hstep1 : ((d * r : ℕ) : ℝ) * (1 - Real.log ((d : ℝ) * (2 : ℝ) ^ d)) ≤
      (d : ℝ) * (1 - Real.log ((d : ℝ) * (2 : ℝ) ^ d)) :=
    mul_le_mul_of_nonpos_right hs_ge_d (by rw [hlog_prod]; nlinarith)
  have hC : auxC ((d * r : ℕ) : ℝ) ≤ auxC 2 := auxC_le_auxC_two (by nlinarith)
  have hd_bound : (d : ℝ) * (1 - Real.log (d : ℝ) - ((d : ℝ) - 1) * Real.log 2) ≤
      2 * (1 - 2 * Real.log 2) := by
    have h1 : 1 - Real.log (d : ℝ) - ((d : ℝ) - 1) * Real.log 2 ≤ 1 - 2 * Real.log 2 := by
      nlinarith
    nlinarith
  have hcomb : (d : ℝ) * (1 - Real.log ((d : ℝ) * (2 : ℝ) ^ d)) + Real.log ((2 : ℝ) ^ d) - 1 =
      (d : ℝ) * (1 - Real.log (d : ℝ) - ((d : ℝ) - 1) * Real.log 2) - 1 := by
    rw [hlog_prod, hlog_pow]; ring
  have hval2 : 2 * (1 - 2 * Real.log 2) - 1 + auxC 2 = UpsilonConst 2 1 ⊤ := by
    rw [auxC_two, UpsilonConst_two_one_top]
    have h4 : (4 : ℝ) * Real.log 2 = Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
    have hsub : Real.log (Real.pi ^ 4 / 24) - Real.log 16 = Real.log (Real.pi ^ 4 / 384) := by
      rw [← Real.log_div (by positivity) (by norm_num)]; congr 1; ring
    linarith [h4, hsub]
  linarith [UpsilonConst_two_one_top_neg]

private lemma dim_mul_unitBallVol_one (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) * unitBallVol d 1 = (2 : ℝ) ^ d / ((Nat.factorial (d - 1) : ℕ) : ℝ) := by
  rw [unitBallVol_one]
  cases d with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk]

private lemma UpsilonConst_two_ge_two_one_neg {r : ℕ} (hr : 2 ≤ r) : UpsilonConst 2 r 1 < 0 := by
  rw [UpsilonConst_eq_auxC (by omega : 1 < 2 * r) 1, unitBallVol_one]
  simp only [Nat.cast_ofNat, Nat.factorial_two, Nat.cast_mul]
  rw [show (2 : ℝ) * (2 ^ 2 / (2 : ℝ)) = 4 by norm_num, show (2 : ℝ) ^ 2 / (2 : ℝ) = 2 by norm_num]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hs4 : (4 : ℝ) ≤ 2 * (r : ℝ) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hC : auxC (2 * (r : ℝ)) ≤ auxC 4 :=
    antitoneOn_auxC (show (3 : ℝ) ≤ 4 by norm_num) (show (3 : ℝ) ≤ 2 * (r : ℝ) by linarith) hs4
  nlinarith [Real.log_two_gt_d9, auxC_four_lt]

private lemma UpsilonConst_three_one_neg {r : ℕ} (hr : 1 ≤ r) : UpsilonConst 3 r 1 < 0 := by
  rw [UpsilonConst_eq_auxC (by omega : 1 < 3 * r) 1, unitBallVol_one]
  simp only [Nat.cast_ofNat, show Nat.factorial 3 = 6 by rfl, Nat.cast_mul]
  rw [show (3 : ℝ) * (2 ^ 3 / (6 : ℝ)) = 4 by norm_num,
    show (2 : ℝ) ^ 3 / (6 : ℝ) = 4 / 3 by norm_num]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hs3 : (3 : ℝ) ≤ 3 * (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hC : auxC (3 * (r : ℝ)) ≤ auxC 3 := antitoneOn_auxC le_rfl hs3 hs3
  have hC3 : auxC 3 < 1.05 := by
    rw [auxC_def, Iconst_three, show (3 : ℝ) - 1 = 2 by norm_num,
      show (2 : ℝ) * Real.log (zetaReal 3) = Real.log (zetaReal 3 ^ 2) by
        rw [Real.log_pow]; norm_num,
      show (3 : ℝ) * Real.log (2 * Real.pi / (3 * √3)) = Real.log ((2 * Real.pi / (3 * √3)) ^ 3) by
        rw [Real.log_pow]; norm_num,
      ← Real.log_mul (pow_pos (zetaReal_pos (by norm_num)) 2).ne' (by positivity)]
    have h1 : zetaReal 3 ^ 2 < (5 / 4 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ zetaReal_three_lt (zetaReal_pos (by norm_num)).le two_ne_zero
    have h2 : (2 * Real.pi / (3 * √3)) ^ 3 < (1.211 : ℝ) ^ 3 :=
      pow_lt_pow_left₀
        (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d4, sqrt_three_gt])
        (by positivity) (by norm_num)
    have hprod : zetaReal 3 ^ 2 * (2 * Real.pi / (3 * √3)) ^ 3 < 2.8 :=
      (mul_lt_mul'' h1 h2 (by positivity) (by positivity)).trans (by norm_num)
    have hexp : (2.8 : ℝ) < Real.exp 1.05 := by
      rw [show (1.05 : ℝ) = 1 + 0.05 by norm_num, Real.exp_add]
      nlinarith [Real.add_one_le_exp (0.05 : ℝ), Real.exp_one_gt_d9]
    exact (Real.log_lt_log (mul_pos (pow_pos (zetaReal_pos (by norm_num)) 2) (by positivity))
      (hprod.trans hexp)).trans_eq (Real.log_exp _)
  have hlog43 : Real.log (4 / 3) < 0.3 := by
    have h43 : Real.log (4 / 3) = Real.log 2 - Real.log (3 / 2) := by
      rw [← Real.log_div two_ne_zero (by norm_num)]; congr 1; norm_num
    linarith [Real.log_two_lt_d9, log_three_halves_bounds.1]
  nlinarith [Real.log_two_gt_d9]

private lemma UpsilonConst_four_one_formula (r : ℕ) (hr : 1 ≤ r) :
    UpsilonConst 4 r 1 =
      (4 * (r : ℝ)) * (1 - Real.log (8 / 3)) + Real.log (2 / 3) - 1 + auxC (4 * (r : ℝ)) := by
  rw [UpsilonConst_eq_auxC (by omega : 1 < 4 * r) 1, unitBallVol_one]
  simp only [Nat.cast_mul, Nat.cast_ofNat, show Nat.factorial 4 = 24 by rfl]
  norm_num

private lemma UpsilonConst_four_one_one_neg : UpsilonConst 4 1 1 < 0 := by
  rw [UpsilonConst_four_one_formula 1 le_rfl]
  simp only [Nat.cast_one, mul_one, log_eight_thirds_eq, log_two_thirds_eq]
  linarith [Real.log_two_gt_d9, log_three_halves_bounds.2, auxC_four_lt]

private lemma UpsilonConst_four_18_one_neg : UpsilonConst 4 18 1 < 0 := by
  rw [UpsilonConst_four_one_formula 18 (by omega),
    show (4 * ((18 : ℕ) : ℝ)) = 72 by norm_num, log_eight_thirds_eq, log_two_thirds_eq, auxC_def]
  have hz72 : (72 - 1 : ℝ) * Real.log (zetaReal 72) < 0.0001 := by
    have hlog := (Real.log_le_sub_one_of_pos (zetaReal_pos (by norm_num))).trans
      (by linarith [zetaReal_72_le] : zetaReal 72 - 1 ≤ 1 / 1000000)
    linarith
  have hI72 : (72 : ℝ) * Real.log (Iconst 72) < 0.0229 := by
    set x : ℝ := Real.pi / 72
    have hx_pos : 0 < x := by positivity
    have hx_lt : x < 0.04364 := by dsimp only [x]; linarith [Real.pi_lt_d4]
    have hdenom_pos : 0 < 1 - x ^ 2 / 6 := by nlinarith
    have hsin_ge : x * (1 - x ^ 2 / 6) < Real.sin x := by linarith [Real.sin_gt_sub_cube hx_pos]
    have hI_lt : Iconst 72 < (1 - x ^ 2 / 6)⁻¹ := by
      have hI_eq : Iconst 72 = x / Real.sin x := by rw [Iconst_def]; dsimp only [x]; field_simp
      rw [hI_eq, div_lt_iff₀ (Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_gt_d4]))]
      have h1 : x = (1 - x ^ 2 / 6)⁻¹ * (x * (1 - x ^ 2 / 6)) := by
        rw [← mul_assoc, mul_comm ((1 - x ^ 2 / 6)⁻¹) x, mul_assoc,
          inv_mul_cancel₀ hdenom_pos.ne', mul_one]
      calc x = (1 - x ^ 2 / 6)⁻¹ * (x * (1 - x ^ 2 / 6)) := h1
        _ < (1 - x ^ 2 / 6)⁻¹ * Real.sin x :=
          mul_lt_mul_of_pos_left hsin_ge (inv_pos.mpr hdenom_pos)
    have hsub_eq : (1 - x ^ 2 / 6)⁻¹ - 1 = (x ^ 2 / 6) / (1 - x ^ 2 / 6) := by
      rw [eq_div_iff hdenom_pos.ne', sub_mul, one_mul, inv_mul_cancel₀ hdenom_pos.ne']; ring
    have hlogI : Real.log (Iconst 72) < (x ^ 2 / 6) / (1 - x ^ 2 / 6) :=
      ((Real.log_lt_log (Iconst_pos (by norm_num)) hI_lt).trans_le
        (Real.log_le_sub_one_of_pos (inv_pos.mpr hdenom_pos))).trans_eq hsub_eq
    have hfrac_lt : (x ^ 2 / 6) / (1 - x ^ 2 / 6) < 0.000318 := by
      rw [div_lt_iff₀ hdenom_pos]; nlinarith
    linarith
  linarith [Real.log_two_gt_d9, log_three_halves_bounds.2, hz72, hI72]

private lemma UpsilonConst_four_le_18_one_neg {r : ℕ} (hr1 : 1 ≤ r) (hr18 : r ≤ 18) :
    UpsilonConst 4 r 1 < 0 := by
  let g : ℝ → ℝ := fun s ↦ s * (1 - Real.log (8 / 3)) + Real.log (2 / 3) - 1 + auxC s
  have hg_conv : ConvexOn ℝ (Set.Ici 4) g := by
    have hlin : ConvexOn ℝ (Set.Ici 4)
        (fun s : ℝ ↦ s * (1 - Real.log (8 / 3)) + Real.log (2 / 3) - 1) :=
      ⟨convex_Ici 4, fun x _ y _ a b _ _ hab ↦ by
        simp only [smul_eq_mul]
        have h : (a * x + b * y) * (1 - Real.log (8 / 3)) + Real.log (2 / 3) - 1 =
            (a * x + b * y) * (1 - Real.log (8 / 3)) + (a + b) * (Real.log (2 / 3) - 1) := by
          rw [hab, one_mul]; ring
        linarith⟩
    exact hlin.add convexOn_auxC
  let a : ℝ := (72 - 4 * (r : ℝ)) / 68
  let b : ℝ := (4 * (r : ℝ) - 4) / 68
  have ha : 0 ≤ a := by dsimp only [a]; have : (r : ℝ) ≤ 18 := by exact_mod_cast hr18
                        linarith
  have hb : 0 ≤ b := by dsimp only [b]; have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
                        linarith
  have hab : a + b = 1 := by dsimp only [a, b]; ring
  have hle := hg_conv.2 (show (4 : ℝ) ∈ Set.Ici 4 by norm_num)
    (show (72 : ℝ) ∈ Set.Ici 4 by norm_num) ha hb hab
  have hcomb : a • (4 : ℝ) + b • (72 : ℝ) = 4 * (r : ℝ) := by simp only [smul_eq_mul, a, b]; ring
  rw [hcomb] at hle
  have hg4 : g 4 < 0 := by
    simpa [g, UpsilonConst_four_one_formula 1 le_rfl] using UpsilonConst_four_one_one_neg
  have hg72 : g 72 < 0 := by
    have h18 := UpsilonConst_four_18_one_neg
    rw [UpsilonConst_four_one_formula 18 (by omega), show (4 * ((18 : ℕ) : ℝ)) = 72 by norm_num]
      at h18
    exact h18
  rw [UpsilonConst_four_one_formula r hr1]
  simp only [smul_eq_mul] at hle
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [← ha0, hb1] at hle; linarith
  · exact hle.trans_lt (by nlinarith)

private lemma UpsilonConst_four_ge_19_one_pos {r : ℕ} (hr : 19 ≤ r) : 0 < UpsilonConst 4 r 1 := by
  rw [UpsilonConst_four_one_formula r (by omega), log_eight_thirds_eq, log_two_thirds_eq]
  have hs76 : (76 : ℝ) ≤ 4 * (r : ℝ) := by
    have : (19 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hC := auxC_pos (by linarith : (1 : ℝ) < 4 * (r : ℝ))
  nlinarith [Real.log_two_lt_d9, log_three_halves_bounds.1]

private lemma dim_mul_unitBallVol_one_le_four_thirds {d : ℕ} (hd : 5 ≤ d) :
    (d : ℝ) * unitBallVol d 1 ≤ 4 / 3 := by
  rw [dim_mul_unitBallVol_one d (by omega)]
  induction d, hd using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have hfac : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast (by omega : m - 1 + 1 = m)]
    rw [Nat.add_sub_cancel, pow_succ, hfac]
    have hrew : (2 : ℝ) ^ m * 2 / ((m : ℝ) * (Nat.factorial (m - 1) : ℝ)) =
        (2 / (m : ℝ)) * ((2 : ℝ) ^ m / (Nat.factorial (m - 1) : ℝ)) := by ring
    rw [hrew]
    have hm_ge : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hratio : 2 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    exact (mul_le_mul hratio ih (by positivity) zero_le_one).trans_eq (one_mul _)

private lemma UpsilonConst_dim_ge_five_one_pos {d r : ℕ} (hd : 5 ≤ d) (hr : 1 ≤ r) :
    0 < UpsilonConst d r 1 := by
  have hdr : 1 < d * r := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hv_pos := unitBallVol_pos d 1
  rw [UpsilonConst_eq_auxC hdr 1]
  have hlog_h := Real.log_le_log (mul_pos hd_pos hv_pos) (dim_mul_unitBallVol_one_le_four_thirds hd)
  have hlog43_lt : Real.log (4 / 3) < 0.3 := by
    have h43 : Real.log (4 / 3) = Real.log 2 - Real.log (3 / 2) := by
      rw [← Real.log_div two_ne_zero (by norm_num)]; congr 1; norm_num
    linarith [Real.log_two_lt_d9, log_three_halves_bounds.1]
  have hrewrite : ((d * r : ℕ) : ℝ) * (1 - Real.log ((d : ℝ) * unitBallVol d 1)) +
      Real.log (unitBallVol d 1) - 1 =
      (((d * r : ℕ) : ℝ) - 1) * (1 - Real.log ((d : ℝ) * unitBallVol d 1)) - Real.log (d : ℝ) := by
    rw [Real.log_mul hd_pos.ne' hv_pos.ne']; ring
  rw [hrewrite]
  have hs_ge : (d : ℝ) - 1 ≤ ((d * r : ℕ) : ℝ) - 1 := by
    have : (d : ℝ) ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right d hr
    linarith
  have hlog_le : Real.log (d : ℝ) ≤ (d : ℝ) / 5 + Real.log 5 - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hd_pos (by norm_num : (0 : ℝ) < 5))
    rw [Real.log_div hd_pos.ne' (by norm_num)] at h; linarith
  have hlog5_lt : Real.log 5 < 1.61 := by
    have h2 : (1.8396 : ℝ) ≤ Real.exp 0.61 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.61) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
      norm_num at this ⊢; linarith
    have h5 : (5 : ℝ) < Real.exp 1.61 := by
      rw [show (1.61 : ℝ) = 1 + 0.61 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9, h2]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h5
  have hC := auxC_pos (by exact_mod_cast hdr : (1 : ℝ) < ((d * r : ℕ) : ℝ))
  nlinarith

/-- Exact classification of $\Upsilon_{d,r,1} > 0$ for $d \ge 2, r \ge 1$. -/
theorem UpsilonConst_one_pos_iff {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    0 < UpsilonConst d r 1 ↔ (d = 2 ∧ r = 1) ∨ (d = 4 ∧ 19 ≤ r) ∨ 5 ≤ d := by
  constructor
  · intro hpos; by_contra hnot
    rcases (by omega : (d = 2 ∧ 2 ≤ r) ∨ d = 3 ∨ (d = 4 ∧ r ≤ 18)) with
      ⟨rfl, hr2⟩ | rfl | ⟨rfl, hr18⟩
    · linarith [UpsilonConst_two_ge_two_one_neg hr2]
    · linarith [UpsilonConst_three_one_neg hr]
    · linarith [UpsilonConst_four_le_18_one_neg hr hr18]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hr19⟩ | hd5)
    · exact UpsilonConst_two_one_one_pos
    · exact UpsilonConst_four_ge_19_one_pos hr19
    · exact UpsilonConst_dim_ge_five_one_pos hd5 hr

/-- Negative cases `\label{eq:Upsilon-negative-cases}`: in every remaining case with $d \ge 2$,
$\Upsilon_{d,r,q} < 0$ for all $1 \le q \le \infty$. -/
theorem UpsilonConst_neg_of_cases {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (hcase : (d = 2 ∧ 2 ≤ r) ∨ d = 3 ∨ (d = 4 ∧ r ≤ 18)) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    UpsilonConst d r q < 0 := by
  have h1 : UpsilonConst d r 1 < 0 := by
    rcases hcase with ⟨rfl, hr2⟩ | rfl | ⟨rfl, hr18⟩
    · exact UpsilonConst_two_ge_two_one_neg hr2
    · exact UpsilonConst_three_one_neg hr
    · exact UpsilonConst_four_le_18_one_neg hr hr18
  exact ((strictAntiOn_UpsilonConst hd hr).antitoneOn (le_rfl : (1 : ℝ≥0∞) ≤ 1) hq hq).trans_lt h1

/-- Volume characterization `\label{eq:Upsilon-zero-volume}` of a zero of $\Upsilon_{d,r,q}$. -/
theorem UpsilonConst_eq_zero_iff_unitBallVol {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) :
    UpsilonConst d r q = 0 ↔
      unitBallVol d q =
        Real.exp 1 * zetaReal ((d * r : ℕ) : ℝ) *
          (Iconst ((d * r : ℕ) : ℝ) / (d : ℝ)) ^
            (((d * r : ℕ) : ℝ) / (((d * r : ℕ) : ℝ) - 1)) := by
  rw [UpsilonConst_eq_rewrite hdr q]
  set s : ℝ := ((d * r : ℕ) : ℝ)
  have hs_gt : 1 < s := by dsimp only [s]; exact_mod_cast hdr
  have hs1 : 0 < s - 1 := sub_pos.mpr hs_gt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdr
  have hv_pos := unitBallVol_pos d q
  have hz_pos := zetaReal_pos hs_gt
  have hI_pos := Iconst_pos hs_gt
  have hrhs_pos : 0 < Real.exp 1 * zetaReal s * (Iconst s / (d : ℝ)) ^ (s / (s - 1)) := by
    positivity
  rw [← (Real.log_injOn_pos).eq_iff hv_pos hrhs_pos,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_pos 1).ne' hz_pos.ne',
    Real.log_exp, Real.log_rpow (div_pos hI_pos hd_pos), Real.log_div hv_pos.ne' hz_pos.ne']
  constructor
  · intro h0
    have h1 : (s - 1) * Real.log (unitBallVol d q) =
        (s - 1) * (1 + Real.log (zetaReal s)) + s * Real.log (Iconst s / (d : ℝ)) := by linarith
    calc Real.log (unitBallVol d q)
        = ((s - 1) * Real.log (unitBallVol d q)) / (s - 1) := by field_simp [hs1.ne']
      _ = ((s - 1) * (1 + Real.log (zetaReal s)) + s * Real.log (Iconst s / (d : ℝ))) / (s - 1) :=
          by rw [h1]
      _ = 1 + Real.log (zetaReal s) + s / (s - 1) * Real.log (Iconst s / (d : ℝ)) := by
          field_simp [hs1.ne']
  · intro heq
    have hmul : (s - 1) * Real.log (unitBallVol d q) =
        (s - 1) * (1 + Real.log (zetaReal s)) + s * Real.log (Iconst s / (d : ℝ)) := by
      rw [heq]; field_simp [hs1.ne']
    linarith

/-- Proposition `\label{prop:Upsilon-signs}`: existence and uniqueness of the zero threshold
$q_\Upsilon(d,r) \in (1, \infty)$ for $d \ge 2$ in the cases `\label{eq:Upsilon-zero-cases}`. -/
theorem existsUnique_UpsilonConst_eq_zero {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    (∃! q : ℝ≥0∞, q ∈ Set.Ioo (1 : ℝ≥0∞) ⊤ ∧ UpsilonConst d r q = 0) ↔
      (d = 2 ∧ r = 1) ∨ (d = 4 ∧ 19 ≤ r) ∨ 5 ≤ d := by
  have hdr : 1 < d * r := by nlinarith
  have hanti := strictAntiOn_UpsilonConst hd hr
  constructor
  · rintro ⟨q, ⟨⟨hq1, _⟩, hq0⟩, _⟩
    rw [← UpsilonConst_one_pos_iff hd hr]
    exact hq0 ▸ hanti (le_rfl : (1 : ℝ≥0∞) ≤ 1) hq1.le hq1
  · intro hcase
    have hpos1 : 0 < UpsilonConst d r 1 := (UpsilonConst_one_pos_iff hd hr).mpr hcase
    have hneg_top : UpsilonConst d r ⊤ < 0 := UpsilonConst_top_neg hd hr
    have hcont_Icc : ContinuousOn (UpsilonConst d r) (Set.Icc (1 : ℝ≥0∞) ⊤) :=
      (continuousOn_UpsilonConst hdr).mono fun _ hx ↦ hx.1
    obtain ⟨q, hq_Icc, hq0⟩ :=
      intermediate_value_Icc' (le_top : (1 : ℝ≥0∞) ≤ ⊤) hcont_Icc ⟨hneg_top.le, hpos1.le⟩
    have hq_gt1 : 1 < q := lt_of_le_of_ne hq_Icc.1 fun h ↦ by linarith [h ▸ hq0]
    have hq_lt_top : q < ⊤ := lt_of_le_of_ne hq_Icc.2 fun h ↦ by linarith [h ▸ hq0]
    refine ⟨q, ⟨⟨hq_gt1, hq_lt_top⟩, hq0⟩, fun q' ⟨⟨hq'1, _⟩, hq'0⟩ ↦
      hanti.injOn hq'1.le hq_gt1.le (hq'0.trans hq0.symm)⟩

/-- Specialization of Proposition `\label{prop:Upsilon-signs}` to $(d, r) = (2, 1)$: the unique
zero $q_\Upsilon(2, 1)$ lies in $(1, 2)$
and satisfies $v_{2, q_\Upsilon(2, 1)} = e \pi^4 / 96$. -/
theorem existsUnique_UpsilonConst_two_one_eq_zero :
    ∃! q : ℝ≥0∞, q ∈ Set.Ioo (1 : ℝ≥0∞) 2 ∧ UpsilonConst 2 1 q = 0 ∧
      unitBallVol 2 q = Real.exp 1 * Real.pi ^ 4 / 96 := by
  have hanti := strictAntiOn_UpsilonConst (d := 2) (r := 1) le_rfl le_rfl
  have hcont_Icc : ContinuousOn (UpsilonConst 2 1) (Set.Icc (1 : ℝ≥0∞) 2) :=
    (continuousOn_UpsilonConst (by norm_num : 1 < 2 * 1)).mono fun _ hx ↦ hx.1
  obtain ⟨q, hq_Icc, hq0⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ≥0∞) ≤ 2) hcont_Icc
    ⟨UpsilonConst_two_one_two_neg.le, UpsilonConst_two_one_one_pos.le⟩
  have hq_gt1 : 1 < q := lt_of_le_of_ne hq_Icc.1 fun h ↦ by
    linarith [h ▸ hq0, UpsilonConst_two_one_one_pos]
  have hq_lt2 : q < 2 := lt_of_le_of_ne hq_Icc.2 fun h ↦ by
    linarith [h ▸ hq0, UpsilonConst_two_one_two_neg]
  have hvol : unitBallVol 2 q = Real.exp 1 * Real.pi ^ 4 / 96 := by
    have hv := (UpsilonConst_eq_zero_iff_unitBallVol (by norm_num : 1 < 2 * 1) q).mp hq0
    simp only [mul_one, Nat.cast_ofNat, zetaReal_two, Iconst_two] at hv
    rw [show (2 : ℝ) / ((2 : ℝ) - 1) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hv
    rw [hv]; ring
  exact ⟨q, ⟨⟨hq_gt1, hq_lt2⟩, hq0, hvol⟩, fun q' ⟨⟨hq'1, _⟩, hq'0, _⟩ ↦
    hanti.injOn hq'1.le hq_gt1.le (hq'0.trans hq0.symm)⟩

end UpsilonSigns

/-! ### Proposition `\label{prop:Lambda-signs}` and 1D gap constants -/

section LambdaSigns

/-- For $d = 1$ and $r \ge 2$, $\Lambda_{1,r,q} > 0$ for every $q$. -/
theorem LambdaConst_one_dim_pos {r : ℕ} (hr : 2 ≤ r) (q : ℝ≥0∞) : 0 < LambdaConst 1 r q := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by linarith
  have hrew := LambdaConst_div_r_eq_rewrite (by omega : 1 < 1 * r) q
  simp only [Nat.cast_one, one_mul, unitBallVol_one_dim] at hrew
  have hprod : 1 < Iconst (r : ℝ) * zetaReal (r : ℝ) := by
    nlinarith [one_lt_Iconst hr_gt1, one_lt_zetaReal hr_gt1]
  have hdiv_pos : 0 < LambdaConst 1 r q / (r : ℝ) := by
    rw [hrew, Real.log_div (by positivity) two_ne_zero]
    linarith [bconst_nonneg hr_ge2, Real.log_pos hprod, Real.log_two_lt_d9]
  exact (div_pos_iff_of_pos_right hr_pos).mp hdiv_pos

private lemma antitoneOn_mul_cot :
    AntitoneOn (fun x : ℝ ↦ x * Real.cot x) (Set.Ioc 0 (Real.pi / 2)) := by
  let f : ℝ → ℝ := fun x ↦ x * Real.cot x
  let f' : ℝ → ℝ := fun x ↦ (Real.sin x * Real.cos x - x) / (Real.sin x) ^ 2
  have hcont : ContinuousOn f (Set.Ioc 0 (Real.pi / 2)) :=
    continuousOn_id.mul (ContinuousOn.congr (f := fun x ↦ Real.cos x / Real.sin x)
      (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn fun x hx ↦
        (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt (by linarith [Real.pi_pos]))).ne')
      fun x _ ↦ Real.cot_eq_cos_div_sin x)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt f (f' x) x := fun x hx ↦ by
    have hs := (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))).ne'
    have hcot : HasDerivAt Real.cot (-(1 / (Real.sin x) ^ 2)) x := by
      have h1 := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs
      have h2 : (-Real.sin x * Real.sin x - Real.cos x * Real.cos x) / (Real.sin x) ^ 2 =
          -(1 / (Real.sin x) ^ 2) := by
        have hpyth := Real.sin_sq_add_cos_sq x; field_simp [hs]; nlinarith
      rw [h2] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall Real.cot_eq_cos_div_sin)
    exact ((hasDerivAt_id x).mul hcot).congr_deriv (by
      dsimp only [f', id]; rw [Real.cot_eq_cos_div_sin]; field_simp [hs]; ring)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 (Real.pi / 2)) hcont
    (fun x hx ↦ (hderiv x (by simpa [interior_Ioc] using hx)).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have h2x := Real.sin_lt (by linarith [hx.1] : 0 < 2 * x)
  rw [Real.sin_two_mul] at h2x; linarith

private lemma dim_mul_unitBallVol_one_le_eight_thirds {d : ℕ} (hd : 4 ≤ d) :
    (d : ℝ) * unitBallVol d 1 ≤ 8 / 3 := by
  rcases eq_or_lt_of_le hd with rfl | hd5
  · rw [dim_mul_unitBallVol_one 4 (by omega)]; norm_num [Nat.factorial]
  · exact (dim_mul_unitBallVol_one_le_four_thirds hd5).trans (by norm_num)

/-- For $d \ge 2$ and $r \ge 1$, $\Lambda_{d,r,1} > 0$. -/
theorem LambdaConst_one_pos {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) : 0 < LambdaConst d r 1 := by
  by_cases h21 : d = 2 ∧ r = 1
  · rcases h21 with ⟨rfl, rfl⟩; exact LambdaConst_two_one_one_pos
  have hdr : 1 < d * r := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_ge2 : (2 : ℝ) ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hs_gt1 : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by linarith
  have hprod : 1 < Iconst ((d * r : ℕ) : ℝ) * zetaReal ((d * r : ℕ) : ℝ) := by
    nlinarith [one_lt_Iconst hs_gt1, one_lt_zetaReal hs_gt1]
  have hdiv_pos : 0 < LambdaConst d r 1 / (r : ℝ) := by
    rw [LambdaConst_div_r_eq_rewrite hdr 1,
      Real.log_div (by positivity) (mul_pos hd_pos (unitBallVol_pos d 1)).ne']
    rcases le_or_gt 4 d with hd4 | hdlt4
    · have hlogh : Real.log ((d : ℝ) * unitBallVol d 1) < 1 :=
        calc Real.log ((d : ℝ) * unitBallVol d 1)
            ≤ Real.log (8 / 3) :=
              Real.log_le_log (mul_pos hd_pos (unitBallVol_pos d 1))
                (dim_mul_unitBallVol_one_le_eight_thirds hd4)
          _ < Real.log (Real.exp 1) :=
              Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
          _ = 1 := Real.log_exp 1
      linarith [bconst_nonneg hs_ge2, Real.log_pos hprod, hlogh]
    · have hd23 : d = 2 ∨ d = 3 := by omega
      have hs3 : 3 ≤ d * r := by rcases hd23 with rfl | rfl <;> omega
      have hh4 : (d : ℝ) * unitBallVol d 1 = 4 := by
        rcases hd23 with rfl | rfl
        · rw [dim_mul_unitBallVol_one 2 (by omega)]; norm_num [Nat.factorial]
        · rw [dim_mul_unitBallVol_one 3 (by omega)]; norm_num [Nat.factorial]
      have hs_ge3 : (3 : ℝ) ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast hs3
      have hb_ge : bconst 3 ≤ bconst ((d * r : ℕ) : ℝ) := by
        rw [bconst_def, bconst_def]
        exact antitoneOn_mul_cot
          ⟨by positivity, div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)⟩
          ⟨by positivity, div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by norm_num)⟩
          (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hs_ge3)
      have hb3 : (0.6 : ℝ) < bconst 3 := by
        rw [bconst_three, lt_div_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_d4, sqrt_three_lt]
      have hlog4 : Real.log 4 < 1.4 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast
        linarith [Real.log_two_lt_d9]
      rw [hh4]; linarith [Real.log_pos hprod, hb_ge, hb3, hlog4]
  exact (div_pos_iff_of_pos_right hr_pos).mp hdiv_pos

private lemma exp_one_add_bconst_mul_Iconst_mul_zeta_lt_eight {s : ℕ} (hs : 2 ≤ s) :
    Real.exp (1 + bconst (s : ℝ)) * Iconst (s : ℝ) * zetaReal (s : ℝ) < 8 := by
  have hs_gt1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hI_pos := Iconst_pos hs_gt1
  rcases (by omega : s = 2 ∨ s = 3 ∨ 4 ≤ s) with rfl | rfl | hs4
  · rw [Nat.cast_ofNat, bconst_two, add_zero, Iconst_two, zetaReal_two]
    calc Real.exp 1 * (Real.pi / 2) * (Real.pi ^ 2 / 6)
        = Real.exp 1 * Real.pi ^ 3 / 12 := by ring
      _ < 2.7183 * 31.01 / 12 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, pi_cube_lt]
      _ < 8 := by norm_num
  · rw [Nat.cast_ofNat, bconst_three, Iconst_three]
    have hb3_lt : Real.pi / (3 * √3) < 0.606 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d4, sqrt_three_gt]
    have hlog5 : (1.606 : ℝ) < Real.log 5 := by
      have hmer := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 5 : ℝ)) (by norm_num)
      have h54 : Real.log (5 / 4) = ∑' n : ℕ, (1 / 5 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by
        rw [hmer.tsum_eq, show (1 - 1 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
      have h54_gt : (0.22 : ℝ) < Real.log (5 / 4) := by
        rw [h54]
        have hle := hmer.summable.sum_le_tsum (Finset.range 3) fun _ _ ↦ by positivity
        simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hle; linarith
      have hlog5_eq : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
        rw [show (5 : ℝ) = (2 : ℝ) ^ 2 * (5 / 4 : ℝ) by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    have hexp_lt : Real.exp (1 + Real.pi / (3 * √3)) < 5 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hI3_lt : 2 * Real.pi / (3 * √3) < 1.212 := by rw [mul_div_assoc]; linarith
    have h1 := mul_lt_mul'' hexp_lt hI3_lt (Real.exp_pos _).le (by positivity)
    have h2 := mul_lt_mul'' h1 zetaReal_three_lt (by positivity) (zetaReal_pos (by norm_num)).le
    linarith
  · have hcot_log : bconst (s : ℝ) + Real.log (Iconst (s : ℝ)) < 1 := by
      have h := Real.mul_cot_add_log_div_sin_lt_one (by positivity : 0 < Real.pi / (s : ℝ))
        (div_lt_self Real.pi_pos hs_gt1)
      rw [bconst_def, Real.cot_eq_cos_div_sin, Iconst_def,
        show Real.pi / ((s : ℝ) * Real.sin (Real.pi / (s : ℝ))) =
          (Real.pi / (s : ℝ)) / Real.sin (Real.pi / (s : ℝ)) by ring]
      exact h
    have hexp_I : Real.exp (1 + bconst (s : ℝ)) * Iconst (s : ℝ) < Real.exp 2 := by
      rw [← Real.exp_log hI_pos, ← Real.exp_add]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hz_le : zetaReal (s : ℝ) ≤ Real.pi ^ 4 / 90 :=
      (zetaReal_antitone (by norm_num : (1 : ℝ) < 4) (by exact_mod_cast hs4)).trans_eq zetaReal_four
    have he2 : Real.exp 2 < 7.38906 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hpi4 : Real.pi ^ 4 / 90 < 1.08233 := by
      have hsq : Real.pi ^ 2 < 9.869607 := by nlinarith [Real.pi_lt_d6, Real.pi_pos]
      nlinarith [sq_nonneg Real.pi]
    calc Real.exp (1 + bconst (s : ℝ)) * Iconst (s : ℝ) * zetaReal (s : ℝ)
        < Real.exp 2 * zetaReal (s : ℝ) := mul_lt_mul_of_pos_right hexp_I (zetaReal_pos hs_gt1)
      _ ≤ Real.exp 2 * (Real.pi ^ 4 / 90) := mul_le_mul_of_nonneg_left hz_le (Real.exp_pos 2).le
      _ < 7.38906 * 1.08233 := mul_lt_mul'' he2 hpi4 (Real.exp_pos 2).le (by positivity)
      _ < 8 := by norm_num

/-- For $d \ge 2$ and $r \ge 1$, $\Lambda_{d,r,\infty} < 0$. -/
theorem LambdaConst_top_neg {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) : LambdaConst d r ⊤ < 0 := by
  have hdr : 1 < d * r := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_gt1 : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hI_pos := Iconst_pos hs_gt1
  have hz_pos := zetaReal_pos hs_gt1
  have h8 : (8 : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ d := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ d :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).le.trans (pow_le_pow_right₀ one_le_two hd)
    nlinarith
  have hlt_d := (exp_one_add_bconst_mul_Iconst_mul_zeta_lt_eight (s := d * r) hdr).trans_le h8
  have hlog := Real.log_lt_log (by positivity) hlt_d
  rw [Real.log_mul (by positivity) hz_pos.ne', Real.log_mul (Real.exp_pos _).ne' hI_pos.ne',
    Real.log_exp] at hlog
  have hrew := LambdaConst_div_r_eq_rewrite hdr ⊤
  rw [unitBallVol_top, Real.log_div (by positivity) (by positivity),
    Real.log_mul hI_pos.ne' hz_pos.ne'] at hrew
  have hdiv_neg : LambdaConst d r ⊤ / (r : ℝ) < 0 := by linarith
  by_contra h; push Not at h
  exact not_lt_of_ge (div_nonneg h hr_pos.le) hdiv_neg

/-- Volume characterization `\label{eq:Lambda-zero-volume}` of a zero of $\Lambda_{d,r,q}$. -/
theorem LambdaConst_eq_zero_iff_unitBallVol {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) :
    LambdaConst d r q = 0 ↔
      unitBallVol d q =
        Real.exp (1 + bconst ((d * r : ℕ) : ℝ)) * Iconst ((d * r : ℕ) : ℝ) *
          zetaReal ((d * r : ℕ) : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdr
  have hzero_iff : LambdaConst d r q = 0 ↔ LambdaConst d r q / (r : ℝ) = 0 :=
    ⟨fun h ↦ by simp [h], fun h ↦ (div_eq_zero_iff.mp h).resolve_right hr_pos.ne'⟩
  rw [hzero_iff, LambdaConst_div_r_eq_rewrite hdr q]
  set s : ℝ := ((d * r : ℕ) : ℝ)
  have hs_gt : 1 < s := by dsimp only [s]; exact_mod_cast hdr
  have hv_pos := unitBallVol_pos d q
  have hz_pos := zetaReal_pos hs_gt
  have hI_pos := Iconst_pos hs_gt
  have hrhs_pos : 0 < Real.exp (1 + bconst s) * Iconst s * zetaReal s / (d : ℝ) := by positivity
  rw [← (Real.log_injOn_pos).eq_iff hv_pos hrhs_pos,
    Real.log_div (by positivity) hd_pos.ne', Real.log_mul (by positivity) hz_pos.ne',
    Real.log_mul (Real.exp_pos _).ne' hI_pos.ne', Real.log_exp,
    Real.log_div (by positivity) (mul_pos hd_pos hv_pos).ne',
    Real.log_mul hI_pos.ne' hz_pos.ne', Real.log_mul hd_pos.ne' hv_pos.ne']
  constructor <;> intro h <;> linarith

/-- Proposition `\label{prop:Lambda-signs}`: for every $d \ge 2$ and $r \ge 1$, there is a unique
$q_\Lambda(d,r) \in (1, \infty)$ such that $\Lambda_{d,r,q_\Lambda(d,r)} = 0$. -/
theorem existsUnique_LambdaConst_eq_zero {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    ∃! q : ℝ≥0∞, q ∈ Set.Ioo (1 : ℝ≥0∞) ⊤ ∧ LambdaConst d r q = 0 := by
  have hdr : 1 < d * r := by nlinarith
  have hanti := strictAntiOn_LambdaConst hd hr
  have hpos1 := LambdaConst_one_pos hd hr
  have hneg_top := LambdaConst_top_neg hd hr
  have hcont_Icc : ContinuousOn (LambdaConst d r) (Set.Icc (1 : ℝ≥0∞) ⊤) :=
    (continuousOn_LambdaConst hdr).mono fun _ hx ↦ hx.1
  obtain ⟨q, hq_Icc, hq0⟩ :=
    intermediate_value_Icc' (le_top : (1 : ℝ≥0∞) ≤ ⊤) hcont_Icc ⟨hneg_top.le, hpos1.le⟩
  have hq_gt1 : 1 < q := lt_of_le_of_ne hq_Icc.1 fun h ↦ by linarith [h ▸ hq0]
  have hq_lt_top : q < ⊤ := lt_of_le_of_ne hq_Icc.2 fun h ↦ by linarith [h ▸ hq0]
  exact ⟨q, ⟨⟨hq_gt1, hq_lt_top⟩, hq0⟩, fun q' ⟨⟨hq'1, _⟩, hq'0⟩ ↦
    hanti.injOn hq'1.le hq_gt1.le (hq'0.trans hq0.symm)⟩

/-- Specialization of Proposition `\label{prop:Lambda-signs}` to $(d, r) = (2, 1)$: the unique
zero $q_\Lambda(2, 1)$ lies in $(2, \infty)$
and satisfies $v_{2, q_\Lambda(2, 1)} = e \pi^3 / 24$. -/
theorem existsUnique_LambdaConst_two_one_eq_zero :
    ∃! q : ℝ≥0∞, q ∈ Set.Ioo (2 : ℝ≥0∞) ⊤ ∧ LambdaConst 2 1 q = 0 ∧
      unitBallVol 2 q = Real.exp 1 * Real.pi ^ 3 / 24 := by
  have hanti := strictAntiOn_LambdaConst (d := 2) (r := 1) le_rfl le_rfl
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hcont_Icc : ContinuousOn (LambdaConst 2 1) (Set.Icc (2 : ℝ≥0∞) ⊤) :=
    (continuousOn_LambdaConst (by norm_num : 1 < 2 * 1)).mono fun _ hx ↦ h12.trans hx.1
  obtain ⟨q, hq_Icc, hq0⟩ := intermediate_value_Icc' (le_top : (2 : ℝ≥0∞) ≤ ⊤) hcont_Icc
    ⟨LambdaConst_two_one_top_neg.le, LambdaConst_two_one_two_pos.le⟩
  have hq_gt2 : 2 < q := lt_of_le_of_ne hq_Icc.1 fun h ↦ by
    linarith [h ▸ hq0, LambdaConst_two_one_two_pos]
  have hq_lt_top : q < ⊤ := lt_of_le_of_ne hq_Icc.2 fun h ↦ by
    linarith [h ▸ hq0, LambdaConst_two_one_top_neg]
  have hvol : unitBallVol 2 q = Real.exp 1 * Real.pi ^ 3 / 24 := by
    have hv := (LambdaConst_eq_zero_iff_unitBallVol (by norm_num : 1 < 2 * 1) q).mp hq0
    simp only [mul_one, Nat.cast_ofNat, bconst_two, add_zero, Iconst_two, zetaReal_two] at hv
    rw [hv]; ring
  exact ⟨q, ⟨⟨hq_gt2, hq_lt_top⟩, hq0, hvol⟩, fun q' ⟨⟨hq'2, _⟩, hq'0, _⟩ ↦
    hanti.injOn (h12.trans hq'2.le) (h12.trans hq_gt2.le) (hq'0.trans hq0.symm)⟩

/-- Remark `\label{eq:gap-constants-positive}`: $\widehat{\Upsilon}_r = \Upsilon_{1,r,q} +
(r - 1)\log 2$ for every $r \ge 2$ and $q \in [1, \infty]$. -/
theorem upsilonHat_eq_UpsilonConst_add_all_q {r : ℕ} (hr : 2 ≤ r) (q : ℝ≥0∞) :
    upsilonHat r = UpsilonConst 1 r q + ((r : ℝ) - 1) * Real.log 2 := by
  rw [UpsilonConst_one_dim r q]; exact upsilonHat_eq_UpsilonConst_add hr

/-- Remark `\label{eq:gap-constants-positive}`: $\widehat{\Lambda}_r = \Lambda_{1,r,q} +
r \log 2$ for every $r \ge 2$ and $q \in [1, \infty]$. -/
theorem lambdaHat_eq_LambdaConst_add_all_q {r : ℕ} (hr : 2 ≤ r) (q : ℝ≥0∞) :
    lambdaHat r = LambdaConst 1 r q + (r : ℝ) * Real.log 2 := by
  rw [LambdaConst_one_dim r q]; exact lambdaHat_eq_LambdaConst_add hr

/-- Positivity of both one-dimensional gap constants $\widehat{\Upsilon}_r > 0$ and
$\widehat{\Lambda}_r > 0$ for every $r \ge 2$. -/
theorem gap_constants_pos {r : ℕ} (hr : 2 ≤ r) : 0 < upsilonHat r ∧ 0 < lambdaHat r :=
  ⟨upsilonHat_pos hr, lambdaHat_pos hr⟩

end LambdaSigns

end Papers.arxiv_2609_25457
