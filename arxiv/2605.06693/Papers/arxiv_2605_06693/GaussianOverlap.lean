module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irshadullah Khan, Bilal Khan, "A
   Quadratic-Form Representation of the Scalar Casimir Trace from Codimension-Three Riesz
   Reduction", arXiv:2605.06693 (v1), https://arxiv.org/abs/2605.06693. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06693.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Flat Green-Energy Bounds, Scaling, and Log-Concavity of Gaussian Interval Overlaps

Formalization of the flat Green-energy estimates (Section 8.4, Appendix D) and the strict
log-concavity of Gaussian interval overlaps (Appendix C, `lem:gaussian-interval-log-concavity`) of
`arXiv:2605.06693v1` (*A Quadratic-Form Representation of the Scalar Casimir Trace from
Codimension-Three Riesz Reduction*):
- Nonnegativity, bounded-domain ball estimate, and $a^5$ scaling of `flatGreenEnergy` ($\Delta_D$),
  together with deterministic reference energy evaluations `refCellGreenEnergy`, `aspectRefEnergy`,
  `cubeRefEnergy`, and the inverse-distance Green-kernel normalization
  `refCellGreenEnergy_operator_norm`.
- Schwinger rescaling formula `gaussianIntervalOverlap_eq_integral` for $I_L(t)$, strict
  positivity `gaussianIntervalOverlap_pos`, and strict concavity
  `strictConcaveOn_log_gaussianIntervalOverlap` of $u \mapsto \log I_{e^u}(t)$ on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2605_06693.flatGreenEnergy_nonneg`,
  `setIntegral_inv_norm_sub_le_of_subset_ball`, `flatGreenEnergy_le_of_subset_ball`,
  `flatGreenEnergy_smul`, `refCellGreenEnergy_eq`, `aspectRefEnergy_eq`, `cubeRefEnergy_eq`,
  `refCellGreenEnergy_operator_norm`
- `Papers.arxiv_2605_06693.gaussianIntervalOverlap_eq_integral`,
  `gaussianIntervalOverlap_pos`, `strictConcaveOn_log_gaussianIntervalOverlap`

## Source correspondence

Corresponds to `brane_reisz_v18__1_.tex` (`arXiv:2605.06693v1`):
- Section 8.4:
  `flatGreenEnergy_le_of_subset_ball`, `flatGreenEnergy_smul`, `refCellGreenEnergy_eq`,
  `aspectRefEnergy_eq`, `cubeRefEnergy_eq` (reference-cell flat Green energies).
- Appendix C:
  `strictConcaveOn_log_gaussianIntervalOverlap` (Lemma C.1, strict log-concavity of Gaussian
  interval overlaps).
- Appendix D: `refCellGreenEnergy_operator_norm`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2605_06693

/-! ### 1. Finiteness, Ball Bound, and Scaling of Flat Green Energy -/

/-- Nonnegativity $\Delta_D \ge 0$ of the flat Green energy. -/
theorem flatGreenEnergy_nonneg (D : Set (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ flatGreenEnergy D := by
  rw [flatGreenEnergy_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity

private lemma integral_ball_inv_norm_sub_fin3
    (x : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in ball x R, ‖x - y‖⁻¹ = 2 * Real.pi * R ^ 2 := by
  have hcongr : (∫ y in ball x R, ‖x - y‖⁻¹) =
      ∫ y in ball x R, ‖x - y‖ ^ (-1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
    rw [Real.rpow_neg_one]
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < (-1 : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  rw [hcongr, TauCeti.integral_norm_sub_rpow_ball hs hR x,
    finrank_euclideanSpace_fin, Measure.real_def, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3), Nat.cast_ofNat]
  have hpow2 : R ^ ((3 : ℝ) + (-1 : ℝ)) = R ^ 2 := by
    rw [show (3 : ℝ) + (-1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow2]
  norm_num
  ring

/-- Inner ball-bound estimate: for any bounded measurable set
$D \subseteq \mathrm{closedBall}\, x_0\, (R / 2)$ ($R > 0$) and any $x \in D$,
$\int_{y \in D} \|x - y\|^{-1}\,dy \le 2\pi R^2$. -/
theorem setIntegral_inv_norm_sub_le_of_subset_ball
    {D : Set (EuclideanSpace ℝ (Fin 3))} {x₀ x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (_hD_meas : MeasurableSet D) (hR : 0 < R)
    (hsub : D ⊆ closedBall x₀ (R / 2)) (hx : x ∈ D) :
    IntegrableOn (fun y ↦ ‖x - y‖⁻¹) D ∧ ∫ y in D, ‖x - y‖⁻¹ ≤ 2 * Real.pi * R ^ 2 := by
  have hD_sub_closed : D ⊆ closedBall x R := by
    intro y hy
    have hdx : dist x x₀ ≤ R / 2 := mem_closedBall.mp (hsub hx)
    have hdy : dist y x₀ ≤ R / 2 := mem_closedBall.mp (hsub hy)
    have htri : dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
    rw [dist_comm x₀ x] at htri
    exact mem_closedBall.mpr (by linarith)
  have hD_sub_ball : D ⊆ ball x (R + 1) :=
    hD_sub_closed.trans (closedBall_subset_ball (by linarith))
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < (-1 : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hint_ball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖⁻¹)
      (ball x (R + 1)) := by
    have h0 := TauCeti.integrableOn_norm_sub_rpow_ball
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hs x (R := R + 1)
    refine h0.congr_fun (fun y _ ↦ ?_) measurableSet_ball
    simp [Real.rpow_neg_one]
  have hint_D : IntegrableOn (fun y ↦ ‖x - y‖⁻¹) D := hint_ball.mono_set hD_sub_ball
  refine ⟨hint_D, ?_⟩
  have htend : Tendsto (fun r : ℝ ↦ 2 * Real.pi * r ^ 2) (𝓝[>] R) (𝓝 (2 * Real.pi * R ^ 2)) :=
    ((continuous_const.mul (continuous_pow 2)).tendsto R).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun r hr ↦ ?_))
  have hr_pos : 0 < r := lt_trans hR hr
  have hD_sub_r : D ⊆ ball x r := hD_sub_closed.trans (closedBall_subset_ball hr)
  have hle_r : ∫ y in D, ‖x - y‖⁻¹ ≤ ∫ y in ball x r, ‖x - y‖⁻¹ := by
    have hint_r : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖⁻¹) (ball x r) := by
      have h0 := TauCeti.integrableOn_norm_sub_rpow_ball
        (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hs x (R := r)
      refine h0.congr_fun (fun y _ ↦ ?_) measurableSet_ball
      simp [Real.rpow_neg_one]
    exact setIntegral_mono_set hint_r (Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall fun _ hy ↦ hD_sub_r hy)
  linarith [hle_r, integral_ball_inv_norm_sub_fin3 x hr_pos.le]

/-- Finiteness and ball-bound estimate (`eq:reference-cell-delta`): if $D \subseteq
\mathrm{closedBall}\, x_0\, (R / 2)$ ($R > 0$) is measurable, then
$\Delta_D \le \mathrm{volume.real}\, D \cdot (2 \pi R^2)$. -/
theorem flatGreenEnergy_le_of_subset_ball
    {D : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hD_meas : MeasurableSet D) (hR : 0 < R) (hsub : D ⊆ closedBall x₀ (R / 2)) :
    flatGreenEnergy D ≤ volume.real D * (2 * Real.pi * R ^ 2) := by
  rw [flatGreenEnergy_def]
  have hvol : volume D < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  have hfin : volume.restrict D Set.univ < ⊤ := by simpa using hvol
  have : IsFiniteMeasure (volume.restrict D) := ⟨hfin⟩
  have hbound : ∀ x ∈ D, ∫ y in D, ‖x - y‖⁻¹ ≤ 2 * Real.pi * R ^ 2 := fun x hx ↦
    (setIntegral_inv_norm_sub_le_of_subset_ball hD_meas hR hsub hx).2
  calc
    ∫ x in D, ∫ y in D, ‖x - y‖⁻¹
        ≤ ∫ _x in D, (2 * Real.pi * R ^ 2) := by
      refine integral_mono_of_nonneg ?_ (integrableOn_const hvol.ne) ?_
      · exact Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity
      · exact ae_restrict_of_forall_mem hD_meas hbound
    _ = volume.real D * (2 * Real.pi * R ^ 2) := by
      rw [setIntegral_const, smul_eq_mul]

/-- Scaling of the flat Green energy (`eq:reference-delta-scaling`):
for $a > 0$, $\Delta_{a \cdot D} = a^5 \Delta_D$. -/
theorem flatGreenEnergy_smul (D : Set (EuclideanSpace ℝ (Fin 3))) {a : ℝ} (ha : 0 < a) :
    flatGreenEnergy (a • D) = a ^ 5 * flatGreenEnergy D := by
  rw [flatGreenEnergy_def, flatGreenEnergy_def]
  have houter := (volume : Measure (EuclideanSpace ℝ (Fin 3))).setIntegral_comp_smul_of_pos
    (fun x ↦ ∫ y in a • D, ‖x - y‖⁻¹) D ha
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  rw [hfin, smul_eq_mul] at houter
  have ha0 : a ≠ 0 := ha.ne'
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∫ y in a • D, ‖a • x - y‖⁻¹ = a ^ 2 * ∫ y in D, ‖x - y‖⁻¹ := by
    intro x
    have hi := (volume : Measure (EuclideanSpace ℝ (Fin 3))).setIntegral_comp_smul_of_pos
      (fun y ↦ ‖a • x - y‖⁻¹) D ha
    rw [hfin, smul_eq_mul] at hi
    have hcomp : (∫ y in D, ‖a • x - a • y‖⁻¹) = a⁻¹ * ∫ y in D, ‖x - y‖⁻¹ := by
      have hfn : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖a • x - a • y‖⁻¹) =
          fun y ↦ a⁻¹ * ‖x - y‖⁻¹ := by
        ext y
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le, mul_inv]
      rw [hfn, integral_const_mul]
    rw [hcomp] at hi
    calc
      ∫ y in a • D, ‖a • x - y‖⁻¹
          = a ^ 3 * ((a ^ 3)⁻¹ * ∫ y in a • D, ‖a • x - y‖⁻¹) := by field_simp
      _ = a ^ 3 * (a⁻¹ * ∫ y in D, ‖x - y‖⁻¹) := by rw [← hi]
      _ = a ^ 2 * ∫ y in D, ‖x - y‖⁻¹ := by field_simp
  simp_rw [hinner] at houter
  rw [integral_const_mul] at houter
  calc
    ∫ x in a • D, ∫ y in a • D, ‖x - y‖⁻¹
        = a ^ 3 * ((a ^ 3)⁻¹ * ∫ x in a • D, ∫ y in a • D, ‖x - y‖⁻¹) := by field_simp
    _ = a ^ 3 * (a ^ 2 * ∫ x in D, ∫ y in D, ‖x - y‖⁻¹) := by rw [← houter]
    _ = a ^ 5 * ∫ x in D, ∫ y in D, ‖x - y‖⁻¹ := by ring

/-- Bilinear reference-energy formula (`eq:reference-cell-energy`, `eq:reference-n2-cell-energy`):
if $a > 0$, the integral over $(a \cdot D) \times (a \cdot D)$ with source densities
$\pm Q / a^3$ and kernel $\gamma \|x - y\|^{-1}$ equals `refCellGreenEnergy D (γ * Q ^ 2) n a`. -/
theorem refCellGreenEnergy_eq (D : Set (EuclideanSpace ℝ (Fin 3))) (γ Q n : ℝ)
    {a : ℝ} (ha : 0 < a) :
    n ^ 2 * ∫ x in a • D, ∫ y in a • D,
        (Q / a ^ 3) * (γ * ‖x - y‖⁻¹) * (-(Q / a ^ 3)) =
      refCellGreenEnergy D (γ * Q ^ 2) n a := by
  have hpull : (∫ x in a • D, ∫ y in a • D,
      (Q / a ^ 3) * (γ * ‖x - y‖⁻¹) * (-(Q / a ^ 3))) =
      (-(γ * Q ^ 2) / a ^ 6) * flatGreenEnergy (a • D) := by
    have h1 : ∀ x : EuclideanSpace ℝ (Fin 3),
        (∫ y in a • D, (Q / a ^ 3) * (γ * ‖x - y‖⁻¹) * (-(Q / a ^ 3))) =
          (-(γ * Q ^ 2) / a ^ 6) * ∫ y in a • D, ‖x - y‖⁻¹ := by
      intro x
      have hfn : (fun y : EuclideanSpace ℝ (Fin 3) ↦
          (Q / a ^ 3) * (γ * ‖x - y‖⁻¹) * (-(Q / a ^ 3))) =
          fun y ↦ (-(γ * Q ^ 2) / a ^ 6) * ‖x - y‖⁻¹ := by
        ext y
        ring
      rw [hfn, integral_const_mul]
    simp_rw [h1, integral_const_mul, flatGreenEnergy_def]
  rw [hpull, flatGreenEnergy_smul D ha, refCellGreenEnergy_def]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp

/-- Evaluation of `aspectRefEnergy` (`eq:aspect-reference-energy`). -/
theorem aspectRefEnergy_eq (α Qcal n a : ℝ) :
    aspectRefEnergy α Qcal n a = -(n ^ 2 / a) * Qcal * aspectGreenEnergy α := by
  rw [aspectRefEnergy_def, refCellGreenEnergy_def, aspectGreenEnergy_def]

/-- Evaluation of `cubeRefEnergy` (`eq:n2-cube-energy`). -/
theorem cubeRefEnergy_eq (Qcal n a : ℝ) :
    cubeRefEnergy Qcal n a = -(n ^ 2 / a) * Qcal * cubeBoxIntegral := by
  rw [cubeRefEnergy_def, refCellGreenEnergy_def, cubeBoxIntegral_def]

/-- Operator-normalized bilinear Green interaction convention (`app:inverse-distance-normalization`)
with $\gamma = \lambda / (4\pi)$ and $\mathcal{Q} = \lambda Q^2 / (4\pi)$. -/
theorem refCellGreenEnergy_operator_norm (D : Set (EuclideanSpace ℝ (Fin 3)))
    (lam Q n : ℝ) {a : ℝ} (ha : 0 < a) :
    n ^ 2 * ∫ x in a • D, ∫ y in a • D,
        (Q / a ^ 3) * ((lam / (4 * Real.pi)) * ‖x - y‖⁻¹) * (-(Q / a ^ 3)) =
      refCellGreenEnergy D (lam * Q ^ 2 / (4 * Real.pi)) n a := by
  rw [show lam * Q ^ 2 / (4 * Real.pi) = (lam / (4 * Real.pi)) * Q ^ 2 by ring]
  exact refCellGreenEnergy_eq D (lam / (4 * Real.pi)) Q n ha

/-! ### 2. Appendix C: Strict Log-Concavity of Gaussian Interval Overlaps -/

/-- Triangle-kernel identity on $[0, L]^2$:
$\int_0^L \int_0^L g(|x - y|)\,dy\,dx = 2 \int_0^L (L - s) g(s)\,ds$. -/
theorem triangle_kernel_integral_Icc (L : ℝ) (hL : 0 ≤ L) (g : ℝ → ℝ)
    (hg : Continuous g) :
    (∫ x in Icc (0 : ℝ) L, ∫ y in Icc (0 : ℝ) L, g |x - y|) =
      2 * ∫ s in (0 : ℝ)..L, (L - s) * g s := by
  have hf_cont : Continuous (fun p : ℝ × ℝ ↦ g |p.1 - p.2|) :=
    hg.comp (continuous_abs.comp (continuous_fst.sub continuous_snd))
  have h1 : (∫ x in Icc (0 : ℝ) L, ∫ y in Icc (0 : ℝ) L, g |x - y|) =
      ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, g |x - y| := by
    simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  rw [h1]
  have hsplit : ∀ x ∈ Icc (0 : ℝ) L,
      (∫ y in (0 : ℝ)..L, g |x - y|) =
        (∫ s in (0 : ℝ)..x, g s) + ∫ s in (0 : ℝ)..(L - x), g s := by
    intro x hx
    have hslice : Continuous (fun y : ℝ ↦ g |x - y|) :=
      hf_cont.comp (continuous_const.prodMk continuous_id)
    have hsplit_x : (∫ y in (0 : ℝ)..L, g |x - y|) =
        (∫ y in (0 : ℝ)..x, g |x - y|) + ∫ y in x..L, g |x - y| :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hslice.intervalIntegrable 0 x)
        (hslice.intervalIntegrable x L)).symm
    rw [hsplit_x]
    have hL1 : ∫ y in (0 : ℝ)..x, g |x - y| = ∫ s in (0 : ℝ)..x, g s := by
      have hc : EqOn (fun y ↦ g |x - y|) (fun y ↦ g (x - y)) (uIcc 0 x) := by
        intro y hy
        rw [uIcc_of_le hx.1] at hy
        dsimp only
        rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
      rw [intervalIntegral.integral_congr hc,
        intervalIntegral.integral_comp_sub_left g x, sub_zero, sub_self]
    have hL2 : ∫ y in x..L, g |x - y| = ∫ s in (0 : ℝ)..(L - x), g s := by
      have hc : EqOn (fun y ↦ g |x - y|) (fun y ↦ g (y - x)) (uIcc x L) := by
        intro y hy
        rw [uIcc_of_le hx.2] at hy
        dsimp only
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      rw [intervalIntegral.integral_congr hc,
        intervalIntegral.integral_comp_sub_right g x, sub_self]
    rw [hL1, hL2]
  have hcongr_x : (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, g |x - y|) =
      ∫ x in (0 : ℝ)..L, ((∫ s in (0 : ℝ)..x, g s) + ∫ s in (0 : ℝ)..(L - x), g s) := by
    refine intervalIntegral.integral_congr fun x hx ↦ hsplit x ?_
    rwa [uIcc_of_le hL] at hx
  rw [hcongr_x]
  let G : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  have hG_cont : Continuous G := by
    refine intervalIntegral.continuous_primitive (a := 0) fun a b ↦ hg.intervalIntegrable a b
  have hint1 : IntervalIntegrable G volume 0 L := hG_cont.intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun x ↦ G (L - x)) volume 0 L :=
    (hG_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_add hint1 hint2]
  have hsymm : (∫ x in (0 : ℝ)..L, G (L - x)) = ∫ x in (0 : ℝ)..L, G x := by
    rw [intervalIntegral.integral_comp_sub_left G L, sub_zero, sub_self]
  rw [hsymm, ← two_mul]
  congr 1
  have hG_deriv : ∀ x, HasDerivAt G (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hderiv_fun : ∀ x, HasDerivAt (fun x ↦ (L - x) * G x)
      ((-1 : ℝ) * G x + (L - x) * g x) x := by
    intro x
    have hdL : HasDerivAt (fun x : ℝ ↦ L - x) (-1 : ℝ) x := by
      convert (hasDerivAt_const x L).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
    exact hdL.mul (hG_deriv x)
  have hftc : ∫ x in (0 : ℝ)..L, ((-1 : ℝ) * G x + (L - x) * g x) =
      (L - L) * G L - (L - 0) * G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_fun x)
      (((continuous_const.mul hG_cont).add
        ((continuous_const.sub continuous_id).mul hg)).intervalIntegrable 0 L)
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  rw [hG0, sub_self, zero_mul, mul_zero, sub_zero] at hftc
  have hadd := intervalIntegral.integral_add (hint1.const_mul (-1 : ℝ))
    ((((continuous_const (y := L)).sub continuous_id).mul hg).intervalIntegrable 0 L)
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq] at hadd
  rw [hftc, intervalIntegral.integral_const_mul] at hadd
  linarith

/-- Rescaled 1D representation of the Gaussian interval overlap
(`app:interval-overlap-log-concavity`): for $L > 0$ and $t > 0$,
$I_L(t) = t^{-1} \cdot 2 \int_0^{L\sqrt{t}} (L\sqrt{t} - s) e^{-s^2}\,ds$. -/
theorem gaussianIntervalOverlap_eq_integral {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    gaussianIntervalOverlap L t =
      t⁻¹ * (2 * ∫ s in (0 : ℝ)..(L * Real.sqrt t), (L * Real.sqrt t - s) * Real.exp (-s ^ 2)) := by
  rw [gaussianIntervalOverlap_def]
  have h1 : (∫ x in Icc (0 : ℝ) L, ∫ y in Icc (0 : ℝ) L, Real.exp (-t * (x - y) ^ 2)) =
      2 * ∫ u in (0 : ℝ)..L, (L - u) * Real.exp (-t * u ^ 2) := by
    have htri := triangle_kernel_integral_Icc L hL.le (fun u ↦ Real.exp (-t * u ^ 2))
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    have hcongr : (∫ x in Icc (0 : ℝ) L, ∫ y in Icc (0 : ℝ) L, Real.exp (-t * |x - y| ^ 2)) =
        ∫ x in Icc (0 : ℝ) L, ∫ y in Icc (0 : ℝ) L, Real.exp (-t * (x - y) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦
        setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      rw [sq_abs]
    rw [← hcongr, htri]
  rw [h1]
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hscale : (∫ s in (0 : ℝ)..(L * Real.sqrt t), (L * Real.sqrt t - s) * Real.exp (-s ^ 2)) =
      t * ∫ u in (0 : ℝ)..L, (L - u) * Real.exp (-t * u ^ 2) := by
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun s ↦ (L * Real.sqrt t - s) * Real.exp (-s ^ 2)) hsq.ne' (a := (0 : ℝ)) (b := L)
    rw [mul_zero, mul_comm (Real.sqrt t) L] at hsub
    have hcongr : (∫ u in (0 : ℝ)..L, (L * Real.sqrt t - Real.sqrt t * u) *
          Real.exp (-(Real.sqrt t * u) ^ 2)) =
        Real.sqrt t * ∫ u in (0 : ℝ)..L, (L - u) * Real.exp (-t * u ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hsq2 : (Real.sqrt t * u) ^ 2 = t * u ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ht.le]
      rw [neg_mul, hsq2]
      ring
    rw [hcongr] at hsub
    calc
      ∫ s in (0 : ℝ)..(L * Real.sqrt t), (L * Real.sqrt t - s) * Real.exp (-s ^ 2)
          = Real.sqrt t * ((Real.sqrt t)⁻¹ *
              ∫ s in (0 : ℝ)..(L * Real.sqrt t), (L * Real.sqrt t - s) * Real.exp (-s ^ 2)) := by
        field_simp
      _ = Real.sqrt t * (Real.sqrt t * ∫ u in (0 : ℝ)..L, (L - u) * Real.exp (-t * u ^ 2)) := by
        rw [hsub, smul_eq_mul]
      _ = (Real.sqrt t * Real.sqrt t) * ∫ u in (0 : ℝ)..L, (L - u) * Real.exp (-t * u ^ 2) := by
        ring
      _ = t * ∫ u in (0 : ℝ)..L, (L - u) * Real.exp (-t * u ^ 2) := by
        rw [Real.mul_self_sqrt ht.le]
  rw [hscale]
  have ht0 : t ≠ 0 := ht.ne'
  symm
  calc
    t⁻¹ * (2 * (t * ∫ u in (0 : ℝ)..L, (L - u) * Real.exp (-t * u ^ 2)))
        = (t⁻¹ * t) * (2 * ∫ u in (0 : ℝ)..L, (L - u) * Real.exp (-t * u ^ 2)) := by ring
    _ = 2 * ∫ u in (0 : ℝ)..L, (L - u) * Real.exp (-t * u ^ 2) := by
        rw [inv_mul_cancel₀ ht0, one_mul]

/-- Strict positivity $I_L(t) > 0$ for all $L > 0$ and $t > 0$. -/
theorem gaussianIntervalOverlap_pos {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    0 < gaussianIntervalOverlap L t := by
  rw [gaussianIntervalOverlap_eq_integral hL ht]
  have hr : 0 < L * Real.sqrt t := mul_pos hL (Real.sqrt_pos.mpr ht)
  have hint_pos : 0 < ∫ s in (0 : ℝ)..(L * Real.sqrt t),
      (L * Real.sqrt t - s) * Real.exp (-s ^ 2) := by
    refine intervalIntegral.integral_pos hr ?_ (fun s hs ↦ ?_) ?_
    · exact ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg))).continuousOn
    · exact mul_nonneg (sub_nonneg.mpr hs.2) (Real.exp_nonneg _)
    · refine ⟨0, ⟨le_rfl, hr.le⟩, ?_⟩
      simp [hr]
  positivity

private noncomputable def erfInt (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, Real.exp (-s ^ 2)

private noncomputable def gaussVal (r : ℝ) : ℝ :=
  Real.exp (-r ^ 2)

private noncomputable def overlapHalf (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, (r - s) * Real.exp (-s ^ 2)

private lemma overlapHalf_eq (r : ℝ) :
    overlapHalf r = r * erfInt r - (1 - gaussVal r) / 2 := by
  unfold overlapHalf erfInt gaussVal
  have hsplit : (fun s : ℝ ↦ (r - s) * Real.exp (-s ^ 2)) =
      fun s ↦ r * Real.exp (-s ^ 2) - s * Real.exp (-s ^ 2) := by
    ext s
    ring
  have h1 : IntervalIntegrable (fun s : ℝ ↦ r * Real.exp (-s ^ 2)) volume 0 r :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_pow 2).neg)).intervalIntegrable 0 r
  have h2 : IntervalIntegrable (fun s : ℝ ↦ s * Real.exp (-s ^ 2)) volume 0 r :=
    (continuous_id.mul (Real.continuous_exp.comp (continuous_pow 2).neg)).intervalIntegrable 0 r
  rw [hsplit, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have hderivB : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ -(Real.exp (-s ^ 2) / 2))
      (s * Real.exp (-s ^ 2)) s := by
    intro s
    have hd : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * s) s := by
      convert (hasDerivAt_pow 2 s).neg using 1
      ring
    have hde := (hd.exp.div_const 2).neg
    convert hde using 1
    ring
  have hB : ∫ s in (0 : ℝ)..r, s * Real.exp (-s ^ 2) = (1 - Real.exp (-r ^ 2)) / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderivB s) h2]
    norm_num
    ring
  rw [hB]

private lemma hasDerivAt_erfInt (r : ℝ) : HasDerivAt erfInt (gaussVal r) r := by
  unfold erfInt gaussVal
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2)) :=
    Real.continuous_exp.comp (continuous_pow 2).neg
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma hasDerivAt_gaussVal (r : ℝ) : HasDerivAt gaussVal (-2 * r * gaussVal r) r := by
  unfold gaussVal
  have hd : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * r) r := by
    convert (hasDerivAt_pow 2 r).neg using 1
    ring
  simpa [mul_comm, mul_assoc] using hd.exp

private lemma hasDerivAt_overlapHalf (r : ℝ) : HasDerivAt overlapHalf (erfInt r) r := by
  have heq : overlapHalf = fun r ↦ r * erfInt r - (1 - gaussVal r) / 2 := funext overlapHalf_eq
  rw [heq]
  have hprod : HasDerivAt (fun r ↦ r * erfInt r) (1 * erfInt r + r * gaussVal r) r :=
    (hasDerivAt_id r).mul (hasDerivAt_erfInt r)
  have hsub1 : HasDerivAt (fun r : ℝ ↦ 1 - gaussVal r) (-(-2 * r * gaussVal r)) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_gaussVal r) using 1
    ring
  convert hprod.sub (hsub1.div_const 2) using 1
  ring

private noncomputable def auxK (r : ℝ) : ℝ :=
  r * erfInt r * (2 * r ^ 2 - 1) + (1 - r ^ 2) * (1 - gaussVal r)

private noncomputable def auxH (r : ℝ) : ℝ :=
  (1 - gaussVal r) * (erfInt r + r * gaussVal r) - 2 * r ^ 2 * erfInt r * gaussVal r

private lemma auxK_pos {r : ℝ} (hr : 0 < r) : 0 < auxK r := by
  unfold auxK
  by_cases hrange : r ≤ 1 / Real.sqrt 2
  · have hr2 : r ^ 2 ≤ 1 / 2 := by
      have hsq := mul_self_le_mul_self hr.le hrange
      rw [← sq] at hsq
      have hdiv : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hcoeff_nonpos : 2 * r ^ 2 - 1 ≤ 0 := by linarith
    have hA_le : erfInt r ≤ r := by
      unfold erfInt
      calc
        ∫ s in (0 : ℝ)..r, Real.exp (-s ^ 2)
            ≤ ∫ _s in (0 : ℝ)..r, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hr.le
            ((Real.continuous_exp.comp (continuous_pow 2).neg).intervalIntegrable 0 r)
            (intervalIntegrable_const) fun s _ ↦ ?_
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
        _ = r := by simp
    have hterm1 : r ^ 2 * (2 * r ^ 2 - 1) ≤ r * erfInt r * (2 * r ^ 2 - 1) := by
      have hmul : r * erfInt r ≤ r ^ 2 := by
        calc
          r * erfInt r ≤ r * r := mul_le_mul_of_nonneg_left hA_le hr.le
          _ = r ^ 2 := by ring
      exact mul_le_mul_of_nonpos_right hmul hcoeff_nonpos
    have hone_sub : r ^ 2 - r ^ 4 / 2 ≤ 1 - gaussVal r := by
      unfold gaussVal
      set x := r ^ 2
      have hx : 0 ≤ x := sq_nonneg r
      have hexp : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
        let φ : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
        have hdiff : ∀ t : ℝ, HasDerivAt φ ((-1 + t) + Real.exp (-t)) t := by
          intro t
          have h0 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) t := by
            convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1 <;>
              first | rfl | norm_num
          have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t := by
            convert (hasDerivAt_pow 2 t).div_const 2 using 1
            ring
          have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-t)) t := by
            simpa using (hasDerivAt_neg t).exp
          convert (h0.add h2).sub hd2 using 1
          ring
        have hnonneg_d : ∀ t : ℝ, 0 ≤ (-1 + t) + Real.exp (-t) := by
          intro t
          have h1 := Real.add_one_le_exp (-t)
          linarith
        have hmono : Monotone φ := monotone_of_deriv_nonneg (fun t ↦ (hdiff t).differentiableAt)
          fun t ↦ by
            rw [(hdiff t).deriv]
            exact hnonneg_d t
        have h0 : φ 0 ≤ φ x := hmono hx
        dsimp only [φ] at h0
        norm_num at h0
        linarith
      have hx2 : x ^ 2 = r ^ 4 := by
        dsimp [x]
        ring
      linarith
    have hcoeff2 : 0 ≤ 1 - r ^ 2 := by linarith
    have hterm2 : (1 - r ^ 2) * (r ^ 2 - r ^ 4 / 2) ≤ (1 - r ^ 2) * (1 - gaussVal r) :=
      mul_le_mul_of_nonneg_left hone_sub hcoeff2
    have hpoly : r ^ 2 * (2 * r ^ 2 - 1) + (1 - r ^ 2) * (r ^ 2 - r ^ 4 / 2) =
        (1 / 2 : ℝ) * r ^ 4 * (1 + r ^ 2) := by
      ring
    have hpoly_pos : 0 < (1 / 2 : ℝ) * r ^ 4 * (1 + r ^ 2) := by positivity
    linarith
  · push Not at hrange
    have hr2 : 1 / 2 < r ^ 2 := by
      have hsq : (1 / Real.sqrt 2) ^ 2 < r ^ 2 := by
        gcongr
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
      exact hsq
    have hcoeff_nonneg : 0 ≤ 2 * r ^ 2 - 1 := by linarith
    have hB_eq : 1 - gaussVal r = ∫ s in (0 : ℝ)..r, 2 * s * Real.exp (-s ^ 2) := by
      unfold gaussVal
      have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s ^ 2))
          (2 * s * Real.exp (-s ^ 2)) s := by
        intro s
        have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * s) s := by
          convert (hasDerivAt_pow 2 s).neg using 1
          ring
        have h2 := (hasDerivAt_const s (1 : ℝ)).sub h1.exp
        convert h2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp (continuous_pow 2).neg)).intervalIntegrable 0 r)]
      norm_num
    have hineq_int : 1 - gaussVal r ≤ 2 * r * erfInt r := by
      rw [hB_eq]
      unfold erfInt
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hr.le
        (((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp (continuous_pow 2).neg)).intervalIntegrable 0 r)
        ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_pow 2).neg)).intervalIntegrable 0 r)
        fun s hs ↦ ?_
      have hmul : 2 * s ≤ 2 * r := by linarith [hs.2]
      exact mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
    have hterm1 : (1 - gaussVal r) / 2 * (2 * r ^ 2 - 1) ≤ r * erfInt r * (2 * r ^ 2 - 1) := by
      have hhalf : (1 - gaussVal r) / 2 ≤ r * erfInt r := by linarith
      exact mul_le_mul_of_nonneg_right hhalf hcoeff_nonneg
    have hsum_eq : (1 - gaussVal r) / 2 * (2 * r ^ 2 - 1) + (1 - r ^ 2) * (1 - gaussVal r) =
        (1 - gaussVal r) / 2 := by
      ring
    have hgauss_lt : gaussVal r < 1 := by
      unfold gaussVal
      exact Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hr])
    linarith

private lemma auxH_pos {r : ℝ} (hr : 0 < r) : 0 < auxH r := by
  have hderiv : ∀ t : ℝ, HasDerivAt auxH (2 * gaussVal t * auxK t) t := by
    intro t
    have heq : auxH = fun t ↦ (1 - gaussVal t) * (erfInt t + t * gaussVal t) -
        2 * t ^ 2 * erfInt t * gaussVal t := rfl
    rw [heq]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - gaussVal t) (2 * t * gaussVal t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_gaussVal t) using 1
      ring
    have hd2 : HasDerivAt (fun t ↦ erfInt t + t * gaussVal t)
        (gaussVal t + (1 * gaussVal t + t * (-2 * t * gaussVal t))) t :=
      (hasDerivAt_erfInt t).add ((hasDerivAt_id t).mul (hasDerivAt_gaussVal t))
    have hd3 : HasDerivAt (fun t ↦ 2 * t ^ 2 * erfInt t * gaussVal t)
        ((2 * (2 * t) * erfInt t + 2 * t ^ 2 * gaussVal t) * gaussVal t +
          (2 * t ^ 2 * erfInt t) * (-2 * t * gaussVal t)) t := by
      have ha : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (2 * (2 * t)) t := by
        simpa [two_mul] using (hasDerivAt_pow 2 t).const_mul 2
      have hb := ha.mul (hasDerivAt_erfInt t)
      exact hb.mul (hasDerivAt_gaussVal t)
    convert (hd1.mul hd2).sub hd3 using 1
    unfold auxK
    ring
  have hH0 : auxH 0 = 0 := by
    unfold auxH erfInt gaussVal
    simp
  have hcont : Continuous auxH := by
    unfold auxH erfInt gaussVal
    have hE_cont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) :=
      Real.continuous_exp.comp (continuous_pow 2).neg
    have hA_cont : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2)) :=
      intervalIntegral.continuous_primitive (a := 0) fun a b ↦ hE_cont.intervalIntegrable a b
    fun_prop
  have hmvt : ∃ c ∈ Ioo (0 : ℝ) r, 2 * gaussVal c * auxK c = (auxH r - auxH 0) / (r - 0) :=
    exists_hasDerivAt_eq_slope auxH (fun t ↦ 2 * gaussVal t * auxK t) hr hcont.continuousOn
      fun t _ ↦ hderiv t
  rcases hmvt with ⟨c, hc, hslope⟩
  have hpos_deriv : 0 < 2 * gaussVal c * auxK c := by
    have hE_pos : 0 < gaussVal c := Real.exp_pos _
    have hK_pos : 0 < auxK c := auxK_pos hc.1
    positivity
  rw [hH0, sub_zero, sub_zero] at hslope
  have hdiv : 0 < auxH r / r := hslope ▸ hpos_deriv
  exact (div_pos_iff_of_pos_right hr).mp hdiv

private lemma overlapHalf_pos {r : ℝ} (hr : 0 < r) : 0 < overlapHalf r := by
  unfold overlapHalf
  refine intervalIntegral.integral_pos hr ?_ (fun s hs ↦ ?_) ?_
  · exact ((continuous_const.sub continuous_id).mul
      (Real.continuous_exp.comp (continuous_pow 2).neg)).continuousOn
  · exact mul_nonneg (sub_nonneg.mpr hs.2) (Real.exp_nonneg _)
  · refine ⟨0, ⟨le_rfl, hr.le⟩, ?_⟩
    simp [hr]

/-- Strict log-concavity of Gaussian interval overlaps (`lem:gaussian-interval-log-concavity`):
for every $t > 0$, $u \mapsto \log I_{e^u}(t)$ is strictly concave on $\mathbb{R}$. -/
theorem strictConcaveOn_log_gaussianIntervalOverlap {t : ℝ} (ht : 0 < t) :
    StrictConcaveOn ℝ univ (fun u ↦ Real.log (gaussianIntervalOverlap (Real.exp u) t)) := by
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  let f : ℝ → ℝ := fun w ↦ Real.log (overlapHalf (Real.exp w))
  have hf_deriv : ∀ w : ℝ, HasDerivAt f
      (Real.exp w * erfInt (Real.exp w) / overlapHalf (Real.exp w)) w := by
    intro w
    have hpos : 0 < overlapHalf (Real.exp w) := overlapHalf_pos (Real.exp_pos w)
    have hcomp : HasDerivAt (fun w ↦ overlapHalf (Real.exp w))
        (erfInt (Real.exp w) * Real.exp w) w :=
      (hasDerivAt_overlapHalf (Real.exp w)).comp w (Real.hasDerivAt_exp w)
    have hlog := hcomp.log hpos.ne'
    simpa [f, mul_comm, div_eq_mul_inv] using hlog
  have hf_deriv2_neg : ∀ w : ℝ, deriv (deriv f) w < 0 := by
    intro w
    have hderiv_eq : deriv f = fun u ↦
        Real.exp u * erfInt (Real.exp u) / overlapHalf (Real.exp u) := by
      ext u
      exact (hf_deriv u).deriv
    rw [hderiv_eq]
    set r := Real.exp w
    have hr : 0 < r := Real.exp_pos w
    have hj : 0 < overlapHalf r := overlapHalf_pos hr
    have hnum_deriv : HasDerivAt (fun u ↦ Real.exp u * erfInt (Real.exp u))
        (Real.exp w * erfInt (Real.exp w) +
          Real.exp w * (gaussVal (Real.exp w) * Real.exp w)) w := by
      have hA_comp : HasDerivAt (fun u ↦ erfInt (Real.exp u))
          (gaussVal (Real.exp w) * Real.exp w) w :=
        (hasDerivAt_erfInt (Real.exp w)).comp w (Real.hasDerivAt_exp w)
      exact (Real.hasDerivAt_exp w).mul hA_comp
    have hden_deriv : HasDerivAt (fun u ↦ overlapHalf (Real.exp u))
        (erfInt (Real.exp w) * Real.exp w) w :=
      (hasDerivAt_overlapHalf (Real.exp w)).comp w (Real.hasDerivAt_exp w)
    have hquot : HasDerivAt (fun u ↦ Real.exp u * erfInt (Real.exp u) / overlapHalf (Real.exp u))
        (((Real.exp w * erfInt (Real.exp w) + Real.exp w * (gaussVal (Real.exp w) * Real.exp w)) *
            overlapHalf (Real.exp w) -
          (Real.exp w * erfInt (Real.exp w)) * (erfInt (Real.exp w) * Real.exp w)) /
          overlapHalf (Real.exp w) ^ 2) w :=
      hnum_deriv.div hden_deriv hj.ne'
    rw [hquot.deriv]
    have hnum_lt : (r * erfInt r + r * (gaussVal r * r)) * overlapHalf r -
        (r * erfInt r) * (erfInt r * r) < 0 := by
      have hH := auxH_pos hr
      have hj_eq : overlapHalf r = r * erfInt r - (1 - gaussVal r) / 2 := overlapHalf_eq r
      rw [hj_eq]
      have hid : (r * erfInt r + r * (gaussVal r * r)) * (r * erfInt r - (1 - gaussVal r) / 2) -
          (r * erfInt r) * (erfInt r * r) = -((r / 2) * auxH r) := by
        unfold auxH
        ring
      rw [hid]
      nlinarith
    have hsq_pos : 0 < overlapHalf r ^ 2 := sq_pos_of_pos hj
    exact div_neg_of_neg_of_pos hnum_lt hsq_pos
  have hf_cont : Continuous f := by
    have hdiff : Differentiable ℝ f := fun w ↦ (hf_deriv w).differentiableAt
    exact hdiff.continuous
  have hf_concave : StrictConcaveOn ℝ univ f :=
    strictConcaveOn_univ_of_deriv2_neg hf_cont fun w ↦ by
      simpa [Function.iterate_succ, Function.iterate_zero] using hf_deriv2_neg w
  have heq : (fun u : ℝ ↦ Real.log (gaussianIntervalOverlap (Real.exp u) t)) =
      fun u ↦ Real.log (2 * t⁻¹) + f (u + Real.log (Real.sqrt t)) := by
    ext u
    have hI := gaussianIntervalOverlap_eq_integral (Real.exp_pos u) ht
    have harg : Real.exp u * Real.sqrt t = Real.exp (u + Real.log (Real.sqrt t)) := by
      rw [Real.exp_add, Real.exp_log hsq]
    rw [hI, harg]
    have hj_pos : 0 < overlapHalf (Real.exp (u + Real.log (Real.sqrt t))) :=
      overlapHalf_pos (Real.exp_pos _)
    have hfold : t⁻¹ * (2 * ∫ s in (0 : ℝ)..(Real.exp (u + Real.log (Real.sqrt t))),
          (Real.exp (u + Real.log (Real.sqrt t)) - s) * Real.exp (-s ^ 2)) =
        (2 * t⁻¹) * overlapHalf (Real.exp (u + Real.log (Real.sqrt t))) := by
      unfold overlapHalf
      ring
    rw [hfold, Real.log_mul (by positivity) hj_pos.ne']
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hxy' : x + Real.log (Real.sqrt t) ≠ y + Real.log (Real.sqrt t) := by
    intro h
    apply hxy
    linarith
  have hconc := hf_concave.2 (mem_univ (x + Real.log (Real.sqrt t)))
    (mem_univ (y + Real.log (Real.sqrt t))) hxy' ha hb hab
  have hlin : (a * x + b * y) + Real.log (Real.sqrt t) =
      a * (x + Real.log (Real.sqrt t)) + b * (y + Real.log (Real.sqrt t)) := by
    calc
      (a * x + b * y) + Real.log (Real.sqrt t)
          = (a * x + b * y) + (a + b) * Real.log (Real.sqrt t) := by rw [hab, one_mul]
      _ = a * (x + Real.log (Real.sqrt t)) + b * (y + Real.log (Real.sqrt t)) := by ring
  simp only [smul_eq_mul] at hconc ⊢
  rw [hlin]
  have hconst : a * Real.log (2 * t⁻¹) + b * Real.log (2 * t⁻¹) = Real.log (2 * t⁻¹) := by
    calc
      a * Real.log (2 * t⁻¹) + b * Real.log (2 * t⁻¹)
          = (a + b) * Real.log (2 * t⁻¹) := by ring
      _ = Real.log (2 * t⁻¹) := by rw [hab, one_mul]
  linarith

end Papers.arxiv_2605_06693
