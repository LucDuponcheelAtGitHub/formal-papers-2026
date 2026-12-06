module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.Defs
public import PaperLib.NumericalAnalysis.ScatteredData.LocalReproduction

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Radial Kernel Shell Estimates, Translation Bounds, and Rearrangement Inequalities

This module establishes the analytical integral estimates for radial micromodulus kernels and
Euclidean domain geometry required for spatial discretization convergence and continuous-solution
regularity in the non-linear bond-based peridynamic model from Lukas Pflug, Michael Stingl, and Max
Zetzmann, *On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based
Peridynamic Model with a Bond-Breakage Criterion* (`arXiv:2610.13355`), verified under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2610_13355.abs_kernel_sub_le_shell`,
  `Papers.arxiv_2610_13355.integrableOn_shell_kernel_sub`,
  `Papers.arxiv_2610_13355.setIntegral_shell_kernel_sub_le`,
  `Papers.arxiv_2610_13355.integrableOn_ball_center_kernel`,
  `Papers.arxiv_2610_13355.setIntegral_ball_center_kernel_le`: radial shell difference bounds and
  translated ball integral estimates for monotone integrable micromodulus kernels.
- `Papers.arxiv_2610_13355.kernelLipDimConst`,
  `Papers.arxiv_2610_13355.integrable_abs_kernel_sub_translate`,
  `Papers.arxiv_2610_13355.integral_abs_kernel_sub_translate_le`,
  `Papers.arxiv_2610_13355.setIntegral_abs_kernel_sub_translate_le`: global and domain-restricted
  $L^1$ translation-difference bounds controlled by $\|x - \hat{x}\|_2$.
- `Papers.arxiv_2610_13355.omega_le_of_isMonotoneKernel`,
  `Papers.arxiv_2610_13355.integrable_semiTranslated_kernel`,
  `Papers.arxiv_2610_13355.setIntegral_semiTranslated_kernel_nonneg`,
  `Papers.arxiv_2610_13355.setIntegral_semiTranslated_kernel_le`,
  `Papers.arxiv_2610_13355.integral_semiTranslated_kernel_le`: pointwise radial kernel bound and
  uniform bound of semi-translated singular kernel integrals via layer-cake rearrangement.
- `Papers.arxiv_2610_13355.integrableOn_ball_inv_norm`,
  `Papers.arxiv_2610_13355.volume_real_ball_add_sub_ball_sub_le`,
  `Papers.arxiv_2610_13355.volume_real_ball_diff_ball_le`,
  `Papers.arxiv_2610_13355.exists_volume_inter_ball_ge_of_hasInteriorConeCondition`: inverse-norm
  ball integrability in dimension $d \ge 2$, $O(s)$ spherical shell volume bounds, and uniform
  horizon-ball intersection volume lower bounds under the interior cone condition.

## Source correspondence

- Kernel shell and ball bounds (`\label{lemm:shellbounds}`): Section 3 (`cnt/semidiscr.tex`).
- Semi-translated singular kernel bound (`\label{lemm:unifbndintegcont}`) and translated $L^1$
  kernel difference bound (`\label{eqn:BndKernelLS}`): Section 5 (`cnt/propcontsol.tex`).
- Inverse-norm ball integrability, spherical shell volume bounds, and interior-cone intersection
  volume lower bounds: Section 4 (`cnt/fulldiscr.tex`) and Appendix A (`cnt/append_proofSect3.tex`).
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### Algebraic and translation helpers -/

private lemma pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ {k : ℕ}, 1 ≤ k → b ^ k - a ^ k ≤ (k : ℝ) * (b - a) * b ^ (k - 1)
  | 0, hk => absurd hk (Nat.not_succ_le_zero 0)
  | 1, _ => by simp
  | n + 2, _ => by
    have hb : 0 ≤ b := ha.trans hab
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have ih := pow_sub_pow_le ha hab (Nat.le_add_left 1 n)
    have h1 : b * (b ^ (n + 1) - a ^ (n + 1)) ≤ (n + 1 : ℝ) * (b - a) * b ^ (n + 1) := by
      calc b * (b ^ (n + 1) - a ^ (n + 1))
          ≤ b * (((n + 1 : ℕ) : ℝ) * (b - a) * b ^ n) := mul_le_mul_of_nonneg_left ih hb
        _ = (n + 1 : ℝ) * (b - a) * (b ^ n * b) := by push_cast; ring
        _ = (n + 1 : ℝ) * (b - a) * b ^ (n + 1) := by rw [← pow_succ]
    have h2 : (b - a) * a ^ (n + 1) ≤ (b - a) * b ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (n + 1)) hba
    calc b ^ (n + 2) - a ^ (n + 2)
        = b * (b ^ (n + 1) - a ^ (n + 1)) + (b - a) * a ^ (n + 1) := by ring
      _ ≤ (n + 1 : ℝ) * (b - a) * b ^ (n + 1) + (b - a) * b ^ (n + 1) := add_le_add h1 h2
      _ = ((n + 2 : ℕ) : ℝ) * (b - a) * b ^ (n + 1) := by push_cast; ring

private lemma nat_succ_mul_two_div_three_pow_le :
    ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ m ≤ 3
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
    have hstep : ((n + 3 : ℕ) : ℝ) * (2 / 3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    calc ((n + 2 + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (n + 2)
        = (((n + 3 : ℕ) : ℝ) * (2 / 3 : ℝ)) * (2 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ ((n + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ 3 := nat_succ_mul_two_div_three_pow_le (n + 1)

private lemma shell_dim_const_le {d : ℕ} (hd : 2 ≤ d) :
    2 * ((d - 1 : ℕ) : ℝ) * (4 / 3 : ℝ) ^ (d - 2) ≤ 3 * (2 : ℝ) ^ (d - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := Nat.exists_eq_add_of_le' hd
  have hpow : 2 * (4 / 3 : ℝ) ^ m = (2 / 3 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) := by
    rw [show (4 / 3 : ℝ) = (2 / 3 : ℝ) * 2 by norm_num, mul_pow, pow_succ]; ring
  calc 2 * ((m + 2 - 1 : ℕ) : ℝ) * (4 / 3 : ℝ) ^ (m + 2 - 2)
      = ((m + 1 : ℕ) : ℝ) * (2 * (4 / 3 : ℝ) ^ m) := by simp; ring
    _ = (((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ m) * (2 : ℝ) ^ (m + 1) := by rw [hpow]; ring
    _ ≤ 3 * (2 : ℝ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (nat_succ_mul_two_div_three_pow_le m) (by positivity)

private lemma nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [NeZero.pos d])

private lemma integrableOn_preimage_sub_right {G : Type*} [NormedAddCommGroup G]
    [MeasureSpace G] [BorelSpace G] [(volume : Measure G).IsAddHaarMeasure]
    {f : G → ℝ} {S : Set G} (hS : MeasurableSet S) (hf : IntegrableOn f S) (x : G) :
    IntegrableOn (fun x' ↦ f (x' - x)) ((fun x' ↦ x' - x) ⁻¹' S) := by
  rw [← integrable_indicator_iff (hS.preimage (measurable_sub_const x))]
  have hind : ((fun x' ↦ x' - x) ⁻¹' S).indicator (fun x' ↦ f (x' - x)) =
      fun x' ↦ (S.indicator f) (x' - x) := by
    ext x'; by_cases hx' : x' - x ∈ S <;> simp [hx']
  rw [hind]
  exact ((integrable_indicator_iff hS).mpr hf).comp_sub_right x

private lemma setIntegral_preimage_sub_right {G : Type*} [NormedAddCommGroup G]
    [MeasureSpace G] [BorelSpace G] [(volume : Measure G).IsAddHaarMeasure]
    (f : G → ℝ) {S : Set G} (hS : MeasurableSet S) (x : G) :
    (∫ x' in (fun x' ↦ x' - x) ⁻¹' S, f (x' - x)) = ∫ ζ in S, f ζ := by
  rw [← integral_indicator (hS.preimage (measurable_sub_const x)), ← integral_indicator hS]
  have hind : ((fun x' ↦ x' - x) ⁻¹' S).indicator (fun x' ↦ f (x' - x)) =
      fun x' ↦ (S.indicator f) (x' - x) := by
    ext x'; by_cases hx' : x' - x ∈ S <;> simp [hx']
  rw [hind, integral_sub_right_eq_self]

/-! ### Kernel shell bounds and translated ball estimates -/

/-- Pointwise radial shell bound: if $\omega$ is non-increasing on $(0, \infty)$, $s > 0$,
$r \ge 2s$, and $|l - r| \le s$, then
$|\omega(l) - \omega(r)| \le \omega(r - s) - \omega(r + s)$. -/
theorem abs_kernel_sub_le_shell {ω : ℝ → ℝ} (hanti : AntitoneOn ω (Set.Ioi 0))
    {s r l : ℝ} (hs : 0 < s) (hr : 2 * s ≤ r) (hlr : |l - r| ≤ s) :
    |ω l - ω r| ≤ ω (r - s) - ω (r + s) := by
  obtain ⟨hl1, hl2⟩ := abs_sub_le_iff.mp hlr
  have h_rs : r - s ∈ Set.Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
  have h_l : l ∈ Set.Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
  have h_r : r ∈ Set.Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
  have h_rps : r + s ∈ Set.Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
  have h1 : ω l ≤ ω (r - s) := hanti h_rs h_l (by linarith)
  have h2 : ω (r + s) ≤ ω l := hanti h_l h_rps (by linarith)
  have h3 : ω r ≤ ω (r - s) := hanti h_rs h_r (by linarith)
  have h4 : ω (r + s) ≤ ω r := hanti h_r h_rps (by linarith)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Pointwise radial shell bound specialized to a monotone integrable kernel. -/
theorem IsMonotoneKernel.abs_sub_le_shell {d : ℕ} {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {s r l : ℝ} (hs : 0 < s) (hr : 2 * s ≤ r)
    (hlr : |l - r| ≤ s) :
    |ω l - ω r| ≤ ω (r - s) - ω (r + s) :=
  abs_kernel_sub_le_shell hω.antitoneOn hs hr hlr

/-- Any integrable radial kernel $\omega(\|\cdot - x\|_2)$ is integrable on every ball $B_r(x)$. -/
theorem integrableOn_ball_center_kernel {d : ℕ} {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IntegrableOn (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω ‖x' - x‖) (Metric.ball x r) := by
  have hpre : (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) ⁻¹' Metric.ball 0 r =
      Metric.ball x r := by ext x'; simp [Metric.mem_ball, dist_eq_norm]
  rw [← hpre]
  exact integrableOn_preimage_sub_right measurableSet_ball (integrableOn_ball_kernel hω r) x

/-- Translated ball integral bound $\int_{B_r(x)} \omega(\|x' - x\|_2)\,\mathrm{d}x' \le
r \mathcal{L}$ for $r > 0$ in positive spatial dimension $d \ge 1$. -/
theorem setIntegral_ball_center_kernel_le {d : ℕ} [NeZero d] {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (∫ x' in Metric.ball x r, ω ‖x' - x‖) ≤ r * kernelConstL d ω := by
  have hpre : (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) ⁻¹' Metric.ball 0 r =
      Metric.ball x r := by ext x'; simp [Metric.mem_ball, dist_eq_norm]
  rw [← hpre, setIntegral_preimage_sub_right (fun ζ ↦ ω ‖ζ‖) measurableSet_ball x]
  exact setIntegral_ball_kernel_le hω hr

private lemma radial_integrableOn_and_kernelConstL_eq {d : ℕ} (hd : 2 ≤ d) {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) :
    IntegrableOn (fun t : ℝ ↦ t ^ (d - 2) * ω t) (Set.Ioi 0) ∧
      kernelConstL d ω =
        (d : ℝ) * Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (d - 2) * ω t := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ), t ^ (d - 1) • (ω t / t) = t ^ (d - 2) * ω t := by
    intro t ht
    have hd1 : d - 1 = (d - 2) + 1 := by omega
    rw [smul_eq_mul, hd1, pow_succ, mul_assoc, mul_div_cancel₀ _ (mem_Ioi.mp ht).ne']
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (d - 1) • (ω t / t)) (Set.Ioi 0) := by
    have h := (integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun t ↦ ω t / t)).mp hω.integrable
    rwa [hfin] at h
  refine ⟨hint1.congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [kernelConstL_def, integral_fun_norm_addHaar (μ := volume) (fun t ↦ ω t / t), hfin,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi hcongr

private lemma integrableOn_Ico_mul_omega {ω f : ℝ → ℝ} (hω_meas : Measurable ω)
    (hω_nn : ∀ r > 0, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ioi 0))
    (hf : Continuous f) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t ↦ f t * ω t) (Set.Ico a b) := by
  rcases le_or_gt b a with hba | hab
  · simp [Set.Ico_eq_empty (not_lt.mpr hba)]
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hf.continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg (f a)).trans (hC a (left_mem_Icc.mpr hab.le))
    refine (integrableOn_const (C := C * |ω a|) measure_Ico_lt_top.ne).mono'
      (hf.measurable.mul hω_meas).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    have hωt_nn : 0 ≤ ω t := hω_nn t ht_pos
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hωt_nn]
    exact mul_le_mul (hC t ⟨ht.1, ht.2.le⟩)
      ((hω_anti ha ht_pos ht.1).trans (le_abs_self _)) hωt_nn hC0

private lemma setIntegral_Ico_shell_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {s R : ℝ} (hs : 0 < s) (hR : 4 * s ≤ R)
    (hrad_int : IntegrableOn (fun t : ℝ ↦ t ^ (d - 2) * ω t) (Set.Ioi 0)) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * (ω (r - s) - ω (r + s))) (Set.Ico (2 * s) R) ∧
      (∫ r in Set.Ico (2 * s) R, r ^ (d - 1) * (ω (r - s) - ω (r + s))) ≤
        3 * (2 : ℝ) ^ (d - 1) * s * ∫ t in Set.Ioi (0 : ℝ), t ^ (d - 2) * ω t := by
  set h : ℝ → ℝ := fun r ↦ r ^ (d - 1) * (ω (r - s) - ω (r + s))
  have hpre_sub : (fun r : ℝ ↦ r - s) ⁻¹' Set.Ico s (R - s) = Set.Ico (2 * s) R := by
    ext r; simp only [mem_preimage, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;>
      constructor <;> linarith
  have hpre_add : (fun r : ℝ ↦ r - (-s)) ⁻¹' Set.Ico (3 * s) (R + s) = Set.Ico (2 * s) R := by
    ext r; simp only [sub_neg_eq_add, mem_preimage, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;>
      constructor <;> linarith
  have hint_s1 : IntegrableOn (fun t : ℝ ↦ (t + s) ^ (d - 1) * ω t) (Set.Ico s (R - s)) :=
    integrableOn_Ico_mul_omega hω.measurable hω.nonneg hω.antitoneOn
      ((continuous_id.add continuous_const).pow _) hs
  have hint_s2 : IntegrableOn (fun t : ℝ ↦ (t - s) ^ (d - 1) * ω t) (Set.Ico (3 * s) (R + s)) :=
    integrableOn_Ico_mul_omega hω.measurable hω.nonneg hω.antitoneOn
      ((continuous_id.sub continuous_const).pow _) (by positivity)
  have hint1 : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * ω (r - s)) (Set.Ico (2 * s) R) := by
    rw [← hpre_sub]
    simpa [sub_add_cancel] using integrableOn_preimage_sub_right measurableSet_Ico hint_s1 s
  have hint2 : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * ω (r + s)) (Set.Ico (2 * s) R) := by
    rw [← hpre_add]
    simpa [sub_neg_eq_add] using integrableOn_preimage_sub_right measurableSet_Ico hint_s2 (-s)
  refine ⟨(hint1.sub hint2).congr_fun
    (fun r _ ↦ by simp only [Pi.sub_apply, h]; ring) measurableSet_Ico, ?_⟩
  have heq1 : (∫ r in Set.Ico (2 * s) R, r ^ (d - 1) * ω (r - s)) =
      ∫ t in Set.Ico s (R - s), (t + s) ^ (d - 1) * ω t := by
    rw [← hpre_sub, ← setIntegral_preimage_sub_right (fun t : ℝ ↦ (t + s) ^ (d - 1) * ω t)
      (S := Set.Ico s (R - s)) measurableSet_Ico s]
    exact setIntegral_congr_fun (measurableSet_Ico.preimage (measurable_sub_const s))
      fun r _ ↦ by simp [sub_add_cancel]
  have heq2 : (∫ r in Set.Ico (2 * s) R, r ^ (d - 1) * ω (r + s)) =
      ∫ t in Set.Ico (3 * s) (R + s), (t - s) ^ (d - 1) * ω t := by
    rw [← hpre_add, ← setIntegral_preimage_sub_right (fun t : ℝ ↦ (t - s) ^ (d - 1) * ω t)
      (S := Set.Ico (3 * s) (R + s)) measurableSet_Ico (-s)]
    exact setIntegral_congr_fun (measurableSet_Ico.preimage (measurable_sub_const (-s)))
      fun r _ ↦ by simp [sub_neg_eq_add]
  have hsp1 : Set.Ico s (R - s) = Set.Ico s (3 * s) ∪ Set.Ico (3 * s) (R - s) :=
    (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have hsp2 : Set.Ico (3 * s) (R + s) = Set.Ico (3 * s) (R - s) ∪ Set.Ico (R - s) (R + s) :=
    (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have hdecomp : (∫ r in Set.Ico (2 * s) R, h r) ≤
      (∫ t in Set.Ico s (3 * s), (t + s) ^ (d - 1) * ω t) +
        (∫ t in Set.Ico (3 * s) (R - s), ((t + s) ^ (d - 1) - (t - s) ^ (d - 1)) * ω t) := by
    have hsub_int : (∫ r in Set.Ico (2 * s) R, h r) =
        (∫ r in Set.Ico (2 * s) R, r ^ (d - 1) * ω (r - s)) -
          (∫ r in Set.Ico (2 * s) R, r ^ (d - 1) * ω (r + s)) := by
      rw [← integral_sub hint1 hint2]
      exact setIntegral_congr_fun measurableSet_Ico fun r _ ↦ by dsimp [h]; ring
    have hi1 : (∫ t in Set.Ico s (R - s), (t + s) ^ (d - 1) * ω t) =
        (∫ t in Set.Ico s (3 * s), (t + s) ^ (d - 1) * ω t) +
          (∫ t in Set.Ico (3 * s) (R - s), (t + s) ^ (d - 1) * ω t) := by
      rw [hsp1, setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
        (hint_s1.mono_set (by rw [hsp1]; exact subset_union_left))
        (hint_s1.mono_set (by rw [hsp1]; exact subset_union_right))]
    have hi2 : (∫ t in Set.Ico (3 * s) (R + s), (t - s) ^ (d - 1) * ω t) =
        (∫ t in Set.Ico (3 * s) (R - s), (t - s) ^ (d - 1) * ω t) +
          (∫ t in Set.Ico (R - s) (R + s), (t - s) ^ (d - 1) * ω t) := by
      rw [hsp2, setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
        (hint_s2.mono_set (by rw [hsp2]; exact subset_union_left))
        (hint_s2.mono_set (by rw [hsp2]; exact subset_union_right))]
    have hmid : (∫ t in Set.Ico (3 * s) (R - s), (t + s) ^ (d - 1) * ω t) -
        (∫ t in Set.Ico (3 * s) (R - s), (t - s) ^ (d - 1) * ω t) =
        ∫ t in Set.Ico (3 * s) (R - s), ((t + s) ^ (d - 1) - (t - s) ^ (d - 1)) * ω t := by
      rw [← integral_sub (hint_s1.mono_set (by rw [hsp1]; exact subset_union_right))
        (hint_s2.mono_set (by rw [hsp2]; exact subset_union_left))]
      exact setIntegral_congr_fun measurableSet_Ico fun t _ ↦ by ring
    have htail_nn : 0 ≤ ∫ t in Set.Ico (R - s) (R + s), (t - s) ^ (d - 1) * ω t :=
      setIntegral_nonneg measurableSet_Ico fun t ht ↦
        mul_nonneg (pow_nonneg (by linarith [ht.1]) _) (hω.nonneg t (by linarith [ht.1]))
    linarith
  set K := 3 * (2 : ℝ) ^ (d - 1) * s
  have hsub1 : Set.Ico s (3 * s) ⊆ Set.Ioi 0 := fun _ ht ↦ mem_Ioi.mpr (hs.trans_le ht.1)
  have hsub2 : Set.Ico (3 * s) (R - s) ⊆ Set.Ioi 0 := fun _ ht ↦ mem_Ioi.mpr (by linarith [ht.1])
  have hdom1 : IntegrableOn (fun t : ℝ ↦ K * (t ^ (d - 2) * ω t)) (Set.Ico s (3 * s)) :=
    (hrad_int.mono_set hsub1).const_mul K
  have hdom2 : IntegrableOn (fun t : ℝ ↦ K * (t ^ (d - 2) * ω t)) (Set.Ico (3 * s) (R - s)) :=
    (hrad_int.mono_set hsub2).const_mul K
  have hnear : (∫ t in Set.Ico s (3 * s), (t + s) ^ (d - 1) * ω t) ≤
      ∫ t in Set.Ico s (3 * s), K * (t ^ (d - 2) * ω t) := by
    refine setIntegral_mono_on (hint_s1.mono_set (by rw [hsp1]; exact subset_union_left))
      hdom1 measurableSet_Ico fun t ht ↦ ?_
    have ht_pos : 0 < t := hs.trans_le ht.1
    have ht_split : t ^ (d - 1) = t ^ (d - 2) * t := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    have hpow : (t + s) ^ (d - 1) ≤ K * t ^ (d - 2) := by
      calc (t + s) ^ (d - 1)
          ≤ (2 * t) ^ (d - 1) := pow_le_pow_left₀ (by linarith) (by linarith [ht.1]) _
        _ = (2 : ℝ) ^ (d - 1) * (t ^ (d - 2) * t) := by rw [mul_pow, ht_split]
        _ ≤ (2 : ℝ) ^ (d - 1) * (t ^ (d - 2) * (3 * s)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ht.2.le (pow_nonneg ht_pos.le _)) (by positivity)
        _ = K * t ^ (d - 2) := by dsimp [K]; ring
    exact (mul_le_mul_of_nonneg_right hpow (hω.nonneg t ht_pos)).trans_eq (mul_assoc _ _ _)
  have hfar : (∫ t in Set.Ico (3 * s) (R - s), ((t + s) ^ (d - 1) - (t - s) ^ (d - 1)) * ω t) ≤
      ∫ t in Set.Ico (3 * s) (R - s), K * (t ^ (d - 2) * ω t) := by
    have hdiff_int : IntegrableOn
        (fun t : ℝ ↦ ((t + s) ^ (d - 1) - (t - s) ^ (d - 1)) * ω t) (Set.Ico (3 * s) (R - s)) :=
      ((hint_s1.mono_set (by rw [hsp1]; exact subset_union_right)).sub
        (hint_s2.mono_set (by rw [hsp2]; exact subset_union_left))).congr_fun
        (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ico
    refine setIntegral_mono_on hdiff_int hdom2 measurableSet_Ico fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have hmvt := pow_sub_pow_le (a := t - s) (b := t + s) (by linarith [ht.1]) (by linarith)
      (k := d - 1) (by omega)
    rw [show d - 1 - 1 = d - 2 by omega, show (t + s) - (t - s) = 2 * s by ring] at hmvt
    have htps : (t + s) ^ (d - 2) ≤ (4 / 3 : ℝ) ^ (d - 2) * t ^ (d - 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith [ht.1]) (d - 2)
    have hpow : (t + s) ^ (d - 1) - (t - s) ^ (d - 1) ≤ K * t ^ (d - 2) := by
      calc (t + s) ^ (d - 1) - (t - s) ^ (d - 1)
          ≤ ((d - 1 : ℕ) : ℝ) * (2 * s) * (t + s) ^ (d - 2) := hmvt
        _ ≤ ((d - 1 : ℕ) : ℝ) * (2 * s) * ((4 / 3 : ℝ) ^ (d - 2) * t ^ (d - 2)) :=
            mul_le_mul_of_nonneg_left htps (by positivity)
        _ = (2 * ((d - 1 : ℕ) : ℝ) * (4 / 3 : ℝ) ^ (d - 2)) * s * t ^ (d - 2) := by ring
        _ ≤ (3 * (2 : ℝ) ^ (d - 1)) * s * t ^ (d - 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (shell_dim_const_le hd) hs.le) (pow_nonneg ht_pos.le _)
        _ = K * t ^ (d - 2) := rfl
    exact (mul_le_mul_of_nonneg_right hpow (hω.nonneg t ht_pos)).trans_eq (mul_assoc _ _ _)
  have hunion : (∫ t in Set.Ico s (3 * s), K * (t ^ (d - 2) * ω t)) +
      (∫ t in Set.Ico (3 * s) (R - s), K * (t ^ (d - 2) * ω t)) =
      ∫ t in Set.Ico s (R - s), K * (t ^ (d - 2) * ω t) := by
    rw [hsp1, setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico hdom1 hdom2]
  have hle_Ioi : (∫ t in Set.Ico s (R - s), K * (t ^ (d - 2) * ω t)) ≤
      K * ∫ t in Set.Ioi (0 : ℝ), t ^ (d - 2) * ω t := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hrad_int ?_ ?_) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le _) (hω.nonneg t ht)
    · exact Eventually.of_forall fun _ ht ↦ mem_Ioi.mpr (hs.trans_le ht.1)
  linarith

private lemma lintegral_Ici_shell_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {s : ℝ} (hs : 0 < s)
    (hrad_int : IntegrableOn (fun t : ℝ ↦ t ^ (d - 2) * ω t) (Set.Ioi 0)) :
    (∫⁻ r in Set.Ici (2 * s),
        ENNReal.ofReal (r ^ (d - 1) * (ω (r - s) - ω (r + s)))) ≤
      ENNReal.ofReal
        (3 * (2 : ℝ) ^ (d - 1) * s * ∫ t in Set.Ioi (0 : ℝ), t ^ (d - 2) * ω t) := by
  set h : ℝ → ℝ := fun r ↦ r ^ (d - 1) * (ω (r - s) - ω (r + s))
  have hh_meas : Measurable h :=
    (measurable_id.pow_const _).mul
      ((hω.measurable.comp (measurable_id.sub_const s)).sub
        (hω.measurable.comp (measurable_id.add_const s)))
  have hh_nn : ∀ r ∈ Set.Ici (2 * s), 0 ≤ h r := fun r hr ↦ by
    have hrs : r - s ∈ Set.Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith [mem_Ici.mp hr])
    have hrps : r + s ∈ Set.Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith [mem_Ici.mp hr])
    exact mul_nonneg (pow_nonneg (by linarith [mem_Ici.mp hr]) _)
      (sub_nonneg.mpr (hω.antitoneOn hrs hrps (by linarith)))
  have hiSup : (∫⁻ r in Set.Ici (2 * s), ENNReal.ofReal (h r)) =
      ⨆ n : ℕ, ∫⁻ r in Set.Ico (2 * s) (((n : ℝ) + 4) * s), ENNReal.ofReal (h r) := by
    simp_rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ico]
    have hmono : Monotone (fun n : ℕ ↦ (Set.Ico (2 * s) (((n : ℝ) + 4) * s)).indicator
        (fun r ↦ ENNReal.ofReal (h r))) := fun m n hmn ↦
      Set.indicator_le_indicator_of_subset
        (Set.Ico_subset_Ico_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 4) hs.le))
        (fun _ ↦ _root_.zero_le)
    rw [← lintegral_iSup (fun n ↦ hh_meas.ennreal_ofReal.indicator measurableSet_Ico) hmono]
    congr 1; ext r
    by_cases hr : 2 * s ≤ r
    · obtain ⟨n, hn⟩ := exists_nat_gt (r / s)
      have hr_lt : r < ((n : ℝ) + 4) * s := by
        have : r < (n : ℝ) * s := (div_lt_iff₀ hs).mp hn
        linarith
      have hmem_n : r ∈ Set.Ico (2 * s) (((n : ℝ) + 4) * s) := ⟨hr, hr_lt⟩
      rw [Set.indicator_of_mem hr]
      exact le_antisymm (le_iSup_of_le n (by rw [Set.indicator_of_mem hmem_n]))
        (iSup_le fun m ↦ by by_cases hm : r < ((m : ℝ) + 4) * s <;> simp [hr, hm])
    · simp [hr]
  rw [hiSup]
  refine iSup_le fun n ↦ ?_
  set R := ((n : ℝ) + 4) * s
  have hR : 4 * s ≤ R := by dsimp [R]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hint_R, hle_R⟩ := setIntegral_Ico_shell_le hd hω hs hR hrad_int
  have hnn_R : 0 ≤ᵐ[volume.restrict (Set.Ico (2 * s) R)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr using hh_nn r hr.1
  rw [← ofReal_integral_eq_lintegral_ofReal hint_R hnn_R]
  exact ENNReal.ofReal_le_ofReal hle_R

/-- Integrability of the radial shell difference $\omega(\|\zeta\|_2 - s) - \omega(\|\zeta\|_2 + s)$
on the exterior domain $\{\zeta \in \mathbb{R}^d \mid \|\zeta\|_2 \ge 2s\}$ for $d \ge 2$ and
$s > 0$. -/
theorem integrableOn_shell_kernel_sub {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω (‖ζ‖ - s) - ω (‖ζ‖ + s))
      {ζ | 2 * s ≤ ‖ζ‖} volume := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  obtain ⟨hrad_int, _⟩ := radial_integrableOn_and_kernelConstL_eq hd hω.toIsKernelIntegrable
  set h : ℝ → ℝ := fun r ↦ r ^ (d - 1) * (ω (r - s) - ω (r + s))
  have hh_meas : Measurable h :=
    (measurable_id.pow_const _).mul
      ((hω.measurable.comp (measurable_id.sub_const s)).sub
        (hω.measurable.comp (measurable_id.add_const s)))
  have hint_h : IntegrableOn h (Set.Ici (2 * s)) := by
    refine ⟨hh_meas.aestronglyMeasurable.restrict, (hasFiniteIntegral_iff_ofReal ?_).mpr
      ((lintegral_Ici_shell_le hd hω hs hrad_int).trans_lt ENNReal.ofReal_lt_top)⟩
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    exact mul_nonneg (pow_nonneg (by linarith [mem_Ici.mp hr]) _)
      (sub_nonneg.mpr (hω.antitoneOn (mem_Ioi.mpr (by linarith [mem_Ici.mp hr]))
        (mem_Ioi.mpr (by linarith [mem_Ici.mp hr])) (by linarith)))
  have hmeas_shell : MeasurableSet {ζ : EuclideanSpace ℝ (Fin d) | 2 * s ≤ ‖ζ‖} :=
    measurableSet_Ici.preimage continuous_norm.measurable
  rw [← integrable_indicator_iff hmeas_shell]
  have hind : ({ζ : EuclideanSpace ℝ (Fin d) | 2 * s ≤ ‖ζ‖}.indicator
      (fun ζ ↦ ω (‖ζ‖ - s) - ω (‖ζ‖ + s))) =
      fun ζ ↦ ((Set.Ici (2 * s)).indicator (fun r ↦ ω (r - s) - ω (r + s))) ‖ζ‖ := by
    ext ζ; by_cases hζ : 2 * s ≤ ‖ζ‖ <;> simp [hζ]
  rw [hind, integrable_fun_norm_addHaar (μ := volume), finrank_euclideanSpace_fin]
  have hsupp : Function.support
      (fun y : ℝ ↦ y ^ (d - 1) • (Set.Ici (2 * s)).indicator
        (fun r ↦ ω (r - s) - ω (r + s)) y) ⊆ Set.Ioi 0 := by
    intro y hy
    simp only [Function.mem_support, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hy
    by_contra hy0
    exact hy.2 (Set.indicator_of_notMem
      (fun hmem ↦ hy0 (mem_Ioi.mpr (by linarith [mem_Ici.mp hmem]))) _)
  rw [integrableOn_iff_integrable_of_support_subset hsupp]
  refine (((integrable_indicator_iff measurableSet_Ici).mpr hint_h).congr ?_)
  exact Eventually.of_forall fun y ↦ by by_cases hy : 2 * s ≤ y <;> simp [h, hy]

/-- Exterior radial shell integral bound
$\int_{\|\zeta\|_2 \ge 2s} (\omega(\|\zeta\|_2 - s) - \omega(\|\zeta\|_2 + s))\,\mathrm{d}\zeta \le
3 \cdot 2^{d - 1} s \mathcal{L}$ for $d \ge 2$ and $s > 0$. -/
theorem setIntegral_shell_kernel_sub_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {s : ℝ} (hs : 0 < s) :
    (∫ ζ in {ζ : EuclideanSpace ℝ (Fin d) | 2 * s ≤ ‖ζ‖}, (ω (‖ζ‖ - s) - ω (‖ζ‖ + s))) ≤
      3 * (2 : ℝ) ^ (d - 1) * s * kernelConstL d ω := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  obtain ⟨hrad_int, hL_eq⟩ := radial_integrableOn_and_kernelConstL_eq hd hω.toIsKernelIntegrable
  set h : ℝ → ℝ := fun r ↦ r ^ (d - 1) * (ω (r - s) - ω (r + s))
  have hmeas_shell : MeasurableSet {ζ : EuclideanSpace ℝ (Fin d) | 2 * s ≤ ‖ζ‖} :=
    measurableSet_Ici.preimage continuous_norm.measurable
  have hshell_int := integrableOn_shell_kernel_sub hd hω hs
  have hind : ({ζ : EuclideanSpace ℝ (Fin d) | 2 * s ≤ ‖ζ‖}.indicator
      (fun ζ ↦ ω (‖ζ‖ - s) - ω (‖ζ‖ + s))) =
      fun ζ ↦ ((Set.Ici (2 * s)).indicator (fun r ↦ ω (r - s) - ω (r + s))) ‖ζ‖ := by
    ext ζ; by_cases hζ : 2 * s ≤ ‖ζ‖ <;> simp [hζ]
  have hrad_shell_eq :
      (∫ ζ in {ζ : EuclideanSpace ℝ (Fin d) | 2 * s ≤ ‖ζ‖}, (ω (‖ζ‖ - s) - ω (‖ζ‖ + s))) =
        (d : ℝ) * Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ∫ r in Set.Ici (2 * s), h r := by
    rw [← integral_indicator hmeas_shell, hind, integral_fun_norm_addHaar (μ := volume),
      finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : 2 * s ≤ r
    · have hr0 : 0 < r := by linarith
      simp [h, hr, hr0]
    · by_cases hr0 : 0 < r <;> simp [h, hr, hr0]
  have hint_h : IntegrableOn h (Set.Ici (2 * s)) := by
    have h1 := (integrable_indicator_iff hmeas_shell).mpr hshell_int
    rw [hind, integrable_fun_norm_addHaar (μ := volume), finrank_euclideanSpace_fin] at h1
    exact (h1.mono_set (fun r hr ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hr]))).congr_fun
      (fun r hr ↦ by simp [h, hr]) measurableSet_Ici
  have hh_nn : 0 ≤ᵐ[volume.restrict (Set.Ici (2 * s))] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    exact mul_nonneg (pow_nonneg (by linarith [mem_Ici.mp hr]) _)
      (sub_nonneg.mpr (hω.antitoneOn (mem_Ioi.mpr (by linarith [mem_Ici.mp hr]))
        (mem_Ioi.mpr (by linarith [mem_Ici.mp hr])) (by linarith)))
  have hB_nn : 0 ≤ 3 * (2 : ℝ) ^ (d - 1) * s * ∫ t in Set.Ioi (0 : ℝ), t ^ (d - 2) * ω t :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le _) (hω.nonneg t ht))
  have h1d_le : (∫ r in Set.Ici (2 * s), h r) ≤
      3 * (2 : ℝ) ^ (d - 1) * s * ∫ t in Set.Ioi (0 : ℝ), t ^ (d - 2) * ω t := by
    rw [integral_eq_lintegral_of_nonneg_ae hh_nn hint_h.aestronglyMeasurable,
      ← ENNReal.toReal_ofReal hB_nn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_Ici_shell_le hd hω hs hrad_int)
  rw [hrad_shell_eq, hL_eq]
  have hv_nn : 0 ≤ (d : ℝ) * Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg
  exact (mul_le_mul_of_nonneg_left h1d_le hv_nn).trans_eq (by ring)

/-! ### Translated $L^1$-Lipschitz bound for radial kernels -/

/-- Dimensional constant $C_d = 3 \cdot 2^{d - 1} + 5$ governing the $L^1$ translation modulus of a
monotone radial micromodulus kernel. -/
noncomputable def kernelLipDimConst (d : ℕ) : ℝ :=
  3 * (2 : ℝ) ^ (d - 1) + 5

/-- Explicit formula for `kernelLipDimConst`. -/
theorem kernelLipDimConst_def (d : ℕ) :
    kernelLipDimConst d = 3 * (2 : ℝ) ^ (d - 1) + 5 := by
  rfl

/-- Strict positivity $C_d > 0$ of `kernelLipDimConst`. -/
theorem kernelLipDimConst_pos (d : ℕ) : 0 < kernelLipDimConst d := by
  rw [kernelLipDimConst_def]
  positivity

/-- Global integrability of $x' \mapsto |\omega(\|x' - x\|_2) - \omega(\|x' - \hat{x}\|_2)|$ on
$\mathbb{R}^d$ for any monotone integrable kernel in dimension $d \ge 2$. -/
theorem integrable_abs_kernel_sub_translate {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) (x xHat : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x' : EuclideanSpace ℝ (Fin d) ↦ |ω ‖x' - x‖ - ω ‖x' - xHat‖|) := by
  have : NeZero d := ⟨by omega⟩
  by_cases hxx : x = xHat
  · subst hxx; simp
  · set s := ‖x - xHat‖
    have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
    set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x' ↦ |ω ‖x' - x‖ - ω ‖x' - xHat‖|
    have hg_meas : Measurable g :=
      continuous_abs.measurable.comp
        ((hω.measurable.comp (continuous_norm.comp
          (continuous_id.sub continuous_const)).measurable).sub
          (hω.measurable.comp (continuous_norm.comp
            (continuous_id.sub continuous_const)).measurable))
    set B := Metric.ball x (2 * s)
    have hB_sub : B ⊆ Metric.ball xHat (3 * s) := fun x' hx' ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx' ⊢
      have htri : ‖x' - xHat‖ ≤ ‖x' - x‖ + s := by
        simpa [s] using norm_sub_le_norm_sub_add_norm_sub x' x xHat
      linarith
    have hint_B : IntegrableOn g B := by
      have hint1 := integrableOn_ball_center_kernel hω.toIsKernelIntegrable x (2 * s)
      have hint2 := (integrableOn_ball_center_kernel hω.toIsKernelIntegrable xHat (3 * s)).mono_set
        hB_sub
      refine (hint1.add hint2).mono' hg_meas.aestronglyMeasurable.restrict ?_
      have hne_x : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume.restrict B, x' ≠ x :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      have hne_xHat : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume.restrict B, x' ≠ xHat :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [hne_x, hne_xHat] with x' hx1 hx2
      have h1 : 0 ≤ ω ‖x' - x‖ := hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr hx1))
      have h2 : 0 ≤ ω ‖x' - xHat‖ := hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr hx2))
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans_eq (by simp only [Pi.add_apply, abs_of_nonneg h1, abs_of_nonneg h2])
    have hint_Bc : IntegrableOn g Bᶜ := by
      have hpre : (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) ⁻¹'
          {ζ : EuclideanSpace ℝ (Fin d) | 2 * s ≤ ‖ζ‖} = Bᶜ := by
        ext x'; simp [B, Metric.mem_ball, dist_eq_norm]
      have hshell : IntegrableOn
          (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) Bᶜ := by
        rw [← hpre]
        exact integrableOn_preimage_sub_right
          (measurableSet_Ici.preimage continuous_norm.measurable)
          (integrableOn_shell_kernel_sub hd hω hs) x
      refine hshell.mono' hg_meas.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x' hx'
      have hr : 2 * s ≤ ‖x' - x‖ := by simpa [B, Metric.mem_ball, dist_eq_norm] using hx'
      have hlr : |‖x' - xHat‖ - ‖x' - x‖| ≤ s := by
        calc |‖x' - xHat‖ - ‖x' - x‖| ≤ ‖(x' - xHat) - (x' - x)‖ := abs_norm_sub_norm_le _ _
          _ = s := by rw [sub_sub_sub_cancel_left]
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_abs, abs_sub_comm]
      exact hω.abs_sub_le_shell hs hr hlr
    rw [← integrableOn_univ, ← Set.union_compl_self B]
    exact hint_B.union hint_Bc

/-- Global $L^1$ translation-difference bound
$\int_{\mathbb{R}^d} |\omega(\|x' - x\|_2) - \omega(\|x' - \hat{x}\|_2)|\,\mathrm{d}x' \le
C_d \mathcal{L} \|x - \hat{x}\|_2$ in dimension $d \ge 2$. -/
theorem integral_abs_kernel_sub_translate_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) (x xHat : EuclideanSpace ℝ (Fin d)) :
    (∫ x' : EuclideanSpace ℝ (Fin d), |ω ‖x' - x‖ - ω ‖x' - xHat‖|) ≤
      kernelLipDimConst d * kernelConstL d ω * ‖x - xHat‖ := by
  have : NeZero d := ⟨by omega⟩
  by_cases hxx : x = xHat
  · subst hxx; simp
  · set s := ‖x - xHat‖
    have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
    set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x' ↦ |ω ‖x' - x‖ - ω ‖x' - xHat‖|
    have hg_int := integrable_abs_kernel_sub_translate hd hω x xHat
    set B := Metric.ball x (2 * s)
    have hB_sub : B ⊆ Metric.ball xHat (3 * s) := fun x' hx' ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx' ⊢
      have htri : ‖x' - xHat‖ ≤ ‖x' - x‖ + s := by
        simpa [s] using norm_sub_le_norm_sub_add_norm_sub x' x xHat
      linarith
    have hB_le : (∫ x' in B, g x') ≤ 5 * s * kernelConstL d ω := by
      have hint1 := integrableOn_ball_center_kernel hω.toIsKernelIntegrable x (2 * s)
      have hint2_big := integrableOn_ball_center_kernel hω.toIsKernelIntegrable xHat (3 * s)
      have hint2 := hint2_big.mono_set hB_sub
      have hdom : (∫ x' in B, g x') ≤
          (∫ x' in B, ω ‖x' - x‖) + (∫ x' in B, ω ‖x' - xHat‖) := by
        rw [← integral_add hint1 hint2]
        refine setIntegral_mono_ae_restrict hg_int.integrableOn (hint1.add hint2) ?_
        have hne_x : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume.restrict B, x' ≠ x :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        have hne_xHat : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume.restrict B, x' ≠ xHat :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [hne_x, hne_xHat] with x' hx1 hx2
        have h1 : 0 ≤ ω ‖x' - x‖ := hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr hx1))
        have h2 : 0 ≤ ω ‖x' - xHat‖ := hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr hx2))
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
      have hb1 := setIntegral_ball_center_kernel_le hω.toIsKernelIntegrable x
        (show 0 < 2 * s by positivity)
      have hb2_mono : (∫ x' in B, ω ‖x' - xHat‖) ≤
          ∫ x' in Metric.ball xHat (3 * s), ω ‖x' - xHat‖ := by
        refine setIntegral_mono_set hint2_big ?_ (Eventually.of_forall hB_sub)
        have hne : ∀ᵐ x' : EuclideanSpace ℝ (Fin d)
            ∂volume.restrict (Metric.ball xHat (3 * s)), x' ≠ xHat :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [hne] with x' hx'
        exact hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr hx'))
      have hb2 := setIntegral_ball_center_kernel_le hω.toIsKernelIntegrable xHat
        (show 0 < 3 * s by positivity)
      linarith
    have hBc_le : (∫ x' in Bᶜ, g x') ≤ 3 * (2 : ℝ) ^ (d - 1) * s * kernelConstL d ω := by
      have hmeas_shell : MeasurableSet {ζ : EuclideanSpace ℝ (Fin d) | 2 * s ≤ ‖ζ‖} :=
        measurableSet_Ici.preimage continuous_norm.measurable
      have hpre : (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) ⁻¹'
          {ζ : EuclideanSpace ℝ (Fin d) | 2 * s ≤ ‖ζ‖} = Bᶜ := by
        ext x'; simp [B, Metric.mem_ball, dist_eq_norm]
      have hshell_int : IntegrableOn
          (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) Bᶜ := by
        rw [← hpre]
        exact integrableOn_preimage_sub_right hmeas_shell
          (integrableOn_shell_kernel_sub hd hω hs) x
      have hdom : (∫ x' in Bᶜ, g x') ≤
          ∫ x' in Bᶜ, (ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) := by
        refine setIntegral_mono_on hg_int.integrableOn hshell_int measurableSet_ball.compl
          fun x' hx' ↦ ?_
        have hr : 2 * s ≤ ‖x' - x‖ := by simpa [B, Metric.mem_ball, dist_eq_norm] using hx'
        have hlr : |‖x' - xHat‖ - ‖x' - x‖| ≤ s := by
          calc |‖x' - xHat‖ - ‖x' - x‖| ≤ ‖(x' - xHat) - (x' - x)‖ := abs_norm_sub_norm_le _ _
            _ = s := by rw [sub_sub_sub_cancel_left]
        dsimp only [g]
        rw [abs_sub_comm]
        exact hω.abs_sub_le_shell hs hr hlr
      refine hdom.trans ?_
      rw [← hpre, setIntegral_preimage_sub_right
        (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω (‖ζ‖ - s) - ω (‖ζ‖ + s)) hmeas_shell x]
      exact setIntegral_shell_kernel_sub_le hd hω hs
    have hsplit := integral_add_compl (s := B) measurableSet_ball hg_int
    rw [kernelLipDimConst_def]
    linarith

/-- Domain-restricted $L^1$ translation-difference bound
$\int_{\Omega} |\omega(\|x' - x\|_2) - \omega(\|x' - \hat{x}\|_2)|\,\mathrm{d}x' \le
C_d \mathcal{L} \|x - \hat{x}\|_2$ for any subset $\Omega \subseteq \mathbb{R}^d$ in dimension
$d \ge 2$. -/
theorem setIntegral_abs_kernel_sub_translate_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x xHat : EuclideanSpace ℝ (Fin d)) :
    (∫ x' in Ω, |ω ‖x' - x‖ - ω ‖x' - xHat‖|) ≤
      kernelLipDimConst d * kernelConstL d ω * ‖x - xHat‖ :=
  (setIntegral_le_integral (integrable_abs_kernel_sub_translate hd hω x xHat)
    (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans
    (integral_abs_kernel_sub_translate_le hd hω x xHat)

/-! ### Pointwise monotone bound and semi-translated singular kernel integral -/

/-- Pointwise radial upper bound $\omega(r) (\mathrm{vol}(B_r(0)) / r) \le \mathcal{L}$ for any
monotone integrable kernel at every radius $r > 0$ in dimension $d \ge 1$. -/
theorem omega_le_of_isMonotoneKernel {d : ℕ} [NeZero d] {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {r : ℝ} (hr : 0 < r) :
    ω r * (Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) / r) ≤
      kernelConstL d ω := by
  have hle : ω r * Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ≤
      ∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ω ‖ζ‖ := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
      (integrableOn_ball_kernel hω.toIsKernelIntegrable r) ?_
    have h0 : ∀ᵐ ζ : EuclideanSpace ℝ (Fin d) ∂volume.restrict (Metric.ball 0 r), ζ ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [h0, ae_restrict_mem measurableSet_ball] with ζ hζ hball
    exact hω.antitoneOn (norm_pos_iff.mpr hζ) hr (mem_ball_zero_iff.mp hball).le
  rw [← mul_div_assoc, div_le_iff₀ hr, mul_comm (kernelConstL d ω) r]
  exact hle.trans (setIntegral_ball_kernel_le hω.toIsKernelIntegrable hr)

private lemma setLIntegral_inv_norm_le_ball {d : ℕ} [NeZero d]
    (xHat : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {r : ℝ} (hr : 0 ≤ r)
    (hvol : volume A ≤ volume (Metric.ball xHat r)) :
    (∫⁻ x' in A, ENNReal.ofReal ((‖x' - xHat‖)⁻¹)) ≤
      ∫⁻ x' in Metric.ball xHat r, ENNReal.ofReal ((‖x' - xHat‖)⁻¹) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [Metric.ball_zero, measure_empty, nonpos_iff_eq_zero] at hvol
    simp [Metric.ball_zero, Measure.restrict_eq_zero.mpr hvol]
  · set B := Metric.ball xHat r
    set g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x' ↦ ENNReal.ofReal ((‖x' - xHat‖)⁻¹)
    have hAB_lt : volume (A ∩ B) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
    have hvol_A : volume (A ∩ B) + volume (A \ B) = volume A :=
      measure_inter_add_sdiff A measurableSet_ball
    have hvol_B : volume (A ∩ B) + volume (B \ A) = volume B := by
      rw [inter_comm]; exact measure_inter_add_sdiff B hA
    have hdiff_le : volume (A \ B) ≤ volume (B \ A) := by
      refine (ENNReal.add_le_add_iff_left hAB_lt.ne).mp ?_
      rw [hvol_A, hvol_B]; exact hvol
    have h_out : (∫⁻ x' in A \ B, g x') ≤ ENNReal.ofReal (r⁻¹) * volume (A \ B) := by
      calc (∫⁻ x' in A \ B, g x')
          ≤ ∫⁻ _ in A \ B, ENNReal.ofReal (r⁻¹) := by
            refine setLIntegral_mono measurable_const fun x' hx' ↦ ?_
            have hge : r ≤ ‖x' - xHat‖ := by simpa [B, Metric.mem_ball, dist_eq_norm] using hx'.2
            exact ENNReal.ofReal_le_ofReal (inv_anti₀ hr_pos hge)
        _ = ENNReal.ofReal (r⁻¹) * volume (A \ B) := setLIntegral_const _ _
    have h_in : ENNReal.ofReal (r⁻¹) * volume (B \ A) ≤ ∫⁻ x' in B \ A, g x' := by
      rw [← setLIntegral_const]
      have hg_meas : Measurable g :=
        ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv).ennreal_ofReal
      refine setLIntegral_mono_ae hg_meas.aemeasurable ?_
      have hne : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume, x' ≠ xHat := ae_iff.mpr (by simp)
      filter_upwards [hne] with x' hx' hmem
      have hpos : 0 < ‖x' - xHat‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx')
      have hlt : ‖x' - xHat‖ < r := by simpa [B, Metric.mem_ball, dist_eq_norm] using hmem.1
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hpos hlt.le)
    have hsplitA : (∫⁻ x' in A, g x') = (∫⁻ x' in A ∩ B, g x') + (∫⁻ x' in A \ B, g x') :=
      (lintegral_inter_add_sdiff g A measurableSet_ball).symm
    have hsplitB : (∫⁻ x' in B, g x') = (∫⁻ x' in A ∩ B, g x') + (∫⁻ x' in B \ A, g x') := by
      rw [inter_comm]; exact (lintegral_inter_add_sdiff g B hA).symm
    rw [hsplitA, hsplitB]
    have hmul_le : ENNReal.ofReal (r⁻¹) * volume (A \ B) ≤ ENNReal.ofReal (r⁻¹) * volume (B \ A) :=
      by gcongr
    exact add_le_add le_rfl (h_out.trans (hmul_le.trans h_in))

private lemma superlevel_ae_eq_ball {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {s : ℝ} (hs : 0 < s) :
    ∃ r ≥ 0, ∀ z : EuclideanSpace ℝ (Fin d),
      ({x' : EuclideanSpace ℝ (Fin d) | x' ≠ z ∧ s < ω ‖x' - z‖} : Set _) =ᵐ[volume]
        Metric.ball z r := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  set S : Set ℝ := {u : ℝ | 0 < u ∧ s < ω u}
  set v₁ := Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv₁_pos : 0 < v₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hbdd : BddAbove (insert (0 : ℝ) S) := by
    refine ⟨max 1 (kernelConstL d ω / (s * v₁)), ?_⟩
    rintro u (rfl | ⟨hu_pos, hsu⟩)
    · exact zero_le_one.trans (le_max_left _ _)
    · rcases le_or_gt u 1 with hu1 | hu1
      · exact hu1.trans (le_max_left _ _)
      · refine (le_div_iff₀ (mul_pos hs hv₁_pos)).mpr ?_ |>.trans (le_max_right _ _)
        have hvol_u : Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) u) / u =
            u ^ (d - 1) * v₁ := by
          have hd1 : d = (d - 1) + 1 := by omega
          rw [Measure.real_def, Measure.addHaar_ball volume 0 hu_pos.le, hfin, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (pow_nonneg hu_pos.le d), ← Measure.real_def]
          change u ^ d * v₁ / u = u ^ (d - 1) * v₁
          rw [hd1, pow_succ]
          calc u ^ (d - 1) * u * v₁ / u = u ^ (d - 1) * v₁ * (u / u) := by ring
            _ = u ^ (d - 1) * v₁ := by rw [div_self hu_pos.ne', mul_one]
        have hu_pow : u ≤ u ^ (d - 1) := by
          simpa using pow_le_pow_right₀ hu1.le (show 1 ≤ d - 1 by omega)
        calc u * (s * v₁) = s * (u * v₁) := by ring
          _ ≤ ω u * (u ^ (d - 1) * v₁) :=
              mul_le_mul hsu.le (mul_le_mul_of_nonneg_right hu_pow hv₁_pos.le)
                (mul_nonneg hu_pos.le hv₁_pos.le) (hs.trans hsu).le
          _ = ω u * (Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) u) / u) := by
              rw [hvol_u]
          _ ≤ kernelConstL d ω := omega_le_of_isMonotoneKernel hω hu_pos
  set r := sSup (insert (0 : ℝ) S)
  refine ⟨r, le_csSup hbdd (mem_insert 0 S), fun z ↦ ?_⟩
  set L : Set (EuclideanSpace ℝ (Fin d)) := {x' | x' ≠ z ∧ s < ω ‖x' - z‖}
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (fun x' ⟨hxL, hxB⟩ ↦ ?_) (Measure.addHaar_sphere volume z r)
    rw [← Metric.closedBall_sdiff_ball]
    refine ⟨?_, hxB⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_csSup hbdd
      (mem_insert_of_mem 0 ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hxL.1), hxL.2⟩)
  · refine measure_mono_null (fun x' ⟨hxB, hxL⟩ ↦ ?_) (measure_singleton z)
    by_contra hxz
    rw [Metric.mem_ball, dist_eq_norm] at hxB
    have hpos : 0 < ‖x' - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    obtain ⟨u, hu_mem, hlt⟩ := (lt_csSup_iff hbdd ⟨0, mem_insert 0 S⟩).mp hxB
    rcases hu_mem with rfl | ⟨hu_pos, hsu⟩
    · exact absurd hlt (not_lt.mpr hpos.le)
    · exact hxL ⟨hxz, hsu.trans_le (hω.antitoneOn hpos hu_pos hlt.le)⟩

private lemma lintegral_semiTranslated_kernel_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) (x xHat : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ x' : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (ω ‖x' - x‖ / ‖x' - xHat‖)) ≤
      ENNReal.ofReal (kernelConstL d ω) := by
  have : NeZero d := ⟨by omega⟩
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x' ↦ ENNReal.ofReal ((‖x' - xHat‖)⁻¹)
  have hw_meas : Measurable w :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv).ennreal_ofReal
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity w
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x' ↦ if x' = x then 0 else ω ‖x' - x‖
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x' ↦ if x' = xHat then 0 else ω ‖x' - xHat‖
  have hf₁_meas : Measurable f₁ :=
    Measurable.ite (measurableSet_singleton x) measurable_const
      (hω.measurable.comp (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)
  have hf₂_meas : Measurable f₂ :=
    Measurable.ite (measurableSet_singleton xHat) measurable_const
      (hω.measurable.comp (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)
  have hf₁_nn : ∀ x', 0 ≤ f₁ x' := fun x' ↦ by
    dsimp [f₁]; split_ifs with h
    · exact le_rfl
    · exact hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have hf₂_nn : ∀ x', 0 ≤ f₂ x' := fun x' ↦ by
    dsimp [f₂]; split_ifs with h
    · exact le_rfl
    · exact hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have hlhs : (∫⁻ x' : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (ω ‖x' - x‖ / ‖x' - xHat‖)) =
      ∫⁻ x', ENNReal.ofReal (f₁ x') ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
      hf₁_meas.ennreal_ofReal.aemeasurable]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume, x' ≠ x := ae_iff.mpr (by simp)
    filter_upwards [hne] with x' hx'
    simp only [Pi.mul_apply, w, f₁, hx', ↓reduceIte,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div]
  have hrhs : (∫⁻ x', ENNReal.ofReal (f₂ x') ∂ν) = ENNReal.ofReal (kernelConstL d ω) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
      hf₂_meas.ennreal_ofReal.aemeasurable]
    have hcongr : (∫⁻ a, (w * fun x' ↦ ENNReal.ofReal (f₂ x')) a) =
        ∫⁻ x' : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (ω ‖x' - xHat‖ / ‖x' - xHat‖) := by
      refine lintegral_congr_ae ?_
      have hne : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume, x' ≠ xHat := ae_iff.mpr (by simp)
      filter_upwards [hne] with x' hx'
      simp only [Pi.mul_apply, w, f₂, hx', ↓reduceIte,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div]
    rw [hcongr,
      lintegral_sub_right_eq_self
        (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (ω ‖ζ‖ / ‖ζ‖)) xHat,
      kernelConstL_def]
    refine (ofReal_integral_eq_lintegral_ofReal hω.integrable ?_).symm
    exact Eventually.of_forall fun ζ ↦ by
      by_cases hζ : ζ = 0
      · simp [hζ]
      · exact div_nonneg (hω.nonneg ‖ζ‖ (norm_pos_iff.mpr hζ)) (norm_nonneg ζ)
  rw [hlhs, ← hrhs,
    lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall hf₁_nn) hf₁_meas.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall hf₂_nn) hf₂_meas.aemeasurable]
  refine setLIntegral_mono (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ hst.trans_lt h)
    fun s hs ↦ ?_
  have hs_pos : 0 < s := mem_Ioi.mp hs
  obtain ⟨r, hr0, hball_ae⟩ := superlevel_ae_eq_ball hd hω hs_pos
  have hset1 : {x' | s < f₁ x'} = {x' : EuclideanSpace ℝ (Fin d) | x' ≠ x ∧ s < ω ‖x' - x‖} := by
    ext x'; dsimp [f₁]; split_ifs with h <;> simp [h, hs_pos.le]
  have hset2 :
      {x' | s < f₂ x'} = {x' : EuclideanSpace ℝ (Fin d) | x' ≠ xHat ∧ s < ω ‖x' - xHat‖} := by
    ext x'; dsimp [f₂]; split_ifs with h <;> simp [h, hs_pos.le]
  have hm1 : MeasurableSet {x' | s < f₁ x'} := measurableSet_lt measurable_const hf₁_meas
  have hm2 : MeasurableSet {x' | s < f₂ x'} := measurableSet_lt measurable_const hf₂_meas
  rw [withDensity_apply _ hm1, withDensity_apply _ hm2, hset1, hset2]
  have hvol_eq : volume {x' : EuclideanSpace ℝ (Fin d) | x' ≠ x ∧ s < ω ‖x' - x‖} ≤
      volume (Metric.ball xHat r) := by
    rw [measure_congr (hball_ae x), Measure.addHaar_ball_center volume x r,
      Measure.addHaar_ball_center volume xHat r]
  have hm1' : MeasurableSet {x' : EuclideanSpace ℝ (Fin d) | x' ≠ x ∧ s < ω ‖x' - x‖} :=
    hset1 ▸ hm1
  exact (setLIntegral_inv_norm_le_ball xHat hm1' hr0 hvol_eq).trans_eq
    (setLIntegral_congr (hball_ae xHat).symm)

private lemma ae_nonneg_semiTranslated_kernel {d : ℕ} [NeZero d] {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) (x xHat : EuclideanSpace ℝ (Fin d)) :
    0 ≤ᵐ[volume] fun x' : EuclideanSpace ℝ (Fin d) ↦ ω ‖x' - x‖ / ‖x' - xHat‖ := by
  have hne : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume, x' ≠ x := ae_iff.mpr (by simp)
  filter_upwards [hne] with x' hx'
  exact div_nonneg (hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr hx'))) (norm_nonneg _)

/-- Global integrability of the semi-translated singular kernel
$x' \mapsto \omega(\|x' - x\|_2) / \|x' - \hat{x}\|_2$ on $\mathbb{R}^d$ in dimension $d \ge 2$. -/
theorem integrable_semiTranslated_kernel {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) (x xHat : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω ‖x' - x‖ / ‖x' - xHat‖) := by
  have : NeZero d := ⟨by omega⟩
  have hmeas : Measurable (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω ‖x' - x‖ / ‖x' - xHat‖) :=
    (hω.measurable.comp (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).div
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  exact ⟨hmeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_nonneg_semiTranslated_kernel hω.toIsKernelIntegrable x xHat)).mpr
      ((lintegral_semiTranslated_kernel_le hd hω x xHat).trans_lt ENNReal.ofReal_lt_top)⟩

/-- Domain-restricted integrability of the semi-translated singular kernel
$x' \mapsto \omega(\|x' - x\|_2) / \|x' - \hat{x}\|_2$ on any subset $\Omega \subseteq \mathbb{R}^d$
in dimension $d \ge 2$. -/
theorem integrableOn_semiTranslated_kernel {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x xHat : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω ‖x' - x‖ / ‖x' - xHat‖) Ω :=
  (integrable_semiTranslated_kernel hd hω x xHat).integrableOn

/-- Non-negativity $0 \le \int_{\Omega} \omega(\|x' - x\|_2) / \|x' - \hat{x}\|_2\,\mathrm{d}x'$ of
the semi-translated kernel integral on any subset $\Omega \subseteq \mathbb{R}^d$ in dimension
$d \ge 2$. -/
theorem setIntegral_semiTranslated_kernel_nonneg {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x xHat : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ∫ x' in Ω, ω ‖x' - x‖ / ‖x' - xHat‖ := by
  have : NeZero d := ⟨by omega⟩
  exact integral_nonneg_of_ae
    (ae_restrict_of_ae (ae_nonneg_semiTranslated_kernel hω.toIsKernelIntegrable x xHat))

/-- Global uniform bound $\int_{\mathbb{R}^d} \omega(\|x' - x\|_2) /
\|x' - \hat{x}\|_2\,\mathrm{d}x' \le \mathcal{L}$ for any monotone integrable kernel in dimension
$d \ge 2$. -/
theorem integral_semiTranslated_kernel_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) (x xHat : EuclideanSpace ℝ (Fin d)) :
    (∫ x' : EuclideanSpace ℝ (Fin d), ω ‖x' - x‖ / ‖x' - xHat‖) ≤ kernelConstL d ω := by
  have : NeZero d := ⟨by omega⟩
  have hint := integrable_semiTranslated_kernel hd hω x xHat
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_nonneg_semiTranslated_kernel hω.toIsKernelIntegrable x xHat) hint.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (kernelConstL_nonneg hω.toIsKernelIntegrable)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_semiTranslated_kernel_le hd hω x xHat)

/-- Uniform bound $\int_{\Omega} \omega(\|x' - x\|_2) / \|x' - \hat{x}\|_2\,\mathrm{d}x' \le
\mathcal{L}$ of the semi-translated kernel integral over any subset $\Omega \subseteq \mathbb{R}^d$
in dimension $d \ge 2$. -/
theorem setIntegral_semiTranslated_kernel_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x xHat : EuclideanSpace ℝ (Fin d)) :
    (∫ x' in Ω, ω ‖x' - x‖ / ‖x' - xHat‖) ≤ kernelConstL d ω := by
  have : NeZero d := ⟨by omega⟩
  exact (setIntegral_le_integral (integrable_semiTranslated_kernel hd hω x xHat)
    (ae_nonneg_semiTranslated_kernel hω.toIsKernelIntegrable x xHat)).trans
    (integral_semiTranslated_kernel_le hd hω x xHat)

/-! ### Inverse-norm ball integrability, shell volumes, and interior-cone lower bounds -/

/-- Integrability of the singular inverse-norm profile $x' \mapsto \|x' - x\|_2^{-1}$ on any ball
$B_r(x) \subset \mathbb{R}^d$ in dimension $d \ge 2$. -/
theorem integrableOn_ball_inv_norm {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IntegrableOn (fun x' : EuclideanSpace ℝ (Fin d) ↦ (‖x' - x‖)⁻¹) (Metric.ball x r) := by
  have : NeZero d := ⟨by omega⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have h0 : IntegrableOn (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ‖ζ‖⁻¹) (Metric.ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by rw [hfin]; omega)
      (by rw [hfin]; exact_mod_cast hd) ?_ (continuous_norm.measurable.inv).aestronglyMeasurable
    have hne : ∀ᵐ ζ : EuclideanSpace ℝ (Fin d) ∂volume.restrict (Metric.ball 0 r), ζ ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [hne] with ζ _
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg ζ)), one_mul,
      Real.rpow_neg_one]
  have hpre : (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) ⁻¹' Metric.ball 0 r =
      Metric.ball x r := by ext x'; simp [Metric.mem_ball, dist_eq_norm]
  rw [← hpre]
  exact integrableOn_preimage_sub_right measurableSet_ball h0 x

/-- Integrability of $x' \mapsto \|x' - x\|_2^{-1}$ on any closed ball $\overline{B_r(x)} \subset
\mathbb{R}^d$ in dimension $d \ge 2$. -/
theorem integrableOn_closedBall_inv_norm {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IntegrableOn (fun x' : EuclideanSpace ℝ (Fin d) ↦ (‖x' - x‖)⁻¹) (Metric.closedBall x r) :=
  (integrableOn_ball_inv_norm hd x (r + 1)).mono_set
    (Metric.closedBall_subset_ball (by linarith))

/-- Translation invariance $\int_{B_r(x)} \|x' - x\|_2^{-1}\,\mathrm{d}x' = \int_{B_r(0)}
\|\zeta\|_2^{-1}\,\mathrm{d}\zeta$ of the inverse-norm ball integral. -/
theorem setIntegral_ball_inv_norm_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (∫ x' in Metric.ball x r, (‖x' - x‖)⁻¹) =
      ∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ‖ζ‖⁻¹ := by
  have hpre : (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) ⁻¹' Metric.ball 0 r =
      Metric.ball x r := by ext x'; simp [Metric.mem_ball, dist_eq_norm]
  rw [← hpre]
  exact setIntegral_preimage_sub_right (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ‖ζ‖⁻¹)
    measurableSet_ball x

/-- Non-negativity $0 \le \int_{B_r(0)} \|\zeta\|_2^{-1}\,\mathrm{d}\zeta$ of the inverse-norm ball
integral. -/
theorem setIntegral_ball_zero_inv_norm_nonneg (d : ℕ) (r : ℝ) :
    0 ≤ ∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ‖ζ‖⁻¹ :=
  integral_nonneg fun ζ ↦ inv_nonneg.mpr (norm_nonneg ζ)

/-- Explicit $O(s)$ bound $\mathrm{vol}(B_{\delta + s}(0)) - \mathrm{vol}(B_{\delta - s}(0)) \le
2 d (2\delta)^{d - 1} \mathrm{vol}(B_1(0)) s$ for $0 < \delta$ and $0 \le s \le \delta$ in
dimension $d \ge 1$. -/
theorem volume_real_ball_add_sub_ball_sub_le {d : ℕ} [NeZero d] {δ s : ℝ}
    (hδ : 0 < δ) (hs0 : 0 ≤ s) (hsδ : s ≤ δ) :
    Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ + s)) -
        Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ - s)) ≤
      2 * (d : ℝ) * (2 * δ) ^ (d - 1) *
        Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hsub_nn : 0 ≤ δ - s := sub_nonneg.mpr hsδ
  have hadd_nn : 0 ≤ δ + s := by linarith
  have hv_add : Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ + s)) =
      (δ + s) ^ d * Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.real_def, Measure.addHaar_ball volume 0 hadd_nn, hfin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hadd_nn d), ← Measure.real_def]
  have hv_sub : Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ - s)) =
      (δ - s) ^ d * Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.real_def, Measure.addHaar_ball volume 0 hsub_nn, hfin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hsub_nn d), ← Measure.real_def]
  have hpow : (δ + s) ^ d - (δ - s) ^ d ≤ 2 * (d : ℝ) * (2 * δ) ^ (d - 1) * s := by
    calc (δ + s) ^ d - (δ - s) ^ d
        ≤ (d : ℝ) * ((δ + s) - (δ - s)) * (δ + s) ^ (d - 1) :=
          pow_sub_pow_le hsub_nn (by linarith) (Nat.pos_of_ne_zero (NeZero.ne d))
      _ = 2 * (d : ℝ) * s * (δ + s) ^ (d - 1) := by ring
      _ ≤ 2 * (d : ℝ) * s * (2 * δ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hadd_nn (by linarith) (d - 1))
            (by positivity)
      _ = 2 * (d : ℝ) * (2 * δ) ^ (d - 1) * s := by ring
  rw [hv_add, hv_sub, ← sub_mul]
  exact (mul_le_mul_of_nonneg_right hpow measureReal_nonneg).trans_eq (by ring)

/-- Explicit $O(s)$ volume bound for the spherical annulus
$B_{\delta + s}(x) \setminus B_{\delta - s}(x)$ in dimension $d \ge 1$. -/
theorem volume_real_ball_diff_ball_le {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {δ s : ℝ} (hδ : 0 < δ) (hs0 : 0 ≤ s) (hsδ : s ≤ δ) :
    Measure.real volume (Metric.ball x (δ + s) \ Metric.ball x (δ - s)) ≤
      2 * (d : ℝ) * (2 * δ) ^ (d - 1) *
        Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  rw [measureReal_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball
    measure_ball_lt_top.ne]
  have hc1 : Measure.real volume (Metric.ball x (δ + s)) =
      Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ + s)) := by
    rw [Measure.real_def, Measure.addHaar_ball_center volume x, ← Measure.real_def]
  have hc2 : Measure.real volume (Metric.ball x (δ - s)) =
      Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ - s)) := by
    rw [Measure.real_def, Measure.addHaar_ball_center volume x, ← Measure.real_def]
  rw [hc1, hc2]
  exact volume_real_ball_add_sub_ball_sub_le hδ hs0 hsδ

/-- Uniform lower bound $\mathrm{vol}(\Omega \cap B_\delta(x)) \ge c > 0$ for all $x \in \Omega$
whenever $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) satisfies the interior cone condition and
$\delta > 0$. -/
theorem exists_volume_inter_ball_ge_of_hasInteriorConeCondition {d : ℕ} [NeZero d]
    {R θ δ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hcone : Metric.HasInteriorConeCondition R θ Ω) (hδ : 0 < δ) :
    ∃ c > 0, ∀ x ∈ Ω, c ≤ Measure.real volume (Ω ∩ Metric.ball x δ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  obtain ⟨hR, hθ, hΩ_cone⟩ := Metric.hasInteriorConeCondition_iff.mp hcone
  set r₀ := min R (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min hR (by positivity)
  have hcos_lt : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hθ.2, Real.pi_pos]) hθ.1
  set ρ := (r₀ / 4) * (1 - Real.cos θ)
  have hρ_pos : 0 < ρ := mul_pos (by positivity) (sub_pos.mpr hcos_lt)
  have hc_pos : 0 < Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hρ_pos).ne' measure_ball_lt_top.ne
  refine ⟨Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ), hc_pos, fun x hx ↦ ?_⟩
  obtain ⟨ξ, hξ, hcone_sub⟩ := hΩ_cone x hx
  have hinscr : Metric.ball (x + (r₀ / 2) • ξ) ρ ⊆ Ω ∩ Metric.ball x δ := by
    have h1 : Metric.ball (x + (r₀ / 2) • ξ) ρ ⊆ Metric.euclideanCone x ξ θ r₀ :=
      Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_euclideanCone x hr₀_pos hθ hξ)
    have h2 : Metric.euclideanCone x ξ θ r₀ ⊆ Ω :=
      (Metric.euclideanCone_mono_radius x ξ θ (min_le_left _ _)).trans hcone_sub
    have h3 : Metric.euclideanCone x ξ θ r₀ ⊆ Metric.ball x δ :=
      (Metric.euclideanCone_subset_closedBall x ξ θ r₀).trans
        (Metric.closedBall_subset_ball (by linarith [min_le_right R (δ / 2)]))
    exact subset_inter (h1.trans h2) (h1.trans h3)
  have hfin : volume (Ω ∩ Metric.ball x δ) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  rw [Measure.real_def, ← Measure.addHaar_ball_center volume (x + (r₀ / 2) • ξ) ρ,
    Measure.real_def]
  exact ENNReal.toReal_mono hfin (measure_mono hinscr)

end Papers.arxiv_2610_13355
