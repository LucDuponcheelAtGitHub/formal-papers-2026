module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.PDE.DirichletSemigroup.BoundarySemigroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_06681.DispersalOperator
public import Papers.arxiv_2601_06681.FunctionSpaces
public import Papers.arxiv_2601_06681.KineticStates
public import Papers.arxiv_2601_06681.LocalWellPosedness
public import Papers.arxiv_2601_06681.Semigroups
public import Papers.arxiv_2601_06681.WaterDuhamel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Nonnegativity, Invariant Region, and Global Well-Posedness (arXiv:2601.06681v2)

This module formalizes Section 2.2 of Tadej, Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`),
proved under standard Lean axioms:

- **Cone-preserving fixed point**: gauge-shifted Fubini identity on `DirichletC0Space`
  ($C_0(\Omega)$) preserving $0 \le v(x, t)$ on $\mathbb{R}^n$ and
  $0 \le w(x, t) \le R_1 := \max(\|w_0\|, A)$ on $\overline{\Omega}$ locally in time
  (`exists_cone_mildKlausmeierSolution`), propagated to arbitrary $[0, T]$ by Grönwall
  uniqueness (`nonneg_and_water_le_of_isMildKlausmeierSolution`).
- **Logistic upper-bound comparison**: pointwise comparison
  $v(x, t) \le \nu(t) \le B / R_1$ against the logistic ODE upper bound
  (`le_logisticUpperBound_of_isMildKlausmeierSolution`).
- **Invariant region and global mild solutions**: forward invariance of
  $[0, B / R_1] \times [0, R_1]$ (`mem_invariantRegion_of_isMildKlausmeierSolution`) and
  global-in-time $[0, \infty)$ existence and uniqueness with
  $v \in C^1([0, \infty), C_{0,\Omega}(\mathbb{R}^n))$
  (`exists_unique_global_mildKlausmeierSolution`).

## Main declarations

- `coneStepTime`, `coneStepTime_pos`, `exists_cone_mildKlausmeierSolution`
- `nonneg_and_water_le_of_isMildKlausmeierSolution`
- `le_logisticUpperBound_of_isMildKlausmeierSolution`
- `mem_invariantRegion_of_isMildKlausmeierSolution`
- `exists_unique_global_mildKlausmeierSolution`

## Source correspondence

- `main.tex` Section 2.2 (`\label{thm:Non-negativity}`).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Real Topology

namespace Papers.arxiv_2601_06681

open TauCeti.Semigroups
open TauCeti.PDE

/-! ### Gauge-shifted water Duhamel, nonnegativity, logistic bound, global solutions -/

section GlobalWellPosedness

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0}

private theorem continuous_contractionSemigroup_realOperator {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X) :
    Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro ⟨r₀, x₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc1 : Continuous (fun p : ℝ × X ↦ ‖p.2 - x₀‖) := (continuous_snd.sub continuous_const).norm
  have hc2 : Continuous (fun p : ℝ × X ↦ ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖) :=
    (((S.continuous_realOperator_apply x₀).comp continuous_fst).sub continuous_const).norm
  have h0 : Tendsto
      (fun p : ℝ × X ↦ ‖p.2 - x₀‖ + ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖)
      (𝓝 (r₀, x₀)) (𝓝 0) := by
    simpa only [sub_self, norm_zero, add_zero] using
      (hc1.continuousAt (x := (r₀, x₀))).tendsto.add (hc2.continuousAt (x := (r₀, x₀))).tendsto
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) h0
  calc ‖S.realOperator p.1 p.2 - S.realOperator r₀ x₀‖
      = ‖S.realOperator p.1 (p.2 - x₀) + (S.realOperator p.1 x₀ - S.realOperator r₀ x₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖p.2 - x₀‖ + ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖ :=
        (norm_add_le _ _).trans (add_le_add (((S.realOperator p.1).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real p.1))) le_rfl)

private def picardClamp {T : ℝ} (hT : 0 < T) (s : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min s T), le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

private theorem continuous_picardClamp {T : ℝ} (hT : 0 < T) : Continuous (picardClamp hT) :=
  Continuous.subtype_mk
    ((continuous_const (y := (0 : ℝ))).max ((continuous_id (X := ℝ)).min continuous_const)) _

private theorem picardClamp_eq {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    picardClamp hT s = ⟨s, hs⟩ := by
  ext; dsimp [picardClamp]; rw [min_eq_left hs.2, max_eq_right hs.1]

private theorem semigroup_smul_add_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ContractionSemigroup X) {a b c d e f : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : a + b = e) (h2 : c + d = f) (u : X) :
    (Real.exp a • S c.toNNReal) (Real.exp b • S d.toNNReal u) = Real.exp e • S f.toNNReal u := by
  have hadd := S.toStronglyContinuousSemigroup.map_add c.toNNReal d.toNNReal
  rw [← Real.toNNReal_add hc hd] at hadd
  have hadd' : S c.toNNReal (S d.toNNReal u) = S (c + d).toNNReal u := by
    simpa only [ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ContinuousLinearMap.comp_apply] using (congrArg (fun T ↦ T u) hadd).symm
  rw [smul_apply, map_smul, smul_smul, ← Real.exp_add, h1, hadd', h2]

private theorem intervalIntegrable_contractionSemigroup {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {a b t : ℝ} (hab : a ≤ b) {g : ℝ → X} (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun s ↦ S.realOperator (t - s) (g s)) volume a b :=
  ((continuous_contractionSemigroup_realOperator S).comp_continuousOn
    ((continuousOn_const.sub continuousOn_id).prodMk hg)).intervalIntegrable_of_Icc hab

private theorem intervalIntegrable_dirichletExp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {κ d_w a b t : ℝ} (hab : a ≤ b) {g : ℝ → X} (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun s ↦ Real.exp (-(κ * (t - s))) • S (d_w * (t - s)).toNNReal (g s))
      volume a b := by
  have hc : ContinuousOn (fun s ↦ Real.exp (-(κ * (t - s))) • S.realOperator (d_w * (t - s)) (g s))
      (Set.Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id)).neg).continuousOn.smul
      ((continuous_contractionSemigroup_realOperator S).comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).prodMk hg))
  refine (hc.congr fun s _ ↦ ?_).intervalIntegrable_of_Icc hab
  rw [S.toStronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]

private theorem norm_contractionSemigroup_duhamel_sub_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {t : ℝ} (ht : 0 ≤ t) (v₁₀ v₂₀ : X) {g₁ g₂ : ℝ → X}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 t)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 t))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 t))
    (hbd : ∀ s ∈ Set.Icc 0 t, ‖g₁ s - g₂ s‖ ≤ u s) :
    ‖(S.realOperator t v₁₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₁ s)) -
        (S.realOperator t v₂₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₂ s))‖ ≤
      ‖v₁₀ - v₂₀‖ + ∫ s in (0 : ℝ)..t, u s := by
  have hint1 := intervalIntegrable_contractionSemigroup S (t := t) ht hg₁
  have hint2 := intervalIntegrable_contractionSemigroup S (t := t) ht hg₂
  have h1 : ‖S.realOperator t v₁₀ - S.realOperator t v₂₀‖ ≤ ‖v₁₀ - v₂₀‖ := by
    rw [← map_sub]; exact ((S.realOperator t).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real t))
  have hn_int : IntervalIntegrable
      (fun s ↦ ‖S.realOperator (t - s) (g₁ s) - S.realOperator (t - s) (g₂ s)‖) volume 0 t :=
    (((continuous_contractionSemigroup_realOperator S).comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk hg₁)).sub
      ((continuous_contractionSemigroup_realOperator S).comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).prodMk hg₂))).norm.intervalIntegrable_of_Icc ht
  have h2 : ‖∫ s in (0 : ℝ)..t, (S.realOperator (t - s) (g₁ s) - S.realOperator (t - s) (g₂ s))‖ ≤
      ∫ s in (0 : ℝ)..t, u s :=
    (intervalIntegral.norm_integral_le_integral_norm ht).trans <|
      intervalIntegral.integral_mono_on ht hn_int (hu.intervalIntegrable_of_Icc ht) fun s hs ↦ by
        rw [← map_sub]; exact ((S.realOperator (t - s)).le_opNorm _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real _)).trans (hbd s hs))
  calc ‖(S.realOperator t v₁₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₁ s)) -
          (S.realOperator t v₂₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₂ s))‖
      = ‖(S.realOperator t v₁₀ - S.realOperator t v₂₀) +
          ((∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₁ s)) -
            ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g₂ s))‖ := by congr 1; abel
    _ = ‖(S.realOperator t v₁₀ - S.realOperator t v₂₀) +
          ∫ s in (0 : ℝ)..t, (S.realOperator (t - s) (g₁ s) - S.realOperator (t - s) (g₂ s))‖ := by
        rw [intervalIntegral.integral_sub hint1 hint2]
    _ ≤ ‖v₁₀ - v₂₀‖ + ∫ s in (0 : ℝ)..t, u s := (norm_add_le _ _).trans (add_le_add h1 h2)

private theorem norm_contractionSemigroup_duhamel_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {t : ℝ} (ht : 0 ≤ t) (v₀ : X) {g : ℝ → X} (hg : ContinuousOn g (Set.Icc 0 t))
    (L : ℝ) (hbd : ∀ s ∈ Set.Icc 0 t, ‖g s‖ ≤ L) :
    ‖S.realOperator t v₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g s)‖ ≤ ‖v₀‖ + t * L := by
  have hsub := norm_contractionSemigroup_duhamel_sub_le S ht v₀ 0 hg
    (continuousOn_const (c := (0 : X))) (continuousOn_const (c := L))
    (fun s hs ↦ show ‖g s - (0 : X)‖ ≤ L from by simpa only [sub_zero] using hbd s hs)
  simpa only [map_zero, intervalIntegral.integral_zero, add_zero, sub_zero,
    intervalIntegral.integral_const, smul_eq_mul] using hsub

private theorem norm_waterDuhamel_sub_integral_le (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₁₀ w₂₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g₁ g₂ : ℝ → CZeroOmega Ω}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 t))
    (hbd : ∀ s ∈ Set.Icc 0 t, ‖g₁ s - g₂ s‖ ≤ u s) :
    ‖waterDuhamel hα hα1 hΩ hd_w hT w₁₀ hg₁ t - waterDuhamel hα hα1 hΩ hd_w hT w₂₀ hg₂ t‖ ≤
      ‖w₁₀ - w₂₀‖ + ∫ s in (0 : ℝ)..t, u s := by
  have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.mul
      (((hg₁.mono (Set.Icc_subset_Icc_right ht.2)).sub
        (hg₂.mono (Set.Icc_subset_Icc_right ht.2))).norm)).intervalIntegrable_of_Icc ht.1
  exact (norm_waterDuhamel_sub_le hα hα1 hΩ hd_w hT w₁₀ w₂₀ hg₁ hg₂ ht).trans <| add_le_add
    (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [ht.1])))
    (intervalIntegral.integral_mono_on ht.1 hint1 (hu.intervalIntegrable_of_Icc ht.1) fun s hs ↦
      (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith [hs.2]))).trans (hbd s hs))

private abbrev PicardSpace (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T : ℝ) :=
  BoundedContinuousFunction (Set.Icc (0 : ℝ) T)
    (CZeroOmega Ω × DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))

private def picardU {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) (s : ℝ) : CZeroOmega Ω := (f (picardClamp hT s)).1

private def picardZ {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) (s : ℝ) : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  (f (picardClamp hT s)).2

private theorem continuous_picardU {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) : Continuous (picardU hT f) :=
  continuous_fst.comp (f.continuous.comp (continuous_picardClamp hT))

private theorem continuous_picardZ {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) : Continuous (picardZ hT f) :=
  continuous_snd.comp (f.continuous.comp (continuous_picardClamp hT))

private def picardFv {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) (s : ℝ) : CZeroOmega Ω :=
  ((picardU hT f s).mul (picardU hT f s)).mul (dirichletC0ToCZeroOmega Ω (picardZ hT f s))

private theorem continuousOn_picardFv {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) (f : PicardSpace Ω T) : ContinuousOn (picardFv hT f) (Set.Icc 0 T) :=
  continuousOn_cZeroOmega_mul (continuousOn_cZeroOmega_mul (continuous_picardU hT f).continuousOn
    (continuous_picardU hT f).continuousOn)
    ((dirichletC0ToCZeroOmega Ω).continuous.comp_continuousOn
      (continuous_picardZ hT f).continuousOn)

private theorem picardU_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) (s : ℝ) : picardU hT f s = (f (picardClamp hT s)).1 := rfl

private theorem picardZ_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (f : PicardSpace Ω T) (s : ℝ) : picardZ hT f s = (f (picardClamp hT s)).2 := rfl

private theorem picard_dispersal_dist_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {T t L d : ℝ} (ht : t ∈ Set.Icc 0 T) (hTL : T * L ≤ 1 / 2) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (v₀ : X) {F₁ F₂ : ℝ → X} (hF₁ : ContinuousOn F₁ (Set.Icc 0 T))
    (hF₂ : ContinuousOn F₂ (Set.Icc 0 T)) (hbd : ∀ s ∈ Set.Icc 0 T, ‖F₁ s - F₂ s‖ ≤ L * d) :
    dist (S.realOperator t v₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F₁ s))
        (S.realOperator t v₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F₂ s)) ≤
      (1 / 2 : ℝ) * d := by
  rw [dist_eq_norm]
  have hle := norm_contractionSemigroup_duhamel_sub_le S ht.1 v₀ v₀
    (hF₁.mono (Set.Icc_subset_Icc_right ht.2)) (hF₂.mono (Set.Icc_subset_Icc_right ht.2))
    (continuousOn_const (c := L * d)) fun s hs ↦ hbd s ⟨hs.1, hs.2.trans ht.2⟩
  simp only [sub_self, norm_zero, zero_add, sub_zero, intervalIntegral.integral_const,
    smul_eq_mul] at hle
  calc _ ≤ t * (L * d) := hle
    _ ≤ T * (L * d) := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hL hd)
    _ = (T * L) * d := by ring
    _ ≤ (1 / 2 : ℝ) * d := mul_le_mul_of_nonneg_right hTL hd

private theorem picard_water_exp_dist_le (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {μ t L d : ℝ} (hμ : 0 ≤ μ) (ht : t ∈ Set.Icc 0 T) (hTL : T * L ≤ 1 / 2) (hL : 0 ≤ L)
    (hd : 0 ≤ d) {H₁ H₂ : ℝ → CZeroOmega Ω}
    (hE₁ : ContinuousOn (fun s ↦ Real.exp (μ * s) • H₁ s) (Set.Icc 0 T))
    (hE₂ : ContinuousOn (fun s ↦ Real.exp (μ * s) • H₂ s) (Set.Icc 0 T))
    (hbd : ∀ s ∈ Set.Icc 0 T, ‖H₁ s - H₂ s‖ ≤ L * d) :
    dist (Real.exp (-μ * t) • waterDuhamel hα hα1 hΩ hd_w hT w₀ hE₁ t)
        (Real.exp (-μ * t) • waterDuhamel hα hα1 hΩ hd_w hT w₀ hE₂ t) ≤
      (1 / 2 : ℝ) * d := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hle := norm_waterDuhamel_sub_integral_le hα hα1 hΩ hd_w hT w₀ w₀ hE₁ hE₂ ht
    (continuousOn_const (c := Real.exp (μ * t) * (L * d))) fun s hs ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hμ))
        (hbd s ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg _) (Real.exp_nonneg _)
  simp only [sub_self, norm_zero, zero_add, sub_zero, intervalIntegral.integral_const,
    smul_eq_mul] at hle
  calc Real.exp (-μ * t) *
        ‖waterDuhamel hα hα1 hΩ hd_w hT w₀ hE₁ t - waterDuhamel hα hα1 hΩ hd_w hT w₀ hE₂ t‖
      ≤ Real.exp (-μ * t) * (t * (Real.exp (μ * t) * (L * d))) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    _ = (Real.exp (-μ * t) * Real.exp (μ * t)) * (t * (L * d)) := by ring
    _ = t * (L * d) := by
        rw [← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ T * (L * d) := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hL hd)
    _ = (T * L) * d := by ring
    _ ≤ (1 / 2 : ℝ) * d := mul_le_mul_of_nonneg_right hTL hd


private theorem contractionSemigroup_fubini_shift {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X)
    {d_w t μ : ℝ} (hd_w : 0 ≤ d_w) (ht : 0 < t) (hμ : 0 ≤ μ) (Z₀ : X) {G W : ℝ → X}
    (hG_cont : ContinuousOn G (Set.Icc 0 t)) (hW_cont : ContinuousOn W (Set.Icc 0 t))
    (hW_eq : ∀ s ∈ Set.Icc 0 t, W s = Real.exp (-s) • S (d_w * s).toNNReal Z₀ +
      ∫ r in (0 : ℝ)..s, Real.exp (-(s - r)) • S (d_w * (s - r)).toNNReal (G r)) :
    W t = Real.exp (-((μ + 1) * t)) • S (d_w * t).toNNReal Z₀ +
      ∫ s in (0 : ℝ)..t, Real.exp (-((μ + 1) * (t - s))) •
        S (d_w * (t - s)).toNNReal (μ • W s + G s) := by
  let A₁ : ℝ → X := fun s ↦ Real.exp (-s) • S (d_w * s).toNNReal Z₀
  let A₂ : ℝ → X := fun s ↦ W s - A₁ s
  have hA₁_cont : ContinuousOn A₁ (Set.Icc 0 t) := by
    have hc : ContinuousOn (fun s ↦ Real.exp (-s) • S.realOperator (d_w * s) Z₀) (Set.Icc 0 t) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.smul
        ((continuous_contractionSemigroup_realOperator S).comp_continuousOn
          ((continuousOn_const.mul continuousOn_id).prodMk continuousOn_const))
    refine hc.congr fun s _ ↦ ?_
    dsimp only [A₁]; rw [S.toStronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  have hA₂_cont : ContinuousOn A₂ (Set.Icc 0 t) := hW_cont.sub hA₁_cont
  have hA₂_eq : ∀ s ∈ Set.Icc 0 t,
      A₂ s = ∫ r in (0 : ℝ)..s, Real.exp (-(s - r)) • S (d_w * (s - r)).toNNReal (G r) :=
    fun s hs ↦ by dsimp only [A₂, A₁]; rw [hW_eq s hs, add_sub_cancel_left]
  have h_split : ∀ s ∈ Set.Icc 0 t,
      Real.exp (-((μ + 1) * (t - s))) • S (d_w * (t - s)).toNNReal (μ • W s + G s) =
        (Real.exp (-((μ + 1) * (t - s))) * μ) • S (d_w * (t - s)).toNNReal (A₁ s) +
          (Real.exp (-((μ + 1) * (t - s))) * μ) • S (d_w * (t - s)).toNNReal (A₂ s) +
          Real.exp (-((μ + 1) * (t - s))) • S (d_w * (t - s)).toNNReal (G s) := fun s _ ↦ by
    have hW_sp : W s = A₁ s + A₂ s := by dsimp [A₂]; abel
    rw [hW_sp, map_add, map_smul, smul_add, map_add, smul_add, smul_add, smul_smul, smul_smul]
  have hi_1 : IntervalIntegrable (fun s ↦ (Real.exp (-((μ + 1) * (t - s))) * μ) •
      S (d_w * (t - s)).toNNReal (A₁ s)) volume 0 t :=
    ((intervalIntegrable_dirichletExp S (κ := μ + 1) (d_w := d_w) (t := t) ht.le
      hA₁_cont).smul μ).congr fun s _ ↦ by rw [Pi.smul_apply, smul_smul, mul_comm μ _]
  have hi_2 : IntervalIntegrable (fun s ↦ (Real.exp (-((μ + 1) * (t - s))) * μ) •
      S (d_w * (t - s)).toNNReal (A₂ s)) volume 0 t :=
    ((intervalIntegrable_dirichletExp S (κ := μ + 1) (d_w := d_w) (t := t) ht.le
      hA₂_cont).smul μ).congr fun s _ ↦ by rw [Pi.smul_apply, smul_smul, mul_comm μ _]
  have hi_3 : IntervalIntegrable (fun s ↦ Real.exp (-((μ + 1) * (t - s))) •
      S (d_w * (t - s)).toNNReal (G s)) volume 0 t :=
    intervalIntegrable_dirichletExp S (κ := μ + 1) (d_w := d_w) (t := t) ht.le hG_cont
  have hI₁ : ∫ s in (0 : ℝ)..t, (Real.exp (-((μ + 1) * (t - s))) * μ) •
        S (d_w * (t - s)).toNNReal (A₁ s) =
      A₁ t - Real.exp (-((μ + 1) * t)) • S (d_w * t).toNNReal Z₀ := by
    have hcongr : ∫ s in (0 : ℝ)..t, (Real.exp (-((μ + 1) * (t - s))) * μ) •
          S (d_w * (t - s)).toNNReal (A₁ s) =
        ∫ s in (0 : ℝ)..t, (μ * Real.exp (-μ * (t - s))) • A₁ t := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.le] at hs
      have hstep := semigroup_smul_add_step S (mul_nonneg hd_w (sub_nonneg.mpr hs.2))
        (mul_nonneg hd_w hs.1) (show -((μ + 1) * (t - s)) + -s = -μ * (t - s) + -t by ring)
        (show d_w * (t - s) + d_w * s = d_w * t by ring) Z₀
      calc (Real.exp (-((μ + 1) * (t - s))) * μ) • S (d_w * (t - s)).toNNReal (A₁ s)
          = μ • ((Real.exp (-((μ + 1) * (t - s))) • S (d_w * (t - s)).toNNReal) (A₁ s)) := by
            rw [mul_comm, ← smul_smul]; rfl
        _ = μ • (Real.exp (-μ * (t - s) + -t) • S (d_w * t).toNNReal Z₀) := by rw [hstep]
        _ = (μ * Real.exp (-μ * (t - s))) • A₁ t := by
            dsimp only [A₁]; rw [Real.exp_add, ← smul_smul, smul_smul]
    rw [hcongr, intervalIntegral.integral_smul_const, intervalIntegral_exp_mul_eq μ t 0 t,
      sub_self, sub_zero, mul_zero, Real.exp_zero, sub_smul, one_smul]
    congr 1; dsimp only [A₁]
    rw [smul_smul, ← Real.exp_add, show -μ * t + -t = -((μ + 1) * t) by ring]
  let H : ℝ → X := fun r ↦ Real.exp (-(t - r)) • S (d_w * (t - r)).toNNReal (G r)
  have hH_cont : ContinuousOn H (Set.Icc 0 t) := by
    have hc : ContinuousOn (fun r ↦ Real.exp (-(t - r)) • S.realOperator (d_w * (t - r)) (G r))
        (Set.Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.smul
        ((continuous_contractionSemigroup_realOperator S).comp_continuousOn
          ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).prodMk hG_cont))
    refine hc.congr fun r _ ↦ ?_
    dsimp only [H]; rw [S.toStronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  have hI₂ : ∫ s in (0 : ℝ)..t, (Real.exp (-((μ + 1) * (t - s))) * μ) •
        S (d_w * (t - s)).toNNReal (A₂ s) =
      A₂ t - ∫ r in (0 : ℝ)..t, Real.exp (-((μ + 1) * (t - r))) • S (d_w * (t - r)).toNNReal
        (G r) := by
    have hinner : ∀ s ∈ Set.Icc 0 t,
        (Real.exp (-((μ + 1) * (t - s))) * μ) • S (d_w * (t - s)).toNNReal (A₂ s) =
          ∫ r in (0 : ℝ)..s, (μ * Real.exp (-μ * (t - s))) • H r := fun s hs ↦ by
      let Ls : X →L[ℝ] X := (Real.exp (-((μ + 1) * (t - s))) * μ) • S (d_w * (t - s)).toNNReal
      have hiG : IntervalIntegrable (fun r ↦ Real.exp (-(s - r)) •
            S (d_w * (s - r)).toNNReal (G r)) volume 0 s := by
        simpa only [one_mul] using intervalIntegrable_dirichletExp S (κ := 1) (d_w := d_w)
          (t := s) hs.1 (hG_cont.mono (Set.Icc_subset_Icc_right hs.2))
      change Ls (A₂ s) = _
      rw [hA₂_eq s hs, ← Ls.intervalIntegral_comp_comm hiG]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hs.1] at hr; dsimp only [Ls]
      have hstep := semigroup_smul_add_step S (mul_nonneg hd_w (sub_nonneg.mpr hs.2))
        (mul_nonneg hd_w (sub_nonneg.mpr hr.2))
        (show -((μ + 1) * (t - s)) + -(s - r) = -μ * (t - s) + -(t - r) by ring)
        (show d_w * (t - s) + d_w * (s - r) = d_w * (t - r) by ring) (G r)
      calc ((Real.exp (-((μ + 1) * (t - s))) * μ) • S (d_w * (t - s)).toNNReal)
            (Real.exp (-(s - r)) • S (d_w * (s - r)).toNNReal (G r))
          = μ • ((Real.exp (-((μ + 1) * (t - s))) • S (d_w * (t - s)).toNNReal)
              (Real.exp (-(s - r)) • S (d_w * (s - r)).toNNReal (G r))) := by
            rw [smul_apply, mul_comm, ← smul_smul, smul_apply]
        _ = μ • (Real.exp (-μ * (t - s) + -(t - r)) • S (d_w * (t - r)).toNNReal (G r)) := by
            rw [hstep]
        _ = (μ * Real.exp (-μ * (t - s))) • H r := by
            dsimp only [H]; rw [Real.exp_add, ← smul_smul, smul_smul]
    let H_ext : ℝ → X := fun r ↦ H (picardClamp ht r).1
    have hH_ext_cont : Continuous H_ext := hH_cont.comp_continuous
      (continuous_subtype_val.comp (continuous_picardClamp ht)) fun r ↦ (picardClamp ht r).2
    have hH_ext_eq : ∀ r ∈ Set.Icc 0 t, H_ext r = H r := fun r hr ↦ by
      dsimp only [H_ext]; rw [picardClamp_eq ht hr]
    obtain ⟨C_H, hCH⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
    let K : ℝ → ℝ → X := fun s r ↦ if r ≤ s then (μ * Real.exp (-μ * (t - s))) • H_ext r else 0
    have _inst : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
    have hK_int : Integrable (Function.uncurry K)
        ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) := by
      have hm : AEStronglyMeasurable (Function.uncurry K)
          ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) := by
        have h_ind : Function.uncurry K = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
            (fun p ↦ (μ * Real.exp (-μ * (t - p.1))) • H_ext p.2) := by
          ext ⟨s, r⟩; simp [K, Set.indicator_apply]
        rw [h_ind]
        exact (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_fst)))).smul
          (hH_ext_cont.comp continuous_snd)).stronglyMeasurable.indicator
          (isClosed_le continuous_snd continuous_fst).measurableSet).aestronglyMeasurable
      have hK_ae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc 0 t)).prod
          (volume.restrict (Set.Ioc 0 t))), ‖K p.1 p.2‖ ≤ μ * max C_H 0 := by
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        rcases p with ⟨s, r⟩; rcases hp with ⟨hs, hr⟩; dsimp only [K]
        split_ifs with hle
        · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hμ (Real.exp_nonneg _))]
          have hexp : μ * Real.exp (-μ * (t - s)) ≤ μ := mul_le_of_le_one_right hμ
            (Real.exp_le_one_iff.mpr
              (by rw [neg_mul, neg_nonpos]; exact mul_nonneg hμ (by linarith [hs.2])))
          have hHb : ‖H_ext r‖ ≤ max C_H 0 := by
            rw [hH_ext_eq r ⟨hr.1.le, hr.2⟩]
            exact (hCH r ⟨hr.1.le, hr.2⟩).trans (le_max_left _ _)
          exact mul_le_mul hexp hHb (norm_nonneg _) hμ
        · simpa only [norm_zero] using mul_nonneg hμ (le_max_right C_H 0)
      exact Integrable.of_bound hm (μ * max C_H 0) hK_ae
    have hswap := MeasureTheory.integral_integral_swap hK_int
    have hLHS : ∫ s in Set.Ioc 0 t, ∫ r in Set.Ioc 0 t, K s r =
        ∫ s in (0 : ℝ)..t, (Real.exp (-((μ + 1) * (t - s))) * μ) •
          S (d_w * (t - s)).toNNReal (A₂ s) := by
      rw [intervalIntegral.integral_of_le ht.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [hinner s ⟨hs.1.le, hs.2⟩, intervalIntegral.integral_of_le hs.1.le]
      have hK_eq : (fun r ↦ K s r) =
          (Set.Iic s).indicator (fun r ↦ (μ * Real.exp (-μ * (t - s))) • H_ext r) := by
        ext r; simp [K, Set.indicator_apply]
      rw [hK_eq, setIntegral_indicator measurableSet_Iic,
        show Set.Ioc 0 t ∩ Set.Iic s = Set.Ioc 0 s by
          ext r; exact ⟨fun ⟨hr, hrs⟩ ↦ ⟨hr.1, hrs⟩, fun hr ↦ ⟨⟨hr.1, hr.2.trans hs.2⟩, hr.2⟩⟩]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [hH_ext_eq r ⟨hr.1.le, hr.2.trans hs.2⟩]
    have hRHS : ∫ r in Set.Ioc 0 t, ∫ s in Set.Ioc 0 t, K s r =
        A₂ t - ∫ r in (0 : ℝ)..t, Real.exp (-((μ + 1) * (t - r))) • S (d_w * (t - r)).toNNReal
          (G r) := by
      have h_in : ∀ r ∈ Set.Ioc 0 t, ∫ s in Set.Ioc 0 t, K s r =
          H r - Real.exp (-μ * (t - r)) • H r := fun r hr ↦ by
        have hK_eq : (fun s ↦ K s r) =
            (Set.Ici r).indicator (fun s ↦ (μ * Real.exp (-μ * (t - s))) • H_ext r) := by
          ext s; simp [K, Set.indicator_apply]
        have hae : (Set.Ioc 0 t ∩ Set.Ici r : Set ℝ) =ᵐ[volume] Set.Ioc r t := by
          refine MeasureTheory.ae_iff.mpr (measure_mono_null (fun s hs ↦ ?_) (measure_singleton r))
          by_contra hne; apply hs; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨lt_of_le_of_ne h3 (Ne.symm hne), h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨hr.1.trans h1, h2⟩, h1.le⟩⟩
        rw [hK_eq, setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hae,
          ← intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_smul_const,
          hH_ext_eq r ⟨hr.1.le, hr.2⟩, intervalIntegral_exp_mul_eq μ t r t,
          sub_self, mul_zero, Real.exp_zero, sub_smul, one_smul]
      have hH_int : IntervalIntegrable (fun r ↦ H r) volume 0 t :=
        hH_cont.intervalIntegrable_of_Icc ht.le
      have h_sub_int : IntervalIntegrable (fun r ↦ Real.exp (-μ * (t - r)) • H r) volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).continuousOn.smul
          hH_cont).intervalIntegrable_of_Icc ht.le
      rw [setIntegral_congr_fun measurableSet_Ioc h_in, ← intervalIntegral.integral_of_le ht.le,
        hA₂_eq t ⟨ht.le, le_rfl⟩]
      have hcongr_G : ∫ r in (0 : ℝ)..t, Real.exp (-((μ + 1) * (t - r))) •
            S (d_w * (t - r)).toNNReal (G r) =
          ∫ r in (0 : ℝ)..t, Real.exp (-μ * (t - r)) • H r :=
        intervalIntegral.integral_congr fun r _ ↦ by
          dsimp only [H]; rw [smul_smul, ← Real.exp_add,
            show -μ * (t - r) + -(t - r) = -((μ + 1) * (t - r)) by ring]
      rw [hcongr_G, intervalIntegral.integral_sub hH_int h_sub_int]
    rw [← hLHS, hswap, hRHS]
  have hcongr : ∫ s in (0 : ℝ)..t, Real.exp (-((μ + 1) * (t - s))) •
        S (d_w * (t - s)).toNNReal (μ • W s + G s) =
      ∫ s in (0 : ℝ)..t, ((Real.exp (-((μ + 1) * (t - s))) * μ) •
          S (d_w * (t - s)).toNNReal (A₁ s) +
        (Real.exp (-((μ + 1) * (t - s))) * μ) • S (d_w * (t - s)).toNNReal (A₂ s) +
        Real.exp (-((μ + 1) * (t - s))) • S (d_w * (t - s)).toNNReal (G s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.le] at hs; exact h_split s hs
  rw [hcongr, intervalIntegral.integral_add (hi_1.add hi_2) hi_3,
    intervalIntegral.integral_add hi_1 hi_2, hI₁, hI₂]
  dsimp only [A₂]; abel

private theorem toLp_one_waterDuhamel_eq_shifted (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T μ : ℝ} (hd_w : 0 < d_w) (hT : 0 < T) (hμ : 0 ≤ μ)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    dirichletC0ToL1 hΩ.isBounded (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t) =
      Real.exp (-((μ + 1) * t)) • dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (d_w * t).toNNReal
          (dirichletC0ToL1 hΩ.isBounded w₀) +
        ∫ s in (0 : ℝ)..t, Real.exp (-((μ + 1) * (t - s))) •
          dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (d_w * (t - s)).toNNReal
            (CZeroOmega.toLp Ω 1 hΩ.isBounded
              (μ • dirichletC0ToCZeroOmega Ω (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg s) +
                g s)) := by
  have hfub := contractionSemigroup_fubini_shift (dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded)
    hd_w.le ht.1 hμ (dirichletC0ToL1 hΩ.isBounded w₀)
    ((CZeroOmega.toLp Ω 1 hΩ.isBounded).continuous.comp_continuousOn
      (hg.mono (Set.Icc_subset_Icc_right ht.2)))
    ((dirichletC0ToL1 hΩ.isBounded).continuous.comp_continuousOn
      ((continuousOn_waterDuhamel hα hα1 hΩ hd_w hT w₀ hg).mono (Set.Icc_subset_Icc_right ht.2)))
    fun s hs ↦ toLp_one_waterDuhamel_Icc hα hα1 hΩ hd_w hT w₀ hg ⟨hs.1, hs.2.trans ht.2⟩
  refine hfub.trans (congrArg (_ + ·) (intervalIntegral.integral_congr fun s _ ↦ ?_))
  congr 1; dsimp only [Function.comp_def]
  have hlp : dirichletC0ToL1 hΩ.isBounded (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg s) =
      CZeroOmega.toLp Ω 1 hΩ.isBounded
        (dirichletC0ToCZeroOmega Ω (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg s)) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_dirichletC0ToL1 hΩ.isBounded
        (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg s),
      CZeroOmega.coeFn_toLp Ω 1 hΩ.isBounded
        (dirichletC0ToCZeroOmega Ω (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg s))] with x hx1 hx2
    exact hx1.trans hx2.symm
  rw [hlp, (CZeroOmega.toLp Ω 1 hΩ.isBounded).map_add, (CZeroOmega.toLp Ω 1 hΩ.isBounded).map_smul]

private theorem waterDuhamel_of_shifted_toLp (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T μ : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g gz : ℝ → CZeroOmega Ω} (hgz : ContinuousOn gz (Set.Icc 0 T))
    {z : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))} (hz0 : z 0 = w₀)
    (hsh : ∀ t ∈ Set.Ioc 0 T, dirichletC0ToL1 hΩ.isBounded (z t) =
      Real.exp (-((μ + 1) * t)) • dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (d_w * t).toNNReal
          (dirichletC0ToL1 hΩ.isBounded w₀) +
        ∫ s in (0 : ℝ)..t, Real.exp (-((μ + 1) * (t - s))) •
          dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (d_w * (t - s)).toNNReal
            (CZeroOmega.toLp Ω 1 hΩ.isBounded (μ • dirichletC0ToCZeroOmega Ω (z s) + g s)))
    (hgz_eq : ∀ s, gz s = Real.exp (μ * s) • (μ • dirichletC0ToCZeroOmega Ω (z s) + g s))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    z t = Real.exp (-μ * t) • waterDuhamel hα hα1 hΩ hd_w hT w₀ hgz t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hz0, waterDuhamel_zero]
  · apply dirichletC0ToL1_injective Ω.isOpen hΩ.isBounded
    have hwd := toLp_one_waterDuhamel hα hα1 hΩ hd_w hT w₀ hgz ⟨ht_pos, ht.2⟩
    rw [hsh t ⟨ht_pos, ht.2⟩, (dirichletC0ToL1 hΩ.isBounded).map_smul, hwd,
      smul_add, smul_smul, ← Real.exp_add,
      show -μ * t + -t = -((μ + 1) * t) by ring, ← intervalIntegral.integral_smul]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hgz_eq s, (CZeroOmega.toLp Ω 1 hΩ.isBounded).map_smul,
      (dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (d_w * (t - s)).toNNReal).map_smul,
      smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add,
      show -μ * t + -(t - s) + μ * s = -((μ + 1) * (t - s)) by ring]

private theorem waterDuhamel_eq_of_shifted_toLp (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T μ : ℝ} (hd_w : 0 < d_w) (hT : 0 < T) (hμ : 0 ≤ μ)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T))
    {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hw0 : w 0 = w₀)
    (hshift : ∀ t ∈ Set.Ioc 0 T,
      dirichletC0ToL1 hΩ.isBounded (w t) =
        Real.exp (-((μ + 1) * t)) • dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (d_w * t).toNNReal
            (dirichletC0ToL1 hΩ.isBounded w₀) +
          ∫ s in (0 : ℝ)..t, Real.exp (-((μ + 1) * (t - s))) •
            dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (d_w * (t - s)).toNNReal
              (CZeroOmega.toLp Ω 1 hΩ.isBounded
                (μ • dirichletC0ToCZeroOmega Ω (w s) + g s))) :
    ∀ t ∈ Set.Icc 0 T, w t = waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t := by
  set w' := waterDuhamel hα hα1 hΩ hd_w hT w₀ hg
  have hw'_cont : ContinuousOn w' (Set.Icc 0 T) := continuousOn_waterDuhamel hα hα1 hΩ hd_w hT w₀ hg
  set g₁ : ℝ → CZeroOmega Ω :=
    fun s ↦ Real.exp (μ * s) • (μ • dirichletC0ToCZeroOmega Ω (w s) + g s) with hg₁_def
  set g₂ : ℝ → CZeroOmega Ω :=
    fun s ↦ Real.exp (μ * s) • (μ • dirichletC0ToCZeroOmega Ω (w' s) + g s) with hg₂_def
  have hg₁_c : ContinuousOn g₁ (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (((continuousOn_const (c := μ)).smul
        ((dirichletC0ToCZeroOmega Ω).continuous.comp_continuousOn hw_cont)).add hg)
  have hg₂_c : ContinuousOn g₂ (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (((continuousOn_const (c := μ)).smul
        ((dirichletC0ToCZeroOmega Ω).continuous.comp_continuousOn hw'_cont)).add hg)
  have hw_rep : ∀ t ∈ Set.Icc 0 T,
      w t = Real.exp (-μ * t) • waterDuhamel hα hα1 hΩ hd_w hT w₀ hg₁_c t :=
    fun _ ht ↦ waterDuhamel_of_shifted_toLp hα hα1 hΩ hd_w hT w₀ hg₁_c hw0 hshift (fun _ ↦ rfl) ht
  have hw'_rep : ∀ t ∈ Set.Icc 0 T,
      w' t = Real.exp (-μ * t) • waterDuhamel hα hα1 hΩ hd_w hT w₀ hg₂_c t :=
    fun _ ht ↦ waterDuhamel_of_shifted_toLp hα hα1 hΩ hd_w hT w₀ hg₂_c
      (waterDuhamel_zero hα hα1 hΩ hd_w hT w₀ hg)
      (fun t ht ↦ toLp_one_waterDuhamel_eq_shifted hα hα1 hΩ hd_w hT hμ w₀ hg ht) (fun _ ↦ rfl) ht
  let u : ℝ → ℝ := fun t ↦ ‖w t - w' t‖
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := (hw_cont.sub hw'_cont).norm
  have hu_le : ∀ t ∈ Set.Icc 0 T, u t ≤ μ * ∫ s in (0 : ℝ)..t, u s := fun t ht ↦ by
    dsimp only [u]; rw [hw_rep t ht, hw'_rep t ht, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hwd := norm_waterDuhamel_sub_le hα hα1 hΩ hd_w hT w₀ w₀ hg₁_c hg₂_c ht
    rw [sub_self, norm_zero, mul_zero, zero_add] at hwd
    have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.mul
        (((hg₁_c.mono (Set.Icc_subset_Icc_right ht.2)).sub
          (hg₂_c.mono (Set.Icc_subset_Icc_right ht.2))).norm)).intervalIntegrable_of_Icc ht.1
    have hint2 : IntervalIntegrable (fun s ↦ Real.exp (μ * t) * (μ * ‖w s - w' s‖)) volume 0 t :=
      (continuousOn_const.mul (continuousOn_const.mul
        (hu_cont.mono (Set.Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1
    have hmono : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖ ≤
        Real.exp (μ * t) * (μ * ∫ s in (0 : ℝ)..t, ‖w s - w' s‖) := by
      have hm := intervalIntegral.integral_mono_on ht.1 hint1 hint2 fun s hs ↦ by
        have h_eq : g₁ s - g₂ s =
            (Real.exp (μ * s) * μ) • dirichletC0ToCZeroOmega Ω (w s - w' s) := by
          rw [hg₁_def, hg₂_def]
          dsimp only
          rw [← smul_sub, add_sub_add_right_eq_sub, ← smul_sub,
            ← (dirichletC0ToCZeroOmega Ω).map_sub (w s) (w' s), smul_smul]
        rw [h_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hμ),
          (dirichletC0ToCZeroOmega Ω).norm_map (w s - w' s)]
        have he1 : Real.exp (-(t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
        have he2 : Real.exp (μ * s) ≤ Real.exp (μ * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hμ)
        calc Real.exp (-(t - s)) * (Real.exp (μ * s) * μ * ‖w s - w' s‖)
            ≤ 1 * (Real.exp (μ * t) * μ * ‖w s - w' s‖) := mul_le_mul he1
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he2 hμ) (norm_nonneg _))
              (by positivity) zero_le_one
          _ = Real.exp (μ * t) * (μ * ‖w s - w' s‖) := by ring
      simpa only [intervalIntegral.integral_const_mul] using hm
    calc Real.exp (-μ * t) * ‖waterDuhamel hα hα1 hΩ hd_w hT w₀ hg₁_c t -
            waterDuhamel hα hα1 hΩ hd_w hT w₀ hg₂_c t‖
        ≤ Real.exp (-μ * t) * (Real.exp (μ * t) * (μ * ∫ s in (0 : ℝ)..t, ‖w s - w' s‖)) :=
          mul_le_mul_of_nonneg_left (hwd.trans hmono) (Real.exp_nonneg _)
      _ = μ * ∫ s in (0 : ℝ)..t, ‖w s - w' s‖ := by
          rw [← mul_assoc, ← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero, one_mul]
  have hu_zero := gronwall_zero_of_le_integral hT.le hμ hu_cont (fun _ _ ↦ norm_nonneg _) hu_le
  intro t ht; exact sub_eq_zero.mp (norm_eq_zero.mp (hu_zero t ht))

/-- Cone-preserving local existence horizon depending only on `M₀ ≥ ‖v₀‖` and `R₁ ≥ max ‖w₀‖ A`. -/
def coneStepTime (M₀ R₁ : ℝ) : ℝ :=
  1 / (2 * ((M₀ + 1) ^ 2 * R₁ + 2 * (M₀ + 1) ^ 2 + 2 * (M₀ + 1) * R₁ + 1))

/-- Positivity of the cone-preserving existence horizon `coneStepTime M₀ R₁` when `0 ≤ M₀` and
`0 ≤ R₁`. -/
theorem coneStepTime_pos {M₀ R₁ : ℝ} (hM₀ : 0 ≤ M₀) (hR₁ : 0 ≤ R₁) :
    0 < coneStepTime M₀ R₁ := by
  unfold coneStepTime; positivity

private theorem cone_h_sh_bounds {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M_u R₁ A : ℝ} (hA : 0 ≤ A) (hAR₁ : A ≤ R₁) {u : CZeroOmega Ω}
    {z : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hu_nn : ∀ x, 0 ≤ u x) (hu_b : ‖u‖ ≤ M_u) (hz_bd : ∀ x, 0 ≤ z x ∧ z x ≤ R₁) :
    ∀ x, 0 ≤ M_u ^ 2 * z.extendZero x - u x * u x * z.extendZero x +
        CZeroOmega.constIndicator Ω A x ∧
      M_u ^ 2 * z.extendZero x - u x * u x * z.extendZero x +
        CZeroOmega.constIndicator Ω A x ≤ (M_u ^ 2 + 1) * R₁ := by
  have hR₁ : 0 ≤ R₁ := hA.trans hAR₁
  have hz_ext_nn : ∀ x, 0 ≤ z.extendZero x :=
    (dirichletC0_nonneg_iff_extendZero Ω z).1 fun y ↦ (hz_bd y).1
  have hz_ext_le : ∀ x, z.extendZero x ≤ R₁ :=
    (dirichletC0_le_iff_extendZero Ω z hR₁).1 fun y ↦ (hz_bd y).2
  intro x
  have hux : |u x| ≤ M_u := (u.norm_apply_le x).trans hu_b
  have hux_sq : u x * u x ≤ M_u ^ 2 := by nlinarith [abs_le.mp hux]
  have hA_nn : 0 ≤ CZeroOmega.constIndicator Ω A x := by
    by_cases hx : x ∈ (Ω : Set _)
    · rw [CZeroOmega.constIndicator_apply_mem Ω A hx]; exact hA
    · rw [CZeroOmega.constIndicator_apply_notMem Ω A hx]
  have hA_le : CZeroOmega.constIndicator Ω A x ≤ R₁ := by
    by_cases hx : x ∈ (Ω : Set _)
    · rw [CZeroOmega.constIndicator_apply_mem Ω A hx]; exact hAR₁
    · rw [CZeroOmega.constIndicator_apply_notMem Ω A hx]; exact hR₁
  refine ⟨?_, ?_⟩
  · have h1 : 0 ≤ (M_u ^ 2 - u x * u x) * z.extendZero x :=
      mul_nonneg (sub_nonneg.mpr hux_sq) (hz_ext_nn x)
    linarith
  · have h2 : 0 ≤ u x * u x * z.extendZero x :=
      mul_nonneg (mul_nonneg (hu_nn x) (hu_nn x)) (hz_ext_nn x)
    nlinarith [hz_ext_le x]

private theorem isClosed_coneSet {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T M_u R₁ : ℝ} :
    IsClosed {f : PicardSpace Ω T | ∀ t : Set.Icc (0 : ℝ) T,
      (∀ x, 0 ≤ (f t).1 x) ∧ ‖(f t).1‖ ≤ M_u ∧ (∀ x, 0 ≤ (f t).2 x ∧ (f t).2 x ≤ R₁)} := by
  have h1 : ∀ t : Set.Icc (0 : ℝ) T, IsClosed {f : PicardSpace Ω T | ∀ x, 0 ≤ (f t).1 x} :=
    fun t ↦ by
      have heq : {f : PicardSpace Ω T | ∀ x, 0 ≤ (f t).1 x} = ⋂ x,
          ((fun f : PicardSpace Ω T ↦ evalCLM_cZeroOmega Ω x (f t).1) ⁻¹' Set.Ici 0) := by
        ext f; simp [evalCLM_cZeroOmega_apply]
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_Ici.preimage ((evalCLM_cZeroOmega Ω x).continuous.comp
        (continuous_fst.comp ((continuous_apply t).comp BoundedContinuousFunction.continuous_coe)))
  have h2 : ∀ t : Set.Icc (0 : ℝ) T, IsClosed {f : PicardSpace Ω T | ‖(f t).1‖ ≤ M_u} :=
    fun t ↦ isClosed_Iic.preimage (continuous_norm.comp
      (continuous_fst.comp ((continuous_apply t).comp BoundedContinuousFunction.continuous_coe)))
  have h3 : ∀ t : Set.Icc (0 : ℝ) T,
      IsClosed {f : PicardSpace Ω T | ∀ x, 0 ≤ (f t).2 x ∧ (f t).2 x ≤ R₁} := fun t ↦ by
    have heq : {f : PicardSpace Ω T | ∀ x, 0 ≤ (f t).2 x ∧ (f t).2 x ≤ R₁} =
        ⋂ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ((fun f : PicardSpace Ω T ↦
            evalCLM_cZeroOmega Ω x.1 (dirichletC0ToCZeroOmega Ω (f t).2)) ⁻¹' Set.Icc 0 R₁) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc,
        evalCLM_cZeroOmega_apply, dirichletC0ToCZeroOmega_apply]
      exact forall_congr' fun x ↦ by rw [(f t).2.extendZero_of_mem_closure x.2]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_Icc.preimage ((evalCLM_cZeroOmega Ω x.1).continuous.comp
      ((dirichletC0ToCZeroOmega Ω).continuous.comp (continuous_snd.comp
        ((continuous_apply t).comp BoundedContinuousFunction.continuous_coe))))
  have h_eq : {f : PicardSpace Ω T | ∀ t : Set.Icc (0 : ℝ) T,
        (∀ x, 0 ≤ (f t).1 x) ∧ ‖(f t).1‖ ≤ M_u ∧ (∀ x, 0 ≤ (f t).2 x ∧ (f t).2 x ≤ R₁)} =
      ⋂ t : Set.Icc (0 : ℝ) T, ({f : PicardSpace Ω T | ∀ x, 0 ≤ (f t).1 x} ∩
        {f : PicardSpace Ω T | ‖(f t).1‖ ≤ M_u} ∩
        {f : PicardSpace Ω T | ∀ x, 0 ≤ (f t).2 x ∧ (f t).2 x ≤ R₁}) := by
    ext f; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  rw [h_eq]; exact isClosed_iInter fun t ↦ ((h1 t).inter (h2 t)).inter (h3 t)

private def coneSh {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (μ A : ℝ) (f : PicardSpace Ω T) (s : ℝ) : CZeroOmega Ω :=
  μ • dirichletC0ToCZeroOmega Ω (picardZ hT f s) - picardFv hT f s + CZeroOmega.constIndicator Ω A

private theorem continuousOn_coneSh {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) (μ A : ℝ) (f : PicardSpace Ω T) :
    ContinuousOn (coneSh hT μ A f) (Set.Icc 0 T) :=
  (((continuousOn_const (c := μ)).smul
      ((dirichletC0ToCZeroOmega Ω).continuous.comp_continuousOn
        (continuous_picardZ hT f).continuousOn)).sub (continuousOn_picardFv hT f)).add
    continuousOn_const

private theorem continuousOn_coneExp {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) (μ A : ℝ) (f : PicardSpace Ω T) :
    ContinuousOn (fun s ↦ Real.exp (μ * s) • coneSh hT μ A f s) (Set.Icc 0 T) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
    (continuousOn_coneSh hT μ A f)

private theorem conePhi2_shifted (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) (μ A : ℝ)
    (f : PicardSpace Ω T) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    dirichletC0ToL1 hΩ.isBounded (Real.exp (-μ * t) •
        waterDuhamel hα hα1 hΩ hd_w hT w₀ (continuousOn_coneExp hT μ A f) t) =
      Real.exp (-((μ + 1) * t)) • dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (d_w * t).toNNReal
          (dirichletC0ToL1 hΩ.isBounded w₀) +
        ∫ s in (0 : ℝ)..t, Real.exp (-((μ + 1) * (t - s))) •
          dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (d_w * (t - s)).toNNReal
            (CZeroOmega.toLp Ω 1 hΩ.isBounded (coneSh hT μ A f s)) := by
  rw [map_smul, toLp_one_waterDuhamel hα hα1 hΩ hd_w hT w₀ (continuousOn_coneExp hT μ A f) ht,
    smul_add, smul_smul, ← Real.exp_add, show -μ * t + -t = -((μ + 1) * t) by ring,
    ← intervalIntegral.integral_smul]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [map_smul, map_smul, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add,
    show -μ * t + -(t - s) + μ * s = -((μ + 1) * (t - s)) by ring]

/-- Cone-preserving local mild solution: starting from `0 ≤ v₀ ≤ M₀` and `0 ≤ w₀ ≤ R₁` with
`0 ≤ A ≤ R₁`, on `[0, T]` with `0 < T ≤ coneStepTime M₀ R₁` there exists a mild solution `(v, w)`
satisfying `0 ≤ v t x`, `‖v t‖ ≤ M₀ + 1`, and `0 ≤ w t x ≤ R₁`. -/
theorem exists_cone_mildKlausmeierSolution (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) {A : ℝ} (hA : 0 ≤ A) (B : ℝ) (hB : 0 ≤ B)
    {M₀ R₁ T : ℝ} (hM₀ : 0 ≤ M₀) (hAR₁ : A ≤ R₁) (hT : 0 < T) (hT_le : T ≤ coneStepTime M₀ R₁)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ‖v₀‖ ≤ M₀)
    (hw₀_nn : ∀ x, 0 ≤ w₀ x) (hw₀_le : ∀ x, w₀ x ≤ R₁) :
    ∃ (v : ℝ → CZeroOmega Ω) (w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w ∧
      ∀ t ∈ Set.Icc 0 T, (∀ x, 0 ≤ v t x) ∧ ‖v t‖ ≤ M₀ + 1 ∧ ∀ x, 0 ≤ w t x ∧ w t x ≤ R₁ := by
  have hR₁ : 0 ≤ R₁ := hA.trans hAR₁
  let M_u : ℝ := M₀ + 1; have hMu_pos : 0 < M_u := by linarith
  let μ : ℝ := M_u ^ 2; have hμ_nn : 0 ≤ μ := by positivity
  let L_c : ℝ := 2 * M_u ^ 2 + 2 * M_u * R₁
  let D : ℝ := M_u ^ 2 * R₁ + L_c + 1; have hD_pos : 0 < D := by dsimp [D, L_c]; positivity
  have hTD : T * D ≤ 1 / 2 := by
    have h1 : coneStepTime M₀ R₁ = 1 / (2 * D) := by dsimp [coneStepTime, M_u, D, L_c]; ring_nf
    rw [h1] at hT_le
    exact (mul_le_mul_of_nonneg_right hT_le hD_pos.le).trans_eq (by field_simp [hD_pos.ne'])
  have hTM1 : T * (M_u ^ 2 * R₁) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (by dsimp [D, L_c]; linarith [sq_nonneg M_u, mul_nonneg hMu_pos.le hR₁])
      hT.le).trans (hTD.trans (by norm_num))
  have hTL : T * L_c ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (by dsimp [D]; linarith [mul_nonneg (sq_nonneg M_u) hR₁])
      hT.le).trans hTD
  let +nondep : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let S_A := dispersalSemigroup hJ Ω hΩ.isBounded hd_v hB
  let Φ₁ : PicardSpace Ω T → ℝ → CZeroOmega Ω := fun f t ↦
    S_A.realOperator t v₀ + ∫ s in (0 : ℝ)..t, S_A.realOperator (t - s) (picardFv hT f s)
  let Φ₂ : PicardSpace Ω T → ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    fun f t ↦
      Real.exp (-μ * t) • waterDuhamel hα hα1 hΩ hd_w hT w₀ (continuousOn_coneExp hT μ A f) t
  let Φ : PicardSpace Ω T → PicardSpace Ω T := fun f ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ (Φ₁ f t.1, Φ₂ f t.1),
      (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_dispersalDuhamel hJ Ω hΩ.isBounded hd_v hB hT v₀
          (continuousOn_picardFv hT f))).prodMk
        (continuousOn_iff_continuous_domRestrict.mp
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
            (continuousOn_waterDuhamel hα hα1 hΩ hd_w hT w₀ (continuousOn_coneExp hT μ A f))))⟩
  let C_set : Set (PicardSpace Ω T) := {f : PicardSpace Ω T |
    ∀ t : Set.Icc (0 : ℝ) T, (∀ x, 0 ≤ (f t).1 x) ∧ ‖(f t).1‖ ≤ M_u ∧
      (∀ x, 0 ≤ (f t).2 x ∧ (f t).2 x ≤ R₁)}
  let f₀ : PicardSpace Ω T := BoundedContinuousFunction.const (Set.Icc (0 : ℝ) T) (v₀, w₀)
  have hf₀_mem : f₀ ∈ C_set := fun _ ↦
    ⟨hv₀_nn, hv₀_le.trans (by dsimp [M_u]; linarith), fun x ↦ ⟨hw₀_nn x, hw₀_le x⟩⟩
  have hC_sub : ∀ f ∈ C_set, ∀ s, (∀ x, 0 ≤ picardU hT f s x) ∧ ‖picardU hT f s‖ ≤ M_u ∧
      (∀ x, 0 ≤ picardZ hT f s x ∧ picardZ hT f s x ≤ R₁) ∧ ‖picardZ hT f s‖ ≤ R₁ :=
    fun f hf s ↦ by
      obtain ⟨h1, h2, h3⟩ := hf (picardClamp hT s)
      refine ⟨h1, h2, h3, (DirichletC0Space.norm_le_iff _ hR₁).2 fun x ↦ by
        rw [picardZ_apply]; exact abs_le.2 ⟨by linarith [(h3 x).1], (h3 x).2⟩⟩
  have h_mapsTo : MapsTo Φ C_set C_set := fun f hf t ↦ by
    have hFv_nn : ∀ s ∈ Set.Icc 0 T, ∀ x, 0 ≤ picardFv hT f s x := fun s _ x ↦ by
      obtain ⟨hu_nn, _, hz_bd, _⟩ := hC_sub f hf s
      have hz_ext := (dirichletC0_nonneg_iff_extendZero Ω (picardZ hT f s)).1
        (fun y ↦ (hz_bd y).1) x
      exact mul_nonneg (mul_nonneg (hu_nn x) (hu_nn x)) hz_ext
    have hFv_b : ∀ s ∈ Set.Icc 0 T, ‖picardFv hT f s‖ ≤ M_u ^ 2 * R₁ := fun s _ ↦ by
      obtain ⟨_, hu_b, _, hz_b⟩ := hC_sub f hf s
      have hsq : ‖(picardU hT f s).mul (picardU hT f s)‖ ≤ M_u ^ 2 :=
        (CZeroOmega.norm_mul_le _ _).trans
          (by simpa [sq] using mul_le_mul hu_b hu_b (norm_nonneg _) hMu_pos.le)
      refine (CZeroOmega.norm_mul_le _ _).trans ?_
      rw [(dirichletC0ToCZeroOmega Ω).norm_map]
      exact mul_le_mul hsq hz_b (norm_nonneg _) (by positivity)
    have hΦ₁_nn : ∀ x, 0 ≤ Φ₁ f t.1 x := fun x ↦ dispersalDuhamel_nonneg hJ Ω hΩ.isBounded hd_v hB
      t.2.1 hv₀_nn ((continuousOn_picardFv hT f).mono (Set.Icc_subset_Icc_right t.2.2))
      (fun s hs ↦ hFv_nn s ⟨hs.1, hs.2.trans t.2.2⟩) x
    have hΦ₁_b : ‖Φ₁ f t.1‖ ≤ M_u := (norm_contractionSemigroup_duhamel_le S_A t.2.1 v₀
      ((continuousOn_picardFv hT f).mono (Set.Icc_subset_Icc_right t.2.2)) (M_u ^ 2 * R₁)
      fun s hs ↦ hFv_b s ⟨hs.1, hs.2.trans t.2.2⟩).trans (by
        have htle : t.1 * (M_u ^ 2 * R₁) ≤ 1 :=
          (mul_le_mul_of_nonneg_right t.2.2 (by positivity)).trans hTM1
        dsimp [M_u]; linarith)
    have hsh_bd : ∀ s ∈ Set.Icc 0 T, ∀ x, 0 ≤ coneSh hT μ A f s x ∧
        coneSh hT μ A f s x ≤ (μ + 1) * R₁ := fun s _ x ↦ by
      obtain ⟨hu_nn, hu_b, hz_bd, _⟩ := hC_sub f hf s
      exact cone_h_sh_bounds hA hAR₁ hu_nn hu_b hz_bd x
    exact ⟨hΦ₁_nn, hΦ₁_b, waterDuhamel_gauge_nonneg_and_le hΩ hμ_nn hR₁ hw₀_nn hw₀_le
      (continuousOn_coneSh hT μ A f) (fun s hs x ↦ (hsh_bd s hs x).1)
      (fun s hs x ↦ (hsh_bd s hs x).2) (by simp [waterDuhamel_zero])
      (fun s hs ↦ conePhi2_shifted hα hα1 hΩ hd_w hT w₀ μ A f hs) t.1 t.2⟩
  have h_contract : ContractingWith (1 / 2 : ℝ≥0) (h_mapsTo.restrict Φ C_set C_set) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    change dist (Φ f₁.1) (Φ f₂.1) ≤ (1 / 2 : ℝ) * dist f₁.1 f₂.1
    have hFv_lip : ∀ s ∈ Set.Icc 0 T, ‖picardFv hT f₁.1 s - picardFv hT f₂.1 s‖ ≤
        (2 * M_u * R₁ + M_u ^ 2) * dist f₁.1 f₂.1 := fun s _ ↦ by
      obtain ⟨_, h1, _, hz1⟩ := hC_sub f₁.1 f₁.2 s; obtain ⟨_, h2, _, _⟩ := hC_sub f₂.1 f₂.2 s
      have hd_pt : dist (f₁.1 (picardClamp hT s)) (f₂.1 (picardClamp hT s)) ≤ dist f₁.1 f₂.1 :=
        f₁.1.dist_coe_le_dist (picardClamp hT s)
      have hd_max : max ‖picardU hT f₁.1 s - picardU hT f₂.1 s‖
          ‖picardZ hT f₁.1 s - picardZ hT f₂.1 s‖ ≤ dist f₁.1 f₂.1 := by
        rw [picardU_apply, picardZ_apply]
        rwa [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hd_pt
      exact (norm_reaction_sub_le_of_bounds hMu_pos.le hR₁ h1 h2 hz1).trans
        (mul_le_mul_of_nonneg_left hd_max (by positivity))
    have hh_lip : ∀ s ∈ Set.Icc 0 T, ‖coneSh hT μ A f₁.1 s - coneSh hT μ A f₂.1 s‖ ≤
        L_c * dist f₁.1 f₂.1 := fun s hs ↦ by
      have h_eq : coneSh hT μ A f₁.1 s - coneSh hT μ A f₂.1 s =
          μ • dirichletC0ToCZeroOmega Ω (picardZ hT f₁.1 s - picardZ hT f₂.1 s) -
            (picardFv hT f₁.1 s - picardFv hT f₂.1 s) := by
        ext x
        simp only [coneSh, CZeroOmega.sub_apply, CZeroOmega.add_apply, CZeroOmega.smul_apply,
          map_sub, dirichletC0ToCZeroOmega_apply]
        ring
      have hz_d : ‖dirichletC0ToCZeroOmega Ω (picardZ hT f₁.1 s - picardZ hT f₂.1 s)‖ ≤
          dist f₁.1 f₂.1 := by
        have hd_pt : dist (f₁.1 (picardClamp hT s)) (f₂.1 (picardClamp hT s)) ≤ dist f₁.1 f₂.1 :=
          f₁.1.dist_coe_le_dist (picardClamp hT s)
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hd_pt
        rw [(dirichletC0ToCZeroOmega Ω).norm_map]
        exact (le_max_right _ _).trans hd_pt
      rw [h_eq]
      calc ‖μ • dirichletC0ToCZeroOmega Ω (picardZ hT f₁.1 s - picardZ hT f₂.1 s) -
              (picardFv hT f₁.1 s - picardFv hT f₂.1 s)‖
          ≤ μ * ‖dirichletC0ToCZeroOmega Ω (picardZ hT f₁.1 s - picardZ hT f₂.1 s)‖ +
              ‖picardFv hT f₁.1 s - picardFv hT f₂.1 s‖ :=
            (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hμ_nn])
        _ ≤ μ * dist f₁.1 f₂.1 + (2 * M_u * R₁ + M_u ^ 2) * dist f₁.1 f₂.1 :=
            add_le_add (mul_le_mul_of_nonneg_left hz_d hμ_nn) (hFv_lip s hs)
        _ = L_c * dist f₁.1 f₂.1 := by dsimp [L_c, μ]; ring
    rw [BoundedContinuousFunction.dist_le (by positivity)]; intro t
    have hL_nn : 0 ≤ L_c := by dsimp [L_c]; positivity
    exact max_le
      (picard_dispersal_dist_le S_A t.2 hTL hL_nn dist_nonneg v₀
        (continuousOn_picardFv hT f₁.1) (continuousOn_picardFv hT f₂.1) fun s hs ↦
          (hFv_lip s hs).trans (mul_le_mul_of_nonneg_right
            (by dsimp [L_c]; linarith [sq_nonneg M_u]) dist_nonneg))
      (picard_water_exp_dist_le hα hα1 hΩ hd_w hT w₀ hμ_nn t.2 hTL hL_nn dist_nonneg
        (continuousOn_coneExp hT μ A f₁.1) (continuousOn_coneExp hT μ A f₂.1) hh_lip)
  obtain ⟨fstar, hfstar_mem, hfstar_fix, -⟩ :=
    h_contract.exists_fixedPoint' isClosed_coneSet.isComplete h_mapsTo hf₀_mem
      (edist_ne_top f₀ (Φ f₀))
  have hf_eq1 : ∀ t ∈ Set.Icc 0 T, picardU hT fstar t = Φ₁ fstar t := fun t ht ↦ by
    have h1 := (congrArg Prod.fst (DFunLike.congr_fun hfstar_fix ⟨t, ht⟩)).symm
    change (fstar ⟨t, ht⟩).1 = Φ₁ fstar t at h1
    rw [picardU_apply, picardClamp_eq hT ht]; exact h1
  have hf_eq2 : ∀ t ∈ Set.Icc 0 T, picardZ hT fstar t = Φ₂ fstar t := fun t ht ↦ by
    have h2 := (congrArg Prod.snd (DFunLike.congr_fun hfstar_fix ⟨t, ht⟩)).symm
    change (fstar ⟨t, ht⟩).2 = Φ₂ fstar t at h2
    rw [picardZ_apply, picardClamp_eq hT ht]; exact h2
  have hFw_c : ContinuousOn
      (fun s ↦ -(picardFv hT fstar s) + CZeroOmega.constIndicator Ω A) (Set.Icc 0 T) :=
    (continuousOn_picardFv hT fstar).neg.add continuousOn_const
  have hz_eq_wd : ∀ t ∈ Set.Icc 0 T,
      picardZ hT fstar t = waterDuhamel hα hα1 hΩ hd_w hT w₀ hFw_c t :=
    waterDuhamel_eq_of_shifted_toLp hα hα1 hΩ hd_w hT hμ_nn w₀ hFw_c
      (continuous_picardZ hT fstar).continuousOn
      (by rw [hf_eq2 0 ⟨le_rfl, hT.le⟩]; simp [Φ₂, waterDuhamel_zero])
      fun t ht ↦ by
        rw [hf_eq2 t ⟨ht.1.le, ht.2⟩, conePhi2_shifted hα hα1 hΩ hd_w hT w₀ μ A fstar ht]
        refine congrArg (_ + ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
        have h_eq : coneSh hT μ A fstar s = μ • dirichletC0ToCZeroOmega Ω (picardZ hT fstar s) +
            (-(picardFv hT fstar s) + CZeroOmega.constIndicator Ω A) := by dsimp [coneSh]; abel
        rw [h_eq]
  refine ⟨picardU hT fstar, picardZ hT fstar, (isMildKlausmeierSolution_iff ..).2
    ⟨(continuous_picardU hT fstar).continuousOn, (continuous_picardZ hT fstar).continuousOn,
      hFw_c, fun t ht ↦ ⟨hf_eq1 t ht, hz_eq_wd t ht⟩⟩, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hfstar_mem ⟨t, ht⟩
  rw [picardU_apply, picardZ_apply]; rw [picardClamp_eq hT ht]; exact ⟨h1, h2, h3⟩

/-- Nonnegativity and uniform water upper bound: any mild solution `(v, w)` on `[0, T]` starting
from nonnegative `(v₀, w₀)` satisfies `0 ≤ v(x, t)` for all `x ∈ ℝⁿ` and
`0 ≤ w(x, t) ≤ max ‖w₀‖ A` for all `x ∈ closure Ω` and `t ∈ [0, T]`. -/
theorem nonneg_and_water_le_of_isMildKlausmeierSolution (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) {A : ℝ} (hA : 0 ≤ A) (B : ℝ) (hB : 0 ≤ B)
    {T : ℝ} (hT : 0 < T) {v₀ : CZeroOmega Ω}
    {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x)
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w) :
    ∀ t ∈ Set.Icc 0 T, (∀ x, 0 ≤ v t x) ∧ ∀ x, 0 ≤ w t x ∧ w t x ≤ max ‖w₀‖ A := by
  let R₁ : ℝ := max ‖w₀‖ A
  obtain ⟨M₀_raw, hM₀_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn_fst.norm
  let M₀ : ℝ := max M₀_raw 0; have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hv_bound : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ M₀ := fun t ht ↦ by
    have h0 := hM₀_raw t ht; rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
    exact h0.trans (le_max_left _ _)
  let δ : ℝ := coneStepTime M₀ R₁
  have hδ : 0 < δ := coneStepTime_pos hM₀_nn (hA.trans (le_max_right _ _))
  have hstep : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T, t ≤ k * δ →
      (∀ x, 0 ≤ v t x) ∧ ∀ x, 0 ≤ w t x ∧ w t x ≤ R₁ := by
    intro k; induction k with
    | zero =>
      intro t ht hle
      have ht0 : t = 0 := le_antisymm (by simpa using hle) ht.1
      subst ht0; rw [h.apply_zero_fst, h.apply_zero_snd]
      exact ⟨hv₀, fun x ↦ ⟨hw₀ x, (le_abs_self _).trans
        ((DirichletC0Space.abs_apply_le w₀ x).trans (le_max_left _ _))⟩⟩
    | succ k ih =>
      intro t ht hle
      by_cases htk : t ≤ (k : ℝ) * δ
      · exact ih t ht htk
      · rw [not_le] at htk
        let t₀ : ℝ := (k : ℝ) * δ
        have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg k) hδ.le
        have ht₀_T : t₀ ∈ Set.Icc 0 T := ⟨ht₀_nn, htk.le.trans ht.2⟩
        have ih₀ := ih t₀ ht₀_T le_rfl
        let τ : ℝ := min δ (T - t₀)
        have hτ_pos : 0 < τ := lt_min hδ (sub_pos.mpr (htk.trans_le ht.2))
        have hshift := isMildKlausmeierSolution_shift hα hα1 hJ hΩ hT ht₀_nn hτ_pos
          (by dsimp [τ]; linarith [min_le_right δ (T - t₀)]) h
        obtain ⟨u, z, hcone_sol, hcone_bd⟩ := exists_cone_mildKlausmeierSolution hα hα1 hJ hΩ
          hd_v hd_w hA B hB hM₀_nn (le_max_right _ _) hτ_pos (min_le_left _ _)
          ih₀.1 (hv_bound t₀ ht₀_T) (fun y ↦ (ih₀.2 y).1) (fun y ↦ (ih₀.2 y).2)
        have huniq := isMildKlausmeierSolution_unique hα hα1 hJ hΩ hd_v hd_w A B hB hτ_pos
          (v t₀) (w t₀) hshift hcone_sol
        let s : ℝ := t - t₀
        have hs_mem : s ∈ Set.Icc 0 τ := ⟨sub_nonneg.mpr htk.le, le_min (by
          have : ((k + 1 : ℕ) : ℝ) * δ = t₀ + δ := by push_cast; ring
          linarith) (sub_le_sub_right ht.2 t₀)⟩
        obtain ⟨hvs, hws⟩ := huniq s hs_mem
        have hts : t₀ + s = t := by dsimp [s]; ring
        rw [hts] at hvs hws
        obtain ⟨hu_nn, _, hz_bd⟩ := hcone_bd s hs_mem
        rw [hvs, hws]; exact ⟨hu_nn, hz_bd⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  exact fun t ht ↦ hstep N t ht (ht.2.trans ((div_lt_iff₀ hδ).mp hN).le)

private theorem mild_v_kernel_duhamel (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} {hd_v : 0 ≤ d_v} {hd_w : 0 < d_w} {A B : ℝ} {hB : 0 ≤ B}
    {T : ℝ} {hT : 0 < T} {v₀ : CZeroOmega Ω}
    {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w)
    {r : ℝ} (hr : r ∈ Set.Ico 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    v r x = Real.exp (-(d_v + B) * r) * v₀ x +
      ∫ s in Set.Ioc 0 r, Real.exp (-(d_v + B) * (r - s)) *
        (d_v * dispersalKernelOp hJ Ω hΩ.isBounded (v s) x +
          v s x ^ 2 * (w s).extendZero x) := by
  let K := dispersalKernelOp hJ Ω hΩ.isBounded
  let f : ℝ → ℝ := fun s ↦ Real.exp ((d_v + B) * s) * v s x
  let f' : ℝ → ℝ := fun s ↦
    Real.exp ((d_v + B) * s) * (d_v * K (v s) x + v s x ^ 2 * (w s).extendZero x)
  have hf_cont : ContinuousOn f (Set.Icc 0 r) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((evalCLM_cZeroOmega Ω x).continuous.comp_continuousOn
        (h.continuousOn_fst.mono (Set.Icc_subset_Icc_right hr.2.le)))
  have hderiv : ∀ s ∈ Set.Ioo 0 r, HasDerivWithinAt f (f' s) (Set.Ioi s) s := fun s hs ↦ by
    have hv_s := hasDerivWithinAt_of_isMildKlausmeierSolution hα hα1 hJ hΩ h s
      ⟨hs.1.le, hs.2.trans hr.2⟩
    have hv_at := hv_s.hasDerivAt (Ico_mem_nhds hs.1 (hs.2.trans hr.2))
    have hvx : HasDerivAt (fun q ↦ v q x)
        (evalCLM_cZeroOmega Ω x (d_v • dispersalOp hJ Ω hΩ.isBounded (v s) +
          ((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s)) - B • v s)) s :=
      (evalCLM_cZeroOmega Ω x).hasFDerivAt.comp_hasDerivAt s hv_at
    have hexp : HasDerivAt (fun q : ℝ ↦ Real.exp ((d_v + B) * q))
        (Real.exp ((d_v + B) * s) * (d_v + B)) s := by
      have hl : HasDerivAt (fun q : ℝ ↦ (d_v + B) * q) (d_v + B) s := by
        simpa using (hasDerivAt_id s).const_mul (d_v + B)
      exact hl.exp
    have hprod := (hexp.mul hvx).hasDerivWithinAt (s := Set.Ioi s)
    dsimp only [f, f']
    convert hprod using 1
    have hdisp : dispersalOp hJ Ω hΩ.isBounded (v s) x = K (v s) x - v s x := rfl
    have hev : evalCLM_cZeroOmega Ω x (d_v • dispersalOp hJ Ω hΩ.isBounded (v s) +
        ((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s)) - B • v s) =
        d_v * (K (v s) x - v s x) + v s x ^ 2 * (w s).extendZero x - B * v s x := by
      change d_v * dispersalOp hJ Ω hΩ.isBounded (v s) x +
        v s x * v s x * (w s).extendZero x - B * v s x = _
      rw [hdisp]; ring
    rw [hev]; ring
  have hf'_cont : ContinuousOn f' (Set.Icc 0 r) := by
    have hK_c : ContinuousOn (fun s ↦ K (v s) x) (Set.Icc 0 r) :=
      (evalCLM_cZeroOmega Ω x).continuous.comp_continuousOn (K.continuous.comp_continuousOn
        (h.continuousOn_fst.mono (Set.Icc_subset_Icc_right hr.2.le)))
    have hsq_c : ContinuousOn (fun s ↦ v s x ^ 2 * (w s).extendZero x) (Set.Icc 0 r) :=
      ((evalCLM_cZeroOmega Ω x).continuous.comp_continuousOn
        (h.continuousOn_reaction.mono (Set.Icc_subset_Icc_right hr.2.le))).congr fun s _ ↦ by
          dsimp only [Function.comp_def, evalCLM_cZeroOmega_apply]
          change v s x ^ 2 * (w s).extendZero x = v s x * v s x * (w s).extendZero x; ring
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_const.mul hK_c).add hsq_c)
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr.1
    hf_cont hderiv (hf'_cont.intervalIntegrable_of_Icc hr.1)
  have hmul := congrArg (fun q ↦ Real.exp (-(d_v + B) * r) * q) hint
  have hlhs : Real.exp (-(d_v + B) * r) * ∫ s in (0 : ℝ)..r, f' s =
      ∫ s in Set.Ioc 0 r, Real.exp (-(d_v + B) * (r - s)) *
        (d_v * K (v s) x + v s x ^ 2 * (w s).extendZero x) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hr.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [f']; rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hrhs : Real.exp (-(d_v + B) * r) * (f r - f 0) =
      v r x - Real.exp (-(d_v + B) * r) * v₀ x := by
    dsimp only [f]
    rw [h.apply_zero_fst, mul_zero, Real.exp_zero, one_mul, mul_sub, ← mul_assoc,
      ← Real.exp_add, show -(d_v + B) * r + (d_v + B) * r = 0 by ring, Real.exp_zero, one_mul]
  rw [hlhs, hrhs] at hmul; linarith

/-- Pointwise logistic upper bound: for `A > 0`, `B > 0`, and any mild solution `(v, w)` on
`[0, T]` with nonnegative initial data `(v₀, w₀)` satisfying `‖v₀‖ ≤ B / R₁` where
`R₁ = max ‖w₀‖ A`, one has `v(x, t) ≤ logisticUpperBound R₁ B ‖v₀‖ t ≤ B / R₁` for all
`t ∈ [0, T]` and `x ∈ ℝⁿ`. -/
theorem le_logisticUpperBound_of_isMildKlausmeierSolution (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {T : ℝ} (hT : 0 < T) {v₀ : CZeroOmega Ω}
    {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x)
    (hv₀_le : ‖v₀‖ ≤ B / max ‖w₀‖ A)
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v w) :
    ∀ t ∈ Set.Icc 0 T, ∀ x,
      v t x ≤ logisticUpperBound (max ‖w₀‖ A) B ‖v₀‖ t ∧
        logisticUpperBound (max ‖w₀‖ A) B ‖v₀‖ t ≤ B / max ‖w₀‖ A := by
  let R₁ : ℝ := max ‖w₀‖ A
  have hR₁ : 0 < R₁ := lt_of_lt_of_le hA (le_max_right _ _)
  have hpos_w := nonneg_and_water_le_of_isMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w hA.le B
    hB.le hT hv₀ hw₀ h
  let ν : ℝ → ℝ := logisticUpperBound R₁ B ‖v₀‖
  have hν_nn : ∀ t, 0 ≤ ν t := fun t ↦
    logisticUpperBound_nonneg hR₁ hB (norm_nonneg _) hv₀_le t
  have hν_le : ∀ t, ν t ≤ B / R₁ := fun t ↦
    logisticUpperBound_le hR₁ hB (norm_nonneg _) hv₀_le t
  have hν_cont : Continuous ν := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_logisticUpperBound hR₁ hB (norm_nonneg _) hv₀_le s).continuousAt
  obtain ⟨M₀_raw, hM₀_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn_fst.norm
  let M₀ : ℝ := max M₀_raw 0; have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hv_bound : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ M₀ := fun t ht ↦ by
    have h0 := hM₀_raw t ht; rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
    exact h0.trans (le_max_left _ _)
  let u : ℝ → ℝ := fun t ↦ max (‖v t‖ - ν t) 0
  have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
    (h.continuousOn_fst.norm.sub hν_cont.continuousOn).sup continuousOn_const
  let C_M : ℝ := R₁ * (2 * (B / R₁) + M₀)
  let L : ℝ := d_v + C_M
  have hL : 0 ≤ L := by dsimp [L, C_M]; positivity
  have hu_Ico : ∀ r ∈ Set.Ico 0 T, u r ≤ L * ∫ s in (0 : ℝ)..r, u s := fun r hr ↦ by
    have hr_Icc : r ∈ Set.Icc 0 T := ⟨hr.1, hr.2.le⟩
    have hint_u : IntervalIntegrable u volume 0 r :=
      (hu_cont.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1
    have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..r, u s :=
      intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ le_max_right _ _
    have hpt_le : ∀ x, v r x ≤ ν r + L * ∫ s in (0 : ℝ)..r, u s := fun x ↦ by
      have hdv := mild_v_kernel_duhamel hα hα1 hJ hΩ h hr x
      have hnu_id : Real.exp (-(d_v + B) * r) * ‖v₀‖ +
          ∫ s in Set.Ioc 0 r, Real.exp (-(d_v + B) * (r - s)) * (d_v * ν s + R₁ * ν s ^ 2) =
          ν r :=
        logisticUpperBound_integral_identity (d_v := d_v) hR₁ hB (norm_nonneg _) hv₀_le hr.1
      let K := dispersalKernelOp hJ Ω hΩ.isBounded
      have hi_1 : Integrable (fun s ↦ Real.exp (-(d_v + B) * (r - s)) *
          (d_v * K (v s) x + v s x ^ 2 * (w s).extendZero x))
          (volume.restrict (Set.Ioc 0 r)) := by
        have hK_c : ContinuousOn (fun s ↦ K (v s) x) (Set.Icc 0 r) :=
          (evalCLM_cZeroOmega Ω x).continuous.comp_continuousOn
            (K.continuous.comp_continuousOn
              (h.continuousOn_fst.mono (Set.Icc_subset_Icc_right hr.2.le)))
        have hsq_c : ContinuousOn (fun s ↦ v s x ^ 2 * (w s).extendZero x) (Set.Icc 0 r) :=
          ((evalCLM_cZeroOmega Ω x).continuous.comp_continuousOn
            (h.continuousOn_reaction.mono (Set.Icc_subset_Icc_right hr.2.le))).congr fun s _ ↦ by
              dsimp only [Function.comp_def, evalCLM_cZeroOmega_apply]
              change v s x ^ 2 * (w s).extendZero x = v s x * v s x * (w s).extendZero x; ring
        have hc : ContinuousOn (fun s ↦ Real.exp (-(d_v + B) * (r - s)) *
            (d_v * K (v s) x + v s x ^ 2 * (w s).extendZero x)) (Set.Icc 0 r) :=
          (Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn.mul
            ((continuousOn_const.mul hK_c).add hsq_c)
        exact (hc.intervalIntegrable_of_Icc hr.1).1
      have hi_2 : Integrable (fun s ↦ Real.exp (-(d_v + B) * (r - s)) *
          (d_v * ν s + R₁ * ν s ^ 2) + L * u s) (volume.restrict (Set.Ioc 0 r)) := by
        have hc : ContinuousOn (fun s ↦ Real.exp (-(d_v + B) * (r - s)) *
            (d_v * ν s + R₁ * ν s ^ 2)) (Set.Icc 0 r) :=
          (Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn.mul
            ((continuousOn_const.mul hν_cont.continuousOn).add
              (continuousOn_const.mul (hν_cont.pow 2).continuousOn))
        exact (hc.intervalIntegrable_of_Icc hr.1).1.add (hint_u.1.const_mul L)
      have h_int_mono : ∫ s in Set.Ioc 0 r, Real.exp (-(d_v + B) * (r - s)) *
            (d_v * K (v s) x + v s x ^ 2 * (w s).extendZero x) ≤
          (∫ s in Set.Ioc 0 r, Real.exp (-(d_v + B) * (r - s)) *
            (d_v * ν s + R₁ * ν s ^ 2)) + L * ∫ s in (0 : ℝ)..r, u s := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hr.1]
        have hi_2a : Integrable (fun s ↦ Real.exp (-(d_v + B) * (r - s)) *
            (d_v * ν s + R₁ * ν s ^ 2)) (volume.restrict (Set.Ioc 0 r)) :=
          ((Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn.mul
            ((continuousOn_const.mul hν_cont.continuousOn).add
              (continuousOn_const.mul (hν_cont.pow 2).continuousOn))).intervalIntegrable_of_Icc
            hr.1 |>.1
        rw [← integral_add hi_2a (hint_u.1.const_mul L)]
        refine setIntegral_mono_on hi_1 hi_2 measurableSet_Ioc fun s hs ↦ ?_
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2.le⟩
        have hpos_s := hpos_w s hsT
        have hw_ext_le : (w s).extendZero x ≤ R₁ :=
          (dirichletC0_le_iff_extendZero Ω (w s) hR₁.le).1 (fun y ↦ (hpos_s.2 y).2) x
        have hvs_le : ‖v s‖ ≤ ν s + u s := by
          dsimp only [u]; linarith [le_max_left (‖v s‖ - ν s) 0]
        have hvsx_le : v s x ≤ ν s + u s :=
          (le_abs_self _).trans (((v s).norm_apply_le x).trans hvs_le)
        have hK_le : K (v s) x ≤ ν s + u s := by
          have h1 := (le_abs_self _).trans ((K (v s)).norm_apply_le x)
          have h2 : ‖K (v s)‖ ≤ ‖v s‖ := (K.le_opNorm (v s)).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_dispersalKernelOp_le hJ Ω hΩ.isBounded))
          exact h1.trans (h2.trans hvs_le)
        have hu_le_M0 : u s ≤ M₀ := max_le (by linarith [hv_bound s hsT, hν_nn s]) hM₀_nn
        have hsq_le : v s x ^ 2 * (w s).extendZero x ≤ R₁ * ν s ^ 2 + C_M * u s := by
          have h1 : v s x ^ 2 * (w s).extendZero x ≤ v s x ^ 2 * R₁ :=
            mul_le_mul_of_nonneg_left hw_ext_le (sq_nonneg _)
          have h2 : v s x ^ 2 ≤ (ν s + u s) ^ 2 :=
            sq_le_sq' (by linarith [hpos_s.1 x, hν_nn s, le_max_right (‖v s‖ - ν s) 0]) hvsx_le
          have h3 : (ν s + u s) ^ 2 = ν s ^ 2 + (2 * ν s + u s) * u s := by ring
          have h4 : 2 * ν s + u s ≤ 2 * (B / R₁) + M₀ := by linarith [hν_le s]
          have h5 : (2 * ν s + u s) * u s ≤ (2 * (B / R₁) + M₀) * u s :=
            mul_le_mul_of_nonneg_right h4 (le_max_right _ _)
          nlinarith [hR₁.le]
        have hexp_le : Real.exp (-(d_v + B) * (r - s)) ≤ 1 := Real.exp_le_one_iff.mpr
          (by
            rw [neg_mul, neg_nonpos]
            exact mul_nonneg (by linarith [hB.le]) (sub_nonneg.mpr hs.2))
        have hlin : d_v * K (v s) x + v s x ^ 2 * (w s).extendZero x ≤
            (d_v * ν s + R₁ * ν s ^ 2) + L * u s := by
          have h6 : d_v * K (v s) x ≤ d_v * (ν s + u s) := mul_le_mul_of_nonneg_left hK_le hd_v
          dsimp only [L]; linarith
        have hdiff_nn :
            0 ≤ (d_v * K (v s) x + v s x ^ 2 * (w s).extendZero x) -
              (d_v * ν s + R₁ * ν s ^ 2) ∨
            (d_v * K (v s) x + v s x ^ 2 * (w s).extendZero x) -
              (d_v * ν s + R₁ * ν s ^ 2) ≤ 0 := le_total 0 _
        rcases hdiff_nn with hd_nn | hd_np
        · have h7 : Real.exp (-(d_v + B) * (r - s)) *
              ((d_v * K (v s) x + v s x ^ 2 * (w s).extendZero x) -
                (d_v * ν s + R₁ * ν s ^ 2)) ≤ L * u s :=
            (mul_le_of_le_one_left hd_nn hexp_le).trans (by linarith)
          linarith
        · have h7 : Real.exp (-(d_v + B) * (r - s)) *
              ((d_v * K (v s) x + v s x ^ 2 * (w s).extendZero x) -
                (d_v * ν s + R₁ * ν s ^ 2)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hd_np
          have h8 : 0 ≤ L * u s := mul_nonneg hL (le_max_right _ _)
          linarith
      have hv0_le : Real.exp (-(d_v + B) * r) * v₀ x ≤ Real.exp (-(d_v + B) * r) * ‖v₀‖ :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (v₀.norm_apply_le x)) (Real.exp_nonneg _)
      linarith
    have hnorm_le : ‖v r‖ ≤ ν r + L * ∫ s in (0 : ℝ)..r, u s := by
      refine CZeroOmega.norm_le_iff.mpr ⟨add_nonneg (hν_nn r) (mul_nonneg hL hI_nn),
        fun x ↦ abs_le.2 ⟨?_, hpt_le x⟩⟩
      linarith [(hpos_w r hr_Icc).1 x, hν_nn r, mul_nonneg hL hI_nn]
    exact max_le (by linarith) (mul_nonneg hL hI_nn)
  have hu_le : ∀ t ∈ Set.Icc 0 T, u t ≤ L * ∫ s in (0 : ℝ)..t, u s := fun t ht ↦ by
    rcases lt_or_eq_of_le ht.2 with hlt | h_eq
    · exact hu_Ico t ⟨ht.1, hlt⟩
    · let u_ext : ℝ → ℝ := fun s ↦ u (picardClamp hT s).1
      have hu_ext_c : Continuous u_ext :=
        hu_cont.comp_continuous (continuous_subtype_val.comp (continuous_picardClamp hT))
          fun s ↦ (picardClamp hT s).2
      let rhs : ℝ → ℝ := fun r ↦ L * ∫ s in (0 : ℝ)..r, u_ext s
      have hrhs_c : Continuous rhs :=
        continuous_const.mul (intervalIntegral.continuous_primitive (fun a b ↦
          hu_ext_c.intervalIntegrable a b) 0)
      have hrhs_eq : ∀ r ∈ Set.Icc 0 T, rhs r = L * ∫ s in (0 : ℝ)..r, u s := fun r hr ↦ by
        dsimp only [rhs]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hr.1] at hs; dsimp only [u_ext]
        rw [picardClamp_eq hT ⟨hs.1, hs.2.trans hr.2⟩]
      have h_nhds : NeBot (𝓝[Set.Ico 0 T] T) :=
        mem_closure_iff_nhdsWithin_neBot.mp (closure_Ico hT.ne ▸ ⟨hT.le, le_rfl⟩)
      have ht_rhs : Tendsto (fun r ↦ L * ∫ s in (0 : ℝ)..r, u s)
          (𝓝[Set.Ico 0 T] T) (𝓝 (L * ∫ s in (0 : ℝ)..T, u s)) := by
        rw [← hrhs_eq T ⟨hT.le, le_rfl⟩]
        exact (hrhs_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (eventually_nhdsWithin_of_forall fun r hr ↦ hrhs_eq r ⟨hr.1, hr.2.le⟩)
      have ht_u : Tendsto u (𝓝[Set.Ico 0 T] T) (𝓝 (u T)) :=
        (hu_cont T ⟨hT.le, le_rfl⟩).mono_left (nhdsWithin_mono T Set.Ico_subset_Icc_self)
      have hT_le := le_of_tendsto_of_tendsto ht_u ht_rhs
        (eventually_nhdsWithin_of_forall fun r hr ↦ hu_Ico r hr)
      exact h_eq ▸ hT_le
  have hu_zero := gronwall_zero_of_le_integral hT.le hL hu_cont (fun _ _ ↦ le_max_right _ _) hu_le
  intro t ht x
  have hut : ‖v t‖ ≤ ν t := by
    have h0 := hu_zero t ht; dsimp only [u] at h0; linarith [le_max_left (‖v t‖ - ν t) 0]
  exact ⟨(le_abs_self _).trans (((v t).norm_apply_le x).trans hut), hν_le t⟩

/-- Forward-invariant region: for `A > 0`, `B > 0`, and nonnegative initial data `(v₀, w₀)` with
`‖v₀‖ ≤ B / R₁` where `R₁ = max ‖w₀‖ A`, every mild solution `(v, w)` on `[0, T]` satisfies
`0 ≤ v(x, t) ≤ B / R₁` on `ℝⁿ` and `0 ≤ w(x, t) ≤ R₁` on `closure Ω` for all `t ∈ [0, T]`. -/
theorem mem_invariantRegion_of_isMildKlausmeierSolution (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {T : ℝ} (hT : 0 < T) {v₀ : CZeroOmega Ω}
    {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x) (hv₀_le : ‖v₀‖ ≤ B / max ‖w₀‖ A)
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v w) :
    ∀ t ∈ Set.Icc 0 T,
      (∀ x, 0 ≤ v t x ∧ v t x ≤ B / max ‖w₀‖ A) ∧ ∀ x, 0 ≤ w t x ∧ w t x ≤ max ‖w₀‖ A := by
  have h1 := nonneg_and_water_le_of_isMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w hA.le B hB.le
    hT hv₀ hw₀ h
  have h2 := le_logisticUpperBound_of_isMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w hA hB hT
    hv₀ hw₀ hv₀_le h
  intro t ht
  exact ⟨fun x ↦ ⟨(h1 t ht).1 x, (h2 t ht x).1.trans (h2 t ht x).2⟩, (h1 t ht).2⟩

/-- Global-in-time well-posedness in the invariant region `[0, B / R₁] × [0, R₁]`:
for `A > 0`, `B > 0`, and nonnegative `(v₀, w₀)` with `‖v₀‖ ≤ B / max ‖w₀‖ A`, there exists a
unique global mild solution `(v, w)` on `[0, ∞)` satisfying `v ∈ C¹([0, ∞), CZeroOmega Ω)` and
remaining in `[0, B / R₁] × [0, R₁]` for all `t ≥ 0`. -/
theorem exists_unique_global_mildKlausmeierSolution (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x) (hv₀_le : ‖v₀‖ ≤ B / max ‖w₀‖ A) :
    ∃ (v : ℝ → CZeroOmega Ω)
      (w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      (∀ T (hT : 0 < T),
        IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v w) ∧
      (∀ t ≥ 0, HasDerivWithinAt v (d_v • dispersalOp hJ Ω hΩ.isBounded (v t) +
        ((v t).mul (v t)).mul (dirichletC0ToCZeroOmega Ω (w t)) - B • v t)
        (Set.Ici 0) t) ∧
      (∀ t ≥ 0, (∀ x, 0 ≤ v t x ∧ v t x ≤ B / max ‖w₀‖ A) ∧
        ∀ x, 0 ≤ w t x ∧ w t x ≤ max ‖w₀‖ A) ∧
      (∀ T (hT : 0 < T) v' w',
        IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v' w' →
        ∀ t ∈ Set.Icc 0 T, v' t = v t ∧ w' t = w t) := by
  let R₁ : ℝ := max ‖w₀‖ A
  have hR₁ : 0 < R₁ := lt_of_lt_of_le hA (le_max_right _ _)
  let R : ℝ := max (B / R₁) R₁
  have hR : 0 ≤ R := le_trans (hR₁.le) (le_max_right _ _)
  let δ : ℝ := localWellPosednessTime R A
  have hδ : 0 < δ := localWellPosednessTime_pos hR A
  let T_of : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) * δ
  have hT_pos : ∀ k, 0 < T_of k := fun k ↦ mul_pos (by positivity) hδ
  have hT_succ : ∀ k, T_of k + δ = T_of (k + 1) := fun k ↦ by
    dsimp only [T_of]; push_cast; ring
  have hv₀_R : ‖v₀‖ ≤ R := hv₀_le.trans (le_max_left _ _)
  have hw₀_R : ‖w₀‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  let sol : ∀ k : ℕ,
      { p : (ℝ → CZeroOmega Ω) ×
          (ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) //
        IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le (hT_pos k) v₀ w₀ p.1 p.2 } :=
    Nat.rec
      (by
        have hex₁ := exists_mildKlausmeierSolution_of_bound hα hα1 hJ hΩ hd_v hd_w
          A B hB.le (T := T_of 0) hR (hT_pos 0)
          (by dsimp [T_of]; norm_num; exact le_rfl) hv₀_R hw₀_R
        exact ⟨(hex₁.choose, hex₁.choose_spec.choose), hex₁.choose_spec.choose_spec.1⟩)
      (fun k prev ↦ by
        have hinv := mem_invariantRegion_of_isMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w hA hB
          (hT_pos k) hv₀ hw₀ hv₀_le prev.2 (T_of k) ⟨(hT_pos k).le, le_rfl⟩
        have hv_k : ‖prev.1.1 (T_of k)‖ ≤ R := CZeroOmega.norm_le_iff.mpr
          ⟨hR, fun x ↦ abs_le.2 ⟨by linarith [(hinv.1 x).1], (hinv.1 x).2.trans (le_max_left _ _)⟩⟩
        have hw_k : ‖prev.1.2 (T_of k)‖ ≤ R := (DirichletC0Space.norm_le_iff _ hR).mpr fun x ↦
          abs_le.2 ⟨by linarith [(hinv.2 x).1], (hinv.2 x).2.trans (le_max_right _ _)⟩
        have hex := exists_mildKlausmeierSolution_of_bound hα hα1 hJ hΩ hd_v hd_w
          A B hB.le hR hδ le_rfl hv_k hw_k
        have hcat := isMildKlausmeierSolution_concat hα hα1 hJ hΩ (hT_pos k) hδ prev.2
          hex.choose_spec.choose_spec.1
        have hmono := isMildKlausmeierSolution_mono hα hα1 hJ hΩ (hT_pos (k + 1))
          (add_pos (hT_pos k) hδ) (hT_succ k).ge hcat
        exact ⟨(_, _), hmono⟩)
  have hagree : ∀ k m : ℕ, k ≤ m → ∀ t ∈ Set.Icc 0 (T_of k),
      (sol m).1.1 t = (sol k).1.1 t ∧ (sol m).1.2 t = (sol k).1.2 t := fun k m hkm ↦ by
    have hle : T_of k ≤ T_of m := by
      dsimp only [T_of]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hkm 1) hδ.le
    exact isMildKlausmeierSolution_unique hα hα1 hJ hΩ hd_v hd_w A B hB.le (hT_pos k) v₀ w₀
      (isMildKlausmeierSolution_mono hα hα1 hJ hΩ (hT_pos k) (hT_pos m) hle (sol m).2) (sol k).2
  let k_of : ℝ → ℕ := fun t ↦ Nat.floor (max t 0 / δ)
  let v : ℝ → CZeroOmega Ω := fun t ↦ (sol (k_of t)).1.1 t
  let w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun t ↦ (sol (k_of t)).1.2 t
  have hk_bd : ∀ {t : ℝ} (ht : 0 ≤ t), t ≤ T_of (k_of t) := fun {t} ht ↦ by
    have h1 : t / δ < (k_of t : ℝ) + 1 := by
      dsimp only [k_of]; rw [max_eq_left ht]; exact Nat.lt_floor_add_one _
    exact ((div_lt_iff₀ hδ).mp h1).le
  have hsol_all : ∀ T (hT : 0 < T),
      IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v w := fun T hT ↦ by
    let N : ℕ := Nat.floor (T / δ) + 1
    have hTN : T ≤ T_of N := by
      have h1 : T / δ < (Nat.floor (T / δ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : T ≤ ((Nat.floor (T / δ) : ℝ) + 1) * δ := ((div_lt_iff₀ hδ).mp h1).le
      have h3 : ((Nat.floor (T / δ) : ℝ) + 1) * δ ≤ T_of N := by
        dsimp only [T_of, N]; push_cast; nlinarith [hδ.le]
      exact h2.trans h3
    have hmono := isMildKlausmeierSolution_mono hα hα1 hJ hΩ hT (hT_pos N) hTN (sol N).2
    refine isMildKlausmeierSolution_congr hα hα1 hJ hΩ (fun t ht ↦ ?_) (fun t ht ↦ ?_) hmono
    · have hkN : k_of t ≤ N := by
        have h1 : t / δ ≤ T / δ := div_le_div_of_nonneg_right ht.2 hδ.le
        dsimp only [k_of, N]; rw [max_eq_left ht.1]
        exact (Nat.floor_mono h1).trans (Nat.le_succ _)
      exact (hagree (k_of t) N hkN t ⟨ht.1, hk_bd ht.1⟩).1
    · have hkN : k_of t ≤ N := by
        have h1 : t / δ ≤ T / δ := div_le_div_of_nonneg_right ht.2 hδ.le
        dsimp only [k_of, N]; rw [max_eq_left ht.1]
        exact (Nat.floor_mono h1).trans (Nat.le_succ _)
      exact (hagree (k_of t) N hkN t ⟨ht.1, hk_bd ht.1⟩).2
  refine ⟨v, w, hsol_all, fun t ht ↦ ?_, fun t ht ↦ ?_, fun T hT v' w' hsol' ↦
    isMildKlausmeierSolution_unique hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ hsol' (hsol_all T hT)⟩
  · have hT1 : 0 < t + 1 := by linarith
    have hd := hasDerivWithinAt_of_isMildKlausmeierSolution hα hα1 hJ hΩ (hsol_all (t + 1) hT1)
      t ⟨ht, by linarith⟩
    refine hd.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio (t + 1), isOpen_Iio.mem_nhds (lt_add_one t), fun s hs ↦ ⟨hs.2, hs.1⟩⟩
  · have hT1 : 0 < t + 1 := by linarith
    exact mem_invariantRegion_of_isMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w hA hB hT1
      hv₀ hw₀ hv₀_le (hsol_all (t + 1) hT1) t ⟨ht, by linarith⟩

end GlobalWellPosedness

end Papers.arxiv_2601_06681
