module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Kamimoto, Hiromichi Mizuno, Toshihiro
   Nose, "Analytic continuation of local zeta functions to a slit complex plane: the
   one-dimensional case", arXiv:2608.07972, https://arxiv.org/abs/2608.07972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.MellinTransform
public import Papers.arxiv_2608_07972.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Mellin Transforms of Continuous and Smooth Functions

This module formalizes Section 2 of Joe Kamimoto, Hiromichi Mizuno, and Toshihiro Nose,
*Analytic continuation of local zeta functions to a slit complex plane: the one-dimensional
case* (`arXiv:2608.07972`, `KMN260808.tex`).

We establish all valid upstream properties of the Mellin transform $\mathcal{M}[\psi](s)$ on
$(0, R)$ ($R \in (0, 1)$) — convergence half-plane holomorphy, the equivalences and implications
among the three boundary growth conditions at $0^+$, the iterated-derivative integral identities,
the convergence-radius lower bound $a + \mathrm{Re}(s_0)$ on the convergence half-plane, and the
integration-by-parts continuation in the smooth case $\psi(x) = x^a u(x)$ — and we provide
explicit, elementary machine-checked counterexamples refuting the general continuous-case claims
of Lemma 2.4 (`\label{lem:2.2}`, `KMN260808.tex:481-485`) and Theorem 2.2
(`KMN260808.tex:429-436`).

## Main declarations

* `Papers.arxiv_2608_07972.realMellin`: Mellin transform $\mathcal{M}[\psi](s)$ of a
  real-valued function $\psi : \mathbb{R} \to \mathbb{R}$, bridged directly to
  `MeasureTheory.mellin`.
* `Papers.arxiv_2608_07972.MellinCondA`, `MellinCondB`, `MellinCondC`: the three right-hand
  asymptotic conditions at $0^+$ from Section 2, with `mellinCondA_iff_mellinCondB`,
  `mellinCondB_imp_mellinCondC`, `mellinCondA_imp_mellinCondC`, and
  `exists_mellinCondC_not_mellinCondA`.
* `Papers.arxiv_2608_07972.realMellin_differentiableOn_rightHalfPlane`: holomorphy of
  $\mathcal{M}[\psi]$ on $\mathrm{Re}(s) > -a$ under $\psi(x) = O(x^a)$ as $x \to 0^+$.
* `Papers.arxiv_2608_07972.iteratedDeriv_realMellin_eq_log_integral` and
  `iteratedDeriv_realMellin_eq_exp_integral`: logarithmic and exponential integral formulas for
  $\mathcal{M}[\psi]^{(k)}(s)$.
* `Papers.arxiv_2608_07972.taylorPowerSeries` and
  `le_radius_taylorPowerSeries_of_differentiableOn_rightHalfPlane`: Taylor formal power series
  $\sum_{k=0}^\infty \frac{F^{(k)}(s_0)}{k!}(s - s_0)^k$ and lower bound $a + \mathrm{Re}(s_0)$
  on its radius of convergence.
* `Papers.arxiv_2608_07972.realMellin_smooth_ibp` and
  `slitContinuable_realMellin_of_smooth`: iterated integration-by-parts identity (with the
  exact sign $(-1)^{k+1}$) and holomorphic continuation to $\mathbb{C} \setminus (-\infty, -a]$
  when $\psi(x) = x^a u(x)$ with $u \in C^\infty$.
* `Papers.arxiv_2608_07972.oscillatingMellinKernel`, `not_lemma_2_4`, and `not_theorem_2_2`:
  continuous compactly-supported witness $\psi(x) = x^{1/2}\cos(\log x)(1 - x/r)$ on $(0, r)$
  satisfying $\lim_{x \to 0^+} \psi(x)/x^0 = 0$ whose Mellin transform has off-axis poles at
  $s = -\frac{1}{2} \pm i \in \mathbb{C} \setminus (-\infty, 0]$, refuting both Lemma 2.4 and
  Theorem 2.2.

## Source correspondence

* Equation `eqn:2.1` (`KMN260808.tex:370-373`) and half-plane holomorphy (`375-383`):
  `realMellin`, `realMellin_differentiableOn_rightHalfPlane`.
* Equation `eqn:2.2` and smooth continuation (`KMN260808.tex:396-424`):
  `realMellin_smooth_ibp`, `slitContinuable_realMellin_of_smooth`.
* Section 2 Remark (`KMN260808.tex:438-455`): `MellinCondA`, `MellinCondB`, `MellinCondC`,
  `mellinCondA_iff_mellinCondB`, `mellinCondB_imp_mellinCondC`.
* Equation `eqn:2.3` and half-plane radius bound (`KMN260808.tex:465-476`):
  `taylorPowerSeries`, `le_radius_taylorPowerSeries_of_differentiableOn_rightHalfPlane`.
* Equations `eqn:2.5` and `eqn:2.6` (`KMN260808.tex:510-520`):
  `iteratedDeriv_realMellin_eq_log_integral`, `iteratedDeriv_realMellin_eq_exp_integral`.
* Refutation of Lemma 2.4 (`\label{lem:2.2}`, `KMN260808.tex:481-485`) and Theorem 2.2
  (`KMN260808.tex:429-436`): `not_lemma_2_4`, `not_theorem_2_2`.

## Formalization Notes

* In Equation `eqn:2.2` (`KMN260808.tex:408`), $k + 1$ integrations by parts yield the sign
  $(-1)^{k+1}$ rather than $(-1)^k$; `realMellin_smooth_ibp` records the exact $(-1)^{k+1}$
  factor.
* Lemma 2.4 (`\label{lem:2.2}`, `KMN260808.tex:481-485`) and Theorem 2.2
  (`KMN260808.tex:429-436`) do not hold for general continuous $\psi$: in the Weierstrass
  approximation step (`KMN260808.tex:766-805`), the approximating polynomial depends on $k$, so
  its complex-domain supremum cannot be treated as independent of $k$ when taking
  $\limsup_{k \to \infty}$. Both statements are refuted under all Section 2 standing and local
  assumptions by `not_lemma_2_4` and `not_theorem_2_2`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_07972

open MeasureTheory Complex Filter Set Asymptotics
open scoped Topology ENNReal NNReal Interval

/-! ### Mellin transform and right-hand asymptotic conditions -/

/-- The Mellin transform $\mathcal{M}[\psi](s) = \int_0^\infty x^{s-1} \psi(x)\,dx$ of a
real-valued function $\psi : \mathbb{R} \to \mathbb{R}$, defined via `MeasureTheory.mellin`. -/
noncomputable def realMellin (ψ : ℝ → ℝ) (s : ℂ) : ℂ :=
  mellin (fun x : ℝ ↦ Complex.ofReal (ψ x)) s

theorem realMellin_def (ψ : ℝ → ℝ) (s : ℂ) :
    realMellin ψ s = mellin (fun x : ℝ ↦ Complex.ofReal (ψ x)) s := by rfl

/-- Explicit integral representation $\mathcal{M}[\psi](s) = \int_0^\infty x^{s-1} \psi(x)\,dx$. -/
theorem realMellin_eq_integral (ψ : ℝ → ℝ) (s : ℂ) :
    realMellin ψ s = ∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (s - 1) * Complex.ofReal (ψ x) := by
  rw [realMellin_def, mellin]
  rfl

/-- Condition (A): the finite right-hand limit $\lim_{x \to 0^+} \psi(x) / x^a$ exists in
$\mathbb{R}$. -/
def MellinCondA (ψ : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ L : ℝ, Tendsto (fun x : ℝ ↦ ψ x / x ^ a) (𝓝[>] 0) (𝓝 L)

@[simp]
theorem mellinCondA_iff {ψ : ℝ → ℝ} {a : ℝ} :
    MellinCondA ψ a ↔ ∃ L : ℝ, Tendsto (fun x : ℝ ↦ ψ x / x ^ a) (𝓝[>] 0) (𝓝 L) := by rfl

/-- Condition (B): there exists a continuous function $g$ on $[0, R)$ such that
$\psi(x) = x^a g(x)$ for all $x \in (0, R)$. -/
def MellinCondB (ψ : ℝ → ℝ) (R a : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ico 0 R) ∧ ∀ x ∈ Set.Ioo 0 R, ψ x = x ^ a * g x

@[simp]
theorem mellinCondB_iff {ψ : ℝ → ℝ} {R a : ℝ} :
    MellinCondB ψ R a ↔
      ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ico 0 R) ∧ ∀ x ∈ Set.Ioo 0 R, ψ x = x ^ a * g x := by rfl

/-- Condition (C): $\psi(x) = O(x^a)$ as $x \to 0^+$. -/
def MellinCondC (ψ : ℝ → ℝ) (a : ℝ) : Prop :=
  ψ =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ a)

@[simp]
theorem mellinCondC_iff {ψ : ℝ → ℝ} {a : ℝ} :
    MellinCondC ψ a ↔ ψ =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ a) := by rfl

/-- For any $R > 0$ and $\psi$ continuous on $(0, R)$, the existence of
$\lim_{x \to 0^+} \psi(x)/x^a$ is equivalent to the continuous factorization
$\psi(x) = x^a g(x)$ on $(0, R)$ with $g \in C([0, R))$. -/
theorem mellinCondA_iff_mellinCondB {ψ : ℝ → ℝ} {R a : ℝ} (hR : 0 < R)
    (hψ : ContinuousOn ψ (Set.Ioo 0 R)) :
    MellinCondA ψ a ↔ MellinCondB ψ R a := by
  rw [mellinCondA_iff, mellinCondB_iff]
  constructor
  · rintro ⟨L, hL⟩
    let g : ℝ → ℝ := fun x ↦ if x = 0 then L else ψ x / x ^ a
    refine ⟨g, ?_, ?_⟩
    · intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · rw [Metric.continuousWithinAt_iff]
        intro ε hε
        rw [Metric.tendsto_nhdsWithin_nhds] at hL
        obtain ⟨δ, hδ, hball⟩ := hL ε hε
        refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
        rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
        · simp [g, hε]
        · have hy_ne : y ≠ 0 := ne_of_gt hy_pos
          simpa [g, hy_ne] using hball hy_pos hyd
      · have hxIoo : x ∈ Set.Ioo 0 R := ⟨hx_pos, hx.2⟩
        have hcont_div : ContinuousOn (fun y : ℝ ↦ ψ y / y ^ a) (Set.Ioo 0 R) :=
          hψ.div (continuousOn_id.rpow_const fun y hy ↦ Or.inl (ne_of_gt hy.1))
            fun y hy ↦ ne_of_gt (Real.rpow_pos_of_pos hy.1 a)
        have hcongr : Set.EqOn g (fun y : ℝ ↦ ψ y / y ^ a) (Set.Ioo 0 R) :=
          fun y hy ↦ by simp [g, ne_of_gt hy.1]
        exact ((hcont_div.congr hcongr).continuousAt (isOpen_Ioo.mem_nhds hxIoo)).continuousWithinAt
    · intro x hx
      have hx_ne : x ≠ 0 := ne_of_gt hx.1
      simp only [g, hx_ne, ↓reduceIte]
      exact (mul_div_cancel₀ (ψ x) (ne_of_gt (Real.rpow_pos_of_pos hx.1 a))).symm
  · rintro ⟨g, hg_cont, hψ_eq⟩
    refine ⟨g 0, ?_⟩
    have hg0 : ContinuousWithinAt g (Set.Ico 0 R) 0 := hg_cont 0 ⟨le_rfl, hR⟩
    have hg_right : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      rw [Metric.continuousWithinAt_iff] at hg0
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hg0 ε hε
      refine ⟨min δ R, lt_min hδ hR, fun y hy hyd ↦ ?_⟩
      have hy_lt_R : y < R := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hy] at hyd
        exact lt_of_lt_of_le hyd (min_le_right δ R)
      have hy_lt_δ : dist y 0 < δ := lt_of_lt_of_le hyd (min_le_left δ R)
      exact hball ⟨hy.le, hy_lt_R⟩ hy_lt_δ
    refine hg_right.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with x hx
    rw [hψ_eq x hx, mul_div_cancel_left₀ _ (ne_of_gt (Real.rpow_pos_of_pos hx.1 a))]

/-- Condition (B) implies Condition (C): $\psi(x) = x^a g(x)$ with $g \in C([0, R))$ yields
$\psi(x) = O(x^a)$ as $x \to 0^+$. -/
theorem mellinCondB_imp_mellinCondC {ψ : ℝ → ℝ} {R a : ℝ} (hR : 0 < R)
    (hB : MellinCondB ψ R a) : MellinCondC ψ a := by
  rw [mellinCondB_iff] at hB
  rw [mellinCondC_iff, isBigO_iff]
  obtain ⟨g, hg_cont, hψ_eq⟩ := hB
  have hg0 : ContinuousWithinAt g (Set.Ico 0 R) 0 := hg_cont 0 ⟨le_rfl, hR⟩
  rw [Metric.continuousWithinAt_iff] at hg0
  obtain ⟨δ, hδ, hball⟩ := hg0 1 zero_lt_one
  refine ⟨|g 0| + 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hR)] with x hx
  have hxR : x ∈ Set.Ioo 0 R := ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_right δ R)⟩
  have hxd : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact lt_of_lt_of_le hx.2 (min_le_left δ R)
  have hgx : |g x| ≤ |g 0| + 1 := by
    have hd := hball ⟨hx.1.le, hxR.2⟩ hxd
    rw [Real.dist_eq] at hd
    linarith [abs_sub_abs_le_abs_sub (g x) (g 0)]
  rw [hψ_eq x hxR, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hgx (abs_nonneg _)

/-- Condition (A) implies Condition (C). -/
theorem mellinCondA_imp_mellinCondC {ψ : ℝ → ℝ} {a : ℝ} (hA : MellinCondA ψ a) :
    MellinCondC ψ a := by
  rw [mellinCondA_iff] at hA
  rw [mellinCondC_iff, isBigO_iff]
  obtain ⟨L, hL⟩ := hA
  rw [Metric.tendsto_nhdsWithin_nhds] at hL
  obtain ⟨δ, hδ, hball⟩ := hL 1 zero_lt_one
  refine ⟨|L| + 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
  have hxd : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2
  have hd := hball hx.1 hxd
  rw [Real.dist_eq] at hd
  have hquot : |ψ x / x ^ a| ≤ |L| + 1 := by
    linarith [abs_sub_abs_le_abs_sub (ψ x / x ^ a) L]
  have hrpos : 0 < x ^ a := Real.rpow_pos_of_pos hx.1 a
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrpos]
  rw [abs_div, abs_of_pos hrpos, div_le_iff₀ hrpos] at hquot
  exact hquot

/-- Condition (C) is strictly weaker than Condition (A): for every $a \in \mathbb{R}$,
$x \mapsto x^a \sin(\log x)$ is continuous on $(0, \infty)$ and $O(x^a)$ as $x \to 0^+$, but
$\psi(x)/x^a = \sin(\log x)$ has no limit at $0^+$. -/
theorem exists_mellinCondC_not_mellinCondA (a : ℝ) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Ioi 0) ∧ MellinCondC ψ a ∧ ¬ MellinCondA ψ a := by
  let ψ : ℝ → ℝ := fun x ↦ x ^ a * Real.sin (Real.log x)
  refine ⟨ψ, ?_, ?_, ?_⟩
  · refine (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul ?_
    exact Real.continuous_sin.comp_continuousOn
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx)
  · rw [mellinCondC_iff, isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x _
    simp only [ψ, Real.norm_eq_abs, abs_mul, one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · rintro ⟨L, hL⟩
    let xseq : ℕ → ℝ := fun n ↦ Real.exp (-(2 * (n : ℝ) * Real.pi))
    let yseq : ℕ → ℝ := fun n ↦ Real.exp (-(2 * (n : ℝ) * Real.pi + Real.pi / 2))
    have hx_tend : Tendsto xseq atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Real.tendsto_exp_atBot.comp ?_, Eventually.of_forall fun _ ↦ Real.exp_pos _⟩
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
      exact Filter.tendsto_neg_atTop_atBot.comp (h1.congr fun _ ↦ by ring)
    have hy_tend : Tendsto yseq atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Real.tendsto_exp_atBot.comp ?_, Eventually.of_forall fun _ ↦ Real.exp_pos _⟩
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi) + Real.pi / 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).atTop_add tendsto_const_nhds
      exact Filter.tendsto_neg_atTop_atBot.comp (h1.congr fun _ ↦ by ring)
    have hxL : Tendsto (fun n ↦ ψ (xseq n) / (xseq n) ^ a) atTop (𝓝 L) := hL.comp hx_tend
    have hyL : Tendsto (fun n ↦ ψ (yseq n) / (yseq n) ^ a) atTop (𝓝 L) := hL.comp hy_tend
    have hx0 : ∀ n, ψ (xseq n) / (xseq n) ^ a = 0 := by
      intro n
      have hpos : 0 < (xseq n) ^ a := Real.rpow_pos_of_pos (Real.exp_pos _) a
      dsimp [ψ, xseq]
      rw [mul_div_cancel_left₀ _ (ne_of_gt hpos), Real.log_exp, Real.sin_neg]
      have hsin : Real.sin (2 * (n : ℝ) * Real.pi) = 0 := by
        have : 2 * (n : ℝ) * Real.pi = ((2 * n : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [this, Real.sin_int_mul_pi]
      simp [hsin]
    have hy1 : ∀ n, ψ (yseq n) / (yseq n) ^ a = -1 := by
      intro n
      have hpos : 0 < (yseq n) ^ a := Real.rpow_pos_of_pos (Real.exp_pos _) a
      dsimp [ψ, yseq]
      rw [mul_div_cancel_left₀ _ (ne_of_gt hpos), Real.log_exp, Real.sin_neg]
      have hsin : Real.sin (2 * (n : ℝ) * Real.pi + Real.pi / 2) = 1 := by
        have : 2 * (n : ℝ) * Real.pi + Real.pi / 2 =
            Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by ring
        rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      simp [hsin]
    have hL0 : L = 0 := tendsto_nhds_unique hxL (by simpa only [hx0] using tendsto_const_nhds)
    have hL1 : L = -1 := tendsto_nhds_unique hyL (by simpa only [hy1] using tendsto_const_nhds)
    linarith

/-! ### Holomorphy and iterated derivatives on the convergence half-plane -/

private lemma isBigO_atTop_of_eq_zero_ge {ψ : ℝ → ℝ} {R : ℝ} (hsupp : ∀ x ≥ R, ψ x = 0)
    (M : ℝ) : (fun x : ℝ ↦ Complex.ofReal (ψ x)) =O[atTop] (fun x : ℝ ↦ x ^ (-M)) := by
  rw [isBigO_iff]
  refine ⟨0, ?_⟩
  filter_upwards [Filter.Ici_mem_atTop R] with x hx
  simp [hsupp x hx]

private lemma isBigO_zero_ofReal_of_mellinCondC {ψ : ℝ → ℝ} {a : ℝ} (hC : MellinCondC ψ a) :
    (fun x : ℝ ↦ Complex.ofReal (ψ x)) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-(-a))) := by
  rw [mellinCondC_iff, isBigO_iff] at hC
  obtain ⟨c, hc⟩ := hC
  rw [isBigO_iff]
  exact ⟨c, by simpa [neg_neg] using hc⟩

/-- If $\psi$ is continuous on $(0, \infty)$, vanishes on $[R, \infty)$ ($R > 0$), and satisfies
$\psi(x) = O(x^a)$ as $x \to 0^+$, then $\mathcal{M}[\psi](s)$ is holomorphic on
$\mathrm{Re}(s) > -a$. -/
theorem realMellin_differentiableOn_rightHalfPlane {ψ : ℝ → ℝ} {R a : ℝ}
    (hcont : ContinuousOn ψ (Set.Ioi 0)) (hsupp : ∀ x ≥ R, ψ x = 0) (hC : MellinCondC ψ a) :
    DifferentiableOn ℂ (realMellin ψ) (rightHalfPlane a) := by
  intro s hs
  have hs_re : -a < s.re := mem_rightHalfPlane_iff.mp hs
  have hloc : LocallyIntegrableOn (fun x : ℝ ↦ Complex.ofReal (ψ x)) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  exact (mellin_differentiableAt_of_isBigO_rpow hloc
    (isBigO_atTop_of_eq_zero_ge hsupp (s.re + 1)) (lt_add_one s.re)
    (isBigO_zero_ofReal_of_mellinCondC hC) hs_re).differentiableWithinAt

private lemma mellinCondC_log_pow_mul {ψ : ℝ → ℝ} {a b : ℝ} (hab : b < a)
    (hC : MellinCondC ψ a) :
    ∀ k : ℕ, MellinCondC (fun x : ℝ ↦ (Real.log x) ^ k * ψ x) b
  | 0 => by
    rw [mellinCondC_iff] at hC ⊢
    refine (hC.congr' (Eventually.of_forall fun x ↦ by simp) EventuallyEq.rfl).trans ?_
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx.1 a),
      abs_of_pos (Real.rpow_pos_of_pos hx.1 b), one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hab.le
  | k + 1 => by
    let ε := (a - b) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let mid := a - ε
    have ih := mellinCondC_log_pow_mul (b := mid) (by dsimp [mid]; linarith) hC k
    rw [mellinCondC_iff, isBigO_iff] at ih ⊢
    obtain ⟨c, hc⟩ := ih
    let c' := max c 0
    refine ⟨(1 / ε) * c', ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hc] with x hx hcx
    have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
    have hlog_bound : |Real.log x| ≤ (1 / ε) * x ^ (-ε) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx.1 (-ε))
      rw [Real.log_rpow hx.1] at h1
      rw [abs_of_neg hlog_neg, one_div, inv_mul_eq_div, le_div_iff₀' hε]
      linarith
    rw [pow_succ', mul_assoc, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hx.1 b)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx.1 mid)] at hcx
    have hcx' : |(Real.log x) ^ k * ψ x| ≤ c' * x ^ mid :=
      hcx.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (Real.rpow_pos_of_pos hx.1 mid).le)
    calc
      |Real.log x| * |(Real.log x) ^ k * ψ x|
        ≤ ((1 / ε) * x ^ (-ε)) * (c' * x ^ mid) :=
          mul_le_mul hlog_bound hcx' (abs_nonneg _)
            (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hx.1 _).le)
      _ = ((1 / ε) * c') * (x ^ (-ε) * x ^ mid) := by ring
      _ = ((1 / ε) * c') * x ^ b := by
          rw [← Real.rpow_add hx.1]
          congr 2; dsimp [mid, ε]; ring

private lemma continuousOn_log_pow_mul {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ioi 0))
    (k : ℕ) : ContinuousOn (fun x : ℝ ↦ (Real.log x) ^ k * ψ x) (Set.Ioi 0) := by
  have hlog : ContinuousOn Real.log (Set.Ioi 0) :=
    Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx
  exact (hlog.pow k).mul hcont

private lemma iteratedDeriv_realMellin_eq_realMellin_log {ψ : ℝ → ℝ} {R a : ℝ}
    (hcont : ContinuousOn ψ (Set.Ioi 0)) (hsupp : ∀ x ≥ R, ψ x = 0) (hC : MellinCondC ψ a)
    (k : ℕ) :
    Set.EqOn (iteratedDeriv k (realMellin ψ))
      (realMellin (fun x : ℝ ↦ (Real.log x) ^ k * ψ x)) (rightHalfPlane a) := by
  induction k with
  | zero => intro s _; simp [realMellin_def]
  | succ k ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have heq_nhds : iteratedDeriv k (realMellin ψ) =ᶠ[𝓝 s]
        realMellin (fun x : ℝ ↦ (Real.log x) ^ k * ψ x) :=
      Filter.eventuallyEq_of_mem ((isOpen_rightHalfPlane a).mem_nhds hs) ih
    rw [heq_nhds.deriv_eq]
    have hs_re : -a < s.re := mem_rightHalfPlane_iff.mp hs
    let b : ℝ := (a - s.re) / 2
    have hCk := mellinCondC_log_pow_mul (b := b) (by dsimp [b]; linarith) hC k
    have hcont_k := continuousOn_log_pow_mul hcont k
    have hsupp_k : ∀ x ≥ R, (Real.log x) ^ k * ψ x = 0 := fun x hx ↦ by simp [hsupp x hx]
    have hloc : LocallyIntegrableOn
        (fun x : ℝ ↦ Complex.ofReal ((Real.log x) ^ k * ψ x)) (Set.Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn hcont_k).locallyIntegrableOn measurableSet_Ioi
    have hd := (mellin_hasDerivAt_of_isBigO_rpow hloc
      (isBigO_atTop_of_eq_zero_ge hsupp_k (s.re + 1)) (lt_add_one s.re)
      (isBigO_zero_ofReal_of_mellinCondC hCk) (by dsimp [b]; linarith)).2.deriv
    change deriv (mellin (fun x : ℝ ↦ Complex.ofReal ((Real.log x) ^ k * ψ x))) s =
      mellin (fun x : ℝ ↦ Complex.ofReal ((Real.log x) ^ (k + 1) * ψ x)) s
    rw [hd]
    congr 1; ext x
    simp [pow_succ', mul_assoc, Complex.real_smul]

/-- For $s \in \mathrm{rightHalfPlane}\;a$, the $k$-th complex derivative of $\mathcal{M}[\psi]$
is given by $\int_0^R x^{s-1} (\log x)^k \psi(x)\,dx$. -/
theorem iteratedDeriv_realMellin_eq_log_integral {ψ : ℝ → ℝ} {R a : ℝ} (hR : 0 < R)
    (hcont : ContinuousOn ψ (Set.Ioi 0)) (hsupp : ∀ x ≥ R, ψ x = 0) (hC : MellinCondC ψ a)
    (k : ℕ) {s : ℂ} (hs : s ∈ rightHalfPlane a) :
    iteratedDeriv k (realMellin ψ) s =
      ∫ x : ℝ in Set.Ioo 0 R,
        (x : ℂ) ^ (s - 1) * (Complex.ofReal (Real.log x)) ^ k * Complex.ofReal (ψ x) := by
  rw [iteratedDeriv_realMellin_eq_realMellin_log hcont hsupp hC k hs, realMellin_eq_integral]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 R ∪ Set.Ici R := by
    ext x
    exact ⟨fun hx ↦ (lt_or_ge x R).imp (fun h ↦ ⟨hx, h⟩) id,
      fun h ↦ h.elim And.left (lt_of_lt_of_le hR)⟩
  have hdisj : Disjoint (Set.Ioo 0 R) (Set.Ici R) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1.2
  let g : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 1) * Complex.ofReal ((Real.log x) ^ k * ψ x)
  have hg_zero : ∫ x in Set.Ici R, g x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [g, hsupp x hx]
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
    have hs_re : -a < s.re := mem_rightHalfPlane_iff.mp hs
    let b : ℝ := (a - s.re) / 2
    have hCk := mellinCondC_log_pow_mul (b := b) (by dsimp [b]; linarith) hC k
    have hcont_k := continuousOn_log_pow_mul hcont k
    have hsupp_k : ∀ x ≥ R, (Real.log x) ^ k * ψ x = 0 := fun x hx ↦ by simp [hsupp x hx]
    have hloc : LocallyIntegrableOn
        (fun x : ℝ ↦ Complex.ofReal ((Real.log x) ^ k * ψ x)) (Set.Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn hcont_k).locallyIntegrableOn measurableSet_Ioi
    exact mellinConvergent_of_isBigO_rpow hloc
      (isBigO_atTop_of_eq_zero_ge hsupp_k (s.re + 1)) (lt_add_one s.re)
      (isBigO_zero_ofReal_of_mellinCondC hCk) (by dsimp [b]; linarith)
  change ∫ x in Set.Ioi 0, g x = _
  rw [hsplit, setIntegral_union hdisj measurableSet_Ici
    (hg_int.mono_set (by rw [hsplit]; exact subset_union_left))
    (hg_int.mono_set (by rw [hsplit]; exact subset_union_right)), hg_zero, add_zero]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  dsimp [g]; push_cast; ring

/-- Changing variables via $x = e^{-y}$ ($r = -\log R > 0$ for $R \in (0, 1)$) yields
$\mathcal{M}[\psi]^{(k)}(s) = (-1)^k \int_{-\log R}^\infty y^k e^{-sy} \psi(e^{-y})\,dy$. -/
theorem iteratedDeriv_realMellin_eq_exp_integral {ψ : ℝ → ℝ} {R a : ℝ} (hR : R ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn ψ (Set.Ioi 0)) (hsupp : ∀ x ≥ R, ψ x = 0) (hC : MellinCondC ψ a)
    (k : ℕ) {s : ℂ} (hs : s ∈ rightHalfPlane a) :
    iteratedDeriv k (realMellin ψ) s =
      (-1 : ℂ) ^ k * ∫ y : ℝ in Set.Ioi (-Real.log R),
        (y : ℂ) ^ k * Complex.exp (-s * (y : ℂ)) * Complex.ofReal (ψ (Real.exp (-y))) := by
  rw [iteratedDeriv_realMellin_eq_log_integral hR.1 hcont hsupp hC k hs]
  let φ_exp : ℝ → ℝ := fun y ↦ Real.exp (-y)
  have himg : φ_exp '' Set.Ioi (-Real.log R) = Set.Ioo 0 R := by
    ext x; simp only [φ_exp, mem_image, mem_Ioi, mem_Ioo]
    refine ⟨?_, fun ⟨hx0, hxR⟩ ↦ ⟨-Real.log x, by linarith [Real.log_lt_log hx0 hxR],
      by simp [Real.exp_log hx0]⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨Real.exp_pos _, (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log hR.1)⟩
  have hderiv : ∀ y ∈ Set.Ioi (-Real.log R),
      HasDerivWithinAt φ_exp (-Real.exp (-y)) (Set.Ioi (-Real.log R)) y :=
    fun y _ ↦ ((hasDerivAt_neg y).exp.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn φ_exp (Set.Ioi (-Real.log R)) :=
    fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  have hexp_pos : 0 < Real.exp (-y) := Real.exp_pos (-y)
  have hexp_ne : Complex.ofReal (Real.exp (-y)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hexp_pos)
  rw [abs_neg, abs_of_pos hexp_pos, Complex.real_smul]
  dsimp [φ_exp]
  rw [Complex.cpow_def_of_ne_zero hexp_ne, ← Complex.ofReal_log hexp_pos.le,
    Real.log_exp, Complex.ofReal_exp, Complex.ofReal_neg]
  have hexp_mul : Complex.exp (-(y : ℂ)) * Complex.exp (-(y : ℂ) * (s - 1)) =
      Complex.exp (-s * (y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hpow : (-(y : ℂ)) ^ k = (-1 : ℂ) ^ k * (y : ℂ) ^ k := by
    rw [← mul_pow]; congr 1; ring
  calc
    _ = (Complex.exp (-(y : ℂ)) * Complex.exp (-(y : ℂ) * (s - 1))) *
          (-(y : ℂ)) ^ k * Complex.ofReal (ψ (Real.exp (-y))) := by ring
    _ = (-1 : ℂ) ^ k * ((y : ℂ) ^ k * Complex.exp (-s * (y : ℂ)) *
          Complex.ofReal (ψ (Real.exp (-y)))) := by
        rw [hexp_mul, hpow]; ring

/-! ### Taylor series carrier and half-plane convergence radius -/

/-- The Taylor formal power series $\sum_{k=0}^\infty \frac{F^{(k)}(s_0)}{k!} w^k$ of a complex
function $F : \mathbb{C} \to \mathbb{C}$ centered at $s_0 \in \mathbb{C}$. -/
noncomputable def taylorPowerSeries (F : ℂ → ℂ) (s₀ : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun k ↦ iteratedDeriv k F s₀ / (k.factorial : ℂ))

theorem taylorPowerSeries_def (F : ℂ → ℂ) (s₀ : ℂ) :
    taylorPowerSeries F s₀ =
      FormalMultilinearSeries.ofScalars ℂ (fun k ↦ iteratedDeriv k F s₀ / (k.factorial : ℂ)) := by
  rfl

@[simp]
theorem taylorPowerSeries_coeff (F : ℂ → ℂ) (s₀ : ℂ) (k : ℕ) :
    (taylorPowerSeries F s₀).coeff k = iteratedDeriv k F s₀ / (k.factorial : ℂ) := by
  rw [taylorPowerSeries_def, FormalMultilinearSeries.coeff_ofScalars]

/-- Evaluating the $k$-th homogeneous term of `taylorPowerSeries F s₀` on $s - s_0$ yields the
Taylor term $\frac{F^{(k)}(s_0)}{k!}(s - s_0)^k$. -/
theorem taylorPowerSeries_apply (F : ℂ → ℂ) (s₀ s : ℂ) (k : ℕ) :
    taylorPowerSeries F s₀ k (fun _ ↦ s - s₀) =
      (iteratedDeriv k F s₀ / (k.factorial : ℂ)) * (s - s₀) ^ k := by
  rw [taylorPowerSeries_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- If $F$ is holomorphic on `rightHalfPlane a` and $s_0 \in \mathrm{rightHalfPlane}\;a$, then
the radius of convergence of `taylorPowerSeries F s₀` is at least $a + \mathrm{Re}(s_0)$. -/
theorem le_radius_taylorPowerSeries_of_differentiableOn_rightHalfPlane {F : ℂ → ℂ} {a : ℝ}
    {s₀ : ℂ} (hF : DifferentiableOn ℂ F (rightHalfPlane a)) (hs₀ : s₀ ∈ rightHalfPlane a) :
    ENNReal.ofReal (a + s₀.re) ≤ (taylorPowerSeries F s₀).radius := by
  have hs₀_re : -a < s₀.re := mem_rightHalfPlane_iff.mp hs₀
  refine le_of_forall_lt fun r hr ↦ ?_
  cases r with
  | top => exact absurd hr (not_lt_of_ge le_top)
  | coe r₀ =>
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r₀) with hr₀_zero | hr₀_pos
    · rw [← hr₀_zero]
      have hana : AnalyticAt ℂ F s₀ := hF.analyticAt ((isOpen_rightHalfPlane a).mem_nhds hs₀)
      have hfps : HasFPowerSeriesAt F (taylorPowerSeries F s₀) s₀ := by
        rw [taylorPowerSeries_def]
        exact hana.hasFPowerSeriesAt
      obtain ⟨ε, hε⟩ := hfps
      simpa using lt_of_lt_of_le hε.r_pos hε.r_le
    · have hr₀_lt : (r₀ : ℝ) < a + s₀.re := ENNReal.coe_lt_ofReal.mp hr
      let R₁_val : ℝ := ((r₀ : ℝ) + (a + s₀.re)) / 2
      have hR₁_pos : 0 < R₁_val := by
        have : 0 < (r₀ : ℝ) := by exact_mod_cast hr₀_pos
        dsimp [R₁_val]; linarith
      let R₁ : ℝ≥0 := ⟨R₁_val, hR₁_pos.le⟩
      have hR₁_coe : (R₁ : ℝ) = R₁_val := rfl
      have hR₁_nnpos : 0 < R₁ := by exact_mod_cast hR₁_pos
      have hclosed : Metric.closedBall s₀ R₁ ⊆ rightHalfPlane a := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        rw [mem_rightHalfPlane_iff]
        have hre : |z.re - s₀.re| ≤ R₁_val := by
          rw [← hR₁_coe]
          simpa [sub_re] using (Complex.abs_re_le_norm (z - s₀)).trans hz
        rw [abs_le] at hre
        have hR₁_ub : R₁_val < a + s₀.re := by dsimp [R₁_val]; linarith
        linarith
      have hcauchy : HasFPowerSeriesOnBall F (cauchyPowerSeries F s₀ R₁) s₀ R₁ :=
        (hF.mono hclosed).hasFPowerSeriesOnBall hR₁_nnpos
      have hana : AnalyticAt ℂ F s₀ := hF.analyticAt ((isOpen_rightHalfPlane a).mem_nhds hs₀)
      have htaylor : HasFPowerSeriesAt F (taylorPowerSeries F s₀) s₀ := by
        rw [taylorPowerSeries_def]
        exact hana.hasFPowerSeriesAt
      have heq_ps : cauchyPowerSeries F s₀ R₁ = taylorPowerSeries F s₀ :=
        hcauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries htaylor
      rw [← heq_ps]
      have hlt_R₁ : (r₀ : ℝ≥0∞) < (R₁ : ℝ≥0∞) := by
        have : (r₀ : ℝ) < R₁_val := by dsimp [R₁_val]; linarith
        exact_mod_cast this
      exact lt_of_lt_of_le hlt_R₁ hcauchy.r_le

/-! ### Integration by parts and slit-plane continuation in the smooth case -/

private lemma iteratedDeriv_eq_zero_of_eq_zero_ge {u : ℝ → ℝ} {R : ℝ} {m : ℕ}
    (hcd : Continuous (iteratedDeriv m u)) (hsupp : ∀ x ≥ R, u x = 0) :
    ∀ x ≥ R, iteratedDeriv m u x = 0 := by
  intro x hx
  rcases lt_or_eq_of_le hx with hgt | rfl
  · have hev : u =ᶠ[𝓝 x] (0 : ℝ → ℝ) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun z hz ↦ hsupp z (le_of_lt hz)
    rw [Filter.EventuallyEq.iteratedDeriv_eq m hev, iteratedDeriv_const_zero]
  · have hlim : Tendsto (iteratedDeriv m u) (𝓝[>] R) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hev : u =ᶠ[𝓝 y] (0 : ℝ → ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) fun z hz ↦ hsupp z (le_of_lt hz)
      rw [Filter.EventuallyEq.iteratedDeriv_eq m hev, iteratedDeriv_const_zero]
    exact tendsto_nhds_unique (hcd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim

private lemma realMellin_smooth_ibp_step {u : ℝ → ℝ} {R b : ℝ} (hR : 0 < R)
    (hu : ContDiff ℝ 1 u) (hsupp : ∀ x ≥ R, u x = 0) {s : ℂ} (hs : s ∈ rightHalfPlane b) :
    realMellin (fun x : ℝ ↦ x ^ b * u x) s =
      (-(1 : ℂ) / (s + (b : ℂ))) * realMellin (fun x : ℝ ↦ x ^ (b + 1) * deriv u x) s := by
  have hs_re : -b < s.re := mem_rightHalfPlane_iff.mp hs
  have hsb_pos : 0 < (s + (b : ℂ)).re := by simp; linarith
  have hsb_ne : s + (b : ℂ) ≠ 0 := fun h ↦ by simp [h] at hsb_pos
  have hmellin_eq : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ioi 0) → (∀ x ≥ R, g x = 0) →
      MellinCondC g b →
      realMellin g s = ∫ x in Set.Ioo 0 R, (x : ℂ) ^ (s - 1) * Complex.ofReal (g x) := by
    intro g hgc hgs hgC
    simpa using iteratedDeriv_realMellin_eq_log_integral hR hgc hgs hgC 0 hs
  have hCb1 : MellinCondC (fun x : ℝ ↦ x ^ b * u x) b :=
    mellinCondB_imp_mellinCondC hR ⟨u, hu.continuous.continuousOn, fun _ _ ↦ rfl⟩
  have hCb2 : MellinCondC (fun x : ℝ ↦ x ^ (b + 1) * deriv u x) b := by
    have hB1 : MellinCondB (fun x : ℝ ↦ x ^ (b + 1) * deriv u x) R (b + 1) :=
      ⟨deriv u, (hu.continuous_deriv le_rfl).continuousOn, fun _ _ ↦ rfl⟩
    simpa using mellinCondC_log_pow_mul (a := b + 1) (b := b) (lt_add_one b)
      (mellinCondB_imp_mellinCondC hR hB1) 0
  have hcont1 : ContinuousOn (fun x : ℝ ↦ x ^ b * u x) (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul hu.continuous.continuousOn
  have hcont2 : ContinuousOn (fun x : ℝ ↦ x ^ (b + 1) * deriv u x) (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul
      (hu.continuous_deriv le_rfl).continuousOn
  have hsupp1 : ∀ x ≥ R, x ^ b * u x = 0 := fun x hx ↦ by simp [hsupp x hx]
  have hsupp2 : ∀ x ≥ R, x ^ (b + 1) * deriv u x = 0 := by
    intro x hx
    have hd0 : deriv u x = 0 := by
      rw [← iteratedDeriv_one]
      exact iteratedDeriv_eq_zero_of_eq_zero_ge
        (by simpa [iteratedDeriv_one] using hu.continuous_deriv le_rfl) hsupp x hx
    simp [hd0]
  rw [hmellin_eq _ hcont1 hsupp1 hCb1, hmellin_eq _ hcont2 hsupp2 hCb2]
  let F : ℝ → ℂ := fun x ↦ if x ≤ 0 then 0 else ((x : ℂ) ^ (s + (b : ℂ)) / (s + (b : ℂ))) *
    Complex.ofReal (u x)
  let F' : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s + (b : ℂ) - 1) * Complex.ofReal (u x) +
    ((x : ℂ) ^ (s + (b : ℂ)) / (s + (b : ℂ))) * Complex.ofReal (deriv u x)
  have hF_cont : ContinuousOn F (Set.Icc 0 R) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨Mu, hMu_pos, hMu⟩ : ∃ Mu > 0, ∀ y ∈ Set.Icc 0 R, |u y| ≤ Mu := by
        obtain ⟨y₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hR.le⟩
          hu.continuous.continuousOn.abs
        exact ⟨|u y₀| + 1, by positivity, fun y hy ↦ by linarith [show |u y| ≤ |u y₀| from hmax hy]⟩
      have hlim_rpow :
          Tendsto (fun y : ℝ ↦ y ^ (s.re + b) / ‖s + (b : ℂ)‖ * Mu) (𝓝[>] 0) (𝓝 0) := by
        have hpos_exp : 0 < s.re + b := by simpa using hsb_pos
        have hc : ContinuousAt (fun y : ℝ ↦ y ^ (s.re + b)) 0 :=
          Real.continuousAt_rpow_const 0 (s.re + b) (Or.inr hpos_exp.le)
        have hr0 : Tendsto (fun y : ℝ ↦ y ^ (s.re + b)) (𝓝[>] 0) (𝓝 0) := by
          simpa [Real.zero_rpow (ne_of_gt hpos_exp)] using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using (hr0.div_const ‖s + (b : ℂ)‖).mul_const Mu
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim_rpow
      obtain ⟨δ, hδ, hball⟩ := hlim_rpow ε hε
      refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simp [F, hε]
      · have hyn : ¬ y ≤ 0 := not_le.mpr hy_pos
        simp only [F, hyn, ↓reduceIte, le_rfl, dist_zero_right, Complex.norm_mul,
          Complex.norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, add_re, ofReal_re,
          Complex.norm_real, Real.norm_eq_abs]
        have hbd := hball hy_pos hyd
        have hnonneg_val : 0 ≤ y ^ (s.re + b) / ‖s + (b : ℂ)‖ * Mu :=
          mul_nonneg (div_nonneg (Real.rpow_nonneg hy_pos.le _) (norm_nonneg _)) hMu_pos.le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_val] at hbd
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hMu y hy)
          (div_nonneg (Real.rpow_nonneg hy_pos.le _) (norm_nonneg _))) hbd
    · have hcont_pos : ContinuousOn
          (fun y : ℝ ↦ ((y : ℂ) ^ (s + (b : ℂ)) / (s + (b : ℂ))) * Complex.ofReal (u y))
          (Set.Ioo 0 (R + 1)) :=
        ((Complex.continuous_ofReal.continuousOn.cpow_const fun y hy ↦
          Or.inl (by simp [hy.1])).div_const _).mul
          (Complex.continuous_ofReal.comp hu.continuous).continuousOn
      have hcongr : Set.EqOn F
          (fun y : ℝ ↦ ((y : ℂ) ^ (s + (b : ℂ)) / (s + (b : ℂ))) * Complex.ofReal (u y))
          (Set.Ioo 0 (R + 1)) := fun y hy ↦ by simp [F, not_le.mpr hy.1]
      exact ((hcont_pos.congr hcongr).continuousAt
        (isOpen_Ioo.mem_nhds ⟨hx_pos, by linarith [hx.2]⟩)).continuousWithinAt
  have hF_deriv : ∀ x ∈ Set.Ioo 0 R, HasDerivAt F (F' x) x := by
    intro x hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (s + (b : ℂ)) / (s + (b : ℂ)))
        ((x : ℂ) ^ (s + (b : ℂ) - 1)) x :=
      ((hasDerivAt_ofReal_cpow_const (ne_of_gt hx.1) hsb_ne).div_const (s + (b : ℂ))).congr_deriv
        (mul_div_cancel_left₀ _ hsb_ne)
    have hd2 : HasDerivAt (fun y : ℝ ↦ Complex.ofReal (u y)) (Complex.ofReal (deriv u x)) x :=
      ((hu.differentiable one_ne_zero).differentiableAt.hasDerivAt).ofReal_comp
    refine (hd1.mul hd2).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simp [F, not_le.mpr hy.1]
  have hint1 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.ofReal (x ^ b * u x))
      (Set.Ioo 0 R) volume := by
    have hloc : LocallyIntegrableOn (fun x : ℝ ↦ Complex.ofReal (x ^ b * u x)) (Set.Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn hcont1).locallyIntegrableOn measurableSet_Ioi
    exact (mellinConvergent_of_isBigO_rpow hloc
      (isBigO_atTop_of_eq_zero_ge hsupp1 (s.re + 1)) (lt_add_one s.re)
      (isBigO_zero_ofReal_of_mellinCondC hCb1) hs_re).mono_set Ioo_subset_Ioi_self
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.ofReal (x ^ (b + 1) * deriv u x))
      (Set.Ioo 0 R) volume := by
    have hloc : LocallyIntegrableOn
        (fun x : ℝ ↦ Complex.ofReal (x ^ (b + 1) * deriv u x)) (Set.Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn hcont2).locallyIntegrableOn measurableSet_Ioi
    exact (mellinConvergent_of_isBigO_rpow hloc
      (isBigO_atTop_of_eq_zero_ge hsupp2 (s.re + 1)) (lt_add_one s.re)
      (isBigO_zero_ofReal_of_mellinCondC hCb2) hs_re).mono_set Ioo_subset_Ioi_self
  have halg1 : Set.EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s + (b : ℂ) - 1) * Complex.ofReal (u x))
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.ofReal (x ^ b * u x)) (Set.Ioo 0 R) := by
    intro x hx; dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, ← mul_assoc,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hx.1))]
    congr 2; ring
  have halg2 : Set.EqOn
      (fun x : ℝ ↦ ((x : ℂ) ^ (s + (b : ℂ)) / (s + (b : ℂ))) * Complex.ofReal (deriv u x))
      (fun x : ℝ ↦ (1 / (s + (b : ℂ))) *
        ((x : ℂ) ^ (s - 1) * Complex.ofReal (x ^ (b + 1) * deriv u x))) (Set.Ioo 0 R) := by
    intro x hx; dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx.1)
    have hcp : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((b + 1 : ℝ) : ℂ) = (x : ℂ) ^ (s + (b : ℂ)) := by
      rw [← Complex.cpow_add _ _ hx_ne]; push_cast; congr 1; ring
    calc
      ((x : ℂ) ^ (s + (b : ℂ)) / (s + (b : ℂ))) * Complex.ofReal (deriv u x)
        = (1 / (s + (b : ℂ))) * ((x : ℂ) ^ (s + (b : ℂ)) * Complex.ofReal (deriv u x)) := by ring
      _ = (1 / (s + (b : ℂ))) *
            ((x : ℂ) ^ (s - 1) * ((x : ℂ) ^ ((b + 1 : ℝ) : ℂ) * Complex.ofReal (deriv u x))) := by
          rw [← hcp, mul_assoc]
  have h1 := hint1.congr_fun halg1.symm measurableSet_Ioo
  have h2 := IntegrableOn.congr_fun (hint2.const_mul (1 / (s + (b : ℂ)))) halg2.symm
    measurableSet_Ioo
  have hF'_int : IntervalIntegrable F' volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr (h1.add h2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF_cont hF_deriv hF'_int
  have hF0 : F 0 = 0 := by simp [F]
  have hFR : F R = 0 := by simp [F, not_le.mpr hR, hsupp R le_rfl]
  rw [hFR, hF0, sub_zero, intervalIntegral.integral_of_le hR.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hftc
  have hadd : ∫ x in Set.Ioo 0 R, F' x =
      (∫ x in Set.Ioo 0 R, (x : ℂ) ^ (s - 1) * Complex.ofReal (x ^ b * u x)) +
      (1 / (s + (b : ℂ))) *
        ∫ x in Set.Ioo 0 R, (x : ℂ) ^ (s - 1) * Complex.ofReal (x ^ (b + 1) * deriv u x) := by
    dsimp only [F']
    rw [integral_add h1 h2, setIntegral_congr_fun measurableSet_Ioo halg1,
      setIntegral_congr_fun measurableSet_Ioo halg2, integral_const_mul]
  rw [hadd] at hftc
  calc
    ∫ x in Set.Ioo 0 R, (x : ℂ) ^ (s - 1) * Complex.ofReal (x ^ b * u x)
      = -((1 / (s + (b : ℂ))) *
          ∫ x in Set.Ioo 0 R, (x : ℂ) ^ (s - 1) * Complex.ofReal (x ^ (b + 1) * deriv u x)) :=
        eq_neg_of_add_eq_zero_left hftc
    _ = (-(1 : ℂ) / (s + (b : ℂ))) *
          ∫ x in Set.Ioo 0 R, (x : ℂ) ^ (s - 1) * Complex.ofReal (x ^ (b + 1) * deriv u x) := by
        ring

/-- Repeated integration by parts on $\mathrm{Re}(s) > -a$ for $\psi(x) = x^a u(x)$ with
$u \in C^\infty$ vanishing on $[R, \infty)$:
$\mathcal{M}[\psi](s) = \frac{(-1)^{k+1}}{\prod_{j=0}^k (s + a + j)}
\int_0^\infty x^{s + a + k} u^{(k+1)}(x)\,dx$. -/
theorem realMellin_smooth_ibp {u : ℝ → ℝ} {R a : ℝ} (hR : 0 < R)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : ∀ x ≥ R, u x = 0)
    (k : ℕ) {s : ℂ} (hs : s ∈ rightHalfPlane a) :
    realMellin (fun x : ℝ ↦ x ^ a * u x) s =
      ((-1 : ℂ) ^ (k + 1) / ∏ j ∈ Finset.range (k + 1), (s + (a : ℂ) + (j : ℂ))) *
        realMellin (fun x : ℝ ↦ x ^ (a + (k : ℝ) + 1) * iteratedDeriv (k + 1) u x) s := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, Finset.range_one, Finset.prod_singleton, CharP.cast_eq_zero,
      add_zero, iteratedDeriv_one]
    exact realMellin_smooth_ibp_step hR (hu.of_le (by simp)) hsupp hs
  | succ k ih =>
    rw [ih]
    have hcont_uk : ContDiff ℝ 1 (iteratedDeriv (k + 1) u) := by
      have hk2 : ContDiff ℝ (k + 1 + 1 : ℕ) u := hu.of_le (by simp)
      exact (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hk2).2
    have hsupp_uk : ∀ x ≥ R, iteratedDeriv (k + 1) u x = 0 :=
      iteratedDeriv_eq_zero_of_eq_zero_ge hcont_uk.continuous hsupp
    have hs_next : s ∈ rightHalfPlane (a + (k : ℝ) + 1) := by
      rw [mem_rightHalfPlane_iff] at hs ⊢; linarith
    have hstep := realMellin_smooth_ibp_step hR hcont_uk hsupp_uk hs_next
    have heq_fn : (fun x : ℝ ↦ x ^ (a + (k : ℝ) + 1 + 1) * deriv (iteratedDeriv (k + 1) u) x) =
        (fun x : ℝ ↦ x ^ (a + ((k + 1 : ℕ) : ℝ) + 1) * iteratedDeriv (k + 1 + 1) u x) := by
      ext x; rw [← iteratedDeriv_succ]; push_cast; ring_nf
    rw [hstep, heq_fn, Finset.prod_range_succ (n := k + 1)]
    have hcast : s + ((a + (k : ℝ) + 1 : ℝ) : ℂ) = s + (a : ℂ) + ((k + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [hcast, pow_succ (-1 : ℂ) (k + 1), div_mul_eq_div_div]
    ring

/-- When $\psi(x) = x^a u(x)$ with $u \in C^\infty(\mathbb{R})$ vanishing on $[R, \infty)$
($R > 0$), the Mellin transform $\mathcal{M}[\psi]$ extends holomorphically to the slit plane
$\mathbb{C} \setminus (-\infty, -a]$. -/
theorem slitContinuable_realMellin_of_smooth {u : ℝ → ℝ} {R a : ℝ} (hR : 0 < R)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : ∀ x ≥ R, u x = 0) :
    SlitContinuable (realMellin (fun x : ℝ ↦ x ^ a * u x)) a := by
  rw [slitContinuable_iff]
  let term : ℕ → ℂ → ℂ := fun N s ↦
    ((-1 : ℂ) ^ (N + 1) / ∏ j ∈ Finset.range (N + 1), (s + (a : ℂ) + (j : ℂ))) *
      realMellin (fun x : ℝ ↦ x ^ (a + (N : ℝ) + 1) * iteratedDeriv (N + 1) u x) s
  have hcont_iter : ∀ m : ℕ, Continuous (iteratedDeriv m u) :=
    fun m ↦ hu.continuous_iteratedDeriv m (by simp)
  have hsupp_iter : ∀ m : ℕ, ∀ x ≥ R, iteratedDeriv m u x = 0 :=
    fun m ↦ iteratedDeriv_eq_zero_of_eq_zero_ge (hcont_iter m) hsupp
  have hprod_ne : ∀ N : ℕ, ∀ s ∈ slitPlaneAt a,
      (∏ j ∈ Finset.range (N + 1), (s + (a : ℂ) + (j : ℂ))) ≠ 0 := by
    intro N s hs
    rw [Finset.prod_ne_zero_iff]
    intro j _ hzero
    rw [mem_slitPlaneAt_iff] at hs
    have hre : s.re = -a - (j : ℝ) := by
      have := congrArg Complex.re hzero
      simp only [add_re, ofReal_re, natCast_re, zero_re] at this; linarith
    have him : s.im = 0 := by simpa using congrArg Complex.im hzero
    rcases hs with hgt | hne
    · linarith
    · exact hne him
  have hterm_diff : ∀ N : ℕ, DifferentiableOn ℂ (term N)
      (rightHalfPlane (a + (N : ℝ) + 1) ∩ slitPlaneAt a) := by
    intro N
    have hcont_m : ContinuousOn
        (fun x : ℝ ↦ x ^ (a + (N : ℝ) + 1) * iteratedDeriv (N + 1) u x) (Set.Ioi 0) :=
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul
        (hcont_iter (N + 1)).continuousOn
    have hsupp_m : ∀ x ≥ R, x ^ (a + (N : ℝ) + 1) * iteratedDeriv (N + 1) u x = 0 :=
      fun x hx ↦ by simp [hsupp_iter (N + 1) x hx]
    have hC_m : MellinCondC
        (fun x : ℝ ↦ x ^ (a + (N : ℝ) + 1) * iteratedDeriv (N + 1) u x) (a + (N : ℝ) + 1) :=
      mellinCondB_imp_mellinCondC hR
        ⟨iteratedDeriv (N + 1) u, (hcont_iter (N + 1)).continuousOn, fun _ _ ↦ rfl⟩
    have hm_diff := realMellin_differentiableOn_rightHalfPlane hcont_m hsupp_m hC_m
    have hrat_diff : DifferentiableOn ℂ
        (fun s : ℂ ↦ (-1 : ℂ) ^ (N + 1) / ∏ j ∈ Finset.range (N + 1), (s + (a : ℂ) + (j : ℂ)))
        (slitPlaneAt a) :=
      DifferentiableOn.div (differentiableOn_const _)
        (DifferentiableOn.fun_finsetProd fun _ _ ↦
          (differentiableOn_id.add (differentiableOn_const _)).add (differentiableOn_const _))
        fun s hs ↦ hprod_ne N s hs
    exact (hrat_diff.mono inter_subset_right).mul (hm_diff.mono inter_subset_left)
  have hterm_eq_on_rhp : ∀ N : ℕ,
      Set.EqOn (term N) (realMellin (fun x : ℝ ↦ x ^ a * u x)) (rightHalfPlane a) :=
    fun N _ hs ↦ (realMellin_smooth_ibp hR hu hsupp N hs).symm
  have hterm_compat : ∀ N M : ℕ, N ≤ M →
      Set.EqOn (term N) (term M) (rightHalfPlane (a + (N : ℝ) + 1) ∩ slitPlaneAt a) := by
    intro N M hNM z ⟨hz_rhp, hz_slit⟩
    have hsub : rightHalfPlane (a + (N : ℝ) + 1) ⊆ rightHalfPlane (a + (M : ℝ) + 1) := by
      intro w hw
      rw [mem_rightHalfPlane_iff] at hw ⊢
      have hle : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
      linarith
    rw [mem_slitPlaneAt_iff] at hz_slit
    rcases hz_slit with hz_gt | hz_im
    · have hz_a : z ∈ rightHalfPlane a := mem_rightHalfPlane_iff.mpr hz_gt
      rw [hterm_eq_on_rhp N hz_a, hterm_eq_on_rhp M hz_a]
    · let σ : ℝ := if z.im < 0 then -1 else 1
      have hσ_im : 0 < σ * z.im := by
        rcases lt_or_gt_of_ne hz_im with hlt | hgt
        · simp [σ, hlt]
        · simp [σ, not_lt.mpr hgt.le, hgt]
      have hσ_sq : σ * σ = 1 := by by_cases hlt : z.im < 0 <;> simp [σ, hlt]
      let W : Set ℂ := {w : ℂ | -(a + (N : ℝ) + 1) < w.re ∧ 0 < σ * w.im}
      have hW_open : IsOpen W :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
      have hW_conv : Convex ℝ W :=
        (convex_halfSpace_gt Complex.reLm.isLinear _).inter
          (convex_halfSpace_gt (σ • Complex.imLm).isLinear 0)
      have hw_slit : ∀ w : ℂ, 0 < σ * w.im → w ∈ slitPlaneAt a := fun w hw ↦
        mem_slitPlaneAt_iff.mpr (Or.inr fun him0 ↦ by simp [him0] at hw)
      have hW_sub_N : W ⊆ rightHalfPlane (a + (N : ℝ) + 1) ∩ slitPlaneAt a :=
        fun w hw ↦ ⟨mem_rightHalfPlane_iff.mpr hw.1, hw_slit w hw.2⟩
      have hW_sub_M : W ⊆ rightHalfPlane (a + (M : ℝ) + 1) ∩ slitPlaneAt a :=
        fun w hw ↦ ⟨hsub (mem_rightHalfPlane_iff.mpr hw.1), hw_slit w hw.2⟩
      let z₀ : ℂ := ((-a + 1 : ℝ) : ℂ) + (σ : ℂ) * Complex.I
      have hz₀_W : z₀ ∈ W := by
        refine ⟨?_, ?_⟩
        · simp only [z₀, add_re, ofReal_re, mul_re, I_re, mul_zero, I_im, mul_one,
            ofReal_im, sub_zero, add_zero]
          linarith
        · simp [z₀, hσ_sq]
      have hz₀_rhp : z₀ ∈ rightHalfPlane a := by simp [z₀]
      have hev : term N =ᶠ[𝓝 z₀] term M := by
        filter_upwards [(isOpen_rightHalfPlane a).mem_nhds hz₀_rhp] with w hw
        rw [hterm_eq_on_rhp N hw, hterm_eq_on_rhp M hw]
      have hanaN : AnalyticOnNhd ℂ (term N) W :=
        ((hterm_diff N).mono hW_sub_N).analyticOnNhd hW_open
      have hanaM : AnalyticOnNhd ℂ (term M) W :=
        ((hterm_diff M).mono hW_sub_M).analyticOnNhd hW_open
      exact hanaN.eqOn_of_preconnected_of_eventuallyEq hanaM hW_conv.isPreconnected hz₀_W hev
        ⟨mem_rightHalfPlane_iff.mp hz_rhp, hσ_im⟩
  let idx : ℂ → ℕ := fun s ↦ Nat.floor (max 0 (-a - s.re)) + 1
  let G : ℂ → ℂ := fun s ↦ term (idx s) s
  refine ⟨G, ?_, ?_⟩
  · intro s₀ hs₀
    let N₀ : ℕ := idx s₀
    let U : Set ℂ := rightHalfPlane (a + (N₀ : ℝ) + 1) ∩ slitPlaneAt a
    have hU_open : IsOpen U := (isOpen_rightHalfPlane _).inter (isOpen_slitPlaneAt a)
    have hs₀_U : s₀ ∈ U := by
      refine ⟨?_, hs₀⟩
      rw [mem_rightHalfPlane_iff]
      have hfl : -a - s₀.re < (Nat.floor (max 0 (-a - s₀.re)) : ℝ) + 1 :=
        lt_of_le_of_lt (le_max_right 0 (-a - s₀.re)) (Nat.lt_floor_add_one _)
      have hN₀ : (N₀ : ℝ) = (Nat.floor (max 0 (-a - s₀.re)) : ℝ) + 1 := by
        dsimp [N₀, idx]
        push_cast
        ring
      linarith
    have hev : G =ᶠ[𝓝 s₀] term (N₀ + 1) := by
      filter_upwards [hU_open.mem_nhds hs₀_U] with z hz
      dsimp [G]
      have hz_in_idx : z ∈ rightHalfPlane (a + (idx z : ℝ) + 1) ∩ slitPlaneAt a := by
        refine ⟨?_, hz.2⟩
        rw [mem_rightHalfPlane_iff]
        have hfl : -a - z.re < (Nat.floor (max 0 (-a - z.re)) : ℝ) + 1 :=
          lt_of_le_of_lt (le_max_right 0 (-a - z.re)) (Nat.lt_floor_add_one _)
        have hidx : (idx z : ℝ) = (Nat.floor (max 0 (-a - z.re)) : ℝ) + 1 := by
          dsimp [idx]
          push_cast
          ring
        linarith
      have hidx_le : idx z ≤ N₀ + 1 := by
        have hlt_re : -(a + (N₀ : ℝ) + 1) < z.re := mem_rightHalfPlane_iff.mp hz.1
        have hle_max : max 0 (-a - z.re) < (N₀ + 1 : ℕ) := by
          push_cast
          exact max_lt (by positivity) (by linarith)
        have hfl_lt : Nat.floor (max 0 (-a - z.re)) < N₀ + 1 :=
          (Nat.floor_lt (le_max_left 0 _)).mpr hle_max
        exact Nat.succ_le_of_lt hfl_lt
      exact hterm_compat (idx z) (N₀ + 1) hidx_le hz_in_idx
    have hsub_N1 : U ⊆ rightHalfPlane (a + ((N₀ + 1 : ℕ) : ℝ) + 1) ∩ slitPlaneAt a := by
      intro z hz
      refine ⟨?_, hz.2⟩
      rw [mem_rightHalfPlane_iff]
      have : -(a + (N₀ : ℝ) + 1) < z.re := mem_rightHalfPlane_iff.mp hz.1
      push_cast
      linarith
    exact (((hterm_diff (N₀ + 1)).mono hsub_N1).differentiableAt
      (hU_open.mem_nhds hs₀_U) |>.congr_of_eventuallyEq hev).differentiableWithinAt
  · intro s hs
    exact hterm_eq_on_rhp (idx s) hs

/-! ### Explicit continuous counterexample refuting Lemma 2.4 and Theorem 2.2 -/

/-- Explicit continuous test function on $\mathbb{R}$ vanishing outside $(0, r)$:
$\psi_r(x) = x^{1/2} \cos(\log x) (1 - x / r)$ for $x \in (0, r)$ and $0$ otherwise. -/
noncomputable def oscillatingMellinKernel (r : ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo 0 r then x ^ (1 / 2 : ℝ) * Real.cos (Real.log x) * (1 - x / r) else 0

theorem oscillatingMellinKernel_def (r x : ℝ) :
    oscillatingMellinKernel r x =
      if x ∈ Set.Ioo 0 r then x ^ (1 / 2 : ℝ) * Real.cos (Real.log x) * (1 - x / r) else 0 := by
  rfl

/-- For $r > 0$, `oscillatingMellinKernel r` is continuous on all of $\mathbb{R}$. -/
theorem continuous_oscillatingMellinKernel {r : ℝ} (hr : 0 < r) :
    Continuous (oscillatingMellinKernel r) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy x₀ 0 with hx_neg | rfl | hx_pos
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x₀).congr ?_
    filter_upwards [Iio_mem_nhds hx_neg] with x hx
    have hnot : x ∉ Set.Ioo 0 r := fun h ↦ not_lt_of_ge h.1.le hx
    simp [oscillatingMellinKernel, hnot]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min r ((ε / 2) ^ 2), lt_min hr (by positivity), fun x hxd ↦ ?_⟩
    by_cases hx : x ∈ Set.Ioo 0 r
    · rw [Real.dist_eq, sub_zero, abs_of_pos hx.1] at hxd
      have hx_le : x < (ε / 2) ^ 2 := lt_of_lt_of_le hxd (min_le_right _ _)
      have h1 : |1 - x / r| ≤ 1 := by
        have hdiv_pos : 0 < x / r := div_pos hx.1 hr
        have hdiv_lt : x / r < 1 := (div_lt_one hr).mpr hx.2
        rw [abs_of_pos (by linarith)]
        linarith
      have hsqrt : x ^ (1 / 2 : ℝ) < ε / 2 := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_lt_sqrt hx.1.le hx_le).trans_eq (Real.sqrt_sq (by positivity))
      simp only [oscillatingMellinKernel, hx, ↓reduceIte, not_lt.mpr le_rfl, mem_Ioo, false_and,
        Real.dist_eq, sub_zero, abs_mul]
      rw [abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
      have hc1 : |Real.cos (Real.log x)| * |1 - x / r| ≤ 1 :=
        (mul_le_of_le_one_right (abs_nonneg _) h1).trans (Real.abs_cos_le_one _)
      have hprod : x ^ (1 / 2 : ℝ) * |Real.cos (Real.log x)| * |1 - x / r| ≤ x ^ (1 / 2 : ℝ) := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hx.1 _).le hc1
      linarith
    · have h0 : (0 : ℝ) ∉ Set.Ioo 0 r := by simp
      simp [oscillatingMellinKernel, hx, h0, hε]
  · rcases lt_trichotomy x₀ r with hlt | heq | hgt
    · have hc_mid : ContinuousAt
          (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.cos (Real.log x) * (1 - x / r)) x₀ :=
        ((ContinuousAt.rpow_const continuousAt_id (Or.inl (ne_of_gt hx_pos))).mul
          (Real.continuous_cos.continuousAt.comp (Real.continuousAt_log (ne_of_gt hx_pos)))).mul
          (continuousAt_const.sub (continuousAt_id.div_const r))
      refine hc_mid.congr ?_
      filter_upwards [Ioo_mem_nhds hx_pos hlt] with x hx
      simp [oscillatingMellinKernel, hx]
    · subst x₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      let C : ℝ := (r + 1) ^ (1 / 2 : ℝ) + 1
      have hC_pos : 0 < C := by
        have : 0 ≤ (r + 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
        dsimp [C]; linarith
      refine ⟨min 1 (r * (ε / C)), lt_min zero_lt_one (mul_pos hr (div_pos hε hC_pos)),
        fun x hxd ↦ ?_⟩
      have hr_val : oscillatingMellinKernel r r = 0 := by simp [oscillatingMellinKernel]
      rw [hr_val]
      by_cases hx : x ∈ Set.Ioo 0 r
      · rw [Real.dist_eq] at hxd
        have hx_sub : |1 - x / r| < ε / C := by
          have h1 : |1 - x / r| = |x - r| / r := by
            rw [show 1 - x / r = (r - x) / r from by field_simp [ne_of_gt hr], abs_div,
              abs_of_pos hr, abs_sub_comm]
          rw [h1, div_lt_iff₀ hr, mul_comm]
          exact lt_of_lt_of_le hxd (min_le_right _ _)
        have hx_rpow : x ^ (1 / 2 : ℝ) ≤ C := by
          have hle : x ^ (1 / 2 : ℝ) ≤ (r + 1) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hx.1.le (by linarith [hx.2]) (by norm_num)
          dsimp [C]; linarith
        have hx_val : oscillatingMellinKernel r x =
            x ^ (1 / 2 : ℝ) * Real.cos (Real.log x) * (1 - x / r) := by
          simp [oscillatingMellinKernel, hx]
        rw [hx_val, Real.dist_eq, sub_zero, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
        have hc1 : x ^ (1 / 2 : ℝ) * |Real.cos (Real.log x)| ≤ C := by
          calc
            x ^ (1 / 2 : ℝ) * |Real.cos (Real.log x)| ≤ C * 1 :=
              mul_le_mul hx_rpow (Real.abs_cos_le_one _) (abs_nonneg _) hC_pos.le
            _ = C := mul_one C
        calc
          x ^ (1 / 2 : ℝ) * |Real.cos (Real.log x)| * |1 - x / r|
            ≤ C * |1 - x / r| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hx_sub hC_pos
          _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
      · have hx_val : oscillatingMellinKernel r x = 0 := by simp [oscillatingMellinKernel, hx]
        rw [hx_val, dist_self]
        exact hε
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x₀).congr ?_
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      have hnot : x ∉ Set.Ioo 0 r := fun h ↦ not_lt_of_ge hx.le h.2
      simp [oscillatingMellinKernel, hnot]

/-- `oscillatingMellinKernel r` vanishes for $x \ge r$ and has topological support on $(0, \infty)$
contained in $(0, R)$ whenever $0 < r < R$. -/
theorem tsupport_oscillatingMellinKernel_subset {r R : ℝ} (_hr : 0 < r) (hrR : r < R) :
    (∀ x ≥ r, oscillatingMellinKernel r x = 0) ∧
      Subtype.val '' tsupport (fun x : Set.Ioi (0 : ℝ) ↦ oscillatingMellinKernel r x) ⊆
        Set.Ioo 0 R := by
  have hvanish : ∀ x ≥ r, oscillatingMellinKernel r x = 0 := by
    intro x hx
    have hnot : x ∉ Set.Ioo 0 r := fun h ↦ not_lt_of_ge hx h.2
    simp [oscillatingMellinKernel, hnot]
  refine ⟨hvanish, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, ?_⟩
  by_contra! hge
  have hy_gt : r < (y : ℝ) := lt_of_lt_of_le hrR hge
  have hopen : IsOpen {z : Set.Ioi (0 : ℝ) | r < (z : ℝ)} :=
    isOpen_lt continuous_const continuous_subtype_val
  have hy_mem : y ∈ {z : Set.Ioi (0 : ℝ) | r < (z : ℝ)} := hy_gt
  have hzero : ∀ z ∈ {z : Set.Ioi (0 : ℝ) | r < (z : ℝ)},
      oscillatingMellinKernel r (z : ℝ) = 0 :=
    fun z hz ↦ hvanish (z : ℝ) (le_of_lt hz)
  have hnot : y ∉ tsupport (fun x : Set.Ioi (0 : ℝ) ↦ oscillatingMellinKernel r x) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    exact Filter.eventuallyEq_of_mem (hopen.mem_nhds hy_mem) hzero
  exact hnot hy

/-- `oscillatingMellinKernel r` satisfies Condition (A) at $a = 0$ with limit $0$. -/
theorem mellinCondA_oscillatingMellinKernel {r : ℝ} (hr : 0 < r) :
    MellinCondA (oscillatingMellinKernel r) 0 := by
  refine ⟨0, ?_⟩
  have hcont := (continuous_oscillatingMellinKernel hr).continuousAt (x := 0)
  have h0 : oscillatingMellinKernel r 0 = 0 := by simp [oscillatingMellinKernel]
  have htend : Tendsto (oscillatingMellinKernel r) (𝓝[>] 0) (𝓝 0) := by
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa using htend

/-- Exact closed-form evaluation of $\mathcal{M}[\psi_r](s)$ for all $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 0$:
$\mathcal{M}[\psi_r](s) = \frac{r^{s+1/2+i}}{2(s+1/2+i)(s+3/2+i)} +
\frac{r^{s+1/2-i}}{2(s+1/2-i)(s+3/2-i)}$. -/
theorem realMellin_oscillatingMellinKernel_of_re_pos {r : ℝ} (hr : 0 < r) {s : ℂ}
    (hs : s ∈ rightHalfPlane 0) :
    realMellin (oscillatingMellinKernel r) s =
      (1 / 2 : ℂ) * ((r : ℂ) ^ (s + 1 / 2 + Complex.I) /
          ((s + 1 / 2 + Complex.I) * (s + 3 / 2 + Complex.I))) +
        (1 / 2 : ℂ) * ((r : ℂ) ^ (s + 1 / 2 - Complex.I) /
          ((s + 1 / 2 - Complex.I) * (s + 3 / 2 - Complex.I))) := by
  have hs_re : 0 < s.re := by simpa using mem_rightHalfPlane_iff.mp hs
  have hsupp : ∀ x ≥ r, oscillatingMellinKernel r x = 0 :=
    (tsupport_oscillatingMellinKernel_subset hr (lt_add_one r)).1
  have hC : MellinCondC (oscillatingMellinKernel r) 0 :=
    mellinCondA_imp_mellinCondC (mellinCondA_oscillatingMellinKernel hr)
  have hint_eq := iteratedDeriv_realMellin_eq_log_integral hr
    (continuous_oscillatingMellinKernel hr).continuousOn hsupp hC 0 hs
  simp only [iteratedDeriv_zero, pow_zero, mul_one] at hint_eq
  rw [hint_eq]
  let w₁ : ℂ := s + 1 / 2 + Complex.I
  let w₂ : ℂ := s + 1 / 2 - Complex.I
  have hw₁_re : 0 < w₁.re := by simp [w₁]; linarith
  have hw₂_re : 0 < w₂.re := by simp [w₂]; linarith
  have hw_eval : ∀ w : ℂ, 0 < w.re →
      ∫ x : ℝ in Set.Ioo 0 r, ((x : ℂ) ^ (w - 1) - (x : ℂ) ^ w / (r : ℂ)) =
        (r : ℂ) ^ w / (w * (w + 1)) := by
    intro w hw_re
    have hm1 : -1 < (w - 1).re := by simp; linarith
    have hm2 : -1 < w.re := by linarith
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
    have hw1_pos : 0 < (w + 1).re := by simp; linarith
    have hw1_ne : w + 1 ≠ 0 := fun h ↦ by simp [h] at hw1_pos
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (w - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_cpow' hm1
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ w / (r : ℂ)) volume 0 r :=
      (intervalIntegral.intervalIntegrable_cpow' hm2).div_const (r : ℂ)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_div,
      integral_cpow (Or.inl hm1), integral_cpow (Or.inl hm2)]
    simp only [sub_add_cancel, ofReal_zero, Complex.zero_cpow hw_ne, Complex.zero_cpow hw1_ne,
      sub_zero]
    have hr_pow : (r : ℂ) ^ (w + 1) = (r : ℂ) ^ w * (r : ℂ) := by
      rw [Complex.cpow_add _ _ hr_ne, Complex.cpow_one]
    rw [hr_pow]
    set rw_val := (r : ℂ) ^ w
    field_simp [hw_ne, hw1_ne, hr_ne]
    ring
  have hpoint : Set.EqOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.ofReal (oscillatingMellinKernel r x))
      (fun x : ℝ ↦ (1 / 2 : ℂ) * (((x : ℂ) ^ (w₁ - 1) - (x : ℂ) ^ w₁ / (r : ℂ)) +
        ((x : ℂ) ^ (w₂ - 1) - (x : ℂ) ^ w₂ / (r : ℂ)))) (Set.Ioo 0 r) := by
    intro x hx
    dsimp only
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx.1)
    simp only [oscillatingMellinKernel, hx, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_div]
    rw [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cos, Complex.ofReal_log hx.1.le,
      Complex.cos]
    have hexp_pos : Complex.exp (Complex.log (x : ℂ) * Complex.I) = (x : ℂ) ^ Complex.I := by
      rw [Complex.cpow_def_of_ne_zero hx_ne]
    have hexp_neg : Complex.exp (-Complex.log (x : ℂ) * Complex.I) = (x : ℂ) ^ (-Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero hx_ne]
      congr 1; ring
    rw [hexp_pos, hexp_neg]
    have hp1 : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ Complex.I =
        (x : ℂ) ^ (w₁ - 1) := by
      rw [← Complex.cpow_add _ _ hx_ne, ← Complex.cpow_add _ _ hx_ne]
      dsimp [w₁]
      push_cast
      congr 1; ring
    have hp2 : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-Complex.I) =
        (x : ℂ) ^ (w₂ - 1) := by
      rw [← Complex.cpow_add _ _ hx_ne, ← Complex.cpow_add _ _ hx_ne]
      dsimp [w₂]
      push_cast
      congr 1; ring
    have hmul1 : (x : ℂ) ^ (w₁ - 1) * (x : ℂ) = (x : ℂ) ^ w₁ := by
      calc
        (x : ℂ) ^ (w₁ - 1) * (x : ℂ) = (x : ℂ) ^ (w₁ - 1) * (x : ℂ) ^ (1 : ℂ) := by
          rw [Complex.cpow_one]
        _ = (x : ℂ) ^ (w₁ - 1 + 1) := (Complex.cpow_add _ _ hx_ne).symm
        _ = (x : ℂ) ^ w₁ := by rw [sub_add_cancel]
    have hmul2 : (x : ℂ) ^ (w₂ - 1) * (x : ℂ) = (x : ℂ) ^ w₂ := by
      calc
        (x : ℂ) ^ (w₂ - 1) * (x : ℂ) = (x : ℂ) ^ (w₂ - 1) * (x : ℂ) ^ (1 : ℂ) := by
          rw [Complex.cpow_one]
        _ = (x : ℂ) ^ (w₂ - 1 + 1) := (Complex.cpow_add _ _ hx_ne).symm
        _ = (x : ℂ) ^ w₂ := by rw [sub_add_cancel]
    calc
      (x : ℂ) ^ (s - 1) *
          ((x : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * (((x : ℂ) ^ Complex.I + (x : ℂ) ^ (-Complex.I)) / 2) *
            (1 - (x : ℂ) / (r : ℂ)))
        = (1 / 2 : ℂ) *
            (((x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ Complex.I) *
              (1 - (x : ℂ) / (r : ℂ)) +
            ((x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-Complex.I)) *
              (1 - (x : ℂ) / (r : ℂ))) := by ring
      _ = (1 / 2 : ℂ) * (((x : ℂ) ^ (w₁ - 1) - ((x : ℂ) ^ (w₁ - 1) * (x : ℂ)) / (r : ℂ)) +
            ((x : ℂ) ^ (w₂ - 1) - ((x : ℂ) ^ (w₂ - 1) * (x : ℂ)) / (r : ℂ))) := by
          rw [hp1, hp2]
          ring
      _ = (1 / 2 : ℂ) * (((x : ℂ) ^ (w₁ - 1) - (x : ℂ) ^ w₁ / (r : ℂ)) +
            ((x : ℂ) ^ (w₂ - 1) - (x : ℂ) ^ w₂ / (r : ℂ))) := by
          rw [hmul1, hmul2]
  have hint_sub : ∀ w : ℂ, 0 < w.re →
      IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) - (x : ℂ) ^ w / (r : ℂ))
        (Set.Ioo 0 r) volume := by
    intro w hw_re
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le]
    exact (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).sub
      ((intervalIntegral.intervalIntegrable_cpow' (by linarith)).div_const _)
  rw [setIntegral_congr_fun measurableSet_Ioo hpoint, integral_const_mul,
    integral_add (hint_sub w₁ hw₁_re) (hint_sub w₂ hw₂_re),
    hw_eval w₁ hw₁_re, hw_eval w₂ hw₂_re, mul_add]
  dsimp [w₁, w₂]
  have h1a : s + 1 / 2 + Complex.I + 1 = s + 3 / 2 + Complex.I := by ring
  have h2a : s + 1 / 2 - Complex.I + 1 = s + 3 / 2 - Complex.I := by ring
  rw [h1a, h2a]

private noncomputable def poleClearPoly (s : ℂ) : ℂ :=
  (s + 1 / 2 + Complex.I) * (s + 3 / 2 + Complex.I) *
    (s + 1 / 2 - Complex.I) * (s + 3 / 2 - Complex.I)

private noncomputable def poleClearNumer (r : ℝ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (r : ℂ) ^ (s + 1 / 2 + Complex.I) *
      (s + 1 / 2 - Complex.I) * (s + 3 / 2 - Complex.I) +
    (1 / 2 : ℂ) * (r : ℂ) ^ (s + 1 / 2 - Complex.I) *
      (s + 1 / 2 + Complex.I) * (s + 3 / 2 + Complex.I)

private lemma differentiable_poleClearPoly : Differentiable ℂ poleClearPoly := by
  intro s
  change DifferentiableAt ℂ (fun z : ℂ ↦ (z + 1 / 2 + Complex.I) * (z + 3 / 2 + Complex.I) *
    (z + 1 / 2 - Complex.I) * (z + 3 / 2 - Complex.I)) s
  fun_prop

private lemma differentiable_poleClearNumer {r : ℝ} (hr : 0 < r) :
    Differentiable ℂ (poleClearNumer r) := by
  intro s
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  change DifferentiableAt ℂ (fun z : ℂ ↦
    (1 / 2 : ℂ) * (r : ℂ) ^ (z + 1 / 2 + Complex.I) *
        (z + 1 / 2 - Complex.I) * (z + 3 / 2 - Complex.I) +
      (1 / 2 : ℂ) * (r : ℂ) ^ (z + 1 / 2 - Complex.I) *
        (z + 1 / 2 + Complex.I) * (z + 3 / 2 + Complex.I)) s
  refine DifferentiableAt.add ?_ ?_
  · refine ((DifferentiableAt.mul (differentiableAt_const _) ?_).mul (by fun_prop)).mul
      (by fun_prop)
    exact ((differentiableAt_id.add (differentiableAt_const _)).add
      (differentiableAt_const _)).const_cpow (Or.inl hr_ne)
  · refine ((DifferentiableAt.mul (differentiableAt_const _) ?_).mul (by fun_prop)).mul
      (by fun_prop)
    exact ((differentiableAt_id.add (differentiableAt_const _)).sub
      (differentiableAt_const _)).const_cpow (Or.inl hr_ne)

private lemma poleClear_relation_of_re_pos {r : ℝ} (hr : 0 < r) {s : ℂ}
    (hs : s ∈ rightHalfPlane 0) :
    poleClearPoly s * realMellin (oscillatingMellinKernel r) s = poleClearNumer r s := by
  rw [realMellin_oscillatingMellinKernel_of_re_pos hr hs]
  have hs_re : 0 < s.re := by simpa using mem_rightHalfPlane_iff.mp hs
  dsimp [poleClearPoly, poleClearNumer]
  set a₁ := s + 1 / 2 + Complex.I
  set b₁ := s + 3 / 2 + Complex.I
  set a₂ := s + 1 / 2 - Complex.I
  set b₂ := s + 3 / 2 - Complex.I
  have ha₁ : a₁ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [a₁] at this; linarith
  have hb₁ : b₁ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [b₁] at this; linarith
  have ha₂ : a₂ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [a₂] at this; linarith
  have hb₂ : b₂ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [b₂] at this; linarith
  have hab₁ : a₁ * b₁ ≠ 0 := mul_ne_zero ha₁ hb₁
  have hab₂ : a₂ * b₂ ≠ 0 := mul_ne_zero ha₂ hb₂
  rw [div_mul_eq_div_div, div_mul_eq_div_div]
  field_simp [ha₁, hb₁, ha₂, hb₂]

private lemma poleClear_at_singular_point {r : ℝ} :
    poleClearPoly ((-1 / 2 : ℂ) + Complex.I) = 0 ∧
      poleClearNumer r ((-1 / 2 : ℂ) + Complex.I) ≠ 0 := by
  constructor
  · dsimp [poleClearPoly]
    have : (-1 / 2 : ℂ) + Complex.I + 1 / 2 - Complex.I = 0 := by ring
    rw [this]
    ring
  · dsimp [poleClearNumer]
    have hz1 : (-1 / 2 : ℂ) + Complex.I + 1 / 2 - Complex.I = 0 := by ring
    rw [hz1, Complex.cpow_zero]
    intro h
    have him := congrArg Complex.im h
    simp only [mul_zero, zero_mul, zero_add] at him
    norm_num [Complex.mul_im, Complex.add_im, Complex.div_ofNat_im, Complex.I_re,
      Complex.I_im] at him

/-- Disproof of the continuous Mellin slit-continuation claim: there exist $a \in \mathbb{R}$,
$R \in (0, 1)$, and a continuous function $\psi : \mathbb{R} \to \mathbb{R}$ whose support on
$(0, \infty)$ is contained in $(0, R)$ and for which $\lim_{x \to 0^+} \psi(x)/x^a$ exists in
$\mathbb{R}$, yet $\mathcal{M}[\psi]$ admits no holomorphic continuation from
`rightHalfPlane a` to `slitPlaneAt a`. -/
theorem not_theorem_2_2 :
    ∃ (a R : ℝ) (ψ : ℝ → ℝ),
      R ∈ Set.Ioo 0 1 ∧
      ContinuousOn ψ (Set.Ioi 0) ∧
      Subtype.val '' tsupport (fun x : Set.Ioi (0 : ℝ) ↦ ψ x) ⊆ Set.Ioo 0 R ∧
      MellinCondA ψ a ∧
      ¬ SlitContinuable (realMellin ψ) a := by
  refine ⟨0, 1 / 2, oscillatingMellinKernel (1 / 4), ⟨by norm_num, by norm_num⟩,
    (continuous_oscillatingMellinKernel (by norm_num)).continuousOn,
    (tsupport_oscillatingMellinKernel_subset (by norm_num) (by norm_num)).2,
    mellinCondA_oscillatingMellinKernel (by norm_num), ?_⟩
  rw [slitContinuable_iff]
  rintro ⟨G, hG_diff, hG_eq⟩
  rw [slitPlaneAt_zero] at hG_diff
  have hLHS : AnalyticOnNhd ℂ (fun s ↦ poleClearPoly s * G s) Complex.slitPlane :=
    (differentiable_poleClearPoly.differentiableOn.mul hG_diff).analyticOnNhd
      Complex.isOpen_slitPlane
  have hRHS : AnalyticOnNhd ℂ (poleClearNumer (1 / 4)) Complex.slitPlane :=
    (differentiable_poleClearNumer (by norm_num)).differentiableOn.analyticOnNhd
      Complex.isOpen_slitPlane
  have heq_real : ∀ t : ℝ, 0 < t →
      poleClearPoly (t : ℂ) * G (t : ℂ) = poleClearNumer (1 / 4) (t : ℂ) := by
    intro t ht
    have ht_rhp : (t : ℂ) ∈ rightHalfPlane 0 := by simp [ht]
    rw [hG_eq ht_rhp]
    exact poleClear_relation_of_re_pos (by norm_num) ht_rhp
  have heq_slit := hLHS.eqOn_slitPlane_of_ofReal_pos_eq hRHS heq_real
  let s_pole : ℂ := (-1 / 2 : ℂ) + Complex.I
  have hpole_mem : s_pole ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp [s_pole]
  have hval := heq_slit hpole_mem
  obtain ⟨hP0, hQne⟩ := poleClear_at_singular_point (r := (1 / 4 : ℝ))
  dsimp [s_pole] at hval
  rw [hP0, zero_mul] at hval
  exact hQne hval.symm

/-- Disproof of the Mellin Taylor-series convergence-radius claim: there exist $a \in \mathbb{R}$,
$R \in (0, 1)$, $\psi : \mathbb{R} \to \mathbb{R}$, and $s_0 \in \mathrm{rightHalfPlane}\;a$
satisfying all Section 2 standing and local hypotheses, yet the radius of convergence of
`taylorPowerSeries (realMellin ψ) s₀` is strictly less than $\|s_0 + a\|$. -/
theorem not_lemma_2_4 :
    ∃ (a R : ℝ) (ψ : ℝ → ℝ) (s₀ : ℂ),
      R ∈ Set.Ioo 0 1 ∧
      ContinuousOn ψ (Set.Ioi 0) ∧
      Subtype.val '' tsupport (fun x : Set.Ioi (0 : ℝ) ↦ ψ x) ⊆ Set.Ioo 0 R ∧
      MellinCondA ψ a ∧
      s₀ ∈ rightHalfPlane a ∧
      ¬ (ENNReal.ofReal ‖s₀ + (a : ℂ)‖ ≤ (taylorPowerSeries (realMellin ψ) s₀).radius) := by
  let ψ : ℝ → ℝ := oscillatingMellinKernel (1 / 4)
  let s₀ : ℂ := (1 : ℂ) + 2 * Complex.I
  have hs₀_rhp : s₀ ∈ rightHalfPlane 0 := by simp [s₀]
  refine ⟨0, 1 / 2, ψ, s₀, ⟨by norm_num, by norm_num⟩,
    (continuous_oscillatingMellinKernel (by norm_num)).continuousOn,
    (tsupport_oscillatingMellinKernel_subset (by norm_num) (by norm_num)).2,
    mellinCondA_oscillatingMellinKernel (by norm_num), hs₀_rhp, ?_⟩
  intro hrad
  simp only [ofReal_zero, add_zero] at hrad
  set p := taylorPowerSeries (realMellin ψ) s₀
  let S : ℂ → ℂ := fun z ↦ p.sum (z - s₀)
  have hs₀_norm_pos : 0 < ‖s₀‖ := norm_pos_iff.mpr fun h ↦ by
    have := congrArg Complex.re h
    simp [s₀] at this
  have hr_pos : 0 < ENNReal.ofReal ‖s₀‖ := ENNReal.ofReal_pos.mpr hs₀_norm_pos
  have hp_rad_pos : 0 < p.radius := lt_of_lt_of_le hr_pos hrad
  have hS_ana_rad : AnalyticOnNhd ℂ S (Metric.eball s₀ p.radius) := by
    simpa [S] using p.analyticOnNhd.comp_sub s₀
  have hS_ana : AnalyticOnNhd ℂ S (Metric.eball s₀ (ENNReal.ofReal ‖s₀‖)) :=
    hS_ana_rad.mono (Metric.eball_subset_eball hrad)
  have hsupp_psi : ∀ x ≥ (1 / 2 : ℝ), ψ x = 0 := fun x hx ↦
    (tsupport_oscillatingMellinKernel_subset (r := 1 / 4) (R := 1 / 2)
      (by norm_num) (by norm_num)).1 x (by linarith)
  have hF_diff : DifferentiableOn ℂ (realMellin ψ) (rightHalfPlane 0) :=
    realMellin_differentiableOn_rightHalfPlane
      (continuous_oscillatingMellinKernel (by norm_num)).continuousOn hsupp_psi
      (mellinCondA_imp_mellinCondC (mellinCondA_oscillatingMellinKernel (by norm_num)))
  have hF_ana_rhp : AnalyticOnNhd ℂ (realMellin ψ) (rightHalfPlane 0) :=
    hF_diff.analyticOnNhd (isOpen_rightHalfPlane 0)
  have hS_eq_F_nhds : S =ᶠ[𝓝 s₀] realMellin ψ := by
    have hfps_F : HasFPowerSeriesAt (realMellin ψ) p s₀ := by
      dsimp [p]
      rw [taylorPowerSeries_def]
      exact (hF_ana_rhp s₀ hs₀_rhp).hasFPowerSeriesAt
    have hfps_S : HasFPowerSeriesOnBall S p s₀ p.radius := by
      simpa [S] using (p.hasFPowerSeriesOnBall hp_rad_pos).comp_sub s₀
    filter_upwards [hfps_S.eventually_hasSum_sub, hfps_F.eventually_hasSum_sub] with z hzS hzF
    exact hzS.unique hzF
  have hball_LHS : AnalyticOnNhd ℂ (fun z ↦ poleClearPoly z * S z)
      (Metric.eball s₀ (ENNReal.ofReal ‖s₀‖)) :=
    (differentiable_poleClearPoly.differentiableOn.analyticOnNhd isOpen_univ
      |>.mono (subset_univ _)).mul hS_ana
  have hball_RHS : AnalyticOnNhd ℂ (poleClearNumer (1 / 4))
      (Metric.eball s₀ (ENNReal.ofReal ‖s₀‖)) :=
    (differentiable_poleClearNumer (by norm_num)).differentiableOn.analyticOnNhd isOpen_univ
      |>.mono (subset_univ _)
  have hs₀_eball : s₀ ∈ Metric.eball s₀ (ENNReal.ofReal ‖s₀‖) := Metric.mem_eball_self hr_pos
  have hev_ball : (fun z ↦ poleClearPoly z * S z) =ᶠ[𝓝 s₀] poleClearNumer (1 / 4) := by
    filter_upwards [hS_eq_F_nhds, (isOpen_rightHalfPlane 0).mem_nhds hs₀_rhp] with z hz1 hz2
    rw [hz1]
    exact poleClear_relation_of_re_pos (by norm_num) hz2
  have heq_ball := hball_LHS.eqOn_of_preconnected_of_eventuallyEq hball_RHS
    (Metric.isConnected_eball hr_pos).isPreconnected hs₀_eball hev_ball
  let s_pole : ℂ := (-1 / 2 : ℂ) + Complex.I
  have hpole_eball : s_pole ∈ Metric.eball s₀ (ENNReal.ofReal ‖s₀‖) := by
    rw [Metric.mem_eball, edist_dist, dist_eq_norm]
    refine (ENNReal.ofReal_lt_ofReal_iff hs₀_norm_pos).mpr ?_
    have hsq_lt : ‖s_pole - s₀‖ ^ 2 < ‖s₀‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      have hdiff : s_pole - s₀ = (-3 / 2 : ℂ) - Complex.I := by
        dsimp [s_pole, s₀]
        ring
      rw [hdiff]
      simp [Complex.normSq_apply, s₀]
      norm_num
    nlinarith [norm_nonneg (s_pole - s₀), norm_nonneg s₀]
  have hval := heq_ball hpole_eball
  obtain ⟨hP0, hQne⟩ := poleClear_at_singular_point (r := (1 / 4 : ℝ))
  dsimp [s_pole] at hval
  rw [hP0, zero_mul] at hval
  exact hQne hval.symm

end Papers.arxiv_2608_07972
