module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Philip Korman, "Generalized Pohozhaev's identity for radial solutions of
p-Laplace equations", arXiv:2601.08098 (v1), https://arxiv.org/abs/2601.08098
(Georgian Math. J. 30 (2023), no. 2, 263-267).
Original paper copyright (c) 2026 Philip Korman. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Operators and Radial Solution Predicates

This module defines the canonical real-analytic operators and radial boundary-value
predicates used in Philip Korman's generalized Pohozhaev identity for radial solutions of
semilinear Laplace and $p$-Laplace equations (`arXiv:2601.08098v1`, `p-Pohozhaev5.tex`).

## Main declarations

* `Papers.arxiv_2601_08098.pLaplacePhi`: the $p$-Laplace flux map
  $\varphi(t) = t \lvert t \rvert^{p - 2}$.
* `Papers.arxiv_2601_08098.primitiveF`: the nonlinearity potential
  $F(u) = \int_0^u f(t)\,dt$.
* `Papers.arxiv_2601_08098.eulerOperatorPLaplace`: the auxiliary second-order Euler
  differential operator $L[\psi](r) = (p - 1) r^2 \psi''(r) - (n - 1) r \psi'(r) +
  (n - 1) \psi(r)$ from Section 3.
* `Papers.arxiv_2601_08098.eulerOperatorLaplace`: the Laplace specialization
  $L[\psi](r) = r^2 \psi''(r) - (n - 1) r \psi'(r) + (n - 1) \psi(r)$ from Section 1.
* `Papers.arxiv_2601_08098.IsRadialPLaplaceSolution`: $C^2[0, 1]$ radial solution of
  $\varphi(u'(r))' + \frac{n - 1}{r} \varphi(u'(r)) + f(u(r)) = 0$ on $(0, 1)$ with
  $u'(0) = u(1) = 0$.
* `Papers.arxiv_2601_08098.IsRadialLaplaceSolution`: $C^2[0, 1]$ radial solution of
  $u''(r) + \frac{n - 1}{r} u'(r) + f(u(r)) = 0$ on $(0, 1)$ with $u'(0) = u(1) = 0$.

## Source correspondence

* `p-Pohozhaev5.tex:88,96`: $F(u) = \int_0^u f(t)\,dt$ (`primitiveF`).
* `p-Pohozhaev5.tex:98-102,111`: radial semilinear Laplace problem and
  Euler operator $L[\psi]$ (`IsRadialLaplaceSolution`, `eulerOperatorLaplace`).
* `p-Pohozhaev5.tex:245-250,259,265-266`: radial $p$-Laplace
  problem, $\varphi(t) = t \lvert t \rvert^{p - 2}$, Euler operator $L[\psi]$, and
  homogeneity relation $t \varphi'(t) = (p - 1) \varphi(t)$ (`pLaplacePhi`,
  `IsRadialPLaplaceSolution`, `eulerOperatorPLaplace`, `mul_deriv_pLaplacePhi`).

## Formalization Notes

None in the definitions; boundary behavior in dimension $n = 1$ when $\psi(0) \neq 0$ and
the motivational boundary condition in equation `(1.3)` are analyzed in
`PLaplaceIdentity.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2601_08098

open Set Filter Topology intervalIntegral

/-- The scalar $p$-Laplace flux map $\varphi(t) = t \lvert t \rvert^{p - 2}$ for
$p, t \in \mathbb{R}$. -/
noncomputable def pLaplacePhi (p t : ℝ) : ℝ :=
  t * |t| ^ (p - 2)

theorem pLaplacePhi_def (p t : ℝ) : pLaplacePhi p t = t * |t| ^ (p - 2) :=
  rfl

@[simp]
theorem pLaplacePhi_zero (p : ℝ) : pLaplacePhi p 0 = 0 := by
  simp [pLaplacePhi]

@[simp]
theorem pLaplacePhi_two (t : ℝ) : pLaplacePhi 2 t = t := by
  simp [pLaplacePhi]

@[simp]
theorem pLaplacePhi_neg (p t : ℝ) : pLaplacePhi p (-t) = -pLaplacePhi p t := by
  simp [pLaplacePhi]

/-- For positive $t$, $\varphi(t) = t^{p - 1}$. -/
theorem pLaplacePhi_of_pos (p : ℝ) {t : ℝ} (ht : 0 < t) :
    pLaplacePhi p t = t ^ (p - 1) := by
  rw [pLaplacePhi, abs_of_pos ht]
  have h1 : t * t ^ (p - 2) = t ^ (1 : ℝ) * t ^ (p - 2) := by
    rw [Real.rpow_one]
  rw [h1, ← Real.rpow_add ht]
  ring_nf

/-- For negative $t$, $\varphi(t) = -(-t)^{p - 1}$. -/
theorem pLaplacePhi_of_neg (p : ℝ) {t : ℝ} (ht : t < 0) :
    pLaplacePhi p t = -((-t) ^ (p - 1)) := by
  have hpos : 0 < -t := neg_pos.mpr ht
  have h := pLaplacePhi_of_pos p hpos
  rw [pLaplacePhi_neg] at h
  linarith

/-- Algebraic identity $\varphi(t) t = \lvert t \rvert^p$ for all $p > 0$ and $t \in \mathbb{R}$. -/
theorem pLaplacePhi_mul_self {p : ℝ} (hp : 0 < p) (t : ℝ) :
    pLaplacePhi p t * t = |t| ^ p := by
  by_cases ht : t = 0
  · subst ht
    rw [pLaplacePhi_zero, zero_mul, abs_zero, Real.zero_rpow (ne_of_gt hp)]
  · have habs : 0 < |t| := abs_pos.mpr ht
    calc
      pLaplacePhi p t * t = (t * t) * |t| ^ (p - 2) := by
        rw [pLaplacePhi]
        ring
      _ = |t| ^ (2 : ℝ) * |t| ^ (p - 2) := by
        have hsq : t * t = |t| ^ (2 : ℝ) := by
          rw [Real.rpow_two, sq_abs]
          ring
        rw [hsq]
      _ = |t| ^ p := by
        rw [← Real.rpow_add habs]
        ring_nf

/-- Absolute value of $\varphi(t)$ equals $\lvert t \rvert^{p - 1}$ for $p > 1$. -/
theorem abs_pLaplacePhi {p : ℝ} (hp : 1 < p) (t : ℝ) :
    |pLaplacePhi p t| = |t| ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy t 0 with htn | rfl | htp
  · rw [pLaplacePhi_of_neg p htn, abs_neg, abs_of_neg htn]
    exact abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr htn) (p - 1))
  · rw [pLaplacePhi_zero, abs_zero, Real.zero_rpow (ne_of_gt hp1)]
  · rw [pLaplacePhi_of_pos p htp, abs_of_pos htp]
    exact abs_of_pos (Real.rpow_pos_of_pos htp (p - 1))

/-- Inversion of $\varphi_p$ by its Hölder-conjugate map $\varphi_{p/(p-1)}$. -/
theorem pLaplacePhi_conj_inv {p : ℝ} (hp : 1 < p) (t : ℝ) :
    pLaplacePhi (p / (p - 1)) (pLaplacePhi p t) = t := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq_sub : p / (p - 1) - 1 = (p - 1)⁻¹ := by
    field_simp [ne_of_gt hp1]
    ring
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := neg_pos.mpr ht
    have hphi : pLaplacePhi p t = -((-t) ^ (p - 1)) := pLaplacePhi_of_neg p ht
    have hrpos : 0 < (-t) ^ (p - 1) := Real.rpow_pos_of_pos hpos (p - 1)
    rw [hphi, pLaplacePhi_neg, pLaplacePhi_of_pos _ hrpos, hq_sub]
    rw [← Real.rpow_mul (le_of_lt hpos), mul_inv_cancel₀ (ne_of_gt hp1), Real.rpow_one, neg_neg]
  · simp
  · have hrpos : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht (p - 1)
    rw [pLaplacePhi_of_pos p ht, pLaplacePhi_of_pos _ hrpos, hq_sub]
    rw [← Real.rpow_mul (le_of_lt ht), mul_inv_cancel₀ (ne_of_gt hp1), Real.rpow_one]

/-- Conjugate-power energy identity $\lvert \varphi_p(t) \rvert^{p/(p-1)} = \varphi_p(t) t$. -/
theorem abs_pLaplacePhi_rpow_conj {p : ℝ} (hp : 1 < p) (t : ℝ) :
    |pLaplacePhi p t| ^ (p / (p - 1)) = pLaplacePhi p t * t := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [abs_pLaplacePhi hp t, ← Real.rpow_mul (abs_nonneg t)]
  have hexp : (p - 1) * (p / (p - 1)) = p := by
    field_simp [ne_of_gt hp1]
  rw [hexp, pLaplacePhi_mul_self hp0 t]

/-- Continuity of $\varphi(t) = t \lvert t \rvert^{p - 2}$ on $\mathbb{R}$ for $p > 1$. -/
theorem continuous_pLaplacePhi {p : ℝ} (hp : 1 < p) :
    Continuous (pLaplacePhi p) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : pLaplacePhi p =ᶠ[𝓝 t] fun s ↦ -((-s) ^ (p - 1)) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact pLaplacePhi_of_neg p hs
    refine ContinuousAt.congr ?_ hev.symm
    have hneg : ContinuousAt (fun s : ℝ ↦ -s) t := continuous_neg.continuousAt
    have hrpow : ContinuousAt (fun u : ℝ ↦ u ^ (p - 1)) (-t) :=
      Real.continuousAt_rpow_const (-t) (p - 1) (Or.inl (ne_of_gt (neg_pos.mpr ht)))
    exact (hrpow.comp hneg).neg
  · rw [ContinuousAt, pLaplacePhi_zero, Metric.tendsto_nhds]
    intro ε hε
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hδ : 0 < ε ^ (p - 1)⁻¹ := Real.rpow_pos_of_pos hε (p - 1)⁻¹
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [Real.dist_eq, sub_zero, abs_pLaplacePhi hp s]
    calc
      |s| ^ (p - 1) < (ε ^ (p - 1)⁻¹) ^ (p - 1) :=
        Real.rpow_lt_rpow (abs_nonneg s) hs hp1
      _ = ε := by
        rw [← Real.rpow_mul (le_of_lt hε), inv_mul_cancel₀ (ne_of_gt hp1), Real.rpow_one]
  · have hev : pLaplacePhi p =ᶠ[𝓝 t] fun s ↦ s ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact pLaplacePhi_of_pos p hs
    refine ContinuousAt.congr ?_ hev.symm
    exact Real.continuousAt_rpow_const t (p - 1) (Or.inl (ne_of_gt ht))

/-- Derivative of $\varphi(t) = t \lvert t \rvert^{p - 2}$ at any $t \neq 0$, and at $t = 0$
whenever $p \ge 2$. -/
theorem hasDerivAt_pLaplacePhi {p t : ℝ} (hp : 1 < p) (ht : t ≠ 0 ∨ 2 ≤ p) :
    HasDerivAt (pLaplacePhi p) ((p - 1) * |t| ^ (p - 2)) t := by
  rcases lt_trichotomy t 0 with htn | rfl | htp
  · have hpos : 0 < -t := neg_pos.mpr htn
    have hev : pLaplacePhi p =ᶠ[𝓝 t] fun s ↦ -((-s) ^ (p - 1)) := by
      filter_upwards [Iio_mem_nhds htn] with s hs
      exact pLaplacePhi_of_neg p hs
    have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ (p - 1)) ((p - 1) * (-t) ^ (p - 1 - 1)) (-t) :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos))
    have hd2 : HasDerivAt (fun s : ℝ ↦ (-s) ^ (p - 1))
        (((p - 1) * (-t) ^ (p - 1 - 1)) * (-1)) t :=
      hd1.comp t (hasDerivAt_neg t)
    have hd3 : HasDerivAt (fun s : ℝ ↦ -((-s) ^ (p - 1)))
        (-(((p - 1) * (-t) ^ (p - 1 - 1)) * (-1))) t :=
      hd2.neg
    refine (hd3.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg htn]
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp]
    ring
  · rcases ht with hne | hp2
    · exact False.elim (hne rfl)
    · rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
      · have heq : pLaplacePhi 2 = id := by
          ext s
          exact pLaplacePhi_two s
        rw [heq]
        exact (hasDerivAt_id (0 : ℝ)).congr_deriv (by norm_num)
      · rw [hasDerivAt_iff_tendsto_slope_zero]
        have hp2_pos : 0 < p - 2 := sub_pos.mpr hp2_lt
        rw [abs_zero, Real.zero_rpow (ne_of_gt hp2_pos), mul_zero, pLaplacePhi_zero]
        simp only [zero_add, sub_zero]
        have hcont : ContinuousAt (fun s : ℝ ↦ |s| ^ (p - 2)) 0 := by
          have hr : ContinuousAt (fun u : ℝ ↦ u ^ (p - 2)) |0| :=
            Real.continuousAt_rpow_const |0| (p - 2) (Or.inr (le_of_lt hp2_pos))
          exact hr.comp continuous_abs.continuousAt
        have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
          have h0 : (|0| : ℝ) ^ (p - 2) = 0 := by
            rw [abs_zero, Real.zero_rpow (ne_of_gt hp2_pos)]
          have ht0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
          rwa [h0] at ht0
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [smul_eq_mul, pLaplacePhi]
        field_simp [Set.mem_compl_singleton_iff.mp hs]
  · have hev : pLaplacePhi p =ᶠ[𝓝 t] fun s ↦ s ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds htp] with s hs
      exact pLaplacePhi_of_pos p hs
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * t ^ (p - 1 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt htp))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos htp]
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp]

/-- Homogeneity identity $t \varphi'(t) = (p - 1) \varphi(t)$. When $t \neq 0$ or $p \ge 2$,
$\varphi$ is genuinely differentiable at $t$ by `hasDerivAt_pLaplacePhi`. -/
theorem mul_deriv_pLaplacePhi {p : ℝ} (hp : 1 < p) (t : ℝ) :
    t * deriv (pLaplacePhi p) t = (p - 1) * pLaplacePhi p t := by
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [(hasDerivAt_pLaplacePhi hp (Or.inl ht)).deriv, pLaplacePhi]
    ring

/-- Global derivative of $\lvert s \rvert^q$ for $q > 1$:
$\frac{d}{ds} \lvert s \rvert^q = q \, \varphi_q(s)$ for every $s \in \mathbb{R}$. -/
theorem hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ q) (q * pLaplacePhi q s) s := by
  rcases lt_trichotomy s 0 with hsn | rfl | hsp
  · have hpos : 0 < -s := neg_pos.mpr hsn
    have hev : (fun x : ℝ ↦ |x| ^ q) =ᶠ[𝓝 s] fun x ↦ (-x) ^ q := by
      filter_upwards [Iio_mem_nhds hsn] with x hx
      rw [abs_of_neg hx]
    have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ q) (q * (-s) ^ (q - 1)) (-s) :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos))
    have hd2 : HasDerivAt (fun x : ℝ ↦ (-x) ^ q) ((q * (-s) ^ (q - 1)) * (-1)) s :=
      hd1.comp s (hasDerivAt_neg s)
    refine (hd2.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [pLaplacePhi_of_neg q hsn]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hq0 : 0 < q := lt_trans zero_lt_one hq
    rw [pLaplacePhi_zero, mul_zero, abs_zero, Real.zero_rpow (ne_of_gt hq0)]
    simp only [zero_add, sub_zero]
    have hlim : Tendsto (pLaplacePhi q) (𝓝[≠] 0) (𝓝 0) := by
      have ht0 := ((continuous_pLaplacePhi hq).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      rwa [pLaplacePhi_zero] at ht0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
    simp only [smul_eq_mul]
    have hmul : pLaplacePhi q x * x = |x| ^ q := pLaplacePhi_mul_self hq0 x
    calc
      pLaplacePhi q x = x⁻¹ * (pLaplacePhi q x * x) := by
        field_simp [hx0]
      _ = x⁻¹ * |x| ^ q := by
        rw [hmul]
  · have hev : (fun x : ℝ ↦ |x| ^ q) =ᶠ[𝓝 s] fun x ↦ x ^ q := by
      filter_upwards [Ioi_mem_nhds hsp] with x hx
      rw [abs_of_pos hx]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * s ^ (q - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hsp))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [pLaplacePhi_of_pos q hsp]

/-- Chain-rule derivative of the kinetic energy density $(p - 1) \varphi_p(g(r)) g(r)$
whenever the flux $w(r) = \varphi_p(g(r))$ is differentiable at $r$ (valid for all $p > 1$,
including at zeroes of $g(r)$ when $1 < p < 2$). -/
theorem hasDerivAt_pLaplacePhi_mul_self_comp {p : ℝ} (hp : 1 < p) {g : ℝ → ℝ} {r w' : ℝ}
    (hw : HasDerivAt (fun s ↦ pLaplacePhi p (g s)) w' r) :
    HasDerivAt (fun s ↦ (p - 1) * (pLaplacePhi p (g s) * g s)) (p * g r * w') r := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < p / (p - 1) := by
    rw [one_lt_div hp1]
    linarith
  have hd_dual : HasDerivAt (fun x : ℝ ↦ |x| ^ (p / (p - 1)))
      ((p / (p - 1)) * pLaplacePhi (p / (p - 1)) (pLaplacePhi p (g r)))
      (pLaplacePhi p (g r)) :=
    hasDerivAt_abs_rpow hq (pLaplacePhi p (g r))
  have hd_comp := (hd_dual.comp r hw).const_mul (p - 1)
  change HasDerivAt (fun s ↦ (p - 1) * |pLaplacePhi p (g s)| ^ (p / (p - 1))) _ r at hd_comp
  have hfun : (fun s ↦ (p - 1) * |pLaplacePhi p (g s)| ^ (p / (p - 1))) =
      fun s ↦ (p - 1) * (pLaplacePhi p (g s) * g s) := by
    ext s
    rw [abs_pLaplacePhi_rpow_conj hp (g s)]
  rw [hfun] at hd_comp
  refine hd_comp.congr_deriv ?_
  rw [pLaplacePhi_conj_inv hp (g r)]
  field_simp [ne_of_gt hp1]

/-- The nonlinearity potential $F(u) = \int_0^u f(t)\,dt$. -/
noncomputable def primitiveF (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, f t

theorem primitiveF_def (f : ℝ → ℝ) (u : ℝ) :
    primitiveF f u = ∫ t in (0 : ℝ)..u, f t :=
  rfl

@[simp]
theorem primitiveF_zero (f : ℝ → ℝ) : primitiveF f 0 = 0 := by
  simp [primitiveF]

/-- Fundamental Theorem of Calculus for $F(u) = \int_0^u f(t)\,dt$: for continuous $f$,
$F'(u) = f(u)$ at every $u \in \mathbb{R}$. -/
theorem hasDerivAt_primitiveF {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (primitiveF f) (f u) u :=
  integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
    (hf.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 u)) hf.continuousAt

/-- Continuity of $F(u) = \int_0^u f(t)\,dt$ for continuous $f$. -/
theorem continuous_primitiveF {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (primitiveF f) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_primitiveF hf u).continuousAt

/-- The $p$-Laplace auxiliary Euler differential operator
$L[\psi](r) = (p - 1) r^2 \psi''(r) - (n - 1) r \psi'(r) + (n - 1) \psi(r)$. -/
noncomputable def eulerOperatorPLaplace (p : ℝ) (n : ℕ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (p - 1) * r ^ 2 * deriv (deriv ψ) r - ((n : ℝ) - 1) * r * deriv ψ r + ((n : ℝ) - 1) * ψ r

theorem eulerOperatorPLaplace_def (p : ℝ) (n : ℕ) (ψ : ℝ → ℝ) (r : ℝ) :
    eulerOperatorPLaplace p n ψ r =
      (p - 1) * r ^ 2 * deriv (deriv ψ) r - ((n : ℝ) - 1) * r * deriv ψ r +
        ((n : ℝ) - 1) * ψ r :=
  rfl

/-- The Laplace auxiliary Euler differential operator
$L[\psi](r) = r^2 \psi''(r) - (n - 1) r \psi'(r) + (n - 1) \psi(r)$. -/
noncomputable def eulerOperatorLaplace (n : ℕ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * deriv (deriv ψ) r - ((n : ℝ) - 1) * r * deriv ψ r + ((n : ℝ) - 1) * ψ r

theorem eulerOperatorLaplace_def (n : ℕ) (ψ : ℝ → ℝ) (r : ℝ) :
    eulerOperatorLaplace n ψ r =
      r ^ 2 * deriv (deriv ψ) r - ((n : ℝ) - 1) * r * deriv ψ r + ((n : ℝ) - 1) * ψ r :=
  rfl

@[simp]
theorem eulerOperatorPLaplace_two (n : ℕ) (ψ : ℝ → ℝ) (r : ℝ) :
    eulerOperatorPLaplace 2 n ψ r = eulerOperatorLaplace n ψ r := by
  rw [eulerOperatorPLaplace, eulerOperatorLaplace]
  ring

@[simp]
theorem eulerOperatorPLaplace_at_zero (p : ℝ) (n : ℕ) (ψ : ℝ → ℝ) :
    eulerOperatorPLaplace p n ψ 0 = ((n : ℝ) - 1) * ψ 0 := by
  simp [eulerOperatorPLaplace]

@[simp]
theorem eulerOperatorLaplace_at_zero (n : ℕ) (ψ : ℝ → ℝ) :
    eulerOperatorLaplace n ψ 0 = ((n : ℝ) - 1) * ψ 0 := by
  simp [eulerOperatorLaplace]

/-- Predicate stating that $u \in C^2[0, 1]$ is a classical radial solution of the
$p$-Laplace Dirichlet boundary-value problem
$\varphi(u'(r))' + \frac{n - 1}{r} \varphi(u'(r)) + f(u(r)) = 0$ on $(0, 1)$ with
$u'(0) = u(1) = 0$. -/
structure IsRadialPLaplaceSolution (p : ℝ) (n : ℕ) (f u : ℝ → ℝ) : Prop where
  /-- Strictly superlinear exponent $p > 1$. -/
  one_lt_p : 1 < p
  /-- $C^2$ regularity of $u$ on $[0, 1]$. -/
  contDiffOn_u : ContDiffOn ℝ 2 u (Icc 0 1)
  /-- Differentiability of the $p$-Laplace flux $\varphi(u'(r))$ on $(0, 1)$. -/
  differentiableOn_flux : DifferentiableOn ℝ (fun r ↦ pLaplacePhi p (deriv u r)) (Ioo 0 1)
  /-- Radial $p$-Laplace differential equation on $(0, 1)$. -/
  radial_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
    deriv (fun s ↦ pLaplacePhi p (deriv u s)) r +
      ((n : ℝ) - 1) / r * pLaplacePhi p (deriv u r) + f (u r) = 0
  /-- Symmetry boundary condition $u'(0) = 0$ on $[0, 1]$. -/
  deriv_zero : derivWithin u (Icc 0 1) 0 = 0
  /-- Dirichlet boundary condition $u(1) = 0$. -/
  eval_one : u 1 = 0

/-- Predicate stating that $u \in C^2[0, 1]$ is a classical radial solution of the
semilinear Laplace Dirichlet boundary-value problem
$u''(r) + \frac{n - 1}{r} u'(r) + f(u(r)) = 0$ on $(0, 1)$ with $u'(0) = u(1) = 0$. -/
structure IsRadialLaplaceSolution (n : ℕ) (f u : ℝ → ℝ) : Prop where
  /-- $C^2$ regularity of $u$ on $[0, 1]$. -/
  contDiffOn_u : ContDiffOn ℝ 2 u (Icc 0 1)
  /-- Radial Laplace differential equation on $(0, 1)$. -/
  radial_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
    deriv (deriv u) r + ((n : ℝ) - 1) / r * deriv u r + f (u r) = 0
  /-- Symmetry boundary condition $u'(0) = 0$ on $[0, 1]$. -/
  deriv_zero : derivWithin u (Icc 0 1) 0 = 0
  /-- Dirichlet boundary condition $u(1) = 0$. -/
  eval_one : u 1 = 0

/-- On the open interval $(0, 1)$, a $C^k[0, 1]$ function ($k \ge 1$) is ambiently
differentiable and its `derivWithin` on $[0, 1]$ agrees with `deriv`. -/
theorem differentiableAt_of_contDiffOn_Icc {k : WithTop ℕ∞} {g : ℝ → ℝ} (hk : 1 ≤ k)
    (hg : ContDiffOn ℝ k g (Icc 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ g r :=
  (hg.contDiffAt (Icc_mem_nhds hr.1 hr.2)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hk))

/-- On $(0, 1)$, `derivWithin g (Icc 0 1)` agrees with `deriv g`. -/
theorem derivWithin_Icc_eq_deriv_of_mem_Ioo (g : ℝ → ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    derivWithin g (Icc 0 1) r = deriv g r :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)

/-- For $g \in C^2[0, 1]$ and $r \in (0, 1)$, `deriv g` is differentiable at $r$ and its
derivative agrees with the second `derivWithin` on $[0, 1]$. -/
theorem hasDerivAt_deriv_of_contDiffOn_two {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv g) (derivWithin (derivWithin g (Icc 0 1)) (Icc 0 1) r) r := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hg1 : ContDiffOn ℝ 1 (derivWithin g (Icc 0 1)) (Icc 0 1) :=
    hg.derivWithin hs (by norm_num)
  have hd1 : DifferentiableAt ℝ (derivWithin g (Icc 0 1)) r :=
    differentiableAt_of_contDiffOn_Icc le_rfl hg1 hr
  have hev : derivWithin g (Icc 0 1) =ᶠ[𝓝 r] deriv g := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs_mem
    exact derivWithin_Icc_eq_deriv_of_mem_Ioo g hs_mem
  have hd_eq : deriv (derivWithin g (Icc 0 1)) r =
      derivWithin (derivWithin g (Icc 0 1)) (Icc 0 1) r :=
    (derivWithin_Icc_eq_deriv_of_mem_Ioo (derivWithin g (Icc 0 1)) hr).symm
  rw [← hd_eq]
  exact hd1.hasDerivAt.congr_of_eventuallyEq hev.symm

/-- At $p = 2$, `IsRadialPLaplaceSolution 2 n f u` is equivalent to
`IsRadialLaplaceSolution n f u`. -/
@[simp]
theorem isRadialPLaplaceSolution_two_iff (n : ℕ) (f u : ℝ → ℝ) :
    IsRadialPLaplaceSolution 2 n f u ↔ IsRadialLaplaceSolution n f u := by
  constructor
  · intro h
    refine
      { contDiffOn_u := h.contDiffOn_u
        radial_eq := ?_
        deriv_zero := h.deriv_zero
        eval_one := h.eval_one }
    intro r hr
    simpa [pLaplacePhi_two] using h.radial_eq r hr
  · intro h
    refine
      { one_lt_p := one_lt_two
        contDiffOn_u := h.contDiffOn_u
        differentiableOn_flux := ?_
        radial_eq := ?_
        deriv_zero := h.deriv_zero
        eval_one := h.eval_one }
    · intro r hr
      have hd : DifferentiableAt ℝ (deriv u) r :=
        (hasDerivAt_deriv_of_contDiffOn_two h.contDiffOn_u hr).differentiableAt
      simpa [pLaplacePhi_two] using hd.differentiableWithinAt
    · intro r hr
      simpa [pLaplacePhi_two] using h.radial_eq r hr

end Papers.arxiv_2601_08098

end
