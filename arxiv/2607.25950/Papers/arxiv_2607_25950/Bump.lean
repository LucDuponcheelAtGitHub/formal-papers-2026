module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christopher W. Curtis and David M. Bortz,
"Weak-form Extended Dynamic Mode Decomposition", arXiv:2607.25950 (v1),
https://arxiv.org/abs/2607.25950. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Bump Test Functions, Covering Grids, and Edge-Step Exponent Selection

This module formalizes the compactly supported polynomial bump test-function family, affine
rescaling identities, midpoint-overlap covering grids, $s \to 1^-$ test-count divergence, and
edge-step exponent selection rule from Sections 2.1 and 2.5 of Christopher W. Curtis and David M.
Bortz, *Weak-form Extended Dynamic Mode Decomposition* (`arXiv:2607.25950v1`):

1. **Standard polynomial reference bump**: `wedmdRefBump` ($\tilde{\psi}(t) = (1 - t^2)^p$ on
   $[-1, 1]$ and $0$ outside), parity, nonnegativity, upper bound by $1$, support and topological
   support characterizations, continuity for $0 < p$, global $C^1(\mathbb{R})$ regularity and
   piecewise derivative formula for $1 < p$, zero total derivative integral, and strict positivity
   of bump mass integrals for $0 \le p$.
2. **Translated and rescaled test functions**: `wedmdTestFunc`
   ($\psi_{p,r,c}(t) = \tilde{\psi}_p(2(t - c)/r)$), support $[c - r/2, c + r/2]$, global
   $C^1(\mathbb{R})$ smoothness and chain-rule derivative for $1 < p$, vanishing of values and
   derivatives at the observation endpoints $0$ and $t_f$ whenever $[c - r/2, c + r/2] \subseteq
   [0, t_f]$, affine change-of-variables formulas reducing $[0, t_f]$ weak integrals to $[-1, 1]$,
   and exact and upper-bound $L^2$ norm-square integrals.
3. **Midpoint overlap spacing, covering grids, and $s \to 1^-$ limit**: midpoint symmetry,
   paper spacing parameter `wedmdOverlapSpacing` ($\frac{r}{2}\sqrt{1 - s^{1/p}}$), exact midpoint
   overlap characterizations (`sub_eq_two_mul_wedmdOverlapSpacing_iff` and
   `midpoint_sub_eq_wedmdOverlapSpacing_iff`), covering count `wedmdTestCount`
   ($K = \lceil 2(t_f - r) / (r\sqrt{1 - s^{1/p}})\rceil$), covering, overlap, and interior-node
   guarantees for both shifted and uniform center grids on $[0, t_f]$, and divergence
   $K(s) \to \infty$ as $s \to 1^-$.
4. **Edge-step exponent selection**: discrete half-support step count `wedmdHalfSupportSteps`
   ($m_s = \lfloor r / (2\,\delta t)\rfloor$) and logarithmic exponent formula `wedmdEdgeExponent`
   ($p = \log(\tau_l) / \log((2 m_s - 1) / m_s^2)$) solving
   $(1 - (1 - 1/m_s)^2)^p = \tau_l$ for $m_s \ge 2$ and $\tau_l \in (0, 1)$, together with strict
   positivity and the $1 < p$ threshold characterization.

## Main declarations

- `wedmdRefBump`, `support_wedmdRefBump`, `tsupport_wedmdRefBump`, `continuous_wedmdRefBump`,
  `hasDerivAt_wedmdRefBump`, `deriv_wedmdRefBump`, `contDiff_one_wedmdRefBump`,
  `integral_deriv_wedmdRefBump_eq_zero`, `integral_wedmdRefBump_eq_two_mul`,
  `integral_wedmdRefBump_Icc_zero_one_pos`, `integral_wedmdRefBump_pos`.
- `wedmdTestFunc`, `support_wedmdTestFunc`, `tsupport_wedmdTestFunc`,
  `contDiff_one_wedmdTestFunc`, `deriv_wedmdTestFunc`, `wedmdTestFunc_zero_of_mem_Icc`,
  `wedmdTestFunc_tf_of_mem_Icc`, `deriv_wedmdTestFunc_zero_of_mem_Icc`,
  `deriv_wedmdTestFunc_tf_of_mem_Icc`, `integral_wedmdTestFunc_smul_eq`,
  `integral_deriv_wedmdTestFunc_smul_eq`, `integral_sq_wedmdTestFunc_eq`,
  `integral_sq_wedmdTestFunc_le`.
- `wedmdOverlapSpacing`, `sub_eq_two_mul_wedmdOverlapSpacing_iff`,
  `midpoint_sub_eq_wedmdOverlapSpacing_iff`, `wedmdTestFunc_midpoint_of_sub_eq_wedmdOverlapSpacing`,
  `lt_wedmdTestFunc_midpoint_of_sub_eq_wedmdOverlapSpacing`,
  `wedmdOverlapSpacing_midpoint_ne_counterexample`, `wedmdTestCount`,
  `Icc_subset_biUnion_wedmdTestCount`, `uniformCenters_cover_and_overlap`,
  `exists_grid_point_mem_Ioo_of_dt_lt`, `uniformCenters_exists_interior_grid_point`,
  `tendsto_wedmdTestCount_nhdsWithin_one`.
- `wedmdHalfSupportSteps`, `wedmdEdgeExponent`, `rpow_edge_step_eq_iff_wedmdEdgeExponent`,
  `wedmdEdgeExponent_pos`, `one_lt_wedmdEdgeExponent_iff`, `wedmdRefBump_edge_step`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.25950v1`):
- Section 2.1, standard bump $\tilde{\psi}(t) = (1 - t^2)^p \mathbf{1}_{[-1,1]}(t)$ and smoothness
  for $p > 1$ (ll. 151–155): `wedmdRefBump`, `support_wedmdRefBump`, `tsupport_wedmdRefBump`,
  `continuous_wedmdRefBump`, `hasDerivAt_wedmdRefBump`, `deriv_wedmdRefBump`,
  `contDiff_one_wedmdRefBump`, `integral_deriv_wedmdRefBump_eq_zero`,
  `integral_wedmdRefBump_eq_two_mul`, `integral_wedmdRefBump_pos`.
- Section 2.1, rescaled test function $\psi_k(t) = \tilde{\psi}(2(t - c_k)/r)$, affine $[-1, 1]$
  change of variables, and $L^2$ norm-square integral $\frac{r}{2}\int_{-1}^1 (1 - t^2)^{2p}\,dt$
  (ll. 147–150, 202–205): `wedmdTestFunc`, `support_wedmdTestFunc`, `tsupport_wedmdTestFunc`,
  `contDiff_one_wedmdTestFunc`, `deriv_wedmdTestFunc`, `integral_wedmdTestFunc_smul_eq`,
  `integral_deriv_wedmdTestFunc_smul_eq`, `integral_sq_wedmdTestFunc_eq`,
  `integral_sq_wedmdTestFunc_le`.
- Section 2.1, midpoint overlap condition $\psi_k(t_*) = \psi_{k+1}(t_*) = s$, covering condition
  $[0, t_f] \subseteq \bigcup_{k=0}^K [c_k - r/2, c_k + r/2]$, test count $K$, interior quadrature
  node guarantee, and $s \to 1^-$ divergence (ll. 155–171): `wedmdTestFunc_midpoint_symm`,
  `wedmdOverlapSpacing`, `sub_eq_two_mul_wedmdOverlapSpacing_iff`,
  `midpoint_sub_eq_wedmdOverlapSpacing_iff`, `wedmdTestCount`, `Icc_subset_biUnion_wedmdTestCount`,
  `uniformCenters_cover_and_overlap`, `exists_grid_point_mem_Ioo_of_dt_lt`,
  `uniformCenters_exists_interior_grid_point`, `tendsto_wedmdTestCount_nhdsWithin_one`.
- Section 2.5 and Algorithm 1, half-support step count
  $m_s = \lfloor r / (2\,\delta t)\rfloor$ and edge-step exponent
  $p = \log(\tau_l) / \log((2 m_s - 1)/m_s^2)$ (ll. 419–434): `wedmdHalfSupportSteps`,
  `wedmdEdgeExponent`, `rpow_edge_step_eq_iff_wedmdEdgeExponent`, `wedmdEdgeExponent_pos`,
  `one_lt_wedmdEdgeExponent_iff`, `wedmdRefBump_edge_step`.

## Formalization Notes

- In `arXiv:2607.25950v1`, Section 2.1 (p. 4, ll. 157–162), solving the midpoint overlap condition
  $\psi_k(t_*) = \psi_{k+1}(t_*) = s$ at $t_* = (c_k + c_{k+1})/2$ for
  $\psi_k(t) = \tilde{\psi}(2(t - c_k)/r)$ gives the center-to-midpoint half-spacing
  $t_* - c_k = \frac{r}{2}\sqrt{1 - s^{1/p}}$ and hence the center-to-center spacing
  $c_{k+1} - c_k = r\sqrt{1 - s^{1/p}}$ (`sub_eq_two_mul_wedmdOverlapSpacing_iff`,
  `midpoint_sub_eq_wedmdOverlapSpacing_iff`), rather than
  $c_{k+1} - c_k = \frac{r}{2}\sqrt{1 - s^{1/p}}$ as displayed on l. 161. At spacing
  $c_{k+1} - c_k = \frac{r}{2}\sqrt{1 - s^{1/p}}$, the common midpoint value equals
  $((3 + s^{1/p})/4)^p > s$ (`wedmdTestFunc_midpoint_of_sub_eq_wedmdOverlapSpacing`,
  `lt_wedmdTestFunc_midpoint_of_sub_eq_wedmdOverlapSpacing`,
  `wedmdOverlapSpacing_midpoint_ne_counterexample`); accordingly, the covering count
  $K = \lceil 2(t_f - r) / (r\sqrt{1 - s^{1/p}})\rceil$ on l. 169 conservatively halves the center
  spacing and ensures that uniform centers satisfy $\psi_k(t_*) \ge s$
  (`uniformCenters_cover_and_overlap`).
-/

public section

namespace Papers.arxiv_2607_25950

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Standard polynomial reference bump on $[-1, 1]$ -/

section RefBump

/-- Standard compactly supported polynomial reference bump
$\tilde{\psi}_p(t) = (1 - t^2)^p$ for $t \in [-1, 1]$ and $0$ for $t \notin [-1, 1]$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdRefBump (p : ℝ) (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (-1 : ℝ) 1 then (1 - t ^ 2) ^ p else 0

theorem wedmdRefBump_def (p t : ℝ) :
    wedmdRefBump p t = if t ∈ Set.Icc (-1 : ℝ) 1 then (1 - t ^ 2) ^ p else 0 := by rfl

@[simp, grind =]
theorem wedmdRefBump_of_mem_Icc {p t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    wedmdRefBump p t = (1 - t ^ 2) ^ p := ite_eq_left ht

@[simp, grind =]
theorem wedmdRefBump_of_notMem_Icc {p t : ℝ} (ht : t ∉ Set.Icc (-1 : ℝ) 1) :
    wedmdRefBump p t = 0 := ite_eq_right ht

private lemma one_sub_sq_nonneg_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]

private lemma one_sub_sq_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]

private lemma one_sub_sq_neg_of_notMem_Icc {t : ℝ} (ht : t ∉ Set.Icc (-1 : ℝ) 1) :
    1 - t ^ 2 < 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h <;> nlinarith

private lemma neg_mem_Icc_neg_one_one_iff {t : ℝ} :
    -t ∈ Set.Icc (-1 : ℝ) 1 ↔ t ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma wedmdRefBump_eq_max_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    wedmdRefBump p t = (max 0 (1 - t ^ 2)) ^ p := by
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · rw [wedmdRefBump_of_mem_Icc ht, max_eq_right (one_sub_sq_nonneg_of_mem_Icc ht)]
  · rw [wedmdRefBump_of_notMem_Icc ht, max_eq_left (one_sub_sq_neg_of_notMem_Icc ht).le,
      Real.zero_rpow hp.ne']

/-- The reference bump $\tilde{\psi}_p$ is an even function on $\mathbb{R}$. -/
theorem wedmdRefBump_neg (p t : ℝ) : wedmdRefBump p (-t) = wedmdRefBump p t := by
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · rw [wedmdRefBump_of_mem_Icc (neg_mem_Icc_neg_one_one_iff.mpr ht), wedmdRefBump_of_mem_Icc ht,
      neg_sq]
  · rw [wedmdRefBump_of_notMem_Icc (mt neg_mem_Icc_neg_one_one_iff.mp ht),
      wedmdRefBump_of_notMem_Icc ht]

/-- The reference bump $\tilde{\psi}_p$ is everywhere nonnegative. -/
theorem wedmdRefBump_nonneg (p t : ℝ) : 0 ≤ wedmdRefBump p t := by
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · rw [wedmdRefBump_of_mem_Icc ht]; exact Real.rpow_nonneg (one_sub_sq_nonneg_of_mem_Icc ht) p
  · rw [wedmdRefBump_of_notMem_Icc ht]

/-- For $0 \le p$, the reference bump satisfies $\tilde{\psi}_p(t) \le 1$ for all
$t \in \mathbb{R}$. -/
theorem wedmdRefBump_le_one {p : ℝ} (hp : 0 ≤ p) (t : ℝ) : wedmdRefBump p t ≤ 1 := by
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · rw [wedmdRefBump_of_mem_Icc ht]
    exact Real.rpow_le_one (one_sub_sq_nonneg_of_mem_Icc ht) (by nlinarith [sq_nonneg t]) hp
  · rw [wedmdRefBump_of_notMem_Icc ht]; exact zero_le_one

/-- At the origin $t = 0$, the reference bump evaluates to $1$. -/
theorem wedmdRefBump_zero (p : ℝ) : wedmdRefBump p 0 = 1 := by
  rw [wedmdRefBump_of_mem_Icc (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)]; norm_num

/-- For $0 < p$, the reference bump vanishes at the right endpoint $t = 1$. -/
theorem wedmdRefBump_one {p : ℝ} (hp : 0 < p) : wedmdRefBump p 1 = 0 := by
  rw [wedmdRefBump_of_mem_Icc (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)]
  simp [Real.zero_rpow hp.ne']

/-- For $0 < p$, the reference bump vanishes at the left endpoint $t = -1$. -/
theorem wedmdRefBump_neg_one {p : ℝ} (hp : 0 < p) : wedmdRefBump p (-1) = 0 := by
  rw [wedmdRefBump_neg p 1]; exact wedmdRefBump_one hp

/-- For $0 < p$, the reference bump is strictly positive at $t$ if and only if $t \in (-1, 1)$. -/
theorem wedmdRefBump_pos_iff {p : ℝ} (hp : 0 < p) {t : ℝ} :
    0 < wedmdRefBump p t ↔ t ∈ Set.Ioo (-1 : ℝ) 1 := by
  refine ⟨fun hpos ↦ ?_, fun ht ↦ ?_⟩
  · by_contra hnot
    by_cases hIcc : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with h | h
      · rw [le_antisymm h hIcc.1, wedmdRefBump_neg_one hp] at hpos; exact lt_irrefl 0 hpos
      · rw [le_antisymm hIcc.2 h, wedmdRefBump_one hp] at hpos; exact lt_irrefl 0 hpos
    · rw [wedmdRefBump_of_notMem_Icc hIcc] at hpos; exact lt_irrefl 0 hpos
  · rw [wedmdRefBump_of_mem_Icc (Set.Ioo_subset_Icc_self ht)]
    exact Real.rpow_pos_of_pos (one_sub_sq_pos_of_mem_Ioo ht) p

/-- For $0 < p$, the open support of $\tilde{\psi}_p$ is the open unit interval $(-1, 1)$. -/
theorem support_wedmdRefBump {p : ℝ} (hp : 0 < p) :
    Function.support (wedmdRefBump p) = Set.Ioo (-1 : ℝ) 1 := by
  ext t; rw [Function.mem_support, ← wedmdRefBump_pos_iff hp]
  exact ⟨fun hne ↦ lt_of_le_of_ne (wedmdRefBump_nonneg p t) hne.symm, ne_of_gt⟩

/-- For $0 < p$, the topological support of $\tilde{\psi}_p$ is $[-1, 1]$. -/
theorem tsupport_wedmdRefBump {p : ℝ} (hp : 0 < p) :
    tsupport (wedmdRefBump p) = Set.Icc (-1 : ℝ) 1 := by
  rw [tsupport, support_wedmdRefBump hp, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

/-- On $[-1, 1]$, integer exponents $p = n$ reduce `wedmdRefBump` to the polynomial
$(1 - t^2)^n$. -/
theorem wedmdRefBump_natCast {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    wedmdRefBump (n : ℝ) t = (1 - t ^ 2) ^ n := by
  rw [wedmdRefBump_of_mem_Icc ht, Real.rpow_natCast]

/-- For $0 < p$, the reference bump $\tilde{\psi}_p$ is continuous on $\mathbb{R}$. -/
theorem continuous_wedmdRefBump {p : ℝ} (hp : 0 < p) : Continuous (wedmdRefBump p) := by
  rw [funext (wedmdRefBump_eq_max_rpow hp)]
  exact (continuous_const.max (continuous_const.sub (continuous_pow 2))).rpow_const
    fun _ ↦ Or.inr hp.le

private lemma hasDerivAt_one_sub_sq_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ p) (-2 * p * t * (1 - t ^ 2) ^ (p - 1)) t := by
  have hquad : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - (2 : ℕ) * t ^ (2 - 1)) t :=
      HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_pow 2 t)
    exact h1.congr_deriv (by ring)
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * (1 - t ^ 2) ^ (p - 1)) (1 - t ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inr hp.le)
  have hcomp := HasDerivAt.comp t hrpow hquad
  exact (hcomp.congr_of_eventuallyEq EventuallyEq.rfl).congr_deriv (by ring)

private lemma hasDerivAt_wedmdRefBump_of_gt_neg_one {p t : ℝ} (hp : 1 < p) (hgt : -1 < t) :
    HasDerivAt (wedmdRefBump p)
      (if t ∈ Set.Icc (-1 : ℝ) 1 then -2 * p * t * (1 - t ^ 2) ^ (p - 1) else 0) t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
  · rw [ite_eq_left ⟨hgt.le, hlt1.le⟩]
    refine (hasDerivAt_one_sub_sq_rpow hp t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hgt hlt1] with x hx
    exact wedmdRefBump_of_mem_Icc (Set.Ioo_subset_Icc_self hx)
  · rw [ite_eq_left (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)]
    have hzero : -2 * p * (1 : ℝ) * (1 - (1 : ℝ) ^ 2) ^ (p - 1) = 0 := by
      simp [Real.zero_rpow hp1.ne']
    rw [hzero]
    have hleft : HasDerivWithinAt (wedmdRefBump p) 0 (Set.Iic 1) 1 := by
      have hbase := (hasDerivAt_one_sub_sq_rpow hp 1).hasDerivWithinAt (s := Set.Iic 1)
      rw [hzero] at hbase
      refine hbase.congr_of_eventuallyEq ?_ (by simp [Real.zero_rpow hp0.ne'])
      filter_upwards [Ioc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1)] with x hx
      exact wedmdRefBump_of_mem_Icc (Set.Ioc_subset_Icc_self hx)
    have hright : HasDerivWithinAt (wedmdRefBump p) 0 (Set.Ici 1) 1 := by
      refine (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (0 : ℝ)).congr
        (fun x hx ↦ ?_) (wedmdRefBump_one hp0)
      rcases eq_or_lt_of_le hx with rfl | hgt'
      · exact wedmdRefBump_one hp0
      · exact wedmdRefBump_of_notMem_Icc fun h ↦ hgt'.not_ge h.2
    simpa using hleft.union hright
  · rw [ite_eq_right fun h ↦ hgt1.not_ge h.2]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt1] with x hx
    exact wedmdRefBump_of_notMem_Icc fun h ↦ hx.not_ge h.2

/-- For $1 < p$, the reference bump $\tilde{\psi}_p$ is everywhere differentiable on $\mathbb{R}$
with derivative $-2 p t (1 - t^2)^{p - 1}$ on $[-1, 1]$ and $0$ outside $[-1, 1]$. -/
theorem hasDerivAt_wedmdRefBump {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (wedmdRefBump p)
      (if t ∈ Set.Icc (-1 : ℝ) 1 then -2 * p * t * (1 - t ^ 2) ^ (p - 1) else 0) t := by
  by_cases hgt : -1 < t
  · exact hasDerivAt_wedmdRefBump_of_gt_neg_one hp hgt
  · have hneg_gt : -1 < -t := by linarith
    have hcomp := HasDerivAt.comp t (hasDerivAt_wedmdRefBump_of_gt_neg_one hp hneg_gt)
      (hasDerivAt_neg t)
    have heq_fn : ((wedmdRefBump p) ∘ Neg.neg) = wedmdRefBump p := funext (wedmdRefBump_neg p)
    rw [heq_fn] at hcomp
    refine hcomp.congr_deriv ?_
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [ite_eq_left (neg_mem_Icc_neg_one_one_iff.mpr ht), ite_eq_left ht, neg_sq]; ring
    · rw [ite_eq_right (mt neg_mem_Icc_neg_one_one_iff.mp ht), ite_eq_right ht]; ring

/-- Explicit formula for the derivative of $\tilde{\psi}_p$ on $\mathbb{R}$ when $1 < p$. -/
theorem deriv_wedmdRefBump {p : ℝ} (hp : 1 < p) (t : ℝ) :
    deriv (wedmdRefBump p) t =
      if t ∈ Set.Icc (-1 : ℝ) 1 then -2 * p * t * (1 - t ^ 2) ^ (p - 1) else 0 :=
  (hasDerivAt_wedmdRefBump hp t).deriv

/-- For $1 < p$, the reference bump $\tilde{\psi}_p$ belongs to $C^1(\mathbb{R})$. -/
theorem contDiff_one_wedmdRefBump {p : ℝ} (hp : 1 < p) : ContDiff ℝ 1 (wedmdRefBump p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_wedmdRefBump hp t).differentiableAt, ?_⟩
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hderiv_eq : deriv (wedmdRefBump p) =
      fun t : ℝ ↦ -2 * p * t * (max 0 (1 - t ^ 2)) ^ (p - 1) := by
    ext t; rw [deriv_wedmdRefBump hp t]
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [ite_eq_left ht, max_eq_right (one_sub_sq_nonneg_of_mem_Icc ht)]
    · rw [ite_eq_right ht, max_eq_left (one_sub_sq_neg_of_notMem_Icc ht).le,
        Real.zero_rpow hp1.ne', mul_zero]
  rw [hderiv_eq]
  exact ((continuous_const.mul continuous_id).mul
    ((continuous_const.max (continuous_const.sub (continuous_pow 2))).rpow_const
      fun _ ↦ Or.inr hp1.le))

/-- For $1 < p$, the derivative $\dot{\tilde{\psi}}_p$ is an odd function on $\mathbb{R}$. -/
theorem deriv_wedmdRefBump_neg {p : ℝ} (hp : 1 < p) (t : ℝ) :
    deriv (wedmdRefBump p) (-t) = -deriv (wedmdRefBump p) t := by
  rw [deriv_wedmdRefBump hp (-t), deriv_wedmdRefBump hp t]
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · rw [ite_eq_left (neg_mem_Icc_neg_one_one_iff.mpr ht), ite_eq_left ht, neg_sq]; ring
  · rw [ite_eq_right (mt neg_mem_Icc_neg_one_one_iff.mp ht), ite_eq_right ht, neg_zero]

/-- For $1 < p$, the derivative of $\tilde{\psi}_p$ integrates to zero over $[-1, 1]$. -/
theorem integral_deriv_wedmdRefBump_eq_zero {p : ℝ} (hp : 1 < p) :
    ∫ τ in (-1 : ℝ)..1, deriv (wedmdRefBump p) τ = 0 := by
  have hc1 := contDiff_one_wedmdRefBump hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun τ _ ↦ (hasDerivAt_wedmdRefBump hp τ).differentiableAt)
    (hc1.continuous_deriv_one.intervalIntegrable (-1) 1),
    wedmdRefBump_one hp0, wedmdRefBump_neg_one hp0, sub_self]

/-- By even symmetry, for $0 \le p$, the integral of $\tilde{\psi}_p$ over $[-1, 1]$ equals twice
its integral over $[0, 1]$. -/
theorem integral_wedmdRefBump_eq_two_mul {p : ℝ} (hp : 0 ≤ p) :
    ∫ τ in (-1 : ℝ)..1, wedmdRefBump p τ = 2 * ∫ τ in (0 : ℝ)..1, wedmdRefBump p τ := by
  have hint_on : ContinuousOn (fun τ : ℝ ↦ (1 - τ ^ 2) ^ p) (Set.Icc 0 1) :=
    (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun _ _ ↦ Or.inr hp
  have hint : IntervalIntegrable (wedmdRefBump p) volume 0 1 := by
    refine (hint_on.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)).congr_ae ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
    exact (wedmdRefBump_of_mem_Icc ⟨by linarith [hτ.1], hτ.2⟩).symm
  have hsymm : ∫ τ in (-1 : ℝ)..0, wedmdRefBump p τ = ∫ τ in (0 : ℝ)..1, wedmdRefBump p τ := by
    calc
      ∫ τ in (-1 : ℝ)..0, wedmdRefBump p τ = ∫ τ in (-1 : ℝ)..0, wedmdRefBump p (-τ) := by
        simp_rw [wedmdRefBump_neg]
      _ = ∫ τ in (0 : ℝ)..1, wedmdRefBump p τ := by simp
  have hint_neg : IntervalIntegrable (wedmdRefBump p) volume (-1) 0 := by
    have hcomp := (IntervalIntegrable.iff_comp_neg (a := (1 : ℝ)) (b := 0)
      (f := wedmdRefBump p) (by simp)).mp hint.symm
    simpa only [wedmdRefBump_neg, neg_zero] using hcomp
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint, hsymm, two_mul]

/-- For $0 \le p$, the half-interval mass $\int_0^1 \tilde{\psi}_p(\tau)\,d\tau$ is strictly
positive. -/
theorem integral_wedmdRefBump_Icc_zero_one_pos {p : ℝ} (hp : 0 ≤ p) :
    0 < ∫ τ in (0 : ℝ)..1, wedmdRefBump p τ := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · have hcongr : EqOn (wedmdRefBump 0) (fun _ ↦ (1 : ℝ)) (Set.uIcc 0 1) := fun τ hτ ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
      rw [wedmdRefBump_of_mem_Icc ⟨by linarith [hτ.1], hτ.2⟩, Real.rpow_zero]
    rw [intervalIntegral.integral_congr hcongr]; norm_num
  · refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
      (continuous_wedmdRefBump hp_pos).continuousOn (fun τ _ ↦ wedmdRefBump_nonneg p τ)
      ⟨0, by norm_num, by rw [wedmdRefBump_zero]; norm_num⟩

/-- For $0 \le p$, the full-interval mass $\int_{-1}^1 \tilde{\psi}_p(\tau)\,d\tau$ is strictly
positive. -/
theorem integral_wedmdRefBump_pos {p : ℝ} (hp : 0 ≤ p) :
    0 < ∫ τ in (-1 : ℝ)..1, wedmdRefBump p τ := by
  rw [integral_wedmdRefBump_eq_two_mul hp]; linarith [integral_wedmdRefBump_Icc_zero_one_pos hp]

end RefBump

/-! ### 2. Translated and rescaled test function $\psi_{p,r,c}$ -/

section TestFunc

/-- Translated and rescaled polynomial bump test function
$\psi_{p,r,c}(t) = \tilde{\psi}_p(2(t - c)/r)$ centered at $c$ with support width $r$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdTestFunc (p r c : ℝ) (t : ℝ) : ℝ := wedmdRefBump p (2 * (t - c) / r)

theorem wedmdTestFunc_def (p r c t : ℝ) :
    wedmdTestFunc p r c t = wedmdRefBump p (2 * (t - c) / r) := by rfl

@[simp, grind =]
theorem wedmdTestFunc_apply (p r c t : ℝ) :
    wedmdTestFunc p r c t = wedmdRefBump p (2 * (t - c) / r) := by rfl

private lemma rescale_mem_Icc_iff {r c t : ℝ} (hr : 0 < r) :
    2 * (t - c) / r ∈ Set.Icc (-1 : ℝ) 1 ↔ t ∈ Set.Icc (c - r / 2) (c + r / 2) := by
  simp only [Set.mem_Icc, div_le_iff₀ hr, le_div_iff₀ hr]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma rescale_mem_Ioo_iff {r c t : ℝ} (hr : 0 < r) :
    2 * (t - c) / r ∈ Set.Ioo (-1 : ℝ) 1 ↔ t ∈ Set.Ioo (c - r / 2) (c + r / 2) := by
  simp only [Set.mem_Ioo, div_lt_iff₀ hr, lt_div_iff₀ hr]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For $0 \le p$ and $0 < r$, the test function $\psi_{p,r,c}$ is everywhere nonnegative. -/
theorem wedmdTestFunc_nonneg (p r : ℝ) (_hp : 0 ≤ p) (_hr : 0 < r) (c t : ℝ) :
    0 ≤ wedmdTestFunc p r c t := wedmdRefBump_nonneg p _

/-- For $0 \le p$ and $0 < r$, the test function satisfies $\psi_{p,r,c}(t) \le 1$ everywhere. -/
theorem wedmdTestFunc_le_one {p : ℝ} (hp : 0 ≤ p) (r : ℝ) (_hr : 0 < r) (c t : ℝ) :
    wedmdTestFunc p r c t ≤ 1 :=
  wedmdRefBump_le_one hp _

/-- For $0 < r$, at its center $t = c$, the test function evaluates to $1$. -/
theorem wedmdTestFunc_self (p r : ℝ) (_hr : 0 < r) (c : ℝ) : wedmdTestFunc p r c c = 1 := by simp

/-- For $0 < r$, the test function vanishes outside $[c - r/2, c + r/2]$. -/
theorem wedmdTestFunc_eq_zero_of_notMem_Icc {p r c t : ℝ} (hr : 0 < r)
    (ht : t ∉ Set.Icc (c - r / 2) (c + r / 2)) : wedmdTestFunc p r c t = 0 :=
  wedmdRefBump_of_notMem_Icc (mt (rescale_mem_Icc_iff hr).mp ht)

/-- For $0 < p$ and $0 < r$, the open support of $\psi_{p,r,c}$ is $(c - r/2, c + r/2)$. -/
theorem support_wedmdTestFunc {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (c : ℝ) :
    Function.support (wedmdTestFunc p r c) = Set.Ioo (c - r / 2) (c + r / 2) := by
  ext t; rw [Function.mem_support, wedmdTestFunc_apply, ← Function.mem_support,
    support_wedmdRefBump hp, rescale_mem_Ioo_iff hr]

/-- For $0 < p$ and $0 < r$, the topological support of $\psi_{p,r,c}$ is $[c - r/2, c + r/2]$. -/
theorem tsupport_wedmdTestFunc {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (c : ℝ) :
    tsupport (wedmdTestFunc p r c) = Set.Icc (c - r / 2) (c + r / 2) := by
  rw [tsupport, support_wedmdTestFunc hp hr c, closure_Ioo (by linarith : c - r / 2 ≠ c + r / 2)]

/-- For $0 < p$ and $0 < r$, the test function $\psi_{p,r,c}$ is continuous on $\mathbb{R}$. -/
theorem continuous_wedmdTestFunc {p : ℝ} (hp : 0 < p) (r : ℝ) (_hr : 0 < r) (c : ℝ) :
    Continuous (wedmdTestFunc p r c) :=
  (continuous_wedmdRefBump hp).comp
    ((continuous_const.mul (continuous_id.sub continuous_const)).div_const r)

/-- For $1 < p$ and $0 < r$, the test function $\psi_{p,r,c}$ belongs to $C^1(\mathbb{R})$. -/
theorem contDiff_one_wedmdTestFunc {p : ℝ} (hp : 1 < p) (r : ℝ) (_hr : 0 < r) (c : ℝ) :
    ContDiff ℝ 1 (wedmdTestFunc p r c) :=
  (contDiff_one_wedmdRefBump hp).comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const r)

/-- Chain-rule formula for the derivative of $\psi_{p,r,c}$ when $1 < p$ and $0 < r$. -/
theorem deriv_wedmdTestFunc {p : ℝ} (hp : 1 < p) (r : ℝ) (_hr : 0 < r) (c t : ℝ) :
    deriv (wedmdTestFunc p r c) t = (2 / r) * deriv (wedmdRefBump p) (2 * (t - c) / r) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (x - c) / r) (2 / r) t := by
    simpa using (((hasDerivAt_id t).sub_const c).const_mul 2).div_const r
  have hcomp := (hasDerivAt_wedmdRefBump hp (2 * (t - c) / r)).comp t hlin
  rw [show wedmdTestFunc p r c = (wedmdRefBump p) ∘ (fun x : ℝ ↦ 2 * (x - c) / r) from rfl,
    hcomp.deriv, (hasDerivAt_wedmdRefBump hp _).deriv, mul_comm]

private lemma wedmdTestFunc_eq_zero_of_le_sub_half {p r c t : ℝ} (hp : 0 < p) (hr : 0 < r)
    (ht : t ≤ c - r / 2) : wedmdTestFunc p r c t = 0 :=
  Function.notMem_support.mp fun hm ↦ ht.not_gt ((support_wedmdTestFunc hp hr c ▸ hm).1)

private lemma wedmdTestFunc_eq_zero_of_add_half_le {p r c t : ℝ} (hp : 0 < p) (hr : 0 < r)
    (ht : c + r / 2 ≤ t) : wedmdTestFunc p r c t = 0 :=
  Function.notMem_support.mp fun hm ↦ ht.not_gt ((support_wedmdTestFunc hp hr c ▸ hm).2)

private lemma deriv_wedmdRefBump_eq_zero_of_notMem_Ioo {p s : ℝ} (hp : 1 < p)
    (hs : s ∉ Set.Ioo (-1 : ℝ) 1) : deriv (wedmdRefBump p) s = 0 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [deriv_wedmdRefBump hp s]
  by_cases hIcc : s ∈ Set.Icc (-1 : ℝ) 1
  · rw [ite_eq_left hIcc]; rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hs
    rcases hs with h | h <;> [rw [le_antisymm h hIcc.1]; rw [le_antisymm hIcc.2 h]] <;>
      simp [Real.zero_rpow hp1.ne']
  · exact ite_eq_right hIcc

private lemma deriv_wedmdTestFunc_eq_zero_of_le_sub_half {p r c t : ℝ} (hp : 1 < p) (hr : 0 < r)
    (ht : t ≤ c - r / 2) : deriv (wedmdTestFunc p r c) t = 0 := by
  rw [deriv_wedmdTestFunc hp r hr c t, deriv_wedmdRefBump_eq_zero_of_notMem_Ioo hp
    (mt (rescale_mem_Ioo_iff hr).mp fun hm ↦ ht.not_gt hm.1), mul_zero]

private lemma deriv_wedmdTestFunc_eq_zero_of_add_half_le {p r c t : ℝ} (hp : 1 < p) (hr : 0 < r)
    (ht : c + r / 2 ≤ t) : deriv (wedmdTestFunc p r c) t = 0 := by
  rw [deriv_wedmdTestFunc hp r hr c t, deriv_wedmdRefBump_eq_zero_of_notMem_Ioo hp
    (mt (rescale_mem_Ioo_iff hr).mp fun hm ↦ ht.not_gt hm.2), mul_zero]

/-- When $0 < p$, $0 < r$, and $r / 2 \le c$, the test function vanishes at $t = 0$. -/
theorem wedmdTestFunc_zero_of_mem_Icc {p r c : ℝ} (hp : 0 < p) (hr : 0 < r) (hc : r / 2 ≤ c) :
    wedmdTestFunc p r c 0 = 0 :=
  wedmdTestFunc_eq_zero_of_le_sub_half hp hr (by linarith)

/-- When $0 < p$, $0 < r$, and $c \le t_f - r / 2$, the test function vanishes at $t = t_f$. -/
theorem wedmdTestFunc_tf_of_mem_Icc {p r c tf : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hc : c ≤ tf - r / 2) : wedmdTestFunc p r c tf = 0 :=
  wedmdTestFunc_eq_zero_of_add_half_le hp hr (by linarith)

/-- When $1 < p$, $0 < r$, and $r / 2 \le c$, the derivative $\dot{\psi}_{p,r,c}$ vanishes at
$t = 0$. -/
theorem deriv_wedmdTestFunc_zero_of_mem_Icc {p r c : ℝ} (hp : 1 < p) (hr : 0 < r)
    (hc : r / 2 ≤ c) : deriv (wedmdTestFunc p r c) 0 = 0 :=
  deriv_wedmdTestFunc_eq_zero_of_le_sub_half hp hr (by linarith)

/-- When $1 < p$, $0 < r$, and $c \le t_f - r / 2$, the derivative $\dot{\psi}_{p,r,c}$ vanishes at
$t = t_f$. -/
theorem deriv_wedmdTestFunc_tf_of_mem_Icc {p r c tf : ℝ} (hp : 1 < p) (hr : 0 < r)
    (hc : c ≤ tf - r / 2) : deriv (wedmdTestFunc p r c) tf = 0 :=
  deriv_wedmdTestFunc_eq_zero_of_add_half_le hp hr (by linarith)

end TestFunc

/-! ### 3. Affine $[-1, 1]$ change-of-variables formulas -/

section AffineRescaling

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma integral_eq_smul_integral_Icc_neg_one_one {a b : ℝ} (c r : ℝ) {g : ℝ → F}
    (ha : a ≤ c - r / 2) (hr : 0 ≤ r) (hb : c + r / 2 ≤ b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hleft : ∀ t ∈ Set.Icc a (c - r / 2), g t = 0)
    (hright : ∀ t ∈ Set.Icc (c + r / 2) b, g t = 0) :
    ∫ t in a..b, g t = (r / 2) • ∫ τ in (-1 : ℝ)..1, g (c + (r / 2) * τ) := by
  have hab : c - r / 2 ≤ c + r / 2 := by linarith
  have hint1 : IntervalIntegrable g volume a (c - r / 2) :=
    (hcont.mono (Set.Icc_subset_Icc_right (hab.trans hb))).intervalIntegrable_of_Icc ha
  have hint2 : IntervalIntegrable g volume (c - r / 2) (c + r / 2) :=
    (hcont.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hint3 : IntervalIntegrable g volume (c + r / 2) b :=
    (hcont.mono (Set.Icc_subset_Icc_left (ha.trans hab))).intervalIntegrable_of_Icc hb
  have hz1 : ∫ t in a..(c - r / 2), g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : F))
      fun t ht ↦ hleft t (Set.uIcc_of_le ha ▸ ht), intervalIntegral.integral_zero]
  have hz3 : ∫ t in (c + r / 2)..b, g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : F))
      fun t ht ↦ hright t (Set.uIcc_of_le hb ▸ ht), intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hz1, hz3, zero_add, add_zero]
  have hsub := intervalIntegral.smul_integral_comp_add_mul (a := (-1 : ℝ)) (b := 1)
    (f := g) (r / 2) c
  rw [show c + r / 2 * (-1 : ℝ) = c - r / 2 by ring,
    show c + r / 2 * (1 : ℝ) = c + r / 2 by ring] at hsub
  exact hsub.symm

/-- When $[c - r/2, c + r/2] \subseteq [0, t_f]$, integrating $\psi_{p,r,c}(t) \cdot h(t)$ over
$[0, t_f]$ reduces via $t = c + \frac{r}{2}\tau$ to $(r/2)$ times the $[-1, 1]$ integral against
$\tilde{\psi}_p(\tau)$. -/
theorem integral_wedmdTestFunc_smul_eq {p r c tf : ℝ} {h : ℝ → F}
    (hp : 0 < p) (hr : 0 < r) (hc_lo : r / 2 ≤ c) (hc_hi : c ≤ tf - r / 2)
    (hh : ContinuousOn h (Set.Icc 0 tf)) :
    ∫ t in (0 : ℝ)..tf, (wedmdTestFunc p r c t) • h t =
      (r / 2) • ∫ τ in (-1 : ℝ)..1, (wedmdRefBump p τ) • h (c + (r / 2) * τ) := by
  rw [integral_eq_smul_integral_Icc_neg_one_one c r (g := fun t ↦ (wedmdTestFunc p r c t) • h t)
    (by linarith) hr.le (by linarith)
    ((continuous_wedmdTestFunc hp r hr c).continuousOn.smul hh)
    (fun t ht ↦ by rw [wedmdTestFunc_eq_zero_of_le_sub_half hp hr ht.2, zero_smul])
    (fun t ht ↦ by rw [wedmdTestFunc_eq_zero_of_add_half_le hp hr ht.1, zero_smul])]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [wedmdTestFunc_apply, show 2 * (c + r / 2 * τ - c) / r = τ by field_simp; ring]

/-- When $1 < p$ and $[c - r/2, c + r/2] \subseteq [0, t_f]$, integrating
$\dot{\psi}_{p,r,c}(t) \cdot h(t)$ over $[0, t_f]$ reduces via $t = c + \frac{r}{2}\tau$ directly
to the $[-1, 1]$ integral against $\dot{\tilde{\psi}}_p(\tau)$ with the Jacobian factor $r/2$
canceling the chain-rule factor $2/r$. -/
theorem integral_deriv_wedmdTestFunc_smul_eq {p r c tf : ℝ} {h : ℝ → F}
    (hp : 1 < p) (hr : 0 < r) (hc_lo : r / 2 ≤ c) (hc_hi : c ≤ tf - r / 2)
    (hh : ContinuousOn h (Set.Icc 0 tf)) :
    ∫ t in (0 : ℝ)..tf, (deriv (wedmdTestFunc p r c) t) • h t =
      ∫ τ in (-1 : ℝ)..1, (deriv (wedmdRefBump p) τ) • h (c + (r / 2) * τ) := by
  rw [integral_eq_smul_integral_Icc_neg_one_one c r
    (g := fun t ↦ (deriv (wedmdTestFunc p r c) t) • h t)
    (by linarith) hr.le (by linarith)
    ((contDiff_one_wedmdTestFunc hp r hr c).continuous_deriv_one.continuousOn.smul hh)
    (fun t ht ↦ by rw [deriv_wedmdTestFunc_eq_zero_of_le_sub_half hp hr ht.2, zero_smul])
    (fun t ht ↦ by rw [deriv_wedmdTestFunc_eq_zero_of_add_half_le hp hr ht.1, zero_smul]),
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hτ : 2 * (c + r / 2 * τ - c) / r = τ := by field_simp; ring
  have hrc : (r / 2) * (2 / r) = 1 := by field_simp
  rw [deriv_wedmdTestFunc hp r hr, hτ, smul_smul, ← mul_assoc, hrc, one_mul]

/-- Exact $L^2$ norm-square integral of $\psi_{p,r,c}$ on $[0, t_f]$ when its support
$[c - r/2, c + r/2]$ is contained in $[0, t_f]$. -/
theorem integral_sq_wedmdTestFunc_eq {p r c tf : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hc_lo : r / 2 ≤ c) (hc_hi : c ≤ tf - r / 2) :
    ∫ t in (0 : ℝ)..tf, (wedmdTestFunc p r c t) ^ 2 =
      (r / 2) * ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * p) := by
  have key := integral_wedmdTestFunc_smul_eq (h := wedmdTestFunc p r c) hp hr hc_lo hc_hi
    (continuous_wedmdTestFunc hp r hr c).continuousOn
  simp only [smul_eq_mul, ← sq] at key; rw [key]; congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
  rw [wedmdTestFunc_apply, show 2 * (c + r / 2 * τ - c) / r = τ by field_simp; ring,
    wedmdRefBump_of_mem_Icc hτ,
    ← Real.rpow_add_of_nonneg (one_sub_sq_nonneg_of_mem_Icc hτ) hp.le hp.le, ← two_mul]

/-- For $0 \le p$, $0 < r$, $0 \le t_f$, and arbitrary center $c \in \mathbb{R}$, the $L^2$
norm-square integral of $\psi_{p,r,c}$ over $[0, t_f]$ is bounded above by its full-support mass
$\frac{r}{2} \int_{-1}^1 (1 - \tau^2)^{2p}\,d\tau$. -/
theorem integral_sq_wedmdTestFunc_le {p r tf : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (htf : 0 ≤ tf)
    (c : ℝ) :
    ∫ t in (0 : ℝ)..tf, (wedmdTestFunc p r c t) ^ 2 ≤
      (r / 2) * ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · let ind : ℝ → ℝ := (Set.Icc (c - r / 2) (c + r / 2)).indicator fun _ ↦ (1 : ℝ)
    have hsq_eq : (fun t ↦ (wedmdTestFunc 0 r c t) ^ 2) = ind := by
      ext t; dsimp only [ind]
      by_cases ht : t ∈ Set.Icc (c - r / 2) (c + r / 2)
      · rw [wedmdTestFunc_apply, wedmdRefBump_of_mem_Icc ((rescale_mem_Icc_iff hr).mpr ht),
          Real.rpow_zero, one_pow, Set.indicator_of_mem ht]
      · rw [wedmdTestFunc_eq_zero_of_notMem_Icc hr ht, zero_pow two_ne_zero,
          Set.indicator_of_notMem ht]
    have hint_ind : Integrable ind volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
    rw [hsq_eq, show (r / 2) * ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * (0 : ℝ)) = r by simp; ring,
      intervalIntegral.integral_of_le htf]
    exact (MeasureTheory.setIntegral_le_integral hint_ind
      (ae_of_all _ fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t)).trans_eq
        ((MeasureTheory.integral_indicator measurableSet_Icc).trans
          (by simp [Real.volume_real_Icc_of_le (by linarith : c - r / 2 ≤ c + r / 2)]))
  · let sqf : ℝ → ℝ := fun t ↦ (wedmdTestFunc p r c t) ^ 2
    have hcont_sqf : Continuous sqf := (continuous_wedmdTestFunc hp_pos r hr c).pow 2
    have hmono := intervalIntegral.integral_mono_interval (min_le_left 0 (c - r / 2)) htf
      (le_max_left tf (c + r / 2)) (ae_of_all _ fun _ ↦ sq_nonneg _)
      (hcont_sqf.intervalIntegrable (μ := volume) _ _)
    have hab_eq := integral_eq_smul_integral_Icc_neg_one_one
      (a := min 0 (c - r / 2)) (b := max tf (c + r / 2)) c r (g := sqf)
      (min_le_right 0 (c - r / 2)) hr.le (le_max_right tf (c + r / 2)) hcont_sqf.continuousOn
      (fun t ht ↦ sq_eq_zero_iff.mpr (wedmdTestFunc_eq_zero_of_le_sub_half hp_pos hr ht.2))
      (fun t ht ↦ sq_eq_zero_iff.mpr (wedmdTestFunc_eq_zero_of_add_half_le hp_pos hr ht.1))
    rw [smul_eq_mul] at hab_eq
    refine hmono.trans_eq (hab_eq.trans (congrArg ((r / 2) * ·) ?_))
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    dsimp only [sqf]
    rw [wedmdTestFunc_apply, show 2 * (c + r / 2 * τ - c) / r = τ by field_simp; ring,
      wedmdRefBump_of_mem_Icc hτ, sq,
      ← Real.rpow_add_of_nonneg (one_sub_sq_nonneg_of_mem_Icc hτ) hp_pos.le hp_pos.le, ← two_mul]

end AffineRescaling

/-! ### 4. Midpoint overlap spacing, covering grids, and $s \to 1^-$ divergence -/

section OverlapAndCovering

/-- Adjacent rescaled bumps $\psi_{p,r,c_1}$ and $\psi_{p,r,c_2}$ agree at their midpoint
$(c_1 + c_2)/2$ for $0 \le p$ and $0 < r$. -/
theorem wedmdTestFunc_midpoint_symm (p r : ℝ) (_hp : 0 ≤ p) (_hr : 0 < r) (c₁ c₂ : ℝ) :
    wedmdTestFunc p r c₁ ((c₁ + c₂) / 2) = wedmdTestFunc p r c₂ ((c₁ + c₂) / 2) := by
  rw [wedmdTestFunc_apply, wedmdTestFunc_apply, ← wedmdRefBump_neg p (2 * ((c₁ + c₂) / 2 - c₂) / r)]
  congr 1; ring

/-- Paper overlap spacing parameter $\frac{r}{2}\sqrt{1 - s^{1/p}}$, equal to the exact
center-to-midpoint half-spacing $t_* - c_k$ at overlap level $s$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdOverlapSpacing (r s p : ℝ) : ℝ := (r / 2) * Real.sqrt (1 - s ^ (1 / p))

theorem wedmdOverlapSpacing_def (r s p : ℝ) :
    wedmdOverlapSpacing r s p = (r / 2) * Real.sqrt (1 - s ^ (1 / p)) := by rfl

private lemma one_sub_rpow_inv_pos {s p : ℝ} (hp : 0 < p) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < 1 - s ^ (1 / p) := by
  linarith [Real.rpow_lt_one hs0.le hs1 (one_div_pos.mpr hp)]

private lemma one_sub_rpow_inv_lt_one {s : ℝ} (hs0 : 0 < s) (p : ℝ) : 1 - s ^ (1 / p) < 1 := by
  linarith [Real.rpow_pos_of_pos hs0 (1 / p)]

private lemma sqrt_lt_one_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : Real.sqrt x < 1 :=
  (Real.sqrt_lt_sqrt hx0 hx1).trans_eq Real.sqrt_one

/-- For $0 < r$, $0 < p$, and $s \in (0, 1)$, the overlap spacing parameter is strictly positive. -/
theorem wedmdOverlapSpacing_pos {r s p : ℝ} (hr : 0 < r) (hp : 0 < p) (hs0 : 0 < s)
    (hs1 : s < 1) : 0 < wedmdOverlapSpacing r s p :=
  mul_pos (half_pos hr) (Real.sqrt_pos.mpr (one_sub_rpow_inv_pos hp hs0 hs1))

/-- For $0 < r$, $0 < p$, and $s \in (0, 1)$, the overlap spacing parameter is strictly less than
$r / 2$. -/
theorem wedmdOverlapSpacing_lt_half {r s p : ℝ} (hr : 0 < r) (hp : 0 < p) (hs0 : 0 < s)
    (hs1 : s < 1) : wedmdOverlapSpacing r s p < r / 2 := by
  rw [wedmdOverlapSpacing_def]
  have hsqrt := sqrt_lt_one_of_lt_one (one_sub_rpow_inv_pos hp hs0 hs1).le
    (one_sub_rpow_inv_lt_one hs0 p)
  nlinarith [half_pos hr]

/-- Exact midpoint overlap characterization: for $0 < r$, $0 < p$, $0 < s < 1$, and $c_1 \le c_2$,
the midpoint equality $\psi_{p,r,c_1}(t_*) = \psi_{p,r,c_2}(t_*) = s$ at $t_* = (c_1 + c_2)/2$
holds if and only if $c_2 - c_1 = 2\,\mathrm{wedmdOverlapSpacing}(r, s, p) =
r\sqrt{1 - s^{1/p}}$. -/
theorem sub_eq_two_mul_wedmdOverlapSpacing_iff {r s p c₁ c₂ : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hs0 : 0 < s) (hs1 : s < 1) (hc : c₁ ≤ c₂) :
    c₂ - c₁ = 2 * wedmdOverlapSpacing r s p ↔
      wedmdTestFunc p r c₁ ((c₁ + c₂) / 2) = s ∧ wedmdTestFunc p r c₂ ((c₁ + c₂) / 2) = s := by
  have hsymm := wedmdTestFunc_midpoint_symm p r hp.le hr c₁ c₂
  have harg : 2 * ((c₁ + c₂) / 2 - c₁) / r = (c₂ - c₁) / r := by field_simp; ring
  have h1sub_pos : 0 < 1 - s ^ (1 / p) := one_sub_rpow_inv_pos hp hs0 hs1
  have h1sub_lt1 : 1 - s ^ (1 / p) < 1 := one_sub_rpow_inv_lt_one hs0 p
  refine ⟨fun hdiff ↦ ?_, fun ⟨hval, _⟩ ↦ ?_⟩
  · have hval : wedmdTestFunc p r c₁ ((c₁ + c₂) / 2) = s := by
      rw [wedmdTestFunc_apply, harg, hdiff, wedmdOverlapSpacing_def,
        show 2 * (r / 2 * Real.sqrt (1 - s ^ (1 / p))) / r = Real.sqrt (1 - s ^ (1 / p)) by
          field_simp]
      have hmem : Real.sqrt (1 - s ^ (1 / p)) ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by linarith [Real.sqrt_nonneg (1 - s ^ (1 / p))],
          (sqrt_lt_one_of_lt_one h1sub_pos.le h1sub_lt1).le⟩
      rw [wedmdRefBump_of_mem_Icc hmem, Real.sq_sqrt h1sub_pos.le, sub_sub_cancel,
        ← Real.rpow_mul hs0.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    exact ⟨hval, hsymm.symm.trans hval⟩
  · rw [wedmdTestFunc_apply, harg] at hval
    have hmem : (c₂ - c₁) / r ∈ Set.Icc (-1 : ℝ) 1 := by
      by_contra hnot; exact hs0.ne (wedmdRefBump_of_notMem_Icc hnot ▸ hval)
    rw [wedmdRefBump_of_mem_Icc hmem] at hval
    have hinv := congrArg (fun x : ℝ ↦ x ^ (1 / p)) hval
    rw [← Real.rpow_mul (one_sub_sq_nonneg_of_mem_Icc hmem), mul_one_div_cancel hp.ne',
      Real.rpow_one] at hinv
    have hsqrt := congrArg Real.sqrt (show ((c₂ - c₁) / r) ^ 2 = 1 - s ^ (1 / p) by linarith)
    rw [Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hc) hr.le)] at hsqrt
    rw [wedmdOverlapSpacing_def]
    linarith [(div_eq_iff hr.ne').mp hsqrt]

/-- Center-to-midpoint half-spacing characterization: $(c_1 + c_2)/2 - c_1 =
\mathrm{wedmdOverlapSpacing}(r, s, p)$ holds if and only if both adjacent test functions equal $s$
at their midpoint $(c_1 + c_2)/2$. -/
theorem midpoint_sub_eq_wedmdOverlapSpacing_iff {r s p c₁ c₂ : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hs0 : 0 < s) (hs1 : s < 1) (hc : c₁ ≤ c₂) :
    (c₁ + c₂) / 2 - c₁ = wedmdOverlapSpacing r s p ↔
      wedmdTestFunc p r c₁ ((c₁ + c₂) / 2) = s ∧ wedmdTestFunc p r c₂ ((c₁ + c₂) / 2) = s :=
  (show (c₁ + c₂) / 2 - c₁ = wedmdOverlapSpacing r s p ↔ c₂ - c₁ = 2 * wedmdOverlapSpacing r s p
    from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩).trans
      (sub_eq_two_mul_wedmdOverlapSpacing_iff hr hp hs0 hs1 hc)

/-- When $c_2 - c_1 = \mathrm{wedmdOverlapSpacing}(r, s, p) = \frac{r}{2}\sqrt{1 - s^{1/p}}$, the
common midpoint value of $\psi_{p,r,c_1}$ and $\psi_{p,r,c_2}$ equals $((3 + s^{1/p})/4)^p$. -/
theorem wedmdTestFunc_midpoint_of_sub_eq_wedmdOverlapSpacing {r s p c₁ c₂ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hs0 : 0 < s) (hs1 : s < 1)
    (hdiff : c₂ - c₁ = wedmdOverlapSpacing r s p) :
    wedmdTestFunc p r c₁ ((c₁ + c₂) / 2) = ((3 + s ^ (1 / p)) / 4) ^ p := by
  have h1sub_pos : 0 < 1 - s ^ (1 / p) := one_sub_rpow_inv_pos hp hs0 hs1
  have hsqrt_lt : Real.sqrt (1 - s ^ (1 / p)) < 1 :=
    sqrt_lt_one_of_lt_one h1sub_pos.le (one_sub_rpow_inv_lt_one hs0 p)
  rw [wedmdTestFunc_apply, show 2 * ((c₁ + c₂) / 2 - c₁) / r = (c₂ - c₁) / r by field_simp; ring,
    hdiff, wedmdOverlapSpacing_def,
    show r / 2 * Real.sqrt (1 - s ^ (1 / p)) / r = Real.sqrt (1 - s ^ (1 / p)) / 2 by field_simp]
  rw [wedmdRefBump_of_mem_Icc ⟨by linarith [Real.sqrt_nonneg (1 - s ^ (1 / p))], by linarith⟩,
    div_pow, Real.sq_sqrt h1sub_pos.le]
  congr 1; ring

/-- When $c_2 - c_1 = \mathrm{wedmdOverlapSpacing}(r, s, p)$, the common midpoint value strictly
exceeds the target overlap level $s$ for every $0 < r$, $0 < p$, and $0 < s < 1$. -/
theorem lt_wedmdTestFunc_midpoint_of_sub_eq_wedmdOverlapSpacing {r s p c₁ c₂ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hs0 : 0 < s) (hs1 : s < 1)
    (hdiff : c₂ - c₁ = wedmdOverlapSpacing r s p) :
    s < wedmdTestFunc p r c₁ ((c₁ + c₂) / 2) := by
  rw [wedmdTestFunc_midpoint_of_sub_eq_wedmdOverlapSpacing hr hp hs0 hs1 hdiff]
  have hs_rpow_lt : s ^ (1 / p) < 1 := Real.rpow_lt_one hs0.le hs1 (one_div_pos.mpr hp)
  have hs_rpow_pos : 0 < s ^ (1 / p) := Real.rpow_pos_of_pos hs0 _
  calc
    s = (s ^ (1 / p)) ^ p := by
      rw [← Real.rpow_mul hs0.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    _ < ((3 + s ^ (1 / p)) / 4) ^ p := Real.rpow_lt_rpow hs_rpow_pos.le (by linarith) hp

/-- Concrete counterexample on admissible $C^1$ bump parameters ($p = 2 > 1$, $r = 2 > 0$,
$s = 9/16 \in (0, 1)$, $c_1 = 1 < c_2 = 3/2$) demonstrating that center spacing
$c_2 - c_1 = \frac{r}{2}\sqrt{1 - s^{1/p}}$ yields midpoint value $225/256 \ne s$. -/
theorem wedmdOverlapSpacing_midpoint_ne_counterexample :
    let p : ℝ := 2; let r : ℝ := 2; let s : ℝ := 9 / 16; let c₁ : ℝ := 1; let c₂ : ℝ := 3 / 2
    1 < p ∧ 0 < r ∧ 0 < s ∧ s < 1 ∧ c₁ ≤ c₂ ∧ c₂ - c₁ = wedmdOverlapSpacing r s p ∧
      wedmdTestFunc p r c₁ ((c₁ + c₂) / 2) = 225 / 256 ∧
      wedmdTestFunc p r c₁ ((c₁ + c₂) / 2) ≠ s := by
  dsimp only
  have h916 : ((9 : ℝ) / 16) ^ ((1 : ℝ) / 2) = 3 / 4 := by
    rw [← Real.sqrt_eq_rpow, show (9 : ℝ) / 16 = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsp : wedmdOverlapSpacing 2 (9 / 16) 2 = 1 / 2 := by
    rw [wedmdOverlapSpacing_def, h916, show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hval : wedmdTestFunc 2 2 1 ((1 + 3 / 2) / 2) = 225 / 256 := by
    rw [wedmdTestFunc_apply, show 2 * ((1 + (3 : ℝ) / 2) / 2 - 1) / 2 = 1 / 4 by norm_num,
      wedmdRefBump_of_mem_Icc (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc (-1 : ℝ) 1),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by linarith, hval,
    by rw [hval]; norm_num⟩

/-- Paper covering index count $K = \left\lceil \frac{2(t_f - r)}{r\sqrt{1 - s^{1/p}}} \right\rceil$
giving $K + 1$ test functions indexed by $0, \dots, K$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdTestCount (tf r s p : ℝ) : ℕ :=
  ⌈2 * (tf - r) / (r * Real.sqrt (1 - s ^ (1 / p)))⌉₊

theorem wedmdTestCount_def (tf r s p : ℝ) :
    wedmdTestCount tf r s p = ⌈2 * (tf - r) / (r * Real.sqrt (1 - s ^ (1 / p)))⌉₊ := by rfl

private lemma div_wedmdOverlapSpacing_eq (tf r s p : ℝ) :
    (tf - r) / wedmdOverlapSpacing r s p =
      2 * (tf - r) / (r * Real.sqrt (1 - s ^ (1 / p))) := by
  rw [wedmdOverlapSpacing_def]; ring_nf

private lemma mem_biUnion_Icc_of_step_lt {tf r step : ℝ} {K : ℕ}
    (hstep_pos : 0 < step) (hstep_lt_r : step < r) (hK_ge : tf - r ≤ (K : ℝ) * step)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    t ∈ ⋃ k ∈ Finset.range (K + 1),
      Set.Icc ((r / 2 + (k : ℝ) * step) - r / 2) ((r / 2 + (k : ℝ) * step) + r / 2) := by
  rw [Set.mem_iUnion₂]
  let k : ℕ := min K ⌊t / step⌋₊
  refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left K ⌊t / step⌋₊)), ?_, ?_⟩
  · have hk_le : (k : ℝ) ≤ t / step :=
      (Nat.cast_le.mpr (min_le_right K ⌊t / step⌋₊)).trans
        (Nat.floor_le (div_nonneg ht.1 hstep_pos.le))
    linarith [(le_div_iff₀ hstep_pos).mp hk_le]
  · by_cases hcase : ⌊t / step⌋₊ ≤ K
    · have hk_eq : k = ⌊t / step⌋₊ := min_eq_right hcase
      have hlt : t / step < (k : ℝ) + 1 := by rw [hk_eq]; exact Nat.lt_floor_add_one (t / step)
      linarith [(div_lt_iff₀ hstep_pos).mp hlt]
    · rw [show k = K from min_eq_left (le_of_not_ge hcase)]; linarith [ht.2]

/-- With centers $c_k = r/2 + k\,\mathrm{wedmdOverlapSpacing}(r, s, p)$ for
$k = 0, \dots, K$ where $K = \mathrm{wedmdTestCount}(t_f, r, s, p)$, we have $c_0 = r/2$,
$t_f - r/2 \le c_K$, and the closed support intervals $[c_k - r/2, c_k + r/2]$ cover $[0, t_f]$. -/
theorem Icc_subset_biUnion_wedmdTestCount {tf r s p : ℝ} (hr : 0 < r)
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 < p) :
    let c := fun k : ℕ ↦ r / 2 + (k : ℝ) * wedmdOverlapSpacing r s p
    c 0 = r / 2 ∧
      tf - r / 2 ≤ c (wedmdTestCount tf r s p) ∧
      Set.Icc 0 tf ⊆
        ⋃ k ∈ Finset.range (wedmdTestCount tf r s p + 1), Set.Icc (c k - r / 2) (c k + r / 2) := by
  intro c
  set Δ := wedmdOverlapSpacing r s p
  set K := wedmdTestCount tf r s p
  have hΔ_pos : 0 < Δ := wedmdOverlapSpacing_pos hr hp hs0 hs1
  have hΔ_lt_r : Δ < r := by linarith [wedmdOverlapSpacing_lt_half hr hp hs0 hs1]
  have hK_ge : tf - r ≤ (K : ℝ) * Δ := by
    have hceil : (tf - r) / Δ ≤ (K : ℝ) := div_wedmdOverlapSpacing_eq tf r s p ▸ Nat.le_ceil _
    exact (div_le_iff₀ hΔ_pos).mp hceil
  exact ⟨by simp [c], by dsimp [c]; linarith,
    fun _ ht ↦ mem_biUnion_Icc_of_step_lt hΔ_pos hΔ_lt_r hK_ge ht⟩

/-- Uniformly spaced centers $c_k = r/2 + k(t_f - r)/K$ on $[0, t_f]$ with $1 \le K$ and
$\mathrm{wedmdTestCount}(t_f, r, s, p) \le K$ satisfy the exact endpoint conditions $c_0 = r/2$ and
$c_K = t_f - r/2$, keep every support $[c_k - r/2, c_k + r/2]$ inside $[0, t_f]$, partition
$[0, t_f]$ as their union, and satisfy $\psi_{p,r,c_k}((c_k + c_{k+1})/2) \ge s$ on every adjacent
pair. -/
theorem uniformCenters_cover_and_overlap {tf r s p : ℝ} {K : ℕ}
    (hr : 0 < r) (htf : r ≤ tf) (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 < p)
    (hK1 : 1 ≤ K) (hK : wedmdTestCount tf r s p ≤ K) :
    let cUnif := fun k : ℕ ↦ r / 2 + (k : ℝ) * (tf - r) / (K : ℝ)
    cUnif 0 = r / 2 ∧
      cUnif K = tf - r / 2 ∧
      (∀ k ≤ K, Set.Icc (cUnif k - r / 2) (cUnif k + r / 2) ⊆ Set.Icc 0 tf) ∧
      Set.Icc 0 tf =
        (⋃ k ∈ Finset.range (K + 1), Set.Icc (cUnif k - r / 2) (cUnif k + r / 2)) ∧
      (∀ k < K, s ≤ wedmdTestFunc p r (cUnif k) ((cUnif k + cUnif (k + 1)) / 2)) := by
  intro cUnif
  have hK_pos : (0 : ℝ) < (K : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hK1))
  set Δ := wedmdOverlapSpacing r s p
  set δ := (tf - r) / (K : ℝ)
  have hδ_nonneg : 0 ≤ δ := div_nonneg (sub_nonneg.mpr htf) hK_pos.le
  have hΔ_pos : 0 < Δ := wedmdOverlapSpacing_pos hr hp hs0 hs1
  have hΔ_lt_half : Δ < r / 2 := wedmdOverlapSpacing_lt_half hr hp hs0 hs1
  have hδ_le_Δ : δ ≤ Δ := by
    have hceil : (tf - r) / Δ ≤ (K : ℝ) := by
      rw [div_wedmdOverlapSpacing_eq]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hK)
    exact (div_le_iff₀ hK_pos).mpr (by linarith [(div_le_iff₀ hΔ_pos).mp hceil])
  have hKδ : (K : ℝ) * δ = tf - r := mul_div_cancel₀ _ hK_pos.ne'
  have hcUnif_eq : ∀ k : ℕ, cUnif k = r / 2 + (k : ℝ) * δ := fun k ↦ by dsimp [cUnif, δ]; ring
  have hc0 : cUnif 0 = r / 2 := by simp [cUnif]
  have hsub_each : ∀ k ≤ K, Set.Icc (cUnif k - r / 2) (cUnif k + r / 2) ⊆ Set.Icc 0 tf := by
    intro k hk t ht
    have hk_le : (k : ℝ) * δ ≤ (K : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hδ_nonneg
    have hpos_kδ : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_nonneg
    rw [hcUnif_eq, Set.mem_Icc] at ht; exact ⟨by linarith, by linarith⟩
  refine ⟨hc0, by rw [hcUnif_eq, hKδ]; ring, hsub_each, Set.Subset.antisymm ?_ ?_, ?_⟩
  · intro t ht
    rcases eq_or_lt_of_le hδ_nonneg with hδ0 | hδ_pos
    · rw [Set.mem_iUnion₂]
      refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos K), ?_⟩
      have htf_eq : tf = r := by linarith [(div_eq_zero_iff.mp hδ0.symm).resolve_right hK_pos.ne']
      rw [hc0, Set.mem_Icc]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simpa only [hcUnif_eq] using mem_biUnion_Icc_of_step_lt hδ_pos (by linarith) hKδ.symm.le ht
  · intro t ht; rw [Set.mem_iUnion₂] at ht; rcases ht with ⟨k, hk, htk⟩
    exact hsub_each k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) htk
  · intro k _
    rw [wedmdTestFunc_apply, show 2 * ((cUnif k + cUnif (k + 1)) / 2 - cUnif k) / r = δ / r by
      rw [hcUnif_eq, hcUnif_eq]; push_cast; field_simp; ring]
    have hδr_nn : 0 ≤ δ / r := div_nonneg hδ_nonneg hr.le
    have h1sub_pos : 0 < 1 - s ^ (1 / p) := one_sub_rpow_inv_pos hp hs0 hs1
    have hδr_le_sqrt : δ / r ≤ Real.sqrt (1 - s ^ (1 / p)) := by
      have h1 : δ / r ≤ Δ / r := div_le_div_of_nonneg_right hδ_le_Δ hr.le
      have h2 : Δ / r = Real.sqrt (1 - s ^ (1 / p)) / 2 := by
        dsimp [Δ]; rw [wedmdOverlapSpacing_def]; field_simp
      linarith [Real.sqrt_nonneg (1 - s ^ (1 / p))]
    have hsqrt_lt1 : Real.sqrt (1 - s ^ (1 / p)) < 1 :=
      sqrt_lt_one_of_lt_one h1sub_pos.le (one_sub_rpow_inv_lt_one hs0 p)
    rw [wedmdRefBump_of_mem_Icc ⟨by linarith, by linarith⟩]
    have hsq_le : (δ / r) ^ 2 ≤ 1 - s ^ (1 / p) :=
      (sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - s ^ (1 / p))]) hδr_le_sqrt).trans_eq
        (Real.sq_sqrt h1sub_pos.le)
    rw [← show (s ^ (1 / p)) ^ p = s by
      rw [← Real.rpow_mul hs0.le, one_div_mul_cancel hp.ne', Real.rpow_one]]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hs0.le _) (by linarith) hp.le

/-- For fixed $0 < r < t_f$ and $0 < p$, the covering count $\mathrm{wedmdTestCount}(t_f, r, s, p)$
diverges to $+\infty$ as $s \to 1^-$. -/
theorem tendsto_wedmdTestCount_nhdsWithin_one {tf r p : ℝ} (hr : 0 < r) (htf : r < tf)
    (hp : 0 < p) :
    Filter.Tendsto (fun s ↦ wedmdTestCount tf r s p) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  let denom : ℝ → ℝ := fun s ↦ r * Real.sqrt (1 - s ^ (1 / p))
  have hcont_denom : ContinuousAt denom 1 :=
    continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub (continuousAt_id.rpow_const (Or.inl one_ne_zero))))
  have hdenom_tendsto : Tendsto denom (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(show denom 1 = 0 by simp [denom]) ▸ hcont_denom.tendsto.mono_left nhdsWithin_le_nhds,
      ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact Set.mem_Ioi.mpr (mul_pos hr (Real.sqrt_pos.mpr (one_sub_rpow_inv_pos hp hs.1 hs.2)))
  have hquot_atTop : Tendsto (fun s ↦ 2 * (tf - r) / denom s) (𝓝[<] 1) atTop :=
    ((tendsto_inv_nhdsGT_zero.comp hdenom_tendsto).const_mul_atTop (by linarith)).congr
      fun _ ↦ (div_eq_mul_inv _ _).symm
  have hceil_atTop : Tendsto (Nat.ceil : ℝ → ℕ) atTop atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr
      ⟨(N : ℝ), fun x hx ↦ Nat.cast_le.mp (hx.trans (Nat.le_ceil x))⟩
  exact hceil_atTop.comp hquot_atTop

/-- If $0 < \delta t < r$, $0 \le c - r/2$, and $c + r/2 \le N_T\,\delta t$, then the open support
interval $(c - r/2, c + r/2)$ contains at least one uniform grid node $t_j = j\,\delta t$ with
$1 \le j < N_T$. -/
theorem exists_grid_point_mem_Ioo_of_dt_lt {r dt c : ℝ} {NT : ℕ}
    (hdt : 0 < dt) (hdt_lt : dt < r) (hc_lo : 0 ≤ c - r / 2)
    (hc_hi : c + r / 2 ≤ (NT : ℝ) * dt) :
    ∃ j : ℕ, 1 ≤ j ∧ j < NT ∧ (j : ℝ) * dt ∈ Set.Ioo (c - r / 2) (c + r / 2) := by
  let j : ℕ := ⌊(c - r / 2) / dt⌋₊ + 1
  have hq_nonneg : 0 ≤ (c - r / 2) / dt := div_nonneg hc_lo hdt.le
  have hj_gt : c - r / 2 < (j : ℝ) * dt := by
    have hlt := Nat.lt_floor_add_one ((c - r / 2) / dt)
    have hlt' : (c - r / 2) / dt < (j : ℝ) := by exact_mod_cast hlt
    exact (div_lt_iff₀ hdt).mp hlt'
  have hj_le : (j : ℝ) * dt ≤ (c - r / 2) + dt := by
    have hle : (⌊(c - r / 2) / dt⌋₊ : ℝ) ≤ (c - r / 2) / dt := Nat.floor_le hq_nonneg
    have hle' : (j : ℝ) ≤ (c - r / 2) / dt + 1 := by
      change ((⌊(c - r / 2) / dt⌋₊ + 1 : ℕ) : ℝ) ≤ _
      push_cast
      linarith
    calc
      (j : ℝ) * dt ≤ ((c - r / 2) / dt + 1) * dt := mul_le_mul_of_nonneg_right hle' hdt.le
      _ = (c - r / 2) + dt := by field_simp [hdt.ne']
  have hj_lt_hi : (j : ℝ) * dt < c + r / 2 := by linarith
  have hj_lt_NT : j < NT := by
    have hj_real : (j : ℝ) < (NT : ℝ) := by
      nlinarith [hj_lt_hi, hc_hi]
    exact_mod_cast hj_real
  exact ⟨j, Nat.succ_le_of_lt (Nat.succ_pos _), hj_lt_NT, ⟨hj_gt, hj_lt_hi⟩⟩

/-- Every support interval $[c_k - r/2, c_k + r/2]$ in the uniform grid of
`uniformCenters_cover_and_overlap` with $t_f = N_T\,\delta t$ and $0 < \delta t < r$ contains an
interior discrete time node $t_j = j\,\delta t$ ($1 \le j < N_T$). -/
theorem uniformCenters_exists_interior_grid_point {dt r s p : ℝ} {K NT : ℕ}
    (hr : 0 < r) (hdt : 0 < dt) (hdt_lt : dt < r) (hr_le : r ≤ (NT : ℝ) * dt)
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 < p)
    (hK1 : 1 ≤ K) (hK : wedmdTestCount ((NT : ℝ) * dt) r s p ≤ K) :
    let cUnif := fun k : ℕ ↦ r / 2 + (k : ℝ) * ((NT : ℝ) * dt - r) / (K : ℝ)
    ∀ k ≤ K, ∃ j : ℕ, 1 ≤ j ∧ j < NT ∧
      (j : ℝ) * dt ∈ Set.Ioo (cUnif k - r / 2) (cUnif k + r / 2) := by
  intro cUnif k hk
  have hsub := (uniformCenters_cover_and_overlap hr hr_le hs0 hs1 hp hK1 hK).2.2.1 k hk
  have hlo : 0 ≤ cUnif k - r / 2 := (hsub (Set.left_mem_Icc.mpr (by linarith))).1
  have hhi : cUnif k + r / 2 ≤ (NT : ℝ) * dt := (hsub (Set.right_mem_Icc.mpr (by linarith))).2
  exact exists_grid_point_mem_Ioo_of_dt_lt hdt hdt_lt hlo hhi

end OverlapAndCovering

/-! ### 5. Edge-step exponent selection (Section 2.5 and Algorithm 1) -/

section EdgeStepExponent

/-- Discrete half-support grid step count $m_s = \lfloor r / (2\,\delta t) \rfloor$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdHalfSupportSteps (r dt : ℝ) : ℕ := ⌊r / (2 * dt)⌋₊

theorem wedmdHalfSupportSteps_def (r dt : ℝ) :
    wedmdHalfSupportSteps r dt = ⌊r / (2 * dt)⌋₊ := by rfl

/-- Logarithmic edge-step exponent formula
$p = \log(\tau_l) / \log((2 m_s - 1) / m_s^2)$ setting the reference bump value one discrete step
inward from the support boundary equal to $\tau_l$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdEdgeExponent (m_s : ℕ) (τ_l : ℝ) : ℝ :=
  Real.log τ_l / Real.log ((2 * (m_s : ℝ) - 1) / (m_s : ℝ) ^ 2)

theorem wedmdEdgeExponent_def (m_s : ℕ) (τ_l : ℝ) :
    wedmdEdgeExponent m_s τ_l = Real.log τ_l / Real.log ((2 * (m_s : ℝ) - 1) / (m_s : ℝ) ^ 2) := by
  rfl

private lemma edge_base_eq (m_s : ℕ) (hm : 2 ≤ m_s) :
    1 - (1 - 1 / (m_s : ℝ)) ^ 2 = (2 * (m_s : ℝ) - 1) / (m_s : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m_s : ℝ) := by exact_mod_cast (Nat.zero_lt_two.trans_le hm)
  field_simp [hm_pos.ne']; ring

private lemma edge_base_mem_Ioo {m_s : ℕ} (hm : 2 ≤ m_s) :
    (2 * (m_s : ℝ) - 1) / (m_s : ℝ) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm_ge : (2 : ℝ) ≤ (m_s : ℝ) := by exact_mod_cast hm
  have hsq_pos : (0 : ℝ) < (m_s : ℝ) ^ 2 := by positivity
  rw [Set.mem_Ioo, lt_div_iff₀ hsq_pos, div_lt_iff₀ hsq_pos]
  exact ⟨by linarith, by nlinarith [sq_pos_of_pos (by linarith : 0 < (m_s : ℝ) - 1)]⟩

/-- For $2 \le m_s$ and $0 < \tau_l$, the edge-step equation
$(1 - (1 - 1/m_s)^2)^p = \tau_l$ is satisfied if and only if
$p = \mathrm{wedmdEdgeExponent}(m_s, \tau_l)$. -/
theorem rpow_edge_step_eq_iff_wedmdEdgeExponent {m_s : ℕ} {τ_l : ℝ} (hm : 2 ≤ m_s)
    (hτ0 : 0 < τ_l) (p : ℝ) :
    (1 - (1 - 1 / (m_s : ℝ)) ^ 2) ^ p = τ_l ↔ p = wedmdEdgeExponent m_s τ_l := by
  set b := (2 * (m_s : ℝ) - 1) / (m_s : ℝ) ^ 2
  have hb : b ∈ Set.Ioo (0 : ℝ) 1 := edge_base_mem_Ioo hm
  have hlog_b_neg : Real.log b < 0 := Real.log_neg hb.1 hb.2
  rw [edge_base_eq m_s hm, wedmdEdgeExponent_def]
  change b ^ p = τ_l ↔ p = Real.log τ_l / Real.log b
  rw [Real.rpow_def_of_pos hb.1]
  refine ⟨fun h ↦ ?_, fun hp_eq ↦ by rw [hp_eq, mul_div_cancel₀ _ hlog_b_neg.ne, Real.exp_log hτ0]⟩
  have hlog := congrArg Real.log h; rw [Real.log_exp] at hlog
  exact (eq_div_iff hlog_b_neg.ne).mpr (by linarith)

/-- For $2 \le m_s$ and $0 < \tau_l < 1$, the selected exponent
$\mathrm{wedmdEdgeExponent}(m_s, \tau_l)$ is strictly positive. -/
theorem wedmdEdgeExponent_pos {m_s : ℕ} {τ_l : ℝ} (hm : 2 ≤ m_s) (hτ0 : 0 < τ_l)
    (hτ1 : τ_l < 1) : 0 < wedmdEdgeExponent m_s τ_l :=
  div_pos_of_neg_of_neg (Real.log_neg hτ0 hτ1)
    (Real.log_neg (edge_base_mem_Ioo hm).1 (edge_base_mem_Ioo hm).2)

/-- For $2 \le m_s$ and $0 < \tau_l$, the $C^1$-smoothness condition
$1 < \mathrm{wedmdEdgeExponent}(m_s, \tau_l)$ holds if and only if
$\tau_l < (2 m_s - 1) / m_s^2$. -/
theorem one_lt_wedmdEdgeExponent_iff {m_s : ℕ} {τ_l : ℝ} (hm : 2 ≤ m_s) (hτ0 : 0 < τ_l) :
    1 < wedmdEdgeExponent m_s τ_l ↔ τ_l < (2 * (m_s : ℝ) - 1) / (m_s : ℝ) ^ 2 := by
  have hb := edge_base_mem_Ioo hm
  rw [wedmdEdgeExponent_def, lt_div_iff_of_neg (Real.log_neg hb.1 hb.2), one_mul,
    Real.log_lt_log_iff hτ0 hb.1]

/-- For $2 \le m_s$ and $0 < \tau_l$, evaluating the reference bump with exponent
$\mathrm{wedmdEdgeExponent}(m_s, \tau_l)$ at the first interior grid node $1 - 1/m_s$ recovers
$\tau_l$ exactly. -/
theorem wedmdRefBump_edge_step {m_s : ℕ} {τ_l : ℝ} (hm : 2 ≤ m_s) (hτ0 : 0 < τ_l) :
    wedmdRefBump (wedmdEdgeExponent m_s τ_l) (1 - 1 / (m_s : ℝ)) = τ_l := by
  have hm_ge : (2 : ℝ) ≤ (m_s : ℝ) := by exact_mod_cast hm
  have hinv_pos : (0 : ℝ) < 1 / (m_s : ℝ) := by positivity
  have hinv_le : 1 / (m_s : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm_ge
  rw [wedmdRefBump_of_mem_Icc ⟨by linarith, by linarith⟩]
  exact (rpow_edge_step_eq_iff_wedmdEdgeExponent hm hτ0 _).mpr rfl

end EdgeStepExponent

end Papers.arxiv_2607_25950
