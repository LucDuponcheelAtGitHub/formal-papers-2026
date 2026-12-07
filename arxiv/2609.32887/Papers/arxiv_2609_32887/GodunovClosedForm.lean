module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Fekete, Ferenc Izsák, Vendel P.
   Kupás, "Neural Network-Assisted Refinement of Traditional Schemes for One-Dimensional Scalar
   Conservation Laws", arXiv:2609.32887v1, https://arxiv.org/abs/2609.32887v1, DOI:
   https://doi.org/10.1007/s10444-026-10357-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.GodunovFlux
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Closed-Form Godunov Numerical Fluxes for Convex and Concave Flux Functions

Develops compact attainment, orientation-negation duality, two-point monotonicity, Lipschitz
regularity, and closed-form Godunov numerical flux formulas
(`NumericalAnalysis.FiniteVolume.godunovFlux`) for convex fluxes with a global minimizer, even
convex fluxes, and concave fluxes with a global maximizer, specialized to inviscid Burgers and
Lighthill–Whitham–Richards (LWR) fluxes, together with a smooth double-well non-convex sharpness
witness.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2609_32887`:

- **Branch, attainment, duality, monotonicity, and Lipschitz bridges**:
  `godunovFlux_of_ge`, `godunovFlux_of_lt`, `godunovFlux_of_le`, `godunovFlux_const`,
  `isGreatest_godunovFlux_of_ge`, `isLeast_godunovFlux_of_le`, `godunovFlux_neg_swap`,
  `godunovFlux_add_const`, `godunovFlux_mono_left`, `godunovFlux_anti_right`,
  `abs_godunovFlux_sub_left_le`, `abs_godunovFlux_sub_right_le`,
  `lipschitzWith_godunovFlux_left`, `lipschitzWith_godunovFlux_right`,
  `godunovFlux_of_monotoneOn`, `godunovFlux_of_monotone`, `godunovFlux_of_antitoneOn`,
  `godunovFlux_of_antitone`.
- **Algebraic convex and concave closed-form theorems**:
  `antitoneOn_Iic_of_convexOn_isMinOn`, `monotoneOn_Ici_of_convexOn_isMinOn`,
  `le_max_of_convexOn_mem_Icc`, `godunovFlux_eq_max_of_convexOn_isMinOn`,
  `isMinOn_zero_of_convexOn_even`, `godunovFlux_eq_max_of_convexOn_even`,
  `godunovFlux_eq_min_of_concaveOn_isMaxOn`.
- **Canonical physical fluxes and convexity-sharpness witness**:
  `godunovFlux_burgers`, `godunovFlux_lwr`, `godunovFlux_doubleWell_counterexample`.

## Source correspondence

- Source file: `main.tex`, Section 1.1.1 (`\eqref{G_scheme}`,
  lines 156–183) and Section 2.2.1 (`\label{basic_prop_strict}`, `\label{basic_prop}`,
  lines 397–523).
-/

@[expose] public section

namespace Papers.arxiv_2609_32887

open NumericalAnalysis.FiniteVolume
open scoped Pointwise

/-! ### 1. Branch, Attainment, Duality, Monotonicity, and Lipschitz APIs -/

section BasicAndRegularity

/-- Supremum branch of `godunovFlux`: when $u_R \le u_L$, `godunovFlux f uL uR` equals
`sSup (f '' Set.Icc uR uL)`. -/
theorem godunovFlux_of_ge {uL uR : ℝ} (h : uR ≤ uL) (f : ℝ → ℝ) :
    godunovFlux f uL uR = sSup (f '' Set.Icc uR uL) :=
  NumericalAnalysis.FiniteVolume.godunovFlux_of_ge f h

/-- Strict infimum branch of `godunovFlux`: when $u_L < u_R$, `godunovFlux f uL uR` equals
`sInf (f '' Set.Icc uL uR)`. -/
theorem godunovFlux_of_lt {uL uR : ℝ} (h : uL < uR) (f : ℝ → ℝ) :
    godunovFlux f uL uR = sInf (f '' Set.Icc uL uR) :=
  NumericalAnalysis.FiniteVolume.godunovFlux_of_le f h.le

/-- Non-strict infimum branch of `godunovFlux`: whenever $u_L \le u_R$, `godunovFlux f uL uR`
equals `sInf (f '' Set.Icc uL uR)` unconditionally. -/
theorem godunovFlux_of_le {uL uR : ℝ} (h : uL ≤ uR) (f : ℝ → ℝ) :
    godunovFlux f uL uR = sInf (f '' Set.Icc uL uR) :=
  NumericalAnalysis.FiniteVolume.godunovFlux_of_le f h

/-- Constant-flux evaluation: `godunovFlux` of a constant function $u \mapsto c$ equals $c$ for
all $u_L, u_R \in \mathbb{R}$. -/
@[simp]
theorem godunovFlux_const (c uL uR : ℝ) : godunovFlux (fun _ ↦ c) uL uR = c := by
  rcases le_or_gt uR uL with h | h
  · rw [godunovFlux_of_ge h, (Set.nonempty_Icc.mpr h).image_const, csSup_singleton]
  · rw [godunovFlux_of_lt h, (Set.nonempty_Icc.mpr h.le).image_const, csInf_singleton]

/-- Compact maximum attainment of `godunovFlux` when $u_R \le u_L$ and $f$ is continuous on
$[u_R, u_L]$. -/
theorem isGreatest_godunovFlux_of_ge {f : ℝ → ℝ} {uL uR : ℝ} (h : uR ≤ uL)
    (hf : ContinuousOn f (Set.Icc uR uL)) :
    IsGreatest (f '' Set.Icc uR uL) (godunovFlux f uL uR) := by
  rw [godunovFlux_of_ge h]
  exact (isCompact_Icc.image_of_continuousOn hf).isGreatest_sSup
    ((Set.nonempty_Icc.mpr h).image f)

/-- Compact minimum attainment of `godunovFlux` when $u_L \le u_R$ and $f$ is continuous on
$[u_L, u_R]$. -/
theorem isLeast_godunovFlux_of_le {f : ℝ → ℝ} {uL uR : ℝ} (h : uL ≤ uR)
    (hf : ContinuousOn f (Set.Icc uL uR)) :
    IsLeast (f '' Set.Icc uL uR) (godunovFlux f uL uR) := by
  rw [godunovFlux_of_le h]
  exact (isCompact_Icc.image_of_continuousOn hf).isLeast_sInf
    ((Set.nonempty_Icc.mpr h).image f)

private lemma image_neg_comp (f : ℝ → ℝ) (s : Set ℝ) :
    (fun u ↦ -f u) '' s = -(f '' s) := by
  ext y
  simp only [Set.mem_image, Set.mem_neg, neg_eq_iff_eq_neg]

/-- Orientation-negation duality of `godunovFlux`: negating the physical flux and swapping the
left and right states negates the numerical flux unconditionally,
$F_{\mathrm{God}}(-f; u_R, u_L) = -F_{\mathrm{God}}(f; u_L, u_R)$. -/
theorem godunovFlux_neg_swap (f : ℝ → ℝ) (uL uR : ℝ) :
    godunovFlux (fun u ↦ -f u) uR uL = -godunovFlux f uL uR := by
  rcases lt_trichotomy uL uR with hlt | rfl | hgt
  · rw [godunovFlux_of_ge hlt.le, godunovFlux_of_lt hlt, image_neg_comp, Real.sSup_neg]
  · rw [godunovFlux_self, godunovFlux_self]
  · rw [godunovFlux_of_lt hgt, godunovFlux_of_ge hgt.le, image_neg_comp, Real.sInf_neg]

/-- Additive constant shift invariance of `godunovFlux` when $f$ is continuous on `Set.uIcc uL uR`:
$F_{\mathrm{God}}(f + c; u_L, u_R) = F_{\mathrm{God}}(f; u_L, u_R) + c$. -/
theorem godunovFlux_add_const {f : ℝ → ℝ} {uL uR : ℝ}
    (hf : ContinuousOn f (Set.uIcc uL uR)) (c : ℝ) :
    godunovFlux (fun u ↦ f u + c) uL uR = godunovFlux f uL uR + c :=
  NumericalAnalysis.FiniteVolume.godunovFlux_add_const c hf

/-- Monotonicity of `godunovFlux` in the left state $u_L$ for any continuous flux
$f \colon \mathbb{R} \to \mathbb{R}$. -/
theorem godunovFlux_mono_left {f : ℝ → ℝ} (hf : Continuous f) (uR : ℝ) :
    Monotone (fun uL ↦ godunovFlux f uL uR) := fun _ _ h ↦
  NumericalAnalysis.FiniteVolume.godunovFlux_mono_left h hf.continuousOn

/-- Antitonicity of `godunovFlux` in the right state $u_R$ for any continuous flux
$f \colon \mathbb{R} \to \mathbb{R}$. -/
theorem godunovFlux_anti_right {f : ℝ → ℝ} (hf : Continuous f) (uL : ℝ) :
    Antitone (fun uR ↦ godunovFlux f uL uR) := fun _ _ h ↦
  NumericalAnalysis.FiniteVolume.godunovFlux_anti_right h hf.continuousOn

/-- Left-state Lipschitz bound for `godunovFlux`: if $f$ is $K$-Lipschitz, then
$|F_{\mathrm{God}}(f; u_{L,1}, u_R) - F_{\mathrm{God}}(f; u_{L,2}, u_R)| \le
K |u_{L,1} - u_{L,2}|$. -/
theorem abs_godunovFlux_sub_left_le {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (uL₁ uL₂ uR : ℝ) :
    |godunovFlux f uL₁ uR - godunovFlux f uL₂ uR| ≤ (K : ℝ) * |uL₁ - uL₂| :=
  NumericalAnalysis.FiniteVolume.abs_godunovFlux_sub_left_le hf.lipschitzOnWith
    ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
    ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
    ⟨min_le_right _ _, le_max_right _ _⟩

/-- Right-state Lipschitz bound for `godunovFlux`: if $f$ is $K$-Lipschitz, then
$|F_{\mathrm{God}}(f; u_L, u_{R,1}) - F_{\mathrm{God}}(f; u_L, u_{R,2})| \le
K |u_{R,1} - u_{R,2}|$. -/
theorem abs_godunovFlux_sub_right_le {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (uL uR₁ uR₂ : ℝ) :
    |godunovFlux f uL uR₁ - godunovFlux f uL uR₂| ≤ (K : ℝ) * |uR₁ - uR₂| :=
  NumericalAnalysis.FiniteVolume.abs_godunovFlux_sub_right_le hf.lipschitzOnWith
    ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

/-- `godunovFlux f · uR` is `LipschitzWith K` whenever $f$ is `LipschitzWith K`. -/
theorem lipschitzWith_godunovFlux_left {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (uR : ℝ) : LipschitzWith K (fun uL ↦ godunovFlux f uL uR) :=
  LipschitzWith.of_dist_le_mul fun uL₁ uL₂ ↦ by
    simpa only [Real.dist_eq] using abs_godunovFlux_sub_left_le hf uL₁ uL₂ uR

/-- `godunovFlux f uL ·` is `LipschitzWith K` whenever $f$ is `LipschitzWith K`. -/
theorem lipschitzWith_godunovFlux_right {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (uL : ℝ) : LipschitzWith K (fun uR ↦ godunovFlux f uL uR) :=
  LipschitzWith.of_dist_le_mul fun uR₁ uR₂ ↦ by
    simpa only [Real.dist_eq] using abs_godunovFlux_sub_right_le hf uL uR₁ uR₂

/-- Interval-localized right-going upwind reduction: if $f$ is nondecreasing on `Set.uIcc uL uR`,
then $F_{\mathrm{God}}(f; u_L, u_R) = f(u_L)$. -/
theorem godunovFlux_of_monotoneOn {f : ℝ → ℝ} {uL uR : ℝ}
    (hf : MonotoneOn f (Set.uIcc uL uR)) : godunovFlux f uL uR = f uL :=
  NumericalAnalysis.FiniteVolume.godunovFlux_of_monotoneOn hf

/-- Global right-going upwind reduction: if $f \colon \mathbb{R} \to \mathbb{R}$ is nondecreasing,
then $F_{\mathrm{God}}(f; u_L, u_R) = f(u_L)$ for all $u_L, u_R \in \mathbb{R}$. -/
theorem godunovFlux_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (uL uR : ℝ) :
    godunovFlux f uL uR = f uL :=
  godunovFlux_of_monotoneOn (hf.monotoneOn _)

/-- Interval-localized left-going upwind reduction: if $f$ is nonincreasing on `Set.uIcc uL uR`,
then $F_{\mathrm{God}}(f; u_L, u_R) = f(u_R)$. -/
theorem godunovFlux_of_antitoneOn {f : ℝ → ℝ} {uL uR : ℝ}
    (hf : AntitoneOn f (Set.uIcc uL uR)) : godunovFlux f uL uR = f uR :=
  NumericalAnalysis.FiniteVolume.godunovFlux_of_antitoneOn hf

/-- Global left-going upwind reduction: if $f \colon \mathbb{R} \to \mathbb{R}$ is nonincreasing,
then $F_{\mathrm{God}}(f; u_L, u_R) = f(u_R)$ for all $u_L, u_R \in \mathbb{R}$. -/
theorem godunovFlux_of_antitone {f : ℝ → ℝ} (hf : Antitone f) (uL uR : ℝ) :
    godunovFlux f uL uR = f uR :=
  godunovFlux_of_antitoneOn (hf.antitoneOn _)

end BasicAndRegularity

/-! ### 2. Algebraic Closed-Form Theorems for Convex and Concave Fluxes -/

section ConvexConcave

/-- A convex function $f \colon \mathbb{R} \to \mathbb{R}$ attaining a global minimum at $u_{\min}$
is nonincreasing on $(-\infty, u_{\min}]$. -/
theorem antitoneOn_Iic_of_convexOn_isMinOn {f : ℝ → ℝ} {uMin : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ uMin) :
    AntitoneOn f (Set.Iic uMin) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hylt
  · exact hmin (Set.mem_univ x)
  · exact hconv.le_left_of_right_le'' (Set.mem_univ x) (Set.mem_univ uMin) hxy hylt
      (hmin (Set.mem_univ y))

/-- A convex function $f \colon \mathbb{R} \to \mathbb{R}$ attaining a global minimum at $u_{\min}$
is nondecreasing on $[u_{\min}, \infty)$. -/
theorem monotoneOn_Ici_of_convexOn_isMinOn {f : ℝ → ℝ} {uMin : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ uMin) :
    MonotoneOn f (Set.Ici uMin) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxlt
  · exact hmin (Set.mem_univ y)
  · exact hconv.le_right_of_left_le'' (Set.mem_univ uMin) (Set.mem_univ y) hxlt hxy
      (hmin (Set.mem_univ x))

/-- On any closed interval $[a, b]$, a convex function $f \colon \mathbb{R} \to \mathbb{R}$ is
bounded above by $\max(f(a), f(b))$. -/
theorem le_max_of_convexOn_mem_Icc {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    {a b u : ℝ} (hu : u ∈ Set.Icc a b) : f u ≤ max (f a) (f b) := by
  have hseg : u ∈ segment ℝ a b := Icc_subset_segment hu
  exact hconv.le_on_segment (Set.mem_univ a) (Set.mem_univ b) hseg

/-- **Closed-Form Godunov Flux for Convex Fluxes with a Global Minimizer**: if
$f \colon \mathbb{R} \to \mathbb{R}$ is convex on $\mathbb{R}$ and attains a global minimum at
$u_{\min} \in \mathbb{R}$, then for all $u_L, u_R \in \mathbb{R}$,
$F_{\mathrm{God}}(f; u_L, u_R) = \max(f(\max(u_L, u_{\min})), f(\min(u_R, u_{\min})))$. -/
theorem godunovFlux_eq_max_of_convexOn_isMinOn {f : ℝ → ℝ} {uMin : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ uMin) (uL uR : ℝ) :
    godunovFlux f uL uR = max (f (max uL uMin)) (f (min uR uMin)) := by
  have hanti := antitoneOn_Iic_of_convexOn_isMinOn hconv hmin
  have hmono := monotoneOn_Ici_of_convexOn_isMinOn hconv hmin
  rcases le_or_gt uR uL with hRL | hLR
  · have hsup : godunovFlux f uL uR = max (f uR) (f uL) := by
      rw [godunovFlux_of_ge hRL]
      refine IsGreatest.csSup_eq ⟨?_, ?_⟩
      · rcases le_total (f uR) (f uL) with hle | hle
        · rw [max_eq_right hle]
          exact Set.mem_image_of_mem f ⟨hRL, le_rfl⟩
        · rw [max_eq_left hle]
          exact Set.mem_image_of_mem f ⟨le_rfl, hRL⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact le_max_of_convexOn_mem_Icc hconv hu
    rw [hsup]
    rcases le_total uMin uR with h1 | h1
    · have h2 : uMin ≤ uL := h1.trans hRL
      have hfRL : f uR ≤ f uL := hmono h1 h2 hRL
      have hfMinL : f uMin ≤ f uL := hmin (Set.mem_univ uL)
      rw [max_eq_left h2, min_eq_right h1, max_eq_right hfRL, max_eq_left hfMinL]
    · rcases le_total uMin uL with h2 | h2
      · rw [max_eq_left h2, min_eq_left h1, max_comm]
      · have hfLR : f uL ≤ f uR := hanti h1 h2 hRL
        have hfMinR : f uMin ≤ f uR := hmin (Set.mem_univ uR)
        rw [max_eq_right h2, min_eq_left h1, max_eq_left hfLR, max_eq_right hfMinR]
  · rw [godunovFlux_of_lt hLR]
    rcases le_total uMin uL with h1 | h1
    · have h2 : uMin ≤ uR := h1.trans hLR.le
      have hleast : IsLeast (f '' Set.Icc uL uR) (f uL) := by
        refine ⟨Set.mem_image_of_mem f ⟨le_rfl, hLR.le⟩, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        exact hmono h1 (h1.trans hu.1) hu.1
      rw [hleast.csInf_eq, max_eq_left h1, min_eq_right h2,
        max_eq_left (hmin (Set.mem_univ uL))]
    · rcases le_total uR uMin with h2 | h2
      · have hleast : IsLeast (f '' Set.Icc uL uR) (f uR) := by
          refine ⟨Set.mem_image_of_mem f ⟨hLR.le, le_rfl⟩, ?_⟩
          rintro _ ⟨u, hu, rfl⟩
          exact hanti (hu.2.trans h2) h2 hu.2
        rw [hleast.csInf_eq, max_eq_right h1, min_eq_left h2,
          max_eq_right (hmin (Set.mem_univ uR))]
      · have hleast : IsLeast (f '' Set.Icc uL uR) (f uMin) := by
          refine ⟨Set.mem_image_of_mem f ⟨h1, h2⟩, ?_⟩
          rintro _ ⟨u, -, rfl⟩
          exact hmin (Set.mem_univ u)
        rw [hleast.csInf_eq, max_eq_right h1, min_eq_right h2, max_self]

/-- Every even convex function $f \colon \mathbb{R} \to \mathbb{R}$ attains its global minimum on
$\mathbb{R}$ at $0$. -/
theorem isMinOn_zero_of_convexOn_even {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (heven : Function.Even f) : IsMinOn f Set.univ 0 := by
  intro u _
  change f 0 ≤ f u
  have hmid := @hconv.2 u (Set.mem_univ u) (-u) (Set.mem_univ (-u))
    (1 / 2) (1 / 2) (by positivity) (by positivity) (by norm_num)
  have harg : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u) = 0 := by
    simp only [smul_eq_mul]
    ring
  have hval : (1 / 2 : ℝ) • f u + (1 / 2 : ℝ) • f (-u) = f u := by
    rw [heven u]
    simp only [smul_eq_mul]
    ring
  rw [harg, hval] at hmid
  exact hmid

/-- **Closed-Form Godunov Flux for Convex Even Fluxes**: if $f \colon \mathbb{R} \to \mathbb{R}$ is
convex and even, then $F_{\mathrm{God}}(f; u_L, u_R) = \max(f(\max(u_L, 0)), f(\max(-u_R, 0)))$. -/
theorem godunovFlux_eq_max_of_convexOn_even {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (heven : Function.Even f) (uL uR : ℝ) :
    godunovFlux f uL uR = max (f (max uL 0)) (f (max (-uR) 0)) := by
  rw [godunovFlux_eq_max_of_convexOn_isMinOn hconv (isMinOn_zero_of_convexOn_even hconv heven)]
  have hsym : min uR 0 = -max (-uR) 0 := by
    rcases le_total uR 0 with h | h
    · rw [min_eq_left h, max_eq_left (neg_nonneg.mpr h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_nonpos.mpr h), neg_zero]
  rw [hsym, heven (max (-uR) 0)]

/-- **Closed-Form Godunov Flux for Concave Fluxes with a Global Maximizer**: if
$f \colon \mathbb{R} \to \mathbb{R}$ is concave on $\mathbb{R}$ and attains a global maximum at
$u_{\max} \in \mathbb{R}$, then for all $u_L, u_R \in \mathbb{R}$,
$F_{\mathrm{God}}(f; u_L, u_R) = \min(f(\min(u_L, u_{\max})), f(\max(u_R, u_{\max})))$. -/
theorem godunovFlux_eq_min_of_concaveOn_isMaxOn {f : ℝ → ℝ} {uMax : ℝ}
    (hconc : ConcaveOn ℝ Set.univ f) (hmax : IsMaxOn f Set.univ uMax) (uL uR : ℝ) :
    godunovFlux f uL uR = min (f (min uL uMax)) (f (max uR uMax)) := by
  have hconv_neg : ConvexOn ℝ Set.univ (fun u ↦ -f u) := neg_convexOn_iff.mpr hconc
  have hmin_neg : IsMinOn (fun u ↦ -f u) Set.univ uMax := fun u hu ↦ neg_le_neg (hmax hu)
  have h := godunovFlux_eq_max_of_convexOn_isMinOn hconv_neg hmin_neg uR uL
  rw [godunovFlux_neg_swap] at h
  have hneg : godunovFlux f uL uR = -max (-f (max uR uMax)) (-f (min uL uMax)) :=
    neg_eq_iff_eq_neg.mp h
  rw [hneg]
  rcases le_total (f (min uL uMax)) (f (max uR uMax)) with hle | hle
  · rw [max_eq_right (neg_le_neg hle), neg_neg, min_eq_left hle]
  · rw [max_eq_left (neg_le_neg hle), neg_neg, min_eq_right hle]

end ConvexConcave

/-! ### 3. Burgers, Lighthill–Whitham–Richards, and Double-Well Sharpness Witnesses -/

section Witnesses

/-- Exact closed-form Godunov flux for the inviscid Burgers equation $f(u) = u^2 / 2$:
$F_{\mathrm{God}}(u \mapsto u^2 / 2; u_L, u_R) = \max(\max(u_L, 0)^2 / 2, \max(-u_R, 0)^2 / 2)$. -/
theorem godunovFlux_burgers (uL uR : ℝ) :
    godunovFlux (fun u ↦ u ^ 2 / 2) uL uR =
      max (max uL 0 ^ 2 / 2) (max (-uR) 0 ^ 2 / 2) := by
  have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    have hdiff :
        a * (x ^ 2 / 2) + (1 - a) * (y ^ 2 / 2) - (a * x + (1 - a) * y) ^ 2 / 2 =
          a * (1 - a) * (x - y) ^ 2 / 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)),
      div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))) (by norm_num : (0 : ℝ) ≤ 2)]
  have heven : Function.Even (fun u : ℝ ↦ u ^ 2 / 2) := fun u ↦ by ring
  exact godunovFlux_eq_max_of_convexOn_even hconv heven uL uR

/-- Exact closed-form Godunov flux for the Lighthill–Whitham–Richards traffic-flow flux
$f(u) = u - u^2$ with global capacity maximizer $u_{\max} = 1 / 2$. -/
theorem godunovFlux_lwr (uL uR : ℝ) :
    godunovFlux (fun u ↦ u - u ^ 2) uL uR =
      min (min uL (1 / 2) - min uL (1 / 2) ^ 2) (max uR (1 / 2) - max uR (1 / 2) ^ 2) := by
  have hconc : ConcaveOn ℝ Set.univ (fun u : ℝ ↦ u - u ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    have hdiff :
        ((a * x + (1 - a) * y) - (a * x + (1 - a) * y) ^ 2) -
            (a * (x - x ^ 2) + (1 - a) * (y - y ^ 2)) =
          a * (1 - a) * (x - y) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hmax : IsMaxOn (fun u : ℝ ↦ u - u ^ 2) Set.univ (1 / 2) := by
    intro u _
    change u - u ^ 2 ≤ 1 / 2 - (1 / 2) ^ 2
    nlinarith [sq_nonneg (u - 1 / 2)]
  exact godunovFlux_eq_min_of_concaveOn_isMaxOn hconc hmax uL uR

/-- **Non-Convex Double-Well Sharpness Counterexample**: for the smooth double-well flux
$f(u) = (u^2 - 1)^2$, $u_{\min} = 1$ is a global minimizer on $\mathbb{R}$, yet at
$(u_L, u_R) = (1, -1)$ the exact Godunov flux is $1$ whereas the convex closed-form expression
evaluates to $0$, proving that convexity cannot be omitted in
`godunovFlux_eq_max_of_convexOn_isMinOn`. -/
theorem godunovFlux_doubleWell_counterexample :
    let f := fun u : ℝ ↦ (u ^ 2 - 1) ^ 2
    IsMinOn f Set.univ 1 ∧
      godunovFlux f 1 (-1) = 1 ∧
      max (f (max 1 1)) (f (min (-1) 1)) = 0 ∧
      godunovFlux f 1 (-1) ≠ max (f (max 1 1)) (f (min (-1) 1)) := by
  intro f
  have hmin : IsMinOn f Set.univ 1 := by
    intro u _
    change (1 ^ 2 - 1 : ℝ) ^ 2 ≤ (u ^ 2 - 1) ^ 2
    nlinarith [sq_nonneg (u ^ 2 - 1)]
  have hgod : godunovFlux f 1 (-1) = 1 := by
    rw [godunovFlux_of_ge (by norm_num : (-1 : ℝ) ≤ 1)]
    refine IsGreatest.csSup_eq ⟨⟨0, ⟨by norm_num, by norm_num⟩, by norm_num [f]⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    change (u ^ 2 - 1) ^ 2 ≤ 1
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    nlinarith [sq_nonneg u, hu_sq]
  have hformula : max (f (max 1 1)) (f (min (-1) 1)) = 0 := by
    norm_num [f]
  exact ⟨hmin, hgod, hformula, by rw [hgod, hformula]; norm_num⟩

end Witnesses

end Papers.arxiv_2609_32887
