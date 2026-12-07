module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, "Backstepping
   Control of First-Order Hyperbolic Equations in Arbitrary Dimensions with Non-Trapping
   Characteristics", arXiv:2605.25217 (v3), https://arxiv.org/abs/2605.25217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalLipschitzFlow
public import PaperLib.Geometry.SmoothBoundary.C1Domains

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Non-Trapping Characteristic Geometry and Coordinate Change

This module formalizes the geometric domain assumptions, boundary decomposition, characteristic
flow, entry/exit/transit times, non-trapping foliation structure, characteristic coordinate
equivalence, and coefficient continuity along characteristics from Sections 2.1, 2.2, and 3.1
of Belhadjoudja (`arXiv:2605.25217v3`).

## Main declarations

* `Papers.arxiv_2605_25217.inflowBoundary`, `Papers.arxiv_2605_25217.outflowBoundary`,
  `Papers.arxiv_2605_25217.tangentialBoundary`: partition of $\partial\Omega$ according to
  the sign of $\nu(x) \cdot a(x)$ (`frontier_eq_union_boundaries`, `isClosed_tangentialBoundary`).
* `Papers.arxiv_2605_25217.charFlow`, `Papers.arxiv_2605_25217.entryTime`,
  `Papers.arxiv_2605_25217.exitTime`, `Papers.arxiv_2605_25217.transitTime`,
  `Papers.arxiv_2605_25217.timeToExit`, `Papers.arxiv_2605_25217.recirculationPoint`,
  `Papers.arxiv_2605_25217.downstreamCurve`, `Papers.arxiv_2605_25217.upstreamCurve`:
  global characteristic flow $\phi(s; x)$ and geometric exit/entry quantities.
* `Papers.arxiv_2605_25217.NonTrappingDomain`, `Papers.arxiv_2605_25217.maxTransitTime`:
  bounded open connected $C^1$ domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$) with globally
  Lipschitz vector field $a$ and uniformly bounded transit times $T_{\max} < \infty$.
* `Papers.arxiv_2605_25217.transformedDomain`, `Papers.arxiv_2605_25217.charCoordEquiv`:
  characteristic straightening bijection $\Psi : \bar{\Omega} \setminus \Gamma^o \simeq
  \hat{\Omega}$ mapping $x \mapsto (\sigma(x), \rho(x))$ with inverse $(\sigma, \rho) \mapsto
  \phi(\sigma; \rho)$.
* `Papers.arxiv_2605_25217.ContinuityAlongCharacteristics`,
  `Papers.arxiv_2605_25217.continuityAlongCharacteristics_of_continuousOn`: continuity of
  $\lambda, g, f$ along characteristic leaves.

## Source correspondence

* `Paper_1.tex` (`arXiv:2605.25217v3`):
  - Section 2.1, Assumptions 1, 2, and 3, and Equations
    Eqs. (3), (4), and (5): `inflowBoundary`, `outflowBoundary`,
    `tangentialBoundary`, `charFlow`, `entryTime`, `exitTime`, `transitTime`, `NonTrappingDomain`,
    `maxTransitTime`.
  - Section 2.2, Assumption 4 and Remark (lines 336–349):
    `ContinuityAlongCharacteristics`, `continuityAlongCharacteristics_of_continuousOn`.
  - Section 3.1 (lines 392–435) and Section 4 (`C(z)`, line 828): `timeToExit`,
    `recirculationPoint`, `downstreamCurve`, `upstreamCurve`, `transformedDomain`,
    `charCoordEquiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal Real

namespace Papers.arxiv_2605_25217

/-! ### Boundary Decomposition -/

section Boundary

variable {n : ℕ}

/-- The **inflow boundary** $\Gamma^+ = \{x \in \partial\Omega : \nu(x) \cdot a(x) > 0\}$,
where the transport velocity field $-a(x)$ points into $\Omega$. -/
@[nolint defsWithUnderscore]
def inflowBoundary (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ frontier Ω | 0 < inner ℝ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) (a x)}

/-- Definitional unfolding of `inflowBoundary`. -/
theorem inflowBoundary_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    inflowBoundary Ω a =
      {x ∈ frontier Ω | 0 < inner ℝ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) (a x)} := by
  rw [inflowBoundary]

/-- Membership characterization for `inflowBoundary`. -/
@[simp, grind =]
theorem mem_inflowBoundary_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ inflowBoundary Ω a ↔
      x ∈ frontier Ω ∧ 0 < inner ℝ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) (a x) := by
  rw [inflowBoundary_def]; rfl

/-- The **outflow boundary** $\Gamma^- = \{x \in \partial\Omega : \nu(x) \cdot a(x) < 0\}$,
where the transport velocity field $-a(x)$ points out of $\Omega$. -/
@[nolint defsWithUnderscore]
def outflowBoundary (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ frontier Ω | inner ℝ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) (a x) < 0}

/-- Definitional unfolding of `outflowBoundary`. -/
theorem outflowBoundary_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    outflowBoundary Ω a =
      {x ∈ frontier Ω | inner ℝ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) (a x) < 0} := by
  rw [outflowBoundary]

/-- Membership characterization for `outflowBoundary`. -/
@[simp, grind =]
theorem mem_outflowBoundary_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ outflowBoundary Ω a ↔
      x ∈ frontier Ω ∧ inner ℝ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) (a x) < 0 := by
  rw [outflowBoundary_def]; rfl

/-- The **tangential boundary** $\Gamma^o = \{x \in \partial\Omega : \nu(x) \cdot a(x) = 0\}$,
where the vector field $a(x)$ is tangent to $\partial\Omega$. -/
@[nolint defsWithUnderscore]
def tangentialBoundary (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ frontier Ω | inner ℝ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) (a x) = 0}

/-- Definitional unfolding of `tangentialBoundary`. -/
theorem tangentialBoundary_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    tangentialBoundary Ω a =
      {x ∈ frontier Ω | inner ℝ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) (a x) = 0} := by
  rw [tangentialBoundary]

/-- Membership characterization for `tangentialBoundary`. -/
@[simp, grind =]
theorem mem_tangentialBoundary_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ tangentialBoundary Ω a ↔
      x ∈ frontier Ω ∧ inner ℝ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) (a x) = 0 := by
  rw [tangentialBoundary_def]; rfl

/-- The inflow boundary is a subset of `frontier Ω`. -/
theorem inflowBoundary_subset_frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    inflowBoundary Ω a ⊆ frontier Ω :=
  fun _ hx ↦ (mem_inflowBoundary_iff.mp hx).1

/-- The outflow boundary is a subset of `frontier Ω`. -/
theorem outflowBoundary_subset_frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    outflowBoundary Ω a ⊆ frontier Ω :=
  fun _ hx ↦ (mem_outflowBoundary_iff.mp hx).1

/-- The tangential boundary is a subset of `frontier Ω`. -/
theorem tangentialBoundary_subset_frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    tangentialBoundary Ω a ⊆ frontier Ω :=
  fun _ hx ↦ (mem_tangentialBoundary_iff.mp hx).1

/-- The inflow and outflow boundaries are disjoint. -/
theorem inflowBoundary_disjoint_outflowBoundary (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Disjoint (inflowBoundary Ω a) (outflowBoundary Ω a) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  linarith [(mem_inflowBoundary_iff.mp hx₁).2, (mem_outflowBoundary_iff.mp hx₂).2]

/-- The inflow and tangential boundaries are disjoint. -/
theorem inflowBoundary_disjoint_tangentialBoundary (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Disjoint (inflowBoundary Ω a) (tangentialBoundary Ω a) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  linarith [(mem_inflowBoundary_iff.mp hx₁).2, (mem_tangentialBoundary_iff.mp hx₂).2]

/-- The outflow and tangential boundaries are disjoint. -/
theorem outflowBoundary_disjoint_tangentialBoundary (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Disjoint (outflowBoundary Ω a) (tangentialBoundary Ω a) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  linarith [(mem_outflowBoundary_iff.mp hx₁).2, (mem_tangentialBoundary_iff.mp hx₂).2]

/-- The topological frontier $\partial\Omega$ decomposes into the inflow, outflow, and tangential
boundaries: $\partial\Omega = \Gamma^+ \cup \Gamma^- \cup \Gamma^o$. -/
theorem frontier_eq_union_boundaries (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    frontier Ω = inflowBoundary Ω a ∪ outflowBoundary Ω a ∪ tangentialBoundary Ω a := by
  ext x
  simp only [mem_union, mem_inflowBoundary_iff, mem_outflowBoundary_iff,
    mem_tangentialBoundary_iff]
  constructor
  · intro hx
    rcases lt_trichotomy (inner ℝ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) (a x)) 0 with
      hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hx, hlt⟩)
    · exact Or.inr ⟨hx, heq⟩
    · exact Or.inl (Or.inl ⟨hx, hgt⟩)
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

private lemma eq_zero_of_mem_frontier_of_definingFunction
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω) (hV : IsOpen V) (hyV : y ∈ V)
    (hyfr : y ∈ frontier Ω) (hφcont : Continuous φ) (hchart : V ∩ Ω = V ∩ {z | φ z < 0}) :
    φ y = 0 := by
  have hnot_lt : ¬ φ y < 0 := fun hlt ↦ by
    have hyΩ : y ∈ Ω := (hchart.symm ▸ ⟨hyV, hlt⟩ : y ∈ V ∩ Ω).2
    exact hyfr.2 (hΩopen.interior_eq.symm ▸ hyΩ)
  have hle : φ y ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hopen : IsOpen (V ∩ {z | 0 < φ z}) := hV.inter (isOpen_lt continuous_const hφcont)
    obtain ⟨z, ⟨hzV, hzpos⟩, hzΩ⟩ := mem_closure_iff.mp hyfr.1 _ hopen ⟨hyV, hpos⟩
    have hzlt : φ z < 0 := (hchart ▸ ⟨hzV, hzΩ⟩ : z ∈ V ∩ {w | φ w < 0}).2
    change 0 < φ z at hzpos
    linarith
  linarith

private lemma mem_frontier_of_c1DefiningFunction
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω) (hV : IsOpen V) (hyV : y ∈ V)
    (hφ : ContDiff ℝ 1 φ) (hφy : φ y = 0) (hgrady : gradient φ y ≠ 0)
    (hchart : V ∩ Ω = V ∩ {z | φ z < 0}) :
    y ∈ frontier Ω := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hderiv : HasDerivAt (fun t : ℝ ↦ φ (y + t • (-gradient φ y)))
        (-‖gradient φ y‖ ^ 2) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ y + t • (-gradient φ y)) (-gradient φ y) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-gradient φ y)).const_add y
      have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ y))
          (y + (0 : ℝ) • (-gradient φ y)) := by
        simpa using hasGradientAt_iff_hasFDerivAt.mp
          (hφ.differentiable one_ne_zero y).hasGradientAt
      have h1 : HasDerivAt (fun t : ℝ ↦ φ (y + t • (-gradient φ y)))
          (InnerProductSpace.toDual ℝ _ (gradient φ y) (-gradient φ y)) 0 :=
        hφ_at.comp_hasDerivAt (0 : ℝ) hlin
      simpa only [InnerProductSpace.toDual_apply_apply, inner_neg_right,
        real_inner_self_eq_norm_sq] using h1
    have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (y + t • (-gradient φ y)) < 0 := by
      have hlt : -‖gradient φ y‖ ^ 2 < 0 :=
        neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hgrady))
      filter_upwards [hderiv.tendsto_slope_zero_right.eventually (gt_mem_nhds hlt),
        self_mem_nhdsWithin] with t ht htpos
      simp only [zero_add, zero_smul, add_zero, hφy, sub_zero, smul_eq_mul] at ht
      have hpos_inv : 0 < t⁻¹ := inv_pos.mpr htpos
      nlinarith
    have hV_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • (-gradient φ y) ∈ V :=
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
        (by simpa using hV.mem_nhds hyV)).filter_mono nhdsWithin_le_nhds
    have hball_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (y + t • (-gradient φ y)) y < ε := by
      have hcont : ContinuousAt (fun t : ℝ ↦ dist (y + t • (-gradient φ y)) y) 0 :=
        ((continuous_const.add (continuous_id.smul continuous_const)).dist
          continuous_const).continuousAt
      have hmem : Iio ε ∈ 𝓝 (dist (y + (0 : ℝ) • (-gradient φ y)) y) := by
        simpa [dist_self] using Iio_mem_nhds hε
      exact (hcont.eventually hmem).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, htneg, htV, htball⟩ := (hneg_ev.and (hV_ev.and hball_ev)).exists
    exact ⟨y + t • (-gradient φ y),
      (hchart.symm ▸ ⟨htV, htneg⟩ : y + t • (-gradient φ y) ∈ V ∩ Ω).2,
      dist_comm (y + t • (-gradient φ y)) y ▸ htball⟩
  · rw [hΩopen.interior_eq]
    intro hyΩ
    have hlt : φ y < 0 := (hchart ▸ ⟨hyV, hyΩ⟩ : y ∈ V ∩ {z | φ z < 0}).2
    change φ y < 0 at hlt
    linarith

private lemma hasInwardUnitNormalAt_iff_of_c1DefiningFunction_aux
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω)
    (hV : IsOpen V) (hxV : x ∈ V) (hxfr : x ∈ frontier Ω) (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ x = 0) (hgrad : gradient φ x ≠ 0) (hchart : V ∩ Ω = V ∩ {y | φ y < 0})
    (ν : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.HasInwardUnitNormalAt Ω ν x ↔ ν = -(‖gradient φ x‖⁻¹ • gradient φ x) := by
  set ν₀ : EuclideanSpace ℝ (Fin n) := -(‖gradient φ x‖⁻¹ • gradient φ x)
  have hν₀_norm : ‖ν₀‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hgrad)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad)]
  have hgrad_colin0 : gradient φ x = (-‖gradient φ x‖) • ν₀ := by
    rw [show ν₀ = -(‖gradient φ x‖⁻¹ • gradient φ x) from rfl, smul_neg, neg_smul, neg_neg,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgrad), one_smul]
  constructor
  · intro hν
    obtain ⟨-, hνnorm, ⟨ε, hε, hray⟩, htan⟩ := TauCeti.PDE.hasInwardUnitNormalAt_iff.mp hν
    have horth : ∀ τ : EuclideanSpace ℝ (Fin n),
        inner ℝ τ ν = 0 → inner ℝ (gradient φ x) τ = 0 := by
      intro τ hτ
      obtain ⟨γ, hγ0, hγderiv, hγfr⟩ := htan τ hτ
      have hγV : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ V :=
        hγderiv.continuousAt.eventually (hV.mem_nhds (by rwa [hγ0]))
      have hφγ : (fun r ↦ φ (γ r)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [hγfr, hγV] with r hrfr hrV
        exact eq_zero_of_mem_frontier_of_definingFunction hΩopen hV hrV hrfr hφ.continuous hchart
      have hderiv0 : deriv (fun r ↦ φ (γ r)) 0 = 0 := by
        rw [hφγ.deriv_eq]; simp
      have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (γ 0) := by
        rw [hγ0]
        exact hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable one_ne_zero x).hasGradientAt
      have hcomp := hφ_at.comp_hasDerivAt (0 : ℝ) hγderiv
      have hval : deriv (fun r ↦ φ (γ r)) 0 = inner ℝ (gradient φ x) τ := by
        change deriv (φ ∘ γ) 0 = inner ℝ (gradient φ x) τ
        rw [hcomp.deriv, InnerProductSpace.toDual_apply_apply]
      linarith
    set c : ℝ := inner ℝ (gradient φ x) ν
    have hw_orth : inner ℝ (gradient φ x - c • ν) ν = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνnorm]
      simp [c]
    have hgrad_colin : gradient φ x = c • ν := by
      have h0 := horth (gradient φ x - c • ν) hw_orth
      have hsq : inner ℝ (gradient φ x - c • ν) (gradient φ x - c • ν) = 0 := by
        rw [inner_sub_right, inner_smul_right, hw_orth, mul_zero, sub_zero, real_inner_comm, h0]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hsq)
    have hc_le : c ≤ 0 := by
      have hray_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), φ (x + r • ν) < 0 := by
        have hV_ev : ∀ᶠ r in 𝓝 (0 : ℝ), x + r • ν ∈ V :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
            (by simpa using hV.mem_nhds hxV)
        filter_upwards [nhdsWithin_le_nhds hV_ev, Ioo_mem_nhdsGT hε] with r hrV hrIoo
        exact (hchart ▸ ⟨hrV, hray r hrIoo⟩ : x + r • ν ∈ V ∩ {z | φ z < 0}).2
      have hslope :
          ∀ᶠ r in 𝓝[>] (0 : ℝ), r⁻¹ • (φ (x + (0 + r) • ν) - φ (x + (0 : ℝ) • ν)) ≤ 0 := by
        filter_upwards [hray_ev, self_mem_nhdsWithin] with r hr hrpos
        simp only [zero_add, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hrpos)) hr.le
      have hderiv : HasDerivAt (fun r : ℝ ↦ φ (x + r • ν)) c 0 := by
        have hlin : HasDerivAt (fun r : ℝ ↦ x + r • ν) ν (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
        have hφ_at :
            HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (x + (0 : ℝ) • ν) := by
          simpa using
            hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable one_ne_zero x).hasGradientAt
        have h1 : HasDerivAt (fun r : ℝ ↦ φ (x + r • ν))
            (InnerProductSpace.toDual ℝ _ (gradient φ x) ν) 0 :=
          hφ_at.comp_hasDerivAt (0 : ℝ) hlin
        simpa only [InnerProductSpace.toDual_apply_apply, c] using h1
      exact le_of_tendsto hderiv.tendsto_slope_zero_right hslope
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hgrad_colin; exact hgrad hgrad_colin
    have hc_neg : c < 0 := lt_of_le_of_ne hc_le hc_ne
    have hnorm_grad : ‖gradient φ x‖ = -c := by
      rw [hgrad_colin, norm_smul, Real.norm_eq_abs, abs_of_neg hc_neg, hνnorm, mul_one]
    change ν = ν₀
    rw [show ν₀ = -(‖gradient φ x‖⁻¹ • gradient φ x) from rfl, hnorm_grad, hgrad_colin, smul_smul]
    have hinv : (-c)⁻¹ * c = -1 := by field_simp [hc_ne]
    rw [hinv, neg_smul, one_smul, neg_neg]
  · rintro rfl
    refine TauCeti.PDE.hasInwardUnitNormalAt_iff.mpr ⟨hxfr, hν₀_norm, ?_, ?_⟩
    · have hderiv_ray : HasDerivAt (fun r : ℝ ↦ φ (x + r • ν₀)) (-‖gradient φ x‖) 0 := by
        have hlin : HasDerivAt (fun r : ℝ ↦ x + r • ν₀) ν₀ (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν₀).const_add x
        have hφ_at :
            HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (x + (0 : ℝ) • ν₀) := by
          simpa using
            hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable one_ne_zero x).hasGradientAt
        have h1 : HasDerivAt (fun r : ℝ ↦ φ (x + r • ν₀))
            (InnerProductSpace.toDual ℝ _ (gradient φ x) ν₀) 0 :=
          hφ_at.comp_hasDerivAt (0 : ℝ) hlin
        have hinner : InnerProductSpace.toDual ℝ _ (gradient φ x) ν₀ = -‖gradient φ x‖ := by
          rw [InnerProductSpace.toDual_apply_apply]
          nth_rw 1 [hgrad_colin0]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm]
          ring
        rwa [hinner] at h1
      have hneg_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), φ (x + r • ν₀) < 0 := by
        have hlt : -‖gradient φ x‖ < 0 := neg_lt_zero.mpr (norm_pos_iff.mpr hgrad)
        filter_upwards [hderiv_ray.tendsto_slope_zero_right.eventually (gt_mem_nhds hlt),
          self_mem_nhdsWithin] with r hr hrpos
        simp only [zero_add, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul] at hr
        have hr_inv : 0 < r⁻¹ := inv_pos.mpr hrpos
        nlinarith
      have hV_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), x + r • ν₀ ∈ V :=
        ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (by simpa using hV.mem_nhds hxV)).filter_mono nhdsWithin_le_nhds
      obtain ⟨ε, hε, hε_sub⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (hV_ev.and hneg_ev))
      refine ⟨ε, hε, fun r hr ↦ ?_⟩
      have hdist : dist r 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
        exact hr.2
      exact (hchart.symm ▸ hε_sub hdist hr.1 : x + r • ν₀ ∈ V ∩ Ω).2
    · intro τ hτ
      let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, φ (x + p.1 • τ + p.2 • ν₀))
      have haff_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ x + p.1 • τ + p.2 • ν₀) :=
        ((contDiff_const (c := x)).add
          ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul contDiff_const)).add
            ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul contDiff_const)
      have hF_cd : ContDiff ℝ 1 F := contDiff_fst.prodMk (hφ.comp haff_cd)
      let d : ℝ := -‖gradient φ x‖
      have hd_ne : d ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mpr hgrad)
      let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
          (ContinuousLinearEquiv.smulLeft (Units.mk0 d hd_ne) : ℝ ≃L[ℝ] ℝ)
      have hF_deriv : HasFDerivAt F (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 0) := by
        let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight τ +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν₀
        have haff : HasFDerivAt (fun p : ℝ × ℝ ↦ x + p.1 • τ + p.2 • ν₀) A (0, 0) := by
          have heq : (fun p : ℝ × ℝ ↦ x + p.1 • τ + p.2 • ν₀) = fun p ↦ x + A p := by
            ext p i; simp [A, add_assoc]
          rw [heq]
          simpa using A.hasFDerivAt.const_add x
        have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x))
            (x + (0 : ℝ) • τ + (0 : ℝ) • ν₀) := by
          simpa using
            hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable one_ne_zero x).hasGradientAt
        have hcomp := hφ_at.comp (0, 0) haff
        have hpair := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hcomp
        refine hpair.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
        · simp [L]
        · simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
            add_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.prodCongr_apply,
            InnerProductSpace.toDual_apply_apply, A]
          rw [hgrad_colin0, inner_add_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right]
          have horth' : ⟪ν₀, τ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hτ
          rw [horth', real_inner_self_eq_norm_sq, hν₀_norm]
          simp [d]
      have hF_strict : HasStrictFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) :=
        hF_cd.contDiffAt.hasStrictFDerivAt hF_deriv one_ne_zero
      let ph := hF_strict.toOpenPartialHomeomorph F
      have hF0 : F (0, 0) = (0, 0) := by simp [F, hφ0]
      have hsymm0 : ph.symm (0, 0) = (0, 0) := by
        simpa [hF0, HasStrictFDerivAt.localInverse_def, ph] using
          hF_strict.localInverse_apply_image
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ x + r • τ + (ph.symm (r, 0)).2 • ν₀
      refine ⟨γ, ?_, ?_, ?_⟩
      · simp [γ, hsymm0]
      · have hsymm_deriv : HasFDerivAt ph.symm (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
          simpa [hF0, HasStrictFDerivAt.localInverse_def, ph] using
            hF_strict.to_localInverse.hasFDerivAt
        have hline0 : HasDerivAt (fun r : ℝ ↦ (r, (0 : ℝ))) (1, 0) 0 :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
        have hsymm_line : HasDerivAt (fun r : ℝ ↦ ph.symm (r, 0)) (L.symm (1, 0)) 0 :=
          hsymm_deriv.comp_hasDerivAt (f := fun r : ℝ ↦ (r, (0 : ℝ))) 0 hline0
        have hsnd_deriv : HasDerivAt (fun r : ℝ ↦ (ph.symm (r, 0)).2) 0 0 :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
            (f := fun r : ℝ ↦ ph.symm (r, 0)) 0 hsymm_line).congr_deriv (by simp [L])
        have hγ_deriv : HasDerivAt γ (τ + (0 : ℝ) • ν₀) 0 := by
          have h1 : HasDerivAt (fun r : ℝ ↦ x + r • τ) τ 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add x
          exact h1.add (hsnd_deriv.smul_const ν₀)
        simpa using hγ_deriv
      · have hright_ev : ∀ᶠ r in 𝓝 (0 : ℝ), F (ph.symm (r, 0)) = (r, 0) := by
          have hcont0 : ContinuousAt (fun r : ℝ ↦ (r, (0 : ℝ))) 0 :=
            (continuous_id.prodMk continuous_const).continuousAt
          have hinv := hF_strict.eventually_right_inverse
          rw [hF0] at hinv
          exact hcont0.eventually hinv
        have hγ_cont : ContinuousAt γ 0 := by
          have hcont0 : ContinuousAt (fun r : ℝ ↦ (r, (0 : ℝ))) 0 :=
            (continuous_id.prodMk continuous_const).continuousAt
          have hsymm_cont : ContinuousAt (fun r : ℝ ↦ ph.symm (r, 0)) 0 := by
            have htgt : (0, (0 : ℝ)) ∈ ph.target := by
              simpa [hF0] using hF_strict.image_mem_toOpenPartialHomeomorph_target
            exact (ph.symm.continuousAt htgt).comp (f := fun r : ℝ ↦ (r, (0 : ℝ))) hcont0
          exact (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).add
            ((continuous_snd.continuousAt.comp (f := fun r : ℝ ↦ ph.symm (r, 0)) hsymm_cont).smul
              continuousAt_const)
        have hγ0 : γ 0 = x := by simp [γ, hsymm0]
        have hV_ev : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ V :=
          hγ_cont.eventually (by simpa [hγ0] using hV.mem_nhds hxV)
        have hgrad_cont : Continuous (gradient φ) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
            (hφ.continuous_fderiv one_ne_zero)
        have hgrad_ev : ∀ᶠ r in 𝓝 (0 : ℝ), gradient φ (γ r) ≠ 0 := by
          have hopen_nz : IsOpen {y | gradient φ y ≠ 0} := isOpen_ne.preimage hgrad_cont
          have hmem : {y | gradient φ y ≠ 0} ∈ 𝓝 (γ 0) := by
            rw [hγ0]; exact hopen_nz.mem_nhds hgrad
          exact hγ_cont.eventually hmem
        filter_upwards [hright_ev, hV_ev, hgrad_ev] with r hFr hrV hrgrad
        have hfst : (ph.symm (r, 0)).1 = r := congrArg Prod.fst hFr
        have hsnd : φ (x + (ph.symm (r, 0)).1 • τ + (ph.symm (r, 0)).2 • ν₀) = 0 :=
          congrArg Prod.snd hFr
        have hφγ : φ (γ r) = 0 := by simpa [γ, hfst] using hsnd
        exact mem_frontier_of_c1DefiningFunction hΩopen hV hrV hφ hφγ hrgrad hchart

private lemma boundaryOutwardUnitNormal_eq_of_definingFunction_aux
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hΩ : EuclideanDomain.IsC1BoundedDomain Ω)
    (hx : x ∈ frontier Ω) (hV : IsOpen V) (hxV : x ∈ V) (hφ : ContDiff ℝ 1 φ)
    (hgrad : gradient φ x ≠ 0) (hchart : V ∩ Ω = V ∩ {y | φ y < 0}) :
    TauCeti.PDE.boundaryOutwardUnitNormal Ω x = ‖gradient φ x‖⁻¹ • gradient φ x := by
  classical
  have hφ0 : φ x = 0 :=
    eq_zero_of_mem_frontier_of_definingFunction hΩ.isOpen hV hxV hx hφ.continuous hchart
  have hiff := hasInwardUnitNormalAt_iff_of_c1DefiningFunction_aux hΩ.isOpen hV hxV hx hφ hφ0
    hgrad hchart
  have hex₀ : TauCeti.PDE.HasInwardUnitNormalAt Ω (-(‖gradient φ x‖⁻¹ • gradient φ x)) x :=
    (hiff _).mpr rfl
  have hex : ∃ ν, TauCeti.PDE.HasInwardUnitNormalAt (interior Ω) ν x := by
    rw [hΩ.interior_eq]
    exact ⟨_, hex₀⟩
  have hspec :
      TauCeti.PDE.HasInwardUnitNormalAt Ω (TauCeti.PDE.boundaryInwardUnitNormal Ω x) x := by
    rw [TauCeti.PDE.boundaryInwardUnitNormal_def]
    split_ifs
    convert Classical.choose_spec hex using 1
    exact hΩ.interior_eq.symm
  have hin := (hiff (TauCeti.PDE.boundaryInwardUnitNormal Ω x)).mp hspec
  rw [TauCeti.PDE.boundaryOutwardUnitNormal_def, hin, neg_neg]

private lemma continuousOn_boundaryOutwardUnitNormal_aux
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : EuclideanDomain.IsC1BoundedDomain Ω) :
    ContinuousOn (TauCeti.PDE.boundaryOutwardUnitNormal Ω) (frontier Ω) := by
  intro x₀ hx₀
  obtain ⟨V, φ, hV, hx₀V, hφ, _, hgrad, hchart⟩ :=
    (EuclideanDomain.isC1BoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
  have hgrad_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  let V₀ : Set (EuclideanSpace ℝ (Fin n)) := V ∩ {y | gradient φ y ≠ 0}
  have hV₀_open : IsOpen V₀ := hV.inter (isOpen_ne.preimage hgrad_cont)
  have hx₀V₀ : x₀ ∈ V₀ := ⟨hx₀V, hgrad⟩
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
  have hg_cont : ContinuousAt g x₀ :=
    ((hgrad_cont.continuousAt.norm).inv₀ (norm_ne_zero_iff.mpr hgrad)).smul
      hgrad_cont.continuousAt
  have hev : TauCeti.PDE.boundaryOutwardUnitNormal Ω =ᶠ[𝓝[frontier Ω] x₀] g := by
    filter_upwards [inter_mem_nhdsWithin (frontier Ω) (hV₀_open.mem_nhds hx₀V₀)] with y hy
    exact boundaryOutwardUnitNormal_eq_of_definingFunction_aux hΩ hy.1 hV hy.2.1 hφ hy.2.2 hchart
  exact hg_cont.continuousWithinAt.congr_of_eventuallyEq hev
    (boundaryOutwardUnitNormal_eq_of_definingFunction_aux hΩ hx₀ hV hx₀V hφ hgrad hchart)

/-- On a $C^1$-bounded domain with continuous vector field $a$, the tangential boundary
$\Gamma^o$ is closed. -/
theorem isClosed_tangentialBoundary {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : EuclideanDomain.IsC1BoundedDomain Ω)
    {a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ha : Continuous a) :
    IsClosed (tangentialBoundary Ω a) := by
  have hinner : ContinuousOn
      (fun x ↦ inner ℝ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) (a x)) (frontier Ω) :=
    (continuousOn_boundaryOutwardUnitNormal_aux hΩ).inner ha.continuousOn
  exact hinner.preimage_isClosed_of_isClosed isClosed_frontier isClosed_singleton

end Boundary

/-! ### Characteristic Flow and Entry/Exit/Transit Times -/

section CharacteristicDefs

variable {n : ℕ}

/-- The global characteristic flow $s \mapsto \phi(s; x)$ solving $\dot{\phi}(s; x) = a(\phi(s; x))$
with $\phi(0; x) = x$. -/
@[nolint defsWithUnderscore]
def charFlow (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ODE.odeFlow a s x

/-- Definitional unfolding of `charFlow`. -/
theorem charFlow_def (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    charFlow a s x = ODE.odeFlow a s x := by
  rw [charFlow]

/-- At $s = 0$, the characteristic flow evaluates to the initial point $x$. -/
@[simp, grind =]
theorem charFlow_zero (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    charFlow a 0 x = x := by
  rw [charFlow_def, ODE.odeFlow_zero]

/-- The **entry time** $\tau^+(x) = \inf \{s \ge 0 : \phi(s; x) \in \Gamma^+\}$. -/
@[nolint defsWithUnderscore]
def entryTime (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ charFlow a s x ∈ inflowBoundary Ω a}

/-- Definitional unfolding of `entryTime`. -/
theorem entryTime_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    entryTime Ω a x = sInf {s : ℝ | 0 ≤ s ∧ charFlow a s x ∈ inflowBoundary Ω a} := by
  rw [entryTime]

/-- The **exit time** $\tau^-(x) = \sup \{s \le 0 : \phi(s; x) \in \Gamma^-\}$. -/
@[nolint defsWithUnderscore]
def exitTime (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {s : ℝ | s ≤ 0 ∧ charFlow a s x ∈ outflowBoundary Ω a}

/-- Definitional unfolding of `exitTime`. -/
theorem exitTime_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    exitTime Ω a x = sSup {s : ℝ | s ≤ 0 ∧ charFlow a s x ∈ outflowBoundary Ω a} := by
  rw [exitTime]

/-- The **transit time** $T(x) = \tau^+(x) - \tau^-(x)$ of the characteristic through $x$. -/
@[nolint defsWithUnderscore]
def transitTime (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  entryTime Ω a x - exitTime Ω a x

/-- Definitional unfolding of `transitTime`. -/
theorem transitTime_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    transitTime Ω a x = entryTime Ω a x - exitTime Ω a x := by
  rw [transitTime]

/-- The **time to exit** $\sigma(x) = -\tau^-(x)$ required for the characteristic from $\rho(x)$
to reach $x$. -/
@[nolint defsWithUnderscore]
def timeToExit (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -exitTime Ω a x

/-- Definitional unfolding of `timeToExit`. -/
theorem timeToExit_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    timeToExit Ω a x = -exitTime Ω a x := by
  rw [timeToExit]

/-- The **recirculation point** $\rho(x) = \phi(\tau^-(x); x)$ where the characteristic through
$x$ exits $\Omega$ on $\Gamma^-$. -/
@[nolint defsWithUnderscore]
def recirculationPoint (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  charFlow a (exitTime Ω a x) x

/-- Definitional unfolding of `recirculationPoint`. -/
theorem recirculationPoint_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    recirculationPoint Ω a x = charFlow a (exitTime Ω a x) x := by
  rw [recirculationPoint]

/-- The **downstream curve** $D(x) = \{\phi(s; x) : \tau^-(x) \le s \le 0\}$ connecting
$\rho(x)$ to $x$. -/
@[nolint defsWithUnderscore]
def downstreamCurve (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun s ↦ charFlow a s x) '' Set.Icc (exitTime Ω a x) 0

/-- Definitional unfolding of `downstreamCurve`. -/
theorem downstreamCurve_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    downstreamCurve Ω a x = (fun s ↦ charFlow a s x) '' Set.Icc (exitTime Ω a x) 0 := by
  rw [downstreamCurve]

/-- Membership characterization for `downstreamCurve`. -/
@[simp, grind =]
theorem mem_downstreamCurve_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ downstreamCurve Ω a x ↔ ∃ s ∈ Set.Icc (exitTime Ω a x) 0, charFlow a s x = y := by
  rw [downstreamCurve_def]; rfl

/-- The **upstream curve** $C(z) = \{\phi(s; z) : \tau^-(z) \le s \le 0\}$ of a boundary point
$z \in \Gamma^+$. -/
@[nolint defsWithUnderscore]
def upstreamCurve (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun s ↦ charFlow a s z) '' Set.Icc (exitTime Ω a z) 0

/-- Definitional unfolding of `upstreamCurve`. -/
theorem upstreamCurve_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    upstreamCurve Ω a z = (fun s ↦ charFlow a s z) '' Set.Icc (exitTime Ω a z) 0 := by
  rw [upstreamCurve]

/-- Membership characterization for `upstreamCurve`. -/
@[simp, grind =]
theorem mem_upstreamCurve_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z y : EuclideanSpace ℝ (Fin n)} :
    y ∈ upstreamCurve Ω a z ↔ ∃ s ∈ Set.Icc (exitTime Ω a z) 0, charFlow a s z = y := by
  rw [upstreamCurve_def]; rfl

end CharacteristicDefs

/-! ### Non-Trapping Domain Structure and Transit Time Bounds -/

section NonTrapping

/-- A bounded open connected $C^1$ Euclidean domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$)
equipped with a globally Lipschitz vector field $a : \mathbb{R}^n \to \mathbb{R}^n$ whose
characteristic curves foliate $\bar{\Omega} \setminus \Gamma^o$ between $\Gamma^-$ and $\Gamma^+$
with uniformly bounded transit times (Assumptions 1, 2, and 4). -/
structure NonTrappingDomain (n : ℕ) where
  /-- Ambient Euclidean dimension is positive ($n \ge 1$). -/
  hn : 0 < n
  /-- Spatial domain $\Omega \subset \mathbb{R}^n$. -/
  Ω : Set (EuclideanSpace ℝ (Fin n))
  /-- Velocity field parameter $a : \mathbb{R}^n \to \mathbb{R}^n$. -/
  a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Global Lipschitz constant of $a$. -/
  lipschitzConst : ℝ≥0
  /-- $\Omega$ is a bounded open connected $C^1$ domain (Assumption 1). -/
  hΩ : EuclideanDomain.IsC1ConnectedDomain Ω
  /-- $a$ is globally Lipschitz on $\mathbb{R}^n$ (Assumption 2). -/
  ha : LipschitzWith lipschitzConst a
  /-- Every point in $\bar{\Omega} \setminus \Gamma^o$ enters on $\Gamma^+$, exits on $\Gamma^-$,
  remains inside $\Omega$ between exit and entry times, and has uniformly bounded transit time
  (Assumption 4). -/
  hNonTrapping :
    (∀ x ∈ closure Ω \ tangentialBoundary Ω a,
      {s : ℝ | 0 ≤ s ∧ charFlow a s x ∈ inflowBoundary Ω a}.Nonempty ∧
      {s : ℝ | s ≤ 0 ∧ charFlow a s x ∈ outflowBoundary Ω a}.Nonempty ∧
      charFlow a (entryTime Ω a x) x ∈ inflowBoundary Ω a ∧
      charFlow a (exitTime Ω a x) x ∈ outflowBoundary Ω a ∧
      ∀ s ∈ Set.Ioo (exitTime Ω a x) (entryTime Ω a x), charFlow a s x ∈ Ω) ∧
    BddAbove {T : ℝ | ∃ y ∈ closure Ω \ tangentialBoundary Ω a, T = transitTime Ω a y}

attribute [nolint defsWithUnderscore]
  NonTrappingDomain.Ω NonTrappingDomain.a NonTrappingDomain.lipschitzConst

variable {n : ℕ} (D : NonTrappingDomain n)

/-- The **maximum transit time** $T_{\max} = \sup_{x \in \bar{\Omega} \setminus \Gamma^o} T(x)$
across all non-tangential characteristics. -/
@[nolint defsWithUnderscore]
def maxTransitTime : ℝ :=
  sSup {T : ℝ | ∃ y ∈ closure D.Ω \ tangentialBoundary D.Ω D.a, T = transitTime D.Ω D.a y}

/-- Definitional unfolding of `maxTransitTime`. -/
theorem maxTransitTime_def :
    maxTransitTime D =
      sSup {T : ℝ | ∃ y ∈ closure D.Ω \ tangentialBoundary D.Ω D.a, T = transitTime D.Ω D.a y} := by
  rw [maxTransitTime]

/-- Every interior point $x \in \Omega$ belongs to $\bar{\Omega} \setminus \Gamma^o$. -/
theorem mem_closure_sub_tangential_of_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.Ω) :
    x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a := by
  refine ⟨subset_closure hx, fun htan ↦ (mem_tangentialBoundary_iff.mp htan).1.2 ?_⟩
  rwa [D.hΩ.isOpen.interior_eq]

/-- The forward inflow hitting-time set is bounded below by `0`. -/
theorem entryTime_bddBelow (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow {s : ℝ | 0 ≤ s ∧ charFlow D.a s x ∈ inflowBoundary D.Ω D.a} :=
  ⟨0, fun _ hs ↦ hs.1⟩

/-- The backward outflow hitting-time set is bounded above by `0`. -/
theorem exitTime_bddAbove (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove {s : ℝ | s ≤ 0 ∧ charFlow D.a s x ∈ outflowBoundary D.Ω D.a} :=
  ⟨0, fun _ hs ↦ hs.1⟩

/-- The entry time $\tau^+(x)$ is nonnegative for every $x \in \bar{\Omega} \setminus \Gamma^o$. -/
theorem entryTime_nonneg {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) :
    0 ≤ entryTime D.Ω D.a x := by
  have _ := (D.hNonTrapping.1 x hx).1
  rw [entryTime_def]
  exact Real.sInf_nonneg fun _ hs ↦ hs.1

/-- The exit time $\tau^-(x)$ is nonpositive for every $x \in \bar{\Omega} \setminus \Gamma^o$. -/
theorem exitTime_nonpos {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) :
    exitTime D.Ω D.a x ≤ 0 := by
  rw [exitTime_def]
  exact csSup_le (D.hNonTrapping.1 x hx).2.1 fun _ hs ↦ hs.1

/-- At the entry time $\tau^+(x)$, the characteristic lies on $\Gamma^+$. -/
theorem charFlow_entryTime_mem_inflowBoundary {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) :
    charFlow D.a (entryTime D.Ω D.a x) x ∈ inflowBoundary D.Ω D.a :=
  (D.hNonTrapping.1 x hx).2.2.1

/-- At the exit time $\tau^-(x)$, the characteristic lies on $\Gamma^-$. -/
theorem charFlow_exitTime_mem_outflowBoundary {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) :
    charFlow D.a (exitTime D.Ω D.a x) x ∈ outflowBoundary D.Ω D.a :=
  (D.hNonTrapping.1 x hx).2.2.2.1

/-- For all $s \in (\tau^-(x), \tau^+(x))$, the characteristic point $\phi(s; x)$ lies
in $\Omega$. -/
theorem charFlow_mem_domain_of_mem_Ioo {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) {s : ℝ}
    (hs : s ∈ Set.Ioo (exitTime D.Ω D.a x) (entryTime D.Ω D.a x)) :
    charFlow D.a s x ∈ D.Ω :=
  (D.hNonTrapping.1 x hx).2.2.2.2 s hs

/-- The transit time $T(x) = \tau^+(x) - \tau^-(x)$ is strictly positive for all
$x \in \bar{\Omega} \setminus \Gamma^o$. -/
theorem transitTime_pos {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) :
    0 < transitTime D.Ω D.a x := by
  have hle : exitTime D.Ω D.a x ≤ entryTime D.Ω D.a x :=
    (exitTime_nonpos D hx).trans (entryTime_nonneg D hx)
  have hne : exitTime D.Ω D.a x ≠ entryTime D.Ω D.a x := by
    intro heq
    have hout : charFlow D.a (entryTime D.Ω D.a x) x ∈ outflowBoundary D.Ω D.a := by
      rw [← heq]
      exact charFlow_exitTime_mem_outflowBoundary D hx
    exact Set.disjoint_left.mp (inflowBoundary_disjoint_outflowBoundary D.Ω D.a)
      (charFlow_entryTime_mem_inflowBoundary D hx) hout
  rw [transitTime_def]
  linarith [lt_of_le_of_ne hle hne]

/-- Every non-tangential point has transit time bounded above by $T_{\max}$. -/
theorem transitTime_le_maxTransitTime {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) :
    transitTime D.Ω D.a x ≤ maxTransitTime D := by
  rw [maxTransitTime_def]
  exact le_csSup D.hNonTrapping.2 ⟨x, hx, rfl⟩

/-- The maximum transit time $T_{\max}$ is strictly positive. -/
theorem maxTransitTime_pos : 0 < maxTransitTime D := by
  obtain ⟨x, hx⟩ := D.hΩ.nonempty
  have hx' := mem_closure_sub_tangential_of_mem D hx
  exact (transitTime_pos D hx').trans_le (transitTime_le_maxTransitTime D hx')

/-- For an interior point $x \in \Omega$, the entry time $\tau^+(x)$ is strictly positive. -/
theorem entryTime_pos_of_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.Ω) :
    0 < entryTime D.Ω D.a x := by
  have hx' := mem_closure_sub_tangential_of_mem D hx
  refine lt_of_le_of_ne (entryTime_nonneg D hx') ?_
  intro h0
  have hin : x ∈ inflowBoundary D.Ω D.a := by
    simpa [← h0] using charFlow_entryTime_mem_inflowBoundary D hx'
  have hnot_fr : x ∉ frontier D.Ω := by
    intro hfr
    exact hfr.2 (D.hΩ.isOpen.interior_eq.symm ▸ hx)
  exact hnot_fr (mem_inflowBoundary_iff.mp hin).1

/-- For an interior point $x \in \Omega$, the exit time $\tau^-(x)$ is strictly negative. -/
theorem exitTime_neg_of_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.Ω) :
    exitTime D.Ω D.a x < 0 := by
  have hx' := mem_closure_sub_tangential_of_mem D hx
  refine lt_of_le_of_ne (exitTime_nonpos D hx') ?_
  intro h0
  have hout : x ∈ outflowBoundary D.Ω D.a := by
    simpa [h0] using charFlow_exitTime_mem_outflowBoundary D hx'
  have hnot_fr : x ∉ frontier D.Ω := by
    intro hfr
    exact hfr.2 (D.hΩ.isOpen.interior_eq.symm ▸ hx)
  exact hnot_fr (mem_outflowBoundary_iff.mp hout).1

/-- For an interior point $x \in \Omega$, the time to exit $\sigma(x) = -\tau^-(x)$ is strictly
positive. -/
theorem timeToExit_pos_of_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.Ω) :
    0 < timeToExit D.Ω D.a x := by
  rw [timeToExit_def]
  exact neg_pos.mpr (exitTime_neg_of_mem D hx)

/-- Points on the inflow boundary $\Gamma^+$ have entry time $\tau^+(x) = 0$. -/
theorem entryTime_eq_zero_of_mem_inflowBoundary {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ inflowBoundary D.Ω D.a) :
    entryTime D.Ω D.a x = 0 := by
  have hx' : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
    ⟨frontier_subset_closure (mem_inflowBoundary_iff.mp hx).1,
      Set.disjoint_left.mp (inflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hx⟩
  have h0 : (0 : ℝ) ∈ {s : ℝ | 0 ≤ s ∧ charFlow D.a s x ∈ inflowBoundary D.Ω D.a} :=
    ⟨le_rfl, by simpa using hx⟩
  refine le_antisymm ?_ (entryTime_nonneg D hx')
  rw [entryTime_def]
  exact csInf_le (entryTime_bddBelow D x) h0

/-- Points on the outflow boundary $\Gamma^-$ have exit time $\tau^-(x) = 0$. -/
theorem exitTime_eq_zero_of_mem_outflowBoundary {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ outflowBoundary D.Ω D.a) :
    exitTime D.Ω D.a x = 0 := by
  have hx' : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
    ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hx).1,
      Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hx⟩
  have h0 : (0 : ℝ) ∈ {s : ℝ | s ≤ 0 ∧ charFlow D.a s x ∈ outflowBoundary D.Ω D.a} :=
    ⟨le_rfl, by simpa using hx⟩
  refine le_antisymm (exitTime_nonpos D hx') ?_
  rw [exitTime_def]
  exact le_csSup (exitTime_bddAbove D x) h0

/-- For $\rho \in \Gamma^-$, the recirculation point is $\rho(\rho) = \rho$. -/
theorem recirculationPoint_eq_self_of_mem_outflowBoundary {ρ : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    recirculationPoint D.Ω D.a ρ = ρ := by
  rw [recirculationPoint_def, exitTime_eq_zero_of_mem_outflowBoundary D hρ, charFlow_zero]

/-- For $\rho \in \Gamma^-$, the time to exit is $\sigma(\rho) = 0$. -/
theorem timeToExit_eq_zero_of_mem_outflowBoundary {ρ : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    timeToExit D.Ω D.a ρ = 0 := by
  rw [timeToExit_def, exitTime_eq_zero_of_mem_outflowBoundary D hρ, neg_zero]

/-- For $\rho \in \Gamma^-$, the transit time equals the entry time: $T(\rho) = \tau^+(\rho)$. -/
theorem transitTime_eq_entryTime_of_mem_outflowBoundary {ρ : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    transitTime D.Ω D.a ρ = entryTime D.Ω D.a ρ := by
  rw [transitTime_def, exitTime_eq_zero_of_mem_outflowBoundary D hρ, sub_zero]

/-- Along any segment $s \in [\tau^-(x), \tau^+(x)]$ through $x \in \bar{\Omega} \setminus
\Gamma^o$, the characteristic remains inside $\bar{\Omega} \setminus \Gamma^o$. -/
theorem charFlow_mem_closure_sub_tangential {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) {s : ℝ}
    (hs : s ∈ Set.Icc (exitTime D.Ω D.a x) (entryTime D.Ω D.a x)) :
    charFlow D.a s x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a := by
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · have hout := charFlow_exitTime_mem_outflowBoundary D hx
    exact ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hout).1,
      Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hout⟩
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have hin := charFlow_entryTime_mem_inflowBoundary D hx
      exact ⟨frontier_subset_closure (mem_inflowBoundary_iff.mp hin).1,
        Set.disjoint_left.mp (inflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hin⟩
    · exact mem_closure_sub_tangential_of_mem D (charFlow_mem_domain_of_mem_Ioo D hx ⟨hgt, hlt⟩)

/-- The vector field $a$ cannot vanish at any point of $\bar{\Omega} \setminus \Gamma^o$. -/
theorem a_apply_ne_zero_of_mem {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) :
    D.a x ≠ 0 := by
  intro ha0
  have hfix : ∀ s : ℝ, charFlow D.a s x = x :=
    ODE.odeFlow_eq_self_of_apply_eq_zero D.ha ha0
  have hin : x ∈ inflowBoundary D.Ω D.a := by
    simpa [hfix] using charFlow_entryTime_mem_inflowBoundary D hx
  have hout : x ∈ outflowBoundary D.Ω D.a := by
    simpa [hfix] using charFlow_exitTime_mem_outflowBoundary D hx
  exact Set.disjoint_left.mp (inflowBoundary_disjoint_outflowBoundary D.Ω D.a) hin hout

end NonTrapping

/-! ### Invariance Along Characteristics and Coordinate Equivalence $\Psi$ -/

section CoordinateEquiv

variable {n : ℕ} (D : NonTrappingDomain n)

/-- Shifting by $s \in [\tau^-(x), \tau^+(x)]$ shifts the entry time by $-s$:
$\tau^+(\phi(s; x)) = \tau^+(x) - s$. -/
theorem entryTime_charFlow {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) {s : ℝ}
    (hs : s ∈ Set.Icc (exitTime D.Ω D.a x) (entryTime D.Ω D.a x)) :
    entryTime D.Ω D.a (charFlow D.a s x) = entryTime D.Ω D.a x - s := by
  have hy := charFlow_mem_closure_sub_tangential D hx hs
  have hle : entryTime D.Ω D.a (charFlow D.a s x) ≤ entryTime D.Ω D.a x - s := by
    rw [entryTime_def]
    refine csInf_le (entryTime_bddBelow D _) ⟨sub_nonneg.mpr hs.2, ?_⟩
    rw [charFlow_def, charFlow_def, ← ODE.odeFlow_add D.ha, sub_add_cancel]
    exact charFlow_entryTime_mem_inflowBoundary D hx
  have hge : entryTime D.Ω D.a x - s ≤ entryTime D.Ω D.a (charFlow D.a s x) := by
    rw [entryTime_def]
    refine le_csInf (D.hNonTrapping.1 (charFlow D.a s x) hy).1 ?_
    rintro t ⟨ht0, htin⟩
    rw [charFlow_def, charFlow_def, ← ODE.odeFlow_add D.ha] at htin
    have hts_nonneg : 0 ≤ t + s := by
      by_contra hneg
      push Not at hneg
      rcases eq_or_lt_of_le (show exitTime D.Ω D.a x ≤ t + s by linarith [hs.1]) with
        heq | hgt
      · have hout : charFlow D.a (t + s) x ∈ outflowBoundary D.Ω D.a := by
          rw [← heq]
          exact charFlow_exitTime_mem_outflowBoundary D hx
        exact Set.disjoint_left.mp (inflowBoundary_disjoint_outflowBoundary D.Ω D.a) htin hout
      · have hmem : charFlow D.a (t + s) x ∈ D.Ω :=
          charFlow_mem_domain_of_mem_Ioo D hx ⟨hgt, hneg.trans_le (entryTime_nonneg D hx)⟩
        have hnot_fr : charFlow D.a (t + s) x ∉ frontier D.Ω := fun hfr ↦
          hfr.2 (D.hΩ.isOpen.interior_eq.symm ▸ hmem)
        exact hnot_fr (mem_inflowBoundary_iff.mp htin).1
    have hmemS : t + s ∈ {u : ℝ | 0 ≤ u ∧ charFlow D.a u x ∈ inflowBoundary D.Ω D.a} :=
      ⟨hts_nonneg, htin⟩
    have hle' : entryTime D.Ω D.a x ≤ t + s := csInf_le (entryTime_bddBelow D x) hmemS
    rw [← entryTime_def]
    linarith
  exact le_antisymm hle hge

/-- Shifting by $s \in [\tau^-(x), \tau^+(x)]$ shifts the exit time by $-s$:
$\tau^-(\phi(s; x)) = \tau^-(x) - s$. -/
theorem exitTime_charFlow {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) {s : ℝ}
    (hs : s ∈ Set.Icc (exitTime D.Ω D.a x) (entryTime D.Ω D.a x)) :
    exitTime D.Ω D.a (charFlow D.a s x) = exitTime D.Ω D.a x - s := by
  have hy := charFlow_mem_closure_sub_tangential D hx hs
  have hge : exitTime D.Ω D.a x - s ≤ exitTime D.Ω D.a (charFlow D.a s x) := by
    rw [exitTime_def]
    refine le_csSup (exitTime_bddAbove D _) ⟨sub_nonpos.mpr hs.1, ?_⟩
    rw [charFlow_def, charFlow_def, ← ODE.odeFlow_add D.ha, sub_add_cancel]
    exact charFlow_exitTime_mem_outflowBoundary D hx
  have hle : exitTime D.Ω D.a (charFlow D.a s x) ≤ exitTime D.Ω D.a x - s := by
    rw [exitTime_def]
    refine csSup_le (D.hNonTrapping.1 (charFlow D.a s x) hy).2.1 ?_
    rintro t ⟨ht0, htout⟩
    rw [charFlow_def, charFlow_def, ← ODE.odeFlow_add D.ha] at htout
    have hts_nonpos : t + s ≤ 0 := by
      by_contra hpos
      push Not at hpos
      rcases eq_or_lt_of_le (show t + s ≤ entryTime D.Ω D.a x by linarith [hs.2]) with
        heq | hlt
      · have hin : charFlow D.a (t + s) x ∈ inflowBoundary D.Ω D.a := by
          rw [heq]
          exact charFlow_entryTime_mem_inflowBoundary D hx
        exact Set.disjoint_left.mp (inflowBoundary_disjoint_outflowBoundary D.Ω D.a) hin htout
      · have hmem : charFlow D.a (t + s) x ∈ D.Ω :=
          charFlow_mem_domain_of_mem_Ioo D hx ⟨(exitTime_nonpos D hx).trans_lt hpos, hlt⟩
        have hnot_fr : charFlow D.a (t + s) x ∉ frontier D.Ω := fun hfr ↦
          hfr.2 (D.hΩ.isOpen.interior_eq.symm ▸ hmem)
        exact hnot_fr (mem_outflowBoundary_iff.mp htout).1
    have hmemS : t + s ∈ {u : ℝ | u ≤ 0 ∧ charFlow D.a u x ∈ outflowBoundary D.Ω D.a} :=
      ⟨hts_nonpos, htout⟩
    have hge' : t + s ≤ exitTime D.Ω D.a x := le_csSup (exitTime_bddAbove D x) hmemS
    linarith
  exact le_antisymm hle hge

/-- The transit time $T$ is constant along each characteristic segment $[\tau^-(x), \tau^+(x)]$. -/
theorem transitTime_charFlow_of_mem_Icc {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) {s : ℝ}
    (hs : s ∈ Set.Icc (exitTime D.Ω D.a x) (entryTime D.Ω D.a x)) :
    transitTime D.Ω D.a (charFlow D.a s x) = transitTime D.Ω D.a x := by
  rw [transitTime_def, entryTime_charFlow D hx hs, exitTime_charFlow D hx hs, transitTime_def]
  ring

/-- The recirculation point $\rho(x)$ lies in the outflow boundary $\Gamma^-$. -/
theorem recirculationPoint_mem_outflowBoundary {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) :
    recirculationPoint D.Ω D.a x ∈ outflowBoundary D.Ω D.a :=
  charFlow_exitTime_mem_outflowBoundary D hx

/-- The transit time at $\rho(x)$ equals the transit time at $x$. -/
theorem transitTime_recirculationPoint {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) :
    transitTime D.Ω D.a (recirculationPoint D.Ω D.a x) = transitTime D.Ω D.a x :=
  transitTime_charFlow_of_mem_Icc D hx
    ⟨le_rfl, (exitTime_nonpos D hx).trans (entryTime_nonneg D hx)⟩

/-- For every $x \in \bar{\Omega} \setminus \Gamma^o$, $\sigma(x) \in [0, T(\rho(x))]$. -/
theorem timeToExit_mem_Icc {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) :
    timeToExit D.Ω D.a x ∈ Set.Icc 0 (transitTime D.Ω D.a (recirculationPoint D.Ω D.a x)) := by
  refine ⟨neg_nonneg.mpr (exitTime_nonpos D hx), ?_⟩
  rw [transitTime_recirculationPoint D hx, timeToExit_def, transitTime_def]
  linarith [entryTime_nonneg D hx]

/-- Flowing forward from $\rho(x)$ for time $\sigma(x)$ recovers $x$:
$\phi(\sigma(x); \rho(x)) = x$. -/
theorem charFlow_timeToExit_recirculationPoint (x : EuclideanSpace ℝ (Fin n)) :
    charFlow D.a (timeToExit D.Ω D.a x) (recirculationPoint D.Ω D.a x) = x := by
  rw [timeToExit_def, recirculationPoint_def, charFlow_def, charFlow_def]
  exact ODE.odeFlow_neg_odeFlow D.ha (exitTime D.Ω D.a x) x

/-- For $\rho \in \Gamma^-$ and $\sigma \in [0, T(\rho)]$, the entry time at $\phi(\sigma; \rho)$
is $T(\rho) - \sigma$. -/
theorem entryTime_charFlow_of_mem_outflowBoundary {ρ : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ∈ outflowBoundary D.Ω D.a) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ)) :
    entryTime D.Ω D.a (charFlow D.a σ ρ) = transitTime D.Ω D.a ρ - σ := by
  have hρ' : ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
    ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
      Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩
  have hσ' : σ ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
    rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
      ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
  rw [entryTime_charFlow D hρ' hσ', transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]

/-- For $\rho \in \Gamma^-$ and $\sigma \in [0, T(\rho)]$, the exit time at $\phi(\sigma; \rho)$
is $-\sigma$. -/
theorem exitTime_charFlow_of_mem_outflowBoundary {ρ : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ∈ outflowBoundary D.Ω D.a) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ)) :
    exitTime D.Ω D.a (charFlow D.a σ ρ) = -σ := by
  have hρ' : ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
    ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
      Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩
  have hσ' : σ ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
    rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
      ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
  rw [exitTime_charFlow D hρ' hσ', exitTime_eq_zero_of_mem_outflowBoundary D hρ, zero_sub]

/-- For $\rho \in \Gamma^-$ and $\sigma \in [0, T(\rho)]$, $T(\phi(\sigma; \rho)) = T(\rho)$. -/
theorem transitTime_charFlow {ρ : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ∈ outflowBoundary D.Ω D.a) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ)) :
    transitTime D.Ω D.a (charFlow D.a σ ρ) = transitTime D.Ω D.a ρ := by
  rw [transitTime_def, entryTime_charFlow_of_mem_outflowBoundary D hρ hσ,
    exitTime_charFlow_of_mem_outflowBoundary D hρ hσ]
  ring

/-- For $\rho \in \Gamma^-$ and $\sigma \in [0, T(\rho)]$, $\sigma(\phi(\sigma; \rho)) = \sigma$. -/
theorem timeToExit_charFlow {ρ : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ∈ outflowBoundary D.Ω D.a) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ)) :
    timeToExit D.Ω D.a (charFlow D.a σ ρ) = σ := by
  rw [timeToExit_def, exitTime_charFlow_of_mem_outflowBoundary D hρ hσ, neg_neg]

/-- For $\rho \in \Gamma^-$ and $\sigma \in [0, T(\rho)]$, $\rho(\phi(\sigma; \rho)) = \rho$. -/
theorem recirculationPoint_charFlow {ρ : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ∈ outflowBoundary D.Ω D.a) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ)) :
    recirculationPoint D.Ω D.a (charFlow D.a σ ρ) = ρ := by
  rw [recirculationPoint_def, exitTime_charFlow_of_mem_outflowBoundary D hρ hσ,
    charFlow_def, charFlow_def]
  exact ODE.odeFlow_neg_odeFlow D.ha σ ρ

/-- The **transformed domain** $\hat{\Omega} = \{(\sigma, \rho) \in \mathbb{R} \times \Gamma^-
: 0 \le \sigma \le T(\rho)\}$ in characteristic coordinates. -/
@[nolint defsWithUnderscore]
def transformedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (ℝ × outflowBoundary Ω a) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ transitTime Ω a p.2.1}

/-- Definitional unfolding of `transformedDomain`. -/
theorem transformedDomain_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    transformedDomain Ω a = {p | 0 ≤ p.1 ∧ p.1 ≤ transitTime Ω a p.2.1} := by
  rw [transformedDomain]

/-- Membership characterization for `transformedDomain`. -/
@[simp, grind =]
theorem mem_transformedDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : ℝ × outflowBoundary Ω a} :
    p ∈ transformedDomain Ω a ↔ 0 ≤ p.1 ∧ p.1 ≤ transitTime Ω a p.2.1 := by
  rw [transformedDomain_def]; rfl

/-- The **characteristic coordinate equivalence** $\Psi : \bar{\Omega} \setminus \Gamma^o \simeq
\hat{\Omega}$ given by $\Psi(x) = (\sigma(x), \rho(x))$ with inverse
$\Psi^{-1}(\sigma, \rho) = \phi(\sigma; \rho)$. -/
@[nolint defsWithUnderscore]
def charCoordEquiv :
    ↥(closure D.Ω \ tangentialBoundary D.Ω D.a) ≃ ↥(transformedDomain D.Ω D.a) where
  toFun x :=
    ⟨(timeToExit D.Ω D.a x.1,
      ⟨recirculationPoint D.Ω D.a x.1, recirculationPoint_mem_outflowBoundary D x.2⟩),
      timeToExit_mem_Icc D x.2⟩
  invFun p :=
    ⟨charFlow D.a p.1.1 p.1.2.1,
      charFlow_mem_closure_sub_tangential D
        ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp p.1.2.2).1,
          Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) p.1.2.2⟩
        (by
          have hp : p.1 ∈ transformedDomain D.Ω D.a := p.2
          rw [mem_transformedDomain_iff] at hp
          rwa [exitTime_eq_zero_of_mem_outflowBoundary D p.1.2.2,
            ← transitTime_eq_entryTime_of_mem_outflowBoundary D p.1.2.2])⟩
  left_inv x := Subtype.ext (charFlow_timeToExit_recirculationPoint D x.1)
  right_inv p := by
    have hp : p.1 ∈ transformedDomain D.Ω D.a := p.2
    rw [mem_transformedDomain_iff] at hp
    exact Subtype.ext (Prod.ext (timeToExit_charFlow D p.1.2.2 hp)
      (Subtype.ext (recirculationPoint_charFlow D p.1.2.2 hp)))

/-- First coordinate of $\Psi(x)$ is the time to exit $\sigma(x)$. -/
@[simp]
theorem charCoordEquiv_apply_fst (x : ↥(closure D.Ω \ tangentialBoundary D.Ω D.a)) :
    ((charCoordEquiv D x).1).1 = timeToExit D.Ω D.a x.1 := by
  rw [charCoordEquiv]; rfl

/-- Second coordinate of $\Psi(x)$ is the recirculation point $\rho(x) \in \Gamma^-$. -/
@[simp]
theorem charCoordEquiv_apply_snd (x : ↥(closure D.Ω \ tangentialBoundary D.Ω D.a)) :
    (((charCoordEquiv D x).1).2).1 = recirculationPoint D.Ω D.a x.1 := by
  rw [charCoordEquiv]; rfl

/-- Inverse map $\Psi^{-1}(\sigma, \rho)$ evaluates the characteristic flow $\phi(\sigma; \rho)$. -/
@[simp]
theorem charCoordEquiv_symm_apply (p : ↥(transformedDomain D.Ω D.a)) :
    ((charCoordEquiv D).symm p).1 = charFlow D.a p.1.1 p.1.2.1 := by
  rw [charCoordEquiv]; rfl

/-- Left-inverse identity $\Psi^{-1}(\Psi(x)) = x$. -/
theorem charCoordEquiv_symm_apply_apply (x : ↥(closure D.Ω \ tangentialBoundary D.Ω D.a)) :
    (charCoordEquiv D).symm (charCoordEquiv D x) = x :=
  (charCoordEquiv D).symm_apply_apply x

/-- Right-inverse identity $\Psi(\Psi^{-1}(\sigma, \rho)) = (\sigma, \rho)$. -/
theorem charCoordEquiv_apply_symm_apply (p : ↥(transformedDomain D.Ω D.a)) :
    charCoordEquiv D ((charCoordEquiv D).symm p) = p :=
  (charCoordEquiv D).apply_symm_apply p

end CoordinateEquiv

/-! ### Coefficient Continuity Along Characteristics (Assumption 4) -/

section CoefficientContinuity

variable {n : ℕ} (D : NonTrappingDomain n)

/-- Continuity of the PDE coefficients $\lambda$, $g$, and $f$ along every characteristic leaf
$\sigma \mapsto \phi(\sigma; \rho)$ ($\rho \in \Gamma^-$, $\sigma \in [0, \tau^+(\rho)]$)
(Assumption 4). -/
@[nolint defsWithUnderscore]
def ContinuityAlongCharacteristics
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ρ ∈ outflowBoundary D.Ω D.a,
    ContinuousOn (fun σ : ℝ ↦ lam (charFlow D.a σ ρ)) (Set.Icc 0 (entryTime D.Ω D.a ρ)) ∧
    ContinuousOn (fun σ : ℝ ↦ g (charFlow D.a σ ρ)) (Set.Icc 0 (entryTime D.Ω D.a ρ)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ f (charFlow D.a p.1 ρ) (charFlow D.a p.2 ρ))
      (Set.Icc 0 (entryTime D.Ω D.a ρ) ×ˢ Set.Icc 0 (entryTime D.Ω D.a ρ))

/-- Definitional unfolding of `ContinuityAlongCharacteristics`. -/
theorem continuityAlongCharacteristics_def
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    ContinuityAlongCharacteristics D lam g f =
      (∀ ρ ∈ outflowBoundary D.Ω D.a,
        ContinuousOn (fun σ : ℝ ↦ lam (charFlow D.a σ ρ)) (Set.Icc 0 (entryTime D.Ω D.a ρ)) ∧
        ContinuousOn (fun σ : ℝ ↦ g (charFlow D.a σ ρ)) (Set.Icc 0 (entryTime D.Ω D.a ρ)) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ f (charFlow D.a p.1 ρ) (charFlow D.a p.2 ρ))
          (Set.Icc 0 (entryTime D.Ω D.a ρ) ×ˢ Set.Icc 0 (entryTime D.Ω D.a ρ))) := by
  rw [ContinuityAlongCharacteristics]

/-- Sufficient condition for Assumption 4: if $\lambda, g$ are continuous on $\bar{\Omega}$ and
$f$ is jointly continuous on $\bar{\Omega} \times \bar{\Omega}$, then they are continuous along
every characteristic leaf. -/
theorem continuityAlongCharacteristics_of_continuousOn
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : ContinuousOn lam (closure D.Ω))
    (hg : ContinuousOn g (closure D.Ω))
    (hf : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2)
      (closure D.Ω ×ˢ closure D.Ω)) :
    ContinuityAlongCharacteristics D lam g f := by
  intro ρ hρ
  have hρ' : ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
    ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
      Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩
  have hmaps : Set.MapsTo (fun σ : ℝ ↦ charFlow D.a σ ρ)
      (Set.Icc 0 (entryTime D.Ω D.a ρ)) (closure D.Ω) := by
    intro σ hσ
    have hσ' : σ ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
      rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ]
    exact (charFlow_mem_closure_sub_tangential D hρ' hσ').1
  have hflow_cont : Continuous (fun σ : ℝ ↦ charFlow D.a σ ρ) :=
    ODE.continuous_odeFlow_fst D.ha ρ
  refine ⟨hlam.comp hflow_cont.continuousOn hmaps, hg.comp hflow_cont.continuousOn hmaps, ?_⟩
  have hpair_cont : Continuous
      (fun p : ℝ × ℝ ↦ (charFlow D.a p.1 ρ, charFlow D.a p.2 ρ)) :=
    hflow_cont.prodMap hflow_cont
  have hpair_maps : Set.MapsTo
      (fun p : ℝ × ℝ ↦ (charFlow D.a p.1 ρ, charFlow D.a p.2 ρ))
      (Set.Icc 0 (entryTime D.Ω D.a ρ) ×ˢ Set.Icc 0 (entryTime D.Ω D.a ρ))
      (closure D.Ω ×ˢ closure D.Ω) :=
    fun _ hp ↦ ⟨hmaps hp.1, hmaps hp.2⟩
  exact hf.comp hpair_cont.continuousOn hpair_maps

end CoefficientContinuity

end Papers.arxiv_2605_25217

end
