/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Rodrigo Hernández,
   "Harmonic mappings, univalence criteria and a theorem of Lehtinen", arXiv:2604.00269,
   https://arxiv.org/abs/2604.00269, DOI: https://doi.org/10.1007/s41478-026-01157-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HyperbolicDomain.Density
public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.HarmonicMapping.Schwarzian

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Core Definitions for Efraimidis--Hernández (`arXiv:2604.00269v2`)

This module introduces the spherical-domain inner radii on $\overline{\mathbb{C}} =
\mathrm{OnePoint}\,\mathbb{C}$, the hyperbolic derivative $\omega^*$, the harmonic order operator
$A_f$, the explicit parametric harmonic family $f_\alpha = h_\alpha + \overline{g_\alpha}$, and
harmonic Möbius maps $M + c\overline{M}$ from I. Efraimidis and R. Hernández, *"Harmonic mappings,
univalence criteria and a theorem of Lehtinen"* (`arXiv:2604.00269v2`).

## Main declarations

* `Papers.arxiv_2604_00269.IsSphericalDomain`, `OmitsOpenSet`, `OmitsThreePoints`,
  `planarPreimage`, `planarChart`, `sphericalInnerRadius`, `sphericalHarmonicInnerRadius`:
  Riemann-sphere domains, finite-point and open-set omission predicates, Möbius chart pullbacks,
  and chart-independent spherical inner radii $\sigma(\Omega)$ and $\sigma_H(\Omega)$.
* `Papers.arxiv_2604_00269.hyperbolicDeriv`, `harmonicOrder`: the hyperbolic derivative
  $\omega^*(z) = (1 - |z|^2)\omega'(z) / (1 - |\omega(z)|^2)$ and harmonic order operator
  $A_f(z) = \frac{1}{2}(1 - |z|^2)P_f(z) - \bar z$ on `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2604_00269.exampleH`, `exampleG`, `exampleF`: the Wang--Liu--Rasila--Sun
  family $f_\alpha = h_\alpha + \overline{g_\alpha}$ on `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2604_00269.harmonicMobius`: harmonic Möbius transformations $M + c\overline{M}$.

## Source correspondence

* Introduction (L90--131): `IsSphericalDomain`, `sphericalInnerRadius`,
  `sphericalHarmonicInnerRadius`.
* Section 2 (L137, L168--179): `OmitsOpenSet`, `exampleH`, `exampleG`, `exampleF`.
* Section 4 (L247--255, L312): `hyperbolicDeriv`, `harmonicOrder`, `harmonicMobius`.
-/

public section

namespace Papers.arxiv_2604_00269

open Complex Set Topology
open scoped ComplexConjugate ENNReal

/-! ### Riemann-sphere domains, Möbius charts, and spherical inner radii -/

section SphericalDomains

/-- A **domain on the Riemann sphere** `OnePoint ℂ` is a nonempty open connected subset. -/
def IsSphericalDomain (Ω : Set (OnePoint ℂ)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω

/-- Definitional characterization of `IsSphericalDomain`. -/
theorem isSphericalDomain_def (Ω : Set (OnePoint ℂ)) :
    IsSphericalDomain Ω = (IsOpen Ω ∧ IsConnected Ω) := by rfl

/-- Characterization of `IsSphericalDomain`. -/
@[grind =]
theorem isSphericalDomain_iff {Ω : Set (OnePoint ℂ)} :
    IsSphericalDomain Ω ↔ IsOpen Ω ∧ IsConnected Ω := by rfl

theorem IsSphericalDomain.isOpen {Ω : Set (OnePoint ℂ)} (hΩ : IsSphericalDomain Ω) :
    IsOpen Ω := hΩ.1

theorem IsSphericalDomain.isConnected {Ω : Set (OnePoint ℂ)} (hΩ : IsSphericalDomain Ω) :
    IsConnected Ω := hΩ.2

theorem IsSphericalDomain.nonempty {Ω : Set (OnePoint ℂ)} (hΩ : IsSphericalDomain Ω) :
    Ω.Nonempty := hΩ.2.nonempty

/-- `Ω ⊆ OnePoint ℂ` **omits an open set** if it is disjoint from a nonempty open subset of
`OnePoint ℂ`. -/
def OmitsOpenSet (Ω : Set (OnePoint ℂ)) : Prop :=
  ∃ U : Set (OnePoint ℂ), IsOpen U ∧ U.Nonempty ∧ Disjoint Ω U

/-- Definitional characterization of `OmitsOpenSet`. -/
theorem omitsOpenSet_def (Ω : Set (OnePoint ℂ)) :
    OmitsOpenSet Ω = ∃ U : Set (OnePoint ℂ), IsOpen U ∧ U.Nonempty ∧ Disjoint Ω U := by rfl

/-- Characterization of `OmitsOpenSet`. -/
@[grind =]
theorem omitsOpenSet_iff {Ω : Set (OnePoint ℂ)} :
    OmitsOpenSet Ω ↔ ∃ U : Set (OnePoint ℂ), IsOpen U ∧ U.Nonempty ∧ Disjoint Ω U := by rfl

/-- `Ω ⊆ OnePoint ℂ` **omits at least three points** of the Riemann sphere `OnePoint ℂ`. -/
def OmitsThreePoints (Ω : Set (OnePoint ℂ)) : Prop :=
  ∃ p₁ p₂ p₃ : OnePoint ℂ,
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ ∉ Ω ∧ p₂ ∉ Ω ∧ p₃ ∉ Ω

/-- Definitional characterization of `OmitsThreePoints`. -/
theorem omitsThreePoints_def (Ω : Set (OnePoint ℂ)) :
    OmitsThreePoints Ω =
      (∃ p₁ p₂ p₃ : OnePoint ℂ,
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ ∉ Ω ∧ p₂ ∉ Ω ∧ p₃ ∉ Ω) := by rfl

/-- Characterization of `OmitsThreePoints`. -/
@[grind =]
theorem omitsThreePoints_iff {Ω : Set (OnePoint ℂ)} :
    OmitsThreePoints Ω ↔
      ∃ p₁ p₂ p₃ : OnePoint ℂ,
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ ∉ Ω ∧ p₂ ∉ Ω ∧ p₃ ∉ Ω := by rfl

/-- The finite complex part `{z : ℂ | (z : OnePoint ℂ) ∈ Ω}` of a subset `Ω ⊆ OnePoint ℂ`. -/
def planarPreimage (Ω : Set (OnePoint ℂ)) : Set ℂ :=
  ((↑) : ℂ → OnePoint ℂ) ⁻¹' Ω

/-- Definitional unfolding of `planarPreimage`. -/
theorem planarPreimage_def (Ω : Set (OnePoint ℂ)) :
    planarPreimage Ω = ((↑) : ℂ → OnePoint ℂ) ⁻¹' Ω := by rfl

/-- Membership characterization for `planarPreimage`. -/
@[simp, grind =]
theorem mem_planarPreimage_iff {Ω : Set (OnePoint ℂ)} {z : ℂ} :
    z ∈ planarPreimage Ω ↔ (z : OnePoint ℂ) ∈ Ω := by rfl

/-- The planar coordinate chart `planarPreimage (Complex.mobiusMap a b c d '' Ω)` associated
with a Möbius transformation `mobiusMap a b c d`. -/
noncomputable def planarChart (a b c d : ℂ) (Ω : Set (OnePoint ℂ)) : Set ℂ :=
  planarPreimage (Complex.mobiusMap a b c d '' Ω)

/-- Definitional unfolding of `planarChart`. -/
theorem planarChart_def (a b c d : ℂ) (Ω : Set (OnePoint ℂ)) :
    planarChart a b c d Ω = planarPreimage (Complex.mobiusMap a b c d '' Ω) := by rfl

/-- Membership characterization for `planarChart`. -/
@[simp, grind =]
theorem mem_planarChart_iff {a b c d : ℂ} {Ω : Set (OnePoint ℂ)} {z : ℂ} :
    z ∈ planarChart a b c d Ω ↔ (z : OnePoint ℂ) ∈ Complex.mobiusMap a b c d '' Ω := by rfl

/-- The **spherical inner radius** $\sigma(\Omega)$ of a hyperbolic domain `Ω ⊆ OnePoint ℂ`,
defined chart-independently via `Complex.innerRadius` on Möbius planar charts. -/
noncomputable def sphericalInnerRadius (Ω : Set (OnePoint ℂ)) : ℝ≥0∞ :=
  ⨆ (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) (_ : a * d - b * c ≠ 0)
    (_ : OnePoint.infty ∉ Complex.mobiusMap a b c d '' Ω)
    (_ : IsHyperbolicDomain (planarChart a b c d Ω)),
    Complex.innerRadius (planarChart a b c d Ω)

/-- Definitional characterization of `sphericalInnerRadius`. -/
theorem sphericalInnerRadius_def (Ω : Set (OnePoint ℂ)) :
    sphericalInnerRadius Ω =
      ⨆ (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) (_ : a * d - b * c ≠ 0)
        (_ : OnePoint.infty ∉ Complex.mobiusMap a b c d '' Ω)
        (_ : IsHyperbolicDomain (planarChart a b c d Ω)),
        Complex.innerRadius (planarChart a b c d Ω) := by rfl

/-- The **spherical harmonic inner radius** $\sigma_H(\Omega)$ of a hyperbolic domain
`Ω ⊆ OnePoint ℂ`, defined chart-independently via `Complex.harmonicInnerRadius` on Möbius
planar charts. -/
noncomputable def sphericalHarmonicInnerRadius (Ω : Set (OnePoint ℂ)) : ℝ≥0∞ :=
  ⨆ (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) (_ : a * d - b * c ≠ 0)
    (_ : OnePoint.infty ∉ Complex.mobiusMap a b c d '' Ω)
    (_ : IsHyperbolicDomain (planarChart a b c d Ω)),
    Complex.harmonicInnerRadius (planarChart a b c d Ω)

/-- Definitional characterization of `sphericalHarmonicInnerRadius`. -/
theorem sphericalHarmonicInnerRadius_def (Ω : Set (OnePoint ℂ)) :
    sphericalHarmonicInnerRadius Ω =
      ⨆ (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) (_ : a * d - b * c ≠ 0)
        (_ : OnePoint.infty ∉ Complex.mobiusMap a b c d '' Ω)
        (_ : IsHyperbolicDomain (planarChart a b c d Ω)),
        Complex.harmonicInnerRadius (planarChart a b c d Ω) := by rfl

end SphericalDomains

/-! ### Hyperbolic derivative and harmonic order operator -/

section HarmonicOrderOperators

/-- The **hyperbolic derivative** $\omega^*(z) = \frac{(1 - |z|^2)\,\omega'(z)}{1 - |\omega(z)|^2}$
of a holomorphic self-map $\omega$ of the unit disc. -/
noncomputable def hyperbolicDeriv (ω : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * deriv ω z / ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ)

/-- Function-level unfolding of `hyperbolicDeriv`. -/
theorem hyperbolicDeriv_def (ω : ℂ → ℂ) :
    hyperbolicDeriv ω =
      fun z ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * deriv ω z / ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `hyperbolicDeriv`. -/
@[grind =]
theorem hyperbolicDeriv_apply (ω : ℂ → ℂ) (z : ℂ) :
    hyperbolicDeriv ω z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * deriv ω z / ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- The **harmonic order operator**
$A_f(z) = \frac{1}{2}(1 - |z|^2)\,P_f(z) - \bar z$ of a locally univalent harmonic mapping `f`
on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def harmonicOrder (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.harmonicPreSchwarzian f z - conj z

/-- Function-level unfolding of `harmonicOrder`. -/
theorem harmonicOrder_def (f : ℂ → ℂ) :
    harmonicOrder f =
      fun z ↦ (1 / 2 : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
        Complex.harmonicPreSchwarzian f z - conj z := by rfl

/-- Pointwise evaluation of `harmonicOrder`. -/
@[grind =]
theorem harmonicOrder_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicOrder f z =
      (1 / 2 : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.harmonicPreSchwarzian f z - conj z := by rfl

end HarmonicOrderOperators

/-! ### Explicit harmonic family $f_\alpha = h_\alpha + \overline{g_\alpha}$ and Möbius maps -/

section ExplicitExamples

/-- The analytic part $h_\alpha(z) = \frac{1 - (1 - z)^\alpha}{\alpha}$ of the extremal family. -/
noncomputable def exampleH (α : ℝ) (z : ℂ) : ℂ :=
  (1 - (1 - z) ^ (α : ℂ)) / (α : ℂ)

/-- Function-level unfolding of `exampleH`. -/
theorem exampleH_def (α : ℝ) :
    exampleH α = fun z ↦ (1 - (1 - z) ^ (α : ℂ)) / (α : ℂ) := by rfl

/-- Pointwise evaluation of `exampleH`. -/
@[grind =]
theorem exampleH_apply (α : ℝ) (z : ℂ) :
    exampleH α z = (1 - (1 - z) ^ (α : ℂ)) / (α : ℂ) := by rfl

/-- The co-analytic part
$g_\alpha(z) = \frac{1 - (1 + \alpha z)(1 - z)^\alpha}{\alpha(1 + \alpha)}$ of the extremal
family. -/
noncomputable def exampleG (α : ℝ) (z : ℂ) : ℂ :=
  (1 - (1 + (α : ℂ) * z) * (1 - z) ^ (α : ℂ)) / ((α : ℂ) * (1 + (α : ℂ)))

/-- Function-level unfolding of `exampleG`. -/
theorem exampleG_def (α : ℝ) :
    exampleG α =
      fun z ↦ (1 - (1 + (α : ℂ) * z) * (1 - z) ^ (α : ℂ)) / ((α : ℂ) * (1 + (α : ℂ))) := by rfl

/-- Pointwise evaluation of `exampleG`. -/
@[grind =]
theorem exampleG_apply (α : ℝ) (z : ℂ) :
    exampleG α z =
      (1 - (1 + (α : ℂ) * z) * (1 - z) ^ (α : ℂ)) / ((α : ℂ) * (1 + (α : ℂ))) := by rfl

/-- The harmonic mapping $f_\alpha = h_\alpha + \overline{g_\alpha}$ used to establish
$\sigma_H(\mathbb{D}) \le 3/2$. -/
noncomputable def exampleF (α : ℝ) (z : ℂ) : ℂ :=
  exampleH α z + conj (exampleG α z)

/-- Function-level unfolding of `exampleF`. -/
theorem exampleF_def (α : ℝ) :
    exampleF α = fun z ↦ exampleH α z + conj (exampleG α z) := by rfl

/-- Pointwise evaluation of `exampleF`. -/
@[grind =]
theorem exampleF_apply (α : ℝ) (z : ℂ) :
    exampleF α z = exampleH α z + conj (exampleG α z) := by rfl

/-- Harmonic Möbius transformation $M + c \overline{M}$ where $M(z) = (a z + b) / (c z + d)$. -/
noncomputable def harmonicMobius (a b c d μ z : ℂ) : ℂ :=
  let m := (a * z + b) / (c * z + d)
  m + μ * conj m

/-- Function-level unfolding of `harmonicMobius`. -/
theorem harmonicMobius_def (a b c d μ : ℂ) :
    harmonicMobius a b c d μ =
      fun z ↦ (a * z + b) / (c * z + d) + μ * conj ((a * z + b) / (c * z + d)) := by rfl

/-- Pointwise evaluation of `harmonicMobius`. -/
@[grind =]
theorem harmonicMobius_apply (a b c d μ z : ℂ) :
    harmonicMobius a b c d μ z =
      (a * z + b) / (c * z + d) + μ * conj ((a * z + b) / (c * z + d)) := by rfl

end ExplicitExamples

end Papers.arxiv_2604_00269
