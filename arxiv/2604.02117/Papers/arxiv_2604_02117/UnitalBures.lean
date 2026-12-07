module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham,
Nicole Wu, Adam M. Yassine, "The Bures metric and the quantum metric on the density space of a
C*-algebra: the non-unital case", arXiv:2604.02117 (v2), https://arxiv.org/abs/2604.02117.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Unital Bures Metric, Fidelity, $L^1$-Norm, and Finite-Dimensional Compactness

This module defines the trace $L^1$-norm, fidelity, and Bures distance on a (possibly non-unital)
C*-algebra equipped with a positive continuous linear functional, and proves from scratch the
unital C*-algebra foundations cited in `arXiv:2604.02117v2`:

* the trace $L^1$-norm properties (subadditivity, definiteness, adjoint invariance; Farenick–Rahaman
  2017, Proposition 2.1);
* the symmetry, upper bound, Fuchs–van de Graaf inequalities, and metric axioms for the Bures
  distance on the density space of a unital C*-algebra equipped with a faithful trace
  (Farenick–Rahaman 2017, Theorem 2.6 and Proposition 2.7);
* existence of a unit in any finite-dimensional C*-algebra (Davidson, Theorem III.1.1);
* compactness of the density space in the Bures metric topology for finite-dimensional unital
  C*-algebras (Aguilar–Behera–Omland–Wu 2025, Proposition 3.3 and Theorem 3.5).

## Main declarations

* `l1Norm`: the $L^1$-norm $\|a\|_{\tau,1} = \mathrm{Re}\,\tau(|a|)$.
* `fidelity`: the fidelity $F_\tau(x, y) = \mathrm{Re}\,\tau(|\sqrt{x}\sqrt{y}|)$.
* `buresDist`: the Bures distance $d_B^\tau(x, y) = \sqrt{1 - F_\tau(x, y)}$.
* `l1Norm_add_le_unital`, `l1Norm_eq_zero_iff_unital`, `l1Norm_star_unital`: unital $L^1$-norm
  axioms and star-invariance.
* `fidelity_comm_unital`, `fidelity_le_one_unital`, `fidelity_self_unital`: unital fidelity
  symmetry and bounds.
* `fuchs_van_de_graaf_unital`: unital Fuchs–van de Graaf inequalities.
* `buresDist_self_unital`, `buresDist_comm_unital`, `buresDist_eq_zero_iff_unital`,
  `buresDist_triangle_unital`: unital Bures metric axioms.
* `exists_unit_of_finiteDimensional`: every finite-dimensional C*-algebra is unital.
* `isCompact_densitySpace_of_finiteDimensional`: compactness of the density space in the Bures
  metric topology for finite-dimensional unital C*-algebras.

## Source correspondence

* `main2.tex` (`arXiv:2604.02117v2`):
  * `\label{d:density-Bures}`: `fidelity`, `buresDist`.
  * `\label{p:l1-trace-topology}`: `l1Norm`.
  * Unital foundations invoked in `\label{s:non-u-bures}` and `\label{s:hb}`:
    `l1Norm_add_le_unital`, `l1Norm_eq_zero_iff_unital`, `l1Norm_star_unital`,
    `fidelity_comm_unital`, `fidelity_le_one_unital`, `fidelity_self_unital`,
    `fuchs_van_de_graaf_unital`, `buresDist_self_unital`, `buresDist_comm_unital`,
    `buresDist_eq_zero_iff_unital`, `buresDist_triangle_unital`,
    `exists_unit_of_finiteDimensional`, `isCompact_densitySpace_of_finiteDimensional`.

## Formalization Notes

None.
-/

@[expose] public section

open CStarAlgebra
open scoped ComplexOrder InnerProductSpace InnerProduct Topology

namespace Papers.arxiv_2604_02117

/-! ### General Definitions and Elementary Properties -/

section General

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The $L^1$-norm (or seminorm, before faithfulness is assumed) associated to a positive
continuous linear functional $\tau$ on a C*-algebra $A$, defined by
$\|a\|_{\tau,1} = \mathrm{Re}\,\tau(|a|)$. -/
noncomputable def l1Norm (τ : A →P[ℂ] ℂ) (a : A) : ℝ :=
  (τ (CFC.abs a)).re

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (τ : A →P[ℂ] ℂ) (a : A) : l1Norm τ a = (τ (CFC.abs a)).re := rfl

/-- The fidelity associated to a positive continuous linear functional $\tau$ on a C*-algebra $A$,
defined by $F_\tau(x, y) = \mathrm{Re}\,\tau(|\sqrt{x}\sqrt{y}|)$. -/
noncomputable def fidelity (τ : A →P[ℂ] ℂ) (x y : A) : ℝ :=
  (τ (CFC.abs (CFC.sqrt x * CFC.sqrt y))).re

/-- Definitional unfolding of `fidelity`. -/
theorem fidelity_def (τ : A →P[ℂ] ℂ) (x y : A) :
    fidelity τ x y = (τ (CFC.abs (CFC.sqrt x * CFC.sqrt y))).re := rfl

/-- The Bures distance associated to a positive continuous linear functional $\tau$ on a
C*-algebra $A$, defined by $d_B^\tau(x, y) = \sqrt{1 - F_\tau(x, y)}$. -/
noncomputable def buresDist (τ : A →P[ℂ] ℂ) (x y : A) : ℝ :=
  Real.sqrt (1 - fidelity τ x y)

/-- Definitional unfolding of `buresDist`. -/
theorem buresDist_def (τ : A →P[ℂ] ℂ) (x y : A) :
    buresDist τ x y = Real.sqrt (1 - fidelity τ x y) := rfl

private lemma complex_eq_ofReal_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : (z.re : ℂ) = z := by
  apply Complex.ext
  · simp
  · simp [hz.2.symm]

/-- The $L^1$-norm is nonnegative. -/
theorem l1Norm_nonneg (τ : A →P[ℂ] ℂ) (a : A) : 0 ≤ l1Norm τ a :=
  (Complex.le_def.mp (τ.map_nonneg (CFC.abs_nonneg a))).1

/-- The $L^1$-norm of `0` is `0`. -/
@[simp]
theorem l1Norm_zero (τ : A →P[ℂ] ℂ) : l1Norm τ 0 = 0 := by
  simp [l1Norm_def]

/-- The $L^1$-norm is invariant under negation. -/
@[simp]
theorem l1Norm_neg (τ : A →P[ℂ] ℂ) (a : A) : l1Norm τ (-a) = l1Norm τ a := by
  simp [l1Norm_def]

/-- The $L^1$-norm is absolutely homogeneous under complex scalar multiplication. -/
theorem l1Norm_smul (τ : A →P[ℂ] ℂ) (c : ℂ) (a : A) :
    l1Norm τ (c • a) = ‖c‖ * l1Norm τ a := by
  rw [l1Norm_def, l1Norm_def, CFC.abs_smul, ← Complex.coe_smul, map_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- For a nonnegative element `a`, `l1Norm τ a = (τ a).re`. -/
theorem l1Norm_of_nonneg (τ : A →P[ℂ] ℂ) {a : A} (ha : 0 ≤ a) :
    l1Norm τ a = (τ a).re := by
  rw [l1Norm_def, CFC.abs_of_nonneg a ha]

/-- The $L^1$-norm is dominated by the operator norm of `τ` times the C*-norm. -/
theorem l1Norm_le_opNorm_mul_norm (τ : A →P[ℂ] ℂ) (a : A) :
    l1Norm τ a ≤ ‖(τ : A →L[ℂ] ℂ)‖ * ‖a‖ := by
  rw [l1Norm_def]
  calc (τ (CFC.abs a)).re ≤ ‖τ (CFC.abs a)‖ := Complex.re_le_norm _
    _ ≤ ‖(τ : A →L[ℂ] ℂ)‖ * ‖CFC.abs a‖ := τ.toContinuousLinearMap.le_opNorm _
    _ = ‖(τ : A →L[ℂ] ℂ)‖ * ‖a‖ := by rw [CFC.norm_abs]

/-- The fidelity is nonnegative. -/
theorem fidelity_nonneg (τ : A →P[ℂ] ℂ) (x y : A) : 0 ≤ fidelity τ x y :=
  (Complex.le_def.mp (τ.map_nonneg (CFC.abs_nonneg _))).1

/-- The Bures distance is nonnegative. -/
theorem buresDist_nonneg (τ : A →P[ℂ] ℂ) (x y : A) : 0 ≤ buresDist τ x y :=
  Real.sqrt_nonneg _

end General

/-! ### Unital GNS Von Neumann Algebra Infrastructure -/

section UnitalGNS

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma clm_inner_mul_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S T : H →L[ℂ] H) (x y : H) :
    ⟪S x, T y⟫_ℂ = ⟪x, (star S * T) y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

private lemma clm_norm_sq_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : H →L[ℂ] H) (x : H) :
    ‖S x‖ ^ 2 = (⟪x, (star S * S) x⟫_ℂ).re := by
  rw [← clm_inner_mul_left, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The GNS von Neumann algebra $M = \pi_\tau(A)''$ associated to `τ`. -/
private noncomputable def gnsVNA (τ : A →P[ℂ] ℂ) :
    VonNeumannAlgebra τ.toPositiveLinearMap.GNS :=
  VonNeumannAlgebra.adjoin (Set.range τ.toPositiveLinearMap.gnsStarAlgHom)

/-- The vector functional $\omega_\xi(T) = \langle \xi, T \xi \rangle$ on operators on the GNS
Hilbert space of `τ`. -/
private noncomputable def gnsVecState (τ : A →P[ℂ] ℂ)
    (T : τ.toPositiveLinearMap.GNS →L[ℂ] τ.toPositiveLinearMap.GNS) : ℂ :=
  ⟪τ.toPositiveLinearMap.gnsVector, T τ.toPositiveLinearMap.gnsVector⟫_ℂ

private lemma gnsStarAlgHom_mem_gnsVNA (τ : A →P[ℂ] ℂ) (a : A) :
    τ.toPositiveLinearMap.gnsStarAlgHom a ∈ gnsVNA τ :=
  VonNeumannAlgebra.subset_adjoin _ ⟨a, rfl⟩

private lemma gnsVecState_gnsStarAlgHom (τ : A →P[ℂ] ℂ) (a : A) :
    gnsVecState τ (τ.toPositiveLinearMap.gnsStarAlgHom a) = τ a := by
  change ⟪τ.toPositiveLinearMap.gnsVector,
    τ.toPositiveLinearMap.gnsNonUnitalStarAlgHom a τ.toPositiveLinearMap.gnsVector⟫_ℂ = τ a
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_gnsVector,
    PositiveLinearMap.inner_gnsVector_coe]
  rfl

private lemma gnsVecState_nonneg (τ : A →P[ℂ] ℂ)
    {T : τ.toPositiveLinearMap.GNS →L[ℂ] τ.toPositiveLinearMap.GNS} (hT : 0 ≤ T) :
    0 ≤ gnsVecState τ T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_right _

private lemma gnsVecState_re_nonneg (τ : A →P[ℂ] ℂ)
    {T : τ.toPositiveLinearMap.GNS →L[ℂ] τ.toPositiveLinearMap.GNS} (hT : 0 ≤ T) :
    0 ≤ (gnsVecState τ T).re :=
  (Complex.le_def.mp (gnsVecState_nonneg τ hT)).1

private lemma gnsVecState_mono (τ : A →P[ℂ] ℂ)
    {S T : τ.toPositiveLinearMap.GNS →L[ℂ] τ.toPositiveLinearMap.GNS} (hST : S ≤ T) :
    (gnsVecState τ S).re ≤ (gnsVecState τ T).re := by
  have h := gnsVecState_re_nonneg τ (sub_nonneg.mpr hST)
  simp only [gnsVecState, sub_apply, inner_sub_right, Complex.sub_re] at h
  change (⟪τ.toPositiveLinearMap.gnsVector, S τ.toPositiveLinearMap.gnsVector⟫_ℂ).re ≤
    (⟪τ.toPositiveLinearMap.gnsVector, T τ.toPositiveLinearMap.gnsVector⟫_ℂ).re
  linarith

private lemma gnsVecState_tracial (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a))
    {S T : τ.toPositiveLinearMap.GNS →L[ℂ] τ.toPositiveLinearMap.GNS}
    (hS : S ∈ gnsVNA τ) (hT : T ∈ gnsVNA τ) :
    gnsVecState τ (S * T) = gnsVecState τ (T * S) := by
  let f := τ.toPositiveLinearMap
  let π := f.gnsStarAlgHom
  let ξ := f.gnsVector
  have hadj_eq : (StarAlgebra.adjoin ℂ (Set.range π) : Set (f.GNS →L[ℂ] f.GNS)) = Set.range π := by
    have hle : StarAlgebra.adjoin ℂ (Set.range π) ≤ π.range :=
      StarAlgebra.adjoin_le (fun _ hx ↦ hx)
    refine Set.Subset.antisymm hle (StarAlgebra.subset_adjoin ℂ (Set.range π))
  have hcl : ContinuousLinearMapWOT.ofCLM '' (gnsVNA τ : Set (f.GNS →L[ℂ] f.GNS)) =
      closure (ContinuousLinearMapWOT.ofCLM '' (Set.range π)) := by
    simpa only [gnsVNA, hadj_eq] using
      VonNeumannAlgebra.image_ofCLM_adjoin_eq_closure (Set.range π)
  -- Step 1: traciality when `T = π b` and `S ∈ gnsVNA τ`.
  have hstep1 (b : A) {X : f.GNS →L[ℂ] f.GNS} (hX : X ∈ gnsVNA τ) :
      ⟪ξ, (X * π b) ξ⟫_ℂ = ⟪ξ, (π b * X) ξ⟫_ℂ := by
    have hmem : ContinuousLinearMapWOT.ofCLM X ∈
        closure (ContinuousLinearMapWOT.ofCLM '' (Set.range π)) := by
      rw [← hcl]; exact ⟨X, hX, rfl⟩
    have hclosed : IsClosed {W : f.GNS →WOT[ℂ] f.GNS |
        ⟪ξ, W (π b ξ)⟫_ℂ = ⟪(ContinuousLinearMap.adjoint (π b)) ξ, W ξ⟫_ℂ} :=
      isClosed_eq (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (π b ξ) ξ)
        (ContinuousLinearMapWOT.continuous_inner_apply continuous_id ξ
          ((ContinuousLinearMap.adjoint (π b)) ξ))
    have hsub : ContinuousLinearMapWOT.ofCLM '' (Set.range π) ⊆
        {W : f.GNS →WOT[ℂ] f.GNS |
          ⟪ξ, W (π b ξ)⟫_ℂ = ⟪(ContinuousLinearMap.adjoint (π b)) ξ, W ξ⟫_ℂ} := by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      change ⟪ξ, π a (π b ξ)⟫_ℂ = ⟪(ContinuousLinearMap.adjoint (π b)) ξ, π a ξ⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp,
        ← mul_apply_eq_comp, ← map_mul, ← map_mul]
      exact (gnsVecState_gnsStarAlgHom τ (a * b)).trans
        ((hτ_tr a b).trans (gnsVecState_gnsStarAlgHom τ (b * a)).symm)
    have hXeq := closure_minimal hsub hclosed hmem
    change ⟪ξ, X (π b ξ)⟫_ℂ = ⟪(ContinuousLinearMap.adjoint (π b)) ξ, X ξ⟫_ℂ at hXeq
    rw [ContinuousLinearMap.adjoint_inner_left] at hXeq
    exact hXeq
  -- Step 2: fix `S ∈ gnsVNA τ` and pass `T ∈ gnsVNA τ` through WOT closure.
  have hmemT : ContinuousLinearMapWOT.ofCLM T ∈
      closure (ContinuousLinearMapWOT.ofCLM '' (Set.range π)) := by
    rw [← hcl]; exact ⟨T, hT, rfl⟩
  have hclosed2 : IsClosed {W : f.GNS →WOT[ℂ] f.GNS |
      ⟪(ContinuousLinearMap.adjoint S) ξ, W ξ⟫_ℂ = ⟪ξ, W (S ξ)⟫_ℂ} :=
    isClosed_eq (ContinuousLinearMapWOT.continuous_inner_apply continuous_id ξ
        ((ContinuousLinearMap.adjoint S) ξ))
      (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (S ξ) ξ)
  have hsub2 : ContinuousLinearMapWOT.ofCLM '' (Set.range π) ⊆
      {W : f.GNS →WOT[ℂ] f.GNS |
        ⟪(ContinuousLinearMap.adjoint S) ξ, W ξ⟫_ℂ = ⟪ξ, W (S ξ)⟫_ℂ} := by
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    change ⟪(ContinuousLinearMap.adjoint S) ξ, π b ξ⟫_ℂ = ⟪ξ, π b (S ξ)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hstep1 b hS
  have hTeq := closure_minimal hsub2 hclosed2 hmemT
  change ⟪(ContinuousLinearMap.adjoint S) ξ, T ξ⟫_ℂ = ⟪ξ, T (S ξ)⟫_ℂ at hTeq
  rw [ContinuousLinearMap.adjoint_inner_left] at hTeq
  exact hTeq

private lemma gnsStarAlgHom_map_nonneg (τ : A →P[ℂ] ℂ) {a : A} (ha : 0 ≤ a) :
    0 ≤ τ.toPositiveLinearMap.gnsStarAlgHom a := by
  let π := τ.toPositiveLinearMap.gnsStarAlgHom
  have hmul : π a = star (π (CFC.sqrt a)) * π (CFC.sqrt a) := by
    rw [← map_star, ← map_mul, (CFC.sqrt_nonneg a).star_eq, CFC.sqrt_mul_sqrt_self a ha]
  rw [hmul]
  exact star_mul_self_nonneg _

private lemma gnsStarAlgHom_map_sqrt (τ : A →P[ℂ] ℂ) {a : A} (ha : 0 ≤ a) :
    τ.toPositiveLinearMap.gnsStarAlgHom (CFC.sqrt a) =
      CFC.sqrt (τ.toPositiveLinearMap.gnsStarAlgHom a) := by
  refine (CFC.sqrt_unique ?_ (gnsStarAlgHom_map_nonneg τ (CFC.sqrt_nonneg a))).symm
  rw [← map_mul, CFC.sqrt_mul_sqrt_self a ha]

private lemma gnsStarAlgHom_map_abs (τ : A →P[ℂ] ℂ) (a : A) :
    τ.toPositiveLinearMap.gnsStarAlgHom (CFC.abs a) =
      (τ.toPositiveLinearMap.gnsStarAlgHom a).modulus := by
  rw [CFC.abs, gnsStarAlgHom_map_sqrt τ (star_mul_self_nonneg a), map_mul, map_star,
    ContinuousLinearMap.modulus_eq_abs, CFC.abs]

private lemma gnsVecState_modulus_gnsStarAlgHom (τ : A →P[ℂ] ℂ) (a : A) :
    gnsVecState τ (τ.toPositiveLinearMap.gnsStarAlgHom a).modulus = τ (CFC.abs a) := by
  rw [← gnsStarAlgHom_map_abs τ a, gnsVecState_gnsStarAlgHom]

private lemma norm_polarFactor_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : ‖T.polarFactor‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hpi := T.isPartialIsometry_polarFactor
  have hproj : star T.polarFactor * T.polarFactor = T.polarFactor.kerᗮ.starProjection := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    exact hpi.adjoint_comp_self_eq_starProjection
  have hsp : IsStarProjection T.polarFactor.kerᗮ.starProjection := by
    have := hpi.isStarProjection_adjoint_comp_self
    rwa [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint, hproj] at this
  have h1 : ‖T.polarFactor x‖ ^ 2 = ‖T.polarFactor.kerᗮ.starProjection x‖ ^ 2 := by
    rw [clm_norm_sq_apply, hproj, clm_norm_sq_apply, hsp.isSelfAdjoint.star_eq,
      hsp.isIdempotentElem.eq]
  have hle : ‖T.polarFactor.kerᗮ.starProjection x‖ ≤ ‖x‖ :=
    Submodule.norm_starProjection_apply_le _ x
  have hsq : ‖T.polarFactor x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h1]
    exact sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg (T.polarFactor.kerᗮ.starProjection x)])
      hle
  nlinarith [norm_nonneg (T.polarFactor x), norm_nonneg x]

private lemma star_mul_self_le_one_of_norm_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) :
    star V * V ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg (star V * V) (star_mul_self_nonneg V),
    CStarRing.norm_star_mul_self]
  nlinarith [norm_nonneg V]

private lemma mul_star_self_le_one_of_norm_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) :
    V * star V ≤ 1 := by
  have hVs : ‖star V‖ ≤ 1 := by simpa using hV
  simpa using star_mul_self_le_one_of_norm_le_one hVs

private lemma sqrt_mem_gnsVNA (τ : A →P[ℂ] ℂ)
    {P : τ.toPositiveLinearMap.GNS →L[ℂ] τ.toPositiveLinearMap.GNS}
    (hP : P ∈ gnsVNA τ) (hP0 : 0 ≤ P) : CFC.sqrt P ∈ gnsVNA τ := by
  have hEq : CFC.sqrt P = cfc (fun r : ℝ ↦ Real.sqrt r) P := by
    rw [CFC.sqrt_eq_real_sqrt P hP0, cfcₙ_eq_cfc]
  rw [hEq]
  exact (gnsVNA τ).cfc_mem (fun r : ℝ ↦ Real.sqrt r) hP

private lemma gnsVecState_mul_nonneg_of_nonneg (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a))
    {S T : τ.toPositiveLinearMap.GNS →L[ℂ] τ.toPositiveLinearMap.GNS}
    (hS : S ∈ gnsVNA τ) (hT : T ∈ gnsVNA τ) (hS0 : 0 ≤ S) (hT0 : 0 ≤ T) :
    0 ≤ (gnsVecState τ (S * T)).re := by
  have hRT : CFC.sqrt T ∈ gnsVNA τ := sqrt_mem_gnsVNA τ hT hT0
  have heq : gnsVecState τ (S * T) = gnsVecState τ (CFC.sqrt T * S * CFC.sqrt T) := by
    calc gnsVecState τ (S * T)
      _ = gnsVecState τ ((S * CFC.sqrt T) * CFC.sqrt T) := by
          rw [mul_assoc, CFC.sqrt_mul_sqrt_self T hT0]
      _ = gnsVecState τ (CFC.sqrt T * (S * CFC.sqrt T)) :=
          gnsVecState_tracial τ hτ_tr (mul_mem hS hRT) hRT
      _ = gnsVecState τ (CFC.sqrt T * S * CFC.sqrt T) := by rw [mul_assoc]
  rw [heq]
  refine gnsVecState_re_nonneg τ ?_
  have hconj : star (CFC.sqrt T) * S * CFC.sqrt T = CFC.sqrt T * S * CFC.sqrt T := by
    rw [(CFC.sqrt_nonneg T).star_eq]
  rw [← hconj]
  exact star_left_conjugate_nonneg hS0 (CFC.sqrt T)

/-- Helper for Halmos dilation: if `U U* + D^2 = 1` with `q, U, D, W ∈ gnsVNA τ`, `q` and `D`
self-adjoint, then `⟪q U ξ, W (q U ξ)⟫ + ⟪q D ξ, W (q D ξ)⟫ = ω_ξ(W q^2)`. -/
private lemma halmos_dilation_inner (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a))
    {q U D W : τ.toPositiveLinearMap.GNS →L[ℂ] τ.toPositiveLinearMap.GNS}
    (hq : q ∈ gnsVNA τ) (hU : U ∈ gnsVNA τ) (hD : D ∈ gnsVNA τ) (hW : W ∈ gnsVNA τ)
    (hq_sa : star q = q) (hD_sa : star D = D) (hD2 : D * D = 1 - U * star U) :
    let ξ := τ.toPositiveLinearMap.gnsVector
    ⟪(q * U) ξ, W ((q * U) ξ)⟫_ℂ + ⟪(q * D) ξ, W ((q * D) ξ)⟫_ℂ =
      gnsVecState τ (W * (q * q)) := by
  intro ξ
  have h1 : ⟪(q * U) ξ, W ((q * U) ξ)⟫_ℂ = gnsVecState τ (q * W * q * (U * star U)) := by
    have hmul : W ((q * U) ξ) = (W * (q * U)) ξ := rfl
    rw [hmul, clm_inner_mul_left, star_mul, hq_sa]
    change gnsVecState τ (star U * q * (W * (q * U))) = _
    calc gnsVecState τ (star U * q * (W * (q * U)))
      _ = gnsVecState τ (star U * (q * W * q * U)) := by simp only [mul_assoc]
      _ = gnsVecState τ ((q * W * q * U) * star U) :=
          gnsVecState_tracial τ hτ_tr (star_mem hU) (mul_mem (mul_mem (mul_mem hq hW) hq) hU)
      _ = gnsVecState τ (q * W * q * (U * star U)) := by simp only [mul_assoc]
  have h2 : ⟪(q * D) ξ, W ((q * D) ξ)⟫_ℂ = gnsVecState τ (q * W * q * (D * D)) := by
    have hmul : W ((q * D) ξ) = (W * (q * D)) ξ := rfl
    rw [hmul, clm_inner_mul_left, star_mul, hq_sa, hD_sa]
    change gnsVecState τ (D * q * (W * (q * D))) = _
    calc gnsVecState τ (D * q * (W * (q * D)))
      _ = gnsVecState τ (D * (q * W * q * D)) := by simp only [mul_assoc]
      _ = gnsVecState τ ((q * W * q * D) * D) :=
          gnsVecState_tracial τ hτ_tr hD (mul_mem (mul_mem (mul_mem hq hW) hq) hD)
      _ = gnsVecState τ (q * W * q * (D * D)) := by simp only [mul_assoc]
  rw [h1, h2]
  have hsum : gnsVecState τ (q * W * q * (U * star U)) +
      gnsVecState τ (q * W * q * (D * D)) = gnsVecState τ (q * W * q) := by
    have hadd_op : q * W * q * (U * star U) + q * W * q * (D * D) = q * W * q := by
      rw [← mul_add, hD2, add_sub_cancel, mul_one]
    have hadd_state : gnsVecState τ (q * W * q * (U * star U)) +
        gnsVecState τ (q * W * q * (D * D)) =
        gnsVecState τ (q * W * q * (U * star U) + q * W * q * (D * D)) := by
      simp only [gnsVecState, add_apply, inner_add_right]
    rw [hadd_state, hadd_op]
  rw [hsum]
  calc gnsVecState τ (q * W * q)
    _ = gnsVecState τ (q * (W * q)) := by rw [mul_assoc]
    _ = gnsVecState τ ((W * q) * q) := gnsVecState_tracial τ hτ_tr hq (mul_mem hW hq)
    _ = gnsVecState τ (W * (q * q)) := by rw [mul_assoc]

/-- Helper packaging the GNS square root `s = π (√x)` and its basic algebraic/vN-algebra facts. -/
private lemma gnsSqrt_facts (τ : A →P[ℂ] ℂ) {x : A} (hx : 0 ≤ x) :
    let π := τ.toPositiveLinearMap.gnsStarAlgHom
    let s := π (CFC.sqrt x)
    s ∈ gnsVNA τ ∧ star s = s ∧ s * s = π x :=
  ⟨gnsStarAlgHom_mem_gnsVNA τ (CFC.sqrt x),
   by rw [← map_star, (CFC.sqrt_nonneg x).star_eq],
   by rw [← map_mul, CFC.sqrt_mul_sqrt_self x hx]⟩

/-- Helper packaging the Halmos dilation defect `D = √(1 - U U*)` for `U = (s * t).polarFactor`. -/
private lemma gnsDilation_facts (τ : A →P[ℂ] ℂ)
    {s t : τ.toPositiveLinearMap.GNS →L[ℂ] τ.toPositiveLinearMap.GNS}
    (hs : s ∈ gnsVNA τ) (ht : t ∈ gnsVNA τ) :
    let U := (s * t).polarFactor
    let D := CFC.sqrt (1 - U * star U)
    U ∈ gnsVNA τ ∧ D ∈ gnsVNA τ ∧ star D = D ∧ D * D = 1 - U * star U := by
  intro U D
  have hU : U ∈ gnsVNA τ := (gnsVNA τ).polarFactor_mem (mul_mem hs ht)
  have hUU_le : U * star U ≤ 1 := mul_star_self_le_one_of_norm_le_one (norm_polarFactor_le_one _)
  exact ⟨hU, sqrt_mem_gnsVNA τ (sub_mem (one_mem (gnsVNA τ)) (mul_mem hU (star_mem hU)))
    (sub_nonneg.mpr hUU_le), (CFC.sqrt_nonneg _).star_eq,
    CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hUU_le)⟩

/-- Fundamental tracial variational bound: for any contraction `V ∈ gnsVNA τ` and `T ∈ gnsVNA τ`,
`‖gnsVecState τ (V * T)‖ ≤ (gnsVecState τ T.modulus).re`. -/
private lemma norm_gnsVecState_mul_le_modulus (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a))
    {V T : τ.toPositiveLinearMap.GNS →L[ℂ] τ.toPositiveLinearMap.GNS}
    (hV : V ∈ gnsVNA τ) (hV_norm : ‖V‖ ≤ 1) (hT : T ∈ gnsVNA τ) :
    ‖gnsVecState τ (V * T)‖ ≤ (gnsVecState τ T.modulus).re := by
  let M := gnsVNA τ
  let ξ := τ.toPositiveLinearMap.gnsVector
  let U := T.polarFactor
  let P := T.modulus
  let S := CFC.sqrt P
  have hU : U ∈ M := M.polarFactor_mem hT
  have hP : P ∈ M := M.modulus_mem hT
  have hP_nonneg : 0 ≤ P := T.modulus_nonneg
  have hS : S ∈ M := sqrt_mem_gnsVNA τ hP hP_nonneg
  have hS_nonneg : 0 ≤ S := CFC.sqrt_nonneg P
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP_nonneg
  have hT_eq : T = U * (S * S) := by
    rw [hSS]
    exact T.polarFactor_comp_modulus.symm
  have hinner : gnsVecState τ (V * T) = ⟪(S * star U * star V) ξ, S ξ⟫_ℂ := by
    rw [clm_inner_mul_left, star_mul, star_mul, star_star, star_star, hS_nonneg.star_eq]
    change gnsVecState τ (V * T) = gnsVecState τ ((V * (U * S)) * S)
    rw [hT_eq]
    simp only [mul_assoc]
  have hnorm1 : ‖(S * star U * star V) ξ‖ ^ 2 ≤ (gnsVecState τ P).re := by
    rw [clm_norm_sq_apply, star_mul, star_mul, star_star, star_star, hS_nonneg.star_eq]
    change (gnsVecState τ (V * (U * S) * (S * star U * star V))).re ≤ _
    have htr : gnsVecState τ (V * (U * S) * (S * star U * star V)) =
        gnsVecState τ (S * (star (V * U) * (V * U)) * S) := by
      have h1 : V * (U * S) * (S * star U * star V) = (V * U * S) * (S * star (V * U)) := by
        rw [star_mul]; simp only [mul_assoc]
      rw [h1, gnsVecState_tracial τ hτ_tr (mul_mem (mul_mem hV hU) hS)
        (mul_mem hS (star_mem (mul_mem hV hU)))]
      simp only [mul_assoc]
    rw [htr]
    have hVU_norm : ‖V * U‖ ≤ 1 := by
      calc ‖V * U‖ ≤ ‖V‖ * ‖U‖ := norm_mul_le V U
        _ ≤ 1 * 1 := mul_le_mul hV_norm (norm_polarFactor_le_one T) (norm_nonneg U) zero_le_one
        _ = 1 := one_mul 1
    have hconj : S * (star (V * U) * (V * U)) * S ≤ P := by
      have := star_left_conjugate_le_conjugate (star_mul_self_le_one_of_norm_le_one hVU_norm) S
      simpa only [hS_nonneg.star_eq, mul_one, hSS] using this
    exact gnsVecState_mono τ hconj
  have hnorm2 : ‖S ξ‖ ^ 2 = (gnsVecState τ P).re := by
    rw [clm_norm_sq_apply, hS_nonneg.star_eq, hSS]; rfl
  have hP_re_nonneg : 0 ≤ (gnsVecState τ P).re := gnsVecState_re_nonneg τ hP_nonneg
  have hcs : ‖gnsVecState τ (V * T)‖ ≤ ‖(S * star U * star V) ξ‖ * ‖S ξ‖ := by
    rw [hinner]; exact norm_inner_le_norm _ _
  have hsq_le : (‖(S * star U * star V) ξ‖ * ‖S ξ‖) ^ 2 ≤ ((gnsVecState τ P).re) ^ 2 := by
    rw [mul_pow, hnorm2, sq ((gnsVecState τ P).re)]
    exact mul_le_mul_of_nonneg_right hnorm1 hP_re_nonneg
  have hprod_le : ‖(S * star U * star V) ξ‖ * ‖S ξ‖ ≤ (gnsVecState τ P).re :=
    (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hP_re_nonneg).mp hsq_le
  exact hcs.trans hprod_le

private lemma gnsVecState_modulus_adjoint (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a))
    {T : τ.toPositiveLinearMap.GNS →L[ℂ] τ.toPositiveLinearMap.GNS}
    (hT : T ∈ gnsVNA τ) :
    gnsVecState τ (star T).modulus = gnsVecState τ T.modulus := by
  let U := T.polarFactor
  have hU : U ∈ gnsVNA τ := (gnsVNA τ).polarFactor_mem hT
  have hmod : (star T).modulus = T * star U := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.modulus_adjoint]; rfl
  rw [hmod, gnsVecState_tracial τ hτ_tr hT (star_mem hU)]
  have hUT : star U * T = T.modulus := by
    rw [ContinuousLinearMap.star_eq_adjoint]; exact T.adjoint_polarFactor_comp
  rw [hUT]

/-! ### Unital $L^1$-Norm Properties (Farenick–Rahaman, Proposition 2.1) -/

/-- Triangle inequality for the $L^1$-norm on a unital C*-algebra equipped with a trace. -/
theorem l1Norm_add_le_unital (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a)) (a b : A) :
    l1Norm τ (a + b) ≤ l1Norm τ a + l1Norm τ b := by
  let π := τ.toPositiveLinearMap.gnsStarAlgHom
  let M := gnsVNA τ
  let U := (π (a + b)).polarFactor
  have hU : star U ∈ M := star_mem (M.polarFactor_mem (gnsStarAlgHom_mem_gnsVNA τ (a + b)))
  have hU_norm : ‖star U‖ ≤ 1 := by
    simpa only [norm_star] using norm_polarFactor_le_one (π (a + b))
  have hmod : star U * π (a + b) = (π (a + b)).modulus := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (π (a + b)).adjoint_polarFactor_comp
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← gnsVecState_modulus_gnsStarAlgHom τ (a + b),
    ← gnsVecState_modulus_gnsStarAlgHom τ a, ← gnsVecState_modulus_gnsStarAlgHom τ b, ← hmod,
    map_add, mul_add]
  have hadd : gnsVecState τ (star U * π a + star U * π b) =
      gnsVecState τ (star U * π a) + gnsVecState τ (star U * π b) := by
    simp only [gnsVecState, add_apply, inner_add_right]
  rw [hadd, Complex.add_re]
  calc (gnsVecState τ (star U * π a)).re + (gnsVecState τ (star U * π b)).re
    _ ≤ ‖gnsVecState τ (star U * π a)‖ + ‖gnsVecState τ (star U * π b)‖ :=
        add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
    _ ≤ (gnsVecState τ (π a).modulus).re + (gnsVecState τ (π b).modulus).re :=
        add_le_add
          (norm_gnsVecState_mul_le_modulus τ hτ_tr hU hU_norm (gnsStarAlgHom_mem_gnsVNA τ a))
          (norm_gnsVecState_mul_le_modulus τ hτ_tr hU hU_norm (gnsStarAlgHom_mem_gnsVNA τ b))

/-- Definiteness of the $L^1$-norm on a unital C*-algebra equipped with a faithful positive
continuous linear functional. -/
theorem l1Norm_eq_zero_iff_unital (τ : A →P[ℂ] ℂ)
    (hτ_f : ∀ a, 0 ≤ a → τ a = 0 → a = 0) (a : A) :
    l1Norm τ a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hzero : τ (CFC.abs a) = 0 := by
    rw [← complex_eq_ofReal_re_of_nonneg (τ.map_nonneg (CFC.abs_nonneg a))]
    exact Complex.ofReal_eq_zero.mpr h
  exact CFC.abs_eq_zero_iff.mp (hτ_f (CFC.abs a) (CFC.abs_nonneg a) hzero)

/-- Star-invariance of the $L^1$-norm on a unital C*-algebra equipped with a trace. -/
theorem l1Norm_star_unital (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a)) (a : A) :
    l1Norm τ (star a) = l1Norm τ a := by
  rw [l1Norm_def, l1Norm_def, ← gnsVecState_modulus_gnsStarAlgHom τ (star a),
    ← gnsVecState_modulus_gnsStarAlgHom τ a, map_star,
    gnsVecState_modulus_adjoint τ hτ_tr (gnsStarAlgHom_mem_gnsVNA τ a)]

/-! ### Unital Fidelity, Alberti–Uhlmann Bound, and Fuchs–van de Graaf Inequalities -/

/-- Symmetry of fidelity on a unital C*-algebra equipped with a trace. -/
theorem fidelity_comm_unital (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a)) {x y : A} :
    fidelity τ x y = fidelity τ y x := by
  have hstar : star (CFC.sqrt x * CFC.sqrt y) = CFC.sqrt y * CFC.sqrt x := by
    rw [star_mul, (CFC.sqrt_nonneg x).star_eq, (CFC.sqrt_nonneg y).star_eq]
  rw [fidelity_def, fidelity_def, ← hstar]
  exact (l1Norm_star_unital τ hτ_tr (CFC.sqrt x * CFC.sqrt y)).symm

/-- Fidelity of a density element with itself equals `1`. -/
theorem fidelity_self_unital (τ : A →P[ℂ] ℂ) {x : A} (hx : 0 ≤ x) (hτx : τ x = 1) :
    fidelity τ x x = 1 := by
  rw [fidelity_def, CFC.sqrt_mul_sqrt_self x hx, CFC.abs_of_nonneg x hx, hτx, Complex.one_re]

/-- Inner-product representation of fidelity via the polar factor of `π(√x) π(√y)`. -/
private lemma fidelity_eq_inner_polarFactor (τ : A →P[ℂ] ℂ) (x y : A) :
    let π := τ.toPositiveLinearMap.gnsStarAlgHom
    let ξ := τ.toPositiveLinearMap.gnsVector
    let s := π (CFC.sqrt x)
    let t := π (CFC.sqrt y)
    (fidelity τ x y : ℂ) = ⟪(s * (s * t).polarFactor) ξ, t ξ⟫_ℂ := by
  intro π ξ s t
  have hs_sa : star s = s := by rw [← map_star, (CFC.sqrt_nonneg x).star_eq]
  have hUT : star (s * t).polarFactor * (s * t) = (s * t).modulus := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (s * t).adjoint_polarFactor_comp
  rw [fidelity_def, complex_eq_ofReal_re_of_nonneg (τ.map_nonneg (CFC.abs_nonneg _)),
    ← gnsVecState_modulus_gnsStarAlgHom τ (CFC.sqrt x * CFC.sqrt y), map_mul, ← hUT,
    clm_inner_mul_left, star_mul, hs_sa]
  change gnsVecState τ (star (s * t).polarFactor * (s * t)) =
    gnsVecState τ (star (s * t).polarFactor * s * t)
  rw [mul_assoc]

/-- Fidelity of two density elements is at most `1`. -/
theorem fidelity_le_one_unital (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a))
    {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) (hτx : τ x = 1) (hτy : τ y = 1) :
    fidelity τ x y ≤ 1 := by
  let π := τ.toPositiveLinearMap.gnsStarAlgHom
  let ξ := τ.toPositiveLinearMap.gnsVector
  let s := π (CFC.sqrt x)
  let t := π (CFC.sqrt y)
  obtain ⟨hs, hs_sa, hs2⟩ := gnsSqrt_facts τ hx
  obtain ⟨ht, ht_sa, ht2⟩ := gnsSqrt_facts τ hy
  let U := (s * t).polarFactor
  have hU : U ∈ gnsVNA τ := (gnsVNA τ).polarFactor_mem (mul_mem hs ht)
  have hF := fidelity_eq_inner_polarFactor τ x y
  have hnorm_sU : ‖(s * U) ξ‖ ^ 2 ≤ 1 := by
    rw [clm_norm_sq_apply, star_mul, hs_sa]
    change (gnsVecState τ (star U * s * (s * U))).re ≤ 1
    have htr : gnsVecState τ (star U * s * (s * U)) = gnsVecState τ (s * (U * star U) * s) := by
      calc gnsVecState τ (star U * s * (s * U))
        _ = gnsVecState τ (star U * (s * (s * U))) := by simp only [mul_assoc]
        _ = gnsVecState τ (s * (s * U) * star U) :=
            gnsVecState_tracial τ hτ_tr (star_mem hU) (mul_mem hs (mul_mem hs hU))
        _ = gnsVecState τ (s * (s * (U * star U))) := by simp only [mul_assoc]
        _ = gnsVecState τ ((s * (U * star U)) * s) :=
            gnsVecState_tracial τ hτ_tr hs (mul_mem hs (mul_mem hU (star_mem hU)))
        _ = gnsVecState τ (s * (U * star U) * s) := rfl
    rw [htr]
    have hconj : s * (U * star U) * s ≤ s * s := by
      have h1 := star_left_conjugate_le_conjugate
        (mul_star_self_le_one_of_norm_le_one (norm_polarFactor_le_one (s * t))) s
      change star s * (U * star U) * s ≤ star s * 1 * s at h1
      rwa [hs_sa, mul_one] at h1
    calc (gnsVecState τ (s * (U * star U) * s)).re
      _ ≤ (gnsVecState τ (s * s)).re := gnsVecState_mono τ hconj
      _ = (τ x).re := by rw [hs2, gnsVecState_gnsStarAlgHom]
      _ = 1 := by rw [hτx, Complex.one_re]
  have hnorm_t : ‖t ξ‖ ^ 2 = 1 := by
    rw [clm_norm_sq_apply, ht_sa, ht2]
    change (gnsVecState τ (π y)).re = 1
    rw [gnsVecState_gnsStarAlgHom, hτy, Complex.one_re]
  have hF_re : fidelity τ x y ≤ ‖(s * U) ξ‖ * ‖t ξ‖ := by
    calc fidelity τ x y = (⟪(s * U) ξ, t ξ⟫_ℂ).re := by rw [← hF, Complex.ofReal_re]
      _ ≤ ‖⟪(s * U) ξ, t ξ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖(s * U) ξ‖ * ‖t ξ‖ := norm_inner_le_norm _ _
  have hsU_le : ‖(s * U) ξ‖ ≤ 1 :=
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hnorm_sU)
  have ht_eq : ‖t ξ‖ = 1 := by
    have ht_le : ‖t ξ‖ ^ 2 ≤ 1 ^ 2 := by rw [hnorm_t, one_pow]
    have ht_ge : 1 ^ 2 ≤ ‖t ξ‖ ^ 2 := by rw [hnorm_t, one_pow]
    exact le_antisymm
      ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ht_le)
      ((sq_le_sq₀ zero_le_one (norm_nonneg _)).mp ht_ge)
  rw [ht_eq, mul_one] at hF_re
  exact hF_re.trans hsU_le

/-- Elementary Alberti–Uhlmann upper bound: for any Hilbert-space unital *-representation `ρ` of
`A` and any vectors `v, w` inducing `a ↦ τ (x * a)` and `a ↦ τ (y * a)`, we have
`‖⟪v, w⟫_ℂ‖ ≤ fidelity τ x y`. -/
private lemma norm_inner_le_fidelity_of_purification (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a))
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {v w : K} (hv : ∀ a : A, ⟪v, ρ a v⟫_ℂ = τ (x * a))
    (hw : ∀ a : A, ⟪w, ρ a w⟫_ℂ = τ (y * a)) :
    ‖⟪v, w⟫_ℂ‖ ≤ fidelity τ x y := by
  have hbound : ∀ ε : ℝ, 0 < ε →
      ‖⟪v, w⟫_ℂ‖ ≤ (τ (CFC.abs (CFC.sqrt (x + ε • 1) * CFC.sqrt (y + ε • 1)))).re := by
    intro ε hε
    let xε : A := x + ε • 1
    let yε : A := y + ε • 1
    have hε1 : IsStrictlyPositive (ε • (1 : A)) := by
      have hu : IsUnit (ε • (1 : A)) :=
        ⟨⟨ε • (1 : A), ε⁻¹ • (1 : A),
          by rw [smul_mul_smul_comm, mul_inv_cancel₀ hε.ne', mul_one, one_smul],
          by rw [smul_mul_smul_comm, inv_mul_cancel₀ hε.ne', mul_one, one_smul]⟩, rfl⟩
      exact hu.isStrictlyPositive (smul_nonneg hε.le zero_le_one)
    have hxε_sp : IsStrictlyPositive xε := hε1.nonneg_add hx
    have hyε_sp : IsStrictlyPositive yε := hε1.nonneg_add hy
    let sε : A := CFC.sqrt xε
    let tε : A := CFC.sqrt yε
    have hsε_u : IsUnit sε := CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hxε_sp
    have htε_u : IsUnit tε := CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hyε_sp
    let mε : A := CFC.abs (sε * tε)
    have hmε_sp : IsStrictlyPositive mε := by
      have hgram_sp : IsStrictlyPositive (star (sε * tε) * (sε * tε)) :=
        ((isUnit_star.mpr (hsε_u.mul htε_u)).mul (hsε_u.mul htε_u)).isStrictlyPositive
          (star_mul_self_nonneg _)
      exact (CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hgram_sp).isStrictlyPositive
        (CFC.abs_nonneg _)
    obtain ⟨ut, hut⟩ := htε_u
    obtain ⟨um, hum⟩ := hmε_sp.isUnit
    let t_inv : A := (ut⁻¹ : Aˣ)
    let m_inv : A := (um⁻¹ : Aˣ)
    have ht_mul_inv : tε * t_inv = 1 := by simp [t_inv, ← hut]
    have ht_inv_mul : t_inv * tε = 1 := by simp [t_inv, ← hut]
    have hm_mul_inv : mε * m_inv = 1 := by simp [m_inv, ← hum]
    have hm_inv_mul : m_inv * mε = 1 := by simp [m_inv, ← hum]
    have ht_inv_sa : star t_inv = t_inv := by
      have h1 : star t_inv * tε = 1 := by
        calc star t_inv * tε = star t_inv * star tε := by rw [(CFC.sqrt_nonneg yε).star_eq]
          _ = star (tε * t_inv) := (star_mul _ _).symm
          _ = 1 := by rw [ht_mul_inv, star_one]
      calc star t_inv = star t_inv * (tε * t_inv) := by rw [ht_mul_inv, mul_one]
        _ = (star t_inv * tε) * t_inv := by rw [mul_assoc]
        _ = t_inv := by rw [h1, one_mul]
    have hm_inv_nonneg : 0 ≤ m_inv := CFC.inv_nonneg_of_nonneg um (hum ▸ hmε_sp.nonneg)
    let b : A := t_inv * mε * t_inv
    let b_inv : A := tε * m_inv * tε
    have hb_nonneg : 0 ≤ b := by
      have hconj : star t_inv * mε * t_inv = b := by rw [ht_inv_sa]
      rw [← hconj]
      exact star_left_conjugate_nonneg hmε_sp.nonneg t_inv
    have hb_inv_nonneg : 0 ≤ b_inv := by
      have hconj : star tε * m_inv * tε = b_inv := by rw [(CFC.sqrt_nonneg yε).star_eq]
      rw [← hconj]
      exact star_left_conjugate_nonneg hm_inv_nonneg tε
    have hb_mul_inv : b * b_inv = 1 := by
      calc b * b_inv = t_inv * mε * (t_inv * tε) * m_inv * tε := by simp only [b, b_inv, mul_assoc]
        _ = t_inv * (mε * m_inv) * tε := by rw [ht_inv_mul, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hm_mul_inv, mul_one, ht_inv_mul]
    have hb_inv_mul : b_inv * b = 1 := by
      calc b_inv * b = tε * m_inv * (tε * t_inv) * mε * t_inv := by simp only [b, b_inv, mul_assoc]
        _ = tε * (m_inv * mε) * t_inv := by rw [ht_mul_inv, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hm_inv_mul, mul_one, ht_mul_inv]
    have hsqrt_prod : CFC.sqrt b_inv * CFC.sqrt b = 1 := by
      have hcomm : Commute b_inv b := by rw [commute_iff_eq, hb_inv_mul, hb_mul_inv]
      have hcs : Commute (CFC.sqrt b_inv) (CFC.sqrt b) :=
        (hcomm.cfcₙ_nnreal NNReal.sqrt).symm.cfcₙ_nnreal NNReal.sqrt |>.symm
      have hsq : (CFC.sqrt b_inv * CFC.sqrt b) * (CFC.sqrt b_inv * CFC.sqrt b) = 1 := by
        calc (CFC.sqrt b_inv * CFC.sqrt b) * (CFC.sqrt b_inv * CFC.sqrt b)
          _ = (CFC.sqrt b_inv * CFC.sqrt b_inv) * (CFC.sqrt b * CFC.sqrt b) := by
              rw [mul_assoc, ← mul_assoc (CFC.sqrt b), ← hcs.eq, mul_assoc (CFC.sqrt b_inv),
                ← mul_assoc]
          _ = b_inv * b := by
              rw [CFC.sqrt_mul_sqrt_self b_inv hb_inv_nonneg, CFC.sqrt_mul_sqrt_self b hb_nonneg]
          _ = 1 := hb_inv_mul
      have h1 : CFC.sqrt (1 : A) = 1 := CFC.sqrt_unique (one_mul 1) zero_le_one
      rw [← h1]
      exact (CFC.sqrt_unique hsq (hcs.mul_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _))).symm
    have hvw_eq : ⟪v, w⟫_ℂ = ⟪ρ (CFC.sqrt b_inv) v, ρ (CFC.sqrt b) w⟫_ℂ := by
      rw [clm_inner_mul_left, ← map_star, (CFC.sqrt_nonneg b_inv).star_eq, ← map_mul, hsqrt_prod,
        map_one, one_apply_eq_self]
    have hnorm_v : ‖ρ (CFC.sqrt b_inv) v‖ ^ 2 = (τ (x * b_inv)).re := by
      rw [clm_norm_sq_apply, ← map_star, (CFC.sqrt_nonneg b_inv).star_eq, ← map_mul,
        CFC.sqrt_mul_sqrt_self b_inv hb_inv_nonneg, hv b_inv]
    have hnorm_w : ‖ρ (CFC.sqrt b) w‖ ^ 2 = (τ (y * b)).re := by
      rw [clm_norm_sq_apply, ← map_star, (CFC.sqrt_nonneg b).star_eq, ← map_mul,
        CFC.sqrt_mul_sqrt_self b hb_nonneg, hw b]
    have htr_mono : ∀ {c d p : A}, c ≤ d → 0 ≤ p → (τ (c * p)).re ≤ (τ (d * p)).re := by
      intro c d p hcd hp
      have hdiff : τ ((d - c) * p) = τ (CFC.sqrt p * (d - c) * CFC.sqrt p) := by
        calc τ ((d - c) * p)
          _ = τ (((d - c) * CFC.sqrt p) * CFC.sqrt p) := by
              rw [mul_assoc, CFC.sqrt_mul_sqrt_self p hp]
          _ = τ (CFC.sqrt p * ((d - c) * CFC.sqrt p)) := hτ_tr _ _
          _ = τ (CFC.sqrt p * (d - c) * CFC.sqrt p) := by rw [mul_assoc]
      have hnonneg : 0 ≤ τ ((d - c) * p) := by
        rw [hdiff]
        refine τ.map_nonneg ?_
        have hconj : star (CFC.sqrt p) * (d - c) * CFC.sqrt p =
            CFC.sqrt p * (d - c) * CFC.sqrt p := by rw [(CFC.sqrt_nonneg p).star_eq]
        rw [← hconj]
        exact star_left_conjugate_nonneg (sub_nonneg.mpr hcd) (CFC.sqrt p)
      have hre : 0 ≤ (τ ((d - c) * p)).re := (Complex.le_def.mp hnonneg).1
      rw [sub_mul, map_sub, Complex.sub_re] at hre
      linarith
    have hx_le : (τ (x * b_inv)).re ≤ (τ mε).re := by
      have h1 : (τ (x * b_inv)).re ≤ (τ (xε * b_inv)).re :=
        htr_mono (le_add_of_nonneg_right (smul_nonneg hε.le zero_le_one)) hb_inv_nonneg
      have h2 : τ (xε * b_inv) = τ mε := by
        have htx : tε * xε * tε = mε * mε := by
          have hsε_sa : star sε = sε := (CFC.sqrt_nonneg xε).star_eq
          have htε_sa : star tε = tε := (CFC.sqrt_nonneg yε).star_eq
          calc tε * xε * tε = tε * (sε * sε) * tε := by rw [CFC.sqrt_mul_sqrt_self xε hxε_sp.nonneg]
            _ = (star tε * star sε) * (sε * tε) := by rw [hsε_sa, htε_sa]; simp only [mul_assoc]
            _ = star (sε * tε) * (sε * tε) := by rw [star_mul]
            _ = mε * mε := (CFC.abs_mul_abs (sε * tε)).symm
        calc τ (xε * b_inv) = τ ((xε * tε * m_inv) * tε) := by simp only [b_inv, mul_assoc]
          _ = τ (tε * (xε * tε * m_inv)) := hτ_tr _ _
          _ = τ ((tε * xε * tε) * m_inv) := by simp only [mul_assoc]
          _ = τ ((mε * mε) * m_inv) := by rw [htx]
          _ = τ (mε * (mε * m_inv)) := by rw [mul_assoc]
          _ = τ mε := by rw [hm_mul_inv, mul_one]
      rwa [h2] at h1
    have hy_le : (τ (y * b)).re ≤ (τ mε).re := by
      have h1 : (τ (y * b)).re ≤ (τ (yε * b)).re :=
        htr_mono (le_add_of_nonneg_right (smul_nonneg hε.le zero_le_one)) hb_nonneg
      have h2 : τ (yε * b) = τ mε := by
        calc τ (yε * b) = τ ((tε * tε) * (t_inv * mε * t_inv)) := by
              rw [CFC.sqrt_mul_sqrt_self yε hyε_sp.nonneg]
          _ = τ ((tε * (tε * t_inv) * mε) * t_inv) := by simp only [mul_assoc]
          _ = τ (t_inv * (tε * (tε * t_inv) * mε)) := hτ_tr _ _
          _ = τ ((t_inv * tε) * (tε * t_inv) * mε) := by simp only [mul_assoc]
          _ = τ mε := by rw [ht_inv_mul, ht_mul_inv, one_mul, one_mul]
      rwa [h2] at h1
    have hm_re_nonneg : 0 ≤ (τ mε).re := (Complex.le_def.mp (τ.map_nonneg hmε_sp.nonneg)).1
    have hcs : ‖⟪v, w⟫_ℂ‖ ≤ ‖ρ (CFC.sqrt b_inv) v‖ * ‖ρ (CFC.sqrt b) w‖ := by
      rw [hvw_eq]; exact norm_inner_le_norm _ _
    have hsq : (‖ρ (CFC.sqrt b_inv) v‖ * ‖ρ (CFC.sqrt b) w‖) ^ 2 ≤ ((τ mε).re) ^ 2 := by
      rw [mul_pow, hnorm_v, hnorm_w, sq]
      have hw0 : 0 ≤ (τ (y * b)).re := by rw [← hnorm_w]; positivity
      exact mul_le_mul hx_le hy_le hw0 hm_re_nonneg
    have hprod : ‖ρ (CFC.sqrt b_inv) v‖ * ‖ρ (CFC.sqrt b) w‖ ≤ (τ mε).re :=
      (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm_re_nonneg).mp hsq
    exact hcs.trans hprod
  have hlim : Filter.Tendsto
      (fun ε : ℝ ↦ (τ (CFC.abs (CFC.sqrt (x + ε • 1) * CFC.sqrt (y + ε • 1)))).re)
      (𝓝[>] 0) (𝓝 (fidelity τ x y)) := by
    have hadd_x : Filter.Tendsto (fun ε : ℝ ↦ x + ε • (1 : A)) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun ε : ℝ ↦ x + ε • (1 : A)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hadd_y : Filter.Tendsto (fun ε : ℝ ↦ y + ε • (1 : A)) (𝓝[>] 0) (𝓝 y) := by
      have hc : Continuous (fun ε : ℝ ↦ y + ε • (1 : A)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hnonneg_x : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ x + ε • (1 : A) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact add_nonneg hx (smul_nonneg hε.le zero_le_one)
    have hnonneg_y : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ y + ε • (1 : A) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact add_nonneg hy (smul_nonneg hε.le zero_le_one)
    have hsqrt_x : Filter.Tendsto (fun ε : ℝ ↦ CFC.sqrt (x + ε • (1 : A)))
        (𝓝[>] 0) (𝓝 (CFC.sqrt x)) :=
      (CFC.continuousOn_sqrt x hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hadd_x hnonneg_x)
    have hsqrt_y : Filter.Tendsto (fun ε : ℝ ↦ CFC.sqrt (y + ε • (1 : A)))
        (𝓝[>] 0) (𝓝 (CFC.sqrt y)) :=
      (CFC.continuousOn_sqrt y hy).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hadd_y hnonneg_y)
    exact (Complex.continuous_re.tendsto _).comp
      ((τ.continuous.tendsto _).comp ((CFC.continuous_abs.tendsto _).comp (hsqrt_x.mul hsqrt_y)))
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using hbound ε hε)

private lemma ring_add_sub_comm_id {R : Type*} [Ring R] (a b c d : R) :
    (a + b) * (c + d) - (a - b) * (c - d) = (a * d + b * c) + (a * d + b * c) := by
  noncomm_ring

/-- Powers–Størmer inequality for a unital C*-algebra with a trace:
`Re τ((√x - √y)^2) ≤ l1Norm τ (x - y)` for `0 ≤ x, 0 ≤ y`. -/
private lemma powers_stormer_unital (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a)) {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (τ ((CFC.sqrt x - CFC.sqrt y) * (CFC.sqrt x - CFC.sqrt y))).re ≤ l1Norm τ (x - y) := by
  let π := τ.toPositiveLinearMap.gnsStarAlgHom
  let M := gnsVNA τ
  let s : A := CFC.sqrt x
  let t : A := CFC.sqrt y
  let S := π s
  let T := π t
  have hS : S ∈ M := gnsStarAlgHom_mem_gnsVNA τ s
  have hT : T ∈ M := gnsStarAlgHom_mem_gnsVNA τ t
  have hS0 : 0 ≤ S := gnsStarAlgHom_map_nonneg τ (CFC.sqrt_nonneg x)
  have hT0 : 0 ≤ T := gnsStarAlgHom_map_nonneg τ (CFC.sqrt_nonneg y)
  have hdiff_sa : IsSelfAdjoint (S - T) := hS0.isSelfAdjoint.sub hT0.isSelfAdjoint
  let U := (S - T).polarFactor
  have hU : star U ∈ M := star_mem (M.polarFactor_mem (sub_mem hS hT))
  have hU_norm : ‖star U‖ ≤ 1 := by
    simpa only [norm_star] using norm_polarFactor_le_one (S - T)
  have hUT : star U * (S - T) = (S - T).modulus := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (S - T).adjoint_polarFactor_comp
  have hTU : (S - T) * star U = (S - T).modulus := by
    have h1 := ContinuousLinearMap.modulus_adjoint (S - T)
    rw [← ContinuousLinearMap.star_eq_adjoint, hdiff_sa.star_eq] at h1
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact h1.symm
  have hsq_diff : π (x - y) = (2⁻¹ : ℂ) • ((S + T) * (S - T) + (S - T) * (S + T)) := by
    have hx_eq : π x = S * S := by rw [← map_mul, CFC.sqrt_mul_sqrt_self x hx]
    have hy_eq : π y = T * T := by rw [← map_mul, CFC.sqrt_mul_sqrt_self y hy]
    rw [map_sub, hx_eq, hy_eq]
    have halg : (S + T) * (S - T) + (S - T) * (S + T) = (2 : ℂ) • (S * S - T * T) := by
      rw [two_smul]
      noncomm_ring
    rw [halg, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have htrace_eq : gnsVecState τ (star U * π (x - y)) =
      gnsVecState τ ((S - T).modulus * (S + T)) := by
    rw [hsq_diff, mul_smul_comm, mul_add]
    have h1 : gnsVecState τ (star U * ((S + T) * (S - T))) =
        gnsVecState τ ((S - T).modulus * (S + T)) := by
      calc gnsVecState τ (star U * ((S + T) * (S - T)))
        _ = gnsVecState τ ((star U * (S + T)) * (S - T)) := by rw [mul_assoc]
        _ = gnsVecState τ ((S - T) * (star U * (S + T))) :=
            gnsVecState_tracial τ hτ_tr (mul_mem hU (add_mem hS hT)) (sub_mem hS hT)
        _ = gnsVecState τ (((S - T) * star U) * (S + T)) := by rw [mul_assoc]
        _ = gnsVecState τ ((S - T).modulus * (S + T)) := by rw [hTU]
    have h2 : gnsVecState τ (star U * ((S - T) * (S + T))) =
        gnsVecState τ ((S - T).modulus * (S + T)) := by
      rw [← mul_assoc, hUT]
    have hsmul : gnsVecState τ ((2⁻¹ : ℂ) • (star U * ((S + T) * (S - T)) +
        star U * ((S - T) * (S + T)))) =
        (2⁻¹ : ℂ) * (gnsVecState τ (star U * ((S + T) * (S - T))) +
          gnsVecState τ (star U * ((S - T) * (S + T)))) := by
      simp only [gnsVecState, smul_apply, add_apply, inner_smul_right, inner_add_right]
    rw [hsmul, h1, h2]; ring
  have hpos_diff : (gnsVecState τ ((S - T) * (S - T))).re ≤
      (gnsVecState τ ((S - T).modulus * (S + T))).re := by
    let ap : A := (s - t)⁺
    let am : A := (s - t)⁻
    have hst_sa : IsSelfAdjoint (s - t) :=
      (CFC.sqrt_nonneg x).isSelfAdjoint.sub (CFC.sqrt_nonneg y).isSelfAdjoint
    have hmod_eq : (S - T).modulus = π ap + π am := by
      rw [← map_add, CFC.posPart_add_negPart (s - t) hst_sa, gnsStarAlgHom_map_abs τ (s - t),
        map_sub]
    have hST_eq : S - T = π ap - π am := by
      rw [← map_sub, ← map_sub, CFC.posPart_sub_negPart (s - t) hst_sa]
    have hdiff_op : (S - T).modulus * (S + T) - (S - T) * (S - T) =
        (2 : ℂ) • (π ap * T + π am * S) := by
      rw [hmod_eq]
      nth_rw 1 [hST_eq]
      rw [two_smul]
      exact ring_add_sub_comm_id (π ap) (π am) S T
    have hlin : gnsVecState τ ((S - T).modulus * (S + T)) -
        gnsVecState τ ((S - T) * (S - T)) =
        (2 : ℂ) * (gnsVecState τ (π ap * T) + gnsVecState τ (π am * S)) := by
      have hsub1 : gnsVecState τ ((S - T).modulus * (S + T)) -
          gnsVecState τ ((S - T) * (S - T)) =
          gnsVecState τ ((S - T).modulus * (S + T) - (S - T) * (S - T)) := by
        simp only [gnsVecState, sub_apply, inner_sub_right]
      rw [hsub1, hdiff_op]
      simp only [gnsVecState, smul_apply, add_apply, inner_smul_right, inner_add_right]
    have hre := congrArg Complex.re hlin
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero] at hre
    have h1 : 0 ≤ (gnsVecState τ (π ap * T)).re :=
      gnsVecState_mul_nonneg_of_nonneg τ hτ_tr (gnsStarAlgHom_mem_gnsVNA τ ap) hT
        (gnsStarAlgHom_map_nonneg τ (CFC.posPart_nonneg _)) hT0
    have h2 : 0 ≤ (gnsVecState τ (π am * S)).re :=
      gnsVecState_mul_nonneg_of_nonneg τ hτ_tr (gnsStarAlgHom_mem_gnsVNA τ am) hS
        (gnsStarAlgHom_map_nonneg τ (CFC.negPart_nonneg _)) hS0
    linarith
  have hLHS : (τ ((s - t) * (s - t))).re = (gnsVecState τ ((S - T) * (S - T))).re := by
    rw [← gnsVecState_gnsStarAlgHom τ ((s - t) * (s - t)), map_mul, map_sub]
  rw [hLHS, l1Norm_def, ← gnsVecState_modulus_gnsStarAlgHom τ (x - y)]
  calc (gnsVecState τ ((S - T) * (S - T))).re
    _ ≤ (gnsVecState τ ((S - T).modulus * (S + T))).re := hpos_diff
    _ = (gnsVecState τ (star U * π (x - y))).re := by rw [htrace_eq]
    _ ≤ ‖gnsVecState τ (star U * π (x - y))‖ := Complex.re_le_norm _
    _ ≤ (gnsVecState τ (π (x - y)).modulus).re :=
        norm_gnsVecState_mul_le_modulus τ hτ_tr hU hU_norm (gnsStarAlgHom_mem_gnsVNA τ (x - y))

/-- Fuchs–van de Graaf inequalities on a unital C*-algebra equipped with a trace
(Farenick–Rahaman 2017): for density elements `x, y`,
`1 - (1 / 2) * ‖x - y‖_{τ,1} ≤ F_τ(x, y) ≤ √(1 - (1 / 4) * ‖x - y‖_{τ,1}^2)`. -/
theorem fuchs_van_de_graaf_unital (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a))
    {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) (hτx : τ x = 1) (hτy : τ y = 1) :
    1 - (1 / 2 : ℝ) * l1Norm τ (x - y) ≤ fidelity τ x y ∧
      fidelity τ x y ≤ Real.sqrt (1 - (1 / 4 : ℝ) * (l1Norm τ (x - y)) ^ 2) := by
  let H := τ.toPositiveLinearMap.GNS
  let π := τ.toPositiveLinearMap.gnsStarAlgHom
  let M := gnsVNA τ
  let ξ := τ.toPositiveLinearMap.gnsVector
  let s := π (CFC.sqrt x)
  let t := π (CFC.sqrt y)
  obtain ⟨hs, hs_sa, hs2⟩ := gnsSqrt_facts τ hx
  obtain ⟨ht, ht_sa, ht2⟩ := gnsSqrt_facts τ hy
  constructor
  · have hps := powers_stormer_unital τ hτ_tr hx hy
    have hst_le : (τ (CFC.sqrt x * CFC.sqrt y)).re ≤ fidelity τ x y := by
      rw [fidelity_def, ← gnsVecState_gnsStarAlgHom τ (CFC.sqrt x * CFC.sqrt y),
        ← gnsVecState_modulus_gnsStarAlgHom τ (CFC.sqrt x * CFC.sqrt y)]
      have h1 := norm_gnsVecState_mul_le_modulus τ hτ_tr (one_mem M)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u ↦ by simp))
        (gnsStarAlgHom_mem_gnsVNA τ (CFC.sqrt x * CFC.sqrt y))
      rw [one_mul] at h1
      exact (Complex.re_le_norm _).trans h1
    have hexp : τ ((CFC.sqrt x - CFC.sqrt y) * (CFC.sqrt x - CFC.sqrt y)) =
        2 - 2 * τ (CFC.sqrt x * CFC.sqrt y) := by
      have hmul : (CFC.sqrt x - CFC.sqrt y) * (CFC.sqrt x - CFC.sqrt y) =
          x + y - CFC.sqrt x * CFC.sqrt y - CFC.sqrt y * CFC.sqrt x := by
        rw [sub_mul, mul_sub, mul_sub, CFC.sqrt_mul_sqrt_self x hx, CFC.sqrt_mul_sqrt_self y hy]
        abel
      rw [hmul, map_sub, map_sub, map_add, hτx, hτy, hτ_tr (CFC.sqrt y) (CFC.sqrt x)]
      ring
    have hexp_re : (τ ((CFC.sqrt x - CFC.sqrt y) * (CFC.sqrt x - CFC.sqrt y))).re =
        2 - 2 * (τ (CFC.sqrt x * CFC.sqrt y)).re := by
      rw [hexp]; simp
    linarith
  · let U := (s * t).polarFactor
    let D := CFC.sqrt (1 - U * star U)
    obtain ⟨hU, hD, hD_sa, hD2⟩ := gnsDilation_facts τ hs ht
    let W := star (π (x - y)).polarFactor
    have hW : W ∈ M := star_mem (M.polarFactor_mem (gnsStarAlgHom_mem_gnsVNA τ (x - y)))
    have hW_norm : ‖W‖ ≤ 1 := by
      simpa only [W, norm_star] using norm_polarFactor_le_one (π (x - y))
    let K := WithLp 2 (Fin 2 → H)
    let v : K := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (s * U) ξ else (s * D) ξ
    let w : K := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then t ξ else 0
    let Wdiag : K →L[ℂ] K :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ H)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.piMap (fun _ : Fin 2 ↦ W) ∘L
          (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ H)).toContinuousLinearMap
    have hWdiag_apply (u : K) (i : Fin 2) : (Wdiag u).ofLp i = W (u.ofLp i) := rfl
    have hWdiag_norm : ‖Wdiag‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [one_mul]
      have hsq : ‖Wdiag u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hWdiag_apply]
        have hi : ‖W (u.ofLp i)‖ ≤ ‖u.ofLp i‖ :=
          (W.le_opNorm (u.ofLp i)).trans (mul_le_of_le_one_left (norm_nonneg _) hW_norm)
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hi
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hdiag_v : ⟪(s * U) ξ, W ((s * U) ξ)⟫_ℂ + ⟪(s * D) ξ, W ((s * D) ξ)⟫_ℂ =
        gnsVecState τ (W * π x) := by
      simpa only [hs2] using halmos_dilation_inner τ hτ_tr hs hU hD hW hs_sa hD_sa hD2
    have hdiag_w : ⟪t ξ, W (t ξ)⟫_ℂ = gnsVecState τ (W * π y) := by
      have hmul : W (t ξ) = (W * t) ξ := rfl
      rw [hmul, clm_inner_mul_left, ht_sa]
      change gnsVecState τ (t * (W * t)) = gnsVecState τ (W * π y)
      rw [gnsVecState_tracial τ hτ_tr ht (mul_mem hW ht), mul_assoc, ht2]
    have hl1_eq : (l1Norm τ (x - y) : ℂ) = ⟪v, Wdiag v⟫_ℂ - ⟪w, Wdiag w⟫_ℂ := by
      have hmod : W * π (x - y) = (π (x - y)).modulus := by
        change star (π (x - y)).polarFactor * π (x - y) = (π (x - y)).modulus
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact (π (x - y)).adjoint_polarFactor_comp
      rw [l1Norm_def, complex_eq_ofReal_re_of_nonneg (τ.map_nonneg (CFC.abs_nonneg _)),
        ← gnsVecState_modulus_gnsStarAlgHom τ (x - y), ← hmod, map_sub, mul_sub]
      have hsub_st : gnsVecState τ (W * π x - W * π y) =
          gnsVecState τ (W * π x) - gnsVecState τ (W * π y) := by
        simp only [gnsVecState, sub_apply, inner_sub_right]
      rw [hsub_st, ← hdiag_v, ← hdiag_w]
      have hv_in : ⟪v, Wdiag v⟫_ℂ =
          ⟪(s * U) ξ, W ((s * U) ξ)⟫_ℂ + ⟪(s * D) ξ, W ((s * D) ξ)⟫_ℂ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [v, hWdiag_apply]
      have hw_in : ⟪w, Wdiag w⟫_ℂ = ⟪t ξ, W (t ξ)⟫_ℂ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [w, hWdiag_apply]
      rw [hv_in, hw_in]
    have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
      have h1 : (‖v‖ ^ 2 : ℂ) =
          ⟪(s * U) ξ, (1 : H →L[ℂ] H) ((s * U) ξ)⟫_ℂ +
            ⟪(s * D) ξ, (1 : H →L[ℂ] H) ((s * D) ξ)⟫_ℂ := by
        have hn : (‖v‖ ^ 2 : ℂ) = ⟪v, v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        rw [hn, PiLp.inner_apply, Fin.sum_univ_two]
        simp [v]
      have h2 := halmos_dilation_inner τ hτ_tr hs hU hD (one_mem M) hs_sa hD_sa hD2
      have h1' : (‖v‖ ^ 2 : ℂ) = 1 := by
        rw [h1, h2]
        change gnsVecState τ (1 * (s * s)) = 1
        rw [hs2, one_mul, gnsVecState_gnsStarAlgHom, hτx]
      exact Complex.ofReal_injective (by simpa using h1')
    have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
      have h1 : (‖w‖ ^ 2 : ℂ) = ⟪t ξ, t ξ⟫_ℂ := by
        have hn : (‖w‖ ^ 2 : ℂ) = ⟪w, w⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        rw [hn, PiLp.inner_apply, Fin.sum_univ_two]
        simp [w]
      have h2 : ⟪t ξ, t ξ⟫_ℂ = 1 := by
        rw [clm_inner_mul_left, ht_sa, ht2]
        exact (gnsVecState_gnsStarAlgHom τ y).trans hτy
      rw [h2] at h1
      exact Complex.ofReal_injective (by simpa using h1)
    have hvw_inner : ⟪v, w⟫_ℂ = (fidelity τ x y : ℂ) := by
      have hF := fidelity_eq_inner_polarFactor τ x y
      change (fidelity τ x y : ℂ) = ⟪(s * U) ξ, t ξ⟫_ℂ at hF
      rw [hF, PiLp.inner_apply, Fin.sum_univ_two]
      simp [v, w]
    have hpol : 2 * (⟪v, Wdiag v⟫_ℂ - ⟪w, Wdiag w⟫_ℂ) =
        ⟪v - w, Wdiag (v + w)⟫_ℂ + ⟪v + w, Wdiag (v - w)⟫_ℂ := by
      simp only [inner_sub_left, inner_add_left, map_add, map_sub, inner_add_right, inner_sub_right]
      ring
    have hl1_bound : l1Norm τ (x - y) ≤ ‖v - w‖ * ‖v + w‖ := by
      have hnorm_l1 : l1Norm τ (x - y) = ‖⟪v, Wdiag v⟫_ℂ - ⟪w, Wdiag w⟫_ℂ‖ := by
        rw [← hl1_eq, Complex.norm_real, Real.norm_of_nonneg (l1Norm_nonneg τ _)]
      rw [hnorm_l1]
      have h2 : 2 * ‖⟪v, Wdiag v⟫_ℂ - ⟪w, Wdiag w⟫_ℂ‖ ≤ 2 * (‖v - w‖ * ‖v + w‖) := by
        calc 2 * ‖⟪v, Wdiag v⟫_ℂ - ⟪w, Wdiag w⟫_ℂ‖
          _ = ‖2 * (⟪v, Wdiag v⟫_ℂ - ⟪w, Wdiag w⟫_ℂ)‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ = ‖⟪v - w, Wdiag (v + w)⟫_ℂ + ⟪v + w, Wdiag (v - w)⟫_ℂ‖ := by rw [hpol]
          _ ≤ ‖⟪v - w, Wdiag (v + w)⟫_ℂ‖ + ‖⟪v + w, Wdiag (v - w)⟫_ℂ‖ := norm_add_le _ _
          _ ≤ ‖v - w‖ * ‖Wdiag (v + w)‖ + ‖v + w‖ * ‖Wdiag (v - w)‖ :=
              add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          _ ≤ ‖v - w‖ * (1 * ‖v + w‖) + ‖v + w‖ * (1 * ‖v - w‖) :=
              add_le_add
                (mul_le_mul_of_nonneg_left
                  ((Wdiag.le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right hWdiag_norm (norm_nonneg _)))
                  (norm_nonneg _))
                (mul_le_mul_of_nonneg_left
                  ((Wdiag.le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right hWdiag_norm (norm_nonneg _)))
                  (norm_nonneg _))
          _ = 2 * (‖v - w‖ * ‖v + w‖) := by ring
      linarith
    have hre_vw : RCLike.re ⟪v, w⟫_ℂ = fidelity τ x y := by
      change (⟪v, w⟫_ℂ).re = fidelity τ x y
      rw [hvw_inner, Complex.ofReal_re]
    have hsub_sq : ‖v - w‖ ^ 2 = 2 - 2 * fidelity τ x y := by
      rw [@norm_sub_sq ℂ, hv_norm_sq, hw_norm_sq, hre_vw]; ring
    have hadd_sq : ‖v + w‖ ^ 2 = 2 + 2 * fidelity τ x y := by
      rw [@norm_add_sq ℂ, hv_norm_sq, hw_norm_sq, hre_vw]; ring
    have hsq_l1 : (l1Norm τ (x - y)) ^ 2 ≤ 4 * (1 - (fidelity τ x y) ^ 2) := by
      have h1 : (l1Norm τ (x - y)) ^ 2 ≤ (‖v - w‖ * ‖v + w‖) ^ 2 :=
        sq_le_sq' (by linarith [l1Norm_nonneg τ (x - y), norm_nonneg (v - w), norm_nonneg (v + w)])
          hl1_bound
      rw [mul_pow, hsub_sq, hadd_sq] at h1
      linarith
    exact Real.le_sqrt_of_sq_le (by linarith)

/-! ### Unital Bures Metric Axioms (Farenick–Rahaman, Theorem 2.6) -/

/-- The Bures distance from a density element to itself is `0`. -/
theorem buresDist_self_unital (τ : A →P[ℂ] ℂ) {x : A} (hx : 0 ≤ x) (hτx : τ x = 1) :
    buresDist τ x x = 0 := by
  rw [buresDist_def, fidelity_self_unital τ hx hτx, sub_self, Real.sqrt_zero]

/-- Symmetry of the Bures distance on a unital C*-algebra equipped with a trace. -/
theorem buresDist_comm_unital (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a)) (x y : A) :
    buresDist τ x y = buresDist τ y x := by
  rw [buresDist_def, buresDist_def, fidelity_comm_unital τ hτ_tr]

/-- Coincidence axiom for the Bures distance on a unital C*-algebra equipped with a faithful
trace. -/
theorem buresDist_eq_zero_iff_unital (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a)) (hτ_f : ∀ a, 0 ≤ a → τ a = 0 → a = 0)
    {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) (hτx : τ x = 1) (hτy : τ y = 1) :
    buresDist τ x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact buresDist_self_unital τ hx hτx⟩
  have hF_le : fidelity τ x y ≤ 1 := fidelity_le_one_unital τ hτ_tr hx hy hτx hτy
  have hF_eq : fidelity τ x y = 1 := by
    rw [buresDist_def, Real.sqrt_eq_zero (sub_nonneg.mpr hF_le), sub_eq_zero] at h
    exact h.symm
  have hfvg := (fuchs_van_de_graaf_unital τ hτ_tr hx hy hτx hτy).2
  rw [hF_eq] at hfvg
  have hsq : (1 : ℝ) ^ 2 ≤ 1 - (1 / 4 : ℝ) * (l1Norm τ (x - y)) ^ 2 := by
    have hnn : 0 ≤ 1 - (1 / 4 : ℝ) * (l1Norm τ (x - y)) ^ 2 := by
      by_contra hneg
      push Not at hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hfvg
      linarith
    have hle := sq_le_sq'
      (by linarith [Real.sqrt_nonneg (1 - (1 / 4 : ℝ) * (l1Norm τ (x - y)) ^ 2)]) hfvg
    rwa [Real.sq_sqrt hnn] at hle
  have hl1 : l1Norm τ (x - y) = 0 := by
    have : (l1Norm τ (x - y)) ^ 2 ≤ 0 := by linarith
    nlinarith [l1Norm_nonneg τ (x - y)]
  exact sub_eq_zero.mp ((l1Norm_eq_zero_iff_unital τ hτ_f (x - y)).mp hl1)

/-- Diagonal *-representation of `A` on the 3-fold Hilbert-space direct sum `WithLp 2 (Fin 3 → H)`
induced by a unital *-representation `π`. -/
private noncomputable def diagThreeRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    A →⋆ₐ[ℂ] (WithLp 2 (Fin 3 → H) →L[ℂ] WithLp 2 (Fin 3 → H)) where
  toFun a :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.piMap (fun _ : Fin 3 ↦ π a) ∘L
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ H)).toContinuousLinearMap
  map_one' := by
    ext u i
    change π 1 (u i) = u i
    rw [map_one, one_apply_eq_self]
  map_mul' a b := by
    ext u i
    change π (a * b) (u i) = π a (π b (u i))
    rw [map_mul, mul_apply_eq_comp]
  map_zero' := by ext u i; change π 0 (u i) = 0; simp
  map_add' a b := by
    ext u i
    change π (a + b) (u i) = π a (u i) + π b (u i)
    simp
  commutes' c := by
    ext u i
    change π (algebraMap ℂ A c) (u i) = c • u i
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_apply, one_apply_eq_self]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪π (star a) (u i), v i⟫_ℂ = ⟪u i, π a (v i)⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma diagThreeRep_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) (u : WithLp 2 (Fin 3 → H)) (i : Fin 3) :
    (diagThreeRep π a u).ofLp i = π a (u.ofLp i) := rfl

/-- Triangle inequality for the Bures distance on a unital C*-algebra equipped with a trace
(Farenick–Rahaman 2017), proved via simultaneous Halmos purification in `H^3` and the
Alberti–Uhlmann upper bound. -/
theorem buresDist_triangle_unital (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a))
    {x y z : A} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hτx : τ x = 1) (hτy : τ y = 1) (hτz : τ z = 1) :
    buresDist τ x y ≤ buresDist τ x z + buresDist τ z y := by
  let H := τ.toPositiveLinearMap.GNS
  let π := τ.toPositiveLinearMap.gnsStarAlgHom
  let M := gnsVNA τ
  let ξ := τ.toPositiveLinearMap.gnsVector
  let s := π (CFC.sqrt x)
  let t := π (CFC.sqrt y)
  let r := π (CFC.sqrt z)
  obtain ⟨hs, hs_sa, hs2⟩ := gnsSqrt_facts τ hx
  obtain ⟨ht, ht_sa, ht2⟩ := gnsSqrt_facts τ hy
  obtain ⟨hr, hr_sa, hr2⟩ := gnsSqrt_facts τ hz
  let U₁ := (s * r).polarFactor
  let U₂ := (t * r).polarFactor
  let D₁ := CFC.sqrt (1 - U₁ * star U₁)
  let D₂ := CFC.sqrt (1 - U₂ * star U₂)
  obtain ⟨hU₁, hD₁, hD₁_sa, hD₁2⟩ := gnsDilation_facts τ hs hr
  obtain ⟨hU₂, hD₂, hD₂_sa, hD₂2⟩ := gnsDilation_facts τ ht hr
  let K := WithLp 2 (Fin 3 → H)
  let ρ := diagThreeRep π
  let vx : K := WithLp.toLp 2 fun i : Fin 3 ↦
    if i = 0 then (s * U₁) ξ else if i = 1 then (s * D₁) ξ else 0
  let vy : K := WithLp.toLp 2 fun i : Fin 3 ↦
    if i = 0 then (t * U₂) ξ else if i = 2 then (t * D₂) ξ else 0
  let vz : K := WithLp.toLp 2 fun i : Fin 3 ↦
    if i = 0 then r ξ else 0
  have hvx : ∀ a : A, ⟪vx, ρ a vx⟫_ℂ = τ (x * a) := fun a ↦ by
    have hsum : ⟪vx, ρ a vx⟫_ℂ =
        ⟪(s * U₁) ξ, π a ((s * U₁) ξ)⟫_ℂ + ⟪(s * D₁) ξ, π a ((s * D₁) ξ)⟫_ℂ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [vx, ρ, diagThreeRep_apply]
    rw [hsum, halmos_dilation_inner τ hτ_tr hs hU₁ hD₁ (gnsStarAlgHom_mem_gnsVNA τ a)
      hs_sa hD₁_sa hD₁2, hs2, ← map_mul, gnsVecState_gnsStarAlgHom, hτ_tr a x]
  have hvy : ∀ a : A, ⟪vy, ρ a vy⟫_ℂ = τ (y * a) := fun a ↦ by
    have hsum : ⟪vy, ρ a vy⟫_ℂ =
        ⟪(t * U₂) ξ, π a ((t * U₂) ξ)⟫_ℂ + ⟪(t * D₂) ξ, π a ((t * D₂) ξ)⟫_ℂ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [vy, ρ, diagThreeRep_apply]
    rw [hsum, halmos_dilation_inner τ hτ_tr ht hU₂ hD₂ (gnsStarAlgHom_mem_gnsVNA τ a)
      ht_sa hD₂_sa hD₂2, ht2, ← map_mul, gnsVecState_gnsStarAlgHom, hτ_tr a y]
  have hvx_norm : ‖vx‖ ^ 2 = 1 := by
    have h := hvx 1
    rw [map_one, one_apply_eq_self, mul_one, hτx, inner_self_eq_norm_sq_to_K] at h
    exact Complex.ofReal_injective (by simpa using h)
  have hvy_norm : ‖vy‖ ^ 2 = 1 := by
    have h := hvy 1
    rw [map_one, one_apply_eq_self, mul_one, hτy, inner_self_eq_norm_sq_to_K] at h
    exact Complex.ofReal_injective (by simpa using h)
  have hvz_norm : ‖vz‖ ^ 2 = 1 := by
    have h1 : (‖vz‖ ^ 2 : ℂ) = ⟪r ξ, r ξ⟫_ℂ := by
      have hn : (‖vz‖ ^ 2 : ℂ) = ⟪vz, vz⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [hn, PiLp.inner_apply, Fin.sum_univ_three]
      simp [vz]
    have h2 : ⟪r ξ, r ξ⟫_ℂ = 1 := by
      rw [clm_inner_mul_left, hr_sa, hr2]
      exact (gnsVecState_gnsStarAlgHom τ z).trans hτz
    rw [h2] at h1
    exact Complex.ofReal_injective (by simpa using h1)
  have hvxz : ⟪vx, vz⟫_ℂ = (fidelity τ x z : ℂ) := by
    have hF := fidelity_eq_inner_polarFactor τ x z
    change (fidelity τ x z : ℂ) = ⟪(s * U₁) ξ, r ξ⟫_ℂ at hF
    rw [hF, PiLp.inner_apply, Fin.sum_univ_three]
    simp [vx, vz]
  have hvyz : ⟪vy, vz⟫_ℂ = (fidelity τ y z : ℂ) := by
    have hF := fidelity_eq_inner_polarFactor τ y z
    change (fidelity τ y z : ℂ) = ⟪(t * U₂) ξ, r ξ⟫_ℂ at hF
    rw [hF, PiLp.inner_apply, Fin.sum_univ_three]
    simp [vy, vz]
  have hdist_xz : ‖vx - vz‖ = Real.sqrt 2 * buresDist τ x z := by
    have hsq : ‖vx - vz‖ ^ 2 = (Real.sqrt 2 * buresDist τ x z) ^ 2 := by
      rw [@norm_sub_sq ℂ, hvx_norm, hvz_norm, mul_pow, Real.sq_sqrt (by norm_num),
        buresDist_def, Real.sq_sqrt (sub_nonneg.mpr (fidelity_le_one_unital τ hτ_tr hx hz hτx hτz))]
      have hre : RCLike.re ⟪vx, vz⟫_ℂ = fidelity τ x z := by
        change (⟪vx, vz⟫_ℂ).re = fidelity τ x z
        rw [hvxz, Complex.ofReal_re]
      rw [hre]; ring
    exact le_antisymm
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (buresDist_nonneg τ x z))).mp
        hsq.le)
      ((sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg 2) (buresDist_nonneg τ x z)) (norm_nonneg _)).mp
        hsq.ge)
  have hdist_zy : ‖vz - vy‖ = Real.sqrt 2 * buresDist τ z y := by
    have hsq : ‖vz - vy‖ ^ 2 = (Real.sqrt 2 * buresDist τ z y) ^ 2 := by
      rw [norm_sub_rev, @norm_sub_sq ℂ, hvy_norm, hvz_norm, mul_pow, Real.sq_sqrt (by norm_num),
        buresDist_def, Real.sq_sqrt (sub_nonneg.mpr (fidelity_le_one_unital τ hτ_tr hz hy hτz hτy)),
        fidelity_comm_unital τ hτ_tr (x := z) (y := y)]
      have hre : RCLike.re ⟪vy, vz⟫_ℂ = fidelity τ y z := by
        change (⟪vy, vz⟫_ℂ).re = fidelity τ y z
        rw [hvyz, Complex.ofReal_re]
      rw [hre]; ring
    exact le_antisymm
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (buresDist_nonneg τ z y))).mp
        hsq.le)
      ((sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg 2) (buresDist_nonneg τ z y)) (norm_nonneg _)).mp
        hsq.ge)
  have hdist_xy : Real.sqrt 2 * buresDist τ x y ≤ ‖vx - vy‖ := by
    have hre : RCLike.re ⟪vx, vy⟫_ℂ ≤ fidelity τ x y :=
      (Complex.re_le_norm _).trans (norm_inner_le_fidelity_of_purification τ hτ_tr ρ hx hy hvx hvy)
    have hsq : (Real.sqrt 2 * buresDist τ x y) ^ 2 ≤ ‖vx - vy‖ ^ 2 := by
      rw [@norm_sub_sq ℂ, hvx_norm, hvy_norm, mul_pow, Real.sq_sqrt (by norm_num),
        buresDist_def, Real.sq_sqrt (sub_nonneg.mpr (fidelity_le_one_unital τ hτ_tr hx hy hτx hτy))]
      linarith
    exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg 2) (buresDist_nonneg τ x y))
      (norm_nonneg _)).mp hsq
  have htri : Real.sqrt 2 * buresDist τ x y ≤
      Real.sqrt 2 * (buresDist τ x z + buresDist τ z y) := by
    calc Real.sqrt 2 * buresDist τ x y
      _ ≤ ‖vx - vy‖ := hdist_xy
      _ ≤ ‖vx - vz‖ + ‖vz - vy‖ := norm_sub_le_norm_sub_add_norm_sub vx vz vy
      _ = Real.sqrt 2 * buresDist τ x z + Real.sqrt 2 * buresDist τ z y := by
          rw [hdist_xz, hdist_zy]
      _ = Real.sqrt 2 * (buresDist τ x z + buresDist τ z y) := by ring
  exact le_of_mul_le_mul_left htri (Real.sqrt_pos.mpr (by norm_num))

end UnitalGNS

/-! ### Finite-Dimensional C*-Algebras and Compactness of the Density Space -/

section FiniteDim

/-- Every finite-dimensional (possibly non-unital) C*-algebra admits a two-sided multiplicative
identity. -/
theorem exists_unit_of_finiteDimensional {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A] :
    ∃ e : A, ∀ a : A, e * a = a ∧ a * e = a := by
  let l : Filter A := CStarAlgebra.approximateUnit A
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit A
  have : l.NeBot := hl.neBot
  have : ProperSpace A := FiniteDimensional.proper ℂ A
  have hcomp : IsCompact (Metric.closedBall (0 : A) 1) := isCompact_closedBall 0 1
  have hle : l ≤ Filter.principal (Metric.closedBall (0 : A) 1) :=
    Filter.le_principal_iff.mpr hl.closedBall_mem
  obtain ⟨e, -, he⟩ := hcomp.exists_clusterPt hle
  refine ⟨e, fun a ↦ ⟨?_, ?_⟩⟩
  · have hlim : Filter.Tendsto (fun x : A ↦ x * a) l (𝓝 a) := hl.tendsto_mul_right a
    have hcont : Continuous (fun x : A ↦ x * a) := by fun_prop
    have hne : Filter.NeBot (𝓝 (e * a) ⊓ 𝓝 a) :=
      (Filter.NeBot.map he (fun x : A ↦ x * a)).mono
        (le_inf ((hcont.tendsto e).mono_left inf_le_left) (hlim.mono_left inf_le_right))
    exact eq_of_nhds_neBot hne
  · have hlim : Filter.Tendsto (fun x : A ↦ a * x) l (𝓝 a) := hl.tendsto_mul_left a
    have hcont : Continuous (fun x : A ↦ a * x) := by fun_prop
    have hne : Filter.NeBot (𝓝 (a * e) ⊓ 𝓝 a) :=
      (Filter.NeBot.map he (fun x : A ↦ a * x)).mono
        (le_inf ((hcont.tendsto e).mono_left inf_le_left) (hlim.mono_left inf_le_right))
    exact eq_of_nhds_neBot hne

/-- On a finite-dimensional unital C*-algebra `A` equipped with a faithful trace `τ`, the density
space `{a : A | 0 ≤ a ∧ τ a = 1}` is compact in the Bures metric topology. -/
theorem isCompact_densitySpace_of_finiteDimensional {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (τ : A →P[ℂ] ℂ)
    (hτ_tr : ∀ a b, τ (a * b) = τ (b * a))
    (hτ_f : ∀ a, 0 ≤ a → τ a = 0 → a = 0) :
    let D := {a : A | 0 ≤ a ∧ τ a = 1}
    let m : MetricSpace D :=
      { dist := fun x y ↦ buresDist τ x.1 y.1
        dist_self := fun x ↦ buresDist_self_unital τ x.2.1 x.2.2
        dist_comm := fun x y ↦ buresDist_comm_unital τ hτ_tr x.1 y.1
        dist_triangle := fun x y z ↦
          buresDist_triangle_unital τ hτ_tr x.2.1 z.2.1 y.2.1 x.2.2 z.2.2 y.2.2
        eq_of_dist_eq_zero := fun {x y} h ↦
          Subtype.ext ((buresDist_eq_zero_iff_unital τ hτ_tr hτ_f x.2.1 y.2.1 x.2.2 y.2.2).mp h) }
    @CompactSpace D m.toUniformSpace.toTopologicalSpace := by
  intro D m
  have : ProperSpace A := FiniteDimensional.proper ℂ A
  have hclosed_D : IsClosed D :=
    isClosed_nonneg.inter (isClosed_eq τ.continuous continuous_const)
  have hD_bounded : Bornology.IsBounded D := by
    let S := Metric.sphere (0 : A) 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hl1_cont : Continuous (l1Norm τ) :=
      Complex.continuous_re.comp (τ.continuous.comp CFC.continuous_abs)
    by_cases hS_ne : S.Nonempty
    · obtain ⟨u, huS, hu_min⟩ := hS_comp.exists_isMinOn hS_ne hl1_cont.continuousOn
      have hu_norm : ‖u‖ = 1 := by simpa [S] using huS
      have hu_ne : u ≠ 0 := by intro h; simp [h] at hu_norm
      have hc_pos : 0 < l1Norm τ u :=
        lt_of_le_of_ne (l1Norm_nonneg τ u)
          (Ne.symm (mt (l1Norm_eq_zero_iff_unital τ hτ_f u).mp hu_ne))
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨(l1Norm τ u)⁻¹, fun a ha ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases ha0 : a = 0
      · simp [ha0, inv_nonneg.mpr hc_pos.le]
      · have han : 0 < ‖a‖ := norm_pos_iff.mpr ha0
        have hunit : (‖a‖⁻¹ : ℂ) • a ∈ S := by
          simp [S, norm_smul, inv_mul_cancel₀ han.ne']
        have hmin : l1Norm τ u ≤ l1Norm τ ((‖a‖⁻¹ : ℂ) • a) := hu_min hunit
        rw [l1Norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg han.le,
          l1Norm_of_nonneg τ ha.1, ha.2, Complex.one_re, mul_one] at hmin
        have hmin' : ‖a‖ * l1Norm τ u ≤ 1 := by
          calc ‖a‖ * l1Norm τ u ≤ ‖a‖ * ‖a‖⁻¹ := mul_le_mul_of_nonneg_left hmin han.le
            _ = 1 := mul_inv_cancel₀ han.ne'
        exact (le_inv_mul_iff₀ hc_pos).mpr (by rw [mul_comm] at hmin'; exact hmin') |>.trans_eq
          (mul_one _)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨0, fun a _ ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hpos
      push Not at hpos
      exact hS_ne ⟨(‖a‖⁻¹ : ℂ) • a, by simp [S, norm_smul, inv_mul_cancel₀ hpos.ne']⟩
  have hD_comp : IsCompact D := Metric.isCompact_of_isClosed_isBounded hclosed_D hD_bounded
  have hid_cont : @Continuous D D inferInstance m.toUniformSpace.toTopologicalSpace id := by
    rw [@Metric.continuous_iff D D inferInstance m.toPseudoMetricSpace id]
    intro x ε hε
    let C := ‖(τ : A →L[ℂ] ℂ)‖ + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨(2 * ε ^ 2) / C, by positivity, fun y hy ↦ ?_⟩
    change buresDist τ y.1 x.1 < ε
    have hl1 : l1Norm τ (y.1 - x.1) ≤ C * ‖y.1 - x.1‖ := by
      calc l1Norm τ (y.1 - x.1) ≤ ‖(τ : A →L[ℂ] ℂ)‖ * ‖y.1 - x.1‖ :=
            l1Norm_le_opNorm_mul_norm τ _
        _ ≤ C * ‖y.1 - x.1‖ := by gcongr; linarith
    have hfvg := (fuchs_van_de_graaf_unital τ hτ_tr y.2.1 x.2.1 y.2.2 x.2.2).1
    have hsq : (buresDist τ y.1 x.1) ^ 2 < ε ^ 2 := by
      rw [buresDist_def,
        Real.sq_sqrt (sub_nonneg.mpr (fidelity_le_one_unital τ hτ_tr y.2.1 x.2.1 y.2.2 x.2.2))]
      have hdist_lt : ‖y.1 - x.1‖ < (2 * ε ^ 2) / C := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hy
      have hmul : C * ‖y.1 - x.1‖ < 2 * ε ^ 2 := by
        calc C * ‖y.1 - x.1‖ < C * ((2 * ε ^ 2) / C) := mul_lt_mul_of_pos_left hdist_lt hC_pos
          _ = 2 * ε ^ 2 := mul_div_cancel₀ _ hC_pos.ne'
      linarith
    nlinarith [buresDist_nonneg τ y.1 x.1]
  have hcomp_univ : @IsCompact D m.toUniformSpace.toTopologicalSpace Set.univ := by
    have hD_cs : CompactSpace D := isCompact_iff_compactSpace.mp hD_comp
    have huniv : IsCompact (Set.univ : Set D) := hD_cs.isCompact_univ
    simpa only [Set.image_id] using
      @IsCompact.image D D inferInstance m.toUniformSpace.toTopologicalSpace Set.univ id
        huniv hid_cont
  exact @CompactSpace.mk D m.toUniformSpace.toTopologicalSpace hcomp_univ

end FiniteDim

end Papers.arxiv_2604_02117
