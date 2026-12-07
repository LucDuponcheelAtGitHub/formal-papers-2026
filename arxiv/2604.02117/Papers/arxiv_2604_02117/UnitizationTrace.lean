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

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import TauCeti.Analysis.CStarAlgebra.State.Space

import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# Minimal Unitization, Faithful Traces, and Density Spaces

This file formalizes the non-unital C⋆-algebra unitization preliminaries, extensions of positive
linear functionals and states to the minimal unitization `A⁺¹ = Unitization ℂ A`, faithfulness of
the canonical extension on non-unital C⋆-algebras, and the density-to-state map associated with a
trace.

## Main declarations

* `IsNonUnital`: predicate asserting that a C⋆-algebra has no two-sided unit, with
  `IsNonUnital.nontrivial`.
* `IsTrace`, `IsFaithful`, `IsFaithfulTrace`: traciality and faithfulness predicates for positive
  continuous linear functionals `A →P[ℂ] ℂ`.
* `unitization_abs_inr`, `unitization_sqrt_inr_nonneg`: compatibility of `CFC.abs` and
  `CFC.sqrt` with the canonical embedding `A → A⁺¹`.
* `unitizePCLM`: canonical norm-preserving positive linear extension of `ρ : A →P[ℂ] ℂ` to
  `A⁺¹ →P[ℂ] ℂ`, with uniqueness (`eq_unitizePCLM_of_inr_of_opNorm`), traciality preservation
  (`isTrace_unitizePCLM`), and faithfulness preservation (`isFaithful_unitizePCLM`,
  `isFaithfulTrace_unitizePCLM`).
* `unitizeState`: canonical weak-* continuous extension `WeakDual ℂ A → WeakDual ℂ A⁺¹` mapping
  `TauCeti.stateSpace A` into `TauCeti.stateSpace A⁺¹`.
* `densitySpace`, `densityFunctional`: the density space of a trace and its associated map into
  the state space, proved well-defined (`densityFunctional_mem_stateSpace`), injective
  (`densityFunctional_injective`, `densityFunctional_injOn`), and compatible with unitization
  (`unitizeState_densityFunctional`).

## Source correspondence

Formalizes material from `arXiv:2604.02117v2`:
* Definition `\label{d:unitization}` (positive functional and state extension to the minimal
  unitization): `unitizePCLM`, `opNorm_unitizePCLM`, `eq_unitizePCLM_of_inr_of_opNorm`,
  `unitizeState`, `unitizeState_mem_stateSpace`.
* Definition `\label{d:density-Bures}` (density space): `densitySpace`.
* Lemma `\label{l:unitize-root-abs}`: `Unitization.inr_nonneg_iff`, `Unitization.sqrt_inr`
  (from Mathlib), `unitization_sqrt_inr_nonneg`, `unitization_abs_inr`.
* Proposition `\label{p:faithful}`: `isFaithful_unitizePCLM`, `isFaithfulTrace_unitizePCLM`.
* Proposition `\label{p:density-state-map}`: `densityFunctional`,
  `densityFunctional_mem_stateSpace`, `densityFunctional_injective`, `densityFunctional_injOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter CStarAlgebra
open scoped ComplexOrder CStarAlgebra Topology

namespace Papers.arxiv_2604_02117

section NonUnital

/-- A C⋆-algebra is *non-unital* (genuinely without unit) if it possesses no two-sided
multiplicative identity. -/
def IsNonUnital (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  ¬ ∃ e : A, ∀ a : A, e * a = a ∧ a * e = a

lemma isNonUnital_def (A : Type*) [NonUnitalCStarAlgebra A] :
    IsNonUnital A = ¬ ∃ e : A, ∀ a : A, e * a = a ∧ a * e = a := rfl

lemma isNonUnital_iff (A : Type*) [NonUnitalCStarAlgebra A] :
    IsNonUnital A ↔ ¬ ∃ e : A, ∀ a : A, e * a = a ∧ a * e = a := Iff.rfl

/-- Every C⋆-algebra without a two-sided unit is nontrivial, since `0` is a unit in a subsingleton
algebra. -/
theorem IsNonUnital.nontrivial {A : Type*} [NonUnitalCStarAlgebra A] (hA : IsNonUnital A) :
    Nontrivial A := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hA ⟨0, fun a ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

end NonUnital

section TraceAndFaithful

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- A positive continuous linear functional `τ` on a C⋆-algebra is a *trace* if
`τ (a * b) = τ (b * a)` for all `a, b : A`. -/
def IsTrace (τ : A →P[ℂ] ℂ) : Prop :=
  ∀ a b : A, τ (a * b) = τ (b * a)

lemma isTrace_def (τ : A →P[ℂ] ℂ) :
    IsTrace τ = ∀ a b : A, τ (a * b) = τ (b * a) := rfl

lemma isTrace_iff (τ : A →P[ℂ] ℂ) :
    IsTrace τ ↔ ∀ a b : A, τ (a * b) = τ (b * a) := Iff.rfl

/-- A positive continuous linear functional `ρ` on a C⋆-algebra is *faithful* if it vanishes on no
nonzero nonnegative element. -/
def IsFaithful (ρ : A →P[ℂ] ℂ) : Prop :=
  ∀ a : A, 0 ≤ a → ρ a = 0 → a = 0

lemma isFaithful_def (ρ : A →P[ℂ] ℂ) :
    IsFaithful ρ = ∀ a : A, 0 ≤ a → ρ a = 0 → a = 0 := rfl

lemma isFaithful_iff (ρ : A →P[ℂ] ℂ) :
    IsFaithful ρ ↔ ∀ a : A, 0 ≤ a → ρ a = 0 → a = 0 := Iff.rfl

/-- A faithful positive functional takes strictly positive real part on every nonzero nonnegative
element. -/
theorem IsFaithful.map_re_pos_of_nonneg_of_ne_zero {ρ : A →P[ℂ] ℂ} (hρ : IsFaithful ρ)
    {a : A} (ha : 0 ≤ a) (hne : a ≠ 0) : 0 < (ρ a).re := by
  have hnonneg : 0 ≤ ρ a := ρ.map_nonneg ha
  rw [Complex.le_def] at hnonneg
  rcases hnonneg.1.eq_or_lt with hre | hlt
  · exfalso
    apply hne
    refine hρ a ha ?_
    exact Complex.ext hre.symm hnonneg.2.symm
  · exact hlt

/-- A positive continuous linear functional is a *faithful trace* if it is both a trace and
faithful. -/
def IsFaithfulTrace (τ : A →P[ℂ] ℂ) : Prop :=
  IsTrace τ ∧ IsFaithful τ

lemma isFaithfulTrace_def (τ : A →P[ℂ] ℂ) :
    IsFaithfulTrace τ = (IsTrace τ ∧ IsFaithful τ) := rfl

lemma isFaithfulTrace_iff (τ : A →P[ℂ] ℂ) :
    IsFaithfulTrace τ ↔ IsTrace τ ∧ IsFaithful τ := Iff.rfl

section StarOrdered

variable [StarOrderedRing A]

/-- If `ρ` is faithful and `ρ (star a * a) = 0`, then `a = 0`. -/
theorem IsFaithful.eq_zero_of_star_mul_self {ρ : A →P[ℂ] ℂ} (hρ : IsFaithful ρ)
    {a : A} (h : ρ (star a * a) = 0) : a = 0 :=
  star_mul_self_eq_zero.mp (hρ (star a * a) (star_mul_self_nonneg a) h)

/-- If `ρ` is faithful and `ρ (a * star a) = 0`, then `a = 0`. -/
theorem IsFaithful.eq_zero_of_mul_star_self {ρ : A →P[ℂ] ℂ} (hρ : IsFaithful ρ)
    {a : A} (h : ρ (a * star a) = 0) : a = 0 :=
  mul_star_self_eq_zero.mp (hρ (a * star a) (mul_star_self_nonneg a) h)

/-- On a nontrivial C⋆-algebra, every faithful positive functional is nonzero. -/
theorem IsFaithful.ne_zero_of_nontrivial [Nontrivial A] {ρ : A →P[ℂ] ℂ} (hρ : IsFaithful ρ) :
    ρ ≠ 0 := by
  intro hzero
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  exact ha (hρ.eq_zero_of_star_mul_self (by simp [hzero]))

end StarOrdered

end TraceAndFaithful

section UnitizationOps

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The absolute value in the minimal unitization commutes with the canonical inclusion `A → A⁺¹`.
-/
@[simp, grind =]
lemma unitization_abs_inr (a : A) : CFC.abs (a : A⁺¹) = ((CFC.abs a : A) : A⁺¹) := by
  rw [CFC.abs, CFC.abs, ← Unitization.inr_star, ← Unitization.inr_mul, Unitization.sqrt_inr]

/-- The image of `CFC.sqrt a` in the minimal unitization is nonnegative. -/
lemma unitization_sqrt_inr_nonneg (a : A) : 0 ≤ ((CFC.sqrt a : A) : A⁺¹) :=
  Unitization.inr_nonneg_iff.mpr (CFC.sqrt_nonneg a)

end UnitizationOps

section Unitize

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma opNorm_eq_of_eq_unitizePCLM (ρ : A →P[ℂ] ℂ) (f : A⁺¹ →L[ℂ] ℂ)
    (hf : ∀ x : A⁺¹, f x = ρ x.snd + x.fst * (‖(ρ : A →L[ℂ] ℂ)‖ : ℂ)) :
    ‖f‖ = ‖(ρ : A →L[ℂ] ℂ)‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hl := CStarAlgebra.increasingApproximateUnit A
    have hlim : Tendsto (fun e : A ↦ ρ (x.snd * e + x.fst • e))
        (CStarAlgebra.approximateUnit A) (𝓝 (f x)) := by
      have h1 : Tendsto (fun e : A ↦ ρ (x.snd * e))
          (CStarAlgebra.approximateUnit A) (𝓝 (ρ x.snd)) :=
        (ρ.cont.tendsto x.snd).comp (hl.tendsto_mul_left x.snd)
      have h2 : Tendsto (fun e : A ↦ x.fst * ρ e)
          (CStarAlgebra.approximateUnit A) (𝓝 (x.fst * (‖(ρ : A →L[ℂ] ℂ)‖ : ℂ))) :=
        (ρ.tendsto_nhds_opNorm hl).const_mul x.fst
      rw [hf x]
      exact (h1.add h2).congr fun e ↦ by simp [map_add, map_smul]
    refine le_of_tendsto (hx := hl.neBot) hlim.norm ?_
    filter_upwards [hl.eventually_norm] with e he
    have heq : x.snd * e + x.fst • e = (Unitization.splitMul ℂ A x).snd e := by
      simp [Unitization.splitMul_apply, Algebra.algebraMap_eq_smul_one, add_comm]
    calc
      ‖ρ (x.snd * e + x.fst • e)‖
          = ‖(ρ : A →L[ℂ] ℂ) ((Unitization.splitMul ℂ A x).snd e)‖ := by rw [heq]; rfl
      _ ≤ ‖(ρ : A →L[ℂ] ℂ)‖ * ‖(Unitization.splitMul ℂ A x).snd e‖ :=
        (ρ : A →L[ℂ] ℂ).le_opNorm _
      _ ≤ ‖(ρ : A →L[ℂ] ℂ)‖ * (‖(Unitization.splitMul ℂ A x).snd‖ * ‖e‖) := by
        gcongr
        exact (Unitization.splitMul ℂ A x).snd.le_opNorm e
      _ ≤ ‖(ρ : A →L[ℂ] ℂ)‖ * (‖(Unitization.splitMul ℂ A x).snd‖ * 1) := by
        gcongr
      _ = ‖(ρ : A →L[ℂ] ℂ)‖ * ‖(Unitization.splitMul ℂ A x).snd‖ := by rw [mul_one]
      _ ≤ ‖(ρ : A →L[ℂ] ℂ)‖ * ‖x‖ := by
        gcongr
        rw [Unitization.norm_def, Prod.norm_def]
        exact le_sup_right
  · have h1 := f.le_opNorm (1 : A⁺¹)
    have hf1 : f 1 = (‖(ρ : A →L[ℂ] ℂ)‖ : ℂ) := by simp [hf 1]
    rw [hf1, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_one, mul_one] at h1
    exact h1

/-- The canonical norm-preserving positive linear extension of a positive continuous linear
functional `ρ : A →P[ℂ] ℂ` to the minimal unitization `A⁺¹`. -/
noncomputable def unitizePCLM (ρ : A →P[ℂ] ℂ) : A⁺¹ →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀
    { toFun := fun x ↦ ρ x.snd + x.fst * (‖(ρ : A →L[ℂ] ℂ)‖ : ℂ)
      map_add' := fun x y ↦ by
        simp only [Unitization.snd_add, map_add, Unitization.fst_add, add_mul]
        ring
      map_smul' := fun c x ↦ by
        simp only [Unitization.snd_smul, map_smul, Unitization.fst_smul, smul_eq_mul,
          RingHom.id_apply, mul_add, mul_assoc]
      cont := by fun_prop }
    fun x hx ↦ by
      have hmono : Monotone
          ({ toFun := fun x : A⁺¹ ↦ ρ x.snd + x.fst * (‖(ρ : A →L[ℂ] ℂ)‖ : ℂ)
             map_add' := fun x y ↦ by
               simp only [Unitization.snd_add, map_add, Unitization.fst_add, add_mul]
               ring
             map_smul' := fun c x ↦ by
               simp only [Unitization.snd_smul, map_smul, Unitization.fst_smul, smul_eq_mul,
                 RingHom.id_apply, mul_add, mul_assoc]
             cont := by fun_prop } : A⁺¹ →L[ℂ] ℂ) :=
        ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr <| by
          rw [opNorm_eq_of_eq_unitizePCLM ρ _ (fun _ ↦ rfl)]
          simp
      simpa using hmono hx

@[simp, grind =]
lemma unitizePCLM_apply (ρ : A →P[ℂ] ℂ) (x : A⁺¹) :
    unitizePCLM ρ x = ρ x.snd + x.fst * (‖(ρ : A →L[ℂ] ℂ)‖ : ℂ) := rfl

@[simp 1100, grind =]
lemma unitizePCLM_inr (ρ : A →P[ℂ] ℂ) (a : A) :
    unitizePCLM ρ (a : A⁺¹) = ρ a := by
  simp

@[simp 1100, grind =]
lemma unitizePCLM_inl (ρ : A →P[ℂ] ℂ) (c : ℂ) :
    unitizePCLM ρ (Unitization.inl c) = c * (‖(ρ : A →L[ℂ] ℂ)‖ : ℂ) := by
  simp

@[simp 1100, grind =]
lemma unitizePCLM_one (ρ : A →P[ℂ] ℂ) :
    unitizePCLM ρ 1 = (‖(ρ : A →L[ℂ] ℂ)‖ : ℂ) := by
  simp

@[simp]
lemma opNorm_unitizePCLM (ρ : A →P[ℂ] ℂ) :
    ‖(unitizePCLM ρ : A⁺¹ →L[ℂ] ℂ)‖ = ‖(ρ : A →L[ℂ] ℂ)‖ :=
  opNorm_eq_of_eq_unitizePCLM ρ _ (fun _ ↦ rfl)

/-- Uniqueness of the norm-preserving positive extension of `ρ` to `A⁺¹`: any positive continuous
linear functional on `A⁺¹` extending `ρ` with the same operator norm coincides with
`unitizePCLM ρ`. -/
theorem eq_unitizePCLM_of_inr_of_opNorm {ρ : A →P[ℂ] ℂ} {ψ : A⁺¹ →P[ℂ] ℂ}
    (hinr : ∀ a : A, ψ (a : A⁺¹) = ρ a)
    (hnorm : ‖(ψ : A⁺¹ →L[ℂ] ℂ)‖ = ‖(ρ : A →L[ℂ] ℂ)‖) :
    ψ = unitizePCLM ρ := by
  ext x
  induction x using Unitization.ind with
  | inl_add_inr c a =>
    have h1 : ψ 1 = (‖(ρ : A →L[ℂ] ℂ)‖ : ℂ) := by
      rw [← PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one ψ, hnorm]
    have hinl : Unitization.inl c = c • (1 : A⁺¹) := by
      rw [← Unitization.inl_one, ← Unitization.inl_smul, smul_eq_mul, mul_one]
    rw [map_add, hinl, map_smul, smul_eq_mul, h1, hinr a, unitizePCLM_apply]
    simp [add_comm]

/-- The canonical unitization extension of a trace is a trace on `A⁺¹`. -/
theorem isTrace_unitizePCLM {ρ : A →P[ℂ] ℂ} (hρ : IsTrace ρ) :
    IsTrace (unitizePCLM ρ) := by
  intro x y
  simp only [unitizePCLM_apply, Unitization.snd_mul, Unitization.fst_mul, map_add, map_smul,
    smul_eq_mul, hρ x.snd y.snd]
  ring

/-- The canonical unitization extension of a faithful positive linear functional on a genuinely
non-unital C⋆-algebra is faithful. -/
theorem isFaithful_unitizePCLM {ρ : A →P[ℂ] ℂ} (hA : IsNonUnital A)
    (hρ : IsFaithful ρ) : IsFaithful (unitizePCLM ρ) := by
  have hA_inter : ∀ a : A, unitizePCLM ρ (star (a : A⁺¹) * (a : A⁺¹)) = 0 → a = 0 := by
    intro a ha
    rw [← Unitization.inr_star, ← Unitization.inr_mul, unitizePCLM_inr] at ha
    exact hρ.eq_zero_of_star_mul_self ha
  have hleft_ideal : ∀ w u : A⁺¹,
      unitizePCLM ρ (star u * u) = 0 → unitizePCLM ρ (star (w * u) * (w * u)) = 0 := by
    intro w u hu
    have hrewrite : star (w * u) * (w * u) = star (star w * w * u) * u := by
      simp [star_mul, mul_assoc]
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le (unitizePCLM ρ) (star w * w * u) u
    rw [← hrewrite, hu, norm_zero, mul_zero] at hcs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
  have hN_zero : ∀ z : A⁺¹, unitizePCLM ρ (star z * z) = 0 → z = 0 := by
    intro z hz
    by_contra hzne
    have hzfst : z.fst ≠ 0 := by
      intro hfst
      have hz_inr : z = (z.snd : A⁺¹) := by
        ext
        · simpa using hfst
        · rfl
      rw [hz_inr] at hz hzne
      exact hzne (by simp [hA_inter z.snd hz])
    let x : A⁺¹ := Unitization.inl z.fst⁻¹ * z
    have hxN : unitizePCLM ρ (star x * x) = 0 := hleft_ideal (Unitization.inl z.fst⁻¹) z hz
    let e : A := -x.snd
    have hx_eq : x = 1 - (e : A⁺¹) := by
      ext
      · simp [x, hzfst]
      · simp [e]
    have hright : ∀ b : A, b * e = b := by
      intro b
      have hbx : (b : A⁺¹) * x = ((b - b * e : A) : A⁺¹) := by
        rw [hx_eq, mul_sub, mul_one, ← Unitization.inr_mul, ← Unitization.inr_sub]
      have hbxN : unitizePCLM ρ (star ((b - b * e : A) : A⁺¹) * ((b - b * e : A) : A⁺¹)) = 0 := by
        rw [← hbx]
        exact hleft_ideal (b : A⁺¹) x hxN
      exact (sub_eq_zero.mp (hA_inter (b - b * e) hbxN)).symm
    have he_star : star e = e := by
      have hse : star e * e = star e := hright (star e)
      have hse' : star e * e = e := by
        simpa [star_mul] using congr_arg star hse
      exact hse.symm.trans hse'
    have hleft : ∀ b : A, e * b = b := by
      intro b
      calc
        e * b = star (star b * star e) := by simp [star_mul]
        _ = star (star b * e) := by rw [he_star]
        _ = star (star b) := by rw [hright (star b)]
        _ = b := star_star b
    exact hA ⟨e, fun b ↦ ⟨hleft b, hright b⟩⟩
  intro y hy h0
  have hsqrt : unitizePCLM ρ (star (CFC.sqrt y) * CFC.sqrt y) = 0 := by
    rw [(CFC.sqrt_nonneg y).star_eq, CFC.sqrt_mul_sqrt_self y hy, h0]
  have hsqrt0 : CFC.sqrt y = 0 := hN_zero (CFC.sqrt y) hsqrt
  rw [← CFC.sqrt_mul_sqrt_self y hy, hsqrt0, mul_zero]

/-- The canonical unitization extension of a faithful trace on a genuinely non-unital C⋆-algebra
is a faithful trace on `A⁺¹`. -/
theorem isFaithfulTrace_unitizePCLM {τ : A →P[ℂ] ℂ} (hA : IsNonUnital A)
    (hτ : IsFaithfulTrace τ) : IsFaithfulTrace (unitizePCLM τ) :=
  ⟨isTrace_unitizePCLM hτ.1, isFaithful_unitizePCLM hA hτ.2⟩

end Unitize

section UnitizeState

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The canonical extension of a continuous linear functional `φ : WeakDual ℂ A` to `WeakDual ℂ A⁺¹`
sending `1 ↦ 1`, given by `(c, a) ↦ φ a + c`. On `TauCeti.stateSpace A`, this coincides with the
unique state extension to `A⁺¹`. -/
noncomputable def unitizeState (φ : WeakDual ℂ A) : WeakDual ℂ A⁺¹ :=
  StrongDual.toWeakDual
    { toFun := fun x ↦ φ x.snd + x.fst
      map_add' := fun x y ↦ by
        simp only [Unitization.snd_add, map_add, Unitization.fst_add]
        ring
      map_smul' := fun c x ↦ by
        simp only [Unitization.snd_smul, map_smul, Unitization.fst_smul, smul_eq_mul,
          RingHom.id_apply, mul_add]
      cont := by fun_prop }

@[simp, grind =]
lemma unitizeState_apply (φ : WeakDual ℂ A) (x : A⁺¹) :
    unitizeState φ x = φ x.snd + x.fst := rfl

@[simp 1100, grind =]
lemma unitizeState_inr (φ : WeakDual ℂ A) (a : A) :
    unitizeState φ (a : A⁺¹) = φ a := by
  simp

@[simp 1100, grind =]
lemma unitizeState_one (φ : WeakDual ℂ A) :
    unitizeState φ 1 = 1 := by
  simp

/-- The canonical state extension map `WeakDual ℂ A → WeakDual ℂ A⁺¹` is injective. -/
theorem unitizeState_injective : Function.Injective (unitizeState (A := A)) := by
  intro φ ψ h
  refine DFunLike.ext _ _ fun a ↦ ?_
  have ha := DFunLike.congr_fun h (a : A⁺¹)
  simpa using ha

/-- The canonical state extension map `WeakDual ℂ A → WeakDual ℂ A⁺¹` is weak-* continuous. -/
theorem continuous_unitizeState : Continuous (unitizeState (A := A)) :=
  WeakDual.continuous_of_continuous_eval fun x ↦
    (WeakDual.eval_continuous x.snd).add continuous_const

section StateSpace

variable [PartialOrder A] [StarOrderedRing A]

/-- On a state `φ ∈ TauCeti.stateSpace A`, `unitizeState φ` coincides with the weak-* dual
functional underlying `unitizePCLM`. -/
theorem unitizeState_eq_unitizePCLM {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) :
    unitizeState φ = StrongDual.toWeakDual
      ((unitizePCLM (PositiveContinuousLinearMap.mk₀ (WeakDual.toStrongDual φ)
        (fun _ ↦ TauCeti.map_nonneg_of_mem_stateSpace hφ)) : A⁺¹ →L[ℂ] ℂ)) := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  have hnorm : ‖((PositiveContinuousLinearMap.mk₀ (WeakDual.toStrongDual φ)
      (fun _ ↦ TauCeti.map_nonneg_of_mem_stateSpace hφ) : A →P[ℂ] ℂ) : A →L[ℂ] ℂ)‖ = 1 :=
    TauCeti.norm_toStrongDual_of_mem_stateSpace hφ
  simp only [unitizeState_apply, StrongDual.toWeakDual_apply,
    PositiveContinuousLinearMap.coe_toContinuousLinearMap,
    unitizePCLM_apply, hnorm, Complex.ofReal_one, mul_one]
  rfl

/-- Extending a state of `A` via `unitizeState` yields a state of `A⁺¹`. -/
theorem unitizeState_mem_stateSpace {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) :
    unitizeState φ ∈ TauCeti.stateSpace A⁺¹ := by
  rw [unitizeState_eq_unitizePCLM hφ, PositiveContinuousLinearMap.toWeakDual_mem_stateSpace_iff,
    opNorm_unitizePCLM]
  exact TauCeti.norm_toStrongDual_of_mem_stateSpace hφ

/-- `unitizeState` maps the state space of `A` into the state space of `A⁺¹`. -/
theorem mapsTo_unitizeState_stateSpace :
    Set.MapsTo (unitizeState (A := A)) (TauCeti.stateSpace A) (TauCeti.stateSpace A⁺¹) :=
  fun _ hφ ↦ unitizeState_mem_stateSpace hφ

end StateSpace

end UnitizeState

section DensitySpace

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- The *density space* of a C⋆-algebra `A` with respect to a positive continuous linear functional
`τ : A →P[ℂ] ℂ`: the set of nonnegative elements `a : A` with `τ a = 1`. -/
def densitySpace (τ : A →P[ℂ] ℂ) : Set A :=
  {a : A | 0 ≤ a ∧ τ a = 1}

lemma densitySpace_def (τ : A →P[ℂ] ℂ) :
    densitySpace τ = {a : A | 0 ≤ a ∧ τ a = 1} := rfl

@[simp, grind =]
lemma mem_densitySpace_iff {τ : A →P[ℂ] ℂ} {a : A} :
    a ∈ densitySpace τ ↔ 0 ≤ a ∧ τ a = 1 := Iff.rfl

/-- The continuous linear functional `b ↦ τ (a * b)` associated with an element `a : A` and a
positive continuous linear functional `τ : A →P[ℂ] ℂ`, viewed in `WeakDual ℂ A`. -/
noncomputable def densityFunctional (τ : A →P[ℂ] ℂ) (a : A) : WeakDual ℂ A :=
  StrongDual.toWeakDual ((τ : A →L[ℂ] ℂ).comp (ContinuousLinearMap.mul ℂ A a))

@[simp, grind =]
lemma densityFunctional_apply (τ : A →P[ℂ] ℂ) (a b : A) :
    densityFunctional τ a b = τ (a * b) := rfl

section StarOrdered

variable [StarOrderedRing A]

/-- The canonical inclusion `A → A⁺¹` maps the density space of `τ` into the density space of
`unitizePCLM τ`. -/
theorem inr_mem_densitySpace_unitizePCLM {τ : A →P[ℂ] ℂ} {a : A} (ha : a ∈ densitySpace τ) :
    (a : A⁺¹) ∈ densitySpace (unitizePCLM τ) := by
  simpa [Unitization.inr_nonneg_iff] using ha

/-- For a trace `τ` and any density element `a ∈ densitySpace τ`, the associated functional
`b ↦ τ (a * b)` is a state of `A`. -/
theorem densityFunctional_mem_stateSpace {τ : A →P[ℂ] ℂ} (hτ : IsTrace τ)
    {a : A} (ha : a ∈ densitySpace τ) :
    densityFunctional τ a ∈ TauCeti.stateSpace A := by
  have hpos : ∀ c : A, 0 ≤ c → 0 ≤ densityFunctional τ a c := by
    intro c hc
    have hrew : τ (a * c) = τ (star (CFC.sqrt c * CFC.sqrt a) * (CFC.sqrt c * CFC.sqrt a)) := by
      calc
        τ (a * c) = τ ((CFC.sqrt a * CFC.sqrt a) * (CFC.sqrt c * CFC.sqrt c)) := by
          rw [CFC.sqrt_mul_sqrt_self a ha.1, CFC.sqrt_mul_sqrt_self c hc]
        _ = τ (CFC.sqrt a * (CFC.sqrt a * (CFC.sqrt c * CFC.sqrt c))) := by
          rw [mul_assoc]
        _ = τ ((CFC.sqrt a * (CFC.sqrt c * CFC.sqrt c)) * CFC.sqrt a) :=
          hτ (CFC.sqrt a) (CFC.sqrt a * (CFC.sqrt c * CFC.sqrt c))
        _ = τ ((CFC.sqrt a * CFC.sqrt c) * (CFC.sqrt c * CFC.sqrt a)) := by
          simp only [mul_assoc]
        _ = τ (star (CFC.sqrt c * CFC.sqrt a) * (CFC.sqrt c * CFC.sqrt a)) := by
          rw [star_mul, (CFC.sqrt_nonneg a).star_eq, (CFC.sqrt_nonneg c).star_eq]
    rw [densityFunctional_apply, hrew]
    exact τ.map_nonneg (star_mul_self_nonneg _)
  refine TauCeti.mem_stateSpace_iff.mpr ⟨hpos, ?_⟩
  have hl := CStarAlgebra.increasingApproximateUnit A
  have hlim1 : Tendsto (fun e : A ↦ densityFunctional τ a e)
      (CStarAlgebra.approximateUnit A) (𝓝 (‖WeakDual.toStrongDual (densityFunctional τ a)‖ : ℂ)) :=
    WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hpos
  have hlim2 : Tendsto (fun e : A ↦ densityFunctional τ a e)
      (CStarAlgebra.approximateUnit A) (𝓝 (1 : ℂ)) := by
    rw [← ha.2]
    exact (τ.cont.tendsto a).comp (hl.tendsto_mul_left a)
  have : NeBot (CStarAlgebra.approximateUnit A) := hl.neBot
  have heq : (‖WeakDual.toStrongDual (densityFunctional τ a)‖ : ℂ) = (1 : ℝ) := by
    simpa using tendsto_nhds_unique hlim1 hlim2
  exact Complex.ofReal_injective heq

/-- For a faithful positive functional `τ`, the map `a ↦ (b ↦ τ (a * b))` is injective on all of
`A`. -/
theorem densityFunctional_injective {τ : A →P[ℂ] ℂ} (hτ : IsFaithful τ) :
    Function.Injective (densityFunctional τ) := by
  intro a a' h
  have heval := DFunLike.congr_fun h (star (a - a'))
  simp only [densityFunctional_apply] at heval
  have h0 : τ ((a - a') * star (a - a')) = 0 := by
    rw [sub_mul, map_sub, heval, sub_self]
  exact sub_eq_zero.mp (hτ.eq_zero_of_mul_star_self h0)

/-- For a faithful positive functional `τ`, the density-to-state map is injective on
`densitySpace τ`. -/
theorem densityFunctional_injOn {τ : A →P[ℂ] ℂ} (hτ : IsFaithful τ) :
    Set.InjOn (densityFunctional τ) (densitySpace τ) :=
  (densityFunctional_injective hτ).injOn

/-- Extending the density state of `a ∈ densitySpace τ` to `A⁺¹` via `unitizeState` agrees with
the density state of `(a : A⁺¹)` with respect to `unitizePCLM τ`. -/
theorem unitizeState_densityFunctional {τ : A →P[ℂ] ℂ} {a : A} (ha : a ∈ densitySpace τ) :
    unitizeState (densityFunctional τ a) = densityFunctional (unitizePCLM τ) (a : A⁺¹) := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  have hmul : (a : A⁺¹) * x = ((x.fst • a + a * x.snd : A) : A⁺¹) := by
    ext <;> simp
  simp [hmul, ha.2, add_comm]

end StarOrdered

end DensitySpace

end Papers.arxiv_2604_02117
