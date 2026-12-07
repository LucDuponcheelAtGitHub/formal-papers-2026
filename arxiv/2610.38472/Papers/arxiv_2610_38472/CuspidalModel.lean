module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import Papers.arxiv_2610_38472.CuspidalCharParams
public import Papers.arxiv_2610_38472.GL2CharacterTable
public import TauCeti.RepresentationTheory.CharacterTable.GL2.Cuspidal.Irreducible

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.GL2.ClassFunction
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Explicit Function-Space Cuspidal Model of `GL₂(𝔽_q)`

This module formalizes the explicit function-space cuspidal representation `S_χ` of `GL₂(𝔽_q)`
(`Theorem \ref{cusp}` of `arXiv:2610.38472v3`):

1. **Function space `cuspidalSubspace` (`S_χ`) and dimension**:
   functions `f : K → ℂ` transforming under `𝕂¹` via `f(yx) = f(x) / χ(y)` form a
   `(q - 1)`-dimensional complex vector space whenever `IsCuspidalChar F K χ`, with `f 0 = 0`.
2. **Fourier transform `cuspidalFourier` and Weyl element `gl2Weyl`**:
   the normalized finite-field Fourier transform `-q⁻¹ ∑ y, f(y) ψ(Tr_{K/F}(x^q y))` preserves
   `cuspidalSubspace F K χ` and satisfies Fourier inversion and the Weil relation.
3. **Bruhat construction of `cuspidalFuncRep` and generator formulas**:
   combining the Borel action and `cuspidalFourier` via the Bruhat decomposition gives the
   representation `cuspidalFuncRep` of `GL (Fin 2) F` on `cuspidalSubspace F K χ` satisfying all
   four generator formulas of `Theorem \ref{cusp}`.
4. **Character identification, equivalence, and irreducibility**:
   `(cuspidalFuncRep F K ψ χ hψ).character` agrees with
   `TauCeti.GL2CuspidalVirtualCharacter F K χ ψ`, establishing equivalence with
   `TauCeti.GL2Cuspidal` and irreducibility of `cuspidalFuncRep`.

## Main declarations

* `Papers.arxiv_2610_38472.cuspidalSubspace`,
  `Papers.arxiv_2610_38472.cuspidalEquivOfSection`,
  `Papers.arxiv_2610_38472.cuspidalEquiv`,
  `Papers.arxiv_2610_38472.finrank_cuspidalSubspace`.
* `Papers.arxiv_2610_38472.cuspidalFourier`,
  `Papers.arxiv_2610_38472.gl2Weyl`.
* `Papers.arxiv_2610_38472.cuspidalFuncRep`,
  `Papers.arxiv_2610_38472.cuspidalFuncRep_diag_inv`,
  `Papers.arxiv_2610_38472.cuspidalFuncRep_upperRight`,
  `Papers.arxiv_2610_38472.cuspidalFuncRep_weyl`,
  `Papers.arxiv_2610_38472.cuspidalFuncRep_diag_norm`.
* `Papers.arxiv_2610_38472.character_cuspidalFuncRep`,
  `Papers.arxiv_2610_38472.cuspidalFuncRep_equiv_gl2Cuspidal`,
  `Papers.arxiv_2610_38472.isIrreducible_cuspidalFuncRep`.

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 2.1 (`Theorem \ref{cusp}`, lines 189–198): all definitions, generator actions,
  character formula, equivalence, and irreducibility (established for every prime power `q`,
  strengthening the odd-`q` hypothesis stated in the source text).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_38472

open _root_.Matrix

/-! ### 1. Function Space `S_χ` and Dimension -/

section NormSection

private lemma normUnits_eq_one_of_mem_unitCircle {F K : Type*} [Field F] [Field K] [Algebra F K]
    {u : Kˣ} (hu : u ∈ unitCircleSubgroup F K) : TauCeti.Algebra.normUnits F u = 1 := by
  rw [unitCircleSubgroup_def] at hu; exact MonoidHom.mem_ker.mp hu

private noncomputable def normSection (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] : Fˣ → Kˣ := fun a ↦
  have : Finite K := Module.finite_of_finite F
  (FiniteField.unitsMap_norm_surjective F K a).choose

private lemma normUnits_normSection {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] (a : Fˣ) :
    TauCeti.Algebra.normUnits F (normSection F K a) = a := by
  have : Finite K := Module.finite_of_finite F
  apply Units.ext
  rw [TauCeti.Algebra.coe_normUnits]
  exact congrArg Units.val (FiniteField.unitsMap_norm_surjective F K a).choose_spec

end NormSection

section Subspace

variable (F K : Type*) [Field F] [Field K] [Algebra F K]

/-- Cuspidal function space `S_χ := {f : K → ℂ | ∀ y ∈ 𝕂¹, ∀ x, f (y * x) = f x / χ y}`. -/
def cuspidalSubspace (χ : Kˣ →* ℂˣ) : Submodule ℂ (K → ℂ) where
  carrier :=
    {f : K → ℂ | ∀ y ∈ unitCircleSubgroup F K, ∀ x : K, f ((y : K) * x) = f x / (χ y : ℂ)}
  zero_mem' y _ x := by simp
  add_mem' {f g} hf hg y hy x := by simp only [Pi.add_apply, hf y hy x, hg y hy x, add_div]
  smul_mem' c {f} hf y hy x := by simp only [Pi.smul_apply, smul_eq_mul, hf y hy x, mul_div_assoc]

/-- Definitional characterization of `cuspidalSubspace`. -/
theorem cuspidalSubspace_def (χ : Kˣ →* ℂˣ) :
    (cuspidalSubspace F K χ : Set (K → ℂ)) =
      {f : K → ℂ | ∀ y ∈ unitCircleSubgroup F K, ∀ x : K, f ((y : K) * x) = f x / (χ y : ℂ)} := by
  rw [cuspidalSubspace]; rfl

variable {F K}

/-- Membership in `cuspidalSubspace F K χ`. -/
@[simp, grind =]
theorem mem_cuspidalSubspace_iff {χ : Kˣ →* ℂˣ} {f : K → ℂ} :
    f ∈ cuspidalSubspace F K χ ↔
      ∀ y ∈ unitCircleSubgroup F K, ∀ x : K, f ((y : K) * x) = f x / (χ y : ℂ) := by
  rw [← SetLike.mem_coe, cuspidalSubspace_def]; rfl

/-- Every function in `cuspidalSubspace F K χ` vanishes at `0` when `IsCuspidalChar F K χ`. -/
theorem cuspidalSubspace_apply_zero [Finite F] [Algebra.IsQuadraticExtension F K]
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) {f : K → ℂ}
    (hf : f ∈ cuspidalSubspace F K χ) : f 0 = 0 := by
  obtain ⟨y, hy, hne⟩ := (isCuspidalChar_iff_exists_ne_one χ).mp hχ
  have h0 := hf y hy 0
  rw [mul_zero, eq_div_iff (Units.ne_zero _)] at h0
  have hmul : f 0 * ((χ y : ℂ) - 1) = 0 := by linear_combination h0
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr fun h ↦ hne (Units.ext h))

/-- Linear equivalence `cuspidalSubspace F K χ ≃ₗ[ℂ] (Fˣ → ℂ)` induced by a section `s` of
`TauCeti.Algebra.normUnits F`. -/
noncomputable def cuspidalEquivOfSection [Finite F] [Algebra.IsQuadraticExtension F K]
    {χ : Kˣ →* ℂˣ} (s : Fˣ → Kˣ) (hs : ∀ a : Fˣ, TauCeti.Algebra.normUnits F (s a) = a)
    (hχ : IsCuspidalChar F K χ) : cuspidalSubspace F K χ ≃ₗ[ℂ] (Fˣ → ℂ) where
  toFun f a := f.1 (s a : K)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    ⟨fun x ↦ @dite ℂ (x = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hx ↦
      let u := Units.mk0 x hx
      (χ (u * (s (TauCeti.Algebra.normUnits F u))⁻¹) : ℂ)⁻¹ *
        g (TauCeti.Algebra.normUnits F u), by
      intro y hy x
      by_cases hx : x = 0
      · subst hx; dsimp only; rw [mul_zero, dite_eq_left rfl, zero_div]
      · have hyx : (y : K) * x ≠ 0 := mul_ne_zero y.ne_zero hx
        dsimp only; rw [dite_eq_right hyx, dite_eq_right hx]
        have hu_eq : Units.mk0 ((y : K) * x) hyx = y * Units.mk0 x hx := by ext; rfl
        have ha_eq : TauCeti.Algebra.normUnits F (Units.mk0 ((y : K) * x) hyx) =
            TauCeti.Algebra.normUnits F (Units.mk0 x hx) := by
          rw [hu_eq, map_mul, normUnits_eq_one_of_mem_unitCircle hy, one_mul]
        rw [ha_eq, hu_eq, mul_assoc, MonoidHom.map_mul χ, Units.val_mul, mul_inv, div_eq_mul_inv]
        ring⟩
  left_inv f := by
    ext x; dsimp only
    by_cases hx : x = 0
    · subst hx; rw [dite_eq_left rfl, cuspidalSubspace_apply_zero hχ f.2]
    · rw [dite_eq_right hx]
      let u := Units.mk0 x hx; let a := TauCeti.Algebra.normUnits F u; let y := u * (s a)⁻¹
      have hy : y ∈ unitCircleSubgroup F K := by
        rw [unitCircleSubgroup_def, MonoidHom.mem_ker, map_mul, map_inv, hs a, mul_inv_cancel]
      have hf := f.2 y hy (s a : K)
      rw [show (y : K) * (s a : K) = x by simp [y, u], div_eq_mul_inv] at hf
      simpa [u, a, y, mul_comm] using hf.symm
  right_inv g := by
    ext a; dsimp only
    rw [dite_eq_right (s a).ne_zero, Units.mk0_val, hs a, mul_inv_cancel, map_one,
      Units.val_one, inv_one, one_mul]

/-- Forward evaluation of `cuspidalEquivOfSection`. -/
@[simp]
theorem cuspidalEquivOfSection_apply [Finite F] [Algebra.IsQuadraticExtension F K]
    {χ : Kˣ →* ℂˣ} (s : Fˣ → Kˣ) (hs : ∀ a : Fˣ, TauCeti.Algebra.normUnits F (s a) = a)
    (hχ : IsCuspidalChar F K χ) (f : cuspidalSubspace F K χ) (a : Fˣ) :
    cuspidalEquivOfSection s hs hχ f a = f.1 (s a : K) := by dsimp [cuspidalEquivOfSection]

/-- Evaluation of `(cuspidalEquivOfSection s hs hχ).symm g` at `0`. -/
@[simp]
theorem cuspidalEquivOfSection_symm_apply_zero [Finite F] [Algebra.IsQuadraticExtension F K]
    {χ : Kˣ →* ℂˣ} (s : Fˣ → Kˣ) (hs : ∀ a : Fˣ, TauCeti.Algebra.normUnits F (s a) = a)
    (hχ : IsCuspidalChar F K χ) (g : Fˣ → ℂ) :
    ((cuspidalEquivOfSection s hs hχ).symm g : K → ℂ) 0 = 0 := by
  dsimp [cuspidalEquivOfSection]; exact dite_eq_left rfl

/-- Evaluation of `(cuspidalEquivOfSection s hs hχ).symm g` at a unit `u : Kˣ`. -/
@[simp]
theorem cuspidalEquivOfSection_symm_apply_units [Finite F] [Algebra.IsQuadraticExtension F K]
    {χ : Kˣ →* ℂˣ} (s : Fˣ → Kˣ) (hs : ∀ a : Fˣ, TauCeti.Algebra.normUnits F (s a) = a)
    (hχ : IsCuspidalChar F K χ) (g : Fˣ → ℂ) (u : Kˣ) :
    ((cuspidalEquivOfSection s hs hχ).symm g : K → ℂ) (u : K) =
      (χ (u * (s (TauCeti.Algebra.normUnits F u))⁻¹) : ℂ)⁻¹ *
        g (TauCeti.Algebra.normUnits F u) := by
  dsimp [cuspidalEquivOfSection]; rw [dite_eq_right u.ne_zero, Units.mk0_val]

/-- Canonical linear equivalence `cuspidalSubspace F K χ ≃ₗ[ℂ] (Fˣ → ℂ)` for cuspidal `χ`. -/
noncomputable def cuspidalEquiv [Finite F] [Algebra.IsQuadraticExtension F K]
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) : cuspidalSubspace F K χ ≃ₗ[ℂ] (Fˣ → ℂ) :=
  cuspidalEquivOfSection (normSection F K) normUnits_normSection hχ

/-- `cuspidalSubspace F K χ` is finite-dimensional over `ℂ` whenever `F` is finite and `K / F` is
finite. -/
instance instFiniteDimensionalCuspidalSubspace [Finite F] [Module.Finite F K]
    (χ : Kˣ →* ℂˣ) : FiniteDimensional ℂ (cuspidalSubspace F K χ) :=
  have : Finite K := Module.finite_of_finite F
  inferInstance

/-- Dimension formula `dim_ℂ S_χ = q - 1` for `IsCuspidalChar F K χ`. -/
@[simp]
theorem finrank_cuspidalSubspace [Fintype F] [Algebra.IsQuadraticExtension F K]
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) :
    Module.finrank ℂ (cuspidalSubspace F K χ) = Fintype.card F - 1 := by
  classical
  rw [(cuspidalEquiv hχ).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_units]

end Subspace

/-! ### 2. Finite-Field Fourier Transform, Summations, and Weyl Element -/

section FourierAndWeyl

section AlgebraHelpers

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma trace_algebraMap_mul (c : F) (x : K) :
    Algebra.trace F K (algebraMap F K c * x) = c * Algebra.trace F K x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private lemma norm_algebraMap_mul [Algebra.IsQuadraticExtension F K] (c : F) (x : K) :
    Algebra.norm F (algebraMap F K c * x) = c ^ 2 * Algebra.norm F x := by
  rw [map_mul, Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two]

private lemma norm_neg_one_quad [Algebra.IsQuadraticExtension F K] :
    Algebra.norm F (-1 : K) = 1 := by
  rw [← map_one (algebraMap F K), ← map_neg, Algebra.norm_algebraMap,
    Algebra.IsQuadraticExtension.finrank_eq_two, neg_one_sq]

private lemma pow_card_algebraMap [Fintype F] (c : F) :
    (algebraMap F K c) ^ Fintype.card F = algebraMap F K c := by
  rw [← map_pow, FiniteField.pow_card]

private lemma pow_card_add [Fintype F] (x y : K) :
    (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
  obtain ⟨p, hp, n, hp', hq⟩ := FiniteField.card' F
  have : CharP K p := (RingHom.charP_iff (algebraMap F K) (algebraMap F K).injective p).mp hp
  have : Fact p.Prime := ⟨hp'⟩
  rw [hq]; exact add_pow_char_pow x y p n

end AlgebraHelpers

section QuadraticHelpers

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

private lemma pow_card_pow_card (x : K) :
    (x ^ Fintype.card F) ^ Fintype.card F = x := by
  rw [← Nat.card_eq_fintype_card (α := F)]
  exact TauCeti.FiniteField.pow_natCard_pow_natCard (K := F) x

private lemma trace_frobenius_mul_symm (x y : K) :
    Algebra.trace F K (x ^ Fintype.card F * y) = Algebra.trace F K (y ^ Fintype.card F * x) := by
  apply (algebraMap F K).injective
  rw [← trace_frobenius_mul_add, ← trace_frobenius_mul_add, add_comm, mul_comm y, mul_comm x]

private lemma norm_add_eq (x y : K) :
    Algebra.norm F (x + y) =
      Algebra.norm F x + Algebra.norm F y + Algebra.trace F K (x ^ Fintype.card F * y) := by
  apply (algebraMap F K).injective
  simp only [map_add, algebraMap_norm_eq_pow_succ, ← trace_frobenius_mul_add, pow_succ,
    pow_card_add]
  ring

private lemma trace_frobenius_self (x : K) :
    Algebra.trace F K (x ^ Fintype.card F * x) = 2 * Algebra.norm F x := by
  apply (algebraMap F K).injective
  rw [← trace_frobenius_mul_add, map_mul, map_ofNat, algebraMap_norm_eq_pow_succ, pow_succ]; ring

private lemma unitCircle_pow_card {u : Kˣ} (hu : u ∈ unitCircleSubgroup F K) :
    (u : K) ^ Fintype.card F = ((u⁻¹ : Kˣ) : K) := by
  have h1 : (u : K) ^ Fintype.card F * (u : K) = 1 := by
    rw [← pow_succ, ← Units.val_pow_eq_pow_val, (mem_unitCircleSubgroup_iff).mp hu, Units.val_one]
  exact (eq_inv_of_mul_eq_one_left h1).trans (Units.val_inv_eq_inv_val u).symm

end QuadraticHelpers

private lemma trace_surjective_quad {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] : Function.Surjective (Algebra.trace F K) := by
  let _ := Fintype.ofFinite F
  have hex : ∃ u₀ : K, Algebra.trace F K u₀ ≠ 0 := by
    by_cases h1 : Algebra.trace F K (1 : K) = 0
    · have h2 : (2 : K) = 0 := by
        simpa [algebraMap_trace_eq_add_pow, one_add_one_eq_two] using congrArg (algebraMap F K) h1
      obtain ⟨u₀, hu₀⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F K
      refine ⟨u₀, fun h0 ↦ hu₀ ((TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap
        u₀).mp ?_)⟩
      have hsum : u₀ + u₀ ^ Fintype.card F = 0 := by
        rw [← algebraMap_trace_eq_add_pow, h0, map_zero]
      exact (eq_neg_of_add_eq_zero_right hsum).trans
        (neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul]))
    · exact ⟨1, h1⟩
  obtain ⟨u₀, hu₀⟩ := hex
  intro c
  exact ⟨algebraMap F K (c * (Algebra.trace F K u₀)⁻¹) * u₀, by
    rw [trace_algebraMap_mul, mul_assoc, inv_mul_cancel₀ hu₀, mul_one]⟩

private noncomputable def optionUnitsEquiv (R : Type*) [Field R] : Option Rˣ ≃ R where
  toFun
    | none => 0
    | some u => (u : R)
  invFun x := @dite (Option Rˣ) (x = 0) (Classical.propDecidable _)
    (fun _ ↦ none) (fun hx ↦ some (Units.mk0 x hx))
  left_inv
    | none => by simp
    | some u => by dsimp only; rw [dite_eq_right u.ne_zero, Units.mk0_val]
  right_inv x := by
    by_cases hx : x = 0 <;> simp [hx]

private lemma sum_option_units {R : Type*} [Field R] [Fintype R] [Fintype Rˣ]
    (g : R → ℂ) : ∑ x : R, g x = g 0 + ∑ u : Rˣ, g (u : R) := by
  rw [← Equiv.sum_comp (optionUnitsEquiv R), Fintype.sum_option]; rfl

private noncomputable def unitsProdCircleEquiv (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] :
    Fˣ × unitCircleSubgroup F K ≃ Kˣ where
  toFun p := normSection F K p.1 * p.2.1
  invFun x :=
    (TauCeti.Algebra.normUnits F x,
      ⟨x * (normSection F K (TauCeti.Algebra.normUnits F x))⁻¹, by
        rw [unitCircleSubgroup_def, MonoidHom.mem_ker, map_mul, map_inv, normUnits_normSection,
          mul_inv_cancel]⟩)
  left_inv p := by
    have hn : TauCeti.Algebra.normUnits F (normSection F K p.1 * p.2.1) = p.1 := by
      rw [map_mul, normUnits_normSection, normUnits_eq_one_of_mem_unitCircle p.2.2, mul_one]
    ext
    · exact congrArg Units.val hn
    · simp [hn]
  right_inv x := by simp

private lemma sum_addChar_mul_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (d : F) :
    ∑ a : Fˣ, ψ (d * (a : F)) = if d = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  by_cases hd : d = 0
  · subst hd; simp [Fintype.card_units, Nat.cast_sub Fintype.card_pos]
  · rw [ite_eq_right hd]
    let φ : AddChar F ℂ :=
      { toFun := fun a ↦ ψ (d * a)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun a b ↦ by rw [mul_add, AddChar.map_add_eq_mul] }
    have hφ : φ ≠ 1 := fun h1 ↦ hψ <| by
      ext s; simpa [φ, mul_inv_cancel_left₀ hd] using DFunLike.congr_fun h1 (d⁻¹ * s)
    have h := (sum_option_units (fun a : F ↦ ψ (d * a))).symm.trans
      (AddChar.sum_eq_zero_of_ne_one hφ)
    rw [mul_zero, AddChar.map_zero_eq_one] at h
    exact eq_neg_of_add_eq_zero_right h

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- Normalized finite-field Fourier transform on `cuspidalSubspace F K χ`:
`(cuspidalFourier F K ψ χ f) x = -q⁻¹ * ∑ y : K, f y * ψ (Tr_{K/F}(x^q * y))`. -/
noncomputable def cuspidalFourier (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ) :
    cuspidalSubspace F K χ →ₗ[ℂ] cuspidalSubspace F K χ where
  toFun f :=
    have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite K
    ⟨fun x ↦ -((Fintype.card F : ℂ)⁻¹) *
        ∑ y : K, f.1 y * ψ (Algebra.trace F K (x ^ Fintype.card F * y)), by
      intro u hu x
      have huK : (u : K) ^ Fintype.card F = ((u⁻¹ : Kˣ) : K) := unitCircle_pow_card hu
      have heq : (∑ y : K, f.1 y * ψ (Algebra.trace F K (((u : K) * x) ^ Fintype.card F * y))) =
          (χ u : ℂ)⁻¹ *
            ∑ y : K, f.1 y * ψ (Algebra.trace F K (x ^ Fintype.card F * y)) := by
        rw [← Fintype.sum_bijective _ (Equiv.mulLeft₀ (u : K) u.ne_zero).bijective _ _
          (fun _ ↦ rfl), Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [Equiv.mulLeft₀_apply]
        rw [f.2 u hu y, div_eq_mul_inv, mul_pow, huK, show ((u⁻¹ : Kˣ) : K) *
            x ^ Fintype.card F * ((u : K) * y) = x ^ Fintype.card F * y by
          rw [mul_mul_mul_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]]; ring
      dsimp only; rw [heq, div_eq_mul_inv]; ring⟩
  map_add' f g := Subtype.ext <| funext fun x ↦ by
    have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite K
    change -((Fintype.card F : ℂ)⁻¹) * ∑ y : K, (f.1 y + g.1 y) *
        ψ (Algebra.trace F K (x ^ Fintype.card F * y)) = _
    simp only [add_mul, Finset.sum_add_distrib, mul_add]; rfl
  map_smul' c f := Subtype.ext <| funext fun x ↦ by
    have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite K
    change -((Fintype.card F : ℂ)⁻¹) * ∑ y : K, (c * f.1 y) *
        ψ (Algebra.trace F K (x ^ Fintype.card F * y)) = _
    simp only [mul_assoc, ← Finset.mul_sum, RingHom.id_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul]
    change -((Fintype.card F : ℂ)⁻¹) * (c * _) = c * (-((Fintype.card F : ℂ)⁻¹) * _); ring

/-- Definitional characterization of `cuspidalFourier`. -/
theorem cuspidalFourier_def [Fintype K] (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ)
    (f : cuspidalSubspace F K χ) (x : K) :
    (cuspidalFourier F K ψ χ f : K → ℂ) x =
      -((Fintype.card F : ℂ)⁻¹) *
        ∑ y : K, f.1 y * ψ (Algebra.trace F K (x ^ Fintype.card F * y)) := by
  dsimp [cuspidalFourier]; congr 1
  exact Finset.sum_congr (congrArg (@Finset.univ K) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

/-- Pointwise evaluation of `cuspidalFourier`. -/
@[simp]
theorem cuspidalFourier_apply [Fintype K] {ψ : AddChar F ℂ} {χ : Kˣ →* ℂˣ}
    (f : cuspidalSubspace F K χ) (x : K) :
    (cuspidalFourier F K ψ χ f : K → ℂ) x =
      -((Fintype.card F : ℂ)⁻¹) *
        ∑ y : K, f.1 y * ψ (Algebra.trace F K (x ^ Fintype.card F * y)) :=
  cuspidalFourier_def F K ψ χ f x

end FourierAndWeyl

section WeylElement

variable (F : Type*) [Ring F]

/-- Weyl element `w := !![0, 1; -1, 0] ∈ GL (Fin 2) F`. -/
def gl2Weyl : GL (Fin 2) F where
  val := !![0, 1; -1, 0]
  inv := !![0, -1; 1, 0]
  val_inv := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  inv_val := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp

/-- Definitional expansion of `gl2Weyl`. -/
theorem gl2Weyl_def :
    gl2Weyl F = ⟨!![0, 1; -1, 0], !![0, -1; 1, 0],
      by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp,
      by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp⟩ := by
  rw [gl2Weyl]

/-- Matrix entries of `gl2Weyl F`. -/
@[simp, grind =]
theorem coe_gl2Weyl : (gl2Weyl F : Matrix (Fin 2) (Fin 2) F) = !![0, 1; -1, 0] := by
  rw [gl2Weyl_def]

end WeylElement

/-- `gl2Weyl F * gl2Weyl F = gl2C1 (-1)`. -/
@[simp]
theorem gl2Weyl_mul_self (F : Type*) [Field F] :
    gl2Weyl F * gl2Weyl F = gl2C1 (-1 : Fˣ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### 3. Borel Action, Bruhat Decomposition, and Cuspidal Representation -/

section BruhatConstruction

section BruhatMats

variable {F : Type*} [Field F]

private noncomputable def bruhatLeft (g : GL (Fin 2) F)
    (hc : (g : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) : TauCeti.GL2Borel F :=
  let a := (g : Matrix (Fin 2) (Fin 2) F) 0 0
  let c := Units.mk0 ((g : Matrix (Fin 2) (Fin 2) F) 1 0) hc
  ⟨TauCeti.GL2Borel.mk (-c⁻¹ * Matrix.GeneralLinearGroup.det g) (-c) (-a),
    TauCeti.GL2Borel.mk_mem _ _ _⟩

private noncomputable def bruhatRight (g : GL (Fin 2) F) : TauCeti.GL2Borel F :=
  ⟨TauCeti.GL2Borel.mk 1 1
    (((g : Matrix (Fin 2) (Fin 2) F) 1 0)⁻¹ * (g : Matrix (Fin 2) (Fin 2) F) 1 1),
    TauCeti.GL2Borel.mk_mem _ _ _⟩

private lemma eq_bruhatLeft_mul_weyl_mul_bruhatRight (g : GL (Fin 2) F)
    (hc : (g : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) :
    g = (bruhatLeft g hc : GL (Fin 2) F) * gl2Weyl F * (bruhatRight g : GL (Fin 2) F) := by
  ext i j
  have hΔ : (Matrix.GeneralLinearGroup.det g : F) =
      (g : Matrix (Fin 2) (Fin 2) F) 0 0 * (g : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) F) 0 1 * (g : Matrix (Fin 2) (Fin 2) F) 1 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  rw [Units.val_mul, Units.val_mul]
  fin_cases i <;> fin_cases j <;>
    simp [bruhatLeft, bruhatRight, Matrix.mul_apply, Fin.sum_univ_two, hΔ] <;>
    field_simp [hc]; ring

end BruhatMats

section BorelAction

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

private noncomputable def borelOpFun (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ)
    (g : TauCeti.GL2Borel F) (z : Kˣ) (f : K → ℂ) (x : K) : ℂ :=
  ψ (((((TauCeti.GL2Borel.diag g).2 : Fˣ) : F)⁻¹ *
      ((g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) * Algebra.norm F x) *
    (χ z : ℂ) *
    f (algebraMap F K (((TauCeti.GL2Borel.diag g).2 : Fˣ) : F)⁻¹ * (z : K) * x)

omit [Finite F] [Algebra.IsQuadraticExtension F K] in
private lemma borelOpFun_eq_of_normUnits_eq (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ)
    (g : TauCeti.GL2Borel F) {z₁ z₂ : Kˣ}
    (hz : TauCeti.Algebra.normUnits F z₁ = TauCeti.Algebra.normUnits F z₂)
    {f : K → ℂ} (hf : f ∈ cuspidalSubspace F K χ) (x : K) :
    borelOpFun ψ χ g z₁ f x = borelOpFun ψ χ g z₂ f x := by
  let u : Kˣ := z₁ * z₂⁻¹
  have hu : u ∈ unitCircleSubgroup F K := by
    rw [unitCircleSubgroup_def, MonoidHom.mem_ker, map_mul, map_inv, hz, mul_inv_cancel]
  have harg : (u : K) * (algebraMap F K (((TauCeti.GL2Borel.diag g).2 : Fˣ) : F)⁻¹ *
      (z₂ : K) * x) =
      algebraMap F K (((TauCeti.GL2Borel.diag g).2 : Fˣ) : F)⁻¹ * (z₁ : K) * x := by
    simp only [u, Units.val_mul, Units.val_inv_eq_inv_val]; field_simp [z₂.ne_zero]
  rw [borelOpFun, borelOpFun, ← harg, hf u hu, show z₁ = u * z₂ by simp [u],
    MonoidHom.map_mul χ, Units.val_mul]
  field_simp [Units.ne_zero (χ u)]

omit [Finite F] [Algebra.IsQuadraticExtension F K] in
private lemma borelOpFun_mem (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ) (g : TauCeti.GL2Borel F)
    (z : Kˣ) {f : K → ℂ} (hf : f ∈ cuspidalSubspace F K χ) :
    borelOpFun ψ χ g z f ∈ cuspidalSubspace F K χ := by
  intro u hu x
  have hnorm : Algebra.norm F ((u : K) * x) = Algebra.norm F x := by
    rw [map_mul, ← TauCeti.Algebra.coe_normUnits, normUnits_eq_one_of_mem_unitCircle hu,
      Units.val_one, one_mul]
  rw [borelOpFun, borelOpFun, hnorm, show algebraMap F K
      (((TauCeti.GL2Borel.diag g).2 : Fˣ) : F)⁻¹ * (z : K) * ((u : K) * x) =
      (u : K) * (algebraMap F K (((TauCeti.GL2Borel.diag g).2 : Fˣ) : F)⁻¹ * (z : K) * x) by
    ring, hf u hu]; ring

private noncomputable def borelOp (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ)
    (g : TauCeti.GL2Borel F) : cuspidalSubspace F K χ →ₗ[ℂ] cuspidalSubspace F K χ where
  toFun f :=
    let z := normSection F K ((TauCeti.GL2Borel.diag g).1 * (TauCeti.GL2Borel.diag g).2)
    ⟨borelOpFun ψ χ g z f.1, borelOpFun_mem ψ χ g z f.2⟩
  map_add' f₁ f₂ := by ext x; simp [borelOpFun, mul_add]
  map_smul' c f := by ext x; simp [borelOpFun]; ring

private lemma borelOp_apply_eq (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ)
    (g : TauCeti.GL2Borel F) {z : Kˣ}
    (hz : TauCeti.Algebra.normUnits F z =
      (TauCeti.GL2Borel.diag g).1 * (TauCeti.GL2Borel.diag g).2)
    (f : cuspidalSubspace F K χ) (x : K) :
    (borelOp ψ χ g f : K → ℂ) x = borelOpFun ψ χ g z f.1 x :=
  borelOpFun_eq_of_normUnits_eq ψ χ g ((normUnits_normSection _).trans hz.symm) f.2 x

private lemma borelOp_one (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ) :
    borelOp ψ χ (1 : TauCeti.GL2Borel F) = LinearMap.id := by
  ext f x; rw [borelOp_apply_eq ψ χ 1 (z := (1 : Kˣ)) (by simp) f x, borelOpFun]; simp

private lemma borelOp_mul (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ) (g₁ g₂ : TauCeti.GL2Borel F) :
    borelOp ψ χ (g₁ * g₂) = borelOp ψ χ g₁ ∘ₗ borelOp ψ χ g₂ := by
  ext f x
  let d₁ := (TauCeti.GL2Borel.diag g₁).1; let d₁' := (TauCeti.GL2Borel.diag g₁).2
  let d₂ := (TauCeti.GL2Borel.diag g₂).1; let d₂' := (TauCeti.GL2Borel.diag g₂).2
  let z₁ := normSection F K (d₁ * d₁'); let z₂ := normSection F K (d₂ * d₂')
  have hz₁ : TauCeti.Algebra.normUnits F z₁ = d₁ * d₁' := normUnits_normSection _
  have hz₂ : TauCeti.Algebra.normUnits F z₂ = d₂ * d₂' := normUnits_normSection _
  have hz₁₂ : TauCeti.Algebra.normUnits F (z₁ * z₂) =
      (TauCeti.GL2Borel.diag (g₁ * g₂)).1 * (TauCeti.GL2Borel.diag (g₁ * g₂)).2 := by
    rw [map_mul, hz₁, hz₂, map_mul]; exact mul_mul_mul_comm d₁ d₁' d₂ d₂'
  rw [borelOp_apply_eq ψ χ (g₁ * g₂) hz₁₂ f x, LinearMap.comp_apply,
    borelOp_apply_eq ψ χ g₁ hz₁ _ x]
  dsimp only [borelOpFun]; rw [borelOp_apply_eq ψ χ g₂ hz₂ f _]; dsimp only [borelOpFun]
  have hnorm_y : Algebra.norm F (algebraMap F K (d₁' : F)⁻¹ * (z₁ : K) * x) =
      (d₁' : F)⁻¹ * (d₁ : F) * Algebra.norm F x := by
    rw [mul_assoc, norm_algebraMap_mul, map_mul, ← TauCeti.Algebra.coe_normUnits, hz₁,
      Units.val_mul]; field_simp [d₁'.ne_zero]
  have hd2 : ((TauCeti.GL2Borel.diag (g₁ * g₂)).2 : F) = (d₁' : F) * (d₂' : F) := by
    simp [d₁', d₂']
  have hentry : (((TauCeti.GL2Borel.diag (g₁ * g₂)).2 : Fˣ) : F)⁻¹ *
      (((g₁ * g₂ : TauCeti.GL2Borel F) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 =
      (d₁' : F)⁻¹ * ((g₁ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 +
      (d₂' : F)⁻¹ * ((g₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 *
        ((d₁' : F)⁻¹ * (d₁ : F)) := by
    have hmul01 : (((g₁ * g₂ : TauCeti.GL2Borel F) : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) 0 1 =
        (d₁ : F) * ((g₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 +
        ((g₁ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 * (d₂' : F) := by
      change (((g₁ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        ((g₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 0 1 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.GL2Borel.diag_fst_val,
        TauCeti.GL2Borel.diag_snd_val]
    rw [hd2, hmul01]; field_simp [d₁'.ne_zero, d₂'.ne_zero]; ring
  rw [hnorm_y, show algebraMap F K ((TauCeti.GL2Borel.diag (g₁ * g₂)).2 : F)⁻¹ *
      ((z₁ * z₂ : Kˣ) : K) * x = algebraMap F K (d₂' : F)⁻¹ * (z₂ : K) *
      (algebraMap F K (d₁' : F)⁻¹ * (z₁ : K) * x) by
    rw [hd2, mul_inv, map_mul, Units.val_mul]; ring,
    ← mul_assoc _ _ (Algebra.norm F x), hentry, add_mul, AddChar.map_add_eq_mul,
    MonoidHom.map_mul χ, Units.val_mul]; ring

end BorelAction

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

private lemma cuspidalFourier_comp_borelOp_torus (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ) (α δ : Fˣ) :
    borelOp ψ χ (TauCeti.GL2Borel.torusHom (α, δ)) ∘ₗ cuspidalFourier F K ψ χ =
      cuspidalFourier F K ψ χ ∘ₗ borelOp ψ χ (TauCeti.GL2Borel.torusHom (δ, α)) := by
  have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite K
  ext f x; let z := normSection F K (α * δ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    borelOp_apply_eq ψ χ _ (z := z) (by simp [z, normUnits_normSection]) _ x,
    cuspidalFourier_apply]
  dsimp only [borelOpFun]; rw [cuspidalFourier_apply]
  simp only [TauCeti.GL2Borel.diag_torusHom, TauCeti.GL2Borel.coe_torusHom,
    TauCeti.GL2Borel.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, AddChar.map_zero_eq_one, one_mul]
  have hne : algebraMap F K (α : F) * ((z⁻¹ : Kˣ) : K) ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (algebraMap F K).injective).mpr α.ne_zero) z⁻¹.ne_zero
  conv_rhs => rw [← Fintype.sum_bijective _ (Equiv.mulLeft₀ _ hne).bijective _ _ (fun _ ↦ rfl)]
  have hpow_z : (z : K) ^ Fintype.card F =
      algebraMap F K ((α : F) * (δ : F)) * ((z⁻¹ : Kˣ) : K) := by
    have hzn := algebraMap_norm_eq_pow_succ (F := F) (z : K)
    rw [← TauCeti.Algebra.coe_normUnits, normUnits_normSection, Units.val_mul, pow_succ] at hzn
    rw [Units.val_inv_eq_inv_val]; exact (eq_mul_inv_iff_mul_eq₀ z.ne_zero).mpr hzn.symm
  simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [borelOp_apply_eq ψ χ _ (z := z) (by simp [z, normUnits_normSection, mul_comm]) f _]
  dsimp only [borelOpFun]
  simp only [TauCeti.GL2Borel.diag_torusHom, TauCeti.GL2Borel.coe_torusHom,
    TauCeti.GL2Borel.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, AddChar.map_zero_eq_one, one_mul, Equiv.mulLeft₀_apply]
  rw [show algebraMap F K (α : F)⁻¹ * (z : K) * (algebraMap F K (α : F) * ((z⁻¹ : Kˣ) : K) * y) =
      y by rw [map_inv₀, Units.val_inv_eq_inv_val]; field_simp [
        (map_ne_zero_iff _ (algebraMap F K).injective).mpr α.ne_zero, z.ne_zero],
    show (algebraMap F K (δ : F)⁻¹ * (z : K) * x) ^ Fintype.card F * y =
      x ^ Fintype.card F * (algebraMap F K (α : F) * ((z⁻¹ : Kˣ) : K) * y) by
      rw [mul_pow, mul_pow, pow_card_algebraMap, hpow_z, map_mul, map_inv₀]
      field_simp [(map_ne_zero_iff _ (algebraMap F K).injective).mpr δ.ne_zero]]; ring

private noncomputable def cuspOp (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ) (g : GL (Fin 2) F) :
    cuspidalSubspace F K χ →ₗ[ℂ] cuspidalSubspace F K χ :=
  @dite (cuspidalSubspace F K χ →ₗ[ℂ] cuspidalSubspace F K χ)
    ((g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (Classical.propDecidable _)
    (fun h ↦ borelOp ψ χ ⟨g, TauCeti.GL2Borel.mem_iff.mpr h⟩)
    (fun hc ↦ borelOp ψ χ (bruhatLeft g hc) ∘ₗ cuspidalFourier F K ψ χ ∘ₗ
      borelOp ψ χ (bruhatRight g))

private lemma cuspOp_of_mem_borel (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ) (g : TauCeti.GL2Borel F) :
    cuspOp ψ χ (g : GL (Fin 2) F) = borelOp ψ χ g := by
  dsimp only [cuspOp]; exact dite_eq_left (TauCeti.GL2Borel.apply_one_zero g)

private lemma cuspOp_eq_of_eq_mul_weyl_mul (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ)
    {g : GL (Fin 2) F} (b₁ b₂ : TauCeti.GL2Borel F)
    (hg : g = (b₁ : GL (Fin 2) F) * gl2Weyl F * (b₂ : GL (Fin 2) F)) :
    (g : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 ∧
      cuspOp ψ χ g = borelOp ψ χ b₁ ∘ₗ cuspidalFourier F K ψ χ ∘ₗ borelOp ψ χ b₂ := by
  have hc : (g : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := by
    rw [hg, Units.val_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [coe_gl2Weyl, TauCeti.GL2Borel.apply_one_zero, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, mul_zero, add_zero, zero_add]
    rw [← TauCeti.GL2Borel.diag_snd_val, ← TauCeti.GL2Borel.diag_fst_val]
    exact mul_ne_zero (mul_ne_zero (TauCeti.GL2Borel.diag b₁).2.ne_zero (by norm_num))
      (TauCeti.GL2Borel.diag b₂).1.ne_zero
  refine ⟨hc, ?_⟩
  dsimp only [cuspOp]; rw [dite_eq_right hc]
  let b₀ := bruhatLeft g hc; let u₀ := bruhatRight g
  have hbru : (b₀ : GL (Fin 2) F) * gl2Weyl F * (u₀ : GL (Fin 2) F) =
      (b₁ : GL (Fin 2) F) * gl2Weyl F * (b₂ : GL (Fin 2) F) :=
    (eq_bruhatLeft_mul_weyl_mul_bruhatRight g hc).symm.trans hg
  let L : TauCeti.GL2Borel F := b₀⁻¹ * b₁; let R : TauCeti.GL2Borel F := u₀ * b₂⁻¹
  have hLw : (L : GL (Fin 2) F) * gl2Weyl F = gl2Weyl F * (R : GL (Fin 2) F) := by
    simpa [L, R, mul_assoc] using
      (congrArg (fun M ↦ (b₀⁻¹ : GL (Fin 2) F) * M * (b₂⁻¹ : GL (Fin 2) F)) hbru).symm
  have entry : ∀ i j : Fin 2, (((L : GL (Fin 2) F) * gl2Weyl F : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) i j =
      ((gl2Weyl F * (R : GL (Fin 2) F) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j :=
    fun i j ↦ congrArg (fun M : GL (Fin 2) F ↦ (M : Matrix (Fin 2) (Fin 2) F) i j) hLw
  have hL01 : ((L : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
    have h00 := entry 0 0; simp only [Units.val_mul, coe_gl2Weyl, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      zero_mul, TauCeti.GL2Borel.apply_one_zero, mul_neg, mul_one, zero_add] at h00
    exact neg_eq_zero.mp h00
  have hR01 : ((R : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
    have h11 := entry 1 1; simp only [Units.val_mul, coe_gl2Weyl, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      zero_mul, add_zero, mul_one, neg_one_mul, TauCeti.GL2Borel.apply_one_zero] at h11
    exact neg_eq_zero.mp h11.symm
  have hLdiag : (TauCeti.GL2Borel.diag L).swap = TauCeti.GL2Borel.diag R := by
    have h01 := entry 0 1; have h10 := entry 1 0
    simp only [Units.val_mul, coe_gl2Weyl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, mul_neg,
      mul_one, one_mul, neg_one_mul, TauCeti.GL2Borel.apply_one_zero] at h01 h10
    ext
    · rw [Prod.fst_swap, TauCeti.GL2Borel.diag_snd_val, TauCeti.GL2Borel.diag_fst_val]
      exact neg_inj.mp h10
    · rw [Prod.snd_swap, TauCeti.GL2Borel.diag_fst_val, TauCeti.GL2Borel.diag_snd_val]; exact h01
  have hcomm : borelOp ψ χ L ∘ₗ cuspidalFourier F K ψ χ =
      cuspidalFourier F K ψ χ ∘ₗ borelOp ψ χ R := by
    rw [show L = TauCeti.GL2Borel.torusHom (TauCeti.GL2Borel.diag L) by
        simpa [hL01] using TauCeti.GL2Borel.eq_torusHom_mul_unipotentHom L,
      show R = TauCeti.GL2Borel.torusHom (TauCeti.GL2Borel.diag L).swap by
        simpa [hR01, ← hLdiag] using TauCeti.GL2Borel.eq_torusHom_mul_unipotentHom R]
    exact cuspidalFourier_comp_borelOp_torus ψ χ _ _
  change borelOp ψ χ b₀ ∘ₗ cuspidalFourier F K ψ χ ∘ₗ borelOp ψ χ u₀ =
    borelOp ψ χ b₁ ∘ₗ cuspidalFourier F K ψ χ ∘ₗ borelOp ψ χ b₂
  rw [show b₁ = b₀ * L by simp [L], show u₀ = R * b₂ by simp [R],
    borelOp_mul ψ χ b₀ L, borelOp_mul ψ χ R b₂]
  simpa only [LinearMap.comp_assoc] using
    congrArg (fun T ↦ borelOp ψ χ b₀ ∘ₗ T ∘ₗ borelOp ψ χ b₂) hcomm.symm

private lemma cuspidalFourier_comp_cuspidalFourier {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (χ : Kˣ →* ℂˣ) :
    cuspidalFourier F K ψ χ ∘ₗ cuspidalFourier F K ψ χ =
      borelOp ψ χ (TauCeti.GL2Borel.torusHom ((-1 : Fˣ), (-1 : Fˣ))) := by
  classical
  have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite K
  ext f x; rw [LinearMap.comp_apply, cuspidalFourier_apply]
  let c1 := TauCeti.GL2Borel.torusHom ((-1 : Fˣ), (-1 : Fˣ))
  have hz : TauCeti.Algebra.normUnits F (-1 : Kˣ) =
      (TauCeti.GL2Borel.diag c1).1 * (TauCeti.GL2Borel.diag c1).2 := by
    ext; simp [c1, TauCeti.Algebra.coe_normUnits, norm_neg_one_quad]
  rw [borelOp_apply_eq ψ χ c1 hz f x]; dsimp only [borelOpFun]
  simp only [c1, TauCeti.GL2Borel.diag_torusHom, TauCeti.GL2Borel.coe_torusHom,
    TauCeti.GL2Borel.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, AddChar.map_zero_eq_one, one_mul, Units.val_neg, Units.val_one,
    inv_neg, inv_one, map_neg, map_one, neg_mul, neg_neg]
  have hneg : (-1 : Kˣ) ∈ unitCircleSubgroup F K := by
    rw [unitCircleSubgroup_def, MonoidHom.mem_ker]
    ext; simp [TauCeti.Algebra.coe_normUnits, norm_neg_one_quad]
  have hχ2 : (χ (-1 : Kˣ) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, neg_one_sq, map_one, Units.val_one]
  rw [show (χ (-1 : Kˣ) : ℂ) * f.1 x = f.1 (-x) by
    simpa [div_eq_mul_inv, inv_eq_of_mul_eq_one_right (by simpa [sq] using hχ2), mul_comm]
      using (f.2 (-1 : Kˣ) hneg x).symm]
  have hsum_eq : (∑ y : K, (cuspidalFourier F K ψ χ f : K → ℂ) y *
      ψ (Algebra.trace F K (x ^ Fintype.card F * y))) =
      -((Fintype.card F : ℂ)⁻¹) * ∑ z : K, f.1 z *
        ∑ y : K, ψ (Algebra.trace F K ((z + x) ^ Fintype.card F * y)) := by
    simp only [cuspidalFourier_apply, mul_assoc, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [trace_frobenius_mul_symm y z, pow_card_add, add_mul, (Algebra.trace F K).map_add,
      AddChar.map_add_eq_mul]
  have hinner : ∀ z : K, (∑ y : K, ψ (Algebra.trace F K ((z + x) ^ Fintype.card F * y))) =
      if z = -x then (Fintype.card F : ℂ) ^ 2 else 0 := fun z ↦ by
    split_ifs with hzx
    · subst hzx
      simp only [neg_add_cancel, zero_pow Fintype.card_ne_zero, zero_mul, map_zero,
        AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← Nat.card_eq_fintype_card (α := K), natCard_quadratic_eq_sq F K]; push_cast; rfl
    · have hne0 : (z + x) ^ Fintype.card F ≠ 0 :=
        pow_ne_zero _ (mt eq_neg_of_add_eq_zero_left hzx)
      let φ : AddChar K ℂ :=
        { toFun := fun y ↦ ψ (Algebra.trace F K ((z + x) ^ Fintype.card F * y))
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun y₁ y₂ ↦ by rw [mul_add, map_add, AddChar.map_add_eq_mul] }
      have hφ : φ ≠ 1 := fun h1 ↦ hψ <| by
        ext c; obtain ⟨u, rfl⟩ := trace_surjective_quad (F := F) (K := K) c
        simpa [φ, mul_inv_cancel_left₀ hne0] using
          DFunLike.congr_fun h1 (((z + x) ^ Fintype.card F)⁻¹ * u)
      exact AddChar.sum_eq_zero_of_ne_one hφ
  rw [hsum_eq]
  simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

private lemma sum_addChar_mul_norm [Fintype K] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {t : F}
    (ht : t ≠ 0) :
    ∑ u : K, ψ (t * Algebra.norm F u) = -(Fintype.card F : ℂ) := by
  classical
  rw [sum_option_units, Algebra.norm_zero, mul_zero, AddChar.map_zero_eq_one,
    ← Equiv.sum_comp (unitsProdCircleEquiv F K), Fintype.sum_prod_type]
  have hnorm_p : ∀ (a : Fˣ) (u : unitCircleSubgroup F K),
      Algebra.norm F ((unitsProdCircleEquiv F K (a, u) : Kˣ) : K) = (a : F) := fun a u ↦ by
    rw [← TauCeti.Algebra.coe_normUnits]
    simp [unitsProdCircleEquiv, normUnits_normSection, normUnits_eq_one_of_mem_unitCircle u.2]
  have hinner : ∀ a : Fˣ, (∑ u : unitCircleSubgroup F K,
      ψ (t * Algebra.norm F ((unitsProdCircleEquiv F K (a, u) : Kˣ) : K))) =
      ((Fintype.card F : ℂ) + 1) * ψ (t * (a : F)) := fun a ↦ by
    simp only [hnorm_p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, natCard_unitCircleSubgroup]; push_cast; rfl
  simp_rw [hinner, ← Finset.mul_sum, sum_addChar_mul_units hψ t, ite_eq_right ht]; ring

private lemma cuspidalFourier_comp_unipotent_comp_cuspidalFourier
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : Kˣ →* ℂˣ) {t : F} (ht : t ≠ 0) :
    cuspidalFourier F K ψ χ ∘ₗ
        borelOp ψ χ (TauCeti.GL2Borel.unipotentHom t) ∘ₗ cuspidalFourier F K ψ χ =
      borelOp ψ χ ⟨TauCeti.GL2Borel.mk (-(Units.mk0 t ht)⁻¹) (-Units.mk0 t ht) 1,
          TauCeti.GL2Borel.mk_mem _ _ _⟩ ∘ₗ cuspidalFourier F K ψ χ ∘ₗ
        borelOp ψ χ (TauCeti.GL2Borel.unipotentHom (-t⁻¹)) := by
  have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite K
  let tu := Units.mk0 t ht
  let bL : TauCeti.GL2Borel F := ⟨TauCeti.GL2Borel.mk (-tu⁻¹) (-tu) 1,
    TauCeti.GL2Borel.mk_mem _ _ _⟩
  ext f x; simp only [LinearMap.comp_apply, cuspidalFourier_apply]
  have hzU : ∀ s : F, TauCeti.Algebra.normUnits F (1 : Kˣ) =
      (TauCeti.GL2Borel.diag (TauCeti.GL2Borel.unipotentHom s)).1 *
      (TauCeti.GL2Borel.diag (TauCeti.GL2Borel.unipotentHom s)).2 := fun s ↦ by simp
  have hLHS : (∑ y : K, (borelOp ψ χ (TauCeti.GL2Borel.unipotentHom t)
      (cuspidalFourier F K ψ χ f) : K → ℂ) y *
        ψ (Algebra.trace F K (x ^ Fintype.card F * y))) =
      -((Fintype.card F : ℂ)⁻¹) * ∑ v : K, f.1 v * ∑ y : K,
        ψ (t * Algebra.norm F y + Algebra.trace F K ((x + v) ^ Fintype.card F * y)) := by
    have hterm : ∀ y : K, (borelOp ψ χ (TauCeti.GL2Borel.unipotentHom t)
        (cuspidalFourier F K ψ χ f) : K → ℂ) y *
        ψ (Algebra.trace F K (x ^ Fintype.card F * y)) = -((Fintype.card F : ℂ)⁻¹) *
        ∑ v : K, f.1 v *
          ψ (t * Algebra.norm F y + Algebra.trace F K ((x + v) ^ Fintype.card F * y)) := by
      intro y; rw [borelOp_apply_eq ψ χ _ (hzU t) _ y]; dsimp only [borelOpFun]
      rw [cuspidalFourier_apply]
      simp only [TauCeti.GL2Borel.diag_unipotentHom, Prod.snd_one,
        TauCeti.GL2Borel.coe_unipotentHom, Matrix.GeneralLinearGroup.upperRightHom_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, inv_one,
        one_mul, mul_one, map_one, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [trace_frobenius_mul_symm y v, pow_card_add, add_mul, (Algebra.trace F K).map_add,
        AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun v _ ↦ by rw [Finset.mul_sum]
  have hgauss : ∀ w : K, (∑ y : K, ψ (t * Algebra.norm F y +
      Algebra.trace F K (w ^ Fintype.card F * y))) =
      -(Fintype.card F : ℂ) * ψ (-t⁻¹ * Algebra.norm F w) := fun w ↦ by
    rw [← Fintype.sum_bijective _ (Equiv.addRight (algebraMap F K (-t⁻¹) * w)).bijective _ _
      (fun _ ↦ rfl)]
    have hexp : ∀ u : K,
        t * Algebra.norm F (u + algebraMap F K (-t⁻¹) * w) +
          Algebra.trace F K (w ^ Fintype.card F * (u + algebraMap F K (-t⁻¹) * w)) =
        t * Algebra.norm F u + -t⁻¹ * Algebra.norm F w := fun u ↦ by
      have hnorm : Algebra.norm F (u + algebraMap F K (-t⁻¹) * w) =
          Algebra.norm F u + (-t⁻¹) ^ 2 * Algebra.norm F w +
          (-t⁻¹) * Algebra.trace F K (w ^ Fintype.card F * u) := by
        rw [norm_add_eq, norm_algebraMap_mul, trace_frobenius_mul_symm u, mul_pow,
          pow_card_algebraMap, mul_assoc, trace_algebraMap_mul]
      have htr : Algebra.trace F K (w ^ Fintype.card F * (u + algebraMap F K (-t⁻¹) * w)) =
          Algebra.trace F K (w ^ Fintype.card F * u) + (-t⁻¹) * (2 * Algebra.norm F w) := by
        rw [mul_add, (Algebra.trace F K).map_add, mul_left_comm, trace_algebraMap_mul,
          trace_frobenius_self]
      rw [hnorm, htr]; field_simp [ht]; ring
    simp only [Equiv.coe_addRight, hexp, AddChar.map_add_eq_mul]
    rw [← Finset.sum_mul, sum_addChar_mul_norm hψ ht]
  rw [hLHS]; simp_rw [hgauss]
  rw [borelOp_apply_eq ψ χ bL (z := (1 : Kˣ)) (by simp [bL]) _ x]
  dsimp only [borelOpFun]; rw [cuspidalFourier_apply]
  have hRHS_term : ∀ v : K, (borelOp ψ χ (TauCeti.GL2Borel.unipotentHom (-t⁻¹)) f : K → ℂ) v =
      ψ (-t⁻¹ * Algebra.norm F v) * f.1 v := fun v ↦ by
    rw [borelOp_apply_eq ψ χ _ (hzU (-t⁻¹)) f v]; dsimp only [borelOpFun]
    simp [TauCeti.GL2Borel.coe_unipotentHom, Matrix.GeneralLinearGroup.upperRightHom_apply]
  simp_rw [hRHS_term]
  rw [show (((TauCeti.GL2Borel.diag bL).2 : Fˣ) : F)⁻¹ *
      ((bL : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = -t⁻¹ by simp [bL, tu],
    show algebraMap F K (((TauCeti.GL2Borel.diag bL).2 : Fˣ) : F)⁻¹ *
      ((1 : Kˣ) : K) * x = algebraMap F K (-t⁻¹) * x by simp [bL, tu],
    map_one, Units.val_one, mul_one]
  have hsum_match : (∑ v : K, f.1 v * (-(Fintype.card F : ℂ) *
      ψ (-t⁻¹ * Algebra.norm F (x + v)))) =
      -(Fintype.card F : ℂ) * (ψ (-t⁻¹ * Algebra.norm F x) *
        ∑ v : K, ψ (-t⁻¹ * Algebra.norm F v) * f.1 v *
          ψ (Algebra.trace F K ((algebraMap F K (-t⁻¹) * x) ^ Fintype.card F * v))) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [norm_add_eq, mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      mul_pow, pow_card_algebraMap, mul_assoc (algebraMap F K (-t⁻¹)), trace_algebraMap_mul]; ring
  rw [hsum_match]; field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

private lemma cuspOp_one (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ) :
    cuspOp ψ χ (1 : GL (Fin 2) F) = LinearMap.id := by
  change cuspOp ψ χ ((1 : TauCeti.GL2Borel F) : GL (Fin 2) F) = LinearMap.id
  rw [cuspOp_of_mem_borel, borelOp_one]

private lemma cuspOp_mul {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : Kˣ →* ℂˣ)
    (g₁ g₂ : GL (Fin 2) F) :
    cuspOp ψ χ (g₁ * g₂) = cuspOp ψ χ g₁ ∘ₗ cuspOp ψ χ g₂ := by
  by_cases h1 : (g₁ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 <;>
    by_cases h2 : (g₂ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
  · let b₁ : TauCeti.GL2Borel F := ⟨g₁, TauCeti.GL2Borel.mem_iff.mpr h1⟩
    let b₂ : TauCeti.GL2Borel F := ⟨g₂, TauCeti.GL2Borel.mem_iff.mpr h2⟩
    change cuspOp ψ χ ((b₁ * b₂ : TauCeti.GL2Borel F) : GL (Fin 2) F) =
      cuspOp ψ χ (b₁ : GL (Fin 2) F) ∘ₗ cuspOp ψ χ (b₂ : GL (Fin 2) F)
    rw [cuspOp_of_mem_borel, cuspOp_of_mem_borel, cuspOp_of_mem_borel, borelOp_mul]
  · let b₁ : TauCeti.GL2Borel F := ⟨g₁, TauCeti.GL2Borel.mem_iff.mpr h1⟩
    let l₂ := bruhatLeft g₂ h2; let r₂ := bruhatRight g₂
    have hg2 := eq_bruhatLeft_mul_weyl_mul_bruhatRight g₂ h2
    have hmul : g₁ * g₂ = ((b₁ * l₂ : TauCeti.GL2Borel F) : GL (Fin 2) F) *
        gl2Weyl F * (r₂ : GL (Fin 2) F) := by
      rw [hg2, Subgroup.coe_mul]; simp only [mul_assoc]; rfl
    rw [(cuspOp_eq_of_eq_mul_weyl_mul ψ χ (b₁ * l₂) r₂ hmul).2, cuspOp_of_mem_borel ψ χ b₁,
      (cuspOp_eq_of_eq_mul_weyl_mul ψ χ l₂ r₂ hg2).2, borelOp_mul]; rfl
  · let l₁ := bruhatLeft g₁ h1; let r₁ := bruhatRight g₁
    let b₂ : TauCeti.GL2Borel F := ⟨g₂, TauCeti.GL2Borel.mem_iff.mpr h2⟩
    have hg1 := eq_bruhatLeft_mul_weyl_mul_bruhatRight g₁ h1
    have hmul : g₁ * g₂ = (l₁ : GL (Fin 2) F) * gl2Weyl F *
        ((r₁ * b₂ : TauCeti.GL2Borel F) : GL (Fin 2) F) := by
      rw [hg1, Subgroup.coe_mul]; simp only [mul_assoc]; rfl
    rw [(cuspOp_eq_of_eq_mul_weyl_mul ψ χ l₁ (r₁ * b₂) hmul).2,
      (cuspOp_eq_of_eq_mul_weyl_mul ψ χ l₁ r₁ hg1).2, cuspOp_of_mem_borel ψ χ b₂, borelOp_mul]
    rfl
  · let l₁ := bruhatLeft g₁ h1; let r₁ := bruhatRight g₁
    let l₂ := bruhatLeft g₂ h2; let r₂ := bruhatRight g₂
    have hg1 := eq_bruhatLeft_mul_weyl_mul_bruhatRight g₁ h1
    have hg2 := eq_bruhatLeft_mul_weyl_mul_bruhatRight g₂ h2
    let m := r₁ * l₂; let D := TauCeti.GL2Borel.torusHom (TauCeti.GL2Borel.diag m)
    let D' := TauCeti.GL2Borel.torusHom (TauCeti.GL2Borel.diag m).swap
    let t := (((TauCeti.GL2Borel.diag m).1⁻¹ : Fˣ) : F) *
      ((m : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1
    have hm_eq : m = D * TauCeti.GL2Borel.unipotentHom t :=
      TauCeti.GL2Borel.eq_torusHom_mul_unipotentHom m
    have hDw : (gl2Weyl F : GL (Fin 2) F) * (D : GL (Fin 2) F) =
        (D' : GL (Fin 2) F) * gl2Weyl F := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, D', Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hRHS_red : cuspOp ψ χ g₁ ∘ₗ cuspOp ψ χ g₂ = borelOp ψ χ (l₁ * D') ∘ₗ
          (cuspidalFourier F K ψ χ ∘ₗ borelOp ψ χ (TauCeti.GL2Borel.unipotentHom t) ∘ₗ
            cuspidalFourier F K ψ χ) ∘ₗ borelOp ψ χ r₂ := by
      rw [(cuspOp_eq_of_eq_mul_weyl_mul ψ χ l₁ r₁ hg1).2,
        (cuspOp_eq_of_eq_mul_weyl_mul ψ χ l₂ r₂ hg2).2]
      have hD_op : borelOp ψ χ D' ∘ₗ cuspidalFourier F K ψ χ =
          cuspidalFourier F K ψ χ ∘ₗ borelOp ψ χ D :=
        cuspidalFourier_comp_borelOp_torus ψ χ _ _
      have hmid : cuspidalFourier F K ψ χ ∘ₗ (borelOp ψ χ r₁ ∘ₗ borelOp ψ χ l₂) =
          (borelOp ψ χ D' ∘ₗ cuspidalFourier F K ψ χ) ∘ₗ
            borelOp ψ χ (TauCeti.GL2Borel.unipotentHom t) := by
        rw [← borelOp_mul ψ χ r₁ l₂, show r₁ * l₂ = m from rfl, hm_eq, borelOp_mul,
          ← LinearMap.comp_assoc, ← hD_op]
      rw [borelOp_mul ψ χ l₁ D']
      simpa only [LinearMap.comp_assoc] using congrArg (borelOp ψ χ l₁ ∘ₗ ·)
        (congrArg (· ∘ₗ (cuspidalFourier F K ψ χ ∘ₗ borelOp ψ χ r₂)) hmid)
    rw [hRHS_red]
    by_cases ht : t = 0
    · have hunip : TauCeti.GL2Borel.unipotentHom t = 1 := by rw [ht, AddChar.map_zero_eq_one]
      let c_neg1 := TauCeti.GL2Borel.torusHom ((-1 : Fˣ), (-1 : Fˣ))
      have hc_neg1 : (c_neg1 : GL (Fin 2) F) = gl2C1 (-1 : Fˣ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [c_neg1, coe_gl2C1]
      have hm_mat : g₁ * g₂ =
          (((l₁ * D') * c_neg1 * r₂ : TauCeti.GL2Borel F) : GL (Fin 2) F) := by
        have h_m : (r₁ : GL (Fin 2) F) * (l₂ : GL (Fin 2) F) = (D : GL (Fin 2) F) := by
          simpa [m, hunip] using congrArg Subtype.val hm_eq
        calc g₁ * g₂ = (l₁ : GL (Fin 2) F) *
                (gl2Weyl F * ((r₁ : GL (Fin 2) F) * (l₂ : GL (Fin 2) F))) *
                gl2Weyl F * (r₂ : GL (Fin 2) F) := by
              rw [hg1, hg2]; simp only [mul_assoc]; rfl
          _ = (((l₁ * D') * c_neg1 * r₂ : TauCeti.GL2Borel F) : GL (Fin 2) F) := by
              rw [h_m, hDw]
              simp only [Subgroup.coe_mul, mul_assoc, hc_neg1, ← gl2Weyl_mul_self F]
      rw [hm_mat, cuspOp_of_mem_borel, borelOp_mul, borelOp_mul, hunip, borelOp_one,
        LinearMap.id_comp, cuspidalFourier_comp_cuspidalFourier hψ χ]; rfl
    · let tu := Units.mk0 t ht; let uR := TauCeti.GL2Borel.unipotentHom (-t⁻¹)
      let bL : TauCeti.GL2Borel F := ⟨TauCeti.GL2Borel.mk (-tu⁻¹) (-tu) 1,
        TauCeti.GL2Borel.mk_mem _ _ _⟩
      have hwUw : gl2Weyl F * (TauCeti.GL2Borel.unipotentHom t : GL (Fin 2) F) * gl2Weyl F =
          (bL : GL (Fin 2) F) * gl2Weyl F * (uR : GL (Fin 2) F) := by
        ext i j; rw [Units.val_mul, Units.val_mul]
        fin_cases i <;> fin_cases j <;>
          simp [bL, uR, tu, TauCeti.GL2Borel.coe_unipotentHom,
            Matrix.GeneralLinearGroup.upperRightHom_apply, Matrix.mul_apply,
            Fin.sum_univ_two]; field_simp [ht]
      have hm_mat : g₁ * g₂ =
          (((l₁ * D' * bL : TauCeti.GL2Borel F) : GL (Fin 2) F) * gl2Weyl F *
            ((uR * r₂ : TauCeti.GL2Borel F) : GL (Fin 2) F)) := by
        have h_m : (r₁ : GL (Fin 2) F) * (l₂ : GL (Fin 2) F) =
            (D : GL (Fin 2) F) * (TauCeti.GL2Borel.unipotentHom t : GL (Fin 2) F) := by
          simpa [m] using congrArg Subtype.val hm_eq
        calc g₁ * g₂ = (l₁ : GL (Fin 2) F) * (gl2Weyl F * ((r₁ : GL (Fin 2) F) *
                (l₂ : GL (Fin 2) F)) * gl2Weyl F) * (r₂ : GL (Fin 2) F) := by
              rw [hg1, hg2]; simp only [mul_assoc]; rfl
          _ = (l₁ : GL (Fin 2) F) * (D' : GL (Fin 2) F) *
                (gl2Weyl F * (TauCeti.GL2Borel.unipotentHom t : GL (Fin 2) F) * gl2Weyl F) *
                (r₂ : GL (Fin 2) F) := by
              rw [h_m, ← mul_assoc (gl2Weyl F) (D : GL (Fin 2) F), hDw]; simp only [mul_assoc]
          _ = _ := by rw [hwUw]; simp only [Subgroup.coe_mul, mul_assoc]
      rw [(cuspOp_eq_of_eq_mul_weyl_mul ψ χ (l₁ * D' * bL) (uR * r₂) hm_mat).2,
        cuspidalFourier_comp_unipotent_comp_cuspidalFourier hψ χ ht]
      simp only [borelOp_mul, LinearMap.comp_assoc, bL, tu, uR]

variable (F K)

/-- Explicit function-space cuspidal representation of `GL (Fin 2) F` on
`cuspidalSubspace F K χ` (`Theorem \ref{cusp}`). -/
noncomputable def cuspidalFuncRep (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ) (hψ : ψ ≠ 1) :
    Representation ℂ (GL (Fin 2) F) (cuspidalSubspace F K χ) where
  toFun := cuspOp ψ χ
  map_one' := cuspOp_one ψ χ
  map_mul' := cuspOp_mul hψ χ

variable {F K}

private lemma cuspidalFuncRep_eq_cuspOp (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ) (hψ : ψ ≠ 1)
    (g : GL (Fin 2) F) : cuspidalFuncRep F K ψ χ hψ g = cuspOp ψ χ g := rfl

/-- Borel action formula for `cuspidalFuncRep` on any `g : TauCeti.GL2Borel F`. -/
theorem cuspidalFuncRep_upperTriangular {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : Kˣ →* ℂˣ)
    (g : TauCeti.GL2Borel F) {z : Kˣ}
    (hz : TauCeti.Algebra.normUnits F z =
      (TauCeti.GL2Borel.diag g).1 * (TauCeti.GL2Borel.diag g).2)
    (f : cuspidalSubspace F K χ) (x : K) :
    ((cuspidalFuncRep F K ψ χ hψ (g : GL (Fin 2) F) f : cuspidalSubspace F K χ) : K → ℂ) x =
      ψ (((((TauCeti.GL2Borel.diag g).2 : Fˣ) : F)⁻¹ *
          ((g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) * Algebra.norm F x) *
        (χ z : ℂ) *
        f.1 (algebraMap F K (((TauCeti.GL2Borel.diag g).2 : Fˣ) : F)⁻¹ * (z : K) * x) := by
  rw [cuspidalFuncRep_eq_cuspOp, cuspOp_of_mem_borel, borelOp_apply_eq ψ χ g hz f x]; rfl

/-- Generator formula (1) of `Theorem \ref{cusp}`: `diag(a, a⁻¹) f x = f (a * x)`. -/
@[simp]
theorem cuspidalFuncRep_diag_inv {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : Kˣ →* ℂˣ) (a : Fˣ)
    (f : cuspidalSubspace F K χ) (x : K) :
    ((cuspidalFuncRep F K ψ χ hψ (gl2C3 a a⁻¹) f : cuspidalSubspace F K χ) : K → ℂ) x =
      f.1 (algebraMap F K (a : F) * x) := by
  let g : TauCeti.GL2Borel F := TauCeti.GL2Borel.torusHom (a, a⁻¹)
  have hg : (g : GL (Fin 2) F) = gl2C3 a a⁻¹ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, coe_gl2C3]
  have hz : TauCeti.Algebra.normUnits F (1 : Kˣ) =
      (TauCeti.GL2Borel.diag g).1 * (TauCeti.GL2Borel.diag g).2 := by simp [g]
  rw [← hg, cuspidalFuncRep_upperTriangular hψ χ g hz f x]; simp [g]

/-- Generator formula (2) of `Theorem \ref{cusp}`:
`!![1, b; 0, 1] f x = ψ (b * N_{K/F}(x)) * f x`. -/
theorem cuspidalFuncRep_upperRight {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : Kˣ →* ℂˣ) (b : F)
    (f : cuspidalSubspace F K χ) (x : K) :
    ((cuspidalFuncRep F K ψ χ hψ (Matrix.GeneralLinearGroup.upperRightHom b) f :
        cuspidalSubspace F K χ) : K → ℂ) x =
      ψ (b * Algebra.norm F x) * f.1 x := by
  let g : TauCeti.GL2Borel F := TauCeti.GL2Borel.unipotentHom b
  have hg : (g : GL (Fin 2) F) = Matrix.GeneralLinearGroup.upperRightHom b :=
    TauCeti.GL2Borel.coe_unipotentHom b
  have hz : TauCeti.Algebra.normUnits F (1 : Kˣ) =
      (TauCeti.GL2Borel.diag g).1 * (TauCeti.GL2Borel.diag g).2 := by simp [g]
  rw [← hg, cuspidalFuncRep_upperTriangular hψ χ g hz f x]
  simp [g, Matrix.GeneralLinearGroup.upperRightHom_apply]

/-- Linear-map identity `cuspidalFuncRep (gl2Weyl F) = cuspidalFourier F K ψ χ`. -/
theorem cuspidalFuncRep_weyl_eq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : Kˣ →* ℂˣ) :
    cuspidalFuncRep F K ψ χ hψ (gl2Weyl F) = cuspidalFourier F K ψ χ := by
  have hg : gl2Weyl F = ((1 : TauCeti.GL2Borel F) : GL (Fin 2) F) * gl2Weyl F *
      ((1 : TauCeti.GL2Borel F) : GL (Fin 2) F) := by simp
  rw [cuspidalFuncRep_eq_cuspOp, (cuspOp_eq_of_eq_mul_weyl_mul ψ χ 1 1 hg).2, borelOp_one]; simp

/-- Generator formula (3) of `Theorem \ref{cusp}`: `!![0, 1; -1, 0] f x = cuspidalFourier f x`. -/
@[simp]
theorem cuspidalFuncRep_weyl {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : Kˣ →* ℂˣ)
    (f : cuspidalSubspace F K χ) (x : K) :
    ((cuspidalFuncRep F K ψ χ hψ (gl2Weyl F) f : cuspidalSubspace F K χ) : K → ℂ) x =
      (cuspidalFourier F K ψ χ f : K → ℂ) x := by
  rw [cuspidalFuncRep_weyl_eq]

/-- Generator formula (4) of `Theorem \ref{cusp}`:
when `normUnits F ω = ε`, `diag(ε, 1) f x = χ(ω) * f(ω * x)`. -/
theorem cuspidalFuncRep_diag_norm {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : Kˣ →* ℂˣ)
    {ω : Kˣ} {ε : Fˣ} (hω : TauCeti.Algebra.normUnits F ω = ε)
    (f : cuspidalSubspace F K χ) (x : K) :
    ((cuspidalFuncRep F K ψ χ hψ (gl2C3 ε 1) f : cuspidalSubspace F K χ) : K → ℂ) x =
      (χ ω : ℂ) * f.1 ((ω : K) * x) := by
  let g : TauCeti.GL2Borel F := TauCeti.GL2Borel.torusHom (ε, 1)
  have hg : (g : GL (Fin 2) F) = gl2C3 ε 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, coe_gl2C3]
  have hz : TauCeti.Algebra.normUnits F ω =
      (TauCeti.GL2Borel.diag g).1 * (TauCeti.GL2Borel.diag g).2 := by simp [g, hω]
  rw [← hg, cuspidalFuncRep_upperTriangular hψ χ g hz f x]; simp [g]

end BruhatConstruction

/-! ### 4. Character Identification, Equivalence, and Irreducibility -/

section CharacterHelpers

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

private noncomputable def cuspidalBasis {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ)
    [DecidableEq F] (a : Fˣ) : cuspidalSubspace F K χ :=
  (cuspidalEquivOfSection (normSection F K) normUnits_normSection hχ).symm (Pi.single a (1 : ℂ))

private lemma sum_unitCircle_inv_eq_zero [Fintype (unitCircleSubgroup F K)]
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) :
    ∑ u : unitCircleSubgroup F K, (χ u.1 : ℂ)⁻¹ = 0 := by
  obtain ⟨y, hy, hy_ne⟩ := (isCuspidalChar_iff_exists_ne_one χ).mp hχ
  let y₀ : unitCircleSubgroup F K := ⟨y, hy⟩
  let S := ∑ u : unitCircleSubgroup F K, (χ u.1 : ℂ)⁻¹
  have hmul : (χ y₀.1 : ℂ)⁻¹ * S = S := by
    dsimp only [S]; rw [Finset.mul_sum]
    conv_rhs => rw [← Fintype.sum_bijective _ (Equiv.mulLeft y₀).bijective _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; simp [y₀, map_mul]; ring
  have hfac : ((χ y₀.1 : ℂ)⁻¹ - 1) * S = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hfac).resolve_left
    (sub_ne_zero.mpr fun h ↦ hy_ne (Units.ext (by simpa [y₀] using congrArg Inv.inv h)))

private lemma cuspidalBasis_apply_prod [DecidableEq F] {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ)
    (a a' : Fˣ) (u : unitCircleSubgroup F K) :
    (cuspidalBasis hχ a : K → ℂ) ((normSection F K a' * u.1 : Kˣ) : K) =
      (χ u.1 : ℂ)⁻¹ * if a' = a then 1 else 0 := by
  dsimp only [cuspidalBasis]; rw [cuspidalEquivOfSection_symm_apply_units]
  have hn : TauCeti.Algebra.normUnits F (normSection F K a' * u.1) = a' := by
    rw [map_mul, normUnits_normSection, normUnits_eq_one_of_mem_unitCircle u.2, mul_one]
  rw [hn, mul_assoc, mul_comm u.1, ← mul_assoc, mul_inv_cancel, one_mul, Pi.single_apply]

end CharacterHelpers

section CharacterAndIrreducibility

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

private lemma trace_cuspOp_eq_sum [DecidableEq F] (χ : Kˣ →* ℂˣ) (hχ : IsCuspidalChar F K χ)
    (T : cuspidalSubspace F K χ →ₗ[ℂ] cuspidalSubspace F K χ) :
    LinearMap.trace ℂ _ T =
      ∑ a : Fˣ, (T (cuspidalBasis hχ a) : K → ℂ) (normSection F K a : K) := by
  let e := cuspidalEquivOfSection (normSection F K) normUnits_normSection hχ
  rw [LinearMap.trace_eq_matrix_trace ℂ ((Pi.basisFun ℂ Fˣ).map e.symm) T, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp only [Module.Basis.map_repr, Module.Basis.coe_map, Pi.basisFun_apply,
    LinearEquiv.symm_symm, Function.comp_apply]; rfl

private lemma trace_cuspOp_nonBorel [DecidableEq F] [Fintype (unitCircleSubgroup F K)]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ)
    {g : GL (Fin 2) F} (hc : (g : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) {z₁ : Kˣ}
    (hz₁ : TauCeti.Algebra.normUnits F z₁ = Matrix.GeneralLinearGroup.det g) :
    LinearMap.trace ℂ _ (cuspOp ψ χ g) =
      -(χ z₁ : ℂ) * ∑ u : unitCircleSubgroup F K,
        if Algebra.trace F K ((z₁ : K) ^ Fintype.card F * (u.1 : K)) =
            Matrix.trace (g : Matrix (Fin 2) (Fin 2) F)
          then (χ u.1 : ℂ)⁻¹ else 0 := by
  classical
  have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite K
  rw [trace_cuspOp_eq_sum χ hχ]
  let b₁ := bruhatLeft g hc; let u₂ := bruhatRight g
  let c : F := (g : Matrix (Fin 2) (Fin 2) F) 1 0
  have hcusp : cuspOp ψ χ g = borelOp ψ χ b₁ ∘ₗ cuspidalFourier F K ψ χ ∘ₗ borelOp ψ χ u₂ := by
    dsimp only [cuspOp]; rw [dite_eq_right hc]
  have hb₁_norm : TauCeti.Algebra.normUnits F z₁ =
      (TauCeti.GL2Borel.diag b₁).1 * (TauCeti.GL2Borel.diag b₁).2 :=
    hz₁.trans (by ext; simp [b₁, bruhatLeft])
  have hu₂_norm : TauCeti.Algebra.normUnits F (1 : Kˣ) =
      (TauCeti.GL2Borel.diag u₂).1 * (TauCeti.GL2Borel.diag u₂).2 := by simp [u₂, bruhatRight]
  have hterm : ∀ a : Fˣ, (cuspOp ψ χ g (cuspidalBasis hχ a) : K → ℂ) (normSection F K a : K) =
      -((Fintype.card F : ℂ)⁻¹) * (χ z₁ : ℂ) * ∑ u : unitCircleSubgroup F K,
        (χ u.1 : ℂ)⁻¹ * ψ (c⁻¹ * (a : F) *
          (Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) -
            Algebra.trace F K ((z₁ : K) ^ Fintype.card F * (u.1 : K)))) := fun a ↦ by
    rw [hcusp, LinearMap.comp_apply, LinearMap.comp_apply,
      borelOp_apply_eq ψ χ b₁ hb₁_norm _ (normSection F K a : K)]
    dsimp only [borelOpFun]; rw [cuspidalFourier_apply, sum_option_units]
    have h0_zero : (borelOp ψ χ u₂ (cuspidalBasis hχ a) : K → ℂ) 0 = 0 := by
      rw [borelOp_apply_eq ψ χ u₂ hu₂_norm _ 0]
      simp [borelOpFun, u₂, bruhatRight, cuspidalBasis]
    rw [h0_zero, zero_mul, zero_add, ← Equiv.sum_comp (unitsProdCircleEquiv F K),
      Fintype.sum_prod_type]
    have hu₂_term : ∀ (a' : Fˣ) (u : unitCircleSubgroup F K),
        (borelOp ψ χ u₂ (cuspidalBasis hχ a) : K → ℂ)
            ((unitsProdCircleEquiv F K (a', u) : Kˣ) : K) =
          ψ (c⁻¹ * (g : Matrix (Fin 2) (Fin 2) F) 1 1 * (a' : F)) *
            ((χ u.1 : ℂ)⁻¹ * if a' = a then 1 else 0) := fun a' u ↦ by
      rw [borelOp_apply_eq ψ χ u₂ hu₂_norm _ _]; dsimp only [borelOpFun]
      rw [show ((unitsProdCircleEquiv F K (a', u) : Kˣ) : K) =
        ((normSection F K a' * u.1 : Kˣ) : K) from rfl]
      have hn : Algebra.norm F ((normSection F K a' * u.1 : Kˣ) : K) = (a' : F) := by
        rw [← TauCeti.Algebra.coe_normUnits, map_mul, normUnits_normSection,
          normUnits_eq_one_of_mem_unitCircle u.2, mul_one]
      simp only [u₂, bruhatRight, TauCeti.GL2Borel.diag_mk, TauCeti.GL2Borel.coe_mk,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, inv_one,
        one_mul, mul_one, map_one, hn, cuspidalBasis_apply_prod hχ a a' u]; rfl
    have hsum_a' : ∀ a' : Fˣ, (∑ u : unitCircleSubgroup F K,
        (borelOp ψ χ u₂ (cuspidalBasis hχ a) : K → ℂ)
          ((unitsProdCircleEquiv F K (a', u) : Kˣ) : K) *
          ψ (Algebra.trace F K ((algebraMap F K (((TauCeti.GL2Borel.diag b₁).2 : Fˣ) : F)⁻¹ *
            (z₁ : K) * (normSection F K a : K)) ^ Fintype.card F *
            ((unitsProdCircleEquiv F K (a', u) : Kˣ) : K)))) =
        if a' = a then ∑ u : unitCircleSubgroup F K,
          ψ (c⁻¹ * (g : Matrix (Fin 2) (Fin 2) F) 1 1 * (a : F)) * (χ u.1 : ℂ)⁻¹ *
            ψ (Algebra.trace F K ((algebraMap F K (-c⁻¹) * (z₁ : K) *
              (normSection F K a : K)) ^ Fintype.card F *
              ((normSection F K a : K) * (u.1 : K)))) else 0 := fun a' ↦ by
      simp_rw [hu₂_term]; split_ifs with ha
      · subst ha; refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [b₁, bruhatLeft, TauCeti.GL2Borel.diag_mk, Units.val_neg, Units.val_mk0,
          inv_neg, c, unitsProdCircleEquiv, Equiv.coe_fn_mk, Units.val_mul, mul_one]
      · simp
    simp only [hsum_a', Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have ha_norm : Algebra.norm F (normSection F K a : K) = (a : F) := by
      rw [← TauCeti.Algebra.coe_normUnits, normUnits_normSection]
    have hb₁_pref : (((TauCeti.GL2Borel.diag b₁).2 : Fˣ) : F)⁻¹ *
        ((b₁ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 *
        Algebra.norm F (normSection F K a : K) =
        c⁻¹ * (g : Matrix (Fin 2) (Fin 2) F) 0 0 * (a : F) := by simp [b₁, bruhatLeft, c, ha_norm]
    have hna : (normSection F K a : K) ^ Fintype.card F * (normSection F K a : K) =
        algebraMap F K (a : F) := by
      rw [← pow_succ, ← algebraMap_norm_eq_pow_succ, ha_norm]
    rw [hb₁_pref, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have htr_arg : Algebra.trace F K ((algebraMap F K (-c⁻¹) * (z₁ : K) *
        (normSection F K a : K)) ^ Fintype.card F * ((normSection F K a : K) * (u.1 : K))) =
        -(c⁻¹ * (a : F) * Algebra.trace F K ((z₁ : K) ^ Fintype.card F * (u.1 : K))) := by
      rw [show (algebraMap F K (-c⁻¹) * (z₁ : K) * (normSection F K a : K)) ^ Fintype.card F *
          ((normSection F K a : K) * (u.1 : K)) =
          algebraMap F K (-c⁻¹ * (a : F)) * ((z₁ : K) ^ Fintype.card F * (u.1 : K)) by
          rw [mul_pow, mul_pow, pow_card_algebraMap, map_mul, ← hna]; ring,
        trace_algebraMap_mul]; ring
    have hψ_comb : ψ (c⁻¹ * (g : Matrix (Fin 2) (Fin 2) F) 0 0 * (a : F)) *
        (ψ (c⁻¹ * (g : Matrix (Fin 2) (Fin 2) F) 1 1 * (a : F)) *
          ψ (-(c⁻¹ * (a : F) * Algebra.trace F K ((z₁ : K) ^ Fintype.card F * (u.1 : K))))) =
        ψ (c⁻¹ * (a : F) * (Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) -
          Algebra.trace F K ((z₁ : K) ^ Fintype.card F * (u.1 : K)))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, Matrix.trace_fin_two]; congr 1; ring
    rw [htr_arg, ← hψ_comb]; ring
  simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum_a : ∀ u : unitCircleSubgroup F K, (∑ a : Fˣ, (χ u.1 : ℂ)⁻¹ *
      ψ (c⁻¹ * (a : F) * (Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) -
        Algebra.trace F K ((z₁ : K) ^ Fintype.card F * (u.1 : K))))) =
      (if Algebra.trace F K ((z₁ : K) ^ Fintype.card F * (u.1 : K)) =
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) F)
        then (χ u.1 : ℂ)⁻¹ else 0) * (Fintype.card F : ℂ) - (χ u.1 : ℂ)⁻¹ := fun u ↦ by
    rw [← Finset.mul_sum]
    let d := c⁻¹ * (Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) -
      Algebra.trace F K ((z₁ : K) ^ Fintype.card F * (u.1 : K)))
    have hrew : (∑ a : Fˣ, ψ (c⁻¹ * (a : F) * (Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) -
        Algebra.trace F K ((z₁ : K) ^ Fintype.card F * (u.1 : K))))) =
        ∑ a : Fˣ, ψ (d * (a : F)) :=
      Finset.sum_congr rfl fun a _ ↦ congrArg ψ (by dsimp only [d]; ring)
    have hd_eq : d = 0 ↔ Algebra.trace F K ((z₁ : K) ^ Fintype.card F * (u.1 : K)) =
        Matrix.trace (g : Matrix (Fin 2) (Fin 2) F) := by
      dsimp only [d]; rw [mul_eq_zero, inv_eq_zero, or_iff_right hc, sub_eq_zero, eq_comm]
    rw [hrew, sum_addChar_mul_units hψ d, ite_congr (propext hd_eq) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    split_ifs <;> ring
  simp_rw [hsum_a, Finset.sum_sub_distrib, sum_unitCircle_inv_eq_zero hχ, sub_zero,
    ← Finset.sum_mul]
  field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

private lemma trace_borelOp_diag_eq [DecidableEq F] (ψ : AddChar F ℂ) (χ : Kˣ →* ℂˣ)
    (hχ : IsCuspidalChar F K χ) (g : TauCeti.GL2Borel F) {a : Fˣ}
    (hd1 : (TauCeti.GL2Borel.diag g).1 = a) (hd2 : (TauCeti.GL2Borel.diag g).2 = a) :
    LinearMap.trace ℂ _ (borelOp ψ χ g) =
      (χ (Units.map (algebraMap F K : F →* K) a) : ℂ) *
        ∑ s : Fˣ, ψ ((a : F)⁻¹ *
          ((g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 * (s : F)) := by
  rw [trace_cuspOp_eq_sum χ hχ]
  let z := Units.map (algebraMap F K : F →* K) a
  have hz : TauCeti.Algebra.normUnits F z =
      (TauCeti.GL2Borel.diag g).1 * (TauCeti.GL2Borel.diag g).2 := by
    ext; rw [TauCeti.Algebra.coe_normUnits, Units.val_mul, hd1, hd2]
    simp [z, Algebra.IsQuadraticExtension.finrank_eq_two F K, sq]
  have hterm : ∀ s : Fˣ,
      (borelOp ψ χ g (cuspidalBasis hχ s) : K → ℂ) (normSection F K s : K) =
      (χ z : ℂ) * ψ ((a : F)⁻¹ *
        ((g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 * (s : F)) := fun s ↦ by
    rw [borelOp_apply_eq ψ χ g hz _ (normSection F K s : K)]
    dsimp only [borelOpFun, cuspidalBasis]
    have hs_norm : Algebra.norm F (normSection F K s : K) = (s : F) := by
      rw [← TauCeti.Algebra.coe_normUnits, normUnits_normSection]
    simp only [hd2, hs_norm, z, Units.coe_map, MonoidHom.coe_ofClass, ← map_mul,
      inv_mul_cancel₀ a.ne_zero, map_one, one_mul]
    rw [cuspidalEquivOfSection_symm_apply_units, normUnits_normSection, mul_inv_cancel,
      map_one, Units.val_one, inv_one, one_mul, Pi.single_eq_same, mul_one]; ring
  simp_rw [hterm, ← Finset.mul_sum]; rfl

private lemma cuspidalFuncRep_char_gl2C1 {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) (a : Fˣ) :
    (cuspidalFuncRep F K ψ χ hψ).character (gl2C1 a) =
      (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1 (gl2C1 a) := by
  classical
  rw [gl2CuspidalVirtualCharacter_gl2C1]; dsimp [Representation.character]
  have hc1 : gl2C1 a ∈ TauCeti.GL2Borel F := gl2C1_def a ▸ TauCeti.GL2Borel.scalar_mem F a
  rw [cuspidalFuncRep_eq_cuspOp, cuspOp_of_mem_borel ψ χ ⟨gl2C1 a, hc1⟩,
    trace_borelOp_diag_eq ψ χ hχ ⟨gl2C1 a, hc1⟩ (a := a)
      (by ext; simp [coe_gl2C1]) (by ext; simp [coe_gl2C1])]
  simp [coe_gl2C1, Fintype.card_units, Nat.cast_sub Fintype.card_pos, mul_comm]

private lemma cuspidalFuncRep_char_gl2C3 {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) {a b : Fˣ} (hab : a ≠ b) :
    (cuspidalFuncRep F K ψ χ hψ).character (gl2C3 a b) =
      (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1 (gl2C3 a b) := by
  classical
  rw [gl2CuspidalVirtualCharacter_gl2C3 χ ψ hab]; dsimp [Representation.character]
  have hc3 : gl2C3 a b ∈ TauCeti.GL2Borel F := by rw [TauCeti.GL2Borel.mem_iff, coe_gl2C3]; simp
  rw [cuspidalFuncRep_eq_cuspOp, cuspOp_of_mem_borel ψ χ ⟨gl2C3 a b, hc3⟩,
    trace_cuspOp_eq_sum χ hχ]
  let z := normSection F K (a * b)
  have hz : TauCeti.Algebra.normUnits F z =
      (TauCeti.GL2Borel.diag ⟨gl2C3 a b, hc3⟩).1 *
      (TauCeti.GL2Borel.diag ⟨gl2C3 a b, hc3⟩).2 := by
    ext; rw [Units.val_mul, TauCeti.GL2Borel.diag_fst_val, TauCeti.GL2Borel.diag_snd_val,
      coe_gl2C3]; simp [z, normUnits_normSection]
  have hterm : ∀ s : Fˣ,
      (borelOp ψ χ ⟨gl2C3 a b, hc3⟩ (cuspidalBasis hχ s) : K → ℂ) (normSection F K s : K) =
      0 := fun s ↦ by
    rw [borelOp_apply_eq ψ χ _ hz _ (normSection F K s : K)]
    dsimp only [borelOpFun, cuspidalBasis]
    have hdiag_snd : (TauCeti.GL2Borel.diag ⟨gl2C3 a b, hc3⟩).2 = b := by ext; simp [coe_gl2C3]
    rw [hdiag_snd, show algebraMap F K (b : F)⁻¹ * (z : K) * (normSection F K s : K) =
      ((Units.map (algebraMap F K : F →* K) b⁻¹ * z * normSection F K s : Kˣ) : K) by simp,
      cuspidalEquivOfSection_symm_apply_units]
    have hne : TauCeti.Algebra.normUnits F
        (Units.map (algebraMap F K : F →* K) b⁻¹ * z * normSection F K s) ≠ s := by
      rw [map_mul, map_mul, TauCeti.Algebra.normUnits_unitsMap_algebraMap,
        Algebra.IsQuadraticExtension.finrank_eq_two F K, normUnits_normSection,
        normUnits_normSection]
      intro heq; apply hab
      have hb : b⁻¹ ^ 2 * (a * b) = 1 :=
        mul_right_cancel (b := s) (by simpa [mul_assoc] using heq)
      exact (inv_mul_eq_one.mp (by simpa [sq, mul_mul_mul_comm, inv_mul_cancel] using hb)).symm
    rw [Pi.single_eq_of_ne hne, mul_zero, mul_zero]
  simp [hterm]

private lemma cuspidalFuncRep_char_gl2C2 {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) (a : Fˣ) :
    (cuspidalFuncRep F K ψ χ hψ).character (gl2C2 a) =
      (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1 (gl2C2 a) := by
  classical
  rw [gl2CuspidalVirtualCharacter_gl2C2 χ hψ a]; dsimp [Representation.character]
  have hc2 : gl2C2 a ∈ TauCeti.GL2Borel F := by rw [TauCeti.GL2Borel.mem_iff, coe_gl2C2]; simp
  rw [cuspidalFuncRep_eq_cuspOp, cuspOp_of_mem_borel ψ χ ⟨gl2C2 a, hc2⟩,
    trace_borelOp_diag_eq ψ χ hχ ⟨gl2C2 a, hc2⟩ (a := a)
      (by ext; simp [coe_gl2C2]) (by ext; simp [coe_gl2C2])]
  simp [coe_gl2C2, sum_addChar_mul_units hψ (a : F)⁻¹]

private lemma cuspidalFuncRep_char_nonSplit {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) {x : Kˣ}
    (hx : (x : K) ∉ Set.range (algebraMap F K)) :
    (cuspidalFuncRep F K ψ χ hψ).character (TauCeti.GL2NonSplitTorusHom F K x) =
      (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1 (TauCeti.GL2NonSplitTorusHom F K x) := by
  classical
  have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite (unitCircleSubgroup F K)
  rw [TauCeti.GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom χ ψ hx]
  dsimp [Representation.character]; rw [cuspidalFuncRep_eq_cuspOp]
  have hc : (TauCeti.GL2NonSplitTorusHom F K x : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 :=
    mt TauCeti.GL2Borel.mem_iff.mpr
      (by simpa using TauCeti.GL2NonSplitTorus.conj_notMem_gl2Borel hx 1)
  have hdet : TauCeti.Algebra.normUnits F x =
      Matrix.GeneralLinearGroup.det (TauCeti.GL2NonSplitTorusHom F K x) :=
    (TauCeti.GL2NonSplitTorus.det_gl2NonSplitTorusHom x).symm
  rw [trace_cuspOp_nonBorel hψ hχ hc hdet, TauCeti.GL2NonSplitTorus.trace_gl2NonSplitTorusHom]
  let u₂ : unitCircleSubgroup F K := ⟨x * (x ^ Fintype.card F)⁻¹, by
    rw [unitCircleSubgroup_def, MonoidHom.mem_ker, map_mul, map_inv, map_pow,
      ← Nat.card_eq_fintype_card, show TauCeti.Algebra.normUnits F x ^ Nat.card F =
        TauCeti.Algebra.normUnits F x from Units.ext (by
        rw [Units.val_pow_eq_pow_val, Nat.card_eq_fintype_card, FiniteField.pow_card]),
      mul_inv_cancel]⟩
  have hu₂_ne : (1 : unitCircleSubgroup F K) ≠ u₂ := fun heq ↦ hx <| by
    have hxq : (x : K) ^ Fintype.card F = (x : K) := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val
        (eq_mul_of_mul_inv_eq (congrArg Subtype.val heq).symm).symm
    exact (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (x : K)).mp hxq
  have hcond : ∀ u : unitCircleSubgroup F K,
      Algebra.trace F K ((x : K) ^ Fintype.card F * (u.1 : K)) = Algebra.trace F K (x : K) ↔
        u = 1 ∨ u = u₂ := fun u ↦ by
    constructor
    · intro htr; let v : K := (x : K) ^ Fintype.card F * (u.1 : K)
      have htr_eq : v + v ^ Fintype.card F = (x : K) + (x : K) ^ Fintype.card F := by
        rw [← algebraMap_trace_eq_add_pow, ← algebraMap_trace_eq_add_pow, htr]
      have hnorm_v : Algebra.norm F v = Algebra.norm F (x : K) := by
        rw [map_mul, ← TauCeti.Algebra.coe_normUnits, normUnits_eq_one_of_mem_unitCircle u.2,
          Units.val_one, mul_one, map_pow, FiniteField.pow_card]
      have hnorm_eq : v * v ^ Fintype.card F = (x : K) * (x : K) ^ Fintype.card F := by
        rw [← pow_succ', ← pow_succ', ← algebraMap_norm_eq_pow_succ,
          ← algebraMap_norm_eq_pow_succ, hnorm_v]
      have hquad : (v - (x : K)) * (v - (x : K) ^ Fintype.card F) = 0 := by
        linear_combination v * htr_eq - hnorm_eq
      have hcancel : (x : K)⁻¹ ^ Fintype.card F * v = (u.1 : K) := by
        dsimp only [v]
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ x.ne_zero), one_mul]
      rcases mul_eq_zero.mp hquad with hvx | hvxq
      · right; apply Subtype.ext; apply Units.ext
        rw [← hcancel, sub_eq_zero.mp hvx]; simp [u₂, Units.val_inv_eq_inv_val, mul_comm]
      · left; apply Subtype.ext; apply Units.ext
        rw [← hcancel, sub_eq_zero.mp hvxq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ x.ne_zero)]
        rfl
    · rintro (rfl | rfl)
      · apply (algebraMap F K).injective
        rw [Subgroup.coe_one, Units.val_one, mul_one, algebraMap_trace_eq_add_pow,
          algebraMap_trace_eq_add_pow, pow_card_pow_card, add_comm]
      · simp [u₂, Units.val_inv_eq_inv_val, mul_left_comm]
  have hsum_pair : (∑ u : unitCircleSubgroup F K,
      if Algebra.trace F K ((x : K) ^ Fintype.card F * (u.1 : K)) = Algebra.trace F K (x : K)
        then (χ u.1 : ℂ)⁻¹ else 0) =
      (χ (1 : unitCircleSubgroup F K).1 : ℂ)⁻¹ + (χ u₂.1 : ℂ)⁻¹ := by
    rw [← Finset.sum_filter,
      show Finset.univ.filter (fun u : unitCircleSubgroup F K ↦
        Algebra.trace F K ((x : K) ^ Fintype.card F * (u.1 : K)) = Algebra.trace F K (x : K)) =
        {1, u₂} by ext u; simp [hcond u],
      Finset.sum_pair hu₂_ne]
  rw [hsum_pair]
  simp only [Subgroup.coe_one, map_one, Units.val_one, inv_one, u₂, map_mul, map_inv,
    Units.val_mul, Units.val_inv_eq_inv_val, mul_inv]
  field_simp [Units.ne_zero (χ x)]

/-- Character of `cuspidalFuncRep` equals `(TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1`
(`Theorem \ref{cusp}` and `Theorem \ref{table}`). -/
theorem character_cuspidalFuncRep {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {χ : Kˣ →* ℂˣ}
    (hχ : IsCuspidalChar F K χ) :
    (cuspidalFuncRep F K ψ χ hψ).character =
      (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1 := by
  classical
  have : Finite K := Module.finite_of_finite F; let _ := Fintype.ofFinite (unitCircleSubgroup F K)
  let cfρ : TauCeti.ClassFunction ℂ (GL (Fin 2) F) :=
    ⟨(cuspidalFuncRep F K ψ χ hψ).character,
      TauCeti.ClassFunction.mem_iff.mpr fun s t ↦ Representation.char_conj _ s t⟩
  have hcf : cfρ = TauCeti.GL2CuspidalVirtualCharacter F K χ ψ :=
    TauCeti.ClassFunction.ext_gl2NormalForm K
      (fun a ↦ by rw [← gl2C1_def]; exact cuspidalFuncRep_char_gl2C1 hψ hχ a)
      (fun a b hab ↦ by rw [← gl2C3_def]; exact cuspidalFuncRep_char_gl2C3 hψ hχ hab)
      (fun a ↦ by rw [← gl2C2_def]; exact cuspidalFuncRep_char_gl2C2 hψ hχ a)
      (fun x hx ↦ cuspidalFuncRep_char_nonSplit hψ hχ hx)
  exact funext fun g ↦ congrFun (congrArg Subtype.val hcf) g

/-- Character of `cuspidalFuncRep` on scalar matrix `c₁(x)`. -/
theorem character_cuspidalFuncRep_gl2C1 {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {χ : Kˣ →* ℂˣ}
    (hχ : IsCuspidalChar F K χ) (x : Fˣ) :
    (cuspidalFuncRep F K ψ χ hψ).character (gl2C1 x) =
      ((Fintype.card F : ℂ) - 1) * χ (Units.map (algebraMap F K : F →* K) x) := by
  rw [character_cuspidalFuncRep hψ hχ, gl2CuspidalVirtualCharacter_gl2C1]

/-- Character of `cuspidalFuncRep` on Jordan matrix `c₂(x)`. -/
theorem character_cuspidalFuncRep_gl2C2 {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {χ : Kˣ →* ℂˣ}
    (hχ : IsCuspidalChar F K χ) (x : Fˣ) :
    (cuspidalFuncRep F K ψ χ hψ).character (gl2C2 x) =
      -(χ (Units.map (algebraMap F K : F →* K) x) : ℂ) := by
  rw [character_cuspidalFuncRep hψ hχ, gl2CuspidalVirtualCharacter_gl2C2 χ hψ]

/-- Character of `cuspidalFuncRep` on split diagonal matrix `c₃(x, y)` (`x ≠ y`). -/
theorem character_cuspidalFuncRep_gl2C3 {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {χ : Kˣ →* ℂˣ}
    (hχ : IsCuspidalChar F K χ) {x y : Fˣ} (hxy : x ≠ y) :
    (cuspidalFuncRep F K ψ χ hψ).character (gl2C3 x y) = 0 := by
  rw [character_cuspidalFuncRep hψ hχ, gl2CuspidalVirtualCharacter_gl2C3 χ ψ hxy]

/-- Character of `cuspidalFuncRep` on elliptic torus element `c₄(z)` (`z ∉ F`). -/
theorem character_cuspidalFuncRep_gl2C4 {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {χ : Kˣ →* ℂˣ}
    (hχ : IsCuspidalChar F K χ) {ε : Fˣ} {r : K}
    (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    {z : Kˣ} (hz : (z : K) ∉ Set.range (algebraMap F K)) :
    (cuspidalFuncRep F K ψ χ hψ).character (gl2C4 r hr_sq hns z) =
      -((χ z : ℂ) + χ (z ^ Fintype.card F)) := by
  rw [character_cuspidalFuncRep hψ hχ, gl2CuspidalVirtualCharacter_gl2C4 hr_sq hns χ ψ hz]

/-- `cuspidalFuncRep F K ψ χ hψ` is equivalent as a complex representation of `GL (Fin 2) F` to
`TauCeti.GL2Cuspidal χ ((isCuspidalChar_iff_pow_card_ne χ).mp hχ)`. -/
theorem cuspidalFuncRep_equiv_gl2Cuspidal {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {χ : Kˣ →* ℂˣ}
    (hχ : IsCuspidalChar F K χ) :
    Nonempty ((cuspidalFuncRep F K ψ χ hψ).Equiv
      (TauCeti.GL2Cuspidal χ ((isCuspidalChar_iff_pow_card_ne χ).mp hχ)).ρ) := by
  let hχ' := (isCuspidalChar_iff_pow_card_ne χ).mp hχ
  let ρ := cuspidalFuncRep F K ψ χ hψ; let S := FDRep.ofShrink ρ
  have hchar : S.character = (TauCeti.GL2Cuspidal χ hχ').character := by
    ext g; rw [FDRep.character_ofShrink, character_cuspidalFuncRep hψ hχ,
      TauCeti.character_GL2Cuspidal χ hχ']
    exact congrFun (congrArg Subtype.val
      (TauCeti.GL2CuspidalVirtualCharacter_eq_of_addChar_ne_one χ hψ
        (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F).ne_one)) g
  obtain ⟨iso⟩ := FDRep.nonempty_iso_of_character_eq S (TauCeti.GL2Cuspidal χ hχ') hchar
  exact ⟨(FDRep.ofShrinkEquiv ρ).symm.trans (FDRep.isoToEquiv iso)⟩

/-- Irreducibility of `cuspidalFuncRep` (`Theorem \ref{cusp}`). -/
theorem isIrreducible_cuspidalFuncRep {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {χ : Kˣ →* ℂˣ}
    (hχ : IsCuspidalChar F K χ) : (cuspidalFuncRep F K ψ χ hψ).IsIrreducible := by
  let hχ' := (isCuspidalChar_iff_pow_card_ne χ).mp hχ
  obtain ⟨e⟩ := cuspidalFuncRep_equiv_gl2Cuspidal hψ hχ
  have hirr : Representation.IsIrreducible (TauCeti.GL2Cuspidal χ hχ').ρ :=
    let _ := TauCeti.simple_GL2Cuspidal χ hχ'; FDRep.isIrreducible_of_simple _
  let e_ord : Subrepresentation (cuspidalFuncRep F K ψ χ hψ) ≃o
      Subrepresentation (TauCeti.GL2Cuspidal χ hχ').ρ :=
    { toFun := fun S ↦ ⟨S.toSubmodule.map e.toLinearMap, fun g {w} ⟨v, hv, hvw⟩ ↦
        ⟨cuspidalFuncRep F K ψ χ hψ g v, S.apply_mem_toSubmodule g hv,
          hvw ▸ DFunLike.congr_fun (e.toIntertwiningMap.2 g) v⟩⟩
      invFun := fun T ↦ ⟨T.toSubmodule.map e.symm.toLinearMap, fun g {v} ⟨w, hw, hwv⟩ ↦
        ⟨(TauCeti.GL2Cuspidal χ hχ').ρ g w, T.apply_mem_toSubmodule g hw,
          hwv ▸ DFunLike.congr_fun (e.symm.toIntertwiningMap.2 g) w⟩⟩
      left_inv := fun S ↦ Subrepresentation.toSubmodule_injective <| by
        change (S.toSubmodule.map e.toLinearMap).map e.symm.toLinearMap = S.toSubmodule
        rw [← Submodule.map_comp, show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id from
          LinearMap.ext e.toLinearEquiv.symm_apply_apply, Submodule.map_id]
      right_inv := fun T ↦ Subrepresentation.toSubmodule_injective <| by
        change (T.toSubmodule.map e.symm.toLinearMap).map e.toLinearMap = T.toSubmodule
        rw [← Submodule.map_comp, show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id from
          LinearMap.ext e.toLinearEquiv.apply_symm_apply, Submodule.map_id]
      map_rel_iff' := fun {S₁ S₂} ↦
        ⟨fun h v hv ↦ let ⟨_, hv', hv'eq⟩ := h ⟨v, hv, rfl⟩
          (e.toLinearEquiv.injective hv'eq) ▸ hv', fun h ↦ Submodule.map_mono h⟩ }
  exact (OrderIso.isSimpleOrder_iff e_ord).mpr hirr

end CharacterAndIrreducibility

end Papers.arxiv_2610_38472
