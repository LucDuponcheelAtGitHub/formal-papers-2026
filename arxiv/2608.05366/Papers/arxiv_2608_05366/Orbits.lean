module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo Junior,
   "Subexponential Bohnenblust-Hille Inequalities on Finite Cyclic Groups", arXiv:2608.05366v2,
   https://arxiv.org/abs/2608.05366v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05366.Defs
public import PaperLib.Analysis.Interpolation.BleiMixedNorm

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Index Orbits, Coefficient Normalization, and Two-Block Decomposition

This module formalizes Section 3.4 and Lemma 4.1 (`\label{lem:blei-reduction-recurrence}`) of
Pellegrino and Raposo (`arXiv:2608.05366`), relating the Fourier expansion of a bounded
interaction-order function `f : C_q^N → ℂ` to the symmetric `d`-linear form `L_f`, its
permutational orbits on `D_{q,N}^d`, the two-block decomposition across `S ⊔ Sᶜ`, and Blei's
mixed-norm inequality.

## Main declarations

* `OrderedIndex`, `symbolCode`, `IsNondecreasingIndex`, `IsBlockAffine`, `indexOrbit`,
  `zeroCount`, `card_indexOrbit_of_blockAffine`: ordered multi-indices `Ind(A)`, nondecreasing
  representatives `Ind_↑(A)`, and the orbit-stabilizer formula `|[i]| = |A|! / z_i!`.
* `canonicalCoeff`, `orbitConstantCoeff`, `canonicalSupportArray`,
  `fourierLpNorm_eq_canonicalSupportArray`, `symmMultilinearForm_eq_sum_orbitConstantCoeff`:
  canonical coefficients `a`, orbit-constant extension `ã`, canonical-support array `b`, and
  the symmetric multilinear expansion `L_f(Z) = ∑_i (ã_i / |[i]|) ∏_r Z_r(i_r)`.
* `blockChar`, `twoBlockCoeff`, `orbit_ratio_le_choose`,
  `norm_orbitConstantCoeff_le_choose_mul_twoBlockCoeff`, `mixed_evaluation_identity`:
  block characters `x^{i_S}`, two-block coefficients `C^S_{i_S, j_{Sᶜ}}`, the combinatorial
  orbit-ratio bound `|[i_S ⊕ j_{Sᶜ}]| / (|[i_S]| |[j_{Sᶜ}]|) ≤ choose d m`, and the mixed
  evaluation identity `L_f(ζ(x)^m, ζ(y)^{d-m}) = ∑ C^S_{i_S, j_{Sᶜ}} x^{i_S} y^{j_{Sᶜ}}`.
* `blei_reduction_recurrence`: Blei's mixed-norm bound on `‖f̂‖_{ℓ^{p_d}}` in terms of the
  block norms `Q_S` over `|S| = m`.

## Source correspondence

* `DOC-20260820-WA0036_final_black_no_ref_thanks.tex`:
  `\label{sec:orbits}`, `\label{eq:canonical-a}`, `\label{eq:canonical-norm}`,
  `\label{eq:atilde-def}`, `\label{eq:b-def}`, `\label{eq:general-orbit-size}`,
  `\label{lem:symmetric-coeff}`, `\label{eq:symmetric-form-coeff}`, `\label{eq:xu-yv}`,
  `\label{eq:orbit-u}`, `\label{eq:orbit-v}`, `\label{eq:orbit-uv}`, `\label{eq:orbit-ratio}`,
  `\label{eq:CuvS}`, `\label{eq:atilde-C-bound}`, `\label{lem:mixed-evaluation}`,
  `\label{eq:mixed-evaluation}`, `\label{rem:normalization-audit}`,
  `\label{lem:blei-reduction-recurrence}`, `\label{eq:QS}`, `\label{eq:blei-canonical}`.
-/

namespace Papers.arxiv_2608_05366

public section

noncomputable section

open Finset
open scoped BigOperators Papers.arxiv_2608_05366

/-! ### Ordered indices, canonical representatives, and orbit sizes -/

/-- The set `Ind(A) = A → D_{q,N}` of ordered decorated indices on `A`. -/
abbrev OrderedIndex (A : Type*) (N q : ℕ) := A → DecoratedSymbol N q

/-- Strict natural-number encoding of `D_{q,N}` placing `none` (`0`) first and sorting
`some (j, u)` lexicographically. -/
def symbolCode {N q : ℕ} : DecoratedSymbol N q → ℕ
  | none => 0
  | some (j, u) => 1 + j.val * (q - 1) + u.val

lemma symbolCode_injective {N q : ℕ} : Function.Injective (symbolCode (N := N) (q := q)) := by
  intro s₁ s₂ h
  cases s₁ with
  | none =>
    cases s₂ with
    | none => rfl
    | some p₂ =>
      simp only [symbolCode] at h
      omega
  | some p₁ =>
    cases s₂ with
    | none =>
      simp only [symbolCode] at h
      omega
    | some p₂ =>
      rcases p₁ with ⟨j₁, u₁⟩
      rcases p₂ with ⟨j₂, u₂⟩
      simp only [symbolCode] at h
      have hu₁ : u₁.val < q - 1 := u₁.isLt
      have hu₂ : u₂.val < q - 1 := u₂.isLt
      have hj_lt : j₁.val = j₂.val := by
        rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
        · have : j₁.val * (q - 1) + u₁.val < j₂.val * (q - 1) + u₂.val := by nlinarith
          omega
        · exact heq
        · have : j₂.val * (q - 1) + u₂.val < j₁.val * (q - 1) + u₁.val := by nlinarith
          omega
      have hu_eq : u₁.val = u₂.val := by rw [hj_lt] at h; omega
      rw [Fin.ext hj_lt, Fin.ext hu_eq]

/-- `i ∈ Ind(A)` is nondecreasing (`i ∈ Ind_↑(A)`) with respect to the total order on `D_{q,N}`. -/
def IsNondecreasingIndex {A : Type*} [LinearOrder A] {N q : ℕ} (i : OrderedIndex A N q) : Prop :=
  Monotone (fun r ↦ symbolCode (i r))

lemma isNondecreasingIndex_iff {A : Type*} [LinearOrder A] {N q : ℕ} (i : OrderedIndex A N q) :
    IsNondecreasingIndex i ↔ Monotone (fun r ↦ symbolCode (i r)) :=
  Iff.rfl

instance instDecidablePredIsNondecreasingIndex {A : Type*} [Fintype A] [LinearOrder A]
    {N q : ℕ} : DecidablePred (IsNondecreasingIndex (A := A) (N := N) (q := q)) :=
  fun i ↦ inferInstanceAs (Decidable (∀ ⦃a b⦄, a ≤ b → symbolCode (i a) ≤ symbolCode (i b)))

/-- `i ∈ Ind(A)` is block-affine if its nonzero entries `(j, u)` have pairwise distinct first
coordinates `j`. -/
def IsBlockAffine {A : Type*} {N q : ℕ} (i : OrderedIndex A N q) : Prop :=
  ∀ r₁ r₂ : A, ∀ p₁ p₂ : Fin N × Fin (q - 1),
    i r₁ = some p₁ → i r₂ = some p₂ → p₁.1 = p₂.1 → r₁ = r₂

lemma isBlockAffine_iff {A : Type*} {N q : ℕ} (i : OrderedIndex A N q) :
    IsBlockAffine i ↔
      ∀ r₁ r₂ : A, ∀ p₁ p₂ : Fin N × Fin (q - 1),
        i r₁ = some p₁ → i r₂ = some p₂ → p₁.1 = p₂.1 → r₁ = r₂ :=
  Iff.rfl

lemma IsBlockAffine.injective_of_ne_none {A : Type*} {N q : ℕ} {i : OrderedIndex A N q}
    (hi : IsBlockAffine i) {r₁ r₂ : A} (hr₁ : i r₁ ≠ none) (heq : i r₁ = i r₂) :
    r₁ = r₂ := by
  cases h₁ : i r₁ with
  | none => exact absurd h₁ hr₁
  | some p₁ =>
    have h₂ : i r₂ = some p₁ := heq.symm.trans h₁
    exact hi r₁ r₂ p₁ p₁ h₁ h₂ rfl

/-- The permutation orbit `[i]` of `i : Ind(A)` under `Equiv.Perm A`. -/
def indexOrbit {A : Type*} [Fintype A] [DecidableEq A] {N q : ℕ}
    (i : OrderedIndex A N q) : Finset (OrderedIndex A N q) :=
  Finset.univ.image (fun σ : Equiv.Perm A ↦ fun r ↦ i (σ r))

lemma mem_indexOrbit_self {A : Type*} [Fintype A] [DecidableEq A] {N q : ℕ}
    (i : OrderedIndex A N q) : i ∈ indexOrbit i :=
  Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩

lemma indexOrbit_pos {A : Type*} [Fintype A] [DecidableEq A] {N q : ℕ}
    (i : OrderedIndex A N q) : 0 < (indexOrbit i).card :=
  Finset.card_pos.mpr ⟨i, mem_indexOrbit_self i⟩

lemma indexOrbit_eq_of_mem {A : Type*} [Fintype A] [DecidableEq A] {N q : ℕ}
    {i i' : OrderedIndex A N q} (h : i' ∈ indexOrbit i) :
    indexOrbit i' = indexOrbit i := by
  rcases Finset.mem_image.mp h with ⟨σ₀, _, rfl⟩
  ext j
  simp only [indexOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨σ₀ * τ, funext fun r ↦ rfl⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨σ₀⁻¹ * σ, funext fun r ↦ ?_⟩
    simp [Equiv.Perm.mul_apply]

/-- Number of `none` (`0`) entries in `i : Ind(A)`. -/
def zeroCount {A : Type*} [Fintype A] {N q : ℕ} (i : OrderedIndex A N q) : ℕ :=
  (Finset.univ.filter (fun r : A ↦ i r = none)).card

private def stabilizerZeroEquiv {A : Type*} {N q : ℕ}
    {i : OrderedIndex A N q} (hi : IsBlockAffine i) :
    {σ : Equiv.Perm A // (fun r ↦ i (σ r)) = i} ≃ Equiv.Perm {r : A // i r = none} where
  toFun σ :=
    { toFun := fun r ↦ ⟨σ.1 r.1, (congrFun σ.2 r.1).trans r.2⟩
      invFun := fun r ↦ ⟨σ.1.symm r.1, by
        have h := congrFun σ.2 (σ.1.symm r.1)
        simp only [Equiv.apply_symm_apply] at h
        exact h.symm.trans r.2⟩
      left_inv := fun r ↦ Subtype.ext (σ.1.symm_apply_apply r.1)
      right_inv := fun r ↦ Subtype.ext (σ.1.apply_symm_apply r.1) }
  invFun τ :=
    ⟨{ toFun := fun r ↦ if hr : i r = none then (τ ⟨r, hr⟩).1 else r
       invFun := fun r ↦ if hr : i r = none then (τ.symm ⟨r, hr⟩).1 else r
       left_inv := fun r ↦ by
         dsimp only
         by_cases hr : i r = none
         · rw [dite_eq_left hr, dite_eq_left (τ ⟨r, hr⟩).2]
           exact congrArg Subtype.val (τ.symm_apply_apply ⟨r, hr⟩)
         · rw [dite_eq_right hr, dite_eq_right hr]
       right_inv := fun r ↦ by
         dsimp only
         by_cases hr : i r = none
         · rw [dite_eq_left hr, dite_eq_left (τ.symm ⟨r, hr⟩).2]
           exact congrArg Subtype.val (τ.apply_symm_apply ⟨r, hr⟩)
         · rw [dite_eq_right hr, dite_eq_right hr] }, by
       funext r
       dsimp only [Equiv.coe_fn_mk]
       by_cases hr : i r = none
       · rw [dite_eq_left hr, (τ ⟨r, hr⟩).2, hr]
       · rw [dite_eq_right hr]⟩
  left_inv σ := by
    ext r
    by_cases hr : i r = none
    · simp [hr]
    · simp only [Equiv.coe_fn_mk]
      rw [dite_eq_right hr]
      have hsr : i (σ.1 r) = i r := congrFun σ.2 r
      have hrσ : i (σ.1 r) ≠ none := by rw [hsr]; exact hr
      exact (@IsBlockAffine.injective_of_ne_none A N q i hi (σ.1 r) r hrσ hsr).symm
  right_inv τ := by
    ext ⟨r, hr⟩
    simp [hr]

/-- **Orbit–stabilizer cardinality formula** (`\label{eq:general-orbit-size}`,
`\label{eq:orbit-u}`, `\label{eq:orbit-v}`, `\label{eq:orbit-uv}`): for every block-affine
`i : Ind(A)`, `|[i]| = |A|! / z_i!`. -/
theorem card_indexOrbit_of_blockAffine {A : Type*} [Fintype A] [DecidableEq A] {N q : ℕ}
    {i : OrderedIndex A N q} (hi : IsBlockAffine i) :
    (indexOrbit i).card = (Fintype.card A).factorial / (zeroCount i).factorial := by
  have hfiber : ∀ j ∈ indexOrbit i,
      (Finset.univ.filter (fun σ : Equiv.Perm A ↦ (fun r ↦ i (σ r)) = j)).card =
        (zeroCount i).factorial := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨σ₀, _, rfl⟩
    let eFib :
        {σ : Equiv.Perm A // (fun r ↦ i (σ r)) = (fun r ↦ i (σ₀ r))} ≃
          {τ : Equiv.Perm A // (fun r ↦ i (τ r)) = i} :=
      { toFun := fun σ ↦ ⟨σ.1 * σ₀⁻¹, funext fun r ↦ by
          have h := congrFun σ.2 (σ₀⁻¹ r)
          simp only [Equiv.Perm.mul_apply] at h ⊢
          rw [show σ₀ (σ₀⁻¹ r) = r from σ₀.apply_symm_apply r] at h
          exact h⟩
        invFun := fun τ ↦ ⟨τ.1 * σ₀, funext fun r ↦ by
          have h := congrFun τ.2 (σ₀ r)
          simp only [Equiv.Perm.mul_apply] at h ⊢
          exact h⟩
        left_inv := fun σ ↦ Subtype.ext (inv_mul_cancel_right σ.1 σ₀)
        right_inv := fun τ ↦ Subtype.ext (mul_inv_cancel_right τ.1 σ₀) }
    rw [← Fintype.card_subtype, Fintype.card_congr eFib,
      Fintype.card_congr (stabilizerZeroEquiv hi), Fintype.card_perm, Fintype.card_subtype,
      zeroCount]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm A ↦ fun r ↦ i (σ r))
    (s := Finset.univ) (t := indexOrbit i) (fun σ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  simp_rw [Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_perm] at hsum
  exact Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero _) hsum.symm

/-! ### Canonical coefficients `a`, orbit-constant `ã`, and canonical-support array `b` -/

lemma canonTuple_isNondecreasing {N q d : ℕ} [NeZero q] (α : Fin N → ZMod q)
    (hα : interactionOrder α ≤ d) :
    IsNondecreasingIndex (canonTuple d α hα) := by
  intro r₁ r₂ hr
  dsimp only
  let k := interactionOrder α
  have hcard : k = (charSupp α).card := interactionOrder_def α
  by_cases h₁ : r₁.val < d - k
  · rw [canonTuple_of_lt α hα h₁, symbolCode]
    exact Nat.zero_le _
  · have h₂ : ¬ r₂.val < d - k := by have := Fin.le_def.mp hr; omega
    rw [canonTuple_of_ge α hα h₁, canonTuple_of_ge α hα h₂]
    dsimp only [symbolCode]
    have hm₁ : r₁.val - (d - k) < (charSupp α).card := by
      rw [← hcard]; have := r₁.isLt; omega
    have hm₂ : r₂.val - (d - k) < (charSupp α).card := by
      rw [← hcard]; have := r₂.isLt; omega
    have hidx : (⟨r₁.val - (d - k), hm₁⟩ : Fin (charSupp α).card) ≤
        ⟨r₂.val - (d - k), hm₂⟩ := by
      rw [Fin.le_def]; have := Fin.le_def.mp hr; dsimp; omega
    have hj_le :
        ((charSupp α).orderIsoOfFin rfl ⟨r₁.val - (d - k), hm₁⟩).1 ≤
          ((charSupp α).orderIsoOfFin rfl ⟨r₂.val - (d - k), hm₂⟩).1 :=
      (charSupp α).orderIsoOfFin rfl |>.monotone hidx
    rcases eq_or_lt_of_le hj_le with hjeq | hjlt
    · have hidxeq : (⟨r₁.val - (d - k), hm₁⟩ : Fin (charSupp α).card) =
          ⟨r₂.val - (d - k), hm₂⟩ :=
        ((charSupp α).orderIsoOfFin rfl).injective (Subtype.ext hjeq)
      have hr_eq : r₁.val = r₂.val := by
        have := congrArg Fin.val hidxeq; dsimp at this; omega
      have hfin : r₁ = r₂ := Fin.ext hr_eq
      subst hfin
      exact le_rfl
    · have hj_val_lt :
          ((charSupp α).orderIsoOfFin rfl ⟨r₁.val - (d - k), hm₁⟩).1.val + 1 ≤
            ((charSupp α).orderIsoOfFin rfl ⟨r₂.val - (d - k), hm₂⟩).1.val :=
        Fin.lt_def.mp hjlt
      have hu₁ :
          (nonZeroResidue (α ((charSupp α).orderIsoOfFin rfl
            ⟨r₁.val - (d - k), hm₁⟩).1)
            (mem_charSupp.mp ((charSupp α).orderIsoOfFin rfl
              ⟨r₁.val - (d - k), hm₁⟩).2)).val < q - 1 :=
        Fin.isLt _
      nlinarith

lemma canonTuple_isBlockAffine {N q d : ℕ} [NeZero q] (α : Fin N → ZMod q)
    (hα : interactionOrder α ≤ d) :
    IsBlockAffine (canonTuple d α hα) := by
  intro r₁ r₂ p₁ p₂ h₁ h₂ hp
  let k := interactionOrder α
  have hcard : k = (charSupp α).card := interactionOrder_def α
  by_cases hr₁ : r₁.val < d - k
  · rw [canonTuple_of_lt α hα hr₁] at h₁
    exact absurd h₁ (Option.ne_none_iff_exists'.mpr ⟨p₁, rfl⟩).symm
  · by_cases hr₂ : r₂.val < d - k
    · rw [canonTuple_of_lt α hα hr₂] at h₂
      exact absurd h₂ (Option.ne_none_iff_exists'.mpr ⟨p₂, rfl⟩).symm
    · rw [canonTuple_of_ge α hα hr₁] at h₁
      rw [canonTuple_of_ge α hα hr₂] at h₂
      dsimp only at h₁ h₂
      rw [Option.some.injEq] at h₁ h₂
      subst h₁; subst h₂
      have hinj := ((charSupp α).orderIsoOfFin rfl).injective (Subtype.ext hp)
      have hval := congrArg Fin.val hinj
      dsimp at hval
      exact Fin.ext (by omega)

lemma canonTuple_injective {N q d : ℕ} [NeZero q]
    {α₁ α₂ : Fin N → ZMod q} {hα₁ : interactionOrder α₁ ≤ d} {hα₂ : interactionOrder α₂ ≤ d}
    (heq : canonTuple d α₁ hα₁ = canonTuple d α₂ hα₂) :
    α₁ = α₂ := by
  ext j
  have hmem : ∀ (α : Fin N → ZMod q) (hα : interactionOrder α ≤ d) (j : Fin N) (u : Fin (q - 1)),
      (∃ r : Fin d, canonTuple d α hα r = some (j, u)) ↔
        ∃ hj : α j ≠ 0, nonZeroResidue (α j) hj = u := by
    intro α hα j u
    let k := interactionOrder α
    have hcard : k = (charSupp α).card := interactionOrder_def α
    constructor
    · rintro ⟨r, hr⟩
      by_cases hrlt : r.val < d - k
      · rw [canonTuple_of_lt α hα hrlt] at hr
        exact absurd hr (Option.ne_none_iff_exists'.mpr ⟨(j, u), rfl⟩).symm
      · rw [canonTuple_of_ge α hα hrlt] at hr
        dsimp only at hr
        rw [Option.some.injEq] at hr
        let m : Fin (charSupp α).card :=
          ⟨r.val - (d - k), by rw [← hcard]; have := r.isLt; omega⟩
        have hjm : ((charSupp α).orderIsoOfFin rfl m).1 = j := congrArg Prod.fst hr
        have hj_supp : j ∈ charSupp α := hjm ▸ ((charSupp α).orderIsoOfFin rfl m).2
        refine ⟨mem_charSupp.mp hj_supp, ?_⟩
        have hum := congrArg Prod.snd hr
        dsimp only at hum
        ext
        have h1 := congrArg Fin.val hum
        change (nonZeroResidue (α ((charSupp α).orderIsoOfFin rfl m).1)
            (mem_charSupp.mp ((charSupp α).orderIsoOfFin rfl m).2)).val = u.val at h1
        simpa [hjm] using h1
    · rintro ⟨hj, rfl⟩
      have hj_supp : j ∈ charSupp α := mem_charSupp.mpr hj
      let m : Fin (charSupp α).card := ((charSupp α).orderIsoOfFin rfl).symm ⟨j, hj_supp⟩
      have hm_lt : (d - k) + m.val < d := by have := m.isLt; omega
      refine ⟨⟨(d - k) + m.val, hm_lt⟩, ?_⟩
      have hge : ¬ ((d - k) + m.val < d - k) := by omega
      rw [canonTuple_of_ge α hα hge]
      dsimp only
      let m_lt_card : Fin (charSupp α).card :=
        ⟨((d - k) + m.val) - (d - k), by have := m.isLt; omega⟩
      have hiso : ((charSupp α).orderIsoOfFin rfl m_lt_card) = ⟨j, hj_supp⟩ := by
        have hm_eq : m_lt_card = m := by
          ext; dsimp [m_lt_card]; omega
        rw [hm_eq]
        exact ((charSupp α).orderIsoOfFin rfl).apply_symm_apply ⟨j, hj_supp⟩
      have hiso1 : ((charSupp α).orderIsoOfFin rfl m_lt_card).1 = j :=
        congrArg Subtype.val hiso
      refine congrArg some (Prod.ext ?_ ?_)
      · exact hiso1
      · ext; dsimp only; rw [nonZeroResidue_def, nonZeroResidue_def]
        exact congrArg (fun x : Fin N ↦ (α x).val - 1) hiso1
  by_cases hj₁ : α₁ j = 0
  · by_cases hj₂ : α₂ j = 0
    · rw [hj₁, hj₂]
    · exfalso
      obtain ⟨r, hr⟩ := (hmem α₂ hα₂ j (nonZeroResidue (α₂ j) hj₂)).mpr ⟨hj₂, rfl⟩
      rw [← heq] at hr
      obtain ⟨hj₁', _⟩ := (hmem α₁ hα₁ j _).mp ⟨r, hr⟩
      exact hj₁' hj₁
  · obtain ⟨r, hr⟩ := (hmem α₁ hα₁ j (nonZeroResidue (α₁ j) hj₁)).mpr ⟨hj₁, rfl⟩
    rw [heq] at hr
    obtain ⟨hj₂, hu₂⟩ := (hmem α₂ hα₂ j _).mp ⟨r, hr⟩
    have hval1 := val_nonZeroResidue_add_one (α₁ j) hj₁
    have hval2 := val_nonZeroResidue_add_one (α₂ j) hj₂
    have hu_eq : (nonZeroResidue (α₂ j) hj₂).val = (nonZeroResidue (α₁ j) hj₁).val :=
      congrArg Fin.val hu₂
    exact ZMod.val_injective q (by omega)

private lemma monotone_eq_of_perm {d : ℕ} {f g : Fin d → ℕ}
    (hf : Monotone f) (hg : Monotone g) (σ : Equiv.Perm (Fin d))
    (h : ∀ r : Fin d, f r = g (σ r)) : f = g := by
  have hcard_eq : ∀ x : ℕ,
      (Finset.univ.filter (fun r : Fin d ↦ f r ≤ x)).card =
        (Finset.univ.filter (fun r : Fin d ↦ g r ≤ x)).card := by
    intro x
    have h1 : (Finset.univ.filter (fun r : Fin d ↦ f r ≤ x)).card =
        (Finset.univ.filter (fun r : Fin d ↦ g (σ r) ≤ x)).card := by
      congr 1; ext r; simp [h r]
    rw [h1]
    refine Finset.card_nbij (fun r ↦ σ r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr
    · intro a _ b _ hab
      exact σ.injective hab
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨σ.symm y, Finset.mem_coe.mpr ?_, σ.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact hy
  have hmem_iff : ∀ (h0 : Fin d → ℕ), Monotone h0 → ∀ (r : Fin d) (x : ℕ),
      h0 r ≤ x ↔ r.val < (Finset.univ.filter (fun k : Fin d ↦ h0 k ≤ x)).card := by
    intro h0 hh0 r x
    constructor
    · intro hrx
      have hsub : Finset.univ.filter (fun k : Fin d ↦ k.val < r.val + 1) ⊆
          Finset.univ.filter (fun k : Fin d ↦ h0 k ≤ x) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact (hh0 (Fin.le_def.mpr (by omega))).trans hrx
      have hcard_lt :
          (Finset.univ.filter (fun k : Fin d ↦ k.val < r.val + 1)).card = r.val + 1 := by
        trans (Finset.range (r.val + 1)).card
        · refine Finset.card_nbij (fun k ↦ k.val) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hk)
          · intro a _ b _ hab; exact Fin.ext hab
          · intro m hm
            rw [Finset.mem_coe, Finset.mem_range] at hm
            refine ⟨⟨m, by have := r.isLt; omega⟩, Finset.mem_coe.mpr ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hm
        · exact Finset.card_range _
      have hle := Finset.card_le_card hsub
      rw [hcard_lt] at hle
      omega
    · intro hlt
      by_contra hnot
      push Not at hnot
      have hsub : Finset.univ.filter (fun k : Fin d ↦ h0 k ≤ x) ⊆
          Finset.univ.filter (fun k : Fin d ↦ k.val < r.val) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hge
        have hle : r ≤ k := Fin.le_def.mpr (by omega)
        have := hh0 hle
        linarith
      have hcard_lt : (Finset.univ.filter (fun k : Fin d ↦ k.val < r.val)).card = r.val := by
        trans (Finset.range r.val).card
        · refine Finset.card_nbij (fun k ↦ k.val) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hk)
          · intro a _ b _ hab; exact Fin.ext hab
          · intro m hm
            rw [Finset.mem_coe, Finset.mem_range] at hm
            refine ⟨⟨m, by have := r.isLt; omega⟩, Finset.mem_coe.mpr ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hm
        · exact Finset.card_range _
      have hle := Finset.card_le_card hsub
      rw [hcard_lt] at hle
      omega
  ext r
  apply le_antisymm
  · rw [hmem_iff f hf r (g r), hcard_eq (g r), ← hmem_iff g hg r (g r)]
  · rw [hmem_iff g hg r (f r), ← hcard_eq (f r), ← hmem_iff f hf r (f r)]

lemma IsNondecreasingIndex.eq_of_mem_indexOrbit {d N q : ℕ}
    {j₁ j₂ : OrderedIndex (Fin d) N q}
    (hj₁ : IsNondecreasingIndex j₁) (hj₂ : IsNondecreasingIndex j₂)
    (hmem : j₁ ∈ indexOrbit j₂) : j₁ = j₂ := by
  rcases Finset.mem_image.mp hmem with ⟨σ, _, hσ⟩
  have hcode := monotone_eq_of_perm hj₁ hj₂ σ fun r ↦ congrArg symbolCode (congrFun hσ r).symm
  funext r
  exact symbolCode_injective (congrFun hcode r)

lemma mem_indexOrbit_canonTuple_iff {N q d : ℕ} [NeZero q]
    {α₁ α₂ : Fin N → ZMod q} {hα₁ : interactionOrder α₁ ≤ d} {hα₂ : interactionOrder α₂ ≤ d} :
    canonTuple d α₁ hα₁ ∈ indexOrbit (canonTuple d α₂ hα₂) ↔ α₁ = α₂ := by
  constructor
  · intro hmem
    have heq := (canonTuple_isNondecreasing α₁ hα₁).eq_of_mem_indexOrbit
      (canonTuple_isNondecreasing α₂ hα₂) hmem
    exact canonTuple_injective heq
  · rintro rfl
    exact mem_indexOrbit_self _

/-- The canonical coefficient function `a : Ind_↑([d]) → ℂ` (`\label{eq:canonical-a}`). -/
def canonicalCoeff {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) (j : OrderedIndex (Fin d) N q) : ℂ :=
  if hj : ∃ (α : Fin N → ZMod q) (hα : interactionOrder α ≤ d), canonTuple d α hα = j then
    fourierCoeff f hj.choose
  else 0

lemma canonicalCoeff_canonTuple {N q d : ℕ} [NeZero q]
    (f : (Fin N → CyclicGroup q) → ℂ) (α : Fin N → ZMod q) (hα : interactionOrder α ≤ d) :
    canonicalCoeff d f (canonTuple d α hα) = fourierCoeff f α := by
  have hex : ∃ (β : Fin N → ZMod q) (hβ : interactionOrder β ≤ d),
      canonTuple d β hβ = canonTuple d α hα := ⟨α, hα, rfl⟩
  dsimp only [canonicalCoeff]
  rw [dite_eq_left hex]
  congr 1
  exact canonTuple_injective hex.choose_spec.2

lemma canonicalCoeff_eq_zero_of_not_isNondecreasing {N q d : ℕ} [NeZero q]
    (f : (Fin N → CyclicGroup q) → ℂ) {j : OrderedIndex (Fin d) N q}
    (hj : ¬ IsNondecreasingIndex j) :
    canonicalCoeff d f j = 0 := by
  dsimp only [canonicalCoeff]
  refine dite_eq_right ?_
  rintro ⟨α, hα, rfl⟩
  exact hj (canonTuple_isNondecreasing α hα)

/-- The orbit-constant extension `ã : Ind([d]) → ℂ` (`\label{eq:atilde-def}`). -/
def orbitConstantCoeff {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) (i : OrderedIndex (Fin d) N q) : ℂ :=
  ∑ j ∈ indexOrbit i, canonicalCoeff d f j

/-- The canonical-support extension `b : Ind([d]) → ℂ` (`\label{eq:b-def}`). -/
def canonicalSupportArray {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) (i : OrderedIndex (Fin d) N q) : ℂ :=
  canonicalCoeff d f i

lemma orbitConstantCoeff_canonTuple {N q d : ℕ} [NeZero q]
    (f : (Fin N → CyclicGroup q) → ℂ) (α : Fin N → ZMod q) (hα : interactionOrder α ≤ d) :
    orbitConstantCoeff d f (canonTuple d α hα) = fourierCoeff f α := by
  dsimp only [orbitConstantCoeff]
  rw [Finset.sum_eq_single (canonTuple d α hα)]
  · exact canonicalCoeff_canonTuple f α hα
  · intro j hj hne
    by_cases hex : ∃ (β : Fin N → ZMod q) (hβ : interactionOrder β ≤ d), canonTuple d β hβ = j
    · rcases hex with ⟨β, hβ, rfl⟩
      rw [mem_indexOrbit_canonTuple_iff] at hj
      subst hj
      exact absurd rfl hne
    · dsimp only [canonicalCoeff]; rw [dite_eq_right hex]
  · intro hnot
    exact absurd (mem_indexOrbit_self _) hnot

lemma orbitConstantCoeff_eq_of_mem_indexOrbit {N q d : ℕ} [NeZero q]
    (f : (Fin N → CyclicGroup q) → ℂ) {i i' : OrderedIndex (Fin d) N q}
    (h : i' ∈ indexOrbit i) :
    orbitConstantCoeff d f i' = orbitConstantCoeff d f i := by
  dsimp only [orbitConstantCoeff]
  rw [indexOrbit_eq_of_mem h]

lemma orbitConstantCoeff_eq_zero_of_not_isBlockAffine {N q d : ℕ} [NeZero q]
    (f : (Fin N → CyclicGroup q) → ℂ) {i : OrderedIndex (Fin d) N q}
    (hi : ¬ IsBlockAffine i) :
    orbitConstantCoeff d f i = 0 := by
  dsimp only [orbitConstantCoeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  by_cases hex : ∃ (α : Fin N → ZMod q) (hα : interactionOrder α ≤ d), canonTuple d α hα = j
  · exfalso
    rcases hex with ⟨α, hα, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨σ, _, hσ⟩
    apply hi
    intro r₁ r₂ p₁ p₂ h₁ h₂ hp
    have h1' : canonTuple d α hα (σ.symm r₁) = some p₁ := by
      have := congrFun hσ (σ.symm r₁)
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm.trans h₁
    have h2' : canonTuple d α hα (σ.symm r₂) = some p₂ := by
      have := congrFun hσ (σ.symm r₂)
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm.trans h₂
    exact σ.symm.injective (canonTuple_isBlockAffine α hα _ _ p₁ p₂ h1' h2' hp)
  · dsimp only [canonicalCoeff]; rw [dite_eq_right hex]

lemma norm_canonicalSupportArray_le_orbitConstantCoeff {N q d : ℕ} [NeZero q]
    (f : (Fin N → CyclicGroup q) → ℂ) (i : OrderedIndex (Fin d) N q) :
    ‖canonicalSupportArray d f i‖ ≤ ‖orbitConstantCoeff d f i‖ := by
  dsimp only [canonicalSupportArray, orbitConstantCoeff]
  by_cases hex : ∃ (α : Fin N → ZMod q) (hα : interactionOrder α ≤ d), canonTuple d α hα = i
  · rcases hex with ⟨α, hα, rfl⟩
    have horb : (∑ j ∈ indexOrbit (canonTuple d α hα), canonicalCoeff d f j) = fourierCoeff f α :=
      orbitConstantCoeff_canonTuple f α hα
    rw [canonicalCoeff_canonTuple, horb]
  · have h0 : canonicalCoeff d f i = 0 := by dsimp only [canonicalCoeff]; rw [dite_eq_right hex]
    rw [h0, norm_zero]
    exact norm_nonneg _

/-- Canonical-support `ℓ^{p_d}` identity (`\label{eq:canonical-norm}`):
`‖f̂‖_{ℓ^{p_d}} = (∑_{i ∈ Ind([d])} |b_i|^{p_d})^{1/p_d}` for `f ∈ V_{≤ d}(C_q^N)`. -/
theorem fourierLpNorm_eq_canonicalSupportArray {N q d : ℕ} [NeZero q]
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE d f) :
    fourierLpNorm (bhExponent d) f =
      (∑ i : OrderedIndex (Fin d) N q, ‖canonicalSupportArray d f i‖ ^ bhExponent d) ^
        (1 / bhExponent d) := by
  rw [fourierLpNorm_def]
  by_cases hd0 : d = 0
  · subst hd0
    rw [bhExponent_zero, div_zero, Real.rpow_zero, Real.rpow_zero]
  · congr 1
    have hp_ne : bhExponent d ≠ 0 := (bhExponent_pos (by omega)).ne'
    let S_α := Finset.univ.filter (fun α : Fin N → ZMod q ↦ interactionOrder α ≤ d)
    have hsum_lhs : ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ ^ bhExponent d =
        ∑ α ∈ S_α, ‖fourierCoeff f α‖ ^ bhExponent d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ ?_
      have hgt : d < interactionOrder α :=
        Nat.lt_of_not_le fun hle ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      rw [HasInteractionOrderLE_def] at hf
      rw [hf α hgt, norm_zero, Real.zero_rpow hp_ne]
    let S_i := S_α.image (fun α : Fin N → ZMod q ↦
      if hα : interactionOrder α ≤ d then canonTuple d α hα else fun _ ↦ none)
    have hsum_rhs :
        ∑ i : OrderedIndex (Fin d) N q, ‖canonicalSupportArray d f i‖ ^ bhExponent d =
        ∑ i ∈ S_i, ‖canonicalSupportArray d f i‖ ^ bhExponent d := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
      have hzero : canonicalSupportArray d f i = 0 := by
        dsimp only [canonicalSupportArray, canonicalCoeff]
        refine dite_eq_right ?_
        rintro ⟨α, hα, rfl⟩
        apply hnot
        refine Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, ?_⟩
        rw [dite_eq_left hα]
      rw [hzero, norm_zero, Real.zero_rpow hp_ne]
    rw [hsum_lhs, hsum_rhs]
    refine Finset.sum_bij (fun α hα ↦
        canonTuple d α (Finset.mem_filter.mp hα).2) ?_ ?_ ?_ ?_
    · intro α hα
      have hle := (Finset.mem_filter.mp hα).2
      refine Finset.mem_image.mpr ⟨α, hα, ?_⟩
      rw [dite_eq_left hle]
    · intro α₁ _ α₂ _ heq
      exact canonTuple_injective heq
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨α, hα, rfl⟩
      have hle := (Finset.mem_filter.mp hα).2
      refine ⟨α, hα, ?_⟩
      rw [dite_eq_left hle]
    · intro α hα
      rw [canonicalSupportArray, canonicalCoeff_canonTuple]

/-- **Orbit normalization lemma** (`\label{lem:symmetric-coeff}`,
`\label{eq:symmetric-form-coeff}`): in the ordered coordinate expansion of `L_f`, every index
`i ∈ Ind([d])` carries the coefficient `ã_i / |[i]|`. -/
theorem symmMultilinearForm_eq_sum_orbitConstantCoeff {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) (Z : Fin d → DecoratedSymbol N q → ℂ) :
    symmMultilinearForm d f Z =
      ∑ i : OrderedIndex (Fin d) N q,
        (orbitConstantCoeff d f i / ((indexOrbit i).card : ℂ)) *
          ∏ r : Fin d, Z r (i r) := by
  rw [symmMultilinearForm_apply]
  have hfib_sum : ∀ (α : Fin N → ZMod q) (hα : interactionOrder α ≤ d),
      ((Nat.factorial d : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin d), ∏ r : Fin d, Z r (canonTuple d α hα (σ r))) =
      ∑ i ∈ indexOrbit (canonTuple d α hα),
        (((indexOrbit i).card : ℂ)⁻¹) * ∏ r : Fin d, Z r (i r) := by
    intro α hα
    let c₀ := canonTuple d α hα
    have hcard_perm : ∀ i ∈ indexOrbit c₀,
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (fun r ↦ c₀ (σ r)) = i)).card : ℂ) *
          ((indexOrbit i).card : ℂ) = (Nat.factorial d : ℂ) := by
      intro i hi
      rw [indexOrbit_eq_of_mem hi]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun σ : Equiv.Perm (Fin d) ↦ fun r ↦ c₀ (σ r))
        (s := Finset.univ) (t := indexOrbit c₀)
        (fun σ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hconst : ∀ j ∈ indexOrbit c₀,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (fun r ↦ c₀ (σ r)) = j)).card =
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (fun r ↦ c₀ (σ r)) = i)).card := by
        intro j hj
        rcases Finset.mem_image.mp hi with ⟨σᵢ, _, rfl⟩
        rcases Finset.mem_image.mp hj with ⟨σⱼ, _, rfl⟩
        let e :
            {σ : Equiv.Perm (Fin d) // (fun r ↦ c₀ (σ r)) = (fun r ↦ c₀ (σⱼ r))} ≃
              {σ : Equiv.Perm (Fin d) // (fun r ↦ c₀ (σ r)) = (fun r ↦ c₀ (σᵢ r))} :=
          { toFun := fun σ ↦ ⟨σ.1 * σⱼ⁻¹ * σᵢ, funext fun r ↦ by
              have h := congrFun σ.2 ((σⱼ⁻¹ * σᵢ) r)
              simp only [Equiv.Perm.mul_apply] at h ⊢
              simpa [Equiv.apply_symm_apply] using h⟩
            invFun := fun σ ↦ ⟨σ.1 * σᵢ⁻¹ * σⱼ, funext fun r ↦ by
              have h := congrFun σ.2 ((σᵢ⁻¹ * σⱼ) r)
              simp only [Equiv.Perm.mul_apply] at h ⊢
              simpa [Equiv.apply_symm_apply] using h⟩
            left_inv := fun σ ↦ Subtype.ext (by ext r; simp)
            right_inv := fun σ ↦ Subtype.ext (by ext r; simp) }
        rw [← Fintype.card_subtype, ← Fintype.card_subtype, Fintype.card_congr e]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, mul_comm] at hfib
      exact_mod_cast hfib.symm
    have hsplit : ∑ σ : Equiv.Perm (Fin d), ∏ r : Fin d, Z r (c₀ (σ r)) =
        ∑ i ∈ indexOrbit c₀,
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (fun r ↦ c₀ (σ r)) = i)).card : ℂ) *
            ∏ r : Fin d, Z r (i r) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun σ : Equiv.Perm (Fin d) ↦ fun r ↦ c₀ (σ r))
        (t := indexOrbit c₀) (fun σ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (fun r ↦ c₀ (σ r)) = i),
          ∏ r : Fin d, Z r (c₀ (σ r)) =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (fun r ↦ c₀ (σ r)) = i),
            ∏ r : Fin d, Z r (i r) := by
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have heq := (Finset.mem_filter.mp hσ).2
        congr 1; ext r; rw [congrFun heq r]
      rw [hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hfac_ne : (Nat.factorial d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have horb_ne : ((indexOrbit i).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (indexOrbit_pos i).ne'
    have hc := hcard_perm i hi
    rw [← mul_assoc]
    congr 1
    rw [inv_mul_eq_iff_eq_mul₀ hfac_ne]
    exact eq_mul_inv_iff_mul_eq₀ horb_ne |>.mpr hc
  have h1 : ∑ α : Fin N → ZMod q,
      (if hα : interactionOrder α ≤ d then
        fourierCoeff f α * ((Nat.factorial d : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin d), ∏ r : Fin d, Z r (canonTuple d α hα (σ r)))
      else 0) =
      ∑ α : Fin N → ZMod q,
        if hα : interactionOrder α ≤ d then
          ∑ i ∈ indexOrbit (canonTuple d α hα),
            (fourierCoeff f α / ((indexOrbit i).card : ℂ)) * ∏ r : Fin d, Z r (i r)
        else 0 := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs with hα
    · rw [hfib_sum α hα, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_eq_mul_inv, mul_assoc]
    · rfl
  rw [h1]
  have h2 : ∀ (α : Fin N → ZMod q) (hα : interactionOrder α ≤ d),
      (∑ i ∈ indexOrbit (canonTuple d α hα),
        (fourierCoeff f α / ((indexOrbit i).card : ℂ)) * ∏ r : Fin d, Z r (i r)) =
      ∑ i : OrderedIndex (Fin d) N q,
        if i ∈ indexOrbit (canonTuple d α hα) then
          (fourierCoeff f α / ((indexOrbit i).card : ℂ)) * ∏ r : Fin d, Z r (i r)
        else 0 := by
    intro α hα
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  have h3 : ∑ α : Fin N → ZMod q,
      (if hα : interactionOrder α ≤ d then
        ∑ i ∈ indexOrbit (canonTuple d α hα),
          (fourierCoeff f α / ((indexOrbit i).card : ℂ)) * ∏ r : Fin d, Z r (i r)
      else 0) =
      ∑ i : OrderedIndex (Fin d) N q,
        ∑ α : Fin N → ZMod q,
          if hα : interactionOrder α ≤ d then
            if i ∈ indexOrbit (canonTuple d α hα) then
              (fourierCoeff f α / ((indexOrbit i).card : ℂ)) * ∏ r : Fin d, Z r (i r)
            else 0
          else 0 := by
    have hsplit : (∑ α : Fin N → ZMod q,
        if hα : interactionOrder α ≤ d then
          ∑ i ∈ indexOrbit (canonTuple d α hα),
            (fourierCoeff f α / ((indexOrbit i).card : ℂ)) * ∏ r : Fin d, Z r (i r)
        else 0) =
        ∑ α : Fin N → ZMod q, ∑ i : OrderedIndex (Fin d) N q,
          if hα : interactionOrder α ≤ d then
            if i ∈ indexOrbit (canonTuple d α hα) then
              (fourierCoeff f α / ((indexOrbit i).card : ℂ)) * ∏ r : Fin d, Z r (i r)
            else 0
          else 0 := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      split_ifs with hα
      · exact h2 α hα
      · simp
    rw [hsplit, Finset.sum_comm]
  rw [h3]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum_coeff : (∑ α : Fin N → ZMod q,
      if hα : interactionOrder α ≤ d then
        if i ∈ indexOrbit (canonTuple d α hα) then
          (fourierCoeff f α / ((indexOrbit i).card : ℂ)) * ∏ r : Fin d, Z r (i r)
        else 0
      else 0) =
      (∑ α : Fin N → ZMod q,
        if hα : interactionOrder α ≤ d then
          if canonTuple d α hα ∈ indexOrbit i then fourierCoeff f α else 0
        else 0) / ((indexOrbit i).card : ℂ) * ∏ r : Fin d, Z r (i r) := by
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα : interactionOrder α ≤ d
    · simp only [hα, dite_true]
      have hiff : i ∈ indexOrbit (canonTuple d α hα) ↔ canonTuple d α hα ∈ indexOrbit i :=
        ⟨fun hm ↦ (indexOrbit_eq_of_mem hm) ▸ mem_indexOrbit_self _,
         fun hm ↦ (indexOrbit_eq_of_mem hm) ▸ mem_indexOrbit_self _⟩
      by_cases hm : canonTuple d α hα ∈ indexOrbit i
      · have hm' : i ∈ indexOrbit (canonTuple d α hα) := hiff.mpr hm
        simp [hm, hm', div_eq_mul_inv]
      · have hm' : i ∉ indexOrbit (canonTuple d α hα) := fun h ↦ hm (hiff.mp h)
        simp [hm, hm']
    · simp [hα]
  rw [hsum_coeff]
  congr 2
  dsimp only [orbitConstantCoeff]
  have hsum_orb : ∑ j ∈ indexOrbit i, canonicalCoeff d f j =
      ∑ j ∈ indexOrbit i,
        ∑ α : Fin N → ZMod q,
          if hα : interactionOrder α ≤ d then
            if canonTuple d α hα = j then fourierCoeff f α else 0
          else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hex : ∃ (α : Fin N → ZMod q) (hα : interactionOrder α ≤ d), canonTuple d α hα = j
    · rcases hex with ⟨α₀, hα₀, rfl⟩
      rw [canonicalCoeff_canonTuple, Finset.sum_eq_single α₀]
      · simp [hα₀]
      · intro α _ hne
        split_ifs with hα heq
        · exact absurd (canonTuple_injective heq) hne
        · rfl
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
    · have h0 : canonicalCoeff d f j = 0 := by dsimp only [canonicalCoeff]; rw [dite_eq_right hex]
      rw [h0, Finset.sum_eq_zero]
      intro α _
      split_ifs with hα heq
      · exact absurd ⟨α, hα, heq⟩ hex
      · rfl
      · rfl
  rw [hsum_orb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : interactionOrder α ≤ d
  · simp only [hα, dite_true]
    have hsingle : ∀ j ∈ indexOrbit i,
        (if canonTuple d α hα = j then fourierCoeff f α else 0) =
          if j = canonTuple d α hα then fourierCoeff f α else 0 := by
      intro j _
      by_cases hj : j = canonTuple d α hα
      · simp [hj]
      · simp [hj, Ne.symm hj]
    rw [Finset.sum_congr rfl hsingle]
    by_cases hmem : canonTuple d α hα ∈ indexOrbit i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
      symm
      rw [Finset.sum_eq_single (canonTuple d α hα)]
      · simp
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hj) hmem
  · simp [hα]

/-! ### Two-block form, orbit-ratio bound, and Blei reduction recurrence -/

/-- Reassemble `i_S ∈ Ind(S)` and `j_{Sᶜ} ∈ Ind(Sᶜ)` into `i_S ⊕ j_{Sᶜ} ∈ Ind([d])`. -/
def combineOrderedIndex {d N q : ℕ} (S : Finset (Fin d))
    (iS : OrderedIndex S N q) (jSc : OrderedIndex {r : Fin d // r ∉ S} N q) :
    OrderedIndex (Fin d) N q :=
  Interpolation.combineBlockIndex S iS jSc

lemma combineOrderedIndex_def {d N q : ℕ} (S : Finset (Fin d))
    (iS : OrderedIndex S N q) (jSc : OrderedIndex {r : Fin d // r ∉ S} N q) :
    combineOrderedIndex S iS jSc = Interpolation.combineBlockIndex S iS jSc := by rfl

/-- Block character `x^{i_S} = ∏_{r ∈ S} ζ(x)_{i_S(r)}` (`\label{eq:xu-yv}`). -/
def blockChar {d N q : ℕ} (S : Finset (Fin d))
    (iS : OrderedIndex S N q) (x : Fin N → CyclicGroup q) : ℂ :=
  ∏ r : S, cyclicEmbed x (iS r)

lemma blockChar_def {d N q : ℕ} (S : Finset (Fin d))
    (iS : OrderedIndex S N q) (x : Fin N → CyclicGroup q) :
    blockChar S iS x = ∏ r : S, cyclicEmbed x (iS r) := by rfl

/-- Complementary block character `y^{j_{Sᶜ}} = ∏_{r ∉ S} ζ(y)_{j_{Sᶜ}(r)}` (`\label{eq:xu-yv}`). -/
def compBlockChar {d N q : ℕ} (S : Finset (Fin d))
    (jSc : OrderedIndex {r : Fin d // r ∉ S} N q) (y : Fin N → CyclicGroup q) : ℂ :=
  ∏ r : {r : Fin d // r ∉ S}, cyclicEmbed y (jSc r)

lemma compBlockChar_def {d N q : ℕ} (S : Finset (Fin d))
    (jSc : OrderedIndex {r : Fin d // r ∉ S} N q) (y : Fin N → CyclicGroup q) :
    compBlockChar S jSc y = ∏ r : {r : Fin d // r ∉ S}, cyclicEmbed y (jSc r) := by rfl

/-- Two-block coefficient `C^S_{i_S, j_{Sᶜ}} = (|[i_S]| |[j_{Sᶜ}]| / |[i_S ⊕ j_{Sᶜ}]|) ã`
(`\label{eq:CuvS}`). -/
def twoBlockCoeff {d N q : ℕ} [NeZero q] (S : Finset (Fin d))
    (f : (Fin N → CyclicGroup q) → ℂ)
    (iS : OrderedIndex S N q) (jSc : OrderedIndex {r : Fin d // r ∉ S} N q) : ℂ :=
  (((indexOrbit iS).card * (indexOrbit jSc).card : ℕ) : ℂ) /
    ((indexOrbit (combineOrderedIndex S iS jSc)).card : ℂ) *
      orbitConstantCoeff d f (combineOrderedIndex S iS jSc)

lemma twoBlockCoeff_def {d N q : ℕ} [NeZero q] (S : Finset (Fin d))
    (f : (Fin N → CyclicGroup q) → ℂ)
    (iS : OrderedIndex S N q) (jSc : OrderedIndex {r : Fin d // r ∉ S} N q) :
    twoBlockCoeff S f iS jSc =
      (((indexOrbit iS).card * (indexOrbit jSc).card : ℕ) : ℂ) /
        ((indexOrbit (combineOrderedIndex S iS jSc)).card : ℂ) *
          orbitConstantCoeff d f (combineOrderedIndex S iS jSc) := by rfl

/-- **Combinatorial orbit-ratio bound** (`\label{eq:orbit-ratio}`):
when `i_S ⊕ j_{Sᶜ}` is block-affine and `|S| = m`,
`|[i_S ⊕ j_{Sᶜ}]| / (|[i_S]| |[j_{Sᶜ}]|) ≤ choose d m`. -/
theorem orbit_ratio_le_choose {d m N q : ℕ} (S : Finset (Fin d)) (hS : S.card = m)
    (iS : OrderedIndex S N q) (jSc : OrderedIndex {r : Fin d // r ∉ S} N q)
    (haff : IsBlockAffine (combineOrderedIndex S iS jSc)) :
    ((indexOrbit (combineOrderedIndex S iS jSc)).card : ℝ) /
      (((indexOrbit iS).card * (indexOrbit jSc).card : ℕ) : ℝ) ≤ (d.choose m : ℝ) := by
  have hm_le : m ≤ d := by
    rw [← hS]; exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
  have haff_S : IsBlockAffine iS := by
    intro r₁ r₂ p₁ p₂ h₁ h₂ hp
    have h1' : combineOrderedIndex S iS jSc r₁.1 = some p₁ := by
      simp [combineOrderedIndex, r₁.2, h₁]
    have h2' : combineOrderedIndex S iS jSc r₂.1 = some p₂ := by
      simp [combineOrderedIndex, r₂.2, h₂]
    exact Subtype.ext (haff r₁.1 r₂.1 p₁ p₂ h1' h2' hp)
  have haff_Sc : IsBlockAffine jSc := by
    intro r₁ r₂ p₁ p₂ h₁ h₂ hp
    have h1' : combineOrderedIndex S iS jSc r₁.1 = some p₁ := by
      simp [combineOrderedIndex, r₁.2, h₁]
    have h2' : combineOrderedIndex S iS jSc r₂.1 = some p₂ := by
      simp [combineOrderedIndex, r₂.2, h₂]
    exact Subtype.ext (haff r₁.1 r₂.1 p₁ p₂ h1' h2' hp)
  have hz_split : zeroCount (combineOrderedIndex S iS jSc) = zeroCount iS + zeroCount jSc := by
    dsimp only [zeroCount]
    rw [← Finset.card_filter_add_card_filter_not (fun r : Fin d ↦ r ∈ S)]
    congr 1
    · trans (Finset.univ.filter (fun r : S ↦ iS r = none)).card
      · refine Finset.card_bij (fun r hr ↦ ⟨r, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_
        · intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hr0, hrS⟩
          rw [Finset.mem_filter] at hr0
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [combineOrderedIndex, hrS] using hr0.2
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro r hr
          have hr0 := (Finset.mem_filter.mp hr).2
          refine ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp [combineOrderedIndex, r.2, hr0]⟩, r.2⟩, rfl⟩
      · rfl
    · trans (Finset.univ.filter (fun r : {r : Fin d // r ∉ S} ↦ jSc r = none)).card
      · refine Finset.card_bij (fun r hr ↦ ⟨r, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_
        · intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hr0, hrS⟩
          rw [Finset.mem_filter] at hr0
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [combineOrderedIndex, hrS] using hr0.2
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro r hr
          have hr0 := (Finset.mem_filter.mp hr).2
          refine ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp [combineOrderedIndex, r.2, hr0]⟩, r.2⟩, rfl⟩
      · rfl
  have hzS_le : zeroCount iS ≤ m := by
    rw [← hS]; exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_coe S)
  have hSc_card : Fintype.card {r : Fin d // r ∉ S} = d - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  have hzSc_le : zeroCount jSc ≤ d - m := by
    rw [← hSc_card]; exact (Finset.card_filter_le _ _).trans_eq rfl
  have hc_comb := card_indexOrbit_of_blockAffine haff
  have hc_S := card_indexOrbit_of_blockAffine haff_S
  have hc_Sc := card_indexOrbit_of_blockAffine haff_Sc
  rw [Fintype.card_fin] at hc_comb
  rw [Fintype.card_coe, hS] at hc_S
  rw [hSc_card] at hc_Sc
  let z₁ := zeroCount iS
  let z₂ := zeroCount jSc
  have hdiv1 : (z₁ + z₂).factorial ∣ d.factorial := Nat.factorial_dvd_factorial (by omega)
  have hdiv2 : z₁.factorial ∣ m.factorial := Nat.factorial_dvd_factorial hzS_le
  have hdiv3 : z₂.factorial ∣ (d - m).factorial := Nat.factorial_dvd_factorial hzSc_le
  have hnat_eq : (indexOrbit (combineOrderedIndex S iS jSc)).card * (z₁ + z₂).choose z₁ =
      d.choose m * ((indexOrbit iS).card * (indexOrbit jSc).card) := by
    have h1 : (indexOrbit (combineOrderedIndex S iS jSc)).card * (z₁ + z₂).factorial =
        d.factorial := by
      rw [hc_comb, hz_split]
      exact Nat.div_mul_cancel hdiv1
    have h2 : (indexOrbit iS).card * z₁.factorial = m.factorial := by
      rw [hc_S]; exact Nat.div_mul_cancel hdiv2
    have h3 : (indexOrbit jSc).card * z₂.factorial = (d - m).factorial := by
      rw [hc_Sc]; exact Nat.div_mul_cancel hdiv3
    have hch1 : d.choose m * m.factorial * (d - m).factorial = d.factorial :=
      Nat.choose_mul_factorial_mul_factorial hm_le
    have hch2 : (z₁ + z₂).choose z₁ * z₁.factorial * z₂.factorial = (z₁ + z₂).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right z₁ z₂)
      rwa [Nat.add_sub_cancel_left] at h
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos z₁) (Nat.factorial_pos z₂))
    calc (indexOrbit (combineOrderedIndex S iS jSc)).card * (z₁ + z₂).choose z₁ *
            (z₁.factorial * z₂.factorial)
        = (indexOrbit (combineOrderedIndex S iS jSc)).card *
            ((z₁ + z₂).choose z₁ * z₁.factorial * z₂.factorial) := by ring
      _ = (indexOrbit (combineOrderedIndex S iS jSc)).card * (z₁ + z₂).factorial := by rw [hch2]
      _ = d.factorial := h1
      _ = d.choose m * m.factorial * (d - m).factorial := hch1.symm
      _ = d.choose m * ((indexOrbit iS).card * z₁.factorial) *
            ((indexOrbit jSc).card * z₂.factorial) := by rw [h2, h3]
      _ = d.choose m * ((indexOrbit iS).card * (indexOrbit jSc).card) *
            (z₁.factorial * z₂.factorial) := by ring
  have hden_pos : (0 : ℝ) < (((indexOrbit iS).card * (indexOrbit jSc).card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (indexOrbit_pos iS) (indexOrbit_pos jSc))
  rw [div_le_iff₀ hden_pos]
  have hch_ge1 : 1 ≤ (z₁ + z₂).choose z₁ := Nat.choose_pos (Nat.le_add_right z₁ z₂)
  have hnat_le : (indexOrbit (combineOrderedIndex S iS jSc)).card ≤
      d.choose m * ((indexOrbit iS).card * (indexOrbit jSc).card) := by
    calc (indexOrbit (combineOrderedIndex S iS jSc)).card
        ≤ (indexOrbit (combineOrderedIndex S iS jSc)).card * (z₁ + z₂).choose z₁ :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ = d.choose m * ((indexOrbit iS).card * (indexOrbit jSc).card) := hnat_eq
  exact_mod_cast hnat_le

/-- Orbit-normalization bound `|ã_{i_S ⊕ j_{Sᶜ}}| ≤ choose d m · |C^S_{i_S, j_{Sᶜ}}|`
(`\label{eq:atilde-C-bound}`). -/
theorem norm_orbitConstantCoeff_le_choose_mul_twoBlockCoeff {d m N q : ℕ} [NeZero q]
    (S : Finset (Fin d)) (hS : S.card = m)
    (f : (Fin N → CyclicGroup q) → ℂ)
    (iS : OrderedIndex S N q) (jSc : OrderedIndex {r : Fin d // r ∉ S} N q) :
    ‖orbitConstantCoeff d f (combineOrderedIndex S iS jSc)‖ ≤
      (d.choose m : ℝ) * ‖twoBlockCoeff S f iS jSc‖ := by
  by_cases haff : IsBlockAffine (combineOrderedIndex S iS jSc)
  · dsimp only [twoBlockCoeff]
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hnum_pos : (0 : ℝ) < (((indexOrbit iS).card * (indexOrbit jSc).card : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (indexOrbit_pos iS) (indexOrbit_pos jSc))
    have hden_pos : (0 : ℝ) < ((indexOrbit (combineOrderedIndex S iS jSc)).card : ℝ) :=
      Nat.cast_pos.mpr (indexOrbit_pos _)
    have hratio := orbit_ratio_le_choose S hS iS jSc haff
    set R : ℝ := (((indexOrbit iS).card * (indexOrbit jSc).card : ℕ) : ℝ) /
        ((indexOrbit (combineOrderedIndex S iS jSc)).card : ℝ) *
        ‖orbitConstantCoeff d f (combineOrderedIndex S iS jSc)‖
    have hR : 0 ≤ R := by positivity
    have hid : ‖orbitConstantCoeff d f (combineOrderedIndex S iS jSc)‖ =
        (((indexOrbit (combineOrderedIndex S iS jSc)).card : ℝ) /
          (((indexOrbit iS).card * (indexOrbit jSc).card : ℕ) : ℝ)) * R := by
      dsimp only [R]; field_simp [hnum_pos.ne', hden_pos.ne']
    rw [hid]
    exact mul_le_mul_of_nonneg_right hratio hR
  · have h0 := orbitConstantCoeff_eq_zero_of_not_isBlockAffine f haff
    simp [twoBlockCoeff, h0]

private noncomputable def sortPerm {A : Type*} [Fintype A] [LinearOrder A]
    {N q : ℕ} (i : OrderedIndex A N q) : Equiv.Perm A :=
  let e : Fin (Fintype.card A) ≃o A := Fintype.orderIsoFinOfCardEq A rfl
  let fNat : Fin (Fintype.card A) → ℕ := fun k ↦ symbolCode (i (e k))
  (e.toEquiv.symm.trans (Tuple.sort fNat)).trans e.toEquiv

private lemma sortPerm_isNondecreasing {A : Type*} [Fintype A] [LinearOrder A]
    {N q : ℕ} (i : OrderedIndex A N q) :
    IsNondecreasingIndex (fun r ↦ i (sortPerm i r)) := by
  intro r₁ r₂ hr
  let e : Fin (Fintype.card A) ≃o A := Fintype.orderIsoFinOfCardEq A rfl
  let fNat : Fin (Fintype.card A) → ℕ := fun k ↦ symbolCode (i (e k))
  have hmono : Monotone (fNat ∘ Tuple.sort fNat) := Tuple.monotone_sort fNat
  have hle : e.symm r₁ ≤ e.symm r₂ := e.symm.monotone hr
  have hm := hmono hle
  simpa [sortPerm, fNat, Function.comp_def, Equiv.trans_apply, OrderIso.toEquiv_symm,
    RelIso.coe_fn_toEquiv] using hm

private lemma isNondecreasingIndex_eq_of_mem_indexOrbit_general
    {A : Type*} [Fintype A] [LinearOrder A] [DecidableEq A] {N q : ℕ}
    {j₁ j₂ : OrderedIndex A N q}
    (hj₁ : IsNondecreasingIndex j₁) (hj₂ : IsNondecreasingIndex j₂)
    (hmem : j₁ ∈ indexOrbit j₂) : j₁ = j₂ := by
  let e : Fin (Fintype.card A) ≃o A := Fintype.orderIsoFinOfCardEq A rfl
  rcases Finset.mem_image.mp hmem with ⟨σ, _, hσ⟩
  let f1 : Fin (Fintype.card A) → ℕ := fun k ↦ symbolCode (j₁ (e k))
  let f2 : Fin (Fintype.card A) → ℕ := fun k ↦ symbolCode (j₂ (e k))
  let σFin : Equiv.Perm (Fin (Fintype.card A)) :=
    (e.toEquiv.trans σ).trans e.toEquiv.symm
  have hf1 : Monotone f1 := fun a b hab ↦ hj₁ (e.monotone hab)
  have hf2 : Monotone f2 := fun a b hab ↦ hj₂ (e.monotone hab)
  have hperm : ∀ k : Fin (Fintype.card A), f1 k = f2 (σFin k) := by
    intro k
    dsimp only [f1, f2, σFin]
    simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
    change symbolCode (j₁ (e k)) = symbolCode (j₂ (e (e.symm (σ (e k)))))
    rw [e.apply_symm_apply]
    exact congrArg symbolCode (congrFun hσ (e k)).symm
  have hcode := monotone_eq_of_perm hf1 hf2 σFin hperm
  funext r
  have hkr := congrFun hcode (e.symm r)
  dsimp only [f1, f2] at hkr
  rw [e.apply_symm_apply] at hkr
  exact symbolCode_injective hkr

private noncomputable def canonRep {A : Type*} [Fintype A] [LinearOrder A]
    {N q : ℕ} (i : OrderedIndex A N q) : {j : OrderedIndex A N q // IsNondecreasingIndex j} :=
  ⟨fun r ↦ i (sortPerm i r), sortPerm_isNondecreasing i⟩

private lemma canonRep_mem_indexOrbit {A : Type*} [Fintype A] [LinearOrder A] [DecidableEq A]
    {N q : ℕ} (i : OrderedIndex A N q) : (canonRep i).1 ∈ indexOrbit i :=
  Finset.mem_image.mpr ⟨sortPerm i, Finset.mem_univ _, rfl⟩

private lemma canonRep_eq_iff {A : Type*} [Fintype A] [LinearOrder A] [DecidableEq A]
    {N q : ℕ} (i : OrderedIndex A N q) (j : {j : OrderedIndex A N q // IsNondecreasingIndex j}) :
    canonRep i = j ↔ i ∈ indexOrbit j.1 := by
  constructor
  · rintro rfl
    have hmem := canonRep_mem_indexOrbit i
    change i ∈ indexOrbit (canonRep i).1
    rw [indexOrbit_eq_of_mem hmem]
    exact mem_indexOrbit_self i
  · intro hmem
    apply Subtype.ext
    apply isNondecreasingIndex_eq_of_mem_indexOrbit_general (canonRep i).2 j.2
    have horb := indexOrbit_eq_of_mem hmem
    have hmem1 := canonRep_mem_indexOrbit i
    rwa [horb] at hmem1

private def combinePerm {d : ℕ} (S : Finset (Fin d))
    (σS : Equiv.Perm S) (σSc : Equiv.Perm {r : Fin d // r ∉ S}) : Equiv.Perm (Fin d) where
  toFun r := if hr : r ∈ S then (σS ⟨r, hr⟩).1 else (σSc ⟨r, hr⟩).1
  invFun r := if hr : r ∈ S then (σS.symm ⟨r, hr⟩).1 else (σSc.symm ⟨r, hr⟩).1
  left_inv r := by
    dsimp only
    by_cases hr : r ∈ S
    · rw [dite_eq_left hr, dite_eq_left (σS ⟨r, hr⟩).2]
      exact congrArg Subtype.val (σS.symm_apply_apply ⟨r, hr⟩)
    · rw [dite_eq_right hr, dite_eq_right (σSc ⟨r, hr⟩).2]
      exact congrArg Subtype.val (σSc.symm_apply_apply ⟨r, hr⟩)
  right_inv r := by
    dsimp only
    by_cases hr : r ∈ S
    · rw [dite_eq_left hr, dite_eq_left (σS.symm ⟨r, hr⟩).2]
      exact congrArg Subtype.val (σS.apply_symm_apply ⟨r, hr⟩)
    · rw [dite_eq_right hr, dite_eq_right (σSc.symm ⟨r, hr⟩).2]
      exact congrArg Subtype.val (σSc.apply_symm_apply ⟨r, hr⟩)

private lemma combineOrderedIndex_mem_indexOrbit {d N q : ℕ} (S : Finset (Fin d))
    (iS : OrderedIndex S N q) (jSc : OrderedIndex {r : Fin d // r ∉ S} N q) :
    combineOrderedIndex S (canonRep iS).1 (canonRep jSc).1 ∈
      indexOrbit (combineOrderedIndex S iS jSc) := by
  refine Finset.mem_image.mpr ⟨combinePerm S (sortPerm iS) (sortPerm jSc), Finset.mem_univ _, ?_⟩
  ext r
  by_cases hr : r ∈ S
  · simp [combineOrderedIndex, combinePerm, canonRep, hr, (sortPerm iS ⟨r, hr⟩).2]
  · simp [combineOrderedIndex, combinePerm, canonRep, hr, (sortPerm jSc ⟨r, hr⟩).2]

private def orderedBlockEquiv {d N q : ℕ} (S : Finset (Fin d)) :
    OrderedIndex S N q × OrderedIndex {r : Fin d // r ∉ S} N q ≃
      OrderedIndex (Fin d) N q where
  toFun p := combineOrderedIndex S p.1 p.2
  invFun i := (fun r ↦ i r.1, fun r ↦ i r.1)
  left_inv p := by
    ext r
    · simp [combineOrderedIndex, r.2]
    · simp [combineOrderedIndex, r.2]
  right_inv i := by
    ext r
    by_cases hr : r ∈ S <;> simp [combineOrderedIndex, hr]

private lemma sum_comp_canonRep {A : Type*} [Fintype A] [LinearOrder A] [DecidableEq A] {N q : ℕ}
    (g : OrderedIndex A N q → ℂ)
    (hg : ∀ u v : OrderedIndex A N q, u ∈ indexOrbit v → g u = g v) :
    (∑ u : OrderedIndex A N q, g u) =
      ∑ j : {j : OrderedIndex A N q // IsNondecreasingIndex j},
        ((indexOrbit j.1).card : ℂ) * g j.1 := by
  let nondec : Finset (OrderedIndex A N q) :=
    Finset.univ.filter (fun j : OrderedIndex A N q ↦ IsNondecreasingIndex j)
  have huniv :
      (Finset.univ : Finset (OrderedIndex A N q)) = nondec.biUnion indexOrbit := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_biUnion, nondec, Finset.mem_filter, true_and, true_iff]
    exact ⟨(canonRep u).1, (canonRep u).2, (canonRep_eq_iff u (canonRep u)).mp rfl⟩
  have hdisj : (nondec : Set (OrderedIndex A N q)).PairwiseDisjoint indexOrbit := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at hj₁ hj₂
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    apply hne
    apply isNondecreasingIndex_eq_of_mem_indexOrbit_general hj₁.2 hj₂.2
    have hself := mem_indexOrbit_self j₁
    rwa [← indexOrbit_eq_of_mem hu₁, indexOrbit_eq_of_mem hu₂] at hself
  rw [huniv, Finset.sum_biUnion hdisj]
  have hcongr : ∑ j ∈ nondec, ∑ u ∈ indexOrbit j, g u =
      ∑ j ∈ nondec, ((indexOrbit j).card : ℂ) * g j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : ∑ u ∈ indexOrbit j, g u = ∑ _u ∈ indexOrbit j, g j :=
      Finset.sum_congr rfl fun u hu ↦ hg u j hu
    rw [hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hcongr]
  refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Mixed evaluation identity** (`\label{lem:mixed-evaluation}`, `\label{eq:mixed-evaluation}`):
for `S ⊆ [d]` and `x, y ∈ C_q^N`, evaluating `L_f` with `ζ(x)` on `S` and `ζ(y)` on `Sᶜ` yields
`∑_{i_S ∈ Ind_↑(S)} ∑_{j_{Sᶜ} ∈ Ind_↑(Sᶜ)} C^S_{i_S, j_{Sᶜ}} x^{i_S} y^{j_{Sᶜ}}`. -/
theorem mixed_evaluation_identity {d N q : ℕ} [NeZero q] (S : Finset (Fin d))
    (f : (Fin N → CyclicGroup q) → ℂ) (x y : Fin N → CyclicGroup q) :
    symmMultilinearForm d f
        (fun r : Fin d ↦ if r ∈ S then cyclicEmbed x else cyclicEmbed y) =
      ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
        ∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
          twoBlockCoeff S f iS.1 jSc.1 * blockChar S iS.1 x * compBlockChar S jSc.1 y := by
  rw [symmMultilinearForm_eq_sum_orbitConstantCoeff,
    ← Fintype.sum_equiv (orderedBlockEquiv S) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hprod_split : ∀ (uS : OrderedIndex S N q) (vSc : OrderedIndex {r : Fin d // r ∉ S} N q),
      (∏ r : Fin d,
        (if r ∈ S then cyclicEmbed x else cyclicEmbed y)
          (orderedBlockEquiv S (uS, vSc) r)) =
      blockChar S uS x * compBlockChar S vSc y := by
    intro uS vSc
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin d ↦ r ∈ S)]
    have hL : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ r ∈ S),
        (if r ∈ S then cyclicEmbed x else cyclicEmbed y)
          (orderedBlockEquiv S (uS, vSc) r)) = blockChar S uS x := by
      rw [Finset.prod_subtype (Finset.univ.filter (fun r : Fin d ↦ r ∈ S)) (p := fun r ↦ r ∈ S)
        (fun r ↦ by simp)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [orderedBlockEquiv, combineOrderedIndex, r.2]
    have hR : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ r ∉ S),
        (if r ∈ S then cyclicEmbed x else cyclicEmbed y)
          (orderedBlockEquiv S (uS, vSc) r)) = compBlockChar S vSc y := by
      rw [Finset.prod_subtype (Finset.univ.filter (fun r : Fin d ↦ r ∉ S)) (p := fun r ↦ r ∉ S)
        (fun r ↦ by simp)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [orderedBlockEquiv, combineOrderedIndex, r.2]
    have hnot : (Finset.univ.filter (fun r : Fin d ↦ ¬ r ∈ S)) =
        Finset.univ.filter (fun r : Fin d ↦ r ∉ S) := rfl
    rw [hnot, hL, hR]
  let G : OrderedIndex S N q → OrderedIndex {r : Fin d // r ∉ S} N q → ℂ := fun uS vSc ↦
    (orbitConstantCoeff d f (combineOrderedIndex S uS vSc) /
      ((indexOrbit (combineOrderedIndex S uS vSc)).card : ℂ)) *
      (blockChar S uS x * compBlockChar S vSc y)
  have hterm_eq : ∀ (uS : OrderedIndex S N q) (vSc : OrderedIndex {r : Fin d // r ∉ S} N q),
      (orbitConstantCoeff d f (orderedBlockEquiv S (uS, vSc)) /
        ((indexOrbit (orderedBlockEquiv S (uS, vSc))).card : ℂ)) *
        (∏ r : Fin d,
          (if r ∈ S then cyclicEmbed x else cyclicEmbed y)
            (orderedBlockEquiv S (uS, vSc) r)) = G uS vSc := by
    intro uS vSc
    rw [hprod_split]
    rfl
  simp_rw [hterm_eq]
  have hinv_S : ∀ (vSc : OrderedIndex {r : Fin d // r ∉ S} N q)
      (u₁ u₂ : OrderedIndex S N q), u₁ ∈ indexOrbit u₂ → G u₁ vSc = G u₂ vSc := by
    intro vSc u₁ u₂ hu
    rcases Finset.mem_image.mp hu with ⟨σS, _, rfl⟩
    have hmem : combineOrderedIndex S (fun r ↦ u₂ (σS r)) vSc ∈
        indexOrbit (combineOrderedIndex S u₂ vSc) := by
      refine Finset.mem_image.mpr ⟨combinePerm S σS 1, Finset.mem_univ _, ?_⟩
      ext r
      by_cases hr : r ∈ S
      · simp [combineOrderedIndex, combinePerm, hr, (σS ⟨r, hr⟩).2]
      · simp [combineOrderedIndex, combinePerm, hr]
    have hchar : blockChar S (fun r ↦ u₂ (σS r)) x = blockChar S u₂ x :=
      Equiv.prod_comp σS (fun r : S ↦ cyclicEmbed x (u₂ r))
    dsimp only [G]
    rw [orbitConstantCoeff_eq_of_mem_indexOrbit f hmem, indexOrbit_eq_of_mem hmem, hchar]
  have hstep1 : (∑ uS : OrderedIndex S N q, ∑ vSc : OrderedIndex {r : Fin d // r ∉ S} N q,
      G uS vSc) =
      ∑ vSc : OrderedIndex {r : Fin d // r ∉ S} N q,
        ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
          ((indexOrbit iS.1).card : ℂ) * G iS.1 vSc := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun vSc _ ↦ ?_
    have h1 := sum_comp_canonRep (A := S) (fun uS ↦ G uS vSc) (hinv_S vSc)
    exact h1
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun iS _ ↦ ?_
  have hinv_Sc : ∀ (v₁ v₂ : OrderedIndex {r : Fin d // r ∉ S} N q), v₁ ∈ indexOrbit v₂ →
      ((indexOrbit iS.1).card : ℂ) * G iS.1 v₁ =
      ((indexOrbit iS.1).card : ℂ) * G iS.1 v₂ := by
    intro v₁ v₂ hv
    rcases Finset.mem_image.mp hv with ⟨σSc, _, rfl⟩
    have hmem : combineOrderedIndex S iS.1 (fun r ↦ v₂ (σSc r)) ∈
        indexOrbit (combineOrderedIndex S iS.1 v₂) := by
      refine Finset.mem_image.mpr ⟨combinePerm S 1 σSc, Finset.mem_univ _, ?_⟩
      ext r
      by_cases hr : r ∈ S
      · simp [combineOrderedIndex, combinePerm, hr]
      · simp [combineOrderedIndex, combinePerm, hr, (σSc ⟨r, hr⟩).2]
    have hchar : compBlockChar S (fun r ↦ v₂ (σSc r)) y = compBlockChar S v₂ y :=
      Equiv.prod_comp σSc (fun r : {r : Fin d // r ∉ S} ↦ cyclicEmbed y (v₂ r))
    dsimp only [G]
    rw [orbitConstantCoeff_eq_of_mem_indexOrbit f hmem, indexOrbit_eq_of_mem hmem, hchar]
  have hstep2 := sum_comp_canonRep (A := {r : Fin d // r ∉ S})
    (fun vSc ↦ ((indexOrbit iS.1).card : ℂ) * G iS.1 vSc) hinv_Sc
  rw [hstep2]
  refine Finset.sum_congr rfl fun jSc _ ↦ ?_
  dsimp only [G, twoBlockCoeff]
  push_cast
  ring

/-- The canonical block mixed norm `Q_S` (`\label{eq:QS}`) over nondecreasing block indices
`i_S ∈ Ind_↑(S)` and `j_{Sᶜ} ∈ Ind_↑(Sᶜ)`. -/
def blockOrbitL2Norm {d N q : ℕ} [NeZero q] (m : ℕ) (S : Finset (Fin d))
    (f : (Fin N → CyclicGroup q) → ℂ) : ℝ :=
  (∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
    (∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
      ‖orbitConstantCoeff d f (combineOrderedIndex S iS.1 jSc.1)‖ ^ 2) ^
      (bhExponent m / 2)) ^ (1 / bhExponent m)

lemma blockOrbitL2Norm_def {d N q : ℕ} [NeZero q] (m : ℕ) (S : Finset (Fin d))
    (f : (Fin N → CyclicGroup q) → ℂ) :
    blockOrbitL2Norm m S f =
      (∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
        (∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
          ‖orbitConstantCoeff d f (combineOrderedIndex S iS.1 jSc.1)‖ ^ 2) ^
          (bhExponent m / 2)) ^ (1 / bhExponent m) := by rfl

lemma blockOrbitL2Norm_nonneg {d N q : ℕ} [NeZero q] (m : ℕ) (S : Finset (Fin d))
    (f : (Fin N → CyclicGroup q) → ℂ) :
    0 ≤ blockOrbitL2Norm m S f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) _

/-- **Reduction to block estimates** (`\label{lem:blei-reduction-recurrence}`,
`\label{eq:blei-canonical}`): for `1 ≤ m ≤ d` and `f ∈ V_{≤ d}(C_q^N)`,
`‖f̂‖_{ℓ^{p_d}} ≤ (∏_{S ⊆ [d], |S| = m} Q_S)^{1 / choose d m}`. -/
theorem blei_reduction_recurrence {d m N q : ℕ} [NeZero q]
    (hm1 : 1 ≤ m) (hmd : m ≤ d)
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE d f) :
    fourierLpNorm (bhExponent d) f ≤
      (∏ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = m),
        blockOrbitL2Norm m S f) ^ (1 / (d.choose m : ℝ)) := by
  have hblei := Interpolation.blei_block_mixed_norm hm1 hmd (canonicalSupportArray d f)
  have hexp_eq : ∀ r : ℕ, Interpolation.bleiExponent r = bhExponent r := fun r ↦ by
    rw [Interpolation.bleiExponent_def, bhExponent_def]
  rw [hexp_eq d, ← fourierLpNorm_eq_canonicalSupportArray hf] at hblei
  refine hblei.trans (Real.rpow_le_rpow
    (Finset.prod_nonneg fun _ _ ↦ Interpolation.bleiBlockNorm_nonneg _ _ _) ?_
    (by positivity))
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Interpolation.bleiBlockNorm_nonneg _ _ _) ?_
  intro S _
  rw [Interpolation.bleiBlockNorm_def, hexp_eq m, blockOrbitL2Norm]
  have hpm_pos : 0 < bhExponent m := bhExponent_pos hm1
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    ?_ (by positivity)
  let nondecS := Finset.univ.filter (fun iS : OrderedIndex S N q ↦ IsNondecreasingIndex iS)
  have houter_eq : (∑ iS : OrderedIndex S N q,
      (∑ jSc : {r : Fin d // r ∉ S} → DecoratedSymbol N q,
        ‖canonicalSupportArray d f (Interpolation.combineBlockIndex S iS jSc)‖ ^ 2) ^
        (bhExponent m / 2)) =
      ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
        (∑ jSc : OrderedIndex {r : Fin d // r ∉ S} N q,
          ‖canonicalSupportArray d f (combineOrderedIndex S iS.1 jSc)‖ ^ 2) ^
          (bhExponent m / 2) := by
    have hsub : (∑ iS : OrderedIndex S N q,
        (∑ jSc : OrderedIndex {r : Fin d // r ∉ S} N q,
          ‖canonicalSupportArray d f (combineOrderedIndex S iS jSc)‖ ^ 2) ^
          (bhExponent m / 2)) =
        ∑ iS ∈ nondecS,
          (∑ jSc : OrderedIndex {r : Fin d // r ∉ S} N q,
            ‖canonicalSupportArray d f (combineOrderedIndex S iS jSc)‖ ^ 2) ^
            (bhExponent m / 2) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun iS _ hnot ↦ ?_
      have hnot_mono : ¬ IsNondecreasingIndex iS := fun hm ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      have hinner0 : (∑ jSc : OrderedIndex {r : Fin d // r ∉ S} N q,
          ‖canonicalSupportArray d f (combineOrderedIndex S iS jSc)‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun jSc _ ↦ ?_
        have hnot_comb : ¬ IsNondecreasingIndex (combineOrderedIndex S iS jSc) := by
          intro hc
          apply hnot_mono
          intro r₁ r₂ hr
          have h1 := hc (Subtype.coe_le_coe.mpr hr)
          simpa [combineOrderedIndex, r₁.2, r₂.2] using h1
        rw [canonicalSupportArray, canonicalCoeff_eq_zero_of_not_isNondecreasing f hnot_comb]
        simp
      rw [hinner0, Real.zero_rpow (by positivity)]
    change (∑ iS : OrderedIndex S N q,
        (∑ jSc : OrderedIndex {r : Fin d // r ∉ S} N q,
          ‖canonicalSupportArray d f (combineOrderedIndex S iS jSc)‖ ^ 2) ^
          (bhExponent m / 2)) = _
    rw [hsub]
    refine Finset.sum_bij (fun iS hiS ↦ ⟨iS, (Finset.mem_filter.mp hiS).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun iS _ ↦ ⟨iS.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, iS.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [houter_eq]
  refine Finset.sum_le_sum fun iS _ ↦ Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ (div_nonneg hpm_pos.le (by norm_num))
  let nondecSc := Finset.univ.filter
    (fun jSc : OrderedIndex {r : Fin d // r ∉ S} N q ↦ IsNondecreasingIndex jSc)
  have hinner_eq : (∑ jSc : OrderedIndex {r : Fin d // r ∉ S} N q,
      ‖canonicalSupportArray d f (combineOrderedIndex S iS.1 jSc)‖ ^ 2) =
      ∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
        ‖canonicalSupportArray d f (combineOrderedIndex S iS.1 jSc.1)‖ ^ 2 := by
    have hsub : (∑ jSc : OrderedIndex {r : Fin d // r ∉ S} N q,
        ‖canonicalSupportArray d f (combineOrderedIndex S iS.1 jSc)‖ ^ 2) =
        ∑ jSc ∈ nondecSc,
          ‖canonicalSupportArray d f (combineOrderedIndex S iS.1 jSc)‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun jSc _ hnot ↦ ?_
      have hnot_mono : ¬ IsNondecreasingIndex jSc := fun hm ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      have hnot_comb : ¬ IsNondecreasingIndex (combineOrderedIndex S iS.1 jSc) := by
        intro hc
        apply hnot_mono
        intro r₁ r₂ hr
        have h1 := hc (Subtype.coe_le_coe.mpr hr)
        simpa [combineOrderedIndex, r₁.2, r₂.2] using h1
      rw [canonicalSupportArray, canonicalCoeff_eq_zero_of_not_isNondecreasing f hnot_comb]
      simp
    rw [hsub]
    refine Finset.sum_bij (fun jSc hjSc ↦ ⟨jSc, (Finset.mem_filter.mp hjSc).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun jSc _ ↦ ⟨jSc.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, jSc.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hinner_eq]
  refine Finset.sum_le_sum fun jSc _ ↦ ?_
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact norm_canonicalSupportArray_le_orbitConstantCoeff f _)

end

end

end Papers.arxiv_2608_05366
