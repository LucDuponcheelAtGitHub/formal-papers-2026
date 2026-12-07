module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avijit Mandal, Noah Shutty, Henry D.
   Pfister, Stephen P. Jordan, "Affine Filtering Measurements and Their Applications to Quantum
   Decoding", arXiv:2606.07852 (v1), https://arxiv.org/abs/2606.07852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.InformationTheory.Coding.Basic

/-!
# Linear Subspaces, Parity-Check Maps, and Affine Cosets of Local Linear Codes

This module formalizes the subspace and syndrome machinery from Section 2.2 of
arXiv:2606.07852v2 for local linear codes `C : TauCeti.LinearCode (ZMod q) I` over a prime field
`ZMod q`:

1. Finite enumerations `codewords`, `properCodeSubspaces`, and `syndromeCosets`, avoiding global
   `Fintype`/`Decidable` instances on `Submodule` or `Quotient`.
2. Coordinate parity-check maps `parityCheckEquiv` and `parityCheckMap` with `ker = V` and
   `range = ⊤`, plus general kernel-based characterizations `mem_affineCoset_iff_linearMap_eq`.
3. Code, subspace, and quotient cardinalities (`card_codewords`, `finrank_quotient_code`,
   `card_syndromeCosets`), and affine cosets `affineCoset V s` (`card_affineCoset`,
   `sum_affineCoset`, `affineCoset_bot_mk`).

## Main declarations

- `Papers.arxiv_2606_07852.codewords`
- `Papers.arxiv_2606_07852.properCodeSubspaces`
- `Papers.arxiv_2606_07852.syndromeCosets`
- `Papers.arxiv_2606_07852.parityCheckEquiv`
- `Papers.arxiv_2606_07852.parityCheckMap`
- `Papers.arxiv_2606_07852.affineCoset`
- `Papers.arxiv_2606_07852.card_codewords`
- `Papers.arxiv_2606_07852.card_syndromeCosets`
- `Papers.arxiv_2606_07852.card_affineCoset`
- `Papers.arxiv_2606_07852.sum_affineCoset`

## Source correspondence

`main.tex`, Section 2.2 (lines 652–668):
- Subspaces, parity checks, and affine cosets: `properCodeSubspaces`, `parityCheckMap`,
  `ker_parityCheckMap`, `card_range_parityCheckMap`, `affineCoset`, `mem_affineCoset_zero_iff`,
  `card_affineCoset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07852

noncomputable section

/-! ### Finite enumerations and proper linear subspaces -/

section CodeEnumerations

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]

/-- The finite set of all codewords in a local linear code `C : TauCeti.LinearCode (ZMod q) I`. -/
def codewords (C : TauCeti.LinearCode (ZMod q) I) : Finset C :=
  let _ : Fintype C := Fintype.ofFinite C
  Finset.univ

theorem codewords_def (C : TauCeti.LinearCode (ZMod q) I) :
    codewords C = let _ : Fintype C := Fintype.ofFinite C; Finset.univ := by
  rfl

/-- Every codeword `c : C` belongs to `codewords C`. -/
@[simp]
theorem mem_codewords {C : TauCeti.LinearCode (ZMod q) I} (c : C) :
    c ∈ codewords C := by
  classical
  simp [codewords_def]

/-- Summing over `codewords C` agrees with any `[Fintype C]` `univ` sum. -/
theorem sum_codewords_eq_univ {β : Type*} [AddCommMonoid β]
    (C : TauCeti.LinearCode (ZMod q) I) [Fintype C] (f : C → β) :
    ∑ c ∈ codewords C, f c = ∑ c : C, f c := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext c; simp

/-- The finite collection `\mathcal{V}^{\mathcal{C}}` of proper linear subspaces `V < ⊤` of a
local linear code `C : TauCeti.LinearCode (ZMod q) I`. -/
def properCodeSubspaces (C : TauCeti.LinearCode (ZMod q) I) :
    Finset (Submodule (ZMod q) C) := by
  classical
  let _ : Finite (Submodule (ZMod q) C) :=
    Finite.of_injective (fun V : Submodule (ZMod q) C ↦ (V : Set C)) SetLike.coe_injective
  let _ : Fintype (Submodule (ZMod q) C) := Fintype.ofFinite (Submodule (ZMod q) C)
  exact Finset.univ.filter (fun V : Submodule (ZMod q) C ↦ V < ⊤)

theorem properCodeSubspaces_def (C : TauCeti.LinearCode (ZMod q) I) :
    properCodeSubspaces C = by
      classical
      let _ : Finite (Submodule (ZMod q) C) :=
        Finite.of_injective (fun V : Submodule (ZMod q) C ↦ (V : Set C)) SetLike.coe_injective
      let _ : Fintype (Submodule (ZMod q) C) := Fintype.ofFinite (Submodule (ZMod q) C)
      exact Finset.univ.filter (fun V : Submodule (ZMod q) C ↦ V < ⊤) := by
  rfl

/-- A linear subspace `V` of `C` belongs to `properCodeSubspaces C` iff `V < ⊤`. -/
@[simp, grind =]
theorem mem_properCodeSubspaces_iff {C : TauCeti.LinearCode (ZMod q) I}
    {V : Submodule (ZMod q) C} :
    V ∈ properCodeSubspaces C ↔ V < ⊤ := by
  classical
  simp [properCodeSubspaces_def]

/-- The zero subspace `⊥` is a proper subspace of `C` iff `0 < Module.finrank (ZMod q) C`. -/
theorem bot_mem_properCodeSubspaces_iff {C : TauCeti.LinearCode (ZMod q) I} :
    (⊥ : Submodule (ZMod q) C) ∈ properCodeSubspaces C ↔ 0 < Module.finrank (ZMod q) C := by
  rw [mem_properCodeSubspaces_iff, bot_lt_iff_ne_bot, ne_eq, ← Submodule.finrank_eq_zero,
    finrank_top, Nat.pos_iff_ne_zero]

/-- Every proper subspace `V ∈ properCodeSubspaces C` has strictly smaller dimension than `C`. -/
theorem finrank_lt_of_mem_properCodeSubspaces {C : TauCeti.LinearCode (ZMod q) I}
    {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C) :
    Module.finrank (ZMod q) V < Module.finrank (ZMod q) C := by
  rw [mem_properCodeSubspaces_iff] at hV
  exact Submodule.finrank_lt hV.ne

/-- The finite set of all syndrome cosets in `C ⧸ V`. -/
def syndromeCosets {C : TauCeti.LinearCode (ZMod q) I} (V : Submodule (ZMod q) C) :
    Finset (C ⧸ V) :=
  let _ : Finite (C ⧸ V) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective V)
  let _ : Fintype (C ⧸ V) := Fintype.ofFinite (C ⧸ V)
  Finset.univ

theorem syndromeCosets_def {C : TauCeti.LinearCode (ZMod q) I} (V : Submodule (ZMod q) C) :
    syndromeCosets V =
      let _ : Finite (C ⧸ V) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective V)
      let _ : Fintype (C ⧸ V) := Fintype.ofFinite (C ⧸ V)
      Finset.univ := by
  rfl

/-- Every syndrome class `s : C ⧸ V` belongs to `syndromeCosets V`. -/
@[simp]
theorem mem_syndromeCosets {C : TauCeti.LinearCode (ZMod q) I} {V : Submodule (ZMod q) C}
    (s : C ⧸ V) : s ∈ syndromeCosets V := by
  classical
  simp [syndromeCosets_def]

/-- Summing over `syndromeCosets V` agrees with any `[Fintype (C ⧸ V)]` `univ` sum. -/
theorem sum_syndromeCosets_eq_univ {β : Type*} [AddCommMonoid β]
    {C : TauCeti.LinearCode (ZMod q) I} (V : Submodule (ZMod q) C) [Fintype (C ⧸ V)]
    (f : (C ⧸ V) → β) :
    ∑ s ∈ syndromeCosets V, f s = ∑ s : C ⧸ V, f s := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s; simp

end CodeEnumerations

/-! ### Dimensions and parity-check linear maps -/

section ParityCheck

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
variable {C : TauCeti.LinearCode (ZMod q) I}

/-- The dimension of the syndrome quotient `C ⧸ V` over `ZMod q` is
`Module.finrank (ZMod q) C - Module.finrank (ZMod q) V`. -/
theorem finrank_quotient_code (V : Submodule (ZMod q) C) :
    Module.finrank (ZMod q) (C ⧸ V) =
      Module.finrank (ZMod q) C - Module.finrank (ZMod q) V :=
  Nat.eq_sub_of_add_eq (Submodule.finrank_quotient_add_finrank V)

/-- A chosen `ZMod q`-linear equivalence between the syndrome quotient `C ⧸ V` and the coordinate
space `Fin (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) → ZMod q`. -/
def parityCheckEquiv (V : Submodule (ZMod q) C) :
    (C ⧸ V) ≃ₗ[ZMod q]
      (Fin (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) → ZMod q) :=
  (Module.finBasis (ZMod q) (C ⧸ V)).equivFun.trans
    (LinearEquiv.piCongrLeft (ZMod q) (fun _ ↦ ZMod q) (finCongr (finrank_quotient_code V)))

/-- The canonical parity-check linear map
`H_V : C →ₗ[ZMod q] (Fin (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) → ZMod q)`
with kernel `V`. -/
def parityCheckMap (V : Submodule (ZMod q) C) :
    C →ₗ[ZMod q]
      (Fin (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) → ZMod q) :=
  (parityCheckEquiv V).toLinearMap.comp (Submodule.mkQ V)

theorem parityCheckMap_def (V : Submodule (ZMod q) C) :
    parityCheckMap V = (parityCheckEquiv V).toLinearMap.comp (Submodule.mkQ V) := by
  rfl

@[simp, grind =]
theorem parityCheckMap_apply (V : Submodule (ZMod q) C) (c : C) :
    parityCheckMap V c = parityCheckEquiv V (Submodule.Quotient.mk c) := by
  rfl

/-- The kernel of `parityCheckMap V` is precisely `V`. -/
@[simp, grind =]
theorem ker_parityCheckMap (V : Submodule (ZMod q) C) :
    LinearMap.ker (parityCheckMap V) = V := by
  rw [parityCheckMap_def, LinearEquiv.ker_comp, Submodule.ker_mkQ]

/-- The parity-check linear map `parityCheckMap V` is surjective. -/
theorem surjective_parityCheckMap (V : Submodule (ZMod q) C) :
    Function.Surjective (parityCheckMap V) :=
  (parityCheckEquiv V).surjective.comp (Submodule.mkQ_surjective V)

/-- The image of `parityCheckMap V` is the full syndrome space. -/
@[simp, grind =]
theorem range_parityCheckMap (V : Submodule (ZMod q) C) :
    LinearMap.range (parityCheckMap V) = ⊤ :=
  LinearMap.range_eq_top.mpr (surjective_parityCheckMap V)

/-- The cardinality of the image `LinearMap.range (parityCheckMap V)` is
`q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)`. -/
theorem card_range_parityCheckMap (V : Submodule (ZMod q) C) :
    Nat.card (LinearMap.range (parityCheckMap V)) =
      q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) := by
  classical
  let _ : Fintype (LinearMap.range (parityCheckMap V)) :=
    Fintype.ofFinite (LinearMap.range (parityCheckMap V))
  rw [range_parityCheckMap, Nat.card_eq_fintype_card,
    Fintype.card_congr Submodule.topEquiv.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Two codewords have the same `parityCheckMap V` image iff they define the same class in
`C ⧸ V`. -/
theorem parityCheckMap_eq_iff (V : Submodule (ZMod q) C) (c₁ c₂ : C) :
    parityCheckMap V c₁ = parityCheckMap V c₂ ↔
      Submodule.Quotient.mk c₁ = (Submodule.Quotient.mk c₂ : C ⧸ V) :=
  (parityCheckEquiv V).injective.eq_iff

omit [Finite I] in
/-- Any linear map `H : C →ₗ[ZMod q] W` with `LinearMap.ker H = V` induces a linear equivalence
`(C ⧸ V) ≃ₗ[ZMod q] LinearMap.range H`. -/
def parityCheckQuotEquivOfKer {W : Type*} [AddCommGroup W] [Module (ZMod q) W]
    {V : Submodule (ZMod q) C} (H : C →ₗ[ZMod q] W) (hker : LinearMap.ker H = V) :
    (C ⧸ V) ≃ₗ[ZMod q] LinearMap.range H :=
  (Submodule.quotEquivOfEq V (LinearMap.ker H) hker.symm).trans H.quotKerEquivRange

omit [Finite I] in
@[simp, grind =]
theorem coe_parityCheckQuotEquivOfKer_mk {W : Type*} [AddCommGroup W] [Module (ZMod q) W]
    {V : Submodule (ZMod q) C} (H : C →ₗ[ZMod q] W) (hker : LinearMap.ker H = V) (c : C) :
    ((parityCheckQuotEquivOfKer H hker (Submodule.Quotient.mk c) : LinearMap.range H) : W) =
      H c := by
  rfl

omit [Finite I] in
/-- Two codewords lie in the same coset modulo `V` iff any linear map `H` with kernel `V` assigns
them the same syndrome. -/
theorem quotient_mk_eq_iff_linearMap_eq {W : Type*} [AddCommGroup W] [Module (ZMod q) W]
    {V : Submodule (ZMod q) C} {H : C →ₗ[ZMod q] W} (hker : LinearMap.ker H = V) (c₁ c₂ : C) :
    (Submodule.Quotient.mk c₁ : C ⧸ V) = Submodule.Quotient.mk c₂ ↔ H c₁ = H c₂ := by
  rw [Submodule.Quotient.eq, ← hker, LinearMap.mem_ker, map_sub, sub_eq_zero]

end ParityCheck

/-! ### Code cardinalities and affine cosets -/

section CodeCardinalitiesAndAffineCosets

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
variable {C : TauCeti.LinearCode (ZMod q) I}

private theorem natCard_zmod_module_eq_pow_finrank (M : Type*)
    [AddCommGroup M] [Module (ZMod q) M] [Finite M] :
    Nat.card M = q ^ Module.finrank (ZMod q) M := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  have e := (Module.finBasis (ZMod q) M).equivFun
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

/-- The cardinality of a local linear code `C` is `q ^ Module.finrank (ZMod q) C`. -/
theorem natCard_code_eq_pow_finrank :
    Nat.card C = q ^ Module.finrank (ZMod q) C :=
  natCard_zmod_module_eq_pow_finrank C

/-- The `Finset` cardinality of `codewords C` is `q ^ Module.finrank (ZMod q) C`. -/
theorem card_codewords :
    (codewords C).card = q ^ Module.finrank (ZMod q) C := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hcard : (codewords C).card = Nat.card C := by
    rw [codewords_def, Finset.card_univ, Nat.card_eq_fintype_card]
  exact hcard.trans natCard_code_eq_pow_finrank

/-- The `Nat.card` cardinality of a linear subspace `V` of `C` is
`q ^ Module.finrank (ZMod q) V`. -/
theorem natCard_subspace_eq_pow_finrank (V : Submodule (ZMod q) C) :
    Nat.card V = q ^ Module.finrank (ZMod q) V :=
  natCard_zmod_module_eq_pow_finrank V

/-- The cardinality of the syndrome quotient `C ⧸ V` is
`q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)`. -/
theorem natCard_quotient_code (V : Submodule (ZMod q) C) :
    Nat.card (C ⧸ V) =
      q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) := by
  let _ : Finite (C ⧸ V) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective V)
  rw [natCard_zmod_module_eq_pow_finrank (q := q) (C ⧸ V), finrank_quotient_code]

/-- The `Finset` cardinality of `syndromeCosets V` is
`q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)`. -/
theorem card_syndromeCosets (V : Submodule (ZMod q) C) :
    (syndromeCosets V).card =
      q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) := by
  classical
  let _ : Finite (C ⧸ V) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective V)
  let _ : Fintype (C ⧸ V) := Fintype.ofFinite (C ⧸ V)
  have hcard : (syndromeCosets V).card = Nat.card (C ⧸ V) := by
    rw [syndromeCosets_def, Finset.card_univ, Nat.card_eq_fintype_card]
  exact hcard.trans (natCard_quotient_code V)

/-- The affine subspace (syndrome coset) `V_s = {c ∈ C | (c : C ⧸ V) = s}`. -/
def affineCoset (V : Submodule (ZMod q) C) (s : C ⧸ V) : Finset C := by
  classical
  exact (codewords C).filter (fun c : C ↦ Submodule.Quotient.mk c = s)

theorem affineCoset_def (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    affineCoset V s = by
      classical
      exact (codewords C).filter (fun c : C ↦ Submodule.Quotient.mk c = s) := by
  rfl

/-- A codeword `c : C` belongs to `affineCoset V s` iff its quotient class modulo `V` is `s`. -/
@[simp, grind =]
theorem mem_affineCoset_iff {V : Submodule (ZMod q) C} {s : C ⧸ V} {c : C} :
    c ∈ affineCoset V s ↔ Submodule.Quotient.mk c = s := by
  classical
  simp [affineCoset_def]

/-- For the zero syndrome `0 : C ⧸ V`, `affineCoset V 0` coincides with `V`. -/
theorem mem_affineCoset_zero_iff {V : Submodule (ZMod q) C} {c : C} :
    c ∈ affineCoset V 0 ↔ c ∈ V := by
  rw [mem_affineCoset_iff, Submodule.Quotient.mk_eq_zero]

/-- A codeword `c : C` belongs to `affineCoset V (Submodule.Quotient.mk w)` iff `c - w ∈ V`. -/
theorem mem_affineCoset_mk_iff {V : Submodule (ZMod q) C} {w c : C} :
    c ∈ affineCoset V (Submodule.Quotient.mk w) ↔ c - w ∈ V := by
  rw [mem_affineCoset_iff, Submodule.Quotient.eq]

/-- For the zero subspace `⊥`, the affine coset of `mk w` is the singleton `{w}`. -/
@[simp, grind =]
theorem affineCoset_bot_mk (w : C) :
    affineCoset (⊥ : Submodule (ZMod q) C) (Submodule.Quotient.mk w) = {w} := by
  ext c
  rw [mem_affineCoset_mk_iff, Submodule.mem_bot, sub_eq_zero, Finset.mem_singleton]

/-- Every affine coset of `⊥` is a singleton `{w}` for a unique `w : C`. -/
theorem exists_unique_affineCoset_bot_eq_singleton (s : C ⧸ (⊥ : Submodule (ZMod q) C)) :
    ∃! w : C, affineCoset (⊥ : Submodule (ZMod q) C) s = {w} := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (⊥ : Submodule (ZMod q) C) s
  refine ⟨w, affineCoset_bot_mk w, fun w' hw' ↦ ?_⟩
  rw [affineCoset_bot_mk] at hw'
  exact Finset.singleton_injective hw'.symm

/-- A codeword `c` belongs to `affineCoset V (Submodule.Quotient.mk w)` iff
`parityCheckMap V c = parityCheckMap V w`. -/
theorem mem_affineCoset_iff_parityCheckMap_eq {V : Submodule (ZMod q) C} {w c : C} :
    c ∈ affineCoset V (Submodule.Quotient.mk w) ↔
      parityCheckMap V c = parityCheckMap V w := by
  rw [mem_affineCoset_iff, parityCheckMap_eq_iff]

/-- A codeword `c` belongs to `affineCoset V (Submodule.Quotient.mk w)` iff `H c = H w` for
any linear map `H` with `LinearMap.ker H = V`. -/
theorem mem_affineCoset_iff_linearMap_eq {W : Type*} [AddCommGroup W] [Module (ZMod q) W]
    {V : Submodule (ZMod q) C} {H : C →ₗ[ZMod q] W} (hker : LinearMap.ker H = V) (w c : C) :
    c ∈ affineCoset V (Submodule.Quotient.mk w) ↔ H c = H w := by
  rw [mem_affineCoset_iff, quotient_mk_eq_iff_linearMap_eq hker]

/-- The difference of any two codewords in `affineCoset V s` lies in `V`. -/
theorem sub_mem_of_mem_affineCoset {V : Submodule (ZMod q) C} {s : C ⧸ V} {w₁ w₂ : C}
    (hw₁ : w₁ ∈ affineCoset V s) (hw₂ : w₂ ∈ affineCoset V s) :
    w₂ - w₁ ∈ V := by
  rw [mem_affineCoset_iff] at hw₁ hw₂
  rw [← Submodule.Quotient.eq, hw₁, hw₂]

/-- Distinct syndrome classes have disjoint affine cosets. -/
theorem disjoint_affineCoset_of_ne {V : Submodule (ZMod q) C} {s₁ s₂ : C ⧸ V} (hs : s₁ ≠ s₂) :
    Disjoint (affineCoset V s₁) (affineCoset V s₂) := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rw [mem_affineCoset_iff] at hc₁ hc₂
  exact hs (hc₁.symm.trans hc₂)

/-- Translation by `w : C` shifts `affineCoset V s` to `affineCoset V (s + mk w)`. -/
theorem add_mem_affineCoset_iff {V : Submodule (ZMod q) C} (s : C ⧸ V) (w c : C) :
    c + w ∈ affineCoset V (s + Submodule.Quotient.mk w) ↔ c ∈ affineCoset V s := by
  rw [mem_affineCoset_iff, mem_affineCoset_iff, Submodule.Quotient.mk_add, add_right_cancel_iff]

/-- Subtraction by `w : C` shifts `affineCoset V s` to `affineCoset V (s - mk w)`. -/
theorem sub_mem_affineCoset_iff {V : Submodule (ZMod q) C} (s : C ⧸ V) (w c : C) :
    c - w ∈ affineCoset V (s - Submodule.Quotient.mk w) ↔ c ∈ affineCoset V s := by
  rw [mem_affineCoset_iff, mem_affineCoset_iff, Submodule.Quotient.mk_sub, sub_left_inj]

/-- Every syndrome coset `affineCoset V s` is nonempty. -/
theorem affineCoset_nonempty (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    (affineCoset V s).Nonempty := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective V s
  exact ⟨c, by simp⟩

/-- Every affine subspace `affineCoset V s` has cardinality `Nat.card V`. -/
theorem card_affineCoset_eq_natCard_subspace (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    (affineCoset V s).card = Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective V s
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine (Finset.card_bij (fun (v : V) _ ↦ (v : C) + w) ?_ ?_ ?_).symm
  · intro v _
    rw [mem_affineCoset_mk_iff, add_sub_cancel_right]
    exact v.2
  · intro v₁ _ v₂ _ h
    exact Subtype.ext (add_right_cancel h)
  · intro c hc
    rw [mem_affineCoset_mk_iff] at hc
    exact ⟨⟨c - w, hc⟩, Finset.mem_univ _, sub_add_cancel c w⟩

/-- Every affine subspace `affineCoset V s` has cardinality `q ^ Module.finrank (ZMod q) V`. -/
theorem card_affineCoset (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    (affineCoset V s).card = q ^ Module.finrank (ZMod q) V := by
  rw [card_affineCoset_eq_natCard_subspace, natCard_subspace_eq_pow_finrank]

/-- Summing a function over `codewords C` decomposes fiberwise over `syndromeCosets V` and
`affineCoset V s`. -/
theorem sum_affineCoset {β : Type*} [AddCommMonoid β] (V : Submodule (ZMod q) C)
    (f : C → β) :
    ∑ s ∈ syndromeCosets V, ∑ c ∈ affineCoset V s, f c = ∑ c ∈ codewords C, f c := by
  classical
  have heq :
      (∑ s ∈ syndromeCosets V, ∑ c ∈ affineCoset V s, f c) =
        ∑ s ∈ syndromeCosets V,
          ∑ c ∈ (codewords C).filter (fun c : C ↦ (Submodule.Quotient.mk c : C ⧸ V) = s),
            f c := by
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext c; simp
  rw [heq]
  exact Finset.sum_fiberwise_of_maps_to (fun c _ ↦ mem_syndromeCosets _) f

end CodeCardinalitiesAndAffineCosets

end

end Papers.arxiv_2606_07852
