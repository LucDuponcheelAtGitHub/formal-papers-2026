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

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Papers.arxiv_2606_07852.Subspaces

/-!
# Dual Characters, Annihilators, and Character Identities

This module formalizes the dual-group and character identities from Section 2.2 (including
Lemma 2.7) of arXiv:2606.07852v2 for local linear codes `C : TauCeti.LinearCode (ZMod q) I` over a
prime field `ZMod q`:

1. Dual character group `dualChars C`, unit-circle values (`addChar_norm_eq_one`,
   `addChar_inv_apply_eq_conj`), and cardinality `card_dualChars`.
2. Annihilator subgroup `charAnnihilator V`, quotient-character isomorphism
   `quotientAddCharEquivAnnihilator`, and dual cosets `dualCosets V` / `dualCosetFinset V M`
   (`card_charAnnihilatorFinset`, `card_dualCosets`, `card_dualCosetFinset`).
3. Character orthogonality and dual-coset summation identities (`sum_addChar_inv_mul`,
   `sum_addChar_conj_mul`, `sum_addChar_inv_mul_apply`, `sum_charAnnihilator_apply`,
   `sum_dualCosetFinset_apply_of_mem_dualCosetFinset`,
   `sum_dualCosetFinset_apply_eq_zero_of_notMem`, `mul_inv_mem_charAnnihilator_iff`).

## Main declarations

- `Papers.arxiv_2606_07852.dualChars`
- `Papers.arxiv_2606_07852.charAnnihilator`
- `Papers.arxiv_2606_07852.charAnnihilatorFinset`
- `Papers.arxiv_2606_07852.quotientAddCharEquivAnnihilator`
- `Papers.arxiv_2606_07852.dualCosets`
- `Papers.arxiv_2606_07852.dualCosetFinset`
- `Papers.arxiv_2606_07852.sum_addChar_inv_mul`
- `Papers.arxiv_2606_07852.sum_addChar_inv_mul_apply`
- `Papers.arxiv_2606_07852.sum_charAnnihilator_apply`
- `Papers.arxiv_2606_07852.sum_dualCosetFinset_apply_eq_zero_of_notMem`
- `Papers.arxiv_2606_07852.mul_inv_mem_charAnnihilator_iff`

## Source correspondence

`main.tex`, Section 2.2 (lines 670–762) and
`affine_povm_lp.tex`, Eq. (1049)–(1058):
- Dual characters and annihilators: `addChar_norm_eq_one`, `addChar_inv_apply_eq_neg`,
  `addChar_inv_apply_eq_inv`, `addChar_inv_apply_eq_conj`, `card_dualChars`, `charAnnihilator`,
  `card_charAnnihilatorFinset`, `card_dualCosets`, `dualCosetFinset`.
- Lemma 2.7:
  - Item 1: `sum_addChar_inv_mul_eq_conj_mul`, `sum_addChar_inv_mul`, `sum_addChar_conj_mul`,
    `sum_addChar_inv_mul_apply`.
  - Item 2: `sum_charAnnihilator_apply`, `sum_dualCosetFinset_one_apply`,
    `sum_dualCosetFinset_apply_of_mem_dualCosetFinset`,
    `sum_dualCosetFinset_apply_eq_zero_of_notMem`, `norm_sum_dualCosetFinset_apply_of_mem`.
  - Item 3: `mul_inv_mem_charAnnihilator_iff`,
    `exists_mem_subspace_apply_ne_one_of_notMem_charAnnihilator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07852

noncomputable section

/-! ### Dual character group and annihilator subgroup -/

section DualCharBasic

variable {q : ℕ} {I : Type*} {C : TauCeti.LinearCode (ZMod q) I}

/-- The inverse character `χ⁻¹` evaluates at `c : C` to `χ (-c)`. -/
theorem addChar_inv_apply_eq_neg (χ : AddChar C ℂ) (c : C) :
    χ⁻¹ c = χ (-c) :=
  AddChar.inv_apply χ c

/-- The inverse character `χ⁻¹` evaluates at `c : C` to `(χ c)⁻¹`. -/
theorem addChar_inv_apply_eq_inv (χ : AddChar C ℂ) (c : C) :
    χ⁻¹ c = (χ c)⁻¹ :=
  AddChar.inv_apply' χ c

/-- The annihilator subgroup `charAnnihilator V` of `V` inside `AddChar C ℂ`. -/
def charAnnihilator (V : Submodule (ZMod q) C) :
    Subgroup (AddChar C ℂ) where
  carrier := {χ : AddChar C ℂ | ∀ v ∈ V, χ v = 1}
  one_mem' := by simp
  mul_mem' h₁ h₂ v hv := by simp [h₁ v hv, h₂ v hv]
  inv_mem' h v hv := by rw [AddChar.inv_apply', h v hv, inv_one]

/-- A character `χ` belongs to `charAnnihilator V` iff `χ v = 1` for all `v ∈ V`. -/
@[simp, grind =]
theorem mem_charAnnihilator_iff {V : Submodule (ZMod q) C} {χ : AddChar C ℂ} :
    χ ∈ charAnnihilator V ↔ ∀ v ∈ V, χ v = 1 :=
  Iff.rfl

/-- The annihilator of `⊥` is `⊤`. -/
@[simp, grind =]
theorem charAnnihilator_bot :
    charAnnihilator (⊥ : Submodule (ZMod q) C) = ⊤ := by
  ext χ; simp

/-- The annihilator of `⊤` is `⊥`. -/
@[simp, grind =]
theorem charAnnihilator_top :
    charAnnihilator (⊤ : Submodule (ZMod q) C) = ⊥ := by
  ext χ; simp [Subgroup.mem_bot, DFunLike.ext_iff]

private theorem charAnnihilator_apply_out (V : Submodule (ZMod q) C)
    (χ : charAnnihilator V) (c : C) :
    (χ : AddChar C ℂ) (Submodule.Quotient.mk c : C ⧸ V).out = (χ : AddChar C ℂ) c := by
  have hmem : (Submodule.Quotient.mk c : C ⧸ V).out - c ∈ V :=
    (Submodule.Quotient.eq V).mp (Quotient.out_eq (Submodule.Quotient.mk c))
  have hdiv : (χ : AddChar C ℂ) ((Submodule.Quotient.mk c : C ⧸ V).out - c) = 1 :=
    χ.2 _ hmem
  rw [AddChar.map_sub_eq_div, div_eq_iff (((χ : AddChar C ℂ).val_isUnit c).ne_zero),
    one_mul] at hdiv
  exact hdiv

/-- Multiplicative isomorphism `AddChar (C ⧸ V) ℂ ≃* charAnnihilator V` induced by pullback
along the quotient projection `C → C ⧸ V`. -/
def quotientAddCharEquivAnnihilator (V : Submodule (ZMod q) C) :
    AddChar (C ⧸ V) ℂ ≃* charAnnihilator V where
  toFun ψ :=
    ⟨ψ.compAddMonoidHom (Submodule.mkQ V).toAddMonoidHom, fun v hv ↦ by
      simp [(Submodule.Quotient.mk_eq_zero V).mpr hv]⟩
  invFun χ :=
    { toFun := fun s ↦ (χ : AddChar C ℂ) s.out
      map_zero_eq_one' := by
        simpa using charAnnihilator_apply_out V χ 0
      map_add_eq_mul' := fun s₁ s₂ ↦ by
        obtain ⟨c₁, rfl⟩ := Submodule.Quotient.mk_surjective V s₁
        obtain ⟨c₂, rfl⟩ := Submodule.Quotient.mk_surjective V s₂
        change (χ : AddChar C ℂ) (Submodule.Quotient.mk (c₁ + c₂) : C ⧸ V).out =
          (χ : AddChar C ℂ) (Submodule.Quotient.mk c₁ : C ⧸ V).out *
            (χ : AddChar C ℂ) (Submodule.Quotient.mk c₂ : C ⧸ V).out
        rw [charAnnihilator_apply_out, charAnnihilator_apply_out, charAnnihilator_apply_out,
          AddChar.map_add_eq_mul] }
  left_inv ψ := by
    ext s; exact congrArg ψ (Quotient.out_eq s)
  right_inv χ := by
    ext c; exact charAnnihilator_apply_out V χ c
  map_mul' _ _ := rfl

@[simp, grind =]
theorem quotientAddCharEquivAnnihilator_apply_coe (V : Submodule (ZMod q) C)
    (ψ : AddChar (C ⧸ V) ℂ) (c : C) :
    ((quotientAddCharEquivAnnihilator V ψ : charAnnihilator V) : AddChar C ℂ) c =
      ψ (Submodule.Quotient.mk c) := by
  rfl

@[simp, grind =]
theorem quotientAddCharEquivAnnihilator_symm_apply (V : Submodule (ZMod q) C)
    (χ : charAnnihilator V) (c : C) :
    (quotientAddCharEquivAnnihilator V).symm χ (Submodule.Quotient.mk c) =
      (χ : AddChar C ℂ) c :=
  charAnnihilator_apply_out V χ c

/-- If `χ ∉ charAnnihilator V`, then there exists `v ∈ V` with `χ v ≠ 1`. -/
theorem exists_mem_subspace_apply_ne_one_of_notMem_charAnnihilator
    (V : Submodule (ZMod q) C) {χ : AddChar C ℂ} (hχ : χ ∉ charAnnihilator V) :
    ∃ v ∈ V, χ v ≠ 1 := by
  rw [mem_charAnnihilator_iff] at hχ
  push Not at hχ
  exact hχ

end DualCharBasic

/-- Every character `χ : AddChar C ℂ` of a finite code maps into the unit circle `‖χ c‖ = 1`. -/
theorem addChar_norm_eq_one {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {C : TauCeti.LinearCode (ZMod q) I} (χ : AddChar C ℂ) (c : C) :
    ‖χ c‖ = 1 :=
  χ.norm_apply c

/-- On a finite code, `χ⁻¹ c = starRingEnd ℂ (χ c)`. -/
theorem addChar_inv_apply_eq_conj {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {C : TauCeti.LinearCode (ZMod q) I} (χ : AddChar C ℂ) (c : C) :
    χ⁻¹ c = starRingEnd ℂ (χ c) := by
  rw [AddChar.inv_apply', AddChar.inv_apply_eq_conj]

/-! ### Finite dual character enumerations and dual cosets -/

section DualCharFinite

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]

/-- The finite set of all complex additive characters `AddChar C ℂ` of `C`. -/
def dualChars (C : TauCeti.LinearCode (ZMod q) I) : Finset (AddChar C ℂ) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Finite (AddChar C ℂ) := inferInstance
  let _ : Fintype (AddChar C ℂ) := Fintype.ofFinite (AddChar C ℂ)
  exact Finset.univ

theorem dualChars_def (C : TauCeti.LinearCode (ZMod q) I) :
    dualChars C = by
      classical
      let _ : Fintype C := Fintype.ofFinite C
      let _ : Finite (AddChar C ℂ) := inferInstance
      let _ : Fintype (AddChar C ℂ) := Fintype.ofFinite (AddChar C ℂ)
      exact Finset.univ := by
  rfl

/-- Every additive character `χ : AddChar C ℂ` belongs to `dualChars C`. -/
@[simp]
theorem mem_dualChars {C : TauCeti.LinearCode (ZMod q) I} (χ : AddChar C ℂ) :
    χ ∈ dualChars C := by
  classical
  simp [dualChars_def]

/-- Summing over `dualChars C` agrees with any `[Fintype (AddChar C ℂ)]` `univ` sum. -/
theorem sum_dualChars_eq_univ {β : Type*} [AddCommMonoid β]
    (C : TauCeti.LinearCode (ZMod q) I) [Fintype (AddChar C ℂ)] (f : AddChar C ℂ → β) :
    ∑ χ ∈ dualChars C, f χ = ∑ χ : AddChar C ℂ, f χ := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext χ; simp

variable {C : TauCeti.LinearCode (ZMod q) I}

/-- The finite set of all dual cosets `AddChar C ℂ ⧸ charAnnihilator V`. -/
def dualCosets (V : Submodule (ZMod q) C) :
    Finset (AddChar C ℂ ⧸ charAnnihilator V) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Finite (AddChar C ℂ) := inferInstance
  let _ : Finite (AddChar C ℂ ⧸ charAnnihilator V) :=
    Finite.of_surjective _ QuotientGroup.mk_surjective
  let _ : Fintype (AddChar C ℂ ⧸ charAnnihilator V) :=
    Fintype.ofFinite (AddChar C ℂ ⧸ charAnnihilator V)
  exact Finset.univ

theorem dualCosets_def (V : Submodule (ZMod q) C) :
    dualCosets V = by
      classical
      let _ : Fintype C := Fintype.ofFinite C
      let _ : Finite (AddChar C ℂ) := inferInstance
      let _ : Finite (AddChar C ℂ ⧸ charAnnihilator V) :=
        Finite.of_surjective _ QuotientGroup.mk_surjective
      let _ : Fintype (AddChar C ℂ ⧸ charAnnihilator V) :=
        Fintype.ofFinite (AddChar C ℂ ⧸ charAnnihilator V)
      exact Finset.univ := by
  rfl

/-- Every coset `M : AddChar C ℂ ⧸ charAnnihilator V` belongs to `dualCosets V`. -/
@[simp]
theorem mem_dualCosets {V : Submodule (ZMod q) C}
    (M : AddChar C ℂ ⧸ charAnnihilator V) : M ∈ dualCosets V := by
  classical
  simp [dualCosets_def]

/-- The finite set of characters belonging to a dual coset `M`. -/
def dualCosetFinset (V : Submodule (ZMod q) C)
    (M : AddChar C ℂ ⧸ charAnnihilator V) : Finset (AddChar C ℂ) := by
  classical
  exact (dualChars C).filter (fun χ : AddChar C ℂ ↦ (χ : AddChar C ℂ ⧸ charAnnihilator V) = M)

theorem dualCosetFinset_def (V : Submodule (ZMod q) C)
    (M : AddChar C ℂ ⧸ charAnnihilator V) :
    dualCosetFinset V M = by
      classical
      exact (dualChars C).filter
        (fun χ : AddChar C ℂ ↦ (χ : AddChar C ℂ ⧸ charAnnihilator V) = M) := by
  rfl

/-- A character `χ` belongs to `dualCosetFinset V M` iff its quotient class is `M`. -/
@[simp, grind =]
theorem mem_dualCosetFinset_iff {V : Submodule (ZMod q) C}
    {M : AddChar C ℂ ⧸ charAnnihilator V} {χ : AddChar C ℂ} :
    χ ∈ dualCosetFinset V M ↔ (χ : AddChar C ℂ ⧸ charAnnihilator V) = M := by
  classical
  simp [dualCosetFinset_def]

/-- Distinct dual coset classes have disjoint `dualCosetFinset`s. -/
theorem disjoint_dualCosetFinset_of_ne {V : Submodule (ZMod q) C}
    {M₁ M₂ : AddChar C ℂ ⧸ charAnnihilator V} (hM : M₁ ≠ M₂) :
    Disjoint (dualCosetFinset V M₁) (dualCosetFinset V M₂) := by
  rw [Finset.disjoint_left]
  intro χ h₁ h₂
  rw [mem_dualCosetFinset_iff] at h₁ h₂
  exact hM (h₁.symm.trans h₂)

/-- The annihilator subgroup `charAnnihilator V` viewed as a `Finset (AddChar C ℂ)`. -/
def charAnnihilatorFinset (V : Submodule (ZMod q) C) : Finset (AddChar C ℂ) :=
  dualCosetFinset V 1

theorem charAnnihilatorFinset_def (V : Submodule (ZMod q) C) :
    charAnnihilatorFinset V = dualCosetFinset V 1 := by
  rfl

/-- A character `χ` belongs to `charAnnihilatorFinset V` iff `χ ∈ charAnnihilator V`. -/
@[simp, grind =]
theorem mem_charAnnihilatorFinset_iff {V : Submodule (ZMod q) C} {χ : AddChar C ℂ} :
    χ ∈ charAnnihilatorFinset V ↔ χ ∈ charAnnihilator V := by
  rw [charAnnihilatorFinset_def, mem_dualCosetFinset_iff, QuotientGroup.eq_one_iff]

/-- The annihilator of `⊥ : Submodule (ZMod q) C` as a `Finset` equals `dualChars C`. -/
@[simp]
theorem charAnnihilatorFinset_bot :
    charAnnihilatorFinset (⊥ : Submodule (ZMod q) C) = dualChars C := by
  ext χ; simp

/-- When `V = ⊥`, `dualCosets ⊥` is the singleton `{1}`. -/
@[simp]
theorem dualCosets_bot :
    dualCosets (⊥ : Submodule (ZMod q) C) = {1} := by
  ext M
  simp only [mem_dualCosets, Finset.mem_singleton, true_iff]
  obtain ⟨χ, rfl⟩ := QuotientGroup.mk_surjective M
  rw [QuotientGroup.eq_one_iff, charAnnihilator_bot]
  trivial

/-- Every dual coset `dualCosetFinset V M` is nonempty. -/
theorem dualCosetFinset_nonempty (V : Submodule (ZMod q) C)
    (M : AddChar C ℂ ⧸ charAnnihilator V) :
    (dualCosetFinset V M).Nonempty := by
  obtain ⟨χ, rfl⟩ := QuotientGroup.mk_surjective M
  exact ⟨χ, by simp⟩

/-- Summing over `dualCosetFinset V M` equals summing over `charAnnihilatorFinset V` translated
by any representative `χ₀ ∈ dualCosetFinset V M`. -/
theorem sum_dualCosetFinset_eq_sum_charAnnihilatorFinset {β : Type*} [AddCommMonoid β]
    (V : Submodule (ZMod q) C) {M : AddChar C ℂ ⧸ charAnnihilator V}
    {χ₀ : AddChar C ℂ} (hχ₀ : χ₀ ∈ dualCosetFinset V M) (f : AddChar C ℂ → β) :
    ∑ χ ∈ dualCosetFinset V M, f χ =
      ∑ η ∈ charAnnihilatorFinset V, f (χ₀ * η) := by
  rw [mem_dualCosetFinset_iff] at hχ₀
  subst hχ₀
  refine (Finset.sum_bij (fun (η : AddChar C ℂ) _ ↦ χ₀ * η) ?_ ?_ ?_ ?_).symm
  · intro η hη
    rw [mem_charAnnihilatorFinset_iff] at hη
    rw [mem_dualCosetFinset_iff, eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
    exact hη
  · intro _ _ _ _ h
    exact mul_left_cancel h
  · intro χ hχ
    rw [mem_dualCosetFinset_iff, eq_comm, QuotientGroup.eq] at hχ
    exact ⟨χ₀⁻¹ * χ, mem_charAnnihilatorFinset_iff.mpr hχ, mul_inv_cancel_left χ₀ χ⟩
  · intro _ _
    rfl

/-- Summing over `dualCosetFinset V M` equals summing over `η : charAnnihilator V`. -/
theorem sum_dualCosetFinset_eq_sum_charAnnihilator {β : Type*} [AddCommMonoid β]
    (V : Submodule (ZMod q) C) [Fintype (charAnnihilator V)]
    {M : AddChar C ℂ ⧸ charAnnihilator V} {χ₀ : AddChar C ℂ}
    (hχ₀ : χ₀ ∈ dualCosetFinset V M) (f : AddChar C ℂ → β) :
    ∑ χ ∈ dualCosetFinset V M, f χ =
      ∑ η : charAnnihilator V, f (χ₀ * (η : AddChar C ℂ)) := by
  rw [sum_dualCosetFinset_eq_sum_charAnnihilatorFinset V hχ₀]
  refine (Finset.sum_bij (fun (η : charAnnihilator V) _ ↦ (η : AddChar C ℂ))
    (fun η _ ↦ mem_charAnnihilatorFinset_iff.mpr η.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun η hη ↦ ⟨⟨η, mem_charAnnihilatorFinset_iff.mp hη⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Every dual coset `dualCosetFinset V M` has the same cardinality as
`charAnnihilatorFinset V`. -/
theorem card_dualCosetFinset_eq_card_charAnnihilatorFinset (V : Submodule (ZMod q) C)
    (M : AddChar C ℂ ⧸ charAnnihilator V) :
    (dualCosetFinset V M).card = (charAnnihilatorFinset V).card := by
  obtain ⟨χ₀, hχ₀⟩ := dualCosetFinset_nonempty V M
  rw [Finset.card_eq_sum_ones, sum_dualCosetFinset_eq_sum_charAnnihilatorFinset V hχ₀,
    Finset.sum_const, smul_eq_mul, mul_one]

/-- Summing over `dualChars C` decomposes fiberwise into `dualCosets V` and
`dualCosetFinset V M`. -/
theorem sum_dualCosetFinset {β : Type*} [AddCommMonoid β]
    (V : Submodule (ZMod q) C) (f : AddChar C ℂ → β) :
    ∑ M ∈ dualCosets V, ∑ χ ∈ dualCosetFinset V M, f χ =
      ∑ χ ∈ dualChars C, f χ := by
  classical
  have heq :
      (∑ M ∈ dualCosets V, ∑ χ ∈ dualCosetFinset V M, f χ) =
        ∑ M ∈ dualCosets V,
          ∑ χ ∈ (dualChars C).filter
            (fun χ : AddChar C ℂ ↦ (χ : AddChar C ℂ ⧸ charAnnihilator V) = M), f χ := by
    refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext χ; simp
  rw [heq]
  exact Finset.sum_fiberwise_of_maps_to (fun χ _ ↦ mem_dualCosets _) f

/-- For `χ₁ ∈ dualCosetFinset V M₁` and `χ₂ ∈ dualCosetFinset V M₂`, `χ₂ * χ₁⁻¹ ∈ charAnnihilator V`
iff `M₁ = M₂`. -/
theorem mul_inv_mem_charAnnihilator_iff (V : Submodule (ZMod q) C)
    {M₁ M₂ : AddChar C ℂ ⧸ charAnnihilator V} {χ₁ χ₂ : AddChar C ℂ}
    (h₁ : χ₁ ∈ dualCosetFinset V M₁) (h₂ : χ₂ ∈ dualCosetFinset V M₂) :
    χ₂ * χ₁⁻¹ ∈ charAnnihilator V ↔ M₁ = M₂ := by
  rw [mem_dualCosetFinset_iff] at h₁ h₂
  subst h₁ h₂
  rw [QuotientGroup.eq, mul_comm]

/-- Any character `χ` belongs to a unique dual coset `M ∈ dualCosets V`. -/
theorem existsUnique_dualCoset_mem (V : Submodule (ZMod q) C) (χ : AddChar C ℂ) :
    ∃! M ∈ dualCosets V, χ ∈ dualCosetFinset V M := by
  refine ⟨(χ : AddChar C ℂ ⧸ charAnnihilator V), ⟨mem_dualCosets _, by simp⟩, ?_⟩
  rintro M ⟨_, hM⟩
  exact (mem_dualCosetFinset_iff.mp hM).symm

/-- The cardinality of the dual character group `dualChars C` equals
`q ^ Module.finrank (ZMod q) C`. -/
theorem card_dualChars :
    (dualChars C).card = q ^ Module.finrank (ZMod q) C := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype (AddChar C ℂ) := Fintype.ofFinite (AddChar C ℂ)
  have hcard : (dualChars C).card = Fintype.card (AddChar C ℂ) := by
    rw [dualChars_def, Finset.card_univ]
  rw [hcard, AddChar.card_eq, ← Nat.card_eq_fintype_card, natCard_code_eq_pow_finrank]

/-- The cardinality of `dualChars C` equals `(codewords C).card`. -/
theorem card_dualChars_eq_card_codewords :
    (dualChars C).card = (codewords C).card := by
  rw [card_dualChars, card_codewords]

/-- The cardinality of `charAnnihilatorFinset V` equals
`q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)`. -/
theorem card_charAnnihilatorFinset (V : Submodule (ZMod q) C) :
    (charAnnihilatorFinset V).card =
      q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) := by
  classical
  have hfin : Finite (C ⧸ V) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective V)
  let _ : Fintype (C ⧸ V) := Fintype.ofFinite (C ⧸ V)
  let _ : Fintype (AddChar (C ⧸ V) ℂ) := inferInstance
  let _ : Fintype (charAnnihilator V) :=
    Fintype.ofEquiv _ (quotientAddCharEquivAnnihilator V).toEquiv
  have hcard : Fintype.card (charAnnihilator V) =
      q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) := by
    rw [← Fintype.card_congr (quotientAddCharEquivAnnihilator V).toEquiv, AddChar.card_eq,
      ← Nat.card_eq_fintype_card, natCard_quotient_code]
  rw [← hcard]
  refine (Finset.card_bij (fun (η : charAnnihilator V) _ ↦ (η : AddChar C ℂ))
    (fun η _ ↦ mem_charAnnihilatorFinset_iff.mpr η.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun η hη ↦ ⟨⟨η, mem_charAnnihilatorFinset_iff.mp hη⟩, Finset.mem_univ _, rfl⟩)).symm.trans
    Finset.card_univ

/-- Every dual coset `dualCosetFinset V M` has cardinality
`q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)`. -/
theorem card_dualCosetFinset (V : Submodule (ZMod q) C)
    (M : AddChar C ℂ ⧸ charAnnihilator V) :
    (dualCosetFinset V M).card =
      q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) := by
  rw [card_dualCosetFinset_eq_card_charAnnihilatorFinset, card_charAnnihilatorFinset]

/-- The number of dual cosets in `dualCosets V` is `q ^ Module.finrank (ZMod q) V`. -/
theorem card_dualCosets (V : Submodule (ZMod q) C) :
    (dualCosets V).card = q ^ Module.finrank (ZMod q) V := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Finite (AddChar C ℂ) := inferInstance
  let _ : Fintype (AddChar C ℂ) := Fintype.ofFinite (AddChar C ℂ)
  let _ : Finite (AddChar C ℂ ⧸ charAnnihilator V) :=
    Finite.of_surjective _ QuotientGroup.mk_surjective
  let _ : Fintype (AddChar C ℂ ⧸ charAnnihilator V) :=
    Fintype.ofFinite (AddChar C ℂ ⧸ charAnnihilator V)
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (charAnnihilator V)
  have hnatG : Nat.card (AddChar C ℂ) = q ^ Module.finrank (ZMod q) C := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← card_dualChars, dualChars_def]
  have hnatSub : Nat.card (charAnnihilator V) =
      q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) := by
    let _ : Fintype (charAnnihilator V) := Fintype.ofFinite (charAnnihilator V)
    have hbij : (charAnnihilatorFinset V).card = Fintype.card (charAnnihilator V) := by
      rw [← Finset.card_univ]
      exact (Finset.card_bij (fun (η : charAnnihilator V) _ ↦ (η : AddChar C ℂ))
        (fun η _ ↦ mem_charAnnihilatorFinset_iff.mpr η.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun η hη ↦ ⟨⟨η, mem_charAnnihilatorFinset_iff.mp hη⟩, Finset.mem_univ _, rfl⟩)).symm
    rw [Nat.card_eq_fintype_card, ← hbij, card_charAnnihilatorFinset]
  rw [hnatG, hnatSub] at hlag
  have hle : Module.finrank (ZMod q) V ≤ Module.finrank (ZMod q) C := Submodule.finrank_le V
  have hpow :
      q ^ Module.finrank (ZMod q) C =
        q ^ Module.finrank (ZMod q) V *
          q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow] at hlag
  have hpos : 0 < q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) :=
    Nat.pow_pos (Fact.out : q.Prime).pos
  have hnatQ : Nat.card (AddChar C ℂ ⧸ charAnnihilator V) = q ^ Module.finrank (ZMod q) V :=
    (Nat.mul_left_inj hpos.ne').mp hlag.symm
  have hcard : (dualCosets V).card = Nat.card (AddChar C ℂ ⧸ charAnnihilator V) := by
    rw [dualCosets_def, Finset.card_univ, Nat.card_eq_fintype_card]
  exact hcard.trans hnatQ

end DualCharFinite

/-! ### Character identities for finite abelian groups (Lemma 2.7) -/

section CharacterIdentities

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
variable {C : TauCeti.LinearCode (ZMod q) I}

/-- The inner-product sum using `χ₁⁻¹` agrees with complex conjugation. -/
theorem sum_addChar_inv_mul_eq_conj_mul (χ₁ χ₂ : AddChar C ℂ) :
    ∑ c ∈ codewords C, χ₁⁻¹ c * χ₂ c =
      ∑ c ∈ codewords C, starRingEnd ℂ (χ₁ c) * χ₂ c := by
  simp only [addChar_inv_apply_eq_conj]

/-- First character orthogonality relation on `C`:
`∑ c ∈ codewords C, χ₁⁻¹ c * χ₂ c = |(codewords C)| * δ_{χ₁, χ₂}`. -/
theorem sum_addChar_inv_mul (χ₁ χ₂ : AddChar C ℂ) [Decidable (χ₁ = χ₂)] :
    ∑ c ∈ codewords C, χ₁⁻¹ c * χ₂ c =
      if χ₁ = χ₂ then ((codewords C).card : ℂ) else 0 := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have heq : (∑ c ∈ codewords C, χ₁⁻¹ c * χ₂ c) = ∑ c : C, (χ₁⁻¹ * χ₂) c := by
    rw [← sum_codewords_eq_univ C]; rfl
  have hcard : (Fintype.card C : ℂ) = ((codewords C).card : ℂ) := by
    rw [← Nat.card_eq_fintype_card, natCard_code_eq_pow_finrank, card_codewords]
  rw [heq, AddChar.sum_eq_ite]
  simp only [← AddChar.one_eq_zero, inv_mul_eq_one, hcard]

theorem sum_addChar_inv_mul_self (χ : AddChar C ℂ) :
    ∑ c ∈ codewords C, χ⁻¹ c * χ c = ((codewords C).card : ℂ) := by
  classical
  simpa using sum_addChar_inv_mul (C := C) χ χ

theorem sum_addChar_inv_mul_of_ne {χ₁ χ₂ : AddChar C ℂ} (h : χ₁ ≠ χ₂) :
    ∑ c ∈ codewords C, χ₁⁻¹ c * χ₂ c = 0 := by
  classical
  simpa [h] using sum_addChar_inv_mul (C := C) χ₁ χ₂

/-- First character orthogonality relation in conjugate form. -/
theorem sum_addChar_conj_mul (χ₁ χ₂ : AddChar C ℂ) [Decidable (χ₁ = χ₂)] :
    ∑ c ∈ codewords C, starRingEnd ℂ (χ₁ c) * χ₂ c =
      if χ₁ = χ₂ then ((codewords C).card : ℂ) else 0 := by
  rw [← sum_addChar_inv_mul_eq_conj_mul, sum_addChar_inv_mul]

/-- Dual character orthogonality relation over `dualChars C`:
`∑ χ ∈ dualChars C, χ⁻¹ v * χ c = |(codewords C)| * δ_{v, c}`. -/
theorem sum_addChar_inv_mul_apply (v c : C) [Decidable (v = c)] :
    ∑ χ ∈ dualChars C, χ⁻¹ v * χ c =
      if v = c then ((codewords C).card : ℂ) else 0 := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype (AddChar C ℂ) := Fintype.ofFinite (AddChar C ℂ)
  have h : (∑ χ ∈ dualChars C, χ⁻¹ v * χ c) = ∑ χ : AddChar C ℂ, χ (c - v) := by
    rw [← sum_dualChars_eq_univ C]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [AddChar.inv_apply, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
  rw [h, AddChar.sum_apply_eq_ite]
  have hcard : (Fintype.card C : ℂ) = ((codewords C).card : ℂ) := by
    rw [← Nat.card_eq_fintype_card, natCard_code_eq_pow_finrank, card_codewords]
  rw [hcard]
  simp only [sub_eq_zero]
  by_cases hvc : v = c <;> simp [hvc, eq_comm]

theorem sum_addChar_inv_mul_apply_self (c : C) :
    ∑ χ ∈ dualChars C, χ⁻¹ c * χ c = ((codewords C).card : ℂ) := by
  classical
  simpa using sum_addChar_inv_mul_apply c c

theorem sum_addChar_inv_mul_apply_of_ne {v c : C} (h : v ≠ c) :
    ∑ χ ∈ dualChars C, χ⁻¹ v * χ c = 0 := by
  classical
  simpa [h] using sum_addChar_inv_mul_apply v c

/-- Character sum over `charAnnihilatorFinset V`: evaluates to `|(charAnnihilatorFinset V)|` on
`V` and `0` outside `V`. -/
theorem sum_charAnnihilator_apply (V : Submodule (ZMod q) C) (v : C) [Decidable (v ∈ V)] :
    ∑ χ ∈ charAnnihilatorFinset V, χ v =
      if v ∈ V then ((charAnnihilatorFinset V).card : ℂ) else 0 := by
  classical
  have hfinQ : Finite (C ⧸ V) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective V)
  let _ : Fintype (C ⧸ V) := Fintype.ofFinite (C ⧸ V)
  let _ : Fintype (charAnnihilator V) :=
    Fintype.ofEquiv _ (quotientAddCharEquivAnnihilator V).toEquiv
  have h1 : (∑ χ ∈ charAnnihilatorFinset V, χ v) =
      ∑ χ : charAnnihilator V, (χ : AddChar C ℂ) v := by
    refine (Finset.sum_bij (fun (η : charAnnihilator V) _ ↦ (η : AddChar C ℂ))
      (fun η _ ↦ mem_charAnnihilatorFinset_iff.mpr η.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun η hη ↦ ⟨⟨η, mem_charAnnihilatorFinset_iff.mp hη⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have h2 : (∑ χ : charAnnihilator V, (χ : AddChar C ℂ) v) =
      ∑ ψ : AddChar (C ⧸ V) ℂ, ψ (Submodule.Quotient.mk v) := by
    refine Fintype.sum_equiv (quotientAddCharEquivAnnihilator V).symm _ _ fun χ ↦ ?_
    exact (quotientAddCharEquivAnnihilator_symm_apply V χ v).symm
  have hcard : (Fintype.card (C ⧸ V) : ℂ) = ((charAnnihilatorFinset V).card : ℂ) := by
    rw [card_charAnnihilatorFinset, ← natCard_quotient_code, Nat.card_eq_fintype_card]
  rw [h1, h2, AddChar.sum_apply_eq_ite, hcard]
  simp only [Submodule.Quotient.mk_eq_zero]

theorem sum_charAnnihilator_apply_of_mem (V : Submodule (ZMod q) C) {v : C} (hv : v ∈ V) :
    ∑ χ ∈ charAnnihilatorFinset V, χ v = ((charAnnihilatorFinset V).card : ℂ) := by
  classical
  simpa [hv] using sum_charAnnihilator_apply V v

theorem sum_charAnnihilator_apply_of_notMem (V : Submodule (ZMod q) C) {v : C} (hv : v ∉ V) :
    ∑ χ ∈ charAnnihilatorFinset V, χ v = 0 := by
  classical
  simpa [hv] using sum_charAnnihilator_apply V v

/-- Character sum over the identity dual coset `dualCosetFinset V 1`. -/
theorem sum_dualCosetFinset_one_apply (V : Submodule (ZMod q) C) (v : C) [Decidable (v ∈ V)] :
    ∑ χ ∈ dualCosetFinset V 1, χ v =
      if v ∈ V then ((charAnnihilatorFinset V).card : ℂ) else 0 := by
  rw [← charAnnihilatorFinset_def, sum_charAnnihilator_apply]

/-- For a coset representative `χ₀ ∈ dualCosetFinset V M` and `d ∈ V`,
`∑ χ ∈ dualCosetFinset V M, χ d = χ₀ d * |(charAnnihilatorFinset V)|`. -/
theorem sum_dualCosetFinset_apply_of_mem_dualCosetFinset (V : Submodule (ZMod q) C)
    (M : AddChar C ℂ ⧸ charAnnihilator V) {χ₀ : AddChar C ℂ}
    (hχ₀ : χ₀ ∈ dualCosetFinset V M) {d : C} (hd : d ∈ V) :
    ∑ χ ∈ dualCosetFinset V M, χ d = χ₀ d * ((charAnnihilatorFinset V).card : ℂ) := by
  rw [sum_dualCosetFinset_eq_sum_charAnnihilatorFinset V hχ₀]
  have hmul :
      (∑ η ∈ charAnnihilatorFinset V, (χ₀ * η) d) =
        χ₀ d * ∑ η ∈ charAnnihilatorFinset V, η d := by
    rw [Finset.mul_sum]; rfl
  rw [hmul, sum_charAnnihilator_apply_of_mem V hd]

/-- For any dual coset `M` and `d ∉ V`, `∑ χ ∈ dualCosetFinset V M, χ d = 0`. -/
theorem sum_dualCosetFinset_apply_eq_zero_of_notMem (V : Submodule (ZMod q) C)
    (M : AddChar C ℂ ⧸ charAnnihilator V) {d : C} (hd : d ∉ V) :
    ∑ χ ∈ dualCosetFinset V M, χ d = 0 := by
  obtain ⟨χ₀, hχ₀⟩ := dualCosetFinset_nonempty V M
  rw [sum_dualCosetFinset_eq_sum_charAnnihilatorFinset V hχ₀]
  have hmul :
      (∑ η ∈ charAnnihilatorFinset V, (χ₀ * η) d) =
        χ₀ d * ∑ η ∈ charAnnihilatorFinset V, η d := by
    rw [Finset.mul_sum]; rfl
  rw [hmul, sum_charAnnihilator_apply_of_notMem V hd, mul_zero]

/-- For any dual coset `M` and `d ∈ V`, `‖∑ χ ∈ dualCosetFinset V M, χ d‖` equals
`(charAnnihilatorFinset V).card`. -/
theorem norm_sum_dualCosetFinset_apply_of_mem (V : Submodule (ZMod q) C)
    (M : AddChar C ℂ ⧸ charAnnihilator V) {d : C} (hd : d ∈ V) :
    ‖∑ χ ∈ dualCosetFinset V M, χ d‖ = (charAnnihilatorFinset V).card := by
  obtain ⟨χ₀, hχ₀⟩ := dualCosetFinset_nonempty V M
  rw [sum_dualCosetFinset_apply_of_mem_dualCosetFinset V M hχ₀ hd, norm_mul,
    addChar_norm_eq_one, one_mul, Complex.norm_natCast]

end CharacterIdentities

end

end Papers.arxiv_2606_07852
