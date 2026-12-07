module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim T. Waddington, Alexander V.
   Gheorghiu, David J. Pym, "Inferentialist Game Semantics (Extended Abstract)",
   arXiv:2607.13855, https://arxiv.org/abs/2607.13855. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13855.BaseRule

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Base-Extension Semantics: Derivability, Support, and Soundness

Formalization of Sandqvist's atomic derivability in a base, the level-2 restriction
(Remark 4), base-extension formula and context support, and soundness of natural deduction
`NJ` over an arbitrary universe-polymorphic atom carrier `At : Type u`, following Section 2
and Appendix C of Waddington, Gheorghiu, and Pym (*Inferentialist Game Semantics*,
`arXiv:2607.13855v2`).

## Main declarations

- **Derivability in a base and level-2 restriction**: `BaseDerivable`,
  `BaseDerivable.mono`, `BaseDerivable.of_atom_mem`, `BaseDerivable.trans`,
  `baseDerivable_iff_union_atom_image`, `baseDerivable_finset_iff_union_map_atom`,
  `baseDerivable_finset_iff_union_image_atom`, `exists_atMostSecondLevel_base_iff`.
- **Support and soundness**: `BaseSupportsFormula`, `BaseSupportsFormula.mono`,
  `BaseSupportsFormula.of_bot`, `BaseSupports`, `baseSupports_def`, `BaseSupports.mono`,
  `BaseEntails`, `baseEntails_def`, `baseEntails_iff`, `baseSupports_empty`,
  `baseSupports_of_nonempty`, `baseSupports_iff_forall_extends`,
  `baseSupportsFormula_var`, `baseSupportsFormula_bot`, `baseSupportsFormula_and`,
  `baseSupportsFormula_imp`, `baseSupportsFormula_or`,
  `baseDerivable_iff_baseSupports_map_var`, `baseDerivable_iff_baseSupports_image_var`,
  `baseEntails_of_njFinDeriv`.

## Source correspondence

- `arxiv__2_.tex` (`arXiv:2607.13855v2`):
  - Definition 3 (`\label{def:derivability-in-a-base}`, lines 270–286): `BaseDerivable`,
    `BaseDerivable.mono`, `BaseDerivable.of_atom_mem`, `BaseDerivable.trans`,
    `baseDerivable_iff_union_atom_image`.
  - Remark 4 (`\label{rem:restriction}`, lines 314–322):
    `exists_atMostSecondLevel_base_iff`.
  - Figure 1 (`\label{fig:sandqvist-ipl}`, lines 287–313) & Definition 5
    (`\label{def:support}`, lines 324–333): `BaseSupportsFormula`, `BaseSupports`,
    `BaseEntails` and their `@[simp]` characterization lemmas.
  - Soundness direction of Sandqvist's Theorem 6 (`\label{thm:sandqvist-soundness-completeness}`,
    lines 342–345) and Sandqvist's atomic-base characterization (cited in `\label{app:metatheory}`,
    line 1536): `baseDerivable_iff_baseSupports_image_var`, `baseEntails_of_njFinDeriv`.
-/

universe u

public section

namespace Papers.arxiv_2607_13855

/-! ### Derivability in a Base and Level-2 Restriction -/

/-- Atomic derivability relation `S ⊢_B p` in base `B` from atom assumptions `S`. -/
inductive BaseDerivable {At : Type u} : Base At → Set At → At → Prop where
  /-- Reflexivity (`Ref`): every assumed atom `p ∈ S` is derivable from `S` in `B`. -/
  | ref {B : Base At} {S : Set At} {p : At} : p ∈ S → BaseDerivable B S p
  /-- Rule application (`App`): if `ρ ∈ B` and each premiss `π ∈ ρ.premisses` yields
  `π.conclusion` from `S` under `B ∪ π.premisses`, then `S ⊢_B ρ.conclusion`. -/
  | app {B : Base At} {S : Set At} (ρ : BaseRule At) :
      ρ ∈ B → (∀ π ∈ ρ.premisses, BaseDerivable (B ∪ (↑π.premisses : Base At)) S π.conclusion) →
      BaseDerivable B S ρ.conclusion

namespace BaseDerivable

/-- Monotonicity of `BaseDerivable` in both the base `B` and the assumption set `S`. -/
theorem mono {At : Type u} {B₁ B₂ : Base At} {S₁ S₂ : Set At} {p : At}
    (hB : B₁ ⊆ B₂) (hS : S₁ ⊆ S₂) (h : BaseDerivable B₁ S₁ p) : BaseDerivable B₂ S₂ p := by
  induction h generalizing B₂ S₂ with
  | ref hp => exact .ref (hS hp)
  | app ρ hρ _ ih =>
      exact .app ρ (hB hρ) fun π hπ ↦ ih π hπ (Set.union_subset_union_left _ hB) hS

/-- A `0`th-level base rule `BaseRule.atom p ∈ B` immediately derives `p` in `B`. -/
theorem of_atom_mem {At : Type u} {B : Base At} {S : Set At} {p : At}
    (h : BaseRule.atom p ∈ B) : BaseDerivable B S p := by
  have hconc : (BaseRule.atom p).conclusion = p := BaseRule.conclusion_atom p
  rw [← hconc]
  refine BaseDerivable.app (BaseRule.atom p) h fun π hπ ↦ ?_
  rw [BaseRule.premisses_atom] at hπ
  exact (Finset.notMem_empty π hπ).elim

/-- Cut (transitivity) for `BaseDerivable`: atom assumptions derivable from `T` can be
eliminated. -/
theorem trans {At : Type u} {B : Base At} {S T : Set At} {p : At}
    (h : BaseDerivable B S p) (hT : ∀ q ∈ S, BaseDerivable B T q) : BaseDerivable B T p := by
  induction h generalizing T with
  | ref hp => exact hT _ hp
  | app ρ hρ _ ih =>
      exact .app ρ hρ fun π hπ ↦
        ih π hπ fun q hq ↦ (hT q hq).mono Set.subset_union_left Set.Subset.rfl

end BaseDerivable

/-- Atom assumptions `S` are equivalent to adjoining the `0`th-level base rules
`BaseRule.atom '' S` to the base `B`. -/
theorem baseDerivable_iff_union_atom_image {At : Type u} {B : Base At} {S : Set At} {p : At} :
    BaseDerivable B S p ↔ BaseDerivable (B ∪ BaseRule.atom '' S) ∅ p := by
  constructor
  · intro h
    induction h with
    | ref hp => exact BaseDerivable.of_atom_mem (Or.inr ⟨_, hp, rfl⟩)
    | @app B₀ S₀ ρ hρ _ ih =>
        refine BaseDerivable.app ρ (Or.inl hρ) fun π hπ ↦ ?_
        have hmem := ih π hπ
        rwa [Set.union_right_comm] at hmem
  · intro h
    have aux : ∀ ⦃B' : Base At⦄ ⦃T : Set At⦄ ⦃q : At⦄,
        BaseDerivable B' T q → ∀ ⦃B₀ : Base At⦄,
          B' = B₀ ∪ BaseRule.atom '' S → T ⊆ S → BaseDerivable B₀ S q := by
      intro B' T q h'
      induction h' with
      | ref hq =>
          intro B₀ _ hT
          exact BaseDerivable.ref (hT hq)
      | app ρ hρ _ ih =>
          intro B₀ hEq hT
          subst hEq
          rcases hρ with hρB | ⟨q, hqS, rfl⟩
          · refine BaseDerivable.app ρ hρB fun π hπ ↦ ?_
            exact ih π hπ (Set.union_right_comm B₀ (BaseRule.atom '' S) ↑π.premisses) hT
          · simpa using BaseDerivable.ref hqS
    exact aux h rfl (Set.empty_subset S)

/-- Finite-assumption specialization of `baseDerivable_iff_union_atom_image` via `Finset.map`. -/
theorem baseDerivable_finset_iff_union_map_atom {At : Type u} {B : Base At} {T : Finset At}
    {p : At} :
    BaseDerivable B (↑T) p ↔
      BaseDerivable (B ∪ (↑(T.map ⟨BaseRule.atom, BaseRule.atom_injective⟩) : Base At)) ∅ p := by
  simpa [Finset.coe_map] using baseDerivable_iff_union_atom_image (B := B) (S := ↑T) (p := p)

/-- Finite-assumption specialization of `baseDerivable_iff_union_atom_image` via `Finset.image`. -/
theorem baseDerivable_finset_iff_union_image_atom {At : Type u} [DecidableEq (BaseRule At)]
    {B : Base At} {T : Finset At} {p : At} :
    BaseDerivable B (↑T) p ↔ BaseDerivable (B ∪ (↑(T.image BaseRule.atom) : Base At)) ∅ p := by
  simpa [Finset.coe_image] using baseDerivable_iff_union_atom_image (B := B) (S := ↑T) (p := p)

private noncomputable def flatPrem {At : Type u} (fresh : BaseRule At → At)
    (π : BaseRule At) : BaseRule At := by
  classical
  exact BaseRule.mk (π.premisses.image fun τ ↦ BaseRule.atom (fresh τ)) π.conclusion

private noncomputable def topRule {At : Type u} (fresh : BaseRule At → At)
    (ρ : BaseRule At) : BaseRule At := by
  classical
  exact BaseRule.mk (ρ.premisses.image (flatPrem fresh)) ρ.conclusion

private noncomputable def actRule {At : Type u} (fresh : BaseRule At → At)
    (σ : BaseRule At) : BaseRule At := by
  classical
  exact BaseRule.mk
    (insert (BaseRule.atom (fresh σ)) (σ.premisses.image (flatPrem fresh))) σ.conclusion

private def level2Base {At : Type u} (B : Base At) (fresh : BaseRule At → At) : Base At :=
  { r | (∃ ρ ∈ B, r = topRule fresh ρ) ∨
    (∃ σ : BaseRule At, (↑σ.atoms : Set At) ⊆ Base.atoms B ∧ r = actRule fresh σ) }

private lemma flatPrem_level_le {At : Type u} (fresh : BaseRule At → At) (π : BaseRule At) :
    (flatPrem fresh π).level ≤ 1 := by
  classical
  refine BaseRule.level_mk_le_succ_iff.mpr ?_
  simp only [Finset.mem_image]
  rintro _ ⟨τ, _, rfl⟩
  simp

private lemma topRule_level_le {At : Type u} (fresh : BaseRule At → At) (ρ : BaseRule At) :
    (topRule fresh ρ).level ≤ 2 := by
  classical
  refine BaseRule.level_mk_le_succ_iff.mpr ?_
  simp only [Finset.mem_image]
  rintro _ ⟨π, _, rfl⟩
  exact flatPrem_level_le fresh π

private lemma actRule_level_le {At : Type u} (fresh : BaseRule At → At) (σ : BaseRule At) :
    (actRule fresh σ).level ≤ 2 := by
  classical
  refine BaseRule.level_mk_le_succ_iff.mpr ?_
  simp only [Finset.mem_insert, Finset.mem_image]
  rintro x (rfl | ⟨π, _, rfl⟩)
  · simp
  · exact flatPrem_level_le fresh π

private lemma flatPrem_premisses_coe {At : Type u} (fresh : BaseRule At → At)
    (π : BaseRule At) :
    (↑(flatPrem fresh π).premisses : Base At) =
      (fun τ ↦ BaseRule.atom (fresh τ)) '' ↑π.premisses := by
  classical
  ext r
  simp [flatPrem]

private lemma flatPrem_conclusion {At : Type u} (fresh : BaseRule At → At) (π : BaseRule At) :
    (flatPrem fresh π).conclusion = π.conclusion :=
  BaseRule.conclusion_mk _ _

private lemma topRule_conclusion {At : Type u} (fresh : BaseRule At → At) (ρ : BaseRule At) :
    (topRule fresh ρ).conclusion = ρ.conclusion :=
  BaseRule.conclusion_mk _ _

private lemma actRule_conclusion {At : Type u} (fresh : BaseRule At → At) (σ : BaseRule At) :
    (actRule fresh σ).conclusion = σ.conclusion :=
  BaseRule.conclusion_mk _ _

private lemma level2Base_isAtMostLevel {At : Type u} (B : Base At) (fresh : BaseRule At → At) :
    Base.IsAtMostLevel 2 (level2Base B fresh) := by
  refine Base.isAtMostLevel_iff.mpr ?_
  rintro r (⟨ρ, _, rfl⟩ | ⟨σ, _, rfl⟩)
  · exact topRule_level_le fresh ρ
  · exact actRule_level_le fresh σ

private lemma level2Base_conclusion_mem {At : Type u} {B : Base At} {fresh : BaseRule At → At}
    {r : BaseRule At} (hr : r ∈ level2Base B fresh) : r.conclusion ∈ Base.atoms B := by
  rcases hr with ⟨ρ, hρ, rfl⟩ | ⟨σ, hσ, rfl⟩
  · rw [topRule_conclusion]
    exact Base.mem_atoms_iff.mpr ⟨ρ, hρ, BaseRule.conclusion_mem_atoms ρ⟩
  · rw [actRule_conclusion]
    exact hσ (BaseRule.conclusion_mem_atoms σ)

private lemma level2Base_fresh_of_derivable {At : Type u} {B : Base At} {fresh : BaseRule At → At}
    (hfresh_inj : Function.Injective fresh) (hfresh_notMem : ∀ σ, fresh σ ∉ Base.atoms B)
    {D : Set (BaseRule At)} {τ : BaseRule At}
    (h : BaseDerivable (level2Base B fresh ∪ (fun σ ↦ BaseRule.atom (fresh σ)) '' D)
      ∅ (fresh τ)) :
    τ ∈ D := by
  generalize hq : fresh τ = q at h
  cases h with
  | ref hmem => cases hmem
  | app r hr _ =>
      rcases hr with hrB' | ⟨σ, hσD, rfl⟩
      · exact absurd (hq ▸ level2Base_conclusion_mem hrB') (hfresh_notMem τ)
      · have hfeq : fresh σ = fresh τ := by simpa using hq.symm
        rwa [hfresh_inj hfeq] at hσD

private lemma level2Base_fwd {At : Type u} {B : Base At} {fresh : BaseRule At → At} :
    ∀ ⦃B₀ : Base At⦄ ⦃S : Set At⦄ ⦃p : At⦄,
      BaseDerivable B₀ S p → S = ∅ →
      ∀ ⦃D : Set (BaseRule At)⦄, B₀ = B ∪ D →
      (∀ σ ∈ D, (↑σ.atoms : Set At) ⊆ Base.atoms B) →
      BaseDerivable (level2Base B fresh ∪ (fun σ ↦ BaseRule.atom (fresh σ)) '' D) ∅ p := by
  intro B₀ S p h
  induction h with
  | ref hp =>
      intro hS
      subst hS
      cases hp
  | app r hr _ ih =>
      intro hS D hB₀ hD
      subst hS hB₀
      classical
      rcases hr with hrB | hrD
      · rw [← topRule_conclusion fresh r]
        refine BaseDerivable.app (topRule fresh r)
            (Or.inl (Or.inl ⟨r, hrB, rfl⟩)) fun π' hπ' ↦ ?_
        simp only [topRule, BaseRule.premisses_mk, Finset.mem_image] at hπ'
        rcases hπ' with ⟨π, hπ, rfl⟩
        rw [flatPrem_premisses_coe, flatPrem_conclusion, Set.union_assoc, ← Set.image_union]
        refine ih π hπ rfl (D := D ∪ ↑π.premisses) (Set.union_assoc B D ↑π.premisses) ?_
        intro σ hσ
        rcases hσ with hσD | hσπ
        · exact hD σ hσD
        · intro a ha
          exact Base.mem_atoms_iff.mpr ⟨r, hrB, BaseRule.atoms_subset_of_mem_premisses hπ
            (BaseRule.atoms_subset_of_mem_premisses hσπ ha)⟩
      · have hr_atoms : (↑r.atoms : Set At) ⊆ Base.atoms B := hD r hrD
        rw [← actRule_conclusion fresh r]
        refine BaseDerivable.app (actRule fresh r)
            (Or.inl (Or.inr ⟨r, hr_atoms, rfl⟩)) fun π' hπ' ↦ ?_
        simp only [actRule, BaseRule.premisses_mk, Finset.mem_insert, Finset.mem_image] at hπ'
        rcases hπ' with rfl | ⟨π, hπ, rfl⟩
        · simp only [BaseRule.premisses_atom, Finset.coe_empty, Set.union_empty,
            BaseRule.conclusion_atom]
          exact BaseDerivable.of_atom_mem (Or.inr ⟨r, hrD, rfl⟩)
        · rw [flatPrem_premisses_coe, flatPrem_conclusion, Set.union_assoc, ← Set.image_union]
          refine ih π hπ rfl (D := D ∪ ↑π.premisses) (Set.union_assoc B D ↑π.premisses) ?_
          intro σ hσ
          rcases hσ with hσD | hσπ
          · exact hD σ hσD
          · intro a ha
            exact hr_atoms (BaseRule.atoms_subset_of_mem_premisses hπ
              (BaseRule.atoms_subset_of_mem_premisses hσπ ha))

private lemma level2Base_bwd {At : Type u} {B : Base At} {fresh : BaseRule At → At}
    (hfresh_inj : Function.Injective fresh) (hfresh_notMem : ∀ σ, fresh σ ∉ Base.atoms B) :
    ∀ ⦃B₀ : Base At⦄ ⦃S : Set At⦄ ⦃p : At⦄,
      BaseDerivable B₀ S p → S = ∅ → p ∈ Base.atoms B →
      ∀ ⦃D : Set (BaseRule At)⦄,
      B₀ = level2Base B fresh ∪ (fun σ ↦ BaseRule.atom (fresh σ)) '' D →
      (∀ σ ∈ D, (↑σ.atoms : Set At) ⊆ Base.atoms B) →
      BaseDerivable (B ∪ D) ∅ p := by
  intro B₀ S p h
  induction h with
  | ref hp =>
      intro hS
      subst hS
      cases hp
  | app r hr hpre ih =>
      intro hS hp D hB₀ hD
      subst hS hB₀
      classical
      rcases hr with hrB' | ⟨σ, _, rfl⟩
      · rcases hrB' with ⟨ρ, hρB, rfl⟩ | ⟨σ, hσ_atoms, rfl⟩
        · rw [topRule_conclusion]
          refine BaseDerivable.app ρ (Or.inl hρB) fun π hπ ↦ ?_
          have hπ'_mem : flatPrem fresh π ∈ (topRule fresh ρ).premisses := by
            simp only [topRule, BaseRule.premisses_mk, Finset.mem_image]
            exact ⟨π, hπ, rfl⟩
          have hsub := ih (flatPrem fresh π) hπ'_mem rfl
            (flatPrem_conclusion fresh π ▸
              Base.mem_atoms_iff.mpr ⟨ρ, hρB, BaseRule.atoms_subset_of_mem_premisses hπ
                (BaseRule.conclusion_mem_atoms π)⟩)
            (D := D ∪ ↑π.premisses)
            (by rw [flatPrem_premisses_coe, Set.union_assoc, Set.image_union])
            (fun τ hτ ↦ by
              rcases hτ with hτD | hτπ
              · exact hD τ hτD
              · intro a ha
                exact Base.mem_atoms_iff.mpr ⟨ρ, hρB, BaseRule.atoms_subset_of_mem_premisses hπ
                  (BaseRule.atoms_subset_of_mem_premisses hτπ ha)⟩)
          rw [flatPrem_conclusion, ← Set.union_assoc] at hsub
          exact hsub
        · have hact_mem : BaseRule.atom (fresh σ) ∈ (actRule fresh σ).premisses := by
            simp [actRule]
          have hfresh_deriv : BaseDerivable
              (level2Base B fresh ∪ (fun τ ↦ BaseRule.atom (fresh τ)) '' D) ∅ (fresh σ) := by
            have hprem := hpre (BaseRule.atom (fresh σ)) hact_mem
            simpa [BaseRule.premisses_atom, BaseRule.conclusion_atom] using hprem
          have hσD : σ ∈ D := level2Base_fresh_of_derivable hfresh_inj hfresh_notMem hfresh_deriv
          rw [actRule_conclusion]
          refine BaseDerivable.app σ (Or.inr hσD) fun π hπ ↦ ?_
          have hπ'_mem : flatPrem fresh π ∈ (actRule fresh σ).premisses := by
            simp only [actRule, BaseRule.premisses_mk, Finset.mem_insert, Finset.mem_image]
            exact Or.inr ⟨π, hπ, rfl⟩
          have hsub := ih (flatPrem fresh π) hπ'_mem rfl
            (flatPrem_conclusion fresh π ▸
              hσ_atoms (BaseRule.atoms_subset_of_mem_premisses hπ
                (BaseRule.conclusion_mem_atoms π)))
            (D := D ∪ ↑π.premisses)
            (by rw [flatPrem_premisses_coe, Set.union_assoc, Set.image_union])
            (fun τ hτ ↦ by
              rcases hτ with hτD | hτπ
              · exact hD τ hτD
              · intro a ha
                exact hσ_atoms (BaseRule.atoms_subset_of_mem_premisses hπ
                  (BaseRule.atoms_subset_of_mem_premisses hτπ ha)))
          rw [flatPrem_conclusion, ← Set.union_assoc] at hsub
          exact hsub
      · exact absurd (by simpa using hp) (hfresh_notMem σ)

/-- Level-2 restriction: assuming a countable atom carrier and infinitely many atoms outside `B`,
every base `B` admits a base `B'` of level at most `2` with the same derivable atoms in `B`. -/
theorem exists_atMostSecondLevel_base_iff {At : Type u} [Countable At] (B : Base At)
    (hFresh : Infinite ((Base.atoms B)ᶜ : Set At)) :
    ∃ B' : Base At, Base.IsAtMostLevel 2 B' ∧
      ∀ p ∈ Base.atoms B, BaseDerivable B ∅ p ↔ BaseDerivable B' ∅ p := by
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (BaseRule At)
  let emb : ℕ ↪ ↑(Base.atoms B)ᶜ := Infinite.natEmbedding ↑(Base.atoms B)ᶜ
  let fresh : BaseRule At → At := fun σ ↦ (emb (enc σ)).1
  have hfresh_inj : Function.Injective fresh := fun σ₁ σ₂ h ↦
    henc (emb.injective (Subtype.ext h))
  have hfresh_notMem : ∀ σ : BaseRule At, fresh σ ∉ Base.atoms B := fun σ ↦ (emb (enc σ)).2
  refine ⟨level2Base B fresh, level2Base_isAtMostLevel B fresh, fun p hp ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h' := level2Base_fwd (fresh := fresh) h rfl (D := ∅)
      (Set.union_empty B).symm (fun _ hx ↦ hx.elim)
    simpa using h'
  · have h' :
        BaseDerivable (level2Base B fresh ∪ (fun σ ↦ BaseRule.atom (fresh σ)) '' ∅) ∅ p := by
      simpa using h
    have hb := level2Base_bwd hfresh_inj hfresh_notMem h' rfl hp rfl (fun _ hx ↦ hx.elim)
    simpa using hb

/-! ### Support in a Base and Soundness of `NJ` -/

/-- Sandqvist's formula support relation `⊩_B φ` in base `B`. -/
def BaseSupportsFormula {At : Type u} (B : Base At) : IntFormula At → Prop
  | .var p => BaseDerivable B ∅ p
  | .bot => ∀ p : At, BaseDerivable B ∅ p
  | .and φ ψ => BaseSupportsFormula B φ ∧ BaseSupportsFormula B ψ
  | .imp φ ψ => ∀ ⦃C : Base At⦄, B ⊆ C → BaseSupportsFormula C φ → BaseSupportsFormula C ψ
  | .or φ ψ =>
      ∀ ⦃C : Base At⦄, B ⊆ C → ∀ p : At,
        (∀ ⦃D : Base At⦄, C ⊆ D → BaseSupportsFormula D φ → BaseDerivable D ∅ p) →
        (∀ ⦃D : Base At⦄, C ⊆ D → BaseSupportsFormula D ψ → BaseDerivable D ∅ p) →
        BaseDerivable C ∅ p

/-- Monotonicity (persistence) of `BaseSupportsFormula` under base extension `B ⊆ C`. -/
theorem BaseSupportsFormula.mono {At : Type u} {B C : Base At} (hBC : B ⊆ C)
    {φ : IntFormula At} (h : BaseSupportsFormula B φ) : BaseSupportsFormula C φ := by
  induction φ with
  | var p => exact BaseDerivable.mono hBC Set.Subset.rfl h
  | bot => exact fun p ↦ BaseDerivable.mono hBC Set.Subset.rfl (h p)
  | and _ _ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | imp _ _ => exact fun _ hCD hDφ ↦ h (hBC.trans hCD) hDφ
  | or _ _ => exact fun _ hCD p hφ hψ ↦ h (hBC.trans hCD) p hφ hψ

/-- Ex falso for formula support: supporting `⊥` in `B` entails supporting every formula `φ`. -/
theorem BaseSupportsFormula.of_bot {At : Type u} {B : Base At} (φ : IntFormula At)
    (hbot : BaseSupportsFormula B .bot) : BaseSupportsFormula B φ := by
  induction φ generalizing B with
  | var p => exact hbot p
  | bot => exact hbot
  | and _ _ ihφ ihψ => exact ⟨ihφ hbot, ihψ hbot⟩
  | imp _ _ _ ihψ => exact fun _ hBC _ ↦ ihψ (BaseSupportsFormula.mono hBC hbot)
  | or _ _ => exact fun _ hBC p _ _ ↦ BaseSupportsFormula.mono hBC hbot p

/-- Sandqvist's context support relation `Δ ⊩_B φ` for a finite set of formulas `Δ`. -/
def BaseSupports {At : Type u} (B : Base At) (Δ : Finset (IntFormula At))
    (φ : IntFormula At) : Prop := by
  classical
  exact if Δ = ∅ then BaseSupportsFormula B φ
    else ∀ ⦃C : Base At⦄, B ⊆ C → (∀ ψ ∈ Δ, BaseSupportsFormula C ψ) → BaseSupportsFormula C φ

/-- Definitional unfolding of `BaseSupports`. -/
lemma baseSupports_def {At : Type u} (B : Base At) (Δ : Finset (IntFormula At))
    (φ : IntFormula At) :
    BaseSupports B Δ φ =
      (by classical
      exact if Δ = ∅ then BaseSupportsFormula B φ
        else ∀ ⦃C : Base At⦄, B ⊆ C → (∀ ψ ∈ Δ, BaseSupportsFormula C ψ) →
          BaseSupportsFormula C φ) := by rfl

/-- Support with an empty antecedent `∅ ⊩_B φ` coincides with formula support `⊩_B φ`. -/
@[simp] theorem baseSupports_empty {At : Type u} {B : Base At} {φ : IntFormula At} :
    BaseSupports B ∅ φ ↔ BaseSupportsFormula B φ := by
  classical
  simp [baseSupports_def]

/-- Characterization of `Δ ⊩_B φ` for nonempty `Δ` via base extensions. -/
@[simp] theorem baseSupports_of_nonempty {At : Type u} {B : Base At}
    {Δ : Finset (IntFormula At)} {φ : IntFormula At} (hΔ : Δ.Nonempty) :
    BaseSupports B Δ φ ↔
      ∀ ⦃C : Base At⦄, B ⊆ C → (∀ ψ ∈ Δ, BaseSupportsFormula C ψ) → BaseSupportsFormula C φ := by
  classical
  simp [baseSupports_def, hΔ.ne_empty]

/-- Universal characterization of `BaseSupports B Δ φ` valid for all `Δ : Finset (IntFormula At)`
(both empty and nonempty). -/
theorem baseSupports_iff_forall_extends {At : Type u} {B : Base At}
    {Δ : Finset (IntFormula At)} {φ : IntFormula At} :
    BaseSupports B Δ φ ↔
      ∀ ⦃C : Base At⦄, B ⊆ C → (∀ ψ ∈ Δ, BaseSupportsFormula C ψ) → BaseSupportsFormula C φ := by
  by_cases hΔ : Δ = ∅
  · subst hΔ
    simp only [baseSupports_empty, Finset.notMem_empty, false_implies, implies_true, true_implies]
    exact ⟨fun h _ hBC ↦ h.mono hBC, fun h ↦ h Set.Subset.rfl⟩
  · exact baseSupports_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hΔ)

/-- Monotonicity (persistence) of `BaseSupports` under base extension `B ⊆ C`. -/
theorem BaseSupports.mono {At : Type u} {B C : Base At} (hBC : B ⊆ C)
    {Δ : Finset (IntFormula At)} {φ : IntFormula At} (h : BaseSupports B Δ φ) :
    BaseSupports C Δ φ :=
  baseSupports_iff_forall_extends.mpr fun _ hCD ↦
    baseSupports_iff_forall_extends.mp h (hBC.trans hCD)

/-- Atomic clause `(At)`: `⊩_B p` iff `⊢_B p`. -/
@[simp] theorem baseSupportsFormula_var {At : Type u} {B : Base At} {p : At} :
    BaseSupportsFormula B (.var p) ↔ BaseDerivable B ∅ p := Iff.rfl

/-- Falsum clause `(⊥)`: `⊩_B ⊥` iff `⊢_B p` for every atom `p`. -/
@[simp] theorem baseSupportsFormula_bot {At : Type u} {B : Base At} :
    BaseSupportsFormula B .bot ↔ ∀ p : At, BaseDerivable B ∅ p := Iff.rfl

/-- Conjunction clause `(∧)`: `⊩_B φ ∧ ψ` iff `⊩_B φ` and `⊩_B ψ`. -/
@[simp] theorem baseSupportsFormula_and {At : Type u} {B : Base At} {φ ψ : IntFormula At} :
    BaseSupportsFormula B (.and φ ψ) ↔ BaseSupportsFormula B φ ∧ BaseSupportsFormula B ψ :=
  Iff.rfl

/-- Implication clause `(→)`: `⊩_B φ → ψ` iff `{φ} ⊩_B ψ`. -/
@[simp] theorem baseSupportsFormula_imp {At : Type u} {B : Base At} {φ ψ : IntFormula At} :
    BaseSupportsFormula B (.imp φ ψ) ↔ BaseSupports B {φ} ψ := by
  rw [baseSupports_of_nonempty (Finset.singleton_nonempty φ)]
  simp [BaseSupportsFormula]

/-- Disjunction clause `(∨)`: `⊩_B φ ∨ ψ` iff for every extension `C ⊇ B` and every atom `p`,
if `{φ} ⊩_C p` and `{ψ} ⊩_C p`, then `⊩_C p`. -/
@[simp] theorem baseSupportsFormula_or {At : Type u} {B : Base At} {φ ψ : IntFormula At} :
    BaseSupportsFormula B (.or φ ψ) ↔
      ∀ ⦃C : Base At⦄, B ⊆ C → ∀ p : At,
        BaseSupports C {φ} (.var p) → BaseSupports C {ψ} (.var p) →
        BaseSupportsFormula C (.var p) := by
  simp only [BaseSupportsFormula, baseSupports_of_nonempty (Finset.singleton_nonempty φ),
    baseSupports_of_nonempty (Finset.singleton_nonempty ψ), Finset.mem_singleton, forall_eq]

/-- Global base-extension semantic consequence `Γ ⊩ φ`: `Γ ⊩_B φ` holds in every base `B`. -/
def BaseEntails {At : Type u} (Γ : Finset (IntFormula At)) (φ : IntFormula At) : Prop :=
  ∀ B : Base At, BaseSupports B Γ φ

/-- Definitional unfolding of `BaseEntails`. -/
lemma baseEntails_def {At : Type u} (Γ : Finset (IntFormula At)) (φ : IntFormula At) :
    BaseEntails Γ φ = ∀ B : Base At, BaseSupports B Γ φ := by rfl

/-- Characterization of `BaseEntails Γ φ`. -/
@[simp] theorem baseEntails_iff {At : Type u} {Γ : Finset (IntFormula At)} {φ : IntFormula At} :
    BaseEntails Γ φ ↔ ∀ B : Base At, BaseSupports B Γ φ := Iff.rfl

/-- Sandqvist's atomic-base characterization via `Finset.map`: `T ⊢_B q` iff `T ⊩_B q`. -/
theorem baseDerivable_iff_baseSupports_map_var {At : Type u} {B : Base At} {T : Finset At}
    {q : At} :
    BaseDerivable B (↑T) q ↔
      BaseSupports B (T.map ⟨IntFormula.var, fun _ _ h ↦ IntFormula.var.inj h⟩) (.var q) := by
  rw [baseSupports_iff_forall_extends]
  constructor
  · intro h C hBC hC
    refine (h.mono hBC Set.Subset.rfl).trans fun p hp ↦ ?_
    exact baseSupportsFormula_var.mp (hC (.var p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩))
  · intro h
    refine baseDerivable_iff_union_atom_image.mpr ?_
    refine h Set.subset_union_left fun ψ hψ ↦ ?_
    rcases Finset.mem_map.mp hψ with ⟨p, hp, rfl⟩
    exact BaseDerivable.of_atom_mem (Or.inr ⟨p, hp, rfl⟩)

/-- Sandqvist's atomic-base characterization via `Finset.image`: `T ⊢_B q` iff `T ⊩_B q`. -/
theorem baseDerivable_iff_baseSupports_image_var {At : Type u} [DecidableEq At] {B : Base At}
    {T : Finset At} {q : At} :
    BaseDerivable B (↑T) q ↔ BaseSupports B (T.image IntFormula.var) (.var q) := by
  have hmap :
      T.map ⟨IntFormula.var, fun _ _ h ↦ IntFormula.var.inj h⟩ = T.image IntFormula.var :=
    Finset.map_eq_image _ _
  simpa [hmap] using baseDerivable_iff_baseSupports_map_var (B := B) (T := T) (q := q)

private lemma baseSupportsFormula_orElim {At : Type u} {φ ψ χ : IntFormula At} :
    ∀ {B : Base At}, BaseSupportsFormula B (.or φ ψ) →
      (∀ ⦃C : Base At⦄, B ⊆ C → BaseSupportsFormula C φ → BaseSupportsFormula C χ) →
      (∀ ⦃C : Base At⦄, B ⊆ C → BaseSupportsFormula C ψ → BaseSupportsFormula C χ) →
      BaseSupportsFormula B χ := by
  induction χ with
  | var p =>
      intro B hOr hφ hψ
      exact hOr Set.Subset.rfl p hφ hψ
  | bot =>
      intro B hOr hφ hψ p
      exact hOr Set.Subset.rfl p (fun _ hBC hCφ ↦ hφ hBC hCφ p) (fun _ hBC hCψ ↦ hψ hBC hCψ p)
  | and χ₁ χ₂ ih₁ ih₂ =>
      intro B hOr hφ hψ
      exact ⟨ih₁ hOr (fun _ hBC hCφ ↦ (hφ hBC hCφ).1) (fun _ hBC hCψ ↦ (hψ hBC hCψ).1),
        ih₂ hOr (fun _ hBC hCφ ↦ (hφ hBC hCφ).2) (fun _ hBC hCψ ↦ (hψ hBC hCψ).2)⟩
  | imp χ₁ χ₂ _ ih₂ =>
      intro B hOr hφ hψ C hBC hCχ₁
      exact ih₂ (hOr.mono hBC)
        (fun _ hCD hDφ ↦ hφ (hBC.trans hCD) hDφ Set.Subset.rfl (hCχ₁.mono hCD))
        (fun _ hCD hDψ ↦ hψ (hBC.trans hCD) hDψ Set.Subset.rfl (hCχ₁.mono hCD))
  | or χ₁ χ₂ _ _ =>
      intro B hOr hφ hψ C hBC p h₁ h₂
      refine hOr hBC p ?_ ?_
      · intro D hCD hDφ
        exact hφ (hBC.trans hCD) hDφ Set.Subset.rfl p
          (fun _ hDE hE₁ ↦ h₁ (hCD.trans hDE) hE₁)
          (fun _ hDE hE₂ ↦ h₂ (hCD.trans hDE) hE₂)
      · intro D hCD hDψ
        exact hψ (hBC.trans hCD) hDψ Set.Subset.rfl p
          (fun _ hDE hE₁ ↦ h₁ (hCD.trans hDE) hE₁)
          (fun _ hDE hE₂ ↦ h₂ (hCD.trans hDE) hE₂)

/-- Soundness of natural deduction `NJFinDeriv` with respect to Sandqvist's base-extension
semantics `BaseEntails`. -/
theorem baseEntails_of_njFinDeriv {At : Type u} {Γ : Finset (IntFormula At)}
    {φ : IntFormula At} (h : NJFinDeriv Γ φ) : BaseEntails Γ φ := by
  have hgen : ∀ ⦃Δ : Set (IntFormula At)⦄ ⦃ψ : IntFormula At⦄,
      NJDeriv Δ ψ → ∀ ⦃B : Base At⦄, (∀ θ ∈ Δ, BaseSupportsFormula B θ) →
      BaseSupportsFormula B ψ := by
    intro Δ ψ hderiv
    induction hderiv with
    | hyp hmem =>
        intro B hB
        exact hB _ hmem
    | @botElim Δ₀ ψ _ ih =>
        intro B hB
        exact BaseSupportsFormula.of_bot ψ (ih hB)
    | andIntro _ _ ih₁ ih₂ =>
        intro B hB
        exact ⟨ih₁ hB, ih₂ hB⟩
    | andElimLeft _ ih =>
        intro B hB
        exact (ih hB).1
    | andElimRight _ ih =>
        intro B hB
        exact (ih hB).2
    | @orIntroLeft Δ₀ φ₀ ψ₀ _ ih =>
        intro B hB C hBC p hL _
        exact hL Set.Subset.rfl ((ih hB).mono hBC)
    | @orIntroRight Δ₀ φ₀ ψ₀ _ ih =>
        intro B hB C hBC p _ hR
        exact hR Set.Subset.rfl ((ih hB).mono hBC)
    | orElim _ _ _ ih₀ ih₁ ih₂ =>
        intro B hB
        refine baseSupportsFormula_orElim (ih₀ hB) ?_ ?_
        · intro C hBC hCφ
          refine ih₁ fun θ hθ ↦ ?_
          rcases Set.mem_insert_iff.mp hθ with rfl | hθΔ
          · exact hCφ
          · exact (hB θ hθΔ).mono hBC
        · intro C hBC hCψ
          refine ih₂ fun θ hθ ↦ ?_
          rcases Set.mem_insert_iff.mp hθ with rfl | hθΔ
          · exact hCψ
          · exact (hB θ hθΔ).mono hBC
    | impIntro _ ih =>
        intro B hB C hBC hCφ
        refine ih fun θ hθ ↦ ?_
        rcases Set.mem_insert_iff.mp hθ with rfl | hθΔ
        · exact hCφ
        · exact (hB θ hθΔ).mono hBC
    | impElim _ _ ih₁ ih₂ =>
        intro B hB
        exact ih₂ hB Set.Subset.rfl (ih₁ hB)
  intro B
  refine baseSupports_iff_forall_extends.mpr fun C _ hC ↦ ?_
  exact hgen (njFinDeriv_iff.mp h) fun θ hθ ↦ hC θ (Finset.mem_coe.mp hθ)

end Papers.arxiv_2607_13855

end
