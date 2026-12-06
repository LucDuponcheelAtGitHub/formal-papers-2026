module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dali Zangurashvili, "Idempotent radicals and factorization systems", arXiv:2610.34969,
https://arxiv.org/abs/2610.34969. Original paper copyright (c) 2026 Dali Zangurashvili,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.CategoryTheory.Abelian.Preradical

/-!
# Module Preradicals and Radicals

This module formalizes Section 2.1 ("Radicals") of Dali Zangurashvili, "Idempotent radicals and
factorization systems" (`arXiv:2610.34969`), developing preradicals on the category
`ModuleCat.{v} Λ` of left unital modules over an arbitrary associative ring `Λ` with unity.

## Main declarations
- `ModulePreradical`: preradical on `ModuleCat.{v} Λ` assigning a submodule `R M` to
  every `Λ`-module `M` functorially (`(R M).map f.hom ≤ R M'`), equipped with `DFunLike`,
  `PartialOrder`, `BoundedOrder`, `map_iso`, `comap_iso`, and `prod_eq`.
- `ModulePreradical.toPreradical`, `ofPreradical`, `orderIsoSubobjectId`: direct bridge
  for arbitrary `[Ring Λ]` to `CategoryTheory.Abelian.Preradical (ModuleCat.{v} Λ)` and order
  isomorphism `ModulePreradical.{v, u} Λ ≃o Subobject (𝟭 (ModuleCat.{v} Λ))`.
- `ModulePreradical.IsIdempotent`, `IsHereditary`, `IsCohereditary`, `IsRadical`:
  idempotence, hereditariness, cohereditariness, and radicality predicates with characterizations
  (`isIdempotent_iff_top`, `isIdempotent_iff_toPreradical`, `isHereditary_iff_comap_of_mono`,
  `map_mkQ_le`, `isCohereditary_iff_epi`, `isRadical_iff_toPreradical`).
- `ModulePreradical.IsHereditary.isIdempotent`, `IsCohereditary.isRadical`: every
  hereditary preradical is idempotent, and every cohereditary preradical is a radical.
- `intTorsionPreradical`: classical integer torsion preradical on `ModuleCat.{v} ℤ`,
  shown to be hereditary, idempotent, radical, and not cohereditary.

## Source correspondence
Formalizes Section 2.1 of `Idempotent_radicals3.tex`
(lines 118–142):
- Preradicals (lines 120–121): `ModulePreradical`, `ModulePreradical.toPreradical`,
  `ModulePreradical.orderIsoSubobjectId`.
- Idempotent preradicals (line 123): `ModulePreradical.IsIdempotent`,
  `isIdempotent_iff_top`, `isIdempotent_iff_toPreradical`.
- Hereditary and cohereditary preradicals (lines 126–134, Eqs. (2.1)–(2.2)):
  `ModulePreradical.IsHereditary`, `isHereditary_iff_comap_of_mono`,
  `ModulePreradical.IsCohereditary`, `map_mkQ_le`, `isCohereditary_iff_epi`.
- Hereditary implies idempotent (line 137):
  `ModulePreradical.IsHereditary.isIdempotent`.
- Radicals (line 139): `ModulePreradical.IsRadical`, `isRadical_iff_toPreradical`.
- Cohereditary implies radical (line 141):
  `ModulePreradical.IsCohereditary.isRadical`.

## Formalization Notes
- Line 123 of `Idempotent_radicals3.tex` prints `$\mathbf{R}(\mathbf{R}(M))=M$` as a
  typographical slip for `$\mathbf{R}(\mathbf{R}(M))=\mathbf{R}(M)$` (cf. line 259,
  `$\mathbf{R}(M') = \mathbf{R}\mathbf{R}(M')$`). `ModulePreradical.IsIdempotent`
  formalizes the standard condition `R(R(M)) = R(M)`.
-/

public section

namespace Papers.arxiv_2610_34969

open CategoryTheory

/-- A preradical on `ModuleCat.{v} Λ` assigns to every left `Λ`-module `M` a submodule `R M`
such that every `Λ`-module homomorphism `f : M ⟶ M'` maps `R M` into `R M'`. -/
structure ModulePreradical.{v, u} (Λ : Type u) [Ring Λ] : Type (max u (v + 1)) where
  /-- The submodule assigned by the preradical to each `Λ`-module. -/
  obj : ∀ M : ModuleCat.{v} Λ, Submodule Λ M
  /-- Every `Λ`-module homomorphism sends `obj M` into `obj M'`. -/
  map_le : ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), (obj M).map f.hom ≤ obj M'

universe v u

namespace ModulePreradical

section Basic

variable {Λ : Type u} [Ring Λ]

/-- View a `ModulePreradical` as a dependent function `∀ M, Submodule Λ M`. -/
instance : DFunLike (ModulePreradical.{v, u} Λ) (ModuleCat.{v} Λ) (fun M ↦ Submodule Λ M) where
  coe R := R.obj
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr

@[simp, grind =]
lemma coe_mk (obj : ∀ M : ModuleCat.{v} Λ, Submodule Λ M)
    (map_le : ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), (obj M).map f.hom ≤ obj M')
    (M : ModuleCat.{v} Λ) :
    (⟨obj, map_le⟩ : ModulePreradical.{v, u} Λ) M = obj M :=
  rfl

@[simp, grind =]
lemma obj_eq_coe (R : ModulePreradical.{v, u} Λ) (M : ModuleCat.{v} Λ) : R.obj M = R M :=
  rfl

@[ext]
theorem ext {R₁ R₂ : ModulePreradical.{v, u} Λ} (h : ∀ M, R₁ M = R₂ M) : R₁ = R₂ :=
  DFunLike.ext R₁ R₂ h

/-- Functoriality of a preradical on `ModuleCat.{v} Λ`: `(R M).map f.hom ≤ R M'`. -/
theorem map_hom_le (R : ModulePreradical.{v, u} Λ) {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    (R M).map f.hom ≤ R M' :=
  R.map_le f

/-- Every `f : M ⟶ M'` carries elements of `R M` into `R M'`. -/
theorem map_mem (R : ModulePreradical.{v, u} Λ) {M M' : ModuleCat.{v} Λ} (f : M ⟶ M')
    {x : M} (hx : x ∈ R M) : f.hom x ∈ R M' :=
  R.map_le f (Submodule.mem_map_of_mem hx)

/-- Preimage formulation of preradical functoriality: `R M ≤ (R M').comap f.hom`. -/
theorem le_comap_hom (R : ModulePreradical.{v, u} Λ) {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    R M ≤ (R M').comap f.hom :=
  Submodule.map_le_iff_le_comap.mp (R.map_le f)

/-- Pointwise submodule inclusion order on `ModulePreradical`. -/
instance : PartialOrder (ModulePreradical.{v, u} Λ) where
  le R₁ R₂ := ∀ M, R₁ M ≤ R₂ M
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ M := (h₁₂ M).trans (h₂₃ M)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun M ↦ le_antisymm (h₁₂ M) (h₂₁ M)

/-- Pointwise order characterization on `ModulePreradical`. -/
@[simp, grind =]
theorem le_def {R₁ R₂ : ModulePreradical.{v, u} Λ} : R₁ ≤ R₂ ↔ ∀ M, R₁ M ≤ R₂ M :=
  Iff.rfl

/-- The bottom preradical `⊥` sending every module to `⊥`. -/
instance : Bot (ModulePreradical.{v, u} Λ) :=
  ⟨{ obj := fun _ ↦ ⊥, map_le := fun _ ↦ by simp }⟩

/-- Definitional formula for the bottom preradical `⊥`. -/
lemma bot_def : (⊥ : ModulePreradical.{v, u} Λ).obj = fun _ ↦ ⊥ :=
  rfl

@[simp, grind =]
theorem bot_apply (M : ModuleCat.{v} Λ) : (⊥ : ModulePreradical.{v, u} Λ) M = ⊥ :=
  rfl

/-- The top preradical `⊤` sending every module to `⊤`. -/
instance : Top (ModulePreradical.{v, u} Λ) :=
  ⟨{ obj := fun _ ↦ ⊤, map_le := fun _ ↦ le_top }⟩

/-- Definitional formula for the top preradical `⊤`. -/
lemma top_def : (⊤ : ModulePreradical.{v, u} Λ).obj = fun _ ↦ ⊤ :=
  rfl

@[simp, grind =]
theorem top_apply (M : ModuleCat.{v} Λ) : (⊤ : ModulePreradical.{v, u} Λ) M = ⊤ :=
  rfl

/-- `ModulePreradical` forms a `BoundedOrder` under pointwise inclusion. -/
instance : BoundedOrder (ModulePreradical.{v, u} Λ) where
  bot_le _ _ := bot_le
  le_top _ _ := le_top

/-- Any module isomorphism `e : M ≅ M'` identifies `(R M).map e.hom.hom` with `R M'`. -/
@[simp, grind =]
theorem map_iso (R : ModulePreradical.{v, u} Λ) {M M' : ModuleCat.{v} Λ} (e : M ≅ M') :
    (R M).map e.hom.hom = R M' := by
  refine le_antisymm (R.map_le e.hom) ?_
  have hinv : ((R M').map e.inv.hom).map e.hom.hom ≤ (R M).map e.hom.hom :=
    Submodule.map_mono (R.map_le e.inv)
  rwa [← Submodule.map_comp, ← ModuleCat.hom_comp, e.inv_hom_id, ModuleCat.hom_id,
    Submodule.map_id] at hinv

/-- Any module isomorphism `e : M ≅ M'` identifies `(R M').comap e.hom.hom` with `R M`. -/
@[simp, grind =]
theorem comap_iso (R : ModulePreradical.{v, u} Λ) {M M' : ModuleCat.{v} Λ} (e : M ≅ M') :
    (R M').comap e.hom.hom = R M := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ R.map_mem e.hom hx⟩
  have hinv := R.map_mem e.inv hx
  simpa [← ModuleCat.comp_apply] using hinv

/-- Every module preradical preserves finite products: `R (M × N) = (R M).prod (R N)`. -/
theorem prod_eq (R : ModulePreradical.{v, u} Λ) (M N : ModuleCat.{v} Λ) :
    R (ModuleCat.of Λ (M × N)) = (R M).prod (R N) := by
  apply le_antisymm
  · intro x hx
    refine Submodule.mem_prod.mpr ⟨?_, ?_⟩
    · exact R.map_mem (ModuleCat.ofHom (LinearMap.fst Λ M N)) hx
    · exact R.map_mem (ModuleCat.ofHom (LinearMap.snd Λ M N)) hx
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := Submodule.mem_prod.mp hx
    have h₁ : (x.1, (0 : N)) ∈ R (ModuleCat.of Λ (M × N)) :=
      R.map_mem (ModuleCat.ofHom (LinearMap.inl Λ M N)) hx₁
    have h₂ : ((0 : M), x.2) ∈ R (ModuleCat.of Λ (M × N)) :=
      R.map_mem (ModuleCat.ofHom (LinearMap.inr Λ M N)) hx₂
    simpa using (R (ModuleCat.of Λ (M × N))).add_mem h₁ h₂

end Basic

section CategoricalBridge

variable {Λ : Type u} [Ring Λ]

/-- Convert a `ModulePreradical.{v, u} Λ` into a categorical `Abelian.Preradical (ModuleCat.{v} Λ)`
for an arbitrary associative ring `Λ` with unity. -/
@[expose]
def toPreradical (R : ModulePreradical.{v, u} Λ) : Abelian.Preradical (ModuleCat.{v} Λ) :=
  let F : ModuleCat.{v} Λ ⥤ ModuleCat.{v} Λ :=
    { obj M := ModuleCat.of Λ (R M)
      map f := ModuleCat.ofHom <|
        (f.hom.comp (R _).subtype).codRestrict (R _) fun x ↦ R.map_mem f x.2
      map_id _ := by ext x; rfl
      map_comp _ _ := by ext x; rfl }
  let ι : F ⟶ 𝟭 (ModuleCat.{v} Λ) :=
    { app M := ModuleCat.ofHom (R M).subtype
      naturality _ _ _ := by ext x; rfl }
  have : Mono ι := @NatTrans.mono_of_mono_app _ _ _ _ _ _ ι
    (fun M ↦ ModuleCat.mono_as_hom'_subtype (R M))
  MonoOver.mk ι

/-- Definitional characterization of `R.toPreradical` at `M`. -/
lemma toPreradical_def (R : ModulePreradical.{v, u} Λ) (M : ModuleCat.{v} Λ) :
    R.toPreradical.r.obj M = ModuleCat.of Λ (R M) ∧
      R.toPreradical.ι.app M = ModuleCat.ofHom (R M).subtype :=
  ⟨rfl, rfl⟩

@[simp, grind =]
lemma toPreradical_r_obj (R : ModulePreradical.{v, u} Λ) (M : ModuleCat.{v} Λ) :
    R.toPreradical.r.obj M = ModuleCat.of Λ (R M) :=
  rfl

@[simp, grind =]
lemma toPreradical_ι_app (R : ModulePreradical.{v, u} Λ) (M : ModuleCat.{v} Λ) :
    R.toPreradical.ι.app M = ModuleCat.ofHom (R M).subtype :=
  rfl

lemma toPreradical_r_map (R : ModulePreradical.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (f : M ⟶ M') :
    R.toPreradical.r.map f = ModuleCat.ofHom
      ((f.hom.comp (R M).subtype).codRestrict (R M') fun x ↦ R.map_mem f x.2) :=
  rfl

/-- Under `ModuleCat.subobjectModule`, `Subobject.mk (ModuleCat.ofHom N.subtype)` recovers `N`.
-/
@[simp, grind =]
theorem subobjectModule_mk_subtype (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    ModuleCat.subobjectModule M (Subobject.mk (ModuleCat.ofHom N.subtype)) = N :=
  (ModuleCat.subobjectModule M).apply_symm_apply N

/-- The objectwise subobject of `R.toPreradical` corresponds to `R M` under
`ModuleCat.subobjectModule`. -/
@[grind =]
theorem subobjectModule_toPreradical_subobject (R : ModulePreradical.{v, u} Λ)
    (M : ModuleCat.{v} Λ) :
    ModuleCat.subobjectModule M (R.toPreradical.subobject M) = R M := by
  rw [Abelian.Preradical.subobject_def]
  exact (ModuleCat.subobjectModule M).apply_symm_apply (R M)

/-- Under `ModuleCat.subobjectModule`, submodule functoriality `(S₁).map f.hom ≤ S₂` is
equivalent to categorical factorization `S₂.Factors (S₁.arrow ≫ f)`. -/
theorem subobjectModule_map_le_iff_factors {M M' : ModuleCat.{v} Λ}
    (S₁ : Subobject M) (S₂ : Subobject M') (f : M ⟶ M') :
    (ModuleCat.subobjectModule M S₁).map f.hom ≤ ModuleCat.subobjectModule M' S₂ ↔
      S₂.Factors (S₁.arrow ≫ f) := by
  change (LinearMap.range S₁.arrow.hom).map f.hom ≤ LinearMap.range S₂.arrow.hom ↔
    S₂.Factors (S₁.arrow ≫ f)
  constructor
  · intro h
    have hinj : Function.Injective S₂.arrow.hom :=
      (ModuleCat.mono_iff_injective S₂.arrow).mp inferInstance
    let e : (S₂ : ModuleCat.{v} Λ) ≃ₗ[Λ] LinearMap.range S₂.arrow.hom :=
      LinearEquiv.ofInjective S₂.arrow.hom hinj
    refine (Subobject.factors_iff _ _).mpr ⟨ModuleCat.ofHom (e.symm.toLinearMap.comp
      ((f.hom.comp S₁.arrow.hom).codRestrict (LinearMap.range S₂.arrow.hom) fun y ↦ ?_)), ?_⟩
    · exact h (Submodule.mem_map_of_mem (LinearMap.mem_range_self S₁.arrow.hom y))
    · ext y
      change S₂.arrow.hom (e.symm _) = f.hom (S₁.arrow.hom y)
      exact congrArg Subtype.val (e.apply_symm_apply ⟨f.hom (S₁.arrow.hom y), _⟩)
  · intro hf x hx
    rcases Submodule.mem_map.mp hx with ⟨y, ⟨z, rfl⟩, rfl⟩
    refine ⟨(S₂.factorThru (S₁.arrow ≫ f) hf).hom z, ?_⟩
    change (S₂.factorThru (S₁.arrow ≫ f) hf ≫ S₂.arrow) z = (S₁.arrow ≫ f) z
    rw [S₂.factorThru_arrow]

/-- Recover a `ModulePreradical.{v, u} Λ` from a categorical `Abelian.Preradical (ModuleCat.{v} Λ)`.
-/
@[expose]
noncomputable def ofPreradical (Φ : Abelian.Preradical (ModuleCat.{v} Λ)) :
    ModulePreradical.{v, u} Λ where
  obj M := ModuleCat.subobjectModule M (Φ.subobject M)
  map_le f := (subobjectModule_map_le_iff_factors (Φ.subobject _) (Φ.subobject _) f).mpr
    (Φ.factors_subobject_arrow_comp f)

/-- Definitional formula for `ofPreradical Φ M`. -/
lemma ofPreradical_def (Φ : Abelian.Preradical (ModuleCat.{v} Λ)) (M : ModuleCat.{v} Λ) :
    ofPreradical Φ M = ModuleCat.subobjectModule M (Φ.subobject M) :=
  rfl

@[simp, grind =]
theorem ofPreradical_apply (Φ : Abelian.Preradical (ModuleCat.{v} Λ)) (M : ModuleCat.{v} Λ) :
    ofPreradical Φ M = ModuleCat.subobjectModule M (Φ.subobject M) :=
  rfl

@[simp, grind =]
theorem ofPreradical_toPreradical (R : ModulePreradical.{v, u} Λ) :
    ofPreradical R.toPreradical = R :=
  ModulePreradical.ext fun M ↦ by
    rw [ofPreradical_apply, subobjectModule_toPreradical_subobject]

/-- Order isomorphism between `ModulePreradical.{v, u} Λ` and functorial objectwise subobject
families in `ModuleCat.{v} Λ`. -/
@[expose]
noncomputable def orderIsoSubobjectFamily :
    ModulePreradical.{v, u} Λ ≃o
      { S : ∀ M : ModuleCat.{v} Λ, Subobject M //
        ∀ ⦃M M' : ModuleCat.{v} Λ⦄ (f : M ⟶ M'), (S M').Factors ((S M).arrow ≫ f) } where
  toFun R := ⟨fun M ↦ (ModuleCat.subobjectModule M).symm (R M), fun M M' f ↦ by
    refine (subobjectModule_map_le_iff_factors _ _ f).mp ?_
    simp only [OrderIso.apply_symm_apply]
    exact R.map_le f⟩
  invFun S :=
    { obj M := ModuleCat.subobjectModule M (S.1 M)
      map_le f := (subobjectModule_map_le_iff_factors (S.1 _) (S.1 _) f).mpr (S.2 f) }
  left_inv R :=
    ModulePreradical.ext fun M ↦ (ModuleCat.subobjectModule M).apply_symm_apply (R M)
  right_inv S := by
    apply Subtype.ext
    funext M
    exact (ModuleCat.subobjectModule M).symm_apply_apply (S.1 M)
  map_rel_iff' {R₁ R₂} :=
    ⟨fun h M ↦ (ModuleCat.subobjectModule M).symm.le_iff_le.mp (h M),
     fun h M ↦ (ModuleCat.subobjectModule M).symm.le_iff_le.mpr (h M)⟩

/-- Order isomorphism between `ModulePreradical.{v, u} Λ` and `Subobject (𝟭 (ModuleCat.{v} Λ))`
for any associative ring `Λ` with unity. -/
@[expose]
noncomputable def orderIsoSubobjectId :
    ModulePreradical.{v, u} Λ ≃o Subobject (𝟭 (ModuleCat.{v} Λ)) :=
  orderIsoSubobjectFamily.trans Abelian.Preradical.subobjectIdOrderIsoSubobjectFamily.symm

@[simp, grind =]
theorem orderIsoSubobjectFamily_apply (R : ModulePreradical.{v, u} Λ) (M : ModuleCat.{v} Λ) :
    (orderIsoSubobjectFamily R).1 M = (ModuleCat.subobjectModule M).symm (R M) :=
  rfl

@[simp, grind =]
theorem orderIsoSubobjectFamily_symm_apply
    (S : { S : ∀ M : ModuleCat.{v} Λ, Subobject M //
      ∀ ⦃M M' : ModuleCat.{v} Λ⦄ (f : M ⟶ M'), (S M').Factors ((S M).arrow ≫ f) })
    (M : ModuleCat.{v} Λ) :
    orderIsoSubobjectFamily.symm S M = ModuleCat.subobjectModule M (S.1 M) :=
  rfl

/-- `orderIsoSubobjectId` sends `R` to the subobject `Subobject.mk R.toPreradical.ι`. -/
@[simp, grind =]
theorem orderIsoSubobjectId_apply (R : ModulePreradical.{v, u} Λ) :
    R.orderIsoSubobjectId = Subobject.mk R.toPreradical.ι := by
  apply Abelian.Preradical.subobjectIdOrderIsoSubobjectFamily.injective
  have hL : Abelian.Preradical.subobjectIdOrderIsoSubobjectFamily R.orderIsoSubobjectId =
      orderIsoSubobjectFamily R :=
    Abelian.Preradical.subobjectIdOrderIsoSubobjectFamily.apply_symm_apply _
  rw [hL]
  apply Subtype.ext
  funext M
  let Ψ : Abelian.Preradical (ModuleCat.{v} Λ) :=
    Subobject.representative.obj (Subobject.mk R.toPreradical.ι)
  have hR : (Abelian.Preradical.subobjectIdOrderIsoSubobjectFamily
      (Subobject.mk R.toPreradical.ι)).1 M = Ψ.subobject M := rfl
  rw [hR]
  let e : Ψ ≅ R.toPreradical := Subobject.representativeIso R.toPreradical
  let _ : IsIso e.hom.hom.left := inferInstance
  let _ : IsIso (e.hom.hom.left.app M) := inferInstance
  have hsub : Ψ.subobject M = R.toPreradical.subobject M :=
    Subobject.mk_eq_mk_of_comm _ _ (asIso (e.hom.hom.left.app M))
      (congrArg (fun η ↦ η.app M) (MonoOver.w e.hom))
  rw [hsub]
  exact ((ModuleCat.subobjectModule M).eq_symm_apply.mpr
    (subobjectModule_toPreradical_subobject R M)).symm

/-- Evaluating `orderIsoSubobjectId.symm` on `Subobject.mk Φ.ι` recovers `ofPreradical Φ`. -/
theorem orderIsoSubobjectId_symm_apply_mk (Φ : Abelian.Preradical (ModuleCat.{v} Λ)) :
    orderIsoSubobjectId.symm (Subobject.mk Φ.ι) = ofPreradical Φ := by
  apply orderIsoSubobjectId.injective
  rw [orderIsoSubobjectId.apply_symm_apply, orderIsoSubobjectId_apply]
  let isoObj (M : ModuleCat.{v} Λ) :
      (ofPreradical Φ).toPreradical.r.obj M ≅ Φ.r.obj M :=
    (LinearEquiv.ofInjective (Φ.subobject M).arrow.hom
      ((ModuleCat.mono_iff_injective (Φ.subobject M).arrow).mp inferInstance)).toModuleIso.symm ≪≫
      Subobject.underlyingIso (Φ.ι.app M)
  have hcomp (M : ModuleCat.{v} Λ) :
      (isoObj M).hom ≫ Φ.ι.app M = (ofPreradical Φ).toPreradical.ι.app M := by
    rw [toPreradical_ι_app]
    ext x
    change ((Subobject.underlyingIso (Φ.ι.app M)).hom ≫ Φ.ι.app M).hom
      ((LinearEquiv.ofInjective (Φ.subobject M).arrow.hom _).symm x) = x.1
    rw [Subobject.underlyingIso_hom_comp_eq_mk]
    exact congrArg Subtype.val
      ((LinearEquiv.ofInjective (Φ.subobject M).arrow.hom _).apply_symm_apply x)
  exact (Subobject.mk_eq_mk_of_comm _ Φ.ι
    (NatIso.ofComponents isoObj fun {X Y} f ↦ CopointedEndofunctor.naturality_of_counit_comp
      (F₁ := (ofPreradical Φ).toPreradical.toCopointedEndofunctor)
      (F₂ := Φ.toCopointedEndofunctor) (fun M ↦ (isoObj M).hom) hcomp f)
    (NatTrans.ext (funext hcomp))).symm

/-- Pointwise value of `orderIsoSubobjectId.symm S` at `M`. -/
theorem orderIsoSubobjectId_symm_apply (S : Subobject (𝟭 (ModuleCat.{v} Λ)))
    (M : ModuleCat.{v} Λ) :
    orderIsoSubobjectId.symm S M =
      ModuleCat.subobjectModule M ((Abelian.Preradical.subobjectIdOrderIsoSubobjectFamily S).1 M) :=
  rfl

end CategoricalBridge

section PredicatesAndLemmas

variable {Λ : Type u} [Ring Λ]

/-- A preradical `R` on `ModuleCat.{v} Λ` is **idempotent** if `R (R M) = R M` inside `M` for
every module `M`. -/
@[expose]
def IsIdempotent (R : ModulePreradical.{v, u} Λ) : Prop :=
  ∀ M : ModuleCat.{v} Λ, (R (ModuleCat.of Λ (R M))).map (R M).subtype = R M

/-- Definitional formula for `ModulePreradical.IsIdempotent`. -/
lemma isIdempotent_def (R : ModulePreradical.{v, u} Λ) :
    R.IsIdempotent = ∀ M : ModuleCat.{v} Λ,
      (R (ModuleCat.of Λ (R M))).map (R M).subtype = R M :=
  rfl

/-- Characterization of `ModulePreradical.IsIdempotent`. -/
@[grind =]
theorem isIdempotent_iff (R : ModulePreradical.{v, u} Λ) :
    R.IsIdempotent ↔ ∀ M : ModuleCat.{v} Λ,
      (R (ModuleCat.of Λ (R M))).map (R M).subtype = R M :=
  Iff.rfl

/-- A preradical `R` is idempotent iff `R (R M) = ⊤` inside `R M` for every `M`. -/
theorem isIdempotent_iff_top (R : ModulePreradical.{v, u} Λ) :
    R.IsIdempotent ↔ ∀ M : ModuleCat.{v} Λ, R (ModuleCat.of Λ (R M)) = ⊤ := by
  refine forall_congr' fun M ↦ ?_
  have hinj : Function.Injective (Submodule.map (R M).subtype) :=
    Submodule.map_injective_of_injective (R M).injective_subtype
  rw [← hinj.eq_iff, Submodule.map_top, Submodule.range_subtype]

/-- `R.IsIdempotent` coincides with `Abelian.Preradical.IsIdempotent` on `R.toPreradical`. -/
theorem isIdempotent_iff_toPreradical (R : ModulePreradical.{v, u} Λ) :
    R.IsIdempotent ↔ R.toPreradical.IsIdempotent := by
  rw [isIdempotent_iff_top, Abelian.Preradical.isIdempotent_iff_subobject_r_eq_top]
  refine forall_congr' fun M ↦ ?_
  rw [← Subobject.isIso_iff_mk_eq_top]
  change (R (ModuleCat.of Λ (R M)) = ⊤) ↔
    IsIso (ModuleCat.ofHom (R (ModuleCat.of Λ (R M))).subtype)
  constructor
  · intro h
    have hmono : Mono (ModuleCat.ofHom (R (ModuleCat.of Λ (R M))).subtype) :=
      ModuleCat.mono_as_hom'_subtype (R (ModuleCat.of Λ (R M)))
    have hepi : Epi (ModuleCat.ofHom (R (ModuleCat.of Λ (R M))).subtype) :=
      (ModuleCat.epi_iff_range_eq_top _).mpr
        (by rw [ModuleCat.hom_ofHom, Submodule.range_subtype, h])
    exact isIso_of_mono_of_epi _
  · intro hiso
    have hrange :=
      ModuleCat.range_eq_top_of_epi (ModuleCat.ofHom (R (ModuleCat.of Λ (R M))).subtype)
    rwa [ModuleCat.hom_ofHom, Submodule.range_subtype] at hrange

/-- A preradical `R` on `ModuleCat.{v} Λ` is **hereditary** if `R N = R M ⊓ N` inside `M` for
every submodule `N` of `M`. -/
@[expose]
def IsHereditary (R : ModulePreradical.{v, u} Λ) : Prop :=
  ∀ {M : ModuleCat.{v} Λ} (N : Submodule Λ M), (R (ModuleCat.of Λ N)).map N.subtype = R M ⊓ N

/-- Definitional formula for `ModulePreradical.IsHereditary`. -/
lemma isHereditary_def (R : ModulePreradical.{v, u} Λ) :
    R.IsHereditary = ∀ {M : ModuleCat.{v} Λ} (N : Submodule Λ M),
      (R (ModuleCat.of Λ N)).map N.subtype = R M ⊓ N :=
  rfl

/-- Characterization of `ModulePreradical.IsHereditary`. -/
@[grind =]
theorem isHereditary_iff (R : ModulePreradical.{v, u} Λ) :
    R.IsHereditary ↔ ∀ {M : ModuleCat.{v} Λ} (N : Submodule Λ M),
      (R (ModuleCat.of Λ N)).map N.subtype = R M ⊓ N :=
  Iff.rfl

/-- For every preradical `R` and submodule `N ≤ M`, `(R N).map N.subtype ≤ R M ⊓ N`. -/
theorem map_subtype_le_inf (R : ModulePreradical.{v, u} Λ) {M : ModuleCat.{v} Λ}
    (N : Submodule Λ M) :
    (R (ModuleCat.of Λ N)).map N.subtype ≤ R M ⊓ N :=
  le_inf (R.map_le (ModuleCat.ofHom N.subtype)) fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2

/-- A preradical `R` is hereditary iff `R M = (R M').comap f.hom` for every monomorphism
`f : M ⟶ M'`. -/
theorem isHereditary_iff_comap_of_mono (R : ModulePreradical.{v, u} Λ) :
    R.IsHereditary ↔
      ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), Mono f → R M = (R M').comap f.hom := by
  constructor
  · intro hR M M' f hf
    have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
    let N : Submodule Λ M' := LinearMap.range f.hom
    let e : M ≅ ModuleCat.of Λ N := (LinearEquiv.ofInjective f.hom hinj).toModuleIso
    have hcomp : e.hom ≫ ModuleCat.ofHom N.subtype = f := by
      ext x
      rfl
    have hmap : (R M).map f.hom = R M' ⊓ N := by
      rw [← hcomp, ModuleCat.hom_comp, Submodule.map_comp, R.map_iso e, ModuleCat.hom_ofHom,
        hR N]
    have hcomap := congrArg (Submodule.comap f.hom) hmap
    rw [Submodule.comap_map_eq_of_injective hinj, Submodule.comap_inf] at hcomap
    have hN : N.comap f.hom = ⊤ := by
      ext x
      simp [N]
    rwa [hN, inf_top_eq] at hcomap
  · intro h M N
    have hmono : Mono (ModuleCat.ofHom N.subtype) := ModuleCat.mono_as_hom'_subtype N
    have hcomap := h (ModuleCat.ofHom N.subtype) hmono
    rw [hcomap, ModuleCat.hom_ofHom, Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]

/-- Every hereditary preradical is idempotent. -/
theorem IsHereditary.isIdempotent {R : ModulePreradical.{v, u} Λ} (hR : R.IsHereditary) :
    R.IsIdempotent := by
  intro M
  rw [hR (R M), inf_idem]

/-- A preradical `R` on `ModuleCat.{v} Λ` is **cohereditary** if
`R (M ⧸ N) = (N ⊔ R M) / N` for every submodule `N` of `M`. -/
@[expose]
def IsCohereditary (R : ModulePreradical.{v, u} Λ) : Prop :=
  ∀ {M : ModuleCat.{v} Λ} (N : Submodule Λ M), R (ModuleCat.of Λ (M ⧸ N)) = (N ⊔ R M).map N.mkQ

/-- Definitional formula for `ModulePreradical.IsCohereditary`. -/
lemma isCohereditary_def (R : ModulePreradical.{v, u} Λ) :
    R.IsCohereditary = ∀ {M : ModuleCat.{v} Λ} (N : Submodule Λ M),
      R (ModuleCat.of Λ (M ⧸ N)) = (N ⊔ R M).map N.mkQ :=
  rfl

/-- Characterization of `ModulePreradical.IsCohereditary`. -/
@[grind =]
theorem isCohereditary_iff (R : ModulePreradical.{v, u} Λ) :
    R.IsCohereditary ↔ ∀ {M : ModuleCat.{v} Λ} (N : Submodule Λ M),
      R (ModuleCat.of Λ (M ⧸ N)) = (N ⊔ R M).map N.mkQ :=
  Iff.rfl

/-- For every preradical `R` and submodule `N ≤ M`, `(N ⊔ R M).map N.mkQ ≤ R (M ⧸ N)`. -/
theorem map_mkQ_le (R : ModulePreradical.{v, u} Λ) {M : ModuleCat.{v} Λ} (N : Submodule Λ M) :
    (N ⊔ R M).map N.mkQ ≤ R (ModuleCat.of Λ (M ⧸ N)) := by
  rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  exact R.map_le (ModuleCat.ofHom N.mkQ)

/-- A preradical `R` is cohereditary iff `R M' = (R M).map f.hom` for every epimorphism
`f : M ⟶ M'`. -/
theorem isCohereditary_iff_epi (R : ModulePreradical.{v, u} Λ) :
    R.IsCohereditary ↔
      ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), Epi f → R M' = (R M).map f.hom := by
  constructor
  · intro hR M M' f hf
    have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp hf
    let N : Submodule Λ M := LinearMap.ker f.hom
    let e : ModuleCat.of Λ (M ⧸ N) ≅ M' :=
      (LinearMap.quotKerEquivOfSurjective f.hom hsurj).toModuleIso
    have hcomp : ModuleCat.ofHom N.mkQ ≫ e.hom = f := by
      ext x
      exact LinearMap.quotKerEquivOfSurjective_apply_mk f.hom hsurj x
    rw [← R.map_iso e, hR N, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
      ← ModuleCat.hom_ofHom N.mkQ, ← Submodule.map_comp, ← ModuleCat.hom_comp, hcomp]
  · intro h M N
    have hepi : Epi (ModuleCat.ofHom N.mkQ) := ModuleCat.epi_as_hom''_mkQ N
    rw [h (ModuleCat.ofHom N.mkQ) hepi, ModuleCat.hom_ofHom, Submodule.map_sup,
      Submodule.mkQ_map_self, bot_sup_eq]

/-- A preradical `R` on `ModuleCat.{v} Λ` is a **radical** if `R (M ⧸ R M) = ⊥` for every
module `M`. -/
@[expose]
def IsRadical (R : ModulePreradical.{v, u} Λ) : Prop :=
  ∀ M : ModuleCat.{v} Λ, R (ModuleCat.of Λ (M ⧸ R M)) = ⊥

/-- Definitional formula for `ModulePreradical.IsRadical`. -/
lemma isRadical_def (R : ModulePreradical.{v, u} Λ) :
    R.IsRadical = ∀ M : ModuleCat.{v} Λ, R (ModuleCat.of Λ (M ⧸ R M)) = ⊥ :=
  rfl

/-- Characterization of `ModulePreradical.IsRadical`. -/
@[grind =]
theorem isRadical_iff (R : ModulePreradical.{v, u} Λ) :
    R.IsRadical ↔ ∀ M : ModuleCat.{v} Λ, R (ModuleCat.of Λ (M ⧸ R M)) = ⊥ :=
  Iff.rfl

/-- `R.IsRadical` coincides with `Abelian.Preradical.isRadical` on `R.toPreradical`. -/
theorem isRadical_iff_toPreradical (R : ModulePreradical.{v, u} Λ) :
    R.IsRadical ↔ Abelian.Preradical.isRadical (ModuleCat.{v} Λ) R.toPreradical := by
  rw [Abelian.Preradical.isRadical_iff_toCopointedEndofunctor,
    CopointedEndofunctor.isRadical_iff, isRadical_iff]
  refine forall_congr' fun M ↦ ?_
  have hcok : Limits.cokernel (R.toPreradical.toCopointedEndofunctor.counit.app M) ≅
      ModuleCat.of Λ (M ⧸ R M) := by
    let e₁ : Limits.cokernel (R.toPreradical.ι.app M) ≅
        ModuleCat.of Λ (M ⧸ LinearMap.range (R.toPreradical.ι.app M).hom) :=
      ModuleCat.cokernelIsoRangeQuotient (R.toPreradical.ι.app M)
    let e₂ : ModuleCat.of Λ (M ⧸ LinearMap.range (R.toPreradical.ι.app M).hom) ≅
        ModuleCat.of Λ (M ⧸ R M) :=
      (Submodule.quotEquivOfEq _ (R M) (by
        change LinearMap.range (ModuleCat.ofHom (R M).subtype).hom = R M
        rw [ModuleCat.hom_ofHom, Submodule.range_subtype])).toModuleIso
    exact e₁ ≪≫ e₂
  have hiso : R.toPreradical.toCopointedEndofunctor.toFunctor.obj
      (Limits.cokernel (R.toPreradical.toCopointedEndofunctor.counit.app M)) ≅
      ModuleCat.of Λ (R (ModuleCat.of Λ (M ⧸ R M))) :=
    R.toPreradical.toCopointedEndofunctor.toFunctor.mapIso hcok
  rw [hiso.isZero_iff, ModuleCat.isZero_iff_subsingleton, Submodule.subsingleton_iff_eq_bot]

/-- Every cohereditary preradical is a radical. -/
theorem IsCohereditary.isRadical {R : ModulePreradical.{v, u} Λ} (hR : R.IsCohereditary) :
    R.IsRadical := by
  intro M
  rw [hR (R M), sup_idem, Submodule.mkQ_map_self]

end PredicatesAndLemmas

end ModulePreradical

section IntTorsion

/-- The classical integer torsion preradical on `ModuleCat.{v} ℤ`, assigning to each `ℤ`-module
`M` its torsion submodule `{x : M | ∃ n : ℤ, n ≠ 0 ∧ n • x = 0}`. -/
@[expose]
def intTorsionPreradical : ModulePreradical.{v, 0} ℤ where
  obj M :=
    { carrier := {x : M | ∃ n : ℤ, n ≠ 0 ∧ n • x = 0}
      zero_mem' := ⟨1, one_ne_zero, zsmul_zero 1⟩
      add_mem' := by
        rintro x y ⟨m, hm, hmx⟩ ⟨n, hn, hny⟩
        refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
        rw [zsmul_add, mul_comm m n, mul_zsmul, hmx, zsmul_zero, zero_add, mul_comm n m, mul_zsmul,
          hny, zsmul_zero]
      smul_mem' := by
        rintro r x ⟨n, hn, hnx⟩
        refine ⟨n, hn, ?_⟩
        have hrx : @HSMul.hSMul ℤ M M (@instHSMul ℤ M M.isModule.toSMul) r x = r • x :=
          int_smul_eq_zsmul M.isModule r x
        rw [hrx, ← mul_zsmul, mul_comm n r, mul_zsmul, hnx, zsmul_zero] }
  map_le f x hx := by
    rcases hx with ⟨y, ⟨n, hn, hny⟩, rfl⟩
    exact ⟨n, hn, by rw [← map_zsmul f.hom, hny, map_zero]⟩

/-- Definitional characterization of the carrier of `intTorsionPreradical M`. -/
lemma intTorsionPreradical_def (M : ModuleCat.{v} ℤ) :
    (intTorsionPreradical M : Set M) = {x : M | ∃ n : ℤ, n ≠ 0 ∧ n • x = 0} :=
  rfl

/-- An element `x : M` belongs to `intTorsionPreradical M` iff `n • x = 0` for some `n ≠ 0`. -/
@[simp, grind =]
theorem mem_intTorsionPreradical_iff {M : ModuleCat.{v} ℤ} (x : M) :
    x ∈ intTorsionPreradical M ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 :=
  Iff.rfl

/-- The integer torsion preradical is hereditary. -/
theorem isHereditary_intTorsionPreradical : intTorsionPreradical.{v}.IsHereditary := by
  intro M N
  ext x
  simp only [Submodule.mem_map, Submodule.mem_inf, mem_intTorsionPreradical_iff]
  constructor
  · rintro ⟨y, ⟨n, hn, hny⟩, rfl⟩
    exact ⟨⟨n, hn, by rw [← map_zsmul N.subtype, hny, map_zero]⟩, y.2⟩
  · rintro ⟨⟨n, hn, hnx⟩, hxN⟩
    refine ⟨⟨x, hxN⟩, ⟨n, hn, Subtype.ext ?_⟩, rfl⟩
    change N.subtype (n • (⟨x, hxN⟩ : N)) = 0
    rw [map_zsmul]
    exact hnx

/-- The integer torsion preradical is idempotent. -/
theorem isIdempotent_intTorsionPreradical : intTorsionPreradical.{v}.IsIdempotent :=
  isHereditary_intTorsionPreradical.isIdempotent

/-- The integer torsion preradical is a radical. -/
theorem isRadical_intTorsionPreradical : intTorsionPreradical.{v}.IsRadical := by
  intro M
  refine le_antisymm (fun q hq ↦ ?_) bot_le
  rw [mem_intTorsionPreradical_iff] at hq
  obtain ⟨n, hn, hnq⟩ := hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (intTorsionPreradical M) q
  have hmk : n • (Submodule.Quotient.mk x : M ⧸ intTorsionPreradical M) =
      Submodule.Quotient.mk (n • x) := (map_zsmul (intTorsionPreradical M).mkQ n x).symm
  have hnx : (Submodule.Quotient.mk (n • x) : M ⧸ intTorsionPreradical M) = 0 :=
    hmk.symm.trans hnq
  rw [Submodule.Quotient.mk_eq_zero, mem_intTorsionPreradical_iff] at hnx
  obtain ⟨m, hm, hmnx⟩ := hnx
  have hx : x ∈ intTorsionPreradical M :=
    ⟨m * n, mul_ne_zero hm hn, (mul_zsmul x m n).trans hmnx⟩
  rw [Submodule.mem_bot]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

/-- The integer torsion preradical is not cohereditary, separating hereditariness from
cohereditariness. -/
theorem not_isCohereditary_intTorsionPreradical :
    ¬ intTorsionPreradical.{v}.IsCohereditary := by
  intro hCo
  let M : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} ℤ)
  let N : Submodule ℤ M := Submodule.span ℤ {ULift.up (2 : ℤ)}
  have hRM : intTorsionPreradical M = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨n, hn, hnx⟩ := (mem_intTorsionPreradical_iff x).mp hx
    have hmul : n * x.down = 0 := by
      have hd : n • x.down = 0 := congrArg ULift.down hnx
      rwa [zsmul_eq_mul] at hd
    have hx0 : x.down = 0 := (mul_eq_zero.mp hmul).resolve_left hn
    exact ULift.ext_iff.mpr hx0
  have hRHS : (N ⊔ intTorsionPreradical M).map N.mkQ = ⊥ := by
    rw [hRM, sup_bot_eq, Submodule.mkQ_map_self]
  have hLHS := hCo N
  rw [hRHS] at hLHS
  let q : ModuleCat.of ℤ (M ⧸ N) := N.mkQ (ULift.up (1 : ℤ))
  have h2q : (2 : ℤ) • q = 0 := by
    change (2 : ℤ) • N.mkQ (ULift.up (1 : ℤ)) = 0
    rw [← map_zsmul N.mkQ]
    change N.mkQ (ULift.up (2 * 1 : ℤ)) = 0
    rw [mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span rfl
  have hqmem : q ∈ intTorsionPreradical (ModuleCat.of ℤ (M ⧸ N)) :=
    ⟨2, by decide, h2q⟩
  rw [hLHS, Submodule.mem_bot] at hqmem
  have h1mem : ULift.up (1 : ℤ) ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hqmem
  rw [Submodule.mem_span_singleton] at h1mem
  obtain ⟨c, hc⟩ := h1mem
  have hcz : c * 2 = 1 := by
    have hd : c • (2 : ℤ) = 1 := congrArg ULift.down hc
    rwa [smul_eq_mul] at hd
  omega

end IntTorsion

end Papers.arxiv_2610_34969
