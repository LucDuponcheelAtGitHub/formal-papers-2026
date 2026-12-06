module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dali Zangurashvili, "Idempotent radicals and factorization systems", arXiv:2610.34969,
https://arxiv.org/abs/2610.34969. Original paper copyright (c) 2026 Dali Zangurashvili,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2610_34969.ClosureFactorization
public import Papers.arxiv_2610_34969.Preradicals

/-!
# Lower Closure Operators, Idempotent Preradicals, and Factorization Systems

This module formalizes Section 3 ("Idempotent radicals and factorization systems, I") of Dali
Zangurashvili, "Idempotent radicals and factorization systems" (`arXiv:2610.34969`), characterizing
orthogonal factorization systems on `ModuleCat.{v} Λ` (for an arbitrary associative ring `Λ` with
unity) corresponding to idempotent preradicals, idempotent radicals, hereditary preradicals and
radicals, and cohereditary idempotent radicals via the lower closure operator `c_R`.

## Main declarations
- `lowerClosure`: lower closure operator `c_R` sending `N ≤ M` to `N ⊔ R M`.
- `lowerOrthFactorization`, `mem_lowerOrthFactorization_left_iff`,
  `mem_lowerOrthFactorization_right_iff`, `lowerFactorizationData`,
  `map_subtype_range_sup_preradical_eq`,
  `smallestMSubmodule_lowerOrthFactorization`:
  the lower orthogonal factorization system `(E₁, M₁) = G(c_R)` and its explicit factorization.
- `CondI`, `CondII`, `CondII'`, `CondIII`,
  `condI_and_condII_iff_condI_and_condII'`, `condIII_iff_isZero`:
  conditions (i), (ii), (ii'), and (iii) on orthogonal factorization systems.
- `preradicalOfOrthFactorization`,
  `idempotentPreradicalOrderIsoOrthFactorization`,
  `idempotentRadicalOrderIsoOrthFactorization`,
  `exists_condI_condII_not_condIII`:
  order-reversing bijections for idempotent preradicals and radicals, and `ZMod 4` witness.
- `CondIV`, `CondV`, `condV_iff_exists`,
  `condIV_iff_condV`, `isHereditary_iff_lowerCondIV`,
  `isHereditary_iff_lowerCondV`,
  `hereditaryPreradicalOrderIsoOrthFactorization`,
  `hereditaryRadicalOrderIsoOrthFactorization`:
  conditions (iv) and (v), hereditariness characterizations, and order-reversing bijections.
- `CondVI`, `condVI_iff_exists`,
  `isCohereditary_iff_lowerCondVI_of_isIdempotent`,
  `isCohereditary_iff_lowerCondVI`,
  `cohereditaryIdempotentRadicalOrderIsoOrthFactorization`:
  condition (vi), cohereditariness characterizations, and order-reversing bijection.

## Source correspondence
All references are to `Idempotent_radicals3.tex`, Section 3
(lines 241–401, with line 77 in the Introduction):
- Lines 77, 247, 259–260: `lowerClosure`, `lowerClosure_isIdempotent`,
  `lowerClosure_isWeaklyHereditary`, `lowerClosure_isAdditive`,
  `lowerClosure_le_iff`, `lowerClosure_injective`.
- Lines 247–263 (diagrams (3.1)–(3.2)): `lowerOrthFactorization`,
  `mem_lowerOrthFactorization_left_iff`,
  `mem_lowerOrthFactorization_right_iff`, `lowerFactorizationData`,
  `map_subtype_range_sup_preradical_eq`,
  `smallestMSubmodule_lowerOrthFactorization`.
- Lines 268–277: `CondI`, `CondII`, `CondII'`,
  `CondIII`, `condIII_iff_isZero`,
  `condI_and_condII_iff_condI_and_condII'`.
- Lines 280–305 (Theorem 3.1, Remark 3.2):
  `preradicalOfOrthFactorization`,
  `idempotentPreradicalOrderIsoOrthFactorization`,
  `idempotentRadicalOrderIsoOrthFactorization`,
  `exists_condI_condII_not_condIII`.
- Lines 309–355 (Proposition 3.3, Theorem 3.4): `CondIV`,
  `CondV`, `condV_iff_exists`, `condIV_iff_condV`,
  `isHereditary_iff_lowerCondIV`, `isHereditary_iff_lowerCondV`,
  `hereditaryPreradicalOrderIsoOrthFactorization`,
  `hereditaryPreradicalOrderIsoOrthFactorizationV`,
  `hereditaryRadicalOrderIsoOrthFactorization`,
  `hereditaryRadicalOrderIsoOrthFactorizationV`.
- Lines 359–401 (Proposition 3.5, Theorem 3.6): `CondVI`,
  `condVI_iff_exists`, `isCohereditary_iff_lowerCondVI_of_isIdempotent`,
  `isCohereditary_iff_lowerCondVI`, `condIII_of_condI_condII_condVI`,
  `cohereditaryIdempotentRadicalOrderIsoOrthFactorization`.

## Formalization Notes
- Line 251 prints `$\mathrm{Im}\, M$` for `$\mathrm{Im}\, m$`; line 259 prints `$e \in \mathbb{E}$`
  for `$e \in \mathbb{E}_1$`; line 263 prints `$\mathbb{M}$-submodule` for
  `$\mathbb{M}_1$-submodule`.
- Line 317 prints "into $N$ and $M$ respectively" instead of "into $M$ and $M'$ respectively".
- Line 388 cites "condition (v)" where condition (vi) is meant (in Proposition 3.5).
-/

public section

universe v u

namespace Papers.arxiv_2610_34969

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

section LowerClosure

variable {Λ : Type u} [Ring Λ]

/-- The lower closure operator `c_R` associated to a module preradical `R` on `ModuleCat.{v} Λ`,
sending each submodule `N ≤ M` to `N ⊔ R M`. -/
@[expose]
def lowerClosure (R : ModulePreradical.{v, u} Λ) : ModuleClosureOperator.{v, u} Λ where
  cl M N := N ⊔ R M
  le_cl _ _ := le_sup_left
  mono_cl _ _ _ h := sup_le_sup_right h _
  map_cl_le f N := by
    rw [Submodule.map_sup]
    exact sup_le_sup_left (R.map_hom_le f) _

/-- Definitional unfolding of `lowerClosure`. -/
lemma lowerClosure_def (R : ModulePreradical.{v, u} Λ) (M : ModuleCat.{v} Λ)
    (N : Submodule Λ M) : (lowerClosure R).cl M N = N ⊔ R M := rfl

/-- Evaluation of `lowerClosure` at a module `M` and submodule `N`. -/
@[simp, grind =]
theorem lowerClosure_apply (R : ModulePreradical.{v, u} Λ) (M : ModuleCat.{v} Λ)
    (N : Submodule Λ M) : lowerClosure R M N = N ⊔ R M := rfl

/-- The lower closure operator `lowerClosure R` is idempotent for every preradical `R`. -/
theorem lowerClosure_isIdempotent (R : ModulePreradical.{v, u} Λ) :
    (lowerClosure R).IsIdempotent := by
  rw [ModuleClosureOperator.isIdempotent_iff]
  intro M N
  simp only [lowerClosure_apply, sup_assoc, sup_idem]

/-- For an idempotent preradical `R` and any submodule `K ≤ M` containing `R M`, the image of
`R K` under the inclusion `K ↪ M` equals `R M`. -/
theorem map_subtype_preradical_eq_of_le {R : ModulePreradical.{v, u} Λ} (hR : R.IsIdempotent)
    {M : ModuleCat.{v} Λ} {K : Submodule Λ M} (hRK : R M ≤ K) :
    (R (ModuleCat.of Λ K)).map K.subtype = R M := by
  refine le_antisymm (R.map_hom_le (ModuleCat.ofHom K.subtype)) ?_
  have hRM : (R (ModuleCat.of Λ (R M))).map (R M).subtype = R M :=
    (ModulePreradical.isIdempotent_iff R).mp hR M
  have hmap : ((R (ModuleCat.of Λ (R M))).map (Submodule.inclusion hRK)).map K.subtype =
      (R (ModuleCat.of Λ (R M))).map (R M).subtype := by
    rw [← Submodule.map_comp, Submodule.subtype_comp_inclusion]
  rw [← hRM, ← hmap]
  exact Submodule.map_mono (R.map_hom_le (ModuleCat.ofHom (Submodule.inclusion hRK)))

/-- Whenever `R` is an idempotent preradical, `lowerClosure R` is weakly hereditary. -/
theorem lowerClosure_isWeaklyHereditary {R : ModulePreradical.{v, u} Λ} (hR : R.IsIdempotent) :
    (lowerClosure R).IsWeaklyHereditary := by
  rw [ModuleClosureOperator.isWeaklyHereditary_def]
  intro M N
  rw [ModuleClosureOperator.isDense_iff, lowerClosure_apply]
  apply Submodule.map_injective_of_injective (N ⊔ R M).injective_subtype
  change ((LinearMap.range (Submodule.inclusion (le_sup_left : N ≤ N ⊔ R M))) ⊔
    R (ModuleCat.of Λ ↥(N ⊔ R M))).map (N ⊔ R M).subtype =
      (⊤ : Submodule Λ ↥(N ⊔ R M)).map (N ⊔ R M).subtype
  rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype, ← LinearMap.range_comp,
    Submodule.subtype_comp_inclusion, Submodule.range_subtype,
    map_subtype_preradical_eq_of_le hR le_sup_right]

/-- The lower closure operator `lowerClosure R` is additive for every preradical `R`. -/
theorem lowerClosure_isAdditive (R : ModulePreradical.{v, u} Λ) :
    (lowerClosure R).IsAdditive := by
  rw [ModuleClosureOperator.isAdditive_iff]
  intro M N₁ N₂
  simp only [lowerClosure_apply, sup_sup_sup_comm, sup_idem]

/-- `lowerClosure` is order-preserving and order-reflecting on `ModulePreradical.{v, u} Λ`. -/
theorem lowerClosure_le_iff (R₁ R₂ : ModulePreradical.{v, u} Λ) :
    lowerClosure R₁ ≤ lowerClosure R₂ ↔ R₁ ≤ R₂ := by
  rw [ModuleClosureOperator.le_iff, ModulePreradical.le_def]
  exact ⟨fun h M ↦ by simpa [lowerClosure_apply] using h M ⊥,
    fun h M N ↦ sup_le_sup_left (h M) N⟩

/-- `lowerClosure` is injective on `ModulePreradical.{v, u} Λ`. -/
theorem lowerClosure_injective : Function.Injective (lowerClosure.{v, u} (Λ := Λ)) :=
  fun R₁ R₂ h ↦
    le_antisymm ((lowerClosure_le_iff R₁ R₂).mp h.le) ((lowerClosure_le_iff R₂ R₁).mp h.symm.le)

end LowerClosure

section LowerFactorization

variable {Λ : Type u} [Ring Λ]

/-- The lower orthogonal factorization system `(E₁, M₁) = G(c_R)` associated to an idempotent
preradical `R` on `ModuleCat.{v} Λ` via `closureOrderIsoOrthFactorization`. -/
@[expose]
def lowerOrthFactorization (R : ModulePreradical.{v, u} Λ) (hR : R.IsIdempotent) :
    OrthFactorization (ModuleCat.{v} Λ) :=
  (OrderDual.ofDual (closureOrderIsoOrthFactorization
    ⟨lowerClosure R, lowerClosure_isIdempotent R, lowerClosure_isWeaklyHereditary hR⟩)).1

/-- Definitional unfolding of `lowerOrthFactorization`. -/
lemma lowerOrthFactorization_def (R : ModulePreradical.{v, u} Λ) (hR : R.IsIdempotent) :
    lowerOrthFactorization R hR =
      (OrderDual.ofDual (closureOrderIsoOrthFactorization
        ⟨lowerClosure R, lowerClosure_isIdempotent R,
          lowerClosure_isWeaklyHereditary hR⟩)).1 := rfl

/-- Every right-class morphism of `lowerOrthFactorization R hR` is a monomorphism. -/
theorem lowerOrthFactorization_right_le_monomorphisms (R : ModulePreradical.{v, u} Λ)
    (hR : R.IsIdempotent) :
    (lowerOrthFactorization R hR).right ≤ monomorphisms (ModuleCat.{v} Λ) := by
  rw [lowerOrthFactorization_def, closureOrderIsoOrthFactorization_apply, OrderDual.ofDual_toDual]
  exact (lowerClosure R).toOrthFactorization_right_le_monomorphisms
    (lowerClosure_isIdempotent R) (lowerClosure_isWeaklyHereditary hR)

/-- Characterization of the left class of `lowerOrthFactorization R hR`: `e : M ⟶ M'` belongs to
`left` if and only if `LinearMap.range e.hom ⊔ R M' = ⊤`. -/
theorem mem_lowerOrthFactorization_left_iff (R : ModulePreradical.{v, u} Λ)
    (hR : R.IsIdempotent) {M M' : ModuleCat.{v} Λ} (e : M ⟶ M') :
    (lowerOrthFactorization R hR).left e ↔ LinearMap.range e.hom ⊔ R M' = ⊤ := by
  rw [lowerOrthFactorization_def, closureOrderIsoOrthFactorization_apply, OrderDual.ofDual_toDual,
    ModuleClosureOperator.toOrthFactorization_left, ModuleClosureOperator.denseMorphisms_iff,
    ModuleClosureOperator.isDense_iff, lowerClosure_apply]

/-- Characterization of the right class of `lowerOrthFactorization R hR`: `m : M ⟶ M'` belongs
to `right` if and only if `Mono m` and `R M' ≤ LinearMap.range m.hom`. -/
theorem mem_lowerOrthFactorization_right_iff (R : ModulePreradical.{v, u} Λ)
    (hR : R.IsIdempotent) {M M' : ModuleCat.{v} Λ} (m : M ⟶ M') :
    (lowerOrthFactorization R hR).right m ↔ Mono m ∧ R M' ≤ LinearMap.range m.hom := by
  rw [lowerOrthFactorization_def, closureOrderIsoOrthFactorization_apply, OrderDual.ofDual_toDual,
    ModuleClosureOperator.toOrthFactorization_right, ModuleClosureOperator.closedMonomorphisms_iff,
    ModuleClosureOperator.isClosedHom_iff, lowerClosure_apply, sup_eq_left]

/-- A submodule `N ≤ M` is an `M₁`-submodule for `lowerOrthFactorization R hR` iff `R M ≤ N`. -/
@[simp, grind =]
theorem isMSubmodule_lowerOrthFactorization_iff (R : ModulePreradical.{v, u} Λ)
    (hR : R.IsIdempotent) (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    IsMSubmodule (lowerOrthFactorization R hR).right M N ↔ R M ≤ N := by
  rw [isMSubmodule_iff, mem_lowerOrthFactorization_right_iff, ModuleCat.hom_ofHom,
    Submodule.range_subtype]
  exact and_iff_right (ModuleCat.mono_as_hom'_subtype N)

/-- For an idempotent preradical `R` and any morphism `f : M ⟶ M'`, applying `R` to
`LinearMap.range f.hom ⊔ R M'` and mapping into `M'` recovers `R M'`. -/
theorem map_subtype_range_sup_preradical_eq {R : ModulePreradical.{v, u} Λ}
    (hR : R.IsIdempotent) {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    (R (ModuleCat.of Λ ↥(LinearMap.range f.hom ⊔ R M'))).map
        (LinearMap.range f.hom ⊔ R M').subtype = R M' :=
  map_subtype_preradical_eq_of_le hR le_sup_right

/-- Explicit `((lowerOrthFactorization R hR).left, (lowerOrthFactorization R hR).right)`-
factorization of `f : M ⟶ M'` through `ModuleCat.of Λ ↥(LinearMap.range f.hom ⊔ R M')`. -/
@[expose]
def lowerFactorizationData (R : ModulePreradical.{v, u} Λ) (hR : R.IsIdempotent)
    {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    MapFactorizationData (lowerOrthFactorization R hR).left
      (lowerOrthFactorization R hR).right f where
  Z := ModuleCat.of Λ ↥(LinearMap.range f.hom ⊔ R M')
  i := ModuleCat.ofHom (f.hom.codRestrict (LinearMap.range f.hom ⊔ R M') fun x ↦
    Submodule.mem_sup_left (LinearMap.mem_range_self f.hom x))
  p := ModuleCat.ofHom (LinearMap.range f.hom ⊔ R M').subtype
  fac := by ext x; rfl
  hi := by
    rw [mem_lowerOrthFactorization_left_iff]
    apply Submodule.map_injective_of_injective (LinearMap.range f.hom ⊔ R M').injective_subtype
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype,
      map_subtype_range_sup_preradical_eq hR f, ← LinearMap.range_comp]
    have hcomp : (LinearMap.range f.hom ⊔ R M').subtype.comp
        (f.hom.codRestrict (LinearMap.range f.hom ⊔ R M') fun x ↦
          Submodule.mem_sup_left (LinearMap.mem_range_self f.hom x)) = f.hom := by ext x; rfl
    rw [ModuleCat.hom_ofHom, hcomp]
  hp := by
    rw [mem_lowerOrthFactorization_right_iff, ModuleCat.hom_ofHom, Submodule.range_subtype]
    exact ⟨ModuleCat.mono_as_hom'_subtype _, le_sup_right⟩

/-- Intermediate object of `lowerFactorizationData R hR f`. -/
@[simp, grind =]
theorem lowerFactorizationData_Z (R : ModulePreradical.{v, u} Λ) (hR : R.IsIdempotent)
    {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    (lowerFactorizationData R hR f).Z = ModuleCat.of Λ ↥(LinearMap.range f.hom ⊔ R M') := rfl

/-- Left factor of `lowerFactorizationData R hR f`. -/
@[simp, grind =]
theorem lowerFactorizationData_i (R : ModulePreradical.{v, u} Λ) (hR : R.IsIdempotent)
    {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    (lowerFactorizationData R hR f).i = ModuleCat.ofHom
      (f.hom.codRestrict (LinearMap.range f.hom ⊔ R M') fun x ↦
        Submodule.mem_sup_left (LinearMap.mem_range_self f.hom x)) := rfl

/-- Right factor of `lowerFactorizationData R hR f`. -/
@[simp, grind =]
theorem lowerFactorizationData_p (R : ModulePreradical.{v, u} Λ) (hR : R.IsIdempotent)
    {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    (lowerFactorizationData R hR f).p = ModuleCat.ofHom (LinearMap.range f.hom ⊔ R M').subtype :=
  rfl

/-- The smallest `M₁`-submodule of `M` for `lowerOrthFactorization R hR` is `R M`. -/
@[simp, grind =]
theorem smallestMSubmodule_lowerOrthFactorization (R : ModulePreradical.{v, u} Λ)
    (hR : R.IsIdempotent) (M : ModuleCat.{v} Λ) :
    smallestMSubmodule (lowerOrthFactorization R hR).right M = R M :=
  le_antisymm
    (smallestMSubmodule_le ((isMSubmodule_lowerOrthFactorization_iff R hR M (R M)).mpr le_rfl))
    (le_smallestMSubmodule_iff.mpr fun N hN ↦
      (isMSubmodule_lowerOrthFactorization_iff R hR M N).mp hN)

/-- `lowerOrthFactorization` reverses order on idempotent preradicals. -/
theorem lowerOrthFactorization_le_iff {R₁ R₂ : ModulePreradical.{v, u} Λ}
    (hR₁ : R₁.IsIdempotent) (hR₂ : R₂.IsIdempotent) :
    lowerOrthFactorization R₂ hR₂ ≤ lowerOrthFactorization R₁ hR₁ ↔ R₁ ≤ R₂ := by
  rw [OrthFactorization.le_def, ModulePreradical.le_def]
  refine ⟨fun h M ↦ ?_, fun h M M' m hm ↦ ?_⟩
  · have hm₁ := h _ ((isMSubmodule_lowerOrthFactorization_iff R₂ hR₂ M (R₂ M)).mpr le_rfl)
    rw [mem_lowerOrthFactorization_right_iff, ModuleCat.hom_ofHom, Submodule.range_subtype] at hm₁
    exact hm₁.2
  · rw [mem_lowerOrthFactorization_right_iff] at hm ⊢
    exact ⟨hm.1, (h M').trans hm.2⟩

end LowerFactorization

section ConditionsIIIIII

variable {Λ : Type u} [Ring Λ]

/-- Condition (i) on a morphism property `M_prop` in `ModuleCat.{v} Λ`: every morphism in
`M_prop` is a monomorphism. -/
@[expose]
def CondI (M_prop : MorphismProperty (ModuleCat.{v} Λ)) : Prop :=
  M_prop ≤ monomorphisms (ModuleCat.{v} Λ)

/-- Definitional unfolding of `CondI`. -/
lemma condI_def (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondI M_prop = (M_prop ≤ monomorphisms (ModuleCat.{v} Λ)) := rfl

/-- Characterization of `CondI`. -/
@[grind =]
theorem condI_iff (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondI M_prop ↔ M_prop ≤ monomorphisms (ModuleCat.{v} Λ) := Iff.rfl

/-- Elementwise characterization of `CondI`. -/
theorem condI_iff_forall_mono (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondI M_prop ↔ ∀ ⦃A B : ModuleCat.{v} Λ⦄ (m : A ⟶ B), M_prop m → Mono m := by
  rw [condI_iff]
  exact ⟨fun h _ _ m hm ↦ (monomorphisms.iff m).mp (h m hm),
    fun h _ _ m hm ↦ (monomorphisms.iff m).mpr (h m hm)⟩

/-- Every morphism in `M_prop` is a monomorphism under `CondI M_prop`. -/
theorem CondI.mono {M_prop : MorphismProperty (ModuleCat.{v} Λ)} (hI : CondI M_prop)
    {A B : ModuleCat.{v} Λ} {m : A ⟶ B} (hm : M_prop m) : Mono m :=
  (condI_iff_forall_mono M_prop).mp hI m hm

/-- Condition (ii) on a morphism property `M_prop` in `ModuleCat.{v} Λ`: whenever `f ≫ m' = m`
with `m ∈ M_prop` and `Mono m'`, one has `m' ∈ M_prop`. -/
@[expose]
def CondII (M_prop : MorphismProperty (ModuleCat.{v} Λ)) : Prop :=
  ∀ {A B C : ModuleCat.{v} Λ} (m : A ⟶ C) (m' : B ⟶ C) (f : A ⟶ B),
    M_prop m → Mono m' → f ≫ m' = m → M_prop m'

/-- Definitional unfolding of `CondII`. -/
lemma condII_def (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondII M_prop = ∀ {A B C : ModuleCat.{v} Λ} (m : A ⟶ C) (m' : B ⟶ C) (f : A ⟶ B),
      M_prop m → Mono m' → f ≫ m' = m → M_prop m' := rfl

/-- Characterization of `CondII`. -/
@[grind =]
theorem condII_iff (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondII M_prop ↔ ∀ {A B C : ModuleCat.{v} Λ} (m : A ⟶ C) (m' : B ⟶ C) (f : A ⟶ B),
      M_prop m → Mono m' → f ≫ m' = m → M_prop m' := Iff.rfl

/-- Condition (ii') on a morphism property `M_prop` in `ModuleCat.{v} Λ`: a submodule of `M` is
an `M_prop`-submodule if and only if it contains `smallestMSubmodule M_prop M`. -/
@[expose]
def CondII' (M_prop : MorphismProperty (ModuleCat.{v} Λ)) : Prop :=
  ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M),
    IsMSubmodule M_prop M N ↔ smallestMSubmodule M_prop M ≤ N

/-- Definitional unfolding of `CondII'`. -/
lemma condII'_def (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondII' M_prop = ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M),
      IsMSubmodule M_prop M N ↔ smallestMSubmodule M_prop M ≤ N := rfl

/-- Characterization of `CondII'`. -/
@[grind =]
theorem condII'_iff (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondII' M_prop ↔ ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M),
      IsMSubmodule M_prop M N ↔ smallestMSubmodule M_prop M ≤ N := Iff.rfl

/-- Condition (iii) on a morphism property `M_prop` in `ModuleCat.{v} Λ`: for every module `M`,
the zero embedding `0 ↪ M ⧸ smallestMSubmodule M_prop M` lies in `M_prop`. -/
@[expose]
def CondIII (M_prop : MorphismProperty (ModuleCat.{v} Λ)) : Prop :=
  ∀ M : ModuleCat.{v} Λ,
    M_prop (ModuleCat.ofHom (⊥ : Submodule Λ (M ⧸ smallestMSubmodule M_prop M)).subtype)

/-- Definitional unfolding of `CondIII`. -/
lemma condIII_def (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondIII M_prop = ∀ M : ModuleCat.{v} Λ,
      M_prop (ModuleCat.ofHom (⊥ : Submodule Λ (M ⧸ smallestMSubmodule M_prop M)).subtype) := rfl

/-- Characterization of `CondIII`. -/
@[grind =]
theorem condIII_iff (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondIII M_prop ↔ ∀ M : ModuleCat.{v} Λ,
      M_prop (ModuleCat.ofHom (⊥ : Submodule Λ (M ⧸ smallestMSubmodule M_prop M)).subtype) :=
  Iff.rfl

/-- Condition (iii) expressed via `IsMSubmodule` for the bottom submodule of
`M ⧸ smallestMSubmodule M_prop M`. -/
theorem condIII_iff_isMSubmodule_bot (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondIII M_prop ↔ ∀ M : ModuleCat.{v} Λ,
      IsMSubmodule M_prop (ModuleCat.of Λ (M ⧸ smallestMSubmodule M_prop M)) ⊥ := by
  rw [condIII_iff]
  exact forall_congr' fun M ↦
    (isMSubmodule_iff M_prop (ModuleCat.of Λ (M ⧸ smallestMSubmodule M_prop M)) ⊥).symm

/-- When `M_prop` respects isomorphisms, condition (iii) holds if and only if for every module
`M`, the zero morphism from an arbitrary zero object `Z₀` to `M ⧸ smallestMSubmodule M_prop M`
lies in `M_prop`. -/
theorem condIII_iff_isZero {M_prop : MorphismProperty (ModuleCat.{v} Λ)} [M_prop.RespectsIso]
    {Z₀ : ModuleCat.{v} Λ} (hZ₀ : IsZero Z₀) :
    CondIII M_prop ↔ ∀ M : ModuleCat.{v} Λ,
      M_prop (0 : Z₀ ⟶ ModuleCat.of Λ (M ⧸ smallestMSubmodule M_prop M)) := by
  rw [condIII_iff]
  refine forall_congr' fun M ↦ ?_
  let Q : ModuleCat.{v} Λ := ModuleCat.of Λ (M ⧸ smallestMSubmodule M_prop M)
  let B : ModuleCat.{v} Λ := ModuleCat.of Λ (⊥ : Submodule Λ Q)
  have hB : IsZero B := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  let e : Z₀ ≅ B := hZ₀.iso hB
  rw [← hZ₀.eq_of_src (e.hom ≫ ModuleCat.ofHom (⊥ : Submodule Λ Q).subtype) 0]
  exact (M_prop.cancel_left_of_respectsIso e.hom _).symm

/-- Universal-zero-domain form of `condIII_iff_isZero`. -/
theorem condIII_iff_forall_isZero {M_prop : MorphismProperty (ModuleCat.{v} Λ)}
    [M_prop.RespectsIso] :
    CondIII M_prop ↔ ∀ (Z₀ M : ModuleCat.{v} Λ), IsZero Z₀ →
      M_prop (0 : Z₀ ⟶ ModuleCat.of Λ (M ⧸ smallestMSubmodule M_prop M)) := by
  refine ⟨fun h Z₀ M hZ₀ ↦ (condIII_iff_isZero hZ₀).mp h M, fun h ↦ ?_⟩
  let Z₀ : ModuleCat.{v} Λ := ModuleCat.of Λ (ULift.{v} PUnit)
  have hZ₀ : IsZero Z₀ := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  exact (condIII_iff_isZero hZ₀).mpr fun M ↦ h Z₀ M hZ₀

/-- In any orthogonal factorization system `(E, M_prop)` on `ModuleCat.{v} Λ`, conditions (i) and
(ii) hold together if and only if conditions (i) and (ii') hold together. -/
theorem condI_and_condII_iff_condI_and_condII'
    (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M_prop] :
    (CondI M_prop ∧ CondII M_prop) ↔ (CondI M_prop ∧ CondII' M_prop) := by
  have := IsOrthogonalFactorization.respectsIso_right E M_prop
  refine ⟨fun ⟨hI, hII⟩ ↦ ⟨hI, fun M N ↦ ⟨smallestMSubmodule_le, fun hSN ↦ ?_⟩⟩,
    fun ⟨hI, hII'⟩ ↦ ⟨hI, fun m m' f hm hm' hfac ↦ ?_⟩⟩
  · have hm : M_prop (ModuleCat.ofHom (smallestMSubmodule M_prop M).subtype) :=
      (isMSubmodule_iff _ _ _).mp (isMSubmodule_smallestMSubmodule E M_prop M)
    have hfac : ModuleCat.ofHom (Submodule.inclusion hSN) ≫ ModuleCat.ofHom N.subtype =
        ModuleCat.ofHom (smallestMSubmodule M_prop M).subtype := by ext x; rfl
    exact (isMSubmodule_iff _ _ _).mpr (hII _ _ _ hm (ModuleCat.mono_as_hom'_subtype N) hfac)
  · have : Mono m := hI.mono hm
    have hle : smallestMSubmodule M_prop _ ≤ LinearMap.range m'.hom := by
      refine (smallestMSubmodule_le ((isMSubmodule_range_iff m).mp hm)).trans ?_
      rw [← hfac, ModuleCat.hom_comp]
      exact LinearMap.range_comp_le_range f.hom m'.hom
    exact (isMSubmodule_range_iff m').mpr (((condII'_iff M_prop).mp hII' _ _).mpr hle)

end ConditionsIIIIII

section Theorem31AndRemark32

variable {Λ : Type u} [Ring Λ]

/-- For every idempotent preradical `R`, the right class of `lowerOrthFactorization R hR`
satisfies condition (i). -/
theorem lowerOrthFactorization_condI (R : ModulePreradical.{v, u} Λ) (hR : R.IsIdempotent) :
    CondI (lowerOrthFactorization R hR).right :=
  lowerOrthFactorization_right_le_monomorphisms R hR

/-- For every idempotent preradical `R`, the right class of `lowerOrthFactorization R hR`
satisfies condition (ii). -/
theorem lowerOrthFactorization_condII (R : ModulePreradical.{v, u} Λ) (hR : R.IsIdempotent) :
    CondII (lowerOrthFactorization R hR).right := by
  intro A B C m m' f hm hm' hfac
  rw [mem_lowerOrthFactorization_right_iff] at hm ⊢
  refine ⟨hm', hm.2.trans ?_⟩
  rw [← hfac, ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range f.hom m'.hom

/-- An idempotent preradical `R` is a radical if and only if the right class of
`lowerOrthFactorization R hR` satisfies condition (iii). -/
theorem lowerOrthFactorization_condIII_iff (R : ModulePreradical.{v, u} Λ)
    (hR : R.IsIdempotent) :
    CondIII (lowerOrthFactorization R hR).right ↔ R.IsRadical := by
  rw [condIII_iff, ModulePreradical.isRadical_iff]
  refine forall_congr' fun M ↦ ?_
  rw [smallestMSubmodule_lowerOrthFactorization, mem_lowerOrthFactorization_right_iff,
    ModuleCat.hom_ofHom, Submodule.range_subtype, le_bot_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
    ⟨(ModuleCat.mono_iff_injective _).mpr Subtype.coe_injective, h⟩⟩

/-- For every idempotent radical `R`, the right class of `lowerOrthFactorization R hR`
satisfies condition (iii). -/
theorem lowerOrthFactorization_condIII {R : ModulePreradical.{v, u} Λ}
    (hR_idem : R.IsIdempotent) (hR_rad : R.IsRadical) :
    CondIII (lowerOrthFactorization R hR_idem).right :=
  (lowerOrthFactorization_condIII_iff R hR_idem).mpr hR_rad

/-- The preradical on `ModuleCat.{v} Λ` induced by an orthogonal factorization system `(E, M_prop)`
via `M ↦ smallestMSubmodule M_prop M`. -/
@[expose]
def preradicalOfOrthFactorization (E M_prop : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M_prop] : ModulePreradical.{v, u} Λ where
  obj M := smallestMSubmodule M_prop M
  map_le {M M'} f := by
    rw [Submodule.map_le_iff_le_comap]
    exact smallestMSubmodule_le
      (isMSubmodule_comap E f (isMSubmodule_smallestMSubmodule E M_prop M'))

/-- Definitional unfolding of `preradicalOfOrthFactorization`. -/
lemma preradicalOfOrthFactorization_def (E M_prop : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M_prop] (M : ModuleCat.{v} Λ) :
    (preradicalOfOrthFactorization E M_prop).obj M = smallestMSubmodule M_prop M := rfl

/-- Evaluation of `preradicalOfOrthFactorization` at a module `M`. -/
@[simp, grind =]
theorem preradicalOfOrthFactorization_apply (E M_prop : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M_prop] (M : ModuleCat.{v} Λ) :
    preradicalOfOrthFactorization E M_prop M = smallestMSubmodule M_prop M := rfl

/-- For every orthogonal factorization system `(E, M_prop)` on `ModuleCat.{v} Λ`, the preradical
`preradicalOfOrthFactorization E M_prop` is idempotent. -/
theorem isIdempotent_preradicalOfOrthFactorization
    (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M_prop] :
    (preradicalOfOrthFactorization E M_prop).IsIdempotent := by
  have := IsOrthogonalFactorization.respectsIso_right E M_prop
  have := IsOrthogonalFactorization.isMultiplicative_right E M_prop
  rw [ModulePreradical.isIdempotent_iff]
  intro M
  let S := smallestMSubmodule M_prop M
  let T := smallestMSubmodule M_prop (ModuleCat.of Λ S)
  refine le_antisymm (Submodule.map_subtype_le S T) ?_
  have hS : M_prop (ModuleCat.ofHom S.subtype) :=
    (isMSubmodule_iff _ _ _).mp (isMSubmodule_smallestMSubmodule E M_prop M)
  have hT : M_prop (ModuleCat.ofHom T.subtype) :=
    (isMSubmodule_iff _ _ _).mp (isMSubmodule_smallestMSubmodule E M_prop (ModuleCat.of Λ S))
  let m : ModuleCat.of Λ T ⟶ M := ModuleCat.ofHom T.subtype ≫ ModuleCat.ofHom S.subtype
  have hm : M_prop m := M_prop.comp_mem _ _ hT hS
  have : Mono m := (ModuleCat.mono_iff_injective m).mpr
    (S.injective_subtype.comp T.injective_subtype)
  have hrange : LinearMap.range m.hom = T.map S.subtype := by
    rw [ModuleCat.hom_comp, LinearMap.range_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
      Submodule.range_subtype]
  exact smallestMSubmodule_le (hrange ▸ (isMSubmodule_range_iff m).mp hm)

/-- `preradicalOfOrthFactorization E M_prop` is a radical if and only if `CondIII M_prop` holds.
-/
theorem isRadical_preradicalOfOrthFactorization_iff
    (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M_prop] :
    (preradicalOfOrthFactorization E M_prop).IsRadical ↔ CondIII M_prop := by
  rw [ModulePreradical.isRadical_iff, condIII_iff_isMSubmodule_bot]
  refine forall_congr' fun M ↦ ?_
  rw [preradicalOfOrthFactorization_apply, preradicalOfOrthFactorization_apply]
  exact ⟨fun h ↦ h ▸ isMSubmodule_smallestMSubmodule E M_prop _,
    fun h ↦ le_bot_iff.mp (smallestMSubmodule_le h)⟩

/-- If `CondIII M_prop` holds, then `preradicalOfOrthFactorization E M_prop` is a radical. -/
theorem isRadical_preradicalOfOrthFactorization
    (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M_prop]
    (hIII : CondIII M_prop) :
    (preradicalOfOrthFactorization E M_prop).IsRadical :=
  (isRadical_preradicalOfOrthFactorization_iff E M_prop).mpr hIII

/-- Round-trip equality: extracting the preradical of `lowerOrthFactorization R hR` recovers `R`.
-/
theorem preradicalOfOrthFactorization_lowerOrthFactorization (R : ModulePreradical.{v, u} Λ)
    (hR : R.IsIdempotent) :
    preradicalOfOrthFactorization (lowerOrthFactorization R hR).left
      (lowerOrthFactorization R hR).right = R :=
  ModulePreradical.ext fun M ↦ smallestMSubmodule_lowerOrthFactorization R hR M

/-- Round-trip equality: taking the lower orthogonal factorization system of
`preradicalOfOrthFactorization E M_prop` recovers `⟨E, M_prop⟩` whenever `(i)` and `(ii)` hold.
-/
theorem lowerOrthFactorization_preradicalOfOrthFactorization
    (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M_prop]
    (hI : CondI M_prop) (hII : CondII M_prop) :
    lowerOrthFactorization (preradicalOfOrthFactorization E M_prop)
      (isIdempotent_preradicalOfOrthFactorization E M_prop) = ⟨E, M_prop, inferInstance⟩ := by
  have := IsOrthogonalFactorization.respectsIso_right E M_prop
  have hII' : CondII' M_prop :=
    ((condI_and_condII_iff_condI_and_condII' E M_prop).mp ⟨hI, hII⟩).2
  refine OrthFactorization.ext_right ?_
  ext A B m
  rw [mem_lowerOrthFactorization_right_iff, preradicalOfOrthFactorization_apply]
  refine ⟨fun ⟨_, hS⟩ ↦ ?_, fun hm ↦ ?_⟩
  · exact (isMSubmodule_range_iff m).mpr (((condII'_iff M_prop).mp hII' B _).mpr hS)
  · have : Mono m := hI.mono hm
    exact ⟨this, smallestMSubmodule_le ((isMSubmodule_range_iff m).mp hm)⟩

/-- Order-reversing bijection between idempotent preradicals on `ModuleCat.{v} Λ` and orthogonal
factorization systems satisfying conditions (i) and (ii). -/
@[expose]
def idempotentPreradicalOrderIsoOrthFactorization :
    { R : ModulePreradical.{v, u} Λ // R.IsIdempotent } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) // CondI fs.right ∧ CondII fs.right })ᵒᵈ where
  toFun R := OrderDual.toDual ⟨lowerOrthFactorization R.1 R.2,
    lowerOrthFactorization_condI R.1 R.2, lowerOrthFactorization_condII R.1 R.2⟩
  invFun s := ⟨preradicalOfOrthFactorization (OrderDual.ofDual s).1.left
      (OrderDual.ofDual s).1.right, isIdempotent_preradicalOfOrthFactorization _ _⟩
  left_inv R := Subtype.ext (preradicalOfOrthFactorization_lowerOrthFactorization R.1 R.2)
  right_inv s := OrderDual.ofDual.injective <| Subtype.ext <|
    lowerOrthFactorization_preradicalOfOrthFactorization
      (OrderDual.ofDual s).1.left (OrderDual.ofDual s).1.right
      (OrderDual.ofDual s).2.1 (OrderDual.ofDual s).2.2
  map_rel_iff' {R₁ R₂} := by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
    exact lowerOrthFactorization_le_iff R₁.2 R₂.2

/-- Forward evaluation of `idempotentPreradicalOrderIsoOrthFactorization`. -/
@[simp, grind =]
theorem idempotentPreradicalOrderIsoOrthFactorization_apply
    (R : { R : ModulePreradical.{v, u} Λ // R.IsIdempotent }) :
    idempotentPreradicalOrderIsoOrthFactorization (Λ := Λ) R = OrderDual.toDual
      ⟨lowerOrthFactorization R.1 R.2,
        lowerOrthFactorization_condI R.1 R.2,
        lowerOrthFactorization_condII R.1 R.2⟩ := rfl

/-- Inverse evaluation of `idempotentPreradicalOrderIsoOrthFactorization`. -/
@[simp, grind =]
theorem idempotentPreradicalOrderIsoOrthFactorization_symm_apply
    (s : ({ fs : OrthFactorization (ModuleCat.{v} Λ) // CondI fs.right ∧ CondII fs.right })ᵒᵈ) :
    (idempotentPreradicalOrderIsoOrthFactorization (Λ := Λ)).symm s =
      ⟨preradicalOfOrthFactorization (OrderDual.ofDual s).1.left (OrderDual.ofDual s).1.right,
        isIdempotent_preradicalOfOrthFactorization _ _⟩ := rfl

/-- Order-reversing bijection between idempotent radicals on `ModuleCat.{v} Λ` and orthogonal
factorization systems satisfying conditions (i), (ii), and (iii). -/
@[expose]
def idempotentRadicalOrderIsoOrthFactorization :
    { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsRadical } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
        CondI fs.right ∧ CondII fs.right ∧ CondIII fs.right })ᵒᵈ where
  toFun R := OrderDual.toDual ⟨lowerOrthFactorization R.1 R.2.1,
    lowerOrthFactorization_condI R.1 R.2.1, lowerOrthFactorization_condII R.1 R.2.1,
    lowerOrthFactorization_condIII R.2.1 R.2.2⟩
  invFun s := ⟨preradicalOfOrthFactorization (OrderDual.ofDual s).1.left
      (OrderDual.ofDual s).1.right, isIdempotent_preradicalOfOrthFactorization _ _,
    isRadical_preradicalOfOrthFactorization _ _ (OrderDual.ofDual s).2.2.2⟩
  left_inv R := Subtype.ext (preradicalOfOrthFactorization_lowerOrthFactorization R.1 R.2.1)
  right_inv s := OrderDual.ofDual.injective <| Subtype.ext <|
    lowerOrthFactorization_preradicalOfOrthFactorization
      (OrderDual.ofDual s).1.left (OrderDual.ofDual s).1.right
      (OrderDual.ofDual s).2.1 (OrderDual.ofDual s).2.2.1
  map_rel_iff' {R₁ R₂} := by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
    exact lowerOrthFactorization_le_iff R₁.2.1 R₂.2.1

/-- Forward evaluation of `idempotentRadicalOrderIsoOrthFactorization`. -/
@[simp, grind =]
theorem idempotentRadicalOrderIsoOrthFactorization_apply
    (R : { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsRadical }) :
    idempotentRadicalOrderIsoOrthFactorization (Λ := Λ) R = OrderDual.toDual
      ⟨lowerOrthFactorization R.1 R.2.1,
        lowerOrthFactorization_condI R.1 R.2.1,
        lowerOrthFactorization_condII R.1 R.2.1,
        lowerOrthFactorization_condIII R.2.1 R.2.2⟩ := rfl

/-- Inverse evaluation of `idempotentRadicalOrderIsoOrthFactorization`. -/
@[simp, grind =]
theorem idempotentRadicalOrderIsoOrthFactorization_symm_apply
    (s : ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
      CondI fs.right ∧ CondII fs.right ∧ CondIII fs.right })ᵒᵈ) :
    (idempotentRadicalOrderIsoOrthFactorization (Λ := Λ)).symm s =
      ⟨preradicalOfOrthFactorization (OrderDual.ofDual s).1.left (OrderDual.ofDual s).1.right,
        isIdempotent_preradicalOfOrthFactorization _ _,
        isRadical_preradicalOfOrthFactorization _ _ (OrderDual.ofDual s).2.2.2⟩ := rfl

private lemma ofPreradical_torsionPreradical_apply {A : Type u} [CommRing A] (r : A)
    (M : ModuleCat.{v} A) :
    ModulePreradical.ofPreradical (ModuleCat.torsionPreradical.{v, u} A r) M =
      ModuleCat.torsionSubmodule A r M := by
  rw [ModulePreradical.ofPreradical_apply, Abelian.Preradical.subobject_def]
  have hmk : Subobject.mk ((ModuleCat.torsionPreradical.{v, u} A r).ι.app M) =
      Subobject.mk (ModuleCat.ofHom (ModuleCat.torsionSubmodule A r M).subtype) :=
    Subobject.mk_eq_mk_of_comm _ _ (Iso.refl _) (by simp)
  rw [hmk, ModulePreradical.subobjectModule_mk_subtype]

private lemma isIdempotent_ofPreradical_torsionPreradical {A : Type u} [CommRing A] (r : A) :
    (ModulePreradical.ofPreradical (ModuleCat.torsionPreradical.{v, u} A r)).IsIdempotent := by
  rw [ModulePreradical.isIdempotent_iff_top]
  intro M
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  have hx' : x ∈ ModuleCat.torsionSubmodule A r M := by
    rwa [← ofPreradical_torsionPreradical_apply r M]
  rw [ofPreradical_torsionPreradical_apply (M := ModuleCat.of A
    ↥((ModulePreradical.ofPreradical (ModuleCat.torsionPreradical.{v, u} A r)) M)),
    ModuleCat.mem_torsionSubmodule_iff]
  exact Subtype.ext ((ModuleCat.mem_torsionSubmodule_iff x).mp hx')

/-- Over `ZMod 4`, the lower orthogonal factorization system induced by
`ModuleCat.torsionPreradical (ZMod 4) 2` satisfies conditions (i) and (ii) while failing condition
(iii), showing that condition (iii) does not follow from (i) and (ii). -/
theorem exists_condI_condII_not_condIII :
    ∃ fs : OrthFactorization (ModuleCat.{v} (ZMod 4)),
      CondI fs.right ∧ CondII fs.right ∧ ¬ CondIII fs.right := by
  let R : ModulePreradical.{v, 0} (ZMod 4) :=
    ModulePreradical.ofPreradical (ModuleCat.torsionPreradical.{v, 0} (ZMod 4) 2)
  have hR : R.IsIdempotent := isIdempotent_ofPreradical_torsionPreradical 2
  refine ⟨lowerOrthFactorization R hR, lowerOrthFactorization_condI R hR,
    lowerOrthFactorization_condII R hR, ?_⟩
  rw [lowerOrthFactorization_condIII_iff]
  intro hRad
  let M : ModuleCat.{v} (ZMod 4) := ModuleCat.of (ZMod 4) (ULift.{v} (ZMod 4))
  let q : ModuleCat.of (ZMod 4) (M ⧸ R M) := (R M).mkQ (ULift.up (1 : ZMod 4))
  have h2q : (2 : ZMod 4) • q = 0 := by
    change (2 : ZMod 4) • (R M).mkQ (ULift.up (1 : ZMod 4)) = 0
    rw [← map_smul (R M).mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change ULift.up (2 : ZMod 4) ∈
      ModulePreradical.ofPreradical (ModuleCat.torsionPreradical (ZMod 4) 2) M
    rw [ofPreradical_torsionPreradical_apply, ModuleCat.mem_torsionSubmodule_iff]
    exact ULift.ext (by decide)
  have hq_mem : q ∈ R (ModuleCat.of (ZMod 4) (M ⧸ R M)) := by
    change q ∈ ModulePreradical.ofPreradical (ModuleCat.torsionPreradical.{v, 0} (ZMod 4) 2)
      (ModuleCat.of (ZMod 4) (M ⧸ R M))
    rw [ofPreradical_torsionPreradical_apply (M := ModuleCat.of (ZMod 4) (M ⧸ R M)),
      ModuleCat.mem_torsionSubmodule_iff]
    exact h2q
  have hbot : R (ModuleCat.of (ZMod 4) (M ⧸ R M)) = ⊥ :=
    (ModulePreradical.isRadical_iff R).mp hRad M
  have hq_bot : q ∈ (⊥ : Submodule (ZMod 4) (M ⧸ R M)) := hbot ▸ hq_mem
  have h1_mem : ULift.up (1 : ZMod 4) ∈ R M :=
    (Submodule.Quotient.mk_eq_zero (R M)).mp ((Submodule.mem_bot (R := ZMod 4)).mp hq_bot)
  change ULift.up (1 : ZMod 4) ∈
    ModulePreradical.ofPreradical (ModuleCat.torsionPreradical (ZMod 4) 2) M at h1_mem
  rw [ofPreradical_torsionPreradical_apply, ModuleCat.mem_torsionSubmodule_iff] at h1_mem
  exact absurd (congrArg ULift.down h1_mem) (by decide)

end Theorem31AndRemark32

section ConditionsIVVProposition33Theorem34

variable {Λ : Type u} [Ring Λ]

/-- Condition (iv) on a morphism property `M_prop` in `ModuleCat.{v} Λ`: for every monomorphism
`f : M ⟶ M'`, the inverse image of `smallestMSubmodule M_prop M'` under `f` equals
`smallestMSubmodule M_prop M`. -/
@[expose]
def CondIV (M_prop : MorphismProperty (ModuleCat.{v} Λ)) : Prop :=
  ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'),
    Mono f → (smallestMSubmodule M_prop M').comap f.hom = smallestMSubmodule M_prop M

/-- Definitional unfolding of `CondIV`. -/
lemma condIV_def (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondIV M_prop = ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'),
      Mono f → (smallestMSubmodule M_prop M').comap f.hom = smallestMSubmodule M_prop M := rfl

/-- Characterization of `CondIV`. -/
@[grind =]
theorem condIV_iff (M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondIV M_prop ↔ ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'),
      Mono f → (smallestMSubmodule M_prop M').comap f.hom = smallestMSubmodule M_prop M := Iff.rfl

/-- Condition (v) on `(E, M_prop)` in `ModuleCat.{v} Λ`: for every monomorphism `f : M ⟶ M'`
and `(E, M_prop)`-factorizations `d` of `0 ⟶ M` and `d'` of `0 ⟶ M'`, the unique comparison
square between `d.p`, `d'.p`, and `f` is a pullback. -/
@[expose]
def CondV (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) : Prop :=
  ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), Mono f →
    ∀ (d : MapFactorizationData E M_prop (0 : ModuleCat.of Λ (ULift.{v} PUnit) ⟶ M))
      (d' : MapFactorizationData E M_prop (0 : ModuleCat.of Λ (ULift.{v} PUnit) ⟶ M'))
      (δ : d.Z ⟶ d'.Z), d.i ≫ δ = d'.i → δ ≫ d'.p = d.p ≫ f → IsPullback δ d.p d'.p f

/-- Definitional unfolding of `CondV`. -/
lemma condV_def (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondV E M_prop = ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), Mono f →
      ∀ (d : MapFactorizationData E M_prop (0 : ModuleCat.of Λ (ULift.{v} PUnit) ⟶ M))
        (d' : MapFactorizationData E M_prop (0 : ModuleCat.of Λ (ULift.{v} PUnit) ⟶ M'))
        (δ : d.Z ⟶ d'.Z), d.i ≫ δ = d'.i → δ ≫ d'.p = d.p ≫ f → IsPullback δ d.p d'.p f := rfl

/-- Characterization of `CondV`. -/
@[grind =]
theorem condV_iff (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondV E M_prop ↔ ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), Mono f →
      ∀ (d : MapFactorizationData E M_prop (0 : ModuleCat.of Λ (ULift.{v} PUnit) ⟶ M))
        (d' : MapFactorizationData E M_prop (0 : ModuleCat.of Λ (ULift.{v} PUnit) ⟶ M'))
        (δ : d.Z ⟶ d'.Z), d.i ≫ δ = d'.i → δ ≫ d'.p = d.p ≫ f → IsPullback δ d.p d'.p f :=
  Iff.rfl

private lemma exists_comparison_of_zero_factorization
    {E M_prop : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M_prop]
    {Z₀ M M' : ModuleCat.{v} Λ} (f : M ⟶ M')
    (d : MapFactorizationData E M_prop (0 : Z₀ ⟶ M))
    (d' : MapFactorizationData E M_prop (0 : Z₀ ⟶ M')) :
    ∃ δ : d.Z ⟶ d'.Z, d.i ≫ δ = d'.i ∧ δ ≫ d'.p = d.p ≫ f := by
  have : HasUniqueLiftingProperty d.i d'.p :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d.i d'.p d.hi d'.hp
  let sq : CommSq d'.i d.i d'.p (d.p ≫ f) :=
    ⟨by rw [d'.fac, ← Category.assoc, d.fac, zero_comp]⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private lemma isPullback_of_iso_zero_factorization
    {E M_prop : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M_prop]
    {Z₀ M M' : ModuleCat.{v} Λ} (f : M ⟶ M')
    (d₁ d₂ : MapFactorizationData E M_prop (0 : Z₀ ⟶ M))
    (d₁' d₂' : MapFactorizationData E M_prop (0 : Z₀ ⟶ M'))
    {δ₁ : d₁.Z ⟶ d₁'.Z} (h₁i : d₁.i ≫ δ₁ = d₁'.i) (h₁p : δ₁ ≫ d₁'.p = d₁.p ≫ f)
    {δ₂ : d₂.Z ⟶ d₂'.Z} (h₂i : d₂.i ≫ δ₂ = d₂'.i) (h₂p : δ₂ ≫ d₂'.p = d₂.p ≫ f)
    (hpb : IsPullback δ₂ d₂.p d₂'.p f) :
    IsPullback δ₁ d₁.p d₁'.p f := by
  let e : d₁.Z ≅ d₂.Z := factorizationUniqueIso d₁ d₂
  let e' : d₁'.Z ≅ d₂'.Z := factorizationUniqueIso d₁' d₂'
  have : HasUniqueLiftingProperty d₁.i d₂'.p :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₁.i d₂'.p d₁.hi d₂'.hp
  let sq : CommSq d₂'.i d₁.i d₂'.p (d₁.p ≫ f) :=
    ⟨by rw [d₂'.fac, ← Category.assoc, d₁.fac, zero_comp]⟩
  have hδ : δ₁ ≫ e'.hom = e.hom ≫ δ₂ := by
    refine HasUniqueLiftingProperty.lift_eq_of_fac sq (δ₁ ≫ e'.hom) (e.hom ≫ δ₂) ?_ ?_ ?_ ?_
    · rw [← Category.assoc, h₁i, comp_factorizationUniqueIso_hom]
    · rw [Category.assoc, factorizationUniqueIso_hom_comp, h₁p]
    · rw [← Category.assoc, comp_factorizationUniqueIso_hom, h₂i]
    · rw [Category.assoc, h₂p, ← Category.assoc, factorizationUniqueIso_hom_comp]
  exact hpb.of_iso' e e' (Iso.refl M) (Iso.refl M') hδ.symm
    ((factorizationUniqueIso_hom_comp d₁ d₂).trans (Category.comp_id _).symm)
    ((factorizationUniqueIso_hom_comp d₁' d₂').trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- In an orthogonal factorization system `(E, M_prop)`, condition (v) is invariant under choice
of `(E, M_prop)`-factorization and is equivalent to existence of a pullback factorization square
for each monomorphism `f : M ⟶ M'`. -/
theorem condV_iff_exists (E M_prop : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M_prop] :
    CondV E M_prop ↔ ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), Mono f →
      ∃ (d : MapFactorizationData E M_prop (0 : ModuleCat.of Λ (ULift.{v} PUnit) ⟶ M))
        (d' : MapFactorizationData E M_prop (0 : ModuleCat.of Λ (ULift.{v} PUnit) ⟶ M'))
        (δ : d.Z ⟶ d'.Z),
        d.i ≫ δ = d'.i ∧ δ ≫ d'.p = d.p ≫ f ∧ IsPullback δ d.p d'.p f := by
  let Z₀ : ModuleCat.{v} Λ := ModuleCat.of Λ (ULift.{v} PUnit)
  refine ⟨fun h M M' f hf ↦ ?_, fun h M M' f hf d₁ d₁' δ₁ h₁i h₁p ↦ ?_⟩
  · let d := factorizationData E M_prop (0 : Z₀ ⟶ M)
    let d' := factorizationData E M_prop (0 : Z₀ ⟶ M')
    obtain ⟨δ, hδi, hδp⟩ := exists_comparison_of_zero_factorization f d d'
    exact ⟨d, d', δ, hδi, hδp, h f hf d d' δ hδi hδp⟩
  · obtain ⟨d₂, d₂', δ₂, h₂i, h₂p, hpb₂⟩ := h f hf
    exact isPullback_of_iso_zero_factorization f d₁ d₂ d₁' d₂' h₁i h₁p h₂i h₂p hpb₂

private def precompZeroFac {E M_prop : MorphismProperty (ModuleCat.{v} Λ)} [E.RespectsIso]
    {Z₀ Z₁ M : ModuleCat.{v} Λ} (hZ₁ : IsZero Z₁) (e : Z₁ ≅ Z₀)
    (d : MapFactorizationData E M_prop (0 : Z₀ ⟶ M)) :
    MapFactorizationData E M_prop (0 : Z₁ ⟶ M) where
  Z := d.Z
  i := e.hom ≫ d.i
  p := d.p
  fac := hZ₁.eq_of_src _ _
  hi := (E.cancel_left_of_respectsIso e.hom d.i).mpr d.hi
  hp := d.hp

/-- Condition (v) is independent of the choice of zero object `Z₀`. -/
theorem condV_iff_isZero {E M_prop : MorphismProperty (ModuleCat.{v} Λ)} [E.RespectsIso]
    {Z₀ : ModuleCat.{v} Λ} (hZ₀ : IsZero Z₀) :
    CondV E M_prop ↔ ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), Mono f →
      ∀ (d : MapFactorizationData E M_prop (0 : Z₀ ⟶ M))
        (d' : MapFactorizationData E M_prop (0 : Z₀ ⟶ M'))
        (δ : d.Z ⟶ d'.Z),
        d.i ≫ δ = d'.i → δ ≫ d'.p = d.p ≫ f → IsPullback δ d.p d'.p f := by
  let Z₁ : ModuleCat.{v} Λ := ModuleCat.of Λ (ULift.{v} PUnit)
  have hZ₁ : IsZero Z₁ := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  let e : Z₀ ≅ Z₁ := hZ₀.iso hZ₁
  exact ⟨fun h M M' f hf d d' δ hδi hδp ↦ h f hf (precompZeroFac hZ₁ e.symm d)
      (precompZeroFac hZ₁ e.symm d') δ (by simp [precompZeroFac, hδi]) hδp,
    fun h M M' f hf d d' δ hδi hδp ↦ h f hf (precompZeroFac hZ₀ e d)
      (precompZeroFac hZ₀ e d') δ (by simp [precompZeroFac, hδi]) hδp⟩

/-- In an orthogonal factorization system `(E, M_prop)` satisfying condition (i), condition (iv)
holds if and only if condition (v) holds. -/
theorem condIV_iff_condV (E M_prop : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M_prop] (hI : CondI M_prop) :
    CondIV M_prop ↔ CondV E M_prop := by
  let Z₀ : ModuleCat.{v} Λ := ModuleCat.of Λ (ULift.{v} PUnit)
  have hZ₀ : IsZero Z₀ := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  rw [condIV_iff, condV_iff_exists E M_prop]
  refine ⟨fun h M M' f hf ↦ ?_, fun h M M' f hf ↦ ?_⟩
  · let d := factorizationData E M_prop (0 : Z₀ ⟶ M)
    let d' := factorizationData E M_prop (0 : Z₀ ⟶ M')
    obtain ⟨δ, hδi, hδp⟩ := exists_comparison_of_zero_factorization f d d'
    have hcomap : (LinearMap.range d'.p.hom).comap f.hom = LinearMap.range d.p.hom := by
      rw [← smallestMSubmodule_eq_range_of_mono hI hZ₀ d',
        ← smallestMSubmodule_eq_range_of_mono hI hZ₀ d]
      exact h f hf
    have hd_mono : Mono d.p := hI.mono d.hp
    have hd'_mono : Mono d'.p := hI.mono d'.hp
    let e : d.Z ≅ ModuleCat.of Λ (LinearMap.range d.p.hom) :=
      (LinearEquiv.ofInjective d.p.hom ((ModuleCat.mono_iff_injective d.p).mp hd_mono)).toModuleIso
    let e' : d'.Z ≅ ModuleCat.of Λ (LinearMap.range d'.p.hom) :=
      (LinearEquiv.ofInjective d'.p.hom
        ((ModuleCat.mono_iff_injective d'.p).mp hd'_mono)).toModuleIso
    let eDom : d.Z ≅ ModuleCat.of Λ ((LinearMap.range d'.p.hom).comap f.hom) :=
      e ≪≫ (LinearEquiv.ofEq _ _ hcomap.symm).toModuleIso
    have heDom : eDom.hom ≫ ModuleCat.ofHom ((LinearMap.range d'.p.hom).comap f.hom).subtype =
        d.p := by ext x; rfl
    have he' : e'.hom ≫ ModuleCat.ofHom (LinearMap.range d'.p.hom).subtype = d'.p := by ext x; rfl
    let res : ModuleCat.of Λ ((LinearMap.range d'.p.hom).comap f.hom) ⟶
        ModuleCat.of Λ (LinearMap.range d'.p.hom) :=
      ModuleCat.ofHom (f.hom.restrict (p := (LinearMap.range d'.p.hom).comap f.hom)
        (q := LinearMap.range d'.p.hom) fun _ hx ↦ hx)
    have hδ_compat : eDom.hom ≫ res = δ ≫ e'.hom := by
      apply (cancel_mono (ModuleCat.ofHom (LinearMap.range d'.p.hom).subtype)).mp
      have hsq : res ≫ ModuleCat.ofHom (LinearMap.range d'.p.hom).subtype =
          ModuleCat.ofHom ((LinearMap.range d'.p.hom).comap f.hom).subtype ≫ f := by ext x; rfl
      rw [Category.assoc, Category.assoc, he', hδp, hsq, ← Category.assoc, heDom]
    exact ⟨d, d', δ, hδi, hδp, (isPullback_comap f (LinearMap.range d'.p.hom)).flip.of_iso'
      eDom e' (Iso.refl M) (Iso.refl M') hδ_compat
      (heDom.trans (Category.comp_id _).symm) (he'.trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)⟩
  · obtain ⟨d, d', δ, _, hδp, hpb⟩ := h f hf
    rw [smallestMSubmodule_eq_range_of_mono hI hZ₀ d,
      smallestMSubmodule_eq_range_of_mono hI hZ₀ d']
    have hd'_mono : Mono d'.p := hI.mono d'.hp
    let e' : d'.Z ≅ ModuleCat.of Λ (LinearMap.range d'.p.hom) :=
      (LinearEquiv.ofInjective d'.p.hom
        ((ModuleCat.mono_iff_injective d'.p).mp hd'_mono)).toModuleIso
    have he' : e'.hom ≫ ModuleCat.ofHom (LinearMap.range d'.p.hom).subtype = d'.p := by ext x; rfl
    have hpb_iso : IsPullback (δ ≫ e'.hom) d.p
        (ModuleCat.ofHom (LinearMap.range d'.p.hom).subtype) f :=
      hpb.of_iso (Iso.refl d.Z) e' (Iso.refl M) (Iso.refl M')
        (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans he'.symm) (by simp)
    let u := hpb_iso.isoIsPullback _ _ (isPullback_comap f (LinearMap.range d'.p.hom)).flip
    have hu :=
      hpb_iso.isoIsPullback_hom_snd _ _ (isPullback_comap f (LinearMap.range d'.p.hom)).flip
    have hurange : LinearMap.range u.hom.hom = ⊤ := ModuleCat.range_eq_top_of_epi u.hom
    rw [← hu, ModuleCat.hom_comp, LinearMap.range_comp, hurange, Submodule.map_top,
      ModuleCat.hom_ofHom, Submodule.range_subtype]

/-- An idempotent preradical `R` is hereditary if and only if `lowerOrthFactorization R hR`
satisfies condition (iv). -/
theorem isHereditary_iff_lowerCondIV (R : ModulePreradical.{v, u} Λ) (hR : R.IsIdempotent) :
    R.IsHereditary ↔ CondIV (lowerOrthFactorization R hR).right := by
  rw [ModulePreradical.isHereditary_iff_comap_of_mono, condIV_iff]
  refine forall₃_congr fun M M' f ↦ forall_congr' fun _ ↦ ?_
  rw [smallestMSubmodule_lowerOrthFactorization, smallestMSubmodule_lowerOrthFactorization,
    eq_comm]

/-- An idempotent preradical `R` is hereditary if and only if `lowerOrthFactorization R hR`
satisfies condition (v). -/
theorem isHereditary_iff_lowerCondV (R : ModulePreradical.{v, u} Λ) (hR : R.IsIdempotent) :
    R.IsHereditary ↔
      CondV (lowerOrthFactorization R hR).left (lowerOrthFactorization R hR).right :=
  (isHereditary_iff_lowerCondIV R hR).trans
    (condIV_iff_condV (lowerOrthFactorization R hR).left (lowerOrthFactorization R hR).right
      (lowerOrthFactorization_condI R hR))

/-- Order-reversing bijection between hereditary preradicals on `ModuleCat.{v} Λ` and orthogonal
factorization systems satisfying conditions (i), (ii), and (iv). -/
@[expose]
def hereditaryPreradicalOrderIsoOrthFactorization :
    { R : ModulePreradical.{v, u} Λ // R.IsHereditary } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
        CondI fs.right ∧ CondII fs.right ∧ CondIV fs.right })ᵒᵈ where
  toFun R := OrderDual.toDual
    ⟨lowerOrthFactorization R.1 (ModulePreradical.IsHereditary.isIdempotent R.2),
      lowerOrthFactorization_condI _ _, lowerOrthFactorization_condII _ _,
      (isHereditary_iff_lowerCondIV _ _).mp R.2⟩
  invFun s := ⟨preradicalOfOrthFactorization (OrderDual.ofDual s).1.left
      (OrderDual.ofDual s).1.right,
    (ModulePreradical.isHereditary_iff_comap_of_mono _).mpr fun f hf ↦ by
      simp only [preradicalOfOrthFactorization_apply]
      exact ((OrderDual.ofDual s).2.2.2 f hf).symm⟩
  left_inv R := Subtype.ext (preradicalOfOrthFactorization_lowerOrthFactorization R.1
    (ModulePreradical.IsHereditary.isIdempotent R.2))
  right_inv s := OrderDual.ofDual.injective <| Subtype.ext <|
    lowerOrthFactorization_preradicalOfOrthFactorization (OrderDual.ofDual s).1.left
      (OrderDual.ofDual s).1.right (OrderDual.ofDual s).2.1 (OrderDual.ofDual s).2.2.1
  map_rel_iff' {R₁ R₂} := by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
    exact lowerOrthFactorization_le_iff
      (ModulePreradical.IsHereditary.isIdempotent R₁.2)
      (ModulePreradical.IsHereditary.isIdempotent R₂.2)

/-- Forward evaluation of `hereditaryPreradicalOrderIsoOrthFactorization`. -/
@[simp, grind =]
theorem hereditaryPreradicalOrderIsoOrthFactorization_apply
    (R : { R : ModulePreradical.{v, u} Λ // R.IsHereditary }) :
    hereditaryPreradicalOrderIsoOrthFactorization (Λ := Λ) R = OrderDual.toDual
      ⟨lowerOrthFactorization R.1 (ModulePreradical.IsHereditary.isIdempotent R.2),
        lowerOrthFactorization_condI _ _, lowerOrthFactorization_condII _ _,
        (isHereditary_iff_lowerCondIV _ _).mp R.2⟩ := rfl

/-- Inverse evaluation of `hereditaryPreradicalOrderIsoOrthFactorization`. -/
@[simp, grind =]
theorem hereditaryPreradicalOrderIsoOrthFactorization_symm_apply
    (s : ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
      CondI fs.right ∧ CondII fs.right ∧ CondIV fs.right })ᵒᵈ) :
    ((hereditaryPreradicalOrderIsoOrthFactorization (Λ := Λ)).symm s).1 =
      preradicalOfOrthFactorization (OrderDual.ofDual s).1.left (OrderDual.ofDual s).1.right :=
  rfl

/-- Order-reversing bijection between hereditary preradicals on `ModuleCat.{v} Λ` and orthogonal
factorization systems satisfying conditions (i), (ii), and (v). -/
@[expose]
def hereditaryPreradicalOrderIsoOrthFactorizationV :
    { R : ModulePreradical.{v, u} Λ // R.IsHereditary } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
        CondI fs.right ∧ CondII fs.right ∧ CondV fs.left fs.right })ᵒᵈ :=
  hereditaryPreradicalOrderIsoOrthFactorization.trans
    { toFun s := OrderDual.toDual ⟨(OrderDual.ofDual s).1, (OrderDual.ofDual s).2.1,
        (OrderDual.ofDual s).2.2.1,
        (condIV_iff_condV _ _ (OrderDual.ofDual s).2.1).mp (OrderDual.ofDual s).2.2.2⟩
      invFun s := OrderDual.toDual ⟨(OrderDual.ofDual s).1, (OrderDual.ofDual s).2.1,
        (OrderDual.ofDual s).2.2.1,
        (condIV_iff_condV _ _ (OrderDual.ofDual s).2.1).mpr (OrderDual.ofDual s).2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }

/-- Forward evaluation of `hereditaryPreradicalOrderIsoOrthFactorizationV`. -/
@[simp, grind =]
theorem hereditaryPreradicalOrderIsoOrthFactorizationV_apply
    (R : { R : ModulePreradical.{v, u} Λ // R.IsHereditary }) :
    hereditaryPreradicalOrderIsoOrthFactorizationV (Λ := Λ) R = OrderDual.toDual
      ⟨lowerOrthFactorization R.1 (ModulePreradical.IsHereditary.isIdempotent R.2),
        lowerOrthFactorization_condI _ _, lowerOrthFactorization_condII _ _,
        (isHereditary_iff_lowerCondV _ _).mp R.2⟩ := rfl

/-- Inverse evaluation of `hereditaryPreradicalOrderIsoOrthFactorizationV`. -/
@[simp, grind =]
theorem hereditaryPreradicalOrderIsoOrthFactorizationV_symm_apply
    (s : ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
      CondI fs.right ∧ CondII fs.right ∧ CondV fs.left fs.right })ᵒᵈ) :
    ((hereditaryPreradicalOrderIsoOrthFactorizationV (Λ := Λ)).symm s).1 =
      preradicalOfOrthFactorization (OrderDual.ofDual s).1.left (OrderDual.ofDual s).1.right :=
  rfl

/-- Order-reversing bijection between hereditary radicals on `ModuleCat.{v} Λ` and orthogonal
factorization systems satisfying conditions (i), (ii), (iii), and (iv). -/
@[expose]
def hereditaryRadicalOrderIsoOrthFactorization :
    { R : ModulePreradical.{v, u} Λ // R.IsHereditary ∧ R.IsRadical } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
        CondI fs.right ∧ CondII fs.right ∧ CondIII fs.right ∧ CondIV fs.right })ᵒᵈ where
  toFun R := OrderDual.toDual
    ⟨lowerOrthFactorization R.1 (ModulePreradical.IsHereditary.isIdempotent R.2.1),
      lowerOrthFactorization_condI _ _, lowerOrthFactorization_condII _ _,
      lowerOrthFactorization_condIII (ModulePreradical.IsHereditary.isIdempotent R.2.1) R.2.2,
      (isHereditary_iff_lowerCondIV _ _).mp R.2.1⟩
  invFun s :=
    let fs := OrderDual.ofDual s
    ⟨preradicalOfOrthFactorization fs.1.left fs.1.right,
      (ModulePreradical.isHereditary_iff_comap_of_mono _).mpr fun f hf ↦ by
        simp only [preradicalOfOrthFactorization_apply]
        exact (fs.2.2.2.2 f hf).symm,
      isRadical_preradicalOfOrthFactorization _ _ fs.2.2.2.1⟩
  left_inv R := Subtype.ext (preradicalOfOrthFactorization_lowerOrthFactorization R.1
    (ModulePreradical.IsHereditary.isIdempotent R.2.1))
  right_inv s := OrderDual.ofDual.injective <| Subtype.ext <|
    lowerOrthFactorization_preradicalOfOrthFactorization (OrderDual.ofDual s).1.left
      (OrderDual.ofDual s).1.right (OrderDual.ofDual s).2.1 (OrderDual.ofDual s).2.2.1
  map_rel_iff' {R₁ R₂} := by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
    exact lowerOrthFactorization_le_iff
      (ModulePreradical.IsHereditary.isIdempotent R₁.2.1)
      (ModulePreradical.IsHereditary.isIdempotent R₂.2.1)

/-- Forward evaluation of `hereditaryRadicalOrderIsoOrthFactorization`. -/
@[simp, grind =]
theorem hereditaryRadicalOrderIsoOrthFactorization_apply
    (R : { R : ModulePreradical.{v, u} Λ // R.IsHereditary ∧ R.IsRadical }) :
    hereditaryRadicalOrderIsoOrthFactorization (Λ := Λ) R = OrderDual.toDual
      ⟨lowerOrthFactorization R.1 (ModulePreradical.IsHereditary.isIdempotent R.2.1),
        lowerOrthFactorization_condI _ _, lowerOrthFactorization_condII _ _,
        lowerOrthFactorization_condIII (ModulePreradical.IsHereditary.isIdempotent R.2.1) R.2.2,
        (isHereditary_iff_lowerCondIV _ _).mp R.2.1⟩ := rfl

/-- Inverse evaluation of `hereditaryRadicalOrderIsoOrthFactorization`. -/
@[simp, grind =]
theorem hereditaryRadicalOrderIsoOrthFactorization_symm_apply
    (s : ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
      CondI fs.right ∧ CondII fs.right ∧ CondIII fs.right ∧ CondIV fs.right })ᵒᵈ) :
    ((hereditaryRadicalOrderIsoOrthFactorization (Λ := Λ)).symm s).1 =
      preradicalOfOrthFactorization (OrderDual.ofDual s).1.left (OrderDual.ofDual s).1.right :=
  rfl

/-- Order-reversing bijection between hereditary radicals on `ModuleCat.{v} Λ` and orthogonal
factorization systems satisfying conditions (i), (ii), (iii), and (v). -/
@[expose]
def hereditaryRadicalOrderIsoOrthFactorizationV :
    { R : ModulePreradical.{v, u} Λ // R.IsHereditary ∧ R.IsRadical } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
        CondI fs.right ∧ CondII fs.right ∧ CondIII fs.right ∧ CondV fs.left fs.right })ᵒᵈ :=
  hereditaryRadicalOrderIsoOrthFactorization.trans
    { toFun s := OrderDual.toDual ⟨(OrderDual.ofDual s).1, (OrderDual.ofDual s).2.1,
        (OrderDual.ofDual s).2.2.1, (OrderDual.ofDual s).2.2.2.1,
        (condIV_iff_condV _ _ (OrderDual.ofDual s).2.1).mp (OrderDual.ofDual s).2.2.2.2⟩
      invFun s := OrderDual.toDual ⟨(OrderDual.ofDual s).1, (OrderDual.ofDual s).2.1,
        (OrderDual.ofDual s).2.2.1, (OrderDual.ofDual s).2.2.2.1,
        (condIV_iff_condV _ _ (OrderDual.ofDual s).2.1).mpr (OrderDual.ofDual s).2.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }

/-- Forward evaluation of `hereditaryRadicalOrderIsoOrthFactorizationV`. -/
@[simp, grind =]
theorem hereditaryRadicalOrderIsoOrthFactorizationV_apply
    (R : { R : ModulePreradical.{v, u} Λ // R.IsHereditary ∧ R.IsRadical }) :
    hereditaryRadicalOrderIsoOrthFactorizationV (Λ := Λ) R = OrderDual.toDual
      ⟨lowerOrthFactorization R.1 (ModulePreradical.IsHereditary.isIdempotent R.2.1),
        lowerOrthFactorization_condI _ _, lowerOrthFactorization_condII _ _,
        lowerOrthFactorization_condIII (ModulePreradical.IsHereditary.isIdempotent R.2.1) R.2.2,
        (isHereditary_iff_lowerCondV _ _).mp R.2.1⟩ := rfl

/-- Inverse evaluation of `hereditaryRadicalOrderIsoOrthFactorizationV`. -/
@[simp, grind =]
theorem hereditaryRadicalOrderIsoOrthFactorizationV_symm_apply
    (s : ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
      CondI fs.right ∧ CondII fs.right ∧ CondIII fs.right ∧ CondV fs.left fs.right })ᵒᵈ) :
    ((hereditaryRadicalOrderIsoOrthFactorizationV (Λ := Λ)).symm s).1 =
      preradicalOfOrthFactorization (OrderDual.ofDual s).1.left (OrderDual.ofDual s).1.right :=
  rfl

end ConditionsIVVProposition33Theorem34

section ConditionVIProposition35Theorem36

variable {Λ : Type u} [Ring Λ]

/-- Condition (vi) on `(E, M_prop)` in `ModuleCat.{v} Λ`: for every monomorphism `f : M ⟶ M'`
and `(E, M_prop)`-factorization `d` of `f`, the induced morphism
`h : d.Z ⧸ LinearMap.range d.i.hom ⟶ M' ⧸ LinearMap.range f.hom` making the quotient square
commute belongs to `M_prop`. -/
@[expose]
def CondVI (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) : Prop :=
  ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), Mono f →
    ∀ (d : MapFactorizationData E M_prop f)
      (h : ModuleCat.of Λ (d.Z ⧸ LinearMap.range d.i.hom) ⟶
        ModuleCat.of Λ (M' ⧸ LinearMap.range f.hom)),
      ModuleCat.ofHom (LinearMap.range d.i.hom).mkQ ≫ h =
        d.p ≫ ModuleCat.ofHom (LinearMap.range f.hom).mkQ → M_prop h

/-- Definitional unfolding of `CondVI`. -/
lemma condVI_def (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondVI E M_prop = ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), Mono f →
      ∀ (d : MapFactorizationData E M_prop f)
        (h : ModuleCat.of Λ (d.Z ⧸ LinearMap.range d.i.hom) ⟶
          ModuleCat.of Λ (M' ⧸ LinearMap.range f.hom)),
        ModuleCat.ofHom (LinearMap.range d.i.hom).mkQ ≫ h =
          d.p ≫ ModuleCat.ofHom (LinearMap.range f.hom).mkQ → M_prop h := rfl

/-- Characterization of `CondVI`. -/
@[grind =]
theorem condVI_iff (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondVI E M_prop ↔ ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), Mono f →
      ∀ (d : MapFactorizationData E M_prop f)
        (h : ModuleCat.of Λ (d.Z ⧸ LinearMap.range d.i.hom) ⟶
          ModuleCat.of Λ (M' ⧸ LinearMap.range f.hom)),
        ModuleCat.ofHom (LinearMap.range d.i.hom).mkQ ≫ h =
          d.p ≫ ModuleCat.ofHom (LinearMap.range f.hom).mkQ → M_prop h := Iff.rfl

private noncomputable def condVIQuotMap {E M_prop : MorphismProperty (ModuleCat.{v} Λ)}
    {M M' : ModuleCat.{v} Λ} {f : M ⟶ M'} (d : MapFactorizationData E M_prop f) :
    ModuleCat.of Λ (d.Z ⧸ LinearMap.range d.i.hom) ⟶
      ModuleCat.of Λ (M' ⧸ LinearMap.range f.hom) :=
  ModuleCat.ofHom ((LinearMap.range d.i.hom).mapQ (LinearMap.range f.hom) d.p.hom (by
    rintro z ⟨x, rfl⟩
    rw [Submodule.mem_comap, ← ModuleCat.comp_apply, d.fac]
    exact LinearMap.mem_range_self f.hom x))

private lemma condVIQuotMap_comm {E M_prop : MorphismProperty (ModuleCat.{v} Λ)}
    {M M' : ModuleCat.{v} Λ} {f : M ⟶ M'} (d : MapFactorizationData E M_prop f) :
    ModuleCat.ofHom (LinearMap.range d.i.hom).mkQ ≫ condVIQuotMap d =
      d.p ≫ ModuleCat.ofHom (LinearMap.range f.hom).mkQ := by ext z; rfl

private noncomputable def quotRangeMap {A B C : ModuleCat.{v} Λ}
    {i₁ : A ⟶ B} {i₂ : A ⟶ C} (g : B ⟶ C) (hg : i₁ ≫ g = i₂) :
    ModuleCat.of Λ (B ⧸ LinearMap.range i₁.hom) ⟶
      ModuleCat.of Λ (C ⧸ LinearMap.range i₂.hom) :=
  ModuleCat.ofHom ((LinearMap.range i₁.hom).mapQ (LinearMap.range i₂.hom) g.hom
    (Submodule.map_le_iff_le_comap.mp (by rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, hg])))

/-- In an orthogonal factorization system `(E, M_prop)`, condition (vi) is invariant under choice
of `(E, M_prop)`-factorization and is equivalent to existence of a witnessing quotient morphism
`h ∈ M_prop` for each monomorphism `f : M ⟶ M'`. -/
theorem condVI_iff_exists (E M_prop : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M_prop] :
    CondVI E M_prop ↔ ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'), Mono f →
      ∃ (d : MapFactorizationData E M_prop f)
        (h : ModuleCat.of Λ (d.Z ⧸ LinearMap.range d.i.hom) ⟶
          ModuleCat.of Λ (M' ⧸ LinearMap.range f.hom)),
        ModuleCat.ofHom (LinearMap.range d.i.hom).mkQ ≫ h =
          d.p ≫ ModuleCat.ofHom (LinearMap.range f.hom).mkQ ∧ M_prop h := by
  have := IsOrthogonalFactorization.respectsIso_right E M_prop
  rw [condVI_iff]
  refine ⟨fun h M M' f hf ↦ ?_, fun h M M' f hf d₁ h₁ hh₁ ↦ ?_⟩
  · let d := factorizationData E M_prop f
    exact ⟨d, condVIQuotMap d, condVIQuotMap_comm d, h f hf d _ (condVIQuotMap_comm d)⟩
  · obtain ⟨d₂, h₂, hh₂, hm₂⟩ := h f hf
    let e : d₁.Z ≅ d₂.Z := factorizationUniqueIso d₁ d₂
    let qMap := quotRangeMap e.hom (comp_factorizationUniqueIso_hom d₁ d₂)
    let qInv := quotRangeMap e.inv (comp_factorizationUniqueIso_inv d₁ d₂)
    have hq_inv : qMap ≫ qInv = 𝟙 _ := by
      apply (cancel_epi (ModuleCat.ofHom (LinearMap.range d₁.i.hom).mkQ)).mp
      ext z
      change (LinearMap.range d₁.i.hom).mkQ (e.inv (e.hom z)) =
        (LinearMap.range d₁.i.hom).mkQ z
      rw [← ModuleCat.comp_apply, e.hom_inv_id, ModuleCat.id_apply]
    have hq_inv' : qInv ≫ qMap = 𝟙 _ := by
      apply (cancel_epi (ModuleCat.ofHom (LinearMap.range d₂.i.hom).mkQ)).mp
      ext z
      change (LinearMap.range d₂.i.hom).mkQ (e.hom (e.inv z)) =
        (LinearMap.range d₂.i.hom).mkQ z
      rw [← ModuleCat.comp_apply, e.inv_hom_id, ModuleCat.id_apply]
    have : IsIso qMap := ⟨qInv, hq_inv, hq_inv'⟩
    have hq_left : ModuleCat.ofHom (LinearMap.range d₁.i.hom).mkQ ≫ qMap =
        e.hom ≫ ModuleCat.ofHom (LinearMap.range d₂.i.hom).mkQ := by ext z; rfl
    have hcomm : qMap ≫ h₂ = h₁ := by
      apply (cancel_epi (ModuleCat.ofHom (LinearMap.range d₁.i.hom).mkQ)).mp
      rw [← Category.assoc, hq_left, Category.assoc, hh₂, ← Category.assoc,
        factorizationUniqueIso_hom_comp, hh₁]
    rw [← hcomm, M_prop.cancel_left_of_respectsIso]
    exact hm₂

private lemma mem_lowerOrthFactorization_quot_iff (R : ModulePreradical.{v, u} Λ)
    (hR : R.IsIdempotent) {M M' : ModuleCat.{v} Λ} (f : M ⟶ M')
    (d : MapFactorizationData (lowerOrthFactorization R hR).left
      (lowerOrthFactorization R hR).right f)
    (h : ModuleCat.of Λ (d.Z ⧸ LinearMap.range d.i.hom) ⟶
      ModuleCat.of Λ (M' ⧸ LinearMap.range f.hom))
    (hh : ModuleCat.ofHom (LinearMap.range d.i.hom).mkQ ≫ h =
      d.p ≫ ModuleCat.ofHom (LinearMap.range f.hom).mkQ) :
    (lowerOrthFactorization R hR).right h ↔
      R (ModuleCat.of Λ (M' ⧸ LinearMap.range f.hom)) ≤
        (LinearMap.range f.hom ⊔ R M').map (LinearMap.range f.hom).mkQ := by
  have hp_mono : Mono d.p := (lowerOrthFactorization_condI R hR).mono d.hp
  have h_mono : Mono h := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨z, rfl⟩ := (LinearMap.range d.i.hom).mkQ_surjective q
    have hmk : (LinearMap.range f.hom).mkQ (d.p z) = 0 := by
      change (d.p ≫ ModuleCat.ofHom (LinearMap.range f.hom).mkQ) z = 0
      rw [← hh, ModuleCat.comp_apply]
      exact hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
    obtain ⟨x, hx⟩ := hmk
    have hx' : d.p (d.i x) = d.p z := calc
      d.p (d.i x) = (d.i ≫ d.p) x := (ModuleCat.comp_apply d.i d.p x).symm
      _ = f x := by rw [d.fac]
      _ = d.p z := hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, (ModuleCat.mono_iff_injective d.p).mp hp_mono hx'⟩
  have hrange : LinearMap.range h.hom =
      (LinearMap.range f.hom ⊔ R M').map (LinearMap.range f.hom).mkQ := by
    let d₀ := lowerFactorizationData R hR f
    have hp_range₀ : LinearMap.range d₀.p.hom = LinearMap.range f.hom ⊔ R M' :=
      Submodule.range_subtype (LinearMap.range f.hom ⊔ R M')
    have hp_range : LinearMap.range d.p.hom = LinearMap.range f.hom ⊔ R M' :=
      (range_eq_of_mapFactorizationData d d₀).trans hp_range₀
    calc
      LinearMap.range h.hom = (⊤ : Submodule Λ _).map h.hom := LinearMap.range_eq_map h.hom
      _ = (LinearMap.range (ModuleCat.ofHom (LinearMap.range d.i.hom).mkQ).hom).map h.hom := by
        rw [ModuleCat.hom_ofHom, Submodule.range_mkQ]
      _ = LinearMap.range (ModuleCat.ofHom (LinearMap.range d.i.hom).mkQ ≫ h).hom := by
        rw [ModuleCat.hom_comp, LinearMap.range_comp]
      _ = LinearMap.range (d.p ≫ ModuleCat.ofHom (LinearMap.range f.hom).mkQ).hom := by rw [hh]
      _ = (LinearMap.range d.p.hom).map (LinearMap.range f.hom).mkQ := by
        rw [ModuleCat.hom_comp, LinearMap.range_comp, ModuleCat.hom_ofHom]
      _ = (LinearMap.range f.hom ⊔ R M').map (LinearMap.range f.hom).mkQ := by rw [hp_range]
  rw [mem_lowerOrthFactorization_right_iff, hrange]
  exact and_iff_right h_mono

/-- For any idempotent preradical `R` on `ModuleCat.{v} Λ`, `R` is cohereditary if and only if
`lowerOrthFactorization R hR` satisfies condition (vi). -/
theorem isCohereditary_iff_lowerCondVI_of_isIdempotent (R : ModulePreradical.{v, u} Λ)
    (hR : R.IsIdempotent) :
    R.IsCohereditary ↔
      CondVI (lowerOrthFactorization R hR).left (lowerOrthFactorization R hR).right := by
  rw [ModulePreradical.isCohereditary_iff, condVI_iff]
  refine ⟨fun hCo M M' f _ d h hh ↦ ?_, fun hVI M' N ↦ ?_⟩
  · rw [mem_lowerOrthFactorization_quot_iff R hR f d h hh]
    exact (hCo (LinearMap.range f.hom)).le
  · refine le_antisymm ?_ (R.map_mkQ_le N)
    let f : ModuleCat.of Λ N ⟶ M' := ModuleCat.ofHom N.subtype
    let d := lowerFactorizationData R hR f
    have hm := hVI f (ModuleCat.mono_as_hom'_subtype N) d (condVIQuotMap d) (condVIQuotMap_comm d)
    rw [mem_lowerOrthFactorization_quot_iff R hR f d _ (condVIQuotMap_comm d),
      ModuleCat.hom_ofHom, Submodule.range_subtype] at hm
    exact hm

/-- An idempotent radical `R` on `ModuleCat.{v} Λ` is cohereditary if and only if
`lowerOrthFactorization R hR` satisfies condition (vi). -/
theorem isCohereditary_iff_lowerCondVI
    (R : { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsRadical }) :
    R.1.IsCohereditary ↔
      CondVI (lowerOrthFactorization R.1 R.2.1).left (lowerOrthFactorization R.1 R.2.1).right :=
  isCohereditary_iff_lowerCondVI_of_isIdempotent R.1 R.2.1

/-- For an orthogonal factorization system `(E, M_prop)` on `ModuleCat.{v} Λ`, conditions (i),
(ii), and (vi) imply condition (iii). -/
theorem condIII_of_condI_condII_condVI (E M_prop : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M_prop]
    (hI : CondI M_prop) (hII : CondII M_prop) (hVI : CondVI E M_prop) :
    CondIII M_prop := by
  let R := preradicalOfOrthFactorization E M_prop
  have hR_idem : R.IsIdempotent := isIdempotent_preradicalOfOrthFactorization E M_prop
  have hfs : lowerOrthFactorization R hR_idem = ⟨E, M_prop, inferInstance⟩ :=
    lowerOrthFactorization_preradicalOfOrthFactorization E M_prop hI hII
  have hCo : R.IsCohereditary :=
    (isCohereditary_iff_lowerCondVI_of_isIdempotent R hR_idem).mpr (by rw [hfs]; exact hVI)
  have hIII' := lowerOrthFactorization_condIII hR_idem hCo.isRadical
  rwa [hfs] at hIII'

/-- Order-reversing bijection between cohereditary idempotent radicals on `ModuleCat.{v} Λ` and
orthogonal factorization systems satisfying conditions (i), (ii), and (vi). -/
@[expose]
def cohereditaryIdempotentRadicalOrderIsoOrthFactorization :
    { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsCohereditary ∧ R.IsRadical } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
        CondI fs.right ∧ CondII fs.right ∧ CondVI fs.left fs.right })ᵒᵈ where
  toFun R := OrderDual.toDual ⟨lowerOrthFactorization R.1 R.2.1,
    lowerOrthFactorization_condI _ _, lowerOrthFactorization_condII _ _,
    (isCohereditary_iff_lowerCondVI_of_isIdempotent _ _).mp R.2.2.1⟩
  invFun s :=
    let fs := OrderDual.ofDual s
    let R := preradicalOfOrthFactorization fs.1.left fs.1.right
    have hR_idem : R.IsIdempotent := isIdempotent_preradicalOfOrthFactorization _ _
    have hfs : lowerOrthFactorization R hR_idem = fs.1 :=
      lowerOrthFactorization_preradicalOfOrthFactorization fs.1.left fs.1.right fs.2.1 fs.2.2.1
    have hCo : R.IsCohereditary :=
      (isCohereditary_iff_lowerCondVI_of_isIdempotent R hR_idem).mpr (by rw [hfs]; exact fs.2.2.2)
    ⟨R, hR_idem, hCo, hCo.isRadical⟩
  left_inv R := Subtype.ext (preradicalOfOrthFactorization_lowerOrthFactorization R.1 R.2.1)
  right_inv s := OrderDual.ofDual.injective <| Subtype.ext <|
    lowerOrthFactorization_preradicalOfOrthFactorization
      (OrderDual.ofDual s).1.left (OrderDual.ofDual s).1.right
      (OrderDual.ofDual s).2.1 (OrderDual.ofDual s).2.2.1
  map_rel_iff' {R₁ R₂} := by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
    exact lowerOrthFactorization_le_iff R₁.2.1 R₂.2.1

/-- Forward evaluation of `cohereditaryIdempotentRadicalOrderIsoOrthFactorization`. -/
@[simp, grind =]
theorem cohereditaryIdempotentRadicalOrderIsoOrthFactorization_apply
    (R : { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsCohereditary ∧ R.IsRadical }) :
    cohereditaryIdempotentRadicalOrderIsoOrthFactorization (Λ := Λ) R = OrderDual.toDual
      ⟨lowerOrthFactorization R.1 R.2.1,
        lowerOrthFactorization_condI R.1 R.2.1,
        lowerOrthFactorization_condII R.1 R.2.1,
        (isCohereditary_iff_lowerCondVI_of_isIdempotent R.1 R.2.1).mp R.2.2.1⟩ := rfl

/-- Inverse evaluation of `cohereditaryIdempotentRadicalOrderIsoOrthFactorization`. -/
@[simp, grind =]
theorem cohereditaryIdempotentRadicalOrderIsoOrthFactorization_symm_apply
    (s : ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
      CondI fs.right ∧ CondII fs.right ∧ CondVI fs.left fs.right })ᵒᵈ) :
    ((cohereditaryIdempotentRadicalOrderIsoOrthFactorization (Λ := Λ)).symm s).1 =
      preradicalOfOrthFactorization (OrderDual.ofDual s).1.left (OrderDual.ofDual s).1.right :=
  rfl

end ConditionVIProposition35Theorem36

section NonVacuity

/-- The lower closure operator of `intTorsionPreradical` coincides with `intTorsionClosure`. -/
theorem lowerClosure_intTorsionPreradical :
    lowerClosure intTorsionPreradical.{v} = intTorsionClosure.{v} := by
  refine ModuleClosureOperator.ext fun M N ↦ ?_
  rw [lowerClosure_apply, intTorsionClosure_apply]
  congr 1
  ext x
  rw [mem_intTorsionPreradical_iff, mem_intTorsionSubmodule_iff]

/-- The lower orthogonal factorization system of `intTorsionPreradical` coincides with
`intTorsionOrthFactorization`. -/
theorem lowerOrthFactorization_intTorsionPreradical :
    lowerOrthFactorization intTorsionPreradical.{v} isIdempotent_intTorsionPreradical =
      intTorsionOrthFactorization.{v} := by
  refine OrthFactorization.ext_right ?_
  ext M M' m
  rw [mem_lowerOrthFactorization_right_iff, mem_intTorsionOrthFactorization_right_iff]
  have htor : intTorsionPreradical M' = intTorsionSubmodule M' := by
    ext x
    rw [mem_intTorsionPreradical_iff, mem_intTorsionSubmodule_iff]
  rw [htor]

/-- `intTorsionOrthFactorization` satisfies conditions (i)–(v) while failing condition (vi),
separating hereditary radicals from cohereditary radicals at the factorization-system level. -/
theorem intTorsionOrthFactorization_conditions :
    CondI intTorsionOrthFactorization.{v}.right ∧
      CondII intTorsionOrthFactorization.{v}.right ∧
      CondIII intTorsionOrthFactorization.{v}.right ∧
      CondIV intTorsionOrthFactorization.{v}.right ∧
      CondV intTorsionOrthFactorization.{v}.left intTorsionOrthFactorization.{v}.right ∧
      ¬ CondVI intTorsionOrthFactorization.{v}.left intTorsionOrthFactorization.{v}.right := by
  rw [← lowerOrthFactorization_intTorsionPreradical.{v}]
  refine ⟨lowerOrthFactorization_condI _ _, lowerOrthFactorization_condII _ _,
    lowerOrthFactorization_condIII isIdempotent_intTorsionPreradical
      isRadical_intTorsionPreradical,
    (isHereditary_iff_lowerCondIV _ _).mp isHereditary_intTorsionPreradical,
    (isHereditary_iff_lowerCondV _ _).mp isHereditary_intTorsionPreradical, ?_⟩
  rw [← isCohereditary_iff_lowerCondVI_of_isIdempotent]
  exact not_isCohereditary_intTorsionPreradical

/-- On `ModuleCat.{v} (ZMod 6)`, the `2`-torsion preradical induces a strictly intermediate
orthogonal factorization system satisfying all of conditions (i)–(vi). -/
theorem exists_nontrivial_cohereditary_lowerOrthFactorization :
    ∃ fs : OrthFactorization (ModuleCat.{v} (ZMod 6)),
      (⊥ : OrthFactorization (ModuleCat.{v} (ZMod 6))) < fs ∧
        fs < epiMonoOrthFactorization ∧
        CondI fs.right ∧ CondII fs.right ∧ CondIII fs.right ∧
        CondIV fs.right ∧ CondV fs.left fs.right ∧ CondVI fs.left fs.right := by
  let R : ModulePreradical.{v, 0} (ZMod 6) :=
    ModulePreradical.ofPreradical (ModuleCat.torsionPreradical.{v, 0} (ZMod 6) 2)
  have hR_her : R.IsHereditary := by
    rw [ModulePreradical.isHereditary_iff]
    intro M N
    ext x
    rw [Submodule.mem_map, Submodule.mem_inf]
    simp only [R, ofPreradical_torsionPreradical_apply, ModuleCat.mem_torsionSubmodule_iff]
    refine ⟨?_, fun ⟨hx2, hxN⟩ ↦ ⟨⟨x, hxN⟩, Subtype.ext hx2, rfl⟩⟩
    rintro ⟨y, hy2, rfl⟩
    exact ⟨by simpa using congrArg N.subtype hy2, y.2⟩
  have hR_idem : R.IsIdempotent := hR_her.isIdempotent
  have hR_co : R.IsCohereditary := by
    rw [ModulePreradical.isCohereditary_iff]
    intro M N
    refine le_antisymm (fun q hq ↦ ?_) (R.map_mkQ_le N)
    obtain ⟨x, rfl⟩ := N.mkQ_surjective q
    change (N.mkQ x : ModuleCat.of (ZMod 6) (M ⧸ N)) ∈
      ModulePreradical.ofPreradical (ModuleCat.torsionPreradical (ZMod 6) 2)
        (ModuleCat.of (ZMod 6) (M ⧸ N)) at hq
    rw [ofPreradical_torsionPreradical_apply, ModuleCat.mem_torsionSubmodule_iff] at hq
    have h2x : (2 : ZMod 6) • x ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_smul]
      exact hq
    have h4x : (4 : ZMod 6) • x ∈ N := by
      have h4 : (4 : ZMod 6) = 2 * 2 := by decide
      rw [h4, mul_smul]
      exact N.smul_mem 2 h2x
    have h3x : (3 : ZMod 6) • x ∈ R M := by
      change (3 : ZMod 6) • x ∈
        ModulePreradical.ofPreradical (ModuleCat.torsionPreradical (ZMod 6) 2) M
      rw [ofPreradical_torsionPreradical_apply, ModuleCat.mem_torsionSubmodule_iff, ← mul_smul]
      have h23 : (2 : ZMod 6) * 3 = 0 := by decide
      rw [h23, zero_smul]
    have hx_split : (4 : ZMod 6) • x + (3 : ZMod 6) • x = x := by
      rw [← add_smul]
      have h43 : (4 : ZMod 6) + 3 = 1 := by decide
      rw [h43, one_smul]
    exact ⟨x, hx_split ▸ Submodule.add_mem_sup h4x h3x, rfl⟩
  let M₆ : ModuleCat.{v} (ZMod 6) := ModuleCat.of (ZMod 6) (ULift.{v} (ZMod 6))
  let fs := lowerOrthFactorization R hR_idem
  have hbot_lt_fs : (⊥ : OrthFactorization (ModuleCat.{v} (ZMod 6))) < fs := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hm : (⊥ : OrthFactorization (ModuleCat.{v} (ZMod 6))).right
        (ModuleCat.ofHom (R M₆).subtype) := by
      have := (isMSubmodule_lowerOrthFactorization_iff R hR_idem M₆ (R M₆)).mpr le_rfl
      rw [isMSubmodule_iff] at this
      exact h ▸ this
    rw [OrthFactorization.bot_right, isomorphisms.iff, ConcreteCategory.isIso_iff_bijective] at hm
    obtain ⟨y, hy⟩ := hm.2 (ULift.up (1 : ZMod 6))
    have hy_mem : (ULift.up (1 : ZMod 6) : M₆) ∈ R M₆ := hy ▸ y.2
    change (ULift.up (1 : ZMod 6) : M₆) ∈
      ModulePreradical.ofPreradical (ModuleCat.torsionPreradical (ZMod 6) 2) M₆ at hy_mem
    rw [ofPreradical_torsionPreradical_apply, ModuleCat.mem_torsionSubmodule_iff] at hy_mem
    exact absurd (congrArg ULift.down hy_mem) (by decide)
  have hfs_lt_epimono : fs < epiMonoOrthFactorization := by
    refine lt_of_le_of_ne ?_ fun h ↦ ?_
    · rw [OrthFactorization.le_def, epiMonoOrthFactorization_right]
      exact lowerOrthFactorization_right_le_monomorphisms R hR_idem
    · have h0 : (epiMonoOrthFactorization (Λ := ZMod 6)).right
          (0 : ModuleCat.of (ZMod 6) (ULift.{v} PUnit) ⟶ M₆) := by
        rw [epiMonoOrthFactorization_right, monomorphisms.iff, ModuleCat.mono_iff_injective]
        intro x y _
        exact Subsingleton.elim x y
      have h1 : fs.right (0 : ModuleCat.of (ZMod 6) (ULift.{v} PUnit) ⟶ M₆) := h ▸ h0
      rw [mem_lowerOrthFactorization_right_iff] at h1
      have h3_mem : (ULift.up (3 : ZMod 6) : M₆) ∈ R M₆ := by
        change (ULift.up (3 : ZMod 6) : M₆) ∈
          ModulePreradical.ofPreradical (ModuleCat.torsionPreradical (ZMod 6) 2) M₆
        rw [ofPreradical_torsionPreradical_apply, ModuleCat.mem_torsionSubmodule_iff]
        exact ULift.ext (by decide)
      obtain ⟨w, hx⟩ := h1.2 h3_mem
      have h0w : (0 : ModuleCat.of (ZMod 6) (ULift.{v} PUnit) ⟶ M₆) w = 0 := rfl
      rw [h0w] at hx
      exact absurd (congrArg ULift.down hx) (by decide)
  exact ⟨fs, hbot_lt_fs, hfs_lt_epimono,
    lowerOrthFactorization_condI R hR_idem,
    lowerOrthFactorization_condII R hR_idem,
    lowerOrthFactorization_condIII hR_idem hR_co.isRadical,
    (isHereditary_iff_lowerCondIV R hR_idem).mp hR_her,
    (isHereditary_iff_lowerCondV R hR_idem).mp hR_her,
    (isCohereditary_iff_lowerCondVI_of_isIdempotent R hR_idem).mp hR_co⟩

end NonVacuity

end Papers.arxiv_2610_34969
