module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dali Zangurashvili, "Idempotent radicals and factorization systems", arXiv:2610.34969,
https://arxiv.org/abs/2610.34969. Original paper copyright (c) 2026 Dali Zangurashvili,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Closure Operators on Left Modules

Formalization of Section 2.2 (Closure Operators on Left Modules) of Dali Zangurashvili,
"Idempotent radicals and factorization systems" (`arXiv:2610.34969`).

We formalize Dikranjan–Tholen closure operators on `ModuleCat.{v} Λ` for an arbitrary associative
ring `Λ` with unity, without baking idempotence into the core structure, together with closed
submodules, $c$-closed monomorphisms, $c$-dense homomorphisms, idempotence, weak heredity,
additivity, the bridge to Mathlib's `ClosureOperator (Submodule Λ M)`, structural stability
lemmas, and the concrete witness `intTorsionClosure` on `ModuleCat.{v} ℤ`.

## Main declarations

- `ModuleClosureOperator`: Dikranjan–Tholen closure operator on `ModuleCat.{v} Λ`,
  with `DFunLike`, `@[ext]`, `PartialOrder`, `BoundedOrder`, and preservation lemmas (`cl_top`,
  `map_iso_cl`, `cl_comap_le`).
- `ModuleClosureOperator.IsClosedSubmodule`,
  `ModuleClosureOperator.IsClosedHom`,
  `ModuleClosureOperator.IsDense`,
  `ModuleClosureOperator.IsIdempotent`,
  `ModuleClosureOperator.IsWeaklyHereditary`,
  `ModuleClosureOperator.IsAdditive`: closure operator predicates and characterizations
  (including `isWeaklyHereditary_iff`).
- `ModuleClosureOperator.toOrderClosureOperator`: restriction of an idempotent
  `ModuleClosureOperator` on a module `M` to Mathlib's `ClosureOperator (Submodule Λ M)`.
- `ModuleClosureOperator.IsIdempotent.isClosedSubmodule_cl`,
  `ModuleClosureOperator.IsIdempotent.cl_eq_sInf`,
  `ModuleClosureOperator.IsClosedSubmodule.comap`,
  `ModuleClosureOperator.IsClosedSubmodule.sInf`,
  `ModuleClosureOperator.IsClosedSubmodule.iInf`,
  `ModuleClosureOperator.IsDense.respectsIso`,
  `ModuleClosureOperator.IsClosedHom.respectsIso`,
  `ModuleClosureOperator.IsClosedHom.comp`,
  `ModuleClosureOperator.IsDense.comp`: downstream structural properties.
- `intTorsionSubmodule`, `intTorsionClosure`: concrete idempotent, weakly
  hereditary, additive closure operator on `ModuleCat.{v} ℤ` distinct from `⊥` and `⊤`.

## Source correspondence

Read against `Idempotent_radicals3.tex`, Section 2.2 (lines
145–161):

- Lines 145–151 (closure operator on $\Lambda\text{-}\mathrm{Mod}$):
  `ModuleClosureOperator`, `cl_top`, `map_iso_cl`, `cl_comap_le`.
- Line 153 ($c$-closed monomorphism): `ModuleClosureOperator.IsClosedHom`,
  `ModuleClosureOperator.IsClosedSubmodule`.
- Line 155 ($c$-dense homomorphism): `ModuleClosureOperator.IsDense`.
- Line 157 (idempotent closure operator): `ModuleClosureOperator.IsIdempotent`,
  `ModuleClosureOperator.toOrderClosureOperator`.
- Line 159 (weakly hereditary closure operator):
  `ModuleClosureOperator.IsWeaklyHereditary`, `isWeaklyHereditary_iff`.
- Line 161 (additive closure operator): `ModuleClosureOperator.IsAdditive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_34969

open CategoryTheory

/-- A Dikranjan–Tholen closure operator on the category `ModuleCat.{v} Λ` assigns to every left
`Λ`-module `M` an extensive, monotone endomap `cl M` on `Submodule Λ M` compatible with module
homomorphisms. Idempotence is not bundled in this structure and is tracked separately by
`ModuleClosureOperator.IsIdempotent`. -/
structure ModuleClosureOperator.{v, u} (Λ : Type u) [Ring Λ] : Type (max u (v + 1)) where
  /-- The closure mapping on submodules of each `Λ`-module `M`. -/
  cl : ∀ M : ModuleCat.{v} Λ, Submodule Λ M → Submodule Λ M
  /-- Extensivity: every submodule is contained in its closure. -/
  le_cl : ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M), N ≤ cl M N
  /-- Monotonicity: larger submodules have larger closures. -/
  mono_cl : ∀ (M : ModuleCat.{v} Λ) {N N' : Submodule Λ M}, N ≤ N' → cl M N ≤ cl M N'
  /-- Continuity: images of closures are contained in closures of images. -/
  map_cl_le : ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') (N : Submodule Λ M),
    (cl M N).map f.hom ≤ cl M' (N.map f.hom)

universe v u

section ClosureOperator

variable {Λ : Type u} [Ring Λ]

namespace ModuleClosureOperator

/-- Dependent function coercion for `ModuleClosureOperator`, sending `c` to `c.cl`. -/
@[macro_inline]
instance instDFunLike : DFunLike (ModuleClosureOperator.{v, u} Λ) (ModuleCat.{v} Λ)
    (fun M ↦ Submodule Λ M → Submodule Λ M) where
  coe c := c.cl
  coe_injective c₁ c₂ h := by cases c₁; cases c₂; congr

initialize_simps_projections ModuleClosureOperator (cl → apply)

/-- Simplifies the raw field `c.cl M N` to function application `c M N`. -/
@[simp, grind =]
theorem cl_apply (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ)
    (N : Submodule Λ M) : c.cl M N = c M N :=
  rfl

/-- Extensionality for `ModuleClosureOperator`: two closure operators coincide if they agree on all
modules and submodules. -/
@[ext]
theorem ext {c₁ c₂ : ModuleClosureOperator.{v, u} Λ}
    (h : ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M), c₁ M N = c₂ M N) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ fun M ↦ funext (h M)

/-- Extensivity in coerced application form: `N ≤ c M N`. -/
theorem le_apply (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ)
    (N : Submodule Λ M) : N ≤ c M N :=
  c.le_cl M N

/-- Monotonicity in coerced application form. -/
@[gcongr, mono]
theorem mono (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ)
    {N N' : Submodule Λ M} (h : N ≤ N') : c M N ≤ c M N' :=
  c.mono_cl M h

/-- Continuity in coerced application form. -/
theorem map_le (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (f : M ⟶ M') (N : Submodule Λ M) : (c M N).map f.hom ≤ c M' (N.map f.hom) :=
  c.map_cl_le f N

/-- Pointwise partial order on `ModuleClosureOperator.{v, u} Λ`. -/
instance instPartialOrder : PartialOrder (ModuleClosureOperator.{v, u} Λ) where
  le c₁ c₂ := ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M), c₁ M N ≤ c₂ M N
  le_refl c M N := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ M N := (h₁₂ M N).trans (h₂₃ M N)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun M N ↦ (h₁₂ M N).antisymm (h₂₁ M N)

/-- Definitional unfolding of the partial order on `ModuleClosureOperator`. -/
lemma le_def {c₁ c₂ : ModuleClosureOperator.{v, u} Λ} :
    (c₁ ≤ c₂) = ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M), c₁ M N ≤ c₂ M N :=
  rfl

/-- Characterization of the partial order on `ModuleClosureOperator`. -/
@[grind =]
lemma le_iff {c₁ c₂ : ModuleClosureOperator.{v, u} Λ} :
    c₁ ≤ c₂ ↔ ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M), c₁ M N ≤ c₂ M N :=
  Iff.rfl

/-- The discrete (identity) closure operator `⊥` sending `(M, N)` to `N`. -/
instance instBot : Bot (ModuleClosureOperator.{v, u} Λ) where
  bot :=
    { cl := fun _ N ↦ N
      le_cl := fun _ _ ↦ le_rfl
      mono_cl := fun _ _ _ h ↦ h
      map_cl_le := fun _ _ ↦ le_rfl }

/-- The indiscrete closure operator `⊤` sending `(M, N)` to `⊤`. -/
instance instTop : Top (ModuleClosureOperator.{v, u} Λ) where
  top :=
    { cl := fun _ _ ↦ ⊤
      le_cl := fun _ _ ↦ le_top
      mono_cl := fun _ _ _ _ ↦ le_rfl
      map_cl_le := fun _ _ ↦ le_top }

/-- `BoundedOrder` instance on `ModuleClosureOperator.{v, u} Λ`. -/
instance instBoundedOrder : BoundedOrder (ModuleClosureOperator.{v, u} Λ) where
  bot_le c M N := c.le_cl M N
  le_top _ _ _ := le_top

/-- Default inhabited instance via the discrete closure operator `⊥`. -/
instance instInhabited : Inhabited (ModuleClosureOperator.{v, u} Λ) :=
  ⟨⊥⟩

/-- Evaluation of the discrete (bottom) closure operator `⊥`: `⊥ M N = N`. -/
@[simp, grind =]
theorem bot_apply (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    (⊥ : ModuleClosureOperator.{v, u} Λ) M N = N :=
  rfl

/-- Evaluation of the indiscrete (top) closure operator `⊤`: `⊤ M N = ⊤`. -/
@[simp, grind =]
theorem top_apply (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    (⊤ : ModuleClosureOperator.{v, u} Λ) M N = ⊤ :=
  rfl

/-- Closure of the whole module `⊤` is always `⊤`. -/
@[simp, grind =]
theorem cl_top (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ) : c M ⊤ = ⊤ :=
  le_top.antisymm (c.le_cl M ⊤)

/-- Isomorphisms in `ModuleCat.{v} Λ` commute with every `ModuleClosureOperator`. -/
@[simp, grind =]
theorem map_iso_cl (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (e : M ≅ M') (N : Submodule Λ M) :
    (c M N).map e.hom.hom = c M' (N.map e.hom.hom) := by
  refine le_antisymm (c.map_le e.hom N) ?_
  have hinv := c.map_le e.inv (N.map e.hom.hom)
  have hN : (N.map e.hom.hom).map e.inv.hom = N := by
    rw [← Submodule.map_comp, ← ModuleCat.hom_comp, e.hom_inv_id, ModuleCat.hom_id,
      Submodule.map_id]
  rw [hN] at hinv
  have hmap := Submodule.map_mono (f := e.hom.hom) hinv
  have hC : ((c M' (N.map e.hom.hom)).map e.inv.hom).map e.hom.hom = c M' (N.map e.hom.hom) := by
    rw [← Submodule.map_comp, ← ModuleCat.hom_comp, e.inv_hom_id, ModuleCat.hom_id,
      Submodule.map_id]
  rwa [hC] at hmap

/-- Closure commutes with inverse images along module isomorphisms. -/
@[simp, grind =]
theorem cl_comap_iso (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (e : M ≅ M') (N' : Submodule Λ M') :
    c M (N'.comap e.hom.hom) = (c M' N').comap e.hom.hom := by
  have heq : ∀ K : Submodule Λ M', K.comap e.hom.hom = K.map e.inv.hom := fun K ↦ by
    ext x
    simp only [Submodule.mem_comap, Submodule.mem_map]
    refine ⟨fun hx ↦ ⟨e.hom x, hx, ?_⟩, ?_⟩
    · simp
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [heq N', heq (c M' N')]
  exact (c.map_iso_cl e.symm N').symm

/-- Continuity in contravariant (preimage) form: `c M (f⁻¹(N')) ≤ f⁻¹(c M' N')`. -/
theorem cl_comap_le (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (f : M ⟶ M') (N' : Submodule Λ M') :
    c M (N'.comap f.hom) ≤ (c M' N').comap f.hom := by
  rw [← Submodule.map_le_iff_le_comap]
  exact (c.map_cl_le f (N'.comap f.hom)).trans (c.mono_cl M' (Submodule.map_comap_le f.hom N'))

/-! ### Predicates on closure operators -/

/-- A submodule `N` of `M` is `c`-closed if `c M N = N`. -/
@[expose]
def IsClosedSubmodule (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ)
    (N : Submodule Λ M) : Prop :=
  c M N = N

/-- Definitional unfolding of `ModuleClosureOperator.IsClosedSubmodule`. -/
lemma isClosedSubmodule_def (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ)
    (N : Submodule Λ M) : c.IsClosedSubmodule M N = (c M N = N) :=
  rfl

/-- Characterization of `ModuleClosureOperator.IsClosedSubmodule`. -/
@[grind =]
lemma isClosedSubmodule_iff (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ)
    (N : Submodule Λ M) : c.IsClosedSubmodule M N ↔ c M N = N :=
  Iff.rfl

/-- A submodule `N` is `c`-closed iff `c M N ≤ N`. -/
lemma isClosedSubmodule_iff_le (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ)
    (N : Submodule Λ M) : c.IsClosedSubmodule M N ↔ c M N ≤ N :=
  ⟨fun h ↦ h.le, fun h ↦ h.antisymm (c.le_cl M N)⟩

/-- If `N` is `c`-closed in `M`, then `c M N = N`. -/
lemma IsClosedSubmodule.cl_eq {c : ModuleClosureOperator.{v, u} Λ} {M : ModuleCat.{v} Λ}
    {N : Submodule Λ M} (hN : c.IsClosedSubmodule M N) : c M N = N :=
  hN

/-- Every module `M` is `c`-closed as a submodule `⊤` of itself. -/
@[simp]
theorem isClosedSubmodule_top (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ) :
    c.IsClosedSubmodule M ⊤ :=
  c.cl_top M

/-- Every submodule is closed for the discrete closure operator `⊥`. -/
theorem isClosedSubmodule_bot_op (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    (⊥ : ModuleClosureOperator.{v, u} Λ).IsClosedSubmodule M N :=
  rfl

/-- Only `⊤` is closed for the indiscrete closure operator `⊤`. -/
@[simp]
theorem isClosedSubmodule_top_op_iff (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    (⊤ : ModuleClosureOperator.{v, u} Λ).IsClosedSubmodule M N ↔ N = ⊤ := by
  rw [isClosedSubmodule_iff, top_apply, eq_comm]

/-- A morphism `m : M ⟶ M'` is a `c`-closed monomorphism if `m` is a monomorphism and its range
is `c`-closed in `M'`. -/
@[expose]
def IsClosedHom (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (m : M ⟶ M') : Prop :=
  Mono m ∧ c M' (LinearMap.range m.hom) = LinearMap.range m.hom

/-- Definitional unfolding of `ModuleClosureOperator.IsClosedHom`. -/
lemma isClosedHom_def (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (m : M ⟶ M') :
    c.IsClosedHom m = (Mono m ∧ c M' (LinearMap.range m.hom) = LinearMap.range m.hom) :=
  rfl

/-- Characterization of `ModuleClosureOperator.IsClosedHom`. -/
@[grind =]
lemma isClosedHom_iff (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (m : M ⟶ M') :
    c.IsClosedHom m ↔ Mono m ∧ c M' (LinearMap.range m.hom) = LinearMap.range m.hom :=
  Iff.rfl

/-- A morphism `m` is `c`-closed iff it is a monomorphism with `c`-closed range. -/
lemma isClosedHom_iff_mono_and_isClosedSubmodule (c : ModuleClosureOperator.{v, u} Λ)
    {M M' : ModuleCat.{v} Λ} (m : M ⟶ M') :
    c.IsClosedHom m ↔ Mono m ∧ c.IsClosedSubmodule M' (LinearMap.range m.hom) :=
  Iff.rfl

/-- A `c`-closed monomorphism is a monomorphism. -/
lemma IsClosedHom.mono {c : ModuleClosureOperator.{v, u} Λ} {M M' : ModuleCat.{v} Λ}
    {m : M ⟶ M'} (hm : c.IsClosedHom m) : Mono m :=
  hm.1

/-- The range of a `c`-closed monomorphism is `c`-closed. -/
lemma IsClosedHom.cl_range {c : ModuleClosureOperator.{v, u} Λ} {M M' : ModuleCat.{v} Λ}
    {m : M ⟶ M'} (hm : c.IsClosedHom m) :
    c M' (LinearMap.range m.hom) = LinearMap.range m.hom :=
  hm.2

/-- A submodule inclusion `N → M` is a `c`-closed monomorphism iff `N` is `c`-closed in `M`. -/
@[simp]
theorem isClosedHom_subtype_iff (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ)
    (N : Submodule Λ M) :
    c.IsClosedHom (ModuleCat.ofHom N.subtype) ↔ c.IsClosedSubmodule M N := by
  rw [isClosedHom_iff, isClosedSubmodule_iff, ModuleCat.hom_ofHom, Submodule.range_subtype]
  exact and_iff_right inferInstance

/-- A morphism `e : M ⟶ M'` is `c`-dense if `c M' (LinearMap.range e.hom) = ⊤`. -/
@[expose]
def IsDense (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (e : M ⟶ M') : Prop :=
  c M' (LinearMap.range e.hom) = ⊤

/-- Definitional unfolding of `ModuleClosureOperator.IsDense`. -/
lemma isDense_def (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (e : M ⟶ M') : c.IsDense e = (c M' (LinearMap.range e.hom) = ⊤) :=
  rfl

/-- Characterization of `ModuleClosureOperator.IsDense`. -/
@[grind =]
lemma isDense_iff (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (e : M ⟶ M') : c.IsDense e ↔ c M' (LinearMap.range e.hom) = ⊤ :=
  Iff.rfl

/-- The closure of the range of a `c`-dense morphism is `⊤`. -/
lemma IsDense.cl_range {c : ModuleClosureOperator.{v, u} Λ} {M M' : ModuleCat.{v} Λ}
    {e : M ⟶ M'} (he : c.IsDense e) : c M' (LinearMap.range e.hom) = ⊤ :=
  he

/-- Every epimorphism is `c`-dense for any closure operator `c`. -/
theorem isDense_of_epi (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (e : M ⟶ M') [Epi e] : c.IsDense e := by
  rw [isDense_iff, ModuleCat.range_eq_top_of_epi e, cl_top]

/-- A closure operator `c` is idempotent if `c M (c M N) = c M N` for all `M` and `N`. -/
@[expose]
def IsIdempotent (c : ModuleClosureOperator.{v, u} Λ) : Prop :=
  ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M), c M (c M N) = c M N

/-- Definitional unfolding of `ModuleClosureOperator.IsIdempotent`. -/
lemma isIdempotent_def (c : ModuleClosureOperator.{v, u} Λ) :
    c.IsIdempotent = ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M), c M (c M N) = c M N :=
  rfl

/-- Characterization of `ModuleClosureOperator.IsIdempotent`. -/
@[grind =]
lemma isIdempotent_iff (c : ModuleClosureOperator.{v, u} Λ) :
    c.IsIdempotent ↔ ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M), c M (c M N) = c M N :=
  Iff.rfl

/-- A closure operator `c` is weakly hereditary if for every module `M` and submodule `N`, the
inclusion `N ↪ c M N` is `c`-dense. -/
@[expose]
def IsWeaklyHereditary (c : ModuleClosureOperator.{v, u} Λ) : Prop :=
  ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M),
    c.IsDense (ModuleCat.ofHom (Submodule.inclusion (c.le_cl M N)))

/-- Definitional unfolding of `ModuleClosureOperator.IsWeaklyHereditary`. -/
lemma isWeaklyHereditary_def (c : ModuleClosureOperator.{v, u} Λ) :
    c.IsWeaklyHereditary =
      ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M),
        c.IsDense (ModuleCat.ofHom (Submodule.inclusion (c.le_cl M N))) :=
  rfl

private lemma range_inclusion_eq_comap {M : ModuleCat.{v} Λ} {N K : Submodule Λ M}
    (h : N ≤ K) :
    LinearMap.range (Submodule.inclusion h) = N.comap K.subtype := by
  ext ⟨x, hx⟩
  simp only [LinearMap.mem_range, Submodule.inclusion_apply, Subtype.mk.injEq,
    Submodule.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨y, hyx⟩ ↦ hyx ▸ y.2, fun hxN ↦ ⟨⟨x, hxN⟩, rfl⟩⟩

/-- Weak heredity is equivalent to `N` having closure inside `c M N` equal to all of `c M N`,
expressed after mapping back into `M` along `(c M N).subtype`. -/
theorem isWeaklyHereditary_iff (c : ModuleClosureOperator.{v, u} Λ) :
    c.IsWeaklyHereditary ↔
      ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M),
        (c (ModuleCat.of Λ (c M N)) (N.comap (c M N).subtype)).map (c M N).subtype = c M N := by
  refine ⟨fun h M N ↦ ?_, fun h M N ↦ ?_⟩
  · have hd := h M N
    rw [isDense_iff, ModuleCat.hom_ofHom, range_inclusion_eq_comap, cl_apply] at hd
    rw [hd, ← LinearMap.range_eq_map, Submodule.range_subtype]
  · rw [isDense_iff, ModuleCat.hom_ofHom, range_inclusion_eq_comap]
    apply Submodule.map_injective_of_injective (c M N).injective_subtype
    change (c (ModuleCat.of Λ (c M N)) (N.comap (c M N).subtype)).map (c M N).subtype =
      (⊤ : Submodule Λ (c M N)).map (c M N).subtype
    rw [h M N, ← LinearMap.range_eq_map, Submodule.range_subtype]

/-- Under weak heredity, the inclusion `N ↪ c M N` is `c`-dense. -/
lemma IsWeaklyHereditary.dense_inclusion {c : ModuleClosureOperator.{v, u} Λ}
    (hc : c.IsWeaklyHereditary) (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    c.IsDense (ModuleCat.ofHom (Submodule.inclusion (c.le_cl M N))) :=
  hc M N

/-- Under weak heredity, `N.comap (c M N).subtype` is closed to `⊤` inside `c M N`. -/
theorem IsWeaklyHereditary.cl_comap_subtype {c : ModuleClosureOperator.{v, u} Λ}
    (hc : c.IsWeaklyHereditary) (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    c (ModuleCat.of Λ (c M N)) (N.comap (c M N).subtype) = ⊤ := by
  have hd := hc M N
  rwa [isDense_iff, ModuleCat.hom_ofHom, range_inclusion_eq_comap, cl_apply] at hd

/-- Under weak heredity, mapping the internal closure of `N` in `c M N` back to `M` gives
`c M N`. -/
theorem IsWeaklyHereditary.map_cl_comap_subtype {c : ModuleClosureOperator.{v, u} Λ}
    (hc : c.IsWeaklyHereditary) (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    (c (ModuleCat.of Λ (c M N)) (N.comap (c M N).subtype)).map (c M N).subtype = c M N :=
  (isWeaklyHereditary_iff c).mp hc M N

/-- A closure operator `c` is additive if it preserves binary joins of submodules:
`c M (N₁ ⊔ N₂) = c M N₁ ⊔ c M N₂`. -/
@[expose]
def IsAdditive (c : ModuleClosureOperator.{v, u} Λ) : Prop :=
  ∀ (M : ModuleCat.{v} Λ) (N₁ N₂ : Submodule Λ M), c M (N₁ ⊔ N₂) = c M N₁ ⊔ c M N₂

/-- Definitional unfolding of `ModuleClosureOperator.IsAdditive`. -/
lemma isAdditive_def (c : ModuleClosureOperator.{v, u} Λ) :
    c.IsAdditive =
      ∀ (M : ModuleCat.{v} Λ) (N₁ N₂ : Submodule Λ M), c M (N₁ ⊔ N₂) = c M N₁ ⊔ c M N₂ :=
  rfl

/-- Characterization of `ModuleClosureOperator.IsAdditive`. -/
@[grind =]
lemma isAdditive_iff (c : ModuleClosureOperator.{v, u} Λ) :
    c.IsAdditive ↔
      ∀ (M : ModuleCat.{v} Λ) (N₁ N₂ : Submodule Λ M), c M (N₁ ⊔ N₂) = c M N₁ ⊔ c M N₂ :=
  Iff.rfl

/-- An additive closure operator distributes over binary suprema of submodules. -/
theorem IsAdditive.cl_sup {c : ModuleClosureOperator.{v, u} Λ} (hc : c.IsAdditive)
    (M : ModuleCat.{v} Λ) (N₁ N₂ : Submodule Λ M) : c M (N₁ ⊔ N₂) = c M N₁ ⊔ c M N₂ :=
  hc M N₁ N₂

/-- The discrete closure operator `⊥` is idempotent. -/
theorem bot_isIdempotent : (⊥ : ModuleClosureOperator.{v, u} Λ).IsIdempotent :=
  fun _ _ ↦ rfl

/-- The discrete closure operator `⊥` is weakly hereditary. -/
theorem bot_isWeaklyHereditary : (⊥ : ModuleClosureOperator.{v, u} Λ).IsWeaklyHereditary := by
  rw [isWeaklyHereditary_iff]
  intro M N
  change (N.comap N.subtype).map N.subtype = N
  rw [Submodule.comap_subtype_self, ← LinearMap.range_eq_map, Submodule.range_subtype]

/-- The discrete closure operator `⊥` is additive. -/
theorem bot_isAdditive : (⊥ : ModuleClosureOperator.{v, u} Λ).IsAdditive :=
  fun _ _ _ ↦ rfl

/-- The indiscrete closure operator `⊤` is idempotent. -/
theorem top_isIdempotent : (⊤ : ModuleClosureOperator.{v, u} Λ).IsIdempotent :=
  fun _ _ ↦ rfl

/-- The indiscrete closure operator `⊤` is weakly hereditary. -/
theorem top_isWeaklyHereditary : (⊤ : ModuleClosureOperator.{v, u} Λ).IsWeaklyHereditary := by
  intro M N
  rw [isDense_iff, top_apply]

/-- The indiscrete closure operator `⊤` is additive. -/
theorem top_isAdditive : (⊤ : ModuleClosureOperator.{v, u} Λ).IsAdditive :=
  fun _ _ _ ↦ (sup_idem (⊤ : Submodule Λ _)).symm

/-! ### Bridge to Mathlib's `ClosureOperator` -/

/-- Every idempotent `ModuleClosureOperator` restricts on each module `M` to an order-theoretic
`ClosureOperator` on `Submodule Λ M`. -/
@[expose]
def toOrderClosureOperator (c : ModuleClosureOperator.{v, u} Λ) (hc : c.IsIdempotent)
    (M : ModuleCat.{v} Λ) : ClosureOperator (Submodule Λ M) where
  toFun N := c M N
  monotone' _ _ h := c.mono_cl M h
  le_closure' N := c.le_cl M N
  idempotent' N := hc M N
  IsClosed N := c.IsClosedSubmodule M N
  isClosed_iff := Iff.rfl

/-- Evaluating `(c.toOrderClosureOperator hc M)` at a submodule `N` yields `c M N`. -/
@[simp, grind =]
theorem toOrderClosureOperator_apply (c : ModuleClosureOperator.{v, u} Λ)
    (hc : c.IsIdempotent) (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    c.toOrderClosureOperator hc M N = c M N :=
  rfl

/-- A submodule is closed for `c.toOrderClosureOperator hc M` iff it is `c`-closed in `M`. -/
@[simp, grind =]
theorem toOrderClosureOperator_isClosed (c : ModuleClosureOperator.{v, u} Λ)
    (hc : c.IsIdempotent) (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    (c.toOrderClosureOperator hc M).IsClosed N ↔ c.IsClosedSubmodule M N :=
  Iff.rfl

/-! ### Core structural lemmas -/

/-- For an idempotent closure operator `c`, `c M (c M N) = c M N`. -/
@[simp, grind =]
theorem IsIdempotent.cl_cl {c : ModuleClosureOperator.{v, u} Λ} (hc : c.IsIdempotent)
    (M : ModuleCat.{v} Λ) (N : Submodule Λ M) : c M (c M N) = c M N :=
  hc M N

/-- For an idempotent closure operator `c`, `c M N` is always a `c`-closed submodule of `M`. -/
@[simp]
theorem IsIdempotent.isClosedSubmodule_cl {c : ModuleClosureOperator.{v, u} Λ}
    (hc : c.IsIdempotent) (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    c.IsClosedSubmodule M (c M N) :=
  hc M N

/-- For an idempotent closure operator `c`, `N ≤ c M K ↔ c M N ≤ c M K`. -/
theorem IsIdempotent.le_cl_iff {c : ModuleClosureOperator.{v, u} Λ} (hc : c.IsIdempotent)
    {M : ModuleCat.{v} Λ} {N K : Submodule Λ M} : N ≤ c M K ↔ c M N ≤ c M K :=
  (c.toOrderClosureOperator hc M).le_closure_iff

/-- Minimality of the closure among `c`-closed submodules containing `N`. -/
theorem IsIdempotent.cl_min {c : ModuleClosureOperator.{v, u} Λ} (hc : c.IsIdempotent)
    {M : ModuleCat.{v} Λ} {N K : Submodule Λ M} (hNK : N ≤ K)
    (hK : c.IsClosedSubmodule M K) : c M N ≤ K :=
  (c.toOrderClosureOperator hc M).closure_min hNK hK

/-- For an idempotent closure operator `c`, `c M N` is the infimum of all `c`-closed submodules
of `M` containing `N`. -/
theorem IsIdempotent.cl_eq_sInf {c : ModuleClosureOperator.{v, u} Λ} (hc : c.IsIdempotent)
    (M : ModuleCat.{v} Λ) (N : Submodule Λ M) :
    c M N = sInf { K : Submodule Λ M | N ≤ K ∧ c.IsClosedSubmodule M K } :=
  ((c.toOrderClosureOperator hc M).closure_isGLB N).sInf_eq.symm

/-- The inverse image of a `c`-closed submodule under any homomorphism is `c`-closed. -/
theorem IsClosedSubmodule.comap {c : ModuleClosureOperator.{v, u} Λ}
    {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') {N' : Submodule Λ M'}
    (hN' : c.IsClosedSubmodule M' N') : c.IsClosedSubmodule M (N'.comap f.hom) := by
  refine le_antisymm ?_ (c.le_apply M (N'.comap f.hom))
  calc
    c M (N'.comap f.hom) ≤ (c M' N').comap f.hom := c.cl_comap_le f N'
    _ = N'.comap f.hom := by rw [(isClosedSubmodule_iff c M' N').mp hN']

/-- Any intersection of `c`-closed submodules is `c`-closed. -/
theorem IsClosedSubmodule.sInf {c : ModuleClosureOperator.{v, u} Λ}
    {M : ModuleCat.{v} Λ} {S : Set (Submodule Λ M)}
    (hS : ∀ K ∈ S, c.IsClosedSubmodule M K) : c.IsClosedSubmodule M (InfSet.sInf S) := by
  refine le_antisymm (le_sInf fun K hK ↦ ?_) (c.le_apply M (InfSet.sInf S))
  calc
    c M (InfSet.sInf S) ≤ c M K := c.mono M (sInf_le hK)
    _ = K := hS K hK

/-- Any indexed intersection of `c`-closed submodules is `c`-closed. -/
theorem IsClosedSubmodule.iInf {c : ModuleClosureOperator.{v, u} Λ}
    {M : ModuleCat.{v} Λ} {ι : Sort*} {K : ι → Submodule Λ M}
    (hK : ∀ i, c.IsClosedSubmodule M (K i)) : c.IsClosedSubmodule M (⨅ i, K i) :=
  IsClosedSubmodule.sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hK i

/-- The binary intersection of two `c`-closed submodules is `c`-closed. -/
theorem IsClosedSubmodule.inf {c : ModuleClosureOperator.{v, u} Λ}
    {M : ModuleCat.{v} Λ} {K₁ K₂ : Submodule Λ M}
    (h₁ : c.IsClosedSubmodule M K₁) (h₂ : c.IsClosedSubmodule M K₂) :
    c.IsClosedSubmodule M (K₁ ⊓ K₂) := by
  rw [← sInf_pair]
  exact IsClosedSubmodule.sInf fun K hK ↦ by rcases hK with rfl | rfl <;> assumption

/-- The `MorphismProperty` of `c`-dense homomorphisms in `ModuleCat.{v} Λ`. -/
@[expose]
def denseMorphisms (c : ModuleClosureOperator.{v, u} Λ) :
    MorphismProperty (ModuleCat.{v} Λ) :=
  fun _ _ e ↦ c.IsDense e

/-- Characterization of membership in `c.denseMorphisms`. -/
@[simp, grind =]
lemma denseMorphisms_iff (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (e : M ⟶ M') : c.denseMorphisms e ↔ c.IsDense e :=
  Iff.rfl

/-- The `MorphismProperty` of `c`-closed monomorphisms in `ModuleCat.{v} Λ`. -/
@[expose]
def closedMonomorphisms (c : ModuleClosureOperator.{v, u} Λ) :
    MorphismProperty (ModuleCat.{v} Λ) :=
  fun _ _ m ↦ c.IsClosedHom m

/-- Characterization of membership in `c.closedMonomorphisms`. -/
@[simp, grind =]
lemma closedMonomorphisms_iff (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (m : M ⟶ M') : c.closedMonomorphisms m ↔ c.IsClosedHom m :=
  Iff.rfl

/-- Every identity morphism is `c`-dense. -/
theorem IsDense.id (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ) :
    c.IsDense (𝟙 M) :=
  c.isDense_of_epi (𝟙 M)

/-- Every isomorphism is `c`-dense. -/
theorem IsDense.of_isIso (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (e : M ⟶ M') [IsIso e] : c.IsDense e :=
  c.isDense_of_epi e

/-- Precomposition with an isomorphism preserves `c`-density. -/
theorem IsDense.precomp_iso {c : ModuleClosureOperator.{v, u} Λ}
    {M₀ M M' : ModuleCat.{v} Λ} (e : M₀ ⟶ M) [IsIso e] {f : M ⟶ M'}
    (hf : c.IsDense f) : c.IsDense (e ≫ f) := by
  rw [isDense_iff, ModuleCat.hom_comp, LinearMap.range_comp,
    ModuleCat.range_eq_top_of_epi e, ← LinearMap.range_eq_map]
  exact hf

/-- Postcomposition with an isomorphism preserves `c`-density. -/
theorem IsDense.postcomp_iso {c : ModuleClosureOperator.{v, u} Λ}
    {M M' M'' : ModuleCat.{v} Λ} {f : M ⟶ M'} (e : M' ⟶ M'') [IsIso e]
    (hf : c.IsDense f) : c.IsDense (f ≫ e) := by
  rw [isDense_iff, ModuleCat.hom_comp, LinearMap.range_comp]
  have he : e = (asIso e).hom := rfl
  rw [he, ← c.map_iso_cl (asIso e) (LinearMap.range f.hom), hf,
    ← LinearMap.range_eq_map, ModuleCat.range_eq_top_of_epi (asIso e).hom]

/-- The class of `c`-dense homomorphisms respects isomorphisms in `ModuleCat.{v} Λ`. -/
theorem IsDense.respectsIso (c : ModuleClosureOperator.{v, u} Λ) :
    c.denseMorphisms.RespectsIso where
  precomp e (_ : IsIso e) _ hf := IsDense.precomp_iso e hf
  postcomp e (_ : IsIso e) _ hf := IsDense.postcomp_iso e hf

/-- `RespectsIso` instance for `c.denseMorphisms`. -/
@[expose]
instance instRespectsIsoDenseMorphisms (c : ModuleClosureOperator.{v, u} Λ) :
    c.denseMorphisms.RespectsIso :=
  IsDense.respectsIso c

/-- Precomposing with an isomorphism preserves `c`-density (iff version). -/
@[simp]
theorem isDense_precomp_iso_iff (c : ModuleClosureOperator.{v, u} Λ)
    {M₀ M M' : ModuleCat.{v} Λ} (e : M₀ ⟶ M) [IsIso e] (f : M ⟶ M') :
    c.IsDense (e ≫ f) ↔ c.IsDense f :=
  c.denseMorphisms.cancel_left_of_respectsIso e f

/-- Postcomposing with an isomorphism preserves `c`-density (iff version). -/
@[simp]
theorem isDense_postcomp_iso_iff (c : ModuleClosureOperator.{v, u} Λ)
    {M M' M'' : ModuleCat.{v} Λ} (f : M ⟶ M') (e : M' ⟶ M'') [IsIso e] :
    c.IsDense (f ≫ e) ↔ c.IsDense f :=
  c.denseMorphisms.cancel_right_of_respectsIso f e

/-- Every identity morphism is a `c`-closed monomorphism. -/
theorem IsClosedHom.id (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ) :
    c.IsClosedHom (𝟙 M) := by
  refine ⟨inferInstance, ?_⟩
  rw [ModuleCat.hom_id, LinearMap.range_id, c.cl_top]

/-- Every isomorphism is a `c`-closed monomorphism. -/
theorem IsClosedHom.of_isIso (c : ModuleClosureOperator.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (e : M ⟶ M') [IsIso e] : c.IsClosedHom e := by
  refine ⟨inferInstance, ?_⟩
  rw [ModuleCat.range_eq_top_of_epi e, c.cl_top]

/-- Precomposition with an isomorphism preserves `c`-closed monomorphisms. -/
theorem IsClosedHom.precomp_iso {c : ModuleClosureOperator.{v, u} Λ}
    {M₀ M M' : ModuleCat.{v} Λ} (e : M₀ ⟶ M) [IsIso e] {m : M ⟶ M'}
    (hm : c.IsClosedHom m) : c.IsClosedHom (e ≫ m) := by
  have : Mono m := hm.1
  refine ⟨mono_comp e m, ?_⟩
  rw [ModuleCat.hom_comp, LinearMap.range_comp, ModuleCat.range_eq_top_of_epi e,
    ← LinearMap.range_eq_map]
  exact hm.2

/-- Postcomposition with an isomorphism preserves `c`-closed monomorphisms. -/
theorem IsClosedHom.postcomp_iso {c : ModuleClosureOperator.{v, u} Λ}
    {M M' M'' : ModuleCat.{v} Λ} {m : M ⟶ M'} (e : M' ⟶ M'') [IsIso e]
    (hm : c.IsClosedHom m) : c.IsClosedHom (m ≫ e) := by
  have : Mono m := hm.1
  refine ⟨mono_comp m e, ?_⟩
  rw [ModuleCat.hom_comp, LinearMap.range_comp]
  have he : e = (asIso e).hom := rfl
  rw [he, ← c.map_iso_cl (asIso e) (LinearMap.range m.hom), hm.2]

/-- The class of `c`-closed monomorphisms respects isomorphisms in `ModuleCat.{v} Λ`. -/
theorem IsClosedHom.respectsIso (c : ModuleClosureOperator.{v, u} Λ) :
    c.closedMonomorphisms.RespectsIso where
  precomp e (_ : IsIso e) _ hm := IsClosedHom.precomp_iso e hm
  postcomp e (_ : IsIso e) _ hm := IsClosedHom.postcomp_iso e hm

/-- `RespectsIso` instance for `c.closedMonomorphisms`. -/
@[expose]
instance instRespectsIsoClosedMonomorphisms (c : ModuleClosureOperator.{v, u} Λ) :
    c.closedMonomorphisms.RespectsIso :=
  IsClosedHom.respectsIso c

/-- Precomposing with an isomorphism preserves `c`-closed monomorphisms (iff version). -/
@[simp]
theorem isClosedHom_precomp_iso_iff (c : ModuleClosureOperator.{v, u} Λ)
    {M₀ M M' : ModuleCat.{v} Λ} (e : M₀ ⟶ M) [IsIso e] (m : M ⟶ M') :
    c.IsClosedHom (e ≫ m) ↔ c.IsClosedHom m :=
  c.closedMonomorphisms.cancel_left_of_respectsIso e m

/-- Postcomposing with an isomorphism preserves `c`-closed monomorphisms (iff version). -/
@[simp]
theorem isClosedHom_postcomp_iso_iff (c : ModuleClosureOperator.{v, u} Λ)
    {M M' M'' : ModuleCat.{v} Λ} (m : M ⟶ M') (e : M' ⟶ M'') [IsIso e] :
    c.IsClosedHom (m ≫ e) ↔ c.IsClosedHom m :=
  c.closedMonomorphisms.cancel_right_of_respectsIso m e

/-- Composition of `c`-dense homomorphisms is `c`-dense when `c` is idempotent. -/
theorem IsDense.comp {c : ModuleClosureOperator.{v, u} Λ} {M₁ M₂ M₃ : ModuleCat.{v} Λ}
    {e₁ : M₁ ⟶ M₂} {e₂ : M₂ ⟶ M₃} (he₁ : c.IsDense e₁) (he₂ : c.IsDense e₂)
    (hc : c.IsIdempotent) : c.IsDense (e₁ ≫ e₂) := by
  rw [isDense_iff] at he₁ he₂ ⊢
  refine le_top.antisymm ?_
  have hle : LinearMap.range e₂.hom ≤ c M₃ (LinearMap.range (e₁ ≫ e₂).hom) := by
    calc
      LinearMap.range e₂.hom = (⊤ : Submodule Λ M₂).map e₂.hom := LinearMap.range_eq_map e₂.hom
      _ = (c M₂ (LinearMap.range e₁.hom)).map e₂.hom := by rw [he₁]
      _ ≤ c M₃ ((LinearMap.range e₁.hom).map e₂.hom) := c.map_cl_le e₂ (LinearMap.range e₁.hom)
      _ = c M₃ (LinearMap.range (e₁ ≫ e₂).hom) := by
        rw [ModuleCat.hom_comp, LinearMap.range_comp]
  calc
    ⊤ = c M₃ (LinearMap.range e₂.hom) := he₂.symm
    _ ≤ c M₃ (c M₃ (LinearMap.range (e₁ ≫ e₂).hom)) := c.mono_cl M₃ hle
    _ = c M₃ (LinearMap.range (e₁ ≫ e₂).hom) := hc M₃ _

/-- For an idempotent closure operator `c`, `c.denseMorphisms` is closed under identities and
composition. -/
theorem IsIdempotent.denseMorphisms_isMultiplicative {c : ModuleClosureOperator.{v, u} Λ}
    (hc : c.IsIdempotent) : c.denseMorphisms.IsMultiplicative where
  id_mem := IsDense.id c
  comp_mem _ _ hf hg := IsDense.comp hf hg hc

/-- Composition of `c`-closed monomorphisms is a `c`-closed monomorphism when `c` is weakly
hereditary. -/
theorem IsClosedHom.comp {c : ModuleClosureOperator.{v, u} Λ} {M₁ M₂ M₃ : ModuleCat.{v} Λ}
    {m₁ : M₁ ⟶ M₂} {m₂ : M₂ ⟶ M₃} (hm₁ : c.IsClosedHom m₁) (hm₂ : c.IsClosedHom m₂)
    (hc : c.IsWeaklyHereditary) : c.IsClosedHom (m₁ ≫ m₂) := by
  have : Mono m₁ := hm₁.1
  have : Mono m₂ := hm₂.1
  refine ⟨mono_comp m₁ m₂, le_antisymm ?_ (c.le_cl M₃ _)⟩
  let K : Submodule Λ M₃ := LinearMap.range (m₁ ≫ m₂).hom
  let R₂ : Submodule Λ M₃ := LinearMap.range m₂.hom
  let C : Submodule Λ M₃ := c M₃ K
  change C ≤ K
  have hKR₂ : K ≤ R₂ := by
    dsimp only [K, R₂]
    rw [ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range m₁.hom m₂.hom
  have hCR₂ : C ≤ R₂ := (c.mono M₃ hKR₂).trans hm₂.2.le
  have hm₂inj : Function.Injective m₂.hom := (ModuleCat.mono_iff_injective m₂).mp hm₂.1
  let e₂ : M₂ ≅ ModuleCat.of Λ R₂ := (LinearEquiv.ofInjective m₂.hom hm₂inj).toModuleIso
  have hmap_e₂ : (LinearMap.range m₁.hom).map e₂.hom.hom = K.comap R₂.subtype := by
    apply Submodule.map_injective_of_injective R₂.injective_subtype
    rw [← Submodule.map_comp, Submodule.map_comap_eq_self (by simpa [R₂] using hKR₂)]
    have hcomp : R₂.subtype.comp e₂.hom.hom = m₂.hom := by
      ext x
      rfl
    rw [hcomp, ← LinearMap.range_comp, ← ModuleCat.hom_comp]
  have hK_closed_R₂ : c (ModuleCat.of Λ R₂) (K.comap R₂.subtype) = K.comap R₂.subtype := by
    rw [← hmap_e₂, ← c.map_iso_cl e₂ (LinearMap.range m₁.hom), hm₁.2]
  have hcomap_map :
      (K.comap C.subtype).map (Submodule.inclusion hCR₂) = K.comap R₂.subtype := by
    ext ⟨x, hxR₂⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.inclusion_apply,
      Submodule.coe_subtype, Subtype.mk.injEq]
    refine ⟨?_, fun hxK ↦ ⟨⟨x, c.le_apply M₃ K hxK⟩, hxK, rfl⟩⟩
    rintro ⟨⟨y, hyC⟩, hyK, rfl⟩
    exact hyK
  have hincl := c.map_le (ModuleCat.ofHom (Submodule.inclusion hCR₂)) (K.comap C.subtype)
  rw [ModuleCat.hom_ofHom, hcomap_map, hK_closed_R₂] at hincl
  have hmap := Submodule.map_mono (f := R₂.subtype) hincl
  rw [← Submodule.map_comp, Submodule.subtype_comp_inclusion C R₂ hCR₂,
    hc.map_cl_comap_subtype M₃ K] at hmap
  exact hmap.trans (Submodule.map_comap_le R₂.subtype K)

/-- For a weakly hereditary closure operator `c`, `c.closedMonomorphisms` is closed under
identities and composition. -/
theorem IsWeaklyHereditary.closedMonomorphisms_isMultiplicative
    {c : ModuleClosureOperator.{v, u} Λ} (hc : c.IsWeaklyHereditary) :
    c.closedMonomorphisms.IsMultiplicative where
  id_mem := IsClosedHom.id c
  comp_mem _ _ hf hg := IsClosedHom.comp hf hg hc

end ModuleClosureOperator

end ClosureOperator

/-! ### Concrete non-trivial witness on `ModuleCat ℤ` -/

section IntTorsionWitness

/-- The torsion submodule of a `ℤ`-module `M : ModuleCat.{v} ℤ`. -/
@[expose]
def intTorsionSubmodule (M : ModuleCat.{v} ℤ) : Submodule ℤ M :=
  Submodule.torsion ℤ M

/-- Definitional unfolding of `intTorsionSubmodule`. -/
lemma intTorsionSubmodule_def (M : ModuleCat.{v} ℤ) :
    intTorsionSubmodule M = Submodule.torsion ℤ M :=
  rfl

private lemma int_smul_eq_zsmul' (M : ModuleCat.{v} ℤ) (n : ℤ) (x : M) :
    @HSMul.hSMul ℤ M M (@instHSMul ℤ M
      (@DistribMulAction.toDistribSMul ℤ M _ _
        (@Module.toDistribMulAction ℤ M _ _ M.isModule)).toSMul)
      n x = n • x :=
  congrArg (fun m : Module ℤ M ↦
    @HSMul.hSMul ℤ M M (@instHSMul ℤ M
      (@DistribMulAction.toDistribSMul ℤ M _ _ (@Module.toDistribMulAction ℤ M _ _ m)).toSMul)
      n x) (Subsingleton.elim M.isModule (AddCommGroup.toIntModule M))

/-- Element membership in `intTorsionSubmodule`. -/
@[simp, grind =]
theorem mem_intTorsionSubmodule_iff (M : ModuleCat.{v} ℤ) (x : M) :
    x ∈ intTorsionSubmodule M ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  rw [intTorsionSubmodule_def, Submodule.mem_torsion_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨(a : ℤ), nonZeroDivisors.coe_ne_zero a,
    (int_smul_eq_zsmul' M (a : ℤ) x).symm.trans ha⟩, ?_⟩
  rintro ⟨n, hn, hnx⟩
  exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, (int_smul_eq_zsmul' M n x).trans hnx⟩

/-- Homomorphisms of `ℤ`-modules preserve `intTorsionSubmodule`. -/
theorem map_intTorsionSubmodule_le {M M' : ModuleCat.{v} ℤ} (f : M ⟶ M') :
    (intTorsionSubmodule M).map f.hom ≤ intTorsionSubmodule M' := by
  rintro y ⟨x, hx, rfl⟩
  change x ∈ intTorsionSubmodule M at hx
  rw [mem_intTorsionSubmodule_iff] at hx ⊢
  obtain ⟨n, hn, hnx⟩ := hx
  exact ⟨n, hn, by rw [← map_zsmul f.hom, hnx, map_zero]⟩

/-- The torsion closure operator on `ModuleCat.{v} ℤ` sending a submodule `N ≤ M` to
`N ⊔ intTorsionSubmodule M`. -/
@[expose]
def intTorsionClosure : ModuleClosureOperator.{v} ℤ where
  cl M N := N ⊔ intTorsionSubmodule M
  le_cl _ _ := le_sup_left
  mono_cl _ _ _ h := sup_le_sup_right h _
  map_cl_le f N := by
    rw [Submodule.map_sup]
    exact sup_le_sup_left (map_intTorsionSubmodule_le f) _

/-- Evaluation of `intTorsionClosure`. -/
@[simp, grind =]
theorem intTorsionClosure_apply (M : ModuleCat.{v} ℤ) (N : Submodule ℤ M) :
    intTorsionClosure M N = N ⊔ intTorsionSubmodule M :=
  rfl

/-- `intTorsionClosure` is idempotent. -/
theorem intTorsionClosure_isIdempotent : intTorsionClosure.{v}.IsIdempotent := by
  intro M N
  simp only [intTorsionClosure_apply, sup_assoc, sup_idem]

/-- `intTorsionClosure` is weakly hereditary. -/
theorem intTorsionClosure_isWeaklyHereditary : intTorsionClosure.{v}.IsWeaklyHereditary := by
  intro M N
  rw [ModuleClosureOperator.isDense_iff]
  apply eq_top_iff.mpr
  rintro ⟨x, hx⟩ _
  have hx' : x ∈ N ⊔ intTorsionSubmodule M := hx
  rcases Submodule.mem_sup.mp hx' with ⟨y, hyN, z, hzT, hyz⟩
  have hsum :
      (⟨x, hx⟩ : intTorsionClosure.cl M N) =
        ⟨y, Submodule.mem_sup_left hyN⟩ + ⟨z, Submodule.mem_sup_right hzT⟩ :=
    Subtype.ext hyz.symm
  rw [hsum, intTorsionClosure_apply]
  refine @Submodule.add_mem_sup ℤ _ _ _ (intTorsionClosure.cl M N).module _ _ _ _ ?_ ?_
  · exact ⟨⟨y, hyN⟩, rfl⟩
  · rw [mem_intTorsionSubmodule_iff] at hzT
    obtain ⟨n, hn, hnz⟩ := hzT
    exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩,
      Subtype.ext ((int_smul_eq_zsmul' M n z).trans hnz)⟩

/-- `intTorsionClosure` is additive. -/
theorem intTorsionClosure_isAdditive : intTorsionClosure.{v}.IsAdditive := by
  intro M N₁ N₂
  simp only [intTorsionClosure_apply, sup_sup_sup_comm, sup_idem]

/-- `intTorsionClosure` is distinct from the discrete closure operator `⊥`. -/
theorem intTorsionClosure_ne_bot : intTorsionClosure.{v} ≠ ⊥ := by
  intro h
  let M : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} (ZMod 2))
  have hM := congr_fun (DFunLike.congr_fun h M) ⊥
  rw [intTorsionClosure_apply, ModuleClosureOperator.bot_apply, bot_sup_eq] at hM
  have hx : (ULift.up (1 : ZMod 2) : M) ∈ intTorsionSubmodule M := by
    rw [mem_intTorsionSubmodule_iff]
    refine ⟨2, by decide, ?_⟩
    apply ULift.ext
    change (2 : ℤ) • (1 : ZMod 2) = 0
    decide
  rw [hM, Submodule.mem_bot] at hx
  have h1 : (1 : ZMod 2) = 0 := congrArg ULift.down hx
  exact one_ne_zero h1

/-- `intTorsionClosure` is distinct from the indiscrete closure operator `⊤`. -/
theorem intTorsionClosure_ne_top : intTorsionClosure.{v} ≠ ⊤ := by
  intro h
  let M : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} ℤ)
  have hM := congr_fun (DFunLike.congr_fun h M) ⊥
  rw [intTorsionClosure_apply, ModuleClosureOperator.top_apply, bot_sup_eq] at hM
  have hx : (ULift.up (1 : ℤ) : M) ∈ (⊤ : Submodule ℤ M) := Submodule.mem_top
  rw [← hM, mem_intTorsionSubmodule_iff] at hx
  obtain ⟨n, hn, hnx⟩ := hx
  have h1 : n • (1 : ℤ) = 0 := congrArg ULift.down hnx
  rw [smul_eq_mul, mul_one] at h1
  exact hn h1

end IntTorsionWitness

end Papers.arxiv_2610_34969
