module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dali Zangurashvili, "Idempotent radicals and factorization systems", arXiv:2610.34969,
https://arxiv.org/abs/2610.34969. Original paper copyright (c) 2026 Dali Zangurashvili,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2610_34969.ClosureOperators
public import Papers.arxiv_2610_34969.FactorizationSystems

/-!
# Correspondence Between Closure Operators and Factorization Systems on `ModuleCat`

Formalization of Section 2.4 ("Closure operators and factorization systems") of Dali
Zangurashvili, "Idempotent radicals and factorization systems" (`arXiv:2610.34969`).

We construct the mutually inverse order-reversing bijection between idempotent, weakly hereditary
Dikranjan–Tholen closure operators on `ModuleCat.{v} Λ` (for an arbitrary associative ring `Λ` with
unity) and orthogonal factorization systems `(E, M)` on `ModuleCat.{v} Λ` satisfying
`M ≤ monomorphisms (ModuleCat.{v} Λ)`.

## Main declarations

- `ModuleClosureOperator.closureFactorizationData`: explicit
  `(c.denseMorphisms, c.closedMonomorphisms)`-factorization of any morphism `f : M ⟶ M'` through
  `c M' (LinearMap.range f.hom)` as `(e ≫ j) ≫ p` for an idempotent, weakly hereditary closure
  operator `c`.
- `ModuleClosureOperator.hasUniqueLiftingProperty_of_isDense_of_isClosedHom`: unique
  diagonal lifting of any `c`-dense homomorphism against any `c`-closed monomorphism.
- `ModuleClosureOperator.isOrthogonalFactorization_dense_closed`,
  `ModuleClosureOperator.toOrthFactorization`: orthogonal factorization system `G(c)`
  consisting of `c`-dense homomorphisms and `c`-closed monomorphisms, with right class contained in
  `monomorphisms (ModuleCat.{v} Λ)`.
- `closureOfOrthFactorization`,
  `closureOfOrthFactorization_eq_range`,
  `closureOfOrthFactorization_isIdempotent`,
  `closureOfOrthFactorization_isWeaklyHereditary`,
  `isClosedSubmodule_closureOfOrthFactorization_iff`,
  `isClosedHom_closureOfOrthFactorization_iff`,
  `isDense_closureOfOrthFactorization_iff`: inverse construction `G⁻¹` sending an
  orthogonal factorization system `(E, M)` with `M ≤ monomorphisms` to an idempotent, weakly
  hereditary closure operator whose closed monomorphisms recover `M` and whose dense morphisms
  recover `E`.
- `closureOrderIsoOrthFactorization`: mutually inverse order-reversing bijection
  between `{ c : ModuleClosureOperator.{v, u} Λ // c.IsIdempotent ∧ c.IsWeaklyHereditary }` and
  `({ fs : OrthFactorization (ModuleCat.{v} Λ) // fs.right ≤ monomorphisms (ModuleCat.{v} Λ) })ᵒᵈ`.
- `closureOrderIsoOrthFactorization_bot`,
  `closureOrderIsoOrthFactorization_top`,
  `intTorsionOrthFactorization`,
  `intTorsionOrthFactorization_strictly_intermediate`,
  `intTorsionOrthFactorization_witnesses`: canonical endpoint evaluations
  (`⊥ ↔ epiMonoOrthFactorization` and `⊤ ↔ ⊥`) and concrete witness on `ModuleCat.{v} ℤ` via
  `intTorsionClosure`, yielding a strictly intermediate orthogonal factorization system.

## Source correspondence

Read against `Idempotent_radicals3.tex`, Section 2.4 (lines
223–235):

- Lines 223–224 (factorization system `G(c)`):
  `ModuleClosureOperator.hasUniqueLiftingProperty_of_isDense_of_isClosedHom`,
  `ModuleClosureOperator.isOrthogonalFactorization_dense_closed`,
  `ModuleClosureOperator.toOrthFactorization`.
- Lines 225–229, Eq. (2.7) (explicit `(c.denseMorphisms, c.closedMonomorphisms)`-factorization):
  `ModuleClosureOperator.closureFactorizationData`.
- Line 232 (inverse closure operator from `(E, M)` with `M ≤ monomorphisms`):
  `closureOfOrthFactorization`, `closureOfOrthFactorization_eq_range`,
  `closureOfOrthFactorization_isIdempotent`,
  `closureOfOrthFactorization_isWeaklyHereditary`,
  `isClosedSubmodule_closureOfOrthFactorization_iff`,
  `isClosedHom_closureOfOrthFactorization_iff`,
  `isDense_closureOfOrthFactorization_iff`.
- Line 234 (mutually inverse bijections): `closureOrderIsoOrthFactorization`.
-/

public section

universe v u

namespace Papers.arxiv_2610_34969

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

section ClosureToFactorization

variable {Λ : Type u} [Ring Λ]

namespace ModuleClosureOperator

/-- Explicit `(c.denseMorphisms, c.closedMonomorphisms)`-factorization of `f : M ⟶ M'` for an
idempotent, weakly hereditary closure operator `c`, factoring `f` through
`c M' (LinearMap.range f.hom)` as the composition of the epimorphism onto `LinearMap.range f.hom`,
the `c`-dense inclusion `LinearMap.range f.hom ↪ c M' (LinearMap.range f.hom)`, and the
`c`-closed monomorphism `c M' (LinearMap.range f.hom) ↪ M'`. -/
@[expose]
def closureFactorizationData (c : ModuleClosureOperator.{v, u} Λ)
    (hc_idem : c.IsIdempotent) (hc_wh : c.IsWeaklyHereditary)
    {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    MapFactorizationData c.denseMorphisms c.closedMonomorphisms f where
  Z := ModuleCat.of Λ (c M' (LinearMap.range f.hom))
  i := ModuleCat.ofHom
    (f.hom.codRestrict (c M' (LinearMap.range f.hom)) fun x ↦
      c.le_apply M' (LinearMap.range f.hom) (LinearMap.mem_range_self f.hom x))
  p := ModuleCat.ofHom (c M' (LinearMap.range f.hom)).subtype
  fac := by
    ext x
    rfl
  hi := by
    rw [c.denseMorphisms_iff]
    let e : M ⟶ ModuleCat.of Λ (LinearMap.range f.hom) := ModuleCat.ofHom f.hom.rangeRestrict
    let j : ModuleCat.of Λ (LinearMap.range f.hom) ⟶
        ModuleCat.of Λ (c M' (LinearMap.range f.hom)) :=
      ModuleCat.ofHom (Submodule.inclusion (c.le_cl M' (LinearMap.range f.hom)))
    have hcomp : e ≫ j = ModuleCat.ofHom
        (f.hom.codRestrict (c M' (LinearMap.range f.hom)) fun x ↦
          c.le_apply M' (LinearMap.range f.hom) (LinearMap.mem_range_self f.hom x)) := by
      ext x
      rfl
    have : Epi e :=
      (ModuleCat.epi_iff_surjective e).mpr f.hom.surjective_rangeRestrict
    have he : c.IsDense e := c.isDense_of_epi e
    have hj : c.IsDense j := hc_wh.dense_inclusion M' (LinearMap.range f.hom)
    rw [← hcomp]
    exact IsDense.comp he hj hc_idem
  hp := by
    rw [c.closedMonomorphisms_iff, c.isClosedHom_subtype_iff]
    exact hc_idem.isClosedSubmodule_cl M' (LinearMap.range f.hom)

/-- The intermediate object of `c.closureFactorizationData hc_idem hc_wh f` is
`ModuleCat.of Λ (c M' (LinearMap.range f.hom))`. -/
@[simp, grind =]
theorem closureFactorizationData_Z (c : ModuleClosureOperator.{v, u} Λ)
    (hc_idem : c.IsIdempotent) (hc_wh : c.IsWeaklyHereditary)
    {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    (c.closureFactorizationData hc_idem hc_wh f).Z =
      ModuleCat.of Λ (c M' (LinearMap.range f.hom)) :=
  rfl

/-- The left factor of `c.closureFactorizationData hc_idem hc_wh f` is the corestriction of
`f.hom` to `c M' (LinearMap.range f.hom)`. -/
@[simp, grind =]
theorem closureFactorizationData_i (c : ModuleClosureOperator.{v, u} Λ)
    (hc_idem : c.IsIdempotent) (hc_wh : c.IsWeaklyHereditary)
    {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    (c.closureFactorizationData hc_idem hc_wh f).i =
      ModuleCat.ofHom
        (f.hom.codRestrict (c M' (LinearMap.range f.hom)) fun x ↦
          c.le_apply M' (LinearMap.range f.hom) (LinearMap.mem_range_self f.hom x)) :=
  rfl

/-- The right factor of `c.closureFactorizationData hc_idem hc_wh f` is the submodule inclusion
of `c M' (LinearMap.range f.hom)` into `M'`. -/
@[simp, grind =]
theorem closureFactorizationData_p (c : ModuleClosureOperator.{v, u} Λ)
    (hc_idem : c.IsIdempotent) (hc_wh : c.IsWeaklyHereditary)
    {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    (c.closureFactorizationData hc_idem hc_wh f).p =
      ModuleCat.ofHom (c M' (LinearMap.range f.hom)).subtype :=
  rfl

/-- For any closure operator `c`, every `c`-dense homomorphism has the unique left lifting
property against every `c`-closed monomorphism. -/
theorem hasUniqueLiftingProperty_of_isDense_of_isClosedHom
    {c : ModuleClosureOperator.{v, u} Λ} {A B X Y : ModuleCat.{v} Λ}
    {e : A ⟶ B} {m : X ⟶ Y} (he : c.IsDense e) (hm : c.IsClosedHom m) :
    HasUniqueLiftingProperty e m := by
  rw [hasUniqueLiftingProperty_iff]
  intro u v huv
  have hmem : ∀ b : B, v b ∈ LinearMap.range m.hom := by
    have hle : LinearMap.range v.hom ≤ LinearMap.range m.hom := by
      calc
        LinearMap.range v.hom = (⊤ : Submodule Λ B).map v.hom :=
          LinearMap.range_eq_map v.hom
        _ = (c B (LinearMap.range e.hom)).map v.hom := by rw [he.cl_range]
        _ ≤ c Y ((LinearMap.range e.hom).map v.hom) :=
          c.map_le v (LinearMap.range e.hom)
        _ = c Y (LinearMap.range (e ≫ v).hom) := by
          rw [ModuleCat.hom_comp, LinearMap.range_comp]
        _ = c Y (LinearMap.range (u ≫ m).hom) := by rw [huv]
        _ ≤ c Y (LinearMap.range m.hom) := by
          rw [ModuleCat.hom_comp]
          exact c.mono Y (LinearMap.range_comp_le_range u.hom m.hom)
        _ = LinearMap.range m.hom := hm.cl_range
    intro b
    exact hle (LinearMap.mem_range_self v.hom b)
  have hm_mono : Mono m := hm.mono
  have hm_inj : Function.Injective m.hom := (ModuleCat.mono_iff_injective m).mp hm_mono
  let em : X ≃ₗ[Λ] LinearMap.range m.hom := LinearEquiv.ofInjective m.hom hm_inj
  let δ : B ⟶ X :=
    ModuleCat.ofHom (em.symm.toLinearMap.comp (v.hom.codRestrict (LinearMap.range m.hom) hmem))
  have hδ_right : δ ≫ m = v := by
    ext b
    change m.hom (em.symm (v.hom.codRestrict (LinearMap.range m.hom) hmem b)) = v b
    have happ : em (em.symm (v.hom.codRestrict (LinearMap.range m.hom) hmem b)) =
        v.hom.codRestrict (LinearMap.range m.hom) hmem b :=
      em.apply_symm_apply _
    exact congrArg Subtype.val happ
  have hδ_left : e ≫ δ = u := by
    apply (cancel_mono m).mp
    rw [Category.assoc, hδ_right, huv]
  refine ⟨δ, ⟨hδ_left, hδ_right⟩, fun δ' ⟨_, hδ'_right⟩ ↦ ?_⟩
  exact (cancel_mono m).mp (hδ'_right.trans hδ_right.symm)

/-- For an idempotent, weakly hereditary closure operator `c`, `(c.denseMorphisms,
c.closedMonomorphisms)` is an orthogonal factorization system on `ModuleCat.{v} Λ`. -/
theorem isOrthogonalFactorization_dense_closed (c : ModuleClosureOperator.{v, u} Λ)
    (hc_idem : c.IsIdempotent) (hc_wh : c.IsWeaklyHereditary) :
    IsOrthogonalFactorization c.denseMorphisms c.closedMonomorphisms := by
  have : HasFactorization c.denseMorphisms c.closedMonomorphisms :=
    ⟨fun f ↦ ⟨c.closureFactorizationData hc_idem hc_wh f⟩⟩
  exact IsOrthogonalFactorization.of_respectsIso c.denseMorphisms c.closedMonomorphisms
    fun e m he hm ↦ hasUniqueLiftingProperty_of_isDense_of_isClosedHom
      ((c.denseMorphisms_iff e).mp he) ((c.closedMonomorphisms_iff m).mp hm)

/-- Every `c`-closed monomorphism belongs to `monomorphisms (ModuleCat.{v} Λ)`. -/
@[simp]
theorem closedMonomorphisms_le_monomorphisms (c : ModuleClosureOperator.{v, u} Λ) :
    c.closedMonomorphisms ≤ monomorphisms (ModuleCat.{v} Λ) := by
  intro X Y m hm
  rw [monomorphisms.iff]
  exact ((c.closedMonomorphisms_iff m).mp hm).mono

/-- Sends an idempotent, weakly hereditary closure operator `c` on `ModuleCat.{v} Λ` to the
orthogonal factorization system `(c.denseMorphisms, c.closedMonomorphisms)` whose right class is
contained in `monomorphisms (ModuleCat.{v} Λ)`. -/
@[expose]
def toOrthFactorization (c : ModuleClosureOperator.{v, u} Λ)
    (hc_idem : c.IsIdempotent) (hc_wh : c.IsWeaklyHereditary) :
    { fs : OrthFactorization (ModuleCat.{v} Λ) // fs.right ≤ monomorphisms (ModuleCat.{v} Λ) } :=
  ⟨{ left := c.denseMorphisms
     right := c.closedMonomorphisms
     isOrthogonalFactorization := c.isOrthogonalFactorization_dense_closed hc_idem hc_wh },
   c.closedMonomorphisms_le_monomorphisms⟩

/-- The left morphism class of `c.toOrthFactorization hc_idem hc_wh` is `c.denseMorphisms`. -/
@[simp, grind =]
theorem toOrthFactorization_left (c : ModuleClosureOperator.{v, u} Λ)
    (hc_idem : c.IsIdempotent) (hc_wh : c.IsWeaklyHereditary) :
    (c.toOrthFactorization hc_idem hc_wh).1.left = c.denseMorphisms :=
  rfl

/-- The right morphism class of `c.toOrthFactorization hc_idem hc_wh` is
`c.closedMonomorphisms`. -/
@[simp, grind =]
theorem toOrthFactorization_right (c : ModuleClosureOperator.{v, u} Λ)
    (hc_idem : c.IsIdempotent) (hc_wh : c.IsWeaklyHereditary) :
    (c.toOrthFactorization hc_idem hc_wh).1.right = c.closedMonomorphisms :=
  rfl

/-- The right morphism class of `c.toOrthFactorization hc_idem hc_wh` is contained in
`monomorphisms (ModuleCat.{v} Λ)`. -/
theorem toOrthFactorization_right_le_monomorphisms (c : ModuleClosureOperator.{v, u} Λ)
    (hc_idem : c.IsIdempotent) (hc_wh : c.IsWeaklyHereditary) :
    (c.toOrthFactorization hc_idem hc_wh).1.right ≤ monomorphisms (ModuleCat.{v} Λ) :=
  (c.toOrthFactorization hc_idem hc_wh).2

end ModuleClosureOperator

end ClosureToFactorization

section FactorizationToClosure

variable {Λ : Type u} [Ring Λ]

private lemma sInf_mSubmodule_eq_range
    (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M]
    (hM : M ≤ monomorphisms (ModuleCat.{v} Λ))
    {X : ModuleCat.{v} Λ} (N : Submodule Λ X)
    (d : MapFactorizationData E M (ModuleCat.ofHom N.subtype)) :
    sInf { K : Submodule Λ X | N ≤ K ∧ IsMSubmodule M X K } = LinearMap.range d.p.hom := by
  have := IsOrthogonalFactorization.respectsIso_right E M
  have : Mono d.p := (monomorphisms.iff d.p).mp (hM d.p d.hp)
  have hrange : IsMSubmodule M X (LinearMap.range d.p.hom) :=
    (isMSubmodule_range_iff d.p).mp d.hp
  have hN_le : N ≤ LinearMap.range d.p.hom := by
    intro x hx
    have hx_fac : (d.i ≫ d.p) (⟨x, hx⟩ : ModuleCat.of Λ N) = x :=
      congrArg (fun φ : ModuleCat.of Λ N ⟶ X ↦ φ ⟨x, hx⟩) d.fac
    exact ⟨d.i ⟨x, hx⟩, hx_fac⟩
  refine le_antisymm (sInf_le ⟨hN_le, hrange⟩) ?_
  let C : Submodule Λ X := sInf { K : Submodule Λ X | N ≤ K ∧ IsMSubmodule M X K }
  have hC_M : IsMSubmodule M X C := isMSubmodule_sInf E fun _ hK ↦ hK.2
  have hNC : N ≤ C := le_sInf fun _ hK ↦ hK.1
  have : HasLiftingProperty d.i (ModuleCat.ofHom C.subtype) :=
    (IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
      d.i (ModuleCat.ofHom C.subtype) d.hi ((isMSubmodule_iff M X C).mp hC_M)).toHasLiftingProperty
  let incl : ModuleCat.of Λ N ⟶ ModuleCat.of Λ C := ModuleCat.ofHom (Submodule.inclusion hNC)
  have hsq : incl ≫ ModuleCat.ofHom C.subtype = d.i ≫ d.p := by
    rw [d.fac]
    ext x
    rfl
  let sq : CommSq incl d.i (ModuleCat.ofHom C.subtype) d.p := ⟨hsq⟩
  have hfac : sq.lift ≫ ModuleCat.ofHom C.subtype = d.p := sq.fac_right
  rw [← hfac, ModuleCat.hom_comp]
  exact (LinearMap.range_comp_le_range _ _).trans
    (by rw [ModuleCat.hom_ofHom, Submodule.range_subtype])

/-- The closure operator on `ModuleCat.{v} Λ` induced by an orthogonal factorization system
`(E, M)` with `M ≤ monomorphisms (ModuleCat.{v} Λ)`, sending a submodule `N ≤ X` to the
intersection of all `M`-submodules of `X` containing `N` (equivalently, `LinearMap.range d.p.hom`
for any `(E, M)`-factorization `d` of `ModuleCat.ofHom N.subtype`). -/
@[expose]
def closureOfOrthFactorization
    (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M]
    (hM : M ≤ monomorphisms (ModuleCat.{v} Λ)) : ModuleClosureOperator.{v, u} Λ where
  cl X N := sInf { K : Submodule Λ X | N ≤ K ∧ IsMSubmodule M X K }
  le_cl _ _ := le_sInf fun _ hK ↦ hK.1
  mono_cl _ _ _ h := sInf_le_sInf fun _ ⟨hN'K, hKM⟩ ↦ ⟨h.trans hN'K, hKM⟩
  map_cl_le {X Y} f N := by
    let d := factorizationData E M (ModuleCat.ofHom N.subtype)
    rw [sInf_mSubmodule_eq_range E M hM N d]
    refine le_sInf fun K ⟨hNK, hKM⟩ ↦ ?_
    have : HasLiftingProperty d.i (ModuleCat.ofHom K.subtype) :=
      (IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
        d.i (ModuleCat.ofHom K.subtype) d.hi
        ((isMSubmodule_iff M Y K).mp hKM)).toHasLiftingProperty
    let fRes : ModuleCat.of Λ N ⟶ ModuleCat.of Λ K :=
      ModuleCat.ofHom
        (f.hom.restrict (p := N) (q := K) fun _ hx ↦ hNK (Submodule.mem_map_of_mem hx))
    have hsq : fRes ≫ ModuleCat.ofHom K.subtype = d.i ≫ (d.p ≫ f) := by
      rw [← Category.assoc, d.fac]
      ext x
      rfl
    let sq : CommSq fRes d.i (ModuleCat.ofHom K.subtype) (d.p ≫ f) := ⟨hsq⟩
    have hfac : sq.lift ≫ ModuleCat.ofHom K.subtype = d.p ≫ f := sq.fac_right
    rw [LinearMap.range_eq_map, ← Submodule.map_comp, ← ModuleCat.hom_comp,
      ← LinearMap.range_eq_map, ← hfac, ModuleCat.hom_comp]
    exact (LinearMap.range_comp_le_range _ _).trans
      (by rw [ModuleCat.hom_ofHom, Submodule.range_subtype])

/-- Definitional unfolding of `closureOfOrthFactorization`. -/
lemma closureOfOrthFactorization_def
    (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M]
    (hM : M ≤ monomorphisms (ModuleCat.{v} Λ)) (X : ModuleCat.{v} Λ) (N : Submodule Λ X) :
    (closureOfOrthFactorization E M hM).cl X N =
      sInf { K : Submodule Λ X | N ≤ K ∧ IsMSubmodule M X K } :=
  rfl

/-- Evaluation of `closureOfOrthFactorization` at a module `X` and submodule `N`. -/
@[simp, grind =]
theorem closureOfOrthFactorization_apply
    (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M]
    (hM : M ≤ monomorphisms (ModuleCat.{v} Λ)) (X : ModuleCat.{v} Λ) (N : Submodule Λ X) :
    closureOfOrthFactorization E M hM X N =
      sInf { K : Submodule Λ X | N ≤ K ∧ IsMSubmodule M X K } :=
  rfl

/-- For any `(E, M)`-factorization `d` of `ModuleCat.ofHom N.subtype`, the closure of `N` in `X`
under `closureOfOrthFactorization E M hM` equals `LinearMap.range d.p.hom`. -/
theorem closureOfOrthFactorization_eq_range
    (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M]
    (hM : M ≤ monomorphisms (ModuleCat.{v} Λ))
    {X : ModuleCat.{v} Λ} (N : Submodule Λ X)
    (d : MapFactorizationData E M (ModuleCat.ofHom N.subtype)) :
    closureOfOrthFactorization E M hM X N = LinearMap.range d.p.hom :=
  sInf_mSubmodule_eq_range E M hM N d

/-- A submodule `N` of `X` is closed for `closureOfOrthFactorization E M hM` if and only if
`N` is an `M`-submodule of `X`. -/
theorem isClosedSubmodule_closureOfOrthFactorization_iff
    (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M]
    (hM : M ≤ monomorphisms (ModuleCat.{v} Λ)) (X : ModuleCat.{v} Λ) (N : Submodule Λ X) :
    (closureOfOrthFactorization E M hM).IsClosedSubmodule X N ↔ IsMSubmodule M X N := by
  rw [ModuleClosureOperator.isClosedSubmodule_iff, closureOfOrthFactorization_apply]
  refine ⟨fun h ↦ ?_, fun hN ↦ le_antisymm (sInf_le ⟨le_rfl, hN⟩) (le_sInf fun _ hK ↦ hK.1)⟩
  rw [← h]
  exact isMSubmodule_sInf E fun _ hK ↦ hK.2

/-- The closure operator `closureOfOrthFactorization E M hM` is idempotent. -/
theorem closureOfOrthFactorization_isIdempotent
    (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M]
    (hM : M ≤ monomorphisms (ModuleCat.{v} Λ)) :
    (closureOfOrthFactorization E M hM).IsIdempotent := by
  rw [ModuleClosureOperator.isIdempotent_iff]
  intro X N
  have hcl : IsMSubmodule M X (closureOfOrthFactorization E M hM X N) := by
    rw [closureOfOrthFactorization_apply]
    exact isMSubmodule_sInf E fun _ hK ↦ hK.2
  exact ((isClosedSubmodule_closureOfOrthFactorization_iff E M hM X _).mpr hcl).cl_eq

/-- The closure operator `closureOfOrthFactorization E M hM` is weakly hereditary. -/
theorem closureOfOrthFactorization_isWeaklyHereditary
    (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M]
    (hM : M ≤ monomorphisms (ModuleCat.{v} Λ)) :
    (closureOfOrthFactorization E M hM).IsWeaklyHereditary := by
  rw [ModuleClosureOperator.isWeaklyHereditary_def]
  intro X N
  rw [ModuleClosureOperator.isDense_iff, closureOfOrthFactorization_apply]
  refine eq_top_iff.mpr (le_sInf fun K ⟨hNK, hKM⟩ ↦ ?_)
  let C : Submodule Λ X := closureOfOrthFactorization E M hM X N
  let CMod : ModuleCat.{v} Λ := ModuleCat.of Λ C
  have hC_M : IsMSubmodule M X C := by
    change IsMSubmodule M X (closureOfOrthFactorization E M hM X N)
    rw [closureOfOrthFactorization_apply]
    exact isMSubmodule_sInf E fun _ hL ↦ hL.2
  have := IsOrthogonalFactorization.isMultiplicative_right E M
  have := IsOrthogonalFactorization.respectsIso_right E M
  let cSub : CMod ⟶ X := ModuleCat.ofHom C.subtype
  let kIncl : ModuleCat.of Λ K ⟶ CMod := ModuleCat.ofHom K.subtype
  let m : ModuleCat.of Λ K ⟶ X := kIncl ≫ cSub
  have hm_M : M m :=
    M.comp_mem _ _ ((isMSubmodule_iff M CMod K).mp hKM) ((isMSubmodule_iff M X C).mp hC_M)
  have : Mono kIncl := ConcreteCategory.mono_of_injective kIncl K.injective_subtype
  have : Mono m := mono_comp kIncl cSub
  have hrange_m : LinearMap.range m.hom = K.map C.subtype := by
    simp only [m, kIncl, cSub, ModuleCat.hom_comp, LinearMap.range_comp, ModuleCat.hom_ofHom,
      Submodule.range_subtype]
  have hKX_M : IsMSubmodule M X (K.map C.subtype) := by
    rw [← hrange_m]
    exact (isMSubmodule_range_iff m).mp hm_M
  have hN_KX : N ≤ K.map C.subtype := by
    intro x hx
    let xC : C := ⟨x, (closureOfOrthFactorization E M hM).le_apply X N hx⟩
    have hxC_range :
        xC ∈ LinearMap.range
          (ModuleCat.ofHom (Submodule.inclusion
            ((closureOfOrthFactorization E M hM).le_cl X N))).hom :=
      ⟨⟨x, hx⟩, rfl⟩
    exact ⟨xC, hNK hxC_range, rfl⟩
  have hC_le : C ≤ K.map C.subtype := by
    change closureOfOrthFactorization E M hM X N ≤ K.map C.subtype
    rw [closureOfOrthFactorization_apply]
    exact sInf_le ⟨hN_KX, hKX_M⟩
  intro y _
  rcases hC_le y.2 with ⟨z, hzK, hzy⟩
  have hzeq : z = y := C.injective_subtype hzy
  exact hzeq ▸ hzK

/-- A morphism `m : Y ⟶ X` is closed with respect to `closureOfOrthFactorization E M hM` if and
only if `M m` holds. -/
theorem isClosedHom_closureOfOrthFactorization_iff
    (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M]
    (hM : M ≤ monomorphisms (ModuleCat.{v} Λ)) {Y X : ModuleCat.{v} Λ} (m : Y ⟶ X) :
    (closureOfOrthFactorization E M hM).IsClosedHom m ↔ M m := by
  have := IsOrthogonalFactorization.respectsIso_right E M
  rw [ModuleClosureOperator.isClosedHom_iff_mono_and_isClosedSubmodule,
    isClosedSubmodule_closureOfOrthFactorization_iff]
  refine ⟨fun ⟨hmono, hmrange⟩ ↦ (isMSubmodule_range_iff m).mpr hmrange, fun hm ↦ ?_⟩
  have hmono : Mono m := (monomorphisms.iff m).mp (hM m hm)
  exact ⟨hmono, (isMSubmodule_range_iff m).mp hm⟩

/-- A morphism `e : A ⟶ B` is dense with respect to `closureOfOrthFactorization E M hM` if and
only if `E e` holds. -/
theorem isDense_closureOfOrthFactorization_iff
    (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M]
    (hM : M ≤ monomorphisms (ModuleCat.{v} Λ)) {A B : ModuleCat.{v} Λ} (e : A ⟶ B) :
    (closureOfOrthFactorization E M hM).IsDense e ↔ E e := by
  let c := closureOfOrthFactorization E M hM
  have hc_idem : c.IsIdempotent := closureOfOrthFactorization_isIdempotent E M hM
  have hc_wh : c.IsWeaklyHereditary := closureOfOrthFactorization_isWeaklyHereditary E M hM
  have : IsOrthogonalFactorization c.denseMorphisms c.closedMonomorphisms :=
    c.isOrthogonalFactorization_dense_closed hc_idem hc_wh
  have hright : c.closedMonomorphisms = M := by
    ext X Y m
    rw [c.closedMonomorphisms_iff, isClosedHom_closureOfOrthFactorization_iff]
  have hleft : c.denseMorphisms = E :=
    (IsOrthogonalFactorization.left_eq_iff_right_eq
      (W₁ := c.denseMorphisms) (W₂ := c.closedMonomorphisms) (W₁' := E) (W₂' := M)).mpr hright
  rw [← c.denseMorphisms_iff, hleft]

end FactorizationToClosure

section OrderIsomorphism

variable {Λ : Type u} [Ring Λ]

/-- The mutually inverse order-reversing bijection between idempotent, weakly hereditary closure
operators on `ModuleCat.{v} Λ` and orthogonal factorization systems `(E, M)` on `ModuleCat.{v} Λ`
satisfying `M ≤ monomorphisms (ModuleCat.{v} Λ)`. -/
@[expose]
def closureOrderIsoOrthFactorization :
    { c : ModuleClosureOperator.{v, u} Λ // c.IsIdempotent ∧ c.IsWeaklyHereditary } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
        fs.right ≤ monomorphisms (ModuleCat.{v} Λ) })ᵒᵈ where
  toFun c := OrderDual.toDual (c.1.toOrthFactorization c.2.1 c.2.2)
  invFun s :=
    let fs := OrderDual.ofDual s
    ⟨closureOfOrthFactorization fs.1.left fs.1.right fs.2,
     closureOfOrthFactorization_isIdempotent fs.1.left fs.1.right fs.2,
     closureOfOrthFactorization_isWeaklyHereditary fs.1.left fs.1.right fs.2⟩
  left_inv c := by
    apply Subtype.ext
    refine ModuleClosureOperator.ext fun X N ↦ ?_
    simp only [OrderDual.ofDual_toDual]
    rw [closureOfOrthFactorization_apply, ModuleClosureOperator.toOrthFactorization_right,
      c.2.1.cl_eq_sInf X N]
    refine congrArg sInf ?_
    ext K
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    rw [isMSubmodule_iff, ModuleClosureOperator.closedMonomorphisms_iff,
      ModuleClosureOperator.isClosedHom_subtype_iff]
  right_inv s := by
    refine OrderDual.ofDual.injective (Subtype.ext (OrthFactorization.ext_right ?_))
    simp only [OrderDual.ofDual_toDual]
    ext X Y m
    rw [ModuleClosureOperator.toOrthFactorization_right,
      ModuleClosureOperator.closedMonomorphisms_iff,
      isClosedHom_closureOfOrthFactorization_iff]
  map_rel_iff' {c₁ c₂} := by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
    change (c₂.1.toOrthFactorization c₂.2.1 c₂.2.2).1 ≤
        (c₁.1.toOrthFactorization c₁.2.1 c₁.2.2).1 ↔ c₁.1 ≤ c₂.1
    rw [OrthFactorization.le_def, ModuleClosureOperator.toOrthFactorization_right,
      ModuleClosureOperator.toOrthFactorization_right, ModuleClosureOperator.le_def]
    refine ⟨fun h X N ↦ ?_, fun h X Y m hm ↦ ?_⟩
    · have hc₂_closed : c₂.1.closedMonomorphisms (ModuleCat.ofHom (c₂.1 X N).subtype) := by
        rw [ModuleClosureOperator.closedMonomorphisms_iff,
          ModuleClosureOperator.isClosedHom_subtype_iff]
        exact c₂.2.1.isClosedSubmodule_cl X N
      have hc₁_closed : c₁.1.IsClosedSubmodule X (c₂.1 X N) := by
        have h' := h _ hc₂_closed
        rwa [ModuleClosureOperator.closedMonomorphisms_iff,
          ModuleClosureOperator.isClosedHom_subtype_iff] at h'
      calc
        c₁.1 X N ≤ c₁.1 X (c₂.1 X N) := c₁.1.mono X (c₂.1.le_apply X N)
        _ = c₂.1 X N := hc₁_closed.cl_eq
    · rw [ModuleClosureOperator.closedMonomorphisms_iff,
        ModuleClosureOperator.isClosedHom_iff] at hm ⊢
      refine ⟨hm.1, le_antisymm ?_ (c₁.1.le_apply Y _)⟩
      exact (h Y (LinearMap.range m.hom)).trans hm.2.le

/-- Evaluation of `closureOrderIsoOrthFactorization` in the forward direction. -/
@[simp, grind =]
theorem closureOrderIsoOrthFactorization_apply
    (c : { c : ModuleClosureOperator.{v, u} Λ // c.IsIdempotent ∧ c.IsWeaklyHereditary }) :
    closureOrderIsoOrthFactorization (Λ := Λ) c =
      OrderDual.toDual (c.1.toOrthFactorization c.2.1 c.2.2) :=
  rfl

/-- Evaluation of `(closureOrderIsoOrthFactorization).symm` in the inverse direction. -/
@[simp, grind =]
theorem closureOrderIsoOrthFactorization_symm_apply
    (s : ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
      fs.right ≤ monomorphisms (ModuleCat.{v} Λ) })ᵒᵈ) :
    (closureOrderIsoOrthFactorization (Λ := Λ)).symm s =
      ⟨closureOfOrthFactorization (OrderDual.ofDual s).1.left (OrderDual.ofDual s).1.right
          (OrderDual.ofDual s).2,
       closureOfOrthFactorization_isIdempotent _ _ _,
       closureOfOrthFactorization_isWeaklyHereditary _ _ _⟩ :=
  rfl

end OrderIsomorphism

section NonVacuity

variable {Λ : Type u} [Ring Λ]

/-- Under `closureOrderIsoOrthFactorization`, the discrete closure operator `⊥` corresponds to the
canonical `(epimorphisms, monomorphisms)` orthogonal factorization system
`epiMonoOrthFactorization`. -/
theorem closureOrderIsoOrthFactorization_bot :
    (OrderDual.ofDual (closureOrderIsoOrthFactorization (Λ := Λ)
      ⟨⊥, ModuleClosureOperator.bot_isIdempotent,
        ModuleClosureOperator.bot_isWeaklyHereditary⟩)).1 =
      epiMonoOrthFactorization := by
  refine OrthFactorization.ext_right ?_
  rw [closureOrderIsoOrthFactorization_apply, OrderDual.ofDual_toDual,
    ModuleClosureOperator.toOrthFactorization_right, epiMonoOrthFactorization_right]
  ext X Y m
  rw [ModuleClosureOperator.closedMonomorphisms_iff, ModuleClosureOperator.isClosedHom_iff,
    ModuleClosureOperator.bot_apply, monomorphisms.iff]
  exact and_iff_left rfl

/-- Under the inverse bijection `(closureOrderIsoOrthFactorization).symm`,
`epiMonoOrthFactorization` recovers the discrete closure operator `⊥`. -/
theorem closureOrderIsoOrthFactorization_symm_epiMono :
    ((closureOrderIsoOrthFactorization (Λ := Λ)).symm
      (OrderDual.toDual ⟨epiMonoOrthFactorization, le_rfl⟩)).1 = ⊥ := by
  have h : OrderDual.toDual ⟨epiMonoOrthFactorization, le_rfl⟩ =
      closureOrderIsoOrthFactorization (Λ := Λ)
        ⟨⊥, ModuleClosureOperator.bot_isIdempotent,
          ModuleClosureOperator.bot_isWeaklyHereditary⟩ :=
    OrderDual.ofDual.injective (Subtype.ext (closureOrderIsoOrthFactorization_bot (Λ := Λ)).symm)
  exact congrArg Subtype.val
    ((closureOrderIsoOrthFactorization (Λ := Λ)).symm_apply_eq.mpr h)

/-- Under `closureOrderIsoOrthFactorization`, the indiscrete closure operator `⊤` corresponds to
the bottom orthogonal factorization system `(⊤, isomorphisms)`. -/
theorem closureOrderIsoOrthFactorization_top :
    (OrderDual.ofDual (closureOrderIsoOrthFactorization (Λ := Λ)
      ⟨⊤, ModuleClosureOperator.top_isIdempotent,
        ModuleClosureOperator.top_isWeaklyHereditary⟩)).1 = ⊥ := by
  refine OrthFactorization.ext_right ?_
  rw [closureOrderIsoOrthFactorization_apply, OrderDual.ofDual_toDual,
    ModuleClosureOperator.toOrthFactorization_right, OrthFactorization.bot_right]
  ext X Y m
  rw [ModuleClosureOperator.closedMonomorphisms_iff, ModuleClosureOperator.isClosedHom_iff,
    ModuleClosureOperator.top_apply, eq_comm, isomorphisms.iff,
    ConcreteCategory.isIso_iff_bijective, ModuleCat.mono_iff_injective,
    LinearMap.range_eq_top]
  rfl

/-- Under the inverse bijection `(closureOrderIsoOrthFactorization).symm`, the bottom orthogonal
factorization system `(⊤, isomorphisms)` recovers the indiscrete closure operator `⊤`. -/
theorem closureOrderIsoOrthFactorization_symm_bot :
    ((closureOrderIsoOrthFactorization (Λ := Λ)).symm
      (OrderDual.toDual ⟨⊥,
        (OrthFactorization.bot_right (C := ModuleCat.{v} Λ)).symm ▸
          fun _ _ _ _ ↦ (monomorphisms.iff _).mpr inferInstance⟩)).1 = ⊤ := by
  have h :
      OrderDual.toDual
          ⟨(⊥ : OrthFactorization (ModuleCat.{v} Λ)),
            (OrthFactorization.bot_right (C := ModuleCat.{v} Λ)).symm ▸
              fun _ _ _ _ ↦ (monomorphisms.iff _).mpr inferInstance⟩ =
        closureOrderIsoOrthFactorization (Λ := Λ)
          ⟨⊤, ModuleClosureOperator.top_isIdempotent,
            ModuleClosureOperator.top_isWeaklyHereditary⟩ :=
    OrderDual.ofDual.injective (Subtype.ext (closureOrderIsoOrthFactorization_top (Λ := Λ)).symm)
  exact congrArg Subtype.val
    ((closureOrderIsoOrthFactorization (Λ := Λ)).symm_apply_eq.mpr h)

/-- The orthogonal factorization system on `ModuleCat.{v} ℤ` induced by `intTorsionClosure` via
`closureOrderIsoOrthFactorization`. -/
@[expose]
def intTorsionOrthFactorization : OrthFactorization (ModuleCat.{v} ℤ) :=
  (OrderDual.ofDual (closureOrderIsoOrthFactorization
    ⟨intTorsionClosure.{v}, intTorsionClosure_isIdempotent,
      intTorsionClosure_isWeaklyHereditary⟩)).1

/-- The left class of `intTorsionOrthFactorization` consists of homomorphisms `e : M ⟶ M'`
whose range joins with `intTorsionSubmodule M'` to all of `M'`. -/
theorem mem_intTorsionOrthFactorization_left_iff {M M' : ModuleCat.{v} ℤ} (e : M ⟶ M') :
    intTorsionOrthFactorization.{v}.left e ↔
      LinearMap.range e.hom ⊔ intTorsionSubmodule M' = ⊤ := by
  rw [intTorsionOrthFactorization, closureOrderIsoOrthFactorization_apply,
    OrderDual.ofDual_toDual, ModuleClosureOperator.toOrthFactorization_left,
    ModuleClosureOperator.denseMorphisms_iff, ModuleClosureOperator.isDense_iff,
    intTorsionClosure_apply]

/-- The right class of `intTorsionOrthFactorization` consists of monomorphisms `m : M ⟶ M'`
whose range contains `intTorsionSubmodule M'`. -/
theorem mem_intTorsionOrthFactorization_right_iff {M M' : ModuleCat.{v} ℤ} (m : M ⟶ M') :
    intTorsionOrthFactorization.{v}.right m ↔
      Mono m ∧ intTorsionSubmodule M' ≤ LinearMap.range m.hom := by
  rw [intTorsionOrthFactorization, closureOrderIsoOrthFactorization_apply,
    OrderDual.ofDual_toDual, ModuleClosureOperator.toOrthFactorization_right,
    ModuleClosureOperator.closedMonomorphisms_iff, ModuleClosureOperator.isClosedHom_iff,
    intTorsionClosure_apply, sup_eq_left]

/-- Evaluating the inverse map `(closureOrderIsoOrthFactorization).symm` on
`intTorsionOrthFactorization` recovers `intTorsionClosure`. -/
theorem closureOrderIsoOrthFactorization_symm_intTorsion :
    ((closureOrderIsoOrthFactorization (Λ := ℤ)).symm
      (OrderDual.toDual ⟨intTorsionOrthFactorization.{v},
        by
          rw [intTorsionOrthFactorization, closureOrderIsoOrthFactorization_apply,
            OrderDual.ofDual_toDual]
          exact (intTorsionClosure.{v}.toOrthFactorization
            intTorsionClosure_isIdempotent intTorsionClosure_isWeaklyHereditary).2⟩)).1 =
      intTorsionClosure.{v} := by
  have h :
      OrderDual.toDual ⟨intTorsionOrthFactorization.{v},
        by
          rw [intTorsionOrthFactorization, closureOrderIsoOrthFactorization_apply,
            OrderDual.ofDual_toDual]
          exact (intTorsionClosure.{v}.toOrthFactorization
            intTorsionClosure_isIdempotent intTorsionClosure_isWeaklyHereditary).2⟩ =
        closureOrderIsoOrthFactorization (Λ := ℤ)
          ⟨intTorsionClosure.{v}, intTorsionClosure_isIdempotent,
            intTorsionClosure_isWeaklyHereditary⟩ :=
    OrderDual.ofDual.injective (Subtype.ext rfl)
  exact congrArg Subtype.val
    ((closureOrderIsoOrthFactorization (Λ := ℤ)).symm_apply_eq.mpr h)

/-- `intTorsionOrthFactorization` sits strictly between `⊥` (`(⊤, isomorphisms)`) and
`epiMonoOrthFactorization` (`(epimorphisms, monomorphisms)`), hence also strictly below `⊤`. -/
theorem intTorsionOrthFactorization_strictly_intermediate :
    (⊥ : OrthFactorization (ModuleCat.{v} ℤ)) < intTorsionOrthFactorization.{v} ∧
      intTorsionOrthFactorization.{v} < epiMonoOrthFactorization ∧
        intTorsionOrthFactorization.{v} < (⊤ : OrthFactorization (ModuleCat.{v} ℤ)) := by
  let cBot : { c : ModuleClosureOperator.{v} ℤ // c.IsIdempotent ∧ c.IsWeaklyHereditary } :=
    ⟨⊥, ModuleClosureOperator.bot_isIdempotent, ModuleClosureOperator.bot_isWeaklyHereditary⟩
  let cTors : { c : ModuleClosureOperator.{v} ℤ // c.IsIdempotent ∧ c.IsWeaklyHereditary } :=
    ⟨intTorsionClosure.{v}, intTorsionClosure_isIdempotent, intTorsionClosure_isWeaklyHereditary⟩
  let cTop : { c : ModuleClosureOperator.{v} ℤ // c.IsIdempotent ∧ c.IsWeaklyHereditary } :=
    ⟨⊤, ModuleClosureOperator.top_isIdempotent, ModuleClosureOperator.top_isWeaklyHereditary⟩
  have hBot_lt_Tors : cBot < cTors :=
    lt_of_le_of_ne (show cBot.1 ≤ cTors.1 from bot_le) fun h ↦
      intTorsionClosure_ne_bot (congrArg Subtype.val h).symm
  have hTors_lt_Top : cTors < cTop :=
    lt_of_le_of_ne (show cTors.1 ≤ cTop.1 from le_top) fun h ↦
      intTorsionClosure_ne_top (congrArg Subtype.val h)
  have h1 : (⊥ : OrthFactorization (ModuleCat.{v} ℤ)) < intTorsionOrthFactorization.{v} := by
    have hlt : (OrderDual.ofDual (closureOrderIsoOrthFactorization cTop)).1 <
        (OrderDual.ofDual (closureOrderIsoOrthFactorization cTors)).1 :=
      (closureOrderIsoOrthFactorization (Λ := ℤ)).lt_iff_lt.mpr hTors_lt_Top
    rwa [closureOrderIsoOrthFactorization_top] at hlt
  have h2 : intTorsionOrthFactorization.{v} < epiMonoOrthFactorization := by
    have hlt : (OrderDual.ofDual (closureOrderIsoOrthFactorization cTors)).1 <
        (OrderDual.ofDual (closureOrderIsoOrthFactorization cBot)).1 :=
      (closureOrderIsoOrthFactorization (Λ := ℤ)).lt_iff_lt.mpr hBot_lt_Tors
    rwa [closureOrderIsoOrthFactorization_bot] at hlt
  exact ⟨h1, h2, h2.trans_le le_top⟩

/-- Concrete morphisms in `ModuleCat.{v} ℤ` separating `intTorsionOrthFactorization` from both
`⊥` and `epiMonoOrthFactorization`: the first-factor inclusion `ℤ ⟶ ℤ × ZMod 2` lies in
`left \ epimorphisms` and `monomorphisms \ right`, while multiplication by `2` on `ℤ` lies in
`right \ isomorphisms`. -/
theorem intTorsionOrthFactorization_witnesses :
    let M₁ : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} ℤ)
    let M₁₂ : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} (ℤ × ZMod 2))
    let e₀ : M₁ ⟶ M₁₂ :=
      ModuleCat.ofHom
        { toFun := fun x ↦ ULift.up (x.down, 0)
          map_add' := fun x y ↦ ULift.ext (Prod.ext rfl (add_zero 0).symm)
          map_smul' := fun r x ↦ ULift.ext (Prod.ext rfl (smul_zero r).symm) }
    let m₀ : M₁ ⟶ M₁ :=
      ModuleCat.ofHom
        { toFun := fun x ↦ ULift.up (2 * x.down)
          map_add' := fun x y ↦ ULift.ext (mul_add 2 x.down y.down)
          map_smul' := fun r x ↦ ULift.ext (by
            change 2 * (r • x.down) = r • (2 * x.down)
            simp [mul_left_comm]) }
    intTorsionOrthFactorization.{v}.left e₀ ∧
      ¬ epimorphisms (ModuleCat.{v} ℤ) e₀ ∧
      monomorphisms (ModuleCat.{v} ℤ) e₀ ∧
      ¬ intTorsionOrthFactorization.{v}.right e₀ ∧
      intTorsionOrthFactorization.{v}.right m₀ ∧
      ¬ isomorphisms (ModuleCat.{v} ℤ) m₀ := by
  let M₁ : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} ℤ)
  let M₁₂ : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} (ℤ × ZMod 2))
  let e₀ : M₁ ⟶ M₁₂ :=
    ModuleCat.ofHom
      { toFun := fun x ↦ ULift.up (x.down, 0)
        map_add' := fun x y ↦ ULift.ext (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun r x ↦ ULift.ext (Prod.ext rfl (smul_zero r).symm) }
  let m₀ : M₁ ⟶ M₁ :=
    ModuleCat.ofHom
      { toFun := fun x ↦ ULift.up (2 * x.down)
        map_add' := fun x y ↦ ULift.ext (mul_add 2 x.down y.down)
        map_smul' := fun r x ↦ ULift.ext (by
          change 2 * (r • x.down) = r • (2 * x.down)
          simp [mul_left_comm]) }
  have htor_snd : ∀ b : ZMod 2, (ULift.up ((0 : ℤ), b) : M₁₂) ∈ intTorsionSubmodule M₁₂ := by
    intro b
    rw [mem_intTorsionSubmodule_iff]
    refine ⟨2, by decide, ?_⟩
    apply ULift.ext
    change ((2 : ℤ) • (0 : ℤ), (2 : ℤ) • b) = (0, 0)
    refine Prod.ext (smul_zero 2) ?_
    have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    simpa [zsmul_eq_mul] using congrArg (· * b) h2
  have hm₀_tor : intTorsionSubmodule M₁ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [mem_intTorsionSubmodule_iff] at hx
    obtain ⟨n, hn, hnx⟩ := hx
    have hmul : n * x.down = 0 := by
      have hd : n • x.down = 0 := congrArg ULift.down hnx
      rwa [zsmul_eq_mul] at hd
    rw [Submodule.mem_bot]
    exact ULift.ext ((mul_eq_zero.mp hmul).resolve_left hn)
  have he₀_mono : Mono e₀ :=
    (ModuleCat.mono_iff_injective e₀).mpr fun x y hxy ↦
      ULift.ext (congrArg (fun z ↦ z.down.1) hxy)
  have hm₀_mono : Mono m₀ :=
    (ModuleCat.mono_iff_injective m₀).mpr fun x y hxy ↦ by
      have hmul : 2 * x.down = 2 * y.down := congrArg ULift.down hxy
      exact ULift.ext (mul_left_cancel₀ (by decide) hmul)
  refine ⟨?_, ?_, (monomorphisms.iff e₀).mpr he₀_mono, ?_, ?_, ?_⟩
  · rw [mem_intTorsionOrthFactorization_left_iff, eq_top_iff]
    rintro ⟨a, b⟩ _
    have hsplit : (ULift.up (a, b) : M₁₂) = e₀ (ULift.up a) + ULift.up (0, b) :=
      ULift.ext (Prod.ext (add_zero a).symm (zero_add b).symm)
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨ULift.up a, rfl⟩ (htor_snd b)
  · intro hepi
    rw [epimorphisms.iff, ModuleCat.epi_iff_surjective] at hepi
    obtain ⟨x, hx⟩ := hepi (ULift.up (0, (1 : ZMod 2)))
    have h1 : (0 : ZMod 2) = 1 := congrArg (fun z ↦ z.down.2) hx
    exact zero_ne_one h1
  · intro hright
    rw [mem_intTorsionOrthFactorization_right_iff] at hright
    obtain ⟨x, hx⟩ := hright.2 (htor_snd (1 : ZMod 2))
    have h1 : (0 : ZMod 2) = 1 := congrArg (fun z ↦ z.down.2) hx
    exact zero_ne_one h1
  · rw [mem_intTorsionOrthFactorization_right_iff, hm₀_tor]
    exact ⟨hm₀_mono, bot_le⟩
  · intro hiso
    rw [isomorphisms.iff, ConcreteCategory.isIso_iff_bijective] at hiso
    obtain ⟨x, hx⟩ := hiso.2 (ULift.up (1 : ℤ))
    have hmul : 2 * x.down = 1 := congrArg ULift.down hx
    omega

end NonVacuity

end Papers.arxiv_2610_34969
