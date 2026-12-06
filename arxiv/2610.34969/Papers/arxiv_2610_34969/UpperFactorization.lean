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
# Upper Closure Operators and Factorization Systems from Idempotent Radicals

Formalization of Section 4 (through Theorem 4.5) of Dali Zangurashvili,
"Idempotent radicals and factorization systems" (`arXiv:2610.34969`).

## Main declarations

- `upperClosure` (`upperClosure_bot`, `upperClosure_isIdempotent`,
  `upperClosure_isWeaklyHereditary`, `upperClosure_le_iff`, `upperClosure_injective`).
- `upperOrthFactorization` (`mem_upperOrthFactorization_left_iff`,
  `mem_upperOrthFactorization_right_iff`, `isPullback_upperClosure`,
  `existsUnique_upperFactorization_hom`).
- `exists_upperClosure_eq_iff` (Theorem 4.1).
- `CondVII`, `condVII_iff_quotient`,
  `idempotentRadicalOrderIsoUpperOrthFactorization` (Condition (vii) and Theorem 4.2).
- `colonIdeal`, `uliftRingMod`, `uliftColonIdeal`,
  `isHereditary_tfae_of_upperClosure`, `isHereditary_tfae_of_upperClosure_self`
  (Proposition 4.3).
- `CondVIII`, `CondIX`, `CondX`, `CondXSelf`,
  `condVIII_iff_condIX`, `condVIII_of_condX`, `condVIII_of_condXSelf`,
  `erratum_prop4_4_counterexample`, `condVIII_tfae_of_condVII`,
  `condVIII_tfae_of_condVII_self`, `hereditaryRadicalOrderIsoUpperOrthFactorization`,
  `hereditaryRadicalOrderIsoUpperOrthFactorizationX`,
  `hereditaryRadicalOrderIsoUpperOrthFactorizationXSelf` (Conditions (viii)–(x),
  counterexample without `(vii)`, repaired Proposition 4.4, Theorem 4.5).

## Source correspondence

Formalizes Section 4 (lines 79 and 403–524) of
`Idempotent_radicals3.tex`:
- `c^R` (lines 79, 406): `upperClosure`, `upperClosure_apply`, `upperClosure_bot`,
  `upperClosure_isIdempotent`, `upperClosure_isWeaklyHereditary`, `upperClosure_le_iff`,
  `upperClosure_injective`.
- `(E₂, M₂)` and Eq. (4.1) (lines 408–418): `upperOrthFactorization`,
  `mem_upperOrthFactorization_left_iff`, `mem_upperOrthFactorization_right_iff`,
  `isPullback_upperClosure`, `existsUnique_upperFactorization_hom`.
- Theorem 4.1 (lines 426–430): `exists_upperClosure_eq_iff`.
- Condition (vii) and Theorem 4.2 (lines 433–461): `CondVII`, `condVII_iff_quotient`,
  `upperOrthFactorization_condVII`, `idempotentRadicalOrderIsoUpperOrthFactorization`.
- Proposition 4.3 (lines 465–477): `colonIdeal`, `uliftRingMod`,
  `uliftColonIdeal`, `isHereditary_tfae_of_upperClosure`,
  `isHereditary_tfae_of_upperClosure_self`.
- Conditions (viii)–(x), Prop. 4.4, Thm. 4.5 (lines 479–521): `CondVIII`,
  `CondIX`, `CondX`, `CondXSelf`, `condX_iff_self`,
  `condVIII_iff_condIX`, `condVIII_of_condX`, `condVIII_of_condXSelf`,
  `erratum_prop4_4_counterexample`, `condVIII_tfae_of_condVII`,
  `condVIII_tfae_of_condVII_self`, `isHereditary_iff_condVIII_upperOrthFactorization`,
  `isHereditary_iff_condIX_upperOrthFactorization`, `isHereditary_iff_condX_upperOrthFactorization`,
  `isHereditary_iff_condXSelf_upperOrthFactorization`,
  `hereditaryRadicalOrderIsoUpperOrthFactorization`,
  `hereditaryRadicalOrderIsoUpperOrthFactorizationIX`,
  `hereditaryRadicalOrderIsoUpperOrthFactorizationX`,
  `hereditaryRadicalOrderIsoUpperOrthFactorizationXSelf`.

## Formalization Notes

- Line 418 omits `m e = f` when characterizing `e : M → P` as "the unique homomorphism with
  `π' e = 0`"; uniqueness into the pullback `P` of Eq. (4.1) requires `e ≫ m = f` and `e ≫ π' = 0`.
- Proposition 4.4 (lines 506–515) claims `(viii)–(x)` are equivalent unconditionally. In fact,
  `(viii) ↔ (ix)` holds unconditionally and `(x) → (viii)` holds under `M ≤ monomorphisms`,
  whereas `(viii)` and `(ix)` do not imply `(x)` without `(vii)` even when `M ≤ monomorphisms`
  (`erratum_prop4_4_counterexample` via `intTorsionOrthFactorization`). Under `M ≤ monomorphisms`
  and `(vii)`, `(viii) ↔ (ix) ↔ (x)` holds (`condVIII_tfae_of_condVII`,
  `condVIII_tfae_of_condVII_self`).
- Colon-ideal universe convention (lines 474–476, 493–503): forming `(N : a)` as a submodule of
  the ring `Λ : Type u` requires `Λ` as an object of `ModuleCat`; this is provided both
  universe-polymorphically on `ModuleCat.{max u v} Λ` via `uliftRingMod` / `uliftColonIdeal`
  (`CondX`, `isHereditary_tfae_of_upperClosure`, `condVIII_tfae_of_condVII`,
  `hereditaryRadicalOrderIsoUpperOrthFactorizationX`) and directly without `ULift` on
  `ModuleCat.{u} Λ` via `ModuleCat.of Λ Λ` / `colonIdeal` (`CondXSelf`,
  `isHereditary_tfae_of_upperClosure_self`, `condVIII_of_condXSelf`,
  `condVIII_tfae_of_condVII_self`, `hereditaryRadicalOrderIsoUpperOrthFactorizationXSelf`).
-/

public section

universe v u

namespace Papers.arxiv_2610_34969

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

section QuotientHelpers

variable {Λ : Type u} [Ring Λ]

private lemma comap_mkQ_eq_self_iff {M : ModuleCat.{v} Λ} (N : Submodule Λ M)
    (S : Submodule Λ (M ⧸ N)) : S.comap N.mkQ = N ↔ S = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Submodule.comap_bot, Submodule.ker_mkQ]⟩
  have hmap := congrArg (Submodule.map N.mkQ) h
  rwa [Submodule.map_comap_eq_of_surjective N.mkQ_surjective, Submodule.mkQ_map_self] at hmap

private lemma comap_mkQ_eq_top_iff {M : ModuleCat.{v} Λ} (N : Submodule Λ M)
    (S : Submodule Λ (M ⧸ N)) : S.comap N.mkQ = ⊤ ↔ S = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Submodule.comap_top]⟩
  have hmap := congrArg (Submodule.map N.mkQ) h
  rwa [Submodule.map_comap_eq_of_surjective N.mkQ_surjective, Submodule.map_top,
    LinearMap.range_eq_top.mpr N.mkQ_surjective] at hmap

private lemma comap_mkQ_map_self_of_le {M : ModuleCat.{v} Λ} {N C : Submodule Λ M}
    (hNC : N ≤ C) : (C.map N.mkQ).comap N.mkQ = C := by
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hNC]

private def quotQuotIsoQuotOfLE {M : ModuleCat.{v} Λ} {K N : Submodule Λ M} (hKN : K ≤ N) :
    ModuleCat.of Λ ((M ⧸ K) ⧸ N.map K.mkQ) ≅ ModuleCat.of Λ (M ⧸ N) :=
  let f₁ : (M ⧸ K) →ₗ[Λ] M ⧸ N := K.liftQ N.mkQ (by rwa [Submodule.ker_mkQ])
  have hf₁ : N.map K.mkQ ≤ LinearMap.ker f₁ := by
    rintro y ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker]
    change N.mkQ x = 0
    exact (Submodule.Quotient.mk_eq_zero N).mpr hx
  have hinv_ker : N ≤ LinearMap.ker ((N.map K.mkQ).mkQ.comp K.mkQ) := fun _ hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_map_of_mem hx
  LinearEquiv.toModuleIso
    { toLinearMap := (N.map K.mkQ).liftQ f₁ hf₁
      invFun := N.liftQ ((N.map K.mkQ).mkQ.comp K.mkQ) hinv_ker
      left_inv := fun q ↦ by
        obtain ⟨q', rfl⟩ := Submodule.Quotient.mk_surjective _ q
        obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q'; rfl
      right_inv := fun q ↦ by obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl }

private lemma quotQuotIsoQuotOfLE_hom_mk {M : ModuleCat.{v} Λ} {K N : Submodule Λ M}
    (hKN : K ≤ N) (x : M) :
    (quotQuotIsoQuotOfLE hKN).hom ((N.map K.mkQ).mkQ (K.mkQ x)) = N.mkQ x := rfl

private noncomputable def rangeSubmoduleIso {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y) [Mono f] :
    X ≅ ModuleCat.of Λ (LinearMap.range f.hom) :=
  (LinearEquiv.ofInjective f.hom ((ModuleCat.mono_iff_injective f).mp inferInstance)).toModuleIso

private lemma rangeSubmoduleIso_hom_subtype {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y) [Mono f] :
    (rangeSubmoduleIso f).hom ≫ ModuleCat.ofHom (LinearMap.range f.hom).subtype = f := by
  ext x; rfl

end QuotientHelpers

section UpperClosure

variable {Λ : Type u} [Ring Λ]

/-- The upper closure operator `c^R` associated to a preradical `R` on `ModuleCat.{v} Λ`,
sending a submodule `N ≤ M` to the preimage of `R (M ⧸ N)` along the quotient map `N.mkQ`. -/
@[expose] def upperClosure (R : ModulePreradical.{v, u} Λ) : ModuleClosureOperator.{v, u} Λ where
  cl M N := (R (ModuleCat.of Λ (M ⧸ N))).comap N.mkQ
  le_cl _ N x hx := by
    change N.mkQ x ∈ R (ModuleCat.of Λ (_ ⧸ N))
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx]
    exact Submodule.zero_mem _
  mono_cl M {N N'} h x hx := by
    change N'.mkQ x ∈ R (ModuleCat.of Λ (M ⧸ N'))
    exact R.map_mem (ModuleCat.ofHom (Submodule.factor h)) hx
  map_cl_le {M M'} f N := by
    rintro y ⟨x, hx, rfl⟩
    change (N.map f.hom).mkQ (f.hom x) ∈ R (ModuleCat.of Λ (M' ⧸ N.map f.hom))
    exact R.map_mem (ModuleCat.ofHom (N.mapQ (N.map f.hom) f.hom
      (Submodule.le_comap_map f.hom N))) hx

/-- Definitional unfolding of `upperClosure`. -/
lemma upperClosure_def (R : ModulePreradical.{v, u} Λ) (M : ModuleCat.{v} Λ)
    (N : Submodule Λ M) :
    (upperClosure R).cl M N = (R (ModuleCat.of Λ (M ⧸ N))).comap N.mkQ := rfl

/-- Evaluation of `upperClosure` on a module `M` and submodule `N`. -/
@[simp, grind =]
theorem upperClosure_apply (R : ModulePreradical.{v, u} Λ) (M : ModuleCat.{v} Λ)
    (N : Submodule Λ M) :
    upperClosure R M N = (R (ModuleCat.of Λ (M ⧸ N))).comap N.mkQ := rfl

/-- Evaluating `upperClosure R` on the zero submodule `⊥` recovers `R M`. -/
theorem upperClosure_bot (R : ModulePreradical.{v, u} Λ) (M : ModuleCat.{v} Λ) :
    upperClosure R M ⊥ = R M := by
  rw [upperClosure_apply]
  let e : ModuleCat.of Λ (M ⧸ (⊥ : Submodule Λ M)) ≅ M :=
    (Submodule.quotEquivOfEqBot ⊥ rfl).toModuleIso
  have he : ModuleCat.ofHom (⊥ : Submodule Λ M).mkQ ≫ e.hom = 𝟙 M := by ext x; rfl
  have heinv : e.inv = ModuleCat.ofHom (⊥ : Submodule Λ M).mkQ := by
    rw [← Category.id_comp e.inv, ← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hcomap := R.comap_iso e.symm
  rwa [Iso.symm_hom, heinv, ModuleCat.hom_ofHom] at hcomap

/-- The upper closure operator `upperClosure R` is idempotent whenever `R` is a radical. -/
theorem upperClosure_isIdempotent {R : ModulePreradical.{v, u} Λ} (hRad : R.IsRadical) :
    (upperClosure R).IsIdempotent := by
  rw [ModuleClosureOperator.isIdempotent_iff]
  intro M N
  let C : Submodule Λ M := upperClosure R M N
  have hmapC : R (ModuleCat.of Λ (M ⧸ N)) = C.map N.mkQ :=
    (Submodule.map_comap_eq_of_surjective N.mkQ_surjective _).symm
  let e : ModuleCat.of Λ ((M ⧸ N) ⧸ R (ModuleCat.of Λ (M ⧸ N))) ≅ ModuleCat.of Λ (M ⧸ C) :=
    (Submodule.quotEquivOfEq _ (C.map N.mkQ) hmapC).toModuleIso ≪≫
      quotQuotIsoQuotOfLE ((upperClosure R).le_apply M N)
  have hRC : R (ModuleCat.of Λ (M ⧸ C)) = ⊥ := by
    rw [← R.map_iso e, hRad (ModuleCat.of Λ (M ⧸ N)), Submodule.map_bot]
  change (R (ModuleCat.of Λ (M ⧸ C))).comap C.mkQ = C
  rw [hRC, Submodule.comap_bot, Submodule.ker_mkQ]

/-- The upper closure operator `upperClosure R` is weakly hereditary whenever `R` is idempotent. -/
theorem upperClosure_isWeaklyHereditary {R : ModulePreradical.{v, u} Λ}
    (hIdem : R.IsIdempotent) : (upperClosure R).IsWeaklyHereditary := by
  rw [ModuleClosureOperator.isWeaklyHereditary_def]
  intro M N
  rw [ModuleClosureOperator.isDense_iff, upperClosure_apply, ModuleCat.hom_ofHom]
  let C : Submodule Λ M := upperClosure R M N
  let Rq := ModuleCat.of Λ (R (ModuleCat.of Λ (M ⧸ N)))
  let q : C →ₗ[Λ] Rq :=
    (N.mkQ.comp C.subtype).codRestrict (R (ModuleCat.of Λ (M ⧸ N))) fun x ↦ x.2
  have hq_surj : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hq_ker : LinearMap.ker q =
      LinearMap.range (Submodule.inclusion ((upperClosure R).le_cl M N)) := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change N.mkQ x = 0 ↔
      ⟨x, hx⟩ ∈ LinearMap.range (Submodule.inclusion ((upperClosure R).le_cl M N))
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact ⟨fun hxN ↦ ⟨⟨x, hxN⟩, rfl⟩,
      fun ⟨y, hy⟩ ↦ (show (y : M) = x from congrArg Subtype.val hy) ▸ y.2⟩
  let e : ModuleCat.of Λ
      (C ⧸ LinearMap.range (Submodule.inclusion ((upperClosure R).le_cl M N))) ≅ Rq :=
    (Submodule.quotEquivOfEq _ (LinearMap.ker q) hq_ker.symm).toModuleIso ≪≫
      (q.quotKerEquivOfSurjective hq_surj).toModuleIso
  have hR_top : R (ModuleCat.of Λ
      (C ⧸ LinearMap.range (Submodule.inclusion ((upperClosure R).le_cl M N)))) = ⊤ := by
    rw [← R.comap_iso e, (R.isIdempotent_iff_top).mp hIdem (ModuleCat.of Λ (M ⧸ N)),
      Submodule.comap_top]
  change (R (ModuleCat.of Λ
    (C ⧸ LinearMap.range (Submodule.inclusion ((upperClosure R).le_cl M N))))).comap _ = ⊤
  rw [hR_top, Submodule.comap_top]

/-- The assignment `R ↦ upperClosure R` preserves and reflects the pointwise order. -/
theorem upperClosure_le_iff {R₁ R₂ : ModulePreradical.{v, u} Λ} :
    upperClosure R₁ ≤ upperClosure R₂ ↔ R₁ ≤ R₂ := by
  rw [ModuleClosureOperator.le_iff, ModulePreradical.le_def]
  refine ⟨fun h M ↦ ?_, fun h M N ↦ Submodule.comap_mono (h (ModuleCat.of Λ (M ⧸ N)))⟩
  have hbot := h M ⊥
  rwa [upperClosure_bot, upperClosure_bot] at hbot

/-- The mapping `R ↦ upperClosure R` is injective on `ModulePreradical.{v, u} Λ`. -/
theorem upperClosure_injective {R₁ R₂ : ModulePreradical.{v, u} Λ}
    (h : upperClosure R₁ = upperClosure R₂) : R₁ = R₂ :=
  le_antisymm (upperClosure_le_iff.mp h.le) (upperClosure_le_iff.mp h.ge)

end UpperClosure

section UpperOrthFactorization

variable {Λ : Type u} [Ring Λ]

/-- The upper orthogonal factorization system `(𝔼₂, 𝕄₂) = G(c^R)` associated to an idempotent
radical `R` on `ModuleCat.{v} Λ`. -/
@[expose] def upperOrthFactorization (R : ModulePreradical.{v, u} Λ) (hIdem : R.IsIdempotent)
    (hRad : R.IsRadical) : OrthFactorization (ModuleCat.{v} Λ) :=
  (OrderDual.ofDual (closureOrderIsoOrthFactorization
    ⟨upperClosure R, upperClosure_isIdempotent hRad,
      upperClosure_isWeaklyHereditary hIdem⟩)).1

/-- Definitional unfolding of `upperOrthFactorization`. -/
lemma upperOrthFactorization_def (R : ModulePreradical.{v, u} Λ) (hIdem : R.IsIdempotent)
    (hRad : R.IsRadical) :
    upperOrthFactorization R hIdem hRad =
      (OrderDual.ofDual (closureOrderIsoOrthFactorization
        ⟨upperClosure R, upperClosure_isIdempotent hRad,
          upperClosure_isWeaklyHereditary hIdem⟩)).1 := rfl

/-- Every morphism in the right class of `upperOrthFactorization R hIdem hRad` is a monomorphism.
-/
theorem upperOrthFactorization_right_le_monomorphisms (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    (upperOrthFactorization R hIdem hRad).right ≤ monomorphisms (ModuleCat.{v} Λ) := by
  rw [upperOrthFactorization_def, closureOrderIsoOrthFactorization_apply, OrderDual.ofDual_toDual]
  exact (upperClosure R).toOrthFactorization_right_le_monomorphisms
    (upperClosure_isIdempotent hRad) (upperClosure_isWeaklyHereditary hIdem)

/-- Characterization of the left class `𝔼₂` of `upperOrthFactorization R hIdem hRad`: a morphism
`e : M ⟶ M'` belongs to `𝔼₂` iff `R (M' ⧸ LinearMap.range e.hom) = ⊤`. -/
theorem mem_upperOrthFactorization_left_iff (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) {M M' : ModuleCat.{v} Λ} (e : M ⟶ M') :
    (upperOrthFactorization R hIdem hRad).left e ↔
      R (ModuleCat.of Λ (M' ⧸ LinearMap.range e.hom)) = ⊤ := by
  rw [upperOrthFactorization_def, closureOrderIsoOrthFactorization_apply, OrderDual.ofDual_toDual,
    ModuleClosureOperator.toOrthFactorization_left, ModuleClosureOperator.denseMorphisms_iff,
    ModuleClosureOperator.isDense_iff, upperClosure_apply]
  exact comap_mkQ_eq_top_iff (LinearMap.range e.hom) _

/-- Characterization of the right class `𝕄₂` of `upperOrthFactorization R hIdem hRad`: a morphism
`m : M ⟶ M'` belongs to `𝕄₂` iff `m` is a monomorphism and
`R (M' ⧸ LinearMap.range m.hom) = ⊥`. -/
theorem mem_upperOrthFactorization_right_iff (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) {M M' : ModuleCat.{v} Λ} (m : M ⟶ M') :
    (upperOrthFactorization R hIdem hRad).right m ↔
      Mono m ∧ R (ModuleCat.of Λ (M' ⧸ LinearMap.range m.hom)) = ⊥ := by
  rw [upperOrthFactorization_def, closureOrderIsoOrthFactorization_apply, OrderDual.ofDual_toDual,
    ModuleClosureOperator.toOrthFactorization_right, ModuleClosureOperator.closedMonomorphisms_iff,
    ModuleClosureOperator.isClosedHom_iff, upperClosure_apply]
  exact and_congr_right fun _ ↦ comap_mkQ_eq_self_iff (LinearMap.range m.hom) _

/-- The pullback square `(c^R M' (range f), R (M' ⧸ range f), M', M' ⧸ range f)` of diagram
(4.1), together with epimorphism of the top horizontal projection `π'`. -/
theorem isPullback_upperClosure (R : ModulePreradical.{v, u} Λ) {M M' : ModuleCat.{v} Λ}
    (f : M ⟶ M') :
    let N := LinearMap.range f.hom
    let Q := ModuleCat.of Λ (M' ⧸ N)
    let P := ModuleCat.of Λ (upperClosure R M' N)
    let m : P ⟶ M' := ModuleCat.ofHom (upperClosure R M' N).subtype
    let π : M' ⟶ Q := ModuleCat.ofHom N.mkQ
    let ιR : ModuleCat.of Λ (R Q) ⟶ Q := ModuleCat.ofHom (R Q).subtype
    let π' : P ⟶ ModuleCat.of Λ (R Q) :=
      ModuleCat.ofHom (π.hom.restrict (p := upperClosure R M' N) (q := R Q) fun _ hx ↦ hx)
    IsPullback m π' π ιR ∧ Epi π' := by
  intro N Q P m π ιR π'
  refine ⟨isPullback_comap π (R Q), ?_⟩
  rw [ModuleCat.epi_iff_surjective]
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := N.mkQ_surjective y
  exact ⟨⟨x, hy⟩, rfl⟩

/-- Unique characterization of the left factor `e : M ⟶ c^R M' (range f)` in diagram (4.1) as
the unique morphism into `P` satisfying `e ≫ m = f` and `e ≫ π' = 0`, together with membership of
`(e, m)` in `(𝔼₂, 𝕄₂)`. -/
theorem existsUnique_upperFactorization_hom (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) {M M' : ModuleCat.{v} Λ} (f : M ⟶ M') :
    let N := LinearMap.range f.hom
    let Q := ModuleCat.of Λ (M' ⧸ N)
    let P := ModuleCat.of Λ (upperClosure R M' N)
    let m : P ⟶ M' := ModuleCat.ofHom (upperClosure R M' N).subtype
    let π' : P ⟶ ModuleCat.of Λ (R Q) :=
      ModuleCat.ofHom
        ((ModuleCat.ofHom N.mkQ : M' ⟶ Q).hom.restrict
          (p := upperClosure R M' N) (q := R Q) fun _ hx ↦ hx)
    let e : M ⟶ P := ModuleCat.ofHom (f.hom.codRestrict (upperClosure R M' N) fun x ↦
      (upperClosure R).le_apply M' N (LinearMap.mem_range_self f.hom x))
    (upperOrthFactorization R hIdem hRad).left e ∧
      (upperOrthFactorization R hIdem hRad).right m ∧
      (∃! e' : M ⟶ P, e' ≫ m = f ∧ e' ≫ π' = 0) ∧
      (e ≫ m = f ∧ e ≫ π' = 0) := by
  intro N Q P m π' e
  have hem : e ≫ m = f := by ext x; rfl
  have heπ : e ≫ π' = 0 := by
    ext x
    change (N.mkQ (f.hom x) : M' ⧸ N) = 0
    exact (Submodule.Quotient.mk_eq_zero N).mpr (LinearMap.mem_range_self f.hom x)
  have he_left : (upperOrthFactorization R hIdem hRad).left e := by
    rw [upperOrthFactorization_def, closureOrderIsoOrthFactorization_apply,
      OrderDual.ofDual_toDual, ModuleClosureOperator.toOrthFactorization_left,
      ModuleClosureOperator.denseMorphisms_iff]
    exact ((upperClosure R).closureFactorizationData
      (upperClosure_isIdempotent hRad) (upperClosure_isWeaklyHereditary hIdem) f).hi
  have hm_right : (upperOrthFactorization R hIdem hRad).right m := by
    rw [upperOrthFactorization_def, closureOrderIsoOrthFactorization_apply,
      OrderDual.ofDual_toDual, ModuleClosureOperator.toOrthFactorization_right,
      ModuleClosureOperator.closedMonomorphisms_iff]
    exact ((upperClosure R).closureFactorizationData
      (upperClosure_isIdempotent hRad) (upperClosure_isWeaklyHereditary hIdem) f).hp
  refine ⟨he_left, hm_right, ⟨e, ⟨hem, heπ⟩, fun _ ⟨he'm, _⟩ ↦ ?_⟩, ⟨hem, heπ⟩⟩
  exact (cancel_mono m).mp (he'm.trans hem.symm)

end UpperOrthFactorization

section Theorem41

variable {Λ : Type u} [Ring Λ]

/-- Preradical recovered from a `ModuleClosureOperator` by evaluating on the zero submodule `⊥`. -/
@[expose] def ofClosureBot (c : ModuleClosureOperator.{v, u} Λ) : ModulePreradical.{v, u} Λ where
  obj M := c M ⊥
  map_le f := by have h := c.map_le f (⊥ : Submodule Λ _); rwa [Submodule.map_bot] at h

/-- Definitional unfolding of `ofClosureBot`. -/
lemma ofClosureBot_def (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ) :
    (ofClosureBot c).obj M = c M ⊥ := rfl

/-- Evaluation of `ofClosureBot`. -/
@[simp, grind =]
theorem ofClosureBot_apply (c : ModuleClosureOperator.{v, u} Λ) (M : ModuleCat.{v} Λ) :
    ofClosureBot c M = c M ⊥ := rfl

/-- Evaluating `ofClosureBot` on `upperClosure R` recovers `R`. -/
@[simp]
theorem ofClosureBot_upperClosure (R : ModulePreradical.{v, u} Λ) :
    ofClosureBot (upperClosure R) = R :=
  ModulePreradical.ext fun M ↦ upperClosure_bot R M

/-- `ofClosureBot c` is idempotent whenever `c` is weakly hereditary. -/
theorem ofClosureBot_isIdempotent {c : ModuleClosureOperator.{v, u} Λ}
    (hc_wh : c.IsWeaklyHereditary) : (ofClosureBot c).IsIdempotent := by
  rw [ModulePreradical.isIdempotent_iff]
  intro M
  have h := (ModuleClosureOperator.isWeaklyHereditary_iff c).mp hc_wh M ⊥
  rwa [Submodule.comap_bot, Submodule.ker_subtype] at h

/-- `ofClosureBot c` is a radical when `c` is idempotent and preserves quotients `K ≤ N ≤ M`. -/
theorem ofClosureBot_isRadical {c : ModuleClosureOperator.{v, u} Λ}
    (hc : c.IsIdempotent)
    (hquot : ∀ (M : ModuleCat.{v} Λ) (K N : Submodule Λ M), K ≤ N →
      c (ModuleCat.of Λ (M ⧸ K)) (N.map K.mkQ) = (c M N).map K.mkQ) :
    (ofClosureBot c).IsRadical := by
  rw [ModulePreradical.isRadical_iff]
  intro M
  rw [ofClosureBot_apply, ofClosureBot_apply]
  have h := hquot M (c M ⊥) (c M ⊥) le_rfl
  rwa [Submodule.mkQ_map_self, hc.cl_cl M ⊥, Submodule.mkQ_map_self] at h

/-- `upperClosure (ofClosureBot c)` recovers `c` when `c` satisfies the quotient condition. -/
theorem upperClosure_ofClosureBot {c : ModuleClosureOperator.{v, u} Λ}
    (hquot : ∀ (M : ModuleCat.{v} Λ) (K N : Submodule Λ M), K ≤ N →
      c (ModuleCat.of Λ (M ⧸ K)) (N.map K.mkQ) = (c M N).map K.mkQ) :
    upperClosure (ofClosureBot c) = c := by
  refine ModuleClosureOperator.ext fun M N ↦ ?_
  rw [upperClosure_apply, ofClosureBot_apply]
  have h := hquot M N N le_rfl
  rw [Submodule.mkQ_map_self] at h
  rw [h, comap_mkQ_map_self_of_le (c.le_apply M N)]

/-- **Theorem 4.1** (`[K, Theorem 7.2]`): an idempotent closure operator `c` has the form
`upperClosure R` for an idempotent radical `R` if and only if `c` is weakly hereditary and
`c_{M/K}(N/K) = c_M(N)/K` whenever `K ≤ N ≤ M`. -/
theorem exists_upperClosure_eq_iff {c : ModuleClosureOperator.{v, u} Λ} (hc : c.IsIdempotent) :
    (∃ R : ModulePreradical.{v, u} Λ, R.IsIdempotent ∧ R.IsRadical ∧ upperClosure R = c) ↔
      c.IsWeaklyHereditary ∧
        ∀ (M : ModuleCat.{v} Λ) (K N : Submodule Λ M), K ≤ N →
          c (ModuleCat.of Λ (M ⧸ K)) (N.map K.mkQ) = (c M N).map K.mkQ := by
  constructor
  · rintro ⟨R, hIdem, _, rfl⟩
    refine ⟨upperClosure_isWeaklyHereditary hIdem, fun M K N hKN ↦ ?_⟩
    let e := quotQuotIsoQuotOfLE hKN
    ext q
    obtain ⟨x, rfl⟩ := K.mkQ_surjective q
    change (N.map K.mkQ).mkQ (K.mkQ x) ∈ R (ModuleCat.of Λ ((M ⧸ K) ⧸ N.map K.mkQ)) ↔
      K.mkQ x ∈ ((R (ModuleCat.of Λ (M ⧸ N))).comap N.mkQ).map K.mkQ
    have hR : (N.map K.mkQ).mkQ (K.mkQ x) ∈ R (ModuleCat.of Λ ((M ⧸ K) ⧸ N.map K.mkQ)) ↔
        N.mkQ x ∈ R (ModuleCat.of Λ (M ⧸ N)) := by
      have hiso := R.comap_iso e
      have hmem :
          (N.map K.mkQ).mkQ (K.mkQ x) ∈ (R (ModuleCat.of Λ (M ⧸ N))).comap e.hom.hom ↔
            (N.map K.mkQ).mkQ (K.mkQ x) ∈ R (ModuleCat.of Λ ((M ⧸ K) ⧸ N.map K.mkQ)) := by
        rw [hiso]
      rw [← hmem, Submodule.mem_comap]
      change e.hom ((N.map K.mkQ).mkQ (K.mkQ x)) ∈ R (ModuleCat.of Λ (M ⧸ N)) ↔ _
      rw [quotQuotIsoQuotOfLE_hom_mk hKN x]
    rw [hR, Submodule.mem_map]
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    have heqN : N.mkQ y = N.mkQ x :=
      (Submodule.Quotient.eq N).mpr (hKN ((Submodule.Quotient.eq K).mp hyx))
    exact heqN ▸ hy
  · rintro ⟨hc_wh, hquot⟩
    exact ⟨ofClosureBot c, ofClosureBot_isIdempotent hc_wh,
      ofClosureBot_isRadical hc hquot, upperClosure_ofClosureBot hquot⟩

end Theorem41

section ConditionVIIAndTheorem42

variable {Λ : Type u} [Ring Λ]

/-- Condition `(vii)` on a pair of morphism classes `(E, M_prop)` on `ModuleCat.{v} Λ`: for any
submodules `K ≤ N ≤ M`, in the comparison diagram between factorizations `d` of `N ↪ M` and `d'`
of `N/K ↪ M/K`, any lift `δ : d.Z ⟶ d'.Z` satisfies `(i_KN ≫ d.i) ≫ δ = 0` and exhibits `d'.Z`
as a cokernel of `i_KN ≫ d.i`. -/
@[expose] def CondVII (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) : Prop :=
  ∀ {M : ModuleCat.{v} Λ} {K N : Submodule Λ M} (hKN : K ≤ N),
    let ι_N : ModuleCat.of Λ N ⟶ M := ModuleCat.ofHom N.subtype
    let ι_NK : ModuleCat.of Λ (N ⧸ K.comap N.subtype) ⟶ ModuleCat.of Λ (M ⧸ K) :=
      ModuleCat.ofHom (Submodule.mapQ (K.comap N.subtype) K N.subtype le_rfl)
    let q : ModuleCat.of Λ N ⟶ ModuleCat.of Λ (N ⧸ K.comap N.subtype) :=
      ModuleCat.ofHom (K.comap N.subtype).mkQ
    let i_KN : ModuleCat.of Λ K ⟶ ModuleCat.of Λ N :=
      ModuleCat.ofHom (Submodule.inclusion hKN)
    ∀ (d : MapFactorizationData E M_prop ι_N)
      (d' : MapFactorizationData E M_prop ι_NK) (δ : d.Z ⟶ d'.Z),
      d.i ≫ δ = q ≫ d'.i → δ ≫ d'.p = d.p ≫ ModuleCat.ofHom K.mkQ →
      ∃ hzero : (i_KN ≫ d.i) ≫ δ = 0, Nonempty (IsColimit (CokernelCofork.ofπ δ hzero))

/-- Definitional unfolding of `CondVII`. -/
lemma condVII_def (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondVII E M_prop = ∀ {M : ModuleCat.{v} Λ} {K N : Submodule Λ M} (hKN : K ≤ N)
      (d : MapFactorizationData E M_prop (ModuleCat.ofHom N.subtype))
      (d' : MapFactorizationData E M_prop
        (ModuleCat.ofHom (Submodule.mapQ (K.comap N.subtype) K N.subtype le_rfl)))
      (δ : d.Z ⟶ d'.Z),
      d.i ≫ δ = ModuleCat.ofHom (K.comap N.subtype).mkQ ≫ d'.i →
      δ ≫ d'.p = d.p ≫ ModuleCat.ofHom K.mkQ →
      ∃ hzero : (ModuleCat.ofHom (Submodule.inclusion hKN) ≫ d.i) ≫ δ = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ δ hzero)) := rfl

private lemma closureOfOrthFactorization_mapQ_eq_range
    (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M_prop]
    (hM : M_prop ≤ monomorphisms (ModuleCat.{v} Λ))
    {M : ModuleCat.{v} Λ} (K N : Submodule Λ M)
    (d' : MapFactorizationData E M_prop
      (ModuleCat.ofHom (Submodule.mapQ (K.comap N.subtype) K N.subtype le_rfl))) :
    closureOfOrthFactorization E M_prop hM (ModuleCat.of Λ (M ⧸ K)) (N.map K.mkQ) =
      LinearMap.range d'.p.hom := by
  have := IsOrthogonalFactorization.respectsIso_left E M_prop
  let ι_NK : ModuleCat.of Λ (N ⧸ K.comap N.subtype) ⟶ ModuleCat.of Λ (M ⧸ K) :=
    ModuleCat.ofHom (Submodule.mapQ (K.comap N.subtype) K N.subtype le_rfl)
  let f_NK : N →ₗ[Λ] N.map K.mkQ :=
    (K.mkQ.comp N.subtype).codRestrict (N.map K.mkQ) fun x ↦ Submodule.mem_map_of_mem x.2
  have hf_surj : Function.Surjective f_NK := by
    rintro ⟨_, x, hxN, rfl⟩; exact ⟨⟨x, hxN⟩, rfl⟩
  have hf_ker : LinearMap.ker f_NK = K.comap N.subtype := by
    ext ⟨x, _⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, Subtype.ext_iff]
    exact Submodule.Quotient.mk_eq_zero K
  let e_sub : ModuleCat.of Λ (N ⧸ K.comap N.subtype) ≅ ModuleCat.of Λ (N.map K.mkQ) :=
    (Submodule.quotEquivOfEq (K.comap N.subtype) (LinearMap.ker f_NK)
      hf_ker.symm).toModuleIso ≪≫ (f_NK.quotKerEquivOfSurjective hf_surj).toModuleIso
  have he_comp : e_sub.hom ≫ ModuleCat.ofHom (N.map K.mkQ).subtype = ι_NK := by
    ext ⟨_, _⟩; rfl
  have he_inv : e_sub.inv ≫ ι_NK = ModuleCat.ofHom (N.map K.mkQ).subtype := by
    rw [← he_comp, ← Category.assoc, e_sub.inv_hom_id, Category.id_comp]
  let d'' : MapFactorizationData E M_prop (ModuleCat.ofHom (N.map K.mkQ).subtype) :=
    { Z := d'.Z, i := e_sub.inv ≫ d'.i, p := d'.p
      fac := by rw [Category.assoc, d'.fac]; exact he_inv
      hi := (E.cancel_left_of_respectsIso e_sub.inv d'.i).mpr d'.hi, hp := d'.hp }
  exact closureOfOrthFactorization_eq_range E M_prop hM
    (X := ModuleCat.of Λ (M ⧸ K)) (N.map K.mkQ) d''

/-- For an orthogonal factorization system `(E, M_prop)` with `M_prop ≤ monomorphisms`,
condition `(vii)` holds iff the induced closure operator satisfies `c_{M/K}(N/K) = c_M(N)/K`
whenever `K ≤ N ≤ M`. -/
theorem condVII_iff_quotient (E M_prop : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M_prop] (hM : M_prop ≤ monomorphisms (ModuleCat.{v} Λ)) :
    CondVII E M_prop ↔
      ∀ (M : ModuleCat.{v} Λ) (K N : Submodule Λ M), K ≤ N →
        closureOfOrthFactorization E M_prop hM (ModuleCat.of Λ (M ⧸ K)) (N.map K.mkQ) =
          (closureOfOrthFactorization E M_prop hM M N).map K.mkQ := by
  let c := closureOfOrthFactorization E M_prop hM
  constructor
  · intro hVII M K N hKN
    let ι_N : ModuleCat.of Λ N ⟶ M := ModuleCat.ofHom N.subtype
    let ι_NK : ModuleCat.of Λ (N ⧸ K.comap N.subtype) ⟶ ModuleCat.of Λ (M ⧸ K) :=
      ModuleCat.ofHom (Submodule.mapQ (K.comap N.subtype) K N.subtype le_rfl)
    let q : ModuleCat.of Λ N ⟶ ModuleCat.of Λ (N ⧸ K.comap N.subtype) :=
      ModuleCat.ofHom (K.comap N.subtype).mkQ
    let d := factorizationData E M_prop ι_N
    let d' := factorizationData E M_prop ι_NK
    have hsq : d.i ≫ (d.p ≫ ModuleCat.ofHom K.mkQ) = (q ≫ d'.i) ≫ d'.p := by
      rw [← Category.assoc, d.fac, Category.assoc, d'.fac]; ext ⟨_, _⟩; rfl
    have hlift := IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d.i d'.p d.hi d'.hp
    let sq : CommSq (q ≫ d'.i) d.i d'.p (d.p ≫ ModuleCat.ofHom K.mkQ) := ⟨hsq.symm⟩
    obtain ⟨_, ⟨hcok⟩⟩ := hVII hKN d d' sq.lift sq.fac_left sq.fac_right
    have hepi_δ : Epi sq.lift := ⟨fun {Z} g₁ g₂ hg ↦ hcok.hom_ext fun j ↦ by
      cases j
      · dsimp; rw [Category.assoc, hg, ← Category.assoc]
      · simpa using hg⟩
    have hsurj_δ := (ModuleCat.epi_iff_surjective sq.lift).mp hepi_δ
    calc c (ModuleCat.of Λ (M ⧸ K)) (N.map K.mkQ)
        = LinearMap.range d'.p.hom := closureOfOrthFactorization_mapQ_eq_range E M_prop hM K N d'
      _ = (LinearMap.range sq.lift.hom).map d'.p.hom := by
          rw [LinearMap.range_eq_top.mpr hsurj_δ, LinearMap.range_eq_map]
      _ = LinearMap.range (sq.lift ≫ d'.p).hom := by rw [ModuleCat.hom_comp, LinearMap.range_comp]
      _ = (LinearMap.range d.p.hom).map K.mkQ := by
          rw [sq.fac_right, ModuleCat.hom_comp, LinearMap.range_comp, ModuleCat.hom_ofHom]
      _ = (c M N).map K.mkQ := by rw [closureOfOrthFactorization_eq_range E M_prop hM N d]
  · intro hquot M K N hKN ι_N ι_NK q i_KN d d' δ hleft hright
    have hzero : (i_KN ≫ d.i) ≫ δ = 0 := by
      have hiq : i_KN ≫ q = 0 := by
        ext ⟨x, hxK⟩; change (K.comap N.subtype).mkQ ⟨x, hKN hxK⟩ = 0
        exact (Submodule.Quotient.mk_eq_zero (K.comap N.subtype)).mpr hxK
      rw [Category.assoc, hleft, ← Category.assoc, hiq, zero_comp]
    refine ⟨hzero, ⟨?_⟩⟩
    have hmono_dp : Mono d.p := (monomorphisms.iff d.p).mp (hM d.p d.hp)
    have hmono_d'p : Mono d'.p := (monomorphisms.iff d'.p).mp (hM d'.p d'.hp)
    have hrange_eq : LinearMap.range (δ ≫ d'.p).hom = LinearMap.range d'.p.hom := by
      rw [hright, ModuleCat.hom_comp, LinearMap.range_comp,
        ← closureOfOrthFactorization_eq_range E M_prop hM N d,
        ← closureOfOrthFactorization_mapQ_eq_range E M_prop hM K N d']
      exact (hquot M K N hKN).symm
    have hsurj_δ : Function.Surjective δ.hom := fun y ↦ by
      obtain ⟨z, hz⟩ := hrange_eq.symm ▸ LinearMap.mem_range_self d'.p.hom y
      exact ⟨z, (ModuleCat.mono_iff_injective d'.p).mp hmono_d'p hz⟩
    have hepi_δ : Epi δ := (ModuleCat.epi_iff_surjective δ).mpr hsurj_δ
    have hker_δ : LinearMap.ker δ.hom ≤ LinearMap.range (i_KN ≫ d.i).hom := fun z hz ↦ by
      have hK_zero : K.mkQ (d.p z) = 0 := by
        have hcomp := congrArg (fun φ : d.Z ⟶ ModuleCat.of Λ (M ⧸ K) ↦ φ z) hright
        change (δ ≫ d'.p) z = K.mkQ (d.p z) at hcomp
        rw [CategoryTheory.comp_apply, LinearMap.mem_ker.mp hz, map_zero] at hcomp; exact hcomp.symm
      have hdp_mem : d.p z ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hK_zero
      refine ⟨⟨d.p z, hdp_mem⟩, (ModuleCat.mono_iff_injective d.p).mp hmono_dp ?_⟩
      change (d.i ≫ d.p) ⟨d.p z, hKN hdp_mem⟩ = d.p z; rw [d.fac]; rfl
    refine CokernelCofork.IsColimit.ofπ' δ hzero fun {A} k hk ↦ ?_
    have hker_le : LinearMap.ker δ.hom ≤ LinearMap.ker k.hom := fun z hz ↦ by
      obtain ⟨x, rfl⟩ := hker_δ hz
      exact LinearMap.mem_ker.mpr (congrArg (fun φ : ModuleCat.of Λ K ⟶ A ↦ φ x) hk)
    refine ⟨ModuleCat.ofHom ((LinearMap.ker δ.hom).liftQ k.hom hker_le ∘ₗ
      (δ.hom.quotKerEquivOfSurjective hsurj_δ).symm.toLinearMap), ?_⟩
    ext z
    have hinv : (δ.hom.quotKerEquivOfSurjective hsurj_δ).symm (δ.hom z) =
        (LinearMap.ker δ.hom).mkQ z := by
      apply (δ.hom.quotKerEquivOfSurjective hsurj_δ).injective
      rw [LinearEquiv.apply_symm_apply]; rfl
    change (LinearMap.ker δ.hom).liftQ k.hom hker_le
      ((δ.hom.quotKerEquivOfSurjective hsurj_δ).symm (δ.hom z)) = k.hom z
    rw [hinv]; rfl

/-- The upper orthogonal factorization system `upperOrthFactorization R hIdem hRad` satisfies
condition `(vii)`. -/
theorem upperOrthFactorization_condVII (R : ModulePreradical.{v, u} Λ) (hIdem : R.IsIdempotent)
    (hRad : R.IsRadical) :
    CondVII (upperOrthFactorization R hIdem hRad).left
      (upperOrthFactorization R hIdem hRad).right := by
  have hM := upperOrthFactorization_right_le_monomorphisms R hIdem hRad
  rw [condVII_iff_quotient _ _ hM]
  have hc_eq : closureOfOrthFactorization (upperOrthFactorization R hIdem hRad).left
      (upperOrthFactorization R hIdem hRad).right hM = upperClosure R := by
    have h_eq : OrderDual.toDual ⟨upperOrthFactorization R hIdem hRad, hM⟩ =
        closureOrderIsoOrthFactorization ⟨upperClosure R, upperClosure_isIdempotent hRad,
          upperClosure_isWeaklyHereditary hIdem⟩ := OrderDual.ofDual.injective (Subtype.ext rfl)
    exact congrArg Subtype.val ((closureOrderIsoOrthFactorization (Λ := Λ)).symm_apply_eq.mpr h_eq)
  intro M K N hKN; rw [hc_eq]
  exact ((exists_upperClosure_eq_iff (upperClosure_isIdempotent hRad)).mp
    ⟨R, hIdem, hRad, rfl⟩).2 M K N hKN

/-- **Theorem 4.2**: order-reversing bijection between idempotent radicals on `ModuleCat.{v} Λ`
and orthogonal factorization systems satisfying `M ≤ monomorphisms` and condition `(vii)`. -/
@[expose] def idempotentRadicalOrderIsoUpperOrthFactorization :
    { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsRadical } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
        fs.right ≤ monomorphisms (ModuleCat.{v} Λ) ∧ CondVII fs.left fs.right })ᵒᵈ where
  toFun R := OrderDual.toDual ⟨upperOrthFactorization R.1 R.2.1 R.2.2,
    upperOrthFactorization_right_le_monomorphisms R.1 R.2.1 R.2.2,
    upperOrthFactorization_condVII R.1 R.2.1 R.2.2⟩
  invFun s :=
    let fs := (OrderDual.ofDual s).1
    let hM : fs.right ≤ monomorphisms (ModuleCat.{v} Λ) := (OrderDual.ofDual s).2.1
    let hVII : CondVII fs.left fs.right := (OrderDual.ofDual s).2.2
    ⟨ofClosureBot (closureOfOrthFactorization fs.left fs.right hM),
      ofClosureBot_isIdempotent (closureOfOrthFactorization_isWeaklyHereditary fs.left fs.right hM),
      ofClosureBot_isRadical (closureOfOrthFactorization_isIdempotent fs.left fs.right hM)
        ((condVII_iff_quotient fs.left fs.right hM).mp hVII)⟩
  left_inv R := by
    apply Subtype.ext; refine ModulePreradical.ext fun M ↦ ?_
    simp only [OrderDual.ofDual_toDual, ofClosureBot_apply]
    let c_sub : { c : ModuleClosureOperator.{v, u} Λ // c.IsIdempotent ∧ c.IsWeaklyHereditary } :=
      ⟨upperClosure R.1, upperClosure_isIdempotent R.2.2, upperClosure_isWeaklyHereditary R.2.1⟩
    have hc_eq : ((closureOrderIsoOrthFactorization (Λ := Λ)).symm
        (closureOrderIsoOrthFactorization c_sub)).1 = upperClosure R.1 :=
      congrArg Subtype.val (closureOrderIsoOrthFactorization.left_inv c_sub)
    change ((closureOrderIsoOrthFactorization (Λ := Λ)).symm
      (closureOrderIsoOrthFactorization c_sub)).1 M ⊥ = R.1 M
    rw [hc_eq, upperClosure_bot]
  right_inv s := by
    refine OrderDual.ofDual.injective (Subtype.ext (OrthFactorization.ext_right ?_))
    simp only [OrderDual.ofDual_toDual]
    let fs := (OrderDual.ofDual s).1
    let hM : fs.right ≤ monomorphisms (ModuleCat.{v} Λ) := (OrderDual.ofDual s).2.1
    let hVII : CondVII fs.left fs.right := (OrderDual.ofDual s).2.2
    let c := closureOfOrthFactorization fs.left fs.right hM
    have huc : upperClosure (ofClosureBot c) = c :=
      upperClosure_ofClosureBot ((condVII_iff_quotient fs.left fs.right hM).mp hVII)
    ext X Y m
    rw [mem_upperOrthFactorization_right_iff,
      ← isClosedHom_closureOfOrthFactorization_iff fs.left fs.right hM m,
      ModuleClosureOperator.isClosedHom_iff, ← comap_mkQ_eq_self_iff (LinearMap.range m.hom)]
    exact and_congr_right fun _ ↦ by
      change upperClosure (ofClosureBot c) Y (LinearMap.range m.hom) = LinearMap.range m.hom ↔
        c Y (LinearMap.range m.hom) = LinearMap.range m.hom
      rw [huc]
  map_rel_iff' {R₁ R₂} := by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
    change upperOrthFactorization R₂.1 R₂.2.1 R₂.2.2 ≤
      upperOrthFactorization R₁.1 R₁.2.1 R₁.2.2 ↔ R₁.1 ≤ R₂.1
    rw [OrthFactorization.le_def]
    let c₁ : { c : ModuleClosureOperator.{v, u} Λ // c.IsIdempotent ∧ c.IsWeaklyHereditary } :=
      ⟨upperClosure R₁.1, upperClosure_isIdempotent R₁.2.2, upperClosure_isWeaklyHereditary R₁.2.1⟩
    let c₂ : { c : ModuleClosureOperator.{v, u} Λ // c.IsIdempotent ∧ c.IsWeaklyHereditary } :=
      ⟨upperClosure R₂.1, upperClosure_isIdempotent R₂.2.2, upperClosure_isWeaklyHereditary R₂.2.1⟩
    have h_iso := (closureOrderIsoOrthFactorization (Λ := Λ)).le_iff_le (x := c₁) (y := c₂)
    simp only [closureOrderIsoOrthFactorization_apply, OrderDual.toDual_le_toDual] at h_iso
    change (c₂.1.toOrthFactorization c₂.2.1 c₂.2.2).1 ≤
      (c₁.1.toOrthFactorization c₁.2.1 c₁.2.2).1 ↔ c₁.1 ≤ c₂.1 at h_iso
    rw [OrthFactorization.le_def, ModuleClosureOperator.toOrthFactorization_right,
      ModuleClosureOperator.toOrthFactorization_right] at h_iso
    rw [upperOrthFactorization_def, upperOrthFactorization_def,
      closureOrderIsoOrthFactorization_apply, closureOrderIsoOrthFactorization_apply,
      OrderDual.ofDual_toDual, OrderDual.ofDual_toDual,
      ModuleClosureOperator.toOrthFactorization_right,
      ModuleClosureOperator.toOrthFactorization_right]
    exact h_iso.trans upperClosure_le_iff

/-- Evaluation of `idempotentRadicalOrderIsoUpperOrthFactorization`. -/
@[simp, grind =]
theorem idempotentRadicalOrderIsoUpperOrthFactorization_apply
    (R : { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsRadical }) :
    idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ) R =
      OrderDual.toDual ⟨upperOrthFactorization R.1 R.2.1 R.2.2,
        upperOrthFactorization_right_le_monomorphisms R.1 R.2.1 R.2.2,
        upperOrthFactorization_condVII R.1 R.2.1 R.2.2⟩ := rfl

/-- Evaluation of `idempotentRadicalOrderIsoUpperOrthFactorization.symm`. -/
@[simp, grind =]
theorem idempotentRadicalOrderIsoUpperOrthFactorization_symm_apply
    (s : ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
      fs.right ≤ monomorphisms (ModuleCat.{v} Λ) ∧ CondVII fs.left fs.right })ᵒᵈ) :
    ((idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).symm s).1 =
      ofClosureBot (closureOfOrthFactorization (OrderDual.ofDual s).1.left
        (OrderDual.ofDual s).1.right (OrderDual.ofDual s).2.1) := rfl

end ConditionVIIAndTheorem42

section ULiftColon

/-- Left colon ideal `(N : a) = { r : Λ | r • a ∈ N }` of `a` relative to `N ≤ M`. -/
@[expose] def colonIdeal {Λ : Type u} [Ring Λ] {M : Type*} [AddCommGroup M] [Module Λ M]
    (N : Submodule Λ M) (a : M) : Submodule Λ Λ where
  carrier := { r : Λ | r • a ∈ N }
  zero_mem' := by simp
  add_mem' {r s} hr hs := by change (r + s) • a ∈ N; rw [add_smul]; exact N.add_mem hr hs
  smul_mem' c r hr := by
    change (c • r) • a ∈ N; rw [smul_eq_mul, mul_smul]; exact N.smul_mem c hr

/-- Definitional unfolding of `colonIdeal`. -/
lemma colonIdeal_def {Λ : Type u} [Ring Λ] {M : Type*} [AddCommGroup M] [Module Λ M]
    (N : Submodule Λ M) (a : M) : (colonIdeal N a : Set Λ) = { r : Λ | r • a ∈ N } := rfl

/-- Element membership in `colonIdeal`. -/
@[simp, grind =]
theorem mem_colonIdeal_iff {Λ : Type u} [Ring Λ] {M : Type*} [AddCommGroup M] [Module Λ M]
    (N : Submodule Λ M) (a : M) (r : Λ) : r ∈ colonIdeal N a ↔ r • a ∈ N := Iff.rfl

/-- Monotonicity of `colonIdeal` in the submodule argument. -/
theorem colonIdeal_mono {Λ : Type u} [Ring Λ] {M : Type*} [AddCommGroup M] [Module Λ M]
    {N₁ N₂ : Submodule Λ M} (h : N₁ ≤ N₂) (a : M) : colonIdeal N₁ a ≤ colonIdeal N₂ a :=
  fun _ hr ↦ h hr

/-- The colon ideal of `⊤` is `⊤`. -/
@[simp]
theorem colonIdeal_top {Λ : Type u} [Ring Λ] {M : Type*} [AddCommGroup M] [Module Λ M] (a : M) :
    colonIdeal (⊤ : Submodule Λ M) a = ⊤ := eq_top_iff.mpr fun _ _ ↦ Submodule.mem_top

/-- Universe-lifted left regular module `ULift.{v} Λ` in `ModuleCat.{max u v} Λ`. -/
@[expose]
def uliftRingMod (Λ : Type u) [Ring Λ] : ModuleCat.{max u v} Λ := ModuleCat.of Λ (ULift.{v} Λ)

/-- Definitional unfolding of `uliftRingMod`. -/
lemma uliftRingMod_def (Λ : Type u) [Ring Λ] :
    uliftRingMod.{v, u} Λ = ModuleCat.of Λ (ULift.{v} Λ) := rfl

/-- Universe-lifted colon ideal `(N : a)` inside `uliftRingMod.{v, u} Λ`. -/
@[expose] def uliftColonIdeal {Λ : Type u} [Ring Λ] {M : ModuleCat.{max u v} Λ}
    (N : Submodule Λ M) (a : M) : Submodule Λ (uliftRingMod.{v, u} Λ) :=
  (colonIdeal N a).comap ULift.moduleEquiv.toLinearMap

/-- Definitional unfolding of `uliftColonIdeal`. -/
lemma uliftColonIdeal_def {Λ : Type u} [Ring Λ] {M : ModuleCat.{max u v} Λ}
    (N : Submodule Λ M) (a : M) :
    uliftColonIdeal.{v, u} N a = (colonIdeal N a).comap ULift.moduleEquiv.toLinearMap := rfl

/-- Element membership in `uliftColonIdeal`. -/
@[simp, grind =]
theorem mem_uliftColonIdeal_iff {Λ : Type u} [Ring Λ] {M : ModuleCat.{max u v} Λ}
    (N : Submodule Λ M) (a : M) (r : uliftRingMod.{v, u} Λ) :
    r ∈ uliftColonIdeal N a ↔ r.down • a ∈ N := Iff.rfl

/-- Monotonicity of `uliftColonIdeal` in the submodule argument. -/
theorem uliftColonIdeal_mono {Λ : Type u} [Ring Λ] {M : ModuleCat.{max u v} Λ}
    {N₁ N₂ : Submodule Λ M} (h : N₁ ≤ N₂) (a : M) :
    uliftColonIdeal N₁ a ≤ uliftColonIdeal N₂ a := fun _ hr ↦ h hr

/-- The universe-lifted colon ideal of `⊤` is `⊤`. -/
@[simp]
theorem uliftColonIdeal_top {Λ : Type u} [Ring Λ] {M : ModuleCat.{max u v} Λ} (a : M) :
    uliftColonIdeal (⊤ : Submodule Λ M) a = ⊤ := eq_top_iff.mpr fun _ _ ↦ Submodule.mem_top

end ULiftColon

section Proposition43

variable {Λ : Type u} [Ring Λ]

private lemma closure_comap_subtype_map_le (c : ModuleClosureOperator.{v, u} Λ)
    {M : ModuleCat.{v} Λ} {K N : Submodule Λ M} (hKN : K ≤ N) :
    (c (ModuleCat.of Λ N) (K.comap N.subtype)).map N.subtype ≤ N ⊓ c M K := by
  refine le_inf (Submodule.map_subtype_le _ _) ?_
  have hle := c.map_le (ModuleCat.ofHom N.subtype) (K.comap N.subtype)
  have hmap : (K.comap N.subtype).map N.subtype = K := by
    rw [Submodule.map_comap_eq_self]; simpa [Submodule.range_subtype] using hKN
  rwa [ModuleCat.hom_ofHom, hmap] at hle

private lemma mono_mapQ_quot_comap {M : ModuleCat.{v} Λ} (K N : Submodule Λ M) :
    Mono (ModuleCat.ofHom (Submodule.mapQ (K.comap N.subtype) K N.subtype le_rfl)) := by
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective (K.comap N.subtype) q
  change K.mkQ x = 0 at hq
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  exact (Submodule.Quotient.mk_eq_zero (K.comap N.subtype)).mpr hq

/-- Equivalence of conditions `(a)`, `(b)`, and `(c)` of Proposition 4.3 for a preradical `R`
on `ModuleCat.{v} Λ` in any universe `v`. -/
theorem isHereditary_tfae_abc_of_upperClosure (R : ModulePreradical.{v, u} Λ) :
    List.TFAE [R.IsHereditary,
       ∀ {M : ModuleCat.{v} Λ} {K N : Submodule Λ M}, K ≤ N → N ≤ upperClosure R M K →
         (upperClosure R (ModuleCat.of Λ N) (K.comap N.subtype)).map N.subtype = N,
       ∀ {M : ModuleCat.{v} Λ} {K N : Submodule Λ M}, K ≤ N →
         (upperClosure R (ModuleCat.of Λ N) (K.comap N.subtype)).map N.subtype =
           N ⊓ upperClosure R M K] := by
  tfae_have 1 → 3 := fun hHer M K N hKN ↦ by
    refine le_antisymm (closure_comap_subtype_map_le (upperClosure R) hKN) ?_
    rintro x ⟨hxN, hx⟩
    change K.mkQ x ∈ R (ModuleCat.of Λ (M ⧸ K)) at hx
    let ι : ModuleCat.of Λ (N ⧸ K.comap N.subtype) ⟶ ModuleCat.of Λ (M ⧸ K) :=
      ModuleCat.ofHom (Submodule.mapQ (K.comap N.subtype) K N.subtype le_rfl)
    have hR := (R.isHereditary_iff_comap_of_mono).mp hHer ι (mono_mapQ_quot_comap K N)
    have hmem : (K.comap N.subtype).mkQ ⟨x, hxN⟩ ∈ R (ModuleCat.of Λ (N ⧸ K.comap N.subtype)) := by
      rw [hR, Submodule.mem_comap]; exact hx
    exact ⟨⟨x, hxN⟩, hmem, rfl⟩
  tfae_have 3 → 2 := fun h M K N hKN hN_le ↦ by rw [h hKN, inf_of_le_left hN_le]
  tfae_have 2 → 1 := fun h ↦ by
    rw [ModulePreradical.isHereditary_iff]; intro M N
    refine le_antisymm (R.map_subtype_le_inf N) ?_
    let N' : Submodule Λ M := R M ⊓ N
    have hsub := h (K := (⊥ : Submodule Λ M)) (N := N') bot_le
      (by rw [upperClosure_bot]; exact inf_le_left)
    have hbot : (⊥ : Submodule Λ M).comap N'.subtype = ⊥ := by
      rw [Submodule.comap_bot, Submodule.ker_subtype]
    rw [hbot, upperClosure_bot] at hsub
    have hincl : (R (ModuleCat.of Λ N')).map
        (ModuleCat.ofHom (Submodule.inclusion (inf_le_right : N' ≤ N))).hom ≤
        R (ModuleCat.of Λ N) := R.map_le _
    rw [ModuleCat.hom_ofHom] at hincl
    have hmap := Submodule.map_mono (f := N.subtype) hincl
    rwa [← Submodule.map_comp, Submodule.subtype_comp_inclusion N' N inf_le_right, hsub] at hmap
  tfae_finish

/-- **Proposition 4.3** (`[K, Proposition 7.8]`): four-way equivalence characterizing hereditary
preradicals in terms of `upperClosure R` and universe-lifted colon ideals over
`ModuleCat.{max u v} Λ`. -/
theorem isHereditary_tfae_of_upperClosure (R : ModulePreradical.{max u v, u} Λ) :
    List.TFAE [R.IsHereditary,
       ∀ {M : ModuleCat.{max u v} Λ} {K N : Submodule Λ M}, K ≤ N → N ≤ upperClosure R M K →
         (upperClosure R (ModuleCat.of Λ N) (K.comap N.subtype)).map N.subtype = N,
       ∀ {M : ModuleCat.{max u v} Λ} {K N : Submodule Λ M}, K ≤ N →
         (upperClosure R (ModuleCat.of Λ N) (K.comap N.subtype)).map N.subtype =
           N ⊓ upperClosure R M K,
       ∀ {M : ModuleCat.{max u v} Λ} (N : Submodule Λ M) (a : M),
         upperClosure R (uliftRingMod.{v, u} Λ) (uliftColonIdeal N a) =
           uliftColonIdeal (upperClosure R M N) a] := by
  have habc := isHereditary_tfae_abc_of_upperClosure R
  tfae_have 1 ↔ 2 := habc.out 1 2
  tfae_have 1 ↔ 3 := habc.out 1 3
  tfae_have 1 → 4 := fun hHer M N a ↦ by
    let φ : uliftRingMod.{v, u} Λ ⟶ M :=
      ModuleCat.ofHom ((LinearMap.toSpanSingleton Λ M a).comp ULift.moduleEquiv.toLinearMap)
    refine le_antisymm ((upperClosure R).cl_comap_le φ N) ?_
    intro r hr; rw [mem_uliftColonIdeal_iff, upperClosure_apply, Submodule.mem_comap] at hr
    have hker : uliftColonIdeal N a ≤ LinearMap.ker (N.mkQ.comp φ.hom) := fun _ hs ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]; exact hs
    let ψ : ModuleCat.of Λ (uliftRingMod.{v, u} Λ ⧸ uliftColonIdeal N a) ⟶
        ModuleCat.of Λ (M ⧸ N) :=
      ModuleCat.ofHom ((uliftColonIdeal N a).liftQ (N.mkQ.comp φ.hom) hker)
    have hmono : Mono ψ := by
      rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]; intro q hq
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change N.mkQ (s.down • a) = 0 at hq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      exact (Submodule.Quotient.mk_eq_zero _).mpr hq
    have hR := (R.isHereditary_iff_comap_of_mono).mp hHer ψ hmono
    rw [upperClosure_apply, Submodule.mem_comap, hR, Submodule.mem_comap]; exact hr
  tfae_have 4 → 1 := fun hCol ↦ by
    rw [ModulePreradical.isHereditary_iff]; intro M N
    refine le_antisymm (R.map_subtype_le_inf N) ?_
    rintro a ⟨haR, haN⟩; let aN : ModuleCat.of Λ N := ⟨a, haN⟩
    have hbot_eq : uliftColonIdeal (⊥ : Submodule Λ M) a =
        uliftColonIdeal (⊥ : Submodule Λ (ModuleCat.of Λ N)) aN := by
      ext r; simp only [mem_uliftColonIdeal_iff, Submodule.mem_bot]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    let oneU : uliftRingMod.{v, u} Λ := ULift.up (1 : Λ)
    have h1 : oneU ∈ uliftColonIdeal (R (ModuleCat.of Λ N)) aN := by
      rw [← upperClosure_bot R (ModuleCat.of Λ N), ← hCol ⊥ aN, ← hbot_eq, hCol ⊥ a,
        upperClosure_bot, mem_uliftColonIdeal_iff]; simpa [oneU] using haR
    rw [mem_uliftColonIdeal_iff] at h1; change (1 : Λ) • aN ∈ R (ModuleCat.of Λ N) at h1
    rw [one_smul] at h1; exact ⟨aN, h1, rfl⟩
  tfae_finish

/-- Specialization of Proposition 4.3 to `ModuleCat.{u} Λ` using `ModuleCat.of Λ Λ` directly
without `ULift`. -/
theorem isHereditary_tfae_of_upperClosure_self (R : ModulePreradical.{u, u} Λ) :
    List.TFAE [R.IsHereditary,
       ∀ {M : ModuleCat.{u} Λ} {K N : Submodule Λ M}, K ≤ N → N ≤ upperClosure R M K →
         (upperClosure R (ModuleCat.of Λ N) (K.comap N.subtype)).map N.subtype = N,
       ∀ {M : ModuleCat.{u} Λ} {K N : Submodule Λ M}, K ≤ N →
         (upperClosure R (ModuleCat.of Λ N) (K.comap N.subtype)).map N.subtype =
           N ⊓ upperClosure R M K,
       ∀ {M : ModuleCat.{u} Λ} (N : Submodule Λ M) (a : M),
         upperClosure R (ModuleCat.of Λ Λ) (colonIdeal N a) =
           colonIdeal (upperClosure R M N) a] := by
  have htfae := isHereditary_tfae_of_upperClosure.{0, u} R
  have habc := isHereditary_tfae_abc_of_upperClosure R
  tfae_have 1 ↔ 2 := habc.out 1 2
  tfae_have 1 ↔ 3 := habc.out 1 3
  tfae_have 1 ↔ 4 :=
    (htfae.out 1 4).trans <| forall_congr' fun M ↦ forall_congr' fun N ↦ forall_congr' fun a ↦ by
      let e : uliftRingMod.{0, u} Λ ≅ ModuleCat.of Λ Λ := ULift.moduleEquiv.toModuleIso
      have hcl := (upperClosure R).cl_comap_iso e (colonIdeal N a)
      change upperClosure R (uliftRingMod.{0, u} Λ) (uliftColonIdeal N a) = _ at hcl
      rw [hcl, show uliftColonIdeal (upperClosure R M N) a =
        (colonIdeal (upperClosure R M N) a).comap e.hom.hom from rfl]
      exact (Submodule.comap_injective_of_surjective
        ((ModuleCat.epi_iff_surjective e.hom).mp inferInstance)).eq_iff
  tfae_finish

end Proposition43

section ConditionsVIIItoXAndTheorem45

variable {Λ : Type u} [Ring Λ]

/-- Condition `(viii)` on `E` in `ModuleCat.{v} Λ`: `E (e' ≫ f) → Mono e' → Mono f → E e'`. -/
@[expose] def CondVIII (E : MorphismProperty (ModuleCat.{v} Λ)) : Prop :=
  ∀ {A B C : ModuleCat.{v} Λ} (e : A ⟶ C) (e' : A ⟶ B) (f : B ⟶ C),
    E e → Mono e' → Mono f → e' ≫ f = e → E e'

/-- Definitional unfolding of `CondVIII`. -/
lemma condVIII_def (E : MorphismProperty (ModuleCat.{v} Λ)) :
    CondVIII E = ∀ {A B C : ModuleCat.{v} Λ} (e : A ⟶ C) (e' : A ⟶ B) (f : B ⟶ C),
      E e → Mono e' → Mono f → e' ≫ f = e → E e' := rfl

/-- Condition `(ix)` on `(E, M_prop)` in `ModuleCat.{v} Λ`: pullback comparison from `K ↪ M` to
`N ↪ M` stays in `E`. -/
@[expose] def CondIX (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) : Prop :=
  ∀ {M : ModuleCat.{v} Λ} {K N : Submodule Λ M} (hKN : K ≤ N)
    (d : MapFactorizationData E M_prop (ModuleCat.ofHom K.subtype))
    {P : ModuleCat.{v} Λ} (p₁ : P ⟶ ModuleCat.of Λ N) (p₂ : P ⟶ d.Z),
    IsPullback p₁ p₂ (ModuleCat.ofHom N.subtype) d.p →
      ∀ (φ : ModuleCat.of Λ K ⟶ P),
        φ ≫ p₁ = ModuleCat.ofHom (Submodule.inclusion hKN) → φ ≫ p₂ = d.i → E φ

/-- Definitional unfolding of `CondIX`. -/
lemma condIX_def (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondIX E M_prop = ∀ {M : ModuleCat.{v} Λ} {K N : Submodule Λ M} (hKN : K ≤ N)
      (d : MapFactorizationData E M_prop (ModuleCat.ofHom K.subtype))
      {P : ModuleCat.{v} Λ} (p₁ : P ⟶ ModuleCat.of Λ N) (p₂ : P ⟶ d.Z),
      IsPullback p₁ p₂ (ModuleCat.ofHom N.subtype) d.p →
        ∀ (φ : ModuleCat.of Λ K ⟶ P),
          φ ≫ p₁ = ModuleCat.ofHom (Submodule.inclusion hKN) → φ ≫ p₂ = d.i → E φ := rfl

/-- Inclusion `uliftColonIdeal N a ≤ uliftColonIdeal (LinearMap.range d.p.hom) a`. -/
theorem uliftColonIdeal_le_range {E M_prop : MorphismProperty (ModuleCat.{max u v} Λ)}
    {M : ModuleCat.{max u v} Λ} {N : Submodule Λ M}
    (d : MapFactorizationData E M_prop (ModuleCat.ofHom N.subtype)) (a : M) :
    uliftColonIdeal N a ≤ uliftColonIdeal (LinearMap.range d.p.hom) a := by
  refine uliftColonIdeal_mono (fun x hx ↦ ?_) a
  exact ⟨d.i ⟨x, hx⟩, congrArg (fun φ : ModuleCat.of Λ N ⟶ M ↦ φ ⟨x, hx⟩) d.fac⟩

/-- Inclusion `colonIdeal N a ≤ colonIdeal (LinearMap.range d.p.hom) a` in `ModuleCat.{u} Λ`. -/
theorem colonIdeal_le_range {E M_prop : MorphismProperty (ModuleCat.{u} Λ)}
    {M : ModuleCat.{u} Λ} {N : Submodule Λ M}
    (d : MapFactorizationData E M_prop (ModuleCat.ofHom N.subtype)) (a : M) :
    colonIdeal N a ≤ colonIdeal (LinearMap.range d.p.hom) a := by
  refine colonIdeal_mono (fun x hx ↦ ?_) a
  exact ⟨d.i ⟨x, hx⟩, congrArg (fun φ : ModuleCat.of Λ N ⟶ M ↦ φ ⟨x, hx⟩) d.fac⟩

/-- Condition `(x)` on `(E, M_prop)` over `ModuleCat.{max u v} Λ`: `uliftColonIdeal` preserves
`(E, M_prop)`-factorizations of submodule inclusions. -/
@[expose] def CondX (E M_prop : MorphismProperty (ModuleCat.{max u v} Λ)) : Prop :=
  ∀ {M : ModuleCat.{max u v} Λ} (N : Submodule Λ M) (a : M)
    (d : MapFactorizationData E M_prop (ModuleCat.ofHom N.subtype)),
    E (ModuleCat.ofHom (Submodule.inclusion (uliftColonIdeal_le_range d a))) ∧
      M_prop (ModuleCat.ofHom (uliftColonIdeal (LinearMap.range d.p.hom) a).subtype)

/-- Definitional unfolding of `CondX`. -/
lemma condX_def (E M_prop : MorphismProperty (ModuleCat.{max u v} Λ)) :
    CondX E M_prop = ∀ {M : ModuleCat.{max u v} Λ} (N : Submodule Λ M) (a : M)
      (d : MapFactorizationData E M_prop (ModuleCat.ofHom N.subtype)),
      E (ModuleCat.ofHom (Submodule.inclusion (uliftColonIdeal_le_range d a))) ∧
        M_prop (ModuleCat.ofHom (uliftColonIdeal (LinearMap.range d.p.hom) a).subtype) := rfl

/-- Direct version of condition `(x)` over `ModuleCat.{u} Λ` using `colonIdeal`. -/
@[expose] def CondXSelf (E M_prop : MorphismProperty (ModuleCat.{u} Λ)) : Prop :=
  ∀ {M : ModuleCat.{u} Λ} (N : Submodule Λ M) (a : M)
    (d : MapFactorizationData E M_prop (ModuleCat.ofHom N.subtype)),
    E (ModuleCat.ofHom (Submodule.inclusion (colonIdeal_le_range d a))) ∧
      M_prop (ModuleCat.ofHom (colonIdeal (LinearMap.range d.p.hom) a).subtype)

/-- Definitional unfolding of `CondXSelf`. -/
lemma condXSelf_def (E M_prop : MorphismProperty (ModuleCat.{u} Λ)) :
    CondXSelf E M_prop = ∀ {M : ModuleCat.{u} Λ} (N : Submodule Λ M) (a : M)
      (d : MapFactorizationData E M_prop (ModuleCat.ofHom N.subtype)),
      E (ModuleCat.ofHom (Submodule.inclusion (colonIdeal_le_range d a))) ∧
        M_prop (ModuleCat.ofHom (colonIdeal (LinearMap.range d.p.hom) a).subtype) := rfl

/-- Under isomorphism invariance of `E` and `M_prop`, `CondX.{0, u}` agrees with `CondXSelf`. -/
theorem condX_iff_self (E M_prop : MorphismProperty (ModuleCat.{u} Λ))
    [E.RespectsIso] [M_prop.RespectsIso] : CondX.{0, u} E M_prop ↔ CondXSelf E M_prop := by
  let e : uliftRingMod.{0, u} Λ ≅ ModuleCat.of Λ Λ := ULift.moduleEquiv.toModuleIso
  let equivSub {M : ModuleCat.{u} Λ} (S : Submodule Λ M) (a : M) :
      ModuleCat.of Λ (uliftColonIdeal.{0, u} S a) ≅ ModuleCat.of Λ (colonIdeal S a) :=
    LinearEquiv.toModuleIso
      { toLinearMap := (ULift.moduleEquiv.toLinearMap).restrict
          (p := uliftColonIdeal.{0, u} S a) (q := colonIdeal S a) fun _ hx ↦ hx
        invFun := fun ⟨r, hr⟩ ↦ ⟨ULift.up r, hr⟩
        left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine forall₄_congr fun M N a d ↦ ?_
  let e₁ := equivSub N a; let e₂ := equivSub (LinearMap.range d.p.hom) a
  have h1 : e₁.hom ≫ ModuleCat.ofHom (Submodule.inclusion (colonIdeal_le_range d a)) =
      ModuleCat.ofHom (Submodule.inclusion (uliftColonIdeal_le_range d a)) ≫ e₂.hom := by
    ext ⟨_, _⟩; rfl
  have h2 : e₂.hom ≫ ModuleCat.ofHom (colonIdeal (LinearMap.range d.p.hom) a).subtype =
      ModuleCat.ofHom (uliftColonIdeal (LinearMap.range d.p.hom) a).subtype ≫ e.hom := by
    ext ⟨_, _⟩; rfl
  refine and_congr ?_ ?_
  · rw [← E.cancel_left_of_respectsIso e₁.hom, h1, E.cancel_right_of_respectsIso]
  · rw [← M_prop.cancel_left_of_respectsIso e₂.hom, h2, M_prop.cancel_right_of_respectsIso]

private lemma range_le_range_of_comp {A B C : ModuleCat.{v} Λ}
    (e : A ⟶ C) (e' : A ⟶ B) (f : B ⟶ C) (hfac : e' ≫ f = e) :
    LinearMap.range e.hom ≤ LinearMap.range f.hom := by
  rintro c ⟨a, rfl⟩; exact ⟨e' a, congrArg (fun φ : A ⟶ C ↦ φ a) hfac⟩

private lemma mem_of_range_inclusion {E : MorphismProperty (ModuleCat.{v} Λ)} [E.RespectsIso]
    {A B C : ModuleCat.{v} Λ} (e : A ⟶ C) (e' : A ⟶ B) (f : B ⟶ C)
    [Mono e] [Mono f] (hfac : e' ≫ f = e) (hKN : LinearMap.range e.hom ≤ LinearMap.range f.hom)
    (hincl : E (ModuleCat.ofHom (Submodule.inclusion hKN))) : E e' := by
  let eA := rangeSubmoduleIso e; let eB := rangeSubmoduleIso f
  have hcomm : eA.hom ≫ ModuleCat.ofHom (Submodule.inclusion hKN) = e' ≫ eB.hom := by
    apply (cancel_mono (ModuleCat.ofHom (LinearMap.range f.hom).subtype)).mp
    rw [Category.assoc, Category.assoc, rangeSubmoduleIso_hom_subtype f, hfac]
    have hφN : ModuleCat.ofHom (Submodule.inclusion hKN) ≫
        ModuleCat.ofHom (LinearMap.range f.hom).subtype =
        ModuleCat.ofHom (LinearMap.range e.hom).subtype := by ext x; rfl
    rw [hφN, rangeSubmoduleIso_hom_subtype e]
  exact (E.cancel_right_of_respectsIso e' eB.hom).mp
    (hcomm ▸ (E.cancel_left_of_respectsIso eA.hom _).mpr hincl)

private lemma range_inclusion_eq_comap_range {M : ModuleCat.{v} Λ} {K N : Submodule Λ M}
    (hKN : K ≤ N) : LinearMap.range (Submodule.inclusion hKN) = K.comap N.subtype := by
  ext ⟨x, _⟩
  simp only [LinearMap.mem_range, Submodule.inclusion_apply, Subtype.mk.injEq,
    Submodule.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hxK ↦ ⟨⟨x, hxK⟩, rfl⟩⟩

/-- Unconditional equivalence of `(viii)` and `(ix)` for any orthogonal factorization system
`(E, M_prop)` on `ModuleCat.{v} Λ`. -/
theorem condVIII_iff_condIX (E M_prop : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M_prop] : CondVIII E ↔ CondIX E M_prop := by
  have := IsOrthogonalFactorization.respectsIso_left E M_prop
  constructor
  · intro hVIII M K N hKN d P p₁ p₂ hpb φ hφ₁ hφ₂
    have hmono_φ : Mono φ := by
      have : Mono (ModuleCat.ofHom (Submodule.inclusion hKN)) :=
        ConcreteCategory.mono_of_injective _ (Submodule.inclusion_injective hKN)
      rw [← hφ₁] at this; exact mono_of_mono φ p₁
    have hmono_p₂ : Mono p₂ := by
      refine ⟨fun {T} g₁ g₂ hg ↦ hpb.hom_ext ?_ hg⟩
      apply (cancel_mono (ModuleCat.ofHom N.subtype)).mp
      rw [Category.assoc, Category.assoc, hpb.w, ← Category.assoc, hg, Category.assoc]
    exact hVIII d.i φ p₂ d.hi hmono_φ hmono_p₂ hφ₂
  · intro hIX A B C e e' f he he' hf hfac
    have hmono_e : Mono e := hfac ▸ mono_comp e' f
    let K := LinearMap.range e.hom; let N := LinearMap.range f.hom
    have hKN : K ≤ N := range_le_range_of_comp e e' f hfac
    let eA := rangeSubmoduleIso e
    have he_inv : eA.inv ≫ e = ModuleCat.ofHom K.subtype :=
      (eA.inv_comp_eq).mpr (rangeSubmoduleIso_hom_subtype e).symm
    let d : MapFactorizationData E M_prop (ModuleCat.ofHom K.subtype) :=
      { Z := C, i := eA.inv ≫ e, p := 𝟙 C, fac := by rw [Category.comp_id, he_inv]
        hi := (E.cancel_left_of_respectsIso eA.inv e).mpr he
        hp := IsOrthogonalFactorization.isomorphisms_le_right E M_prop (𝟙 C) inferInstance }
    have hpb : IsPullback (𝟙 (ModuleCat.of Λ N)) (ModuleCat.ofHom N.subtype)
        (ModuleCat.ofHom N.subtype) (𝟙 C) :=
      IsPullback.mk' (Category.id_comp _) (fun _ _ _ h₁ _ ↦ by simpa using h₁)
        fun _ a _ hab ↦ ⟨a, Category.comp_id a, by simpa using hab⟩
    let φ : ModuleCat.of Λ K ⟶ ModuleCat.of Λ N := ModuleCat.ofHom (Submodule.inclusion hKN)
    have hφ_comp : φ ≫ ModuleCat.ofHom N.subtype = eA.inv ≫ e := by rw [he_inv]; ext x; rfl
    exact mem_of_range_inclusion e e' f hfac hKN
      (hIX hKN d (𝟙 (ModuleCat.of Λ N)) (ModuleCat.ofHom N.subtype) hpb φ
        (Category.comp_id φ) hφ_comp)

/-- When `M_prop ≤ monomorphisms`, `(x)` implies `(viii)` in any orthogonal factorization system. -/
theorem condVIII_of_condX (E M_prop : MorphismProperty (ModuleCat.{max u v} Λ))
    [IsOrthogonalFactorization E M_prop]
    (hM : M_prop ≤ monomorphisms (ModuleCat.{max u v} Λ)) : CondX E M_prop → CondVIII E := by
  intro hX
  have := IsOrthogonalFactorization.respectsIso_left E M_prop
  let c := closureOfOrthFactorization E M_prop hM
  have hcol : ∀ {M : ModuleCat.{max u v} Λ} (N : Submodule Λ M) (a : M),
      c (uliftRingMod.{v, u} Λ) (uliftColonIdeal N a) = uliftColonIdeal (c M N) a := by
    intro M N a
    let d := factorizationData E M_prop (ModuleCat.ofHom N.subtype); have hd := hX N a d
    let d_col : MapFactorizationData E M_prop (ModuleCat.ofHom (uliftColonIdeal N a).subtype) :=
      { Z := ModuleCat.of Λ (uliftColonIdeal (LinearMap.range d.p.hom) a)
        i := ModuleCat.ofHom (Submodule.inclusion (uliftColonIdeal_le_range d a))
        p := ModuleCat.ofHom (uliftColonIdeal (LinearMap.range d.p.hom) a).subtype
        fac := by ext r; rfl, hi := hd.1, hp := hd.2 }
    rw [closureOfOrthFactorization_eq_range E M_prop hM (uliftColonIdeal N a) d_col,
      ModuleCat.hom_ofHom, Submodule.range_subtype,
      ← closureOfOrthFactorization_eq_range E M_prop hM N d]
  intro A B C e e' f he he' hf hfac
  have hmono_e : Mono e := hfac ▸ mono_comp e' f
  let K := LinearMap.range e.hom; let N := LinearMap.range f.hom
  have hKN : K ≤ N := range_le_range_of_comp e e' f hfac
  have hc_top : c C K = ⊤ := (isDense_closureOfOrthFactorization_iff E M_prop hM e).mpr he
  have hKN_top : c (ModuleCat.of Λ N) (K.comap N.subtype) = ⊤ := by
    rw [eq_top_iff]; intro b _
    have hcol_eq : uliftColonIdeal (K.comap N.subtype) b = uliftColonIdeal K (b : C) := by
      ext r; simp only [mem_uliftColonIdeal_iff, Submodule.mem_comap, Submodule.coe_subtype]; rfl
    have htop_col : uliftColonIdeal (c C K) (b : C) = ⊤ := by
      rw [hc_top]; exact uliftColonIdeal_top (b : C)
    let oneU : uliftRingMod.{v, u} Λ := ULift.up (1 : Λ)
    have h1 : oneU ∈ uliftColonIdeal (c (ModuleCat.of Λ N) (K.comap N.subtype)) b := by
      rw [← hcol (K.comap N.subtype) b, hcol_eq, hcol K (b : C), htop_col]; exact Submodule.mem_top
    rw [mem_uliftColonIdeal_iff] at h1
    change (1 : Λ) • b ∈ c (ModuleCat.of Λ N) (K.comap N.subtype) at h1; rwa [one_smul] at h1
  let incl : ModuleCat.of Λ K ⟶ ModuleCat.of Λ N := ModuleCat.ofHom (Submodule.inclusion hKN)
  have hdense_incl : c.IsDense incl := by
    rw [ModuleClosureOperator.isDense_iff, ModuleCat.hom_ofHom,
      range_inclusion_eq_comap_range hKN, hKN_top]
  exact mem_of_range_inclusion e e' f hfac hKN
    ((isDense_closureOfOrthFactorization_iff E M_prop hM incl).mp hdense_incl)

/-- Direct `ModuleCat.{u} Λ` specialization of `condVIII_of_condX`: when `M_prop ≤ monomorphisms`,
`CondXSelf E M_prop` implies `CondVIII E` in any orthogonal factorization system. -/
theorem condVIII_of_condXSelf (E M_prop : MorphismProperty (ModuleCat.{u} Λ))
    [IsOrthogonalFactorization E M_prop]
    (hM : M_prop ≤ monomorphisms (ModuleCat.{u} Λ)) : CondXSelf E M_prop → CondVIII E := by
  have := IsOrthogonalFactorization.respectsIso_left E M_prop
  have := IsOrthogonalFactorization.respectsIso_right E M_prop
  intro hX
  exact condVIII_of_condX.{0, u} E M_prop hM ((condX_iff_self E M_prop).mpr hX)

section Prop44Counterexample

/-- The right class of `intTorsionOrthFactorization.{v}` consists of monomorphisms. -/
theorem intTorsionOrthFactorization_right_le_monomorphisms :
    intTorsionOrthFactorization.{v}.right ≤ monomorphisms (ModuleCat.{v} ℤ) :=
  fun _ _ m hm ↦ (monomorphisms.iff m).mpr ((mem_intTorsionOrthFactorization_right_iff m).mp hm).1

/-- `intTorsionOrthFactorization.{v}` satisfies condition `(viii)`. -/
theorem intTorsionOrthFactorization_condVIII :
    CondVIII intTorsionOrthFactorization.{v}.left := by
  intro A B C e e' f he he' hf hfac
  rw [mem_intTorsionOrthFactorization_left_iff] at he ⊢; rw [eq_top_iff]; intro b _
  rcases Submodule.mem_sup.mp (he.symm ▸ Submodule.mem_top :
      f b ∈ LinearMap.range e.hom ⊔ intTorsionSubmodule C) with ⟨_, ⟨a, rfl⟩, t, ht, hsum⟩
  have hdiff : f (b - e' a) = t := by
    have hea : e a = f (e' a) := by rw [← hfac, CategoryTheory.comp_apply]
    rw [map_sub, ← hea]; exact (eq_sub_of_add_eq' hsum).symm
  obtain ⟨n, hn, hnt⟩ := (mem_intTorsionSubmodule_iff C t).mp ht
  have hnb : b - e' a ∈ intTorsionSubmodule B := by
    rw [mem_intTorsionSubmodule_iff]
    refine ⟨n, hn, (ModuleCat.mono_iff_injective f).mp hf ?_⟩
    rw [map_zsmul, hdiff, hnt, map_zero]
  rw [(add_sub_cancel (e' a) b).symm]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self e'.hom a) hnb

/-- `intTorsionOrthFactorization.{v}` satisfies condition `(ix)`. -/
theorem intTorsionOrthFactorization_condIX :
    CondIX intTorsionOrthFactorization.{v}.left intTorsionOrthFactorization.{v}.right :=
  (condVIII_iff_condIX _ _).mp intTorsionOrthFactorization_condVIII

/-- `intTorsionOrthFactorization.{v}` does not satisfy condition `(x)`, tested on
`M = ULift.{v} (ZMod 2)`, `N = ⊥`, and `a = ULift.up 1`. -/
theorem not_intTorsionOrthFactorization_condX :
    ¬ CondX intTorsionOrthFactorization.{v}.left intTorsionOrthFactorization.{v}.right := by
  intro hX
  let M : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} (ZMod 2))
  let N : Submodule ℤ M := ⊥; let a : M := ULift.up (1 : ZMod 2)
  let d := factorizationData intTorsionOrthFactorization.{v}.left
    intTorsionOrthFactorization.{v}.right (ModuleCat.ofHom N.subtype)
  have hM_tor : intTorsionSubmodule M = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [mem_intTorsionSubmodule_iff]
    refine ⟨2, by decide, ULift.ext ?_⟩; change (2 : ℤ) • x.down = 0
    have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    simpa [zsmul_eq_mul] using congrArg (· * x.down) h2
  have hrange_dp : LinearMap.range d.p.hom = ⊤ := by
    have h1 := (closureOfOrthFactorization_eq_range
      intTorsionOrthFactorization.{v}.left intTorsionOrthFactorization.{v}.right
      intTorsionOrthFactorization_right_le_monomorphisms N d).symm
    have h2 : closureOfOrthFactorization intTorsionOrthFactorization.{v}.left
        intTorsionOrthFactorization.{v}.right
        intTorsionOrthFactorization_right_le_monomorphisms = intTorsionClosure.{v} :=
      closureOrderIsoOrthFactorization_symm_intTorsion
    rwa [h2, intTorsionClosure_apply, hM_tor, sup_top_eq] at h1
  have hd_col := (mem_intTorsionOrthFactorization_left_iff _).mp (hX N a d).1
  let Xcol := ModuleCat.of ℤ (uliftColonIdeal.{v, 0} (LinearMap.range d.p.hom) a)
  have htop_mem : (⟨ULift.up (1 : ℤ), by
      rw [hrange_dp, uliftColonIdeal_top]; exact Submodule.mem_top⟩ : Xcol) ∈
      LinearMap.range (ModuleCat.ofHom (Submodule.inclusion (uliftColonIdeal_le_range d a))).hom ⊔
        intTorsionSubmodule Xcol := hd_col.symm ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp htop_mem with ⟨u, ⟨⟨r, hr⟩, rfl⟩, t, ht, hsum⟩
  obtain ⟨n, hn, hnt⟩ := (mem_intTorsionSubmodule_iff Xcol t).mp ht
  have ht0 : t.1.down = 0 := by
    have hmul : n * t.1.down = 0 := by
      have hd' : n • t.1.down = 0 := congrArg (fun z : Xcol ↦ z.1.down) hnt
      rwa [zsmul_eq_mul] at hd'
    exact (mul_eq_zero.mp hmul).resolve_left hn
  have hr_eq : r.down = 1 := by
    have h1 := congrArg (fun z : Xcol ↦ z.1.down) hsum; change r.down + t.1.down = 1 at h1
    rwa [ht0, add_zero] at h1
  rw [mem_uliftColonIdeal_iff, hr_eq, one_smul] at hr
  exact one_ne_zero (congrArg ULift.down hr)

/-- Counterexample refuting the unconditional equivalence of `(viii)–(x)` in Proposition 4.4:
`intTorsionOrthFactorization.{v}` satisfies `right ≤ monomorphisms`, `(viii)`, and `(ix)`, yet
fails `(x)`. -/
theorem erratum_prop4_4_counterexample :
    intTorsionOrthFactorization.{v}.right ≤ monomorphisms (ModuleCat.{v} ℤ) ∧
      CondVIII intTorsionOrthFactorization.{v}.left ∧
      CondIX intTorsionOrthFactorization.{v}.left intTorsionOrthFactorization.{v}.right ∧
      ¬ CondX intTorsionOrthFactorization.{v}.left intTorsionOrthFactorization.{v}.right :=
  ⟨intTorsionOrthFactorization_right_le_monomorphisms, intTorsionOrthFactorization_condVIII,
    intTorsionOrthFactorization_condIX, not_intTorsionOrthFactorization_condX⟩

end Prop44Counterexample

/-- An idempotent radical `R` on `ModuleCat.{v} Λ` is hereditary iff
`upperOrthFactorization R hIdem hRad` satisfies condition `(viii)`. -/
theorem isHereditary_iff_condVIII_upperOrthFactorization (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsHereditary ↔ CondVIII (upperOrthFactorization R hIdem hRad).left := by
  have hE_iff : ∀ {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y),
      (upperOrthFactorization R hIdem hRad).left f ↔ (upperClosure R).IsDense f := fun f ↦ by
    rw [upperOrthFactorization_def, closureOrderIsoOrthFactorization_apply,
      OrderDual.ofDual_toDual, ModuleClosureOperator.toOrthFactorization_left,
      ModuleClosureOperator.denseMorphisms_iff]
  have habc := isHereditary_tfae_abc_of_upperClosure R
  have h12 : R.IsHereditary ↔ _ := habc.out 1 2
  rw [h12]
  constructor
  · intro hb A B C e e' f he he' hf hfac
    have hmono_e : Mono e := hfac ▸ mono_comp e' f
    let K := LinearMap.range e.hom; let N := LinearMap.range f.hom
    have hKN : K ≤ N := range_le_range_of_comp e e' f hfac
    have hK_top : upperClosure R C K = ⊤ :=
      (ModuleClosureOperator.isDense_iff _ _).mp ((hE_iff e).mp he)
    have hcomap_top : upperClosure R (ModuleCat.of Λ N) (K.comap N.subtype) = ⊤ := by
      apply Submodule.map_injective_of_injective N.injective_subtype
      rw [hb hKN (hK_top ▸ le_top), Submodule.map_top, Submodule.range_subtype]
    let incl : ModuleCat.of Λ K ⟶ ModuleCat.of Λ N := ModuleCat.ofHom (Submodule.inclusion hKN)
    have hdense_incl : (upperClosure R).IsDense incl := by
      rw [ModuleClosureOperator.isDense_iff, ModuleCat.hom_ofHom,
        range_inclusion_eq_comap_range hKN, hcomap_top]
    have := IsOrthogonalFactorization.respectsIso_left
      (upperOrthFactorization R hIdem hRad).left (upperOrthFactorization R hIdem hRad).right
    exact mem_of_range_inclusion e e' f hfac hKN ((hE_iff incl).mpr hdense_incl)
  · intro hVIII M K N hKN hN_le
    let e' : ModuleCat.of Λ K ⟶ ModuleCat.of Λ N := ModuleCat.ofHom (Submodule.inclusion hKN)
    let f : ModuleCat.of Λ N ⟶ ModuleCat.of Λ (upperClosure R M K) :=
      ModuleCat.ofHom (Submodule.inclusion hN_le)
    let e : ModuleCat.of Λ K ⟶ ModuleCat.of Λ (upperClosure R M K) := e' ≫ f
    have he_dense : (upperClosure R).IsDense e :=
      (upperClosure_isWeaklyHereditary hIdem).dense_inclusion M K
    have he'_mono : Mono e' :=
      ConcreteCategory.mono_of_injective e' (Submodule.inclusion_injective hKN)
    have hf_mono : Mono f :=
      ConcreteCategory.mono_of_injective f (Submodule.inclusion_injective hN_le)
    have hdense' := (hE_iff e').mp (hVIII e e' f ((hE_iff e).mpr he_dense) he'_mono hf_mono rfl)
    rw [ModuleClosureOperator.isDense_iff, ModuleCat.hom_ofHom,
      range_inclusion_eq_comap_range hKN] at hdense'
    have hsub := congrArg (Submodule.map N.subtype) hdense'
    rwa [Submodule.map_top, Submodule.range_subtype] at hsub

/-- An idempotent radical `R` on `ModuleCat.{v} Λ` is hereditary iff
`upperOrthFactorization R hIdem hRad` satisfies condition `(ix)`. -/
theorem isHereditary_iff_condIX_upperOrthFactorization (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsHereditary ↔
      CondIX (upperOrthFactorization R hIdem hRad).left
        (upperOrthFactorization R hIdem hRad).right :=
  (isHereditary_iff_condVIII_upperOrthFactorization R hIdem hRad).trans (condVIII_iff_condIX _ _)

/-- **Repaired Proposition 4.4**: for any orthogonal factorization system `(E, M_prop)` on
`ModuleCat.{max u v} Λ` satisfying `M_prop ≤ monomorphisms` and `CondVII E M_prop`, conditions
`(viii)`, `(ix)`, and `(x)` are equivalent. -/
theorem condVIII_tfae_of_condVII (E M_prop : MorphismProperty (ModuleCat.{max u v} Λ))
    [IsOrthogonalFactorization E M_prop]
    (hM : M_prop ≤ monomorphisms (ModuleCat.{max u v} Λ)) (hVII : CondVII E M_prop) :
    List.TFAE [CondVIII E, CondIX E M_prop, CondX E M_prop] := by
  tfae_have 1 ↔ 2 := condVIII_iff_condIX E M_prop
  tfae_have 3 → 1 := condVIII_of_condX E M_prop hM
  tfae_have 1 → 3 := fun hVIII ↦ by
    let fs : OrthFactorization (ModuleCat.{max u v} Λ) := { left := E, right := M_prop }
    let R_sub := (idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).symm
      (OrderDual.toDual ⟨fs, hM, hVII⟩)
    let R := R_sub.1; have hIdem : R.IsIdempotent := R_sub.2.1; have hRad : R.IsRadical := R_sub.2.2
    have hfs_eq : upperOrthFactorization R hIdem hRad = fs :=
      congrArg (fun x ↦ (OrderDual.ofDual x).1)
        ((idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).apply_symm_apply
          (OrderDual.toDual ⟨fs, hM, hVII⟩))
    have hE_iff : ∀ {X Y : ModuleCat.{max u v} Λ} (f : X ⟶ Y),
        E f ↔ (upperClosure R).IsDense f := fun f ↦ by
      change fs.left f ↔ _; rw [← hfs_eq, upperOrthFactorization_def,
        closureOrderIsoOrthFactorization_apply, OrderDual.ofDual_toDual,
        ModuleClosureOperator.toOrthFactorization_left, ModuleClosureOperator.denseMorphisms_iff]
    have hM_iff : ∀ {X Y : ModuleCat.{max u v} Λ} (m : X ⟶ Y),
        M_prop m ↔ (upperClosure R).IsClosedHom m := fun m ↦ by
      change fs.right m ↔ _; rw [← hfs_eq, upperOrthFactorization_def,
        closureOrderIsoOrthFactorization_apply, OrderDual.ofDual_toDual,
        ModuleClosureOperator.toOrthFactorization_right,
        ModuleClosureOperator.closedMonomorphisms_iff]
    have hc_eq : closureOfOrthFactorization E M_prop hM = upperClosure R := by
      refine ModuleClosureOperator.ext fun M N ↦ ?_
      rw [closureOfOrthFactorization_apply, (upperClosure_isIdempotent hRad).cl_eq_sInf M N]
      refine congrArg sInf ?_; ext K; simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro _; rw [isMSubmodule_iff, hM_iff, ModuleClosureOperator.isClosedHom_subtype_iff]
    have hHer : R.IsHereditary :=
      (isHereditary_iff_condVIII_upperOrthFactorization R hIdem hRad).mpr (hfs_eq ▸ hVIII)
    have h14 : R.IsHereditary ↔
        ∀ {M : ModuleCat.{max u v} Λ} (N : Submodule Λ M) (a : M),
          upperClosure R (uliftRingMod.{v, u} Λ) (uliftColonIdeal N a) =
            uliftColonIdeal (upperClosure R M N) a := (isHereditary_tfae_of_upperClosure R).out 1 4
    intro M N a d
    have hcol_eq : uliftColonIdeal (LinearMap.range d.p.hom) a =
        upperClosure R (uliftRingMod.{v, u} Λ) (uliftColonIdeal N a) := by
      rw [← closureOfOrthFactorization_eq_range E M_prop hM N d, hc_eq, h14.mp hHer N a]
    refine ⟨(hE_iff _).mpr ?_, (hM_iff _).mpr ?_⟩
    · let e_mid : ModuleCat.of Λ (uliftColonIdeal (LinearMap.range d.p.hom) a) ≅
          ModuleCat.of Λ (upperClosure R (uliftRingMod.{v, u} Λ) (uliftColonIdeal N a)) :=
        (LinearEquiv.ofEq _ _ hcol_eq).toModuleIso
      have hcomp :
          ModuleCat.ofHom (Submodule.inclusion (uliftColonIdeal_le_range d a)) ≫ e_mid.hom =
            ModuleCat.ofHom (Submodule.inclusion
              ((upperClosure R).le_cl (uliftRingMod.{v, u} Λ) (uliftColonIdeal N a))) := by
        ext r; rfl
      rw [← (upperClosure R).isDense_postcomp_iso_iff _ e_mid.hom, hcomp]
      exact (upperClosure_isWeaklyHereditary hIdem).dense_inclusion
        (uliftRingMod.{v, u} Λ) (uliftColonIdeal N a)
    · rw [ModuleClosureOperator.isClosedHom_subtype_iff, hcol_eq]
      exact (upperClosure_isIdempotent hRad).isClosedSubmodule_cl _ _
  tfae_finish

/-- Direct `ModuleCat.{u} Λ` specialization of repaired Proposition 4.4 using `CondXSelf`. -/
theorem condVIII_tfae_of_condVII_self (E M_prop : MorphismProperty (ModuleCat.{u} Λ))
    [IsOrthogonalFactorization E M_prop]
    (hM : M_prop ≤ monomorphisms (ModuleCat.{u} Λ)) (hVII : CondVII E M_prop) :
    List.TFAE [CondVIII E, CondIX E M_prop, CondXSelf E M_prop] := by
  have := IsOrthogonalFactorization.respectsIso_left E M_prop
  have := IsOrthogonalFactorization.respectsIso_right E M_prop
  have ht := condVIII_tfae_of_condVII.{0, u} E M_prop hM hVII
  tfae_have 1 ↔ 2 := ht.out 1 2
  tfae_have 1 ↔ 3 := (ht.out 1 3).trans (condX_iff_self E M_prop)
  tfae_finish

/-- An idempotent radical `R` on `ModuleCat.{max u v} Λ` is hereditary iff
`upperOrthFactorization R hIdem hRad` satisfies condition `(x)`. -/
theorem isHereditary_iff_condX_upperOrthFactorization (R : ModulePreradical.{max u v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsHereditary ↔
      CondX (upperOrthFactorization R hIdem hRad).left
        (upperOrthFactorization R hIdem hRad).right := by
  have ht := condVIII_tfae_of_condVII
    (upperOrthFactorization R hIdem hRad).left (upperOrthFactorization R hIdem hRad).right
    (upperOrthFactorization_right_le_monomorphisms R hIdem hRad)
    (upperOrthFactorization_condVII R hIdem hRad)
  have h13 : CondVIII (upperOrthFactorization R hIdem hRad).left ↔
      CondX (upperOrthFactorization R hIdem hRad).left
        (upperOrthFactorization R hIdem hRad).right := ht.out 1 3
  exact (isHereditary_iff_condVIII_upperOrthFactorization R hIdem hRad).trans h13

/-- Direct `ModuleCat.{u} Λ` version of Proposition 4.4 using `CondXSelf`. -/
theorem isHereditary_iff_condXSelf_upperOrthFactorization (R : ModulePreradical.{u, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsHereditary ↔
      CondXSelf (upperOrthFactorization R hIdem hRad).left
        (upperOrthFactorization R hIdem hRad).right := by
  have := IsOrthogonalFactorization.respectsIso_left
    (upperOrthFactorization R hIdem hRad).left (upperOrthFactorization R hIdem hRad).right
  have := IsOrthogonalFactorization.respectsIso_right
    (upperOrthFactorization R hIdem hRad).left (upperOrthFactorization R hIdem hRad).right
  exact (isHereditary_iff_condX_upperOrthFactorization.{0, u} R hIdem hRad).trans
    (condX_iff_self _ _)

/-- **Theorem 4.5** (`CondVIII` form): order-reversing bijection between hereditary radicals on
`ModuleCat.{v} Λ` and orthogonal factorization systems satisfying `M ≤ monomorphisms`, `(vii)`,
and `(viii)`. -/
def hereditaryRadicalOrderIsoUpperOrthFactorization :
    { R : ModulePreradical.{v, u} Λ // R.IsHereditary ∧ R.IsRadical } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
        fs.right ≤ monomorphisms (ModuleCat.{v} Λ) ∧
          CondVII fs.left fs.right ∧ CondVIII fs.left })ᵒᵈ where
  toFun R := OrderDual.toDual
    ⟨upperOrthFactorization R.1 (ModulePreradical.IsHereditary.isIdempotent R.2.1) R.2.2,
      upperOrthFactorization_right_le_monomorphisms R.1
        (ModulePreradical.IsHereditary.isIdempotent R.2.1) R.2.2,
      upperOrthFactorization_condVII R.1
        (ModulePreradical.IsHereditary.isIdempotent R.2.1) R.2.2,
      (isHereditary_iff_condVIII_upperOrthFactorization R.1
        (ModulePreradical.IsHereditary.isIdempotent R.2.1) R.2.2).mp R.2.1⟩
  invFun s :=
    let fs := (OrderDual.ofDual s).1
    let hM : fs.right ≤ monomorphisms (ModuleCat.{v} Λ) := (OrderDual.ofDual s).2.1
    let hVII : CondVII fs.left fs.right := (OrderDual.ofDual s).2.2.1
    let hVIII : CondVIII fs.left := (OrderDual.ofDual s).2.2.2
    let R_sub := (idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).symm
      (OrderDual.toDual ⟨fs, hM, hVII⟩)
    let hfs_eq : upperOrthFactorization R_sub.1 R_sub.2.1 R_sub.2.2 = fs :=
      congrArg (fun x ↦ (OrderDual.ofDual x).1)
        ((idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).apply_symm_apply
          (OrderDual.toDual ⟨fs, hM, hVII⟩))
    ⟨R_sub.1, (isHereditary_iff_condVIII_upperOrthFactorization R_sub.1 R_sub.2.1 R_sub.2.2).mpr
      (hfs_eq ▸ hVIII), R_sub.2.2⟩
  left_inv R := by
    apply Subtype.ext; dsimp only
    let R' : { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsRadical } :=
      ⟨R.1, ModulePreradical.IsHereditary.isIdempotent R.2.1, R.2.2⟩
    exact congrArg Subtype.val
      ((idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).left_inv R')
  right_inv s := by
    refine OrderDual.ofDual.injective (Subtype.ext ?_); dsimp only
    let fs := (OrderDual.ofDual s).1
    let hM : fs.right ≤ monomorphisms (ModuleCat.{v} Λ) := (OrderDual.ofDual s).2.1
    let hVII : CondVII fs.left fs.right := (OrderDual.ofDual s).2.2.1
    exact congrArg (fun x ↦ (OrderDual.ofDual x).1)
      ((idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).apply_symm_apply
        (OrderDual.toDual ⟨fs, hM, hVII⟩))
  map_rel_iff' {R₁ R₂} := by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
    have h_iso := (idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).le_iff_le
      (x := ⟨R₁.1, ModulePreradical.IsHereditary.isIdempotent R₁.2.1, R₁.2.2⟩)
      (y := ⟨R₂.1, ModulePreradical.IsHereditary.isIdempotent R₂.2.1, R₂.2.2⟩)
    simp only [idempotentRadicalOrderIsoUpperOrthFactorization_apply,
      OrderDual.toDual_le_toDual] at h_iso
    exact h_iso

/-- **Theorem 4.5** (`CondIX` form): order-reversing bijection between hereditary radicals on
`ModuleCat.{v} Λ` and orthogonal factorization systems satisfying `M ≤ monomorphisms`, `(vii)`,
and `(ix)`. -/
def hereditaryRadicalOrderIsoUpperOrthFactorizationIX :
    { R : ModulePreradical.{v, u} Λ // R.IsHereditary ∧ R.IsRadical } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
        fs.right ≤ monomorphisms (ModuleCat.{v} Λ) ∧
          CondVII fs.left fs.right ∧ CondIX fs.left fs.right })ᵒᵈ :=
  hereditaryRadicalOrderIsoUpperOrthFactorization.trans
    { toFun := fun s ↦ OrderDual.toDual ⟨(OrderDual.ofDual s).1, (OrderDual.ofDual s).2.1,
        (OrderDual.ofDual s).2.2.1, (condVIII_iff_condIX _ _).mp (OrderDual.ofDual s).2.2.2⟩
      invFun := fun s ↦ OrderDual.toDual ⟨(OrderDual.ofDual s).1, (OrderDual.ofDual s).2.1,
        (OrderDual.ofDual s).2.2.1, (condVIII_iff_condIX _ _).mpr (OrderDual.ofDual s).2.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- **Theorem 4.5** (`CondX` form): order-reversing bijection between hereditary radicals on
`ModuleCat.{max u v} Λ` and orthogonal factorization systems satisfying `M ≤ monomorphisms`,
`(vii)`, and `(x)`. -/
def hereditaryRadicalOrderIsoUpperOrthFactorizationX :
    { R : ModulePreradical.{max u v, u} Λ // R.IsHereditary ∧ R.IsRadical } ≃o
      ({ fs : OrthFactorization (ModuleCat.{max u v} Λ) //
        fs.right ≤ monomorphisms (ModuleCat.{max u v} Λ) ∧
          CondVII fs.left fs.right ∧ CondX fs.left fs.right })ᵒᵈ :=
  hereditaryRadicalOrderIsoUpperOrthFactorization.trans
    { toFun := fun s ↦
        let fs := (OrderDual.ofDual s).1
        let hM : fs.right ≤ monomorphisms _ := (OrderDual.ofDual s).2.1
        let hVII : CondVII fs.left fs.right := (OrderDual.ofDual s).2.2.1
        have h13 : CondVIII fs.left ↔ CondX fs.left fs.right :=
          (condVIII_tfae_of_condVII fs.left fs.right hM hVII).out 1 3
        OrderDual.toDual ⟨fs, hM, hVII, h13.mp (OrderDual.ofDual s).2.2.2⟩
      invFun := fun s ↦
        let fs := (OrderDual.ofDual s).1
        let hM : fs.right ≤ monomorphisms _ := (OrderDual.ofDual s).2.1
        let hVII : CondVII fs.left fs.right := (OrderDual.ofDual s).2.2.1
        have h31 : CondX fs.left fs.right ↔ CondVIII fs.left :=
          (condVIII_tfae_of_condVII fs.left fs.right hM hVII).out 3 1
        OrderDual.toDual ⟨fs, hM, hVII, h31.mp (OrderDual.ofDual s).2.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- **Theorem 4.5** (`CondXSelf` form): direct `ModuleCat.{u} Λ` order-reversing bijection
between hereditary radicals and orthogonal factorization systems satisfying `M ≤ monomorphisms`,
`(vii)`, and `CondXSelf`. -/
def hereditaryRadicalOrderIsoUpperOrthFactorizationXSelf :
    { R : ModulePreradical.{u, u} Λ // R.IsHereditary ∧ R.IsRadical } ≃o
      ({ fs : OrthFactorization (ModuleCat.{u} Λ) //
        fs.right ≤ monomorphisms (ModuleCat.{u} Λ) ∧
          CondVII fs.left fs.right ∧ CondXSelf fs.left fs.right })ᵒᵈ :=
  hereditaryRadicalOrderIsoUpperOrthFactorization.trans
    { toFun := fun s ↦
        let d := OrderDual.ofDual s
        have h : CondVIII d.1.left ↔ CondXSelf d.1.left d.1.right :=
          (condVIII_tfae_of_condVII_self d.1.left d.1.right d.2.1 d.2.2.1).out 1 3
        OrderDual.toDual ⟨d.1, d.2.1, d.2.2.1, h.mp d.2.2.2⟩
      invFun := fun s ↦
        let d := OrderDual.ofDual s
        have h : CondXSelf d.1.left d.1.right ↔ CondVIII d.1.left :=
          (condVIII_tfae_of_condVII_self d.1.left d.1.right d.2.1 d.2.2.1).out 3 1
        OrderDual.toDual ⟨d.1, d.2.1, d.2.2.1, h.mp d.2.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

end ConditionsVIIItoXAndTheorem45

end Papers.arxiv_2610_34969
