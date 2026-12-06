module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dali Zangurashvili, "Idempotent radicals and factorization systems", arXiv:2610.34969,
https://arxiv.org/abs/2610.34969. Original paper copyright (c) 2026 Dali Zangurashvili,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2610_34969.LowerFactorization
public import Papers.arxiv_2610_34969.UpperFactorization

/-!
# Cohereditary Radicals and Comparison of Lower and Upper Factorization Systems

This module formalizes the remaining results of Section 4 of Dali Zangurashvili,
"Idempotent radicals and factorization systems" (`arXiv:2610.34969`), comparing the lower and upper
closure operators and orthogonal factorization systems associated to idempotent radicals on
`ModuleCat.{v} Λ` over an arbitrary associative ring `Λ` with unity, characterizing cohereditary
preradicals and idempotent radicals, and establishing the upper factorization bijection for
cohereditary idempotent radicals together with its exact agreement with the lower factorization
bijection.

## Main declarations

- `lowerClosure_le_upperClosure`,
  `upperOrthFactorization_le_lowerOrthFactorization`,
  `lowerOrthFactorization_left_le_upperOrthFactorization_left`,
  `smallestMSubmodule_upperOrthFactorization`,
  `upperOrthFactorization_lt_lowerOrthFactorization_intTorsionPreradical`:
  general comparison `c_R ≤ c^R` and `(E₂, M₂) ≤ (E₁, M₁)`, recovery of `R M` as the smallest
  `M₂`-submodule, and strict inequality `(E₂, M₂) < (E₁, M₁)` for `intTorsionPreradical`.
- `isCohereditary_tfae_of_upperClosure`,
  `isCohereditary_iff_upperClosure_isAdditive`,
  `isCohereditary_iff_lowerClosure_eq_upperClosure`,
  `isCohereditary_iff_upperClosure_eq_sup`:
  characterization of cohereditary preradicals via additivity of `upperClosure R` and equality
  `lowerClosure R = upperClosure R`.
- `sub_le_range_sup_of_factorizations`, `CondXI`,
  `condXI_iff_isAdditive`, `lowerOrthFactorization_condXI`:
  condition `(xi)` on orthogonal factorization systems and its equivalence to additivity of the
  induced closure operator.
- `upperOrthFactorization_condIII`, `upperOrthFactorization_condVI`,
  `isCohereditary_iff_upperCondII`,
  `isCohereditary_tfae_of_idempotent_radical`,
  `isCohereditary_iff_upperCondXI`,
  `isCohereditary_iff_lower_eq_upper`,
  `isCohereditary_iff_lower_left_eq_upper_left`,
  `isCohereditary_iff_range_sup_eq_top`,
  `isCohereditary_iff_lower_right_eq_upper_right`,
  `isCohereditary_iff_quotient_eq_bot_of_le`,
  `isCohereditary_iff_upperCondI_II_VI`:
  eight-way characterization of cohereditary idempotent radicals and named equivalences.
- `cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization`,
  `lowerOrthFactorization_eq_upperOrthFactorization_of_isCohereditary`,
  `cohereditaryIdempotentRadicalOrderIso_val_eq`,
  `condI_condII_condVI_iff_condI_condVII_condXI`,
  `cohereditaryIdempotentRadicalOrderIso_symm_val_eq`:
  order-reversing bijection between cohereditary idempotent radicals and orthogonal factorization
  systems satisfying `(i)`, `(vii)`, and `(xi)`, and agreement with the `(i)`, `(ii)`, `(vi)`
  characterization.
- `exists_nontrivial_cohereditary_upperOrthFactorization`,
  `upperOrthFactorization_intTorsionPreradical_conditions`:
  joint non-vacuity on `ModuleCat.{v} (ZMod 6)` via the `2`-torsion radical satisfying all
  conditions `(i)`–`(xi)` strictly between `⊥` and `epiMonoOrthFactorization`, contrasted with
  `intTorsionPreradical` on `ModuleCat.{v} ℤ`.

## Source correspondence

Read against `Idempotent_radicals3.tex`, Section 4 (lines 422 and
523–576):
- Line 422 (`(E₂, M₂) ≤ (E₁, M₁)`): `lowerClosure_le_upperClosure`,
  `upperOrthFactorization_le_lowerOrthFactorization`,
  `lowerOrthFactorization_left_le_upperOrthFactorization_left`,
  `upperOrthFactorization_lt_lowerOrthFactorization_intTorsionPreradical`.
- Lines 525–532 (Theorem 4.6, `[DT, Theorem 3.4(6)]`):
  `isCohereditary_tfae_of_upperClosure`,
  `isCohereditary_iff_upperClosure_isAdditive`,
  `isCohereditary_iff_lowerClosure_eq_upperClosure`,
  `isCohereditary_iff_upperClosure_eq_sup`.
- Lines 534–541 (Condition `(xi)`, Eq. (4.7)):
  `sub_le_range_sup_of_factorizations`, `CondXI`,
  `condXI_iff_isAdditive`, `lowerOrthFactorization_condXI`.
- Lines 546–570 (Proposition 4.7):
  `isCohereditary_tfae_of_idempotent_radical`,
  `isCohereditary_iff_upperCondXI`,
  `isCohereditary_iff_lower_eq_upper`,
  `isCohereditary_iff_lower_left_eq_upper_left`,
  `isCohereditary_iff_range_sup_eq_top`,
  `isCohereditary_iff_lower_right_eq_upper_right`,
  `isCohereditary_iff_quotient_eq_bot_of_le`,
  `isCohereditary_iff_upperCondI_II_VI`.
- Lines 574–576 (Theorem 4.8):
  `cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization`,
  `lowerOrthFactorization_eq_upperOrthFactorization_of_isCohereditary`,
  `cohereditaryIdempotentRadicalOrderIso_val_eq`,
  `condI_condII_condVI_iff_condI_condVII_condXI`,
  `cohereditaryIdempotentRadicalOrderIso_symm_val_eq`.

## Formalization Notes

None.
-/

public section

universe v u

namespace Papers.arxiv_2610_34969

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

section LowerUpperComparison

variable {Λ : Type u} [Ring Λ]

/-- For every preradical `R` on `ModuleCat.{v} Λ`, the lower closure operator `lowerClosure R` is
pointwise bounded above by the upper closure operator `upperClosure R`. -/
theorem lowerClosure_le_upperClosure (R : ModulePreradical.{v, u} Λ) :
    lowerClosure R ≤ upperClosure R := by
  rw [ModuleClosureOperator.le_iff]
  intro M N
  rw [lowerClosure_apply, upperClosure_apply, ← Submodule.map_le_iff_le_comap]
  exact R.map_mkQ_le N

/-- Extracting the closure operator from `lowerOrthFactorization R hIdem` recovers
`lowerClosure R`. -/
@[simp]
theorem closureOfOrthFactorization_lowerOrthFactorization (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) :
    closureOfOrthFactorization (lowerOrthFactorization R hIdem).left
      (lowerOrthFactorization R hIdem).right
      (lowerOrthFactorization_right_le_monomorphisms R hIdem) = lowerClosure R := by
  have h_eq :
      OrderDual.toDual ⟨lowerOrthFactorization R hIdem,
        lowerOrthFactorization_right_le_monomorphisms R hIdem⟩ =
      closureOrderIsoOrthFactorization
        ⟨lowerClosure R, lowerClosure_isIdempotent R, lowerClosure_isWeaklyHereditary hIdem⟩ :=
    OrderDual.ofDual.injective (Subtype.ext (lowerOrthFactorization_def R hIdem))
  exact congrArg Subtype.val ((closureOrderIsoOrthFactorization (Λ := Λ)).symm_apply_eq.mpr h_eq)

/-- Extracting the closure operator from `upperOrthFactorization R hIdem hRad` recovers
`upperClosure R`. -/
@[simp]
theorem closureOfOrthFactorization_upperOrthFactorization (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    closureOfOrthFactorization (upperOrthFactorization R hIdem hRad).left
      (upperOrthFactorization R hIdem hRad).right
      (upperOrthFactorization_right_le_monomorphisms R hIdem hRad) = upperClosure R := by
  have h_eq :
      OrderDual.toDual ⟨upperOrthFactorization R hIdem hRad,
        upperOrthFactorization_right_le_monomorphisms R hIdem hRad⟩ =
      closureOrderIsoOrthFactorization
        ⟨upperClosure R, upperClosure_isIdempotent hRad,
          upperClosure_isWeaklyHereditary hIdem⟩ :=
    OrderDual.ofDual.injective (Subtype.ext (upperOrthFactorization_def R hIdem hRad))
  exact congrArg Subtype.val ((closureOrderIsoOrthFactorization (Λ := Λ)).symm_apply_eq.mpr h_eq)

/-- For every idempotent radical `R`, the right class of `upperOrthFactorization R hIdem hRad`
satisfies condition `(i)`. -/
theorem upperOrthFactorization_condI (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    CondI (upperOrthFactorization R hIdem hRad).right :=
  (condI_iff _).mpr (upperOrthFactorization_right_le_monomorphisms R hIdem hRad)

/-- For every idempotent radical `R` on `ModuleCat.{v} Λ`, the upper orthogonal factorization
system lies below the lower orthogonal factorization system:
`upperOrthFactorization R hIdem hRad ≤ lowerOrthFactorization R hIdem`. -/
theorem upperOrthFactorization_le_lowerOrthFactorization (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    upperOrthFactorization R hIdem hRad ≤ lowerOrthFactorization R hIdem := by
  let c₁ : { c : ModuleClosureOperator.{v, u} Λ // c.IsIdempotent ∧ c.IsWeaklyHereditary } :=
    ⟨lowerClosure R, lowerClosure_isIdempotent R, lowerClosure_isWeaklyHereditary hIdem⟩
  let c₂ : { c : ModuleClosureOperator.{v, u} Λ // c.IsIdempotent ∧ c.IsWeaklyHereditary } :=
    ⟨upperClosure R, upperClosure_isIdempotent hRad, upperClosure_isWeaklyHereditary hIdem⟩
  have hc : c₁ ≤ c₂ := lowerClosure_le_upperClosure R
  have hfs : (OrderDual.ofDual (closureOrderIsoOrthFactorization c₂)).1 ≤
      (OrderDual.ofDual (closureOrderIsoOrthFactorization c₁)).1 :=
    OrderDual.toDual_le_toDual.mp ((closureOrderIsoOrthFactorization (Λ := Λ)).monotone hc)
  rwa [← upperOrthFactorization_def, ← lowerOrthFactorization_def] at hfs

/-- For every idempotent radical `R` on `ModuleCat.{v} Λ`, the left class of
`lowerOrthFactorization R hIdem` is contained in the left class of
`upperOrthFactorization R hIdem hRad`. -/
theorem lowerOrthFactorization_left_le_upperOrthFactorization_left
    (R : ModulePreradical.{v, u} Λ) (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    (lowerOrthFactorization R hIdem).left ≤ (upperOrthFactorization R hIdem hRad).left :=
  (OrthFactorization.left_le_left_iff _ _).mpr
    (upperOrthFactorization_le_lowerOrthFactorization R hIdem hRad)

/-- Evaluating `ofClosureBot` on `closureOfOrthFactorization E M_prop hM` coincides with
`preradicalOfOrthFactorization E M_prop`. -/
theorem ofClosureBot_closureOfOrthFactorization
    (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M_prop]
    (hM : M_prop ≤ monomorphisms (ModuleCat.{v} Λ)) :
    ofClosureBot (closureOfOrthFactorization E M_prop hM) =
      preradicalOfOrthFactorization E M_prop := by
  refine ModulePreradical.ext fun M ↦ ?_
  rw [ofClosureBot_apply, closureOfOrthFactorization_apply, preradicalOfOrthFactorization_apply,
    smallestMSubmodule_def]
  congr 1
  ext K
  simp only [Set.mem_ofPred_eq, bot_le, true_and]

/-- The smallest right-class submodule of `M` for `upperOrthFactorization R hIdem hRad` equals
`R M`. -/
@[simp, grind =]
theorem smallestMSubmodule_upperOrthFactorization (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) (M : ModuleCat.{v} Λ) :
    smallestMSubmodule (upperOrthFactorization R hIdem hRad).right M = R M := by
  have h := DFunLike.congr_fun
    (ofClosureBot_closureOfOrthFactorization
      (upperOrthFactorization R hIdem hRad).left
      (upperOrthFactorization R hIdem hRad).right
      (upperOrthFactorization_right_le_monomorphisms R hIdem hRad)) M
  rw [closureOfOrthFactorization_upperOrthFactorization, ofClosureBot_apply, upperClosure_bot,
    preradicalOfOrthFactorization_apply] at h
  exact h.symm

/-- Extracting `preradicalOfOrthFactorization` from `upperOrthFactorization R hIdem hRad` recovers
`R`. -/
@[simp]
theorem preradicalOfOrthFactorization_upperOrthFactorization (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    preradicalOfOrthFactorization (upperOrthFactorization R hIdem hRad).left
      (upperOrthFactorization R hIdem hRad).right = R :=
  ModulePreradical.ext (smallestMSubmodule_upperOrthFactorization R hIdem hRad)

end LowerUpperComparison

section AdditiveUpperClosure

variable {Λ : Type u} [Ring Λ]

private lemma upperClosure_le_lowerClosure_of_isAdditive {R : ModulePreradical.{v, u} Λ}
    (hAdd : (upperClosure R).IsAdditive) :
    upperClosure R ≤ lowerClosure R := by
  rw [ModuleClosureOperator.le_iff]
  intro M N m hm
  rw [lowerClosure_apply]
  let diffMap : (M × M) →ₗ[Λ] M := LinearMap.fst Λ M M - LinearMap.snd Λ M M
  let P : Submodule Λ (M × M) := LinearMap.ker (N.mkQ.comp diffMap)
  let PMod : ModuleCat.{v} Λ := ModuleCat.of Λ P
  let π₁ : PMod ⟶ M := ModuleCat.ofHom ((LinearMap.fst Λ M M).comp P.subtype)
  let π₂ : PMod ⟶ M := ModuleCat.ofHom ((LinearMap.snd Λ M M).comp P.subtype)
  let K₁ : Submodule Λ PMod := LinearMap.ker π₁.hom
  let K₂ : Submodule Λ PMod := LinearMap.ker π₂.hom
  let diagP : M →ₗ[Λ] PMod :=
    ((LinearMap.id : M →ₗ[Λ] M).prod LinearMap.id).codRestrict P fun x ↦ by
      change N.mkQ (x - x) = 0
      rw [sub_self, map_zero]
  have hN_ker : N ≤ LinearMap.ker ((K₁ ⊔ K₂).mkQ.comp diagP) := fun n hn ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have hp₁_mem : ((0 : M), n) ∈ P := by
      change N.mkQ ((0 : M) - n) = 0
      rw [zero_sub, map_neg, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hn,
        neg_zero]
    have hp₂_mem : (n, (0 : M)) ∈ P := by
      change N.mkQ (n - (0 : M)) = 0
      rw [sub_zero, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero N).mpr hn
    have hK₁ : (⟨(0, n), hp₁_mem⟩ : PMod) ∈ K₁ := rfl
    have hK₂ : (⟨(n, 0), hp₂_mem⟩ : PMod) ∈ K₂ := rfl
    have hsum : (⟨(0, n), hp₁_mem⟩ : PMod) + ⟨(n, 0), hp₂_mem⟩ = diagP n :=
      Subtype.ext (Prod.ext (zero_add n) (add_zero n))
    exact hsum ▸ Submodule.add_mem_sup hK₁ hK₂
  let g : ModuleCat.of Λ (M ⧸ N) ⟶ ModuleCat.of Λ (PMod ⧸ (K₁ ⊔ K₂)) :=
    ModuleCat.ofHom (N.liftQ ((K₁ ⊔ K₂).mkQ.comp diagP) hN_ker)
  have hdiag_mem : diagP m ∈ upperClosure R PMod (K₁ ⊔ K₂) := by
    rw [upperClosure_apply, Submodule.mem_comap]
    exact R.map_mem g hm
  rw [hAdd.cl_sup PMod K₁ K₂] at hdiag_mem
  rcases Submodule.mem_sup.mp hdiag_mem with ⟨u, hu, v, hv, huv⟩
  let f₁ : ModuleCat.of Λ (PMod ⧸ K₁) ⟶ M := ModuleCat.ofHom (K₁.liftQ π₁.hom le_rfl)
  let f₂ : ModuleCat.of Λ (PMod ⧸ K₂) ⟶ M := ModuleCat.ofHom (K₂.liftQ π₂.hom le_rfl)
  have hu₁ : u.1.1 ∈ R M := R.map_mem f₁ hu
  have hv₂ : v.1.2 ∈ R M := R.map_mem f₂ hv
  have hv_diff : v.1.1 - v.1.2 ∈ N := (Submodule.Quotient.mk_eq_zero N).mp v.2
  have hm_eq : (v.1.1 - v.1.2) + (u.1.1 + v.1.2) = m := by
    have hfst : u.1.1 + v.1.1 = m := congrArg (fun z : PMod ↦ z.1.1) huv
    calc
      (v.1.1 - v.1.2) + (u.1.1 + v.1.2) = u.1.1 + v.1.1 := by abel
      _ = m := hfst
  exact hm_eq ▸ Submodule.add_mem_sup hv_diff ((R M).add_mem hu₁ hv₂)

/-- Three-way characterization of cohereditary preradicals on `ModuleCat.{v} Λ`: a preradical `R`
is cohereditary if and only if `upperClosure R` is additive, if and only if
`lowerClosure R = upperClosure R`. -/
theorem isCohereditary_tfae_of_upperClosure (R : ModulePreradical.{v, u} Λ) :
    List.TFAE
      [R.IsCohereditary,
       (upperClosure R).IsAdditive,
       lowerClosure R = upperClosure R] := by
  tfae_have 1 → 3 := fun hCo ↦ by
    refine ModuleClosureOperator.ext fun M N ↦ ?_
    rw [lowerClosure_apply, upperClosure_apply, (ModulePreradical.isCohereditary_iff R).mp hCo N,
      Submodule.comap_map_eq, Submodule.ker_mkQ, sup_comm (N ⊔ R M) N, ← sup_assoc, sup_idem]
  tfae_have 3 → 2 := fun hEq ↦ hEq ▸ lowerClosure_isAdditive R
  tfae_have 2 → 3 := fun hAdd ↦
    le_antisymm (lowerClosure_le_upperClosure R) (upperClosure_le_lowerClosure_of_isAdditive hAdd)
  tfae_have 3 → 1 := fun hEq ↦ by
    rw [ModulePreradical.isCohereditary_iff]
    intro M N
    have hMN := congr_fun (DFunLike.congr_fun hEq.symm M) N
    rw [upperClosure_apply, lowerClosure_apply] at hMN
    have hmap := congrArg (Submodule.map N.mkQ) hMN
    rwa [Submodule.map_comap_eq_of_surjective N.mkQ_surjective] at hmap
  tfae_finish

/-- A preradical `R` on `ModuleCat.{v} Λ` is cohereditary if and only if `upperClosure R` is
additive. -/
theorem isCohereditary_iff_upperClosure_isAdditive (R : ModulePreradical.{v, u} Λ) :
    R.IsCohereditary ↔ (upperClosure R).IsAdditive :=
  (isCohereditary_tfae_of_upperClosure R).out 1 2

/-- A preradical `R` on `ModuleCat.{v} Λ` is cohereditary if and only if
`lowerClosure R = upperClosure R`. -/
theorem isCohereditary_iff_lowerClosure_eq_upperClosure (R : ModulePreradical.{v, u} Λ) :
    R.IsCohereditary ↔ lowerClosure R = upperClosure R :=
  (isCohereditary_tfae_of_upperClosure R).out 1 3

/-- Pointwise upper-closure characterization of cohereditariness: `R` is cohereditary if and only
if `upperClosure R M N = N ⊔ R M` for every module `M` and submodule `N ≤ M`. -/
theorem isCohereditary_iff_upperClosure_eq_sup (R : ModulePreradical.{v, u} Λ) :
    R.IsCohereditary ↔
      ∀ (M : ModuleCat.{v} Λ) (N : Submodule Λ M), upperClosure R M N = N ⊔ R M := by
  rw [isCohereditary_iff_lowerClosure_eq_upperClosure, eq_comm, ModuleClosureOperator.ext_iff]
  simp only [lowerClosure_apply]

private lemma lowerClosure_eq_upperClosure_of_orthFactorization_eq
    {R : ModulePreradical.{v, u} Λ} {hIdem : R.IsIdempotent} {hRad : R.IsRadical}
    (hEq : lowerOrthFactorization R hIdem = upperOrthFactorization R hIdem hRad) :
    lowerClosure R = upperClosure R := by
  have hs :
      (⟨lowerOrthFactorization R hIdem,
        lowerOrthFactorization_right_le_monomorphisms R hIdem⟩ :
        { fs : OrthFactorization (ModuleCat.{v} Λ) //
          fs.right ≤ monomorphisms (ModuleCat.{v} Λ) }) =
      ⟨upperOrthFactorization R hIdem hRad,
        upperOrthFactorization_right_le_monomorphisms R hIdem hRad⟩ :=
    Subtype.ext hEq
  have hcl := congrArg
    (fun s ↦ ((closureOrderIsoOrthFactorization (Λ := Λ)).symm (OrderDual.toDual s)).1) hs
  simpa only [closureOrderIsoOrthFactorization_symm_apply, OrderDual.ofDual_toDual,
    closureOfOrthFactorization_lowerOrthFactorization,
    closureOfOrthFactorization_upperOrthFactorization] using hcl

/-- On `ModuleCat.{v} ℤ`, the upper orthogonal factorization system of `intTorsionPreradical` is
strictly smaller than its lower orthogonal factorization system. -/
theorem upperOrthFactorization_lt_lowerOrthFactorization_intTorsionPreradical :
    upperOrthFactorization intTorsionPreradical.{v}
        isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical <
      lowerOrthFactorization intTorsionPreradical.{v} isIdempotent_intTorsionPreradical := by
  refine lt_of_le_of_ne
    (upperOrthFactorization_le_lowerOrthFactorization intTorsionPreradical.{v}
      isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical)
    fun hEq ↦ not_isCohereditary_intTorsionPreradical ?_
  exact (isCohereditary_iff_lowerClosure_eq_upperClosure intTorsionPreradical.{v}).mpr
    (lowerClosure_eq_upperClosure_of_orthFactorization_eq hEq.symm)

end AdditiveUpperClosure

section ConditionXI

variable {Λ : Type u} [Ring Λ]

/-- Given factorizations `d₁` of `N₁ ↪ M` and `d₂` of `N₂ ↪ M`, the join `N₁ ⊔ N₂` is contained
in the join `LinearMap.range d₁.p.hom ⊔ LinearMap.range d₂.p.hom` of their right-factor images. -/
theorem sub_le_range_sup_of_factorizations {E M_prop : MorphismProperty (ModuleCat.{v} Λ)}
    {M : ModuleCat.{v} Λ} {N₁ N₂ : Submodule Λ M}
    (d₁ : MapFactorizationData E M_prop (ModuleCat.ofHom N₁.subtype))
    (d₂ : MapFactorizationData E M_prop (ModuleCat.ofHom N₂.subtype)) :
    N₁ ⊔ N₂ ≤ LinearMap.range d₁.p.hom ⊔ LinearMap.range d₂.p.hom := by
  refine sup_le_sup (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact ⟨d₁.i ⟨x, hx⟩, congrArg (fun φ : ModuleCat.of Λ N₁ ⟶ M ↦ φ ⟨x, hx⟩) d₁.fac⟩
  · exact ⟨d₂.i ⟨x, hx⟩, congrArg (fun φ : ModuleCat.of Λ N₂ ⟶ M ↦ φ ⟨x, hx⟩) d₂.fac⟩

/-- Condition `(xi)` on a pair of morphism classes `(E, M_prop)` in `ModuleCat.{v} Λ`: for every
module `M`, submodules `N₁, N₂ ≤ M`, and `(E, M_prop)`-factorizations `d₁` and `d₂` of their
inclusion monomorphisms, the canonical inclusion `N₁ ⊔ N₂ ↪ X₁ ⊔ X₂` lies in `E` and the
submodule inclusion `X₁ ⊔ X₂ ↪ M` lies in `M_prop`, where `X_k = LinearMap.range d_k.p.hom`. -/
@[expose]
def CondXI (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) : Prop :=
  ∀ {M : ModuleCat.{v} Λ} (N₁ N₂ : Submodule Λ M)
    (d₁ : MapFactorizationData E M_prop (ModuleCat.ofHom N₁.subtype))
    (d₂ : MapFactorizationData E M_prop (ModuleCat.ofHom N₂.subtype)),
    E (ModuleCat.ofHom (Submodule.inclusion (sub_le_range_sup_of_factorizations d₁ d₂))) ∧
      M_prop (ModuleCat.ofHom (LinearMap.range d₁.p.hom ⊔ LinearMap.range d₂.p.hom).subtype)

/-- Definitional unfolding of `CondXI`. -/
lemma condXI_def (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondXI E M_prop = ∀ {M : ModuleCat.{v} Λ} (N₁ N₂ : Submodule Λ M)
      (d₁ : MapFactorizationData E M_prop (ModuleCat.ofHom N₁.subtype))
      (d₂ : MapFactorizationData E M_prop (ModuleCat.ofHom N₂.subtype)),
      E (ModuleCat.ofHom (Submodule.inclusion (sub_le_range_sup_of_factorizations d₁ d₂))) ∧
        M_prop (ModuleCat.ofHom (LinearMap.range d₁.p.hom ⊔ LinearMap.range d₂.p.hom).subtype) :=
  rfl

/-- Characterization of `CondXI`. -/
@[grind =]
theorem condXI_iff (E M_prop : MorphismProperty (ModuleCat.{v} Λ)) :
    CondXI E M_prop ↔ ∀ {M : ModuleCat.{v} Λ} (N₁ N₂ : Submodule Λ M)
      (d₁ : MapFactorizationData E M_prop (ModuleCat.ofHom N₁.subtype))
      (d₂ : MapFactorizationData E M_prop (ModuleCat.ofHom N₂.subtype)),
      E (ModuleCat.ofHom (Submodule.inclusion (sub_le_range_sup_of_factorizations d₁ d₂))) ∧
        M_prop (ModuleCat.ofHom (LinearMap.range d₁.p.hom ⊔ LinearMap.range d₂.p.hom).subtype) :=
  Iff.rfl

/-- For an orthogonal factorization system `(E, M_prop)` on `ModuleCat.{v} Λ` with
`M_prop ≤ monomorphisms (ModuleCat.{v} Λ)`, condition `(xi)` holds if and only if the induced
closure operator `closureOfOrthFactorization E M_prop hM` is additive. -/
theorem condXI_iff_isAdditive (E M_prop : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M_prop]
    (hM : M_prop ≤ monomorphisms (ModuleCat.{v} Λ)) :
    CondXI E M_prop ↔ (closureOfOrthFactorization E M_prop hM).IsAdditive := by
  let c := closureOfOrthFactorization E M_prop hM
  have hc_idem : c.IsIdempotent := closureOfOrthFactorization_isIdempotent E M_prop hM
  have hc_wh : c.IsWeaklyHereditary := closureOfOrthFactorization_isWeaklyHereditary E M_prop hM
  rw [condXI_iff, ModuleClosureOperator.isAdditive_iff]
  constructor
  · intro hXI M N₁ N₂
    let d₁ := factorizationData E M_prop (ModuleCat.ofHom N₁.subtype)
    let d₂ := factorizationData E M_prop (ModuleCat.ofHom N₂.subtype)
    obtain ⟨hi, hp⟩ := hXI N₁ N₂ d₁ d₂
    let d₁₂ : MapFactorizationData E M_prop (ModuleCat.ofHom (N₁ ⊔ N₂).subtype) :=
      { Z := ModuleCat.of Λ ↥(LinearMap.range d₁.p.hom ⊔ LinearMap.range d₂.p.hom)
        i := ModuleCat.ofHom (Submodule.inclusion (sub_le_range_sup_of_factorizations d₁ d₂))
        p := ModuleCat.ofHom (LinearMap.range d₁.p.hom ⊔ LinearMap.range d₂.p.hom).subtype
        fac := by ext x; rfl
        hi := hi
        hp := hp }
    rw [closureOfOrthFactorization_eq_range E M_prop hM (N₁ ⊔ N₂) d₁₂,
      closureOfOrthFactorization_eq_range E M_prop hM N₁ d₁,
      closureOfOrthFactorization_eq_range E M_prop hM N₂ d₂,
      ModuleCat.hom_ofHom, Submodule.range_subtype]
  · intro hAdd M N₁ N₂ d₁ d₂
    have hsup : LinearMap.range d₁.p.hom ⊔ LinearMap.range d₂.p.hom = c M (N₁ ⊔ N₂) := by
      rw [← closureOfOrthFactorization_eq_range E M_prop hM N₁ d₁,
        ← closureOfOrthFactorization_eq_range E M_prop hM N₂ d₂, ← hAdd M N₁ N₂]
    refine ⟨?_, ?_⟩
    · rw [← isDense_closureOfOrthFactorization_iff E M_prop hM]
      let e_mid : ModuleCat.of Λ ↥(LinearMap.range d₁.p.hom ⊔ LinearMap.range d₂.p.hom) ≅
          ModuleCat.of Λ ↥(c M (N₁ ⊔ N₂)) :=
        (LinearEquiv.ofEq _ _ hsup).toModuleIso
      have hcomp :
          ModuleCat.ofHom (Submodule.inclusion (sub_le_range_sup_of_factorizations d₁ d₂)) ≫
            e_mid.hom =
          ModuleCat.ofHom (Submodule.inclusion (c.le_cl M (N₁ ⊔ N₂))) := by
        ext x; rfl
      rw [← c.isDense_postcomp_iso_iff _ e_mid.hom, hcomp]
      exact hc_wh.dense_inclusion M (N₁ ⊔ N₂)
    · rw [← isClosedHom_closureOfOrthFactorization_iff E M_prop hM,
        c.isClosedHom_subtype_iff, hsup]
      exact hc_idem.isClosedSubmodule_cl M (N₁ ⊔ N₂)

/-- For every idempotent preradical `R` on `ModuleCat.{v} Λ`, the lower orthogonal factorization
system `lowerOrthFactorization R hIdem` satisfies condition `(xi)`. -/
theorem lowerOrthFactorization_condXI (R : ModulePreradical.{v, u} Λ) (hIdem : R.IsIdempotent) :
    CondXI (lowerOrthFactorization R hIdem).left (lowerOrthFactorization R hIdem).right := by
  rw [condXI_iff_isAdditive _ _ (lowerOrthFactorization_right_le_monomorphisms R hIdem),
    closureOfOrthFactorization_lowerOrthFactorization]
  exact lowerClosure_isAdditive R

end ConditionXI

section CohereditaryFactorization

variable {Λ : Type u} [Ring Λ]

/-- For every idempotent radical `R` on `ModuleCat.{v} Λ`, the right class of
`upperOrthFactorization R hIdem hRad` satisfies condition `(iii)`. -/
theorem upperOrthFactorization_condIII (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    CondIII (upperOrthFactorization R hIdem hRad).right := by
  rw [← isRadical_preradicalOfOrthFactorization_iff
    (upperOrthFactorization R hIdem hRad).left
    (upperOrthFactorization R hIdem hRad).right,
    preradicalOfOrthFactorization_upperOrthFactorization]
  exact hRad

/-- For every idempotent radical `R` on `ModuleCat.{v} Λ`, `upperOrthFactorization R hIdem hRad`
unconditionally satisfies condition `(vi)`. -/
theorem upperOrthFactorization_condVI (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    CondVI (upperOrthFactorization R hIdem hRad).left
      (upperOrthFactorization R hIdem hRad).right := by
  rw [condVI_iff]
  intro M M' f _ d h hh
  let N := LinearMap.range f.hom
  have hp_mono : Mono d.p := (upperOrthFactorization_condI R hIdem hRad).mono d.hp
  have h_mono : Mono h := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨z, rfl⟩ := (LinearMap.range d.i.hom).mkQ_surjective q
    have hmk : N.mkQ (d.p z) = 0 := by
      change (d.p ≫ ModuleCat.ofHom N.mkQ) z = 0
      rw [← hh, ModuleCat.comp_apply]
      exact hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
    obtain ⟨x, hx⟩ := hmk
    have hx' : d.p (d.i x) = d.p z := by
      calc
        d.p (d.i x) = (d.i ≫ d.p) x := (ModuleCat.comp_apply d.i d.p x).symm
        _ = f x := by rw [d.fac]
        _ = d.p z := hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, (ModuleCat.mono_iff_injective d.p).mp hp_mono hx'⟩
  let c := upperClosure R
  let d₀_raw := c.closureFactorizationData
    (upperClosure_isIdempotent hRad) (upperClosure_isWeaklyHereditary hIdem) f
  let d₀ : MapFactorizationData (upperOrthFactorization R hIdem hRad).left
      (upperOrthFactorization R hIdem hRad).right f :=
    { Z := d₀_raw.Z
      i := d₀_raw.i
      p := d₀_raw.p
      fac := d₀_raw.fac
      hi := by
        rw [upperOrthFactorization_def, closureOrderIsoOrthFactorization_apply,
          OrderDual.ofDual_toDual, ModuleClosureOperator.toOrthFactorization_left]
        exact d₀_raw.hi
      hp := by
        rw [upperOrthFactorization_def, closureOrderIsoOrthFactorization_apply,
          OrderDual.ofDual_toDual, ModuleClosureOperator.toOrthFactorization_right]
        exact d₀_raw.hp }
  have hp_range : LinearMap.range d.p.hom = upperClosure R M' N :=
    (range_eq_of_mapFactorizationData d d₀).trans (Submodule.range_subtype _)
  have hrange : LinearMap.range h.hom = R (ModuleCat.of Λ (M' ⧸ N)) := by
    calc
      LinearMap.range h.hom = (⊤ : Submodule Λ _).map h.hom := LinearMap.range_eq_map h.hom
      _ = (LinearMap.range (ModuleCat.ofHom (LinearMap.range d.i.hom).mkQ).hom).map h.hom := by
        rw [ModuleCat.hom_ofHom, Submodule.range_mkQ]
      _ = LinearMap.range (ModuleCat.ofHom (LinearMap.range d.i.hom).mkQ ≫ h).hom := by
        rw [ModuleCat.hom_comp, LinearMap.range_comp]
      _ = LinearMap.range (d.p ≫ ModuleCat.ofHom N.mkQ).hom := by rw [hh]
      _ = (LinearMap.range d.p.hom).map N.mkQ := by
        rw [ModuleCat.hom_comp, LinearMap.range_comp, ModuleCat.hom_ofHom]
      _ = (upperClosure R M' N).map N.mkQ := by rw [hp_range]
      _ = R (ModuleCat.of Λ (M' ⧸ N)) := by
        rw [upperClosure_apply, Submodule.map_comap_eq_of_surjective N.mkQ_surjective]
  rw [mem_upperOrthFactorization_right_iff]
  refine ⟨h_mono, ?_⟩
  change R (ModuleCat.of Λ ((M' ⧸ N) ⧸ LinearMap.range h.hom)) = ⊥
  rw [hrange]
  exact (ModulePreradical.isRadical_iff R).mp hRad (ModuleCat.of Λ (M' ⧸ N))

/-- Eight-way characterization of cohereditariness for an idempotent radical `R` on
`ModuleCat.{v} Λ` in terms of `lowerOrthFactorization R hIdem` and
`upperOrthFactorization R hIdem hRad`. -/
theorem isCohereditary_tfae_of_idempotent_radical (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    List.TFAE
      [R.IsCohereditary,
       CondXI (upperOrthFactorization R hIdem hRad).left
         (upperOrthFactorization R hIdem hRad).right,
       lowerOrthFactorization R hIdem = upperOrthFactorization R hIdem hRad,
       (lowerOrthFactorization R hIdem).left = (upperOrthFactorization R hIdem hRad).left,
       ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'),
         R (ModuleCat.of Λ (M' ⧸ LinearMap.range f.hom)) = ⊤ →
           LinearMap.range f.hom ⊔ R M' = ⊤,
       (lowerOrthFactorization R hIdem).right = (upperOrthFactorization R hIdem hRad).right,
       ∀ {M : ModuleCat.{v} Λ} (N : Submodule Λ M),
         R M ≤ N → R (ModuleCat.of Λ (M ⧸ N)) = ⊥,
       CondI (upperOrthFactorization R hIdem hRad).right ∧
         CondII (upperOrthFactorization R hIdem hRad).right ∧
         CondVI (upperOrthFactorization R hIdem hRad).left
           (upperOrthFactorization R hIdem hRad).right] := by
  tfae_have 1 ↔ 2 := by
    rw [isCohereditary_iff_upperClosure_isAdditive,
      condXI_iff_isAdditive _ _ (upperOrthFactorization_right_le_monomorphisms R hIdem hRad),
      closureOfOrthFactorization_upperOrthFactorization]
  tfae_have 1 → 3 := fun hCo ↦ by
    have hcl : lowerClosure R = upperClosure R :=
      (isCohereditary_iff_lowerClosure_eq_upperClosure R).mp hCo
    let c₁ : { c : ModuleClosureOperator.{v, u} Λ // c.IsIdempotent ∧ c.IsWeaklyHereditary } :=
      ⟨lowerClosure R, lowerClosure_isIdempotent R, lowerClosure_isWeaklyHereditary hIdem⟩
    let c₂ : { c : ModuleClosureOperator.{v, u} Λ // c.IsIdempotent ∧ c.IsWeaklyHereditary } :=
      ⟨upperClosure R, upperClosure_isIdempotent hRad, upperClosure_isWeaklyHereditary hIdem⟩
    have hc_eq : c₁ = c₂ := Subtype.ext hcl
    exact congrArg (fun c ↦ (OrderDual.ofDual (closureOrderIsoOrthFactorization c)).1) hc_eq
  tfae_have 3 → 4 := congrArg OrthFactorization.left
  tfae_have 4 → 5 := fun hLeft M M' f hf ↦ by
    rw [← mem_lowerOrthFactorization_left_iff R hIdem, hLeft,
      mem_upperOrthFactorization_left_iff R hIdem hRad]
    exact hf
  tfae_have 5 → 4 := fun h5 ↦ by
    refine le_antisymm
      (lowerOrthFactorization_left_le_upperOrthFactorization_left R hIdem hRad)
      fun M M' f hf ↦ ?_
    rw [mem_lowerOrthFactorization_left_iff]
    exact h5 f ((mem_upperOrthFactorization_left_iff R hIdem hRad f).mp hf)
  tfae_have 4 → 3 := OrthFactorization.ext_left
  tfae_have 3 → 6 := congrArg OrthFactorization.right
  tfae_have 6 → 7 := fun hRight M N hRN ↦ by
    have hm₁ : (lowerOrthFactorization R hIdem).right (ModuleCat.ofHom N.subtype) := by
      rw [mem_lowerOrthFactorization_right_iff, ModuleCat.hom_ofHom, Submodule.range_subtype]
      exact ⟨ModuleCat.mono_as_hom'_subtype N, hRN⟩
    have hm₂ : (upperOrthFactorization R hIdem hRad).right (ModuleCat.ofHom N.subtype) :=
      hRight ▸ hm₁
    rw [mem_upperOrthFactorization_right_iff, ModuleCat.hom_ofHom, Submodule.range_subtype] at hm₂
    exact hm₂.2
  tfae_have 7 → 6 := fun h7 ↦ by
    refine le_antisymm (fun M M' m hm ↦ ?_)
      (upperOrthFactorization_le_lowerOrthFactorization R hIdem hRad)
    rw [mem_lowerOrthFactorization_right_iff] at hm
    rw [mem_upperOrthFactorization_right_iff]
    exact ⟨hm.1, h7 (LinearMap.range m.hom) hm.2⟩
  tfae_have 6 → 1 := fun hRight ↦
    (isCohereditary_iff_lowerClosure_eq_upperClosure R).mpr
      (lowerClosure_eq_upperClosure_of_orthFactorization_eq (OrthFactorization.ext_right hRight))
  tfae_have 3 → 8 := fun hEq ↦ by
    refine ⟨upperOrthFactorization_condI R hIdem hRad, ?_,
      upperOrthFactorization_condVI R hIdem hRad⟩
    rw [← hEq]
    exact lowerOrthFactorization_condII R hIdem
  tfae_have 8 → 7 := fun ⟨_, hII, _⟩ M N hRN ↦ by
    have hmR : (upperOrthFactorization R hIdem hRad).right (ModuleCat.ofHom (R M).subtype) := by
      rw [mem_upperOrthFactorization_right_iff, ModuleCat.hom_ofHom, Submodule.range_subtype]
      exact ⟨ModuleCat.mono_as_hom'_subtype (R M),
        (ModulePreradical.isRadical_iff R).mp hRad M⟩
    have hfac : ModuleCat.ofHom (Submodule.inclusion hRN) ≫ ModuleCat.ofHom N.subtype =
        ModuleCat.ofHom (R M).subtype := by
      ext x; rfl
    have hmN := (condII_iff _).mp hII _ _ _ hmR (ModuleCat.mono_as_hom'_subtype N) hfac
    rw [mem_upperOrthFactorization_right_iff, ModuleCat.hom_ofHom, Submodule.range_subtype] at hmN
    exact hmN.2
  tfae_finish

/-- An idempotent radical `R` is cohereditary if and only if
`upperOrthFactorization R hIdem hRad` satisfies condition `(xi)`. -/
theorem isCohereditary_iff_upperCondXI (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsCohereditary ↔
      CondXI (upperOrthFactorization R hIdem hRad).left
        (upperOrthFactorization R hIdem hRad).right :=
  (isCohereditary_tfae_of_idempotent_radical R hIdem hRad).out 1 2

/-- An idempotent radical `R` is cohereditary if and only if
`lowerOrthFactorization R hIdem = upperOrthFactorization R hIdem hRad`. -/
theorem isCohereditary_iff_lower_eq_upper (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsCohereditary ↔ lowerOrthFactorization R hIdem = upperOrthFactorization R hIdem hRad :=
  (isCohereditary_tfae_of_idempotent_radical R hIdem hRad).out 1 3

/-- An idempotent radical `R` is cohereditary if and only if the left classes of
`lowerOrthFactorization R hIdem` and `upperOrthFactorization R hIdem hRad` coincide. -/
theorem isCohereditary_iff_lower_left_eq_upper_left (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsCohereditary ↔
      (lowerOrthFactorization R hIdem).left = (upperOrthFactorization R hIdem hRad).left :=
  (isCohereditary_tfae_of_idempotent_radical R hIdem hRad).out 1 4

/-- An idempotent radical `R` is cohereditary if and only if every homomorphism `f : M ⟶ M'`
with `R (M' ⧸ LinearMap.range f.hom) = ⊤` satisfies `LinearMap.range f.hom ⊔ R M' = ⊤`. -/
theorem isCohereditary_iff_range_sup_eq_top (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsCohereditary ↔
      ∀ {M M' : ModuleCat.{v} Λ} (f : M ⟶ M'),
        R (ModuleCat.of Λ (M' ⧸ LinearMap.range f.hom)) = ⊤ →
          LinearMap.range f.hom ⊔ R M' = ⊤ :=
  (isCohereditary_tfae_of_idempotent_radical R hIdem hRad).out 1 5

/-- An idempotent radical `R` is cohereditary if and only if the right classes of
`lowerOrthFactorization R hIdem` and `upperOrthFactorization R hIdem hRad` coincide. -/
theorem isCohereditary_iff_lower_right_eq_upper_right (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsCohereditary ↔
      (lowerOrthFactorization R hIdem).right = (upperOrthFactorization R hIdem hRad).right :=
  (isCohereditary_tfae_of_idempotent_radical R hIdem hRad).out 1 6

/-- An idempotent radical `R` is cohereditary if and only if `R (M ⧸ N) = ⊥` for every module `M`
and submodule `N ≤ M` containing `R M`. -/
theorem isCohereditary_iff_quotient_eq_bot_of_le (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsCohereditary ↔
      ∀ {M : ModuleCat.{v} Λ} (N : Submodule Λ M), R M ≤ N → R (ModuleCat.of Λ (M ⧸ N)) = ⊥ :=
  (isCohereditary_tfae_of_idempotent_radical R hIdem hRad).out 1 7

/-- An idempotent radical `R` is cohereditary if and only if
`upperOrthFactorization R hIdem hRad` satisfies conditions `(i)`, `(ii)`, and `(vi)`. -/
theorem isCohereditary_iff_upperCondI_II_VI (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsCohereditary ↔
      CondI (upperOrthFactorization R hIdem hRad).right ∧
        CondII (upperOrthFactorization R hIdem hRad).right ∧
        CondVI (upperOrthFactorization R hIdem hRad).left
          (upperOrthFactorization R hIdem hRad).right :=
  (isCohereditary_tfae_of_idempotent_radical R hIdem hRad).out 1 8

/-- Since `(i)` and `(vi)` hold unconditionally for `upperOrthFactorization R hIdem hRad`, an
idempotent radical `R` is cohereditary if and only if `(upperOrthFactorization R hIdem hRad).right`
satisfies condition `(ii)`. -/
theorem isCohereditary_iff_upperCondII (R : ModulePreradical.{v, u} Λ)
    (hIdem : R.IsIdempotent) (hRad : R.IsRadical) :
    R.IsCohereditary ↔ CondII (upperOrthFactorization R hIdem hRad).right := by
  rw [isCohereditary_iff_upperCondI_II_VI R hIdem hRad]
  exact ⟨fun ⟨_, hII, _⟩ ↦ hII, fun hII ↦
    ⟨upperOrthFactorization_condI R hIdem hRad, hII,
      upperOrthFactorization_condVI R hIdem hRad⟩⟩

/-- For every cohereditary idempotent preradical `R`, the lower and upper orthogonal factorization
systems coincide. -/
theorem lowerOrthFactorization_eq_upperOrthFactorization_of_isCohereditary
    (R : ModulePreradical.{v, u} Λ) (hIdem : R.IsIdempotent) (hCo : R.IsCohereditary) :
    lowerOrthFactorization R hIdem = upperOrthFactorization R hIdem hCo.isRadical :=
  (isCohereditary_iff_lower_eq_upper R hIdem hCo.isRadical).mp hCo

/-- Order-reversing bijection between cohereditary idempotent radicals on `ModuleCat.{v} Λ` and
orthogonal factorization systems satisfying conditions `(i)`, `(vii)`, and `(xi)`. -/
@[expose]
def cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization :
    { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsCohereditary ∧ R.IsRadical } ≃o
      ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
        CondI fs.right ∧ CondVII fs.left fs.right ∧ CondXI fs.left fs.right })ᵒᵈ where
  toFun R := OrderDual.toDual
    ⟨upperOrthFactorization R.1 R.2.1 R.2.2.2,
      upperOrthFactorization_condI R.1 R.2.1 R.2.2.2,
      upperOrthFactorization_condVII R.1 R.2.1 R.2.2.2,
      (isCohereditary_iff_upperCondXI R.1 R.2.1 R.2.2.2).mp R.2.2.1⟩
  invFun s :=
    let fs := (OrderDual.ofDual s).1
    let hM : fs.right ≤ monomorphisms (ModuleCat.{v} Λ) :=
      (condI_iff fs.right).mp (OrderDual.ofDual s).2.1
    let hVII : CondVII fs.left fs.right := (OrderDual.ofDual s).2.2.1
    let hXI : CondXI fs.left fs.right := (OrderDual.ofDual s).2.2.2
    let R_sub := (idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).symm
      (OrderDual.toDual ⟨fs, hM, hVII⟩)
    have hfs_eq : upperOrthFactorization R_sub.1 R_sub.2.1 R_sub.2.2 = fs :=
      congrArg (fun x ↦ (OrderDual.ofDual x).1)
        ((idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).apply_symm_apply
          (OrderDual.toDual ⟨fs, hM, hVII⟩))
    ⟨R_sub.1, R_sub.2.1,
      (isCohereditary_iff_upperCondXI R_sub.1 R_sub.2.1 R_sub.2.2).mpr (hfs_eq ▸ hXI),
      R_sub.2.2⟩
  left_inv R := by
    apply Subtype.ext
    dsimp only
    let R' : { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsRadical } :=
      ⟨R.1, R.2.1, R.2.2.2⟩
    exact congrArg Subtype.val
      ((idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).left_inv R')
  right_inv s := by
    refine OrderDual.ofDual.injective (Subtype.ext ?_)
    dsimp only
    let fs := (OrderDual.ofDual s).1
    let hM : fs.right ≤ monomorphisms (ModuleCat.{v} Λ) :=
      (condI_iff fs.right).mp (OrderDual.ofDual s).2.1
    let hVII : CondVII fs.left fs.right := (OrderDual.ofDual s).2.2.1
    exact congrArg (fun x ↦ (OrderDual.ofDual x).1)
      ((idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).apply_symm_apply
        (OrderDual.toDual ⟨fs, hM, hVII⟩))
  map_rel_iff' {R₁ R₂} := by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
    have h_iso := (idempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).le_iff_le
      (x := ⟨R₁.1, R₁.2.1, R₁.2.2.2⟩)
      (y := ⟨R₂.1, R₂.2.1, R₂.2.2.2⟩)
    simp only [idempotentRadicalOrderIsoUpperOrthFactorization_apply,
      OrderDual.toDual_le_toDual] at h_iso
    exact h_iso

/-- Forward evaluation of `cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization`. -/
@[simp, grind =]
theorem cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization_apply
    (R : { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsCohereditary ∧ R.IsRadical }) :
    cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ) R = OrderDual.toDual
      ⟨upperOrthFactorization R.1 R.2.1 R.2.2.2,
        upperOrthFactorization_condI R.1 R.2.1 R.2.2.2,
        upperOrthFactorization_condVII R.1 R.2.1 R.2.2.2,
        (isCohereditary_iff_upperCondXI R.1 R.2.1 R.2.2.2).mp R.2.2.1⟩ :=
  rfl

/-- Inverse evaluation of `cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization`. -/
@[simp, grind =]
theorem cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization_symm_apply
    (s : ({ fs : OrthFactorization (ModuleCat.{v} Λ) //
      CondI fs.right ∧ CondVII fs.left fs.right ∧ CondXI fs.left fs.right })ᵒᵈ) :
    ((cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).symm s).1 =
      ofClosureBot (closureOfOrthFactorization (OrderDual.ofDual s).1.left
        (OrderDual.ofDual s).1.right ((condI_iff _).mp (OrderDual.ofDual s).2.1)) :=
  rfl

/-- For every cohereditary idempotent radical `R`, the underlying `OrthFactorization` assigned by
`cohereditaryIdempotentRadicalOrderIsoOrthFactorization` (`lowerOrthFactorization`) agrees with
that assigned by `cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization`
(`upperOrthFactorization`). -/
theorem cohereditaryIdempotentRadicalOrderIso_val_eq
    (R : { R : ModulePreradical.{v, u} Λ // R.IsIdempotent ∧ R.IsCohereditary ∧ R.IsRadical }) :
    (OrderDual.ofDual (cohereditaryIdempotentRadicalOrderIsoOrthFactorization (Λ := Λ) R)).1 =
      (OrderDual.ofDual
        (cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ) R)).1 :=
  (isCohereditary_iff_lower_eq_upper R.1 R.2.1 R.2.2.2).mp R.2.2.1

/-- An orthogonal factorization system `fs` on `ModuleCat.{v} Λ` satisfies conditions `(i)`,
`(ii)`, and `(vi)` if and only if it satisfies conditions `(i)`, `(vii)`, and `(xi)`. -/
theorem condI_condII_condVI_iff_condI_condVII_condXI
    (fs : OrthFactorization (ModuleCat.{v} Λ)) :
    (CondI fs.right ∧ CondII fs.right ∧ CondVI fs.left fs.right) ↔
      (CondI fs.right ∧ CondVII fs.left fs.right ∧ CondXI fs.left fs.right) := by
  constructor
  · intro h
    let s := OrderDual.toDual
      (⟨fs, h⟩ : { fs : OrthFactorization (ModuleCat.{v} Λ) //
        CondI fs.right ∧ CondII fs.right ∧ CondVI fs.left fs.right })
    let R := (cohereditaryIdempotentRadicalOrderIsoOrthFactorization (Λ := Λ)).symm s
    have hlow : lowerOrthFactorization R.1 R.2.1 = fs :=
      congrArg (fun x ↦ (OrderDual.ofDual x).1)
        ((cohereditaryIdempotentRadicalOrderIsoOrthFactorization (Λ := Λ)).apply_symm_apply s)
    have hup : upperOrthFactorization R.1 R.2.1 R.2.2.2 = fs :=
      ((isCohereditary_iff_lower_eq_upper R.1 R.2.1 R.2.2.2).mp R.2.2.1).symm.trans hlow
    have hcond : CondI (upperOrthFactorization R.1 R.2.1 R.2.2.2).right ∧
        CondVII (upperOrthFactorization R.1 R.2.1 R.2.2.2).left
          (upperOrthFactorization R.1 R.2.1 R.2.2.2).right ∧
        CondXI (upperOrthFactorization R.1 R.2.1 R.2.2.2).left
          (upperOrthFactorization R.1 R.2.1 R.2.2.2).right :=
      ⟨upperOrthFactorization_condI R.1 R.2.1 R.2.2.2,
        upperOrthFactorization_condVII R.1 R.2.1 R.2.2.2,
        (isCohereditary_iff_upperCondXI R.1 R.2.1 R.2.2.2).mp R.2.2.1⟩
    rwa [hup] at hcond
  · intro h
    let s := OrderDual.toDual
      (⟨fs, h⟩ : { fs : OrthFactorization (ModuleCat.{v} Λ) //
        CondI fs.right ∧ CondVII fs.left fs.right ∧ CondXI fs.left fs.right })
    let R := (cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).symm s
    have hup : upperOrthFactorization R.1 R.2.1 R.2.2.2 = fs :=
      congrArg (fun x ↦ (OrderDual.ofDual x).1)
        ((cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).apply_symm_apply s)
    have hcond := (isCohereditary_iff_upperCondI_II_VI R.1 R.2.1 R.2.2.2).mp R.2.2.1
    rwa [hup] at hcond

/-- For any orthogonal factorization system `fs` satisfying the equivalent cohereditary conditions
`(i), (ii), (vi)` and `(i), (vii), (xi)`, the inverse maps of
`cohereditaryIdempotentRadicalOrderIsoOrthFactorization` and
`cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization` assign the same preradical. -/
theorem cohereditaryIdempotentRadicalOrderIso_symm_val_eq
    (fs : OrthFactorization (ModuleCat.{v} Λ))
    (h₁ : CondI fs.right ∧ CondII fs.right ∧ CondVI fs.left fs.right)
    (h₂ : CondI fs.right ∧ CondVII fs.left fs.right ∧ CondXI fs.left fs.right) :
    ((cohereditaryIdempotentRadicalOrderIsoOrthFactorization (Λ := Λ)).symm
        (OrderDual.toDual ⟨fs, h₁⟩)).1 =
      ((cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization (Λ := Λ)).symm
        (OrderDual.toDual ⟨fs, h₂⟩)).1 := by
  rw [cohereditaryIdempotentRadicalOrderIsoOrthFactorization_symm_apply,
    cohereditaryIdempotentRadicalOrderIsoUpperOrthFactorization_symm_apply,
    OrderDual.ofDual_toDual, OrderDual.ofDual_toDual,
    ofClosureBot_closureOfOrthFactorization]

end CohereditaryFactorization

section NonVacuity

/-- On `ModuleCat.{v} (ZMod 6)`, the `2`-torsion radical induces a strictly intermediate
orthogonal factorization system `fs = upperOrthFactorization R hIdem hRad` satisfying all eleven
conditions `(i)`–`(xi)` simultaneously. -/
theorem exists_nontrivial_cohereditary_upperOrthFactorization :
    ∃ fs : OrthFactorization (ModuleCat.{v} (ZMod 6)),
      (⊥ : OrthFactorization (ModuleCat.{v} (ZMod 6))) < fs ∧
        fs < epiMonoOrthFactorization ∧
        CondI fs.right ∧ CondII fs.right ∧ CondIII fs.right ∧
        CondIV fs.right ∧ CondV fs.left fs.right ∧ CondVI fs.left fs.right ∧
        CondVII fs.left fs.right ∧ CondVIII fs.left ∧
        CondIX fs.left fs.right ∧ CondX fs.left fs.right ∧
        CondXI fs.left fs.right := by
  obtain ⟨fs, hbot, hepi, hI, hII, hIII, hIV, hV, hVI⟩ :=
    exists_nontrivial_cohereditary_lowerOrthFactorization.{v}
  let s := OrderDual.toDual
    (⟨fs, hI, hII, hVI⟩ : { fs : OrthFactorization (ModuleCat.{v} (ZMod 6)) //
      CondI fs.right ∧ CondII fs.right ∧ CondVI fs.left fs.right })
  let R := (cohereditaryIdempotentRadicalOrderIsoOrthFactorization (Λ := ZMod 6)).symm s
  have hlow : lowerOrthFactorization R.1 R.2.1 = fs :=
    congrArg (fun x ↦ (OrderDual.ofDual x).1)
      ((cohereditaryIdempotentRadicalOrderIsoOrthFactorization (Λ := ZMod 6)).apply_symm_apply s)
  have hup : upperOrthFactorization R.1 R.2.1 R.2.2.2 = fs :=
    ((isCohereditary_iff_lower_eq_upper R.1 R.2.1 R.2.2.2).mp R.2.2.1).symm.trans hlow
  have hHer : R.1.IsHereditary :=
    (isHereditary_iff_lowerCondIV R.1 R.2.1).mpr (hlow.symm ▸ hIV)
  have hVII : CondVII fs.left fs.right :=
    hup ▸ upperOrthFactorization_condVII R.1 R.2.1 R.2.2.2
  have hVIII : CondVIII fs.left :=
    hup ▸ (isHereditary_iff_condVIII_upperOrthFactorization R.1 R.2.1 R.2.2.2).mp hHer
  have hIX : CondIX fs.left fs.right :=
    hup ▸ (isHereditary_iff_condIX_upperOrthFactorization R.1 R.2.1 R.2.2.2).mp hHer
  have hX : CondX fs.left fs.right :=
    hup ▸ (isHereditary_iff_condX_upperOrthFactorization.{v, 0} R.1 R.2.1 R.2.2.2).mp hHer
  have hXI : CondXI fs.left fs.right :=
    hup ▸ (isCohereditary_iff_upperCondXI R.1 R.2.1 R.2.2.2).mp R.2.2.1
  exact ⟨fs, hbot, hepi, hI, hII, hIII, hIV, hV, hVI, hVII, hVIII, hIX, hX, hXI⟩

/-- On `ModuleCat.{v} ℤ`, the upper orthogonal factorization system of `intTorsionPreradical`
sits strictly between `⊥` and `lowerOrthFactorization intTorsionPreradical`, satisfies `(i)`,
`(iii)`, `(iv)`, `(v)`, `(vi)`, `(vii)`, `(viii)`, `(ix)`, and `(x)`, and fails `(ii)` and
`(xi)`. -/
theorem upperOrthFactorization_intTorsionPreradical_conditions :
    let fs := upperOrthFactorization intTorsionPreradical.{v}
      isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical
    (⊥ : OrthFactorization (ModuleCat.{v} ℤ)) < fs ∧
      fs < lowerOrthFactorization intTorsionPreradical.{v} isIdempotent_intTorsionPreradical ∧
      CondI fs.right ∧
      ¬ CondII fs.right ∧
      CondIII fs.right ∧
      CondIV fs.right ∧
      CondV fs.left fs.right ∧
      CondVI fs.left fs.right ∧
      CondVII fs.left fs.right ∧
      CondVIII fs.left ∧
      CondIX fs.left fs.right ∧
      CondX fs.left fs.right ∧
      ¬ CondXI fs.left fs.right := by
  intro fs
  have hbot : (⊥ : OrthFactorization (ModuleCat.{v} ℤ)) < fs := by
    refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    let M₀ : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} PUnit)
    let M₁ : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} ℤ)
    let m₀ : M₀ ⟶ M₁ := 0
    have hm₀_mono : Mono m₀ :=
      (ModuleCat.mono_iff_injective m₀).mpr fun x y _ ↦ Subsingleton.elim x y
    have hm₀_range : LinearMap.range m₀.hom = ⊥ :=
      eq_bot_iff.mpr fun _ ⟨_, hy⟩ ↦ hy.symm
    have hM₁_tor : intTorsionPreradical M₁ = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨n, hn, hnx⟩ := (mem_intTorsionPreradical_iff x).mp hx
      have hmul : n * x.down = 0 := by
        have hd : n • x.down = 0 := congrArg ULift.down hnx
        rwa [zsmul_eq_mul] at hd
      rw [Submodule.mem_bot]
      exact ULift.ext ((mul_eq_zero.mp hmul).resolve_left hn)
    have hQ_tor : intTorsionPreradical (ModuleCat.of ℤ (M₁ ⧸ LinearMap.range m₀.hom)) = ⊥ := by
      let e : ModuleCat.of ℤ (M₁ ⧸ LinearMap.range m₀.hom) ≅ M₁ :=
        (Submodule.quotEquivOfEqBot _ hm₀_range).toModuleIso
      rw [← intTorsionPreradical.comap_iso e, hM₁_tor, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)
    have hm₀_fs : fs.right m₀ :=
      (mem_upperOrthFactorization_right_iff _ _ _ m₀).mpr ⟨hm₀_mono, hQ_tor⟩
    have hm₀_bot : (⊥ : OrthFactorization (ModuleCat.{v} ℤ)).right m₀ := hEq ▸ hm₀_fs
    rw [OrthFactorization.bot_right, isomorphisms.iff, ConcreteCategory.isIso_iff_bijective]
      at hm₀_bot
    obtain ⟨x, hx⟩ := hm₀_bot.2 (ULift.up (1 : ℤ))
    exact zero_ne_one (congrArg ULift.down hx)
  have hI : CondI fs.right :=
    upperOrthFactorization_condI intTorsionPreradical.{v}
      isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical
  have hnotII : ¬ CondII fs.right := by
    rw [← isCohereditary_iff_upperCondII intTorsionPreradical.{v}
      isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical]
    exact not_isCohereditary_intTorsionPreradical
  have hIII : CondIII fs.right :=
    upperOrthFactorization_condIII intTorsionPreradical.{v}
      isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical
  have hIV : CondIV fs.right := by
    rw [condIV_iff]
    intro M M' f hf
    rw [smallestMSubmodule_upperOrthFactorization, smallestMSubmodule_upperOrthFactorization]
    exact ((ModulePreradical.isHereditary_iff_comap_of_mono intTorsionPreradical.{v}).mp
      isHereditary_intTorsionPreradical f hf).symm
  have hV : CondV fs.left fs.right :=
    (condIV_iff_condV fs.left fs.right hI).mp hIV
  have hVI : CondVI fs.left fs.right :=
    upperOrthFactorization_condVI intTorsionPreradical.{v}
      isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical
  have hVII : CondVII fs.left fs.right :=
    upperOrthFactorization_condVII intTorsionPreradical.{v}
      isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical
  have hVIII : CondVIII fs.left :=
    (isHereditary_iff_condVIII_upperOrthFactorization intTorsionPreradical.{v}
      isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical).mp
      isHereditary_intTorsionPreradical
  have hIX : CondIX fs.left fs.right :=
    (isHereditary_iff_condIX_upperOrthFactorization intTorsionPreradical.{v}
      isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical).mp
      isHereditary_intTorsionPreradical
  have hX : CondX fs.left fs.right :=
    (isHereditary_iff_condX_upperOrthFactorization.{v, 0} intTorsionPreradical.{v}
      isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical).mp
      isHereditary_intTorsionPreradical
  have hnotXI : ¬ CondXI fs.left fs.right := by
    rw [← isCohereditary_iff_upperCondXI intTorsionPreradical.{v}
      isIdempotent_intTorsionPreradical isRadical_intTorsionPreradical]
    exact not_isCohereditary_intTorsionPreradical
  exact ⟨hbot, upperOrthFactorization_lt_lowerOrthFactorization_intTorsionPreradical,
    hI, hnotII, hIII, hIV, hV, hVI, hVII, hVIII, hIX, hX, hnotXI⟩

end NonVacuity

end Papers.arxiv_2610_34969
