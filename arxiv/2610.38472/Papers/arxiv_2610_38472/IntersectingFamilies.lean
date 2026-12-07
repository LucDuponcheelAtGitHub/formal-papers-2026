module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_38472.CosetCayleyBounds
public import Papers.arxiv_2610_38472.FixedSpaceEta
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Papers.arxiv_2610_38472.CharacterSums
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Intersecting Subgroups and Upper Bounds for Cases 1–3

This module formalizes the three intersecting subgroup families (`Lemmas \ref{K1}`, `\ref{K2}`,
and `\ref{Borel}`) and the matching upper-bound proofs for Cases 1–3 (`Sections 4.1–4.3`) from
`arXiv:2610.38472v3`:

1. **Subgroup `K₁` (`Lemma \ref{K1}`)**: `subgroupK1`, cardinality `|GL₂(q)| / ℓ`, and the
   `1`-intersecting proof when `2 ∤ ℓ` via `3 * o(z F*) ≤ q + 1`.
2. **Subgroup `K₂` (`Lemma \ref{K2}`)**: `subgroupK2`, cardinality `|GL₂(q)| / (2ℓ)` when
   `χ(-1) = 1`, and the `2`-intersecting proof via reduction to `SL₂(q)` and
   `4 * o(z F*) ≤ q + 1`.
3. **Subgroup `B_t` (`Lemma \ref{Borel}`)**: `subgroupBorelInter`, cardinality
   `|GL₂(q)| / (kℓ(q + 1))`, and the `t`-intersecting proof for `t ≤ k`, `k ∣ q - 1`, and
   `t ≤ q / p - 1`.
4. **Case 1 upper bound (`Section \ref{case1}`)**: class-function weight `case1Weight`, Babai
   eigenvalues in `{ℓ - 1, 0, -1}`, and Hoffman bound `|S| ≤ |GL₂(q)| / ℓ`.
5. **Case 2 upper bound (`Section \ref{case2}`)**: non-split torus coset-difference weight
   `case2Weight` and Hoffman bound `|S| ≤ |GL₂(q)| / (2ℓ)` when `2 ∣ ℓ`.
6. **Case 3 upper bound (`Section \ref{case3}`)**: explicit `2ℓ`-clique `case3Clique` in
   `derangementCayley ρ 2` and Cayley clique–coclique bound `|S| ≤ |GL₂(q)| / (2ℓ)`.

## Main declarations

* `Papers.arxiv_2610_38472.subgroupK1`, `Papers.arxiv_2610_38472.card_subgroupK1`,
  `Papers.arxiv_2610_38472.isIntersectingFamily_subgroupK1`.
* `Papers.arxiv_2610_38472.subgroupK2`, `Papers.arxiv_2610_38472.card_subgroupK2`,
  `Papers.arxiv_2610_38472.isIntersectingFamily_subgroupK2`,
  `Papers.arxiv_2610_38472.isIntersectingFamily_one_of_two`.
* `Papers.arxiv_2610_38472.subgroupBorelInter`,
  `Papers.arxiv_2610_38472.card_subgroupBorelInter`,
  `Papers.arxiv_2610_38472.isIntersectingFamily_subgroupBorelInter`.
* `Papers.arxiv_2610_38472.case1Weight`, `Papers.arxiv_2610_38472.sum_case1Weight`,
  `Papers.arxiv_2610_38472.charEigenvalue_case1Weight`,
  `Papers.arxiv_2610_38472.card_le_case1`.
* `Papers.arxiv_2610_38472.case2TorusSubgroup`,
  `Papers.arxiv_2610_38472.case2KernelSubgroup`, `Papers.arxiv_2610_38472.case2Weight`,
  `Papers.arxiv_2610_38472.card_le_case2`.
* `Papers.arxiv_2610_38472.case3Clique`, `Papers.arxiv_2610_38472.card_case3Clique`,
  `Papers.arxiv_2610_38472.isClique_case3Clique`, `Papers.arxiv_2610_38472.card_le_case3`.

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 3.2 (`Lemmas \ref{K1}`, `\ref{K2}`, `\ref{Borel}`, lines 289–332).
* Sections 4.1–4.3 (`\label{case1}`–`\label{case3}`, lines 400–413).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_38472

section CommonHelpers

private lemma scalar_injective {F : Type*} [Field F] :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin 2) : Fˣ →* GL (Fin 2) F) := by
  intro a b h
  have hmat := congrArg (fun u : GL (Fin 2) F ↦ (u : Matrix (Fin 2) (Fin 2) F)) h
  have h00 := congrFun₂ hmat 0 0
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h00
  exact Units.ext h00

private lemma gl2C1_inv {F : Type*} [Field F] (x : Fˣ) : (gl2C1 x)⁻¹ = gl2C1 x⁻¹ := by
  rw [gl2C1_def, gl2C1_def, map_inv]

private lemma det_eq_of_isConj {F : Type*} [Field F] {g h : GL (Fin 2) F} (hc : IsConj g h) :
    Matrix.GeneralLinearGroup.det g = Matrix.GeneralLinearGroup.det h := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  rw [← hc]; simp

private lemma neg_one_ne_one_units_of_odd {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : (-1 : Fˣ) ≠ 1 := by
  intro h
  have h1 : (-1 : F) = 1 := congrArg Units.val h
  have h2 : ((2 : ℕ) : F) = 0 := by
    rw [Nat.cast_two, ← one_add_one_eq_two]; conv_rhs => rw [← add_neg_cancel (1 : F), h1]
  have hrc : ringChar F ≠ 2 := TauCeti.FiniteField.ringChar_ne_two_of_odd_card
    ((Nat.card_eq_fintype_card (α := F)).symm ▸ hodd)
  rcases (Nat.dvd_prime Nat.prime_two).mp ((ringChar.spec F 2).mp h2) with h1' | h2'
  · exact one_ne_zero (α := F) <| (Nat.cast_one (R := F)).symm.trans
      ((ringChar.spec F 1).mpr (by rw [h1']))
  · exact hrc h2'

private lemma units_map_neg_one {F K : Type*} [Field F] [Field K] [Algebra F K] :
    Units.map (algebraMap F K : F →* K) (-1 : Fˣ) = (-1 : Kˣ) := by ext; simp

private lemma eq_one_of_sq_eq_one_of_pow_odd {u : ℂˣ} {ℓ : ℕ} (hodd : ¬ Even ℓ)
    (h2 : u ^ 2 = 1) (hℓ : u ^ ℓ = 1) : u = 1 := by
  have hcop : Nat.Coprime 2 ℓ :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (mt even_iff_two_dvd.mpr hodd)
  have h1 : orderOf u ∣ Nat.gcd 2 ℓ :=
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h2) (orderOf_dvd_iff_pow_eq_one.mpr hℓ)
  rw [hcop, Nat.dvd_one] at h1
  exact orderOf_eq_one_iff.mp h1

private lemma apply_eq_one_of_sq_eq_one_units {F K : Type*} [Field F] [Field K] [Algebra F K]
    {χ : Kˣ →* ℂˣ} (hneg1 : χ (-1) = 1) {x : Fˣ} (hx2 : (x : F) ^ 2 = 1) :
    χ (Units.map (algebraMap F K : F →* K) x) = 1 := by
  rcases sq_eq_one_iff.mp hx2 with h1 | hm1
  · rw [show x = 1 from Units.ext h1, map_one, map_one]
  · rw [show x = -1 from Units.ext hm1, units_map_neg_one, hneg1]

private lemma ker_units_eq_pow_range {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (χ : Kˣ →* ℂˣ) :
    (χ.comp (Units.map (algebraMap F K : F →* K))).ker =
      (powMonoidHom (charImgCard F K χ) : Fˣ →* Fˣ).range := by
  let _ := Fintype.ofFinite F
  refine (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
  · rintro _ ⟨x, rfl⟩
    rw [powMonoidHom_apply, MonoidHom.mem_ker, MonoidHom.comp_apply, map_pow, map_pow]
    exact pow_charImgCard_eq_one χ x
  · have hcard_r :
        Nat.card (powMonoidHom (charImgCard F K χ) : Fˣ →* Fˣ).range = charKerCard F K χ := by
      rw [IsCyclic.card_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card,
        Nat.gcd_eq_right (charImgCard_dvd χ), charKerCard_eq_div]
    rw [hcard_r, charKerCard_def]

private lemma ncard_le_div_of_real_le_div {α : Type*} {S : Set α} {N d : ℕ}
    (hd : 0 < d) (hreal : (S.ncard : ℝ) ≤ (N : ℝ) / (d : ℝ)) : S.ncard ≤ N / d := by
  have hmulR : ((S.ncard * d : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast; exact (le_div_iff₀ (Nat.cast_pos.mpr hd)).mp hreal
  exact (Nat.le_div_iff_mul_le hd).mpr (by exact_mod_cast hmulR)

private lemma two_mul_card_map_pow_two {R : Type*} [Field R]
    {H : Subgroup Rˣ} (hm1_ne : (-1 : Rˣ) ≠ 1) (hm1 : (-1 : Rˣ) ∈ H) :
    2 * Nat.card (H.map (powMonoidHom 2 : Rˣ →* Rˣ)) = Nat.card H := by
  classical
  let sqH : H →* Rˣ := (powMonoidHom 2 : Rˣ →* Rˣ).comp H.subtype
  let neg1 : sqH.ker := ⟨⟨-1, hm1⟩, by simp [sqH]⟩
  have hne : neg1 ≠ 1 := fun h ↦ hm1_ne (congrArg Subtype.val (congrArg Subtype.val h))
  have hker_or : ∀ u : sqH.ker, u = 1 ∨ u = neg1 := by
    rintro ⟨⟨x, _⟩, hsq⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      powMonoidHom_apply] at hsq
    have hsqR : (x : R) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
    rcases sq_eq_one_iff.mp hsqR with h1 | hm1'
    · exact Or.inl <| Subtype.ext <| Subtype.ext <| Units.ext h1
    · exact Or.inr <| Subtype.ext <| Subtype.ext <| Units.ext hm1'
  let e : Bool ≃ sqH.ker :=
    { toFun := fun b ↦ if b then 1 else neg1
      invFun := fun u ↦ if u = 1 then true else false
      left_inv := fun b ↦ by cases b <;> simp [hne]
      right_inv := fun u ↦ by rcases hker_or u with rfl | rfl <;> simp [hne] }
  have hcard_ker : Nat.card sqH.ker = 2 := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hsqH_rng : sqH.range = H.map (powMonoidHom 2 : Rˣ →* Rˣ) := by ext y; simp [sqH]
  have hidx := Subgroup.card_mul_index sqH.ker
  rwa [Subgroup.index_ker, hcard_ker, hsqH_rng] at hidx

end CommonHelpers

/-! ### 1. Subgroup `K₁` (`Lemma \ref{K1}`) -/

section SubgroupK1

/-- Subgroup `K₁ := {g ∈ GL₂(F) | χ(det g) = 1}` (`Lemma \ref{K1}`). -/
noncomputable def subgroupK1 (F K : Type*) [Field F] [Field K] [Algebra F K]
    (χ : Kˣ →* ℂˣ) : Subgroup (GL (Fin 2) F) :=
  ((χ.comp (Units.map (algebraMap F K : F →* K))).ker).comap Matrix.GeneralLinearGroup.det

/-- Definitional expansion of `subgroupK1`. -/
theorem subgroupK1_def (F K : Type*) [Field F] [Field K] [Algebra F K] (χ : Kˣ →* ℂˣ) :
    subgroupK1 F K χ =
      ((χ.comp (Units.map (algebraMap F K : F →* K))).ker).comap
        Matrix.GeneralLinearGroup.det := by rw [subgroupK1]

/-- Membership in `subgroupK1 F K χ` is equivalent to `χ (algebraMap F K (det g)) = 1`. -/
@[simp, grind =]
theorem mem_subgroupK1_iff {F K : Type*} [Field F] [Field K] [Algebra F K] {χ : Kˣ →* ℂˣ}
    {g : GL (Fin 2) F} :
    g ∈ subgroupK1 F K χ ↔
      χ (Units.map (algebraMap F K : F →* K) (Matrix.GeneralLinearGroup.det g)) = 1 := by
  rw [subgroupK1_def, Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.comp_apply]

section K1Card

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Algebra F K]

private lemma card_subgroupK1_mul_charImgCard (χ : Kˣ →* ℂˣ) :
    Nat.card (subgroupK1 F K χ) * charImgCard F K χ = Fintype.card (GL (Fin 2) F) := by
  have hmul := Subgroup.card_mul_index (subgroupK1 F K χ)
  have hidx : (subgroupK1 F K χ).index = charImgCard F K χ := by
    rw [subgroupK1_def, Subgroup.index_comap_of_surjective _
      Matrix.GeneralLinearGroup.det_surjective, Subgroup.index_ker, charImgCard_def]
  rwa [hidx, Nat.card_eq_fintype_card (α := GL (Fin 2) F)] at hmul

/-- `ℓ = charImgCard F K χ` divides `|GL₂(F)|`. -/
theorem charImgCard_dvd_card_GL2 (χ : Kˣ →* ℂˣ) :
    charImgCard F K χ ∣ Fintype.card (GL (Fin 2) F) :=
  ⟨Nat.card (subgroupK1 F K χ), by rw [mul_comm, card_subgroupK1_mul_charImgCard]⟩

/-- Cardinality of `K₁`: `|K₁| = |GL₂(F)| / ℓ` (`Lemma \ref{K1}`). -/
theorem card_subgroupK1 (χ : Kˣ →* ℂˣ) :
    Nat.card (subgroupK1 F K χ) = Fintype.card (GL (Fin 2) F) / charImgCard F K χ :=
  Nat.eq_div_of_mul_eq_left (charImgCard_pos χ).ne' (card_subgroupK1_mul_charImgCard χ)

end K1Card

section K1Intersecting

variable {F K V : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- Key order bound for `Lemma \ref{K1}`: when `q` is odd, `2 ∤ ℓ`, `IsCuspidalChar F K χ`, and
`χ z = 1`, we have `3 * o(z F*) ≤ q + 1`. -/
theorem three_mul_cosetOrder_le_card_add_one (hodd : Odd (Fintype.card F))
    {χ : Kˣ →* ℂˣ} (hℓ : ¬ Even (charImgCard F K χ)) (hχ : IsCuspidalChar F K χ)
    {z : Kˣ} (hz : χ z = 1) :
    3 * cosetOrder F K z ≤ Fintype.card F + 1 := by
  have : Finite K := Module.finite_of_finite F
  have : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  let n := Nat.card χ.range; let ℓ := charImgCard F K χ; let m := charKerCard F K χ
  have hℓ_pos : 0 < ℓ := charImgCard_pos χ
  have hm_pos : 0 < m := charKerCard_pos χ
  let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
  have hℓ_dvd_n : ℓ ∣ n := by
    have hle : ψ.range ≤ χ.range := fun _ ⟨x, hx⟩ ↦ ⟨_, hx⟩
    rw [show ℓ = Nat.card ψ.range from charImgCard_def F K χ]
    exact Subgroup.card_dvd_of_le hle
  have h2ℓ_dvd : 2 * ℓ ∣ Fintype.card F - 1 := by
    have h2 : 2 ∣ Fintype.card F - 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (mt even_iff_two_dvd.mpr hℓ)).mul_dvd_of_dvd_of_dvd h2 (charImgCard_dvd χ)
  have h3ℓ_le_n : 3 * ℓ ≤ n := by
    obtain ⟨k, hk⟩ := hℓ_dvd_n
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hk; exact absurd hk (Nat.card_pos (α := χ.range)).ne'
    have hk_ge3 : 3 ≤ k := by
      by_contra hlt
      have hdiv_qm1 : n ∣ Fintype.card F - 1 := by
        rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
        · rw [hk, mul_one]; exact charImgCard_dvd χ
        · rw [hk, mul_comm]; exact h2ℓ_dvd
      have hall : ∀ y ∈ unitCircleSubgroup F K, χ y = 1 := fun y hy ↦ by
        obtain ⟨w, rfl⟩ := (mem_unitCircleSubgroup_iff_exists_pow_sub_one y).mp hy
        have hpow_n : χ w ^ n = 1 := congrArg Subtype.val
          (orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard (⟨χ w, ⟨w, rfl⟩⟩ : χ.range)))
        obtain ⟨c, hc⟩ := hdiv_qm1
        rw [map_pow, hc, pow_mul, hpow_n, one_pow]
      exact (isCuspidalChar_iff_exists_ne_one χ).mp hχ |>.elim fun y ⟨hy, hne⟩ ↦ hne (hall y hy)
    rw [hk, mul_comm ℓ k]; exact Nat.mul_le_mul_right ℓ hk_ge3
  let g : χ.ker →* Kˣ := (powMonoidHom (Fintype.card F - 1) : Kˣ →* Kˣ).comp χ.ker.subtype
  have hpow_iff : ∀ u : Kˣ, u ^ (Fintype.card F - 1) = 1 ↔
      ∃ x : Fˣ, Units.map (algebraMap F K : F →* K) x = u := fun u ↦ by
    rw [← MonoidHom.mem_range, ← baseUnitsSubgroup_def, mem_baseUnitsSubgroup_iff,
      ← cosetOrder_eq_one_iff, cosetOrder_eq_orderOf_pow_card_sub_one, orderOf_eq_one_iff]
  have hg_ker : Nat.card g.ker = m := by
    have hpow_ex : ∀ u : g.ker, ∃ x : Fˣ, Units.map (algebraMap F K : F →* K) x = u.1.1 :=
      fun u ↦ (hpow_iff u.1.1).mp <| by
        have hu : g u.1 = 1 := u.2
        simpa only [g, MonoidHom.comp_apply, Subgroup.coe_subtype, powMonoidHom_apply] using hu
    let e : ψ.ker ≃ g.ker :=
      { toFun := fun x ↦ ⟨⟨Units.map (algebraMap F K : F →* K) x.1, x.2⟩, by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, powMonoidHom_apply]
          exact (hpow_iff _).mpr ⟨x.1, rfl⟩⟩
        invFun := fun u ↦ ⟨Classical.choose (hpow_ex u), by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Classical.choose_spec (hpow_ex u)]
          exact u.1.2⟩
        left_inv := fun x ↦ Subtype.ext <|
          Units.map_injective (algebraMap F K).injective (Classical.choose_spec (hpow_ex _))
        right_inv := fun u ↦ Subtype.ext <| Subtype.ext <| Classical.choose_spec (hpow_ex u) }
    rw [show m = Nat.card ψ.ker from charKerCard_def F K χ]; exact Nat.card_congr e.symm
  have hm_mul : m * Nat.card g.range = Nat.card χ.ker := by
    have hidx := Subgroup.card_mul_index g.ker; rwa [Subgroup.index_ker, hg_ker] at hidx
  have hker_mul : Nat.card χ.ker * n = Fintype.card F ^ 2 - 1 := by
    have hidx := Subgroup.card_mul_index χ.ker
    rwa [Subgroup.index_ker, Nat.card_units, natCard_quadratic_eq_sq F K] at hidx
  have hsq : Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
    zify [Fintype.card_pos, Nat.one_le_pow 2 _ Fintype.card_pos]; ring
  have hrng_eq : Nat.card g.range * n = ℓ * (Fintype.card F + 1) :=
    Nat.mul_left_cancel hm_pos <| calc
      m * (Nat.card g.range * n) = (m * Nat.card g.range) * n := by ring
      _ = Fintype.card F ^ 2 - 1 := by rw [hm_mul, hker_mul]
      _ = (ℓ * m) * (Fintype.card F + 1) := by rw [hsq, charImgCard_mul_charKerCard χ]
      _ = m * (ℓ * (Fintype.card F + 1)) := by ring
  have hord_dvd : cosetOrder F K z ∣ Nat.card g.range := by
    rw [cosetOrder_eq_orderOf_pow_card_sub_one]
    have hz_mem : z ^ (Fintype.card F - 1) ∈ g.range := ⟨⟨z, hz⟩, rfl⟩
    have hord_eq : orderOf (z ^ (Fintype.card F - 1)) =
        orderOf (⟨z ^ (Fintype.card F - 1), hz_mem⟩ : g.range) :=
      orderOf_injective g.range.subtype Subtype.val_injective ⟨z ^ (Fintype.card F - 1), hz_mem⟩
    rw [hord_eq]
    exact orderOf_dvd_natCard _
  have hmul_le : ℓ * (3 * cosetOrder F K z) ≤ ℓ * (Fintype.card F + 1) := calc
    ℓ * (3 * cosetOrder F K z) = (3 * ℓ) * cosetOrder F K z := by ring
    _ ≤ n * cosetOrder F K z := Nat.mul_le_mul_right _ h3ℓ_le_n
    _ = cosetOrder F K z * n := mul_comm _ _
    _ ≤ Nat.card g.range * n := Nat.mul_le_mul_right n (Nat.le_of_dvd Nat.card_pos hord_dvd)
    _ = ℓ * (Fintype.card F + 1) := hrng_eq
  exact Nat.le_of_mul_le_mul_left hmul_le hℓ_pos

/-- When `q` is odd, `2 ∤ ℓ`, `IsCuspidalChar F K χ`, and `1 ≤ q / p - 1`, the subgroup `K₁` is
`1`-intersecting (`Lemma \ref{K1}`). -/
theorem isIntersectingFamily_subgroupK1 [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hℓ : ¬ Even (charImgCard F K χ))
    (hχ : IsCuspidalChar F K χ) (hq_div : 1 ≤ Fintype.card F / ringChar F - 1)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1) :
    IsIntersectingFamily ρ 1 (subgroupK1 F K χ : Set (GL (Fin 2) F)) := by
  rw [isIntersectingFamily_subgroup]
  intro g hg
  rw [mem_subgroupK1_iff] at hg
  obtain ⟨_, _, r, _, _, _, hr_sq, hns⟩ := exists_gl2C4_data (F := F) (K := K) hodd
  rcases exists_isConj_gl2ClassRep hr_sq hns g with
      ⟨x, rfl⟩ | ⟨x, hconj⟩ | ⟨x, y, hxy, hconj⟩ | ⟨z, hz, hconj⟩
  · have h2 : χ (Units.map (algebraMap F K : F →* K) x) ^ 2 = 1 := by
      rwa [det_gl2C1, map_pow, map_pow] at hg
    have hx1 := eq_one_of_sq_eq_one_of_pow_odd hℓ h2 (pow_charImgCard_eq_one χ x)
    rw [eta_of_isConj_gl2C1 hchar (IsConj.refl _), propInd_of_true _ hx1, mul_one]
    have := Fintype.one_lt_card (α := F); omega
  · have h2 : χ (Units.map (algebraMap F K : F →* K) x) ^ 2 = 1 := by
      rwa [det_eq_of_isConj hconj, det_gl2C2, map_pow, map_pow] at hg
    have hx1 := eq_one_of_sq_eq_one_of_pow_odd hℓ h2 (pow_charImgCard_eq_one χ x)
    rw [eta_of_isConj_gl2C2 hψ hchar hconj, propInd_of_true _ hx1, mul_one]; exact hq_div
  · rw [det_eq_of_isConj hconj, det_gl2C3, map_mul, map_mul] at hg
    let d := orderOf (x / y)
    have hxd_eq : x ^ d = y ^ d := by
      have hr : (x / y) ^ d = 1 := pow_orderOf_eq_one (x / y); rwa [div_pow, div_eq_one] at hr
    have hχs2 : χ (Units.map (algebraMap F K : F →* K) (y ^ d)) ^ 2 = 1 := by
      have hmul : χ (Units.map (algebraMap F K : F →* K) x) ^ d *
          χ (Units.map (algebraMap F K : F →* K) y) ^ d = 1 := by rw [← mul_pow, hg, one_pow]
      rwa [← map_pow, ← map_pow, hxd_eq, ← map_pow, ← map_pow, ← sq] at hmul
    have hχs1 := eq_one_of_sq_eq_one_of_pow_odd hℓ hχs2 (pow_charImgCard_eq_one χ (y ^ d))
    rw [eta_of_isConj_gl2C3 hchar hxy hconj]
    change ((Fintype.card F - 1) / d) * propInd ℕ (χ (Units.map _ (y ^ d)) = 1) ≥ 1
    rw [propInd_of_true _ hχs1, mul_one]
    have hd_dvd : d ∣ Fintype.card F - 1 := by
      have h := orderOf_dvd_natCard (x / y); rwa [Nat.card_units, Nat.card_eq_fintype_card] at h
    exact Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) hd_dvd)
      (orderOf_pos _)
  · rw [det_eq_of_isConj hconj, det_gl2C4] at hg
    have hnorm : Units.map (algebraMap F K : F →* K) (TauCeti.Algebra.normUnits F z) =
        z ^ (Fintype.card F + 1) := Units.ext <| by
      rw [Units.coe_map, MonoidHom.coe_ofClass, TauCeti.Algebra.coe_normUnits,
        Units.val_pow_eq_pow_val, algebraMap_norm_eq_pow_succ]
    rw [hnorm] at hg
    let e := cosetOrder F K z
    obtain ⟨u, hu⟩ := (baseUnitsSubgroup_def (F := F) (K := K) ▸
      pow_cosetOrder_mem_baseUnitsSubgroup z :
        z ^ e ∈ (Units.map (algebraMap F K : F →* K)).range)
    have hu_qm1 : u ^ (Fintype.card F - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp <| by
      have h := orderOf_dvd_natCard u; rwa [Nat.card_units, Nat.card_eq_fintype_card] at h
    have hze_pow : (z ^ e) ^ (Fintype.card F + 1) = (z ^ e) ^ 2 := by
      rw [← hu, ← map_pow, ← map_pow]; congr 1
      have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [show Fintype.card F + 1 = (Fintype.card F - 1) + 2 by omega, pow_add, hu_qm1, one_mul]
    have hχze2 : χ (z ^ e) ^ 2 = 1 := by
      rw [← map_pow, ← hze_pow, ← pow_mul, mul_comm e _, pow_mul, map_pow, hg, one_pow]
    have hχze1 : χ z ^ e = 1 := by
      rw [← map_pow]
      exact eq_one_of_sq_eq_one_of_pow_odd hℓ hχze2 (hu ▸ pow_charImgCard_eq_one χ u)
    rw [eta_of_isConj_gl2C4_nat hr_sq hns hχ hchar hz hconj]
    change ((Fintype.card F + 1) / e) * propInd ℕ (χ z ^ e = 1) - 2 * propInd ℕ (χ z = 1) ≥ 1
    rw [propInd_of_true _ hχze1, mul_one]
    by_cases hz1 : χ z = 1
    · have hdiv3 : 3 ≤ (Fintype.card F + 1) / e :=
        (Nat.le_div_iff_mul_le (cosetOrder_pos z)).mpr
          (three_mul_cosetOrder_le_card_add_one hodd hℓ hχ hz1)
      rw [propInd_of_true _ hz1, mul_one]; omega
    · rw [propInd_of_false _ hz1, mul_zero, Nat.sub_zero]
      exact Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (cosetOrder_dvd_card_add_one z))
        (cosetOrder_pos z)

end K1Intersecting

end SubgroupK1

/-! ### 2. Subgroup `K₂` (`Lemma \ref{K2}`) -/

section SubgroupK2

/-- Subgroup `K₂ := {g ∈ GL₂(F) | det(g) ∈ (ker χ ∩ F*)²}` (`Lemma \ref{K2}`). -/
noncomputable def subgroupK2 (F K : Type*) [Field F] [Field K] [Algebra F K]
    (χ : Kˣ →* ℂˣ) : Subgroup (GL (Fin 2) F) :=
  (((χ.comp (Units.map (algebraMap F K : F →* K))).ker).map
    (powMonoidHom 2 : Fˣ →* Fˣ)).comap Matrix.GeneralLinearGroup.det

/-- Definitional expansion of `subgroupK2`. -/
theorem subgroupK2_def (F K : Type*) [Field F] [Field K] [Algebra F K] (χ : Kˣ →* ℂˣ) :
    subgroupK2 F K χ =
      (((χ.comp (Units.map (algebraMap F K : F →* K))).ker).map
        (powMonoidHom 2 : Fˣ →* Fˣ)).comap Matrix.GeneralLinearGroup.det := by rw [subgroupK2]

/-- Membership in `subgroupK2 F K χ` is equivalent to `∃ x : Fˣ, χ x = 1 ∧ det g = x ^ 2`. -/
@[simp, grind =]
theorem mem_subgroupK2_iff {F K : Type*} [Field F] [Field K] [Algebra F K] {χ : Kˣ →* ℂˣ}
    {g : GL (Fin 2) F} :
    g ∈ subgroupK2 F K χ ↔
      ∃ x : Fˣ, χ (Units.map (algebraMap F K : F →* K) x) = 1 ∧
        Matrix.GeneralLinearGroup.det g = x ^ 2 := by
  rw [subgroupK2_def, Subgroup.mem_comap, Subgroup.mem_map]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩⟩

section K2Card

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Algebra F K]

private lemma card_subgroupK2_mul_two_mul_charImgCard (hodd : Odd (Fintype.card F))
    {χ : Kˣ →* ℂˣ} (hneg1 : χ (-1) = 1) :
    Nat.card (subgroupK2 F K χ) * (2 * charImgCard F K χ) = Fintype.card (GL (Fin 2) F) := by
  let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
  let S := ψ.ker.map (powMonoidHom 2 : Fˣ →* Fˣ)
  have hm1_H : (-1 : Fˣ) ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, units_map_neg_one, hneg1]
  have hS_mul : 2 * Nat.card S = charKerCard F K χ := by
    rw [charKerCard_def]; exact two_mul_card_map_pow_two (neg_one_ne_one_units_of_odd hodd) hm1_H
  have hS_idx : S.index * Nat.card S = (2 * charImgCard F K χ) * Nat.card S := by
    have hidx := Subgroup.card_mul_index S
    rw [mul_comm, Nat.card_units, Nat.card_eq_fintype_card (α := F)] at hidx
    rw [hidx, ← charImgCard_mul_charKerCard χ, ← hS_mul]; ring
  have hidx : (subgroupK2 F K χ).index = 2 * charImgCard F K χ := by
    rw [subgroupK2_def, Subgroup.index_comap_of_surjective _
      Matrix.GeneralLinearGroup.det_surjective]
    exact Nat.mul_right_cancel Nat.card_pos hS_idx
  have hmul := Subgroup.card_mul_index (subgroupK2 F K χ)
  rwa [hidx, Nat.card_eq_fintype_card (α := GL (Fin 2) F)] at hmul

/-- When `q` is odd and `χ(-1) = 1`, `2 * ℓ` divides `|GL₂(F)|`. -/
theorem two_mul_charImgCard_dvd_card_GL2 (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hneg1 : χ (-1) = 1) :
    2 * charImgCard F K χ ∣ Fintype.card (GL (Fin 2) F) :=
  ⟨Nat.card (subgroupK2 F K χ),
    by rw [mul_comm, card_subgroupK2_mul_two_mul_charImgCard hodd hneg1]⟩

/-- Cardinality of `K₂`: when `q` is odd and `χ(-1) = 1`, `|K₂| = |GL₂(F)| / (2ℓ)`
(`Lemma \ref{K2}`). -/
theorem card_subgroupK2 (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hneg1 : χ (-1) = 1) :
    Nat.card (subgroupK2 F K χ) = Fintype.card (GL (Fin 2) F) / (2 * charImgCard F K χ) :=
  Nat.eq_div_of_mul_eq_left (mul_pos two_pos (charImgCard_pos χ)).ne'
    (card_subgroupK2_mul_two_mul_charImgCard hodd hneg1)

end K2Card

section K2Intersecting

variable {F K V : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- Key order bound for `Lemma \ref{K2}`: when `q` is odd, `χ(-1) = 1`, `IsCuspidalChar F K χ`,
`z ∈ 𝕂¹`, and `χ z = 1`, we have `4 * o(z F*) ≤ q + 1`. -/
theorem four_mul_cosetOrder_le_card_add_one (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hneg1 : χ (-1) = 1) (hχ : IsCuspidalChar F K χ) {z : Kˣ}
    (hz_circ : z ∈ unitCircleSubgroup F K) (hz : χ z = 1) :
    4 * cosetOrder F K z ≤ Fintype.card F + 1 := by
  have : Finite K := Module.finite_of_finite F
  let φ : unitCircleSubgroup F K →* ℂˣ := χ.comp (unitCircleSubgroup F K).subtype
  have : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
  let n := Nat.card φ.range
  have hn_ge2 : 2 ≤ n := by
    have hpos : 0 < n := Nat.card_pos
    have hne1 : n ≠ 1 := (isCuspidalChar_def F K χ).mp hχ
    omega
  have hker_mul : Nat.card φ.ker * n = Fintype.card F + 1 := by
    have hidx := Subgroup.card_mul_index φ.ker
    rwa [Subgroup.index_ker, natCard_unitCircleSubgroup] at hidx
  let H : Subgroup Kˣ := unitCircleSubgroup F K ⊓ χ.ker
  have hm1_K_ne : (-1 : Kˣ) ≠ 1 := fun h ↦ neg_one_ne_one_units_of_odd hodd
    (Units.ext <| (algebraMap F K).injective <| by simpa using congrArg Units.val h)
  have hm1_H : (-1 : Kˣ) ∈ H :=
    ⟨(mem_unitCircleSubgroup_and_mem_range_iff.mpr (Or.inr rfl)).1, hneg1⟩
  let S := H.map (powMonoidHom 2 : Kˣ →* Kˣ)
  have he_H : φ.ker ≃ H :=
    { toFun := fun ⟨⟨w, hw⟩, hφw⟩ ↦ ⟨w, hw, hφw⟩
      invFun := fun ⟨w, hw, hχw⟩ ↦ ⟨⟨w, hw⟩, hχw⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hS_mul : 2 * Nat.card S = Nat.card φ.ker := by
    rw [Nat.card_congr he_H]; exact two_mul_card_map_pow_two hm1_K_ne hm1_H
  have hz_pow_eq : (z⁻¹) ^ 2 = z ^ (Fintype.card F - 1) := by
    have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
    apply eq_comm.mp
    rw [inv_pow, eq_inv_iff_mul_eq_one, ← pow_add,
      show (Fintype.card F - 1) + 2 = Fintype.card F + 1 by omega,
      mem_unitCircleSubgroup_iff.mp hz_circ]
  have hz_mem : z ^ (Fintype.card F - 1) ∈ S := ⟨z⁻¹, H.inv_mem ⟨hz_circ, hz⟩, hz_pow_eq⟩
  have hord_dvd : cosetOrder F K z ∣ Nat.card S := by
    have hord_eq : orderOf (z ^ (Fintype.card F - 1)) =
        orderOf (⟨z ^ (Fintype.card F - 1), hz_mem⟩ : S) :=
      orderOf_injective S.subtype Subtype.val_injective ⟨z ^ (Fintype.card F - 1), hz_mem⟩
    rw [cosetOrder_eq_orderOf_pow_card_sub_one, hord_eq]
    exact orderOf_dvd_natCard _
  calc 4 * cosetOrder F K z ≤ (2 * n) * cosetOrder F K z := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * n * Nat.card S := Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos hord_dvd)
    _ = (2 * Nat.card S) * n := by ring
    _ = Fintype.card F + 1 := by rw [hS_mul, hker_mul]

/-- When `q` is odd, `χ(-1) = 1`, `IsCuspidalChar F K χ`, and `2 ≤ q / p - 1`, the subgroup `K₂`
is `2`-intersecting (`Lemma \ref{K2}`). -/
theorem isIntersectingFamily_subgroupK2 [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ} (hneg1 : χ (-1) = 1)
    (hχ : IsCuspidalChar F K χ) (hq_div : 2 ≤ Fintype.card F / ringChar F - 1)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1) :
    IsIntersectingFamily ρ 2 (subgroupK2 F K χ : Set (GL (Fin 2) F)) := by
  have hfinrank : Module.finrank ℂ V = Fintype.card F - 1 := by
    apply Nat.cast_injective (R := ℂ)
    rw [← Representation.char_one ρ, show (1 : GL (Fin 2) F) = gl2C1 1 by rw [gl2C1_def, map_one],
      hchar, gl2CuspidalVirtualCharacter_gl2C1, map_one, map_one, Units.val_one, mul_one,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [isIntersectingFamily_subgroup]
  intro g hg
  obtain ⟨u, huχ, hug⟩ := mem_subgroupK2_iff.mp hg
  have heta_u : eta ρ (gl2C1 u) = Module.finrank ℂ V := by
    rw [eta_of_isConj_gl2C1 hchar (IsConj.refl _), propInd_of_true _ huχ, mul_one, hfinrank]
  have hact_u : ∀ v : V, ρ (gl2C1 u) v = v := apply_eq_self_of_eta_eq_finrank heta_u
  let g' := (gl2C1 u)⁻¹ * g
  have hfixed_eq : fixedSubspace ρ g = fixedSubspace ρ g' := by
    ext v; rw [mem_fixedSubspace_iff, mem_fixedSubspace_iff]
    have hg' : ρ g v = ρ (gl2C1 u) (ρ g' v) := by
      rw [← mul_apply_eq_comp, ← map_mul]; simp [g']
    rw [hg', hact_u]
  have hdet_g' : Matrix.GeneralLinearGroup.det g' = 1 := by
    dsimp only [g']; rw [map_mul, map_inv, det_gl2C1, hug, inv_mul_cancel]
  rw [eta_def, hfixed_eq, ← eta_def]
  obtain ⟨_, _, r, _, _, _, hr_sq, hns⟩ := exists_gl2C4_data (F := F) (K := K) hodd
  rcases exists_isConj_gl2ClassRep hr_sq hns g' with
      ⟨x, hgx⟩ | ⟨x, hconj⟩ | ⟨x, y, hxy, hconj⟩ | ⟨z, hz, hconj⟩
  · have hx2 : (x : F) ^ 2 = 1 := by
      simpa using congrArg Units.val (by rw [← det_gl2C1 x, ← hgx, hdet_g'] : x ^ 2 = 1)
    rw [hgx, eta_of_isConj_gl2C1 hchar (IsConj.refl _),
      propInd_of_true _ (apply_eq_one_of_sq_eq_one_units hneg1 hx2), mul_one]
    have hdiv_le : Fintype.card F / ringChar F ≤ Fintype.card F := Nat.div_le_self _ _; omega
  · have hx2 : (x : F) ^ 2 = 1 := by
      simpa using congrArg Units.val
        (by rw [← det_gl2C2 x, ← det_eq_of_isConj hconj, hdet_g'] : x ^ 2 = 1)
    rw [eta_of_isConj_gl2C2 hψ hchar hconj,
      propInd_of_true _ (apply_eq_one_of_sq_eq_one_units hneg1 hx2), mul_one]; exact hq_div
  · have hinv_x : y = x⁻¹ := eq_inv_of_mul_eq_one_right
      (by rw [← det_gl2C3 x y, ← det_eq_of_isConj hconj, hdet_g'])
    let d := orderOf (x / y)
    have hyd2 : (y ^ d : F) ^ 2 = 1 := by
      have hr : (x / y) ^ d = 1 := pow_orderOf_eq_one _
      rw [show x / y = (y ^ 2)⁻¹ by rw [hinv_x, div_inv_eq_mul, inv_pow, inv_inv, sq],
        inv_pow, inv_eq_one, ← pow_mul, mul_comm 2 d, pow_mul] at hr
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hr, Units.val_one]
    have h2_qm1 : 2 ∣ Fintype.card F - 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
    have hd_dvd_half : d ∣ (Fintype.card F - 1) / 2 := by
      dsimp only [d]
      rw [show x / y = x ^ 2 by rw [hinv_x, div_inv_eq_mul, sq],
        orderOf_dvd_iff_pow_eq_one, ← pow_mul, Nat.mul_div_cancel' h2_qm1]
      exact orderOf_dvd_iff_pow_eq_one.mp <| by
        have h := orderOf_dvd_natCard x; rwa [Nat.card_units, Nat.card_eq_fintype_card] at h
    have h2d_le : 2 * d ≤ Fintype.card F - 1 := by
      have hdiv_le : Fintype.card F / ringChar F ≤ Fintype.card F := Nat.div_le_self _ _
      calc 2 * d ≤ 2 * ((Fintype.card F - 1) / 2) :=
            Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd_dvd_half)
        _ = Fintype.card F - 1 := Nat.mul_div_cancel' h2_qm1
    rw [eta_of_isConj_gl2C3 hchar hxy hconj]
    change ((Fintype.card F - 1) / d) * propInd ℕ (χ (Units.map _ (y ^ d)) = 1) ≥ 2
    rw [propInd_of_true _ (apply_eq_one_of_sq_eq_one_units hneg1 hyd2), mul_one]
    exact (Nat.le_div_iff_mul_le (orderOf_pos _)).mpr h2d_le
  · have hz_circ : z ∈ unitCircleSubgroup F K := by
      rw [mem_unitCircleSubgroup_iff, pow_card_add_one_eq_one_iff_normUnits_eq_one,
        ← det_gl2C4 r hr_sq hns z, ← det_eq_of_isConj hconj, hdet_g']
    let e := cosetOrder F K z
    have hze_pm : z ^ e = 1 ∨ z ^ e = -1 := mem_unitCircleSubgroup_and_mem_range_iff.mp
      ⟨pow_mem hz_circ e, mem_baseUnitsSubgroup_iff.mp (pow_cosetOrder_mem_baseUnitsSubgroup z)⟩
    have hχze : χ z ^ e = 1 := by
      rw [← map_pow]; rcases hze_pm with h1 | hm1 <;> [rw [h1, map_one]; rw [hm1, hneg1]]
    rw [eta_of_isConj_gl2C4_nat hr_sq hns hχ hchar hz hconj]
    change ((Fintype.card F + 1) / e) * propInd ℕ (χ z ^ e = 1) - 2 * propInd ℕ (χ z = 1) ≥ 2
    rw [propInd_of_true _ hχze, mul_one]
    by_cases hz1 : χ z = 1
    · have hdiv4 : 4 ≤ (Fintype.card F + 1) / e :=
        (Nat.le_div_iff_mul_le (cosetOrder_pos z)).mpr
          (four_mul_cosetOrder_le_card_add_one hodd hneg1 hχ hz_circ hz1)
      rw [propInd_of_true _ hz1, mul_one]; omega
    · rw [propInd_of_false _ hz1, mul_zero, Nat.sub_zero]
      have h2_q1 : 2 ∣ Fintype.card F + 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
      have hhalf_sq : ((z ^ ((Fintype.card F + 1) / 2)) : K) ^ 2 = 1 := by
        simpa using congrArg Units.val (by
          rw [← pow_mul, Nat.div_mul_cancel h2_q1, mem_unitCircleSubgroup_iff.mp hz_circ] :
          (z ^ ((Fintype.card F + 1) / 2)) ^ 2 = 1)
      have hhalf_base : z ^ ((Fintype.card F + 1) / 2) ∈ baseUnitsSubgroup F K := by
        rcases sq_eq_one_iff.mp hhalf_sq with h1 | hm1
        · rw [show z ^ ((Fintype.card F + 1) / 2) = 1 from Units.ext h1]; exact one_mem _
        · rw [show z ^ ((Fintype.card F + 1) / 2) = -1 from Units.ext hm1,
            ← units_map_neg_one (F := F) (K := K), baseUnitsSubgroup_def]
          exact ⟨-1, rfl⟩
      have he_dvd_half : e ∣ (Fintype.card F + 1) / 2 :=
        (pow_mem_baseUnitsSubgroup_iff_cosetOrder_dvd z _).mp hhalf_base
      exact (Nat.le_div_iff_mul_le (cosetOrder_pos z)).mpr <| calc
        2 * e ≤ 2 * ((Fintype.card F + 1) / 2) :=
          Nat.mul_le_mul_left 2 (Nat.le_of_dvd (Nat.div_pos (by omega) two_pos) he_dvd_half)
        _ = Fintype.card F + 1 := Nat.mul_div_cancel' h2_q1

/-- Every `2`-intersecting family is `1`-intersecting. -/
theorem isIntersectingFamily_one_of_two {G : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {S : Set G} (hS : IsIntersectingFamily ρ 2 S) :
    IsIntersectingFamily ρ 1 S := by
  rw [isIntersectingFamily_iff] at hS ⊢
  exact fun g₁ hg₁ g₂ hg₂ ↦ le_trans (by decide : 1 ≤ 2) (hS g₁ hg₁ g₂ hg₂)

end K2Intersecting

end SubgroupK2

/-! ### 3. Subgroup `B_t` (`Lemma \ref{Borel}`) -/

section SubgroupBorel

private def borelRatioHom (F : Type*) [Field F] : ↥(TauCeti.GL2Borel F) →* Fˣ where
  toFun g := (TauCeti.GL2Borel.diag g).1 / (TauCeti.GL2Borel.diag g).2
  map_one' := by simp
  map_mul' a b := by simp [mul_div_mul_comm]

/-- Subgroup `B_t := {!![a, b; 0, d] ∈ GL₂(F) | a / d ∈ (F*)^k ∧ χ(d) = 1}` (`Lemma \ref{Borel}`).
-/
noncomputable def subgroupBorelInter (F K : Type*) [Field F] [Field K] [Algebra F K]
    (χ : Kˣ →* ℂˣ) (k : ℕ) : Subgroup (GL (Fin 2) F) :=
  Subgroup.map (TauCeti.GL2Borel F).subtype
    ((((powMonoidHom k : Fˣ →* Fˣ).range).comap (borelRatioHom F)) ⊓
      (((χ.comp (Units.map (algebraMap F K : F →* K))).ker).comap
        ((MonoidHom.snd Fˣ Fˣ).comp TauCeti.GL2Borel.diag)))

/-- Membership characterization of `subgroupBorelInter F K χ k`. -/
@[simp, grind =]
theorem mem_subgroupBorelInter_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    {χ : Kˣ →* ℂˣ} {k : ℕ} {g : GL (Fin 2) F} :
    g ∈ subgroupBorelInter F K χ k ↔
      ∃ hg : g ∈ TauCeti.GL2Borel F,
        (TauCeti.GL2Borel.diag ⟨g, hg⟩).1 / (TauCeti.GL2Borel.diag ⟨g, hg⟩).2 ∈
          (powMonoidHom k : Fˣ →* Fˣ).range ∧
        χ (Units.map (algebraMap F K : F →* K) (TauCeti.GL2Borel.diag ⟨g, hg⟩).2) = 1 := by
  rw [subgroupBorelInter, Subgroup.mem_map]
  simp only [Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.comp_apply,
    MonoidHom.coe_snd, Subgroup.coe_subtype, borelRatioHom, MonoidHom.coe_mk, OneHom.coe_mk]
  exact ⟨fun ⟨⟨x, hx⟩, h, hEq⟩ ↦ by cases hEq; exact ⟨hx, h⟩, fun ⟨hg, h⟩ ↦ ⟨⟨g, hg⟩, h, rfl⟩⟩

/-- Definitional expansion of `subgroupBorelInter` as a set. -/
theorem subgroupBorelInter_def (F K : Type*) [Field F] [Field K] [Algebra F K]
    (χ : Kˣ →* ℂˣ) (k : ℕ) :
    (subgroupBorelInter F K χ k : Set (GL (Fin 2) F)) =
      {g : GL (Fin 2) F | ∃ hg : g ∈ TauCeti.GL2Borel F,
        (TauCeti.GL2Borel.diag ⟨g, hg⟩).1 / (TauCeti.GL2Borel.diag ⟨g, hg⟩).2 ∈
          (powMonoidHom k : Fˣ →* Fˣ).range ∧
        χ (Units.map (algebraMap F K : F →* K) (TauCeti.GL2Borel.diag ⟨g, hg⟩).2) = 1} :=
  Set.ext fun _ ↦ mem_subgroupBorelInter_iff

/-- Explicit normal-form membership characterization of `subgroupBorelInter F K χ k`. -/
theorem mem_subgroupBorelInter_iff_exists_mk {F K : Type*} [Field F] [Field K] [Algebra F K]
    {χ : Kˣ →* ℂˣ} {k : ℕ} {g : GL (Fin 2) F} :
    g ∈ subgroupBorelInter F K χ k ↔
      ∃ (a d : Fˣ) (b : F), g = TauCeti.GL2Borel.mk a d b ∧
        a / d ∈ (powMonoidHom k : Fˣ →* Fˣ).range ∧
        χ (Units.map (algebraMap F K : F →* K) d) = 1 := by
  rw [mem_subgroupBorelInter_iff]
  constructor
  · rintro ⟨hg, hpow, hχd⟩
    let p := TauCeti.GL2Borel.equivProd ⟨g, hg⟩
    have hp1 : p.1 = TauCeti.GL2Borel.diag ⟨g, hg⟩ :=
      congrArg Prod.fst (TauCeti.GL2Borel.equivProd_apply ⟨g, hg⟩)
    have hsymm := congrArg Subtype.val
      ((TauCeti.GL2Borel.equivProd_symm_apply p).symm.trans
        ((TauCeti.GL2Borel.equivProd (R := F)).symm_apply_apply ⟨g, hg⟩))
    exact ⟨p.1.1, p.1.2, p.2, hsymm.symm, hp1 ▸ hpow, hp1 ▸ hχd⟩
  · rintro ⟨a, d, b, rfl, hpow, hχd⟩
    refine ⟨TauCeti.GL2Borel.mk_mem a d b, ?_⟩
    rw [TauCeti.GL2Borel.diag_mk]; exact ⟨hpow, hχd⟩

section BorelCard

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma card_subgroupBorelInter_mul (χ : Kˣ →* ℂˣ)
    {k : ℕ} (hk_dvd : k ∣ Fintype.card F - 1) :
    Nat.card (subgroupBorelInter F K χ k) * (k * charImgCard F K χ * (Fintype.card F + 1)) =
      Nat.card (GL (Fin 2) F) := by
  let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
  let R := (powMonoidHom k : Fˣ →* Fˣ).range
  let e : subgroupBorelInter F K χ k ≃ (R × ψ.ker) × F :=
    { toFun := fun g ↦
        have hg := (mem_subgroupBorelInter_iff.mp g.2).1
        have hspec := (mem_subgroupBorelInter_iff.mp g.2).2
        let p := TauCeti.GL2Borel.equivProd ⟨(g : GL (Fin 2) F), hg⟩
        have hp1 := congrArg Prod.fst (TauCeti.GL2Borel.equivProd_apply ⟨(g : GL (Fin 2) F), hg⟩)
        ((⟨p.1.1 / p.1.2, hp1 ▸ hspec.1⟩, ⟨p.1.2, hp1 ▸ hspec.2⟩), p.2)
      invFun := fun q ↦
        ⟨TauCeti.GL2Borel.mk (q.1.1.1 * q.1.2.1) q.1.2.1 q.2,
          mem_subgroupBorelInter_iff.mpr ⟨TauCeti.GL2Borel.mk_mem _ _ _, by
            rw [TauCeti.GL2Borel.diag_mk, mul_div_cancel_right]; exact ⟨q.1.1.2, q.1.2.2⟩⟩⟩
      left_inv := fun g ↦ Subtype.ext <| by
        have hg := (mem_subgroupBorelInter_iff.mp g.2).1
        let p := TauCeti.GL2Borel.equivProd ⟨(g : GL (Fin 2) F), hg⟩
        dsimp only; rw [div_mul_cancel]
        exact congrArg Subtype.val
          ((TauCeti.GL2Borel.equivProd_symm_apply p).symm.trans
            ((TauCeti.GL2Borel.equivProd (R := F)).symm_apply_apply ⟨(g : GL (Fin 2) F), hg⟩))
      right_inv := fun q ↦ by
        dsimp only
        have hmk : TauCeti.GL2Borel.equivProd
            ⟨TauCeti.GL2Borel.mk (q.1.1.1 * q.1.2.1) q.1.2.1 q.2,
              TauCeti.GL2Borel.mk_mem _ _ _⟩ = ((q.1.1.1 * q.1.2.1, q.1.2.1), q.2) := by
          rw [TauCeti.GL2Borel.equivProd_apply, TauCeti.GL2Borel.diag_mk, TauCeti.GL2Borel.coe_mk]
          rfl
        simp only [hmk, mul_div_cancel_right] }
  have hR_card : Nat.card R = (Fintype.card F - 1) / k := by
    rw [IsCyclic.card_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card,
      Nat.gcd_eq_right hk_dvd]
  have hcard_sub : Nat.card (subgroupBorelInter F K χ k) =
      ((Fintype.card F - 1) / k) * charKerCard F K χ * Fintype.card F := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, hR_card,
      (charKerCard_def F K χ).symm, Nat.card_eq_fintype_card (α := F)]
  rw [hcard_sub, TauCeti.natCard_GL_fin_two, Nat.card_eq_fintype_card (α := F)]
  calc (((Fintype.card F - 1) / k) * charKerCard F K χ * Fintype.card F) *
          (k * charImgCard F K χ * (Fintype.card F + 1))
      = (((Fintype.card F - 1) / k) * k) * (charImgCard F K χ * charKerCard F K χ) *
          (Fintype.card F * (Fintype.card F + 1)) := by ring
    _ = (Fintype.card F - 1) ^ 2 * (Fintype.card F * (Fintype.card F + 1)) := by
        rw [Nat.div_mul_cancel hk_dvd, charImgCard_mul_charKerCard χ, sq]

/-- When `k ∣ q - 1`, `k * ℓ * (q + 1)` divides `|GL₂(F)|`. -/
theorem k_mul_charImgCard_mul_card_add_one_dvd_card_GL2 [DecidableEq F] (χ : Kˣ →* ℂˣ)
    {k : ℕ} (hk_dvd : k ∣ Fintype.card F - 1) :
    k * charImgCard F K χ * (Fintype.card F + 1) ∣ Fintype.card (GL (Fin 2) F) :=
  ⟨Nat.card (subgroupBorelInter F K χ k), by
    rw [mul_comm, card_subgroupBorelInter_mul χ hk_dvd, Nat.card_eq_fintype_card]⟩

/-- Cardinality of `B_t`: `|B_t| = |GL₂(F)| / (kℓ(q + 1))` (`Lemma \ref{Borel}`). -/
theorem card_subgroupBorelInter [DecidableEq F] (χ : Kˣ →* ℂˣ) {k : ℕ}
    (hk_dvd : k ∣ Fintype.card F - 1) :
    Nat.card (subgroupBorelInter F K χ k) =
      Fintype.card (GL (Fin 2) F) / (k * charImgCard F K χ * (Fintype.card F + 1)) := by
  have hk_ne : k ≠ 0 := fun h0 ↦
    (Nat.sub_pos_of_lt Fintype.one_lt_card).ne' (zero_dvd_iff.mp (h0 ▸ hk_dvd))
  have hden_pos : 0 < k * charImgCard F K χ * (Fintype.card F + 1) :=
    mul_pos (mul_pos (Nat.pos_of_ne_zero hk_ne) (charImgCard_pos χ)) (Nat.succ_pos _)
  have hmul := card_subgroupBorelInter_mul χ hk_dvd
  rw [Nat.card_eq_fintype_card (α := GL (Fin 2) F)] at hmul
  exact Nat.eq_div_of_mul_eq_left hden_pos.ne' hmul

end BorelCard

section BorelIntersecting

variable {F K V : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- When `t ≤ k`, `k ∣ q - 1`, and `t ≤ q / p - 1`, the Borel subgroup `B_t` is `t`-intersecting
(`Lemma \ref{Borel}`). -/
theorem isIntersectingFamily_subgroupBorelInter [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {χ : Kˣ →* ℂˣ} {t k : ℕ} (htk : t ≤ k)
    (hk_dvd : k ∣ Fintype.card F - 1) (ht_le : t ≤ Fintype.card F / ringChar F - 1)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1) :
    IsIntersectingFamily ρ t (subgroupBorelInter F K χ k : Set (GL (Fin 2) F)) := by
  rw [isIntersectingFamily_subgroup]
  intro g hg
  obtain ⟨x, y, b, rfl, hpow, hχy⟩ := mem_subgroupBorelInter_iff_exists_mk.mp hg
  by_cases hxy : x = y
  · subst hxy
    have hjb : TauCeti.GL2Borel.mk x x b = TauCeti.jordanGL x b :=
      Units.ext (by rw [TauCeti.GL2Borel.coe_mk, TauCeti.coe_jordanGL])
    by_cases hb : b = 0
    · subst hb
      rw [hjb, TauCeti.jordanGL_zero, ← gl2C1_def,
        eta_of_isConj_gl2C1 hchar (IsConj.refl _), propInd_of_true _ hχy, mul_one]
      have hdiv_le : Fintype.card F / ringChar F ≤ Fintype.card F := Nat.div_le_self _ _; omega
    · have hconj : IsConj (TauCeti.jordanGL x b) (gl2C2 x) :=
        gl2C2_def x ▸ TauCeti.isConj_jordanGL x (Units.mk0 b hb)
      rw [hjb, eta_of_isConj_gl2C2 hψ hchar hconj, propInd_of_true _ hχy, mul_one]; exact ht_le
  · have htr : (TauCeti.GL2Borel.mk x y b : Matrix (Fin 2) (Fin 2) F).trace = (x : F) + y := by
      rw [TauCeti.GL2Borel.coe_mk, Matrix.trace_fin_two_of]
    have hdet : (TauCeti.GL2Borel.mk x y b : Matrix (Fin 2) (Fin 2) F).det = (x : F) * y := by
      rw [TauCeti.GL2Borel.coe_mk, Matrix.det_fin_two_of, mul_zero, sub_zero]
    have hconj : IsConj (TauCeti.GL2Borel.mk x y b) (gl2C3 x y) :=
      gl2C3_def x y ▸ TauCeti.isConj_diagGL_of_trace_of_det hxy htr hdet
    rw [eta_of_isConj_gl2C3 hchar hxy hconj]
    have hχypow : χ (Units.map (algebraMap F K : F →* K) (y ^ orderOf (x / y))) = 1 := by
      rw [map_pow, map_pow, hχy, one_pow]
    rw [propInd_of_true _ hχypow, mul_one]
    obtain ⟨w, hw⟩ := hpow
    have hw_pow : w ^ (Fintype.card F - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp <| by
      have h := orderOf_dvd_natCard w; rwa [Nat.card_units, Nat.card_eq_fintype_card] at h
    have hxy_pow : (x / y) ^ ((Fintype.card F - 1) / k) = 1 := by
      rw [← hw, powMonoidHom_apply, ← pow_mul, Nat.mul_div_cancel' hk_dvd, hw_pow]
    obtain ⟨c, hc⟩ := orderOf_dvd_iff_pow_eq_one.mpr hxy_pow
    have hdk_dvd : orderOf (x / y) * k ∣ Fintype.card F - 1 :=
      ⟨c, by rw [← Nat.mul_div_cancel' hk_dvd, hc]; ring⟩
    refine le_trans htk ?_
    rw [Nat.le_div_iff_mul_le (orderOf_pos _), mul_comm]
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) hdk_dvd

end BorelIntersecting

end SubgroupBorel

/-! ### 4. Case 1 Upper Bound (`Section \ref{case1}`: `2 ∤ ℓ`, `t = 1`) -/

section Case1UpperBound

/-- Weight function for Case 1 (`Section \ref{case1}`): `m⁻¹` on scalar matrices `c₁(x)` with
`χ(x) ≠ 1`, and `0` elsewhere. -/
noncomputable def case1Weight (F K : Type*) [Field F] [Field K] [Algebra F K]
    (χ : Kˣ →* ℂˣ) : GL (Fin 2) F → ℝ :=
  fun g ↦ (charKerCard F K χ : ℝ)⁻¹ *
    propInd ℝ (∃ x : Fˣ, g = gl2C1 x ∧ χ (Units.map (algebraMap F K : F →* K) x) ≠ 1)

/-- Definitional expansion of `case1Weight`. -/
theorem case1Weight_def (F K : Type*) [Field F] [Field K] [Algebra F K] (χ : Kˣ →* ℂˣ) :
    case1Weight F K χ = fun g ↦ (charKerCard F K χ : ℝ)⁻¹ *
      propInd ℝ (∃ x : Fˣ, g = gl2C1 x ∧ χ (Units.map (algebraMap F K : F →* K) x) ≠ 1) := by
  funext g; rw [case1Weight]

/-- Evaluation of `case1Weight` at a group element `g`. -/
@[simp, grind =]
theorem case1Weight_apply (F K : Type*) [Field F] [Field K] [Algebra F K] (χ : Kˣ →* ℂˣ)
    (g : GL (Fin 2) F) :
    case1Weight F K χ g = (charKerCard F K χ : ℝ)⁻¹ *
      propInd ℝ (∃ x : Fˣ, g = gl2C1 x ∧ χ (Units.map (algebraMap F K : F →* K) x) ≠ 1) := by
  rw [case1Weight_def]

/-- `case1Weight` is conjugation-invariant. -/
theorem case1Weight_conj (F K : Type*) [Field F] [Field K] [Algebra F K] (χ : Kˣ →* ℂˣ)
    (g h : GL (Fin 2) F) :
    case1Weight F K χ (h * g * h⁻¹) = case1Weight F K χ g := by
  rw [case1Weight_apply, case1Weight_apply]; congr 1
  refine propInd_iff ⟨fun ⟨x, hgx, hχx⟩ ↦ ⟨x, ?_, hχx⟩, fun ⟨x, hgx, hχx⟩ ↦ ⟨x, ?_, hχx⟩⟩
  · rw [show g = h⁻¹ * (h * g * h⁻¹) * h by group, hgx, gl2C1_def,
      ← Matrix.GeneralLinearGroup.scalar_commute x h⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  · rw [hgx, gl2C1_def, ← Matrix.GeneralLinearGroup.scalar_commute x h, mul_assoc,
      mul_inv_cancel, mul_one]

/-- `case1Weight` is a symmetric group weight. -/
theorem isSymmGroupWeight_case1Weight (F K : Type*) [Field F] [Field K] [Algebra F K]
    (χ : Kˣ →* ℂˣ) :
    IsSymmGroupWeight (case1Weight F K χ) := by
  rw [isSymmGroupWeight_iff]
  intro g
  rw [case1Weight_apply, case1Weight_apply]; congr 1
  exact propInd_iff
    ⟨fun ⟨x, hgx, hχx⟩ ↦ ⟨x⁻¹, by rw [← gl2C1_inv, ← hgx, inv_inv],
      by rwa [map_inv, map_inv, ne_eq, inv_eq_one]⟩,
    fun ⟨x, hgx, hχx⟩ ↦ ⟨x⁻¹, by rw [hgx, gl2C1_inv],
      by rwa [map_inv, map_inv, ne_eq, inv_eq_one]⟩⟩

/-- `case1Weight` vanishes at `1`. -/
@[grind =]
theorem case1Weight_one (F K : Type*) [Field F] [Field K] [Algebra F K] (χ : Kˣ →* ℂˣ) :
    case1Weight F K χ 1 = 0 := by
  rw [case1Weight_apply]
  have hnot : ¬ ∃ x : Fˣ, (1 : GL (Fin 2) F) = gl2C1 x ∧
      χ (Units.map (algebraMap F K : F →* K) x) ≠ 1 := by
    rintro ⟨x, hx, hχx⟩
    have hx1 : (1 : Fˣ) = x := scalar_injective (by rw [map_one, hx, gl2C1_def])
    exact hχx (by rw [← hx1, map_one, map_one])
  rw [propInd_of_false _ hnot, mul_zero]

section Case1Spectrum

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- Every element in the support of `case1Weight` has `eta ρ g < 1`. -/
theorem eta_lt_one_of_case1Weight_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {χ : Kˣ →* ℂˣ} {ψ : AddChar F ℂ}
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {g : GL (Fin 2) F} (hg : case1Weight F K χ g ≠ 0) :
    eta ρ g < 1 := by
  rw [case1Weight_apply] at hg
  have hex : ∃ x : Fˣ, g = gl2C1 x ∧ χ (Units.map (algebraMap F K : F →* K) x) ≠ 1 := by
    by_contra hnot; exact hg (by rw [propInd_of_false _ hnot, mul_zero])
  obtain ⟨x, rfl, hχx⟩ := hex
  rw [eta_of_isConj_gl2C1 hchar (IsConj.refl _), propInd_of_false _ hχx, mul_zero]; exact one_pos

private lemma sum_filter_subgroup_units {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (α : G →* ℂˣ) :
    ∑ x ∈ Finset.univ.filter (· ∈ H), (α x : ℂ) =
      (Nat.card H : ℂ) * propInd ℂ (∀ x ∈ H, α x = 1) := by
  by_cases hall : ∀ x ∈ H, α x = 1
  · rw [propInd_of_true _ hall, mul_one]
    have hconst : ∑ x ∈ Finset.univ.filter (· ∈ H), (α x : ℂ) =
        ∑ _x ∈ Finset.univ.filter (· ∈ H), (1 : ℂ) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hall x (Finset.mem_filter.mp hx).2, Units.val_one]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
      Nat.card_eq_fintype_card]
  · rw [propInd_of_false _ hall, mul_zero]
    push Not at hall
    obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := hall
    let S_sum := ∑ x ∈ Finset.univ.filter (· ∈ H), (α x : ℂ)
    have hmul : (α h₀ : ℂ) * S_sum = S_sum := by
      dsimp only [S_sum]; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ ↦ h₀ * x)
        (fun x hx ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, H.mul_mem hh₀_mem (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun y hy ↦ ⟨h₀⁻¹ * y, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, H.mul_mem (H.inv_mem hh₀_mem) (Finset.mem_filter.mp hy).2⟩,
          by group⟩)
        (fun x _ ↦ by rw [map_mul, Units.val_mul])
    have hsub0 : ((α h₀ : ℂ) - 1) * S_sum = 0 := by rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr fun heq ↦ hh₀_ne (Units.ext heq))

omit [Algebra.IsQuadraticExtension F K] in
private lemma charEigenvalue_case1Weight_of_scalar_char [DecidableEq F] {χ : Kˣ →* ℂˣ}
    {θ : GL (Fin 2) F → ℂ} (hθ1 : θ 1 ≠ 0) (α : Fˣ →* ℂˣ)
    (hscalar : ∀ x : Fˣ, θ (gl2C1 x) = θ 1 * (α x : ℂ)) :
    charEigenvalue (case1Weight F K χ) θ =
      (charImgCard F K χ : ℂ) * propInd ℂ (α = 1) -
        propInd ℂ (α ^ charImgCard F K χ = 1) := by
  classical
  let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
  let ℓ := charImgCard F K χ; let m := charKerCard F K χ
  have hℓm : ℓ * m = Fintype.card F - 1 := charImgCard_mul_charKerCard χ
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (charKerCard_pos χ).ne'
  let P := Finset.univ.filter (fun x : Fˣ ↦ ψ x ≠ 1)
  have hsum_G : ∑ g : GL (Fin 2) F, θ g * (case1Weight F K χ g : ℂ) =
      θ 1 * (m : ℂ)⁻¹ * ∑ x ∈ P, (α x : ℂ) := by
    have hsupp : ∀ g : GL (Fin 2) F, g ∉ P.image gl2C1 →
        θ g * (case1Weight F K χ g : ℂ) = 0 := fun g hg ↦ by
      have hnot : ¬ ∃ x : Fˣ, g = gl2C1 x ∧ χ (Units.map (algebraMap F K : F →* K) x) ≠ 1 := by
        rintro ⟨x, rfl, hx⟩
        exact hg (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
      rw [case1Weight_apply, propInd_of_false ℝ hnot, mul_zero, Complex.ofReal_zero, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (P.image gl2C1)) (fun g _ hg ↦ hsupp g hg),
      Finset.sum_image (fun _ _ _ _ h ↦ scalar_injective (by simpa [gl2C1_def] using h)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hex : ∃ y : Fˣ, gl2C1 x = gl2C1 y ∧ χ (Units.map (algebraMap F K : F →* K) y) ≠ 1 :=
      ⟨x, rfl, (Finset.mem_filter.mp hx).2⟩
    rw [case1Weight_apply, propInd_of_true _ hex, mul_one, Complex.ofReal_inv,
      Complex.ofReal_natCast, hscalar x]; ring
  rw [charEigenvalue_def, hsum_G, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hθ1, one_mul]
  have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Fˣ)
    (fun x ↦ x ∈ ψ.ker) (fun x ↦ (α x : ℂ))
  have hsplit : ∑ x ∈ P, (α x : ℂ) =
      (∑ x : Fˣ, (α x : ℂ)) - ∑ x ∈ Finset.univ.filter (· ∈ ψ.ker), (α x : ℂ) :=
    eq_sub_of_add_eq' (by simpa [P] using hadd)
  have hiff_pow : (∀ x ∈ ψ.ker, α x = 1) ↔ α ^ ℓ = 1 := by
    rw [ker_units_eq_pow_range (F := F) (K := K) χ]
    refine ⟨fun h ↦ MonoidHom.ext fun x ↦ ?_, fun h _ ⟨x, hx⟩ ↦ ?_⟩
    · rw [MonoidHom.pow_apply, ← map_pow, MonoidHom.one_apply]
      exact h (x ^ ℓ) ⟨x, powMonoidHom_apply ℓ x⟩
    · rw [← hx, powMonoidHom_apply, map_pow, ← MonoidHom.pow_apply, h, MonoidHom.one_apply]
  rw [hsplit, sum_units_char_eq_propInd α, sum_filter_subgroup_units ψ.ker α,
    (charKerCard_def F K χ).symm, propInd_iff hiff_pow]
  have hcast : ((Fintype.card F : ℂ) - 1) = (ℓ : ℂ) * (m : ℂ) := by
    have hm_c : ((ℓ * m : ℕ) : ℂ) = ((Fintype.card F - 1 : ℕ) : ℂ) := by exact_mod_cast hℓm
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hm_c; push_cast at hm_c; exact hm_c.symm
  change (m : ℂ)⁻¹ * (((Fintype.card F : ℂ) - 1) * propInd ℂ (α = 1) -
    (m : ℂ) * propInd ℂ (α ^ ℓ = 1)) = (ℓ : ℂ) * propInd ℂ (α = 1) - propInd ℂ (α ^ ℓ = 1)
  rw [hcast]; field_simp [hm_ne]

omit [Algebra.IsQuadraticExtension F K] in
/-- Sum of `case1Weight` over `GL₂(F)` is `ℓ - 1` (`Section \ref{case1}`). -/
theorem sum_case1Weight [DecidableEq F] (χ : Kˣ →* ℂˣ) :
    ∑ g : GL (Fin 2) F, case1Weight F K χ g = (charImgCard F K χ : ℝ) - 1 := by
  have hC : ((∑ g : GL (Fin 2) F, case1Weight F K χ g : ℝ) : ℂ) =
      (charImgCard F K χ : ℂ) - 1 := by
    have heig := charEigenvalue_case1Weight_of_scalar_char (F := F) (K := K) (χ := χ)
      (θ := 1) one_ne_zero 1 (fun x ↦ by simp)
    have h1p : (1 : Fˣ →* ℂˣ) ^ charImgCard F K χ = 1 := by ext x; simp
    rw [charEigenvalue_def, propInd_of_true ℂ rfl, propInd_of_true ℂ h1p, mul_one] at heig
    simp only [Pi.one_apply, inv_one, one_mul] at heig
    simpa [Complex.ofReal_sum] using heig
  exact Complex.ofReal_injective (by simpa using hC)

/-- Every Babai eigenvalue `E_w(θ)` of `case1Weight` belongs to `{ℓ - 1, 0, -1}`
(`Section \ref{case1}`). -/
theorem charEigenvalue_case1Weight [DecidableEq F] (χ : Kˣ →* ℂˣ)
    {θ : GL (Fin 2) F → ℂ} (hθ : θ ∈ TauCeti.irreducibleCharacters ℂ (GL (Fin 2) F)) :
    charEigenvalue (case1Weight F K χ) θ ∈
      ({((charImgCard F K χ : ℂ) - 1), 0, -1} : Set ℂ) := by
  let ψ₀ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ₀ : ψ₀ ≠ 1 := (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F).ne_one
  have hcls := irreducibleCharacters_GL2_eq_union_univ (F := F) (K := K) hψ₀
  have hθ1 : θ 1 ≠ 0 := by
    obtain ⟨n, σ, hσ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hθ
    have : Nontrivial (Fin n → ℂ) := hσ.nontrivial
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; exact not_subsingleton (Fin 0 → ℂ) inferInstance
    rw [Representation.char_one, Module.finrank_fin_fun]; exact Nat.cast_ne_zero.mpr hn.ne'
  rw [hcls] at hθ
  have h1_eq : (1 : GL (Fin 2) F) = gl2C1 1 := by rw [gl2C1_def, map_one]
  have hres : ∃ α : Fˣ →* ℂˣ,
      charEigenvalue (case1Weight F K χ) θ =
        (charImgCard F K χ : ℂ) * propInd ℂ (α = 1) -
          propInd ℂ (α ^ charImgCard F K χ = 1) := by
    rcases hθ with (((⟨α, rfl⟩ | ⟨α, rfl⟩) | ⟨⟨α, β⟩, _, rfl⟩) | ⟨lam, _, rfl⟩)
    · refine ⟨α ^ 2, charEigenvalue_case1Weight_of_scalar_char hθ1 (α ^ 2) fun x ↦ ?_⟩
      rw [character_GL2Linear_gl2C1, TauCeti.character_GL2Linear, map_one, map_one, Units.val_one,
        one_mul, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, sq, map_mul, Units.val_mul, sq]
    · refine ⟨α ^ 2, charEigenvalue_case1Weight_of_scalar_char hθ1 (α ^ 2) fun x ↦ ?_⟩
      rw [character_GL2SteinbergTwist_gl2C1, h1_eq, character_GL2SteinbergTwist_gl2C1, one_pow,
        map_one, Units.val_one, mul_one, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, sq,
        map_mul, Units.val_mul, sq]
    · refine ⟨α * β, charEigenvalue_case1Weight_of_scalar_char hθ1 (α * β) fun x ↦ ?_⟩
      rw [character_GL2PrincipalSeries_gl2C1, h1_eq, character_GL2PrincipalSeries_gl2C1, map_one,
        map_one, Units.val_one, mul_one, mul_one, MonoidHom.mul_apply, Units.val_mul]
    · let α := lam.comp (Units.map (algebraMap F K : F →* K))
      refine ⟨α, charEigenvalue_case1Weight_of_scalar_char hθ1 α fun x ↦ ?_⟩
      rw [gl2CuspidalVirtualCharacter_gl2C1, h1_eq, gl2CuspidalVirtualCharacter_gl2C1, map_one,
        map_one, Units.val_one, mul_one]; rfl
  obtain ⟨α, heq⟩ := hres; rw [heq]
  by_cases h1 : α = 1
  · subst h1; have h1p : (1 : Fˣ →* ℂˣ) ^ charImgCard F K χ = 1 := by ext x; simp
    rw [propInd_of_true ℂ rfl, propInd_of_true ℂ h1p]; simp
  · by_cases hp : α ^ charImgCard F K χ = 1 <;> simp [propInd_of_false _ h1, hp]

/-- Real spectrum of `groupDiffMatrix (case1Weight F K χ)` lies in `{ℓ - 1, 0, -1}`, hence in
`[-1, +∞)` (`Section \ref{case1}`). -/
theorem spectrum_real_groupDiffMatrix_case1Weight_subset [DecidableEq F] (χ : Kˣ →* ℂˣ) :
    spectrum ℝ (groupDiffMatrix (case1Weight F K χ)) ⊆ Set.Ici (-1) := by
  rw [spectrum_real_groupDiffMatrix (isSymmGroupWeight_case1Weight F K χ)
    (case1Weight_conj F K χ)]
  rintro _ ⟨θ, hθ, rfl⟩
  have heig := charEigenvalue_case1Weight χ hθ
  have hof := ofReal_re_charEigenvalue (isSymmGroupWeight_case1Weight F K χ) hθ
  have hℓ : (1 : ℝ) ≤ charImgCard F K χ := by exact_mod_cast charImgCard_pos (F := F) (K := K) χ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heig; rw [Set.mem_Ici]
  rcases heig with h | h | h <;> have hre := congrArg Complex.re (hof.trans h) <;>
    simp at hre <;> linarith

/-- **Case 1 upper bound (`Section \ref{case1}`)**: every `1`-intersecting subset `S ⊆ GL₂(F)`
satisfies `|S| ≤ |GL₂(F)| / ℓ`. -/
theorem card_le_case1 [DecidableEq F] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {χ : Kˣ →* ℂˣ} {ψ : AddChar F ℂ}
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {S : Set (GL (Fin 2) F)} (hS : IsIntersectingFamily ρ 1 S) :
    S.ncard ≤ Fintype.card (GL (Fin 2) F) / charImgCard F K χ := by
  classical
  have hW : groupDiffMatrix (case1Weight F K χ) ∈ (derangementCayley ρ 1).weightedAdjSet := by
    rw [derangementCayley_def]
    exact groupDiffMatrix_mem_weightedAdjSet_mulCayley_of_conjInvariant
      (isSymmGroupWeight_case1Weight F K χ) (case1Weight_one F K χ)
      (case1Weight_conj F K χ) (fun _ hg ↦ eta_lt_one_of_case1Weight_ne_zero hchar hg)
  have hd : (0 : ℝ) < (charImgCard F K χ : ℝ) := Nat.cast_pos.mpr (charImgCard_pos χ)
  have hreg : ∀ j : GL (Fin 2) F,
      ∑ i : GL (Fin 2) F, groupDiffMatrix (case1Weight F K χ) i j =
        (charImgCard F K χ : ℝ) - 1 := fun j ↦
    (sum_groupDiffMatrix_left (case1Weight F K χ) j).trans (sum_case1Weight χ)
  have hS_indep : (derangementCayley ρ 1).IsIndepSet (S.toFinset : Set (GL (Fin 2) F)) := by
    simpa only [Set.coe_toFinset] using isIndepSet_derangementCayley_of_isIntersectingFamily hS
  have hbound := card_le_div_of_isIndepSet_of_weightedAdjSet hW hd hreg
    (spectrum_real_groupDiffMatrix_case1Weight_subset χ) hS_indep
  rw [← Set.ncard_eq_toFinset_card'] at hbound
  exact ncard_le_div_of_real_le_div (charImgCard_pos χ) hbound

end Case1Spectrum

end Case1UpperBound

/-! ### 5. Case 2 Upper Bound (`Section \ref{case2}`: `2 ∣ ℓ`, `χ(-1) = 1`, `t = 1`) -/

section Case2UpperBound

section Case2Defs

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
  {ε : Fˣ} {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))

/-- Non-split torus `T := {c₄(z) | z ∈ K*} ≤ GL₂(F)` (`Section \ref{case2}`). -/
noncomputable def case2TorusSubgroup : Subgroup (GL (Fin 2) F) :=
  (gl2C4 r hr_sq hns).range

/-- Definitional expansion of `case2TorusSubgroup`. -/
theorem case2TorusSubgroup_def :
    case2TorusSubgroup hr_sq hns = (gl2C4 r hr_sq hns).range := by rw [case2TorusSubgroup]

/-- Membership in `case2TorusSubgroup`. -/
@[simp, grind =]
theorem mem_case2TorusSubgroup_iff {g : GL (Fin 2) F} :
    g ∈ case2TorusSubgroup hr_sq hns ↔ ∃ z : Kˣ, gl2C4 r hr_sq hns z = g := by
  rw [case2TorusSubgroup_def, MonoidHom.mem_range]

/-- Torus kernel subgroup `H := {c₄(z) | 2ℓ ∣ log_ω z} = c₄((K*)^{2ℓ})` (`Section \ref{case2}`).
-/
noncomputable def case2KernelSubgroup (χ : Kˣ →* ℂˣ) : Subgroup (GL (Fin 2) F) :=
  Subgroup.map (gl2C4 r hr_sq hns) (powMonoidHom (2 * charImgCard F K χ) : Kˣ →* Kˣ).range

/-- Definitional expansion of `case2KernelSubgroup`. -/
theorem case2KernelSubgroup_def (χ : Kˣ →* ℂˣ) :
    case2KernelSubgroup hr_sq hns χ =
      Subgroup.map (gl2C4 r hr_sq hns)
        (powMonoidHom (2 * charImgCard F K χ) : Kˣ →* Kˣ).range := by
  rw [case2KernelSubgroup]

/-- Membership in `case2KernelSubgroup`. -/
@[simp, grind =]
theorem mem_case2KernelSubgroup_iff {χ : Kˣ →* ℂˣ} {g : GL (Fin 2) F} :
    g ∈ case2KernelSubgroup hr_sq hns χ ↔
      ∃ w : Kˣ, gl2C4 r hr_sq hns (w ^ (2 * charImgCard F K χ)) = g := by
  rw [case2KernelSubgroup_def, Subgroup.mem_map]
  simp only [MonoidHom.mem_range, powMonoidHom_apply]
  exact ⟨fun ⟨_, ⟨w, hw⟩, h⟩ ↦ ⟨w, hw ▸ h⟩,
    fun ⟨w, h⟩ ↦ ⟨w ^ (2 * charImgCard F K χ), ⟨w, rfl⟩, h⟩⟩

/-- `case2KernelSubgroup ≤ case2TorusSubgroup`. -/
theorem case2KernelSubgroup_le_case2TorusSubgroup (χ : Kˣ →* ℂˣ) :
    case2KernelSubgroup hr_sq hns χ ≤ case2TorusSubgroup hr_sq hns := by
  rw [case2KernelSubgroup_def, case2TorusSubgroup_def]; exact Subgroup.map_le_range _ _

/-- Coset-difference weight for Case 2 (`Section \ref{case2}`). -/
noncomputable def case2Weight (χ : Kˣ →* ℂˣ) : GL (Fin 2) F → ℝ :=
  cosetDiffWeight (case2TorusSubgroup hr_sq hns) (case2KernelSubgroup hr_sq hns χ)

/-- Definitional expansion of `case2Weight`. -/
theorem case2Weight_def (χ : Kˣ →* ℂˣ) :
    case2Weight hr_sq hns χ =
      cosetDiffWeight (case2TorusSubgroup hr_sq hns) (case2KernelSubgroup hr_sq hns χ) := by
  rw [case2Weight]

end Case2Defs

section Case2Proofs

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K] {ε : Fˣ} {r : K}
  (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))

/-- `|T| = q ^ 2 - 1`. -/
theorem natCard_case2TorusSubgroup :
    Nat.card (case2TorusSubgroup hr_sq hns) = Fintype.card F ^ 2 - 1 := by
  have : Finite K := Module.finite_of_finite F
  let e : Kˣ ≃ (gl2C4 r hr_sq hns).range :=
    Equiv.ofBijective (gl2C4 r hr_sq hns).rangeRestrict
      ⟨fun _ _ h ↦ gl2C4_injective r hr_sq hns (congrArg Subtype.val h),
       (gl2C4 r hr_sq hns).rangeRestrict_surjective⟩
  rw [case2TorusSubgroup_def, ← Nat.card_congr e, Nat.card_units, natCard_quadratic_eq_sq F K]

/-- `|H| = (q ^ 2 - 1) / (2 * ℓ)` for odd `q`. -/
theorem natCard_case2KernelSubgroup (hodd : Odd (Fintype.card F)) (χ : Kˣ →* ℂˣ) :
    Nat.card (case2KernelSubgroup hr_sq hns χ) =
      (Fintype.card F ^ 2 - 1) / (2 * charImgCard F K χ) := by
  have : Finite K := Module.finite_of_finite F
  let S := (powMonoidHom (2 * charImgCard F K χ) : Kˣ →* Kˣ).range
  let e := (Subgroup.equivMapOfInjective S (gl2C4 r hr_sq hns)
    (gl2C4_injective r hr_sq hns)).toEquiv
  rw [case2KernelSubgroup_def]
  change Nat.card (Subgroup.map (gl2C4 r hr_sq hns) S) = _
  rw [Nat.card_congr e.symm, IsCyclic.card_powMonoidHom_range, Nat.card_units,
    natCard_quadratic_eq_sq F K, Nat.gcd_eq_right (two_mul_charImgCard_dvd_sq_sub_one hodd χ)]

/-- `|T| / |H| = 2 * ℓ` for odd `q`. -/
theorem natCard_case2TorusSubgroup_div (hodd : Odd (Fintype.card F)) (χ : Kˣ →* ℂˣ) :
    Nat.card (case2TorusSubgroup hr_sq hns) / Nat.card (case2KernelSubgroup hr_sq hns χ) =
      2 * charImgCard F K χ := by
  rw [natCard_case2TorusSubgroup, natCard_case2KernelSubgroup hr_sq hns hodd χ]
  have hdvd := two_mul_charImgCard_dvd_sq_sub_one hodd χ
  have h1 := Fintype.one_lt_card (α := F)
  have hq2_pos : 0 < Fintype.card F ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  have hpos : 0 < (Fintype.card F ^ 2 - 1) / (2 * charImgCard F K χ) :=
    Nat.div_pos (Nat.le_of_dvd hq2_pos hdvd) (mul_pos two_pos (charImgCard_pos χ))
  exact Nat.div_eq_of_eq_mul_right hpos (Nat.div_mul_cancel hdvd).symm

/-- Every element in the support of `case2Weight` satisfies `eta ρ g < 1` (`Section \ref{case2}`).
-/
theorem eta_lt_one_of_case2Weight_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hℓ_even : Even (charImgCard F K χ)) (hχ : IsCuspidalChar F K χ) {ψ : AddChar F ℂ}
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {g : GL (Fin 2) F} (hg : case2Weight hr_sq hns χ g ≠ 0) :
    eta ρ g < 1 := by
  have : Finite K := Module.finite_of_finite F
  rw [case2Weight_def] at hg
  obtain ⟨hT, hH⟩ := mem_and_not_mem_of_cosetDiffWeight_ne_zero hg
  obtain ⟨z, rfl⟩ := (mem_case2TorusSubgroup_iff hr_sq hns).mp hT
  have hz_not_pow : z ∉ (powMonoidHom (2 * charImgCard F K χ) : Kˣ →* Kˣ).range :=
    fun ⟨w, hw⟩ ↦ hH ((mem_case2KernelSubgroup_iff hr_sq hns).mpr
      ⟨w, by rw [← powMonoidHom_apply, hw]⟩)
  by_cases hzF : (z : K) ∈ Set.range (algebraMap F K)
  · obtain ⟨x, hx⟩ := (baseUnitsSubgroup_def (F := F) (K := K) ▸
      (mem_baseUnitsSubgroup_iff (F := F) (K := K)).mpr hzF :
        z ∈ (Units.map (algebraMap F K : F →* K)).range)
    rw [← hx, gl2C4_map_algebraMap, eta_of_isConj_gl2C1 hchar (IsConj.refl _)]
    have hχx : χ (Units.map (algebraMap F K : F →* K) x) ≠ 1 := by
      intro hχ1
      have hx_ker : x ∈ (χ.comp (Units.map (algebraMap F K : F →* K))).ker := hχ1
      rw [ker_units_eq_pow_range] at hx_ker
      obtain ⟨u, rfl⟩ := hx_ker
      have hu_sq : Units.map (algebraMap F K : F →* K) u ∈ (powMonoidHom 2 : Kˣ →* Kˣ).range := by
        rw [IsCyclic.mem_range_powMonoidHom_iff, Nat.card_units, natCard_quadratic_eq_sq F K]
        have h2_q1 : 2 ∣ Fintype.card F + 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
        have hsq : Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
          zify [Fintype.card_pos, Nat.one_le_pow 2 _ Fintype.card_pos]; ring
        have h2_sq : 2 ∣ Fintype.card F ^ 2 - 1 := hsq ▸ dvd_mul_of_dvd_right h2_q1 _
        have hdiv_eq : (Fintype.card F ^ 2 - 1) / 2 =
            (Fintype.card F - 1) * ((Fintype.card F + 1) / 2) := hsq ▸ Nat.mul_div_assoc _ h2_q1
        have hu_ord : orderOf u ∣ Fintype.card F - 1 := by
          have h := orderOf_dvd_natCard u; rwa [Nat.card_units, Nat.card_eq_fintype_card] at h
        rw [Nat.gcd_eq_right h2_sq, hdiv_eq, pow_mul, ← map_pow,
          orderOf_dvd_iff_pow_eq_one.mp hu_ord, map_one, one_pow]
      obtain ⟨w, hw⟩ := hu_sq
      refine hz_not_pow ⟨w, ?_⟩
      rw [powMonoidHom_apply] at hw ⊢; rw [← hx, powMonoidHom_apply, map_pow, ← hw, ← pow_mul]
    rw [propInd_of_false _ hχx, mul_zero]; exact one_pos
  · rw [eta_of_isConj_gl2C4_nat hr_sq hns hχ hchar hzF (IsConj.refl _)]
    have hχze : χ z ^ cosetOrder F K z ≠ 1 := by
      intro hze
      obtain ⟨ω, ε', hω, hε', hωε'⟩ := exists_compatible_gens (F := F) (K := K)
      obtain ⟨c, hc⟩ := two_mul_dvd_cyclicLog_of_pow_cosetOrder_eq_one hodd
        (even_iff_two_dvd.mp hℓ_even) hω hε' hωε' hze
      refine hz_not_pow ⟨ω ^ c, ?_⟩
      rw [powMonoidHom_apply, ← pow_mul, mul_comm c _, ← hc, TauCeti.pow_cyclicLog]
    rw [propInd_of_false _ hχze, mul_zero, Nat.zero_sub]; exact one_pos

/-- **Case 2 upper bound (`Section \ref{case2}`)**: for odd `q`, even `ℓ`, and `IsCuspidalChar`,
every `1`-intersecting subset `S ⊆ GL₂(F)` satisfies `|S| ≤ |GL₂(F)| / (2ℓ)`. -/
theorem card_le_case2 [DecidableEq F] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hℓ_even : Even (charImgCard F K χ)) (hχ : IsCuspidalChar F K χ) {ψ : AddChar F ℂ}
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {S : Set (GL (Fin 2) F)} (hS : IsIntersectingFamily ρ 1 S) :
    S.ncard ≤ Fintype.card (GL (Fin 2) F) / (2 * charImgCard F K χ) := by
  classical
  obtain ⟨_, _, r, _, _, _, hr_sq, hns⟩ := exists_gl2C4_data (F := F) (K := K) hodd
  let T := case2TorusSubgroup hr_sq hns; let H := case2KernelSubgroup hr_sq hns χ
  have hHT : H ≤ T := case2KernelSubgroup_le_case2TorusSubgroup hr_sq hns χ
  have hW : groupDiffMatrix (case2Weight hr_sq hns χ) ∈
      (derangementCayley ρ 1).weightedAdjSet := by
    rw [derangementCayley_def, case2Weight_def]
    exact groupDiffMatrix_mem_weightedAdjSet_mulCayley
      (isSymmGroupWeight_cosetDiffWeight T H) (cosetDiffWeight_one T H)
      (eta_lt_conj_invariant ρ 1)
      (fun _ hg ↦ eta_lt_one_of_case2Weight_ne_zero hr_sq hns hodd hℓ_even hχ hchar
        (by simpa [case2Weight_def] using hg))
  have hd_pos : (0 : ℝ) < ((2 * charImgCard F K χ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (mul_pos two_pos (charImgCard_pos χ))
  have hreg : ∀ j : GL (Fin 2) F,
      ∑ i : GL (Fin 2) F, groupDiffMatrix (case2Weight hr_sq hns χ) i j =
        ((2 * charImgCard F K χ : ℕ) : ℝ) - 1 := fun j ↦ by
    rw [case2Weight_def, sum_groupDiffMatrix_left, sum_cosetDiffWeight hHT,
      natCard_case2TorusSubgroup_div hr_sq hns hodd χ]
  have hspec : spectrum ℝ (groupDiffMatrix (case2Weight hr_sq hns χ)) ⊆ Set.Ici (-1) := by
    rw [case2Weight_def]; exact spectrum_real_groupDiffMatrix_cosetDiffWeight_subset_Ici hHT
  have hS_indep : (derangementCayley ρ 1).IsIndepSet (S.toFinset : Set (GL (Fin 2) F)) := by
    simpa only [Set.coe_toFinset] using isIndepSet_derangementCayley_of_isIntersectingFamily hS
  have hbound := card_le_div_of_isIndepSet_of_weightedAdjSet hW hd_pos hreg hspec hS_indep
  rw [← Set.ncard_eq_toFinset_card'] at hbound
  exact ncard_le_div_of_real_le_div (mul_pos two_pos (charImgCard_pos χ)) hbound

end Case2Proofs

end Case2UpperBound

/-! ### 6. Case 3 Clique and Upper Bound (`Section \ref{case3}`: `χ(-1) = 1`, `t = 2`) -/

section Case3UpperBound

/-- Explicit `2ℓ`-clique `{c₁(εⁱ), c₃(εⁱ⁺¹, εⁱ) | 0 ≤ i < ℓ}` for Case 3 (`Section \ref{case3}`).
-/
noncomputable def case3Clique {F : Type*} [Field F] (ε : Fˣ) (ℓ : ℕ) : Finset (GL (Fin 2) F) := by
  classical
  exact (Finset.range ℓ).image (fun i ↦ gl2C1 (ε ^ i)) ∪
    (Finset.range ℓ).image (fun i ↦ gl2C3 (ε ^ (i + 1)) (ε ^ i))

/-- Definitional expansion of `case3Clique`. -/
theorem case3Clique_def {F : Type*} [Field F] [DecidableEq F] (ε : Fˣ) (ℓ : ℕ) :
    case3Clique ε ℓ = (Finset.range ℓ).image (fun i ↦ gl2C1 (ε ^ i)) ∪
      (Finset.range ℓ).image (fun i ↦ gl2C3 (ε ^ (i + 1)) (ε ^ i)) := by
  classical
  rw [case3Clique]
  congr!

/-- Membership characterization of `case3Clique`. -/
@[simp, grind =]
theorem mem_case3Clique_iff {F : Type*} [Field F] {ε : Fˣ} {ℓ : ℕ} {g : GL (Fin 2) F} :
    g ∈ case3Clique ε ℓ ↔
      (∃ i < ℓ, g = gl2C1 (ε ^ i)) ∨ (∃ i < ℓ, g = gl2C3 (ε ^ (i + 1)) (ε ^ i)) := by
  classical
  rw [case3Clique_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · exact Or.imp (fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩) (fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩)
  · exact Or.imp (fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩) (fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩)

private lemma gl2C3_mul {F : Type*} [Field F] (a₁ a₂ b₁ b₂ : Fˣ) :
    gl2C3 a₁ a₂ * gl2C3 b₁ b₂ = gl2C3 (a₁ * b₁) (a₂ * b₂) := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_gl2C3]

private lemma gl2C3_self_eq_gl2C1 {F : Type*} [Field F] (a : Fˣ) : gl2C3 a a = gl2C1 a := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [coe_gl2C3, coe_gl2C1]

private lemma gl2C1_inv_mul_gl2C1 {F : Type*} [Field F] (a b : Fˣ) :
    (gl2C1 a)⁻¹ * gl2C1 b = gl2C1 (a⁻¹ * b) := by
  rw [gl2C1_inv, gl2C1_def, gl2C1_def, gl2C1_def, map_mul]

private lemma gl2C3_inv_mul_gl2C3 {F : Type*} [Field F] (a₁ a₂ b₁ b₂ : Fˣ) :
    (gl2C3 a₁ a₂)⁻¹ * gl2C3 b₁ b₂ = gl2C3 (a₁⁻¹ * b₁) (a₂⁻¹ * b₂) := by
  have hinv : (gl2C3 a₁ a₂)⁻¹ = gl2C3 a₁⁻¹ a₂⁻¹ := inv_eq_of_mul_eq_one_right
    (by rw [gl2C3_mul, mul_inv_cancel, mul_inv_cancel, gl2C3_self_eq_gl2C1, gl2C1_def, map_one])
  rw [hinv, gl2C3_mul]

private lemma gl2C1_inv_mul_gl2C3 {F : Type*} [Field F] (a b₁ b₂ : Fˣ) :
    (gl2C1 a)⁻¹ * gl2C3 b₁ b₂ = gl2C3 (a⁻¹ * b₁) (a⁻¹ * b₂) := by
  rw [← gl2C3_self_eq_gl2C1 a, gl2C3_inv_mul_gl2C3]

section Case3Proofs

variable {F : Type*} [Field F] [Fintype F]

private lemma orderOf_gen_eq {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) :
    orderOf ε = Fintype.card F - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, Nat.card_eq_fintype_card]

private lemma pow_injOn_of_le {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card F - 1) :
    Set.InjOn (fun i : ℕ ↦ ε ^ i) (Finset.range ℓ) := by
  intro i hi j hj heq
  dsimp only at heq; rw [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this hj hi heq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm hne))
  have h1 : ε ^ (j - i) = 1 := mul_left_cancel (a := ε ^ i)
    (by rw [← pow_add, Nat.add_sub_cancel' hij.le, mul_one, heq])
  have hdvd : Fintype.card F - 1 ∣ j - i := by
    rw [← orderOf_gen_eq hε]; exact orderOf_dvd_iff_pow_eq_one.mpr h1
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hdvd; omega

private lemma gen_ne_one {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hq : 2 ≤ Fintype.card F - 1) : ε ≠ 1 := by
  intro h1; have hord := orderOf_gen_eq hε; rw [h1, orderOf_one] at hord; omega

/-- Cardinality of `case3Clique`: `|C| = 2ℓ` whenever `ℓ ≤ q - 1` and `2 ≤ q - 1`
(`Section \ref{case3}`). -/
theorem card_case3Clique {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card F - 1) (hq : 2 ≤ Fintype.card F - 1) :
    (case3Clique ε ℓ).card = 2 * ℓ := by
  classical
  let A := (Finset.range ℓ).image (fun i ↦ gl2C1 (ε ^ i))
  let B := (Finset.range ℓ).image (fun i ↦ gl2C3 (ε ^ (i + 1)) (ε ^ i))
  have hinj := pow_injOn_of_le hε hℓ
  have hε1 : ε ≠ 1 := gen_ne_one hε hq
  have hA_inj : Set.InjOn (fun i ↦ gl2C1 (ε ^ i)) (Finset.range ℓ) := fun i hi j hj heq ↦
    hinj hi hj (scalar_injective (by simpa [gl2C1_def] using heq))
  have hB_inj : Set.InjOn (fun i ↦ gl2C3 (ε ^ (i + 1)) (ε ^ i)) (Finset.range ℓ) := by
    intro i hi j hj heq
    have hmat := congrArg (fun g : GL (Fin 2) F ↦ (g : Matrix (Fin 2) (Fin 2) F) 1 1) heq
    simp only [coe_gl2C3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hmat
    exact hinj hi hj (Units.ext hmat)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun g hgA hgB ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hgA
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hgB
    have h00 := congrArg (fun u : GL (Fin 2) F ↦ (u : Matrix (Fin 2) (Fin 2) F) 0 0) h
    have h11 := congrArg (fun u : GL (Fin 2) F ↦ (u : Matrix (Fin 2) (Fin 2) F) 1 1) h
    simp only [coe_gl2C1, coe_gl2C3, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h11
    have heq_pows : ε ^ (j + 1) = ε ^ j := Units.ext (h00.trans h11.symm)
    rw [pow_succ, mul_eq_left] at heq_pows; exact hε1 heq_pows
  rw [case3Clique_def, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hA_inj, Finset.card_image_of_injOn hB_inj,
    Finset.card_range, two_mul]

variable {K : Type*}

private lemma eta_gl2C1_zpow_diff_lt_two [Field K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {χ : Kˣ →* ℂˣ} {ψ : AddChar F ℂ}
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {i j : ℕ} (hi : i < charImgCard F K χ) (hj : j < charImgCard F K χ) (hij : i ≠ j) :
    eta ρ (gl2C1 (ε ^ ((i : ℤ) - j))) < 2 := by
  let φ := χ.comp (Units.map (algebraMap F K : F →* K))
  have hord : orderOf (φ ε) = charImgCard F K χ := by
    have hrange : φ.range = Subgroup.zpowers (φ ε) := le_antisymm
      (fun _ ⟨y, hy⟩ ↦ let ⟨k, hk⟩ := hε y; ⟨k, by rw [← hy, ← hk, map_zpow]⟩)
      (Subgroup.zpowers_le.mpr ⟨ε, rfl⟩)
    rw [charImgCard_def, hrange, Nat.card_zpowers]
  have hne1 : χ (Units.map (algebraMap F K : F →* K) (ε ^ ((i : ℤ) - j))) ≠ 1 := by
    intro h1; change φ (ε ^ ((i : ℤ) - j)) = 1 at h1
    rw [map_zpow, ← orderOf_dvd_iff_zpow_eq_one, hord] at h1
    have hdvd_nat : charImgCard F K χ ∣ Int.natAbs ((i : ℤ) - j) := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h1
    exact (by omega : 0 < Int.natAbs ((i : ℤ) - j)).ne'
      (Nat.eq_zero_of_dvd_of_lt hdvd_nat (by omega))
  rw [eta_of_isConj_gl2C1 hchar (IsConj.refl _), propInd_of_false _ hne1, mul_zero]; exact two_pos

private lemma eta_gl2C3_mixed_lt_two [Field K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {χ : Kˣ →* ℂˣ} {ψ : AddChar F ℂ} {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (hq : 2 ≤ Fintype.card F - 1) (i j : ℕ) :
    eta ρ (gl2C3 (ε ^ ((i : ℤ) + 1 - j)) (ε ^ ((i : ℤ) - j))) < 2 := by
  let a := ε ^ ((i : ℤ) + 1 - j); let b := ε ^ ((i : ℤ) - j)
  have hdiv : a / b = ε := by
    dsimp only [a, b]
    rw [div_eq_mul_inv, ← zpow_neg, ← zpow_add,
      show ((i : ℤ) + 1 - j) + -((i : ℤ) - j) = 1 by ring, zpow_one]
  have hab : a ≠ b := fun h ↦ gen_ne_one hε hq (hdiv.symm.trans (by rw [h, div_self']))
  rw [eta_of_isConj_gl2C3 hchar hab (IsConj.refl _), hdiv, orderOf_gen_eq hε,
    Nat.div_self (by omega : 0 < Fintype.card F - 1), one_mul]
  by_cases h : χ (Units.map (algebraMap F K : F →* K) (b ^ (Fintype.card F - 1))) = 1 <;>
    [rw [propInd_of_true _ h]; rw [propInd_of_false _ h]] <;> omega

/-- `case3Clique ε ℓ` is a clique in `derangementCayley ρ 2` (`Section \ref{case3}`). -/
theorem isClique_case3Clique [Field K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {χ : Kˣ →* ℂˣ} {ψ : AddChar F ℂ} {ρ : Representation ℂ (GL (Fin 2) F) V}
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (hq : 2 ≤ Fintype.card F - 1)
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1) :
    (derangementCayley ρ 2).IsClique
      (case3Clique ε (charImgCard F K χ) : Set (GL (Fin 2) F)) := by
  intro g₁ hg₁ g₂ hg₂ hne
  rw [derangementCayley_adj_iff]; refine ⟨hne, ?_⟩
  rw [SetLike.mem_coe, mem_case3Clique_iff] at hg₁ hg₂
  rcases hg₁ with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hg₂ with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have hij : i ≠ j := by rintro rfl; exact hne rfl
    rw [gl2C1_inv_mul_gl2C1, ← zpow_natCast ε i, ← zpow_natCast ε j, ← zpow_neg, ← zpow_add,
      add_comm, ← sub_eq_add_neg]
    exact eta_gl2C1_zpow_diff_lt_two hchar hε hi hj hij
  · rw [← eta_inv, mul_inv_rev, inv_inv, gl2C1_inv_mul_gl2C3,
      ← zpow_natCast ε (j + 1), ← zpow_natCast ε j, ← zpow_natCast ε i, ← zpow_neg,
      ← zpow_add, ← zpow_add, Nat.cast_add, Nat.cast_one, add_comm (-(i : ℤ)) _,
      add_comm (-(i : ℤ)) _, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact eta_gl2C3_mixed_lt_two hchar hε hq j i
  · rw [gl2C1_inv_mul_gl2C3, ← zpow_natCast ε (i + 1), ← zpow_natCast ε i, ← zpow_natCast ε j,
      ← zpow_neg, ← zpow_add, ← zpow_add, Nat.cast_add, Nat.cast_one, add_comm (-(j : ℤ)) _,
      add_comm (-(j : ℤ)) _, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact eta_gl2C3_mixed_lt_two hchar hε hq i j
  · have hij : i ≠ j := by rintro rfl; exact hne rfl
    rw [gl2C3_inv_mul_gl2C3, ← zpow_natCast ε (j + 1), ← zpow_natCast ε (i + 1),
      ← zpow_natCast ε j, ← zpow_natCast ε i, ← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add,
      Nat.cast_add, Nat.cast_add, Nat.cast_one, show -((j : ℤ) + 1) + ((i : ℤ) + 1) = (i : ℤ) - j
        by ring, add_comm (-(j : ℤ)) _, ← sub_eq_add_neg, gl2C3_self_eq_gl2C1]
    exact eta_gl2C1_zpow_diff_lt_two hchar hε hi hj hij

/-- **Case 3 upper bound (`Section \ref{case3}`)**: whenever `2 ≤ q - 1`, every `2`-intersecting
subset `S ⊆ GL₂(F)` satisfies `|S| ≤ |GL₂(F)| / (2ℓ)`. -/
theorem card_le_case3 [DecidableEq F] [Field K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {χ : Kˣ →* ℂˣ} {ψ : AddChar F ℂ} {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hq : 2 ≤ Fintype.card F - 1)
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {S : Set (GL (Fin 2) F)} (hS : IsIntersectingFamily ρ 2 S) :
    S.ncard ≤ Fintype.card (GL (Fin 2) F) / (2 * charImgCard F K χ) := by
  obtain ⟨_, ε, _, hε, _⟩ := exists_compatible_gens (F := F) (K := K)
  have hS_indep : (SimpleGraph.mulCayley {g | eta ρ g < 2}).IsIndepSet S := by
    rw [← derangementCayley_def]; exact isIndepSet_derangementCayley_of_isIntersectingFamily hS
  have hC_clique : (SimpleGraph.mulCayley {g | eta ρ g < 2}).IsClique
      (case3Clique ε (charImgCard F K χ) : Set (GL (Fin 2) F)) := by
    rw [← derangementCayley_def]; exact isClique_case3Clique hε hq hchar
  have hmul := ncard_mul_ncard_le_of_isIndepSet_of_isClique_mulCayley hS_indep hC_clique
  have hℓ_le : charImgCard F K χ ≤ Fintype.card F - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) (charImgCard_dvd χ)
  rw [Set.ncard_coe_finset, card_case3Clique hε hℓ_le hq] at hmul
  exact (Nat.le_div_iff_mul_le (mul_pos two_pos (charImgCard_pos χ))).mpr hmul

end Case3Proofs

end Case3UpperBound

end Papers.arxiv_2610_38472
