module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_38472.FiniteFieldOrder

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.FieldTheory.Finite.Card
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom

/-!
# Cuspidal Character Parameters, Parity, and Discrete-Log Divisibility

This module formalizes the cuspidal character parameters `(ℓ, m)`, parity conditions (Remark 1.2),
and discrete-logarithm divisibility criteria of `arXiv:2610.38472v3`:

1. **Character parameters `charImgCard` (`ℓ`), `charKerCard` (`m`), `IsCuspidalChar`**:
   definitions, `ℓ * m = q - 1`, `ℓ ∣ q - 1`, `IsCuspidalChar ↔ χ ^ q ≠ χ`, and the lower bound
   `2 ≤ (q + 1) / o(z F*)` whenever `χ z = 1` and `IsCuspidalChar F K χ`.
2. **Parity and discrete-log divisibility**: when `q` is odd and `χ(-1) = -1`, `ℓ` is even and
   `m` is odd (`Remark 1.2`); when `χ(-1) = 1`, `m` is even. For `x : Fˣ`, `χ(x) = 1` iff
   `ℓ ∣ log_ε(x)`, and for `z : Kˣ` with `2 ∣ ℓ`, `χ(z) ^ o(z F*) = 1` implies `2 * ℓ ∣ log_ω(z)`
   (`Lemma \ref{division}`).

## Main declarations

* `Papers.arxiv_2610_38472.charImgCard`
* `Papers.arxiv_2610_38472.charKerCard`
* `Papers.arxiv_2610_38472.IsCuspidalChar`
* `Papers.arxiv_2610_38472.isCuspidalChar_iff_pow_card_ne`
* `Papers.arxiv_2610_38472.two_le_div_cosetOrder_of_apply_eq_one`
* `Papers.arxiv_2610_38472.even_charImgCard_of_apply_neg_one`
* `Papers.arxiv_2610_38472.odd_charKerCard_of_apply_neg_one`
* `Papers.arxiv_2610_38472.even_charKerCard_of_apply_neg_one_eq_one`
* `Papers.arxiv_2610_38472.mem_ker_iff_dvd_cyclicLog`
* `Papers.arxiv_2610_38472.two_mul_dvd_cyclicLog_of_pow_cosetOrder_eq_one`

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 1, Remark 1.2: `even_charImgCard_of_apply_neg_one`, `odd_charKerCard_of_apply_neg_one`.
* Section 3.3, `\label{division}`: `mem_ker_iff_dvd_cyclicLog`,
  `two_mul_dvd_cyclicLog_of_pow_cosetOrder_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_38472

/-! ### 1. Character Parameters (`ℓ`, `m`) and Cuspidal Condition -/

section CharacterParamsDefs

variable (F K : Type*) [Field F] [Field K] [Algebra F K]

/-- Image order `ℓ := |χ(F*)|` of `χ : Kˣ →* ℂˣ` restricted to `Fˣ`. -/
noncomputable def charImgCard (χ : Kˣ →* ℂˣ) : ℕ :=
  Nat.card (χ.comp (Units.map (algebraMap F K : F →* K))).range

/-- Definitional expansion of `charImgCard`. -/
theorem charImgCard_def (χ : Kˣ →* ℂˣ) :
    charImgCard F K χ = Nat.card (χ.comp (Units.map (algebraMap F K : F →* K))).range := by
  rw [charImgCard]

/-- Kernel order `m := |ker χ ∩ F*|` of `χ : Kˣ →* ℂˣ` restricted to `Fˣ`. -/
noncomputable def charKerCard (χ : Kˣ →* ℂˣ) : ℕ :=
  Nat.card (χ.comp (Units.map (algebraMap F K : F →* K))).ker

/-- Definitional expansion of `charKerCard`. -/
theorem charKerCard_def (χ : Kˣ →* ℂˣ) :
    charKerCard F K χ = Nat.card (χ.comp (Units.map (algebraMap F K : F →* K))).ker := by
  rw [charKerCard]

/-- Cuspidal nondegeneracy condition `|χ(𝕂¹)| ≠ 1` on `χ : Kˣ →* ℂˣ`. -/
def IsCuspidalChar (χ : Kˣ →* ℂˣ) : Prop :=
  Nat.card (χ.comp (unitCircleSubgroup F K).subtype).range ≠ 1

/-- Definitional expansion of `IsCuspidalChar`. -/
theorem isCuspidalChar_def (χ : Kˣ →* ℂˣ) :
    IsCuspidalChar F K χ ↔
      Nat.card (χ.comp (unitCircleSubgroup F K).subtype).range ≠ 1 := by
  rw [IsCuspidalChar]

end CharacterParamsDefs

section CharacterParamsFinite

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]

/-- `0 < charImgCard F K χ`. -/
theorem charImgCard_pos (χ : Kˣ →* ℂˣ) : 0 < charImgCard F K χ := by
  let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
  have : Finite ψ.range := Finite.of_surjective _ ψ.rangeRestrict_surjective
  exact Nat.card_pos

/-- `0 < charKerCard F K χ`. -/
theorem charKerCard_pos (χ : Kˣ →* ℂˣ) : 0 < charKerCard F K χ :=
  Nat.card_pos

/-- Every `x : Fˣ` satisfies `χ(x) ^ ℓ = 1`. -/
theorem pow_charImgCard_eq_one (χ : Kˣ →* ℂˣ) (x : Fˣ) :
    χ (Units.map (algebraMap F K : F →* K) x) ^ charImgCard F K χ = 1 := by
  let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
  have : Finite ψ.range := Finite.of_surjective _ ψ.rangeRestrict_surjective
  let _ := Fintype.ofFinite ψ.range
  change (ψ x) ^ Nat.card ψ.range = 1
  rw [Nat.card_eq_fintype_card]
  have h : (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) ^ Fintype.card ψ.range = 1 := pow_card_eq_one
  exact Subtype.ext_iff.mp h

/-- Discrete-log characterization on `Fˣ`: `χ(x) = 1` iff `ℓ ∣ log_ε(x)`. -/
theorem mem_ker_iff_dvd_cyclicLog (χ : Kˣ →* ℂˣ) {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (x : Fˣ) :
    χ (Units.map (algebraMap F K : F →* K) x) = 1 ↔
      charImgCard F K χ ∣ TauCeti.cyclicLog ε hε x := by
  let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
  have hord : orderOf (ψ ε) = charImgCard F K χ := by
    have hrange : ψ.range = Subgroup.zpowers (ψ ε) := by
      apply le_antisymm
      · rintro _ ⟨y, rfl⟩
        obtain ⟨k, rfl⟩ := hε y
        exact ⟨k, by simp⟩
      · exact Subgroup.zpowers_le.mpr ⟨ε, rfl⟩
    rw [charImgCard_def, hrange, Nat.card_zpowers]
  conv_lhs => rw [← TauCeti.pow_cyclicLog ε hε x]
  change ψ (ε ^ TauCeti.cyclicLog ε hε x) = 1 ↔ _
  rw [map_pow, ← orderOf_dvd_iff_pow_eq_one, hord]

/-- When `χ(-1) = -1`, the image order `ℓ = charImgCard F K χ` is even. -/
theorem even_charImgCard_of_apply_neg_one {χ : Kˣ →* ℂˣ} (hneg : χ (-1) = -1) :
    Even (charImgCard F K χ) := by
  let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
  have : Finite ψ.range := Finite.of_surjective _ ψ.rangeRestrict_surjective
  have hm1 : ψ (-1) = -1 := by simp [ψ, hneg]
  have hord2 : orderOf (ψ (-1)) = 2 := by
    rw [hm1, Units.orderOf_neg_one, ringChar.eq_zero, ite_eq_right (by decide)]
  have hdvd : 2 ∣ charImgCard F K χ := by
    rw [← hord2, charImgCard_def]
    have hsub : orderOf (⟨ψ (-1), ⟨-1, rfl⟩⟩ : ψ.range) = orderOf (ψ (-1)) :=
      (orderOf_injective ψ.range.subtype Subtype.val_injective _).symm
    rw [← hsub]
    exact orderOf_dvd_natCard _
  exact even_iff_two_dvd.mpr hdvd

end CharacterParamsFinite

section CharacterParamsBase

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- `ℓ * m = q - 1`. -/
theorem charImgCard_mul_charKerCard (χ : Kˣ →* ℂˣ) :
    charImgCard F K χ * charKerCard F K χ = Fintype.card F - 1 := by
  let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
  have hidx := Subgroup.card_mul_index ψ.ker
  rw [Subgroup.index_ker, mul_comm, Nat.card_units, Nat.card_eq_fintype_card (α := F)] at hidx
  exact hidx

/-- `ℓ ∣ q - 1`. -/
theorem charImgCard_dvd (χ : Kˣ →* ℂˣ) : charImgCard F K χ ∣ Fintype.card F - 1 :=
  ⟨charKerCard F K χ, (charImgCard_mul_charKerCard χ).symm⟩

/-- `m = (q - 1) / ℓ`. -/
theorem charKerCard_eq_div (χ : Kˣ →* ℂˣ) :
    charKerCard F K χ = (Fintype.card F - 1) / charImgCard F K χ :=
  Nat.eq_div_of_mul_eq_right (charImgCard_pos χ).ne' (charImgCard_mul_charKerCard χ)

/-- `ℓ = (q - 1) / m`. -/
theorem charImgCard_eq_div (χ : Kˣ →* ℂˣ) :
    charImgCard F K χ = (Fintype.card F - 1) / charKerCard F K χ :=
  Nat.eq_div_of_mul_eq_left (charKerCard_pos χ).ne' (charImgCard_mul_charKerCard χ)

/-- When `q` is odd and `χ(-1) = 1`, the kernel order `m = charKerCard F K χ` is even. -/
theorem even_charKerCard_of_apply_neg_one_eq_one (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hpos : χ (-1) = 1) : Even (charKerCard F K χ) := by
  let H := (χ.comp (Units.map (algebraMap F K : F →* K))).ker
  have hm1_K : Units.map (algebraMap F K : F →* K) (-1 : Fˣ) = (-1 : Kˣ) := by ext; simp
  have hmem : (-1 : Fˣ) ∈ H := by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hm1_K, hpos]
  have hchar : ringChar F ≠ 2 := TauCeti.FiniteField.ringChar_ne_two_of_odd_card
    ((Nat.card_eq_fintype_card (α := F)).symm ▸ hodd)
  have hord2 : orderOf (-1 : Fˣ) = 2 := by
    rw [Units.orderOf_neg_one, ite_eq_right hchar]
  have hdvd : 2 ∣ charKerCard F K χ := by
    rw [← hord2, charKerCard_def]
    have hsub : orderOf (⟨-1, hmem⟩ : H) = orderOf (-1 : Fˣ) :=
      (orderOf_injective H.subtype Subtype.val_injective _).symm
    rw [← hsub]
    exact orderOf_dvd_natCard _
  exact even_iff_two_dvd.mpr hdvd

/-- `2 * ℓ` divides `q ^ 2 - 1` whenever `q` is odd. -/
theorem two_mul_charImgCard_dvd_sq_sub_one (hodd : Odd (Fintype.card F)) (χ : Kˣ →* ℂˣ) :
    2 * charImgCard F K χ ∣ Fintype.card F ^ 2 - 1 := by
  have h1 : 2 ∣ Fintype.card F + 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
  have h2 : charImgCard F K χ ∣ Fintype.card F - 1 := charImgCard_dvd χ
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ hq
  have hprod : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
    zify [hq, hq2]; ring
  rw [← hprod]
  exact mul_dvd_mul h1 h2

end CharacterParamsBase

section CharacterParamsQuadraticFinite

/-- `IsCuspidalChar F K χ` holds if and only if `∃ y ∈ unitCircleSubgroup F K, χ y ≠ 1`. -/
theorem isCuspidalChar_iff_exists_ne_one {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] (χ : Kˣ →* ℂˣ) :
    IsCuspidalChar F K χ ↔ ∃ y ∈ unitCircleSubgroup F K, χ y ≠ 1 := by
  let φ := χ.comp (unitCircleSubgroup F K).subtype
  have : Finite K := Module.finite_of_finite F
  have : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
  rw [isCuspidalChar_def, ne_eq, Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    by_contra! hall
    apply h
    refine ⟨⟨fun a b ↦ ?_⟩, ⟨1⟩⟩
    obtain ⟨⟨y₁, hy₁⟩, ha⟩ := a.2
    obtain ⟨⟨y₂, hy₂⟩, hb⟩ := b.2
    apply Subtype.ext
    rw [← ha, ← hb]
    simp [hall y₁ hy₁, hall y₂ hy₂]
  · rintro ⟨y, hy, hne⟩ ⟨hsub, _⟩
    have heq : (⟨χ y, ⟨⟨y, hy⟩, rfl⟩⟩ : φ.range) = 1 := hsub.elim _ _
    exact hne (congrArg Subtype.val heq)

end CharacterParamsQuadraticFinite

section CharacterParamsQuadratic

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- `IsCuspidalChar F K χ` (`|χ(𝕂¹)| ≠ 1`) holds if and only if `χ ^ q ≠ χ`. -/
theorem isCuspidalChar_iff_pow_card_ne (χ : Kˣ →* ℂˣ) :
    IsCuspidalChar F K χ ↔ χ.comp (powMonoidHom (Fintype.card F)) ≠ χ := by
  rw [isCuspidalChar_iff_exists_ne_one]
  constructor
  · rintro ⟨y, hy, hne⟩ heq
    obtain ⟨w, rfl⟩ := (mem_unitCircleSubgroup_iff_exists_pow_sub_one y).mp hy
    have hq := DFunLike.congr_fun heq w
    simp only [MonoidHom.comp_apply, powMonoidHom_apply] at hq
    have hpow : w ^ (Fintype.card F - 1) * w = w ^ Fintype.card F := by
      rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
    have hmul : χ (w ^ (Fintype.card F - 1)) * χ w = χ w := by
      rw [← map_mul, hpow, hq]
    exact hne (mul_eq_right.mp hmul)
  · intro hne
    by_contra! hall
    apply hne
    ext w
    have hmem : w ^ (Fintype.card F - 1) ∈ unitCircleSubgroup F K :=
      (mem_unitCircleSubgroup_iff_exists_pow_sub_one _).mpr ⟨w, rfl⟩
    have h1 := hall _ hmem
    simp only [MonoidHom.comp_apply, powMonoidHom_apply]
    have hpow : w ^ Fintype.card F = w ^ (Fintype.card F - 1) * w := by
      rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
    rw [hpow, map_mul, h1, one_mul]

/-- If `IsCuspidalChar F K χ` holds and `χ z = 1`, then `cosetOrder F K z < q + 1`, hence
`2 ≤ (q + 1) / cosetOrder F K z`. -/
theorem two_le_div_cosetOrder_of_apply_eq_one {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ)
    {z : Kˣ} (hz : χ z = 1) : 2 ≤ (Fintype.card F + 1) / cosetOrder F K z := by
  have : Finite K := Module.finite_of_finite F
  have hdvd : cosetOrder F K z ∣ Fintype.card F + 1 := cosetOrder_dvd_card_add_one z
  have hpos : 0 < cosetOrder F K z := cosetOrder_pos z
  have hne : cosetOrder F K z ≠ Fintype.card F + 1 := by
    intro heq
    rw [cosetOrder_eq_orderOf_pow_card_sub_one] at heq
    let u : unitCircleSubgroup F K := ⟨z ^ (Fintype.card F - 1),
      (mem_unitCircleSubgroup_iff_exists_pow_sub_one _).mpr ⟨z, rfl⟩⟩
    have hu_ord : orderOf u = Fintype.card F + 1 := by
      have hinj := orderOf_injective (unitCircleSubgroup F K).subtype Subtype.val_injective u
      exact hinj.symm.trans heq
    have htop : Subgroup.zpowers u = ⊤ := Subgroup.eq_top_of_card_eq _ (by
      rw [Nat.card_zpowers, hu_ord, natCard_unitCircleSubgroup])
    obtain ⟨y, hy, hy_ne⟩ := (isCuspidalChar_iff_exists_ne_one χ).mp hχ
    have hmem : (⟨y, hy⟩ : unitCircleSubgroup F K) ∈ Subgroup.zpowers u :=
      htop ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := hmem
    have hy_eq : y = (z ^ (Fintype.card F - 1)) ^ k := by
      simpa [u, SubgroupClass.coe_zpow] using (congrArg Subtype.val hk).symm
    exact hy_ne (by rw [hy_eq, map_zpow, map_pow, hz, one_pow, one_zpow])
  obtain ⟨c, hc⟩ := hdvd
  have hc_ge : 2 ≤ c := by
    rcases c with _ | _ | c
    · omega
    · exfalso; exact hne (by omega)
    · omega
  rw [hc, Nat.mul_div_cancel_left _ hpos]
  exact hc_ge

/-- When `q` is odd and `χ(-1) = -1`, the kernel order `m = charKerCard F K χ` is odd. -/
theorem odd_charKerCard_of_apply_neg_one (hodd : Odd (Fintype.card F)) {χ : Kˣ →* ℂˣ}
    (hneg : χ (-1) = -1) : Odd (charKerCard F K χ) := by
  obtain ⟨_, ε, _, hε, _⟩ := exists_compatible_gens (F := F) (K := K)
  have hord_ε : orderOf ε = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, Nat.card_eq_fintype_card]
  have heven_q1 : Even (Fintype.card F - 1) := by
    obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  have hε_half : ε ^ ((Fintype.card F - 1) / 2) = -1 := by
    have hne : ε ^ ((Fintype.card F - 1) / 2) ≠ 1 := by
      intro h1
      have hdvd : orderOf ε ∣ (Fintype.card F - 1) / 2 := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [hord_ε] at hdvd
      have hge2 : 2 ≤ Fintype.card F - 1 := by
        obtain ⟨k, hk⟩ := hodd
        have hgt := Fintype.one_lt_card (α := F)
        omega
      exact absurd (Nat.le_of_dvd (Nat.div_pos hge2 two_pos) hdvd) (by omega)
    have hsq : (ε ^ ((Fintype.card F - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp heven_q1), ← hord_ε,
        pow_orderOf_eq_one]
    have hsqF : ((ε ^ ((Fintype.card F - 1) / 2) : Fˣ) : F) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
    rcases sq_eq_one_iff.mp hsqF with h1 | hm1
    · exact absurd (Units.ext h1) hne
    · exact Units.ext hm1
  have hm1_K : Units.map (algebraMap F K : F →* K) (-1 : Fˣ) = (-1 : Kˣ) := by ext; simp
  let ℓ := charImgCard F K χ
  let m := charKerCard F K χ
  have hℓm : ℓ * m = Fintype.card F - 1 := charImgCard_mul_charKerCard χ
  have hℓ_even : Even ℓ := even_charImgCard_of_apply_neg_one hneg
  obtain ⟨ℓ', hℓ'⟩ := even_iff_two_dvd.mp hℓ_even
  have hhalf : (Fintype.card F - 1) / 2 = ℓ' * m := by
    rw [← hℓm, hℓ', mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  let z0 := χ (Units.map (algebraMap F K : F →* K) ε)
  have hz0_ord : orderOf z0 = ℓ := by
    let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
    have hrange : ψ.range = Subgroup.zpowers (ψ ε) := by
      apply le_antisymm
      · rintro _ ⟨y, rfl⟩; obtain ⟨k, rfl⟩ := hε y; exact ⟨k, by simp⟩
      · exact Subgroup.zpowers_le.mpr ⟨ε, rfl⟩
    rw [show ℓ = Nat.card ψ.range from rfl, hrange, Nat.card_zpowers]
    rfl
  have hz0_pow : z0 ^ (ℓ' * m) = -1 := by
    rw [← hhalf]
    calc z0 ^ ((Fintype.card F - 1) / 2)
        = χ (Units.map (algebraMap F K : F →* K) (ε ^ ((Fintype.card F - 1) / 2))) := by
          rw [map_pow, map_pow]
      _ = χ (-1) := by rw [hε_half, hm1_K]
      _ = -1 := hneg
  by_contra hm_not_odd
  rw [Nat.not_odd_iff_even] at hm_not_odd
  obtain ⟨m', hm'⟩ := even_iff_two_dvd.mp hm_not_odd
  have hmul : ℓ * m' = ℓ' * m := by
    change ℓ * m' = ℓ' * charKerCard F K χ
    rw [hℓ', hm']
    ring
  have hz0_one : z0 ^ (ℓ' * m) = 1 := by
    rw [← hmul, pow_mul, ← hz0_ord, pow_orderOf_eq_one, one_pow]
  have hne_c : (-1 : ℂˣ) ≠ 1 := by intro h; have := congrArg Units.val h; norm_num at this
  exact hne_c (hz0_pow.symm.trans hz0_one)

/-- Discrete-log divisibility on `Kˣ`: for odd `q`, compatible generators `ω` of `Kˣ` and
`ε = ω ^ (q + 1)` of `Fˣ`, if `2 ∣ ℓ` and `χ(z) ^ o(z F*) = 1`, then `2 * ℓ ∣ log_ω(z)`. -/
theorem two_mul_dvd_cyclicLog_of_pow_cosetOrder_eq_one [Finite K] (hodd : Odd (Fintype.card F))
    {χ : Kˣ →* ℂˣ} (hℓ_even : 2 ∣ charImgCard F K χ)
    {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω)
    {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (hωε : Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1))
    {z : Kˣ} (hz : χ z ^ cosetOrder F K z = 1) :
    2 * charImgCard F K χ ∣ TauCeti.cyclicLog ω hω z := by
  let a := TauCeti.cyclicLog ω hω z
  let d := Nat.gcd a (Fintype.card F + 1)
  have he_eq : cosetOrder F K z = (Fintype.card F + 1) / d := by
    rw [← TauCeti.pow_cyclicLog ω hω z]
    exact cosetOrder_pow_gen hω a
  have hze : z ^ cosetOrder F K z =
      Units.map (algebraMap F K : F →* K) (ε ^ (a / d)) := by
    rw [he_eq]
    conv_lhs => rw [← TauCeti.pow_cyclicLog ω hω z]
    rw [← pow_mul, map_pow, hωε, ← pow_mul]
    congr 1
    calc a * ((Fintype.card F + 1) / d)
        = (a / d * d) * ((Fintype.card F + 1) / d) := by
          rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a _)]
      _ = (Fintype.card F + 1) / d * d * (a / d) := by ring
      _ = (Fintype.card F + 1) * (a / d) := by
          rw [Nat.div_mul_cancel (Nat.gcd_dvd_right a _)]
  have hχ_eq : χ (Units.map (algebraMap F K : F →* K) (ε ^ (a / d))) = 1 := by
    rw [← hze, map_pow, hz]
  have hℓ_dvd : charImgCard F K χ ∣ (a / d) % orderOf ε := by
    rw [← TauCeti.cyclicLog_pow ε hε (a / d)]
    exact (mem_ker_iff_dvd_cyclicLog χ hε _).mp hχ_eq
  have hord_ε : orderOf ε = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, Nat.card_eq_fintype_card]
  have hℓ_dvd_div : charImgCard F K χ ∣ a / d := by
    have h1 : charImgCard F K χ ∣ orderOf ε := hord_ε ▸ charImgCard_dvd χ
    exact (Nat.dvd_mod_iff h1).mp hℓ_dvd
  have h2_div : 2 ∣ a / d := dvd_trans hℓ_even hℓ_dvd_div
  have hd_even : 2 ∣ d := by
    by_contra hd_odd
    have hq1_even : 2 ∣ Fintype.card F + 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
    have hcop : Nat.Coprime (a / d) ((Fintype.card F + 1) / d) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _))
    have h2_right : 2 ∣ (Fintype.card F + 1) / d := by
      have hmul : d * ((Fintype.card F + 1) / d) = Fintype.card F + 1 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right a _)
      have h2m : 2 ∣ d * ((Fintype.card F + 1) / d) := by rw [hmul]; exact hq1_even
      exact (Nat.Prime.dvd_mul Nat.prime_two).mp h2m |>.resolve_left hd_odd
    exact Nat.not_coprime_of_dvd_of_dvd one_lt_two h2_div h2_right hcop
  calc 2 * charImgCard F K χ
      ∣ d * (a / d) := mul_dvd_mul hd_even hℓ_dvd_div
    _ = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a _)

end CharacterParamsQuadratic

end Papers.arxiv_2610_38472
