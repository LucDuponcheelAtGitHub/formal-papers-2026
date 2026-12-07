module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Run Zheng, "Minimum distances of primitive narrow-sense BCH codes via good zero-sets",
arXiv:2609.21994 (v2), https://arxiv.org/abs/2609.21994v2. Original paper copyright (c) 2026 Run
Zheng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2609_21994.SubfieldFamilies

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Second and Third Multiparameter BCH Families Attaining Their Designed Distances

This module formalizes Sections V.2 and V.3 of Run Zheng, *"Minimum distances of primitive
narrow-sense BCH codes via good zero-sets"* (`arXiv:2609.21994v2`):

1. **Second multiparameter family (`hammingMinDist_bchCode_eq_of_pow_add_two_plinearized`,
   `hammingMinDist_bchCode_eq_of_pow_add_two_cases`)**: starting from an $\mathbb{F}_q$-good
   zero-set of cardinality $q^t + 2$ in $\mathbb{F}_{q^l}$ ($1 \le t < l$, $t \mid l$), iterated
   $p$-linearized substitution and $v$-th-power preimage enlargement across $l \mid s \mid h \mid m$
   yield primitive narrow-sense BCH codes of minimum distance
   $\delta = (1 + v((q^t + 2)p^u - 1))p^b - 1$ and its three classical specializations.
2. **Third multiparameter family (`hammingMinDist_bchCode_eq_k_mul_sub_div_add_one`,
   `hammingMinDist_and_finrank_bchCode_eq_k_mul_sub_div_add_one`)**: for $a \mid em$ with
   $g = \gcd(a, e)$ and $1 \le k \le p^g - 2$, combining a $v$-th-power strict $\mathbb{F}_q$-good
   zero-set ($v = (p^a - 1)/(p^g - 1)$) with the shifted inverse construction yields minimum
   distance $\delta = k \frac{p^a - 1}{p^g - 1} + 1$, and when $a = em$ ($g = e$) gives both
   minimum distance $\delta = k \frac{q^m - 1}{q - 1} + 1$ and $\mathbb{F}_q$-dimension
   $(q - k)^m - 1$.

## Main declarations

* `Papers.arxiv_2609_21994.hammingMinDist_bchCode_eq_of_pow_add_two_plinearized`: minimum
  distance `δ = (1 + v * ((q ^ t + 2) * p ^ u - 1)) * p ^ b - 1`.
* `Papers.arxiv_2609_21994.hammingMinDist_bchCode_eq_of_pow_add_two_cases`: three special cases
  `(q ^ t + 2) * p ^ u - 1`, `(q ^ t + 2) * q ^ a - 1`, and `v * (q ^ t + 1)` of the second
  multiparameter family.
* `Papers.arxiv_2609_21994.hammingMinDist_bchCode_eq_k_mul_sub_div_add_one`: minimum distance
  `δ = k * ((p ^ a - 1) / (p ^ g - 1)) + 1` for `a ∣ e * m`, `g = Nat.gcd a e`, `1 ≤ k ≤ p ^ g - 2`.
* `Papers.arxiv_2609_21994.hammingMinDist_and_finrank_bchCode_eq_k_mul_sub_div_add_one`: exact
  minimum distance `δ = k * ((q ^ m - 1) / (q - 1)) + 1` and dimension `(q - k) ^ m - 1`.
* `Papers.arxiv_2609_21994.exists_binary_bch_sixtyThree_nine`,
  `Papers.arxiv_2609_21994.exists_ternary_bch_eight_three_five_exact`: concrete binary
  length-`63` distance-`9` and ternary `[8, 3, 5]_3` BCH witnesses.

## Source correspondence

* `submission_version.tex` (`arXiv:2609.21994v2`):
  * Theorem 7: `hammingMinDist_bchCode_eq_of_pow_add_two_plinearized`.
  * Corollary 3:
    `hammingMinDist_bchCode_eq_of_pow_add_two_cases`
    (with parts `hammingMinDist_bchCode_eq_pow_add_two_mul_prime_pow_sub_one`,
    `hammingMinDist_bchCode_eq_pow_add_two_mul_card_pow_sub_one`,
    `hammingMinDist_bchCode_eq_mul_pow_add_one`).
  * Theorem 8: `hammingMinDist_bchCode_eq_k_mul_sub_div_add_one`.
  * Corollary 4:
    `hammingMinDist_and_finrank_bchCode_eq_k_mul_sub_div_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_21994

open Finset Polynomial InformationTheory

section SubfieldCarrier

private def SubfieldCarrier {F K : Type*} [Field F] [Field K] [Algebra F K]
    (E : IntermediateField F K) : Type _ := E

private instance instFieldSubfieldCarrier {F K : Type*} [Field F] [Field K] [Algebra F K]
    (E : IntermediateField F K) : Field (SubfieldCarrier E) :=
  inferInstanceAs (Field E)

private instance instFiniteSubfieldCarrier {F K : Type*} [Field F] [Field K] [Finite K]
    [Algebra F K] (E : IntermediateField F K) : Finite (SubfieldCarrier E) :=
  Subtype.finite

private instance instAlgebraFSubfieldCarrier {F K : Type*} [Field F] [Field K] [Algebra F K]
    (E : IntermediateField F K) : Algebra F (SubfieldCarrier E) :=
  inferInstanceAs (Algebra F E)

private instance instAlgebraZModSubfieldCarrier {p : ℕ} {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Algebra (ZMod p) F] (E : IntermediateField F K) :
    Algebra (ZMod p) (SubfieldCarrier E) :=
  RingHom.toAlgebra ((algebraMap F (SubfieldCarrier E)).comp (algebraMap (ZMod p) F))

private instance instIsScalarTowerZModSubfieldCarrier {p : ℕ} {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Algebra (ZMod p) F] (E : IntermediateField F K) :
    IsScalarTower (ZMod p) F (SubfieldCarrier E) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private def subfieldCarrierAlgEquiv {F K : Type*} [Field F] [Field K] [Algebra F K]
    (E : IntermediateField F K) : SubfieldCarrier E ≃ₐ[F] E :=
  AlgEquiv.refl

end SubfieldCarrier

/-! ### 1. Second Multiparameter Family (Section V.2) -/

section FamilyTwo

/-- **Second multiparameter family (`δ = (1 + v * ((q ^ t + 2) * p ^ u - 1)) * p ^ b - 1`)**: for a
prime `p`, finite extension `F / ZMod p` of degree `e`, finite extension `K / F` of degree `m`,
divisibility chain `l ∣ s`, `s ∣ h`, `h ∣ m`, positive integer `t` with `t ∣ l` and `t < l`,
positive divisor `v ∣ (q ^ h - 1) / (q ^ s - 1)`, nonnegative integers `u ≤ e * (s - l)` and
`b ≤ e * (m - h)`, and designed distance `2 ≤ δ = (1 + v * ((q ^ t + 2) * p ^ u - 1)) * p ^ b - 1`,
the primitive narrow-sense BCH code `bchCode F α δ` has minimum distance `δ`. -/
theorem hammingMinDist_bchCode_eq_of_pow_add_two_plinearized {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [Algebra F K] [Algebra (ZMod p) F] [Algebra (ZMod p) K]
    {e : ℕ} (he : Module.finrank (ZMod p) F = e)
    {l s h m : ℕ} (hls : l ∣ s) (hsh : s ∣ h) (hhm : h ∣ m) (hm : Module.finrank F K = m)
    {v : ℕ} (hv_pos : 0 < v)
    (hv_dvd : v ∣ (Fintype.card F ^ h - 1) / (Fintype.card F ^ s - 1))
    {t u b : ℕ} (ht_pos : 0 < t) (htl : t ∣ l) (ht_lt : t < l)
    (hu : u ≤ e * (s - l)) (hb : b ≤ e * (m - h))
    {δ : ℕ} (hδ_def : δ = (1 + v * ((Fintype.card F ^ t + 2) * p ^ u - 1)) * p ^ b - 1)
    (hδ2 : 2 ≤ δ)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  classical
  have hsm : s ∣ Module.finrank F K := hm ▸ hsh.trans hhm
  have hlm : l ∣ Module.finrank F K := hm ▸ hls.trans (hsh.trans hhm)
  have hhm' : h ∣ Module.finrank F K := hm ▸ hhm
  let El := IntermediateField.frobeniusPow F K l
  let Es := IntermediateField.frobeniusPow F K s
  let Eh := IntermediateField.frobeniusPow F K h
  have : Finite Eh := Subtype.finite
  let : Fintype Eh := Fintype.ofFinite Eh
  have hEl_finrank : Module.finrank F El = l := IntermediateField.finrank_frobeniusPow_of_dvd hlm
  have hEs_finrank : Module.finrank F (SubfieldCarrier Es) = s :=
    (subfieldCarrierAlgEquiv Es).toLinearEquiv.finrank_eq.trans
      (IntermediateField.finrank_frobeniusPow_of_dvd hsm)
  have hEh_finrank : Module.finrank F Eh = h := IntermediateField.finrank_frobeniusPow_of_dvd hhm'
  have hEh_card : Fintype.card Eh = Fintype.card F ^ h := by
    rw [← Nat.card_eq_fintype_card, IntermediateField.natCard_frobeniusPow_of_dvd hhm',
      Nat.card_eq_fintype_card]
  obtain ⟨A₀_l, hA₀_l_good, hA₀_l_card⟩ :=
    exists_isGoodZeroSet_pow_add_two hEl_finrank ht_pos htl ht_lt
  let ι_ls : El →ₐ[F] SubfieldCarrier Es :=
    (subfieldCarrierAlgEquiv Es).symm.toAlgHom.comp
      (IntermediateField.inclusion (IntermediateField.frobeniusPow_le_of_dvd hls))
  let A₀ : Finset (SubfieldCarrier Es) := A₀_l.image ι_ls
  have hA₀_good : IsGoodZeroSet F A₀ := hA₀_l_good.map ι_ls
  have hA₀_card : A₀.card = Fintype.card F ^ t + 2 :=
    (Finset.card_image_of_injective A₀_l ι_ls.injective).trans hA₀_l_card
  have hA₀_dim :
      Module.finrank (ZMod p) (Submodule.span (ZMod p) (A₀ : Set (SubfieldCarrier Es))) ≤
        e * l := by
    let ElSub : Subalgebra F (SubfieldCarrier Es) :=
      { carrier := Set.range ι_ls
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, ι_ls.map_mul a b⟩
        one_mem' := ⟨1, ι_ls.map_one⟩
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, ι_ls.map_add a b⟩
        zero_mem' := ⟨0, ι_ls.map_zero⟩
        algebraMap_mem' := fun c ↦ ⟨algebraMap F El c, ι_ls.commutes c⟩ }
    let ElMod : Submodule (ZMod p) (SubfieldCarrier Es) :=
      ElSub.toSubmodule.restrictScalars (ZMod p)
    have hsub_le : Submodule.span (ZMod p) (A₀ : Set (SubfieldCarrier Es)) ≤ ElMod := by
      refine Submodule.span_le.mpr fun x hx ↦ ?_
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨y, rfl⟩
    let φ_fun : SubfieldCarrier El → SubfieldCarrier Es :=
      fun y ↦ ι_ls (subfieldCarrierAlgEquiv El y)
    have hφ_add : ∀ a b : SubfieldCarrier El, φ_fun (a + b) = φ_fun a + φ_fun b := fun a b ↦ by
      dsimp only [φ_fun]
      rw [map_add (subfieldCarrierAlgEquiv El), map_add ι_ls]
    have hφ_smul : ∀ (c : ZMod p) (y : SubfieldCarrier El),
        φ_fun (c • y) = c • φ_fun y := fun c y ↦ by
      dsimp only [φ_fun]
      rw [Algebra.smul_def, Algebra.smul_def, map_mul (subfieldCarrierAlgEquiv El), map_mul ι_ls,
        IsScalarTower.algebraMap_apply (ZMod p) F (SubfieldCarrier El), AlgEquiv.commutes,
        ι_ls.commutes, IsScalarTower.algebraMap_apply (ZMod p) F (SubfieldCarrier Es)]
    let φ_ls : SubfieldCarrier El →ₗ[ZMod p] ElMod :=
      { toFun := fun y ↦ ⟨φ_fun y, subfieldCarrierAlgEquiv El y, rfl⟩
        map_add' := fun a b ↦ Subtype.ext (hφ_add a b)
        map_smul' := fun c y ↦ Subtype.ext (hφ_smul c y) }
    have hbij : Function.Bijective φ_ls :=
      ⟨fun a b h ↦ (subfieldCarrierAlgEquiv El).injective
        (ι_ls.injective (congrArg Subtype.val h)),
       fun ⟨_, y, rfl⟩ ↦ ⟨(subfieldCarrierAlgEquiv El).symm y, by simp [φ_ls, φ_fun]⟩⟩
    have hElMod_dim : Module.finrank (ZMod p) ElMod = e * l := by
      have h1 := (LinearEquiv.ofBijective φ_ls hbij).finrank_eq
      have h2 := Module.finrank_mul_finrank (ZMod p) F (SubfieldCarrier El)
      have h3 : Module.finrank F (SubfieldCarrier El) = l :=
        (subfieldCarrierAlgEquiv El).toLinearEquiv.finrank_eq.trans hEl_finrank
      rw [← h1, ← h2, he, h3]
    exact (Submodule.finrank_mono hsub_le).trans_eq hElMod_dim
  have hu' : u ≤ Module.finrank (ZMod p) F * s - e * l := by
    rw [he, ← Nat.mul_sub_left_distrib]
    exact hu
  obtain ⟨Au, hAu_good, hAu_card, _⟩ :=
    exists_isGoodZeroSet_pLinearized_iterate (p := p) hEs_finrank hA₀_good hA₀_dim hu'
  let ι_sh : SubfieldCarrier Es →ₐ[F] Eh :=
    (IntermediateField.inclusion (IntermediateField.frobeniusPow_le_of_dvd hsh)).comp
      (subfieldCarrierAlgEquiv Es).toAlgHom
  let Au' : Finset Eh := Au.image ι_sh
  have hAu'_good : IsGoodZeroSet F Au' := hAu_good.map ι_sh
  have hAu'_card : Au'.card = p ^ u * (Fintype.card F ^ t + 2) :=
    (Finset.card_image_of_injective Au ι_sh.injective).trans (hAu_card.trans (by rw [hA₀_card]))
  have hAu'_mem : ∀ a ∈ Au', a ∈ IntermediateField.frobeniusPow F Eh s := by
    intro a ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha
    rw [IntermediateField.mem_frobeniusPow]
    apply Subtype.ext
    let y' : Es := subfieldCarrierAlgEquiv Es y
    have hy : (y' : K) ^ Nat.card F ^ s = (y' : K) :=
      (IntermediateField.mem_frobeniusPow (K := F) (L := K) (d := s)).mp y'.2
    simpa [ι_sh, y'] using hy
  have hv_dvd' : v ∣ (Fintype.card Eh - 1) / (Fintype.card F ^ s - 1) := by
    rw [hEh_card]
    exact hv_dvd
  have hpow_pre := isGoodZeroSet_pow_preimage hsh hEh_finrank hv_pos hv_dvd' hAu'_mem hAu'_good
  let Aplus : Finset Eh := Finset.univ.filter fun x : Eh ↦ x ^ v ∈ Au'
  have hAplus_good : IsGoodZeroSet F Aplus := hpow_pre.1
  have hAplus_card : Aplus.card = 1 + v * (Au'.card - 1) := hpow_pre.2
  let AplusK : Finset K := Aplus.image Eh.val
  have hAplusK_good : IsGoodZeroSet F AplusK := hAplus_good.map Eh.val
  have hAplusK_card : AplusK.card = 1 + v * ((Fintype.card F ^ t + 2) * p ^ u - 1) := by
    have hinj : Function.Injective (Eh.val : Eh → K) := fun _ _ h ↦ Subtype.ext h
    dsimp only [AplusK]
    rw [Finset.card_image_of_injective Aplus hinj, hAplus_card, hAu'_card,
      mul_comm (Fintype.card F ^ t + 2)]
  have hAplusK_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) (AplusK : Set K)) ≤
      e * h := by
    let EhMod : Submodule (ZMod p) K :=
      (IntermediateField.toSubalgebra Eh).toSubmodule.restrictScalars (ZMod p)
    have hsub_le : Submodule.span (ZMod p) (AplusK : Set K) ≤ EhMod := by
      refine Submodule.span_le.mpr fun x hx ↦ ?_
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.2
    have hEh_ZMod_dim : Module.finrank (ZMod p) Eh = e * h := by
      rw [← he, ← hEh_finrank, Module.finrank_mul_finrank (ZMod p) F Eh]
    have hle := Submodule.finrank_mono hsub_le
    have hEhMod_dim : Module.finrank (ZMod p) EhMod = Module.finrank (ZMod p) Eh := rfl
    exact hle.trans_eq (hEhMod_dim.trans hEh_ZMod_dim)
  have hb' : b ≤ Module.finrank (ZMod p) F * m - e * h := by
    rw [he, ← Nat.mul_sub_left_distrib]
    exact hb
  obtain ⟨Afinal, hAfinal_good, hAfinal_card, _⟩ :=
    exists_isGoodZeroSet_pLinearized_iterate (p := p) hm hAplusK_good hAplusK_dim hb'
  have hAfinal_card_eq : Afinal.card = δ + 1 := by
    rw [hAfinal_card, hAplusK_card, hδ_def, mul_comm _ (p ^ b)]
    have hpos : 1 ≤ p ^ b * (1 + v * ((Fintype.card F ^ t + 2) * p ^ u - 1)) :=
      Nat.mul_pos (pow_pos (Fact.out : Nat.Prime p).pos b) (by omega)
    omega
  have hδn : δ ≤ Fintype.card K - 1 := by
    have hle : Afinal.card ≤ Fintype.card K := Afinal.card_le_univ
    rw [hAfinal_card_eq] at hle
    omega
  exact (hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet hα hδ2 hδn).mpr
    ⟨Afinal, hAfinal_good, hAfinal_card_eq⟩

/-- Primitive narrow-sense BCH codes of designed distance
`δ = (Fintype.card F ^ t + 2) * p ^ u - 1` with `t ∣ l`, `1 ≤ t < l`, `l ∣ m`, and
`u ≤ e * (m - l)` attain their designed distance. -/
theorem hammingMinDist_bchCode_eq_pow_add_two_mul_prime_pow_sub_one {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [Algebra F K] [Algebra (ZMod p) F] [Algebra (ZMod p) K]
    {e : ℕ} (he : Module.finrank (ZMod p) F = e)
    {l m : ℕ} (hlm : l ∣ m) (hm : Module.finrank F K = m)
    {t u : ℕ} (ht_pos : 0 < t) (htl : t ∣ l) (ht_lt : t < l) (hu : u ≤ e * (m - l))
    {δ : ℕ} (hδ_def : δ = (Fintype.card F ^ t + 2) * p ^ u - 1) (hδ2 : 2 ≤ δ)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  have hδ' : δ = (1 + 1 * ((Fintype.card F ^ t + 2) * p ^ u - 1)) * p ^ 0 - 1 := by
    rw [hδ_def, pow_zero, mul_one, one_mul]
    have hpos : 1 ≤ (Fintype.card F ^ t + 2) * p ^ u :=
      Nat.mul_pos (by omega) (pow_pos (Fact.out : Nat.Prime p).pos u)
    omega
  exact hammingMinDist_bchCode_eq_of_pow_add_two_plinearized he hlm dvd_rfl dvd_rfl hm
    one_pos (one_dvd _) ht_pos htl ht_lt hu (by simp) hδ' hδ2 hα

/-- Primitive narrow-sense BCH codes of designed distance
`δ = (Fintype.card F ^ t + 2) * Fintype.card F ^ a - 1` with `t ∣ l`, `1 ≤ t < l`, `l ∣ m`,
and `a ≤ m - l` attain their designed distance. -/
theorem hammingMinDist_bchCode_eq_pow_add_two_mul_card_pow_sub_one
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {l m : ℕ} (hlm : l ∣ m) (hm : Module.finrank F K = m)
    {t a : ℕ} (ht_pos : 0 < t) (htl : t ∣ l) (ht_lt : t < l) (ha : a ≤ m - l)
    {δ : ℕ} (hδ_def : δ = (Fintype.card F ^ t + 2) * Fintype.card F ^ a - 1) (hδ2 : 2 ≤ δ)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  obtain ⟨p, _, _, _, _, hF_card⟩ := exists_char_finrank_eq F K
  set e := Module.finrank (ZMod p) F
  have hue : e * a ≤ e * (m - l) := Nat.mul_le_mul_left e ha
  have hδ' : δ = (Fintype.card F ^ t + 2) * p ^ (e * a) - 1 := by
    rw [hδ_def, hF_card, pow_mul]
  exact hammingMinDist_bchCode_eq_pow_add_two_mul_prime_pow_sub_one rfl hlm hm ht_pos htl ht_lt
    hue hδ' hδ2 hα

/-- Primitive narrow-sense BCH codes of designed distance
`δ = v * (Fintype.card F ^ t + 1)` with `t ∣ l`, `1 ≤ t < l`, `l ∣ m`, and
`0 < v ∣ (Fintype.card F ^ m - 1) / (Fintype.card F ^ l - 1)` attain their designed
distance. -/
theorem hammingMinDist_bchCode_eq_mul_pow_add_one
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {l m : ℕ} (hlm : l ∣ m) (hm : Module.finrank F K = m)
    {t v : ℕ} (ht_pos : 0 < t) (htl : t ∣ l) (ht_lt : t < l) (hv_pos : 0 < v)
    (hv_dvd : v ∣ (Fintype.card F ^ m - 1) / (Fintype.card F ^ l - 1))
    {δ : ℕ} (hδ_def : δ = v * (Fintype.card F ^ t + 1)) (hδ2 : 2 ≤ δ)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  obtain ⟨p, _, _, _, _, _⟩ := exists_char_finrank_eq F K
  have hδ' : δ = (1 + v * ((Fintype.card F ^ t + 2) * p ^ 0 - 1)) * p ^ 0 - 1 := by
    rw [pow_zero, mul_one, mul_one]
    have hq_eq : Fintype.card F ^ t + 2 - 1 = Fintype.card F ^ t + 1 := by omega
    rw [hq_eq, add_comm 1 (v * (Fintype.card F ^ t + 1))]
    simp only [Nat.add_sub_cancel, hδ_def]
  exact hammingMinDist_bchCode_eq_of_pow_add_two_plinearized
    (e := Module.finrank (ZMod p) F) rfl dvd_rfl hlm dvd_rfl hm
    hv_pos hv_dvd ht_pos htl ht_lt (Nat.zero_le _) (Nat.zero_le _) hδ' hδ2 hα

/-- Unified disjunction covering the three special parameter families (`(q ^ t + 2) * p ^ u - 1`,
`(q ^ t + 2) * q ^ a - 1`, and `v * (q ^ t + 1)`) of the second multiparameter BCH
minimum-distance theorem. -/
theorem hammingMinDist_bchCode_eq_of_pow_add_two_cases {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [Algebra F K] [Algebra (ZMod p) F] [Algebra (ZMod p) K]
    {e : ℕ} (he : Module.finrank (ZMod p) F = e)
    {l m : ℕ} (hlm : l ∣ m) (hm : Module.finrank F K = m)
    {t : ℕ} (ht_pos : 0 < t) (htl : t ∣ l) (ht_lt : t < l)
    {δ : ℕ} (hδ2 : 2 ≤ δ)
    (hform :
      (∃ u : ℕ, u ≤ e * (m - l) ∧ δ = (Fintype.card F ^ t + 2) * p ^ u - 1) ∨
      (∃ a : ℕ, a ≤ m - l ∧ δ = (Fintype.card F ^ t + 2) * Fintype.card F ^ a - 1) ∨
      (∃ v : ℕ, 0 < v ∧ v ∣ (Fintype.card F ^ m - 1) / (Fintype.card F ^ l - 1) ∧
        δ = v * (Fintype.card F ^ t + 1)))
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  rcases hform with
    ⟨u, hu, hδ⟩ |
    ⟨a, ha, hδ⟩ |
    ⟨v, hv_pos, hv_dvd, hδ⟩
  · exact hammingMinDist_bchCode_eq_pow_add_two_mul_prime_pow_sub_one he hlm hm ht_pos htl ht_lt
      hu hδ hδ2 hα
  · exact hammingMinDist_bchCode_eq_pow_add_two_mul_card_pow_sub_one hlm hm ht_pos htl ht_lt
      ha hδ hδ2 hα
  · exact hammingMinDist_bchCode_eq_mul_pow_add_one hlm hm ht_pos htl ht_lt hv_pos hv_dvd hδ hδ2 hα

end FamilyTwo

/-! ### 2. Third Multiparameter Family (Section V.3) -/

section FamilyThree

private lemma mem_range_algebraMap_of_pow_prime_pow_eq {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] [Algebra (ZMod p) F]
    {e g : ℕ} (he : Module.finrank (ZMod p) F = e) (hge : g ∣ e)
    {w : K} (hw : w ^ (p ^ g) = w) :
    w ∈ Set.range (algebraMap F K) := by
  let _ := Fintype.ofFinite F
  have hF_card : Fintype.card F = p ^ e := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
      Nat.card_zmod, he]
  obtain ⟨r, hr⟩ := hge
  have he_pos : 0 < e := he ▸ Module.finrank_pos
  have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ he_pos)
  have hw_card : w ^ Fintype.card F = w := by
    rw [hF_card, hr, pow_mul]
    exact pow_pow_eq_self hr_pos hw
  exact mem_range_algebraMap_of_pow_card_eq hw_card

/-- **Third multiparameter family (`δ = k * ((p ^ a - 1) / (p ^ g - 1)) + 1`)**: for a prime `p`,
finite extension `F / ZMod p` of degree `e`, finite extension `K / F` of degree `m`, positive
integer `a ∣ e * m` with `g = Nat.gcd a e`, integer `1 ≤ k ≤ p ^ g - 2`, and designed distance
`2 ≤ δ = k * ((p ^ a - 1) / (p ^ g - 1)) + 1`, the primitive narrow-sense BCH code
`bchCode F α δ` has minimum distance `δ`. -/
theorem hammingMinDist_bchCode_eq_k_mul_sub_div_add_one {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Finite F] [DecidableEq F] [Field K] [Fintype K]
    [Algebra F K] [Algebra (ZMod p) F] [Algebra (ZMod p) K]
    {e : ℕ} (he : Module.finrank (ZMod p) F = e)
    {a m : ℕ} (ha_pos : 0 < a) (hm : Module.finrank F K = m) (ha_dvd : a ∣ e * m)
    {g : ℕ} (hg : g = Nat.gcd a e)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ p ^ g - 2)
    {δ : ℕ} (hδ_def : δ = k * ((p ^ a - 1) / (p ^ g - 1)) + 1) (hδ2 : 2 ≤ δ)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  classical
  have instCharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have htower : IsScalarTower (ZMod p) F K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hK_finrank : Module.finrank (ZMod p) K = e * m := by
    rw [← Module.finrank_mul_finrank (ZMod p) F K, he, hm]
  have ha_dvd' : a ∣ Module.finrank (ZMod p) K := hK_finrank ▸ ha_dvd
  let Ea := IntermediateField.frobeniusPow (ZMod p) K a
  have : Finite Ea := Subtype.finite
  let : Fintype Ea := Fintype.ofFinite Ea
  have hEa_finrank : Module.finrank (ZMod p) Ea = a :=
    IntermediateField.finrank_frobeniusPow_of_dvd ha_dvd'
  have hEa_card : Fintype.card Ea = p ^ a := by
    rw [← Nat.card_eq_fintype_card, IntermediateField.natCard_frobeniusPow_of_dvd ha_dvd',
      Nat.card_zmod]
  have hga : g ∣ a := hg ▸ Nat.gcd_dvd_left a e
  have hge : g ∣ e := hg ▸ Nat.gcd_dvd_right a e
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hga ha_pos
  have hg_dvd_Ea : g ∣ Module.finrank (ZMod p) Ea := hEa_finrank ▸ hga
  let Eg := IntermediateField.frobeniusPow (ZMod p) Ea g
  have : Finite Eg := Subtype.finite
  let : Fintype Eg := Fintype.ofFinite Eg
  have hEg_card : Fintype.card Eg = p ^ g := by
    rw [← Nat.card_eq_fintype_card, IntermediateField.natCard_frobeniusPow_of_dvd hg_dvd_Ea,
      Nat.card_zmod]
  set v : ℕ := (p ^ a - 1) / (p ^ g - 1)
  have hpg3 : 3 ≤ p ^ g := by omega
  have hpg_sub_pos : 0 < p ^ g - 1 := by omega
  have hsub_dvd : p ^ g - 1 ∣ p ^ a - 1 := by
    obtain ⟨s, rfl⟩ := hga
    rw [pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ g) 1 s
  have hv_mul : v * (p ^ g - 1) = p ^ a - 1 := Nat.div_mul_cancel hsub_dvd
  have hpa_pos : 0 < p ^ a - 1 := by
    have hle : p ^ g ≤ p ^ a := Nat.pow_le_pow_right hp_pos (Nat.le_of_dvd ha_pos hga)
    omega
  have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd hpa_pos hsub_dvd) hpg_sub_pos
  have hv_dvd : v ∣ (Nat.card Ea - 1) / (Nat.card Eg - 1) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hEa_card, hEg_card]
  have hp_ndvd_v : ¬ p ∣ v := by
    intro hpv
    have hp_sub : p ∣ p ^ a - 1 := hpv.trans (hv_mul ▸ dvd_mul_right v (p ^ g - 1))
    have hp_pa : p ∣ p ^ a := dvd_pow_self p ha_pos.ne'
    have hadd : (p ^ a - 1) + 1 = p ^ a := Nat.sub_add_cancel (Nat.one_le_pow a p hp_pos)
    exact (Fact.out : Nat.Prime p).not_dvd_one ((Nat.dvd_add_right hp_sub).mp (hadd ▸ hp_pa))
  have hvK_ne : (v : K) ≠ 0 := fun h ↦ hp_ndvd_v ((CharP.cast_eq_zero_iff K p v).mp h)
  let U₀ : Finset Eg := (Finset.univ : Finset Eg).erase 0
  have hU₀_card : U₀.card = p ^ g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hEg_card]
  obtain ⟨Y, hYU₀, hY_card⟩ := Finset.exists_subset_card_eq (by omega : k ≤ U₀.card)
  have hY_ne0 : ∀ γ ∈ Y, γ ≠ 0 := fun γ hγ ↦ (Finset.mem_erase.mp (hYU₀ hγ)).1
  have hsdiff_pos : 0 < (U₀ \ Y).card := by
    rw [Finset.card_sdiff_of_subset hYU₀, hU₀_card, hY_card]
    omega
  obtain ⟨η, hη_mem⟩ := Finset.card_pos.mp hsdiff_pos
  have hηU₀ : η ∈ U₀ := (Finset.mem_sdiff.mp hη_mem).1
  have hηY : η ∉ Y := (Finset.mem_sdiff.mp hη_mem).2
  have hη0 : η ≠ 0 := (Finset.mem_erase.mp hηU₀).1
  have hβ_fib : 0 < (Finset.univ.filter fun x : Ea ↦ x ^ v = (η : Ea)).card := by
    rw [FiniteField.card_roots_X_pow_sub_C Eg hv_pos hv_dvd η.2 (Subtype.coe_injective.ne hη0)]
    exact hv_pos
  obtain ⟨β, hβ_mem⟩ := Finset.card_pos.mp hβ_fib
  have hβ_pow : β ^ v = (η : Ea) := (Finset.mem_filter.mp hβ_mem).2
  let Y_Ea : Finset Ea := Y.image Eg.val
  let S_Ea : Finset Ea := Finset.univ.filter fun x : Ea ↦ x ^ v ∈ Y_Ea
  let A_Ea : Finset Ea := insert 0 S_Ea
  have h0_not_S : (0 : Ea) ∉ S_Ea := by
    simp only [S_Ea, Y_Ea, Finset.mem_filter, Finset.mem_univ, true_and, zero_pow hv_pos.ne',
      Finset.mem_image]
    rintro ⟨γ, hγ, hγ_eq⟩
    exact hY_ne0 γ hγ (Subtype.ext hγ_eq)
  have hS_eq : S_Ea = Y_Ea.biUnion fun α ↦ Finset.univ.filter fun x : Ea ↦ x ^ v = α := by
    ext x
    simp only [S_Ea, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hx ↦ ⟨x ^ v, hx, rfl⟩, fun ⟨_, hα, hx⟩ ↦ hx ▸ hα⟩
  have hS_disj : Set.PairwiseDisjoint (Y_Ea : Set Ea)
      (fun α ↦ Finset.univ.filter fun x : Ea ↦ x ^ v = α) := by
    intro α₁ _ α₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
  have hA_Ea_card : A_Ea.card = δ := by
    have hinj_Y : Function.Injective (Eg.val : Eg → Ea) := fun _ _ h ↦ Subtype.ext h
    rw [Finset.card_insert_of_notMem h0_not_S, hS_eq, Finset.card_biUnion hS_disj]
    have hsum : ∑ α ∈ Y_Ea, (Finset.univ.filter fun x : Ea ↦ x ^ v = α).card =
        ∑ _α ∈ Y_Ea, v := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hα
      exact FiniteField.card_roots_X_pow_sub_C Eg hv_pos hv_dvd γ.2
        (Subtype.coe_injective.ne (hY_ne0 γ hγ))
    rw [hsum, Finset.sum_const, smul_eq_mul,
      Finset.card_image_of_injective Y hinj_Y, hY_card]
    exact hδ_def.symm
  let ι_Ea : Ea →ₐ[ZMod p] K := Ea.val
  let A_K : Finset K := A_Ea.image ι_Ea
  have hA_K_card : A_K.card = δ :=
    (Finset.card_image_of_injective A_Ea ι_Ea.injective).trans hA_Ea_card
  have hEg_pow : ∀ γ : Eg, (((γ : Ea) : K)) ^ (p ^ g) = ((γ : Ea) : K) := fun γ ↦ by
    have h1 : (γ : Ea) ^ (p ^ g) = (γ : Ea) := by
      have hmem := (IntermediateField.mem_frobeniusPow (K := ZMod p) (L := Ea) (d := g)).mp γ.2
      rwa [Nat.card_zmod] at hmem
    exact (map_pow Ea.val (γ : Ea) (p ^ g)).symm.trans (congrArg Ea.val h1)
  let Q : K[X] := ∏ γ ∈ Y, (X ^ v - C (((γ : Ea) : K)))
  let P : K[X] := X * Q
  have hQ_monic : Q.Monic :=
    monic_prod_of_monic Y _ fun γ _ ↦ monic_X_pow_sub_C (((γ : Ea) : K)) hv_pos.ne'
  have hPA_K : Polynomial.vanishingPoly A_K = P := by
    have hP_monic : P.Monic := monic_X.mul hQ_monic
    have hQ_deg : Q.natDegree = k * v := by
      rw [natDegree_prod_of_monic Y _ fun γ _ ↦ monic_X_pow_sub_C (((γ : Ea) : K)) hv_pos.ne']
      have hsum : ∑ γ ∈ Y, (X ^ v - C (((γ : Ea) : K))).natDegree = ∑ _γ ∈ Y, v :=
        Finset.sum_congr rfl fun γ _ ↦ natDegree_X_pow_sub_C (n := v) (a := (((γ : Ea) : K)))
      rw [hsum, Finset.sum_const, smul_eq_mul, hY_card]
    have hP_deg : P.natDegree = A_K.card := by
      rw [natDegree_mul X_ne_zero hQ_monic.ne_zero, natDegree_X, hQ_deg, hA_K_card, add_comm,
        ← hδ_def]
    have hP_roots : ∀ x ∈ A_K, P.eval x = 0 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · simp [P]
      · obtain ⟨γ, hγ, hγ_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hyS).2
        have hevQ : Q.eval (ι_Ea y) = 0 := by
          simp only [Q, eval_prod]
          refine Finset.prod_eq_zero hγ ?_
          have hγ_coe : ι_Ea (Eg.val γ) = ((γ : Ea) : K) := rfl
          simp only [eval_sub, eval_pow, eval_X, eval_C, ← map_pow, ← hγ_eq, hγ_coe, sub_self]
        simp [P, hevQ]
    exact (Polynomial.vanishingPoly_eq_of_monic_of_roots hP_monic hP_deg hP_roots).symm
  have hA_K_strict : IsStrictGoodZeroSet F A_K := by
    have h0A_K : (0 : K) ∈ A_K := Finset.mem_image.mpr ⟨0, Finset.mem_insert_self 0 S_Ea, rfl⟩
    refine ⟨h0A_K, fun x hx ↦ ?_⟩
    have hPA_deriv : P.derivative = Q + X * Q.derivative := by
      simp only [P, derivative_mul, derivative_X, one_mul]
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · have hprod_pow : (∏ γ ∈ Y, (0 ^ v - (((γ : Ea) : K)))) ^ (p ^ g) =
          ∏ γ ∈ Y, (0 ^ v - (((γ : Ea) : K))) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun γ _ ↦ ?_
        rw [zero_pow hv_pos.ne', zero_sub]
        exact hEg_pow (-γ)
      obtain ⟨c, hc⟩ := mem_range_algebraMap_of_pow_prime_pow_eq he hge hprod_pow
      have hderiv0 : (Polynomial.vanishingPoly A_K).derivative.eval (ι_Ea 0) =
          algebraMap F K c := by
        have hι0 : ι_Ea 0 = 0 := map_zero ι_Ea
        rw [hPA_K, hPA_deriv, hι0, eval_add, eval_mul, eval_X, zero_mul, add_zero]
        simp only [Q, eval_prod, eval_sub, eval_pow, eval_X, eval_C]
        exact hc.symm
      have hc0 : c ≠ 0 := by
        intro hc0
        rw [hc0, map_zero] at hderiv0
        exact Polynomial.derivative_vanishingPoly_eval_ne_zero h0A_K (by simpa using hderiv0)
      exact ⟨c, hc0, hderiv0⟩
    · obtain ⟨γ₀, hγ₀, hγ₀_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hyS).2
      let Q₀ : K[X] := ∏ γ ∈ Y.erase γ₀, (X ^ v - C (((γ : Ea) : K)))
      have hQ_split : Q = (X ^ v - C (((γ₀ : Ea) : K))) * Q₀ := by
        dsimp only [Q, Q₀]
        rw [← Finset.mul_prod_erase Y (fun γ ↦ X ^ v - C (((γ : Ea) : K))) hγ₀]
      have hγ₀_coe : ι_Ea (Eg.val γ₀) = ((γ₀ : Ea) : K) := rfl
      have hfac0 : (X ^ v - C (((γ₀ : Ea) : K))).eval (ι_Ea y) = 0 := by
        simp only [eval_sub, eval_pow, eval_X, eval_C, ← map_pow, ← hγ₀_eq, hγ₀_coe, sub_self]
      have hQ_ev0 : Q.eval (ι_Ea y) = 0 := by
        rw [hQ_split, eval_mul, hfac0, zero_mul]
      have hQ_deriv_ev : Q.derivative.eval (ι_Ea y) =
          (v : K) * (ι_Ea y) ^ (v - 1) * Q₀.eval (ι_Ea y) := by
        rw [hQ_split, derivative_mul, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
          eval_add, eval_mul, eval_mul, eval_C, eval_pow, eval_X, eval_mul, hfac0, zero_mul,
          add_zero]
      have hy_pow_eq : (ι_Ea y) ^ v = ((γ₀ : Ea) : K) := by
        rw [← map_pow, ← hγ₀_eq, hγ₀_coe]
      have hy_v : ι_Ea y * (ι_Ea y) ^ (v - 1) = (ι_Ea y) ^ v := by
        rw [← pow_succ', Nat.sub_add_cancel hv_pos]
      have hPA_ev : (Polynomial.vanishingPoly A_K).derivative.eval (ι_Ea y) =
          (v : K) * ((γ₀ : Ea) : K) *
            ∏ γ ∈ Y.erase γ₀, (((γ₀ : Ea) : K) - ((γ : Ea) : K)) := by
        rw [hPA_K, hPA_deriv, eval_add, hQ_ev0, zero_add, eval_mul, eval_X, hQ_deriv_ev]
        have hQ₀_ev : Q₀.eval (ι_Ea y) =
            ∏ γ ∈ Y.erase γ₀, (((γ₀ : Ea) : K) - ((γ : Ea) : K)) := by
          simp only [Q₀, eval_prod]
          refine Finset.prod_congr rfl fun γ _ ↦ ?_
          simp only [eval_sub, eval_pow, eval_X, eval_C, hy_pow_eq]
        rw [hQ₀_ev]
        calc
          ι_Ea y * ((v : K) * (ι_Ea y) ^ (v - 1) *
              ∏ γ ∈ Y.erase γ₀, (((γ₀ : Ea) : K) - ((γ : Ea) : K)))
              = (v : K) * (ι_Ea y * (ι_Ea y) ^ (v - 1)) *
                  ∏ γ ∈ Y.erase γ₀, (((γ₀ : Ea) : K) - ((γ : Ea) : K)) := by ring
          _ = (v : K) * ((γ₀ : Ea) : K) *
                ∏ γ ∈ Y.erase γ₀, (((γ₀ : Ea) : K) - ((γ : Ea) : K)) := by rw [hy_v, hy_pow_eq]
      have hv_pow : (v : K) ^ (p ^ g) = (v : K) := by
        have hvp : (v : K) ^ p = (v : K) := by
          rw [← map_natCast (algebraMap (ZMod p) K) v, ← map_pow, ZMod.pow_card]
        exact pow_pow_eq_self hg_pos hvp
      have hprod_pow : ((Polynomial.vanishingPoly A_K).derivative.eval (ι_Ea y)) ^ (p ^ g) =
          (Polynomial.vanishingPoly A_K).derivative.eval (ι_Ea y) := by
        rw [hPA_ev, mul_pow, mul_pow, hv_pow, hEg_pow γ₀, ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun γ _ ↦ hEg_pow (γ₀ - γ)
      obtain ⟨c, hc⟩ := mem_range_algebraMap_of_pow_prime_pow_eq he hge hprod_pow
      have hc0 : c ≠ 0 := by
        intro hc0
        rw [hc0, map_zero] at hc
        exact Polynomial.derivative_vanishingPoly_eval_ne_zero hx hc.symm
      exact ⟨c, hc0, hc.symm⟩
  let β_K : K := ι_Ea β
  have hβ_not : β_K ∉ A_K := by
    intro hmem
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem
    have hyβ : y = β := ι_Ea.injective hy_eq
    subst hyβ
    rcases Finset.mem_insert.mp hy with h0 | hyS
    · have h0' : (η : Ea) = 0 := by rw [← hβ_pow, h0, zero_pow hv_pos.ne']
      exact hη0 (Subtype.ext h0')
    · obtain ⟨γ, hγY, hγ_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hyS).2
      have hηγ : η = γ := Subtype.ext (hβ_pow.symm.trans hγ_eq.symm)
      exact hηY (hηγ ▸ hγY)
  have hpow_cond : ∀ z ∈ A_K,
      ∃ c : F, c ≠ 0 ∧ (z - β_K) ^ (A_K.card - 1) = algebraMap F K c := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
    have hsub_ne : y - β ≠ 0 := fun h ↦ hβ_not (by
      have h1 : ι_Ea y = β_K := congrArg ι_Ea (sub_eq_zero.mp h)
      rwa [← h1])
    have hu_pow : (y - β) ^ (p ^ a - 1) = 1 := by
      have hu : (Units.mk0 (y - β) hsub_ne) ^ (p ^ a - 1) = 1 := by
        rw [← hEa_card, ← Fintype.card_units]
        exact pow_card_eq_one
      exact congrArg Units.val hu
    have hyv_pg : ((y - β) ^ v) ^ (p ^ g) = (y - β) ^ v := by
      have h1 : ((y - β) ^ v) ^ (p ^ g - 1) = 1 := by
        rw [← pow_mul, hv_mul, hu_pow]
      have hpg_eq : p ^ g = (p ^ g - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p ^ g)).symm
      conv_lhs => rw [hpg_eq, pow_succ, h1, one_mul]
    have hcard_sub : A_K.card - 1 = k * v := by omega
    have hpow_pg : ((ι_Ea y - β_K) ^ (A_K.card - 1)) ^ (p ^ g) =
        (ι_Ea y - β_K) ^ (A_K.card - 1) := by
      rw [hcard_sub, mul_comm k v, pow_mul, pow_right_comm]
      have hsub_map : ι_Ea y - β_K = ι_Ea (y - β) := (map_sub ι_Ea y β).symm
      rw [hsub_map, ← map_pow, ← map_pow, hyv_pg]
    obtain ⟨c, hc⟩ := mem_range_algebraMap_of_pow_prime_pow_eq he hge hpow_pg
    have hc0 : c ≠ 0 := by
      intro hc0
      rw [hc0, map_zero] at hc
      have hne : (ι_Ea y - β_K) ^ (A_K.card - 1) ≠ 0 :=
        pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hβ_not (h ▸ hz))
      exact hne hc.symm
    exact ⟨c, hc0, hc.symm⟩
  have hshift := isGoodZeroSet_shiftedInv hA_K_strict hβ_not hpow_cond
  set Aplus := insert 0 (A_K.image fun z ↦ (z - β_K)⁻¹)
  have hAplus_card : Aplus.card = δ + 1 := hshift.2.trans (congrArg (· + 1) hA_K_card)
  have hδn : δ ≤ Fintype.card K - 1 := by
    have hle : Aplus.card ≤ Fintype.card K := Aplus.card_le_univ
    rw [hAplus_card] at hle
    omega
  exact (hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet hα hδ2 hδn).mpr
    ⟨Aplus, hshift.1, hAplus_card⟩

/-- **Minimum distance and dimension for `δ = k * ((q ^ m - 1) / (q - 1)) + 1`**: for any
finite field `F` with `q = Fintype.card F`, any finite extension `K / F` of degree `m`, any
integer `1 ≤ k ≤ q - 2`, and designed distance `δ = k * ((q ^ m - 1) / (q - 1)) + 1`, the
primitive narrow-sense BCH code `bchCode F α δ` has minimum distance `δ` and `F`-dimension
`(q - k) ^ m - 1`. -/
theorem hammingMinDist_and_finrank_bchCode_eq_k_mul_sub_div_add_one
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {m : ℕ} (hm : Module.finrank F K = m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ Fintype.card F - 2)
    {δ : ℕ} (hδ_def : δ = k * ((Fintype.card F ^ m - 1) / (Fintype.card F - 1)) + 1)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ ∧
      Module.finrank F (bchCode F α δ) = (Fintype.card F - k) ^ m - 1 := by
  obtain ⟨p, _, _, _, he_pos, hF_card⟩ := exists_char_finrank_eq F K
  set e := Module.finrank (ZMod p) F
  have hm_pos : 0 < m := hm ▸ Module.finrank_pos
  have hK_card : Fintype.card K = Fintype.card F ^ m := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K), hm]
  have hq3 : 3 ≤ Fintype.card F := by omega
  have hq1_pos : 0 < Fintype.card F - 1 := by omega
  have hqm_le : Fintype.card F - 1 ≤ Fintype.card F ^ m - 1 := by
    have hle : Fintype.card F ^ 1 ≤ Fintype.card F ^ m :=
      Nat.pow_le_pow_right Fintype.card_pos hm_pos
    rw [pow_one] at hle
    omega
  have hdiv_pos : 0 < (Fintype.card F ^ m - 1) / (Fintype.card F - 1) :=
    Nat.div_pos hqm_le hq1_pos
  have hδ2 : 2 ≤ δ := by
    rw [hδ_def]
    exact Nat.succ_le_succ (Nat.mul_pos hk1 hdiv_pos)
  have hem_pos : 0 < e * m := Nat.mul_pos he_pos hm_pos
  have hg : e = Nat.gcd (e * m) e := (Nat.gcd_eq_right (dvd_mul_right e m)).symm
  have hδ_prime : δ = k * ((p ^ (e * m) - 1) / (p ^ e - 1)) + 1 := by
    rw [hδ_def, hF_card, pow_mul]
  have hdist : (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ :=
    hammingMinDist_bchCode_eq_k_mul_sub_div_add_one rfl hem_pos hm dvd_rfl hg
      hk1 (hF_card ▸ hkq) hδ_prime hδ2 hα
  have hdim : Module.finrank F (bchCode F α δ) = (Fintype.card F - k) ^ m - 1 := by
    have hδ_K : δ = k * ((Fintype.card K - 1) / (Fintype.card F - 1)) + 1 := by
      rw [hδ_def, hK_card]
    rw [hδ_K]
    exact finrank_bchCode_mul_add_one hm hm_pos hα hk1 hkq
  exact ⟨hdist, hdim⟩

end FamilyThree

section Witnesses

/-- Concrete binary primitive narrow-sense BCH code of length `63` (`GaloisField 2 6`) attaining
minimum distance `9` via `(l, s, h, t, u, b, v) = (2, 2, 6, 1, 0, 0, 3)`. -/
theorem exists_binary_bch_sixtyThree_nine :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (α : K), Fintype.card K = 64 ∧ IsPrimitiveRoot α 63 ∧
      (bchCode (ZMod 2) α 9 : Set (Fin (Fintype.card K - 1) → ZMod 2)).hammingMinDist = 9 := by
  let instFin := Fintype.ofFinite (GaloisField 2 6)
  set K := GaloisField 2 6
  have h6 : (6 : ℕ) ≠ 0 := by decide
  have hK_card : Fintype.card K = 64 :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card 2 6 h6)
  have hm : Module.finrank (ZMod 2) K = 6 := by dsimp only [K]; exact GaloisField.finrank 2 h6
  have he : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
  obtain ⟨α, hα⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := K)
    (by rw [Nat.card_eq_fintype_card])
  have hα63 : IsPrimitiveRoot α 63 := by rwa [hK_card] at hα
  have hdist : (bchCode (ZMod 2) α 9 :
      Set (Fin (Fintype.card K - 1) → ZMod 2)).hammingMinDist = 9 :=
    hammingMinDist_bchCode_eq_of_pow_add_two_plinearized (p := 2) (F := ZMod 2) (K := K) he
      (l := 2) (s := 2) (h := 6) (m := 6) (by decide) (by decide) (by decide) hm
      (v := 3) (by decide) (by rw [ZMod.card]; decide)
      (t := 1) (u := 0) (b := 0) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by rw [ZMod.card]; decide) (by decide) hα
  exact ⟨K, inferInstance, inferInstance, inferInstance, α, hK_card, hα63, hdist⟩

/-- Concrete ternary `[8, 3, 5]_3` primitive narrow-sense BCH code (`GaloisField 3 2`, `m = 2`,
`k = 1`, `δ = 5`) with exact minimum distance `5` and exact `ZMod 3`-dimension `3`. -/
theorem exists_ternary_bch_eight_three_five_exact :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 3) K)
      (α : K), Fintype.card K = 9 ∧ IsPrimitiveRoot α 8 ∧
      (bchCode (ZMod 3) α 5 : Set (Fin (Fintype.card K - 1) → ZMod 3)).hammingMinDist = 5 ∧
      Module.finrank (ZMod 3) (bchCode (ZMod 3) α 5) = 3 := by
  let instFin := Fintype.ofFinite (GaloisField 3 2)
  set K := GaloisField 3 2
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have hK_card : Fintype.card K = 9 :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card 3 2 h2)
  have hm : Module.finrank (ZMod 3) K = 2 := by dsimp only [K]; exact GaloisField.finrank 3 h2
  obtain ⟨α, hα⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := K)
    (by rw [Nat.card_eq_fintype_card])
  have hα8 : IsPrimitiveRoot α 8 := by rwa [hK_card] at hα
  obtain ⟨hdist, hdim⟩ := hammingMinDist_and_finrank_bchCode_eq_k_mul_sub_div_add_one
    (F := ZMod 3) (K := K) hm (k := 1) (by decide) (by rw [ZMod.card])
    (δ := 5) (by rw [ZMod.card]; decide) hα
  rw [ZMod.card] at hdim
  exact ⟨K, inferInstance, inferInstance, inferInstance, α, hK_card, hα8, hdist, hdim⟩

end Witnesses

end Papers.arxiv_2609_21994
