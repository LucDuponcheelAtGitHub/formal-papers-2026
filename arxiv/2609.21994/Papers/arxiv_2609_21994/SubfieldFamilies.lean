module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Run Zheng, "Minimum distances of primitive narrow-sense BCH codes via good zero-sets",
arXiv:2609.21994 (v2), https://arxiv.org/abs/2609.21994v2. Original paper copyright (c) 2026 Run
Zheng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2609_21994.Constructions
public import Papers.arxiv_2609_21994.LinearizedConstruction

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# First Multiparameter BCH Family and Subfield Power-Plus-One Distance

This module formalizes Section V.1 and Lemma 5 of Section V.2 (together with the Appendix proof of
Lemma 4) of Run Zheng, *"Minimum distances of primitive narrow-sense BCH codes via good zero-sets"*
(`arXiv:2609.21994v2`):

1. **Base-field strict $\mathbb{F}_q$-good zero-sets
   (`exists_isStrictGoodZeroSet_finrank_le_clog`)**: for every `1 ≤ t ≤ q`, there exists a strict
   $\mathbb{F}_q$-good zero-set `A ⊆ F` of cardinality `t` whose $\mathbb{F}_p$-linear span has
   dimension at most `Nat.clog p t`.
2. **First multiparameter family (`hammingMinDist_bchCode_eq_of_plinearized_pow`,
   `hammingMinDist_bchCode_eq_of_special_form`)**: for `q = p ^ e`, `s ∣ h`, `h ∣ m`,
   `v ∣ (q ^ h - 1) / (q ^ s - 1)`, `1 ≤ t ≤ q`, `u ≤ e * s - Nat.clog p t`, and
   `b ≤ e * (m - h)`, the primitive narrow-sense BCH code of designed distance
   `δ = (1 + v * (t * p ^ u - 1)) * p ^ b - 1` has minimum distance `δ`, recovering the four
   classical specializations `t * p ^ u - 1`, `t * q ^ a - 1`, `k * v`, and `q ^ a + 1`
   (`2 * a ∣ m`).
3. **Subfield-degree-plus-one distance (`hammingMinDist_bchCode_eq_pow_add_one`,
   `exists_isGoodZeroSet_pow_add_two`)**: a self-contained proof that
   `d(C_{(q, m, q^t + 1)}) = q^t + 1` whenever `0 < t`, `t ∣ m`, and `t < m`, producing an
   $\mathbb{F}_q$-good zero-set of cardinality `q^t + 2`.

## Main declarations

* `Papers.arxiv_2609_21994.exists_isStrictGoodZeroSet_finrank_le_clog`: existence of a strict
  `F`-good zero-set in `F` of size `t` and `ZMod p`-span dimension `≤ Nat.clog p t`.
* `Papers.arxiv_2609_21994.hammingMinDist_bchCode_eq_of_plinearized_pow`: minimum distance
  `δ = (1 + v * (t * p ^ u - 1)) * p ^ b - 1`.
* `Papers.arxiv_2609_21994.hammingMinDist_bchCode_eq_of_special_form`: four classical special
  cases of the first family.
* `Papers.arxiv_2609_21994.exists_isGoodZeroSet_pow_add_two`: existence of an `F`-good zero-set
  of cardinality `Fintype.card F ^ t + 2` when `0 < t`, `t ∣ m`, and `t < m`.
* `Papers.arxiv_2609_21994.hammingMinDist_bchCode_eq_pow_add_one`: minimum distance `q ^ t + 1`
  for `0 < t`, `t ∣ m` with `t < m`.
* `Papers.arxiv_2609_21994.exists_binary_bch_fifteen_five`: concrete binary length-`15`,
  distance-`5` BCH witness and size-`6` `ZMod 2`-good zero-set over `GaloisField 2 4`.

## Source correspondence

* `submission_version.tex` (`arXiv:2609.21994v2`):
  * Lemma 4: `exists_isStrictGoodZeroSet_finrank_le_clog`.
  * Theorem 6: `hammingMinDist_bchCode_eq_of_plinearized_pow`.
  * Corollary 2: `hammingMinDist_bchCode_eq_of_special_form`
    (with parts `hammingMinDist_bchCode_eq_mul_prime_pow_sub_one`,
    `hammingMinDist_bchCode_eq_mul_card_pow_sub_one`,
    `hammingMinDist_bchCode_eq_mul_of_dvd_geom_sum`,
    `hammingMinDist_bchCode_eq_card_pow_add_one_of_two_mul_dvd`).
  * Lemma 5: `hammingMinDist_bchCode_eq_pow_add_one`.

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

section BaseStrictSet

/-- For any finite field `F` of characteristic `p` (`p` prime) and any integer `t` with
`1 ≤ t ≤ Fintype.card F`, there exists a strict `F`-good zero-set `A : Finset F` with `A.card = t`
and `Module.finrank (ZMod p) (Submodule.span (ZMod p) (A : Set F)) ≤ Nat.clog p t`. -/
theorem exists_isStrictGoodZeroSet_finrank_le_clog (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    {t : ℕ} (ht1 : 1 ≤ t) (htq : t ≤ Fintype.card F) :
    ∃ A : Finset F, IsStrictGoodZeroSet F A ∧ A.card = t ∧
      Module.finrank (ZMod p) (Submodule.span (ZMod p) (A : Set F)) ≤ Nat.clog p t := by
  classical
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  set d := Nat.clog p t
  set e := Module.finrank (ZMod p) F
  have hF_card : Fintype.card F = p ^ e := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
      Nat.card_zmod]
  have hde : d ≤ e := by
    dsimp only [d]
    rw [Nat.clog_le_iff_le_pow hp1, ← hF_card]
    exact htq
  let b := Module.finBasis (ZMod p) F
  let U : Submodule (ZMod p) F :=
    Submodule.span (ZMod p) (Set.range fun i : Fin d ↦ b (Fin.castLE hde i))
  have hli : LinearIndependent (ZMod p) (fun i : Fin d ↦ b (Fin.castLE hde i)) :=
    b.linearIndependent.comp (Fin.castLE hde) (Fin.castLE_injective hde)
  have hU_dim : Module.finrank (ZMod p) U = d := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have : Finite U := Subtype.finite
  let instFintypeU : Fintype U := Fintype.ofFinite U
  have hU_card : Fintype.card U = p ^ d := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := U),
      Nat.card_zmod, hU_dim]
  have htU : t ≤ Fintype.card U := by
    rw [hU_card]
    exact Nat.le_pow_clog hp1 t
  let Ufin : Finset F := (Finset.univ : Finset U).map ⟨Subtype.val, Subtype.val_injective⟩
  have hUfin_card : t ≤ Ufin.card := by
    rw [Finset.card_map, Finset.card_univ]
    exact htU
  have h0U : (0 : F) ∈ Ufin :=
    Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  have herase_card : t - 1 ≤ (Ufin.erase 0).card := by
    rw [Finset.card_erase_of_mem h0U]
    omega
  obtain ⟨B, hBU, hBcard⟩ := Finset.exists_subset_card_eq herase_card
  have h0B : (0 : F) ∉ B := fun h ↦ (Finset.mem_erase.mp (hBU h)).1 rfl
  let A : Finset F := insert 0 B
  have h0A : (0 : F) ∈ A := Finset.mem_insert_self 0 B
  have hA_card : A.card = t := by
    rw [Finset.card_insert_of_notMem h0B, hBcard]
    omega
  have hAU : (A : Set F) ⊆ (U : Set F) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_insert] at hx
    rcases hx with rfl | hxB
    · exact U.zero_mem
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_of_mem_erase (hBU hxB))
      exact y.2
  have hA_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) (A : Set F)) ≤ d :=
    (Submodule.finrank_mono (Submodule.span_le.mpr hAU)).trans_eq hU_dim
  have hA_strict : IsStrictGoodZeroSet F A :=
    ⟨h0A, fun a ha ↦ ⟨(Polynomial.vanishingPoly A).derivative.eval a,
      Polynomial.derivative_vanishingPoly_eval_ne_zero ha, rfl⟩⟩
  exact ⟨A, hA_strict, hA_card, hA_dim⟩

end BaseStrictSet

section FamilyOne

/-- **First multiparameter family (`δ = (1 + v * (t * p ^ u - 1)) * p ^ b - 1`)**: for a prime
`p`, finite extension `F / ZMod p` of degree `e`, finite extension `K / F` of degree `m`,
divisibility chain `s ∣ h` and `h ∣ m`, positive divisor `v ∣ (q ^ h - 1) / (q ^ s - 1)`,
integers `1 ≤ t ≤ Fintype.card F`, `u ≤ e * s - Nat.clog p t`, `b ≤ e * (m - h)`, and designed
distance `2 ≤ δ = (1 + v * (t * p ^ u - 1)) * p ^ b - 1`, the primitive narrow-sense BCH code
`bchCode F α δ` has minimum Hamming distance equal to `δ`. -/
theorem hammingMinDist_bchCode_eq_of_plinearized_pow {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [Algebra F K] [Algebra (ZMod p) F] [Algebra (ZMod p) K]
    {e : ℕ} (he : Module.finrank (ZMod p) F = e)
    {s h m : ℕ} (hsh : s ∣ h) (hhm : h ∣ m) (hm : Module.finrank F K = m)
    {v : ℕ} (hv_pos : 0 < v)
    (hv_dvd : v ∣ (Fintype.card F ^ h - 1) / (Fintype.card F ^ s - 1))
    {t u b : ℕ} (ht1 : 1 ≤ t) (htq : t ≤ Fintype.card F)
    (hu : u ≤ e * s - Nat.clog p t) (hb : b ≤ e * (m - h))
    {δ : ℕ} (hδ_def : δ = (1 + v * (t * p ^ u - 1)) * p ^ b - 1) (hδ2 : 2 ≤ δ)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  let _ := Classical.decEq K
  have hsm : s ∣ Module.finrank F K := hm ▸ hsh.trans hhm
  have hhm' : h ∣ Module.finrank F K := hm ▸ hhm
  let Es := IntermediateField.frobeniusPow F K s
  let Eh := IntermediateField.frobeniusPow F K h
  let : DecidableEq (SubfieldCarrier Es) := Classical.decEq _
  have : Finite Eh := Subtype.finite
  let : Fintype Eh := Fintype.ofFinite Eh
  have hEs_finrank : Module.finrank F (SubfieldCarrier Es) = s :=
    (subfieldCarrierAlgEquiv Es).toLinearEquiv.finrank_eq.trans
      (IntermediateField.finrank_frobeniusPow_of_dvd hsm)
  have hEh_finrank : Module.finrank F Eh = h := IntermediateField.finrank_frobeniusPow_of_dvd hhm'
  have hEh_card : Fintype.card Eh = Fintype.card F ^ h := by
    rw [← Nat.card_eq_fintype_card, IntermediateField.natCard_frobeniusPow_of_dvd hhm',
      Nat.card_eq_fintype_card]
  obtain ⟨A₀_F, hA₀_strict, hA₀_card, hA₀_dim⟩ :=
    exists_isStrictGoodZeroSet_finrank_le_clog p ht1 htq
  let ι_Es : F →ₐ[F] SubfieldCarrier Es := Algebra.ofId F (SubfieldCarrier Es)
  let A₀ : Finset (SubfieldCarrier Es) := A₀_F.image ι_Es
  have hA₀_good : IsGoodZeroSet F A₀ := (hA₀_strict.map ι_Es).isGoodZeroSet
  have hA₀_Es_card : A₀.card = t :=
    (Finset.card_image_of_injective A₀_F ι_Es.injective).trans hA₀_card
  have hA₀_Es_dim :
      Module.finrank (ZMod p) (Submodule.span (ZMod p) (A₀ : Set (SubfieldCarrier Es))) ≤
        Nat.clog p t := by
    let φ₀ : F →ₗ[ZMod p] SubfieldCarrier Es :=
      { toFun := ι_Es
        map_add' := fun x y ↦ map_add ι_Es x y
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
          rfl }
    have hspan_eq : Submodule.span (ZMod p) (A₀ : Set (SubfieldCarrier Es)) =
        Submodule.map φ₀ (Submodule.span (ZMod p) (A₀_F : Set F)) := by
      have hset : (A₀ : Set (SubfieldCarrier Es)) = φ₀ '' (A₀_F : Set F) := by
        ext y
        simp [A₀, φ₀]
      rw [hset, Submodule.map_span]
    rw [hspan_eq]
    exact (Submodule.finrank_map_le φ₀ _).trans hA₀_dim
  have hu_es : u ≤ Module.finrank (ZMod p) F * s - Nat.clog p t := by
    rw [he]
    exact hu
  obtain ⟨Au, hAu_good, hAu_card, _⟩ :=
    exists_isGoodZeroSet_pLinearized_iterate (p := p) hEs_finrank hA₀_good hA₀_Es_dim hu_es
  let ι_sh : SubfieldCarrier Es →ₐ[F] Eh :=
    (IntermediateField.inclusion (IntermediateField.frobeniusPow_le_of_dvd hsh)).comp
      (subfieldCarrierAlgEquiv Es).toAlgHom
  let Au' : Finset Eh := Au.image ι_sh
  have hAu'_good : IsGoodZeroSet F Au' := hAu_good.map ι_sh
  have hAu'_card : Au'.card = p ^ u * t :=
    (Finset.card_image_of_injective Au ι_sh.injective).trans (hAu_card.trans (by rw [hA₀_Es_card]))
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
  have hAplusK_card : AplusK.card = 1 + v * (t * p ^ u - 1) := by
    have hinj : Function.Injective (Eh.val : Eh → K) := fun _ _ h ↦ Subtype.ext h
    dsimp only [AplusK]
    rw [Finset.card_image_of_injective Aplus hinj, hAplus_card, hAu'_card, mul_comm t]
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
    have hpos : 1 ≤ p ^ b * (1 + v * (t * p ^ u - 1)) :=
      Nat.mul_pos (pow_pos (Fact.out : Nat.Prime p).pos b) (by omega)
    omega
  have hδn : δ ≤ Fintype.card K - 1 := by
    have hle : Afinal.card ≤ Fintype.card K := Afinal.card_le_univ
    rw [hAfinal_card_eq] at hle
    omega
  exact (hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet hα hδ2 hδn).mpr
    ⟨Afinal, hAfinal_good, hAfinal_card_eq⟩

/-- Primitive narrow-sense BCH codes of designed distance `δ = t * p ^ u - 1` with
`1 ≤ t ≤ Fintype.card F` and `u ≤ e * m - Nat.clog p t` attain their designed distance. -/
theorem hammingMinDist_bchCode_eq_mul_prime_pow_sub_one {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [Algebra F K] [Algebra (ZMod p) F] [Algebra (ZMod p) K]
    {e : ℕ} (he : Module.finrank (ZMod p) F = e)
    {m : ℕ} (hm : Module.finrank F K = m)
    {t u : ℕ} (ht1 : 1 ≤ t) (htq : t ≤ Fintype.card F)
    (hu : u ≤ e * m - Nat.clog p t)
    {δ : ℕ} (hδ_def : δ = t * p ^ u - 1) (hδ2 : 2 ≤ δ)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  have hδ' : δ = (1 + 1 * (t * p ^ u - 1)) * p ^ 0 - 1 := by
    rw [hδ_def, pow_zero, mul_one, one_mul]
    have hpos : 1 ≤ t * p ^ u := Nat.mul_pos ht1 (pow_pos (Fact.out : Nat.Prime p).pos u)
    omega
  exact hammingMinDist_bchCode_eq_of_plinearized_pow he dvd_rfl dvd_rfl hm one_pos (one_dvd _)
    ht1 htq hu (by simp) hδ' hδ2 hα

/-- Primitive narrow-sense BCH codes of designed distance `δ = t * Fintype.card F ^ a - 1` with
`1 ≤ t ≤ Fintype.card F` and `a ≤ m - 1` attain their designed distance. -/
theorem hammingMinDist_bchCode_eq_mul_card_pow_sub_one
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {m : ℕ} (hm : Module.finrank F K = m)
    {t a : ℕ} (ht1 : 1 ≤ t) (htq : t ≤ Fintype.card F) (ha : a ≤ m - 1)
    {δ : ℕ} (hδ_def : δ = t * Fintype.card F ^ a - 1) (hδ2 : 2 ≤ δ)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  obtain ⟨p, _, _, _, _, hF_card⟩ := exists_char_finrank_eq F K
  set e := Module.finrank (ZMod p) F
  have hclog : Nat.clog p t ≤ e := by
    rw [Nat.clog_le_iff_le_pow (Fact.out : Nat.Prime p).one_lt, ← hF_card]
    exact htq
  have hue : e * a ≤ e * m - Nat.clog p t := by
    calc
      e * a ≤ e * (m - 1) := Nat.mul_le_mul_left e ha
      _ = e * m - e := by rw [Nat.mul_sub_left_distrib, mul_one]
      _ ≤ e * m - Nat.clog p t := Nat.sub_le_sub_left hclog (e * m)
  have hδ' : δ = t * p ^ (e * a) - 1 := by
    rw [hδ_def, hF_card, pow_mul]
  exact hammingMinDist_bchCode_eq_mul_prime_pow_sub_one rfl hm ht1 htq hue hδ' hδ2 hα

/-- Primitive narrow-sense BCH codes of designed distance `δ = k * v` with
`1 ≤ k ≤ Fintype.card F - 1` and `0 < v ∣ (Fintype.card F ^ m - 1) / (Fintype.card F - 1)` attain
their designed distance. -/
theorem hammingMinDist_bchCode_eq_mul_of_dvd_geom_sum
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {m : ℕ} (hm : Module.finrank F K = m)
    {k v : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ Fintype.card F - 1) (hv_pos : 0 < v)
    (hv_dvd : v ∣ (Fintype.card F ^ m - 1) / (Fintype.card F - 1))
    {δ : ℕ} (hδ_def : δ = k * v) (hδ2 : 2 ≤ δ)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  obtain ⟨p, _, _, _, _, _⟩ := exists_char_finrank_eq F K
  have hv_dvd' : v ∣ (Fintype.card F ^ m - 1) / (Fintype.card F ^ 1 - 1) := by
    rwa [pow_one]
  have hδ' : δ = (1 + v * ((k + 1) * p ^ 0 - 1)) * p ^ 0 - 1 := by
    rw [pow_zero, mul_one, mul_one]
    have hk_eq : k + 1 - 1 = k := by omega
    rw [hk_eq, add_comm 1 (v * k)]
    simp only [Nat.add_sub_cancel, mul_comm v k, hδ_def]
  exact hammingMinDist_bchCode_eq_of_plinearized_pow rfl (one_dvd m) dvd_rfl hm hv_pos hv_dvd'
    (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _) hδ' hδ2 hα

/-- Primitive narrow-sense BCH codes of designed distance `δ = Fintype.card F ^ a + 1` with
`2 * a ∣ m` attain their designed distance. -/
theorem hammingMinDist_bchCode_eq_card_pow_add_one_of_two_mul_dvd
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {m a : ℕ} (hm : Module.finrank F K = m) (h2am : 2 * a ∣ m)
    {δ : ℕ} (hδ_def : δ = Fintype.card F ^ a + 1) (hδ2 : 2 ≤ δ)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  have ha_pos : 0 < a := by
    by_contra ha0
    have h0 : 2 * a = 0 := by omega
    rw [h0, zero_dvd_iff] at h2am
    exact (hm ▸ Module.finrank_pos (R := F) (M := K)).ne' h2am
  set q := Fintype.card F
  obtain ⟨r, hr⟩ := h2am
  have hq1_pos : 0 < q - 1 := by
    have hlt : 1 < q := Fintype.one_lt_card
    omega
  have hdvd1 : q - 1 ∣ q ^ a - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 a
  have hdvd2 : q ^ (2 * a) - 1 ∣ q ^ m - 1 := by
    have hm_eq : q ^ m = (q ^ (2 * a)) ^ r := by rw [hr, pow_mul]
    rw [hm_eq]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (q ^ (2 * a)) 1 r
  have hq2a_eq : q ^ (2 * a) - 1 = (q ^ a - 1) * (q ^ a + 1) := by
    zify
    rw [Int.ofNat_sub (Nat.one_le_pow (2 * a) q Fintype.card_pos),
      Int.ofNat_sub (Nat.one_le_pow a q Fintype.card_pos)]
    push_cast
    rw [two_mul, pow_add]
    ring
  have hv_dvd : q ^ a + 1 ∣ (q ^ m - 1) / (q - 1) := by
    obtain ⟨A, hA⟩ := hdvd1
    obtain ⟨B, hB⟩ := hdvd2
    have hmul : q ^ m - 1 = ((q ^ a + 1) * (A * B)) * (q - 1) := by
      calc
        q ^ m - 1 = (q ^ (2 * a) - 1) * B := hB
        _ = ((q ^ a - 1) * (q ^ a + 1)) * B := by rw [hq2a_eq]
        _ = (((q - 1) * A) * (q ^ a + 1)) * B := by rw [hA]
        _ = ((q ^ a + 1) * (A * B)) * (q - 1) := by ring
    rw [hmul, Nat.mul_div_cancel _ hq1_pos]
    exact dvd_mul_right (q ^ a + 1) (A * B)
  have hkq : 1 ≤ q - 1 := by omega
  have hv_pos : 0 < q ^ a + 1 := Nat.succ_pos (q ^ a)
  exact hammingMinDist_bchCode_eq_mul_of_dvd_geom_sum hm (k := 1) (v := q ^ a + 1)
    le_rfl hkq hv_pos hv_dvd (by rw [hδ_def, one_mul]) hδ2 hα

/-- Unified disjunction covering the four special parameter families (`t * p ^ u - 1`,
`t * q ^ a - 1`, `k * v`, and `q ^ a + 1` with `2 * a ∣ m`) of the first multiparameter BCH
minimum-distance theorem. -/
theorem hammingMinDist_bchCode_eq_of_special_form {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [Algebra F K] [Algebra (ZMod p) F] [Algebra (ZMod p) K]
    {e : ℕ} (he : Module.finrank (ZMod p) F = e)
    {m : ℕ} (hm : Module.finrank F K = m)
    {δ : ℕ} (hδ2 : 2 ≤ δ)
    (hform :
      (∃ t u : ℕ, 1 ≤ t ∧ t ≤ Fintype.card F ∧ u ≤ e * m - Nat.clog p t ∧
        δ = t * p ^ u - 1) ∨
      (∃ t a : ℕ, 1 ≤ t ∧ t ≤ Fintype.card F ∧ a ≤ m - 1 ∧
        δ = t * Fintype.card F ^ a - 1) ∨
      (∃ k v : ℕ, 0 < v ∧ v ∣ (Fintype.card F ^ m - 1) / (Fintype.card F - 1) ∧
        1 ≤ k ∧ k ≤ Fintype.card F - 1 ∧ δ = k * v) ∨
      (∃ a : ℕ, 2 * a ∣ m ∧ δ = Fintype.card F ^ a + 1))
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ := by
  rcases hform with
    ⟨t, u, ht1, htq, hu, hδ⟩ |
    ⟨t, a, ht1, htq, ha, hδ⟩ |
    ⟨k, v, hv_pos, hv_dvd, hk1, hkq, hδ⟩ |
    ⟨a, h2am, hδ⟩
  · exact hammingMinDist_bchCode_eq_mul_prime_pow_sub_one he hm ht1 htq hu hδ hδ2 hα
  · exact hammingMinDist_bchCode_eq_mul_card_pow_sub_one hm ht1 htq ha hδ hδ2 hα
  · exact hammingMinDist_bchCode_eq_mul_of_dvd_geom_sum hm hk1 hkq hv_pos hv_dvd hδ hδ2 hα
  · exact hammingMinDist_bchCode_eq_card_pow_add_one_of_two_mul_dvd hm h2am hδ hδ2 hα

end FamilyOne

section SubfieldPowAddOne

/-- Existence of an `F`-good zero-set `A : Finset K` of cardinality `Fintype.card F ^ t + 2` for
any proper divisor `0 < t ∣ m` (`t < m`) of `[K : F] = m`. -/
theorem exists_isGoodZeroSet_pow_add_two {F K : Type*} [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K]
    {m t : ℕ} (hm : Module.finrank F K = m) (ht_pos : 0 < t)
    (ht_dvd : t ∣ m) (ht_lt : t < m) :
    ∃ A : Finset K, IsGoodZeroSet F A ∧ A.card = Fintype.card F ^ t + 2 := by
  classical
  let := Fintype.ofFinite K
  obtain ⟨p, _, _, _, he_pos, hF_card⟩ := exists_char_finrank_eq F K
  have instCharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  let e := Module.finrank (ZMod p) F
  let E := IntermediateField.frobeniusPow F K t
  have : Finite E := Subtype.finite
  let : Fintype E := Fintype.ofFinite E
  have hE_finrank : Module.finrank F E = t :=
    IntermediateField.finrank_frobeniusPow_of_dvd (hm ▸ ht_dvd)
  have hE_card : Nat.card E = Fintype.card F ^ t := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd (hm ▸ ht_dvd), Nat.card_eq_fintype_card]
  have hE_fintype_card : Fintype.card E = Fintype.card F ^ t :=
    (Nat.card_eq_fintype_card (α := E)).symm.trans hE_card
  have hEK_finrank : 2 ≤ Module.finrank E K := by
    have hmul := Module.finrank_mul_finrank F E K
    rw [hE_finrank, hm] at hmul
    have hpos := Module.finrank_pos (R := E) (M := K)
    by_contra hlt
    have h1 : Module.finrank E K = 1 := by omega
    rw [h1, mul_one] at hmul
    omega
  have hker_ne : LinearMap.ker (Algebra.trace E K) ≠ ⊥ := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (Algebra.trace E K)
    have hrange_le : Module.finrank E (LinearMap.range (Algebra.trace E K)) ≤ 1 := by
      have h := Submodule.finrank_le (LinearMap.range (Algebra.trace E K))
      rwa [Module.finrank_self] at h
    have hker_pos : 0 < Module.finrank E (LinearMap.ker (Algebra.trace E K)) := by omega
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨d, hd_mem, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hd_tr : Algebra.trace E K d = 0 := LinearMap.mem_ker.mp hd_mem
  have hz_ex :=
    (_root_.FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub (K := E) (L := K) d).mp hd_tr
  rw [hE_card] at hz_ex
  obtain ⟨z₀, hz₀⟩ := hz_ex
  set N := Fintype.card F ^ t
  have hN_eq : N = p ^ (e * t) := by
    dsimp only [N]
    rw [hF_card, ← pow_mul]
  have hN_pos : 0 < N := by
    rw [hN_eq]
    exact pow_pos hp_pos (e * t)
  have hzy_eq : ∀ y : E, (z₀ + (y : K)) ^ N - (z₀ + (y : K)) = d := fun y ↦ by
    have hy_pow : (y : K) ^ N = (y : K) := by
      have hy := (IntermediateField.mem_frobeniusPow (K := F) (L := K) (d := t)).mp y.2
      rwa [Nat.card_eq_fintype_card] at hy
    rw [hN_eq, add_pow_char_pow (R := K) (p := p), ← hN_eq, hy_pow]
    linear_combination hz₀
  have hzy_ne : ∀ y : E, z₀ + (y : K) ≠ 0 := fun y h ↦ by
    have h0 : (z₀ + (y : K)) ^ N - (z₀ + (y : K)) = 0 := by
      rw [h, zero_pow hN_pos.ne', sub_zero]
    exact hd0 ((hzy_eq y).symm.trans h0)
  set c : K := (-d) ^ (N - 1)
  have hc0 : c ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hd0)
  have hneg_d_pow : (-d) ^ N = -c * d := by
    have h1 : (-d) ^ (N - 1) * (-d) ^ 1 = (-d) ^ (N - 1 + 1) := (pow_add (-d) (N - 1) 1).symm
    rw [pow_one, Nat.sub_add_cancel hN_pos] at h1
    change c * (-d) = (-d) ^ N at h1
    linear_combination h1.symm
  let U : K[X] := X ^ (N + 1) + C (c + 1) * X + C c
  have hdeg_lt : (C (c + 1) * X + C c : K[X]).natDegree < (X ^ (N + 1) : K[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_add_le _ _).trans_lt
      (max_lt_iff.mpr ⟨(natDegree_mul_le (p := C (c + 1)) (q := X)).trans_lt
        (by rw [natDegree_C, natDegree_X]; omega), by simp⟩)
  have hU_eq : U = X ^ (N + 1) + (C (c + 1) * X + C c) := by
    simp only [U]
    ring
  have hU_monic : U.Monic := by
    rw [hU_eq]
    exact (monic_X_pow (N + 1)).add_of_left (degree_lt_degree hdeg_lt)
  have hU_deg : U.natDegree = N + 1 := by
    rw [hU_eq, natDegree_add_eq_left_of_natDegree_lt hdeg_lt, natDegree_X_pow]
  have hU_eval : ∀ x : K, x + 1 ≠ 0 →
      (x + 1) ^ (N + 1) * (((-d) / (x + 1)) ^ N - (-d) / (x + 1) - d) = -d * U.eval x := by
    intro x hx
    have hxN : (x + 1) ^ N = x ^ N + 1 := by
      have h := add_pow_char_pow (R := K) (p := p) x 1 (e * t)
      simpa [hN_eq, one_pow] using h
    have hxN_ne : x ^ N + 1 ≠ 0 := by
      rw [← hxN]
      exact pow_ne_zero N hx
    simp only [U, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    rw [pow_succ', div_pow, hxN]
    field_simp [hx, hxN_ne]
    rw [hneg_d_pow]
    ring
  have hU_neg_one : U.eval (-1) = 0 := by
    simp only [U, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    have hpow1 : (-1 : K) ^ (N + 1) = 1 := by
      rcases eq_or_ne p 2 with hp2 | hp2
      · have : CharP K 2 := hp2 ▸ instCharK
        have h1 : (-1 : K) = 1 := CharTwo.neg_eq 1
        rw [h1, one_pow]
      · have hp_odd : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
        have hN_odd : Odd N := by
          rw [hN_eq]
          exact hp_odd.pow
        exact (Odd.add_one hN_odd).neg_one_pow
    rw [hpow1]
    ring
  let φ : E → K := fun y ↦ (-d) / (z₀ + (y : K)) - 1
  have hφ_inj : Function.Injective φ := fun y₁ y₂ h ↦ by
    dsimp only [φ] at h
    have h1 : (-d) / (z₀ + (y₁ : K)) = (-d) / (z₀ + (y₂ : K)) := sub_left_injective h
    have h2 : z₀ + (y₁ : K) = z₀ + (y₂ : K) := by
      have hnd : -d ≠ 0 := neg_ne_zero.mpr hd0
      have hz1 := hzy_ne y₁
      have hz2 := hzy_ne y₂
      field_simp [hnd, hz1, hz2] at h1
      linear_combination h1
    exact Subtype.ext (add_left_cancel h2)
  have hneg1_not : (-1 : K) ∉ Finset.univ.image φ := by
    rw [Finset.mem_image]
    rintro ⟨y, _, hy⟩
    dsimp only [φ] at hy
    have hdiv0 : (-d) / (z₀ + (y : K)) = 0 := by linear_combination hy
    exact div_ne_zero (neg_ne_zero.mpr hd0) (hzy_ne y) hdiv0
  let S : Finset K := insert (-1) (Finset.univ.image φ)
  have hS_card : S.card = N + 1 := by
    rw [Finset.card_insert_of_notMem hneg1_not, Finset.card_image_of_injective _ hφ_inj,
      Finset.card_univ, hE_fintype_card]
  have hS_roots : ∀ x ∈ S, U.eval x = 0 := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact hU_neg_one
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx_img
      have hφ_add_eq : φ y + 1 = (-d) / (z₀ + (y : K)) := by
        dsimp only [φ]
        ring
      have hφ_add_ne : φ y + 1 ≠ 0 := by
        rw [hφ_add_eq]
        exact div_ne_zero (neg_ne_zero.mpr hd0) (hzy_ne y)
      have hrec : (-d) / (φ y + 1) = z₀ + (y : K) := by
        rw [hφ_add_eq, div_div_cancel₀ (neg_ne_zero.mpr hd0)]
      have hev := hU_eval (φ y) hφ_add_ne
      rw [hrec] at hev
      have hzero : (z₀ + (y : K)) ^ N - (z₀ + (y : K)) - d = 0 := sub_eq_zero.mpr (hzy_eq y)
      rw [hzero, mul_zero] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (neg_ne_zero.mpr hd0)
  have hU_vp : U = Polynomial.vanishingPoly S :=
    Polynomial.vanishingPoly_eq_of_monic_of_roots hU_monic (hU_deg.trans hS_card.symm) hS_roots
  have hU_splits : U.Splits := by
    rw [hU_vp, Polynomial.vanishingPoly_def]
    exact Splits.prod fun a _ ↦ Splits.X_sub_C a
  let k := p ^ (e * t - 1)
  have hk_pos : 0 < k := pow_pos hp_pos _
  have hkp : k * p = N := by
    dsimp only [k]
    rw [mul_comm, ← pow_succ', Nat.sub_add_cancel (Nat.mul_pos he_pos ht_pos), hN_eq]
  obtain ⟨c₀, hc₀⟩ := Finite.surjective_of_injective (frobenius K p).injective (c + 1)
  change c₀ ^ p = c + 1 at hc₀
  let H : K[X] := X ^ k + C c₀
  have hH_monic : H.Monic := monic_X_pow_add_C c₀ hk_pos.ne'
  have hHp : H ^ p = X ^ N + C (c + 1) := by
    have instCharPoly : CharP K[X] p := Polynomial.charP
    dsimp only [H]
    rw [add_pow_char (R := K[X]) (p := p), ← pow_mul, hkp, ← C_pow, hc₀]
  have hU_form : C c + X ^ 1 * H ^ p = U := by
    rw [pow_one, hHp]
    simp only [U]
    ring
  rw [← hU_form] at hU_splits
  have hspec := isGoodZeroSet_specialPoly (F := F) (K := K) (p := p) hc0 one_pos
    (Fact.out : Nat.Prime p).not_dvd_one hH_monic hU_splits
  refine ⟨insert 0 (C c + X ^ 1 * H ^ p : K[X]).roots.toFinset, hspec.1, ?_⟩
  rw [hspec.2, hU_form, hU_deg]

/-- **Subfield power-plus-one minimum distance (`d(C_{(q, m, q^t + 1)}) = q^t + 1`)**: for any
finite field `F` with `q = Fintype.card F`, any finite extension `K / F` of degree `m`, any
positive divisor `t ∣ m` with `t < m`, and any primitive `(Fintype.card K - 1)`-th root of unity
`α : K`, the primitive narrow-sense BCH code `bchCode F α (Fintype.card F ^ t + 1)` has minimum
distance `Fintype.card F ^ t + 1`. -/
theorem hammingMinDist_bchCode_eq_pow_add_one {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra F K]
    {m t : ℕ} (hm : Module.finrank F K = m) (ht_pos : 0 < t)
    (ht_dvd : t ∣ m) (ht_lt : t < m)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α (Fintype.card F ^ t + 1) :
      Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = Fintype.card F ^ t + 1 := by
  let _ := Classical.decEq K
  obtain ⟨A, hA_good, hA_card⟩ := exists_isGoodZeroSet_pow_add_two hm ht_pos ht_dvd ht_lt
  have hδ2 : 2 ≤ Fintype.card F ^ t + 1 := by
    have hpow : 1 ≤ Fintype.card F ^ t := Nat.one_le_pow t (Fintype.card F) Fintype.card_pos
    omega
  have hδn : Fintype.card F ^ t + 1 ≤ Fintype.card K - 1 := by
    have hle : A.card ≤ Fintype.card K := A.card_le_univ
    rw [hA_card] at hle
    omega
  exact (hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet hα hδ2 hδn).mpr ⟨A, hA_good, hA_card⟩

end SubfieldPowAddOne

section Witnesses

/-- Concrete binary primitive narrow-sense BCH code of length `15` and designed distance `5` over
`ZMod 2` (`GaloisField 2 4`) attaining minimum distance `5` via `(s, h, t, u, b, v) =
(1, 4, 1, 1, 0, 5)` and carrying a `ZMod 2`-good zero-set of cardinality `6`. -/
theorem exists_binary_bch_fifteen_five :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (α : K) (A : Finset K), Fintype.card K = 16 ∧ IsPrimitiveRoot α 15 ∧
      IsGoodZeroSet (ZMod 2) A ∧ A.card = 6 ∧
      (bchCode (ZMod 2) α 5 : Set (Fin (Fintype.card K - 1) → ZMod 2)).hammingMinDist = 5 := by
  let instFin := Fintype.ofFinite (GaloisField 2 4)
  set K := GaloisField 2 4
  have h4 : (4 : ℕ) ≠ 0 := by decide
  have hK_card : Fintype.card K = 16 :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card 2 4 h4)
  have hm : Module.finrank (ZMod 2) K = 4 := by dsimp only [K]; exact GaloisField.finrank 2 h4
  have he : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
  obtain ⟨α, hα⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := K)
    (by rw [Nat.card_eq_fintype_card])
  have hα15 : IsPrimitiveRoot α 15 := by rwa [hK_card] at hα
  obtain ⟨A, hA_good, hA_card⟩ := exists_isGoodZeroSet_pow_add_two (F := ZMod 2) (K := K) hm
    (t := 2) (by decide) (by decide) (by decide)
  rw [ZMod.card] at hA_card
  have hdist : (bchCode (ZMod 2) α 5 :
      Set (Fin (Fintype.card K - 1) → ZMod 2)).hammingMinDist = 5 :=
    hammingMinDist_bchCode_eq_of_plinearized_pow (p := 2) (F := ZMod 2) (K := K) he
      (s := 1) (h := 4) (m := 4) (by decide) (by decide) hm
      (v := 5) (by decide) (by rw [ZMod.card]; decide)
      (t := 1) (u := 1) (b := 0) (by decide) (by rw [ZMod.card]; decide)
      (by decide) (by decide) rfl (by decide) hα
  exact ⟨K, inferInstance, inferInstance, inferInstance, α, A, hK_card, hα15, hA_good, hA_card,
    hdist⟩

end Witnesses

end Papers.arxiv_2609_21994
