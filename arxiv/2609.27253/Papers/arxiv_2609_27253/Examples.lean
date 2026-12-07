module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yibo Gao, Yulin Peng, Hanlin Xu, "Bounded
   joins of biclosed sets", arXiv:2609.27253, https://arxiv.org/abs/2609.27253v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_27253.Defs
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Type `A₂` Carriers and Affine Type `Ã₂` Coxeter System

Working entirely under standard Lean axioms, this module formalizes the type `A₂` carrier example
and defines the affine type `Ã₂` Coxeter system used in `AffineCounterexample` and
`AffineJoinExample`:

1. **Carriers in type `A₂`**: on `TauCeti.permCoxeterSystem 3` with simple reflections `s, t` and
   longest element `w₀ = s * t * s = t * s * t`, computes the left-weak Hasse covers, the right
   root inversion sets `I_R(s * t)` and `I_R(t * s)`, the carrier set `𝒞_{w₀}(α_s) = {s, t * s, w₀}`
   with least element `s`, and the carrier set `𝒞_{w₀}(α_s + α_t) = {s * t, t * s, w₀}` with two
   incomparable minimal carriers `s * t` and `t * s` and no least carrier.
2. **Affine type `Ã₂` Coxeter system**: defines the affine `Ã₂` Coxeter matrix `affineA2Matrix`
   and system `affineA2System` on `Fin 3`, together with the general rank-two braid identity
   `braid_of_matrix_eq_three`.

## Main declarations

* `Papers.arxiv_2609_27253.braid_of_matrix_eq_three`.
* `Papers.arxiv_2609_27253.example_typeA2_carriers`.
* `Papers.arxiv_2609_27253.affineA2Matrix`, `Papers.arxiv_2609_27253.affineA2Matrix_def`,
  `Papers.arxiv_2609_27253.affineA2Matrix_apply`,
  `Papers.arxiv_2609_27253.affineA2Matrix_apply_of_ne`,
  `Papers.arxiv_2609_27253.affineA2System`.

## Source correspondence

`main.tex` (`arXiv:2609.27253v2`):

* Section 1, Example 1.4: `affineA2Matrix`,
  `affineA2System` (shared affine type `Ã₂` Coxeter system used in `AffineCounterexample` and
  `AffineJoinExample`).
* Subsection 3.2, Example 3.2 and Figure 3:
  `example_typeA2_carriers`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27253

/-- Braid relation `s_i * s_j * s_i = s_j * s_i * s_j` (`cs.simple i * cs.simple j * ...`) in
any Coxeter system when `M i j = 3`. -/
theorem braid_of_matrix_eq_three {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hm : M i j = 3) :
    cs.simple i * cs.simple j * cs.simple i = cs.simple j * cs.simple i * cs.simple j := by
  have h3 : (cs.simple i * cs.simple j) ^ 3 = 1 :=
    (cs.simple_mul_simple_pow_eq_one_iff i j 3).mpr (hm ▸ dvd_rfl)
  have h6 :
      cs.simple i * cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j = 1 := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h3
  have hi : (cs.simple i)⁻¹ = cs.simple i := (cs.isReflection_simple i).inv
  have hj : (cs.simple j)⁻¹ = cs.simple j := (cs.isReflection_simple j).inv
  calc cs.simple i * cs.simple j * cs.simple i
      = (cs.simple i * cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j) *
          ((cs.simple j)⁻¹ * (cs.simple i)⁻¹ * (cs.simple j)⁻¹) := by group
    _ = cs.simple j * cs.simple i * cs.simple j := by rw [h6, one_mul, hi, hj]

/-! ### Carriers in type `A₂` -/

section TypeA2Carriers

private noncomputable abbrev csA2 : CoxeterSystem (CoxeterMatrix.A 2) (Equiv.Perm (Fin 3)) :=
  TauCeti.permCoxeterSystem 3

private abbrev i0A2 : Fin 2 := 0
private abbrev i1A2 : Fin 2 := 1

private noncomputable abbrev sA2 : Equiv.Perm (Fin 3) := csA2.simple i0A2
private noncomputable abbrev tA2 : Equiv.Perm (Fin 3) := csA2.simple i1A2
private noncomputable abbrev w0A2 : Equiv.Perm (Fin 3) := sA2 * tA2 * sA2

private noncomputable abbrev αsA2 : Fin 2 →₀ ℝ := Finsupp.single i0A2 1
private noncomputable abbrev αtA2 : Fin 2 →₀ ℝ := Finsupp.single i1A2 1

private lemma braid_csA2 : w0A2 = tA2 * sA2 * tA2 :=
  braid_of_matrix_eq_three csA2 (by decide)

private lemma geom_sA2_αt : csA2.geometricRepresentation sA2 αtA2 = αsA2 + αtA2 := by
  rw [csA2.geometricRepresentation_simple]
  have hcos : Real.cos (Real.pi / (CoxeterMatrix.A 2 i0A2 i1A2 : ℝ)) = 1 / 2 := by
    rw [show CoxeterMatrix.A 2 i0A2 i1A2 = 3 by decide, Nat.cast_ofNat, Real.cos_pi_div_three]
  have hpair := (CoxeterMatrix.A 2).geometricReflection_apply_pair i0A2 i1A2 0 1
  simp only [zero_smul, zero_add, one_smul, sub_zero, hcos] at hpair
  norm_num at hpair
  simpa [one_smul] using hpair

private lemma geom_tA2_αs : csA2.geometricRepresentation tA2 αsA2 = αsA2 + αtA2 := by
  rw [csA2.geometricRepresentation_simple]
  have hcos : Real.cos (Real.pi / (CoxeterMatrix.A 2 i1A2 i0A2 : ℝ)) = 1 / 2 := by
    rw [show CoxeterMatrix.A 2 i1A2 i0A2 = 3 by decide, Nat.cast_ofNat, Real.cos_pi_div_three]
  have hpair := (CoxeterMatrix.A 2).geometricReflection_apply_pair i1A2 i0A2 0 1
  simp only [zero_smul, zero_add, one_smul, sub_zero, hcos] at hpair
  norm_num at hpair
  rw [add_comm]
  simpa [one_smul] using hpair

private lemma geom_sA2_αs : csA2.geometricRepresentation sA2 αsA2 = -αsA2 := by
  rw [csA2.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply_single_self]

private lemma geom_tA2_αt : csA2.geometricRepresentation tA2 αtA2 = -αtA2 := by
  rw [csA2.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply_single_self]

private lemma pos_αs_add_αt : 0 < αsA2 + αtA2 := by
  have h0 : (0 : Fin 2 →₀ ℝ) ≤ αsA2 + αtA2 :=
    add_nonneg (Finsupp.single_nonneg.mpr zero_le_one) (Finsupp.single_nonneg.mpr zero_le_one)
  refine lt_of_le_of_ne h0 fun h ↦ ?_
  have := congrArg (· i0A2) h.symm
  simp [αsA2, αtA2, i0A2, i1A2] at this

private lemma not_isRightDescent_sA2_i1 : ¬ csA2.IsRightDescent sA2 i1A2 := by
  rw [← csA2.geometricRepresentation_single_pos_iff, geom_sA2_αt]
  exact pos_αs_add_αt

private lemma not_isRightDescent_tA2_i0 : ¬ csA2.IsRightDescent tA2 i0A2 := by
  rw [← csA2.geometricRepresentation_single_pos_iff, geom_tA2_αs]
  exact pos_αs_add_αt

private lemma not_isRightDescent_stA2_i0 : ¬ csA2.IsRightDescent (sA2 * tA2) i0A2 := by
  rw [← csA2.geometricRepresentation_single_pos_iff, map_mul, mul_apply_eq_comp, geom_tA2_αs,
    map_add, geom_sA2_αs, geom_sA2_αt, neg_add_cancel_left]
  refine lt_of_le_of_ne (Finsupp.single_nonneg.mpr zero_le_one) fun h ↦ ?_
  have := congrArg (· i1A2) h.symm
  simp [αtA2] at this

private lemma length_csA2_st : csA2.length (sA2 * tA2) = 2 := by
  rw [csA2.not_isRightDescent_iff.mp not_isRightDescent_sA2_i1, csA2.length_simple]

private lemma length_csA2_ts : csA2.length (tA2 * sA2) = 2 := by
  rw [csA2.not_isRightDescent_iff.mp not_isRightDescent_tA2_i0, csA2.length_simple]

private lemma length_csA2_w0 : csA2.length w0A2 = 3 := by
  rw [csA2.not_isRightDescent_iff.mp not_isRightDescent_stA2_i0, length_csA2_st]

private lemma sA2_ne_tA2 : sA2 ≠ tA2 := fun h ↦ by
  have hi : i0A2 = i1A2 := csA2.simple_injective h
  exact absurd hi (by decide)

private lemma stA2_ne_tsA2 : sA2 * tA2 ≠ tA2 * sA2 := fun h ↦ by
  have h1 := congrArg (fun g ↦ (csA2.geometricRepresentation g αsA2) i1A2) h
  simp only [map_mul, mul_apply_eq_comp, geom_tA2_αs, geom_sA2_αs, map_add, map_neg,
    geom_sA2_αt] at h1
  have h01 : αsA2 i1A2 = 0 := Finsupp.single_eq_of_ne (by decide)
  have h11 : αtA2 i1A2 = 1 := Finsupp.single_eq_same
  simp only [Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, h01, h11] at h1
  norm_num at h1

private lemma permThree_cases (d : Equiv.Perm (Fin 3)) :
    d = 1 ∨ d = sA2 ∨ d = tA2 ∨ d = sA2 * tA2 ∨ d = tA2 * sA2 ∨ d = w0A2 := by
  classical
  let L : List (Equiv.Perm (Fin 3)) := [1, sA2, tA2, sA2 * tA2, tA2 * sA2, w0A2]
  have hnodup : L.Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, List.nodup_singleton _⟩
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h <;>
        have hlen := congrArg csA2.length h <;>
        simp [csA2.length_one, csA2.length_simple, length_csA2_st, length_csA2_ts,
          length_csA2_w0] at hlen
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h
      · exact sA2_ne_tA2 h
      · have hlen := congrArg csA2.length h
        simp [csA2.length_simple, length_csA2_st] at hlen
      · have hlen := congrArg csA2.length h
        simp [csA2.length_simple, length_csA2_ts] at hlen
      · have hlen := congrArg csA2.length h
        simp [csA2.length_simple, length_csA2_w0] at hlen
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;>
        have hlen := congrArg csA2.length h <;>
        simp [csA2.length_simple, length_csA2_st, length_csA2_ts, length_csA2_w0] at hlen
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact stA2_ne_tsA2 h
      · have hlen := congrArg csA2.length h
        simp [length_csA2_st, length_csA2_w0] at hlen
    · intro h
      simp only [List.mem_singleton] at h
      have hlen := congrArg csA2.length h
      simp [length_csA2_ts, length_csA2_w0] at hlen
  have hcard : L.toFinset.card = Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [List.toFinset_card_of_nodup hnodup, Fintype.card_perm, Fintype.card_fin]
    rfl
  have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card L.toFinset hcard
  have hmem : d ∈ L := by
    rw [← List.mem_toFinset, huniv]
    exact Finset.mem_univ d
  simpa [L] using hmem

private lemma rightRootInversions_sA2 : csA2.rightRootInversions sA2 = {αsA2} := by
  rw [csA2.rightRootInversions_def, (csA2.isReflection_simple i0A2).inv]
  simpa [csA2.rootInversions_one] using
    csA2.rootInversions_mul_simple_of_not_isRightDescent (csA2.not_isRightDescent_one i0A2)

private lemma rightRootInversions_tA2 : csA2.rightRootInversions tA2 = {αtA2} := by
  rw [csA2.rightRootInversions_def, (csA2.isReflection_simple i1A2).inv]
  simpa [csA2.rootInversions_one] using
    csA2.rootInversions_mul_simple_of_not_isRightDescent (csA2.not_isRightDescent_one i1A2)

private lemma rightRootInversions_stA2 :
    csA2.rightRootInversions (sA2 * tA2) = {αtA2, αsA2 + αtA2} := by
  have hadd : csA2.length (sA2 * tA2) = csA2.length sA2 + csA2.length tA2 := by
    rw [length_csA2_st, csA2.length_simple, csA2.length_simple]
  rw [(csA2.rightRootInversions_mul_of_length_add hadd).1, rightRootInversions_tA2,
    rightRootInversions_sA2, Set.image_singleton, (csA2.isReflection_simple i1A2).inv,
    geom_tA2_αs, Set.singleton_union]

private lemma rightRootInversions_tsA2 :
    csA2.rightRootInversions (tA2 * sA2) = {αsA2, αsA2 + αtA2} := by
  have hadd : csA2.length (tA2 * sA2) = csA2.length tA2 + csA2.length sA2 := by
    rw [length_csA2_ts, csA2.length_simple, csA2.length_simple]
  rw [(csA2.rightRootInversions_mul_of_length_add hadd).1, rightRootInversions_sA2,
    rightRootInversions_tA2, Set.image_singleton, (csA2.isReflection_simple i0A2).inv,
    geom_sA2_αt, Set.singleton_union]

private lemma rightRootInversions_w0A2 :
    csA2.rightRootInversions w0A2 = {αsA2, αtA2, αsA2 + αtA2} := by
  have hadd : csA2.length (sA2 * (tA2 * sA2)) = csA2.length sA2 + csA2.length (tA2 * sA2) := by
    rw [← mul_assoc, length_csA2_w0, csA2.length_simple, length_csA2_ts]
  have h := (csA2.rightRootInversions_mul_of_length_add hadd).1
  rw [← mul_assoc] at h
  rw [h, rightRootInversions_tsA2, rightRootInversions_sA2, Set.image_singleton]
  have hinv : (tA2 * sA2)⁻¹ = sA2 * tA2 := by
    rw [mul_inv_rev, (csA2.isReflection_simple i0A2).inv, (csA2.isReflection_simple i1A2).inv]
  have himg : csA2.geometricRepresentation (tA2 * sA2)⁻¹ αsA2 = αtA2 := by
    rw [hinv, map_mul, mul_apply_eq_comp, geom_tA2_αs, map_add, geom_sA2_αs, geom_sA2_αt,
      neg_add_cancel_left]
  rw [himg]
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma leftWeakLE_w0A2 (d : Equiv.Perm (Fin 3)) : csA2.LeftWeakLE d w0A2 := by
  rw [csA2.leftWeakLE_iff]
  have hs_inv : sA2⁻¹ = sA2 := (csA2.isReflection_simple i0A2).inv
  have ht_inv : tA2⁻¹ = tA2 := (csA2.isReflection_simple i1A2).inv
  rcases permThree_cases d with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [csA2.length_one]
  · have : w0A2 * sA2⁻¹ = sA2 * tA2 := by
      rw [hs_inv, mul_assoc, csA2.simple_mul_simple_self, mul_one]
    rw [this, length_csA2_st, csA2.length_simple, length_csA2_w0]
  · have : w0A2 * tA2⁻¹ = tA2 * sA2 := by
      rw [braid_csA2, ht_inv, mul_assoc, csA2.simple_mul_simple_self, mul_one]
    rw [this, length_csA2_ts, csA2.length_simple, length_csA2_w0]
  · have : w0A2 * (sA2 * tA2)⁻¹ = tA2 := by
      rw [braid_csA2, mul_inv_rev, ht_inv, hs_inv]
      calc tA2 * sA2 * tA2 * (tA2 * sA2)
          = tA2 * sA2 * (tA2 * tA2) * sA2 := by group
        _ = tA2 * (sA2 * sA2) := by rw [csA2.simple_mul_simple_self, mul_one, mul_assoc]
        _ = tA2 := by rw [csA2.simple_mul_simple_self, mul_one]
    rw [this, csA2.length_simple, length_csA2_st, length_csA2_w0]
  · have : w0A2 * (tA2 * sA2)⁻¹ = sA2 := by
      rw [mul_inv_rev, hs_inv, ht_inv]
      calc sA2 * tA2 * sA2 * (sA2 * tA2)
          = sA2 * tA2 * (sA2 * sA2) * tA2 := by group
        _ = sA2 * (tA2 * tA2) := by rw [csA2.simple_mul_simple_self, mul_one, mul_assoc]
        _ = sA2 := by rw [csA2.simple_mul_simple_self, mul_one]
    rw [this, csA2.length_simple, length_csA2_ts, length_csA2_w0]
  · rw [mul_inv_cancel, csA2.length_one, zero_add]

/-- Complete carrier calculation in type `A₂` (`TauCeti.permCoxeterSystem 3`) with simple
reflections `s, t` and longest element `w₀ = s * t * s`: verifies `w₀ = t * s * t`, all six
left-weak cover relations, `I_R(s * t) = {α_t, α_s + α_t}`, `I_R(t * s) = {α_s, α_s + α_t}`,
`𝒞_{w₀}(α_s) = {s, t * s, w₀}` with least element `s`, and
`𝒞_{w₀}(α_s + α_t) = {s * t, t * s, w₀}` with two incomparable minimal elements `s * t` and
`t * s` and no least element. -/
theorem example_typeA2_carriers :
    let cs := TauCeti.permCoxeterSystem 3
    let i₀ : Fin 2 := 0
    let i₁ : Fin 2 := 1
    let s := cs.simple i₀
    let t := cs.simple i₁
    let w₀ := s * t * s
    let α_s : Fin 2 →₀ ℝ := Finsupp.single i₀ 1
    let α_t : Fin 2 →₀ ℝ := Finsupp.single i₁ 1
    w₀ = t * s * t ∧
    LeftWeakCovBy cs 1 s ∧
    LeftWeakCovBy cs 1 t ∧
    LeftWeakCovBy cs s (t * s) ∧
    LeftWeakCovBy cs t (s * t) ∧
    LeftWeakCovBy cs (t * s) w₀ ∧
    LeftWeakCovBy cs (s * t) w₀ ∧
    cs.rightRootInversions (s * t) = {α_t, α_s + α_t} ∧
    cs.rightRootInversions (t * s) = {α_s, α_s + α_t} ∧
    carriers cs w₀ α_s = {s, t * s, w₀} ∧
    IsLeastCarrier cs w₀ α_s s ∧
    carriers cs w₀ (α_s + α_t) = {s * t, t * s, w₀} ∧
    (∀ d ∈ carriers cs w₀ (α_s + α_t), cs.LeftWeakLE d (s * t) → d = s * t) ∧
    (∀ d ∈ carriers cs w₀ (α_s + α_t), cs.LeftWeakLE d (t * s) → d = t * s) ∧
    ¬ cs.LeftWeakLE (s * t) (t * s) ∧
    ¬ cs.LeftWeakLE (t * s) (s * t) ∧
    ¬ ∃ p, IsLeastCarrier cs w₀ (α_s + α_t) p := by
  change w0A2 = tA2 * sA2 * tA2 ∧
    LeftWeakCovBy csA2 1 sA2 ∧
    LeftWeakCovBy csA2 1 tA2 ∧
    LeftWeakCovBy csA2 sA2 (tA2 * sA2) ∧
    LeftWeakCovBy csA2 tA2 (sA2 * tA2) ∧
    LeftWeakCovBy csA2 (tA2 * sA2) w0A2 ∧
    LeftWeakCovBy csA2 (sA2 * tA2) w0A2 ∧
    csA2.rightRootInversions (sA2 * tA2) = {αtA2, αsA2 + αtA2} ∧
    csA2.rightRootInversions (tA2 * sA2) = {αsA2, αsA2 + αtA2} ∧
    carriers csA2 w0A2 αsA2 = {sA2, tA2 * sA2, w0A2} ∧
    IsLeastCarrier csA2 w0A2 αsA2 sA2 ∧
    carriers csA2 w0A2 (αsA2 + αtA2) = {sA2 * tA2, tA2 * sA2, w0A2} ∧
    (∀ d ∈ carriers csA2 w0A2 (αsA2 + αtA2), csA2.LeftWeakLE d (sA2 * tA2) → d = sA2 * tA2) ∧
    (∀ d ∈ carriers csA2 w0A2 (αsA2 + αtA2), csA2.LeftWeakLE d (tA2 * sA2) → d = tA2 * sA2) ∧
    ¬ csA2.LeftWeakLE (sA2 * tA2) (tA2 * sA2) ∧
    ¬ csA2.LeftWeakLE (tA2 * sA2) (sA2 * tA2) ∧
    ¬ ∃ p, IsLeastCarrier csA2 w0A2 (αsA2 + αtA2) p
  have hαs_ne_αt : αsA2 ≠ αtA2 := fun h ↦ by
    have := congrArg (· i0A2) h
    simp [αsA2, αtA2, i0A2, i1A2] at this
  have hαs_ne_sum : αsA2 ≠ αsA2 + αtA2 := fun h ↦ by
    have := congrArg (· i1A2) h
    simp [αsA2, αtA2, i0A2, i1A2] at this
  have hsum_ne_αt : αsA2 + αtA2 ≠ αtA2 := fun h ↦ by
    have := congrArg (· i0A2) h
    simp [αsA2, αtA2, i0A2, i1A2] at this
  have hcov_1_s : LeftWeakCovBy csA2 1 sA2 :=
    leftWeakCovBy_iff_exists_simple_mul.mpr
      ⟨i0A2, (mul_one _).symm, by rw [csA2.length_one, csA2.length_simple]⟩
  have hcov_1_t : LeftWeakCovBy csA2 1 tA2 :=
    leftWeakCovBy_iff_exists_simple_mul.mpr
      ⟨i1A2, (mul_one _).symm, by rw [csA2.length_one, csA2.length_simple]⟩
  have hcov_s_ts : LeftWeakCovBy csA2 sA2 (tA2 * sA2) :=
    leftWeakCovBy_iff_exists_simple_mul.mpr
      ⟨i1A2, rfl, by rw [csA2.length_simple, length_csA2_ts]⟩
  have hcov_t_st : LeftWeakCovBy csA2 tA2 (sA2 * tA2) :=
    leftWeakCovBy_iff_exists_simple_mul.mpr
      ⟨i0A2, rfl, by rw [csA2.length_simple, length_csA2_st]⟩
  have hcov_ts_w0 : LeftWeakCovBy csA2 (tA2 * sA2) w0A2 :=
    leftWeakCovBy_iff_exists_simple_mul.mpr
      ⟨i0A2, (mul_assoc sA2 tA2 sA2).symm, by rw [length_csA2_ts, length_csA2_w0]⟩
  have hcov_st_w0 : LeftWeakCovBy csA2 (sA2 * tA2) w0A2 :=
    leftWeakCovBy_iff_exists_simple_mul.mpr
      ⟨i1A2, by rw [braid_csA2, mul_assoc], by rw [length_csA2_st, length_csA2_w0]⟩
  have hcar_s : carriers csA2 w0A2 αsA2 = {sA2, tA2 * sA2, w0A2} := by
    ext d
    rw [mem_carriers, iff_iff_and_or_not_and_not]
    rcases permThree_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · right
      refine ⟨fun ⟨_, hm⟩ ↦ by simp [csA2.rightRootInversions_one] at hm, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hlen := congrArg csA2.length h <;>
        simp [csA2.length_one, csA2.length_simple, length_csA2_ts, length_csA2_w0] at hlen
    · left
      exact ⟨⟨leftWeakLE_w0A2 _, by simp [rightRootInversions_sA2]⟩, by simp⟩
    · right
      refine ⟨fun ⟨_, hm⟩ ↦ hαs_ne_αt (by simpa [rightRootInversions_tA2] using hm), ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨sA2_ne_tA2.symm, ?_, ?_⟩ <;> intro h <;> have hlen := congrArg csA2.length h <;>
        simp [csA2.length_simple, length_csA2_ts, length_csA2_w0] at hlen
    · right
      refine ⟨fun ⟨_, hm⟩ ↦ ?_, ?_⟩
      · rw [rightRootInversions_stA2, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        exact hm.elim hαs_ne_αt hαs_ne_sum
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨?_, stA2_ne_tsA2, ?_⟩ <;> intro h <;> have hlen := congrArg csA2.length h <;>
          simp [csA2.length_simple, length_csA2_st, length_csA2_w0] at hlen
    · left
      exact ⟨⟨leftWeakLE_w0A2 _, by simp [rightRootInversions_tsA2]⟩, by simp⟩
    · left
      exact ⟨⟨leftWeakLE_w0A2 _, by simp [rightRootInversions_w0A2]⟩, by simp⟩
  have hleast_s : IsLeastCarrier csA2 w0A2 αsA2 sA2 := by
    rw [isLeastCarrier_iff, hcar_s]
    refine ⟨by simp, fun d hd ↦ ?_⟩
    rcases hd with rfl | rfl | rfl
    · exact csA2.leftWeakLE_refl sA2
    · exact hcov_s_ts.leftWeakLE
    · exact hcov_s_ts.leftWeakLE.trans hcov_ts_w0.leftWeakLE
  have hcar_sum : carriers csA2 w0A2 (αsA2 + αtA2) = {sA2 * tA2, tA2 * sA2, w0A2} := by
    ext d
    rw [mem_carriers, iff_iff_and_or_not_and_not]
    rcases permThree_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · right
      refine ⟨fun ⟨_, hm⟩ ↦ by simp [csA2.rightRootInversions_one] at hm, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hlen := congrArg csA2.length h <;>
        simp [csA2.length_one, length_csA2_st, length_csA2_ts, length_csA2_w0] at hlen
    · right
      refine ⟨fun ⟨_, hm⟩ ↦ hαs_ne_sum.symm ?_, ?_⟩
      · rw [rightRootInversions_sA2, Set.mem_singleton_iff] at hm
        exact hm
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hlen := congrArg csA2.length h <;>
          simp [csA2.length_simple, length_csA2_st, length_csA2_ts, length_csA2_w0] at hlen
    · right
      refine ⟨fun ⟨_, hm⟩ ↦ hsum_ne_αt ?_, ?_⟩
      · rw [rightRootInversions_tA2, Set.mem_singleton_iff] at hm
        exact hm
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hlen := congrArg csA2.length h <;>
          simp [csA2.length_simple, length_csA2_st, length_csA2_ts, length_csA2_w0] at hlen
    · left
      exact ⟨⟨leftWeakLE_w0A2 _, by simp [rightRootInversions_stA2]⟩, by simp⟩
    · left
      exact ⟨⟨leftWeakLE_w0A2 _, by simp [rightRootInversions_tsA2]⟩, by simp⟩
    · left
      exact ⟨⟨leftWeakLE_w0A2 _, by simp [rightRootInversions_w0A2]⟩, by simp⟩
  have hnot_st_ts : ¬ csA2.LeftWeakLE (sA2 * tA2) (tA2 * sA2) := fun hle ↦ by
    have hsub := csA2.leftWeakLE_iff_rightRootInversions_subset.mp hle
    have hm : αtA2 ∈ csA2.rightRootInversions (tA2 * sA2) :=
      hsub (by simp [rightRootInversions_stA2])
    rw [rightRootInversions_tsA2, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact hm.elim hαs_ne_αt.symm hsum_ne_αt.symm
  have hnot_ts_st : ¬ csA2.LeftWeakLE (tA2 * sA2) (sA2 * tA2) := fun hle ↦ by
    have hsub := csA2.leftWeakLE_iff_rightRootInversions_subset.mp hle
    have hm : αsA2 ∈ csA2.rightRootInversions (sA2 * tA2) :=
      hsub (by simp [rightRootInversions_tsA2])
    rw [rightRootInversions_stA2, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact hm.elim hαs_ne_αt hαs_ne_sum
  have hmin_st :
      ∀ d ∈ carriers csA2 w0A2 (αsA2 + αtA2), csA2.LeftWeakLE d (sA2 * tA2) → d = sA2 * tA2 := by
    rw [hcar_sum]
    intro d hd hle
    rcases hd with rfl | rfl | rfl
    · rfl
    · exact absurd hle hnot_ts_st
    · have := hle.length_le
      rw [length_csA2_w0, length_csA2_st] at this
      omega
  have hmin_ts :
      ∀ d ∈ carriers csA2 w0A2 (αsA2 + αtA2), csA2.LeftWeakLE d (tA2 * sA2) → d = tA2 * sA2 := by
    rw [hcar_sum]
    intro d hd hle
    rcases hd with rfl | rfl | rfl
    · exact absurd hle hnot_st_ts
    · rfl
    · have := hle.length_le
      rw [length_csA2_w0, length_csA2_ts] at this
      omega
  have hno_least : ¬ ∃ p, IsLeastCarrier csA2 w0A2 (αsA2 + αtA2) p := by
    rintro ⟨p, hp⟩
    have hp_st : p = sA2 * tA2 :=
      hmin_st p hp.mem_carriers (hp.le_of_mem (by rw [hcar_sum]; simp))
    have hp_ts : p = tA2 * sA2 :=
      hmin_ts p hp.mem_carriers (hp.le_of_mem (by rw [hcar_sum]; simp))
    exact stA2_ne_tsA2 (hp_st.symm.trans hp_ts)
  exact ⟨braid_csA2, hcov_1_s, hcov_1_t, hcov_s_ts, hcov_t_st, hcov_ts_w0, hcov_st_w0,
    rightRootInversions_stA2, rightRootInversions_tsA2, hcar_s, hleast_s, hcar_sum,
    hmin_st, hmin_ts, hnot_st_ts, hnot_ts_st, hno_least⟩

end TypeA2Carriers

/-! ### Affine type `Ã₂` Coxeter system -/

section AffineA2System

/-- The Coxeter matrix of affine type `Ã₂` on `Fin 3`, with diagonal entries `1` and off-diagonal
entries `3`. -/
def affineA2Matrix : CoxeterMatrix (Fin 3) where
  M := Matrix.of fun i j ↦ if i = j then 1 else 3
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by
    fin_cases i <;> rfl
  off_diagonal i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Matrix-field unfolding of `affineA2Matrix`. -/
theorem affineA2Matrix_def :
    affineA2Matrix.M = Matrix.of fun i j ↦ if i = j then 1 else 3 := (rfl)

/-- Entrywise evaluation of `affineA2Matrix`. -/
@[simp, grind =]
theorem affineA2Matrix_apply (i j : Fin 3) :
    affineA2Matrix i j = if i = j then 1 else 3 := (rfl)

/-- Off-diagonal entries of `affineA2Matrix` equal `3`. -/
theorem affineA2Matrix_apply_of_ne {i j : Fin 3} (h : i ≠ j) :
    affineA2Matrix i j = 3 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- The canonical Coxeter system of affine type `Ã₂`. -/
noncomputable abbrev affineA2System : CoxeterSystem affineA2Matrix affineA2Matrix.Group :=
  affineA2Matrix.toCoxeterSystem

end AffineA2System

end Papers.arxiv_2609_27253

end
