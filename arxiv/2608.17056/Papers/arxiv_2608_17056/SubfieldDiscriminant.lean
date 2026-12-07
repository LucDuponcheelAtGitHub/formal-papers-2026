module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajano Pires da Nóbrega Neto, Antonio
   Aparecido de Andrade, Jéfferson Luiz Rocha Bastos, Robson Ricardo de Araujo, José Carmelo
   Interlando, "Algebraic Lattices Arising from Congruence Submodules in Subfields of $p$-th
   Cyclotomic Fields", arXiv:2608.17056 (v1), https://arxiv.org/abs/2608.17056v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_17056.CanonicalLattice

import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Cyclotomic Subfield Discriminants, Center Density Formula, and Trace Quadratic Form

This module formalizes the second half of Section 4 of *Algebraic Lattices
Arising from Congruence Submodules in Subfields of $p$-th Cyclotomic Fields* (`arXiv:2608.17056v1`),
computing the exact discriminant $D(K) = (-1)^{r_2} p^{s-1}$ of any intermediate field
$K \subseteq \mathbb{Q}(\zeta_p)$, deriving the cyclotomic center density formula, and
establishing the coordinate isomorphism $\varphi : \mathbb{Z}^s \simeq
\mathcal{O}_K$ (`coordIso`) together with the positive-definite quadratic form `traceFormVec`.

## Main declarations

- `Papers.arxiv_2608_17056.discr_subfield_eq`,
  `Papers.arxiv_2608_17056.abs_discr_subfield_eq`,
  `Papers.arxiv_2608_17056.sqrt_abs_discr_subfield_eq`,
  `Papers.arxiv_2608_17056.centerDensity_canonicalLattice_eq_of_isCyclotomic`,
  `Papers.arxiv_2608_17056.le_centerDensity_canonicalLattice`.
- `Papers.arxiv_2608_17056.coordIso`, `Papers.arxiv_2608_17056.coordIso_apply`,
  `Papers.arxiv_2608_17056.coordIso_symm_apply`,
  `Papers.arxiv_2608_17056.traceFormVec`, `Papers.arxiv_2608_17056.traceFormVec_def`,
  `Papers.arxiv_2608_17056.traceFormVec_smul`,
  `Papers.arxiv_2608_17056.traceFormVec_eq_trace_mul_conj`,
  `Papers.arxiv_2608_17056.traceFormVec_nonneg`,
  `Papers.arxiv_2608_17056.traceFormVec_pos`.

## Source correspondence

Corresponds to Section 4 of `first-paper_versao_17_ago.tex`
(`arXiv:2608.17056v1`):
- Discriminant $D(K) = \pm p^{s-1}$ and Equation (4) (`first-paper_versao_17_ago.tex:225`):
  `discr_subfield_eq`, `abs_discr_subfield_eq`, `sqrt_abs_discr_subfield_eq`,
  `centerDensity_canonicalLattice_eq_of_isCyclotomic`, `le_centerDensity_canonicalLattice`.
- Isomorphism $\varphi : \mathbb{Z}^s \to \mathcal{O}_K$ and trace quadratic form $\phi$:
  `coordIso`, `coordIso_apply`, `coordIso_symm_apply`, `traceFormVec`, `traceFormVec_def`,
  `traceFormVec_smul`, `traceFormVec_eq_trace_mul_conj`, `traceFormVec_nonneg`,
  `traceFormVec_pos`.

## Formalization Notes

None.
-/

public section

open Algebra IntermediateField IsCyclotomicExtension Module NumberField

namespace Papers.arxiv_2608_17056

section ExactDiscriminantHelpers

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

private lemma prime_pos' : 0 < p := (Fact.out : p.Prime).pos
private lemma prime_ne_zero' : p ≠ 0 := (Fact.out : p.Prime).ne_zero

private lemma exists_primitive_root_mod'' (q : ℕ) [Fact q.Prime] :
    ∃ u : ℕ, orderOf (u : ZMod q) = q - 1 := by
  obtain ⟨u0, hu0⟩ := (@ZMod.isCyclic_units_prime q Fact.out).exists_generator
  refine ⟨(u0 : ZMod q).val, ?_⟩
  rw [ZMod.natCast_zmod_val, ← Units.coeHom_apply u0,
    orderOf_injective (Units.coeHom (ZMod q)) Units.coeHom_injective,
    (ZMod.orderOf_eq_pred_iff_zpowers_eq_top u0).mpr]
  ext x; simpa using hu0 x

private lemma u_pow_half_eq_neg_one {u : ℕ} (hu : orderOf (u : ZMod p) = p - 1) (hp2 : p ≠ 2) :
    (u : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨m, hm⟩ := hp_odd
  have hm_pos : 0 < m := by have := (Fact.out : p.Prime).two_le; omega
  have hdiv : (p - 1) / 2 = m := by omega
  rw [hdiv]
  let uU : (ZMod p)ˣ := (ZMod.isUnit_natCast_of_orderOf_eq_pred hu).unit
  have hu_eq : (u : ZMod p) = uU := (IsUnit.unit_spec _).symm
  have hord : orderOf uU = 2 * m := by
    rw [ZMod.orderOf_unit_eq_pred_of_natCast hu]; omega
  have hsq : ((u : ZMod p) ^ m) ^ 2 = 1 := by
    rw [hu_eq, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm m 2,
      ← hord, pow_orderOf_eq_one, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hneg1
  · exfalso
    have h1u : uU ^ m = 1 := Units.ext (by
      change ((uU ^ m : (ZMod p)ˣ) : ZMod p) = 1
      rw [Units.val_pow_eq_pow_val, ← hu_eq]
      exact h1)
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1u
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd hm_pos hdvd
    omega
  · exact hneg1

private lemma u_pow_modEq_iff' {u : ℕ} (hu : orderOf (u : ZMod p) = p - 1) (a b : ℕ) :
    (u : ZMod p) ^ a = (u : ZMod p) ^ b ↔ a ≡ b [MOD p - 1] := by
  let uU : (ZMod p)ˣ := (ZMod.isUnit_natCast_of_orderOf_eq_pred hu).unit
  have hu_spec : (uU : ZMod p) = (u : ZMod p) := IsUnit.unit_spec _
  have hord : orderOf uU = p - 1 := ZMod.orderOf_unit_eq_pred_of_natCast hu
  rw [← hu_spec, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.ext_iff,
    ← zpow_natCast uU a, ← zpow_natCast uU b, zpow_eq_zpow_iff_modEq, hord, Int.natCast_modEq_iff]

private lemma coe_trace_ringOfIntegers {K : IntermediateField ℚ L} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (y : 𝓞 K) :
    (Algebra.trace ℤ (𝓞 K) y : ℚ) = Algebra.trace ℚ K (y : K) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  let bZ := normalBasisZ K hζ u hu
  let bQ := normalBasisQ K hζ u hu
  rw [Algebra.trace_eq_matrix_trace bZ, Algebra.trace_eq_matrix_trace bQ, Matrix.trace,
    Matrix.trace, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_apply,
    Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Algebra.coe_lmul_eq_mul, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', LinearMap.mul_apply']
  have hco : ∀ z : 𝓞 K, ((bZ.repr z i : ℤ) : ℚ) = bQ.repr (z : K) i := fun z ↦ by
    have hz : (z : K) = ∑ j, ((bZ.repr z j : ℤ) : ℚ) • bQ j := by
      have hsr := congrArg (algebraMap (𝓞 K) K) (bZ.sum_repr z).symm
      rw [map_sum] at hsr
      refine hsr.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hb : algebraMap (𝓞 K) K (bZ j) = bQ j := by
        change ((normalBasisZ K hζ u hu j : 𝓞 K) : K) = normalBasisQ K hζ u hu j
        rw [coe_normalBasisZ, normalBasisQ_apply]
      rw [map_zsmul, hb, Int.cast_smul_eq_zsmul]
    conv_rhs => rw [hz, map_sum]
    simp only [map_smul, bQ.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hy_eq : (y : K) * bQ i = ((y * bZ i : 𝓞 K) : K) := by
    change (y : K) * normalBasisQ K hζ u hu i = ((y * normalBasisZ K hζ u hu i : 𝓞 K) : K)
    simp [coe_normalBasisZ, normalBasisQ_apply]
  rw [hy_eq]
  exact hco (y * bZ i)

private lemma dvd_u_pow_add_iff {u : ℕ} (hu : orderOf (u : ZMod p) = p - 1) (hp2 : p ≠ 2)
    (a b : ℕ) :
    p ∣ u ^ a + u ^ b ↔ a ≡ b + (p - 1) / 2 [MOD p - 1] := by
  have h1 : p ∣ u ^ a + u ^ b ↔ (u : ZMod p) ^ a = -((u : ZMod p) ^ b) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
      add_eq_zero_iff_eq_neg]
  rw [h1]
  have hmul : -((u : ZMod p) ^ b) = (u : ZMod p) ^ (b + (p - 1) / 2) := by
    rw [pow_add, u_pow_half_eq_neg_one hu hp2]; ring
  rw [hmul, u_pow_modEq_iff' hu]

private lemma card_pairs_dvd_u_pow_even {u s r : ℕ} (hu : orderOf (u : ZMod p) = p - 1)
    (hp2 : p ≠ 2) (hrs : r * s = p - 1) (heven : Even r) (i j : Fin s) :
    (Finset.univ.filter (fun kl : Fin r × Fin r ↦
      p ∣ u ^ ((kl.1 : ℕ) * s + (i : ℕ)) + u ^ ((kl.2 : ℕ) * s + (j : ℕ)))).card =
      if i = j then r else 0 := by
  obtain ⟨m, hm⟩ := heven
  have hr_eq : r = 2 * m := by omega
  have hhalf : (p - 1) / 2 = m * s := by
    have : p - 1 = 2 * (m * s) := by rw [← hrs, hr_eq]; ring
    omega
  have hr_pos : 0 < r := by
    have : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
    nlinarith
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hfilter : ∀ kl : Fin r × Fin r,
      p ∣ u ^ ((kl.1 : ℕ) * s + (i : ℕ)) + u ^ ((kl.2 : ℕ) * s + (j : ℕ)) ↔
        i = j ∧ (kl.1 : ℕ) = ((kl.2 : ℕ) + m) % r := by
    intro kl
    rw [dvd_u_pow_add_iff hu hp2, hhalf, Nat.ModEq]
    constructor
    · intro hmod
      have h1 : ((p - 1 : ℕ) : ℤ) ∣ ((kl.1 : ℕ) * s + (i : ℕ) : ℤ) -
          ((kl.2 : ℕ) * s + (j : ℕ) + m * s : ℤ) := by
        have hz := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
        push_cast at hz ⊢
        exact hz
      have hsdvd : (s : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := by
        obtain ⟨t, ht⟩ := h1
        refine ⟨(r : ℤ) * t - ((kl.1 : ℤ) - (kl.2 : ℤ) - m), ?_⟩
        have hrsZ : ((p - 1 : ℕ) : ℤ) = (r : ℤ) * (s : ℤ) := by exact_mod_cast hrs.symm
        rw [hrsZ] at ht
        linarith
      have hij : i = j := by
        have hbd : |(i : ℤ) - (j : ℤ)| < (s : ℤ) := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
        exact Fin.ext (by have := Int.eq_zero_of_abs_lt_dvd hsdvd hbd; omega)
      refine ⟨hij, ?_⟩
      subst hij
      have hkl : ((kl.1 : ℕ) * s) % (r * s) = (((kl.2 : ℕ) + m) * s) % (r * s) := by
        have hz : ((p - 1 : ℕ) : ℤ) ∣ ((kl.1 : ℤ) * s - ((kl.2 : ℤ) + m) * s) := by
          obtain ⟨t, ht⟩ := h1
          exact ⟨t, by linarith⟩
        have hnat := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hz).symm
        rw [Nat.ModEq, ← hrs] at hnat
        exact hnat
      rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hkl
      exact Nat.eq_of_mul_eq_mul_right (Fin.pos i) (by rwa [Nat.mod_eq_of_lt kl.1.2] at hkl)
    · rintro ⟨rfl, hk⟩
      rw [← hrs, show (kl.2 : ℕ) * s + (i : ℕ) + m * s = ((kl.2 : ℕ) + m) * s + (i : ℕ) by ring]
      have hz : ((r * s : ℕ) : ℤ) ∣
          ((kl.1 : ℤ) * s + (i : ℤ) - (((kl.2 : ℤ) + m) * s + (i : ℤ))) := by
        have hk_mod : (kl.1 : ℕ) ≡ (kl.2 : ℕ) + m [MOD r] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt kl.1.2]; exact hk
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk_mod.symm)
        push_cast at ht
        refine ⟨t, ?_⟩
        have ht' : (kl.1 : ℤ) - ((kl.2 : ℤ) + m) = (r : ℤ) * t := by linarith
        calc (kl.1 : ℤ) * s + (i : ℤ) - (((kl.2 : ℤ) + m) * s + (i : ℤ))
            = ((kl.1 : ℤ) - ((kl.2 : ℤ) + m)) * s := by ring
          _ = (r : ℤ) * t * s := by rw [ht']
          _ = ((r * s : ℕ) : ℤ) * t := by push_cast; ring
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hz).symm
  split_ifs with hij
  · subst hij
    refine (Finset.card_bij (fun (kl : Fin r × Fin r) _ ↦ kl.2) (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_).trans (Fintype.card_fin r)
    · intro a ha b hb hab
      have ha' := (hfilter a).mp (Finset.mem_filter.mp ha).2
      have hb' := (hfilter b).mp (Finset.mem_filter.mp hb).2
      exact Prod.ext (Fin.ext (by rw [ha'.2, hb'.2, hab])) hab
    · intro l _
      refine ⟨(⟨((l : ℕ) + m) % r, Nat.mod_lt _ hr_pos⟩, l), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hfilter _).mpr ⟨rfl, rfl⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro kl _ h
    exact hij ((hfilter kl).mp h).1

private lemma card_pairs_dvd_u_pow_odd {u s r : ℕ} (hu : orderOf (u : ZMod p) = p - 1)
    (hp2 : p ≠ 2) (hrs : r * s = p - 1) (hodd : Odd r) (i j : Fin s) :
    (Finset.univ.filter (fun kl : Fin r × Fin r ↦
      p ∣ u ^ ((kl.1 : ℕ) * s + (i : ℕ)) + u ^ ((kl.2 : ℕ) * s + (j : ℕ)))).card =
      if (i : ℕ) = ((j : ℕ) + s / 2) % s then r else 0 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hs_even : Even s := by
    rcases Nat.even_or_odd s with hs | hs
    · exact hs
    · exfalso
      have hmul : Odd (r * s) := hodd.mul hs
      rw [hrs] at hmul
      obtain ⟨k, hk⟩ := hp_odd
      exact (Nat.not_even_iff_odd.mpr hmul) ⟨k, by omega⟩
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨h, hh⟩ := hs_even
  have hs_eq : s = 2 * h := by omega
  have hsh : s / 2 = h := by omega
  have hs_pos : 0 < s := Fin.pos i
  have hh_pos : 0 < h := by omega
  have hr_pos : 0 < r := by
    have : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
    nlinarith
  have hhalf : (p - 1) / 2 = m * s + h := by
    have : p - 1 = 2 * (m * s + h) := by rw [← hrs, hm, hs_eq]; ring
    omega
  have hfilter : ∀ kl : Fin r × Fin r,
      p ∣ u ^ ((kl.1 : ℕ) * s + (i : ℕ)) + u ^ ((kl.2 : ℕ) * s + (j : ℕ)) ↔
        (i : ℕ) = ((j : ℕ) + h) % s ∧
          (kl.1 : ℕ) = (if (j : ℕ) < h then ((kl.2 : ℕ) + m) % r
            else ((kl.2 : ℕ) + m + 1) % r) := by
    intro kl
    rw [dvd_u_pow_add_iff hu hp2, hhalf, Nat.ModEq]
    constructor
    · intro hmod
      have h1 : ((p - 1 : ℕ) : ℤ) ∣ ((kl.1 : ℕ) * s + (i : ℕ) : ℤ) -
          ((kl.2 : ℕ) * s + (j : ℕ) + (m * s + h) : ℤ) := by
        have hz := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
        push_cast at hz ⊢
        exact hz
      have hsdvd : (s : ℤ) ∣ ((i : ℤ) - ((j : ℤ) + h)) := by
        obtain ⟨t, ht⟩ := h1
        refine ⟨(r : ℤ) * t - ((kl.1 : ℤ) - (kl.2 : ℤ) - m), ?_⟩
        have hrsZ : ((p - 1 : ℕ) : ℤ) = (r : ℤ) * (s : ℤ) := by exact_mod_cast hrs.symm
        rw [hrsZ] at ht
        linarith
      have hij : (i : ℕ) = ((j : ℕ) + h) % s := by
        have hi_lt : (i : ℕ) < 2 * h := by have := i.2; omega
        have hj_lt : (j : ℕ) < 2 * h := by have := j.2; omega
        by_cases hjh : (j : ℕ) < h
        · have hbd : |(i : ℤ) - ((j : ℤ) + h)| < (s : ℤ) := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
          have h0 := Int.eq_zero_of_abs_lt_dvd hsdvd hbd
          have hmod_lt : (j : ℕ) + h < s := by omega
          rw [Nat.mod_eq_of_lt hmod_lt]
          omega
        · have hsdvd' : (s : ℤ) ∣ ((i : ℤ) - ((j : ℤ) + h - s)) := by
            obtain ⟨q, hq⟩ := hsdvd
            exact ⟨q + 1, by linarith⟩
          have hbd : |(i : ℤ) - ((j : ℤ) + h - s)| < (s : ℤ) :=
            abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
          have h0 := Int.eq_zero_of_abs_lt_dvd hsdvd' hbd
          have heq : ((j : ℕ) + h) % s = (j : ℕ) + h - s := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [heq]; omega
      refine ⟨hij, ?_⟩
      by_cases hjh : (j : ℕ) < h
      · simp only [hjh, ↓reduceIte]
        have hi_eq : (i : ℕ) = (j : ℕ) + h := by
          rw [hij]; exact Nat.mod_eq_of_lt (by omega)
        have hkl : ((kl.1 : ℕ) * s) % (r * s) = (((kl.2 : ℕ) + m) * s) % (r * s) := by
          have hz : ((p - 1 : ℕ) : ℤ) ∣ ((kl.1 : ℤ) * s - ((kl.2 : ℤ) + m) * s) := by
            obtain ⟨t, ht⟩ := h1
            have hi' : (i : ℤ) = (j : ℤ) + h := by exact_mod_cast hi_eq
            exact ⟨t, by linarith⟩
          have hnat := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hz).symm
          rw [Nat.ModEq, ← hrs] at hnat
          exact hnat
        rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hkl
        exact Nat.eq_of_mul_eq_mul_right hs_pos (by rwa [Nat.mod_eq_of_lt kl.1.2] at hkl)
      · simp only [hjh, ↓reduceIte]
        have hi_eq : (i : ℕ) + s = (j : ℕ) + h := by
          have := j.2
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hij
          omega
        have hkl : ((kl.1 : ℕ) * s) % (r * s) = (((kl.2 : ℕ) + m + 1) * s) % (r * s) := by
          have hz : ((p - 1 : ℕ) : ℤ) ∣ ((kl.1 : ℤ) * s - ((kl.2 : ℤ) + m + 1) * s) := by
            obtain ⟨t, ht⟩ := h1
            have hi' : (i : ℤ) + s = (j : ℤ) + h := by exact_mod_cast hi_eq
            exact ⟨t, by linarith⟩
          have hnat := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hz).symm
          rw [Nat.ModEq, ← hrs] at hnat
          exact hnat
        rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hkl
        exact Nat.eq_of_mul_eq_mul_right hs_pos (by rwa [Nat.mod_eq_of_lt kl.1.2] at hkl)
    · rintro ⟨hij, hk⟩
      rw [← hrs]
      by_cases hjh : (j : ℕ) < h
      · simp only [hjh, ↓reduceIte] at hk
        have hi_eq : (i : ℕ) = (j : ℕ) + h := by
          rw [hij]; exact Nat.mod_eq_of_lt (by omega)
        have hk_mod : (kl.1 : ℕ) ≡ (kl.2 : ℕ) + m [MOD r] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt kl.1.2]; exact hk
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk_mod.symm)
        push_cast at ht
        have hz : ((r * s : ℕ) : ℤ) ∣
            ((kl.1 : ℤ) * s + (i : ℤ) - ((kl.2 : ℤ) * s + (j : ℤ) + (m * s + h))) := by
          refine ⟨t, ?_⟩
          have ht' : (kl.1 : ℤ) - ((kl.2 : ℤ) + m) = (r : ℤ) * t := by linarith
          have hi' : (i : ℤ) = (j : ℤ) + h := by exact_mod_cast hi_eq
          push_cast
          linear_combination (s : ℤ) * ht' + hi'
        exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hz).symm
      · simp only [hjh, ↓reduceIte] at hk
        have hi_eq : (i : ℕ) + s = (j : ℕ) + h := by
          have := j.2
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hij
          omega
        have hk_mod : (kl.1 : ℕ) ≡ (kl.2 : ℕ) + m + 1 [MOD r] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt kl.1.2]; exact hk
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk_mod.symm)
        push_cast at ht
        have hz : ((r * s : ℕ) : ℤ) ∣
            ((kl.1 : ℤ) * s + (i : ℤ) - ((kl.2 : ℤ) * s + (j : ℤ) + (m * s + h))) := by
          refine ⟨t, ?_⟩
          have ht' : (kl.1 : ℤ) - ((kl.2 : ℤ) + m + 1) = (r : ℤ) * t := by linarith
          have hi' : (i : ℤ) + s = (j : ℤ) + h := by exact_mod_cast hi_eq
          push_cast
          linear_combination (s : ℤ) * ht' + hi'
        exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hz).symm
  rw [hsh]
  split_ifs with hij
  · refine (Finset.card_bij (fun (kl : Fin r × Fin r) _ ↦ kl.2) (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_).trans (Fintype.card_fin r)
    · intro a ha b hb hab
      have ha' := (hfilter a).mp (Finset.mem_filter.mp ha).2
      have hb' := (hfilter b).mp (Finset.mem_filter.mp hb).2
      exact Prod.ext (Fin.ext (by rw [ha'.2, hb'.2, hab])) hab
    · intro l _
      refine ⟨(⟨if (j : ℕ) < h then ((l : ℕ) + m) % r else ((l : ℕ) + m + 1) % r,
        by split_ifs <;> exact Nat.mod_lt _ hr_pos⟩, l), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hfilter _).mpr ⟨hij, by split_ifs <;> rfl⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro kl _ h
    exact hij ((hfilter kl).mp h).1

private lemma trace_normalBasis_mul {K : IntermediateField ℚ L} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1)
    (hp2 : p ≠ 2) (i j : Fin (Module.finrank ℚ K)) :
    let b := normalBasisZ K hζ u hu
    let r := (p - 1) / Module.finrank ℚ K
    (Algebra.trace ℤ (𝓞 K) (b i * b j) : ℚ) =
      if Even r then
        (if i = j then (p : ℚ) - r else -(r : ℚ))
      else
        (if (i : ℕ) = ((j : ℕ) + Module.finrank ℚ K / 2) % Module.finrank ℚ K then
          (p : ℚ) - r
        else -(r : ℚ)) := by
  dsimp only
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have : FiniteDimensional K L := Module.Finite.right ℚ K L
  let s := Module.finrank ℚ K
  let r := (p - 1) / s
  have hs_dvd : s ∣ p - 1 := finrank_subfield_dvd K
  have hrs : r * s = p - 1 := Nat.div_mul_cancel hs_dvd
  have hs_pos : 0 < s := Module.finrank_pos
  have hr_pos : 0 < r :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) hs_dvd) hs_pos
  rw [coe_trace_ringOfIntegers hζ u hu]
  have htrL : Algebra.trace ℚ L (((normalBasisZ K hζ u hu i * normalBasisZ K hζ u hu j : 𝓞 K) :
      K) : L) = (r : ℚ) * Algebra.trace ℚ K
        ((normalBasisZ K hζ u hu i * normalBasisZ K hζ u hu j : 𝓞 K) : K) := by
    have htrans := Algebra.trace_trace (R := ℚ) (S := K) (T := L)
      (algebraMap K L ((normalBasisZ K hζ u hu i * normalBasisZ K hζ u hu j : 𝓞 K) : K))
    rw [Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul,
      finrank_over_subfield_eq (p := p) K] at htrans
    exact htrans.symm
  have hprod : (((normalBasisZ K hζ u hu i * normalBasisZ K hζ u hu j : 𝓞 K) : K) : L) =
      ∑ kl : Fin r × Fin r,
        ζ ^ (u ^ ((kl.1 : ℕ) * s + (i : ℕ)) + u ^ ((kl.2 : ℕ) * s + (j : ℕ))) := by
    have hmul : (((normalBasisZ K hζ u hu i * normalBasisZ K hζ u hu j : 𝓞 K) : K) : L) =
        ((normalBasisQ K hζ u hu i : K) : L) * ((normalBasisQ K hζ u hu j : K) : L) := by
      simp [coe_normalBasisZ, normalBasisQ_apply]
    rw [hmul, coe_normalBasisQ K hζ u hu i, coe_normalBasisQ K hζ u hu j,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ (u ^ (k * s + (i : ℕ)))) r,
      ← Fin.sum_univ_eq_sum_range (fun l ↦ ζ ^ (u ^ (l * s + (j : ℕ)))) r,
      Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ (pow_add ζ _ _).symm
  have htr_sum : Algebra.trace ℚ L
      (((normalBasisZ K hζ u hu i * normalBasisZ K hζ u hu j : 𝓞 K) : K) : L) =
      (p : ℚ) * ((Finset.univ.filter (fun kl : Fin r × Fin r ↦
        p ∣ u ^ ((kl.1 : ℕ) * s + (i : ℕ)) + u ^ ((kl.2 : ℕ) * s + (j : ℕ)))).card : ℚ) -
      (r : ℚ) * (r : ℚ) := by
    rw [hprod, map_sum]
    simp_rw [trace_zeta_pow hζ]
    have hsplit : ∀ kl : Fin r × Fin r,
        (if p ∣ u ^ ((kl.1 : ℕ) * s + (i : ℕ)) + u ^ ((kl.2 : ℕ) * s + (j : ℕ))
          then (p : ℚ) - 1 else -1) =
        (if p ∣ u ^ ((kl.1 : ℕ) * s + (i : ℕ)) + u ^ ((kl.2 : ℕ) * s + (j : ℕ))
          then (p : ℚ) else 0) - 1 := fun _ ↦ by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [htr_sum] at htrL
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr_pos.ne')
  rw [← htrL]
  change (p : ℚ) * ((Finset.univ.filter (fun kl : Fin r × Fin r ↦
        p ∣ u ^ ((kl.1 : ℕ) * s + (i : ℕ)) + u ^ ((kl.2 : ℕ) * s + (j : ℕ)))).card : ℚ) -
      (r : ℚ) * (r : ℚ) =
    (r : ℚ) * (if Even r then (if i = j then (p : ℚ) - r else -(r : ℚ))
      else (if (i : ℕ) = ((j : ℕ) + s / 2) % s then (p : ℚ) - r else -(r : ℚ)))
  rcases Nat.even_or_odd r with heven | hodd
  · simp only [heven, ↓reduceIte, card_pairs_dvd_u_pow_even hu hp2 hrs heven i j]
    split_ifs <;> push_cast <;> ring
  · have hne : ¬ Even r := Nat.not_even_iff_odd.mpr hodd
    simp only [hne, ↓reduceIte, card_pairs_dvd_u_pow_odd hu hp2 hrs hodd i j]
    split_ifs <;> push_cast <;> ring

private def prefixSwap (h : ℕ) : ∀ k : ℕ, k ≤ h → Equiv.Perm (Fin (2 * h))
  | 0, _ => 1
  | k + 1, hk =>
      Equiv.swap ⟨k, by omega⟩ ⟨k + h, by omega⟩ * prefixSwap h k (Nat.le_of_succ_le hk)

private lemma sign_prefixSwap (h k : ℕ) (hk : k ≤ h) :
    Equiv.Perm.sign (prefixSwap h k hk) = (-1 : ℤˣ) ^ k := by
  induction k with
  | zero => simp [prefixSwap]
  | succ k ih =>
    rw [prefixSwap, map_mul, ih (Nat.le_of_succ_le hk), Equiv.Perm.sign_swap]
    · rw [pow_succ']
    · intro heq
      have hval := congrArg Fin.val heq
      simp only at hval
      omega

private lemma prefixSwap_apply (h k : ℕ) (hk : k ≤ h) (x : Fin (2 * h)) :
    (prefixSwap h k hk x : ℕ) =
      if (x : ℕ) < k then (x : ℕ) + h
      else if h ≤ (x : ℕ) ∧ (x : ℕ) < h + k then (x : ℕ) - h
      else (x : ℕ) := by
  induction k with
  | zero =>
    have hx : ¬ (x : ℕ) < 0 := Nat.not_lt_zero _
    simp [prefixSwap, hx]
  | succ k ih =>
    have hx2 : (x : ℕ) < 2 * h := x.2
    rw [prefixSwap, Equiv.Perm.mul_apply]
    have hx := ih (Nat.le_of_succ_le hk)
    by_cases hlt : (x : ℕ) < k
    · have hy_ne1 : prefixSwap h k (Nat.le_of_succ_le hk) x ≠ ⟨k, by omega⟩ :=
        Fin.ne_of_val_ne (by rw [hx]; dsimp only; split_ifs; omega)
      have hy_ne2 : prefixSwap h k (Nat.le_of_succ_le hk) x ≠ ⟨k + h, by omega⟩ :=
        Fin.ne_of_val_ne (by rw [hx]; dsimp only; split_ifs; omega)
      rw [Equiv.swap_apply_of_ne_of_ne hy_ne1 hy_ne2, hx]
      split_ifs <;> omega
    · by_cases hxk : (x : ℕ) = k
      · have hy_eq : prefixSwap h k (Nat.le_of_succ_le hk) x = ⟨k, by omega⟩ :=
          Fin.ext (by rw [hx]; dsimp only; split_ifs <;> omega)
        rw [hy_eq, Equiv.swap_apply_left]
        dsimp only; split_ifs <;> omega
      · by_cases hmid : h ≤ (x : ℕ) ∧ (x : ℕ) < h + k
        · have hy_ne1 : prefixSwap h k (Nat.le_of_succ_le hk) x ≠ ⟨k, by omega⟩ :=
            Fin.ne_of_val_ne (by rw [hx]; dsimp only; split_ifs; omega)
          have hy_ne2 : prefixSwap h k (Nat.le_of_succ_le hk) x ≠ ⟨k + h, by omega⟩ :=
            Fin.ne_of_val_ne (by rw [hx]; dsimp only; split_ifs; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hy_ne1 hy_ne2, hx]
          split_ifs <;> omega
        · by_cases hxkh : (x : ℕ) = k + h
          · have hy_eq : prefixSwap h k (Nat.le_of_succ_le hk) x = ⟨k + h, by omega⟩ :=
              Fin.ext (by rw [hx]; dsimp only; split_ifs; omega)
            rw [hy_eq, Equiv.swap_apply_right]
            dsimp only; split_ifs <;> omega
          · have hy_ne1 : prefixSwap h k (Nat.le_of_succ_le hk) x ≠ ⟨k, by omega⟩ :=
              Fin.ne_of_val_ne (by rw [hx]; dsimp only; split_ifs; omega)
            have hy_ne2 : prefixSwap h k (Nat.le_of_succ_le hk) x ≠ ⟨k + h, by omega⟩ :=
              Fin.ne_of_val_ne (by rw [hx]; dsimp only; split_ifs; omega)
            rw [Equiv.swap_apply_of_ne_of_ne hy_ne1 hy_ne2, hx]
            split_ifs <;> omega

private lemma prefixSwap_self_apply_mod (h : ℕ) (x : Fin (2 * h)) :
    (prefixSwap h h le_rfl x : ℕ) = ((x : ℕ) + h) % (2 * h) := by
  rw [prefixSwap_apply]
  have hx := x.2
  split_ifs with h1 h2
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · have hm : ((x : ℕ) + h) % (2 * h) = ((x : ℕ) + h - 2 * h) % (2 * h) :=
      Nat.mod_eq_sub_mod (by omega)
    rw [hm, Nat.mod_eq_of_lt (by omega)]
    omega
  · exfalso; omega

end ExactDiscriminantHelpers

section ExactDiscriminant

variable (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

include hL in
/-- Exact discriminant of any intermediate field $K \subseteq L$ of degree $s = [K : \mathbb{Q}]$:
$D(K) = (-1)^{r_2(K)} p^{s - 1}$. -/
theorem discr_subfield_eq (K : IntermediateField ℚ L) :
    NumberField.discr K =
      (-1 : ℤ) ^ InfinitePlace.nrComplexPlaces K * (p : ℤ) ^ (Module.finrank ℚ K - 1) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  let ζ : L := IsCyclotomicExtension.zeta p ℚ L
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ L
  obtain ⟨u, hu⟩ := exists_primitive_root_mod'' p
  let s := Module.finrank ℚ K
  let r := (p - 1) / s
  have hs_dvd : s ∣ p - 1 := finrank_subfield_dvd K
  have hrs : r * s = p - 1 := Nat.div_mul_cancel hs_dvd
  have hs_pos : 0 < s := Module.finrank_pos
  by_cases hp2 : p = 2
  · have hs1 : s = 1 := Nat.dvd_one.mp (by simpa [hp2] using hs_dvd)
    have hr2 : InfinitePlace.nrComplexPlaces K = 0 :=
      nrComplexPlaces_subfield_eq_zero K (Or.inl hp2)
    have hdiscr_deg : (discr K : ℚ) = (1 : ℚ) := by
      let bZ := normalBasisZ K hζ u hu
      have hbZ_discr := congrArg (Int.cast (R := ℚ)) (NumberField.discr_eq_discr K bZ)
      rw [← hbZ_discr, Algebra.discr_def]
      have hmat : Matrix.det (Algebra.traceMatrix ℤ bZ) = 1 := by
        let e : Fin s ≃ Fin 1 := finCongr hs1
        rw [← Matrix.det_reindex_self e (Algebra.traceMatrix ℤ bZ), Matrix.det_unique]
        have h0 : (bZ (e.symm 0) : L) = (-1 : L) := by
          have hr1 : r = 1 := by dsimp only [r]; rw [hp2, hs1]
          have hbz : ((bZ (e.symm 0) : 𝓞 K) : L) =
              ((thetaGen K u hu ^ (e.symm 0 : ℕ)) (traceGen K ζ) : L) := by
            rw [coe_normalBasisZ]
          rw [hbz, coe_thetaGen_pow_traceGen K hζ u hu, show (e.symm 0 : ℕ) = 0 from by
            dsimp only [e]; rfl, show (p - 1) / Module.finrank ℚ K = 1 from hr1,
            Finset.range_one, Finset.sum_singleton, zero_mul, add_zero, pow_zero, pow_one]
          have hζ_sq : ζ ^ 2 = 1 := hp2 ▸ hζ.pow_eq_one
          have hζ_ne : ζ ≠ 1 := fun h1 ↦ (Fact.out : p.Prime).one_lt.ne'
            (hp2 ▸ hζ.unique (h1 ▸ IsPrimitiveRoot.one))
          have hfac : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ_sq
          exact eq_neg_of_add_eq_zero_left
            ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne))
        have hmul1 : bZ (e.symm 0) * bZ (e.symm 0) = 1 := by
          apply FaithfulSMul.algebraMap_injective (𝓞 K) K
          apply Subtype.val_injective
          change ((bZ (e.symm 0) : K) : L) * ((bZ (e.symm 0) : K) : L) = 1
          rw [h0]; ring
        change Algebra.trace ℤ (𝓞 K) (bZ (e.symm 0) * bZ (e.symm 0)) = 1
        rw [hmul1]
        have htr : ((Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) : ℤ) : ℚ) = 1 := by
          rw [coe_trace_ringOfIntegers hζ u hu]
          have h1 : ((1 : 𝓞 K) : K) = algebraMap ℚ K 1 := by simp
          rw [h1, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
            show Module.finrank ℚ K = 1 from hs1, Nat.cast_one]
        exact_mod_cast htr
      exact_mod_cast hmat
    rw [hr2, show Module.finrank ℚ K = 1 from hs1, Nat.sub_self, pow_zero, pow_zero, mul_one]
    exact_mod_cast hdiscr_deg
  · apply Int.cast_injective (α := ℚ)
    let bZ := normalBasisZ K hζ u hu
    rw [← NumberField.discr_eq_discr K bZ, Algebra.discr_def]
    let T : Matrix (Fin s) (Fin s) ℚ := (Algebra.traceMatrix ℤ bZ).map (Int.castRingHom ℚ)
    have hdetT : ((Algebra.traceMatrix ℤ bZ).det : ℚ) = T.det := by
      dsimp only [T]
      exact RingHom.map_det (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ bZ)
    rw [hdetT]
    have hdiag_det :
        (Matrix.diagonal (fun _ : Fin s ↦ (p : ℚ)) +
          Matrix.vecMulVec (fun _ : Fin s ↦ -(r : ℚ)) (fun _ : Fin s ↦ (1 : ℚ))).det =
        (p : ℚ) ^ (s - 1) := by
      rw [Matrix.det_diagonal_add_vecMulVec _ _ _ (fun _ ↦ Nat.cast_ne_zero.mpr prime_ne_zero')]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul,
        Finset.sum_const, nsmul_eq_mul]
      have hrsQ : (s : ℚ) * (r : ℚ) = (p : ℚ) - 1 := by
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
        exact_mod_cast (by zify [hp1] at hrs ⊢; linarith)
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr prime_ne_zero'
      have hs_pow : (p : ℚ) ^ s = (p : ℚ) ^ (s - 1) * (p : ℚ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hs_pos, pow_add, pow_one]
      rw [hs_pow]
      calc (p : ℚ) ^ (s - 1) * (p : ℚ) * (1 + (s : ℚ) * (-(r : ℚ) / (p : ℚ)))
          = (p : ℚ) ^ (s - 1) * ((p : ℚ) - (s : ℚ) * (r : ℚ)) := by
            field_simp [hpQ]; ring
        _ = (p : ℚ) ^ (s - 1) * 1 := by rw [hrsQ]; ring
        _ = (p : ℚ) ^ (s - 1) := mul_one _
    rcases Nat.even_or_odd r with heven | hodd
    · have hr2 : InfinitePlace.nrComplexPlaces K = 0 :=
        nrComplexPlaces_subfield_eq_zero K (Or.inr heven)
      have hT_eq : T = Matrix.diagonal (fun _ : Fin s ↦ (p : ℚ)) +
          Matrix.vecMulVec (fun _ : Fin s ↦ -(r : ℚ)) (fun _ : Fin s ↦ (1 : ℚ)) := by
        ext i j
        change ((Algebra.traceMatrix ℤ bZ i j : ℤ) : ℚ) = _
        rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          trace_normalBasis_mul hζ u hu hp2 i j]
        have heven' : Even ((p - 1) / Module.finrank ℚ K) := heven
        simp only [heven', ↓reduceIte, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.vecMulVec_apply]
        split_ifs <;> ring
      rw [hT_eq, hdiag_det, hr2, pow_zero, one_mul]
      push_cast; rfl
    · have hr2_eq : 2 * InfinitePlace.nrComplexPlaces K = s :=
        two_mul_nrComplexPlaces_subfield K hp2 hodd
      let h := InfinitePlace.nrComplexPlaces K
      let e : Fin (2 * h) ≃ Fin s := finCongr hr2_eq
      let π : Equiv.Perm (Fin s) :=
        Equiv.permCongr e (prefixSwap h h le_rfl)
      have hπ_apply : ∀ j : Fin s, (π j : ℕ) = ((j : ℕ) + s / 2) % s := fun j ↦ by
        have hsh : s / 2 = h := by omega
        rw [hsh]
        change ((e (prefixSwap h h le_rfl (e.symm j))) : ℕ) = ((j : ℕ) + h) % s
        rw [finCongr_apply_coe, prefixSwap_self_apply_mod, finCongr_symm_apply_coe, hr2_eq]
      have hT_sub : T.submatrix id π = Matrix.diagonal (fun _ : Fin s ↦ (p : ℚ)) +
          Matrix.vecMulVec (fun _ : Fin s ↦ -(r : ℚ)) (fun _ : Fin s ↦ (1 : ℚ)) := by
        ext i j
        change ((Algebra.traceMatrix ℤ bZ i (π j) : ℤ) : ℚ) = _
        rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          trace_normalBasis_mul hζ u hu hp2 i (π j)]
        have hne' : ¬ Even ((p - 1) / Module.finrank ℚ K) := Nat.not_even_iff_odd.mpr hodd
        simp only [hne', ↓reduceIte, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.vecMulVec_apply, hπ_apply]
        have hmod_iff : (i : ℕ) = (((j : ℕ) + s / 2) % s + s / 2) % s ↔ i = j := by
          have hs_even : s = 2 * (s / 2) := by omega
          have hi := i.2
          have hj := j.2
          rw [Fin.ext_iff]
          by_cases hjh : (j : ℕ) < s / 2
          · have hm1 : ((j : ℕ) + s / 2) % s = (j : ℕ) + s / 2 := Nat.mod_eq_of_lt (by omega)
            rw [hm1]
            have hm2 : ((j : ℕ) + s / 2 + s / 2) % s = (j : ℕ) := by
              rw [show (j : ℕ) + s / 2 + s / 2 = (j : ℕ) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            rw [hm2]
          · have hm1 : ((j : ℕ) + s / 2) % s = (j : ℕ) + s / 2 - s := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hm1]
            have hm2 : ((j : ℕ) + s / 2 - s + s / 2) % s = (j : ℕ) := by
              rw [show (j : ℕ) + s / 2 - s + s / 2 = (j : ℕ) by omega, Nat.mod_eq_of_lt hj]
            rw [hm2]
        split_ifs with h1 h2 h2
        · ring
        · exfalso; exact h2 (hmod_iff.mp h1)
        · exfalso; exact h1 (hmod_iff.mpr h2)
        · ring
      have hdet_perm : (T.submatrix id π).det = (Equiv.Perm.sign π : ℚ) * T.det := by
        rw [← Matrix.det_transpose (T.submatrix id π), Matrix.transpose_submatrix,
          Matrix.det_permute, Matrix.det_transpose]
      have hsign : (Equiv.Perm.sign π : ℚ) = (-1 : ℚ) ^ h := by
        rw [Equiv.Perm.sign_permCongr, sign_prefixSwap]
        simp
      rw [hT_sub, hdiag_det, hsign] at hdet_perm
      have hdet_eq : T.det = (-1 : ℚ) ^ h * (p : ℚ) ^ (s - 1) := by
        have hsq1 : (-1 : ℚ) ^ h * (-1 : ℚ) ^ h = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        calc T.det = ((-1 : ℚ) ^ h * (-1 : ℚ) ^ h) * T.det := by rw [hsq1, one_mul]
          _ = (-1 : ℚ) ^ h * ((-1 : ℚ) ^ h * T.det) := mul_assoc _ _ _
          _ = (-1 : ℚ) ^ h * (p : ℚ) ^ (s - 1) := by rw [hdet_perm]
      rw [hdet_eq]
      push_cast; rfl

include hL in
/-- Absolute discriminant of any intermediate field $K \subseteq L$ of degree
$s = [K : \mathbb{Q}]$: $|D(K)| = p^{s - 1}$. -/
theorem abs_discr_subfield_eq (K : IntermediateField ℚ L) :
    |NumberField.discr K| = (p : ℤ) ^ (Module.finrank ℚ K - 1) := by
  rw [discr_subfield_eq p K, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _)]

include hL in
/-- Square root of $|D(K)|$ for $K \subseteq L$ of degree $s = [K : \mathbb{Q}]$:
$\sqrt{|D(K)|} = p^{(s - 1) / 2}$. -/
theorem sqrt_abs_discr_subfield_eq (K : IntermediateField ℚ L) :
    Real.sqrt |(NumberField.discr K : ℝ)| =
      (p : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) := by
  have hcast : |(NumberField.discr K : ℝ)| = (p : ℝ) ^ (Module.finrank ℚ K - 1) := by
    exact_mod_cast abs_discr_subfield_eq p K
  rw [hcast, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
  congr 1
  have hs1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hsub : ((Module.finrank ℚ K - 1 : ℕ) : ℝ) = (Module.finrank ℚ K : ℝ) - 1 := by
    rw [Nat.cast_sub hs1, Nat.cast_one]
  rw [hsub, mul_one_div]

include hL in
/-- Cyclotomic center density identity for any finite-index submodule
$\mathcal{M} \le \mathcal{O}_K$:
$\delta(\sigma(\mathcal{M})) =
\frac{\rho^{s/2}}{2^s p^{(s-1)/2} [\mathcal{O}_K : \mathcal{M}]}$. -/
theorem centerDensity_canonicalLattice_eq_of_isCyclotomic (K : IntermediateField ℚ L)
    (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] :
    ZLattice.centerDensity (canonicalLattice K M) =
      (traceFormMin p K M) ^ ((Module.finrank ℚ K : ℝ) / 2) /
        ((2 : ℝ) ^ Module.finrank ℚ K * (p : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
          (M.cardQuot : ℝ)) := by
  rw [centerDensity_canonicalLattice_subfield_eq p K M, sqrt_abs_discr_subfield_eq p K]

include hL in
/-- Lower bound on the center density of $\sigma(\mathcal{M})$ from a uniform lower bound on
$\mathrm{Tr}_{K/\mathbb{Q}}(x \overline{x})$ for nonzero $x \in \mathcal{M}$. -/
theorem le_centerDensity_canonicalLattice (K : IntermediateField ℚ L) (M : Submodule ℤ (𝓞 K))
    [Finite (𝓞 K ⧸ M)] {d : ℝ} (hd : 0 ≤ d)
    (hmin : ∀ x ∈ M, x ≠ 0 → d ≤ (Algebra.trace ℚ K ((x : K) * conjSubfield p K (x : K)) : ℝ)) :
    d ^ ((Module.finrank ℚ K : ℝ) / 2) /
        ((2 : ℝ) ^ Module.finrank ℚ K * (p : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
          (M.cardQuot : ℝ)) ≤
      ZLattice.centerDensity (canonicalLattice K M) := by
  rw [centerDensity_canonicalLattice_eq_of_isCyclotomic p K M]
  have hle : d ≤ traceFormMin p K M := (le_traceFormMin_iff p K M).mpr hmin
  have hnum : d ^ ((Module.finrank ℚ K : ℝ) / 2) ≤
      (traceFormMin p K M) ^ ((Module.finrank ℚ K : ℝ) / 2) :=
    Real.rpow_le_rpow hd hle (by positivity)
  have hden_nn : 0 ≤ (2 : ℝ) ^ Module.finrank ℚ K *
      (p : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) * (M.cardQuot : ℝ) := by
    have : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    positivity
  exact div_le_div_of_nonneg_right hnum hden_nn

end ExactDiscriminant

section CoordinateIsoAndQuadraticForm

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

/-- The $\mathbb{Z}$-module isomorphism $\varphi : \mathbb{Z}^s \simeq \mathcal{O}_K$ induced by
the integral normal basis $\{t, \theta(t), \dots, \theta^{s-1}(t)\}$. -/
@[expose] noncomputable def coordIso (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) :
    (Fin (Module.finrank ℚ K) → ℤ) ≃ₗ[ℤ] 𝓞 K :=
  (normalBasisZ K hζ u hu).equivFun.symm

/-- Evaluation of `coordIso` in $K$:
$\varphi(\mathbf{a}) = \sum_{i=0}^{s-1} a_i \theta^i(t)$. -/
@[simp]
theorem coordIso_apply (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (a : Fin (Module.finrank ℚ K) → ℤ) :
    ((coordIso K hζ u hu a : 𝓞 K) : K) =
      ∑ i : Fin (Module.finrank ℚ K), a i • (thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ) := by
  change algebraMap (𝓞 K) K ((normalBasisZ K hζ u hu).equivFun.symm a) = _
  rw [Basis.equivFun_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul]
  exact congrArg (a i • ·) (coe_normalBasisZ K hζ u hu i)

/-- Coordinate evaluation of `(coordIso ...).symm`: $\varphi^{-1}(x) = \mathrm{repr}(x)$. -/
@[simp]
theorem coordIso_symm_apply (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (x : 𝓞 K) :
    (coordIso K hζ u hu).symm x = (normalBasisZ K hζ u hu).repr x := rfl

/-- The integral trace quadratic form $\phi : \mathbb{Z}^s \to \mathbb{Z}$ given by
$\phi(\mathbf{a}) = p \sum_{i=0}^{s-1} a_i^2 - \frac{p - 1}{s} (\sum_{i=0}^{s-1} a_i)^2$. -/
@[expose] def traceFormVec (p s : ℕ) (a : Fin s → ℤ) : ℤ :=
  (p : ℤ) * ∑ i : Fin s, a i ^ 2 - (((p - 1) / s : ℕ) : ℤ) * (∑ i : Fin s, a i) ^ 2

/-- Unfolding identity for `traceFormVec`. -/
theorem traceFormVec_def (p s : ℕ) (a : Fin s → ℤ) :
    traceFormVec p s a =
      (p : ℤ) * ∑ i : Fin s, a i ^ 2 - (((p - 1) / s : ℕ) : ℤ) * (∑ i : Fin s, a i) ^ 2 := rfl

/-- Scaling identity for `traceFormVec`: $\phi(c \cdot \mathbf{a}) = c^2 \phi(\mathbf{a})$. -/
theorem traceFormVec_smul (p s : ℕ) (c : ℤ) (a : Fin s → ℤ) :
    traceFormVec p s (c • a) = c ^ 2 * traceFormVec p s a := by
  simp only [traceFormVec_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

include hL in
/-- Compatibility of `traceFormVec` with the subfield trace form:
$\phi(\mathbf{a}) = \mathrm{Tr}_{K/\mathbb{Q}}(\varphi(\mathbf{a}) \overline{\varphi(\mathbf{a})})$.
-/
theorem traceFormVec_eq_trace_mul_conj (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1)
    (a : Fin (Module.finrank ℚ K) → ℤ) :
    (traceFormVec p (Module.finrank ℚ K) a : ℚ) = Algebra.trace ℚ K
      (((coordIso K hζ u hu a : 𝓞 K) : K) *
        conjSubfield p K ((coordIso K hζ u hu a : 𝓞 K) : K)) := by
  have htr := trace_mul_conjSubfield_normalBasisZ K hζ u hu (coordIso K hζ u hu a)
  dsimp only at htr
  have hrep : (normalBasisZ K hζ u hu).repr (coordIso K hζ u hu a) = a := by
    change (coordIso K hζ u hu).symm (coordIso K hζ u hu a) = a
    exact (coordIso K hζ u hu).symm_apply_apply a
  rw [hrep] at htr
  rw [htr]
  rfl

include hL in
private lemma traceFormVec_pos_of_ne_zero (K : IntermediateField ℚ L)
    {a : Fin (Module.finrank ℚ K) → ℤ} (ha : a ≠ 0) :
    0 < traceFormVec p (Module.finrank ℚ K) a := by
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ L
  obtain ⟨u, hu⟩ := exists_primitive_root_mod'' p
  have hx0 : coordIso K hζ u hu a ≠ 0 := by
    intro h0
    apply ha
    rw [← (coordIso K hζ u hu).symm_apply_apply a, h0, map_zero]
  have hpos : (0 : ℚ) < traceFormVec p (Module.finrank ℚ K) a := by
    rw [traceFormVec_eq_trace_mul_conj K hζ u hu a]
    exact trace_mul_conjSubfield_pos K hx0
  exact_mod_cast hpos

include hL in
/-- `traceFormVec` is nonnegative on $\mathbb{Z}^s$. -/
theorem traceFormVec_nonneg (K : IntermediateField ℚ L) (a : Fin (Module.finrank ℚ K) → ℤ) :
    0 ≤ traceFormVec p (Module.finrank ℚ K) a := by
  by_cases ha : a = 0
  · subst ha
    simp [traceFormVec_def]
  · exact (traceFormVec_pos_of_ne_zero K ha).le

include hL in
/-- `traceFormVec` is positive-definite on $\mathbb{Z}^s$: $\phi(\mathbf{a}) > 0$ for every
$\mathbf{a} \ne 0$. -/
theorem traceFormVec_pos (K : IntermediateField ℚ L) {a : Fin (Module.finrank ℚ K) → ℤ}
    (ha : a ≠ 0) :
    0 < traceFormVec p (Module.finrank ℚ K) a :=
  traceFormVec_pos_of_ne_zero K ha

end CoordinateIsoAndQuadraticForm

end Papers.arxiv_2608_17056
