module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Hilario, Rodrigo Salomão, Renato Vidal
   Martins, "Maximal singular curves over finite fields from elliptic and hyperelliptic curves",
   arXiv:2609.22557 (v3), https://arxiv.org/abs/2609.22557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.Maximal
public import Papers.arxiv_2609_22557.ConcreteCurves

import PaperLib.FieldTheory.Finite.AdmissibleGaussSum
import PaperLib.NumberTheory.ArithmeticGeometry.DiagonalHypersurface
import PaperLib.NumberTheory.GaussSum.JacobiSum
import PaperLib.NumberTheory.MulChar.MultiJacobi
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tafazolian's Maximality Theorem for `y² = x^m + 1` over `𝔽_{p^{2r}}`

Formalization of Tafazolian's theorem (`Fin. Fields Appl.` 18 (2012), 1013–1016, cited in
Section 3.5 of Hilario, Salomão, and Martins, `arXiv:2609.22557v3`): for every finite field `k`
of odd prime characteristic `p` and cardinality `p ^ (2 * r)` (`r ≥ 1`), and every odd positive
integer `m` dividing `p ^ r + 1`, the hyperelliptic curve `y² = x^m + 1` is smooth (squarefree)
over `k`, has genus `(m - 1) / 2`, admits `p ^ (2 * r) + 1 + (m - 1) * p ^ r` rational places,
and is maximal over `k`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Polynomial TauCeti
open scoped BigOperators

namespace Papers.arxiv_2609_22557

universe u

section Helpers

private theorem isPAdmissible_pow_add_one (p r : ℕ) (hp : 2 ≤ p) (hr : 0 < r) :
    Nat.IsPAdmissible p r (p ^ r + 1) := by
  rw [Nat.isPAdmissible_iff]
  refine ⟨hr, dvd_rfl, fun r' _ hdvd ↦ ?_⟩
  have hle : p ^ r + 1 ≤ p ^ r' + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < p)).mp (by omega)

/-- Degree of `X ^ m + 1` over any field for `0 < m`. -/
theorem natDegree_X_pow_add_one {k : Type*} [Field k] {m : ℕ} (hm : 0 < m) :
    (Polynomial.X ^ m + 1 : k[X]).natDegree = m := by
  have hlt : (1 : k[X]).natDegree < (Polynomial.X ^ m : k[X]).natDegree := by
    rw [natDegree_one, natDegree_X_pow]; exact hm
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private theorem two_ne_zero_of_charP {k : Type*} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p]
    (hp_odd : p ≠ 2) : (2 : k) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have h2le : 2 ≤ p := hp.two_le
  omega

private theorem mulChar_neg_one_eq_one_of_dvd {k : Type*} [Field k] [Fintype k] {p r d : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2) (hr : 0 < r) (hk : Fintype.card k = p ^ (2 * r))
    (hd : d ∣ p ^ r + 1) {χ₀ : MulChar k ℂ} (hχd : χ₀ ^ d = 1) :
    χ₀ (-1) = 1 := by
  classical
  have hp_odd' : Odd p := hp.odd_of_ne_two hp_odd
  have hpr_odd : Odd (p ^ r) := hp_odd'.pow
  obtain ⟨t, ht⟩ := hpr_odd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpr3 : 3 ≤ p ^ r := le_trans hp3 (Nat.le_self_pow hr.ne' p)
  have ht_pos : 0 < t := by omega
  have hsub : p ^ (2 * r) - 1 = 2 * ((p ^ r + 1) * t) := by
    have hsq : p ^ (2 * r) - 1 = (p ^ r + 1) * (p ^ r - 1) := by
      rw [mul_comm 2 r, pow_mul]
      simpa only [one_pow] using Nat.sq_sub_sq (p ^ r) 1
    rw [hsq, show p ^ r - 1 = 2 * t by omega]
    ring
  have hcard_u : Fintype.card kˣ = 2 * ((p ^ r + 1) * t) := by
    rw [Fintype.card_units, hk, hsub]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord_g : orderOf g = 2 * ((p ^ r + 1) * t) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  let z : kˣ := g ^ ((p ^ r + 1) * t)
  have hz_sq : z ^ 2 = 1 := by
    dsimp [z]
    rw [← pow_mul, mul_comm ((p ^ r + 1) * t) 2, ← hord_g, pow_orderOf_eq_one]
  have hz_ne : z ≠ 1 := by
    intro h1
    set N := (p ^ r + 1) * t
    have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos _) ht_pos
    have hdvd_g : orderOf g ∣ N := orderOf_dvd_of_pow_eq_one h1
    have hle : 2 * N ≤ N := hord_g ▸ Nat.le_of_dvd hN_pos hdvd_g
    omega
  have hz_val : (z : k) = -1 := by
    have hsq_k : ((z : kˣ) : k) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hz_sq, Units.val_one]
    have hne_k : (z : k) ≠ 1 := fun h ↦ hz_ne (Units.ext h)
    exact (sq_eq_one_iff.mp hsq_k).resolve_left hne_k
  obtain ⟨m, hm⟩ := hd
  rw [← hz_val]
  dsimp [z]
  rw [map_pow, ← MulChar.pow_apply_coe, hm, mul_assoc, pow_mul, hχd, one_pow,
    MulChar.one_apply_coe]

end Helpers

/-- Smoothness of `X ^ m + 1` over a field of prime characteristic `p` whenever `0 < m` and
`m ∣ p ^ r + 1` (`0 < r`). -/
theorem squarefree_X_pow_add_one_of_dvd_pow_add_one {k : Type*} [Field k] {p r m : ℕ}
    (hp : p.Prime) [CharP k p] (hr : 0 < r) (hm_pos : 0 < m) (hm_dvd : m ∣ p ^ r + 1) :
    Squarefree (Polynomial.X ^ m + 1 : k[X]) := by
  have hm_ne : (m : k) ≠ 0 := by
    intro hm0
    have hpm : p ∣ m := (CharP.cast_eq_zero_iff k p m).mp hm0
    have hp_dvd : p ∣ p ^ r + 1 := dvd_trans hpm hm_dvd
    have hp_pow : p ∣ p ^ r := dvd_pow_self p hr.ne'
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hp_pow).mp hp_dvd))
  refine Separable.squarefree ⟨1, -C (m : k)⁻¹ * X, ?_⟩
  simp only [derivative_add, derivative_X_pow, derivative_one, add_zero]
  have hmul : X * X ^ (m - 1) = (X ^ m : k[X]) := by
    rw [← pow_succ', Nat.sub_add_cancel hm_pos]
  calc
    1 * (X ^ m + 1) + (-C (m : k)⁻¹ * X) * (C (m : k) * X ^ (m - 1))
        = X ^ m + 1 - (C (m : k)⁻¹ * C (m : k)) * (X * X ^ (m - 1)) := by ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hm_ne, map_one, hmul]; ring

/-- Affine solution count for `y² = x^m + 1` over a finite field `k` of odd prime characteristic
`p` with `Nat.card k = p ^ (2 * r)` (`r ≥ 1`), when `m` is odd and `m ∣ p ^ r + 1`:
`#{(x, y) ∈ k × k | y² = x^m + 1} = p ^ (2 * r) + (m - 1) * p ^ r`. -/
theorem natCard_affineSolutions_pow_add_one {k : Type u} [Field k] [Finite k] {p r m : ℕ}
    (hp : p.Prime) [CharP k p] (hp_odd : p ≠ 2) (hr : 0 < r)
    (hk : Nat.card k = p ^ (2 * r)) (hm_odd : Odd m) (hm_dvd : m ∣ p ^ r + 1) :
    Nat.card {P : k × k | P.2 ^ 2 = P.1 ^ m + 1} = p ^ (2 * r) + (m - 1) * p ^ r := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have _ : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card k = p ^ (2 * r) := by rw [← Nat.card_eq_fintype_card, hk]
  set d := p ^ r + 1
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpr3 : 3 ≤ p ^ r := le_trans hp3 (Nat.le_self_pow hr.ne' p)
  have hd_gt : 2 < d := by omega
  have hd_sub : d ∣ Fintype.card k - 1 := by
    rw [hcard, mul_comm 2 r, pow_mul,
      show (p ^ r) ^ 2 - 1 = (p ^ r + 1) * (p ^ r - 1) by
        simpa only [one_pow] using Nat.sq_sub_sq (p ^ r) 1]
    exact dvd_mul_right d (p ^ r - 1)
  have hadm := isPAdmissible_pow_add_one p r hp.two_le hr
  obtain ⟨χ₀, ε, hord_χ₀, hε_pow, hgauss⟩ :=
    FiniteField.gaussSum_pow_of_isPAdmissible hcard hadm hd_gt hd_sub
  have hχ₀_d : χ₀ ^ d = 1 := by
    dsimp [d]
    rw [← hord_χ₀, pow_orderOf_eq_one]
  have hgauss_simp : ∀ j : ℕ, 1 ≤ j → j < d →
      gaussSum (χ₀ ^ j) (FiniteField.traceAddChar p k) = (p : ℂ) ^ r * ε ^ j := by
    intro j hj1 hjd
    have hg := hgauss j hj1 hjd
    have h2r_div : (2 * r) / (2 * r) = 1 := Nat.div_self (Nat.mul_pos two_pos hr)
    have hr_div : (2 * r) / 2 = r := Nat.mul_div_cancel_left r two_pos
    rw [h2r_div, hr_div] at hg
    simpa [pow_one] using hg
  have hχ₀_neg1 : χ₀ (-1) = 1 :=
    mulChar_neg_one_eq_one_of_dvd hp hp_odd hr hcard dvd_rfl hχ₀_d
  have hd_even : 2 ∣ d := by
    have hpr_odd : Odd (p ^ r) := (hp.odd_of_ne_two hp_odd).pow
    obtain ⟨t, ht⟩ := hpr_odd
    exact ⟨t + 1, by omega⟩
  let χ₂ : MulChar k ℂ := χ₀ ^ (d / 2)
  have hord_χ₂ : orderOf χ₂ = 2 := by
    dsimp [χ₂]
    obtain ⟨t, ht⟩ := hd_even
    have ht_pos : 0 < t := by omega
    have ht' : p ^ r + 1 = 2 * t := ht
    have hd2_eq : d / 2 = t := by
      dsimp [d]
      rw [ht', Nat.mul_div_cancel_left t two_pos]
    rw [hd2_eq, orderOf_pow' χ₀ ht_pos.ne', hord_χ₀, ht', Nat.gcd_eq_right (dvd_mul_left t 2),
      Nat.mul_div_cancel 2 ht_pos]
  have hχ₂_ne : χ₂ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord_χ₂
    omega
  have hgcd2 : Nat.gcd 2 (Fintype.card k - 1) = 2 :=
    Nat.gcd_eq_left (dvd_trans hd_even hd_sub)
  have hnt2 : MulChar.nontrivialTorsionFinset k ℂ 2 = {χ₂} := by
    rw [FiniteField.nontrivialTorsionFinset_eq_image two_pos (hord_χ₂.trans hgcd2.symm), hgcd2,
      Nat.Ico_succ_singleton, Finset.image_singleton, pow_one]
  have hm_pos : 0 < m := hm_odd.pos
  have hgcdm : Nat.gcd m (Fintype.card k - 1) = m :=
    Nat.gcd_eq_left (dvd_trans hm_dvd hd_sub)
  let ψm : MulChar k ℂ := χ₀ ^ (d / m)
  have hord_ψm : orderOf ψm = m := by
    dsimp [ψm]
    obtain ⟨q, hq⟩ := hm_dvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · exact hqp
    have hq' : p ^ r + 1 = m * q := hq
    have hdm_eq : d / m = q := by
      dsimp [d]
      rw [hq', Nat.mul_div_cancel_left q hm_pos]
    rw [hdm_eq, orderOf_pow' χ₀ hq_pos.ne', hord_χ₀, hq', Nat.gcd_eq_right (dvd_mul_left q m),
      Nat.mul_div_cancel m hq_pos]
  have hntm : MulChar.nontrivialTorsionFinset k ℂ m =
      (Finset.Ico 1 m).image (fun i ↦ ψm ^ i) :=
    (FiniteField.nontrivialTorsionFinset_eq_image hm_pos (hord_ψm.trans hgcdm.symm)).trans (by
      rw [hgcdm])
  have hfiber_sq : ∀ z : k, (Nat.card {y : k // y ^ 2 = z} : ℂ) = 1 + χ₂ z := by
    intro z
    rw [FiniteField.natCard_pow_eq_sum_nontrivialTorsionFinset two_pos z, hnt2,
      Finset.sum_singleton]
  have hfiber_pow : ∀ u : k, (Nat.card {x : k // x ^ m = u} : ℂ) =
      1 + ∑ i ∈ Finset.Ico 1 m, (χ₀ ^ (i * (d / m))) u := by
    intro u
    rw [FiniteField.natCard_pow_eq_sum_nontrivialTorsionFinset hm_pos u, hntm]
    have hinj : Set.InjOn (fun i ↦ ψm ^ i) (Finset.Ico 1 m) := by
      intro i hi j hj hij
      rw [Finset.coe_Ico, Set.mem_Ico] at hi hj
      exact pow_injOn_Iio_orderOf (hord_ψm ▸ hi.2) (hord_ψm ▸ hj.2) hij
    rw [Finset.sum_image (fun i hi j hj hij ↦ hinj hi hj hij)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [ψm]
    rw [← pow_mul, mul_comm (d / m) i]
  have hbij : {P : k × k // P.2 ^ 2 = P.1 ^ m + 1} ≃
      (u : k) × ({x : k // x ^ m = u} × {y : k // y ^ 2 = u + 1}) :=
    { toFun := fun ⟨P, hP⟩ ↦ ⟨P.1 ^ m, (⟨P.1, rfl⟩, ⟨P.2, hP⟩)⟩
      invFun := fun ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨(x, y), by rw [hx, hy]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, hx⟩, ⟨_, _⟩⟩ ↦ by subst hx; rfl }
  have hcard_nat : Nat.card {P : k × k | P.2 ^ 2 = P.1 ^ m + 1} =
      ∑ u : k, Nat.card {x : k // x ^ m = u} * Nat.card {y : k // y ^ 2 = u + 1} := by
    change Nat.card {P : k × k // P.2 ^ 2 = P.1 ^ m + 1} = _
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have hjac : ∀ i ∈ Finset.Ico 1 m,
      jacobiSum (χ₀ ^ (i * (d / m))) χ₂ = (p : ℂ) ^ r := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    set j := i * (d / m)
    have hdm : d / m * m = d := Nat.div_mul_cancel hm_dvd
    have hj1 : 1 ≤ j := Nat.mul_pos hi.1 (Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd) hm_pos)
    have hjd : j < d := by
      calc
        i * (d / m) < m * (d / m) :=
          Nat.mul_lt_mul_of_pos_right hi.2 (Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd) hm_pos)
        _ = d := by rw [mul_comm, hdm]
    have hχj_m : (χ₀ ^ j) ^ m = 1 := by
      rw [← pow_mul, show j * m = d * i by dsimp [j]; rw [mul_assoc, hdm, mul_comm],
        pow_mul, hχ₀_d, one_pow]
    have hχ₂_sq : χ₂ ^ 2 = 1 := by
      dsimp [χ₂]
      rw [← pow_mul, Nat.div_mul_cancel hd_even, hχ₀_d]
    have hprod_ne : χ₀ ^ j * χ₂ ≠ 1 := by
      intro hmul
      have hsq : (χ₀ ^ j) ^ 2 = 1 := by
        have hinv : χ₀ ^ j = χ₂⁻¹ := eq_inv_of_mul_eq_one_left hmul
        rw [hinv, inv_pow, hχ₂_sq, inv_one]
      have hord_dvd : orderOf (χ₀ ^ j) ∣ Nat.gcd 2 m :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hsq) (orderOf_dvd_of_pow_eq_one hχj_m)
      rw [hm_odd.coprime_two_left.gcd_eq_one, Nat.dvd_one] at hord_dvd
      have hχj_one : χ₀ ^ j = 1 := orderOf_eq_one_iff.mp hord_dvd
      have hdvd_j : orderOf χ₀ ∣ j := orderOf_dvd_of_pow_eq_one hχj_one
      rw [hord_χ₀] at hdvd_j
      exact absurd (Nat.le_of_dvd hj1 hdvd_j) (not_le_of_gt hjd)
    have hpow_mod : ∀ n : ℕ, χ₀ ^ n = χ₀ ^ (n % d) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n d]
      rw [pow_add, pow_mul, hχ₀_d, one_pow, one_mul]
    have hε_mod : ∀ n : ℕ, ε ^ n = ε ^ (n % d) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n d]
      rw [pow_add, pow_mul, hε_pow, one_pow, one_mul]
    set s := (j + d / 2) % d
    have hprod_eq : χ₀ ^ j * χ₂ = χ₀ ^ s := by
      dsimp [χ₂, s]
      rw [← pow_add, hpow_mod]
    have hs_lt : s < d := Nat.mod_lt _ (by omega)
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
      · rw [hs0, pow_zero] at hprod_eq
        exact absurd hprod_eq hprod_ne
      · exact hs_pos
    have hd2_1 : 1 ≤ d / 2 := by omega
    have hd2_lt : d / 2 < d := by omega
    have hψ_ne : FiniteField.traceAddChar p k ≠ 1 := FiniteField.traceAddChar_ne_one p k
    rw [MulChar.jacobiSum_complex_eq_gaussSum_mul_div hprod_ne hψ_ne, hprod_eq]
    rw [hgauss_simp j hj1 hjd, hgauss_simp (d / 2) hd2_1 hd2_lt, hgauss_simp s hs1 hs_lt]
    have hε_ne : ε ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by omega : d ≠ 0)] at hε_pow
      exact zero_ne_one hε_pow
    have hp_ne : (p : ℂ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hεs : ε ^ s = ε ^ j * ε ^ (d / 2) := by
      dsimp [s]
      rw [← hε_mod (j + d / 2), pow_add]
    rw [hεs]
    have hdenom : (p : ℂ) ^ r * (ε ^ j * ε ^ (d / 2)) ≠ 0 :=
      mul_ne_zero hp_ne (mul_ne_zero (pow_ne_zero _ hε_ne) (pow_ne_zero _ hε_ne))
    exact (div_eq_iff hdenom).mpr (by ring)
  have hsum_c : ((Nat.card {P : k × k | P.2 ^ 2 = P.1 ^ m + 1} : ℕ) : ℂ) =
      ((p ^ (2 * r) + (m - 1) * p ^ r : ℕ) : ℂ) := by
    rw [hcard_nat]
    push_cast
    simp_rw [hfiber_pow, hfiber_sq]
    have hexpand : ∀ u : k,
        (1 + ∑ i ∈ Finset.Ico 1 m, (χ₀ ^ (i * (d / m))) u) * (1 + χ₂ (u + 1)) =
          (1 + χ₂ (u + 1)) +
            ∑ i ∈ Finset.Ico 1 m, ((χ₀ ^ (i * (d / m))) u +
              (χ₀ ^ (i * (d / m))) u * χ₂ (u + 1)) := by
      intro u
      rw [add_mul, one_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum1 : (∑ _u : k, (1 : ℂ)) = (p : ℂ) ^ (2 * r) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
      push_cast
      rfl
    have hsum_χ₂ : ∑ u : k, χ₂ (u + 1) = 0 := by
      have hshift : ∑ u : k, χ₂ (u + 1) = ∑ u : k, χ₂ ((Equiv.addRight (1 : k)) u) := rfl
      rw [hshift, Equiv.sum_comp (Equiv.addRight (1 : k)) (fun v ↦ χ₂ v)]
      exact MulChar.sum_eq_zero_of_ne_one hχ₂_ne
    have hsum_char : ∀ i ∈ Finset.Ico 1 m,
        ∑ u : k, (χ₀ ^ (i * (d / m))) u = 0 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hdm : d / m * m = d := Nat.div_mul_cancel hm_dvd
      have hj1 : 1 ≤ i * (d / m) :=
        Nat.mul_pos hi.1 (Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd) hm_pos)
      have hjd : i * (d / m) < d := by
        calc
          i * (d / m) < m * (d / m) :=
            Nat.mul_lt_mul_of_pos_right hi.2
              (Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd) hm_pos)
          _ = d := by rw [mul_comm, hdm]
      have hne : χ₀ ^ (i * (d / m)) ≠ 1 := by
        intro h1
        have hdvd : orderOf χ₀ ∣ i * (d / m) := orderOf_dvd_of_pow_eq_one h1
        rw [hord_χ₀] at hdvd
        exact absurd (Nat.le_of_dvd hj1 hdvd) (not_le_of_gt hjd)
      exact MulChar.sum_eq_zero_of_ne_one hne
    have hsum_jac : ∀ i ∈ Finset.Ico 1 m,
        ∑ u : k, (χ₀ ^ (i * (d / m))) u * χ₂ (u + 1) = (p : ℂ) ^ r := by
      intro i hi
      have hhi := Finset.mem_Ico.mp hi
      have hj_ne : i * (d / m) ≠ 0 :=
        (Nat.mul_pos hhi.1 (Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd) hm_pos)).ne'
      have hsub : ∑ u : k, (χ₀ ^ (i * (d / m))) u * χ₂ (u + 1) =
          ∑ t : k, (χ₀ ^ (i * (d / m))) (-t) * χ₂ (1 - t) := by
        rw [← Equiv.sum_comp (Equiv.neg k) (fun t ↦ (χ₀ ^ (i * (d / m))) t * χ₂ (t + 1))]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Equiv.neg_apply, show (-t : k) + 1 = 1 - t by ring]
      rw [hsub]
      have hmul_neg : ∀ t : k,
          (χ₀ ^ (i * (d / m))) (-t) * χ₂ (1 - t) =
            (χ₀ ^ (i * (d / m))) (-1) * ((χ₀ ^ (i * (d / m))) t * χ₂ (1 - t)) := by
        intro t
        rw [show (-t : k) = (-1) * t by ring, map_mul, mul_assoc]
      simp_rw [hmul_neg, ← Finset.mul_sum]
      have hneg1 : (χ₀ ^ (i * (d / m))) (-1) = 1 := by
        rw [MulChar.pow_apply' χ₀ hj_ne (-1), hχ₀_neg1, one_pow]
      rw [hneg1, one_mul]
      exact hjac i hi
    rw [Finset.sum_comm]
    have hinner : ∑ i ∈ Finset.Ico 1 m,
        ∑ u : k, ((χ₀ ^ (i * (d / m))) u + (χ₀ ^ (i * (d / m))) u * χ₂ (u + 1)) =
        ((m - 1 : ℕ) : ℂ) * (p : ℂ) ^ r := by
      have hterm : ∀ i ∈ Finset.Ico 1 m,
          ∑ u : k, ((χ₀ ^ (i * (d / m))) u + (χ₀ ^ (i * (d / m))) u * χ₂ (u + 1)) =
            (p : ℂ) ^ r := by
        intro i hi
        rw [Finset.sum_add_distrib, hsum_char i hi, zero_add, hsum_jac i hi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hsum1, hsum_χ₂, add_zero, hinner]
  exact Nat.cast_injective hsum_c

/-- **Tafazolian's maximality theorem (odd-degree form)**: over any finite field `k` of odd prime
characteristic `p` with `Nat.card k = p ^ (2 * r)` (`r ≥ 1`), for every odd integer `m ≥ 1` with
`m ∣ p ^ r + 1`, the hyperelliptic curve `y² = x^m + 1` is squarefree, has genus `(m - 1) / 2`,
has `p ^ (2 * r) + 1 + (m - 1) * p ^ r` rational places, and is maximal over `k`. -/
theorem tafazolian_rationalPlaces_pow_add_one_of_odd {k : Type u} [Field k] [Finite k]
    {p r m : ℕ} (hp : p.Prime) [CharP k p] (hp_odd : p ≠ 2) (hr : 0 < r)
    (hk : Nat.card k = p ^ (2 * r)) (hm_odd : Odd m) (hm_dvd : m ∣ p ^ r + 1) :
    let f : k[X] := Polynomial.X ^ m + 1
    let _ : Fact (Odd f.natDegree) :=
      ⟨by rw [natDegree_X_pow_add_one hm_odd.pos]; exact hm_odd⟩
    Squarefree f ∧
      genus k (HyperellipticFF f) = (m - 1) / 2 ∧
      Nat.card {P : Place k (HyperellipticFF f) | P.degree = 1} =
        p ^ (2 * r) + 1 + (m - 1) * p ^ r ∧
      FunctionField.IsMaximal (isFunctionField_hyperellipticFF f) := by
  intro f instOdd
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_charP hp hp_odd
  have hf : Squarefree f := squarefree_X_pow_add_one_of_dvd_pow_add_one hp hr hm_odd.pos hm_dvd
  have hdeg_m : f.natDegree = m := natDegree_X_pow_add_one hm_odd.pos
  obtain ⟨g, hg⟩ := id hm_odd
  have hdeg : f.natDegree = 2 * g + 1 := by omega
  have hg_eq : g = (m - 1) / 2 := by omega
  have hgenus : genus k (HyperellipticFF f) = (m - 1) / 2 := by
    rw [← hg_eq]
    exact genus_hyperellipticFF h2 hf hdeg
  have hplaces : Nat.card {P : Place k (HyperellipticFF f) | P.degree = 1} =
      p ^ (2 * r) + 1 + (m - 1) * p ^ r := by
    rw [natCard_rationalPlaces_oddModel h2 hf instOdd.out (adjoin_hyperellipticY f)
      (hyperellipticY_sq f)]
    have hev : ∀ x : k, f.eval x = x ^ m + 1 := fun x ↦ by simp [f]
    simp_rw [hev]
    rw [natCard_affineSolutions_pow_add_one hp hp_odd hr hk hm_odd hm_dvd]
    ring
  have hmax : FunctionField.IsMaximal (isFunctionField_hyperellipticFF f) := by
    have hk_sq : Nat.card k = (p ^ r) ^ 2 := by rw [hk, mul_comm 2 r, pow_mul]
    rw [FunctionField.isMaximal_iff_of_natCard_eq_sq (isFunctionField_hyperellipticFF f) hk_sq]
    rw [TauCeti.rationalPlaceCard_def, ← Nat.card_coe_set_eq, hplaces, hgenus, ← hg_eq]
    rw [show (p ^ r) ^ 2 = p ^ (2 * r) by rw [← pow_mul, mul_comm r 2]]
    rw [show m - 1 = 2 * g by omega]
    ring
  exact ⟨hf, hgenus, hplaces, hmax⟩

/-- **Tafazolian's maximality theorem (genus-`g` form)**: over any finite field `k` of odd prime
characteristic `p` with `Nat.card k = p ^ (2 * r)` (`r ≥ 1`), for every `g : ℕ` such that
`2 * g + 1 ∣ p ^ r + 1`, the hyperelliptic curve `y² = x^(2g + 1) + 1` is smooth, has genus `g`,
admits `p ^ (2 * r) + 1 + 2 * g * p ^ r` rational places, and is maximal over `k`. -/
theorem tafazolian_rationalPlaces_pow_add_one {k : Type u} [Field k] [Finite k] {p r g : ℕ}
    (hp : p.Prime) [CharP k p] (hp_odd : p ≠ 2) (hr : 0 < r)
    (hk : Nat.card k = p ^ (2 * r)) (hdvd : 2 * g + 1 ∣ p ^ r + 1) :
    let f : k[X] := Polynomial.X ^ (2 * g + 1) + 1
    let _ : Fact (Odd f.natDegree) :=
      ⟨⟨g, natDegree_X_pow_add_one (Nat.succ_pos (2 * g))⟩⟩
    Squarefree f ∧
      genus k (HyperellipticFF f) = g ∧
      Nat.card {P : Place k (HyperellipticFF f) | P.degree = 1} =
        p ^ (2 * r) + 1 + 2 * g * p ^ r ∧
      FunctionField.IsMaximal (isFunctionField_hyperellipticFF f) := by
  intro f instOdd
  obtain ⟨hf, hgenus, hplaces, hmax⟩ :=
    tafazolian_rationalPlaces_pow_add_one_of_odd hp hp_odd hr hk ⟨g, rfl⟩ hdvd
  have hg_eq : (2 * g + 1 - 1) / 2 = g := by omega
  have hm_eq : 2 * g + 1 - 1 = 2 * g := by omega
  rw [hg_eq] at hgenus
  rw [hm_eq] at hplaces
  exact ⟨hf, hgenus, hplaces, hmax⟩

/-- Oddness of the degree of `X ^ (2 * g + 1) + 1` over any field. -/
theorem odd_natDegree_X_pow_add_one {k : Type*} [Field k] (g : ℕ) :
    Odd (Polynomial.X ^ (2 * g + 1) + 1 : k[X]).natDegree :=
  ⟨g, natDegree_X_pow_add_one (Nat.succ_pos (2 * g))⟩

/-- Genus corollary for `HyperellipticFF (X ^ (2 * g + 1) + 1)` with an explicit `Fact`
instance in scope. -/
theorem genus_hyperellipticFF_pow_add_one {k : Type u} [Field k] [Finite k] {p r g : ℕ}
    (hp : p.Prime) [CharP k p] (hp_odd : p ≠ 2) (hr : 0 < r)
    (hk : Nat.card k = p ^ (2 * r)) (hdvd : 2 * g + 1 ∣ p ^ r + 1)
    [Fact (Odd (Polynomial.X ^ (2 * g + 1) + 1 : k[X]).natDegree)] :
    genus k (HyperellipticFF (Polynomial.X ^ (2 * g + 1) + 1 : k[X])) = g :=
  (tafazolian_rationalPlaces_pow_add_one hp hp_odd hr hk hdvd).2.1

/-- Rational-place count corollary for `HyperellipticFF (X ^ (2 * g + 1) + 1)` with an explicit
`Fact` instance in scope. -/
theorem natCard_rationalPlaces_hyperellipticFF_pow_add_one {k : Type u} [Field k] [Finite k]
    {p r g : ℕ} (hp : p.Prime) [CharP k p] (hp_odd : p ≠ 2) (hr : 0 < r)
    (hk : Nat.card k = p ^ (2 * r)) (hdvd : 2 * g + 1 ∣ p ^ r + 1)
    [Fact (Odd (Polynomial.X ^ (2 * g + 1) + 1 : k[X]).natDegree)] :
    Nat.card {P : Place k (HyperellipticFF (Polynomial.X ^ (2 * g + 1) + 1 : k[X])) |
        P.degree = 1} =
      p ^ (2 * r) + 1 + 2 * g * p ^ r :=
  (tafazolian_rationalPlaces_pow_add_one hp hp_odd hr hk hdvd).2.2.1

/-- Maximality corollary for `HyperellipticFF (X ^ (2 * g + 1) + 1)` with an explicit `Fact`
instance in scope. -/
theorem isMaximal_hyperellipticFF_pow_add_one {k : Type u} [Field k] [Finite k] {p r g : ℕ}
    (hp : p.Prime) [CharP k p] (hp_odd : p ≠ 2) (hr : 0 < r)
    (hk : Nat.card k = p ^ (2 * r)) (hdvd : 2 * g + 1 ∣ p ^ r + 1)
    [Fact (Odd (Polynomial.X ^ (2 * g + 1) + 1 : k[X]).natDegree)] :
    FunctionField.IsMaximal
      (isFunctionField_hyperellipticFF (Polynomial.X ^ (2 * g + 1) + 1 : k[X])) :=
  (tafazolian_rationalPlaces_pow_add_one hp hp_odd hr hk hdvd).2.2.2

/-- Non-vacuity witness over `𝔽_81` (`p = 3`, `r = 2`, `g = 2`, `5 ∣ 3^2 + 1`):
`y² = x⁵ + 1` is smooth, of genus `2`, has `118` rational places, and is maximal over `𝔽_81`. -/
theorem tafazolian_witness_f81 :
    let f : F81[X] := Polynomial.X ^ (2 * 2 + 1) + 1
    let _ : Fact (Odd f.natDegree) := ⟨odd_natDegree_X_pow_add_one 2⟩
    Squarefree f ∧
      genus F81 (HyperellipticFF f) = 2 ∧
      Nat.card {P : Place F81 (HyperellipticFF f) | P.degree = 1} = 118 ∧
      FunctionField.IsMaximal (isFunctionField_hyperellipticFF f) := by
  have _ : CharP F81 3 := charP_of_injective_ringHom (algebraMap (ZMod 3) F81).injective 3
  have hk : Nat.card F81 = 3 ^ (2 * 2) := by rw [natCard_F81]; norm_num
  simpa only [show 3 ^ (2 * 2) + 1 + 2 * 2 * 3 ^ 2 = 118 by decide] using
    tafazolian_rationalPlaces_pow_add_one (k := F81) (p := 3) (r := 2) (g := 2)
      (by decide) (by decide) (by decide) hk (by decide)

/-- Maximality of the explicit `ConcreteCurves.fG2max` curve `y² = x⁵ + 1` over `𝔽_81`. -/
theorem isMaximal_f_g2max :
    FunctionField.IsMaximal (isFunctionField_hyperellipticFF fG2max) := by
  have hsq : Nat.card F81 = 9 ^ 2 := by rw [natCard_F81]; norm_num
  rw [FunctionField.isMaximal_iff_of_natCard_eq_sq (isFunctionField_hyperellipticFF fG2max) hsq,
    TauCeti.rationalPlaceCard_def, ← Nat.card_coe_set_eq, natCard_rationalPlaces_f_g2max,
    genus_f_g2max]
  norm_num

end Papers.arxiv_2609_22557
