module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiaqi Liao, Guiying Yan, "An Erdős-Ko-Rado result for some principal series representations",
arXiv:2604.01953 (v2), https://arxiv.org/abs/2604.01953. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2604_01953.CharacterTable

import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Evaluation of the Derangement Character Sums $\sigma_C, \sigma_D, \sigma_E^{(1)}, \sigma_E^{(2)}$

This module proves Lemma `\label{sum1}` from Section 4.3 of the paper, giving exact evaluations
for the character sums `sigmaC`, `sigmaD`, `sigmaE1`, and `sigmaE2` across both nonzero and
complementary zero divisibility regimes when $q$ is odd and $q - 1 = \ell \cdot m$ with $\ell$ an
odd prime not dividing $m$.

## Main declarations

- `sigmaC_eq`, `sigmaC_of_q_sub_one_dvd`, `sigmaC_of_m_dvd_not_ell`, `sigmaC_of_not_m_dvd`.
- `sigmaD_eq_sigmaC_mul`, `sigmaD_of_m_dvd_m_dvd_ell_dvd`, `sigmaD_of_m_dvd_m_dvd_not_ell`,
  `sigmaD_of_not_m_dvd_q_sub_one_dvd`, `sigmaD_of_not_m_dvd_m_dvd_not_ell`,
  `sigmaD_of_not_m_dvd_add`.
- `sigmaE1_eq`, `sigmaE1_eq_neg_sigmaC`, `sigmaE1_of_q_sub_one_dvd`, `sigmaE1_of_m_dvd_not_ell`,
  `sigmaE1_of_not_m_dvd`.
- `sigmaE2_eq`, `sigmaE2_of_q_sub_one_dvd`, `sigmaE2_of_m_dvd_not_ell`,
  `sigmaE2_of_half_q_sub_one_dvd_not_m_dvd`, `sigmaE2_of_half_m_dvd_not_m_not_ell`,
  `sigmaE2_of_not_half_m_dvd`.

## Source correspondence

- `EPS260402.tex` (`arXiv:2604.01953v2`):
  - Section 4.3, Lemma `\label{sum1}` (lines 590–675). The standing cuspidal condition $q + 1
    \nmid r$
    from Table 12.5 and line 654 of the proof is made explicit in `sigmaE1_eq_neg_sigmaC` and its
    case corollaries.
-/

@[expose] public section

namespace Papers.arxiv_2604_01953

open scoped BigOperators

section Sum1Lemma

private lemma sum_primitiveRoot_zpow {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (k : ℤ) :
    ∑ i ∈ Finset.range n, ζ ^ (k * (i : ℤ)) = if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
  by_cases hdvd : (n : ℤ) ∣ k
  · rw [ite_eq_left hdvd]
    obtain ⟨t, rfl⟩ := hdvd
    have h1 : ∀ i ∈ Finset.range n, ζ ^ ((n : ℤ) * t * (i : ℤ)) = 1 := fun i _ ↦ by
      rw [mul_assoc, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hdvd]
    let w : ℂ := ζ ^ k
    have hw_ne : w ≠ 1 := by rwa [ne_eq, hζ.zpow_eq_one_iff_dvd]
    have hw_pow : w ^ n = 1 := by
      dsimp [w]; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        hζ.pow_eq_one, one_zpow]
    have hgeom : (∑ i ∈ Finset.range n, w ^ i) * (w - 1) = 0 := by
      rw [geom_sum_mul, hw_pow, sub_self]
    have hsum0 : ∑ i ∈ Finset.range n, w ^ i = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne)
    refine Eq.trans ?_ hsum0
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [w]
    rw [← zpow_natCast, ← zpow_mul]

private lemma sum_periodic_mul_range {d n : ℕ} (f : ℕ → ℂ) (hf : ∀ i, f (i + n) = f i) :
    ∑ i ∈ Finset.range (d * n), f i = (d : ℂ) * ∑ i ∈ Finset.range n, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hshift : ∑ i ∈ Finset.range n, f (d * n + i) = ∑ i ∈ Finset.range n, f i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      clear ih
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Nat.succ_mul, add_right_comm, hf, ihd]
    rw [hshift, Nat.cast_succ]
    ring

private lemma factor_pos_of_card_sub_one {F : Type*} [Field F] [Fintype F] {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) : 0 < ℓ ∧ 0 < m := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hℓ : 0 < ℓ := by
    rcases eq_or_ne ℓ 0 with rfl | h0
    · rw [zero_mul] at hfactor; omega
    · omega
  have hm : 0 < m := by
    rcases eq_or_ne m 0 with rfl | h0
    · rw [mul_zero] at hfactor; omega
    · omega
  exact ⟨hℓ, hm⟩

private lemma sum_range_zeta_mul_ell {F : Type*} [Field F] [Fintype F] {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) (k : ℤ) :
    ∑ j ∈ Finset.range m, zeta F ^ (k * (ℓ : ℤ) * (j : ℤ)) =
      if (m : ℤ) ∣ k then (m : ℂ) else 0 := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨hℓ_pos, _⟩ := factor_pos_of_card_sub_one hfactor
  have hper : ∀ j, zeta F ^ (k * (ℓ : ℤ) * (j + m : ℕ)) =
      zeta F ^ (k * (ℓ : ℤ) * (j : ℤ)) := fun j ↦ by
    have hexp : k * (ℓ : ℤ) * ((j + m : ℕ) : ℤ) =
        k * (ℓ : ℤ) * (j : ℤ) + ((Fintype.card F - 1 : ℕ) : ℤ) * k := by
      rw [hfactor]; push_cast; ring
    rw [hexp, zpow_add₀ (zeta_ne_zero F), zpow_mul (zeta F) ((Fintype.card F - 1 : ℕ) : ℤ),
      zpow_natCast, (isPrimitiveRoot_zeta F).pow_eq_one, one_zpow, mul_one]
  have hmul_ℓ := sum_periodic_mul_range (d := ℓ) (n := m)
    (fun j ↦ zeta F ^ (k * (ℓ : ℤ) * (j : ℤ))) hper
  have hsum_big : ∑ i ∈ Finset.range (Fintype.card F - 1), zeta F ^ (k * (ℓ : ℤ) * (i : ℤ)) =
      if (m : ℤ) ∣ k then (ℓ : ℂ) * (m : ℂ) else 0 := by
    rw [sum_primitiveRoot_zpow (isPrimitiveRoot_zeta F) (k * (ℓ : ℤ))]
    have hdvd_iff : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ k * (ℓ : ℤ) ↔ (m : ℤ) ∣ k := by
      rw [hfactor, Nat.cast_mul, mul_comm k (ℓ : ℤ)]
      exact Int.mul_dvd_mul_iff_left (by positivity : (ℓ : ℤ) ≠ 0)
    simp only [hdvd_iff]
    rw [hfactor, Nat.cast_mul]
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_pos.ne'
  apply mul_left_cancel₀ hℓC
  have hmul_ℓ' : (ℓ : ℂ) * ∑ j ∈ Finset.range m, zeta F ^ (k * (ℓ : ℤ) * (j : ℤ)) =
      ∑ i ∈ Finset.range (Fintype.card F - 1), zeta F ^ (k * (ℓ : ℤ) * (i : ℤ)) := by
    have := hmul_ℓ.symm
    rwa [show ℓ * m = Fintype.card F - 1 from hfactor.symm] at this
  rw [hmul_ℓ', hsum_big]
  split_ifs <;> ring

private lemma two_dvd_of_card_sub_one_eq_mul {F : Type*} [Fintype F] {ℓ m : ℕ}
    (hF : Odd (Fintype.card F)) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) : 2 ∣ m := by
  obtain ⟨k, hk⟩ := hF
  have h2q : 2 ∣ Fintype.card F - 1 := ⟨k, by omega⟩
  rw [hfactor] at h2q
  have hcop : Nat.Coprime 2 ℓ := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
    obtain ⟨t, ht⟩ := hℓ_odd
    omega
  exact hcop.dvd_of_dvd_mul_left h2q

private lemma coprime_card_add_one_ell {F : Type*} [Field F] [Fintype F] {ℓ m : ℕ}
    (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) : Nat.Coprime (Fintype.card F + 1) ℓ := by
  refine (hℓ_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq1 : ℓ ∣ Fintype.card F - 1 := ⟨m, hfactor⟩
  have h2_eq : (Fintype.card F + 1) - (Fintype.card F - 1) = 2 := by omega
  have hℓ2 : ℓ ∣ 2 := h2_eq ▸ Nat.dvd_sub hdvd hq1
  obtain ⟨t, ht⟩ := hℓ_odd
  have hle := Nat.le_of_dvd (by decide) hℓ2
  have h2le := hℓ_prime.two_le
  omega

private lemma card_sub_one_dvd_iff {F : Type*} [Field F] [Fintype F] {ℓ m : ℕ}
    (hℓ_prime : Nat.Prime ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ) :
    (Fintype.card F - 1 : ℤ) ∣ r ↔ (ℓ : ℤ) ∣ r ∧ (m : ℤ) ∣ r := by
  have hq1 : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor
    exact hfactor
  rw [hq1]
  constructor
  · intro hr
    exact ⟨(dvd_mul_right (ℓ : ℤ) (m : ℤ)).trans hr, (dvd_mul_left (m : ℤ) (ℓ : ℤ)).trans hr⟩
  · rintro ⟨hℓr, hmr⟩
    have hcop : IsCoprime (ℓ : ℤ) (m : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (hℓ_prime.coprime_iff_not_dvd.mpr hℓm_not)
    exact hcop.mul_dvd hℓr hmr

section SigmaC

/-- Complete evaluation of `σ_C(r)` for any integer `r`. -/
theorem sigmaC_eq (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ) :
    sigmaC F hε ℓ r =
      if (Fintype.card F - 1 : ℤ) ∣ r then (m : ℂ) * ((ℓ : ℂ) - 1)
      else if (m : ℤ) ∣ r then -(m : ℂ)
      else 0 := by
  classical
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨hℓ_pos, hm_pos⟩ := factor_pos_of_card_sub_one hfactor
  let S_all : Finset ℕ := Finset.range (Fintype.card F - 1)
  have hS_bij : ∑ x ∈ cFinset F hε ℓ, (muChar F hε r x : ℂ) =
      ∑ i ∈ S_all.filter (fun i ↦ ¬ ℓ ∣ i), (muChar F hε r (ε ^ i) : ℂ) := by
    refine (Finset.sum_bij (fun i _ ↦ ε ^ i)
      (fun i hi ↦ by
        simp only [S_all, Finset.mem_filter, Finset.mem_range] at hi
        rw [mem_cFinset_iff, TauCeti.cyclicLog_pow, orderOf_generator_units hε,
          Nat.mod_eq_of_lt hi.1]
        exact hi.2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [S_all, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        have hl := congrArg (TauCeti.cyclicLog ε hε) heq
        simpa [TauCeti.cyclicLog_pow, orderOf_generator_units hε,
          Nat.mod_eq_of_lt hi₁.1, Nat.mod_eq_of_lt hi₂.1] using hl)
      (fun x hx ↦ by
        refine ⟨TauCeti.cyclicLog ε hε x, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ((TauCeti.cyclicLog_lt ε hε x).trans_eq
            (orderOf_generator_units hε)), (mem_cFinset_iff F hε ℓ x).mp hx⟩,
          TauCeti.pow_cyclicLog ε hε x⟩)
      fun _ _ ↦ rfl).symm
  have hsplit := Finset.sum_filter_add_sum_filter_not S_all (fun i ↦ ¬ ℓ ∣ i)
    (fun i ↦ (muChar F hε r (ε ^ i) : ℂ))
  have hnotnot : S_all.filter (fun i ↦ ¬ ¬ ℓ ∣ i) = S_all.filter (fun i ↦ ℓ ∣ i) := by
    ext i; simp
  rw [hnotnot] at hsplit
  have hfilter_ℓ : ∑ i ∈ S_all.filter (fun i ↦ ℓ ∣ i), (muChar F hε r (ε ^ i) : ℂ) =
      ∑ j ∈ Finset.range m, (muChar F hε r (ε ^ (j * ℓ)) : ℂ) := by
    refine Finset.sum_bij (fun i _ ↦ i / ℓ)
      (fun i hi ↦ by
        simp only [S_all, Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_range]
        rw [hfactor] at hi
        exact Nat.div_lt_of_lt_mul (mul_comm ℓ m ▸ hi.1))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [Finset.mem_filter] at hi₁ hi₂
        rw [← Nat.div_mul_cancel hi₁.2, ← Nat.div_mul_cancel hi₂.2, heq])
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        refine ⟨j * ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_left ℓ j⟩,
          Nat.mul_div_cancel j hℓ_pos⟩
        rw [hfactor, mul_comm]; exact Nat.mul_lt_mul_of_pos_left hj hℓ_pos)
      (fun i hi ↦ by
        have hdvd := (Finset.mem_filter.mp hi).2
        rw [Nat.div_mul_cancel hdvd])
  have hS1 : ∑ i ∈ S_all, (muChar F hε r (ε ^ i) : ℂ) =
      if (Fintype.card F - 1 : ℤ) ∣ r then ((Fintype.card F - 1 : ℕ) : ℂ) else 0 := by
    have hcongr : ∑ i ∈ S_all, (muChar F hε r (ε ^ i) : ℂ) =
        ∑ i ∈ Finset.range (Fintype.card F - 1), zeta F ^ (r * (i : ℤ)) :=
      Finset.sum_congr rfl fun i _ ↦ coe_muChar_pow F hε r i
    rw [hcongr, sum_primitiveRoot_zpow (isPrimitiveRoot_zeta F) r,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hS2 : ∑ j ∈ Finset.range m, (muChar F hε r (ε ^ (j * ℓ)) : ℂ) =
      if (m : ℤ) ∣ r then (m : ℂ) else 0 := by
    have hcongr : ∑ j ∈ Finset.range m, (muChar F hε r (ε ^ (j * ℓ)) : ℂ) =
        ∑ j ∈ Finset.range m, zeta F ^ (r * (ℓ : ℤ) * (j : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [coe_muChar_pow]; push_cast; ring_nf
    exact hcongr.trans (sum_range_zeta_mul_ell hfactor r)
  rw [sigmaC_def, hS_bij]
  have hsub : ∑ i ∈ S_all.filter (fun i ↦ ¬ ℓ ∣ i), (muChar F hε r (ε ^ i) : ℂ) =
      (∑ i ∈ S_all, (muChar F hε r (ε ^ i) : ℂ)) -
        ∑ i ∈ S_all.filter (fun i ↦ ℓ ∣ i), (muChar F hε r (ε ^ i) : ℂ) :=
    eq_sub_of_add_eq hsplit
  rw [hsub, hS1, hfilter_ℓ, hS2]
  have hq1_eq : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor
    exact hfactor
  have hq1_C : (Fintype.card F : ℂ) - 1 = (ℓ : ℂ) * (m : ℂ) := by exact_mod_cast hq1_eq
  by_cases hq1_dvd : (Fintype.card F : ℤ) - 1 ∣ r
  · have hm_dvd : (m : ℤ) ∣ r := (hq1_eq ▸ dvd_mul_left (m : ℤ) (ℓ : ℤ)).trans hq1_dvd
    rw [ite_eq_left hq1_dvd, ite_eq_left hm_dvd, ite_eq_left hq1_dvd,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one, hq1_C]
    ring
  · rw [ite_eq_right hq1_dvd, ite_eq_right hq1_dvd]
    split_ifs <;> ring

/-- Evaluation of `σ_C(r)` when `q - 1 ∣ r`: `m * (ℓ - 1)`. -/
theorem sigmaC_of_q_sub_one_dvd (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ}
    (hr : (Fintype.card F - 1 : ℤ) ∣ r) :
    sigmaC F hε ℓ r = (m : ℂ) * ((ℓ : ℂ) - 1) := by
  rw [sigmaC_eq F hε hfactor r, ite_eq_left hr]

/-- Evaluation of `σ_C(r)` when `m ∣ r` and `ℓ ∤ r`: `-m`. -/
theorem sigmaC_of_m_dvd_not_ell (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ}
    (hm : (m : ℤ) ∣ r) (hℓ : ¬ (ℓ : ℤ) ∣ r) :
    sigmaC F hε ℓ r = -(m : ℂ) := by
  have hq1_not : ¬ (Fintype.card F - 1 : ℤ) ∣ r := by
    intro h
    apply hℓ
    have hq1 : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
      zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
    exact (hq1 ▸ dvd_mul_right (ℓ : ℤ) (m : ℤ)).trans h
  rw [sigmaC_eq F hε hfactor r, ite_eq_right hq1_not, ite_eq_left hm]

/-- Evaluation of `σ_C(r)` when `m ∤ r`: `0`. -/
theorem sigmaC_of_not_m_dvd (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ} (hm : ¬ (m : ℤ) ∣ r) :
    sigmaC F hε ℓ r = 0 := by
  have hq1_not : ¬ (Fintype.card F - 1 : ℤ) ∣ r := by
    intro h
    apply hm
    have hq1 : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
      zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
    exact (hq1 ▸ dvd_mul_left (m : ℤ) (ℓ : ℤ)).trans h
  rw [sigmaC_eq F hε hfactor r, ite_eq_right hq1_not, ite_eq_right hm]

end SigmaC

section SigmaD

/-- Factorization `σ_D(r, s) = σ_C(r + s) * ((if m ∣ s then m else 0) - 1)`. -/
theorem sigmaD_eq_sigmaC_mul (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) (r s : ℤ) :
    sigmaD F hε ℓ r s = sigmaC F hε ℓ (r + s) * ((if (m : ℤ) ∣ s then (m : ℂ) else 0) - 1) := by
  classical
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨hℓ_pos, hm_pos⟩ := factor_pos_of_card_sub_one hfactor
  have hord : orderOf ε = ℓ * m := (orderOf_generator_units hε).trans hfactor
  have hbij : ∑ p ∈ dFinset F hε ℓ, (muChar F hε r p.1 : ℂ) * (muChar F hε s p.2 : ℂ) =
      ∑ q ∈ cFinset F hε ℓ ×ˢ Finset.Ico 1 m,
        (muChar F hε (r + s) q.1 : ℂ) * (muChar F hε s (ε ^ (q.2 * ℓ)) : ℂ) := by
    refine (Finset.sum_bij (fun q _ ↦ (q.1, q.1 * ε ^ (q.2 * ℓ)))
      (fun ⟨x, j⟩ hq ↦ by
        simp only [Finset.mem_product, mem_cFinset_iff, Finset.mem_Ico] at hq
        have hj_pos : 0 < j * ℓ := Nat.mul_pos hq.2.1 hℓ_pos
        have hj_lt : j * ℓ < orderOf ε := by
          rw [hord, mul_comm ℓ m]; exact Nat.mul_lt_mul_of_pos_right hq.2.2 hℓ_pos
        have hpow_ne : ε ^ (j * ℓ) ≠ 1 := by
          intro heq
          have hl := congrArg (TauCeti.cyclicLog ε hε) heq
          rw [TauCeti.cyclicLog_pow, Nat.mod_eq_of_lt hj_lt, cyclicLog_one] at hl
          omega
        have hne : x ≠ x * ε ^ (j * ℓ) := fun h ↦
          hpow_ne (mul_left_cancel (h.symm.trans (mul_one x).symm))
        have hlog : TauCeti.cyclicLog ε hε (x * ε ^ (j * ℓ)) =
            (TauCeti.cyclicLog ε hε x + j * ℓ) % (ℓ * m) := by
          rw [TauCeti.cyclicLog_mul, TauCeti.cyclicLog_pow, Nat.mod_eq_of_lt hj_lt, hord]
        have hmod : TauCeti.cyclicLog ε hε x ≡
            TauCeti.cyclicLog ε hε (x * ε ^ (j * ℓ)) [MOD ℓ] := by
          rw [hlog]
          have h1' : (TauCeti.cyclicLog ε hε x + j * ℓ) % (ℓ * m) ≡
              TauCeti.cyclicLog ε hε x + j * ℓ [MOD ℓ] :=
            (Nat.mod_modEq _ (ℓ * m)).of_dvd (dvd_mul_right ℓ m)
          have h2' : TauCeti.cyclicLog ε hε x + j * ℓ ≡ TauCeti.cyclicLog ε hε x [MOD ℓ] := by
            rw [Nat.ModEq, Nat.add_mul_mod_self_right]
          exact (h1'.trans h2').symm
        exact (mem_dFinset_iff F hε ℓ _).mpr ⟨hne, hmod, hq.1⟩)
      (fun ⟨x₁, j₁⟩ hq₁ ⟨x₂, j₂⟩ hq₂ heq ↦ by
        simp only [Finset.mem_product, Finset.mem_Ico] at hq₁ hq₂
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, hmul⟩
        have hpow : ε ^ (j₁ * ℓ) = ε ^ (j₂ * ℓ) := mul_left_cancel hmul
        have hl := congrArg (TauCeti.cyclicLog ε hε) hpow
        have hj₁_lt : j₁ * ℓ < orderOf ε := by
          rw [hord, mul_comm ℓ m]; exact Nat.mul_lt_mul_of_pos_right hq₁.2.2 hℓ_pos
        have hj₂_lt : j₂ * ℓ < orderOf ε := by
          rw [hord, mul_comm ℓ m]; exact Nat.mul_lt_mul_of_pos_right hq₂.2.2 hℓ_pos
        rw [TauCeti.cyclicLog_pow, TauCeti.cyclicLog_pow, Nat.mod_eq_of_lt hj₁_lt,
          Nat.mod_eq_of_lt hj₂_lt] at hl
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hℓ_pos hl))
      (fun ⟨x, y⟩ hxy ↦ by
        obtain ⟨hne, hmod, hx⟩ := (mem_dFinset_iff F hε ℓ _).mp hxy
        let k := TauCeti.cyclicLog ε hε (y / x)
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk_eq0 : k = 0 := by omega
          have hyx : y / x = 1 := by
            simpa [k, hk_eq0] using (TauCeti.pow_cyclicLog ε hε (y / x)).symm
          exact hne (div_eq_one.mp hyx).symm
        have hk_lt : k < ℓ * m := by
          rw [← hord]; exact TauCeti.cyclicLog_lt ε hε (y / x)
        have hsum : (TauCeti.cyclicLog ε hε (y / x) + TauCeti.cyclicLog ε hε x) % (ℓ * m) =
            TauCeti.cyclicLog ε hε y := by
          conv_rhs => rw [← div_mul_cancel y x]
          rw [TauCeti.cyclicLog_mul, hord]
        have hk_mod : k + TauCeti.cyclicLog ε hε x ≡ TauCeti.cyclicLog ε hε y [MOD ℓ] := by
          have h1' := (Nat.mod_modEq (k + TauCeti.cyclicLog ε hε x) (ℓ * m)).symm.of_dvd
            (dvd_mul_right ℓ m)
          rwa [hsum] at h1'
        have hk_dvd : ℓ ∣ k := by
          have hdiff : k + TauCeti.cyclicLog ε hε x ≡ TauCeti.cyclicLog ε hε x [MOD ℓ] :=
            hk_mod.trans hmod.symm
          simpa [Nat.add_sub_cancel] using
            (Nat.modEq_iff_dvd' (Nat.le_add_left (TauCeti.cyclicLog ε hε x) k)).mp hdiff.symm
        refine ⟨(x, k / ℓ), Finset.mem_product.mpr ⟨(mem_cFinset_iff F hε ℓ x).mpr hx,
          Finset.mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk_pos hk_dvd) hℓ_pos,
            Nat.div_lt_of_lt_mul (mul_comm ℓ m ▸ hk_lt)⟩⟩, ?_⟩
        rw [Nat.div_mul_cancel hk_dvd]
        refine Prod.ext rfl ?_
        dsimp [k]
        rw [TauCeti.pow_cyclicLog, mul_div_cancel])
      fun ⟨x, j⟩ _ ↦ by
        rw [muChar_add, MonoidHom.mul_apply, map_mul, Units.val_mul, Units.val_mul]
        ring).symm
  have hico : ∑ j ∈ Finset.Ico 1 m, (muChar F hε s (ε ^ (j * ℓ)) : ℂ) =
      (if (m : ℤ) ∣ s then (m : ℂ) else 0) - 1 := by
    have hsplit_0 : ∑ j ∈ Finset.range m, (muChar F hε s (ε ^ (j * ℓ)) : ℂ) =
        1 + ∑ j ∈ Finset.Ico 1 m, (muChar F hε s (ε ^ (j * ℓ)) : ℂ) := by
      rw [Finset.sum_range_eq_add_Ico _ hm_pos]
      simp
    have hsum_m : ∑ j ∈ Finset.range m, (muChar F hε s (ε ^ (j * ℓ)) : ℂ) =
        if (m : ℤ) ∣ s then (m : ℂ) else 0 := by
      have hcongr : ∑ j ∈ Finset.range m, (muChar F hε s (ε ^ (j * ℓ)) : ℂ) =
          ∑ j ∈ Finset.range m, zeta F ^ (s * (ℓ : ℤ) * (j : ℤ)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [coe_muChar_pow]; push_cast; ring_nf
      exact hcongr.trans (sum_range_zeta_mul_ell hfactor s)
    exact (eq_sub_of_add_eq' hsplit_0.symm).trans (by rw [hsum_m])
  rw [sigmaD_def, hbij, Finset.sum_product]
  have hprod : ∑ x ∈ cFinset F hε ℓ, ∑ j ∈ Finset.Ico 1 m,
        (muChar F hε (r + s) x : ℂ) * (muChar F hε s (ε ^ (j * ℓ)) : ℂ) =
      (∑ x ∈ cFinset F hε ℓ, (muChar F hε (r + s) x : ℂ)) *
        ∑ j ∈ Finset.Ico 1 m, (muChar F hε s (ε ^ (j * ℓ)) : ℂ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hprod, hico, ← sigmaC_def]

/-- Evaluation of `σ_D(r, s)` when `m ∣ r, s` and `ℓ ∣ r + s`:
`m * (ℓ - 1) * (m - 1)`. -/
theorem sigmaD_of_m_dvd_m_dvd_ell_dvd (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hℓ_prime : Nat.Prime ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) {r s : ℤ}
    (hr : (m : ℤ) ∣ r) (hs : (m : ℤ) ∣ s) (hℓu : (ℓ : ℤ) ∣ r + s) :
    sigmaD F hε ℓ r s = (m : ℂ) * ((ℓ : ℂ) - 1) * ((m : ℂ) - 1) := by
  have hqu : (Fintype.card F - 1 : ℤ) ∣ r + s :=
    (card_sub_one_dvd_iff hℓ_prime hℓm_not hfactor (r + s)).mpr ⟨hℓu, dvd_add hr hs⟩
  rw [sigmaD_eq_sigmaC_mul F hε hfactor r s, sigmaC_of_q_sub_one_dvd F hε hfactor hqu]
  split_ifs
  rfl

/-- Evaluation of `σ_D(r, s)` when `m ∣ r, s` and `ℓ ∤ r + s`: `-m * (m - 1)`. -/
theorem sigmaD_of_m_dvd_m_dvd_not_ell (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) {r s : ℤ}
    (hr : (m : ℤ) ∣ r) (hs : (m : ℤ) ∣ s) (hℓu : ¬ (ℓ : ℤ) ∣ r + s) :
    sigmaD F hε ℓ r s = -(m : ℂ) * ((m : ℂ) - 1) := by
  rw [sigmaD_eq_sigmaC_mul F hε hfactor r s,
    sigmaC_of_m_dvd_not_ell F hε hfactor (dvd_add hr hs) hℓu]
  split_ifs
  rfl

/-- Evaluation of `σ_D(r, s)` when `m ∤ s` and `q - 1 ∣ r + s`: `-m * (ℓ - 1)`. -/
theorem sigmaD_of_not_m_dvd_q_sub_one_dvd (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) {r s : ℤ}
    (hs : ¬ (m : ℤ) ∣ s) (hqu : (Fintype.card F - 1 : ℤ) ∣ r + s) :
    sigmaD F hε ℓ r s = -(m : ℂ) * ((ℓ : ℂ) - 1) := by
  rw [sigmaD_eq_sigmaC_mul F hε hfactor r s, sigmaC_of_q_sub_one_dvd F hε hfactor hqu]
  split_ifs
  ring

/-- Evaluation of `σ_D(r, s)` when `m ∤ s`, `m ∣ r + s`, and `ℓ ∤ r + s`: `m`. -/
theorem sigmaD_of_not_m_dvd_m_dvd_not_ell (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) {r s : ℤ}
    (hs : ¬ (m : ℤ) ∣ s) (hmu : (m : ℤ) ∣ r + s) (hℓu : ¬ (ℓ : ℤ) ∣ r + s) :
    sigmaD F hε ℓ r s = (m : ℂ) := by
  rw [sigmaD_eq_sigmaC_mul F hε hfactor r s, sigmaC_of_m_dvd_not_ell F hε hfactor hmu hℓu]
  split_ifs
  ring

/-- Evaluation of `σ_D(r, s)` in the complementary zero case `m ∤ r + s`: `0`. -/
theorem sigmaD_of_not_m_dvd_add (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) {r s : ℤ} (hmu : ¬ (m : ℤ) ∣ r + s) :
    sigmaD F hε ℓ r s = 0 := by
  rw [sigmaD_eq_sigmaC_mul F hε hfactor r s, sigmaC_of_not_m_dvd F hε hfactor hmu, zero_mul]

end SigmaD

section SigmaE

private lemma mem_range_algebraMap_pow_iff {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (i : ℕ) :
    ((ω ^ i : (Kq F ε)ˣ) : Kq F ε) ∈ Set.range (algebraMap F (Kq F ε)) ↔
      Fintype.card F + 1 ∣ i := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hsq : Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
    rw [sq, mul_self_tsub_one, mul_comm]
  rw [← TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := F) (L := Kq F ε),
    ← Units.val_pow_eq_pow_val, Units.val_inj, ← pow_mul]
  constructor
  · intro heq
    have hpow : ω ^ (i * (Fintype.card F - 1)) = 1 := by
      have hmul : i * Fintype.card F = i + i * (Fintype.card F - 1) := by
        calc
          i * Fintype.card F = i * (1 + (Fintype.card F - 1)) := by
            rw [Nat.add_sub_of_le (by omega)]
          _ = i + i * (Fintype.card F - 1) := by rw [mul_add, mul_one]
      calc
        ω ^ (i * (Fintype.card F - 1))
            = (ω ^ i)⁻¹ * (ω ^ i * ω ^ (i * (Fintype.card F - 1))) := by group
        _ = (ω ^ i)⁻¹ * ω ^ i := by rw [← pow_add, ← hmul, heq]
        _ = 1 := inv_mul_cancel _
    have hdvd : Fintype.card F ^ 2 - 1 ∣ i * (Fintype.card F - 1) := by
      rw [← orderOf_generator_kq_units hω]
      exact orderOf_dvd_of_pow_eq_one hpow
    rw [hsq, mul_comm (Fintype.card F - 1)] at hdvd
    exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < Fintype.card F - 1)).mp hdvd
  · rintro ⟨k, hk⟩
    have hmul : i * Fintype.card F = i + (Fintype.card F ^ 2 - 1) * k := by
      calc
        i * Fintype.card F = i + i * (Fintype.card F - 1) := by
          have : Fintype.card F = 1 + (Fintype.card F - 1) := (Nat.add_sub_of_le (by omega)).symm
          conv_lhs => rw [this]
          ring
        _ = i + (Fintype.card F + 1) * k * (Fintype.card F - 1) := by rw [hk]
        _ = i + (Fintype.card F - 1) * (Fintype.card F + 1) * k := by ring
        _ = i + (Fintype.card F ^ 2 - 1) * k := by rw [← hsq]
    rw [hmul, pow_add, pow_mul, ← orderOf_generator_kq_units hω, pow_orderOf_eq_one, one_pow,
      mul_one]

private lemma sum_eFinset_inclusion_exclusion (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) {ℓ m : ℕ}
    (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hfactor : Fintype.card F - 1 = ℓ * m)
    (f : (Kq F ε)ˣ → ℂ) (g : ℕ → ℂ) (hfg : ∀ i : ℕ, f (ω ^ i) = g i) :
    ∑ z ∈ eFinset F ε hω ℓ, f z =
      (∑ i ∈ Finset.range (Fintype.card F ^ 2 - 1), g i) -
        (∑ j ∈ Finset.range (Fintype.card F - 1), g (j * (Fintype.card F + 1))) -
        (∑ j ∈ Finset.range (m * (Fintype.card F + 1)), g (j * ℓ)) +
        ∑ j ∈ Finset.range m, g (j * ((Fintype.card F + 1) * ℓ)) := by
  classical
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨hℓ_pos, _⟩ := factor_pos_of_card_sub_one hfactor
  have hq1_pos : 0 < Fintype.card F + 1 := Nat.succ_pos _
  have hsq : Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
    rw [sq, mul_self_tsub_one, mul_comm]
  have hsq_ℓ : Fintype.card F ^ 2 - 1 = m * (Fintype.card F + 1) * ℓ := by
    rw [hsq, hfactor]; ring
  have hsq_qℓ : Fintype.card F ^ 2 - 1 = m * ((Fintype.card F + 1) * ℓ) := by
    rw [hsq, hfactor]; ring
  have hcop : Nat.Coprime (Fintype.card F + 1) ℓ :=
    coprime_card_add_one_ell hℓ_prime hℓ_odd hfactor
  let S := Finset.range (Fintype.card F ^ 2 - 1)
  have hE_bij : ∑ z ∈ eFinset F ε hω ℓ, f z =
      ∑ i ∈ S.filter (fun i ↦ ¬ (Fintype.card F + 1 ∣ i) ∧ ¬ (ℓ ∣ i)), g i := by
    refine (Finset.sum_bij (fun i _ ↦ ω ^ i)
      (fun i hi ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_range] at hi
        rw [mem_eFinset_iff, mem_range_algebraMap_pow_iff hω i, TauCeti.cyclicLog_pow,
          orderOf_generator_kq_units hω, Nat.mod_eq_of_lt hi.1]
        exact hi.2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        have hl := congrArg (TauCeti.cyclicLog ω hω) heq
        simpa [TauCeti.cyclicLog_pow, orderOf_generator_kq_units hω,
          Nat.mod_eq_of_lt hi₁.1, Nat.mod_eq_of_lt hi₂.1] using hl)
      (fun z hz ↦ by
        have hmem := (mem_eFinset_iff F ε hω ℓ z).mp hz
        refine ⟨TauCeti.cyclicLog ω hω z, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ((TauCeti.cyclicLog_lt ω hω z).trans_eq
            (orderOf_generator_kq_units hω)), ?_⟩, TauCeti.pow_cyclicLog ω hω z⟩
        rwa [← mem_range_algebraMap_pow_iff hω, TauCeti.pow_cyclicLog])
      fun i _ ↦ (hfg i).symm).symm
  have hsplit_all : ∑ i ∈ S.filter (fun i ↦ ¬ (Fintype.card F + 1 ∣ i) ∧ ¬ (ℓ ∣ i)), g i =
      (∑ i ∈ S, g i) - (∑ i ∈ S.filter (fun i ↦ Fintype.card F + 1 ∣ i), g i) -
        (∑ i ∈ S.filter (fun i ↦ ℓ ∣ i), g i) +
        ∑ i ∈ S.filter (fun i ↦ Fintype.card F + 1 ∣ i ∧ ℓ ∣ i), g i := by
    have hs1 := Finset.sum_filter_add_sum_filter_not S (fun i ↦ ¬ (ℓ ∣ i)) g
    have hs2 := Finset.sum_filter_add_sum_filter_not
      (S.filter (fun i ↦ ¬ (ℓ ∣ i))) (fun i ↦ ¬ (Fintype.card F + 1 ∣ i)) g
    have hs3 := Finset.sum_filter_add_sum_filter_not
      (S.filter (fun i ↦ Fintype.card F + 1 ∣ i)) (fun i ↦ ¬ (ℓ ∣ i)) g
    have hf1 : (S.filter (fun i ↦ ¬ (ℓ ∣ i))).filter (fun i ↦ ¬ (Fintype.card F + 1 ∣ i)) =
        S.filter (fun i ↦ ¬ (Fintype.card F + 1 ∣ i) ∧ ¬ (ℓ ∣ i)) := by
      ext i; simp only [Finset.mem_filter]; tauto
    have hf2 : (S.filter (fun i ↦ ¬ (ℓ ∣ i))).filter (fun i ↦ ¬ ¬ (Fintype.card F + 1 ∣ i)) =
        (S.filter (fun i ↦ Fintype.card F + 1 ∣ i)).filter (fun i ↦ ¬ (ℓ ∣ i)) := by
      ext i; simp only [Finset.mem_filter]; tauto
    have hf3 : (S.filter (fun i ↦ Fintype.card F + 1 ∣ i)).filter (fun i ↦ ¬ ¬ (ℓ ∣ i)) =
        S.filter (fun i ↦ Fintype.card F + 1 ∣ i ∧ ℓ ∣ i) := by
      ext i; simp only [Finset.mem_filter]; tauto
    have hf4 : S.filter (fun i ↦ ¬ ¬ (ℓ ∣ i)) = S.filter (fun i ↦ ℓ ∣ i) := by
      ext i; simp only [Finset.mem_filter, not_not]
    rw [hf4] at hs1
    rw [hf1, hf2] at hs2
    rw [hf3] at hs3
    linear_combination hs2 + hs1 - hs3
  have hF1 : ∑ i ∈ S.filter (fun i ↦ Fintype.card F + 1 ∣ i), g i =
      ∑ j ∈ Finset.range (Fintype.card F - 1), g (j * (Fintype.card F + 1)) := by
    refine Finset.sum_bij (fun i _ ↦ i / (Fintype.card F + 1))
      (fun i hi ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_range]
        have hi_lt : i < (Fintype.card F - 1) * (Fintype.card F + 1) := hsq ▸ hi.1
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [Finset.mem_filter] at hi₁ hi₂
        rw [← Nat.div_mul_cancel hi₁.2, ← Nat.div_mul_cancel hi₂.2, heq])
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        refine ⟨j * (Fintype.card F + 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
          dvd_mul_left _ _⟩, Nat.mul_div_cancel j hq1_pos⟩
        rw [hsq, mul_comm (Fintype.card F - 1), mul_comm j]
        exact Nat.mul_lt_mul_of_pos_left hj hq1_pos)
      (fun i hi ↦ by rw [Nat.div_mul_cancel (Finset.mem_filter.mp hi).2])
  have hF2 : ∑ i ∈ S.filter (fun i ↦ ℓ ∣ i), g i =
      ∑ j ∈ Finset.range (m * (Fintype.card F + 1)), g (j * ℓ) := by
    refine Finset.sum_bij (fun i _ ↦ i / ℓ)
      (fun i hi ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_range]
        have hi_lt : i < m * (Fintype.card F + 1) * ℓ := hsq_ℓ ▸ hi.1
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [Finset.mem_filter] at hi₁ hi₂
        rw [← Nat.div_mul_cancel hi₁.2, ← Nat.div_mul_cancel hi₂.2, heq])
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        refine ⟨j * ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_left _ _⟩,
          Nat.mul_div_cancel j hℓ_pos⟩
        rw [hsq_ℓ, mul_comm (m * (Fintype.card F + 1)), mul_comm j]
        exact Nat.mul_lt_mul_of_pos_left hj hℓ_pos)
      (fun i hi ↦ by rw [Nat.div_mul_cancel (Finset.mem_filter.mp hi).2])
  have hF3 : ∑ i ∈ S.filter (fun i ↦ Fintype.card F + 1 ∣ i ∧ ℓ ∣ i), g i =
      ∑ j ∈ Finset.range m, g (j * ((Fintype.card F + 1) * ℓ)) := by
    have hqℓ_pos : 0 < (Fintype.card F + 1) * ℓ := Nat.mul_pos hq1_pos hℓ_pos
    refine Finset.sum_bij (fun i _ ↦ i / ((Fintype.card F + 1) * ℓ))
      (fun i hi ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_range]
        have hi_lt : i < m * ((Fintype.card F + 1) * ℓ) := hsq_qℓ ▸ hi.1
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [Finset.mem_filter] at hi₁ hi₂
        have d1 : (Fintype.card F + 1) * ℓ ∣ i₁ := hcop.mul_dvd_of_dvd_of_dvd hi₁.2.1 hi₁.2.2
        have d2 : (Fintype.card F + 1) * ℓ ∣ i₂ := hcop.mul_dvd_of_dvd_of_dvd hi₂.2.1 hi₂.2.2
        rw [← Nat.div_mul_cancel d1, ← Nat.div_mul_cancel d2, heq])
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        refine ⟨j * ((Fintype.card F + 1) * ℓ), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
          ⟨dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _),
           dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _)⟩⟩, Nat.mul_div_cancel j hqℓ_pos⟩
        rw [hsq_qℓ, mul_comm m, mul_comm j]
        exact Nat.mul_lt_mul_of_pos_left hj hqℓ_pos)
      (fun i hi ↦ by
        have hmem := (Finset.mem_filter.mp hi).2
        have hd : (Fintype.card F + 1) * ℓ ∣ i := hcop.mul_dvd_of_dvd_of_dvd hmem.1 hmem.2
        rw [Nat.div_mul_cancel hd])
  rw [hE_bij, hsplit_all, hF1, hF2, hF3]

/-- General four-term evaluation of `σ_E^{(1)}(r)` for all `r : ℤ`. -/
theorem sigmaE1_eq (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) {ℓ m : ℕ}
    (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hfactor : Fintype.card F - 1 = ℓ * m)
    (r : ℤ) :
    sigmaE1 F ε hω ℓ r =
      (if (Fintype.card F ^ 2 - 1 : ℤ) ∣ r then ((Fintype.card F : ℂ) ^ 2 - 1) else 0) -
        (if (Fintype.card F - 1 : ℤ) ∣ r then ((Fintype.card F : ℂ) - 1) else 0) -
        (if (m * (Fintype.card F + 1) : ℤ) ∣ r then
          (m : ℂ) * ((Fintype.card F : ℂ) + 1) else 0) +
        if (m : ℤ) ∣ r then (m : ℂ) else 0 := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨hℓ_pos, hm_pos⟩ := factor_pos_of_card_sub_one hfactor
  have hsq_ge : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ h1.le
  have hsq : Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
    rw [sq, mul_self_tsub_one, mul_comm]
  have hsq_ℓ : Fintype.card F ^ 2 - 1 = ℓ * (m * (Fintype.card F + 1)) := by
    rw [hsq, hfactor]; ring
  rw [sigmaE1_def, sum_eFinset_inclusion_exclusion F hω hℓ_prime hℓ_odd hfactor
    (fun z ↦ (lambdaChar F ε hω r z : ℂ)) (fun i ↦ xi F ^ (r * (i : ℤ)))
    (fun i ↦ coe_lambdaChar_pow F ε hω r i)]
  have hT1 : ∑ i ∈ Finset.range (Fintype.card F ^ 2 - 1), xi F ^ (r * (i : ℤ)) =
      if (Fintype.card F ^ 2 - 1 : ℤ) ∣ r then ((Fintype.card F : ℂ) ^ 2 - 1) else 0 := by
    rw [sum_primitiveRoot_zpow (isPrimitiveRoot_xi F) r]
    have hcastZ : ((Fintype.card F ^ 2 - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) ^ 2 - 1 := by
      zify [hsq_ge]
    have hcastC : ((Fintype.card F ^ 2 - 1 : ℕ) : ℂ) = (Fintype.card F : ℂ) ^ 2 - 1 := by
      rw [Nat.cast_sub hsq_ge, Nat.cast_pow, Nat.cast_one]
    simp only [hcastZ, hcastC]
  have hT2 : ∑ j ∈ Finset.range (Fintype.card F - 1),
        xi F ^ (r * ((j * (Fintype.card F + 1) : ℕ) : ℤ)) =
      if (Fintype.card F - 1 : ℤ) ∣ r then ((Fintype.card F : ℂ) - 1) else 0 := by
    have hcongr : ∑ j ∈ Finset.range (Fintype.card F - 1),
          xi F ^ (r * ((j * (Fintype.card F + 1) : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range (Fintype.card F - 1), zeta F ^ (r * (j : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hexp : r * ((j * (Fintype.card F + 1) : ℕ) : ℤ) =
            ((Fintype.card F + 1 : ℕ) : ℤ) * (r * (j : ℤ)) := by push_cast; ring
        rw [hexp, zpow_mul, zpow_natCast, xi_pow_card_add_one]
    rw [hcongr, sum_primitiveRoot_zpow (isPrimitiveRoot_zeta F) r]
    have hcastZ : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by
      zify [h1.le]
    have hcastC : ((Fintype.card F - 1 : ℕ) : ℂ) = (Fintype.card F : ℂ) - 1 := by
      rw [Nat.cast_sub h1.le, Nat.cast_one]
    simp only [hcastZ, hcastC]
  have hT3 : ∑ j ∈ Finset.range (m * (Fintype.card F + 1)),
        xi F ^ (r * ((j * ℓ : ℕ) : ℤ)) =
      if (m * (Fintype.card F + 1) : ℤ) ∣ r then (m : ℂ) * ((Fintype.card F : ℂ) + 1) else 0 := by
    have hcongr : ∑ j ∈ Finset.range (m * (Fintype.card F + 1)),
          xi F ^ (r * ((j * ℓ : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range (m * (Fintype.card F + 1)), xi F ^ (r * (ℓ : ℤ) * (j : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ by push_cast; ring_nf
    have hper : ∀ j, xi F ^ (r * (ℓ : ℤ) * (j + m * (Fintype.card F + 1) : ℕ)) =
        xi F ^ (r * (ℓ : ℤ) * (j : ℤ)) := fun j ↦ by
      have hexp : r * (ℓ : ℤ) * ((j + m * (Fintype.card F + 1) : ℕ) : ℤ) =
          r * (ℓ : ℤ) * (j : ℤ) + ((Fintype.card F ^ 2 - 1 : ℕ) : ℤ) * r := by
        rw [hsq_ℓ]; push_cast; ring
      rw [hexp, zpow_add₀ (xi_ne_zero F), zpow_mul (xi F) ((Fintype.card F ^ 2 - 1 : ℕ) : ℤ),
        zpow_natCast, (isPrimitiveRoot_xi F).pow_eq_one, one_zpow, mul_one]
    have hmul_ℓ := sum_periodic_mul_range (d := ℓ) (n := m * (Fintype.card F + 1))
      (fun j ↦ xi F ^ (r * (ℓ : ℤ) * (j : ℤ))) hper
    rw [← hsq_ℓ] at hmul_ℓ
    have hsum_big : ∑ i ∈ Finset.range (Fintype.card F ^ 2 - 1), xi F ^ (r * (ℓ : ℤ) * (i : ℤ)) =
        if (m * (Fintype.card F + 1) : ℤ) ∣ r then
          (ℓ : ℂ) * ((m : ℂ) * ((Fintype.card F : ℂ) + 1)) else 0 := by
      rw [sum_primitiveRoot_zpow (isPrimitiveRoot_xi F) (r * (ℓ : ℤ))]
      have hdvd_iff : ((Fintype.card F ^ 2 - 1 : ℕ) : ℤ) ∣ r * (ℓ : ℤ) ↔
          ((m : ℤ) * ((Fintype.card F : ℤ) + 1)) ∣ r := by
        rw [hsq_ℓ, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm r (ℓ : ℤ)]
        exact Int.mul_dvd_mul_iff_left (by positivity : (ℓ : ℤ) ≠ 0)
      have hcastC : ((Fintype.card F ^ 2 - 1 : ℕ) : ℂ) =
          (ℓ : ℂ) * ((m : ℂ) * ((Fintype.card F : ℂ) + 1)) := by
        rw [hsq_ℓ]; push_cast; ring
      simp only [hdvd_iff]
      rw [hcastC]
    rw [hcongr]
    have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_pos.ne'
    apply mul_left_cancel₀ hℓC
    rw [← hmul_ℓ, hsum_big]
    split_ifs <;> ring
  have hT4 : ∑ j ∈ Finset.range m, xi F ^ (r * ((j * ((Fintype.card F + 1) * ℓ) : ℕ) : ℤ)) =
      if (m : ℤ) ∣ r then (m : ℂ) else 0 := by
    have hcongr : ∑ j ∈ Finset.range m,
          xi F ^ (r * ((j * ((Fintype.card F + 1) * ℓ) : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range m, zeta F ^ (r * (ℓ : ℤ) * (j : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hexp : r * ((j * ((Fintype.card F + 1) * ℓ) : ℕ) : ℤ) =
            ((Fintype.card F + 1 : ℕ) : ℤ) * (r * (ℓ : ℤ) * (j : ℤ)) := by push_cast; ring
        rw [hexp, zpow_mul, zpow_natCast, xi_pow_card_add_one]
    exact hcongr.trans (sum_range_zeta_mul_ell hfactor r)
  rw [hT1, hT2, hT3, hT4]

/-- When `(q + 1) ∤ r` (the cuspidal condition), `σ_E^{(1)}(r) = -σ_C(r)`. -/
theorem sigmaE1_eq_neg_sigmaC (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ}
    (hr : ¬ ((Fintype.card F : ℤ) + 1 ∣ r)) :
    sigmaE1 F ε hω ℓ r = -sigmaC F hε ℓ r := by
  have hnot1 : ¬ ((Fintype.card F : ℤ) ^ 2 - 1 ∣ r) := by
    intro h
    apply hr
    exact (show (Fintype.card F : ℤ) + 1 ∣ (Fintype.card F : ℤ) ^ 2 - 1 from
      ⟨(Fintype.card F : ℤ) - 1, by ring⟩).trans h
  have hnot3 : ¬ ((m : ℤ) * ((Fintype.card F : ℤ) + 1) ∣ r) :=
    fun h ↦ hr ((dvd_mul_left ((Fintype.card F : ℤ) + 1) (m : ℤ)).trans h)
  rw [sigmaE1_eq F hω hℓ_prime hℓ_odd hfactor r, sigmaC_eq F hε hfactor r,
    ite_eq_right hnot1, ite_eq_right hnot3]
  have hq1_eq : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
  have hq1_C : (Fintype.card F : ℂ) - 1 = (ℓ : ℂ) * (m : ℂ) := by exact_mod_cast hq1_eq
  by_cases hq1 : (Fintype.card F - 1 : ℤ) ∣ r
  · have hm : (m : ℤ) ∣ r := (hq1_eq ▸ dvd_mul_left (m : ℤ) (ℓ : ℤ)).trans hq1
    simp only [hq1, hm, ↓reduceIte]
    rw [hq1_C]; ring
  · by_cases hm : (m : ℤ) ∣ r <;> simp only [hq1, hm, ↓reduceIte] <;> ring

/-- Evaluation of `σ_E^{(1)}(r)` when `(q + 1) ∤ r` and `(q - 1) ∣ r`: `-m * (ℓ - 1)`. -/
theorem sigmaE1_of_q_sub_one_dvd (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ}
    (hr : ¬ ((Fintype.card F : ℤ) + 1 ∣ r)) (hdvd : (Fintype.card F - 1 : ℤ) ∣ r) :
    sigmaE1 F ε hω ℓ r = -(m : ℂ) * ((ℓ : ℂ) - 1) := by
  rw [sigmaE1_eq_neg_sigmaC F hε hω hℓ_prime hℓ_odd hfactor hr,
    sigmaC_of_q_sub_one_dvd F hε hfactor hdvd]
  ring

/-- Evaluation of `σ_E^{(1)}(r)` when `(q + 1) ∤ r`, `m ∣ r`, and `ℓ ∤ r`: `m`. -/
theorem sigmaE1_of_m_dvd_not_ell (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ}
    (hr : ¬ ((Fintype.card F : ℤ) + 1 ∣ r)) (hm : (m : ℤ) ∣ r) (hℓ : ¬ (ℓ : ℤ) ∣ r) :
    sigmaE1 F ε hω ℓ r = (m : ℂ) := by
  rw [sigmaE1_eq_neg_sigmaC F hε hω hℓ_prime hℓ_odd hfactor hr,
    sigmaC_of_m_dvd_not_ell F hε hfactor hm hℓ, neg_neg]

/-- Evaluation of `σ_E^{(1)}(r)` when `(q + 1) ∤ r` and `m ∤ r`: `0`. -/
theorem sigmaE1_of_not_m_dvd (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ}
    (hr : ¬ ((Fintype.card F : ℤ) + 1 ∣ r)) (hm : ¬ (m : ℤ) ∣ r) :
    sigmaE1 F ε hω ℓ r = 0 := by
  rw [sigmaE1_eq_neg_sigmaC F hε hω hℓ_prime hℓ_odd hfactor hr,
    sigmaC_of_not_m_dvd F hε hfactor hm, neg_zero]

/-- General four-term evaluation of `σ_E^{(2)}(r)` for all `r : ℤ`. -/
theorem sigmaE2_eq (F : Type*) [Field F] [Fintype F] (hF : Odd (Fintype.card F)) {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ) :
    sigmaE2 F hε hω ℓ r =
      (if (Fintype.card F - 1 : ℤ) ∣ r then ((Fintype.card F : ℂ) ^ 2 - 1) else 0) -
        (if (((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ r then ((Fintype.card F : ℂ) - 1) else 0) -
        (if (m : ℤ) ∣ r then (m : ℂ) * ((Fintype.card F : ℂ) + 1) else 0) +
        if ((m / 2 : ℕ) : ℤ) ∣ r then (m : ℂ) else 0 := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨hℓ_pos, hm_pos⟩ := factor_pos_of_card_sub_one hfactor
  have h2m : 2 ∣ m := two_dvd_of_card_sub_one_eq_mul hF hℓ_odd hfactor
  have h2q : 2 ∣ Fintype.card F - 1 := by rw [hfactor]; exact dvd_mul_of_dvd_right h2m ℓ
  have hsq : Fintype.card F ^ 2 - 1 = (Fintype.card F + 1) * (Fintype.card F - 1) := by
    rw [sq, mul_self_tsub_one]
  have hnorm_ω : TauCeti.Algebra.normUnits F ω = ε := normUnits_eq_of_pow_card_add_one hωε
  have hfg : ∀ i : ℕ, (muChar F hε r (TauCeti.Algebra.normUnits F (ω ^ i)) : ℂ) =
      zeta F ^ (r * (i : ℤ)) := fun i ↦ by
    rw [map_pow, hnorm_ω, coe_muChar_pow]
  have hper_q1 : ∀ j, zeta F ^ (r * ((j + (Fintype.card F - 1) : ℕ) : ℤ)) =
      zeta F ^ (r * (j : ℤ)) := fun j ↦ by
    have hexp : r * ((j + (Fintype.card F - 1) : ℕ) : ℤ) =
        r * (j : ℤ) + ((Fintype.card F - 1 : ℕ) : ℤ) * r := by push_cast; ring
    rw [hexp, zpow_add₀ (zeta_ne_zero F), zpow_mul (zeta F) ((Fintype.card F - 1 : ℕ) : ℤ),
      zpow_natCast, (isPrimitiveRoot_zeta F).pow_eq_one, one_zpow, mul_one]
  have hT1 : ∑ i ∈ Finset.range (Fintype.card F ^ 2 - 1), zeta F ^ (r * (i : ℤ)) =
      if (Fintype.card F - 1 : ℤ) ∣ r then ((Fintype.card F : ℂ) ^ 2 - 1) else 0 := by
    have hmul_q := sum_periodic_mul_range (d := Fintype.card F + 1) (n := Fintype.card F - 1)
      (fun i ↦ zeta F ^ (r * (i : ℤ))) hper_q1
    rw [← hsq] at hmul_q
    rw [hmul_q, sum_primitiveRoot_zpow (isPrimitiveRoot_zeta F) r]
    have hcastZ : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by
      zify [h1.le]
    have hcastC : ((Fintype.card F - 1 : ℕ) : ℂ) = (Fintype.card F : ℂ) - 1 := by
      rw [Nat.cast_sub h1.le, Nat.cast_one]
    simp only [hcastZ, hcastC]
    split_ifs <;> push_cast <;> ring
  have hζ_pow_add : ∀ a : ℤ, zeta F ^ (a * ((Fintype.card F + 1 : ℕ) : ℤ)) =
      zeta F ^ (a * 2) := fun a ↦ by
    have h2 : ((Fintype.card F + 1 : ℕ) : ℤ) = ((Fintype.card F - 1 : ℕ) : ℤ) + 2 := by
      zify [h1.le]; ring
    rw [h2, mul_add, zpow_add₀ (zeta_ne_zero F), mul_comm a,
      zpow_mul (zeta F) ((Fintype.card F - 1 : ℕ) : ℤ), zpow_natCast,
      (isPrimitiveRoot_zeta F).pow_eq_one, one_zpow, one_mul]
  have h2dvd_iff : ∀ k : ℕ, 2 ∣ k →
      (((k : ℕ) : ℤ) ∣ r * 2 ↔ ((k / 2 : ℕ) : ℤ) ∣ r) := fun k hk ↦ by
    have hkeq : (k : ℤ) = ((k / 2 : ℕ) : ℤ) * 2 := by
      exact_mod_cast (Nat.div_mul_cancel hk).symm
    conv_lhs => rw [hkeq]
    exact Int.mul_dvd_mul_iff_right (by norm_num)
  have hT2 : ∑ j ∈ Finset.range (Fintype.card F - 1),
        zeta F ^ (r * ((j * (Fintype.card F + 1) : ℕ) : ℤ)) =
      if (((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ r then
        ((Fintype.card F : ℂ) - 1) else 0 := by
    have hcongr : ∑ j ∈ Finset.range (Fintype.card F - 1),
          zeta F ^ (r * ((j * (Fintype.card F + 1) : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range (Fintype.card F - 1), zeta F ^ ((r * 2) * (j : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hexp : r * ((j * (Fintype.card F + 1) : ℕ) : ℤ) =
            (r * (j : ℤ)) * ((Fintype.card F + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hexp, hζ_pow_add]
        congr 1; ring
    rw [hcongr, sum_primitiveRoot_zpow (isPrimitiveRoot_zeta F) (r * 2)]
    simp only [h2dvd_iff (Fintype.card F - 1) h2q]
    rw [Nat.cast_sub h1.le, Nat.cast_one]
  have hT3 : ∑ j ∈ Finset.range (m * (Fintype.card F + 1)),
        zeta F ^ (r * ((j * ℓ : ℕ) : ℤ)) =
      if (m : ℤ) ∣ r then (m : ℂ) * ((Fintype.card F : ℂ) + 1) else 0 := by
    have hcongr : ∑ j ∈ Finset.range (m * (Fintype.card F + 1)),
          zeta F ^ (r * ((j * ℓ : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range (m * (Fintype.card F + 1)), zeta F ^ (r * (ℓ : ℤ) * (j : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ by push_cast; ring_nf
    have hper : ∀ j, zeta F ^ (r * (ℓ : ℤ) * (j + m * (Fintype.card F + 1) : ℕ)) =
        zeta F ^ (r * (ℓ : ℤ) * (j : ℤ)) := fun j ↦ by
      have hexp : r * (ℓ : ℤ) * ((j + m * (Fintype.card F + 1) : ℕ) : ℤ) =
          r * (ℓ : ℤ) * (j : ℤ) + ((Fintype.card F - 1 : ℕ) : ℤ) *
            (r * ((Fintype.card F + 1 : ℕ) : ℤ)) := by
        rw [hfactor]; push_cast; ring
      rw [hexp, zpow_add₀ (zeta_ne_zero F), zpow_mul (zeta F) ((Fintype.card F - 1 : ℕ) : ℤ),
        zpow_natCast, (isPrimitiveRoot_zeta F).pow_eq_one, one_zpow, mul_one]
    have hmul_ℓ := sum_periodic_mul_range (d := ℓ) (n := m * (Fintype.card F + 1))
      (fun j ↦ zeta F ^ (r * (ℓ : ℤ) * (j : ℤ))) hper
    have hsq_ℓ : ℓ * (m * (Fintype.card F + 1)) = Fintype.card F ^ 2 - 1 := by
      rw [hsq, hfactor]; ring
    rw [hsq_ℓ] at hmul_ℓ
    have hsum_big : ∑ i ∈ Finset.range (Fintype.card F ^ 2 - 1),
          zeta F ^ (r * (ℓ : ℤ) * (i : ℤ)) =
        if (m : ℤ) ∣ r then (ℓ : ℂ) * ((m : ℂ) * ((Fintype.card F : ℂ) + 1)) else 0 := by
      have hper_b : ∀ i, zeta F ^ (r * (ℓ : ℤ) * (i + (Fintype.card F - 1) : ℕ)) =
          zeta F ^ (r * (ℓ : ℤ) * (i : ℤ)) := fun i ↦ by
        have hexp : r * (ℓ : ℤ) * ((i + (Fintype.card F - 1) : ℕ) : ℤ) =
            r * (ℓ : ℤ) * (i : ℤ) + ((Fintype.card F - 1 : ℕ) : ℤ) * (r * (ℓ : ℤ)) := by
          push_cast; ring
        rw [hexp, zpow_add₀ (zeta_ne_zero F), zpow_mul (zeta F) ((Fintype.card F - 1 : ℕ) : ℤ),
          zpow_natCast, (isPrimitiveRoot_zeta F).pow_eq_one, one_zpow, mul_one]
      have hmul_q := sum_periodic_mul_range (d := Fintype.card F + 1) (n := Fintype.card F - 1)
        (fun i ↦ zeta F ^ (r * (ℓ : ℤ) * (i : ℤ))) hper_b
      rw [← hsq] at hmul_q
      rw [hmul_q, sum_primitiveRoot_zpow (isPrimitiveRoot_zeta F) (r * (ℓ : ℤ))]
      have hdvd_iff : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ r * (ℓ : ℤ) ↔ (m : ℤ) ∣ r := by
        rw [hfactor, Nat.cast_mul, mul_comm (ℓ : ℤ) (m : ℤ), mul_comm r (ℓ : ℤ),
          mul_comm (m : ℤ) (ℓ : ℤ)]
        exact Int.mul_dvd_mul_iff_left (by positivity : (ℓ : ℤ) ≠ 0)
      simp only [hdvd_iff]
      split_ifs
      · rw [hfactor]; push_cast; ring
      · ring
    rw [hcongr]
    have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_pos.ne'
    apply mul_left_cancel₀ hℓC
    rw [← hmul_ℓ, hsum_big]
    split_ifs <;> ring
  have hT4 : ∑ j ∈ Finset.range m,
        zeta F ^ (r * ((j * ((Fintype.card F + 1) * ℓ) : ℕ) : ℤ)) =
      if ((m / 2 : ℕ) : ℤ) ∣ r then (m : ℂ) else 0 := by
    have hcongr : ∑ j ∈ Finset.range m,
          zeta F ^ (r * ((j * ((Fintype.card F + 1) * ℓ) : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range m, zeta F ^ ((2 * r * (ℓ : ℤ)) * (j : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hexp : r * ((j * ((Fintype.card F + 1) * ℓ) : ℕ) : ℤ) =
            (r * (ℓ : ℤ) * (j : ℤ)) * ((Fintype.card F + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hexp, hζ_pow_add]
        congr 1; ring
    have hper : ∀ j, zeta F ^ ((2 * r * (ℓ : ℤ)) * (j + m : ℕ)) =
        zeta F ^ ((2 * r * (ℓ : ℤ)) * (j : ℤ)) := fun j ↦ by
      have hexp : (2 * r * (ℓ : ℤ)) * ((j + m : ℕ) : ℤ) =
          (2 * r * (ℓ : ℤ)) * (j : ℤ) + ((Fintype.card F - 1 : ℕ) : ℤ) * (2 * r) := by
        rw [hfactor]; push_cast; ring
      rw [hexp, zpow_add₀ (zeta_ne_zero F), zpow_mul (zeta F) ((Fintype.card F - 1 : ℕ) : ℤ),
        zpow_natCast, (isPrimitiveRoot_zeta F).pow_eq_one, one_zpow, mul_one]
    have hmul_ℓ := sum_periodic_mul_range (d := ℓ) (n := m)
      (fun j ↦ zeta F ^ ((2 * r * (ℓ : ℤ)) * (j : ℤ))) hper
    have hsum_big : ∑ i ∈ Finset.range (Fintype.card F - 1),
          zeta F ^ ((2 * r * (ℓ : ℤ)) * (i : ℤ)) =
        if ((m / 2 : ℕ) : ℤ) ∣ r then (ℓ : ℂ) * (m : ℂ) else 0 := by
      rw [sum_primitiveRoot_zpow (isPrimitiveRoot_zeta F) (2 * r * (ℓ : ℤ))]
      have hdvd_iff : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ 2 * r * (ℓ : ℤ) ↔
          ((m / 2 : ℕ) : ℤ) ∣ r := by
        rw [hfactor, Nat.cast_mul, mul_comm (ℓ : ℤ) (m : ℤ), mul_comm (2 * r) (ℓ : ℤ),
          mul_comm (m : ℤ) (ℓ : ℤ),
          Int.mul_dvd_mul_iff_left (by positivity : (ℓ : ℤ) ≠ 0), mul_comm (2 : ℤ) r]
        exact h2dvd_iff m h2m
      simp only [hdvd_iff]
      rw [hfactor, Nat.cast_mul]
    rw [hcongr]
    have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_pos.ne'
    apply mul_left_cancel₀ hℓC
    have hmul_ℓ' : (ℓ : ℂ) * ∑ j ∈ Finset.range m, zeta F ^ ((2 * r * (ℓ : ℤ)) * (j : ℤ)) =
        ∑ i ∈ Finset.range (Fintype.card F - 1), zeta F ^ ((2 * r * (ℓ : ℤ)) * (i : ℤ)) := by
      have := hmul_ℓ.symm
      rwa [show ℓ * m = Fintype.card F - 1 from hfactor.symm] at this
    rw [hmul_ℓ', hsum_big]
    split_ifs <;> ring
  rw [sigmaE2_def, sum_eFinset_inclusion_exclusion F hω hℓ_prime hℓ_odd hfactor _ _ hfg,
    hT1, hT2, hT3, hT4]

/-- Evaluation of `σ_E^{(2)}(r)` when `q - 1 ∣ r`: `m * q * (ℓ - 1)`. -/
theorem sigmaE2_of_q_sub_one_dvd (F : Type*) [Field F] [Fintype F] (hF : Odd (Fintype.card F))
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ}
    (hr : (Fintype.card F - 1 : ℤ) ∣ r) :
    sigmaE2 F hε hω ℓ r = (m : ℂ) * (Fintype.card F : ℂ) * ((ℓ : ℂ) - 1) := by
  have h2m : 2 ∣ m := two_dvd_of_card_sub_one_eq_mul hF hℓ_odd hfactor
  have h2q : 2 ∣ Fintype.card F - 1 := by rw [hfactor]; exact dvd_mul_of_dvd_right h2m ℓ
  have hq1_eq : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
  have h_half_q : (((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ r := by
    have hd_nat : (Fintype.card F - 1) / 2 ∣ Fintype.card F - 1 := Nat.div_dvd_of_dvd h2q
    have hd : (((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ ((Fintype.card F - 1 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hd_nat
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hd
    exact hd.trans hr
  have hm_dvd : (m : ℤ) ∣ r := (hq1_eq ▸ dvd_mul_left (m : ℤ) (ℓ : ℤ)).trans hr
  have h_half_m : ((m / 2 : ℕ) : ℤ) ∣ r := by
    have hd : ((m / 2 : ℕ) : ℤ) ∣ (m : ℤ) := by exact_mod_cast Nat.div_dvd_of_dvd h2m
    exact hd.trans hm_dvd
  rw [sigmaE2_eq F hF hε hω hωε hℓ_prime hℓ_odd hfactor r]
  split_ifs
  have hqC : (Fintype.card F : ℂ) - 1 = (ℓ : ℂ) * (m : ℂ) := by exact_mod_cast hq1_eq
  calc
    ((Fintype.card F : ℂ) ^ 2 - 1) - ((Fintype.card F : ℂ) - 1) -
        (m : ℂ) * ((Fintype.card F : ℂ) + 1) + (m : ℂ)
        = ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) -
            (m : ℂ) * (Fintype.card F : ℂ) := by ring
    _ = ((ℓ : ℂ) * (m : ℂ)) * (Fintype.card F : ℂ) - (m : ℂ) * (Fintype.card F : ℂ) := by
          rw [hqC]
    _ = (m : ℂ) * (Fintype.card F : ℂ) * ((ℓ : ℂ) - 1) := by ring

/-- Evaluation of `σ_E^{(2)}(r)` when `m ∣ r` and `ℓ ∤ r`: `-m * q`. -/
theorem sigmaE2_of_m_dvd_not_ell (F : Type*) [Field F] [Fintype F] (hF : Odd (Fintype.card F))
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ}
    (hm : (m : ℤ) ∣ r) (hℓ : ¬ (ℓ : ℤ) ∣ r) :
    sigmaE2 F hε hω ℓ r = -(m : ℂ) * (Fintype.card F : ℂ) := by
  have h2m : 2 ∣ m := two_dvd_of_card_sub_one_eq_mul hF hℓ_odd hfactor
  have hq1_eq : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
  have hq_not : ¬ ((Fintype.card F - 1 : ℤ) ∣ r) := fun h ↦
    hℓ ((hq1_eq ▸ dvd_mul_right (ℓ : ℤ) (m : ℤ)).trans h)
  have hhq_not : ¬ ((((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ r) := fun h ↦ by
    apply hℓ
    have hℓ_dvd_hq : ℓ ∣ (Fintype.card F - 1) / 2 := by
      have : (Fintype.card F - 1) / 2 = ℓ * (m / 2) := by
        rw [hfactor, Nat.mul_div_assoc ℓ h2m]
      exact ⟨m / 2, this⟩
    exact (Int.natCast_dvd_natCast.mpr hℓ_dvd_hq).trans h
  have h_half_m : ((m / 2 : ℕ) : ℤ) ∣ r :=
    (show ((m / 2 : ℕ) : ℤ) ∣ (m : ℤ) from by exact_mod_cast Nat.div_dvd_of_dvd h2m).trans hm
  rw [sigmaE2_eq F hF hε hω hωε hℓ_prime hℓ_odd hfactor r]
  split_ifs
  ring

/-- Evaluation of `σ_E^{(2)}(r)` when `(q - 1) / 2 ∣ r` and `m ∤ r`: `-m * (ℓ - 1)`. -/
theorem sigmaE2_of_half_q_sub_one_dvd_not_m_dvd (F : Type*) [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ}
    (hhq : (((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ r) (hm : ¬ (m : ℤ) ∣ r) :
    sigmaE2 F hε hω ℓ r = -(m : ℂ) * ((ℓ : ℂ) - 1) := by
  have h2m : 2 ∣ m := two_dvd_of_card_sub_one_eq_mul hF hℓ_odd hfactor
  have hq1_eq : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
  have hq_not : ¬ ((Fintype.card F - 1 : ℤ) ∣ r) :=
    fun h ↦ hm ((hq1_eq ▸ dvd_mul_left (m : ℤ) (ℓ : ℤ)).trans h)
  have h_half_m : ((m / 2 : ℕ) : ℤ) ∣ r := by
    have hdiv_eq : (Fintype.card F - 1) / 2 = ℓ * (m / 2) := by
      rw [hfactor, Nat.mul_div_assoc ℓ h2m]
    have hd : ((m / 2 : ℕ) : ℤ) ∣ (((Fintype.card F - 1) / 2 : ℕ) : ℤ) := by
      rw [hdiv_eq, Nat.cast_mul]; exact dvd_mul_left _ _
    exact hd.trans hhq
  rw [sigmaE2_eq F hF hε hω hωε hℓ_prime hℓ_odd hfactor r]
  split_ifs
  have hqC : (Fintype.card F : ℂ) - 1 = (ℓ : ℂ) * (m : ℂ) := by exact_mod_cast hq1_eq
  calc
    0 - ((Fintype.card F : ℂ) - 1) - 0 + (m : ℂ)
        = -(ℓ : ℂ) * (m : ℂ) + (m : ℂ) := by rw [hqC]; ring
    _ = -(m : ℂ) * ((ℓ : ℂ) - 1) := by ring

/-- Evaluation of `σ_E^{(2)}(r)` when `m / 2 ∣ r`, `m ∤ r`, and `ℓ ∤ r`: `m`. -/
theorem sigmaE2_of_half_m_dvd_not_m_not_ell (F : Type*) [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ}
    (hhm : ((m / 2 : ℕ) : ℤ) ∣ r) (hm : ¬ (m : ℤ) ∣ r) (hℓ : ¬ (ℓ : ℤ) ∣ r) :
    sigmaE2 F hε hω ℓ r = (m : ℂ) := by
  have h2m : 2 ∣ m := two_dvd_of_card_sub_one_eq_mul hF hℓ_odd hfactor
  have hq1_eq : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
  have hq_not : ¬ ((Fintype.card F - 1 : ℤ) ∣ r) :=
    fun h ↦ hm ((hq1_eq ▸ dvd_mul_left (m : ℤ) (ℓ : ℤ)).trans h)
  have hhq_not : ¬ ((((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ r) := fun h ↦ by
    apply hℓ
    have hdiv_eq : (Fintype.card F - 1) / 2 = ℓ * (m / 2) := by
      rw [hfactor, Nat.mul_div_assoc ℓ h2m]
    have hd : (ℓ : ℤ) ∣ (((Fintype.card F - 1) / 2 : ℕ) : ℤ) := by
      rw [hdiv_eq, Nat.cast_mul]; exact dvd_mul_right _ _
    exact hd.trans h
  rw [sigmaE2_eq F hF hε hω hωε hℓ_prime hℓ_odd hfactor r]
  split_ifs
  ring

/-- Evaluation of `σ_E^{(2)}(r)` in the complementary zero case `(m / 2) ∤ r`: `0`. -/
theorem sigmaE2_of_not_half_m_dvd (F : Type*) [Field F] [Fintype F] (hF : Odd (Fintype.card F))
    {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) {r : ℤ} (hhm : ¬ ((m / 2 : ℕ) : ℤ) ∣ r) :
    sigmaE2 F hε hω ℓ r = 0 := by
  have h2m : 2 ∣ m := two_dvd_of_card_sub_one_eq_mul hF hℓ_odd hfactor
  have hm_not : ¬ (m : ℤ) ∣ r := fun h ↦
    hhm ((show ((m / 2 : ℕ) : ℤ) ∣ (m : ℤ) from by exact_mod_cast Nat.div_dvd_of_dvd h2m).trans h)
  have hq1_eq : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
  have hq_not : ¬ ((Fintype.card F - 1 : ℤ) ∣ r) :=
    fun h ↦ hm_not ((hq1_eq ▸ dvd_mul_left (m : ℤ) (ℓ : ℤ)).trans h)
  have hhq_not : ¬ ((((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ r) := fun h ↦ by
    apply hhm
    have hdiv_eq : (Fintype.card F - 1) / 2 = ℓ * (m / 2) := by
      rw [hfactor, Nat.mul_div_assoc ℓ h2m]
    have hd : ((m / 2 : ℕ) : ℤ) ∣ (((Fintype.card F - 1) / 2 : ℕ) : ℤ) := by
      rw [hdiv_eq, Nat.cast_mul]; exact dvd_mul_left _ _
    exact hd.trans h
  rw [sigmaE2_eq F hF hε hω hωε hℓ_prime hℓ_odd hfactor r]
  split_ifs
  ring

end SigmaE

end Sum1Lemma

end Papers.arxiv_2604_01953
