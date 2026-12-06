module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zeng, Hangyang Meng, "Hall complement
   numbers", arXiv:2607.15010 (v1), https://arxiv.org/abs/2607.15010. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2607_15010.Defs

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.Finite.UpperPSeries
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
import PaperLib.GroupTheory.TriangleGroup.Macbeath
import Papers.arxiv_2607_15010.NumberTheory
import Papers.arxiv_2607_15010.PSL2Subgroups

/-!
# Classification of Hall Complement Numbers

Formalization of the main classification theorem and sufficiency lemma for
`Papers.arxiv_2607_15010` (*Hall complement numbers*, Yu Zeng and Hangyang Meng,
`arXiv:2607.15010v1`):

- **Sufficiency for $m = 4k + 2$ (`isHallComplementNumber_four_mul_add_two`)**: for every $k \in
  \mathbb{N}$, $4k + 2$ is a Hall complement number (via cyclic Sylow $2$-subgroups, Burnside's
  $2$-nilpotency theorem, the Feit–Thompson Odd Order Theorem, and Philip Hall's existence theorem
  for finite solvable groups).
- **Main Classification Theorem (`isHallComplementNumber_iff`)**: a natural number $m$ is a
  Hall complement number if and only if $m = 1$ or $m = 4k + 2$ for some $k \in \mathbb{N}$.
- **Concrete examples on $D_{30}$ and $A_5$ (`exists_isHallSubgroup_dihedralGroup_fifteen_six`,
  `not_isHallComplementNumber_four`, `isHallComplementNumber_six`)**: $D_{30}$ has order $30$ with
  $6$ a Hall divisor and admits a Hall subgroup of order $30 / 6 = 5$, while $A_5$ has order $60$
  with $4$ a Hall divisor and admits no subgroup of order $60 / 4 = 15$, showing that $4$ is not a
  Hall complement number while $6$ is.

## Axiom boundary

- `not_isHallComplementNumber_four` and the necessity direction of `isHallComplementNumber_iff`
  are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `isHallComplementNumber_four_mul_add_two` (and consequently the sufficiency direction of
  `isHallComplementNumber_iff`, `isHallComplementNumber_iff_of_pos`, `isHallComplementNumber_six`,
  and `exists_isHallSubgroup_dihedralGroup_fifteen_six`) invokes `Group.isSolvable_of_odd_natCard`
  (`PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder`, the Feit–Thompson Odd Order Theorem: W. Feit
  and J. G. Thompson, "Solvability of groups of odd order", *Pacific J. Math.* 13 (1963),
  775–1029), which in `PaperLib` is derived as a `@[megatheorem_corollary]` of the allowlisted
  `megatheorem` `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff`.

## Main declarations

- `Papers.arxiv_2607_15010.isHallComplementNumber_four_mul_add_two`
- `Papers.arxiv_2607_15010.isHallComplementNumber_iff`
- `Papers.arxiv_2607_15010.isHallComplementNumber_iff_of_pos`
- `Papers.arxiv_2607_15010.isHallComplementNumber_six`
- `Papers.arxiv_2607_15010.not_isHallComplementNumber_four`
- `Papers.arxiv_2607_15010.exists_isHallSubgroup_dihedralGroup_fifteen_six`

## Source correspondence

- `Hall_complement_number.tex` (`arXiv:2607.15010v1`):
  - Section 2, Lemma 2.1: `isHallComplementNumber_four_mul_add_two`.
  - Section 1, Theorem A: `isHallComplementNumber_iff`, `isHallComplementNumber_iff_of_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_15010

/-- For every non-negative integer $k$, $m = 4k + 2$ is a Hall complement number. -/
theorem isHallComplementNumber_four_mul_add_two (k : ℕ) :
    IsHallComplementNumber (4 * k + 2) := by
  classical
  refine ⟨by omega, fun G _ _ hdiv ↦ ?_⟩
  let m : ℕ := 4 * k + 2
  have hm_dvd : m ∣ Nat.card G := hdiv.dvd
  have hm_cop : Nat.Coprime m (Nat.card G / m) := hdiv.coprime_div
  have hcard_pos : 0 < Nat.card G := hdiv.pos_right
  have hdiv_pos : 0 < Nat.card G / m := Nat.div_pos hdiv.le hdiv.pos_left
  have hnot2_div : ¬ 2 ∣ Nat.card G / m := fun h2 ↦
    Nat.prime_two.not_dvd_one
      (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd ⟨2 * k + 1, by ring⟩ h2)
  have hnot2_odd_part : ¬ 2 ∣ (2 * k + 1) * (Nat.card G / m) := by
    intro h2
    rcases Nat.prime_two.dvd_mul.mp h2 with h2a | h2b
    · omega
    · exact hnot2_div h2b
  have hfac2 : (Nat.card G).factorization 2 = 1 := by
    have hcard_eq : Nat.card G = 2 * ((2 * k + 1) * (Nat.card G / m)) := by
      calc Nat.card G = m * (Nat.card G / m) := (Nat.mul_div_cancel' hm_dvd).symm
        _ = 2 * ((2 * k + 1) * (Nat.card G / m)) := by dsimp [m]; ring
    rw [hcard_eq, Nat.factorization_mul (by decide) (Nat.mul_pos (by omega) hdiv_pos).ne',
      Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hnot2_odd_part, add_zero]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hPcard : Nat.card P = 2 := by
    rw [P.card_eq_multiplicity, hfac2, pow_one]
  have hPcyc : IsCyclic P := isCyclic_of_prime_card (by rw [hPcard])
  have hp2 : Group.IsPNilpotent 2 G := Group.isPNilpotent_two_of_isCyclic_sylow ⟨P, hPcyc⟩
  let K : Subgroup G := Subgroup.piCore ({2}ᶜ : Set ℕ) G
  have hKhall : K.IsHallPiSubgroup ({2}ᶜ : Set ℕ) :=
    (Group.isPNilpotent_iff_isHallPiSubgroup_piCore (G := G) Nat.prime_two).mp hp2
  have hK_odd : Odd (Nat.card K) := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2K : 2 ∣ Nat.card K := Nat.dvd_of_mod_eq_zero (by omega)
    exact (isPiGroup_iff_prime_dvd_card.mp hKhall.1 2 Nat.prime_two h2K) rfl
  have hK_solv : Group.IsSolvable K := Group.isSolvable_of_odd_natCard hK_odd
  have hQ_card_dvd : Nat.card (G ⧸ K) ∣ 2 := by
    rw [← K.index_eq_card]
    have hidx_dvd_G : K.index ∣ Nat.card G := K.index_dvd_card
    have hnot_odd_prime : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ K.index := fun q hq hq2 ↦
      hKhall.not_dvd_index hq (by simpa using hq2)
    rw [← Nat.factorization_le_iff_dvd K.index_ne_zero_of_finite (by decide)]
    intro q
    by_cases hq2 : q = 2
    · subst hq2
      have hle_G : K.index.factorization 2 ≤ (Nat.card G).factorization 2 :=
        (Nat.factorization_le_iff_dvd K.index_ne_zero_of_finite hcard_pos.ne').mpr hidx_dvd_G 2
      simpa [hfac2, Nat.prime_two.factorization_self] using hle_G
    · by_cases hqp : q.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd (hnot_odd_prime q hqp hq2)]
        exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hqp]
        exact Nat.zero_le _
  have hQ_solv : Group.IsSolvable (G ⧸ K) := by
    have hQ_pos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
    have hQ_le2 : Nat.card (G ⧸ K) ≤ 2 := Nat.le_of_dvd (by decide) hQ_card_dvd
    have hQ_comm : IsMulCommutative (G ⧸ K) := by
      rcases Nat.lt_or_eq_of_le hQ_le2 with hlt1 | h2
      · have h1 : Nat.card (G ⧸ K) = 1 := by omega
        have _ : Subsingleton (G ⧸ K) := Finite.card_le_one_iff_subsingleton.mp h1.le
        infer_instance
      · have hcyc : IsCyclic (G ⧸ K) := isCyclic_of_prime_card (p := 2) h2
        infer_instance
    infer_instance
  have hG_solv : Group.IsSolvable G :=
    Group.isSolvable_of_ker_le_range K.subtype (QuotientGroup.mk' K)
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  let π : Set ℕ := {p : ℕ | p ∣ Nat.card G / m}
  obtain ⟨H, hHpi⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) π
  refine ⟨H, hHpi.isHallSubgroup, ?_⟩
  rw [hHpi.natCard_eq_prod]
  have hfilter : (Nat.card G).primeFactors.filter (· ∈ π) = (Nat.card G / m).primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, π, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hp, _, _⟩, hpdvd⟩ ↦ ⟨hp, hpdvd, hdiv_pos.ne'⟩,
      fun ⟨hp, hpdvd, _⟩ ↦ ⟨⟨hp, hpdvd.trans (Nat.div_dvd_of_dvd hm_dvd), hcard_pos.ne'⟩, hpdvd⟩⟩
  rw [hfilter]
  have hprod_congr :
      ∏ p ∈ (Nat.card G / m).primeFactors, p ^ (Nat.card G).factorization p =
        ∏ p ∈ (Nat.card G / m).primeFactors, p ^ (Nat.card G / m).factorization p := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_div : p ∣ Nat.card G / m := Nat.dvd_of_mem_primeFactors hp
    have hp_not_dvd_m : ¬ p ∣ m := fun hpm ↦
      hp_prime.not_dvd_one (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd hpm hp_dvd_div)
    have hG_eq : Nat.card G = m * (Nat.card G / m) := (Nat.mul_div_cancel' hm_dvd).symm
    have hm_fac0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_m
    have hfac_eq : (Nat.card G).factorization p = (Nat.card G / m).factorization p := by
      conv_lhs => rw [hG_eq]
      rw [Nat.factorization_mul hdiv.pos_left.ne' hdiv_pos.ne', Finsupp.add_apply, hm_fac0,
        zero_add]
    rw [hfac_eq]
  rw [hprod_congr]
  exact (Nat.prod_primeFactors_pow_factorization hdiv_pos.ne').symm

/-- A natural number $m$ is a Hall complement number if and only if either $m = 1$ or $m = 4k + 2$
for some non-negative integer $k$. -/
theorem isHallComplementNumber_iff {m : ℕ} :
    IsHallComplementNumber m ↔ m = 1 ∨ ∃ k : ℕ, m = 4 * k + 2 := by
  refine ⟨fun hm ↦ ?_, ?_⟩
  · by_contra! hnot
    have hm_pos : 0 < m := hm.1
    have hm_ne1 : m ≠ 1 := hnot.1
    have hm_ge2 : 2 ≤ m := by omega
    have hm_case : Odd m ∨ 4 ∣ m := by
      have hmod4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hmod4 with h0 | h1 | h2 | h3
      · exact Or.inr ⟨m / 4, by omega⟩
      · exact Or.inl (Nat.odd_iff.mpr (by omega))
      · exact False.elim (hnot.2 (m / 4) (by omega))
      · exact Or.inl (Nat.odd_iff.mpr (by omega))
    obtain ⟨p, hp_prime, hp_odd, hp11, hdiv_p1, hdiv_psl_fn⟩ :=
      exists_prime_gt_eleven_isHallDivisor hm_ge2
    have hdiv_psl : IsHallDivisor m (p * (p - 1) * (p + 1) / 2) := hdiv_psl_fn hm_case
    have : Fact p.Prime := ⟨hp_prime⟩
    let G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)
    have hGcard : Nat.card G = p * (p - 1) * (p + 1) / 2 :=
      natCard_psl2_zmod_prime_eq p (by omega)
    have hdiv_G : IsHallDivisor m (Nat.card G) := hGcard ▸ hdiv_psl
    obtain ⟨H, _, hHcard⟩ := hm.exists_isHallSubgroup G hdiv_G
    have hGcard_pos : 0 < Nat.card G := hdiv_G.pos_right
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      have hH_eq : Nat.card H = Nat.card G := htop ▸ Subgroup.card_top
      have hle : Nat.card G ≤ Nat.card G / m := hH_eq ▸ hHcard.le
      have hlt : Nat.card G / m < Nat.card G := Nat.div_lt_self hGcard_pos hm_ge2
      omega
    obtain ⟨t, ht⟩ : 2 ∣ p - 1 := by
      obtain ⟨u, hu⟩ := hp_odd
      exact ⟨u, by omega⟩
    have ht_pos : 0 < t := by omega
    have hGcard_eq : Nat.card G = (p * t) * (p + 1) := by
      rw [hGcard]
      have hmul2 : p * (p - 1) * (p + 1) = (p * t * (p + 1)) * 2 := by
        rw [ht]
        ring
      rw [hmul2, Nat.mul_div_left _ (by decide)]
    have hpdvd_G : p ∣ Nat.card G := by
      rw [hGcard_eq]
      exact ⟨t * (p + 1), by ring⟩
    have hp_not_dvd_m : ¬ p ∣ m := by
      intro hpm
      have hm_le : m ≤ p - 1 := hdiv_p1.le
      have hp_le : p ≤ m := Nat.le_of_dvd hm_pos hpm
      omega
    have hGm_eq : Nat.card H * m = Nat.card G := by
      rw [hHcard]
      exact Nat.div_mul_cancel hdiv_G.dvd
    have hpdvd_H : p ∣ Nat.card H :=
      (hp_prime.dvd_mul.mp (hGm_eq ▸ hpdvd_G)).resolve_right hp_not_dvd_m
    have hp_not_dvd_idx : ¬ p ∣ H.index := by
      intro hpidx
      have hp2_dvd_G : p ^ 2 ∣ Nat.card G := by
        rw [← H.card_mul_index, sq]
        exact mul_dvd_mul hpdvd_H hpidx
      have hp2_dvd_mul : p ^ 2 ∣ (p * t) * (p + 1) := hGcard_eq ▸ hp2_dvd_G
      have hpdvd_tp1 : p ∣ t * (p + 1) := by
        obtain ⟨u, hu⟩ := hp2_dvd_mul
        have hmul_eq : p * (t * (p + 1)) = p * (p * u) := by
          calc p * (t * (p + 1)) = (p * t) * (p + 1) := by ring
            _ = p ^ 2 * u := hu
            _ = p * (p * u) := by ring
        exact ⟨u, Nat.eq_of_mul_eq_mul_left hp_prime.pos hmul_eq⟩
      rcases hp_prime.dvd_mul.mp hpdvd_tp1 with hpt | hp1
      · have hle := Nat.le_of_dvd ht_pos hpt
        omega
      · have h1 : p ∣ (p + 1) - p := Nat.dvd_sub hp1 (dvd_refl p)
        rw [Nat.add_sub_cancel_left] at h1
        exact hp_prime.not_dvd_one h1
    obtain ⟨Q⟩ : Nonempty (Sylow p H) := inferInstance
    let P₀ : Subgroup G := (Q : Subgroup H).map H.subtype
    have hP₀_le : P₀ ≤ H := Subgroup.map_subtype_le _
    have hP₀_p : IsPGroup p P₀ := Q.isPGroup.map H.subtype
    have hP₀_card : Nat.card P₀ = p ^ (Nat.card G).factorization p := by
      have he : (Q : Subgroup H) ≃ P₀ :=
        (Subgroup.equivMapOfInjective (Q : Subgroup H) H.subtype Subtype.coe_injective).toEquiv
      rw [← Nat.card_congr he, Q.card_eq_multiplicity]
      congr 1
      have hidx0 : H.index.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_idx
      rw [← H.card_mul_index, Nat.factorization_mul Nat.card_pos.ne' H.index_ne_zero_of_finite,
        Finsupp.add_apply, hidx0, add_zero]
    have hP₀_not_dvd_idx : ¬ p ∣ P₀.index := by
      intro hpidx
      have hp_fac_dvd : p ^ ((Nat.card G).factorization p + 1) ∣ Nat.card G := by
        conv_rhs => rw [← P₀.card_mul_index]
        rw [hP₀_card, pow_succ]
        exact mul_dvd_mul_left _ hpidx
      have hle := (hp_prime.pow_dvd_iff_le_factorization hGcard_pos.ne').mp hp_fac_dvd
      omega
    let P : Sylow p G := hP₀_p.toSylow hP₀_not_dvd_idx
    have hP_le : (P : Subgroup G) ≤ H :=
      (hP₀_p.toSylow_coe hP₀_not_dvd_idx).le.trans hP₀_le
    have hH_dvd_borel : Nat.card H ∣ p * (p - 1) / 2 :=
      card_dvd_borel_of_sylow_le_psl2 p (by omega) hH_ne_top P hP_le
    have hborel_eq : p * (p - 1) / 2 = p * t := by
      have hmul2 : p * (p - 1) = (p * t) * 2 := by
        rw [ht]
        ring
      rw [hmul2, Nat.mul_div_left _ (by decide)]
    rw [hborel_eq] at hH_dvd_borel
    obtain ⟨c, hc⟩ := hH_dvd_borel
    have hm_mul : (p * t) * m = (p * t) * ((p + 1) * c) := by
      calc (p * t) * m = (Nat.card H * c) * m := by rw [hc]
        _ = (Nat.card H * m) * c := by ring
        _ = Nat.card G * c := by rw [hGm_eq]
        _ = ((p * t) * (p + 1)) * c := by rw [hGcard_eq]
        _ = (p * t) * ((p + 1) * c) := by ring
    have hm_eq : m = (p + 1) * c :=
      Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp_prime.pos ht_pos) hm_mul
    have hc_pos : 0 < c := by
      by_contra hc0
      have hc_eq0 : c = 0 := by omega
      rw [hc_eq0, mul_zero] at hm_eq
      omega
    have hp1_le_m : p + 1 ≤ m := by
      rw [hm_eq]
      exact Nat.le_mul_of_pos_right (p + 1) hc_pos
    have hm_le_p1 : m ≤ p - 1 := hdiv_p1.le
    omega
  · rintro (rfl | ⟨k, rfl⟩)
    · exact isHallComplementNumber_one
    · exact isHallComplementNumber_four_mul_add_two k

/-- Explicit positive-integer classification of Hall complement numbers: for any positive integer
$m > 0$, every finite group $G$ with $m$ a Hall divisor of $|G|$ admits a Hall subgroup of order
$|G| / m$ if and only if $m = 1$ or $m = 4k + 2$ for some $k \in \mathbb{N}$. -/
theorem isHallComplementNumber_iff_of_pos {m : ℕ} (hm : 0 < m) :
    (∀ (G : Type) [Group G] [Finite G],
      IsHallDivisor m (Nat.card G) →
      ∃ H : Subgroup G, H.IsHallSubgroup ∧ Nat.card H = Nat.card G / m) ↔
      m = 1 ∨ ∃ k : ℕ, m = 4 * k + 2 := by
  rw [← isHallComplementNumber_iff, isHallComplementNumber_iff_forall, and_iff_right hm]

/-- Concrete example: $m = 6 = 4 \cdot 1 + 2$ is a Hall complement number. -/
theorem isHallComplementNumber_six : IsHallComplementNumber 6 :=
  isHallComplementNumber_four_mul_add_two 1

/-- Concrete counterexample: $m = 4$ is not a Hall complement number, witnessed directly on $A_5$
(`alternatingGroup (Fin 5)` of order $60$, for which $4$ is a Hall divisor while $A_5$ admits no
subgroup of order $60 / 4 = 15$). -/
theorem not_isHallComplementNumber_four : ¬ IsHallComplementNumber 4 := by
  intro h4
  have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hdiv : IsHallDivisor 4 (Nat.card (alternatingGroup (Fin 5))) := by
    rw [hcardA5]
    refine ⟨by decide, by decide, by decide, by decide⟩
  obtain ⟨H, _, hHcard⟩ := h4.exists_isHallSubgroup (alternatingGroup (Fin 5)) hdiv
  rw [hcardA5] at hHcard
  have hH15 : Nat.card H = 15 := by omega
  have hidx4 : H.index = 4 := by
    have hmul := H.card_mul_index
    rw [hH15, hcardA5] at hmul
    omega
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hidx4
    omega
  have hdvd : Nat.card (alternatingGroup (Fin 5)) ∣ Nat.factorial H.index :=
    IsSimpleGroup.natCard_dvd_index_factorial_of_ne_top hH_ne_top
  rw [hcardA5, hidx4] at hdvd
  exact absurd hdvd (by decide)

/-- Concrete example on $D_{30}$: $6$ is a Hall divisor of $|D_{30}| = 30$, and $D_{30}$
(`DihedralGroup 15`) admits a Hall subgroup of order $30 / 6 = 5$. -/
theorem exists_isHallSubgroup_dihedralGroup_fifteen_six :
    IsHallDivisor 6 (Nat.card (DihedralGroup 15)) ∧
      ∃ H : Subgroup (DihedralGroup 15), H.IsHallSubgroup ∧
        Nat.card H = Nat.card (DihedralGroup 15) / 6 := by
  have hcardD : Nat.card (DihedralGroup 15) = 30 := DihedralGroup.nat_card
  have hdiv : IsHallDivisor 6 (Nat.card (DihedralGroup 15)) := by
    rw [hcardD]
    refine ⟨by decide, by decide, by decide, by decide⟩
  exact ⟨hdiv, isHallComplementNumber_six.exists_isHallSubgroup (DihedralGroup 15) hdiv⟩

end Papers.arxiv_2607_15010
