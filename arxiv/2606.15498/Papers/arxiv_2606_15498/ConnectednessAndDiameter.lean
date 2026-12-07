module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Safari, Farzad Shaveisi, Reza
   Nikandish, "Inclusion graph of annihilators in a commutative ring", arXiv:2606.15498 (v1),
   https://arxiv.org/abs/2606.15498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2606_15498.Defs

import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.Operations

/-!
# Connectedness and Diameter of the Inclusion Graph of Annihilators

This module formalizes the connectedness criterion, diameter bound $\le 4$, and diameter-two
characterizations from Section 2 of `arXiv:2606.15498v1` (*Inclusion graph of annihilators in a
commutative ring* by Hana Safari, Farzad Shaveisi, and Reza Nikandish) under standard Lean
axioms.

## Main declarations

* Connectedness and diameter bound: `not_preconnected_inclusionAnnGraph_iff`,
  `not_connected_inclusionAnnGraph_iff`, `ediam_inclusionAnnGraph_le_four`,
  `diam_inclusionAnnGraph_le_four`.
* Diameter $\le 2$ and module zero divisors:
  `exists_zeroDivisor_moduleZeroDivisors_elemAnn_eq`,
  `exists_nonZeroZeroDivisor_moduleZeroDivisors_elemAnn_eq`,
  `exists_nonZeroZeroDivisor_moduleZeroDivisors_elemAnn_eq_of_not_isReduced`,
  `exists_nonZeroZeroDivisor_moduleZeroDivisors_elemAnn_eq_of_isNoetherianRing`.
* Counterexample on $\mathbb{Z}_4 \times \mathbb{Z}_4$:
  `two_two_mem_nonZeroZeroDivisors_zmod4_prod`, `moduleZeroDivisors_elemAnn_two_two_zmod4_prod`,
  `ediam_inclusionAnnGraph_zmod4_prod`, `diam_inclusionAnnGraph_zmod4_prod`,
  `diam_inclusionAnnGraph_zmod4_prod_ne_four`, `not_ediam_inclusionAnnGraph_zmod4_prod_le_two`.
* Characterization of $\mathrm{diam}(\Gamma'(R)) \le 2$:
  `ediam_inclusionAnnGraph_le_two_iff`, `diam_inclusionAnnGraph_le_two_iff`.

## Source correspondence

* `InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`):
  Theorem 2.1 (lines 156–180), Theorem 2.2 (lines 186–195), Example 2.1 (lines 198–201), and
  Theorem 2.3 (lines 202–214).

## Formalization Notes

* In Theorem 2.2 (lines 186–195), the literal statement asserts
  $Z(\mathrm{ann}_R(x)) = Z(R)$ for some $x \in Z(R)$ (satisfied by $x = 0$), whereas the proof
  seeks $x \in Z(R)^*$ by terminating an ascending chain of annihilators; we prove both the
  literal statement and the $Z(R)^*$ variants under ACC on `annihilatorIdealSet R` /
  `IsNoetherianRing R` (and unconditionally when `¬ IsReduced R`).
* In Example 2.1 (lines 198–201), the source states
  $\mathrm{diam}(\Gamma'(\mathbb{Z}_4 \times \mathbb{Z}_4)) = 4$; the actual diameter is $3$,
  which still exceeds $2$ and refutes the converse.
-/

public section

namespace Papers.arxiv_2606_15498

/-! ### 1. Connectedness and Diameter Bound -/

section ConnectednessAndDiam

variable {R : Type*} [CommRing R]

private lemma edist_le_one_of_comparable {u v : Ring.nonZeroZeroDivisors R}
    (h : elemAnn R u.1 ≤ elemAnn R v.1 ∨ elemAnn R v.1 ≤ elemAnn R u.1) :
    (inclusionAnnGraph R).edist u v ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq, inclusionAnnGraph_adj]
  exact (eq_or_ne u v).elim Or.inr fun huv ↦ Or.inl ⟨huv, h⟩

private lemma isReduced_of_mul_self_eq_zero (hsq : ∀ a : R, a * a = 0 → a = 0) :
    IsReduced R := by
  rw [isReduced_iff]
  intro x ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [pow_zero] at hn
      have : Subsingleton R := subsingleton_of_zero_eq_one hn.symm
      exact Subsingleton.elim x 0
    · simp only [zero_add, pow_one] at hn; exact hn
    · have hpow : x ^ (k + 1) * x ^ (k + 1) = 0 := by
        calc x ^ (k + 1) * x ^ (k + 1) = x ^ (k + 2) * x ^ k := by ring
          _ = 0 := by rw [hn, zero_mul]
      exact ih (k + 1) (Nat.lt_succ_self (k + 1)) (hsq _ hpow)

private lemma elemAnn_eq_of_mem_of_inf_bot {p q : Ideal R} (hq : q.IsPrime)
    (hpq : p ⊓ q = ⊥) {u : Ring.nonZeroZeroDivisors R} (hu : u.1 ∈ p) :
    elemAnn R u.1 = q := by
  refine le_antisymm (fun r hr ↦ ?_) fun r hrq ↦ ?_
  · have hru : r * u.1 ∈ q := (mem_elemAnn_iff.mp hr) ▸ q.zero_mem
    refine (hq.mem_or_mem hru).resolve_right fun huq ↦ u.2.1 ?_
    have hu_bot : u.1 ∈ p ⊓ q := ⟨hu, huq⟩
    rwa [hpq, Submodule.mem_bot] at hu_bot
  · rw [mem_elemAnn_iff, ← Submodule.mem_bot (R := R), ← hpq]
    exact ⟨p.mul_mem_left r hu, q.mul_mem_right u.1 hrq⟩

private lemma not_preconnected_of_isReduced_of_enatCard_minimalPrimes_eq_two
    (hred : IsReduced R) (hcard : ENat.card (minimalPrimes R) = 2) :
    ¬ (inclusionAnnGraph R).Preconnected := by
  rw [ENat.card_coe_set_eq, Set.encard_eq_two] at hcard
  obtain ⟨p₁, p₂, hpne, hmin⟩ := hcard
  have hp₁ : p₁ ∈ minimalPrimes R := hmin ▸ Set.mem_insert p₁ {p₂}
  have hp₂ : p₂ ∈ minimalPrimes R := hmin ▸ Set.mem_insert_of_mem p₁ rfl
  have hp₁_prime : p₁.IsPrime := hp₁.isPrime
  have hp₂_prime : p₂.IsPrime := hp₂.isPrime
  have hnle₁₂ : ¬ (p₁ ≤ p₂) := fun h ↦ hpne (le_antisymm h (hp₂.2 ⟨hp₁_prime, bot_le⟩ h))
  have hnle₂₁ : ¬ (p₂ ≤ p₁) := fun h ↦ hpne (le_antisymm (hp₁.2 ⟨hp₂_prime, bot_le⟩ h) h)
  have hinf : p₁ ⊓ p₂ = ⊥ := by
    have hsInf : sInf (minimalPrimes R) = (⊥ : Ideal R) := by
      rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced]
    simpa only [hmin, sInf_pair] using hsInf
  obtain ⟨x, hx₁, hx₂⟩ := IsConcreteLE.not_le_iff_exists.mp hnle₁₂
  obtain ⟨y, hy₂, hy₁⟩ := IsConcreteLE.not_le_iff_exists.mp hnle₂₁
  have hx0 : x ≠ 0 := fun h ↦ hx₂ (h ▸ p₂.zero_mem)
  have hy0 : y ≠ 0 := fun h ↦ hy₁ (h ▸ p₁.zero_mem)
  have hxy0 : x * y = 0 := by
    have hmem : x * y ∈ p₁ ⊓ p₂ := ⟨p₁.mul_mem_right y hx₁, p₂.mul_mem_left x hy₂⟩
    rwa [hinf, Submodule.mem_bot] at hmem
  let vx : Ring.nonZeroZeroDivisors R := ⟨x, hx0, y, hy0, hxy0⟩
  let vy : Ring.nonZeroZeroDivisors R := ⟨y, hy0, x, hx0, mul_comm y x ▸ hxy0⟩
  have hmem_or : ∀ u : Ring.nonZeroZeroDivisors R, u.1 ∈ p₁ ∨ u.1 ∈ p₂ := fun u ↦ by
    have huZ : u.1 ∈ ⋃ p ∈ minimalPrimes R, (p : Set R) := by
      rw [iUnion_minimalPrimes_eq_zeroDivisors]; exact u.2.2
    rw [hmin] at huZ
    simpa only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop,
      exists_eq_or_imp, exists_eq_left, SetLike.mem_coe] using huZ
  have hnot_adj : ∀ {u v : Ring.nonZeroZeroDivisors R},
      u.1 ∈ p₁ → v.1 ∈ p₂ → ¬ (inclusionAnnGraph R).Adj u v := fun hu₁ hv₂ hadj ↦ by
    rw [inclusionAnnGraph_adj, elemAnn_eq_of_mem_of_inf_bot hp₂_prime hinf hu₁,
      elemAnn_eq_of_mem_of_inf_bot hp₁_prime (inf_comm p₁ p₂ ▸ hinf) hv₂] at hadj
    exact hadj.2.elim hnle₂₁ hnle₁₂
  have hadj_iff : ∀ {u v : Ring.nonZeroZeroDivisors R},
      (inclusionAnnGraph R).Adj u v → (u.1 ∈ p₁ ↔ v.1 ∈ p₁) := fun {u v} hadj ↦
    ⟨fun hu₁ ↦ (hmem_or v).resolve_right fun hv₂ ↦ hnot_adj hu₁ hv₂ hadj,
     fun hv₁ ↦ (hmem_or u).resolve_right fun hu₂ ↦ hnot_adj hv₁ hu₂ hadj.symm⟩
  intro hpre
  obtain ⟨w⟩ := hpre vx vy
  have hwalk_iff : ∀ {u v : Ring.nonZeroZeroDivisors R},
      (inclusionAnnGraph R).Walk u v → (u.1 ∈ p₁ ↔ v.1 ∈ p₁) := by
    intro u v p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_iff hadj).trans ih
  exact hy₁ ((hwalk_iff w).mp hx₁)

private lemma isPrime_elemAnn_of_zeroDivisors_subset_union
    {u v : Ring.nonZeroZeroDivisors R}
    (hsub : Ring.zeroDivisors R ⊆ (elemAnn R u.1 : Set R) ∪ (elemAnn R v.1 : Set R))
    (hred : IsReduced R) : (elemAnn R u.1).IsPrime := by
  refine ⟨elemAnn_ne_top_iff.mpr u.2.1, fun {a b} hab ↦ ?_⟩
  by_contra! hnot
  rcases hnot with ⟨ha, hb⟩
  have hau : a * u.1 ≠ 0 := fun h ↦ ha (mem_elemAnn_iff.mpr h)
  have haub : (a * u.1) * b = 0 := by rw [mul_right_comm, mem_elemAnn_iff.mp hab]
  have hbZ : b ∈ Ring.zeroDivisors R := ⟨a * u.1, hau, mul_comm b (a * u.1) ▸ haub⟩
  have hbv : b ∈ elemAnn R v.1 := (hsub hbZ).resolve_left hb
  have hb0 : b ≠ 0 := fun h ↦ hb (by simpa only [h] using (elemAnn R u.1).zero_mem)
  have hb_sub : (elemAnn R b : Set R) ⊆ (elemAnn R u.1 : Set R) ∪ (elemAnn R v.1 : Set R) :=
    (coe_elemAnn_subset_zeroDivisors hb0).trans hsub
  rcases ideal_le_or_le_of_subset_union hb_sub with hbu | hbv_le
  · have hau_mem : a * u.1 ∈ elemAnn R u.1 := hbu (mem_elemAnn_iff.mpr haub)
    have hau2 : (a * u.1) ^ 2 = 0 := by
      calc (a * u.1) ^ 2 = a * (a * u.1 * u.1) := by ring
        _ = 0 := by rw [mem_elemAnn_iff.mp hau_mem, mul_zero]
    exact hau (IsNilpotent.eq_zero ⟨2, hau2⟩)
  · have hvb : v.1 ∈ elemAnn R b :=
      mem_elemAnn_iff.mpr (mul_comm v.1 b ▸ mem_elemAnn_iff.mp hbv)
    have hv2 : v.1 ^ 2 = 0 := (sq v.1).trans (mem_elemAnn_iff.mp (hbv_le hvb))
    exact v.2.1 (IsNilpotent.eq_zero ⟨2, hv2⟩)

private lemma minimalPrimes_eq_pair_of_isPrime_inf_bot {I J : Ideal R}
    (hI : I.IsPrime) (hJ : J.IsPrime) (hIJ : I ⊓ J = ⊥)
    (hnIJ : ¬ (I ≤ J)) (hnJI : ¬ (J ≤ I)) : minimalPrimes R = {I, J} := by
  have hprime_le : ∀ {p : Ideal R}, p.IsPrime → I ≤ p ∨ J ≤ p := fun {p} hp ↦ by
    by_contra! hnot
    obtain ⟨a, haI, hap⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
    obtain ⟨b, hbJ, hbp⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
    have hab : a * b ∈ p := by
      have hab_bot : a * b ∈ I ⊓ J := ⟨I.mul_mem_right b haI, J.mul_mem_left a hbJ⟩
      rw [hIJ, Submodule.mem_bot] at hab_bot
      exact hab_bot ▸ p.zero_mem
    exact (hp.mem_or_mem hab).elim hap hbp
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases hprime_le hp.isPrime with hIp | hJp
    · exact Or.inl (le_antisymm (hp.2 ⟨hI, bot_le⟩ hIp) hIp)
    · exact Or.inr (le_antisymm (hp.2 ⟨hJ, bot_le⟩ hJp) hJp)
  · rintro (rfl | rfl)
    · exact ⟨⟨hI, bot_le⟩, fun q hq hqI ↦
        (hprime_le hq.1).elim id fun hJq ↦ absurd (hJq.trans hqI) hnJI⟩
    · exact ⟨⟨hJ, bot_le⟩, fun q hq hqJ ↦
        (hprime_le hq.1).elim (fun hIq ↦ absurd (hIq.trans hqJ) hnIJ) id⟩

private lemma edist_inclusionAnnGraph_le_four_of_not
    (hnot : ¬ (IsReduced R ∧ ENat.card (minimalPrimes R) = 2))
    (x y : Ring.nonZeroZeroDivisors R) : (inclusionAnnGraph R).edist x y ≤ 4 := by
  by_cases hxy : x = y
  · rw [hxy, SimpleGraph.edist_self]; exact zero_le
  by_cases hadj : (inclusionAnnGraph R).Adj x y
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
  have hcomp : ¬ (elemAnn R x.1 ≤ elemAnn R y.1 ∨ elemAnn R y.1 ≤ elemAnn R x.1) := fun hc ↦
    hadj (inclusionAnnGraph_adj.mpr ⟨hxy, hc⟩)
  push Not at hcomp
  rcases hcomp with ⟨hnxy, hnyx⟩
  by_cases hcov :
      ∃ z ∈ Ring.zeroDivisors R, z ∉ (elemAnn R x.1 : Set R) ∪ (elemAnn R y.1 : Set R)
  · obtain ⟨z, hzZ, hzn⟩ := hcov
    rw [Set.mem_union, not_or] at hzn
    have hz0 : z ≠ 0 := fun h ↦ hzn.1 (h ▸ (elemAnn R x.1).zero_mem)
    have hxz0 : x.1 * z ≠ 0 := fun h ↦ hzn.1 (mem_elemAnn_iff.mpr (mul_comm z x.1 ▸ h))
    have hyz0 : y.1 * z ≠ 0 := fun h ↦ hzn.2 (mem_elemAnn_iff.mpr (mul_comm z y.1 ▸ h))
    let vz : Ring.nonZeroZeroDivisors R := ⟨z, hz0, hzZ⟩
    let vxz : Ring.nonZeroZeroDivisors R :=
      ⟨x.1 * z, hxz0, Ring.mul_mem_zeroDivisors_right z x.2.2⟩
    let vyz : Ring.nonZeroZeroDivisors R :=
      ⟨y.1 * z, hyz0, Ring.mul_mem_zeroDivisors_right z y.2.2⟩
    have d1 : (inclusionAnnGraph R).edist x vxz ≤ 1 :=
      edist_le_one_of_comparable (Or.inl (elemAnn_le_elemAnn_mul_right x.1 z))
    have d2 : (inclusionAnnGraph R).edist vxz vz ≤ 1 :=
      edist_le_one_of_comparable (Or.inr (elemAnn_le_elemAnn_mul_left x.1 z))
    have d3 : (inclusionAnnGraph R).edist vz vyz ≤ 1 :=
      edist_le_one_of_comparable (Or.inl (elemAnn_le_elemAnn_mul_left y.1 z))
    have d4 : (inclusionAnnGraph R).edist vyz y ≤ 1 :=
      edist_le_one_of_comparable (Or.inr (elemAnn_le_elemAnn_mul_right y.1 z))
    have d12 : (inclusionAnnGraph R).edist x vz ≤ 2 :=
      ((inclusionAnnGraph R).edist_triangle.trans (add_le_add d1 d2)).trans (by decide)
    have d34 : (inclusionAnnGraph R).edist vz y ≤ 2 :=
      ((inclusionAnnGraph R).edist_triangle.trans (add_le_add d3 d4)).trans (by decide)
    exact ((inclusionAnnGraph R).edist_triangle.trans (add_le_add d12 d34)).trans (by decide)
  · push Not at hcov
    have hsub : Ring.zeroDivisors R ⊆
        (elemAnn R x.1 : Set R) ∪ (elemAnn R y.1 : Set R) := hcov
    have hle_or : ∀ {w : R}, w ≠ 0 →
        elemAnn R w ≤ elemAnn R x.1 ∨ elemAnn R w ≤ elemAnn R y.1 := fun hw0 ↦
      ideal_le_or_le_of_subset_union ((coe_elemAnn_subset_zeroDivisors hw0).trans hsub)
    by_cases hinf : elemAnn R x.1 ⊓ elemAnn R y.1 ≠ ⊥
    · obtain ⟨w, ⟨hwx, hwy⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
      have hc0 : x.1 + y.1 ≠ 0 := fun h ↦
        hnxy (by rw [eq_neg_of_add_eq_zero_right h, elemAnn_neg])
      have hcw : (x.1 + y.1) * w = 0 := by
        rw [add_mul, mul_comm x.1 w, mem_elemAnn_iff.mp hwx, mul_comm y.1 w,
          mem_elemAnn_iff.mp hwy, add_zero]
      let vc : Ring.nonZeroZeroDivisors R := ⟨x.1 + y.1, hc0, w, hw0, hcw⟩
      have hsub_add : ∀ u v : R, elemAnn R (u + v) ≤ elemAnn R u →
          elemAnn R (u + v) ≤ elemAnn R v := fun u v h r hr ↦ mem_elemAnn_iff.mpr <| by
        have hr1 : r * (u + v) = 0 := mem_elemAnn_iff.mp hr
        have hr2 : r * u = 0 := mem_elemAnn_iff.mp (h hr)
        calc r * v = r * (u + v) - r * u := by ring
          _ = 0 := by rw [hr1, hr2, sub_zero]
      have hcx_cy : elemAnn R vc.1 ≤ elemAnn R x.1 ∧ elemAnn R vc.1 ≤ elemAnn R y.1 := by
        rcases hle_or hc0 with hcx | hcy
        · exact ⟨hcx, hsub_add x.1 y.1 hcx⟩
        · refine ⟨?_, hcy⟩
          change elemAnn R (x.1 + y.1) ≤ elemAnn R x.1
          rw [add_comm]
          exact hsub_add y.1 x.1 (by rwa [add_comm])
      have d1 : (inclusionAnnGraph R).edist x vc ≤ 1 :=
        edist_le_one_of_comparable (Or.inr hcx_cy.1)
      have d2 : (inclusionAnnGraph R).edist vc y ≤ 1 :=
        edist_le_one_of_comparable (Or.inl hcx_cy.2)
      exact ((inclusionAnnGraph R).edist_triangle.trans (add_le_add d1 d2)).trans (by decide)
    · rw [not_not] at hinf
      have hred : IsReduced R := by
        refine isReduced_of_mul_self_eq_zero fun a ha2 ↦ ?_
        by_contra ha0
        have haZ : a ∈ Ring.zeroDivisors R := ⟨a, ha0, ha2⟩
        have hsq_branch : ∀ {u v : Ring.nonZeroZeroDivisors R},
            elemAnn R u.1 ⊓ elemAnn R v.1 = ⊥ → ¬ (elemAnn R v.1 ≤ elemAnn R u.1) →
              (elemAnn R a ≤ elemAnn R u.1 ∨ elemAnn R a ≤ elemAnn R v.1) →
              a ∈ elemAnn R u.1 → False := by
          intro u v huv hnvu ha_le hau
          have hva : elemAnn R v.1 ≤ elemAnn R a := fun r hr ↦ by
            have har : a * r ∈ elemAnn R u.1 ⊓ elemAnn R v.1 :=
              ⟨(elemAnn R u.1).mul_mem_right r hau, (elemAnn R v.1).mul_mem_left a hr⟩
            rw [huv, Submodule.mem_bot] at har
            exact mem_elemAnn_iff.mpr (mul_comm r a ▸ har)
          rcases ha_le with hau_le | hav_le
          · exact hnvu (hva.trans hau_le)
          · have ha_bot : a ∈ elemAnn R u.1 ⊓ elemAnn R v.1 :=
              ⟨hau, hav_le (mem_elemAnn_iff.mpr ha2)⟩
            rw [huv, Submodule.mem_bot] at ha_bot
            exact ha0 ha_bot
        rcases hsub haZ with hax | hay
        · exact hsq_branch hinf hnyx (hle_or ha0) hax
        · exact hsq_branch (inf_comm (elemAnn R x.1) (elemAnn R y.1) ▸ hinf) hnxy
            (hle_or ha0).symm hay
      have hpx : (elemAnn R x.1).IsPrime :=
        isPrime_elemAnn_of_zeroDivisors_subset_union hsub hred
      have hpy : (elemAnn R y.1).IsPrime :=
        isPrime_elemAnn_of_zeroDivisors_subset_union (Set.union_comm _ _ ▸ hsub) hred
      have hmin : minimalPrimes R = {elemAnn R x.1, elemAnn R y.1} :=
        minimalPrimes_eq_pair_of_isPrime_inf_bot hpx hpy hinf hnxy hnyx
      have hcard : ENat.card (minimalPrimes R) = 2 := by
        rw [ENat.card_coe_set_eq, hmin, Set.encard_pair (fun heq ↦ hnxy heq.le)]
      exact absurd ⟨hred, hcard⟩ hnot

/-- The inclusion graph of annihilators $\Gamma'(R)$ of a commutative ring $R$ fails to be
preconnected if and only if $R$ is reduced and has exactly two minimal prime ideals.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 2.1 (lines 156–180). -/
theorem not_preconnected_inclusionAnnGraph_iff :
    ¬ (inclusionAnnGraph R).Preconnected ↔ IsReduced R ∧ ENat.card (minimalPrimes R) = 2 := by
  refine ⟨fun hnot_pre ↦ ?_, fun ⟨hred, hcard⟩ ↦
    not_preconnected_of_isReduced_of_enatCard_minimalPrimes_eq_two hred hcard⟩
  by_contra hnot
  refine hnot_pre fun x y ↦ SimpleGraph.edist_ne_top_iff_reachable.mp ?_
  exact ((edist_inclusionAnnGraph_le_four_of_not hnot x y).trans_lt (by decide)).ne

/-- When $Z(R)^*$ is nonempty, $\Gamma'(R)$ is disconnected if and only if $R$ is reduced with
exactly two minimal prime ideals.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 2.1 (lines 156–180). -/
theorem not_connected_inclusionAnnGraph_iff (hnd : (Ring.nonZeroZeroDivisors R).Nonempty) :
    ¬ (inclusionAnnGraph R).Connected ↔ IsReduced R ∧ ENat.card (minimalPrimes R) = 2 := by
  have : Nonempty (Ring.nonZeroZeroDivisors R) := hnd.to_subtype
  rw [SimpleGraph.connected_iff, and_iff_left ‹_›]
  exact not_preconnected_inclusionAnnGraph_iff

/-- If $\Gamma'(R)$ is connected, then its extended diameter is at most $4$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 2.1 (lines 156–180). -/
theorem ediam_inclusionAnnGraph_le_four (hconn : (inclusionAnnGraph R).Connected) :
    (inclusionAnnGraph R).ediam ≤ 4 :=
  SimpleGraph.ediam_le_of_edist_le <| edist_inclusionAnnGraph_le_four_of_not <|
    not_preconnected_inclusionAnnGraph_iff.not.mp (not_not.mpr hconn.preconnected)

/-- If $\Gamma'(R)$ is connected, then its natural-number diameter is at most $4$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 2.1 (lines 156–180). -/
theorem diam_inclusionAnnGraph_le_four (hconn : (inclusionAnnGraph R).Connected) :
    (inclusionAnnGraph R).diam ≤ 4 := by
  have hle := ediam_inclusionAnnGraph_le_four hconn
  rw [SimpleGraph.diam]
  exact (ENat.toNat_le_toNat hle (by decide)).trans (by decide)

end ConnectednessAndDiam

/-! ### 2. Diameter ≤ 2 and Module Zero Divisors -/

section DiamLeTwoModuleZeroDivisors

variable {R : Type*} [CommRing R]

/-- In any nontrivial commutative ring $R$ (in particular whenever $\mathrm{ediam}(\Gamma'(R))
\le 2$), there exists $x \in Z(R)$ such that $Z(\mathrm{ann}_R(x)) = Z(R)$, witnessed at $x = 0$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 2.2 (lines 186–189). -/
theorem exists_zeroDivisor_moduleZeroDivisors_elemAnn_eq [Nontrivial R] :
    ∃ x ∈ Ring.zeroDivisors R, moduleZeroDivisors R (elemAnn R x) = Ring.zeroDivisors R :=
  ⟨0, Ring.zero_mem_zeroDivisors, by rw [elemAnn_zero, moduleZeroDivisors_top]⟩

/-- In any non-reduced commutative ring $R$, there unconditionally exists a nonzero zero divisor
$x \in Z(R)^*$ with $Z(\mathrm{ann}_R(x)) = Z(R)$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 2.2 (lines 186–195). -/
theorem exists_nonZeroZeroDivisor_moduleZeroDivisors_elemAnn_eq_of_not_isReduced
    (hnr : ¬ IsReduced R) :
    ∃ x ∈ Ring.nonZeroZeroDivisors R,
      moduleZeroDivisors R (elemAnn R x) = Ring.zeroDivisors R := by
  have hex : ∃ a : R, a * a = 0 ∧ a ≠ 0 := by
    by_contra! hsq
    exact hnr (isReduced_of_mul_self_eq_zero hsq)
  obtain ⟨a, ha2, ha0⟩ := hex
  have ha : a ∈ Ring.nonZeroZeroDivisors R := ⟨ha0, a, ha0, ha2⟩
  refine ⟨a, ha, (moduleZeroDivisors_elemAnn_eq_zeroDivisors_iff ha).mpr fun y hy ↦ ?_⟩
  obtain ⟨b, hb0, hyb⟩ := hy.2
  by_cases hba : b * a = 0
  · exact (Submodule.ne_bot_iff _).mpr ⟨b, ⟨mem_elemAnn_iff.mpr hba,
      mem_elemAnn_iff.mpr (mul_comm y b ▸ hyb)⟩, hb0⟩
  · refine (Submodule.ne_bot_iff _).mpr ⟨b * a, ⟨mem_elemAnn_iff.mpr ?_,
      mem_elemAnn_iff.mpr ?_⟩, hba⟩
    · rw [mul_assoc, ha2, mul_zero]
    · rw [mul_right_comm, mul_comm b y, hyb, zero_mul]

/-- If $\Sigma$ satisfies the ascending chain condition (`WellFoundedGT (annihilatorIdealSet R)`),
$Z(R)^*$ is nonempty, and $\mathrm{ediam}(\Gamma'(R)) \le 2$, then there exists $x \in Z(R)^*$
with $Z(\mathrm{ann}_R(x)) = Z(R)$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 2.2 (lines 186–195). -/
theorem exists_nonZeroZeroDivisor_moduleZeroDivisors_elemAnn_eq
    [WellFoundedGT (annihilatorIdealSet R)] (hnd : (Ring.nonZeroZeroDivisors R).Nonempty)
    (hdiam : (inclusionAnnGraph R).ediam ≤ 2) :
    ∃ x ∈ Ring.nonZeroZeroDivisors R,
      moduleZeroDivisors R (elemAnn R x) = Ring.zeroDivisors R := by
  obtain ⟨x₀, hx₀⟩ := hnd
  let m₀ : annihilatorIdealSet R :=
    ⟨elemAnn R x₀, mem_annihilatorIdealSet_iff.mpr ⟨x₀, hx₀, rfl⟩⟩
  obtain ⟨m, -, hm_max⟩ := wellFounded_gt.has_min Set.univ ⟨m₀, Set.mem_univ m₀⟩
  obtain ⟨x, hx, hxm⟩ := mem_annihilatorIdealSet_iff.mp m.2
  refine ⟨x, hx, (moduleZeroDivisors_elemAnn_eq_zeroDivisors_iff hx).mpr fun y hy hbot ↦ ?_⟩
  let vx : Ring.nonZeroZeroDivisors R := ⟨x, hx⟩
  let vy : Ring.nonZeroZeroDivisors R := ⟨y, hy⟩
  have hxZ : elemAnn R x ≠ ⊥ := elemAnn_ne_bot_iff_mem_zeroDivisors.mpr hx.2
  have hyZ : elemAnn R y ≠ ⊥ := elemAnn_ne_bot_iff_mem_zeroDivisors.mpr hy.2
  have hxy_ne : vx ≠ vy := fun heq ↦ by
    have hxy : x = y := congrArg Subtype.val heq
    rw [hxy, inf_idem] at hbot; exact hyZ hbot
  have hnle_xy : ¬ (elemAnn R x ≤ elemAnn R y) := fun h ↦ hxZ (inf_of_le_left h ▸ hbot)
  have hnle_yx : ¬ (elemAnn R y ≤ elemAnn R x) := fun h ↦ hyZ (inf_of_le_right h ▸ hbot)
  have hnadj : ¬ (inclusionAnnGraph R).Adj vx vy := fun hadj ↦
    (inclusionAnnGraph_adj.mp hadj).2.elim hnle_xy hnle_yx
  have hed_eq : (inclusionAnnGraph R).edist vx vy = 2 := by
    refine le_antisymm (SimpleGraph.edist_le_ediam.trans hdiam) ?_
    by_contra! hlt
    have hle1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_succ hlt)
    exact hle1.elim hnadj hxy_ne
  obtain ⟨vc, hvc⟩ := (SimpleGraph.edist_eq_two_iff.mp hed_eq).2.2
  rw [SimpleGraph.mem_commonNeighbors, inclusionAnnGraph_adj, inclusionAnnGraph_adj] at hvc
  have hcZ : elemAnn R vc.1 ≠ ⊥ := elemAnn_ne_bot_iff_mem_zeroDivisors.mpr vc.2.2
  rcases hvc.1.2 with hxc | hcx <;> rcases hvc.2.2 with hyc | hcy
  · have hlt : elemAnn R x < elemAnn R vc.1 :=
      lt_of_le_of_ne hxc fun heq ↦ hnle_yx (heq ▸ hyc)
    let mc : annihilatorIdealSet R :=
      ⟨elemAnn R vc.1, mem_annihilatorIdealSet_iff.mpr ⟨vc.1, vc.2, rfl⟩⟩
    exact hm_max mc (Set.mem_univ mc) (show m.1 < elemAnn R vc.1 from hxm ▸ hlt)
  · exact hnle_xy (hxc.trans hcy)
  · exact hnle_yx (hyc.trans hcx)
  · exact hcZ (eq_bot_iff.mpr (hbot ▸ le_inf hcx hcy))

/-- Over a Noetherian commutative ring $R$, if $Z(R)^*$ is nonempty and
$\mathrm{ediam}(\Gamma'(R)) \le 2$, then there exists $x \in Z(R)^*$ with
$Z(\mathrm{ann}_R(x)) = Z(R)$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 2.2 (lines 186–195). -/
theorem exists_nonZeroZeroDivisor_moduleZeroDivisors_elemAnn_eq_of_isNoetherianRing
    [IsNoetherianRing R] (hnd : (Ring.nonZeroZeroDivisors R).Nonempty)
    (hdiam : (inclusionAnnGraph R).ediam ≤ 2) :
    ∃ x ∈ Ring.nonZeroZeroDivisors R,
      moduleZeroDivisors R (elemAnn R x) = Ring.zeroDivisors R := by
  let f : annihilatorIdealSet R ↪o Ideal R := OrderEmbedding.subtype _
  have : WellFoundedGT (annihilatorIdealSet R) := OrderEmbedding.wellFoundedLT f.dual
  exact exists_nonZeroZeroDivisor_moduleZeroDivisors_elemAnn_eq hnd hdiam

end DiamLeTwoModuleZeroDivisors

/-! ### 3. Counterexample on ZMod 4 × ZMod 4 -/

section ZMod4ProdExample

private lemma zmod4_eq_cases : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
private lemma zmod4_eq_zero_or_two : ∀ a : ZMod 4, 2 * a = 0 → a = 0 ∨ a = 2 := by decide

private lemma zmod4_two_mul_eq_zero_or_ann_eq_bot (a : ZMod 4) :
    2 * a = 0 ∨ elemAnn (ZMod 4) a = ⊥ := by
  rcases zmod4_eq_cases a with rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inr elemAnn_one
  · exact Or.inl (by decide)
  · refine Or.inr (Ideal.ext fun r ↦ ?_)
    rw [mem_elemAnn_iff, Submodule.mem_bot]
    refine ⟨fun hr ↦ ?_, fun hr ↦ by rw [hr, zero_mul]⟩
    calc r = r * (3 * 3) := by rw [show (3 : ZMod 4) * 3 = 1 by decide, mul_one]
      _ = (r * 3) * 3 := by ring
      _ = 0 := by rw [hr, zero_mul]

private lemma zmod4_elemAnn_two_le_of_two_mul_eq_zero {a : ZMod 4} (ha : 2 * a = 0) :
    elemAnn (ZMod 4) 2 ≤ elemAnn (ZMod 4) a := by
  rcases zmod4_eq_zero_or_two a ha with rfl | rfl
  · rw [elemAnn_zero]; exact le_top
  · exact le_rfl

private lemma zmod4_prod_zeroDivisor_iff (a b : ZMod 4) :
    (a, b) ∈ Ring.zeroDivisors (ZMod 4 × ZMod 4) ↔ 2 * a = 0 ∨ 2 * b = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, v⟩, huv0, huv⟩
    have hmul : a * u = 0 ∧ b * v = 0 := Prod.ext_iff.mp huv
    rcases ne_or_eq u 0 with hu0 | rfl
    · exact Or.inl ((zmod4_two_mul_eq_zero_or_ann_eq_bot a).resolve_right fun hann ↦
        hu0 ((Submodule.mem_bot (R := ZMod 4)).mp
          (hann ▸ mem_elemAnn_iff.mpr (mul_comm u a ▸ hmul.1))))
    · have hv0 : v ≠ 0 := fun hv ↦ huv0 (Prod.ext rfl hv)
      exact Or.inr ((zmod4_two_mul_eq_zero_or_ann_eq_bot b).resolve_right fun hann ↦
        hv0 ((Submodule.mem_bot (R := ZMod 4)).mp
          (hann ▸ mem_elemAnn_iff.mpr (mul_comm v b ▸ hmul.2))))
  · rintro (ha | hb)
    · exact ⟨(2, 0), by decide, Prod.ext (show a * 2 = 0 from mul_comm a 2 ▸ ha) (mul_zero b)⟩
    · exact ⟨(0, 2), by decide, Prod.ext (mul_zero a) (show b * 2 = 0 from mul_comm b 2 ▸ hb)⟩

private lemma zmod4_prod_edist_le_one {u v : Ring.nonZeroZeroDivisors (ZMod 4 × ZMod 4)}
    (h1 : elemAnn (ZMod 4) u.1.1 ≤ elemAnn (ZMod 4) v.1.1)
    (h2 : elemAnn (ZMod 4) u.1.2 ≤ elemAnn (ZMod 4) v.1.2) :
    (inclusionAnnGraph (ZMod 4 × ZMod 4)).edist u v ≤ 1 := by
  refine edist_le_one_of_comparable (Or.inl ?_)
  rw [show u.1 = (u.1.1, u.1.2) from rfl, show v.1 = (v.1.1, v.1.2) from rfl,
    elemAnn_prod_mk, elemAnn_prod_mk]
  exact fun ⟨_, _⟩ ⟨hr, hs⟩ ↦ ⟨h1 hr, h2 hs⟩

private lemma zmod4_elemAnn_one_le (a : ZMod 4) : elemAnn (ZMod 4) 1 ≤ elemAnn (ZMod 4) a :=
  elemAnn_one (R := ZMod 4) ▸ bot_le

private lemma zmod4_le_elemAnn_zero (a : ZMod 4) : elemAnn (ZMod 4) a ≤ elemAnn (ZMod 4) 0 :=
  elemAnn_zero (R := ZMod 4) ▸ le_top

private lemma zmod4_prod_edist_le_two_via_fst
    {u v : Ring.nonZeroZeroDivisors (ZMod 4 × ZMod 4)}
    (hu : 2 * u.1.1 = 0) (hv : 2 * v.1.1 = 0) :
    (inclusionAnnGraph (ZMod 4 × ZMod 4)).edist u v ≤ 2 := by
  let v21 : Ring.nonZeroZeroDivisors (ZMod 4 × ZMod 4) :=
    ⟨(2, 1), ⟨by decide, (2, 0), by decide, by decide⟩⟩
  have du := zmod4_prod_edist_le_one (u := v21) (v := u)
    (zmod4_elemAnn_two_le_of_two_mul_eq_zero hu) (zmod4_elemAnn_one_le _)
  have dv := zmod4_prod_edist_le_one (u := v21) (v := v)
    (zmod4_elemAnn_two_le_of_two_mul_eq_zero hv) (zmod4_elemAnn_one_le _)
  rw [SimpleGraph.edist_comm] at du
  exact ((inclusionAnnGraph _).edist_triangle.trans (add_le_add du dv)).trans (by decide)

private lemma zmod4_prod_edist_le_two_via_snd
    {u v : Ring.nonZeroZeroDivisors (ZMod 4 × ZMod 4)}
    (hu : 2 * u.1.2 = 0) (hv : 2 * v.1.2 = 0) :
    (inclusionAnnGraph (ZMod 4 × ZMod 4)).edist u v ≤ 2 := by
  let v12 : Ring.nonZeroZeroDivisors (ZMod 4 × ZMod 4) :=
    ⟨(1, 2), ⟨by decide, (0, 2), by decide, by decide⟩⟩
  have du := zmod4_prod_edist_le_one (u := v12) (v := u)
    (zmod4_elemAnn_one_le _) (zmod4_elemAnn_two_le_of_two_mul_eq_zero hu)
  have dv := zmod4_prod_edist_le_one (u := v12) (v := v)
    (zmod4_elemAnn_one_le _) (zmod4_elemAnn_two_le_of_two_mul_eq_zero hv)
  rw [SimpleGraph.edist_comm] at du
  exact ((inclusionAnnGraph _).edist_triangle.trans (add_le_add du dv)).trans (by decide)

private lemma edist_zmod4_prod_le_three_aux
    {u v : Ring.nonZeroZeroDivisors (ZMod 4 × ZMod 4)}
    (ha : 2 * u.1.1 = 0) (hb : 2 * u.1.2 ≠ 0) (hc : 2 * v.1.1 ≠ 0) (hd : 2 * v.1.2 = 0) :
    (inclusionAnnGraph (ZMod 4 × ZMod 4)).edist u v ≤ 3 := by
  let R := ZMod 4 × ZMod 4
  have hann_b : elemAnn (ZMod 4) u.1.2 = ⊥ :=
    (zmod4_two_mul_eq_zero_or_ann_eq_bot u.1.2).resolve_left hb
  have hann_c : elemAnn (ZMod 4) v.1.1 = ⊥ :=
    (zmod4_two_mul_eq_zero_or_ann_eq_bot v.1.1).resolve_left hc
  let v21 : Ring.nonZeroZeroDivisors R := ⟨(2, 1), ⟨by decide, (2, 0), by decide, by decide⟩⟩
  let v20 : Ring.nonZeroZeroDivisors R := ⟨(2, 0), ⟨by decide, (2, 0), by decide, by decide⟩⟩
  let v22 : Ring.nonZeroZeroDivisors R := ⟨(2, 2), ⟨by decide, (2, 2), by decide, by decide⟩⟩
  let v02 : Ring.nonZeroZeroDivisors R := ⟨(0, 2), ⟨by decide, (0, 2), by decide, by decide⟩⟩
  rcases zmod4_eq_zero_or_two u.1.1 ha with ha0 | ha2 <;>
    rcases zmod4_eq_zero_or_two v.1.2 hd with hd0 | hd2
  · have d1 := zmod4_prod_edist_le_one (u := v21) (v := u)
      (ha0.symm ▸ zmod4_le_elemAnn_zero 2) (zmod4_elemAnn_one_le _)
    have d2 := zmod4_prod_edist_le_one (u := v21) (v := v20) le_rfl (zmod4_le_elemAnn_zero 1)
    have d3 := zmod4_prod_edist_le_one (u := v) (v := v20) (hann_c ▸ bot_le) (hd0 ▸ le_rfl)
    rw [SimpleGraph.edist_comm] at d1 d3
    have d12 : (inclusionAnnGraph R).edist u v20 ≤ 2 :=
      ((inclusionAnnGraph R).edist_triangle.trans (add_le_add d1 d2)).trans (by decide)
    exact ((inclusionAnnGraph R).edist_triangle.trans (add_le_add d12 d3)).trans (by decide)
  · have d1 := zmod4_prod_edist_le_one (u := u) (v := v02) (ha0 ▸ le_rfl) (hann_b ▸ bot_le)
    have d2 := zmod4_prod_edist_le_one (u := v) (v := v02) (hann_c ▸ bot_le) (hd2 ▸ le_rfl)
    rw [SimpleGraph.edist_comm] at d2
    exact ((inclusionAnnGraph R).edist_triangle.trans (add_le_add d1 d2)).trans (by decide)
  · have d1 := zmod4_prod_edist_le_one (u := u) (v := v20)
      (ha2 ▸ le_rfl) (zmod4_le_elemAnn_zero _)
    have d2 := zmod4_prod_edist_le_one (u := v) (v := v20) (hann_c ▸ bot_le) (hd0 ▸ le_rfl)
    rw [SimpleGraph.edist_comm] at d2
    exact ((inclusionAnnGraph R).edist_triangle.trans (add_le_add d1 d2)).trans (by decide)
  · have d1 := zmod4_prod_edist_le_one (u := u) (v := v22) (ha2 ▸ le_rfl) (hann_b ▸ bot_le)
    have d2 := zmod4_prod_edist_le_one (u := v) (v := v22) (hann_c ▸ bot_le) (hd2 ▸ le_rfl)
    rw [SimpleGraph.edist_comm] at d2
    exact ((inclusionAnnGraph R).edist_triangle.trans (add_le_add d1 d2)).trans (by decide)

/-- In $\mathbb{Z}_4 \times \mathbb{Z}_4$, the element $(2, 2)$ is a nonzero zero divisor.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), lines 198–201. -/
theorem two_two_mem_nonZeroZeroDivisors_zmod4_prod :
    ((2 : ZMod 4), (2 : ZMod 4)) ∈ Ring.nonZeroZeroDivisors (ZMod 4 × ZMod 4) :=
  ⟨by decide, (2, 2), by decide, by decide⟩

/-- For $R = \mathbb{Z}_4 \times \mathbb{Z}_4$ and $x = (2, 2)$, we have
$Z(\mathrm{ann}_R(x)) = Z(R)$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), lines 198–201. -/
theorem moduleZeroDivisors_elemAnn_two_two_zmod4_prod :
    moduleZeroDivisors (ZMod 4 × ZMod 4) (elemAnn (ZMod 4 × ZMod 4) (2, 2)) =
      Ring.zeroDivisors (ZMod 4 × ZMod 4) := by
  have hmem := two_two_mem_nonZeroZeroDivisors_zmod4_prod
  rw [moduleZeroDivisors_elemAnn_eq_zeroDivisors_iff hmem]
  rintro ⟨a, b⟩ hy
  rcases (zmod4_prod_zeroDivisor_iff a b).mp hy.2 with ha | hb
  · exact (Submodule.ne_bot_iff _).mpr ⟨(2, 0), ⟨mem_elemAnn_iff.mpr (by decide),
      mem_elemAnn_iff.mpr (Prod.ext ha (zero_mul b))⟩, by decide⟩
  · exact (Submodule.ne_bot_iff _).mpr ⟨(0, 2), ⟨mem_elemAnn_iff.mpr (by decide),
      mem_elemAnn_iff.mpr (Prod.ext (zero_mul a) hb)⟩, by decide⟩

/-- The extended diameter of $\Gamma'(\mathbb{Z}_4 \times \mathbb{Z}_4)$ equals $3$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), lines 198–201 (correcting the source value $4$). -/
theorem ediam_inclusionAnnGraph_zmod4_prod :
    (inclusionAnnGraph (ZMod 4 × ZMod 4)).ediam = 3 := by
  let R := ZMod 4 × ZMod 4
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · by_cases hua : 2 * u.1.1 = 0
    · by_cases hvc : 2 * v.1.1 = 0
      · exact (zmod4_prod_edist_le_two_via_fst hua hvc).trans (by decide)
      · have hvd := ((zmod4_prod_zeroDivisor_iff _ _).mp v.2.2).resolve_left hvc
        by_cases hub : 2 * u.1.2 = 0
        · exact (zmod4_prod_edist_le_two_via_snd hub hvd).trans (by decide)
        · exact edist_zmod4_prod_le_three_aux hua hub hvc hvd
    · have hub := ((zmod4_prod_zeroDivisor_iff _ _).mp u.2.2).resolve_left hua
      by_cases hvd : 2 * v.1.2 = 0
      · exact (zmod4_prod_edist_le_two_via_snd hub hvd).trans (by decide)
      · have hvc := ((zmod4_prod_zeroDivisor_iff _ _).mp v.2.2).resolve_right hvd
        rw [SimpleGraph.edist_comm]
        exact edist_zmod4_prod_le_three_aux hvc hvd hua hub
  · let v01 : Ring.nonZeroZeroDivisors R :=
      ⟨(0, 1), ⟨by decide, (1, 0), by decide, by decide⟩⟩
    let v10 : Ring.nonZeroZeroDivisors R :=
      ⟨(1, 0), ⟨by decide, (0, 1), by decide, by decide⟩⟩
    have hlt : 2 < (inclusionAnnGraph R).edist v01 v10 := by
      rw [SimpleGraph.two_lt_edist_iff]
      refine ⟨by decide, fun hadj ↦ ?_, Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
      · rcases (inclusionAnnGraph_adj.mp hadj).2 with h01 | h10
        · have h := mem_elemAnn_iff.mp
            (h01 (mem_elemAnn_iff.mpr (by decide : ((1, 0) : R) * (0, 1) = 0)))
          revert h; decide
        · have h := mem_elemAnn_iff.mp
            (h10 (mem_elemAnn_iff.mpr (by decide : ((0, 1) : R) * (1, 0) = 0)))
          revert h; decide
      · rw [SimpleGraph.mem_commonNeighbors, inclusionAnnGraph_adj, inclusionAnnGraph_adj] at hw
        have h01 : w.1.1 = 0 ∨ 2 * w.1.2 ≠ 0 := hw.1.2.elim
          (fun hle ↦ Or.inl <| by
            have h := congrArg Prod.fst (mem_elemAnn_iff.mp
              (hle (mem_elemAnn_iff.mpr (by decide : ((1, 0) : R) * (0, 1) = 0))))
            simpa only [Prod.fst_mul, Prod.fst_zero, one_mul] using h)
          (fun hge ↦ Or.inr fun hb0 ↦ by
            have h := mem_elemAnn_iff.mp (hge (mem_elemAnn_iff.mpr
              (Prod.ext (zero_mul w.1.1) hb0 : ((0, 2) : R) * w.1 = 0)))
            revert h; decide)
        have h10 : w.1.2 = 0 ∨ 2 * w.1.1 ≠ 0 := hw.2.2.elim
          (fun hle ↦ Or.inl <| by
            have h := congrArg Prod.snd (mem_elemAnn_iff.mp
              (hle (mem_elemAnn_iff.mpr (by decide : ((0, 1) : R) * (1, 0) = 0))))
            simpa only [Prod.snd_mul, Prod.snd_zero, one_mul] using h)
          (fun hge ↦ Or.inr fun ha0 ↦ by
            have h := mem_elemAnn_iff.mp (hge (mem_elemAnn_iff.mpr
              (Prod.ext ha0 (zero_mul w.1.2) : ((2, 0) : R) * w.1 = 0)))
            revert h; decide)
        rcases h01 with ha0 | hb2 <;> rcases h10 with hb0 | ha2
        · exact w.2.1 (Prod.ext ha0 hb0)
        · exact ha2 (by rw [ha0, mul_zero])
        · exact hb2 (by rw [hb0, mul_zero])
        · exact ((zmod4_prod_zeroDivisor_iff w.1.1 w.1.2).mp w.2.2).elim ha2 hb2
    exact (Order.add_one_le_of_lt hlt).trans SimpleGraph.edist_le_ediam

/-- The natural-number diameter of $\Gamma'(\mathbb{Z}_4 \times \mathbb{Z}_4)$ equals $3$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), lines 198–201 (correcting the source value $4$). -/
theorem diam_inclusionAnnGraph_zmod4_prod :
    (inclusionAnnGraph (ZMod 4 × ZMod 4)).diam = 3 := by
  rw [SimpleGraph.diam, ediam_inclusionAnnGraph_zmod4_prod]
  rfl

/-- Explicit refutation of the source value $4$ for
$\mathrm{diam}(\Gamma'(\mathbb{Z}_4 \times \mathbb{Z}_4))$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), lines 198–201. -/
theorem diam_inclusionAnnGraph_zmod4_prod_ne_four :
    (inclusionAnnGraph (ZMod 4 × ZMod 4)).diam ≠ 4 := by
  rw [diam_inclusionAnnGraph_zmod4_prod]
  decide

/-- Counterexample on $R = \mathbb{Z}_4 \times \mathbb{Z}_4$: although
$Z(\mathrm{ann}_R((2, 2))) = Z(R)$, we have $\neg(\mathrm{ediam}(\Gamma'(R)) \le 2)$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), lines 198–201. -/
theorem not_ediam_inclusionAnnGraph_zmod4_prod_le_two :
    ¬ (inclusionAnnGraph (ZMod 4 × ZMod 4)).ediam ≤ 2 := by
  rw [ediam_inclusionAnnGraph_zmod4_prod]
  decide

end ZMod4ProdExample

/-! ### 4. Characterization of diam(Γ'(R)) ≤ 2 -/

section DiamLeTwoCharacterization

variable {R : Type*} [CommRing R]

/-- Characterization of $\mathrm{ediam}(\Gamma'(R)) \le 2$: for every two distinct vertices
$x, y \in Z(R)^*$, either $\mathrm{ann}_R(z) \subseteq \mathrm{ann}_R(x) \cap \mathrm{ann}_R(y)$
for some $z \in Z(R)$, or $\mathrm{ann}_R(\mathrm{ann}_R(x) + \mathrm{ann}_R(y)) \neq 0$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 2.3 (lines 202–214). -/
theorem ediam_inclusionAnnGraph_le_two_iff :
    (inclusionAnnGraph R).ediam ≤ 2 ↔
      ∀ ⦃x y : Ring.nonZeroZeroDivisors R⦄, x ≠ y →
        (∃ z ∈ Ring.zeroDivisors R, elemAnn R z ≤ elemAnn R x.1 ⊓ elemAnn R y.1) ∨
          setAnn R ((elemAnn R x.1 ⊔ elemAnn R y.1 : Ideal R) : Set R) ≠ ⊥ := by
  rw [SimpleGraph.ediam_le_iff]
  constructor
  · intro hdiam x y hxy
    by_cases hadj : (inclusionAnnGraph R).Adj x y
    · exact (inclusionAnnGraph_adj.mp hadj).2.elim
        (fun hle ↦ Or.inl ⟨x.1, x.2.2, le_inf le_rfl hle⟩)
        (fun hle ↦ Or.inl ⟨y.1, y.2.2, le_inf hle le_rfl⟩)
    · have hed2 : (inclusionAnnGraph R).edist x y = 2 := by
        refine le_antisymm (hdiam x y) ?_
        by_contra! hlt
        have hle1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_succ hlt)
        exact hle1.elim hadj hxy
      obtain ⟨c, hc⟩ := (SimpleGraph.edist_eq_two_iff.mp hed2).2.2
      rw [SimpleGraph.mem_commonNeighbors, inclusionAnnGraph_adj, inclusionAnnGraph_adj] at hc
      rcases hc.1.2 with hxc | hcx <;> rcases hc.2.2 with hyc | hcy
      · exact Or.inr <| (Submodule.ne_bot_iff _).mpr
          ⟨c.1, mem_setAnn_sup_elemAnn_iff.mpr ⟨hxc, hyc⟩, c.2.1⟩
      · exact absurd (inclusionAnnGraph_adj.mpr ⟨hxy, Or.inl (hxc.trans hcy)⟩) hadj
      · exact absurd (inclusionAnnGraph_adj.mpr ⟨hxy, Or.inr (hyc.trans hcx)⟩) hadj
      · exact Or.inl ⟨c.1, c.2.2, le_inf hcx hcy⟩
  · intro hcond x y
    by_cases hxy : x = y
    · rw [hxy, SimpleGraph.edist_self]; exact zero_le
    by_cases hadj : (inclusionAnnGraph R).Adj x y
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
    rcases hcond hxy with ⟨z, hzZ, hzle⟩ | hsup
    · have hz0 : z ≠ 0 := by
        rintro rfl
        rw [elemAnn_zero] at hzle
        exact x.2.1 (elemAnn_eq_top_iff.mp (top_le_iff.mp (hzle.trans inf_le_left)))
      let vz : Ring.nonZeroZeroDivisors R := ⟨z, hz0, hzZ⟩
      have d1 : (inclusionAnnGraph R).edist x vz ≤ 1 :=
        edist_le_one_of_comparable (Or.inr (hzle.trans inf_le_left))
      have d2 : (inclusionAnnGraph R).edist vz y ≤ 1 :=
        edist_le_one_of_comparable (Or.inl (hzle.trans inf_le_right))
      exact ((inclusionAnnGraph R).edist_triangle.trans (add_le_add d1 d2)).trans (by decide)
    · obtain ⟨c, hc_mem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsup
      obtain ⟨hxc, hyc⟩ := mem_setAnn_sup_elemAnn_iff.mp hc_mem
      obtain ⟨w, hwx, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (elemAnn_ne_bot_iff_mem_zeroDivisors.mpr x.2.2)
      let vc : Ring.nonZeroZeroDivisors R :=
        ⟨c, hc0, w, hw0, mul_comm w c ▸ mem_elemAnn_iff.mp (hxc hwx)⟩
      have d1 := edist_le_one_of_comparable (u := x) (v := vc) (Or.inl hxc)
      have d2 := edist_le_one_of_comparable (u := vc) (v := y) (Or.inr hyc)
      exact ((inclusionAnnGraph R).edist_triangle.trans (add_le_add d1 d2)).trans (by decide)

/-- When $\Gamma'(R)$ is connected, $\mathrm{diam}(\Gamma'(R)) \le 2$ holds if and only if for
every two distinct vertices $x, y \in Z(R)^*$, either
$\mathrm{ann}_R(z) \subseteq \mathrm{ann}_R(x) \cap \mathrm{ann}_R(y)$ for some $z \in Z(R)$ or
$\mathrm{ann}_R(\mathrm{ann}_R(x) + \mathrm{ann}_R(y)) \neq 0$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 2.3 (lines 202–214). -/
theorem diam_inclusionAnnGraph_le_two_iff (hconn : (inclusionAnnGraph R).Connected) :
    (inclusionAnnGraph R).diam ≤ 2 ↔
      ∀ ⦃x y : Ring.nonZeroZeroDivisors R⦄, x ≠ y →
        (∃ z ∈ Ring.zeroDivisors R, elemAnn R z ≤ elemAnn R x.1 ⊓ elemAnn R y.1) ∨
          setAnn R ((elemAnn R x.1 ⊔ elemAnn R y.1 : Ideal R) : Set R) ≠ ⊥ := by
  have hne_top : (inclusionAnnGraph R).ediam ≠ ⊤ :=
    ((ediam_inclusionAnnGraph_le_four hconn).trans_lt (by decide)).ne
  have hcoe : ((inclusionAnnGraph R).diam : ℕ∞) = (inclusionAnnGraph R).ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top
  rw [← Nat.cast_le (α := ℕ∞), hcoe]
  exact ediam_inclusionAnnGraph_le_two_iff

end DiamLeTwoCharacterization

end Papers.arxiv_2606_15498
