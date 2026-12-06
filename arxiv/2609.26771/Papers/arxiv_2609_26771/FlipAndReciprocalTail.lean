module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, "The Odlyzko-Poonen
   Conjecture on Irreducibility of Random Polynomials", arXiv:2609.26771,
   https://arxiv.org/abs/2609.26771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_26771.Defs

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Twin Factorization Flip and Reciprocal Divisor Tail Bound

This module formalizes the twin factorization flip lemma and the binary reciprocal-gcd tail bound
for monic zero-one polynomials in Constantin Kogler's *"The Odlyzko--Poonen conjecture on
irreducibility of random polynomials"* (`arXiv:2609.26771v2`).

## Main declarations

* `Papers.arxiv_2609_26771.lem_flip`: for $P = A B \in \mathcal{P}_n$ with
  $A, B \in \mathbb{Z}[X]$ monic non-constant, establishes $A(0) = B(0) = 1$, membership
  $A B^* \in \mathcal{P}_n$, the twin identity $(A B^*)(A B^*)^* = P P^*$, and exact
  characterizations of $A B^* = P$ and $A B^* = P^*$.
* `Papers.arxiv_2609_26771.lem_reciprocal_degree_gcd`: probability tail bound
  $\mathbb{P}(\deg \gcd(\bar{P}_n, \bar{P}_n^*) \ge L) \le 8 \cdot 2^{-L/2}$ in $\mathbb{F}_2[X]$.
* `Papers.arxiv_2609_26771.lem_reciprocal_degree`: probability tail bound that $P_n$ admits a
  monic self-reciprocal divisor in $\mathbb{Z}[X]$ of degree at least $L$.

## Source correspondence

* `sections/reciprocal-factors-and-sharp-rate.tex:5-9` (Lemma 3.1):
  `Papers.arxiv_2609_26771.lem_flip`.
* `sections/reciprocal-factors-and-sharp-rate.tex:238-249`
  (Lemma 3.5 / Equation (3.3)):
  `Papers.arxiv_2609_26771.lem_reciprocal_degree_gcd`,
  `Papers.arxiv_2609_26771.lem_reciprocal_degree`.
-/

public section

namespace Papers.arxiv_2609_26771

open Polynomial ProbabilityTheory MeasureTheory
open scoped BigOperators

section TwinFlip

private lemma coeff_zero_ne_neg_one_of_monic_dvd_polySet {n : ℕ} (hn : 1 ≤ n)
    {P F : ℤ[X]} (hP : P ∈ polySet n) (hFmon : F.Monic) (hFdeg : 0 < F.natDegree)
    (hdvd : F ∣ P) : F.coeff 0 ≠ -1 := by
  intro hc0
  let FR : ℝ[X] := F.map (Int.castRingHom ℝ)
  have hFRmon : FR.Monic := hFmon.map (Int.castRingHom ℝ)
  have hFRdeg : 0 < FR.degree := by
    rw [← natDegree_pos_iff_degree_pos, hFmon.natDegree_map]
    exact hFdeg
  have htend : Filter.Tendsto (fun t : ℝ ↦ FR.eval t) Filter.atTop Filter.atTop :=
    FR.tendsto_atTop_of_leadingCoeff_nonneg hFRdeg
      (by rw [hFRmon.leadingCoeff]; exact zero_le_one)
  have hev0 : FR.eval 0 = -1 := by
    rw [← coeff_zero_eq_eval_zero]
    simp [FR, hc0]
  have h0mem : (0 : ℝ) ∈ Set.Ici (FR.eval 0) := by
    rw [hev0]
    norm_num
  obtain ⟨t, ht, hroot⟩ := intermediate_value_Ici FR.continuousOn htend h0mem
  obtain ⟨G, hG⟩ := hdvd
  have hPeval : (P.map (Int.castRingHom ℝ)).eval t = 0 := by
    rw [hG, Polynomial.map_mul, eval_mul]
    simp [FR, hroot]
  exact (eval_pos_of_mem_polySet hn hP ht).ne' hPeval

private lemma reverse_props_of_monic_coeff_zero_one {F : ℤ[X]} (hFmon : F.Monic)
    (hFc0 : F.coeff 0 = 1) :
    F.reverse.natDegree = F.natDegree ∧ F.reverse.Monic ∧ F.reverse.coeff 0 = 1 ∧
      F.reverse.reverse = F := by
  have htrail : F.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hFc0]))
  have hrdeg : F.reverse.natDegree = F.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  refine ⟨hrdeg, ?_, ?_, ?_⟩
  · rw [Monic, reverse_leadingCoeff, trailingCoeff, htrail, hFc0]
  · rw [coeff_zero_reverse, hFmon.leadingCoeff]
  · rw [reverse, hrdeg, reverse, reflect_reflect]

private lemma coeff_mul_reverse_eq_sum_sq {F : ℤ[X]} {n : ℕ} (hdeg : F.natDegree = n) :
    (F * F.reverse).coeff n = ∑ i ∈ Finset.range (n + 1), F.coeff i ^ 2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ F.coeff i * F.reverse.coeff j) n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_reverse, hdeg, revAt_le (Nat.sub_le n i), Nat.sub_sub_self hin, sq]

private lemma eval_one_reverse_int (F : ℤ[X]) : F.reverse.eval 1 = F.eval 1 := by
  simp

/-- Twin factorization flip lemma: for $P \in \mathcal{P}_n$ ($n \ge 1$) factoring as
$P = A B$ with $A, B \in \mathbb{Z}[X]$ monic non-constant, both constant coefficients equal $1$,
the flipped polynomial $Q = A B^*$ lies in $\mathcal{P}_n$, $Q Q^* = P P^*$, and $Q = P$
(resp. $Q = P^*$) holds if and only if $B$ (resp. $A$) is self-reciprocal. -/
theorem lem_flip {n : ℕ} (hn : 1 ≤ n) {P A B : ℤ[X]} (hP : P ∈ polySet n)
    (hAB : P = A * B) (hAmon : A.Monic) (hBmon : B.Monic)
    (hAdeg : 0 < A.natDegree) (hBdeg : 0 < B.natDegree) :
    A.coeff 0 = 1 ∧ B.coeff 0 = 1 ∧
      A * B.reverse ∈ polySet n ∧
      (A * B.reverse) * (A * B.reverse).reverse = P * P.reverse ∧
      (A * B.reverse = P ↔ B.IsSelfReciprocal) ∧
      (A * B.reverse = P.reverse ↔ A.IsSelfReciprocal) ∧
      (A * B.reverse = P ∨ A * B.reverse = P.reverse ↔
        B.IsSelfReciprocal ∨ A.IsSelfReciprocal) := by
  have hP0 : P.coeff 0 = 1 := coeff_zero_of_mem_polySet hn hP
  have hmul0 : A.coeff 0 * B.coeff 0 = 1 := by
    rw [← mul_coeff_zero, ← hAB, hP0]
  have hAc_cases : A.coeff 0 = 1 ∨ A.coeff 0 = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul0 with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hBc_cases : B.coeff 0 = 1 ∨ B.coeff 0 = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul0 with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hAc0 : A.coeff 0 = 1 :=
    hAc_cases.resolve_right
      (coeff_zero_ne_neg_one_of_monic_dvd_polySet hn hP hAmon hAdeg ⟨B, hAB⟩)
  have hBc0 : B.coeff 0 = 1 :=
    hBc_cases.resolve_right
      (coeff_zero_ne_neg_one_of_monic_dvd_polySet hn hP hBmon hBdeg ⟨A, mul_comm A B ▸ hAB⟩)
  obtain ⟨hArev_deg, hArev_mon, _, hArev_rev⟩ :=
    reverse_props_of_monic_coeff_zero_one hAmon hAc0
  obtain ⟨hBrev_deg, hBrev_mon, hBrev_c0, hBrev_rev⟩ :=
    reverse_props_of_monic_coeff_zero_one hBmon hBc0
  let Q : ℤ[X] := A * B.reverse
  have hQmon : Q.Monic := hAmon.mul hBrev_mon
  have hPdeg : P.natDegree = n := natDegree_of_mem_polySet hn hP
  have hQdeg : Q.natDegree = n := by
    rw [← hPdeg, hAB, hAmon.natDegree_mul' hBmon.ne_zero]
    dsimp [Q]
    rw [hAmon.natDegree_mul' hBrev_mon.ne_zero, hBrev_deg]
  have hQc0 : Q.coeff 0 = 1 := by
    dsimp [Q]
    rw [mul_coeff_zero, hAc0, hBrev_c0, mul_one]
  have hQrev : Q.reverse = A.reverse * B := by
    dsimp [Q]
    rw [reverse_mul_of_domain, hBrev_rev]
  have hPrev : P.reverse = A.reverse * B.reverse := by
    rw [hAB, reverse_mul_of_domain]
  have hQQ : Q * Q.reverse = P * P.reverse := by
    rw [hQrev, hPrev, hAB]
    ring
  have hQeval1 : Q.eval 1 = P.eval 1 := by
    dsimp [Q]
    rw [eval_mul, eval_one_reverse_int, ← eval_mul, ← hAB]
  have hsum_eq :
      ∑ i ∈ Finset.range (n + 1), Q.coeff i = ∑ i ∈ Finset.range (n + 1), P.coeff i := by
    have hQe : Q.eval 1 = ∑ i ∈ Finset.range (n + 1), Q.coeff i := by
      rw [← hQdeg, eval_eq_sum_range]
      simp
    have hPe : P.eval 1 = ∑ i ∈ Finset.range (n + 1), P.coeff i := by
      rw [← hPdeg, eval_eq_sum_range]
      simp
    rw [← hQe, ← hPe, hQeval1]
  have hsum_sq :
      ∑ i ∈ Finset.range (n + 1), Q.coeff i ^ 2 = ∑ i ∈ Finset.range (n + 1), P.coeff i ^ 2 := by
    rw [← coeff_mul_reverse_eq_sum_sq hQdeg, ← coeff_mul_reverse_eq_sum_sq hPdeg, hQQ]
  have hP_sq :
      ∑ i ∈ Finset.range (n + 1), P.coeff i ^ 2 = ∑ i ∈ Finset.range (n + 1), P.coeff i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases coeff_eq_zero_or_one_of_mem_polySet hn hP i with h | h <;> simp [h]
  have hsum_zero :
      ∑ i ∈ Finset.range (n + 1), Q.coeff i * (Q.coeff i - 1) = 0 := by
    have hsub :
        (∑ i ∈ Finset.range (n + 1), Q.coeff i ^ 2) -
          ∑ i ∈ Finset.range (n + 1), Q.coeff i = 0 := by
      rw [hsum_sq, hP_sq, ← hsum_eq, sub_self]
    rw [← Finset.sum_sub_distrib] at hsub
    refine Eq.trans ?_ hsub
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hnonneg : ∀ i ∈ Finset.range (n + 1), 0 ≤ Q.coeff i * (Q.coeff i - 1) := by
    intro i _
    by_cases hq : Q.coeff i ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos hq (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hQ01 : ∀ j, Q.coeff j = 0 ∨ Q.coeff j = 1 := by
    intro j
    by_cases hj : j ∈ Finset.range (n + 1)
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero j hj
      rcases mul_eq_zero.mp hzero with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    · rw [Finset.mem_range, not_lt] at hj
      left
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hQmem : Q ∈ polySet n := (mem_polySet_iff hn).mpr ⟨hQdeg, hQmon, hQc0, hQ01⟩
  have hQP : Q = P ↔ B.IsSelfReciprocal := by
    dsimp [Q]
    rw [hAB, mul_right_inj' hAmon.ne_zero, isSelfReciprocal_iff]
  have hQPr : Q = P.reverse ↔ A.IsSelfReciprocal := by
    dsimp [Q]
    rw [hPrev, mul_left_inj' hBrev_mon.ne_zero, eq_comm, isSelfReciprocal_iff]
  refine ⟨hAc0, hBc0, hQmem, hQQ, hQP, hQPr, ?_⟩
  exact or_congr hQP hQPr

end TwinFlip

section ReciprocalTail

private lemma zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

private lemma monic_of_ne_zero_zmodTwo {g : (ZMod 2)[X]} (hg : g ≠ 0) : g.Monic := by
  rcases zmodTwo_eq_zero_or_one g.leadingCoeff with h | h
  · exact absurd (leadingCoeff_eq_zero.mp h) hg
  · exact h

private lemma isSelfReciprocal_gcd_reverse {n : ℕ} (hn : 1 ≤ n) {f : (ZMod 2)[X]}
    (hf : f ∈ binPolySet n) :
    let g := EuclideanDomain.gcd f f.reverse
    g.Monic ∧ g.IsSelfReciprocal ∧ g.coeff 0 = 1 ∧ g.natDegree ≤ n := by
  intro g
  have hf_mon : f.Monic := monic_of_mem_binPolySet hn hf
  have hf_deg : f.natDegree = n := natDegree_of_mem_binPolySet hn hf
  have hf_c0 : f.coeff 0 = 1 := coeff_zero_of_mem_binPolySet hn hf
  have hf0 : f ≠ 0 := hf_mon.ne_zero
  have hg_left : g ∣ f := EuclideanDomain.gcd_dvd_left f f.reverse
  have hg_right : g ∣ f.reverse := EuclideanDomain.gcd_dvd_right f f.reverse
  have hg0 : g ≠ 0 := fun h ↦ hf0 (zero_dvd_iff.mp (h ▸ hg_left))
  have hg_mon : g.Monic := monic_of_ne_zero_zmodTwo hg0
  have hg_c0_ne : g.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := hg_left
    have := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hq
    rw [mul_coeff_zero, h0, zero_mul, hf_c0] at this
    exact one_ne_zero this
  have hg_c0 : g.coeff 0 = 1 := (zmodTwo_eq_zero_or_one (g.coeff 0)).resolve_left hg_c0_ne
  have htrail : g.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hg_c0]))
  have hgrev_deg : g.reverse.natDegree = g.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  have hgrev_left : g.reverse ∣ f := by
    obtain ⟨q, hq⟩ := hg_right
    refine ⟨q.reverse, ?_⟩
    rw [← reverse_reverse_of_mem_binPolySet hn hf, hq, reverse_mul_of_domain]
  have hgrev_right : g.reverse ∣ f.reverse := by
    obtain ⟨q, hq⟩ := hg_left
    refine ⟨q.reverse, ?_⟩
    rw [hq, reverse_mul_of_domain]
  have hgrev_dvd : g.reverse ∣ g := EuclideanDomain.dvd_gcd hgrev_left hgrev_right
  have hg_sr : g.IsSelfReciprocal := by
    obtain ⟨u, hu⟩ := hgrev_dvd
    have hu0 : u ≠ 0 := fun h ↦ hg0 (by rw [hu, h, mul_zero])
    have hgrev0 : g.reverse ≠ 0 := reverse_eq_zero.not.mpr hg0
    have hdeg_eq : g.natDegree = g.reverse.natDegree + u.natDegree := by
      conv_lhs => rw [hu]
      exact natDegree_mul hgrev0 hu0
    have hu_deg : u.natDegree = 0 := by omega
    have hu_mon : u.Monic := monic_of_ne_zero_zmodTwo hu0
    have hu1 : u = 1 := eq_one_of_monic_natDegree_zero hu_mon hu_deg
    rw [isSelfReciprocal_iff, ← mul_one g.reverse, ← hu1, ← hu]
  have hg_le : g.natDegree ≤ n := by
    rw [← hf_deg]
    exact natDegree_le_of_dvd hg_left hf0
  exact ⟨hg_mon, hg_sr, hg_c0, hg_le⟩

private noncomputable def recipBinFinset (h : ℕ) : Finset (ZMod 2)[X] := by
  classical
  exact (binPolyFinset h).filter (·.IsSelfReciprocal)

private lemma mem_recipBinFinset {h : ℕ} {R : (ZMod 2)[X]} :
    R ∈ recipBinFinset h ↔ R ∈ binPolyFinset h ∧ R.IsSelfReciprocal := by
  classical
  simp [recipBinFinset]

private lemma card_recipBinFinset_le {h : ℕ} (hh : 1 ≤ h) :
    (recipBinFinset h).card ≤ 2 ^ (h / 2) := by
  classical
  let φ : (ZMod 2)[X] → (Fin (h / 2) → ZMod 2) := fun R i ↦ R.coeff (i.1 + 1)
  have hinj : Set.InjOn φ (recipBinFinset h : Set (ZMod 2)[X]) := by
    intro R₁ hR₁ R₂ hR₂ heq
    rw [Finset.mem_coe, mem_recipBinFinset, mem_binPolyFinset_iff hh] at hR₁ hR₂
    rcases hR₁ with ⟨⟨hdeg₁, hmon₁, hc0₁⟩, hsr₁⟩
    rcases hR₂ with ⟨⟨hdeg₂, hmon₂, hc0₂⟩, hsr₂⟩
    ext k
    by_cases hk0 : k = 0
    · subst hk0; rw [hc0₁, hc0₂]
    · by_cases hkh : k = h
      · subst hkh
        have h1 : R₁.coeff R₁.natDegree = 1 := hmon₁.leadingCoeff
        have h2 : R₂.coeff R₂.natDegree = 1 := hmon₂.leadingCoeff
        rw [hdeg₁] at h1
        rw [hdeg₂] at h2
        rw [h1, h2]
      · by_cases hk_gt : h < k
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : R₁.natDegree < k),
            coeff_eq_zero_of_natDegree_lt (by omega : R₂.natDegree < k)]
        · by_cases hk_half : k ≤ h / 2
          · have hi : k - 1 < h / 2 := by omega
            have hφ := congr_fun heq ⟨k - 1, hi⟩
            simpa [φ, Nat.sub_add_cancel (by omega : 1 ≤ k)] using hφ
          · have h1_sub : 1 ≤ h - k := by omega
            have hsub_half : h - k ≤ h / 2 := by omega
            have hsub_lt : h - k - 1 < h / 2 := by omega
            have hφ := congr_fun heq ⟨h - k - 1, hsub_lt⟩
            have hφ' : R₁.coeff (h - k) = R₂.coeff (h - k) := by
              simpa [φ, Nat.sub_add_cancel h1_sub] using hφ
            rw [hsr₁.coeff_natDegree_sub (by omega : k ≤ R₁.natDegree), hdeg₁,
              hsr₂.coeff_natDegree_sub (by omega : k ≤ R₂.natDegree), hdeg₂]
            exact hφ'
  calc (recipBinFinset h).card
      = ((recipBinFinset h).image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin (h / 2) → ZMod 2) := Finset.card_le_univ _
    _ = 2 ^ (h / 2) := by simp

private noncomputable def dvdBinFinset (n : ℕ) (R : (ZMod 2)[X]) : Finset (ZMod 2)[X] := by
  classical
  exact (binPolyFinset n).filter (fun f ↦ R ∣ f)

private lemma mem_dvdBinFinset {n : ℕ} {R f : (ZMod 2)[X]} :
    f ∈ dvdBinFinset n R ↔ f ∈ binPolyFinset n ∧ R ∣ f := by
  classical
  simp [dvdBinFinset]

private lemma card_dvdBinFinset_le {n h : ℕ} (hn : 1 ≤ n) {R : (ZMod 2)[X]}
    (hRdeg : R.natDegree = h) :
    (dvdBinFinset n R).card ≤ 2 ^ (n - h) := by
  classical
  let ψ : (ZMod 2)[X] → (Fin (n - h) → ZMod 2) := fun f i ↦ f.coeff (h + i.1)
  have hinj : Set.InjOn ψ (dvdBinFinset n R : Set (ZMod 2)[X]) := by
    intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_coe, mem_dvdBinFinset, mem_binPolyFinset_iff hn] at hf₁ hf₂
    rcases hf₁ with ⟨⟨hdeg₁, hmon₁, _⟩, hdvd₁⟩
    rcases hf₂ with ⟨⟨hdeg₂, hmon₂, _⟩, hdvd₂⟩
    by_contra hne
    have hdiff_ne : f₁ - f₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdvd_diff : R ∣ f₁ - f₂ := dvd_sub hdvd₁ hdvd₂
    have hcoeff_ge : ∀ k, h ≤ k → (f₁ - f₂).coeff k = 0 := by
      intro k hk
      rw [coeff_sub, sub_eq_zero]
      by_cases hkn : k < n
      · have hi : k - h < n - h := by omega
        have hψ := congr_fun heq ⟨k - h, hi⟩
        simpa [ψ, Nat.add_sub_cancel' hk] using hψ
      · by_cases hkeq : k = n
        · subst hkeq
          have h1 : f₁.coeff f₁.natDegree = 1 := hmon₁.leadingCoeff
          have h2 : f₂.coeff f₂.natDegree = 1 := hmon₂.leadingCoeff
          rw [hdeg₁] at h1
          rw [hdeg₂] at h2
          rw [h1, h2]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : f₁.natDegree < k),
            coeff_eq_zero_of_natDegree_lt (by omega : f₂.natDegree < k)]
    have hdeg_le : R.natDegree ≤ (f₁ - f₂).natDegree :=
      natDegree_le_of_dvd hdvd_diff hdiff_ne
    have hlead0 : (f₁ - f₂).leadingCoeff = 0 := hcoeff_ge _ (hRdeg ▸ hdeg_le)
    exact leadingCoeff_ne_zero.mpr hdiff_ne hlead0
  calc (dvdBinFinset n R).card
      = ((dvdBinFinset n R).image ψ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin (n - h) → ZMod 2) := Finset.card_le_univ _
    _ = 2 ^ (n - h) := by simp

private lemma term_div_pow_le {h : ℕ} (hh : 1 ≤ h) :
    (2 : ℝ) ^ (h / 2) / (2 : ℝ) ^ (h - 1) ≤ 2 * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
  have hhalf_le : ((h / 2 : ℕ) : ℝ) ≤ (h : ℝ) / 2 := by
    have hnat : 2 * (h / 2) ≤ h := Nat.mul_div_le h 2
    have hreal : (2 : ℝ) * ((h / 2 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow_le : (2 : ℝ) ^ (h / 2) ≤ (2 : ℝ) ^ ((h : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf_le
  have hsub_real : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub hh, Nat.cast_one]
  have hden : (2 : ℝ) ^ (h - 1) = (2 : ℝ) ^ (h : ℝ) / 2 := by
    rw [← Real.rpow_natCast, hsub_real, Real.rpow_sub (by norm_num), Real.rpow_one]
  have hdiv_pos : (0 : ℝ) < (2 : ℝ) ^ (h - 1) := by positivity
  calc (2 : ℝ) ^ (h / 2) / (2 : ℝ) ^ (h - 1)
      ≤ (2 : ℝ) ^ ((h : ℝ) / 2) / (2 : ℝ) ^ (h - 1) :=
        div_le_div_of_nonneg_right hpow_le hdiv_pos.le
    _ = 2 * ((2 : ℝ) ^ ((h : ℝ) / 2) / (2 : ℝ) ^ (h : ℝ)) := by rw [hden]; ring
    _ = 2 * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
        rw [← Real.rpow_sub (by norm_num)]
        congr 2
        ring

private lemma sum_Icc_tail_le (L n : ℕ) (hL : 1 ≤ L) :
    (∑ h ∈ Finset.Icc L n, (2 : ℝ) ^ (h / 2) / (2 : ℝ) ^ (h - 1)) ≤
      8 * (2 : ℝ) ^ (-(L : ℝ) / 2) := by
  by_cases hLn : L ≤ n
  · have hstep :
        (∑ h ∈ Finset.Icc L n, (2 : ℝ) ^ (h / 2) / (2 : ℝ) ^ (h - 1)) ≤
          ∑ h ∈ Finset.Icc L n, 2 * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have hh_ge : L ≤ h := (Finset.mem_Icc.mp hh).1
      exact term_div_pow_le (hL.trans hh_ge)
    let r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 2)
    have hr0 : 0 ≤ r := by positivity
    have hr_sq : r ^ 2 = 1 / 2 := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hr_le : r ≤ 3 / 4 := by
      have hsq : r ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [hr_sq]; norm_num
      exact le_of_sq_le_sq hsq (by norm_num)
    have hgeom : (∑ k ∈ Finset.range (n + 1 - L), r ^ k) ≤ 4 := by
      have hsum_eq :
          (∑ k ∈ Finset.range (n + 1 - L), r ^ k) * (1 - r) = 1 - r ^ (n + 1 - L) := by
        have := geom_sum_mul r (n + 1 - L)
        linarith
      have h1r_ge : (1 : ℝ) / 4 ≤ 1 - r := by linarith
      have hrN : 0 ≤ r ^ (n + 1 - L) := pow_nonneg hr0 _
      have hmul_le : (∑ k ∈ Finset.range (n + 1 - L), r ^ k) * (1 / 4) ≤ 1 := by
        calc (∑ k ∈ Finset.range (n + 1 - L), r ^ k) * (1 / 4)
            ≤ (∑ k ∈ Finset.range (n + 1 - L), r ^ k) * (1 - r) :=
              mul_le_mul_of_nonneg_left h1r_ge (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _)
          _ = 1 - r ^ (n + 1 - L) := hsum_eq
          _ ≤ 1 := by linarith
      linarith
    have hreindex :
        ∑ h ∈ Finset.Icc L n, 2 * (2 : ℝ) ^ (-(h : ℝ) / 2) =
          2 * (2 : ℝ) ^ (-(L : ℝ) / 2) * ∑ k ∈ Finset.range (n + 1 - L), r ^ k := by
      rw [← Finset.Ico_succ_right_eq_Icc]
      change (∑ h ∈ Finset.Ico L (n + 1), 2 * (2 : ℝ) ^ (-(h : ℝ) / 2)) = _
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_add, mul_assoc]
      congr 1
      have hrk : r ^ k = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      rw [hrk, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    calc (∑ h ∈ Finset.Icc L n, (2 : ℝ) ^ (h / 2) / (2 : ℝ) ^ (h - 1))
        ≤ ∑ h ∈ Finset.Icc L n, 2 * (2 : ℝ) ^ (-(h : ℝ) / 2) := hstep
      _ = 2 * (2 : ℝ) ^ (-(L : ℝ) / 2) * ∑ k ∈ Finset.range (n + 1 - L), r ^ k := hreindex
      _ ≤ 2 * (2 : ℝ) ^ (-(L : ℝ) / 2) * 4 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 8 * (2 : ℝ) ^ (-(L : ℝ) / 2) := by ring
  · have hemp : Finset.Icc L n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

/-- Probability tail bound in $\mathbb{F}_2[X]$: for $n \ge 1$ and $L \ge 1$, the probability that
$\deg \gcd(\bar P_n, \bar P_n^*) \ge L$ is at most $8 \cdot 2^{-L/2}$. -/
theorem lem_reciprocal_degree_gcd {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    (ProbabilityTheory.uniformOn (polySet n)).real
      {P | L ≤ (EuclideanDomain.gcd (modTwoReduce P) (modTwoReduce P).reverse).natDegree} ≤
      8 * (2 : ℝ) ^ (-(L : ℝ) / 2) := by
  classical
  let S : Set ℤ[X] :=
    {P | L ≤ (EuclideanDomain.gcd (modTwoReduce P) (modTwoReduce P).reverse).natDegree}
  let T : Set (ZMod 2)[X] :=
    {f | L ≤ (EuclideanDomain.gcd f f.reverse).natDegree}
  rw [uniformOn_polySet_real hn S]
  have hcard_eq :
      ((polyFinset n).filter (· ∈ S)).card = ((binPolyFinset n).filter (· ∈ T)).card := by
    refine Finset.card_bij (fun P _ ↦ modTwoReduce P) ?_ ?_ ?_
    · intro P hP
      rw [Finset.mem_filter] at hP ⊢
      refine ⟨?_, hP.2⟩
      rw [← Finset.mem_coe, ← binPolySet_def]
      exact modTwoReduce_mem_binPolySet hn (by rw [polySet_def, Finset.mem_coe]; exact hP.1)
    · intro P₁ hP₁ P₂ hP₂ heq
      rw [Finset.mem_filter] at hP₁ hP₂
      have h1 : P₁ ∈ polySet n := by rw [polySet_def, Finset.mem_coe]; exact hP₁.1
      have h2 : P₂ ∈ polySet n := by rw [polySet_def, Finset.mem_coe]; exact hP₂.1
      calc P₁ = modTwoLift (modTwoReduce P₁) :=
            (modTwoLift_modTwoReduce_of_mem_polySet hn h1).symm
        _ = modTwoLift (modTwoReduce P₂) := by rw [heq]
        _ = P₂ := modTwoLift_modTwoReduce_of_mem_polySet hn h2
    · intro f hf
      rw [Finset.mem_filter] at hf
      have hf_bin : f ∈ binPolySet n := by rw [binPolySet_def, Finset.mem_coe]; exact hf.1
      refine ⟨modTwoLift f, ?_, modTwoReduce_modTwoLift f⟩
      rw [Finset.mem_filter]
      have hl_mem : modTwoLift f ∈ polyFinset n := by
        rw [← Finset.mem_coe, ← polySet_def]
        exact (modTwoLift_mem_polySet_iff hn).mpr hf_bin
      refine ⟨hl_mem, ?_⟩
      change L ≤ (EuclideanDomain.gcd (modTwoReduce (modTwoLift f))
        (modTwoReduce (modTwoLift f)).reverse).natDegree
      rw [modTwoReduce_modTwoLift]
      exact hf.2
  let cover : Finset (ZMod 2)[X] :=
    (Finset.Icc L n).biUnion fun h ↦
      (recipBinFinset h).biUnion fun R ↦ dvdBinFinset n R
  have hsub : (binPolyFinset n).filter (· ∈ T) ⊆ cover := by
    intro f hf
    rw [Finset.mem_filter] at hf
    have hf_bin : f ∈ binPolySet n := by rw [binPolySet_def, Finset.mem_coe]; exact hf.1
    obtain ⟨hg_mon, hg_sr, hg_c0, hg_le⟩ := isSelfReciprocal_gcd_reverse hn hf_bin
    set g := EuclideanDomain.gcd f f.reverse
    have hgL : L ≤ g.natDegree := hf.2
    have h1g : 1 ≤ g.natDegree := hL.trans hgL
    refine Finset.mem_biUnion.mpr ⟨g.natDegree, Finset.mem_Icc.mpr ⟨hgL, hg_le⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨g, ?_, ?_⟩
    · rw [mem_recipBinFinset, mem_binPolyFinset_iff h1g]
      exact ⟨⟨rfl, hg_mon, hg_c0⟩, hg_sr⟩
    · rw [mem_dvdBinFinset]
      exact ⟨hf.1, EuclideanDomain.gcd_dvd_left f f.reverse⟩
  have hcover_card :
      cover.card ≤ ∑ h ∈ Finset.Icc L n, 2 ^ (h / 2) * 2 ^ (n - h) := by
    calc cover.card
        ≤ ∑ h ∈ Finset.Icc L n,
            ((recipBinFinset h).biUnion fun R ↦ dvdBinFinset n R).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ h ∈ Finset.Icc L n,
            ∑ R ∈ recipBinFinset h, (dvdBinFinset n R).card := by
          refine Finset.sum_le_sum fun h _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ h ∈ Finset.Icc L n, ∑ R ∈ recipBinFinset h, 2 ^ (n - h) := by
          refine Finset.sum_le_sum fun h hh ↦ Finset.sum_le_sum fun R hR ↦ ?_
          have hh1 : 1 ≤ h := hL.trans (Finset.mem_Icc.mp hh).1
          rw [mem_recipBinFinset, mem_binPolyFinset_iff hh1] at hR
          exact card_dvdBinFinset_le hn hR.1.1
      _ = ∑ h ∈ Finset.Icc L n, (recipBinFinset h).card * 2 ^ (n - h) := by
          refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_const _
      _ ≤ ∑ h ∈ Finset.Icc L n, 2 ^ (h / 2) * 2 ^ (n - h) := by
          refine Finset.sum_le_sum fun h hh ↦ ?_
          have hh1 : 1 ≤ h := hL.trans (Finset.mem_Icc.mp hh).1
          exact Nat.mul_le_mul_right _ (card_recipBinFinset_le hh1)
  have hcard_le :
      ((polyFinset n).filter (· ∈ S)).card ≤
        ∑ h ∈ Finset.Icc L n, 2 ^ (h / 2) * 2 ^ (n - h) := by
    rw [hcard_eq]
    exact (Finset.card_le_card hsub).trans hcover_card
  have hreal_le :
      (((polyFinset n).filter (· ∈ S)).card : ℝ) / (2 : ℝ) ^ (n - 1) ≤
        ∑ h ∈ Finset.Icc L n, (2 : ℝ) ^ (h / 2) / (2 : ℝ) ^ (h - 1) := by
    have hcast :
        (((polyFinset n).filter (· ∈ S)).card : ℝ) ≤
          ∑ h ∈ Finset.Icc L n, (2 : ℝ) ^ (h / 2) * (2 : ℝ) ^ (n - h) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcard_le
      push_cast at this
      exact this
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    calc (((polyFinset n).filter (· ∈ S)).card : ℝ) / (2 : ℝ) ^ (n - 1)
        ≤ (∑ h ∈ Finset.Icc L n, (2 : ℝ) ^ (h / 2) * (2 : ℝ) ^ (n - h)) /
            (2 : ℝ) ^ (n - 1) :=
          div_le_div_of_nonneg_right hcast hden_pos.le
      _ = ∑ h ∈ Finset.Icc L n,
            ((2 : ℝ) ^ (h / 2) * (2 : ℝ) ^ (n - h)) / (2 : ℝ) ^ (n - 1) := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
      _ = ∑ h ∈ Finset.Icc L n, (2 : ℝ) ^ (h / 2) / (2 : ℝ) ^ (h - 1) := by
          refine Finset.sum_congr rfl fun h hh ↦ ?_
          rw [Finset.mem_Icc] at hh
          have hh1 : 1 ≤ h := hL.trans hh.1
          have hhn : h ≤ n := hh.2
          have hexp : n - 1 = (n - h) + (h - 1) := by omega
          rw [hexp, pow_add]
          have hne : (2 : ℝ) ^ (n - h) ≠ 0 := by positivity
          field_simp [hne]
  exact hreal_le.trans (sum_Icc_tail_le L n hL)

/-- Probability tail bound for monic self-reciprocal integer divisors: for $n \ge 1$ and
$L \ge 1$, the probability that $P_n \in \mathcal{P}_n$ has a monic self-reciprocal divisor
$H \in \mathbb{Z}[X]$ of degree at least $L$ is at most $8 \cdot 2^{-L/2}$. -/
theorem lem_reciprocal_degree {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    (ProbabilityTheory.uniformOn (polySet n)).real
      {P | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧ L ≤ H.natDegree} ≤
      8 * (2 : ℝ) ^ (-(L : ℝ) / 2) := by
  classical
  let S₁ : Set ℤ[X] :=
    {P | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧ L ≤ H.natDegree}
  let S₂ : Set ℤ[X] :=
    {P | L ≤ (EuclideanDomain.gcd (modTwoReduce P) (modTwoReduce P).reverse).natDegree}
  have hcard_le :
      ((polyFinset n).filter (· ∈ S₁)).card ≤ ((polyFinset n).filter (· ∈ S₂)).card := by
    refine Finset.card_le_card fun P hP ↦ ?_
    rw [Finset.mem_filter] at hP ⊢
    rcases hP with ⟨hPmem, H, hHmon, hHsr, hHdvd, hHL⟩
    have hPset : P ∈ polySet n := by rw [polySet_def, Finset.mem_coe]; exact hPmem
    have hPmon : P.Monic := monic_of_mem_polySet hn hPset
    have hHbar_dvd_P : modTwoReduce H ∣ modTwoReduce P := map_dvd modTwoReduce hHdvd
    have hHdvd_Prev : H ∣ P.reverse := by
      obtain ⟨Q, hQ⟩ := hHdvd
      refine ⟨Q.reverse, ?_⟩
      rw [hQ, reverse_mul_of_domain, hHsr.reverse_eq]
    have hHbar_dvd_Prev : modTwoReduce H ∣ (modTwoReduce P).reverse := by
      rw [← modTwoReduce_reverse hPmon]
      exact map_dvd modTwoReduce hHdvd_Prev
    have hHbar_dvd_gcd :
        modTwoReduce H ∣ EuclideanDomain.gcd (modTwoReduce P) (modTwoReduce P).reverse :=
      EuclideanDomain.dvd_gcd hHbar_dvd_P hHbar_dvd_Prev
    have hPbar_ne : modTwoReduce P ≠ 0 :=
      (monic_of_mem_binPolySet hn (modTwoReduce_mem_binPolySet hn hPset)).ne_zero
    have hgcd_ne : EuclideanDomain.gcd (modTwoReduce P) (modTwoReduce P).reverse ≠ 0 := by
      intro h0
      have h := EuclideanDomain.gcd_dvd_left (modTwoReduce P) (modTwoReduce P).reverse
      rw [h0, zero_dvd_iff] at h
      exact hPbar_ne h
    have hHbar_deg : (modTwoReduce H).natDegree = H.natDegree := by
      rw [modTwoReduce_apply]
      exact hHmon.natDegree_map (Int.castRingHom (ZMod 2))
    refine ⟨hPmem, ?_⟩
    change L ≤ (EuclideanDomain.gcd (modTwoReduce P) (modTwoReduce P).reverse).natDegree
    calc L ≤ H.natDegree := hHL
      _ = (modTwoReduce H).natDegree := hHbar_deg.symm
      _ ≤ (EuclideanDomain.gcd (modTwoReduce P) (modTwoReduce P).reverse).natDegree :=
          natDegree_le_of_dvd hHbar_dvd_gcd hgcd_ne
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  calc (ProbabilityTheory.uniformOn (polySet n)).real S₁
      = (((polyFinset n).filter (· ∈ S₁)).card : ℝ) / (2 : ℝ) ^ (n - 1) :=
        uniformOn_polySet_real hn S₁
    _ ≤ (((polyFinset n).filter (· ∈ S₂)).card : ℝ) / (2 : ℝ) ^ (n - 1) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hden_pos.le
    _ = (ProbabilityTheory.uniformOn (polySet n)).real S₂ :=
        (uniformOn_polySet_real hn S₂).symm
    _ ≤ 8 * (2 : ℝ) ^ (-(L : ℝ) / 2) := lem_reciprocal_degree_gcd hn hL

end ReciprocalTail

end Papers.arxiv_2609_26771
