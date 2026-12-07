module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Xu, "Affine Subspace Statistics in
   the Hypercube", arXiv:2604.13402 (v1), https://arxiv.org/abs/2604.13402v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13402.Prelims

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Half-Intersection Statistics for Affine Subspaces in the Hypercube

This module formalizes the exact determination of $\lambda^*(d, 2^{d-1}) = 1 - 2^{-d}$ from
Zixuan Xu's *Affine Subspace Statistics in the Hypercube* (`arXiv:2604.13402v1`):

## Main declarations

- `evenWeightHyperplane`, `evenWeightHyperplane_def`, `mem_evenWeightHyperplane`,
  `flatStat_evenWeightHyperplane`, `one_sub_two_pow_neg_le_flatLimit_two_pow_sub_one`:
  the even-weight hyperplane $\{x \in \mathbb{F}_2^n \mid \sum_i x_i = 0\}$ achieves
  $\lambda^*(n, d, 2^{d-1}, A) = 1 - \binom{n-1}{d}_2 / \binom{n}{d}_2$, giving the lower bound
  $\lambda^*(d, 2^{d-1}) \ge 1 - 2^{-d}$ for all $d \ge 1$.
- `flatStat_two_pow_sub_one_le`, `maxFlatStat_two_pow_sub_one`, `flatLimit_two_pow_sub_one`:
  Fourier second-moment upper bound showing
  $\lambda^*(n, d, 2^{d-1}, A) \le 1 - \binom{n-1}{d}_2 / \binom{n}{d}_2$ for all
  $A \subseteq \mathbb{F}_2^n$, hence $\lambda^*(n, d, 2^{d-1}) = 1 - \binom{n-1}{d}_2 /
  \binom{n}{d}_2$ and $\lambda^*(d, 2^{d-1}) = 1 - 2^{-d}$.
- `flatStat_two_pow_sub_one_lt_of_card_ne`: strict inequality
  $\lambda^*(n, d, 2^{d-1}, A) < 1 - \binom{n-1}{d}_2 / \binom{n}{d}_2$ whenever
  $|A| \ne 2^{n-1}$.

## Source correspondence

- Zixuan Xu, *Affine Subspace Statistics in the Hypercube*, `arXiv:2604.13402v1`:
  - Introduction: $\lambda^*(d, 2^{d-1}) = 1 - 2^{-d}$.
  - Section on $s$ even, subsection $s = 2^{d-1}$: hyperplane lower-bound construction, Fourier
    second-moment upper bound, and strict inequality remark for $|A| \ne 2^{n-1}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13402

open Filter
open scoped Topology BigOperators

section HyperplaneLowerBound

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma add_self_eq_zero_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul _ _

/-- The even-weight hyperplane `{x : F2Vec n | ∑ i : Fin n, x i = 0}`. -/
def evenWeightHyperplane (n : ℕ) : Finset (F2Vec n) :=
  Finset.univ.filter (fun x ↦ ∑ i : Fin n, x i = 0)

/-- Definitional expansion of `evenWeightHyperplane`. -/
lemma evenWeightHyperplane_def (n : ℕ) :
    evenWeightHyperplane n = Finset.univ.filter (fun x ↦ ∑ i : Fin n, x i = 0) := by
  rfl

/-- Membership characterization for `evenWeightHyperplane`. -/
@[simp, grind =]
lemma mem_evenWeightHyperplane {n : ℕ} {x : F2Vec n} :
    x ∈ evenWeightHyperplane n ↔ ∑ i : Fin n, x i = 0 := by
  simp [evenWeightHyperplane_def]

private lemma card_filter_evenWeightHyperplane_eq_of_mem_euclideanDual {n d : ℕ}
    {Q : AffineSubspace (ZMod 2) (F2Vec n)} (hQ : Q ∈ affFinset n d)
    (hdual : (fun _ : Fin n ↦ (1 : ZMod 2)) ∈ Submodule.euclideanDual Q.direction)
    [DecidablePred (· ∈ Q)] :
    ((evenWeightHyperplane n).filter (· ∈ Q)).card = 2 ^ d ∨
      ((evenWeightHyperplane n).filter (· ∈ Q)).card = 0 := by
  obtain ⟨x₀, hx₀⟩ := (mem_affFinset.mp hQ).1
  have hconst : ∀ x ∈ Q, ∑ i : Fin n, x i = ∑ i : Fin n, x₀ i := by
    intro x hx
    have hdot : dotProduct (fun _ : Fin n ↦ (1 : ZMod 2)) (x - x₀) = 0 :=
      Submodule.mem_euclideanDual'.mp hdual (x - x₀) (AffineSubspace.vsub_mem_direction hx hx₀)
    have hsub : (∑ i : Fin n, x i) - ∑ i : Fin n, x₀ i = 0 := by
      simpa [dotProduct, Finset.sum_sub_distrib] using hdot
    exact sub_eq_zero.mp hsub
  by_cases hx₀_sum : ∑ i : Fin n, x₀ i = 0
  · left
    have heq : (evenWeightHyperplane n).filter (· ∈ Q) = Finset.univ.filter (· ∈ Q) := by
      ext x
      simp only [Finset.mem_filter, mem_evenWeightHyperplane, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨(hconst x hx).trans hx₀_sum, hx⟩⟩
    rw [heq, card_filter_mem_aff hQ]
  · right
    have heq : (evenWeightHyperplane n).filter (· ∈ Q) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
      rw [Finset.mem_filter, mem_evenWeightHyperplane] at hx
      exact hx₀_sum ((hconst x hx.2).symm.trans hx.1)
    rw [heq, Finset.card_empty]

private lemma card_filter_evenWeightHyperplane_eq_of_notMem_euclideanDual {n d : ℕ} (hd1 : 1 ≤ d)
    {Q : AffineSubspace (ZMod 2) (F2Vec n)} (hQ : Q ∈ affFinset n d)
    (hdual : (fun _ : Fin n ↦ (1 : ZMod 2)) ∉ Submodule.euclideanDual Q.direction)
    [DecidablePred (· ∈ Q)] :
    ((evenWeightHyperplane n).filter (· ∈ Q)).card = 2 ^ (d - 1) := by
  classical
  have hex : ∃ u₀ ∈ Q.direction, dotProduct (fun _ : Fin n ↦ (1 : ZMod 2)) u₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hdual (Submodule.mem_euclideanDual'.mpr h)
  obtain ⟨u₀, hu₀, hdot⟩ := hex
  have hu₀_sum : ∑ i : Fin n, u₀ i = 1 := by
    have hsum : ∑ i : Fin n, u₀ i ≠ 0 := by simpa [dotProduct] using hdot
    exact (zmod2_eq_zero_or_one (∑ i : Fin n, u₀ i)).resolve_left hsum
  have htrans_mem : ∀ x : F2Vec n, x ∈ Q → x + u₀ ∈ Q := fun x hx ↦ by
    simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hu₀ hx
  have htrans_inv : ∀ x : F2Vec n, (x + u₀) + u₀ = x := fun x ↦ by
    rw [add_assoc, add_self_eq_zero_zmod2, add_zero]
  have htrans_sum : ∀ x : F2Vec n, ∑ i : Fin n, (x + u₀) i = (∑ i : Fin n, x i) + 1 := fun x ↦ by
    simp [Finset.sum_add_distrib, hu₀_sum]
  have htrans_notMem : ∀ x : F2Vec n,
      x ∈ evenWeightHyperplane n → x + u₀ ∉ evenWeightHyperplane n := by
    intro x hx hxu
    rw [mem_evenWeightHyperplane] at hx
    rw [mem_evenWeightHyperplane, htrans_sum, hx, zero_add] at hxu
    exact one_ne_zero hxu
  have htrans_mem_even : ∀ x : F2Vec n,
      x ∉ evenWeightHyperplane n → x + u₀ ∈ evenWeightHyperplane n := by
    intro x hx
    rw [mem_evenWeightHyperplane] at hx ⊢
    have hx1 : ∑ i : Fin n, x i = 1 := (zmod2_eq_zero_or_one _).resolve_left hx
    rw [htrans_sum, hx1]
    decide
  let S₀ := (evenWeightHyperplane n).filter (· ∈ Q)
  let S₁ := (Finset.univ.filter (· ∈ Q)).filter (· ∉ evenWeightHyperplane n)
  have hcard_eq : S₀.card = S₁.card := by
    refine Finset.card_bij (fun x _ ↦ x + u₀) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans_mem x hx.2⟩,
        htrans_notMem x hx.1⟩
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_filter] at hy
      refine ⟨y + u₀, Finset.mem_filter.mpr
        ⟨htrans_mem_even y hy.2, htrans_mem y hy.1.2⟩, htrans_inv y⟩
  have hunion : S₀ ∪ S₁ = Finset.univ.filter (· ∈ Q) := by
    ext x
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    rw [Finset.mem_filter] at hx₀ hx₁
    exact hx₁.2 hx₀.1
  have hsum_card : 2 * S₀.card = 2 ^ d := by
    calc 2 * S₀.card = S₀.card + S₁.card := by rw [hcard_eq, two_mul]
      _ = (Finset.univ.filter (· ∈ Q)).card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
      _ = 2 ^ d := card_filter_mem_aff hQ
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hcardS₀ : S₀.card = 2 ^ (d - 1) := by omega
  simpa [S₀, Finset.filter_congr_decidable] using hcardS₀

/-- For `1 ≤ d ≤ n`, the even-weight hyperplane achieves
`flatStat n d (2 ^ (d - 1)) (evenWeightHyperplane n) = 1 - qBinom 2 (n - 1) d / qBinom 2 n d`. -/
theorem flatStat_evenWeightHyperplane {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    flatStat n d (2 ^ (d - 1)) (evenWeightHyperplane n) =
      1 - ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((qBinom 2 n d : ℕ) : ℝ) := by
  classical
  let allOnes : F2Vec n := fun _ ↦ 1
  have h1_ne : allOnes ≠ 0 := fun h ↦ by
    have h0 := congr_fun h ⟨0, by omega⟩
    exact one_ne_zero h0
  let goodQ := (affFinset n d).filter
    (fun Q ↦ ((evenWeightHyperplane n).filter (· ∈ Q)).card = 2 ^ (d - 1))
  let badQ := (affFinset n d).filter (fun Q ↦ allOnes ∈ Submodule.euclideanDual Q.direction)
  have hiff : ∀ Q ∈ affFinset n d,
      ((evenWeightHyperplane n).filter (· ∈ Q)).card = 2 ^ (d - 1) ↔
        allOnes ∉ Submodule.euclideanDual Q.direction := by
    intro Q hQ
    constructor
    · intro hcard hmem
      rcases card_filter_evenWeightHyperplane_eq_of_mem_euclideanDual hQ hmem with h2d | h0
      · have hlt : 2 ^ (d - 1) < 2 ^ d :=
          Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
        omega
      · have hpos : 0 < 2 ^ (d - 1) := Nat.pow_pos (by decide)
        omega
    · intro hnmem
      exact card_filter_evenWeightHyperplane_eq_of_notMem_euclideanDual hd1 hQ hnmem
  have hunion : goodQ ∪ badQ = affFinset n d := by
    ext Q
    simp only [goodQ, badQ, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hQ
      by_cases hmem : allOnes ∈ Submodule.euclideanDual Q.direction
      · exact Or.inr ⟨hQ, hmem⟩
      · exact Or.inl ⟨hQ, (hiff Q hQ).mpr hmem⟩
  have hdisj : Disjoint goodQ badQ := by
    rw [Finset.disjoint_left]
    intro Q h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact ((hiff Q h1.1).mp h1.2) h2.2
  have hsum_card : goodQ.card + badQ.card = (affFinset n d).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let badU := (grFinset n d).filter (fun U ↦ allOnes ∈ Submodule.euclideanDual U)
  have hbad_card : badQ.card = 2 ^ (n - d) * qBinom 2 (n - 1) d := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := badQ) (t := badU)
      (f := fun Q ↦ Q.direction) (fun Q hQ ↦ by
        simp only [badQ, badU, Finset.mem_coe, Finset.mem_filter] at hQ ⊢
        exact ⟨direction_mem_grFinset hQ.1, hQ.2⟩)
    rw [hpart]
    have hfib : ∑ U ∈ badU, (badQ.filter (fun Q ↦ Q.direction = U)).card =
        ∑ _U ∈ badU, 2 ^ (n - d) := by
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have heq : badQ.filter (fun Q ↦ Q.direction = U) =
          (affFinset n d).filter (fun Q ↦ Q.direction = U) := by
        ext Q
        simp only [badQ, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
          fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.symm ▸ (Finset.mem_filter.mp hU).2⟩, h3⟩⟩
      rw [heq]
      exact card_affFinset_fiber_direction (Finset.mem_filter.mp hU).1
    rw [hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    dsimp only [badU]
    rw [card_grFinset_mem_euclideanDual h1_ne]
  have haff_pos : (0 : ℝ) < (affFinset n d).card := Nat.cast_pos.mpr (card_affFinset_pos hdn)
  have h2nd_pos : (0 : ℝ) < (2 : ℝ) ^ (n - d) := by positivity
  have hbad_le : badQ.card ≤ (affFinset n d).card := by omega
  have hgood_r : (goodQ.card : ℝ) = ((affFinset n d).card : ℝ) - (badQ.card : ℝ) := by
    have hnat : goodQ.card = (affFinset n d).card - badQ.card := by omega
    rw [hnat, Nat.cast_sub hbad_le]
  rw [flatStat_eq_div]
  change (goodQ.card : ℝ) / ((affFinset n d).card : ℝ) = _
  rw [hgood_r, sub_div, div_self haff_pos.ne', hbad_card, card_affFinset]
  push_cast
  rw [mul_div_mul_left _ _ h2nd_pos.ne']

/-- Lower bound from the even-weight hyperplane: for `1 ≤ d`,
`1 - 2 ^ (-d) ≤ flatLimit d (2 ^ (d - 1))`. -/
theorem one_sub_two_pow_neg_le_flatLimit_two_pow_sub_one {d : ℕ} (hd1 : 1 ≤ d) :
    1 - (2 : ℝ) ^ (-(d : ℤ)) ≤ flatLimit d (2 ^ (d - 1)) := by
  have hlim :
      Tendsto (fun n ↦ 1 - ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((qBinom 2 n d : ℕ) : ℝ))
        atTop (𝓝 (1 - (2 : ℝ) ^ (-(d : ℤ)))) :=
    tendsto_const_nhds.sub (tendsto_qBinom_two_sub_one_div d)
  refine le_of_tendsto_of_tendsto hlim (tendsto_maxFlatStat d (2 ^ (d - 1))) ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  rw [← flatStat_evenWeightHyperplane hd1 hn]
  exact flatStat_le_maxFlatStat n d (2 ^ (d - 1)) (evenWeightHyperplane n)

end HyperplaneLowerBound

section FourierUpperBound

private lemma flatStat_two_pow_sub_one_fourier_bound {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (A : Finset (F2Vec n))
    [∀ ξ : F2Vec n, DecidablePred (fun U : Submodule (ZMod 2) (F2Vec n) ↦
      ξ ∈ Submodule.euclideanDual U)] :
    let h : F2Vec n → ℝ := fun x ↦ if x ∈ A then -1 else 1
    flatStat n d (2 ^ (d - 1)) A ≤
      1 - ((2 : ℝ) ^ (2 * n))⁻¹ *
        ((∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
          (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ)) /
            ((grFinset n d).card : ℝ)) := by
  classical
  intro h
  have hU_bound : ∀ U ∈ grFinset n d,
      ∑ x : F2Vec n,
          (if (A.filter (· ∈ AffineSubspace.mk' x U)).card = 2 ^ (d - 1) then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ n - ((2 : ℝ) ^ n)⁻¹ *
          ∑ ξ : F2Vec n, if ξ ∈ Submodule.euclideanDual U then f2Fourier h ξ ^ 2 else 0 := by
    intro U hU
    let H : F2Vec n → ℝ := f2Conv h (fun y ↦ if y ∈ U then (1 : ℝ) else 0)
    have hH_eval : ∀ x₀ : F2Vec n,
        H x₀ = (2 : ℝ) ^ d - 2 * ((A.filter (· ∈ AffineSubspace.mk' x₀ U)).card : ℝ) := by
      intro x₀
      dsimp only [H]
      rw [f2Conv_apply]
      have hsum :
          (∑ y : F2Vec n, h y * (if x₀ - y ∈ U then (1 : ℝ) else 0)) =
            ∑ y ∈ Finset.univ.filter (· ∈ AffineSubspace.mk' x₀ U),
              (1 - 2 * if y ∈ A then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hmem_iff : x₀ - y ∈ U ↔ y ∈ AffineSubspace.mk' x₀ U := by
          rw [AffineSubspace.mem_mk', vsub_eq_sub, ← neg_sub x₀ y]
          exact (U.neg_mem_iff).symm
        by_cases hyQ : y ∈ AffineSubspace.mk' x₀ U
        · have hyU : x₀ - y ∈ U := hmem_iff.mpr hyQ
          dsimp only [h]
          simp only [hyU, hyQ, ↓reduceIte, mul_one]
          split_ifs <;> ring
        · have hyU : x₀ - y ∉ U := fun h' ↦ hyQ (hmem_iff.mp h')
          simp only [hyU, hyQ, ↓reduceIte, mul_zero]
      have hQ_mem : AffineSubspace.mk' x₀ U ∈ affFinset n d :=
        mem_affFinset.mpr ⟨AffineSubspace.mk'_nonempty x₀ U,
          by rw [AffineSubspace.direction_mk']; exact mem_grFinset.mp hU⟩
      rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
        Finset.sum_boole, Finset.filter_filter, card_filter_mem_aff hQ_mem, Nat.cast_pow,
        Nat.cast_ofNat]
      have hfilt : (Finset.univ.filter (fun y ↦ y ∈ AffineSubspace.mk' x₀ U ∧ y ∈ A)).card =
          (A.filter (· ∈ AffineSubspace.mk' x₀ U)).card := by
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      rw [hfilt]
    have hH_sq_le : ∀ x₀ : F2Vec n, H x₀ ^ 2 ≤ (2 : ℝ) ^ (2 * d) := by
      intro x₀
      have hQ_mem : AffineSubspace.mk' x₀ U ∈ affFinset n d :=
        mem_affFinset.mpr ⟨AffineSubspace.mk'_nonempty x₀ U,
          by rw [AffineSubspace.direction_mk']; exact mem_grFinset.mp hU⟩
      have hcard_le : (A.filter (· ∈ AffineSubspace.mk' x₀ U)).card ≤ 2 ^ d := by
        rw [← card_filter_mem_aff hQ_mem]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
      have hcard_r : ((A.filter (· ∈ AffineSubspace.mk' x₀ U)).card : ℝ) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast hcard_le
      have hcard_nn : (0 : ℝ) ≤ (A.filter (· ∈ AffineSubspace.mk' x₀ U)).card := Nat.cast_nonneg _
      have hpow_eq : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
      rw [hH_eval x₀, ← hpow_eq]
      nlinarith
    have hpt_le : ∀ x₀ : F2Vec n,
        (if (A.filter (· ∈ AffineSubspace.mk' x₀ U)).card = 2 ^ (d - 1) then (1 : ℝ) else 0) ≤
          1 - H x₀ ^ 2 / (2 : ℝ) ^ (2 * d) := by
      intro x₀
      split_ifs with hcard
      · have hH0 : H x₀ = 0 := by
          rw [hH_eval x₀, hcard]
          have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
          push_cast
          linarith
        rw [hH0, zero_pow (by decide), zero_div, sub_zero]
      · have hdiv_le : H x₀ ^ 2 / (2 : ℝ) ^ (2 * d) ≤ 1 :=
          (div_le_one (by positivity)).mpr (hH_sq_le x₀)
        linarith
    have hsum_pt :
        (∑ x : F2Vec n,
            (if (A.filter (· ∈ AffineSubspace.mk' x U)).card = 2 ^ (d - 1) then (1 : ℝ) else 0)) ≤
          (2 : ℝ) ^ n - ((2 : ℝ) ^ (2 * d))⁻¹ * ∑ x : F2Vec n, H x ^ 2 := by
      calc (∑ x : F2Vec n,
              if (A.filter (· ∈ AffineSubspace.mk' x U)).card = 2 ^ (d - 1) then (1 : ℝ) else 0)
          ≤ ∑ x : F2Vec n, (1 - H x ^ 2 / (2 : ℝ) ^ (2 * d)) :=
            Finset.sum_le_sum fun x _ ↦ hpt_le x
        _ = (2 : ℝ) ^ n - ((2 : ℝ) ^ (2 * d))⁻¹ * ∑ x : F2Vec n, H x ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_f2Vec,
              nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
            simp_rw [div_eq_inv_mul, ← Finset.mul_sum]
    have hparseval_U :
        (2 : ℝ) ^ n * ∑ x : F2Vec n, H x ^ 2 =
          (2 : ℝ) ^ (2 * d) *
            ∑ ξ : F2Vec n, if ξ ∈ Submodule.euclideanDual U then f2Fourier h ξ ^ 2 else 0 := by
      rw [← f2Fourier_parseval H]
      have hterm : ∀ ξ : F2Vec n,
          f2Fourier H ξ ^ 2 =
            (2 : ℝ) ^ (2 * d) *
              (if ξ ∈ Submodule.euclideanDual U then f2Fourier h ξ ^ 2 else 0) := by
        intro ξ
        dsimp only [H]
        rw [f2Fourier_f2Conv, f2Fourier_indicator_submodule U ξ, mem_grFinset.mp hU]
        split_ifs with hξ
        · rw [mul_pow, ← pow_mul, mul_comm d 2, mul_comm]
        · simp
      simp_rw [hterm, ← Finset.mul_sum]
    have hinv_eq :
        ((2 : ℝ) ^ (2 * d))⁻¹ * ∑ x : F2Vec n, H x ^ 2 =
          ((2 : ℝ) ^ n)⁻¹ *
            ∑ ξ : F2Vec n, if ξ ∈ Submodule.euclideanDual U then f2Fourier h ξ ^ 2 else 0 := by
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h2d : (2 : ℝ) ^ (2 * d) ≠ 0 := by positivity
      have hmul := congrArg (fun t : ℝ ↦ ((2 : ℝ) ^ n * (2 : ℝ) ^ (2 * d))⁻¹ * t) hparseval_U
      field_simp [h2n, h2d] at hmul ⊢
      linarith
    linarith [hsum_pt, hinv_eq]
  have hswap :
      (∑ U ∈ grFinset n d,
          ∑ ξ : F2Vec n, if ξ ∈ Submodule.euclideanDual U then f2Fourier h ξ ^ 2 else 0) =
        ∑ ξ : F2Vec n,
          f2Fourier h ξ ^ 2 *
            (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_congr_decidable, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  have hsum_aff :
      ((affFinset n d).card : ℝ) * flatStat n d (2 ^ (d - 1)) A =
        ((2 : ℝ) ^ d)⁻¹ *
          ∑ U ∈ grFinset n d, ∑ x : F2Vec n,
            if (A.filter (· ∈ AffineSubspace.mk' x U)).card = 2 ^ (d - 1) then (1 : ℝ) else 0 := by
    have haff_pos : (0 : ℝ) < (affFinset n d).card := Nat.cast_pos.mpr (card_affFinset_pos hdn)
    rw [flatStat_eq_div, mul_div_cancel₀ _ haff_pos.ne',
      ← sum_affFinset_eq_div_two_pow n d
        (fun Q ↦ if (A.filter (· ∈ Q)).card = 2 ^ (d - 1) then (1 : ℝ) else 0),
      Finset.sum_boole]
  have hdouble_le :
      ((affFinset n d).card : ℝ) * flatStat n d (2 ^ (d - 1)) A ≤
        ((2 : ℝ) ^ d)⁻¹ *
          ((2 : ℝ) ^ n * ((grFinset n d).card : ℝ) -
            ((2 : ℝ) ^ n)⁻¹ *
              ∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
                (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ)) := by
    rw [hsum_aff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ U ∈ grFinset n d, ∑ x : F2Vec n,
            (if (A.filter (· ∈ AffineSubspace.mk' x U)).card = 2 ^ (d - 1) then (1 : ℝ) else 0)
        ≤ ∑ U ∈ grFinset n d, ((2 : ℝ) ^ n - ((2 : ℝ) ^ n)⁻¹ *
            ∑ ξ : F2Vec n, if ξ ∈ Submodule.euclideanDual U then f2Fourier h ξ ^ 2 else 0) :=
          Finset.sum_le_sum fun U hU ↦ hU_bound U hU
      _ = (2 : ℝ) ^ n * ((grFinset n d).card : ℝ) - ((2 : ℝ) ^ n)⁻¹ *
            ∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
              (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, ← Finset.mul_sum,
            hswap]
  have haff_pos : (0 : ℝ) < (affFinset n d).card := Nat.cast_pos.mpr (card_affFinset_pos hdn)
  have hgr_pos : (0 : ℝ) < (grFinset n d).card := Nat.cast_pos.mpr (card_grFinset_pos hdn)
  have haff_eq : ((affFinset n d).card : ℝ) = (2 : ℝ) ^ (n - d) * ((grFinset n d).card : ℝ) := by
    rw [card_affFinset, card_grFinset]
    push_cast
    rfl
  have hgoal_le :
      flatStat n d (2 ^ (d - 1)) A * ((affFinset n d).card : ℝ) ≤
        (1 - ((2 : ℝ) ^ (2 * n))⁻¹ *
          ((∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
            (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ)) /
              ((grFinset n d).card : ℝ))) * ((affFinset n d).card : ℝ) := by
    let S : ℝ := ∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
      (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ)
    let G : ℝ := ((grFinset n d).card : ℝ)
    change flatStat n d (2 ^ (d - 1)) A * ((affFinset n d).card : ℝ) ≤
      (1 - ((2 : ℝ) ^ (2 * n))⁻¹ * (S / G)) * ((affFinset n d).card : ℝ)
    rw [mul_comm (flatStat n d (2 ^ (d - 1)) A)]
    refine hdouble_le.trans_eq ?_
    change ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ n * G - ((2 : ℝ) ^ n)⁻¹ * S) =
      (1 - ((2 : ℝ) ^ (2 * n))⁻¹ * (S / G)) * ((affFinset n d).card : ℝ)
    rw [haff_eq]
    change ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ n * G - ((2 : ℝ) ^ n)⁻¹ * S) =
      (1 - ((2 : ℝ) ^ (2 * n))⁻¹ * (S / G)) * ((2 : ℝ) ^ (n - d) * G)
    have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h22n_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    have hpow1 : (2 : ℝ) ^ d * (2 : ℝ) ^ (n - d) = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hdn]
    have hpow2 : (2 : ℝ) ^ d * (2 : ℝ) ^ n * (2 : ℝ) ^ (n - d) = (2 : ℝ) ^ (2 * n) := by
      rw [mul_assoc, mul_comm ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n - d)), ← mul_assoc, hpow1,
        ← pow_add, show n + n = 2 * n by omega]
    have hcoeff :
        ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (2 * n))⁻¹ * (2 : ℝ) ^ (n - d) := by
      field_simp [h2d_ne, h2n_ne, h22n_ne]
      rw [← hpow2]
    rw [mul_sub, sub_mul]
    congr 1
    · calc ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ n * G)
          = ((2 : ℝ) ^ d)⁻¹ * (((2 : ℝ) ^ d * (2 : ℝ) ^ (n - d)) * G) := by rw [hpow1]
        _ = (((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ d) * ((2 : ℝ) ^ (n - d) * G) := by ring
        _ = 1 * ((2 : ℝ) ^ (n - d) * G) := by rw [inv_mul_cancel₀ h2d_ne]
    · calc ((2 : ℝ) ^ d)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * S)
          = (((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ n)⁻¹) * S := by ring
        _ = (((2 : ℝ) ^ (2 * n))⁻¹ * (2 : ℝ) ^ (n - d)) * S := by rw [hcoeff]
        _ = (((2 : ℝ) ^ (2 * n))⁻¹ * (2 : ℝ) ^ (n - d)) * ((S / G) * G) := by
            rw [div_mul_cancel₀ S hgr_pos.ne']
        _ = ((2 : ℝ) ^ (2 * n))⁻¹ * (S / G) * ((2 : ℝ) ^ (n - d) * G) := by ring
  exact le_of_mul_le_mul_right hgoal_le haff_pos

private lemma parseval_pm_one {n : ℕ} (A : Finset (F2Vec n)) :
    ∑ ξ : F2Vec n, f2Fourier (fun x ↦ if x ∈ A then (-1 : ℝ) else 1) ξ ^ 2 =
      (2 : ℝ) ^ (2 * n) := by
  let h : F2Vec n → ℝ := fun x ↦ if x ∈ A then -1 else 1
  rw [f2Fourier_parseval h]
  have hsq : ∑ x : F2Vec n, h x ^ 2 = (2 : ℝ) ^ n := by
    have h1 : ∀ x : F2Vec n, h x ^ 2 = 1 := fun x ↦ by
      dsimp only [h]
      split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_const, Finset.card_univ, card_f2Vec, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [hsq, ← pow_add, show n + n = 2 * n by omega]

/-- Second-moment Fourier upper bound for half-intersection: for `1 ≤ d ≤ n` and any subset
`A : Finset (F2Vec n)`,
`flatStat n d (2 ^ (d - 1)) A ≤ 1 - qBinom 2 (n - 1) d / qBinom 2 n d`. -/
theorem flatStat_two_pow_sub_one_le {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (A : Finset (F2Vec n)) :
    flatStat n d (2 ^ (d - 1)) A ≤
      1 - ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((qBinom 2 n d : ℕ) : ℝ) := by
  classical
  let h : F2Vec n → ℝ := fun x ↦ if x ∈ A then -1 else 1
  have hbound := flatStat_two_pow_sub_one_fourier_bound hd1 hdn A
  have hsum_ge :
      (2 : ℝ) ^ (2 * n) * ((qBinom 2 (n - 1) d : ℕ) : ℝ) ≤
        ∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
          (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ) := by
    calc (2 : ℝ) ^ (2 * n) * ((qBinom 2 (n - 1) d : ℕ) : ℝ)
        = (∑ ξ : F2Vec n, f2Fourier h ξ ^ 2) * ((qBinom 2 (n - 1) d : ℕ) : ℝ) := by
          rw [parseval_pm_one A]
      _ = ∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 * ((qBinom 2 (n - 1) d : ℕ) : ℝ) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
            (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ) := by
          refine Finset.sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact_mod_cast qBinom_two_sub_one_le_card_grFinset_mem_euclideanDual n d ξ
  have hgr_pos : (0 : ℝ) < (grFinset n d).card := Nat.cast_pos.mpr (card_grFinset_pos hdn)
  have h22n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hdiv_ge :
      ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((qBinom 2 n d : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ (2 * n))⁻¹ *
          ((∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
            (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ)) /
              ((grFinset n d).card : ℝ)) := by
    rw [← card_grFinset n d]
    calc ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((grFinset n d).card : ℝ)
        = ((2 : ℝ) ^ (2 * n))⁻¹ *
            (((2 : ℝ) ^ (2 * n) * ((qBinom 2 (n - 1) d : ℕ) : ℝ)) /
              ((grFinset n d).card : ℝ)) := by
          rw [mul_div_assoc', ← mul_assoc, inv_mul_cancel₀ h22n_pos.ne', one_mul]
      _ ≤ ((2 : ℝ) ^ (2 * n))⁻¹ *
            ((∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
              (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ)) /
                ((grFinset n d).card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h22n_pos.le)
          exact div_le_div_of_nonneg_right hsum_ge hgr_pos.le
  linarith [hbound, hdiv_ge]

/-- Exact finite-dimensional extremal fraction for `s = 2 ^ (d - 1)`: for `1 ≤ d ≤ n`,
`maxFlatStat n d (2 ^ (d - 1)) = 1 - qBinom 2 (n - 1) d / qBinom 2 n d`. -/
theorem maxFlatStat_two_pow_sub_one {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    maxFlatStat n d (2 ^ (d - 1)) =
      1 - ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((qBinom 2 n d : ℕ) : ℝ) := by
  refine le_antisymm ?_ ?_
  · exact maxFlatStat_le_iff.mpr fun A ↦ flatStat_two_pow_sub_one_le hd1 hdn A
  · rw [← flatStat_evenWeightHyperplane hd1 hdn]
    exact flatStat_le_maxFlatStat n d (2 ^ (d - 1)) (evenWeightHyperplane n)

/-- Exact asymptotic half-intersection statistic: for every `d ≥ 1`,
`flatLimit d (2 ^ (d - 1)) = 1 - 2 ^ (-d)`. -/
theorem flatLimit_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) :
    flatLimit d (2 ^ (d - 1)) = 1 - (2 : ℝ) ^ (-(d : ℤ)) := by
  have hlim :
      Tendsto (fun n ↦ 1 - ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((qBinom 2 n d : ℕ) : ℝ))
        atTop (𝓝 (1 - (2 : ℝ) ^ (-(d : ℤ)))) :=
    tendsto_const_nhds.sub (tendsto_qBinom_two_sub_one_div d)
  have hcongr :
      Tendsto (fun n ↦ maxFlatStat n d (2 ^ (d - 1)))
        atTop (𝓝 (1 - (2 : ℝ) ^ (-(d : ℤ)))) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop d] with n hn
    exact (maxFlatStat_two_pow_sub_one hd hn).symm
  exact tendsto_nhds_unique (tendsto_maxFlatStat d (2 ^ (d - 1))) hcongr

/-- Strict inequality for non-balanced sets: when `1 ≤ d ≤ n` and `A.card ≠ 2 ^ (n - 1)`,
`flatStat n d (2 ^ (d - 1)) A < 1 - qBinom 2 (n - 1) d / qBinom 2 n d`. -/
theorem flatStat_two_pow_sub_one_lt_of_card_ne {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {A : Finset (F2Vec n)} (hcard : A.card ≠ 2 ^ (n - 1)) :
    flatStat n d (2 ^ (d - 1)) A <
      1 - ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((qBinom 2 n d : ℕ) : ℝ) := by
  classical
  let h : F2Vec n → ℝ := fun x ↦ if x ∈ A then -1 else 1
  have hbound := flatStat_two_pow_sub_one_fourier_bound hd1 hdn A
  have hf0_eq : f2Fourier h 0 = (2 : ℝ) ^ n - 2 * (A.card : ℝ) := by
    rw [f2Fourier_eval_zero]
    have hpt : ∀ x : F2Vec n, h x = 1 - 2 * (if x ∈ A then (1 : ℝ) else 0) := fun x ↦ by
      dsimp only [h]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_f2Vec,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_pow, Nat.cast_ofNat]
    have hfilt : (Finset.univ.filter (· ∈ A)).card = A.card := by
      congr 1; ext x; simp
    rw [hfilt]
  have hf0_ne : f2Fourier h 0 ≠ 0 := by
    rw [hf0_eq]
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    intro heq
    apply hcard
    have hreal : (A.card : ℝ) = ((2 ^ (n - 1) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_injective hreal
  have hf0_sq_pos : 0 < f2Fourier h 0 ^ 2 := sq_pos_of_ne_zero hf0_ne
  have hq_lt : qBinom 2 (n - 1) d < qBinom 2 n d := by
    have hmul := qBinom_two_sub_one_mul_eq n d
    have h2nd_lt : 2 ^ (n - d) < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have h2nd_ge : 1 ≤ 2 ^ (n - d) := Nat.one_le_pow (n - d) 2 (by decide)
    have h2n_ge : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    have hfac_lt : 2 ^ (n - d) - 1 < 2 ^ n - 1 := by omega
    have hq_pos_nat : 0 < qBinom 2 n d := Nat.qBinom_pos 2 hdn
    have hprod_lt : qBinom 2 (n - 1) d * (2 ^ n - 1) < qBinom 2 n d * (2 ^ n - 1) := by
      rw [hmul]
      exact Nat.mul_lt_mul_of_pos_left hfac_lt hq_pos_nat
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hc0_eq :
      ((grFinset n d).filter (fun U ↦ (0 : F2Vec n) ∈ Submodule.euclideanDual U)).card =
        qBinom 2 n d := by
    have hfilt :
        (grFinset n d).filter (fun U ↦ (0 : F2Vec n) ∈ Submodule.euclideanDual U) =
          grFinset n d := by
      ext U
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun _ ↦ Submodule.zero_mem _
    rw [hfilt, card_grFinset]
  have h0_lt :
      f2Fourier h 0 ^ 2 * ((qBinom 2 (n - 1) d : ℕ) : ℝ) <
        f2Fourier h 0 ^ 2 *
          (((grFinset n d).filter
            (fun U ↦ (0 : F2Vec n) ∈ Submodule.euclideanDual U)).card : ℝ) := by
    rw [hc0_eq]
    refine mul_lt_mul_of_pos_left ?_ hf0_sq_pos
    exact_mod_cast hq_lt
  have hrest_le :
      ∑ ξ ∈ (Finset.univ : Finset (F2Vec n)).erase 0,
          f2Fourier h ξ ^ 2 * ((qBinom 2 (n - 1) d : ℕ) : ℝ) ≤
        ∑ ξ ∈ (Finset.univ : Finset (F2Vec n)).erase 0,
          f2Fourier h ξ ^ 2 *
            (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ) := by
    refine Finset.sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact_mod_cast qBinom_two_sub_one_le_card_grFinset_mem_euclideanDual n d ξ
  have hsum_lt :
      (2 : ℝ) ^ (2 * n) * ((qBinom 2 (n - 1) d : ℕ) : ℝ) <
        ∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
          (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ) := by
    calc (2 : ℝ) ^ (2 * n) * ((qBinom 2 (n - 1) d : ℕ) : ℝ)
        = (∑ ξ : F2Vec n, f2Fourier h ξ ^ 2) * ((qBinom 2 (n - 1) d : ℕ) : ℝ) := by
          rw [parseval_pm_one A]
      _ = ∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 * ((qBinom 2 (n - 1) d : ℕ) : ℝ) := by
          rw [Finset.sum_mul]
      _ = f2Fourier h 0 ^ 2 * ((qBinom 2 (n - 1) d : ℕ) : ℝ) +
            ∑ ξ ∈ (Finset.univ : Finset (F2Vec n)).erase 0,
              f2Fourier h ξ ^ 2 * ((qBinom 2 (n - 1) d : ℕ) : ℝ) := by
          rw [← Finset.add_sum_erase (Finset.univ : Finset (F2Vec n))
            (fun ξ ↦ f2Fourier h ξ ^ 2 * ((qBinom 2 (n - 1) d : ℕ) : ℝ)) (Finset.mem_univ 0)]
      _ < f2Fourier h 0 ^ 2 *
              (((grFinset n d).filter
                (fun U ↦ (0 : F2Vec n) ∈ Submodule.euclideanDual U)).card : ℝ) +
            ∑ ξ ∈ (Finset.univ : Finset (F2Vec n)).erase 0,
              f2Fourier h ξ ^ 2 *
                (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ) :=
          add_lt_add_of_lt_of_le h0_lt hrest_le
      _ = ∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
            (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ) := by
          rw [Finset.add_sum_erase (Finset.univ : Finset (F2Vec n))
            (fun ξ ↦ f2Fourier h ξ ^ 2 *
              (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ))
            (Finset.mem_univ 0)]
  have hgr_pos : (0 : ℝ) < (grFinset n d).card := Nat.cast_pos.mpr (card_grFinset_pos hdn)
  have h22n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hdiv_lt :
      ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((qBinom 2 n d : ℕ) : ℝ) <
        ((2 : ℝ) ^ (2 * n))⁻¹ *
          ((∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
            (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ)) /
              ((grFinset n d).card : ℝ)) := by
    rw [← card_grFinset n d]
    calc ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((grFinset n d).card : ℝ)
        = ((2 : ℝ) ^ (2 * n))⁻¹ *
            (((2 : ℝ) ^ (2 * n) * ((qBinom 2 (n - 1) d : ℕ) : ℝ)) /
              ((grFinset n d).card : ℝ)) := by
          rw [mul_div_assoc', ← mul_assoc, inv_mul_cancel₀ h22n_pos.ne', one_mul]
      _ < ((2 : ℝ) ^ (2 * n))⁻¹ *
            ((∑ ξ : F2Vec n, f2Fourier h ξ ^ 2 *
              (((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card : ℝ)) /
                ((grFinset n d).card : ℝ)) := by
          refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr h22n_pos)
          exact div_lt_div_of_pos_right hsum_lt hgr_pos
  linarith [hbound, hdiv_lt]

end FourierUpperBound

end Papers.arxiv_2604_13402
