module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_06082.Colorings
public import Papers.arxiv_2607_06082.LowerBound

import Papers.arxiv_2607_06082.ExtremalBounds

/-!
# Complete-Hypergraph Averaging Lower Bound and Corollary 5

This module formalizes the lower-bound results on star and acyclic chromatic numbers from
Section 2 of Özkahya and Sarıyerli,
*"Star Coloring of Hypergraphs"* (`arXiv:2607.06082v1`):

1. **Complete-hypergraph averaging lower bound**: for $2 \le r$ and $r + 1 \le n$, any star coloring
   of $K_n^r$ (`completeUniform r n`) satisfies $\chi_s(K_n^r) > 2 n / (r + 1)$, yielding
   $$\frac{2(r - 1)}{e(r + 1)} \Delta^{\frac{1}{r - 1}} < \chi_s(K_n^r) \le
     \chi_s^r\left(\binom{n - 1}{r - 1}\right).$$
2. **Balanced-triangle reduction**: for $3 \le r$, every balanced triangle
   of uniformity $r$ is a cycle of length $3$, so
   $\chi_{\{T_r\}}^r(d) \le \chi_a^r(d) \le \chi_s^r(d)$. Applying Theorem 2 to $\{T_r\}$
   yields explicit degree-threshold bounds and
   $$\chi_s^r(d) = \Omega\!\left((d^3 / \ln d)^{\frac{1}{3r - 4}}\right), \qquad
     \chi_a^r(d) = \Omega\!\left((d^3 / \ln d)^{\frac{1}{3r - 4}}\right)$$
   under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_06082.two_mul_div_lt_starChromaticNumber_completeUniform`,
  `Papers.arxiv_2607_06082.exp_bound_lt_starChromaticNumber_completeUniform`,
  `Papers.arxiv_2607_06082.exp_bound_lt_maxStarChromaticNumber_choose`: complete-hypergraph
  averaging lower bounds.
- `Papers.arxiv_2607_06082.IsAcyclicColoring.isFamilyColoring_singleton_balancedTriangle`,
  `Papers.arxiv_2607_06082.maxFamilyChromaticNumber_balancedTriangle_le_maxAcyclic`:
  comparison between `{balancedTriangle r}`-colorings and acyclic colorings.
- `Papers.arxiv_2607_06082.exists_maxAcyclicChromaticNumber_ge_lowerBound`,
  `Papers.arxiv_2607_06082.exists_maxStarChromaticNumber_ge_lowerBound`,
  `Papers.arxiv_2607_06082.maxAcyclicChromaticNumber_isBigO_lowerBound`,
  `Papers.arxiv_2607_06082.maxStarChromaticNumber_isBigO_lowerBound`,
  `Papers.arxiv_2607_06082.maxStarAndAcyclicChromaticNumber_isBigO_lowerBound`: asymptotic lower
  bounds.

## Source correspondence

- Section 2 (`submission_arxiv2026.tex:152-156`):
  `two_mul_div_lt_starChromaticNumber_completeUniform`,
  `exp_bound_lt_starChromaticNumber_completeUniform`, `exp_bound_lt_maxStarChromaticNumber_choose`.
- Corollary 5 (`submission_arxiv2026.tex:160-165`, Sec. 2):
  `maxAcyclicChromaticNumber_isBigO_lowerBound`, `maxStarChromaticNumber_isBigO_lowerBound`,
  `maxStarAndAcyclicChromaticNumber_isBigO_lowerBound`.

## Formalization Notes

None (Corollary 5 already states $r \ge 3$).
-/

public section

namespace Papers.arxiv_2607_06082

open Asymptotics Hypergraph
open scoped Finset

/-! ### 1. Complete-hypergraph averaging lower bound -/

section CompleteHypergraphLowerBound

/-- Complete-hypergraph averaging lower bound: for `2 ≤ r` and `r + 1 ≤ n`,
`2 * n / (r + 1) < starChromaticNumber (completeUniform r n)`. -/
theorem two_mul_div_lt_starChromaticNumber_completeUniform {r n : ℕ} (hr : 2 ≤ r)
    (hn : r + 1 ≤ n) :
    (2 * (n : ℝ)) / (r + 1 : ℝ) < (starChromaticNumber (completeUniform r n) : ℝ) := by
  classical
  have hne : ∃ k, IsKStarColorable (completeUniform r n) k :=
    ⟨_, isKStarColorable_of_isSubhypergraph_completeUniform hr (IsSubhypergraph.refl _) le_rfl⟩
  set x := starChromaticNumber (completeUniform r n)
  obtain ⟨c, hlt, hc⟩ := (isKStarColorable_def _ _).mp (isKStarColorable_starChromaticNumber hne)
  have hlt' : ∀ v : Fin n, c v < x :=
    fun v ↦ hlt v (completeUniform_vertexSet r n ▸ Set.mem_univ v)
  let Vc : ℕ → Finset (Fin n) := fun i ↦ Finset.univ.filter fun v : Fin n ↦ c v = i
  have hclass_lt : ∀ i : ℕ, #(Vc i) < r := fun i ↦ by
    by_contra! hle
    obtain ⟨e, he_sub, he_card⟩ := Finset.exists_subset_card_eq hle
    have heE : (e : Set (Fin n)) ∈ E(completeUniform r n) :=
      mem_completeUniform_edgeSet_iff.mpr (by rw [Set.ncard_coe_finset, he_card])
    obtain ⟨u, hu, v, hv, huv⟩ :=
      (isProperColoring_def _ c).mp ((isStarColoring_def _ c).mp hc).1 (e : Set (Fin n)) heE
    exact huv
      ((Finset.mem_filter.mp (he_sub hu)).2.trans (Finset.mem_filter.mp (he_sub hv)).2.symm)
  have hpair_le : ∀ i j : ℕ, i ≠ j → #(Vc i) + #(Vc j) ≤ r := fun i j hij ↦ by
    by_contra! hgt
    have hdisj : Disjoint (Vc i) (Vc j) := Finset.disjoint_left.mpr fun v hvi hvj ↦
      hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (s := Vc i ∪ Vc j)
      (by rw [Finset.card_union_of_disjoint hdisj]; omega : r + 1 ≤ _)
    let H' := (completeUniform r n).induce (S : Set (Fin n))
    have herase : ∀ w ∈ S, ((S.erase w : Finset (Fin n)) : Set (Fin n)) ∈ E(H') := fun w hw ↦ by
      rw [mem_induce_edgeSet_iff, mem_completeUniform_edgeSet_iff, Set.ncard_coe_finset,
        Finset.card_erase_of_mem hw, hS_card]
      exact ⟨by omega, Finset.coe_subset.mpr (Finset.erase_subset w S)⟩
    have hconn : H'.IsConnected := by
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
      refine ⟨⟨w₀, completeUniform_vertexSet r n ▸ Set.mem_univ _, hw₀⟩, fun u hu v hv ↦ ?_⟩
      by_cases huv : u = v
      · subst huv; exact VertReachable.refl hu
      · have hpos : 0 < #(S \ {u, v}) := by
          have h2 : ({u, v} : Finset (Fin n)) ⊆ S :=
            Finset.insert_subset hu.2 (Finset.singleton_subset_iff.mpr hv.2)
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h2, Finset.card_pair huv, hS_card]
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        obtain ⟨hwS, hwnot⟩ := Finset.mem_sdiff.mp hw
        exact VertReachable.of_mem_edgeSet (herase w hwS)
          (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h ↦ hwnot (by simp [h]), hu.2⟩))
          (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h ↦ hwnot (by simp [h]), hv.2⟩))
    have hsize : 2 ≤ H'.size := by
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
      have hneE : ((S.erase w₁ : Finset _) : Set (Fin n)) ≠ (S.erase w₂ : Finset _) := fun heq ↦
        (Finset.mem_erase.mp (Finset.mem_coe.mp
          (heq ▸ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw12.symm, hw₂⟩)))).1 rfl
      have hpairE : ({((S.erase w₁ : Finset _) : Set (Fin n)),
          ((S.erase w₂ : Finset _) : Set (Fin n))} : Set (Set (Fin n))) ⊆ E(H') := by
        rintro _ (rfl | rfl) <;> [exact herase w₁ hw₁; exact herase w₂ hw₂]
      rw [size_def, ← Set.ncard_pair hneE]
      exact Set.ncard_le_ncard hpairE (Set.toFinite _)
    have hbi : IsBicolored H' c := by
      have himg : c '' V(H') = {i, j} := by
        ext k
        simp only [H', induce_vertexSet, completeUniform_vertexSet, Set.univ_inter, Set.mem_image,
          Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨v, hvS, hkv⟩ ↦ (Finset.mem_union.mp (hS_sub hvS)).elim
          (fun h ↦ Or.inl (hkv.symm.trans (Finset.mem_filter.mp h).2))
          (fun h ↦ Or.inr (hkv.symm.trans (Finset.mem_filter.mp h).2)), ?_⟩
        rintro (rfl | rfl)
        · by_contra! hno
          have := (Finset.card_le_card fun v hvS ↦ (Finset.mem_union.mp (hS_sub hvS)).resolve_left
            fun h ↦ hno v hvS (Finset.mem_filter.mp h).2).trans_lt (hclass_lt j); omega
        · by_contra! hno
          have := (Finset.card_le_card fun v hvS ↦ (Finset.mem_union.mp (hS_sub hvS)).resolve_right
            fun h ↦ hno v hvS (Finset.mem_filter.mp h).2).trans_lt (hclass_lt i); omega
      exact (isBicolored_def H' c).mpr ⟨Set.toFinite _, by rw [himg, Set.ncard_pair hij]⟩
    obtain ⟨-, -, -, ⟨z, hz⟩⟩ := isStar_iff.mp
      (((isStarColoring_def _ c).mp hc).2 (isSubhypergraph_induce _ _) hconn hsize hbi)
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    have hzS : z ∈ S := Finset.erase_subset w₀ S
      (Finset.mem_coe.mp (Set.mem_iInter₂.mp hz _ (herase w₀ hw₀)))
    exact (Finset.mem_erase.mp (Finset.mem_coe.mp
      (Set.mem_iInter₂.mp hz _ (herase z hzS)))).1 rfl
  have hx2 : 2 ≤ x := by
    by_contra! hx1
    obtain ⟨e, -, he_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by rw [Finset.card_univ, Fintype.card_fin]; omega : r ≤ _)
    obtain ⟨u, -, v, -, huv⟩ := (isProperColoring_def _ c).mp
      ((isStarColoring_def _ c).mp hc).1 (e : Set (Fin n))
      (mem_completeUniform_edgeSet_iff.mpr (by rw [Set.ncard_coe_finset, he_card]))
    have := hlt' u; have := hlt' v; omega
  let R := Finset.range x
  have hsum_n : ∑ i ∈ R, #(Vc i) = n := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := R)
      fun v _ ↦ Finset.mem_range.mpr (hlt' v)
    simpa [Vc, Fintype.card_fin] using h.symm
  have hsum_er : ∑ i ∈ R, ∑ j ∈ R.erase i, (#(Vc i) + #(Vc j)) ≤ x * ((x - 1) * r) := by
    calc ∑ i ∈ R, ∑ j ∈ R.erase i, (#(Vc i) + #(Vc j))
        ≤ ∑ i ∈ R, ((x - 1) * r) := Finset.sum_le_sum fun i hi ↦ by
          calc ∑ j ∈ R.erase i, (#(Vc i) + #(Vc j))
              ≤ ∑ _j ∈ R.erase i, r :=
                Finset.sum_le_sum fun j hj ↦ hpair_le i j (Finset.mem_erase.mp hj).1.symm
            _ = (x - 1) * r := by rw [Finset.sum_const, Finset.card_erase_of_mem hi,
                Finset.card_range, smul_eq_mul]
      _ = x * ((x - 1) * r) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum_eq : ∑ i ∈ R, ∑ j ∈ R.erase i, (#(Vc i) + #(Vc j)) + ∑ i ∈ R, #(Vc i) =
      (x - 1) * n + x * n := by
    rw [← Finset.sum_add_distrib]
    have hstep : ∀ i ∈ R, ∑ j ∈ R.erase i, (#(Vc i) + #(Vc j)) + #(Vc i) =
        (x - 1) * #(Vc i) + n := fun i hi ↦ by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hi,
        Finset.card_range, smul_eq_mul, add_assoc, Finset.sum_erase_add _ _ hi, hsum_n]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_n,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum_eq' : ∑ i ∈ R, ∑ j ∈ R.erase i, (#(Vc i) + #(Vc j)) + n = (x - 1) * n + x * n := by
    simpa only [hsum_n] using hsum_eq
  have h2n : 2 * n ≤ x * r := by
    have hid1 : (x - 1) * n + x * n = (x - 1) * (2 * n) + n := by
      have hxm : x = (x - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      nth_rw 2 [hxm]; ring
    have hid2 : x * ((x - 1) * r) = (x - 1) * (x * r) := by ring
    exact Nat.le_of_mul_le_mul_left (by omega : (x - 1) * (2 * n) ≤ (x - 1) * (x * r)) (by omega)
  have hstrict : 2 * n < x * (r + 1) :=
    lt_of_le_of_lt h2n (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self r) (by omega))
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (r + 1 : ℝ))]
  exact_mod_cast hstrict

/-- Complete-hypergraph degree lower bound on `starChromaticNumber (completeUniform r n)`: for
`2 ≤ r` and `r + 1 ≤ n`,
`2 * (r - 1) / (e * (r + 1)) * Δ^(1 / (r - 1)) < starChromaticNumber (completeUniform r n)`. -/
theorem exp_bound_lt_starChromaticNumber_completeUniform {r n : ℕ} (hr : 2 ≤ r)
    (hn : r + 1 ≤ n) :
    2 * ((r : ℝ) - 1) / (Real.exp 1 * ((r : ℝ) + 1)) *
        ((completeUniform r n).maxDegree : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1)) <
      (starChromaticNumber (completeUniform r n) : ℝ) := by
  let k : ℕ := r - 1
  have hk_real : (k : ℝ) = (r : ℝ) - 1 := by
    simp [k, Nat.cast_sub (show 1 ≤ r by omega)]
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_le : ((completeUniform r n).maxDegree : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
    rw [completeUniform_maxDegree (by omega) (by omega)]
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hinv : (1 : ℝ) / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k / (k : ℝ) ^ k := by
      rw [div_le_div_iff₀ hfact_pos (pow_pos hk_rpos k), one_mul]
      have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul]; simp
      rw [← hexp]
      exact (div_le_iff₀ hfact_pos).mp (Real.pow_div_factorial_le_exp (x := (k : ℝ))
        (Nat.cast_nonneg k) k)
    calc (((n - 1).choose k : ℕ) : ℝ)
        ≤ ((n - 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k (n - 1)
      _ ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n 1)) k)
          hfact_pos.le
      _ = (n : ℝ) ^ k * (1 / (k.factorial : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by rw [div_pow, mul_pow]; ring
  have hrpow : ((completeUniform r n).maxDegree : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤
      Real.exp 1 * (n : ℝ) / (k : ℝ) := by
    calc ((completeUniform r n).maxDegree : ℝ) ^ ((1 : ℝ) / (k : ℝ))
        ≤ ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le (by positivity)
      _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) * (1 / (k : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ = Real.exp 1 * (n : ℝ) / (k : ℝ) := by
          rw [mul_one_div_cancel hk_rpos.ne', Real.rpow_one]
  rw [← hk_real]
  calc 2 * (k : ℝ) / (Real.exp 1 * ((r : ℝ) + 1)) *
        ((completeUniform r n).maxDegree : ℝ) ^ ((1 : ℝ) / (k : ℝ))
      ≤ 2 * (k : ℝ) / (Real.exp 1 * ((r : ℝ) + 1)) * (Real.exp 1 * (n : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = 2 * (n : ℝ) / ((r : ℝ) + 1) := by
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk_rpos.ne', he_ne, hr1]
    _ < (starChromaticNumber (completeUniform r n) : ℝ) :=
        two_mul_div_lt_starChromaticNumber_completeUniform hr hn

/-- Complete-hypergraph lower bound on `maxStarChromaticNumber r d` at binomial degrees
`d = (n - 1).choose (r - 1)` for `2 ≤ r` and `r + 1 ≤ n`. -/
theorem exp_bound_lt_maxStarChromaticNumber_choose {r n : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n) :
    2 * ((r : ℝ) - 1) / (Real.exp 1 * ((r : ℝ) + 1)) *
        (((n - 1).choose (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1)) <
      (maxStarChromaticNumber r ((n - 1).choose (r - 1)) : ℝ) := by
  have hdeg : (completeUniform r n).maxDegree = (n - 1).choose (r - 1) :=
    completeUniform_maxDegree (by omega) (by omega)
  have hlt := exp_bound_lt_starChromaticNumber_completeUniform hr hn
  rw [hdeg] at hlt
  exact hlt.trans_le (Nat.cast_le.mpr
    (hdeg ▸ starChromaticNumber_le_maxStarChromaticNumber hr (IsSubhypergraph.refl _)))

end CompleteHypergraphLowerBound

/-! ### 2. Corollary 5: Lower bounds for star and acyclic colorings -/

section CorollaryLowerBound

/-- For `2 ≤ r`, every acyclic coloring of `H` is a `{balancedTriangle r}`-coloring of `H`, since
every balanced triangle of uniformity `r` is a cycle of length `3`. -/
theorem IsAcyclicColoring.isFamilyColoring_singleton_balancedTriangle {V C : Type*}
    {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r) {c : V → C} (hc : IsAcyclicColoring H c) :
    IsFamilyColoring H {balancedTriangle r} c := by
  obtain ⟨hprop, hcyc⟩ := (isAcyclicColoring_def H c).mp hc
  refine (isFamilyColoring_def H {balancedTriangle r} c).mpr ⟨hprop, ?_⟩
  intro H' hH' ⟨F, hF, ⟨φ⟩⟩
  rw [Set.mem_singleton_iff] at hF
  subst hF
  have hbt : IsBalancedTriangle H' r := (isBalancedTriangle_iff_nonempty_iso hr).mpr ⟨φ⟩
  exact hcyc hH' le_rfl (IsBalancedTriangle.isCycleOfLength_three hbt hr)

/-- For `2 ≤ r` and any subhypergraph `H ⊆ completeUniform r n`,
`familyChromaticNumber H {balancedTriangle r} ≤ acyclicChromaticNumber H`. -/
theorem familyChromaticNumber_balancedTriangle_le_acyclicChromaticNumber {r n : ℕ}
    (hr : 2 ≤ r) {H : Hypergraph (Fin n)} (hsub : H.IsSubhypergraph (completeUniform r n)) :
    familyChromaticNumber H {balancedTriangle r} ≤ acyclicChromaticNumber H := by
  have hne : ∃ k, IsKAcyclicColorable H k :=
    ⟨_, isKAcyclicColorable_of_isSubhypergraph_completeUniform hr hsub le_rfl⟩
  obtain ⟨c, hlt, hc⟩ :=
    (isKAcyclicColorable_def H _).mp (isKAcyclicColorable_acyclicChromaticNumber hne)
  exact familyChromaticNumber_le ((isKFamilyColorable_def H {balancedTriangle r} _).mpr
    ⟨c, hlt, IsAcyclicColoring.isFamilyColoring_singleton_balancedTriangle hr hc⟩)

/-- For `2 ≤ r` and any `d : ℕ`,
`maxFamilyChromaticNumber r {balancedTriangle r} d ≤ maxAcyclicChromaticNumber r d`. -/
theorem maxFamilyChromaticNumber_balancedTriangle_le_maxAcyclic
    {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    maxFamilyChromaticNumber r {balancedTriangle r} d ≤ maxAcyclicChromaticNumber r d := by
  have hℱ : ∀ F ∈ ({balancedTriangle r} : Set (Hypergraph (Fin ((3 * r + 1) / 2)))),
      F.IsConnected ∧ 3 ≤ F.order := by
    rintro F rfl
    exact ⟨isConnected_balancedTriangle hr, by rw [balancedTriangle_order]; omega⟩
  obtain ⟨n, H, hsub, hdeg, heq⟩ := exists_maxFamilyChromaticNumber_eq hr hℱ d
  rw [← heq]
  exact (familyChromaticNumber_balancedTriangle_le_acyclicChromaticNumber hr hsub).trans
    (hdeg ▸ acyclicChromaticNumber_le_maxAcyclicChromaticNumber hr hsub)

/-- Non-asymptotic lower bound on `maxAcyclicChromaticNumber r d` for `3 ≤ r`: for all
sufficiently large `d`,
`(lowerBoundConst r * (d ^ 3 / Real.log d)) ^ (1 / (3 * r - 4)) ≤ maxAcyclicChromaticNumber r d`.
-/
theorem exists_maxAcyclicChromaticNumber_ge_lowerBound {r : ℕ} (hr : 3 ≤ r) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (lowerBoundConst r * ((d : ℝ) ^ 3 / Real.log d)) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)) ≤
        (maxAcyclicChromaticNumber r d : ℝ) := by
  have hr2 : 2 ≤ r := by omega
  obtain ⟨d₀, hd₀⟩ := exists_maxFamilyChromaticNumber_ge_lowerBound hr
    (ℱ := ({balancedTriangle r} : Set _))
    (fun _ hF ↦ hF ▸ isConnected_balancedTriangle hr2)
    (fun _ hF ↦ hF ▸ isUniform_balancedTriangle hr2)
    ⟨balancedTriangle r, Set.mem_singleton _, isBalancedTriangle_balancedTriangle hr2⟩
  refine ⟨d₀, fun d hd ↦ (hd₀ d hd).trans (Nat.cast_le.mpr ?_)⟩
  exact maxFamilyChromaticNumber_balancedTriangle_le_maxAcyclic hr2 d

/-- Non-asymptotic lower bound on `maxStarChromaticNumber r d` for `3 ≤ r`: for all sufficiently
large `d`,
`(lowerBoundConst r * (d ^ 3 / Real.log d)) ^ (1 / (3 * r - 4)) ≤ maxStarChromaticNumber r d`. -/
theorem exists_maxStarChromaticNumber_ge_lowerBound {r : ℕ} (hr : 3 ≤ r) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (lowerBoundConst r * ((d : ℝ) ^ 3 / Real.log d)) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)) ≤
        (maxStarChromaticNumber r d : ℝ) := by
  have hr2 : 2 ≤ r := by omega
  obtain ⟨d₀, hd₀⟩ := exists_maxAcyclicChromaticNumber_ge_lowerBound hr
  refine ⟨d₀, fun d hd ↦ (hd₀ d hd).trans (Nat.cast_le.mpr ?_)⟩
  exact maxAcyclicChromaticNumber_le_maxStarChromaticNumber hr2 d

/-- Asymptotic lower bound on acyclic chromatic number: for `3 ≤ r`,
`((d ^ 3 / Real.log d) ^ (1 / (3 * r - 4))) =O[Filter.atTop] maxAcyclicChromaticNumber r d`. -/
theorem maxAcyclicChromaticNumber_isBigO_lowerBound {r : ℕ} (hr : 3 ≤ r) :
    (fun d : ℕ ↦ ((d : ℝ) ^ 3 / Real.log d) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)))
      =O[Filter.atTop] (fun d : ℕ ↦ (maxAcyclicChromaticNumber r d : ℝ)) := by
  have hr2 : 2 ≤ r := by omega
  have hfam := maxFamilyChromaticNumber_isBigO_lowerBound hr
    (ℱ := ({balancedTriangle r} : Set _))
    (fun _ hF ↦ hF ▸ isConnected_balancedTriangle hr2)
    (fun _ hF ↦ hF ▸ isUniform_balancedTriangle hr2)
    ⟨balancedTriangle r, Set.mem_singleton _, isBalancedTriangle_balancedTriangle hr2⟩
  refine hfam.trans (Asymptotics.isBigO_of_le Filter.atTop fun d ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr
    (maxFamilyChromaticNumber_balancedTriangle_le_maxAcyclic hr2 d)

/-- Asymptotic lower bound on star chromatic number: for `3 ≤ r`,
`((d ^ 3 / Real.log d) ^ (1 / (3 * r - 4))) =O[Filter.atTop] maxStarChromaticNumber r d`. -/
theorem maxStarChromaticNumber_isBigO_lowerBound {r : ℕ} (hr : 3 ≤ r) :
    (fun d : ℕ ↦ ((d : ℝ) ^ 3 / Real.log d) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)))
      =O[Filter.atTop] (fun d : ℕ ↦ (maxStarChromaticNumber r d : ℝ)) := by
  have hr2 : 2 ≤ r := by omega
  refine (maxAcyclicChromaticNumber_isBigO_lowerBound hr).trans
    (Asymptotics.isBigO_of_le Filter.atTop fun d ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (maxAcyclicChromaticNumber_le_maxStarChromaticNumber hr2 d)

/-- Joint asymptotic lower bound on star and acyclic chromatic numbers: for `3 ≤ r`, both
`maxStarChromaticNumber r d` and `maxAcyclicChromaticNumber r d` grow at least on the order of
`((d ^ 3 / Real.log d) ^ (1 / (3 * r - 4)))` as `d → ∞`. -/
theorem maxStarAndAcyclicChromaticNumber_isBigO_lowerBound {r : ℕ} (hr : 3 ≤ r) :
    ((fun d : ℕ ↦ ((d : ℝ) ^ 3 / Real.log d) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)))
        =O[Filter.atTop] (fun d : ℕ ↦ (maxStarChromaticNumber r d : ℝ))) ∧
      ((fun d : ℕ ↦ ((d : ℝ) ^ 3 / Real.log d) ^ ((1 : ℝ) / (3 * (r : ℝ) - 4)))
        =O[Filter.atTop] (fun d : ℕ ↦ (maxAcyclicChromaticNumber r d : ℝ))) :=
  ⟨maxStarChromaticNumber_isBigO_lowerBound hr, maxAcyclicChromaticNumber_isBigO_lowerBound hr⟩

end CorollaryLowerBound

end Papers.arxiv_2607_06082
