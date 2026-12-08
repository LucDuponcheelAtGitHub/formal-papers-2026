/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sharp Lower Bounds for Quasi-Banach Finite Sequence-Space Gelfand Widths

This module proves the sharp lower bound of the Foucart–Pajor–Rauhut–Ullrich (2010)
finite-dimensional Gelfand-width theorem for `id : ℓ_p^N(𝕜) → ℓ_q^N(𝕜)` across the full
quasi-Banach range `0 < p ≤ 1`, `p < q ≤ 2` over any `[RCLike 𝕜]` field (`ℝ` or `ℂ`), completely
under standard Lean axioms.

The proof combines a greedy Gilbert–Varshamov packing of $s$-sparse subsets of `Fin N`, volumetric
pigeonhole on the projected quasi-ball intersection `Q(B_p^N ∩ r B_q^N)` via Lebesgue measure
scaling, the universal Hölder lower bound, and `RCLike`-to-real subspace restriction.

## Main results

* `PaperLib.NormedSpace.lpFin_fpru_lower_bound`: sharp lower bound for `0 < p ≤ 1`, `p < q ≤ 2`.

## References

* S. Foucart, A. Pajor, H. Rauhut, and T. Ullrich, *The Gelfand widths of $\ell_p$-balls for
  $0 < p \le 1$* (2010), J. Complexity 26(6), 629–640, Theorem 1.1,
  doi:10.1016/j.jco.2010.04.004.
* A. Yu. Garnaev and E. D. Gluskin, *The widths of a Euclidean ball* (1984), Dokl. Akad. Nauk
  SSSR 277(5), 1048–1052 / Soviet Math. Dokl. 30 (1984), 200–204.
* B. S. Kashin, *Diameters of some finite-dimensional sets and classes of smooth functions*
  (1977), Izv. Akad. Nauk SSSR Ser. Mat. 41, 334–351 / Math. USSR-Izv. 11 (1977), 317–333.
-/

public section

noncomputable section

open Real MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators Pointwise

universe u

namespace PaperLib.NormedSpace

/-! ### 1. Quasi-Banach Finite `ℓ_p` Helpers and Elementary Binomial Bounds -/

section QuasiLpHelpers

private lemma quasiLp_norm_eq_sum_rpow {𝕜 : Type u} [RCLike 𝕜] {N : ℕ} {p : ℝ}
    (hp0 : 0 < p) (x : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)) :
    ‖x‖ = (∑ i : Fin N, ‖x i‖ ^ p) ^ (1 / p) := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [lp.norm_eq_tsum_rpow (by rw [hp_toReal]; exact hp0) x, tsum_fintype, hp_toReal]

private lemma rpow_add_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hp0.ne']
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
      have hle : a / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
      simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ha hab_pos.le) hle hp0.le hp1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
      have hle : b / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
      simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hb hab_pos.le) hle hp0.le hp1
    have hsum : 1 ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
      have hdiv : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
      linarith
    rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hab_pos p)] at hsum
    simpa using hsum


private lemma finset_sum_rpow_le_card_mul_rpow {ι : Type*} (s : Finset ι)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    (∑ i ∈ s, a i ^ r) ^ (1 / r) ≤
      (s.card : ℝ) ^ (1 / r - 1 / t) * (∑ i ∈ s, a i ^ t) ^ (1 / t) := by
  have ht : 0 < t := hr.trans_le hrt
  rcases eq_or_lt_of_le hrt with rfl | hlt
  · simp [sub_self, Real.rpow_zero]
  · set u := t / r
    have hu : 1 < u := (one_lt_div hr).mpr hlt
    set v := u / (u - 1)
    have hconj : u.HolderConjugate v := Real.holderConjugate_iff.mpr ⟨hu, by
      dsimp [v]; field_simp [(sub_pos.mpr hu).ne']; ring⟩
    have hholder := Real.inner_le_Lp_mul_Lq s (fun i ↦ a i ^ r) (fun _ ↦ (1 : ℝ)) hconj
    have hsum_le : ∑ i ∈ s, a i ^ r ≤
        (∑ i ∈ s, a i ^ t) ^ (1 / u) * (s.card : ℝ) ^ (1 / v) := by
      calc ∑ i ∈ s, a i ^ r
          = ∑ i ∈ s, a i ^ r * 1 := by simp
        _ ≤ (∑ i ∈ s, |a i ^ r| ^ u) ^ (1 / u) *
              (∑ _ ∈ s, |(1 : ℝ)| ^ v) ^ (1 / v) := hholder
        _ = (∑ i ∈ s, a i ^ t) ^ (1 / u) * (s.card : ℝ) ^ (1 / v) := by
            congr 1
            · congr 1
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [abs_of_nonneg (Real.rpow_nonneg (ha i hi) _), ← Real.rpow_mul (ha i hi)]
              congr 1; dsimp [u]; field_simp [hr.ne']
            · simp
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _) hsum_le
      (one_div_nonneg.mpr hr.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦
        Real.rpow_nonneg (ha i hi) _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _),
      ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
    have he1 : (1 / u) * (1 / r) = 1 / t := by dsimp [u]; field_simp [hr.ne', ht.ne']
    have he2 : (1 / v) * (1 / r) = 1 / r - 1 / t := by
      dsimp [v, u]; field_simp [hr.ne', ht.ne', (sub_pos.mpr hlt).ne']
    rw [he1, he2, mul_comm] at hpow
    exact hpow


/-- Upper binomial bound: `(N.choose s : ℝ) ≤ (e * N / s) ^ s` for `1 ≤ s`. -/
private lemma nat_choose_le_exp_div_pow {N s : ℕ} (hs : 1 ≤ s) :
    (N.choose s : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hdesc : (s.factorial : ℝ) * (N.choose s : ℝ) ≤ (N : ℝ) ^ s := by
    have hnat : s.factorial * N.choose s = N.descFactorial s :=
      (Nat.descFactorial_eq_factorial_mul_choose N s).symm
    have hle : N.descFactorial s ≤ N ^ s := Nat.descFactorial_le_pow N s
    have hnat' : s.factorial * N.choose s ≤ N ^ s := hnat.le.trans hle
    exact_mod_cast hnat'
  have hfact_lb : ((s : ℝ) / Real.exp 1) ^ s ≤ (s.factorial : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hs_pos.le (s + 1)
    have hsingle : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp (s : ℝ) :=
      (Finset.single_le_sum (f := fun k ↦ (s : ℝ) ^ k / (k.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self s))).trans hsum
    have hfact_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
    rw [div_le_iff₀ hfact_pos] at hsingle
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hpow_pos : (0 : ℝ) < ((s : ℝ) / Real.exp 1) ^ s := by positivity
  have h1 : ((s : ℝ) / Real.exp 1) ^ s * (N.choose s : ℝ) ≤ (N : ℝ) ^ s :=
    (mul_le_mul_of_nonneg_right hfact_lb (Nat.cast_nonneg _)).trans hdesc
  have h2 : (N.choose s : ℝ) ≤ (N : ℝ) ^ s / ((s : ℝ) / Real.exp 1) ^ s :=
    (le_div_iff₀' hpow_pos).mpr h1
  refine h2.trans_eq ?_
  rw [← div_pow]
  congr 1
  field_simp [hs_pos.ne', (Real.exp_pos 1).ne']

/-- Lower binomial bound: `(N : ℝ) ^ s ≤ (s : ℝ) ^ s * (N.choose s : ℝ)` for `s ≤ N`. -/
private lemma nat_pow_le_choose_mul_pow {N s : ℕ} (hsN : s ≤ N) :
    (N : ℝ) ^ s ≤ (s : ℝ) ^ s * (N.choose s : ℝ) := by
  have hnat : N ^ s * s.factorial ≤ s ^ s * (s.factorial * N.choose s) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose N s]
    have hprod_desc : N.descFactorial s = ∏ k ∈ Finset.range s, (N - k) :=
      Nat.descFactorial_eq_prod_range N s
    have hprod_fact : s.factorial = ∏ k ∈ Finset.range s, (s - k) := by
      have h1 : s.descFactorial s = s.factorial := Nat.descFactorial_self s
      rw [← h1, Nat.descFactorial_eq_prod_range]
    have hNpow : N ^ s = ∏ _k ∈ Finset.range s, N := by simp
    have hspow : s ^ s = ∏ _k ∈ Finset.range s, s := by simp
    rw [hprod_desc, hprod_fact, hNpow, hspow,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun k hk ↦ ?_
    have hks : k < s := Finset.mem_range.mp hk
    have hkN : k ≤ N := hks.le.trans hsN
    zify [hks.le, hkN]
    nlinarith [show (k : ℤ) ≥ 0 by omega, show (s : ℤ) ≤ (N : ℤ) by omega]
  have hnat' : N ^ s ≤ s ^ s * N.choose s := by
    have h1 : N ^ s * s.factorial ≤ (s ^ s * N.choose s) * s.factorial := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hnat
    exact Nat.le_of_mul_le_mul_right h1 (Nat.factorial_pos s)
  exact_mod_cast hnat'

end QuasiLpHelpers


/-! ### 2. Lower Bound: Sparse Greedy Packing + Volumetric Pigeonhole -/

section FpruLower

/-- Abstract greedy packing on a finite set with a symmetric reflexive proximity relation. -/
private lemma exists_greedy_packing {α : Type*} (S : Finset α)
    (close : α → α → Prop) [DecidableRel close]
    (hrefl : ∀ x ∈ S, close x x) (hsym : ∀ x ∈ S, ∀ y ∈ S, close x y → close y x)
    (M : ℕ) (hM : ∀ x ∈ S, (S.filter (close x)).card ≤ M) :
    ∃ X ⊆ S, (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ close x y) ∧ S.card ≤ X.card * M := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp [← hn]⟩
    · let S' := S.filter (fun y ↦ ¬ close x₀ y)
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
      have hx₀_not : x₀ ∉ S' := by
        simp [S', hrefl x₀ hx₀]
      have hcard_lt : S'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hS'_sub, fun h ↦ hx₀_not (h ▸ hx₀)⟩)
      have hM' : ∀ x ∈ S', (S'.filter (close x)).card ≤ M := fun x hx ↦
        (Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub)).trans (hM x (hS'_sub hx))
      obtain ⟨X', hX'sub, hX'sep, hX'card⟩ := ih S'.card hcard_lt S'
        (fun x hx ↦ hrefl x (hS'_sub hx))
        (fun x hx y hy ↦ hsym x (hS'_sub hx) y (hS'_sub hy)) hM' rfl
      refine ⟨insert x₀ X', Finset.insert_subset hx₀ (hX'sub.trans hS'_sub), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.mp (hX'sub hy')).2
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · intro hcl
            exact (Finset.mem_filter.mp (hX'sub hx')).2 (hsym x (hS'_sub (hX'sub hx')) y hx₀ hcl)
          · exact hX'sep x hx' y hy' hxy
      · have hx₀_notX' : x₀ ∉ X' := fun h ↦ hx₀_not (hX'sub h)
        have hsplit : S.card = (S.filter (close x₀)).card + S'.card := by
          simpa [S'] using
            (Finset.card_filter_add_card_filter_not (s := S) (p := close x₀)).symm
        rw [Finset.card_insert_of_notMem hx₀_notX', Nat.add_mul, one_mul]
        have hMx₀ := hM x₀ hx₀
        omega

/-- Monotonicity of `x ↦ x * log (e * N / x)` on `(0, N]`. -/
private lemma mul_log_exp_div_mono {N x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyN : y ≤ N) :
    x * Real.log (Real.exp 1 * N / x) ≤ y * Real.log (Real.exp 1 * N / y) := by
  have hy : 0 < y := hx.trans_le hxy
  have hN : 0 < N := hy.trans_le hyN
  have hlog_split : Real.log (Real.exp 1 * N / x) =
      Real.log (Real.exp 1 * N / y) + Real.log (y / x) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hx.ne', hy.ne']
  have hlog_y : Real.log (Real.exp 1 * N / y) = 1 + Real.log (N / y) := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hlog_Ny : 0 ≤ Real.log (N / y) := Real.log_nonneg ((one_le_div hy).mpr hyN)
  have hlog_yx : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have hxlog_yx : x * Real.log (y / x) ≤ y - x := by
    have h1 := mul_le_mul_of_nonneg_left hlog_yx hx.le
    have h2 : x * (y / x - 1) = y - x := by field_simp [hx.ne']
    linarith
  have hterm : 0 ≤ (y - x) * Real.log (N / y) := mul_nonneg (sub_nonneg.mpr hxy) hlog_Ny
  rw [hlog_split, hlog_y]
  nlinarith

/-- Gilbert–Varshamov packing of `s`-sparse subsets of `Fin N` (`2 ≤ s ≤ N`) with pairwise
symmetric difference `≥ s` and cardinality `≥ (N / (8 * e * s)) ^ (s / 2)`. -/
private lemma exists_sparse_subset_packing {N s : ℕ} (hs2 : 2 ≤ s) (hsN : s ≤ N) :
    ∃ X : Finset (Finset (Fin N)),
      (∀ S ∈ X, S.card = s) ∧
      (∀ S ∈ X, ∀ T ∈ X, S ≠ T → s ≤ (symmDiff S T).card) ∧
      ((N : ℝ) / (8 * Real.exp 1 * (s : ℝ))) ^ ((s : ℝ) / 2) ≤ (X.card : ℝ) := by
  let U := (Finset.univ : Finset (Fin N)).powersetCard s
  let r : ℕ := s / 2 + 1
  have hr_le : r ≤ s := by omega
  let close : Finset (Fin N) → Finset (Fin N) → Prop := fun S T ↦ r ≤ (S ∩ T).card
  have hM : ∀ S ∈ U, (U.filter (close S)).card ≤ 2 ^ s * N.choose (s - r) := by
    intro S hS
    have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
    let dom := (S.powersetCard r) ×ˢ ((Finset.univ : Finset (Fin N)).powersetCard (s - r))
    have hsub : U.filter (close S) ⊆ dom.image (fun p ↦ p.1 ∪ p.2) := by
      intro T hT
      obtain ⟨hTU, hcl⟩ := Finset.mem_filter.mp hT
      have hTcard : T.card = s := (Finset.mem_powersetCard.mp hTU).2
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcl
      have hAS : A ⊆ S := hAsub.trans Finset.inter_subset_left
      have hAT : A ⊆ T := hAsub.trans Finset.inter_subset_right
      refine Finset.mem_image.mpr ⟨(A, T \ A), ?_, Finset.union_sdiff_of_subset hAT⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hAS, hAcard⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
      rw [Finset.card_sdiff_of_subset hAT, hTcard, hAcard]
    calc (U.filter (close S)).card
        ≤ (dom.image (fun p ↦ p.1 ∪ p.2)).card := Finset.card_le_card hsub
      _ ≤ dom.card := Finset.card_image_le
      _ = s.choose r * N.choose (s - r) := by
          simp [dom, Finset.card_product, Finset.card_powersetCard, hScard, Fintype.card_fin]
      _ ≤ 2 ^ s * N.choose (s - r) :=
          Nat.mul_le_mul_right _ (Nat.choose_le_two_pow s r)
  obtain ⟨X, hXsub, hXsep, hXcard⟩ := exists_greedy_packing U close
    (fun S hS ↦ by
      simp only [close, Finset.inter_self, (Finset.mem_powersetCard.mp hS).2]
      exact hr_le)
    (fun S _ T _ h ↦ by simpa [close, Finset.inter_comm] using h)
    (2 ^ s * N.choose (s - r)) hM
  refine ⟨X, fun S hS ↦ (Finset.mem_powersetCard.mp (hXsub hS)).2, ?_, ?_⟩
  · intro S hS T hT hne
    have hnot : ¬ r ≤ (S ∩ T).card := hXsep S hS T hT hne
    have hScard : S.card = s := (Finset.mem_powersetCard.mp (hXsub hS)).2
    have hTcard : T.card = s := (Finset.mem_powersetCard.mp (hXsub hT)).2
    have hsymm : (symmDiff S T).card + 2 * (S ∩ T).card = S.card + T.card := by
      have h1 : (symmDiff S T).card = (S \ T).card + (T \ S).card := by
        rw [symmDiff_def, Finset.card_union_of_disjoint]
        exact disjoint_sdiff_sdiff
      have h2 := Finset.card_sdiff_add_card_inter S T
      have h3 := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at h3
      omega
    omega
  · -- Lower bound on X.card
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_ge_s : (s : ℝ) ≤ N := Nat.cast_le.mpr hsN
    have hU_card : (N.choose s : ℝ) ≤ (X.card : ℝ) * ((2 : ℝ) ^ s * (N.choose (s - r) : ℝ)) := by
      have h1 : (U.card : ℝ) ≤ ((X.card * (2 ^ s * N.choose (s - r)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hXcard
      simpa [U, Finset.card_powersetCard, Fintype.card_fin] using h1
    have hch_s : ((N : ℝ) / (s : ℝ)) ^ s ≤ (N.choose s : ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      linarith [nat_pow_le_choose_mul_pow hsN]
    have hch_t : (N.choose (s - r) : ℝ) ≤
        (2 * Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 2) := by
      set t : ℕ := s - r
      by_cases ht0 : t = 0
      · rw [ht0, Nat.choose_zero_right, Nat.cast_one]
        have hbase : 1 ≤ 2 * Real.exp 1 * (N : ℝ) / (s : ℝ) := by
          rw [one_le_div hs_pos]
          have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          nlinarith
        exact Real.one_le_rpow hbase (by positivity)
      · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
        have ht_le_half : (t : ℝ) ≤ (s : ℝ) / 2 := by
          have : 2 * t ≤ s := by dsimp [t, r]; omega
          have h2 : 2 * (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast this
          linarith
        have hch1 := nat_choose_le_exp_div_pow (N := N) ht1
        have hmono := mul_log_exp_div_mono (N := (N : ℝ)) ht_pos ht_le_half (by linarith)
        have harg : Real.exp 1 * (N : ℝ) / ((s : ℝ) / 2) = 2 * Real.exp 1 * (N : ℝ) / (s : ℝ) := by
          field_simp [hs_pos.ne']
        rw [harg] at hmono
        refine hch1.trans ?_
        rw [← Real.exp_log (by positivity : 0 < (Real.exp 1 * (N : ℝ) / (t : ℝ)) ^ t),
          Real.log_pow,
          ← Real.exp_log (Real.rpow_pos_of_pos (by positivity) _),
          Real.log_rpow (by positivity)]
        exact Real.exp_le_exp.mpr hmono
    have hdenom_pos : 0 < (2 : ℝ) ^ s * (2 * Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 2) := by
      positivity
    have hprod_le : ((N : ℝ) / (s : ℝ)) ^ s ≤
        (X.card : ℝ) * ((2 : ℝ) ^ s * (2 * Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 2)) := by
      calc ((N : ℝ) / (s : ℝ)) ^ s
          ≤ (N.choose s : ℝ) := hch_s
        _ ≤ (X.card : ℝ) * ((2 : ℝ) ^ s * (N.choose (s - r) : ℝ)) := hU_card
        _ ≤ (X.card : ℝ) * ((2 : ℝ) ^ s * (2 * Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hch_t (by positivity))
              (Nat.cast_nonneg _)
    have hquot : ((N : ℝ) / (s : ℝ)) ^ s /
        ((2 : ℝ) ^ s * (2 * Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 2)) =
        ((N : ℝ) / (8 * Real.exp 1 * (s : ℝ))) ^ ((s : ℝ) / 2) := by
      have hpow_split : ((N : ℝ) / (s : ℝ)) ^ s =
          ((N : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 2) * ((N : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 2) := by
        rw [← Real.rpow_add (by positivity), add_halves, Real.rpow_natCast]
      have h2_split : (2 : ℝ) ^ s = (4 : ℝ) ^ ((s : ℝ) / 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
          show (2 : ℝ) * ((s : ℝ) / 2) = (s : ℝ) by ring, Real.rpow_natCast]
      have hnum : ((N : ℝ) / (s : ℝ)) ^ s =
          (((N : ℝ) / (s : ℝ)) * ((N : ℝ) / (s : ℝ))) ^ ((s : ℝ) / 2) := by
        rw [hpow_split, ← Real.mul_rpow (by positivity) (by positivity)]
      have hden : (2 : ℝ) ^ s * (2 * Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 2) =
          (4 * (2 * Real.exp 1 * (N : ℝ) / (s : ℝ))) ^ ((s : ℝ) / 2) := by
        rw [h2_split, ← Real.mul_rpow (by norm_num) (by positivity)]
      rw [hnum, hden, ← Real.div_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [hs_pos.ne', hN_pos.ne', (Real.exp_pos 1).ne']
      ring
    rw [← hquot, div_le_iff₀ hdenom_pos]
    exact hprod_le

/-- **Volumetric pigeonhole lower bound** on a real subspace `M ≤ (Fin N → ℝ)` of codimension
`≤ m`: given a packing `X` of `s`-sparse subsets of `Fin N` with pairwise symmetric difference
`≥ s` and `|X| > (1 + ρ^(-p))^(m/p)` where `ρ = 2^(-(1 + 2/q))`, any `ε ≥ 0` obeying
`‖v‖_q ≤ ε * ‖v‖_p` on `M` satisfies `4^(-(1/p + 1/q)) * s^(-(1/p - 1/q)) ≤ ε`. -/
private lemma real_volumetric_lower_bound {N m s : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hpq : p < q) (hq2 : q ≤ 2)
    (hs1 : 1 ≤ s) (hN : 1 ≤ N)
    (M : Submodule ℝ (Fin N → ℝ)) (hM : Module.finrank ℝ ((Fin N → ℝ) ⧸ M) ≤ m)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ v ∈ M, (∑ i : Fin N, |v i| ^ q) ^ (1 / q) ≤ ε * (∑ i : Fin N, |v i| ^ p) ^ (1 / p))
    (X : Finset (Finset (Fin N)))
    (hXcard : ∀ S ∈ X, S.card = s)
    (hXsep : ∀ S ∈ X, ∀ T ∈ X, S ≠ T → s ≤ (symmDiff S T).card)
    (hXbig : ((1 + ((2 : ℝ) ^ (-(1 + 2 / q))) ^ (-p)) ^ (1 / p)) ^ m < (X.card : ℝ)) :
    (4 : ℝ) ^ (-(1 / p + 1 / q)) * (s : ℝ) ^ (-(1 / p - 1 / q)) ≤ ε := by
  have hq0 : 0 < q := hp0.trans hpq
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set d : ℕ := Module.finrank ℝ ((Fin N → ℝ) ⧸ M)
  set ρ : ℝ := (2 : ℝ) ^ (-(1 + 2 / q))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le1 : ρ ≤ 1 := by
    dsimp [ρ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [div_pos zero_lt_two hq0])
  set K : ℝ := (1 + ρ ^ (-p)) ^ (1 / p)
  have hK_ge1 : 1 ≤ K := by
    dsimp [K]
    exact Real.one_le_rpow (by linarith [Real.rpow_pos_of_pos hρ_pos (-p)]) (by positivity)
  set r : ℝ := (s : ℝ) ^ (-(1 / p - 1 / q))
  have hr_pos : 0 < r := by positivity
  -- Case d = 0: M = ⊤, test e_0
  by_cases hd0 : d = 0
  · have hM_top : M = ⊤ := by
      have hsub : Subsingleton ((Fin N → ℝ) ⧸ M) :=
        Module.finrank_zero_iff.mp hd0
      rw [eq_top_iff]
      intro v _
      exact (Submodule.Quotient.mk_eq_zero M).mp (Subsingleton.elim _ 0)
    let e0 : Fin N → ℝ := Pi.single ⟨0, hN⟩ 1
    have he0_norm : ∀ t : ℝ, 0 < t → (∑ i : Fin N, |e0 i| ^ t) ^ (1 / t) = 1 := fun t ht ↦ by
      have hsum : ∑ i : Fin N, |e0 i| ^ t = 1 := by
        rw [Finset.sum_eq_single ⟨0, hN⟩]
        · simp [e0, Real.one_rpow]
        · intro i _ hi; simp [e0, Pi.single_eq_of_ne hi, Real.zero_rpow ht.ne']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, Real.one_rpow]
    have h1 := hε e0 (hM_top ▸ Submodule.mem_top)
    rw [he0_norm q hq0, he0_norm p hp0, mul_one] at h1
    have h4_le : (4 : ℝ) ^ (-(1 / p + 1 / q)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by linarith [one_div_pos.mpr hp0, one_div_pos.mpr hq0])
    have hr_le : r ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hs1)
        (neg_nonpos.mpr (sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hpq.le)))
    calc (4 : ℝ) ^ (-(1 / p + 1 / q)) * r ≤ 1 * 1 := mul_le_mul h4_le hr_le hr_pos.le zero_le_one
      _ = 1 := one_mul 1
      _ ≤ ε := h1
  -- Case d ≥ 1: quotient map Q : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ) with ker Q = M
  let eQ : ((Fin N → ℝ) ⧸ M) ≃ₗ[ℝ] (Fin d → ℝ) :=
    (Module.finBasisOfFinrankEq ℝ ((Fin N → ℝ) ⧸ M) rfl).equivFun
  let Q : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ) := eQ.toLinearMap.comp M.mkQ
  have hQ_ker : ∀ v : Fin N → ℝ, Q v = 0 ↔ v ∈ M := fun v ↦ by
    change eQ (M.mkQ v) = 0 ↔ v ∈ M
    rw [map_eq_zero_iff eQ eQ.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hQ_surj : LinearMap.range Q = ⊤ := by
    rw [LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top, LinearEquiv.range]
  -- Define compact quasi-ball intersection U = B_p^N ∩ r B_q^N and B = Q '' U
  let U : Set (Fin N → ℝ) :=
    {u | (∑ i : Fin N, |u i| ^ p) ^ (1 / p) ≤ 1 ∧ (∑ i : Fin N, |u i| ^ q) ^ (1 / q) ≤ r}
  have hU_compact : IsCompact U := by
    have hcont_p : Continuous (fun u : Fin N → ℝ ↦ (∑ i : Fin N, |u i| ^ p) ^ (1 / p)) := by
      fun_prop
    have hcont_q : Continuous (fun u : Fin N → ℝ ↦ (∑ i : Fin N, |u i| ^ q) ^ (1 / q)) := by
      fun_prop
    have hclosed : IsClosed U :=
      (isClosed_le hcont_p continuous_const).inter (isClosed_le hcont_q continuous_const)
    have hbdd : Bornology.IsBounded U := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun u hu ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      have h1 : |u i| ^ p ≤ ∑ j : Fin N, |u j| ^ p :=
        Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
      have h2 : ∑ j : Fin N, |u j| ^ p ≤ 1 := by
        have hpow := Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
          hu.1 hp0.le
        rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hp0.ne', Real.rpow_one, Real.one_rpow] at hpow
      have h3 : |u i| ^ p ≤ 1 ^ p := by rw [Real.one_rpow]; exact h1.trans h2
      exact (Real.rpow_le_rpow_iff (abs_nonneg _) zero_le_one hp0).mp h3
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  let B : Set (Fin d → ℝ) := Q '' U
  have hQ_cont : Continuous Q := LinearMap.continuous_of_finiteDimensional Q
  have hB_compact : IsCompact B := hU_compact.image hQ_cont
  have hB_meas : MeasurableSet B := hB_compact.isClosed.measurableSet
  have hB_lt_top : volume B < ⊤ := hB_compact.measure_lt_top
  -- Show 0 < volume B using a continuous right inverse R of Q
  have hB_pos : 0 < volume B := by
    obtain ⟨R, hQR⟩ := LinearMap.exists_rightInverse_of_surjective Q hQ_surj
    have hR_cont : Continuous R := LinearMap.continuous_of_finiteDimensional R
    let δ : ℝ := min ((N : ℝ) ^ (-(1 / p))) (r * (N : ℝ) ^ (-(1 / q)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hball_U : Metric.ball (0 : Fin N → ℝ) δ ⊆ U := by
      intro u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hcoord : ∀ i : Fin N, |u i| ≤ δ := fun i ↦ by
        have := (norm_le_pi_norm u i).trans hu.le
        simpa [Real.norm_eq_abs] using this
      refine ⟨?_, ?_⟩
      · have hle : ∑ i : Fin N, |u i| ^ p ≤ (N : ℝ) * δ ^ p := by
          calc ∑ i : Fin N, |u i| ^ p
              ≤ ∑ _i : Fin N, δ ^ p :=
                Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hcoord i) hp0.le
            _ = (N : ℝ) * δ ^ p := by simp
        have hδp : (N : ℝ) * δ ^ p ≤ 1 := by
          have h1 : δ ^ p ≤ ((N : ℝ) ^ (-(1 / p))) ^ p :=
            Real.rpow_le_rpow hδ_pos.le (min_le_left _ _) hp0.le
          rw [← Real.rpow_mul hN_pos.le, neg_mul, one_div_mul_cancel hp0.ne',
            Real.rpow_neg_one] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
          rwa [mul_inv_cancel₀ hN_pos.ne'] at h2
        calc (∑ i : Fin N, |u i| ^ p) ^ (1 / p)
            ≤ (1 : ℝ) ^ (1 / p) := Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (hle.trans hδp) (one_div_nonneg.mpr hp0.le)
          _ = 1 := Real.one_rpow _
      · have hle : ∑ i : Fin N, |u i| ^ q ≤ (N : ℝ) * δ ^ q := by
          calc ∑ i : Fin N, |u i| ^ q
              ≤ ∑ _i : Fin N, δ ^ q :=
                Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hcoord i) hq0.le
            _ = (N : ℝ) * δ ^ q := by simp
        have hδq : (N : ℝ) * δ ^ q ≤ r ^ q := by
          have h1 : δ ^ q ≤ (r * (N : ℝ) ^ (-(1 / q))) ^ q :=
            Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hq0.le
          rw [Real.mul_rpow hr_pos.le (by positivity), ← Real.rpow_mul hN_pos.le,
            neg_mul, one_div_mul_cancel hq0.ne', Real.rpow_neg_one] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
          rwa [mul_left_comm, mul_inv_cancel₀ hN_pos.ne', mul_one] at h2
        calc (∑ i : Fin N, |u i| ^ q) ^ (1 / q)
            ≤ (r ^ q) ^ (1 / q) := Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (hle.trans hδq) (one_div_nonneg.mpr hq0.le)
          _ = r := by rw [← Real.rpow_mul hr_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hopen : IsOpen (R ⁻¹' Metric.ball (0 : Fin N → ℝ) δ) :=
      Metric.isOpen_ball.preimage hR_cont
    have hmem0 : (0 : Fin d → ℝ) ∈ R ⁻¹' Metric.ball (0 : Fin N → ℝ) δ := by
      simp [map_zero, hδ_pos]
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
    have hball_B : Metric.ball (0 : Fin d → ℝ) η ⊆ B := fun y hy ↦ by
      have hRu : R y ∈ U := hball_U (hη_sub hy)
      have hQRy : Q (R y) = y := congrArg (fun f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) ↦ f y) hQR
      exact ⟨R y, hRu, hQRy⟩
    exact (Metric.measure_ball_pos volume 0 hη_pos).trans_le (measure_mono hball_B)
  -- Quasi-triangle inclusion: B + ρ • B ⊆ (1 + ρ^p)^(1/p) • B
  set c_sum : ℝ := (1 + ρ ^ p) ^ (1 / p)
  have hc_sum_pos : 0 < c_sum := by positivity
  have hU_add : ∀ u₁ ∈ U, ∀ u₂ ∈ U, c_sum⁻¹ • (u₁ + ρ • u₂) ∈ U := by
    intro u₁ hu₁ u₂ hu₂
    have hscale : ∀ (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) (z : Fin N → ℝ),
        (∑ i : Fin N, |(a • z) i| ^ t) ^ (1 / t) = a * (∑ i : Fin N, |z i| ^ t) ^ (1 / t) := by
      intro t ht a ha z
      have h1 : ∑ i : Fin N, |(a • z) i| ^ t = a ^ t * ∑ i : Fin N, |z i| ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha]
        exact Real.mul_rpow ha (abs_nonneg _)
      rw [h1, Real.mul_rpow (Real.rpow_nonneg ha _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul ha, mul_one_div_cancel ht.ne', Real.rpow_one]
    refine ⟨?_, ?_⟩
    · rw [hscale p hp0 c_sum⁻¹ (inv_nonneg.mpr hc_sum_pos.le), inv_mul_le_iff₀ hc_sum_pos, mul_one]
      have hsum_p : ∑ i : Fin N, |(u₁ + ρ • u₂) i| ^ p ≤ 1 + ρ ^ p := by
        have hu1p : ∑ i : Fin N, |u₁ i| ^ p ≤ 1 := by
          have h := Real.rpow_le_rpow
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
            hu₁.1 hp0.le
          rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel hp0.ne', Real.rpow_one, Real.one_rpow] at h
        have hu2p : ∑ i : Fin N, |u₂ i| ^ p ≤ 1 := by
          have h := Real.rpow_le_rpow
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
            hu₂.1 hp0.le
          rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel hp0.ne', Real.rpow_one, Real.one_rpow] at h
        calc ∑ i : Fin N, |u₁ i + ρ * u₂ i| ^ p
            ≤ ∑ i : Fin N, (|u₁ i| ^ p + ρ ^ p * |u₂ i| ^ p) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 : |u₁ i + ρ * u₂ i| ^ p ≤ |u₁ i| ^ p + |ρ * u₂ i| ^ p :=
                (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (u₁ i) (ρ * u₂ i)) hp0.le).trans
                  (rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp0 hp1)
              rwa [abs_mul, abs_of_pos hρ_pos, Real.mul_rpow hρ_pos.le (abs_nonneg _)] at h1
          _ = (∑ i : Fin N, |u₁ i| ^ p) + ρ ^ p * ∑ i : Fin N, |u₂ i| ^ p := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ 1 + ρ ^ p * 1 :=
              add_le_add hu1p (mul_le_mul_of_nonneg_left hu2p (by positivity))
          _ = 1 + ρ ^ p := by ring
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsum_p (one_div_nonneg.mpr hp0.le)
    · rw [hscale q hq0 c_sum⁻¹ (inv_nonneg.mpr hc_sum_pos.le), inv_mul_le_iff₀ hc_sum_pos]
      -- Bound ‖u₁ + ρ u₂‖_q ≤ c_sum * r (splitting on q ≤ 1 vs 1 < q)
      by_cases hq1 : q ≤ 1
      · have hsum_q : ∑ i : Fin N, |(u₁ + ρ • u₂) i| ^ q ≤ (1 + ρ ^ q) * r ^ q := by
          have hu1q : ∑ i : Fin N, |u₁ i| ^ q ≤ r ^ q := by
            have h := Real.rpow_le_rpow
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
              hu₁.2 hq0.le
            rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
              one_div_mul_cancel hq0.ne', Real.rpow_one] at h
          have hu2q : ∑ i : Fin N, |u₂ i| ^ q ≤ r ^ q := by
            have h := Real.rpow_le_rpow
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
              hu₂.2 hq0.le
            rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
              one_div_mul_cancel hq0.ne', Real.rpow_one] at h
          calc ∑ i : Fin N, |u₁ i + ρ * u₂ i| ^ q
              ≤ ∑ i : Fin N, (|u₁ i| ^ q + ρ ^ q * |u₂ i| ^ q) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have h1 : |u₁ i + ρ * u₂ i| ^ q ≤ |u₁ i| ^ q + |ρ * u₂ i| ^ q :=
                  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (u₁ i) (ρ * u₂ i)) hq0.le).trans
                    (rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hq0 hq1)
                rwa [abs_mul, abs_of_pos hρ_pos, Real.mul_rpow hρ_pos.le (abs_nonneg _)] at h1
            _ = (∑ i : Fin N, |u₁ i| ^ q) + ρ ^ q * ∑ i : Fin N, |u₂ i| ^ q := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ ≤ r ^ q + ρ ^ q * r ^ q :=
                add_le_add hu1q (mul_le_mul_of_nonneg_left hu2q (by positivity))
            _ = (1 + ρ ^ q) * r ^ q := by ring
        have hq_le_c : (1 + ρ ^ q) ^ (1 / q) ≤ c_sum := by
          have hρqp : ρ ^ q ≤ ρ ^ p :=
            Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le1 hpq.le
          have h1 : (1 + ρ ^ q) ^ (1 / q) ≤ (1 + ρ ^ p) ^ (1 / q) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (one_div_nonneg.mpr hq0.le)
          have h2 : (1 + ρ ^ p) ^ (1 / q) ≤ (1 + ρ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.rpow_pos_of_pos hρ_pos p])
              (one_div_le_one_div_of_le hp0 hpq.le)
          exact h1.trans h2
        calc (∑ i : Fin N, |(u₁ + ρ • u₂) i| ^ q) ^ (1 / q)
            ≤ ((1 + ρ ^ q) * r ^ q) ^ (1 / q) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                hsum_q (one_div_nonneg.mpr hq0.le)
          _ = (1 + ρ ^ q) ^ (1 / q) * r := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
          _ ≤ c_sum * r := mul_le_mul_of_nonneg_right hq_le_c hr_pos.le
      · push Not at hq1
        have hmink := Real.Lp_add_le (s := (Finset.univ : Finset (Fin N)))
          (f := fun i ↦ u₁ i) (g := fun i ↦ ρ * u₂ i) hq1.le
        have h2 : (∑ i : Fin N, |ρ * u₂ i| ^ q) ^ (1 / q) =
            ρ * (∑ i : Fin N, |u₂ i| ^ q) ^ (1 / q) := hscale q hq0 ρ hρ_pos.le u₂
        have h1ρ_le : 1 + ρ ≤ c_sum := by
          have hsub : (1 + ρ) ^ p ≤ 1 + ρ ^ p := by
            simpa [Real.one_rpow] using rpow_add_le_add_rpow zero_le_one hρ_pos.le hp0 hp1
          have hpow := Real.rpow_le_rpow (by positivity) hsub (one_div_nonneg.mpr hp0.le)
          rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
        have hle_sum : (∑ i : Fin N, |u₁ i + ρ * u₂ i| ^ q) ^ (1 / q) ≤ (1 + ρ) * r := by
          calc (∑ i : Fin N, |u₁ i + ρ * u₂ i| ^ q) ^ (1 / q)
              ≤ (∑ i : Fin N, |u₁ i| ^ q) ^ (1 / q) +
                  (∑ i : Fin N, |ρ * u₂ i| ^ q) ^ (1 / q) := by
                simpa [Real.norm_eq_abs] using hmink
            _ = (∑ i : Fin N, |u₁ i| ^ q) ^ (1 / q) +
                  ρ * (∑ i : Fin N, |u₂ i| ^ q) ^ (1 / q) := by rw [h2]
            _ ≤ r + ρ * r := add_le_add hu₁.2 (mul_le_mul_of_nonneg_left hu₂.2 hρ_pos.le)
            _ = (1 + ρ) * r := by ring
        exact hle_sum.trans (mul_le_mul_of_nonneg_right h1ρ_le hr_pos.le)
  -- Normalized indicator vector x_S for each S ∈ X
  let xVec (S : Finset (Fin N)) : Fin N → ℝ :=
    fun i ↦ if i ∈ S then (s : ℝ) ^ (-(1 / p)) else 0
  have hxVec_U : ∀ S ∈ X, xVec S ∈ U := by
    intro S hS
    have hSc : S.card = s := hXcard S hS
    refine ⟨?_, ?_⟩
    · have hsum : ∑ i : Fin N, |xVec S i| ^ p = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)
          (fun i _ hi ↦ by simp [xVec, hi, Real.zero_rpow hp0.ne'])]
        have hterm : ∀ i ∈ S, |xVec S i| ^ p = (s : ℝ)⁻¹ := fun i hi ↦ by
          simp only [xVec, hi, ↓reduceIte, abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
          rw [← Real.rpow_mul hs_pos.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hSc, nsmul_eq_mul,
          mul_inv_cancel₀ hs_pos.ne']
      rw [hsum, Real.one_rpow]
    · have hsum : ∑ i : Fin N, |xVec S i| ^ q = (s : ℝ) ^ (1 - q / p) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)
          (fun i _ hi ↦ by simp [xVec, hi, Real.zero_rpow hq0.ne'])]
        have hterm : ∀ i ∈ S, |xVec S i| ^ q = (s : ℝ) ^ (-(q / p)) := fun i hi ↦ by
          simp only [xVec, hi, ↓reduceIte, abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
          rw [← Real.rpow_mul hs_pos.le]; congr 1; ring
        have hqp : 1 < q / p := (one_lt_div hp0).mpr hpq
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hSc, nsmul_eq_mul,
          ← Real.rpow_one_add' hs_pos.le (by linarith : (1 : ℝ) + -(q / p) ≠ 0),
          ← sub_eq_add_neg]
      rw [hsum, ← Real.rpow_mul hs_pos.le]
      have hexp : (1 - q / p) * (1 / q) = -(1 / p - 1 / q) := by field_simp [hp0.ne', hq0.ne']; ring
      rw [hexp]
  -- Volumetric pigeonhole: two distinct translates Q(xVec S) +ᵥ ρ • B overlap!
  have hoverlap : ∃ S ∈ X, ∃ T ∈ X, S ≠ T ∧
      ((Q (xVec S) +ᵥ (ρ • B)) ∩ (Q (xVec T) +ᵥ (ρ • B))).Nonempty := by
    by_contra hno
    push Not at hno
    have hdisj : (X : Set (Finset (Fin N))).PairwiseDisjoint
        (fun S ↦ Q (xVec S) +ᵥ (ρ • B)) := by
      intro S hS T hT hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_iff_inter_eq_empty]
      exact hno S hS T hT hne
    have hsub_union : (⋃ S ∈ X, Q (xVec S) +ᵥ (ρ • B)) ⊆ c_sum • B := by
      rintro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨S, hS, hyS⟩
      rcases hyS with ⟨_, ⟨z, ⟨u₂, hu₂, rfl⟩, rfl⟩, rfl⟩
      refine ⟨Q (c_sum⁻¹ • (xVec S + ρ • u₂)), ⟨_, hU_add _ (hxVec_U S hS) _ hu₂, rfl⟩, ?_⟩
      simp only [map_smul, map_add, smul_smul, mul_inv_cancel₀ hc_sum_pos.ne',
        one_smul, vadd_eq_add]
    have hmeas_each : ∀ S ∈ X, MeasurableSet (Q (xVec S) +ᵥ (ρ • B)) := fun S _ ↦
      ((hB_compact.image (continuous_const_smul ρ)).isClosed.measurableSet).const_vadd _
    have hvol_le : volume (⋃ S ∈ X, Q (xVec S) +ᵥ (ρ • B)) ≤ volume (c_sum • B) :=
      measure_mono hsub_union
    rw [measure_biUnion_finset hdisj hmeas_each] at hvol_le
    have hvol_term : ∀ S ∈ X, volume (Q (xVec S) +ᵥ (ρ • B)) =
        ENNReal.ofReal (ρ ^ d) * volume B := fun S _ ↦ by
      rw [measure_vadd, Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hρ_pos d)]
    rw [Finset.sum_congr rfl hvol_term, Finset.sum_const, nsmul_eq_mul,
      Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hc_sum_pos d),
      ← mul_assoc] at hvol_le
    have hcancel := (ENNReal.mul_le_mul_iff_left hB_pos.ne' hB_lt_top.ne).mp hvol_le
    have hreal_le : (X.card : ℝ) * ρ ^ d ≤ c_sum ^ d := by
      have h1 : ENNReal.ofReal ((X.card : ℝ) * ρ ^ d) ≤ ENNReal.ofReal (c_sum ^ d) := by
        simpa [ENNReal.ofReal_mul (Nat.cast_nonneg X.card), ENNReal.ofReal_natCast] using hcancel
      exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hc_sum_pos.le d)).mp h1
    have hK_eq : c_sum / ρ = K := by
      have hρ_eq : ρ = (ρ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hρ_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      calc c_sum / ρ = (1 + ρ ^ p) ^ (1 / p) / (ρ ^ p) ^ (1 / p) := by rw [← hρ_eq]
        _ = ((1 + ρ ^ p) / ρ ^ p) ^ (1 / p) :=
            (Real.div_rpow (by positivity) (by positivity) (1 / p)).symm
        _ = (1 + ρ ^ (-p)) ^ (1 / p) := by
            congr 1
            rw [add_div, one_div, div_self (Real.rpow_pos_of_pos hρ_pos p).ne',
              ← Real.rpow_neg hρ_pos.le, add_comm]
    have hX_le_Kd : (X.card : ℝ) ≤ K ^ d := by
      rw [← hK_eq, div_pow, le_div_iff₀ (pow_pos hρ_pos d)]
      exact hreal_le
    have hKd_le_Km : K ^ d ≤ K ^ m := pow_le_pow_right₀ hK_ge1 hM
    linarith
  -- Extract w ∈ M from the overlap and bound ‖w‖_q / ‖w‖_p
  obtain ⟨S, hS, T, hT, hST, y, hyS, hyT⟩ := hoverlap
  rcases hyS with ⟨_, ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩, hy1⟩
  rcases hyT with ⟨_, ⟨_, ⟨u₂, hu₂, rfl⟩, rfl⟩, hy2⟩
  let z : Fin N → ℝ := ρ • (u₁ - u₂)
  let w : Fin N → ℝ := (xVec S - xVec T) + z
  have hwM : w ∈ M := by
    rw [← hQ_ker]
    have hEq : Q (xVec S) + ρ • Q u₁ = Q (xVec T) + ρ • Q u₂ := by
      have h1 : Q (xVec S) + ρ • Q u₁ = y := by simpa [vadd_eq_add] using hy1
      have h2 : Q (xVec T) + ρ • Q u₂ = y := by simpa [vadd_eq_add] using hy2
      exact h1.trans h2.symm
    have hQw : Q w = (Q (xVec S) + ρ • Q u₁) - (Q (xVec T) + ρ • Q u₂) := by
      simp only [w, z, map_add, map_sub, map_smul, smul_sub]; abel
    rw [hQw, hEq, sub_self]
  -- Upper bound ‖w‖_p ≤ 4^(1/p)
  have hw_p : (∑ i : Fin N, |w i| ^ p) ^ (1 / p) ≤ (4 : ℝ) ^ (1 / p) := by
    have hu_p : ∀ u ∈ U, ∑ i : Fin N, |u i| ^ p ≤ 1 := fun u hu ↦ by
      have h := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        hu.1 hp0.le
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp0.ne', Real.rpow_one, Real.one_rpow] at h
    have hρp_le : ρ ^ p ≤ 1 := Real.rpow_le_one hρ_pos.le hρ_le1 hp0.le
    have hsum_le : ∑ i : Fin N, |w i| ^ p ≤ 4 := by
      have hpt : ∀ i : Fin N, |w i| ^ p ≤
          |xVec S i| ^ p + |xVec T i| ^ p + ρ ^ p * |u₁ i| ^ p + ρ ^ p * |u₂ i| ^ p := by
        intro i
        have htri : |w i| ≤ |xVec S i| + |xVec T i| + (ρ * |u₁ i| + ρ * |u₂ i|) := by
          have h1 : w i = (xVec S i - xVec T i) + (ρ * u₁ i - ρ * u₂ i) := by
            simp only [w, z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [h1]
          have ha := abs_add_le (xVec S i - xVec T i) (ρ * u₁ i - ρ * u₂ i)
          have hb := abs_sub (xVec S i) (xVec T i)
          have hc := abs_sub (ρ * u₁ i) (ρ * u₂ i)
          rw [abs_mul, abs_mul, abs_of_pos hρ_pos] at hc
          linarith
        have hp_step := (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
          (rpow_add_le_add_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _))
            (add_nonneg (mul_nonneg hρ_pos.le (abs_nonneg _))
              (mul_nonneg hρ_pos.le (abs_nonneg _))) hp0 hp1)
        have hp1' := rpow_add_le_add_rpow (abs_nonneg (xVec S i)) (abs_nonneg (xVec T i)) hp0 hp1
        have hp2' := rpow_add_le_add_rpow (mul_nonneg hρ_pos.le (abs_nonneg (u₁ i)))
          (mul_nonneg hρ_pos.le (abs_nonneg (u₂ i))) hp0 hp1
        rw [Real.mul_rpow hρ_pos.le (abs_nonneg _), Real.mul_rpow hρ_pos.le (abs_nonneg _)] at hp2'
        linarith
      calc ∑ i : Fin N, |w i| ^ p
          ≤ ∑ i : Fin N, (|xVec S i| ^ p + |xVec T i| ^ p +
              ρ ^ p * |u₁ i| ^ p + ρ ^ p * |u₂ i| ^ p) := Finset.sum_le_sum fun i _ ↦ hpt i
        _ = (∑ i : Fin N, |xVec S i| ^ p) + (∑ i : Fin N, |xVec T i| ^ p) +
              ρ ^ p * (∑ i : Fin N, |u₁ i| ^ p) + ρ ^ p * (∑ i : Fin N, |u₂ i| ^ p) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 1 + 1 + 1 * 1 + 1 * 1 := by
            have h1 := hu_p _ (hxVec_U S hS)
            have h2 := hu_p _ (hxVec_U T hT)
            have h3 := hu_p _ hu₁
            have h4 := hu_p _ hu₂
            nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
              (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (u₁ i)) p),
              Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
              (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (u₂ i)) p)]
        _ = 4 := by norm_num
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hsum_le (one_div_nonneg.mpr hp0.le)
  -- Lower bound ‖xVec S - xVec T‖_q ≥ r
  have hdiff_q : r ≤ (∑ i : Fin N, |(xVec S - xVec T) i| ^ q) ^ (1 / q) := by
    have hcard_ge : s ≤ (symmDiff S T).card := hXsep S hS T hT hST
    have hsum_ge : r ^ q ≤ ∑ i : Fin N, |(xVec S - xVec T) i| ^ q := by
      have hterm : ∀ i ∈ symmDiff S T, |(xVec S - xVec T) i| ^ q = (s : ℝ) ^ (-(q / p)) := by
        intro i hi
        simp only [Finset.mem_symmDiff] at hi
        rcases hi with ⟨hiS, hiT⟩ | ⟨hiT, hiS⟩
        · simp only [Pi.sub_apply, xVec, hiS, hiT, ↓reduceIte, sub_zero,
            abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
          rw [← Real.rpow_mul hs_pos.le]; congr 1; ring
        · simp only [Pi.sub_apply, xVec, hiS, hiT, ↓reduceIte, zero_sub, abs_neg,
            abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
          rw [← Real.rpow_mul hs_pos.le]; congr 1; ring
      calc r ^ q
          = (s : ℝ) * (s : ℝ) ^ (-(q / p)) := by
            have hqp : 1 < q / p := (one_lt_div hp0).mpr hpq
            dsimp [r]
            rw [← Real.rpow_mul hs_pos.le,
              ← Real.rpow_one_add' hs_pos.le (by linarith : (1 : ℝ) + -(q / p) ≠ 0)]
            congr 1; field_simp [hp0.ne', hq0.ne']; ring
        _ ≤ ((symmDiff S T).card : ℝ) * (s : ℝ) ^ (-(q / p)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ge) (by positivity)
        _ = ∑ i ∈ symmDiff S T, |(xVec S - xVec T) i| ^ q := by
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin N, |(xVec S - xVec T) i| ^ q :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow := Real.rpow_le_rpow (by positivity) hsum_ge (one_div_nonneg.mpr hq0.le)
    rwa [← Real.rpow_mul hr_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow
  -- Lower bound ‖w‖_q ≥ 4^(-1/q) * r
  have hw_q : (4 : ℝ) ^ (-(1 / q)) * r ≤ (∑ i : Fin N, |w i| ^ q) ^ (1 / q) := by
    by_cases hq1 : q ≤ 1
    · have hu_q : ∀ u ∈ U, ∑ i : Fin N, |u i| ^ q ≤ r ^ q := fun u hu ↦ by
        have h := Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
          hu.2 hq0.le
        rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hq0.ne', Real.rpow_one] at h
      have hz_q : ∑ i : Fin N, |z i| ^ q ≤ (1 / 2 : ℝ) * r ^ q := by
        have hpt : ∀ i : Fin N, |z i| ^ q ≤ ρ ^ q * (|u₁ i| ^ q + |u₂ i| ^ q) := fun i ↦ by
          simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_pos hρ_pos]
          rw [Real.mul_rpow hρ_pos.le (abs_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hq0.le).trans
              (rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hq0 hq1)) (by positivity)
        have h2ρq : 2 * ρ ^ q ≤ 1 / 2 := by
          dsimp [ρ]
          rw [← Real.rpow_mul zero_le_two,
            show -(1 + 2 / q) * q = -(q + 2) by field_simp [hq0.ne']]
          have h1 : (2 : ℝ) ^ (-(q + 2)) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
            rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_two]
            norm_num
          calc 2 * (2 : ℝ) ^ (-(q + 2)) ≤ 2 * (2 : ℝ) ^ (-2 : ℝ) :=
                mul_le_mul_of_nonneg_left h1 zero_le_two
            _ = 1 / 2 := by rw [h2]; norm_num
        calc ∑ i : Fin N, |z i| ^ q
            ≤ ρ ^ q * ((∑ i : Fin N, |u₁ i| ^ q) + ∑ i : Fin N, |u₂ i| ^ q) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              exact Finset.sum_le_sum fun i _ ↦ hpt i
          _ ≤ ρ ^ q * (r ^ q + r ^ q) :=
              mul_le_mul_of_nonneg_left (add_le_add (hu_q u₁ hu₁) (hu_q u₂ hu₂)) (by positivity)
          _ = (2 * ρ ^ q) * r ^ q := by ring
          _ ≤ (1 / 2 : ℝ) * r ^ q := mul_le_mul_of_nonneg_right h2ρq (by positivity)
      have htri : ∑ i : Fin N, |(xVec S - xVec T) i| ^ q ≤
          (∑ i : Fin N, |w i| ^ q) + ∑ i : Fin N, |z i| ^ q := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsub : (xVec S - xVec T) i = w i - z i := by
          simp only [w, Pi.add_apply, Pi.sub_apply]; ring
        rw [hsub]
        exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hq0.le).trans
          (rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hq0 hq1)
      have hdiff_pow : r ^ q ≤ ∑ i : Fin N, |(xVec S - xVec T) i| ^ q := by
        have h := Real.rpow_le_rpow hr_pos.le hdiff_q hq0.le
        rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hq0.ne', Real.rpow_one] at h
      have hw_sum : (1 / 4 : ℝ) * r ^ q ≤ ∑ i : Fin N, |w i| ^ q := by
        have hrq_pos : 0 < r ^ q := by positivity
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) hw_sum (one_div_nonneg.mpr hq0.le)
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
        one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_neg (by norm_num)] at hpow
      exact hpow
    · push Not at hq1
      have hmink1 := Real.Lp_add_le (s := (Finset.univ : Finset (Fin N)))
        (f := fun i ↦ w i) (g := fun i ↦ -z i) hq1.le
      have hmink2 := Real.Lp_add_le (s := (Finset.univ : Finset (Fin N)))
        (f := fun i ↦ ρ * u₁ i) (g := fun i ↦ -(ρ * u₂ i)) hq1.le
      have hscale_q : ∀ u : Fin N → ℝ,
          (∑ i : Fin N, |ρ * u i| ^ q) ^ (1 / q) = ρ * (∑ i : Fin N, |u i| ^ q) ^ (1 / q) := by
        intro u
        have h1 : ∑ i : Fin N, |ρ * u i| ^ q = ρ ^ q * ∑ i : Fin N, |u i| ^ q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_pos hρ_pos, Real.mul_rpow hρ_pos.le (abs_nonneg _)]
        rw [h1, Real.mul_rpow (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul hρ_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
      have hz_q : (∑ i : Fin N, |z i| ^ q) ^ (1 / q) ≤ (1 / 2 : ℝ) * r := by
        have hz_eq : ∀ i : Fin N, z i = ρ * u₁ i + -(ρ * u₂ i) := fun i ↦ by
          simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        have h2ρ_le : 2 * ρ ≤ 1 / 2 := by
          dsimp [ρ]
          have hexp : -(1 + 2 / q) ≤ -(2 : ℝ) := by
            have : 1 ≤ 2 / q := (one_le_div hq0).mpr hq2
            linarith
          have h1 : (2 : ℝ) ^ (-(1 + 2 / q)) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_two]; norm_num
          linarith
        calc (∑ i : Fin N, |z i| ^ q) ^ (1 / q)
            = (∑ i : Fin N, |ρ * u₁ i + -(ρ * u₂ i)| ^ q) ^ (1 / q) := by
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hz_eq i]
          _ ≤ (∑ i : Fin N, |ρ * u₁ i| ^ q) ^ (1 / q) +
                (∑ i : Fin N, |-(ρ * u₂ i)| ^ q) ^ (1 / q) := by
              simpa [Real.norm_eq_abs] using hmink2
          _ = ρ * (∑ i : Fin N, |u₁ i| ^ q) ^ (1 / q) +
                ρ * (∑ i : Fin N, |u₂ i| ^ q) ^ (1 / q) := by
              simp_rw [abs_neg, hscale_q]
          _ ≤ ρ * r + ρ * r := add_le_add (mul_le_mul_of_nonneg_left hu₁.2 hρ_pos.le)
              (mul_le_mul_of_nonneg_left hu₂.2 hρ_pos.le)
          _ = (2 * ρ) * r := by ring
          _ ≤ (1 / 2 : ℝ) * r := mul_le_mul_of_nonneg_right h2ρ_le hr_pos.le
      have htri : (∑ i : Fin N, |(xVec S - xVec T) i| ^ q) ^ (1 / q) ≤
          (∑ i : Fin N, |w i| ^ q) ^ (1 / q) + (∑ i : Fin N, |z i| ^ q) ^ (1 / q) := by
        have hsub : ∀ i : Fin N, (xVec S - xVec T) i = w i + -z i := fun i ↦ by
          simp only [w, Pi.add_apply, Pi.sub_apply]; ring
        have h1 : (∑ i : Fin N, |(xVec S - xVec T) i| ^ q) ^ (1 / q) =
            (∑ i : Fin N, |w i + -z i| ^ q) ^ (1 / q) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsub i]
        rw [h1]
        simpa [Real.norm_eq_abs, abs_neg] using hmink1
      have h4_le : (4 : ℝ) ^ (-(1 / q)) ≤ 1 / 2 := by
        have h1 : (4 : ℝ) ^ (-(1 / q)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (neg_le_neg (one_div_le_one_div_of_le hq0 hq2))
        have h2 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, one_div]
        linarith
      nlinarith
  -- Combine hw_q, hw_p, and hε w hwM
  have hcomb : (4 : ℝ) ^ (-(1 / q)) * r ≤ ε * (4 : ℝ) ^ (1 / p) :=
    hw_q.trans ((hε w hwM).trans (mul_le_mul_of_nonneg_left hw_p hε0))
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (-(1 / p)))
  have h4_cancel : (4 : ℝ) ^ (1 / p) * (4 : ℝ) ^ (-(1 / p)) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have h4_comb : (4 : ℝ) ^ (-(1 / q)) * (4 : ℝ) ^ (-(1 / p)) = (4 : ℝ) ^ (-(1 / p + 1 / q)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  calc (4 : ℝ) ^ (-(1 / p + 1 / q)) * r
      = ((4 : ℝ) ^ (-(1 / q)) * r) * (4 : ℝ) ^ (-(1 / p)) := by rw [← h4_comb]; ring
    _ ≤ (ε * (4 : ℝ) ^ (1 / p)) * (4 : ℝ) ^ (-(1 / p)) := hmul
    _ = ε := by rw [mul_assoc, h4_cancel, mul_one]

/-- Real Foucart–Pajor–Rauhut–Ullrich lower bound. -/
private lemma lpFin_fpru_lower_bound_real {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpq : p < q) (hq2 : q ≤ 2) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (N m : ℕ), 1 ≤ m → m < N →
        ∀ (M : Submodule ℝ (Fin N → ℝ)),
          Module.finrank ℝ ((Fin N → ℝ) ⧸ M) ≤ m →
          ∀ {ε : ℝ}, 0 ≤ ε →
            (∀ v ∈ M, (∑ i : Fin N, |v i| ^ q) ^ (1 / q) ≤
              ε * (∑ i : Fin N, |v i| ^ p) ^ (1 / p)) →
            c₁ * (min 1 (Real.log (Real.exp 1 * N / m) / m)) ^ (1 / p - 1 / q) ≤ ε := by
  have hq0 : 0 < q := hp0.trans hpq
  have hdiff_pos : 0 < 1 / p - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hpq)
  set ρ : ℝ := (2 : ℝ) ^ (-(1 + 2 / q))
  have hρ_pos : 0 < ρ := by positivity
  set K : ℝ := (1 + ρ ^ (-p)) ^ (1 / p)
  have hK_gt1 : 1 < K := by
    dsimp [K]
    exact Real.one_lt_rpow (by linarith [Real.rpow_pos_of_pos hρ_pos (-p)]) (by positivity)
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK_gt1
  set L : ℝ := 2 * Real.log K + 1
  have hL_gt1 : 1 < L := by linarith
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  set A₀ : ℝ := max 4 ((64 * Real.exp (3 / 2 : ℝ) * L) ^ 2)
  have hA₀_ge4 : 4 ≤ A₀ := le_max_left _ _
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le (by norm_num) hA₀_ge4
  have hlog_eA₀_pos : 0 < Real.log (Real.exp 1 * A₀) := by
    have h1 : 1 < Real.exp 1 * A₀ := by
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    exact Real.log_pos h1
  set c_hold : ℝ := (A₀ * Real.log (Real.exp 1 * A₀)) ^ (-(1 / p - 1 / q))
  set c_vol : ℝ := (4 : ℝ) ^ (-(1 / p + 1 / q)) * (8 * L) ^ (-(1 / p - 1 / q))
  set c₁ : ℝ := min c_hold c_vol
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  refine ⟨c₁, hc₁_pos, fun N m hm hmn M hM ε hε0 hε ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hmn)
  have hmN_lt : (m : ℝ) < N := Nat.cast_lt.mpr hmn
  set Lval : ℝ := Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ))
  have hratio_gt1 : 1 < (N : ℝ) / (m : ℝ) := (one_lt_div hm_pos).mpr hmN_lt
  have hLval_gt1 : 1 < Lval := by
    have hexp_lt : Real.exp 1 < Real.exp 1 * (N : ℝ) / (m : ℝ) := by
      rw [mul_div_assoc]; exact lt_mul_of_one_lt_right (Real.exp_pos 1) hratio_gt1
    simpa [Lval, Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hLval_pos : 0 < Lval := zero_lt_one.trans hLval_gt1
  -- Regime 1: N ≤ A₀ * m (Hölder lower bound suffices)
  by_cases hN_small : (N : ℝ) ≤ A₀ * (m : ℝ)
  · have hM_pos : 0 < Module.finrank ℝ M := by
      have hsum := Submodule.finrank_quotient_add_finrank M
      rw [Module.finrank_fin_fun] at hsum
      omega
    have hM_ne : ∃ v ∈ M, v ≠ 0 := by
      by_contra h
      push Not at h
      have hbot : M = ⊥ := eq_bot_iff.mpr fun v hv ↦ h v hv
      rw [hbot, finrank_bot] at hM_pos
      exact lt_irrefl 0 hM_pos
    obtain ⟨v, hvM, hv0⟩ := hM_ne
    have hvp_pos : 0 < (∑ i : Fin N, |v i| ^ p) ^ (1 / p) := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, v i₀ ≠ 0 := Function.ne_iff.mp hv0
      have hsum_pos : 0 < ∑ i : Fin N, |v i| ^ p :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi₀) p)
          (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀))
      exact Real.rpow_pos_of_pos hsum_pos _
    have hhold := finset_sum_rpow_le_card_mul_rpow (Finset.univ : Finset (Fin N))
      (a := fun i ↦ |v i|) (fun _ _ ↦ abs_nonneg _) hp0 hpq.le
    simp only [Finset.card_univ, Fintype.card_fin] at hhold
    have h1 : (∑ i : Fin N, |v i| ^ p) ^ (1 / p) ≤
        (N : ℝ) ^ (1 / p - 1 / q) * (ε * (∑ i : Fin N, |v i| ^ p) ^ (1 / p)) :=
      hhold.trans (mul_le_mul_of_nonneg_left (hε v hvM) (by positivity))
    have h2 : 1 ≤ (N : ℝ) ^ (1 / p - 1 / q) * ε := by
      have h1' : 1 * (∑ i : Fin N, |v i| ^ p) ^ (1 / p) ≤
          ((N : ℝ) ^ (1 / p - 1 / q) * ε) * (∑ i : Fin N, |v i| ^ p) ^ (1 / p) := by
        simpa [mul_assoc] using h1
      exact le_of_mul_le_mul_right h1' hvp_pos
    have hε_N : (N : ℝ) ^ (-(1 / p - 1 / q)) ≤ ε := by
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN_pos.le (-(1 / p - 1 / q)))
      rw [mul_one, ← mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        at hmul
      exact hmul
    have hLval_le : Lval ≤ Real.log (Real.exp 1 * A₀) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hm_pos]
      have := mul_le_mul_of_nonneg_left hN_small (Real.exp_pos 1).le
      linarith
    have hmin_le : min 1 (Lval / (m : ℝ)) ≤ (A₀ * Real.log (Real.exp 1 * A₀)) / (N : ℝ) := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ hm_pos hN_pos]
      calc Lval * (N : ℝ) ≤ Real.log (Real.exp 1 * A₀) * (A₀ * (m : ℝ)) :=
            mul_le_mul hLval_le hN_small hN_pos.le hlog_eA₀_pos.le
        _ = A₀ * Real.log (Real.exp 1 * A₀) * (m : ℝ) := by ring
    have hpow := Real.rpow_le_rpow
      (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le)) hmin_le hdiff_pos.le
    rw [Real.div_rpow (by positivity) hN_pos.le] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ c_hold)
    have hcancel : c_hold * ((A₀ * Real.log (Real.exp 1 * A₀)) ^ (1 / p - 1 / q) /
        (N : ℝ) ^ (1 / p - 1 / q)) = (N : ℝ) ^ (-(1 / p - 1 / q)) := by
      dsimp [c_hold]
      rw [mul_div_assoc', ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero,
        one_div, ← Real.rpow_neg hN_pos.le]
    rw [hcancel] at hmul
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le)) _)).trans
      (hmul.trans hε_N)
  -- Regime 2: A₀ * m < N
  push Not at hN_small
  set s0 : ℝ := 4 * L * (m : ℝ) / Lval
  -- Subcase 2a: s0 ≤ 1 (take s = 1, X = singletons)
  by_cases hs0_le1 : s0 ≤ 1
  · have hLval_ge : 4 * L * (m : ℝ) ≤ Lval := (div_le_one hLval_pos).mp hs0_le1
    let X : Finset (Finset (Fin N)) := Finset.univ.image (fun i : Fin N ↦ ({i} : Finset (Fin N)))
    have hX_card_eq : X.card = N := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Finset.singleton_injective h),
        Finset.card_univ, Fintype.card_fin]
    have hXbig : K ^ m < (X.card : ℝ) := by
      rw [hX_card_eq]
      have hlog_lt : Real.log (K ^ m) < Real.log (N : ℝ) := by
        rw [Real.log_pow]
        have hLval_eq : Lval = 1 + Real.log ((N : ℝ) / (m : ℝ)) := by
          dsimp [Lval]
          rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
        have hlogNm : Real.log ((N : ℝ) / (m : ℝ)) ≤ Real.log (N : ℝ) := by
          refine Real.log_le_log (by positivity) ?_
          exact div_le_self hN_pos.le (by exact_mod_cast hm)
        have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        dsimp [L] at hLval_ge
        nlinarith
      exact (Real.log_lt_log_iff (by positivity) hN_pos).mp hlog_lt
    have hvol := real_volumetric_lower_bound hp0 hp1 hpq hq2 le_rfl (Nat.zero_lt_of_lt hmn)
      M hM hε0 hε X
      (fun S hS ↦ by rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; simp)
      (fun S hS T hT hne ↦ by
        rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hT with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h ↦ hne (by rw [h])
        have hcard2 : (symmDiff ({i} : Finset (Fin N)) {j}).card = 2 := by
          rw [symmDiff_def, Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
            Finset.erase_eq_of_notMem (by simp [hij.symm]),
            Finset.erase_eq_of_notMem (by simp [hij]),
            Finset.card_union_of_disjoint (by simp [hij])]
          simp
        omega)
      hXbig
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at hvol
    have hc1_le : c₁ ≤ (4 : ℝ) ^ (-(1 / p + 1 / q)) := by
      have h8L_ge1 : (1 : ℝ) ≤ 8 * L := by linarith
      have h8L_pow : (8 * L) ^ (-(1 / p - 1 / q)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h8L_ge1 (neg_nonpos.mpr hdiff_pos.le)
      exact (min_le_right _ _).trans
        (mul_le_of_le_one_right (by positivity) h8L_pow)
    have hmin_pow_le1 : (min 1 (Lval / (m : ℝ))) ^ (1 / p - 1 / q) ≤ 1 :=
      Real.rpow_le_one (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le)) (min_le_left _ _)
        hdiff_pos.le
    exact (mul_le_mul hc1_le hmin_pow_le1
      (Real.rpow_nonneg (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le)) _)
      (by positivity)).trans (by simpa using hvol)
  -- Subcase 2b: 1 < s0 (take s = ⌈s0⌉ ≥ 2 and Gilbert-Varshamov packing)
  push Not at hs0_le1
  set s : ℕ := Nat.ceil s0
  have hs_ge_s0 : s0 ≤ (s : ℝ) := Nat.le_ceil s0
  have hs_ge2 : 2 ≤ s := by
    have : (1 : ℝ) < s := hs0_le1.trans_le hs_ge_s0
    exact_mod_cast this
  have hs1 : 1 ≤ s := le_trans (by norm_num) hs_ge2
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hs_le_2s0 : (s : ℝ) ≤ 2 * s0 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ s0 by linarith)
    linarith
  have hsqrt_bound : √(Real.exp 1 * (N : ℝ) / (m : ℝ)) ≤ (N : ℝ) / (8 * Real.exp 1 * (s : ℝ)) := by
    have hA₀_sq : (64 * Real.exp (3 / 2 : ℝ) * L) ^ 2 < (N : ℝ) / (m : ℝ) := by
      have h1 : A₀ < (N : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_pos).mpr hN_small
      exact (le_max_right _ _).trans_lt h1
    have hsqrt_Nm : 64 * Real.exp (3 / 2 : ℝ) * L ≤ √((N : ℝ) / (m : ℝ)) := by
      have h := Real.sqrt_le_sqrt hA₀_sq.le
      rwa [Real.sqrt_sq (by positivity)] at h
    have hs_le : (s : ℝ) ≤ 8 * L * (m : ℝ) / Lval := by
      have : 2 * s0 = 8 * L * (m : ℝ) / Lval := by dsimp [s0]; ring
      linarith
    have h1 : (N : ℝ) * Lval / (64 * Real.exp 1 * L * (m : ℝ)) ≤
        (N : ℝ) / (8 * Real.exp 1 * (s : ℝ)) := by
      have hmul : 8 * Real.exp 1 * (s : ℝ) ≤ 64 * Real.exp 1 * L * (m : ℝ) / Lval := by
        have := mul_le_mul_of_nonneg_left hs_le (show 0 ≤ 8 * Real.exp 1 by positivity)
        have hrew : 8 * Real.exp 1 * (8 * L * (m : ℝ) / Lval) =
            64 * Real.exp 1 * L * (m : ℝ) / Lval := by ring
        rwa [hrew] at this
      have hdiv := div_le_div_of_nonneg_left hN_pos.le (by positivity) hmul
      have hrew : (N : ℝ) / (64 * Real.exp 1 * L * (m : ℝ) / Lval) =
          (N : ℝ) * Lval / (64 * Real.exp 1 * L * (m : ℝ)) := by
        field_simp [hLval_pos.ne', (Real.exp_pos 1).ne', hL_pos.ne', hm_pos.ne']
      rwa [hrew] at hdiv
    have h2 : √(Real.exp 1 * (N : ℝ) / (m : ℝ)) ≤
        (N : ℝ) * Lval / (64 * Real.exp 1 * L * (m : ℝ)) := by
      have he_split : Real.exp (3 / 2 : ℝ) = Real.exp 1 * √(Real.exp 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]; congr 1; norm_num
      have hNm_ge :
          64 * Real.exp 1 * L * √(Real.exp 1 * (N : ℝ) / (m : ℝ)) ≤ (N : ℝ) / (m : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hsqrt_Nm (Real.sqrt_nonneg ((N : ℝ) / (m : ℝ)))
        rw [Real.mul_self_sqrt (by positivity)] at hmul
        rw [he_split] at hmul
        have hlhs : 64 * (Real.exp 1 * √(Real.exp 1)) * L * √((N : ℝ) / (m : ℝ)) =
            64 * Real.exp 1 * L * √(Real.exp 1 * (N : ℝ) / (m : ℝ)) := by
          rw [mul_div_assoc, Real.sqrt_mul (Real.exp_pos 1).le]; ring
        rwa [hlhs] at hmul
      rw [le_div_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_right hNm_ge hm_pos.le
      rw [div_mul_cancel₀ _ hm_pos.ne'] at h3
      have h4 : (N : ℝ) ≤ (N : ℝ) * Lval := le_mul_of_one_le_right hN_pos.le hLval_gt1.le
      linarith
    exact h2.trans h1
  have hsN : s ≤ N := by
    have hgt1 : 1 < √(Real.exp 1 * (N : ℝ) / (m : ℝ)) := by
      rw [Real.lt_sqrt zero_le_one, one_pow]
      have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      rw [mul_div_assoc]
      exact one_lt_mul_of_lt_of_le he1 hratio_gt1.le
    have hdiv : 1 < (N : ℝ) / (8 * Real.exp 1 * (s : ℝ)) := hgt1.trans_le hsqrt_bound
    have hlt : 8 * Real.exp 1 * (s : ℝ) < (N : ℝ) := (one_lt_div (by positivity)).mp hdiv
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hs_lt_N : (s : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast hs_lt_N.le
  obtain ⟨X, hXcard, hXsep, hXsize⟩ := exists_sparse_subset_packing hs_ge2 hsN
  have hXbig : K ^ m < (X.card : ℝ) := by
    have hlt_pow : K ^ m < ((N : ℝ) / (8 * Real.exp 1 * (s : ℝ))) ^ ((s : ℝ) / 2) := by
      have hlog_lt : Real.log (K ^ m) <
          Real.log (((N : ℝ) / (8 * Real.exp 1 * (s : ℝ))) ^ ((s : ℝ) / 2)) := by
        have hlog_lhs : Real.log (K ^ m) = (m : ℝ) * Real.log K := Real.log_pow K m
        have hlog_rhs :
            Real.log (((N : ℝ) / (8 * Real.exp 1 * (s : ℝ))) ^ ((s : ℝ) / 2)) =
              ((s : ℝ) / 2) * Real.log ((N : ℝ) / (8 * Real.exp 1 * (s : ℝ))) :=
          Real.log_rpow (by positivity) ((s : ℝ) / 2)
        rw [hlog_lhs, hlog_rhs]
        have hlog_ge : Lval / 2 ≤ Real.log ((N : ℝ) / (8 * Real.exp 1 * (s : ℝ))) := by
          have h1 := Real.log_le_log (by positivity) hsqrt_bound
          rwa [Real.log_sqrt (by positivity)] at h1
        have hprod_ge :
            L * (m : ℝ) ≤ (s : ℝ) / 2 * Real.log ((N : ℝ) / (8 * Real.exp 1 * (s : ℝ))) := by
          calc L * (m : ℝ) = (s0 / 2) * (Lval / 2) := by
                dsimp [s0]; field_simp [hLval_pos.ne']; ring
            _ ≤ ((s : ℝ) / 2) * Real.log ((N : ℝ) / (8 * Real.exp 1 * (s : ℝ))) :=
                mul_le_mul (by linarith) hlog_ge (by positivity) (by positivity)
        dsimp [L] at hprod_ge
        nlinarith
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
    exact hlt_pow.trans_le hXsize
  have hvol := real_volumetric_lower_bound hp0 hp1 hpq hq2 hs1 (Nat.zero_lt_of_lt hmn)
    M hM hε0 hε X hXcard hXsep hXbig
  have hs_pow_ge : (8 * L) ^ (-(1 / p - 1 / q)) * (Lval / (m : ℝ)) ^ (1 / p - 1 / q) ≤
      (s : ℝ) ^ (-(1 / p - 1 / q)) := by
    have hs_le : (s : ℝ) ≤ 8 * L * (m : ℝ) / Lval := by
      have : 2 * s0 = 8 * L * (m : ℝ) / Lval := by dsimp [s0]; ring
      linarith
    have h1 := Real.rpow_le_rpow_of_nonpos hs_pos hs_le (neg_nonpos.mpr hdiff_pos.le)
    refine le_of_eq_of_le ?_ h1
    symm
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      show Lval / (8 * L * (m : ℝ)) = (8 * L)⁻¹ * (Lval / (m : ℝ)) by
        field_simp [hL_pos.ne', hm_pos.ne'],
      Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  have hmin_le : (min 1 (Lval / (m : ℝ))) ^ (1 / p - 1 / q) ≤
      (Lval / (m : ℝ)) ^ (1 / p - 1 / q) :=
    Real.rpow_le_rpow (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le)) (min_le_right _ _)
      hdiff_pos.le
  calc c₁ * (min 1 (Lval / (m : ℝ))) ^ (1 / p - 1 / q)
      ≤ c_vol * (Lval / (m : ℝ)) ^ (1 / p - 1 / q) :=
        mul_le_mul (min_le_right _ _) hmin_le
          (Real.rpow_nonneg (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le)) _)
          (by positivity)
    _ = (4 : ℝ) ^ (-(1 / p + 1 / q)) *
          ((8 * L) ^ (-(1 / p - 1 / q)) * (Lval / (m : ℝ)) ^ (1 / p - 1 / q)) := by
        dsimp [c_vol]; ring
    _ ≤ (4 : ℝ) ^ (-(1 / p + 1 / q)) * (s : ℝ) ^ (-(1 / p - 1 / q)) :=
        mul_le_mul_of_nonneg_left hs_pow_ge (by positivity)
    _ ≤ ε := hvol

/-- **Foucart–Pajor–Rauhut–Ullrich lower bound** over any `[RCLike 𝕜]`: for `0 < p ≤ 1` and
`p < q ≤ 2`, there exists `c₁ > 0` depending only on `p` and `q` such that for every `[RCLike 𝕜]`,
all `1 ≤ m < N`, every submodule `M ≤ lp (Fin N → 𝕜) (ENNReal.ofReal p)` of codimension `≤ m`,
and every `ε ≥ 0` with `∀ x ∈ M, ‖x‖_q ≤ ε * ‖x‖_p`, we have
`c₁ * (min 1 (log (e N / m) / m)) ^ (1 / p - 1 / q) ≤ ε`. -/
theorem lpFin_fpru_lower_bound {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpq : p < q) (hq2 : q ≤ 2) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N →
        ∀ (M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p))),
          Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) ≤ m →
          ∀ {ε : ℝ}, 0 ≤ ε →
            (∀ x ∈ M, ‖(⟨x.1, Memℓp.all x.1⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ ≤
              ε * ‖x‖) →
            c₁ * (min 1 (Real.log (Real.exp 1 * N / m) / m)) ^ (1 / p - 1 / q) ≤ ε := by
  have hq0 : 0 < q := hp0.trans hpq
  have hdiff_pos : 0 < 1 / p - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hpq)
  obtain ⟨c_real, hc_real_pos, hreal⟩ := lpFin_fpru_lower_bound_real hp0 hp1 hpq hq2
  have hlog4e_pos : 0 < Real.log (Real.exp 1 * 4) := by
    have h1 : 1 < Real.exp 1 * 4 := by
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      linarith
    exact Real.log_pos h1
  set c_small : ℝ := (4 * Real.log (Real.exp 1 * 4)) ^ (-(1 / p - 1 / q))
  set c_big : ℝ := c_real * (1 / 4 : ℝ) ^ (1 / p - 1 / q)
  set c₁ : ℝ := min c_small c_big
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  refine ⟨c₁, hc₁_pos, fun 𝕜 _ N m hm hmn M hM ε hε0 hε ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hmn)
  have hmN_lt : (m : ℝ) < N := Nat.cast_lt.mpr hmn
  set Lval : ℝ := Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ))
  have hratio_gt1 : 1 < (N : ℝ) / (m : ℝ) := (one_lt_div hm_pos).mpr hmN_lt
  have hLval_gt1 : 1 < Lval := by
    have hexp_lt : Real.exp 1 < Real.exp 1 * (N : ℝ) / (m : ℝ) := by
      rw [mul_div_assoc]; exact lt_mul_of_one_lt_right (Real.exp_pos 1) hratio_gt1
    simpa [Lval, Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hLval_pos : 0 < Lval := zero_lt_one.trans hLval_gt1
  let e_lp : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ≃ₗ[𝕜] (Fin N → 𝕜) :=
    { toFun := fun x ↦ x.1
      invFun := fun v ↦ ⟨v, Memℓp.all v⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : FiniteDimensional 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)) :=
    e_lp.symm.finiteDimensional
  have hfin_lp : Module.finrank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)) = N := by
    rw [e_lp.finrank_eq, Module.finrank_fin_fun]
  have hcodim_M : Module.finrank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) ≤ m := by
    have hr := hM
    rw [← Module.finrank_eq_rank] at hr
    exact_mod_cast hr
  -- Case 1: N ≤ 4 * m (universal Hölder lower bound over 𝕜)
  by_cases hN_small : N ≤ 4 * m
  · have hM_pos : 0 < Module.finrank 𝕜 M := by
      have hsum := Submodule.finrank_quotient_add_finrank M
      rw [hfin_lp] at hsum
      omega
    have hM_ne : ∃ x ∈ M, x ≠ 0 := by
      by_contra h
      push Not at h
      have hbot : M = ⊥ := eq_bot_iff.mpr fun x hx ↦ h x hx
      rw [hbot, finrank_bot] at hM_pos
      exact lt_irrefl 0 hM_pos
    obtain ⟨x, hxM, hx0⟩ := hM_ne
    have hxp_pos : 0 < ‖x‖ := by
      rw [quasiLp_norm_eq_sum_rpow hp0]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, x i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx0 (lp.ext (funext hall))
      have hsum_pos : 0 < ∑ i : Fin N, ‖x i‖ ^ p :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi₀) p)
          (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i₀))
      exact Real.rpow_pos_of_pos hsum_pos _
    have hhold := finset_sum_rpow_le_card_mul_rpow (Finset.univ : Finset (Fin N))
      (fun i _ ↦ norm_nonneg (x i)) hp0 hpq.le
    simp only [Finset.card_univ, Fintype.card_fin] at hhold
    have hx_le : ‖x‖ ≤ (N : ℝ) ^ (1 / p - 1 / q) * (ε * ‖x‖) := by
      let xq : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q) := ⟨x.1, Memℓp.all x.1⟩
      have hp_eq : ‖x‖ = (∑ i : Fin N, ‖x i‖ ^ p) ^ (1 / p) := quasiLp_norm_eq_sum_rpow hp0 x
      have hq_eq : ‖xq‖ = (∑ i : Fin N, ‖x i‖ ^ q) ^ (1 / q) := by
        simpa [xq] using quasiLp_norm_eq_sum_rpow hq0 xq
      have hxe : ‖xq‖ ≤ ε * ‖x‖ := hε x hxM
      calc ‖x‖ = (∑ i : Fin N, ‖x i‖ ^ p) ^ (1 / p) := hp_eq
        _ ≤ (N : ℝ) ^ (1 / p - 1 / q) * (∑ i : Fin N, ‖x i‖ ^ q) ^ (1 / q) := hhold
        _ = (N : ℝ) ^ (1 / p - 1 / q) * ‖xq‖ := by rw [hq_eq]
        _ ≤ (N : ℝ) ^ (1 / p - 1 / q) * (ε * ‖x‖) :=
            mul_le_mul_of_nonneg_left hxe (by positivity)
    have h2 : 1 ≤ (N : ℝ) ^ (1 / p - 1 / q) * ε := by
      have h1' : 1 * ‖x‖ ≤ ((N : ℝ) ^ (1 / p - 1 / q) * ε) * ‖x‖ := by simpa [mul_assoc] using hx_le
      exact le_of_mul_le_mul_right h1' hxp_pos
    have hε_N : (N : ℝ) ^ (-(1 / p - 1 / q)) ≤ ε := by
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN_pos.le (-(1 / p - 1 / q)))
      rw [mul_one, ← mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        at hmul
      exact hmul
    have hN4m : (N : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hN_small
    have hLval_le : Lval ≤ Real.log (Real.exp 1 * 4) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hm_pos]
      have := mul_le_mul_of_nonneg_left hN4m (Real.exp_pos 1).le
      linarith
    have hmin_le : min 1 (Lval / (m : ℝ)) ≤ (4 * Real.log (Real.exp 1 * 4)) / (N : ℝ) := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ hm_pos hN_pos]
      calc Lval * (N : ℝ) ≤ Real.log (Real.exp 1 * 4) * (4 * (m : ℝ)) :=
            mul_le_mul hLval_le hN4m hN_pos.le hlog4e_pos.le
        _ = 4 * Real.log (Real.exp 1 * 4) * (m : ℝ) := by ring
    have hpow := Real.rpow_le_rpow
      (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le)) hmin_le hdiff_pos.le
    rw [Real.div_rpow (by positivity) hN_pos.le] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ c_small)
    have hcancel : c_small * ((4 * Real.log (Real.exp 1 * 4)) ^ (1 / p - 1 / q) /
        (N : ℝ) ^ (1 / p - 1 / q)) = (N : ℝ) ^ (-(1 / p - 1 / q)) := by
      dsimp [c_small]
      rw [mul_div_assoc', ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero,
        one_div, ← Real.rpow_neg hN_pos.le]
    rw [hcancel] at hmul
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le)) _)).trans
      (hmul.trans hε_N)
  -- Case 2: 4 * m < N (restrict M to ℝ^N of real codimension ≤ 2 * m < N)
  push Not at hN_small
  have h2m_lt : 2 * m < N := by omega
  have h2m_ge1 : 1 ≤ 2 * m := by omega
  let ι : (Fin N → ℝ) →ₗ[ℝ] lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) :=
    { toFun := fun y ↦ ⟨fun i ↦ (y i : 𝕜), Memℓp.all _⟩
      map_add' := fun y₁ y₂ ↦ by
        apply lp.ext; funext i
        change ((y₁ i + y₂ i : ℝ) : 𝕜) = (y₁ i : 𝕜) + (y₂ i : 𝕜)
        exact map_add (algebraMap ℝ 𝕜) (y₁ i) (y₂ i)
      map_smul' := fun a y ↦ by
        apply lp.ext; funext i
        change ((a * y i : ℝ) : 𝕜) = a • (y i : 𝕜)
        rw [Algebra.smul_def]
        exact map_mul (algebraMap ℝ 𝕜) a (y i) }
  let Q_R : (Fin N → ℝ) →ₗ[ℝ] (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) :=
    (M.mkQ.restrictScalars ℝ).comp ι
  let M_R : Submodule ℝ (Fin N → ℝ) := LinearMap.ker Q_R
  let f : 𝕜 →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun z ↦ (RCLike.re z, RCLike.im z)
      map_add' := fun z₁ z₂ ↦ by ext <;> simp
      map_smul' := fun a z ↦ by ext <;> simp [RCLike.smul_re, RCLike.smul_im] }
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ h
    have hre : RCLike.re z₁ = RCLike.re z₂ := congrArg Prod.fst h
    have him : RCLike.im z₁ = RCLike.im z₂ := congrArg Prod.snd h
    rw [← RCLike.re_add_im z₁, ← RCLike.re_add_im z₂, hre, him]
  have hfin_𝕜 : Module.finrank ℝ 𝕜 ≤ 2 := by
    have hle := LinearMap.finrank_le_finrank_of_injective hf_inj
    simpa [Module.finrank_prod, Module.finrank_self] using hle
  have hfin_quot_R : Module.finrank ℝ ((Fin N → ℝ) ⧸ M_R) ≤ 2 * m := by
    have h1 : Module.finrank ℝ ((Fin N → ℝ) ⧸ M_R) = Module.finrank ℝ (LinearMap.range Q_R) :=
      Q_R.quotKerEquivRange.finrank_eq
    have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.of_injective f hf_inj
    have : FiniteDimensional ℝ (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) :=
      FiniteDimensional.trans ℝ 𝕜 _
    have hfin_q : Module.finrank ℝ (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) =
        Module.finrank ℝ 𝕜 * Module.finrank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) :=
      (Module.finrank_mul_finrank ℝ 𝕜 _).symm
    rw [h1]
    calc Module.finrank ℝ (LinearMap.range Q_R)
        ≤ Module.finrank ℝ (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) :=
          Submodule.finrank_le _
      _ = Module.finrank ℝ 𝕜 *
            Module.finrank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) := hfin_q
      _ ≤ 2 * m := Nat.mul_le_mul hfin_𝕜 hcodim_M
  have hε_R : ∀ y ∈ M_R, (∑ i : Fin N, |y i| ^ q) ^ (1 / q) ≤
      ε * (∑ i : Fin N, |y i| ^ p) ^ (1 / p) := by
    intro y hy
    have hιM : ι y ∈ M := (Submodule.Quotient.mk_eq_zero M).mp (LinearMap.mem_ker.mp hy)
    have h1 := hε (ι y) hιM
    rw [quasiLp_norm_eq_sum_rpow hq0, quasiLp_norm_eq_sum_rpow hp0] at h1
    simpa [ι, RCLike.norm_ofReal] using h1
  have h2m_bound := hreal N (2 * m) h2m_ge1 h2m_lt M_R hfin_quot_R hε0 hε_R
  -- Compare min 1 (log(e N / (2 m)) / (2 m)) ≥ (1 / 4) * min 1 (log(e N / m) / m)
  have hmin_cmp : (1 / 4 : ℝ) * min 1 (Lval / (m : ℝ)) ≤
      min 1 (Real.log (Real.exp 1 * (N : ℝ) / ((2 * m : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ)) := by
    have hlog2 : (1 / 2 : ℝ) * Lval ≤ Real.log (Real.exp 1 * (N : ℝ) / ((2 * m : ℕ) : ℝ)) := by
      have harg_eq : Real.exp 1 * (N : ℝ) / ((2 * m : ℕ) : ℝ) =
          (Real.exp 1 * (N : ℝ) / (m : ℝ)) / 2 := by
        push_cast; field_simp [hm_pos.ne']
      rw [harg_eq, Real.log_div (by positivity) two_ne_zero]
      have h2_le : (2 : ℝ) ^ 2 ≤ Real.exp 1 * (N : ℝ) / (m : ℝ) := by
        have h4m : 4 * (m : ℝ) < (N : ℝ) := by exact_mod_cast hN_small
        have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        rw [le_div_iff₀ hm_pos]
        nlinarith
      have hlog_sq := Real.log_le_log (by positivity) h2_le
      rw [Real.log_pow] at hlog_sq
      change (2 : ℝ) * Real.log 2 ≤ Lval at hlog_sq
      linarith
    refine le_min ((mul_le_of_le_one_right (by norm_num) (min_le_left _ _)).trans (by norm_num)) ?_
    have h1 : (1 / 4 : ℝ) * min 1 (Lval / (m : ℝ)) ≤ (1 / 4 : ℝ) * (Lval / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    refine h1.trans ?_
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast, le_div_iff₀ (by positivity)]
    have hrew : (1 / 4 : ℝ) * (Lval / (m : ℝ)) * (2 * (m : ℝ)) = (1 / 2 : ℝ) * Lval := by
      field_simp [hm_pos.ne']; ring
    rw [hrew, ← hcast]
    exact hlog2
  have hpow_cmp := Real.rpow_le_rpow
    (mul_nonneg (by norm_num) (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le)))
    hmin_cmp hdiff_pos.le
  rw [Real.mul_rpow (by norm_num)
    (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le))] at hpow_cmp
  calc c₁ * (min 1 (Lval / (m : ℝ))) ^ (1 / p - 1 / q)
      ≤ c_big * (min 1 (Lval / (m : ℝ))) ^ (1 / p - 1 / q) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.rpow_nonneg (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le)) _)
    _ = c_real * ((1 / 4 : ℝ) ^ (1 / p - 1 / q) *
          (min 1 (Lval / (m : ℝ))) ^ (1 / p - 1 / q)) := by dsimp [c_big]; ring
    _ ≤ c_real * (min 1 (Real.log (Real.exp 1 * (N : ℝ) / ((2 * m : ℕ) : ℝ)) /
          ((2 * m : ℕ) : ℝ))) ^ (1 / p - 1 / q) :=
        mul_le_mul_of_nonneg_left hpow_cmp hc_real_pos.le
    _ ≤ ε := h2m_bound

end FpruLower

end PaperLib.NormedSpace
