module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Thomas, David Hidary, Arka Pal,
   "Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling",
   arXiv:2602.16961 (v1), https://arxiv.org/abs/2602.16961. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_16961.BlockVerification
public import Papers.arxiv_2602_16961.VerificationDefs
public import Papers.arxiv_2602_16961.VerificationLP

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Block Efficiency and Optimality of Single-Path Block Verification

This module formalizes the block efficiency identity, target-equals-draft full-efficiency
specialization, unconditional optimality of single-path block verification over all valid
single-path verification rules and algorithms, LP node-budget dominance, and the unweighted
residual-mass counterexample under standard Lean axioms.

## Main declarations

* `blockEfficiency_blockVerificationRule`, `blockEfficiency_blockVerificationRule_self`,
  `nodeBudget_mul_arDist_blockVerificationRule`: exact block efficiency formula for single-path
  block verification, full block efficiency `L + 1` when `p = q`, and the target-weighted node
  budget identity.
* `blockEfficiency_le_blockVerificationRule`, `isValidSinglePathAlg_optimal_blockVerificationAlg`,
  `nodeBudget_mul_arDist_le_bvWeight_mul_arDist`: unconditional optimality of single-path block
  verification among all valid single-path verification rules and algorithms, together with
  pointwise LP node-budget dominance.
* `exists_unweighted_bvResidualMass_failure`: counterexample demonstrating that omitting the
  on-path weight factor `w` in the residual mass formula breaks the prefix acceptance tail
  identity and validity.

## Source correspondence

Formalizes single-path block verification optimality and its appendix proof, together with the
weighted vs. unweighted background residual mass
discrepancy, of Thomas, Hidary, and Pal, "Greedy Multi-Path Block Verification for Faster Decoding
in Speculative Sampling" (`arXiv:2602.16961v2`).

## Formalization Notes

* **Background residual mass formula (`arXiv:2602.16961v2`, Section 2, Eq. (5)):**
  The background display writes the unnormalized residual mass as
  `r(a_{1:i} | c) = ∑_x max(p(x | c, a_{1:i}) - q(x | c, a_{1:i}), 0)`, omitting the weight
  factor `w(a_{1:i} | c)` that appears in the residual distribution formula Eq. (7),
  `max(w(a_{1:i} | c) p(· | c, a_{1:i}) - q(· | c, a_{1:i}), 0)`. Using the unweighted sum in the
  prefix acceptance probability breaks the prefix tail-acceptance identity
  `ℙ(τ ≥ i | X_{1:i} = a_{1:i}) = w(a_{1:i})`. We prove the explicit counterexample
  `exists_unweighted_bvResidualMass_failure` on `Bool` with full-support `p` and `q` and `L = 2`.
-/

public section

namespace Papers.arxiv_2602_16961

open scoped BigOperators ENNReal

section BVOptimality

private lemma arDist_cast_eq' {V : Type*} [Fintype V] (p : List V → PMF V) (c : List V)
    {m n : ℕ} (h : m = n) (a : Fin m → V) (b : Fin n → V)
    (hab : ∀ j : Fin m, a j = b ⟨j.1, h ▸ j.2⟩) :
    arDist p c m a = arDist p c n b := by
  subst h; exact congrArg (arDist p c m) (funext hab)

private lemma toReal_bind_of_fintype' {α β : Type*} [Fintype α]
    (μ : PMF α) (f : α → PMF β) (b : β) :
    ((μ.bind f) b).toReal = ∑ a : α, (μ a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
    fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul]

private lemma sum_longestAccepted_ge' {L : ℕ} (h : Fin (L + 1) → ℝ) :
    ∀ (m k : ℕ), m = L + 1 - k → k ≤ L + 1 →
      (∑ j : Fin (L + 1) with k ≤ j.1,
        h j * ∏ r : Fin (L + 1) with j < r, (1 - h r)) =
      1 - ∏ j : Fin (L + 1) with k ≤ j.1, (1 - h j)
  | 0, k, hm, hk => by
      obtain rfl : k = L + 1 := by omega
      have hemp : (Finset.univ.filter fun j : Fin (L + 1) ↦ L + 1 ≤ j.1) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact Nat.not_le_of_lt j.2
      rw [hemp, Finset.sum_empty, Finset.prod_empty, sub_self]
  | m + 1, k, hm, hk => by
      have hk_lt : k < L + 1 := by omega
      let i₀ : Fin (L + 1) := ⟨k, hk_lt⟩
      have hfilt : (Finset.univ.filter fun j : Fin (L + 1) ↦ k ≤ j.1) =
          insert i₀ (Finset.univ.filter fun j : Fin (L + 1) ↦ k + 1 ≤ j.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ (eq_or_lt_of_le h).imp (fun h1 ↦ Fin.ext h1.symm) id,
          fun h ↦ h.elim (fun h1 ↦ by subst h1; exact le_rfl) Nat.le_of_succ_le⟩
      have hnotmem : i₀ ∉ Finset.univ.filter (fun j : Fin (L + 1) ↦ k + 1 ≤ j.1) := by simp [i₀]
      have hgt : (Finset.univ.filter fun r : Fin (L + 1) ↦ i₀ < r) =
          Finset.univ.filter (fun j : Fin (L + 1) ↦ k + 1 ≤ j.1) := by
        ext r; simp [i₀, Fin.lt_def]
      rw [hfilt, Finset.sum_insert hnotmem, Finset.prod_insert hnotmem, hgt,
        sum_longestAccepted_ge' h m (k + 1) (by omega) (by omega)]
      ring

private noncomputable def tailMass {V : Type*} [Fintype V] {L : ℕ}
    (μ : PMF (NonemptySeq V L)) (v : BoundedSeq V L) : ℝ :=
  ∑ u ∈ properExtensions {v}, (μ u).toReal

private lemma mem_properExtensions_singleton_iff {V : Type*} [Fintype V] {L : ℕ}
    (v : BoundedSeq V L) (u : NonemptySeq V L) :
    u ∈ properExtensions ({v} : Finset (BoundedSeq V L)) ↔ v ≤ initNonempty u := by
  rw [mem_properExtensions_iff_exists_le_initNonempty]
  exact ⟨fun ⟨w, hw, h⟩ ↦ (Finset.mem_singleton.mp hw) ▸ h,
    fun h ↦ ⟨v, Finset.mem_singleton_self v, h⟩⟩

private lemma sum_toReal_mul_len_eq_sum_tailMass {V : Type*} [Fintype V] {L : ℕ}
    (μ : PMF (NonemptySeq V L)) :
    (∑ u : NonemptySeq V L, (μ u).toReal * ((u.1.1 : ℝ) + 1)) =
      ∑ v : BoundedSeq V L, tailMass μ v := by
  classical
  have hcard : ∀ u : NonemptySeq V L,
      (Finset.univ.filter fun v : BoundedSeq V L ↦ v ≤ initNonempty u).card = u.1.1 + 1 :=
    fun u ↦ by
      rw [← Fintype.card_fin (u.1.1 + 1)]
      refine (Finset.card_bij
        (fun (j : Fin (u.1.1 + 1)) (_ : j ∈ (Finset.univ : Finset (Fin (u.1.1 + 1)))) ↦
          (⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_succ (Fin.is_le u.1))⟩,
            fun r ↦ (initNonempty u).2 ⟨r.1, lt_of_lt_of_le r.2 (Nat.lt_succ_iff.mp j.2)⟩⟩ :
            BoundedSeq V L))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp j.2, fun _ ↦ rfl⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun w : BoundedSeq V L ↦ w.1.1) h))
        (fun v hv ↦ by
          have hv' := (Finset.mem_filter.mp hv).2
          exact ⟨⟨v.1.1, Nat.lt_succ_of_le (length_le_of_le hv')⟩, Finset.mem_univ _,
            boundedSeq_eq_iff.mpr ⟨rfl, fun r ↦ (hv'.2 r).symm⟩⟩)).symm
  have hlen : ∀ u : NonemptySeq V L, (μ u).toReal * ((u.1.1 : ℝ) + 1) =
      ∑ v : BoundedSeq V L with v ≤ initNonempty u, (μ u).toReal := fun u ↦ by
    rw [Finset.sum_const, nsmul_eq_mul, hcard u, Nat.cast_add, Nat.cast_one, mul_comm]
  simp_rw [hlen, Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp only [tailMass]
  have hfilt : properExtensions ({v} : Finset (BoundedSeq V L)) =
      Finset.univ.filter (fun u : NonemptySeq V L ↦ v ≤ initNonempty u) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_properExtensions_singleton_iff v u
  rw [hfilt, Finset.sum_filter]

private lemma tailMass_stopRule {V : Type*} [Fintype V] [DecidableEq V]
    (q : List V → PMF V) (c : List V) {L : ℕ}
    (stop : (Fin L → V) → Fin (L + 1) → ℝ)
    (hstop0 : ∀ x i, 0 ≤ stop x i)
    (hstop1 : ∀ x, (∑ i : Fin (L + 1), ENNReal.ofReal (stop x i)) = 1)
    (corr : (Fin L → V) → Fin (L + 1) → PMF V) (v : BoundedSeq V L) :
    let ψ : SinglePathRule V L := fun x ↦
      (PMF.ofFintype (fun i ↦ ENNReal.ofReal (stop x i)) (hstop1 x)).bind fun i ↦
        (corr x i).map (mkNonempty (pathPrefix x i))
    tailMass ((arDist q c L).bind ψ) v =
      ∑ x : Fin L → V with (∀ j : Fin v.1.1, x ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le v.1)⟩ = v.2 j),
        (arDist q c L x).toReal * ∑ k : Fin (L + 1) with v.1.1 ≤ k.1, stop x k := by
  classical
  intro ψ; dsimp only [tailMass]
  simp_rw [toReal_bind_of_fintype' (arDist q c L) ψ]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin L → V,
      (∑ u ∈ properExtensions {v}, (ψ x u).toReal) =
      if ∀ j : Fin v.1.1, x ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le v.1)⟩ = v.2 j then
        ∑ k : Fin (L + 1) with v.1.1 ≤ k.1, stop x k else 0 := fun x ↦ by
    have hψ_u : ∀ u : NonemptySeq V L,
        (ψ x u).toReal = ∑ i : Fin (L + 1), stop x i *
          ∑ y : V, if u = mkNonempty (pathPrefix x i) y then (corr x i y).toReal else 0 :=
      fun u ↦ by
        dsimp only [ψ]; rw [toReal_bind_of_fintype']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hstop0 x i), PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun y _ ↦ by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
        congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> simp
    simp_rw [hψ_u]; rw [Finset.sum_comm]
    have hi_sum : ∀ i : Fin (L + 1),
        (∑ u ∈ properExtensions {v}, stop x i *
          ∑ y : V, if u = mkNonempty (pathPrefix x i) y then (corr x i y).toReal else 0) =
        if v ≤ pathPrefix x i then stop x i else 0 := fun i ↦ by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hy_sum : ∀ y : V,
          (∑ u ∈ properExtensions {v},
            if u = mkNonempty (pathPrefix x i) y then (corr x i y).toReal else 0) =
          if v ≤ pathPrefix x i then (corr x i y).toReal else 0 := fun y ↦ by
        rw [Finset.sum_ite_eq']
        have hmem := mem_properExtensions_singleton_iff v (mkNonempty (pathPrefix x i) y)
        rw [initNonempty_mkNonempty] at hmem
        by_cases hv : v ≤ pathPrefix x i
        · rw [ite_eq_left (hmem.mpr hv), ite_eq_left hv]
        · rw [ite_eq_right fun h ↦ hv (hmem.mp h), ite_eq_right hv]
      simp_rw [hy_sum]
      split_ifs <;> [rw [PMF.sum_toReal_eq_one, mul_one]; rw [Finset.sum_const_zero, mul_zero]]
    simp_rw [hi_sum]
    have hle_iff : ∀ i : Fin (L + 1), v ≤ pathPrefix x i ↔
        v.1.1 ≤ i.1 ∧ ∀ j : Fin v.1.1, x ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le v.1)⟩ = v.2 j :=
      fun i ↦ by
        rw [← isPrefix_iff_le, isPrefix_def]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ (h2 j).symm⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ (h2 j).symm⟩⟩
    by_cases hx : ∀ j : Fin v.1.1, x ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le v.1)⟩ = v.2 j
    · rw [ite_eq_left hx, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : v.1.1 ≤ i.1
      · rw [ite_eq_left ((hle_iff i).mpr ⟨hi, hx⟩), ite_eq_left hi]
      · rw [ite_eq_right fun h ↦ hi ((hle_iff i).mp h).1, ite_eq_right hi]
    · rw [ite_eq_right hx]
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hx ((hle_iff i).mp h).2
  simp_rw [← Finset.mul_sum, hinner]; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring

private lemma tailMass_blockVerificationRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (v : BoundedSeq V L) :
    tailMass (outputDist q c L 1
      (singlePathEquivMultiPathOne V L (blockVerificationRule p q c L))) v =
    (arDist q c v.1.1 v.2).toReal * bvWeight p q c v := by
  classical
  have hfun : blockVerificationRule p q c L = fun x ↦
      (PMF.ofFintype (fun i : Fin (L + 1) ↦ ENNReal.ofReal (bvStopProb p q c x i))
        (sum_ofReal_bvStopProb p q c x)).bind fun i ↦
        (if i.1 < L then
          bvResidualPMF p q c (bvWeight p q c (pathPrefix x i)) (List.ofFn (pathPrefix x i).2)
        else p (c ++ List.ofFn x)).map (mkNonempty (pathPrefix x i)) :=
    funext (blockVerificationRule_def p q c L)
  rw [outputDist_singlePathEquivMultiPathOne, bvWeight_def, hfun]
  rw [tailMass_stopRule q c (bvStopProb p q c) (bvStopProb_nonneg p q c)
    (sum_ofReal_bvStopProb p q c)
    (fun x i ↦ if i.1 < L then
      bvResidualPMF p q c (bvWeight p q c (pathPrefix x i)) (List.ofFn (pathPrefix x i).2)
    else p (c ++ List.ofFn x)) v]
  exact sum_arDist_mul_bvStopProb_ge p q c (Fin.is_le v.1) v.2

/-- **Block efficiency of single-path block verification.** Equals the sum of
`(arDist q c u.1.1 u.2).toReal * bvWeight p q c u` over all bounded prefixes `u : BoundedSeq V L`
with no support assumptions. -/
theorem blockEfficiency_blockVerificationRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) :
    blockEfficiency q c L 1 (singlePathEquivMultiPathOne V L (blockVerificationRule p q c L)) =
      ∑ u : BoundedSeq V L, (arDist q c u.1.1 u.2).toReal * bvWeight p q c u := by
  rw [blockEfficiency_apply, sum_toReal_mul_len_eq_sum_tailMass]
  exact Finset.sum_congr rfl fun u _ ↦ tailMass_blockVerificationRule p q c u

/-- When the target and draft distributions coincide, single-path block verification achieves the
maximum possible block efficiency `L + 1`. -/
theorem blockEfficiency_blockVerificationRule_self {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ) :
    blockEfficiency p c L 1 (singlePathEquivMultiPathOne V L (blockVerificationRule p p c L)) =
      (L : ℝ) + 1 := by
  rw [blockEfficiency_blockVerificationRule]; simp_rw [bvWeight_self, mul_one]
  rw [Fintype.sum_sigma]; simp_rw [PMF.sum_toReal_eq_one (arDist p c _)]; simp [Nat.cast_add]

private lemma tailMass_le_arDist_of_singlePrefixMatching {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) {L : ℕ}
    {ψ : SinglePathRule V L} (hpref : SinglePrefixMatching ψ) (v : BoundedSeq V L) :
    tailMass ((arDist q c L).bind ψ) v ≤ (arDist q c v.1.1 v.2).toReal := by
  classical
  rw [singlePrefixMatching_iff] at hpref
  dsimp only [tailMass]; simp_rw [toReal_bind_of_fintype' (arDist q c L) ψ]
  rw [Finset.sum_comm, ← sum_toReal_arDist_isPrefix q c L v, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.mul_sum]; split_ifs with hx
  · calc (arDist q c L x).toReal * ∑ u ∈ properExtensions {v}, (ψ x u).toReal
      _ ≤ (arDist q c L x).toReal * ∑ u : NonemptySeq V L, (ψ x u).toReal :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      _ = (arDist q c L x).toReal := by rw [PMF.sum_toReal_eq_one, mul_one]
  · have hzero : ∑ u ∈ properExtensions {v}, (ψ x u).toReal = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hψ0 : ψ x u = 0 := by
          by_contra hne
          have huv := (mem_properExtensions_singleton_iff v u).mp hu
          exact hx (le_trans huv (hpref x u ((PMF.mem_support_iff (ψ x) u).mpr hne)))
        simp [hψ0]
    rw [hzero, mul_zero]

private lemma sum_arDist_prefix_eq_sum_bind {V : Type*} [Fintype V] [DecidableEq V]
    (p : List V → PMF V) (c : List V) {L : ℕ} (μ : PMF (NonemptySeq V L))
    (hμ : μ.bind (fun u ↦ (arDist p (c ++ List.ofFn u.2) (L - u.1.1)).map (extendNonempty u)) =
      arDist p c (L + 1))
    {m : ℕ} (hm : m ≤ L + 1) (d : Fin m → V) :
    (arDist p c m d).toReal =
      ∑ u : NonemptySeq V L, (μ u).toReal *
        ∑ z : Fin (L - u.1.1) → V with
          (∀ j : Fin m, extendNonempty u z ⟨j.1, lt_of_lt_of_le j.2 hm⟩ = d j),
          (arDist p (c ++ List.ofFn u.2) (L - u.1.1) z).toReal := by
  let S : Finset (Fin (L + 1) → V) := Finset.univ.filter fun a ↦
    ∀ j : Fin m, a ⟨j.1, lt_of_lt_of_le j.2 hm⟩ = d j
  rw [← sum_toReal_arDist_prefix p c hm d]
  change (∑ a ∈ S, (arDist p c (L + 1) a).toReal) = _
  rw [← hμ]
  have hexp : ∀ a : Fin (L + 1) → V,
      ((μ.bind fun u ↦ (arDist p (c ++ List.ofFn u.2) (L - u.1.1)).map (extendNonempty u))
        a).toReal =
      ∑ u : NonemptySeq V L, (μ u).toReal *
        ∑ z : Fin (L - u.1.1) → V, if a = extendNonempty u z then
          (arDist p (c ++ List.ofFn u.2) (L - u.1.1) z).toReal else 0 := fun a ↦ by
    rw [toReal_bind_of_fintype']; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun z _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
    congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_; split_ifs <;> simp
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_ite_eq' S (extendNonempty u z)]
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma sum_arDist_extendNonempty_filter {V : Type*} [Fintype V] [DecidableEq V]
    (p : List V → PMF V) (c : List V) {L : ℕ} (u : NonemptySeq V L)
    {m : ℕ} (hm : m ≤ L + 1) (d : Fin m → V) :
    (∑ z : Fin (L - u.1.1) → V with
        (∀ j : Fin m, extendNonempty u z ⟨j.1, lt_of_lt_of_le j.2 hm⟩ = d j),
        (arDist p (c ++ List.ofFn u.2) (L - u.1.1) z).toReal) =
      if h : u.1.1 + 1 ≤ m then
        if ∀ r : Fin (u.1.1 + 1), u.2 r = d ⟨r.1, lt_of_lt_of_le r.2 h⟩ then
          (arDist p (c ++ List.ofFn u.2) (m - (u.1.1 + 1))
            (fun r ↦ d ⟨u.1.1 + 1 + r.1, by omega⟩)).toReal
        else 0
      else
        if ∀ j : Fin m, u.2 ⟨j.1, by omega⟩ = d j then 1 else 0 := by
  split_ifs with h hu hu2
  · have hfilt :
        (Finset.univ.filter fun z : Fin (L - u.1.1) → V ↦
          ∀ j : Fin m, extendNonempty u z ⟨j.1, lt_of_lt_of_le j.2 hm⟩ = d j) =
        Finset.univ.filter fun z : Fin (L - u.1.1) → V ↦
          ∀ r : Fin (m - (u.1.1 + 1)), z ⟨r.1, by omega⟩ = d ⟨u.1.1 + 1 + r.1, by omega⟩ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hz r ↦ ?_, fun hz j ↦ ?_⟩
      · have h1 := hz ⟨u.1.1 + 1 + r.1, by omega⟩
        rwa [extendNonempty_right u z ⟨r.1, by omega⟩] at h1
      · by_cases hj : j.1 < u.1.1 + 1
        · rw [extendNonempty_left u z ⟨j.1, hj⟩, hu ⟨j.1, hj⟩]
        · have hidx : (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin (L + 1)) =
            ⟨u.1.1 + 1 + (j.1 - (u.1.1 + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, extendNonempty_right u z ⟨j.1 - (u.1.1 + 1), by omega⟩,
            hz ⟨j.1 - (u.1.1 + 1), by omega⟩]
          exact congrArg d (Fin.ext (by dsimp; omega))
    rw [hfilt]; exact sum_toReal_arDist_prefix p _ (by omega) _
  · refine Finset.sum_eq_zero fun z hz ↦ absurd (fun r ↦ ?_) hu
    have h1 := (Finset.mem_filter.mp hz).2 ⟨r.1, lt_of_lt_of_le r.2 h⟩
    rwa [extendNonempty_left u z r] at h1
  · have hfilt :
        (Finset.univ.filter fun z : Fin (L - u.1.1) → V ↦
          ∀ j : Fin m, extendNonempty u z ⟨j.1, lt_of_lt_of_le j.2 hm⟩ = d j) = Finset.univ := by
      rw [Finset.filter_eq_self]; intro z _ j
      rw [extendNonempty_left u z ⟨j.1, by omega⟩]; exact hu2 j
    rw [hfilt]; exact PMF.sum_toReal_eq_one _
  · refine Finset.sum_eq_zero fun z hz ↦ absurd (fun j ↦ ?_) hu2
    have h1 := (Finset.mem_filter.mp hz).2 j
    rwa [extendNonempty_left u z ⟨j.1, by omega⟩] at h1

private lemma tailMass_snoc_add_eq {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) {L : ℕ} (μ : PMF (NonemptySeq V L))
    (hμ : μ.bind (fun u ↦ (arDist p (c ++ List.ofFn u.2) (L - u.1.1)).map (extendNonempty u)) =
      arDist p c (L + 1))
    {k : ℕ} (hk : k + 1 ≤ L) (b : Fin k → V) (x : V) :
    let v_k : BoundedSeq V L := ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, b⟩
    let v_k1 : BoundedSeq V L := ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, Fin.snoc b x⟩
    tailMass μ v_k1 + (μ (mkNonempty v_k x)).toReal =
      tailMass μ v_k * (p (c ++ List.ofFn b) x).toReal := by
  classical
  intro v_k v_k1
  have hk1 : k + 1 ≤ L + 1 := Nat.le_succ_of_le hk
  have hk0 : k ≤ L + 1 := Nat.le_of_succ_le hk1
  let A : NonemptySeq V L → ℝ := fun u ↦
    ∑ z : Fin (L - u.1.1) → V with
      (∀ j : Fin (k + 1), extendNonempty u z ⟨j.1, lt_of_lt_of_le j.2 hk1⟩ =
        Fin.snoc (α := fun _ ↦ V) b x j),
      (arDist p (c ++ List.ofFn u.2) (L - u.1.1) z).toReal
  let B : NonemptySeq V L → ℝ := fun u ↦
    ∑ z : Fin (L - u.1.1) → V with
      (∀ j : Fin k, extendNonempty u z ⟨j.1, lt_of_lt_of_le j.2 hk0⟩ = b j),
      (arDist p (c ++ List.ofFn u.2) (L - u.1.1) z).toReal
  let px : ℝ := (p (c ++ List.ofFn b) x).toReal
  have htot : (∑ u, (μ u).toReal * A u) = (∑ u, (μ u).toReal * B u) * px := by
    rw [← sum_arDist_prefix_eq_sum_bind p c μ hμ hk1 (Fin.snoc b x),
      ← sum_arDist_prefix_eq_sum_bind p c μ hμ hk0 b, arDist_snoc, ENNReal.toReal_mul]
  have hlt_eq : ∀ u : NonemptySeq V L, u.1.1 < k → A u = B u * px := fun u hu ↦ by
    dsimp only [A, B]
    rw [sum_arDist_extendNonempty_filter p c u hk1 (Fin.snoc b x),
      sum_arDist_extendNonempty_filter p c u hk0 b,
      dite_eq_left (by omega : u.1.1 + 1 ≤ k + 1), dite_eq_left (by omega : u.1.1 + 1 ≤ k)]
    have hpre_iff :
        (∀ r : Fin (u.1.1 + 1), u.2 r = Fin.snoc (α := fun _ ↦ V) b x ⟨r.1, by omega⟩) ↔
        ∀ r : Fin (u.1.1 + 1), u.2 r = b ⟨r.1, lt_of_lt_of_le r.2 hu⟩ :=
      forall_congr' fun r ↦ by
        rw [show (⟨r.1, by omega⟩ : Fin (k + 1)) =
          Fin.castSucc ⟨r.1, lt_of_lt_of_le r.2 hu⟩ from rfl, Fin.snoc_castSucc]
    by_cases hm : ∀ r : Fin (u.1.1 + 1), u.2 r = b ⟨r.1, lt_of_lt_of_le r.2 hu⟩
    · rw [ite_eq_left (hpre_iff.mpr hm), ite_eq_left hm]
      let suf : Fin (k - (u.1.1 + 1)) → V := fun r ↦ b ⟨u.1.1 + 1 + r.1, by omega⟩
      have hsub : k + 1 - (u.1.1 + 1) = (k - (u.1.1 + 1)) + 1 := by omega
      have har := arDist_cast_eq' p (c ++ List.ofFn u.2) hsub
        (fun r ↦ Fin.snoc (α := fun _ ↦ V) b x ⟨u.1.1 + 1 + r.1, by omega⟩) (Fin.snoc suf x)
        fun r ↦ by
          by_cases hr : r.1 < k - (u.1.1 + 1)
          · have h1 : (⟨u.1.1 + 1 + r.1, by omega⟩ : Fin (k + 1)) =
              Fin.castSucc ⟨u.1.1 + 1 + r.1, by omega⟩ := rfl
            have h2 : (⟨r.1, hsub ▸ r.2⟩ : Fin ((k - (u.1.1 + 1)) + 1)) =
              Fin.castSucc ⟨r.1, hr⟩ := rfl
            rw [h1, Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
          · have h1 : (⟨u.1.1 + 1 + r.1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            have h2 : (⟨r.1, hsub ▸ r.2⟩ : Fin ((k - (u.1.1 + 1)) + 1)) = Fin.last _ :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            rw [h1, h2, Fin.snoc_last, Fin.snoc_last]
      have hlist : List.ofFn u.2 ++ List.ofFn suf = List.ofFn b := by
        refine List.ext_getElem (by simp; omega) fun m hm1 hm2 ↦ ?_
        simp only [List.length_append, List.length_ofFn] at hm1 hm2
        rw [List.getElem_append]; simp only [List.length_ofFn, List.getElem_ofFn]
        split_ifs with hmu <;> [exact hm ⟨m, hmu⟩; exact congrArg b (Fin.ext (by dsimp; omega))]
      rw [har, arDist_snoc, List.append_assoc, hlist, ENNReal.toReal_mul]
    · rw [ite_eq_right fun h ↦ hm (hpre_iff.mp h), ite_eq_right hm, zero_mul]
  have hgeB : (∑ u : NonemptySeq V L with ¬ u.1.1 < k, (μ u).toReal * B u) = tailMass μ v_k := by
    dsimp only [tailMass]
    have hpe : properExtensions {v_k} =
        Finset.univ.filter (fun u : NonemptySeq V L ↦ v_k ≤ initNonempty u) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_properExtensions_singleton_iff v_k u
    rw [hpe, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hku : u.1.1 < k
    · have hnot : ¬ v_k ≤ initNonempty u := fun h ↦ absurd (length_le_of_le h) (not_le.mpr hku)
      simp [hku, hnot]
    · have hle_k : k ≤ u.1.1 := not_lt.mp hku
      have hB : B u = if v_k ≤ initNonempty u then 1 else 0 := by
        dsimp only [B]
        rw [sum_arDist_extendNonempty_filter p c u hk0 b, dite_eq_right (by omega)]
        have hc : (∀ j : Fin k, u.2 ⟨j.1, by omega⟩ = b j) ↔ v_k ≤ initNonempty u := by
          rw [← isPrefix_iff_le, isPrefix_def]
          simp only [v_k, initNonempty_fst, hle_k, exists_true_left, initNonempty_snd]
          exact forall_congr' fun _ ↦ eq_comm
        by_cases h : v_k ≤ initNonempty u
        · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
        · rw [ite_eq_right fun h' ↦ h (hc.mp h'), ite_eq_right h]
      rw [ite_eq_left hku, hB]; split_ifs <;> ring
  have hgeA : (∑ u : NonemptySeq V L with ¬ u.1.1 < k, (μ u).toReal * A u) =
      tailMass μ v_k1 + (μ (mkNonempty v_k x)).toReal := by
    have hpe : properExtensions {v_k1} =
        Finset.univ.filter (fun u : NonemptySeq V L ↦ v_k1 ≤ initNonempty u) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_properExtensions_singleton_iff v_k1 u
    have hsum_split :
        (∑ u : NonemptySeq V L with ¬ u.1.1 < k, (μ u).toReal * A u) =
        (∑ u : NonemptySeq V L, if v_k1 ≤ initNonempty u then (μ u).toReal else 0) +
          ∑ u : NonemptySeq V L, if u = mkNonempty v_k x then (μ u).toReal else 0 := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hku : u.1.1 < k
      · have hnot1 : ¬ v_k1 ≤ initNonempty u :=
          fun h ↦ absurd (length_le_of_le h) (by dsimp [v_k1]; omega)
        have hne : u ≠ mkNonempty v_k x := fun h ↦ by subst h; dsimp [v_k] at hku; omega
        simp [hku, hnot1, hne]
      · have hle_k : k ≤ u.1.1 := not_lt.mp hku
        rw [ite_eq_left hku]
        rcases eq_or_lt_of_le hle_k with heq | hgt
        · have hnot1 : ¬ v_k1 ≤ initNonempty u :=
            fun h ↦ absurd (length_le_of_le h) (by dsimp [v_k1]; omega)
          have hA : A u = if u = mkNonempty v_k x then 1 else 0 := by
            dsimp only [A]
            rw [sum_arDist_extendNonempty_filter p c u hk1 (Fin.snoc b x),
              dite_eq_left (by omega)]
            have h0 : arDist p (c ++ List.ofFn u.2) (k + 1 - (u.1.1 + 1))
                (fun r ↦ Fin.snoc (α := fun _ ↦ V) b x ⟨u.1.1 + 1 + r.1, by omega⟩) =
                arDist p (c ++ List.ofFn u.2) 0 Fin.elim0 :=
              arDist_cast_eq' p (c ++ List.ofFn u.2) (by omega) _ Fin.elim0 fun j ↦
                absurd j.2 (by omega)
            rw [h0, arDist_zero, PMF.pure_apply_self, ENNReal.toReal_one]
            have hiff : (∀ r : Fin (u.1.1 + 1),
                u.2 r = Fin.snoc (α := fun _ ↦ V) b x ⟨r.1, by omega⟩) ↔
                u = mkNonempty v_k x := by
              rw [nonemptySeq_eq_iff]
              exact ⟨fun hr ↦ ⟨heq.symm, fun j ↦ hr ⟨j.1, by omega⟩⟩,
                fun ⟨_, hr⟩ j ↦ hr ⟨j.1, by omega⟩⟩
            by_cases hu : u = mkNonempty v_k x
            · rw [ite_eq_left (hiff.mpr hu), ite_eq_left hu]
            · rw [ite_eq_right fun h ↦ hu (hiff.mp h), ite_eq_right hu]
          rw [hA, ite_eq_right hnot1, zero_add]; split_ifs <;> ring
        · have hne : u ≠ mkNonempty v_k x := fun h ↦ by subst h; dsimp [v_k] at hgt; omega
          have hA : A u = if v_k1 ≤ initNonempty u then 1 else 0 := by
            dsimp only [A]
            rw [sum_arDist_extendNonempty_filter p c u hk1 (Fin.snoc b x),
              dite_eq_right (by omega)]
            have hiff : (∀ j : Fin (k + 1),
                u.2 ⟨j.1, by omega⟩ = Fin.snoc (α := fun _ ↦ V) b x j) ↔
                v_k1 ≤ initNonempty u := by
              rw [← isPrefix_iff_le, isPrefix_def]
              simp only [v_k1, initNonempty_fst, Nat.succ_le_of_lt hgt, exists_true_left,
                initNonempty_snd]
              exact forall_congr' fun _ ↦ eq_comm
            by_cases hv : v_k1 ≤ initNonempty u
            · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv]
            · rw [ite_eq_right fun h ↦ hv (hiff.mp h), ite_eq_right hv]
          rw [hA, ite_eq_right hne, add_zero]; split_ifs <;> ring
    rw [hsum_split, Finset.sum_ite_eq' Finset.univ (mkNonempty v_k x) (fun u ↦ (μ u).toReal)]
    simp only [Finset.mem_univ, ↓reduceIte]
    dsimp only [tailMass]; rw [hpe, Finset.sum_filter]
  have hsplitA := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : NonemptySeq V L ↦ u.1.1 < k) (fun u ↦ (μ u).toReal * A u)).symm
  have hsplitB := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : NonemptySeq V L ↦ u.1.1 < k) (fun u ↦ (μ u).toReal * B u)).symm
  have hlt_sum :
      (∑ u : NonemptySeq V L with u.1.1 < k, (μ u).toReal * A u) =
      (∑ u : NonemptySeq V L with u.1.1 < k, (μ u).toReal * B u) * px := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [hlt_eq u (Finset.mem_filter.mp hu).2, mul_assoc]
  rw [hsplitA, hsplitB, add_mul, hlt_sum, hgeA, hgeB] at htot; linarith

private lemma tailMass_le_arDist_mul_bvWeight {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ}
    {ψ : SinglePathRule V L} (hψ : ValidSinglePath p q c L ψ) (v : BoundedSeq V L) :
    tailMass ((arDist q c L).bind ψ) v ≤ (arDist q c v.1.1 v.2).toReal * bvWeight p q c v := by
  rcases (validSinglePath_iff p q c L ψ).mp hψ with ⟨hpref, htarg⟩
  have haux : ∀ (k : ℕ) (hk : k ≤ L) (b : Fin k → V),
      tailMass ((arDist q c L).bind ψ) ⟨⟨k, Nat.lt_succ_of_le hk⟩, b⟩ ≤
        (arDist q c k b).toReal * bvWeightAux p q c k b := by
    intro k; induction k with
    | zero =>
        intro hk b; rw [bvWeightAux_zero, mul_one]
        exact tailMass_le_arDist_of_singlePrefixMatching q c hpref _
    | succ k ih =>
        intro hk a
        let b : Fin k → V := Fin.init a
        let x : V := a (Fin.last k)
        have ha : a = Fin.snoc b x := (Fin.snoc_init_self a).symm
        have hseq : (⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, a⟩ : BoundedSeq V L) =
            ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, Fin.snoc b x⟩ :=
          boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ congrFun ha j⟩
        rw [hseq]
        change tailMass _ _ ≤ (arDist q c (k + 1) a).toReal * bvWeightAux p q c (k + 1) a
        rw [ha]
        have h1 : tailMass ((arDist q c L).bind ψ)
            ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, Fin.snoc b x⟩ ≤
            (arDist q c (k + 1) (Fin.snoc b x)).toReal :=
          tailMass_le_arDist_of_singlePrefixMatching q c hpref _
        have hrec := tailMass_snoc_add_eq p c ((arDist q c L).bind ψ) htarg hk b x
        have hnonneg : 0 ≤ (((arDist q c L).bind ψ)
            (mkNonempty ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, b⟩ x)).toReal :=
          ENNReal.toReal_nonneg
        have h2 : tailMass ((arDist q c L).bind ψ)
            ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, Fin.snoc b x⟩ ≤
            ((arDist q c k b).toReal * bvWeightAux p q c k b) * (p (c ++ List.ofFn b) x).toReal :=
          (by linarith : tailMass ((arDist q c L).bind ψ)
            ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, Fin.snoc b x⟩ ≤
            tailMass ((arDist q c L).bind ψ)
              ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, b⟩ *
              (p (c ++ List.ofFn b) x).toReal).trans
            (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk) b) ENNReal.toReal_nonneg)
        have hstep : (arDist q c (k + 1) (Fin.snoc b x)).toReal *
            bvWeightAux p q c (k + 1) (Fin.snoc b x) =
            min (arDist q c (k + 1) (Fin.snoc b x)).toReal
              (((arDist q c k b).toReal * bvWeightAux p q c k b) *
                (p (c ++ List.ofFn b) x).toReal) := by
          rw [arDist_snoc, ENNReal.toReal_mul, mul_assoc, toReal_mul_bvWeightAux_snoc,
            mul_min_of_nonneg _ _ ENNReal.toReal_nonneg, mul_assoc]
        rw [hstep]; exact le_min h1 h2
  have hv_eq : (⟨⟨v.1.1, Nat.lt_succ_of_le (Fin.is_le v.1)⟩, v.2⟩ : BoundedSeq V L) = v :=
    boundedSeq_eq_iff.mpr ⟨rfl, fun _ ↦ rfl⟩
  have hfin := haux v.1.1 (Fin.is_le v.1) v.2
  rw [bvWeight_def]; rwa [hv_eq] at hfin

/-- **Unconditional single-path optimality of block verification.** Every valid single-path
verification rule `ψ` has block efficiency at most that of `blockVerificationRule`, with no
support assumptions on `p` or `q`. -/
theorem blockEfficiency_le_blockVerificationRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (ψ : SinglePathRule V L) (hψ : ValidSinglePath p q c L ψ) :
    blockEfficiency q c L 1 (singlePathEquivMultiPathOne V L ψ) ≤
      blockEfficiency q c L 1
        (singlePathEquivMultiPathOne V L (blockVerificationRule p q c L)) := by
  rw [blockEfficiency_apply, outputDist_singlePathEquivMultiPathOne,
    sum_toReal_mul_len_eq_sum_tailMass, blockEfficiency_blockVerificationRule]
  exact Finset.sum_le_sum fun v _ ↦ tailMass_le_arDist_mul_bvWeight p q c hψ v

/-- Global optimality of `blockVerificationAlg` among all valid global single-path verification
algorithms. -/
theorem isValidSinglePathAlg_optimal_blockVerificationAlg {V : Type*} [Fintype V]
    {Ψ : GlobalSinglePathAlg V} (hΨ : IsValidSinglePathAlg Ψ)
    (p q : List V → PMF V) (c : List V) (L : ℕ) :
    blockEfficiency q c L 1 (singlePathEquivMultiPathOne V L (Ψ p q c L)) ≤
      blockEfficiency q c L 1
        (singlePathEquivMultiPathOne V L (blockVerificationAlg p q c L)) := by
  rw [blockVerificationAlg_apply]
  exact blockEfficiency_le_blockVerificationRule p q c L (Ψ p q c L)
    ((isValidSinglePathAlg_iff Ψ).mp hΨ p q c L)

/-- Under `FullSupportOn p c`, the target-weighted node budget of `blockVerificationRule` at any
bounded prefix `u` equals `(arDist q c u.1.1 u.2).toReal * bvWeight p q c u`. -/
theorem nodeBudget_mul_arDist_blockVerificationRule {V : Type*} [Fintype V]
    {p : List V → PMF V} {c : List V} (hp : FullSupportOn p c)
    (q : List V → PMF V) (L : ℕ) (u : BoundedSeq V L) :
    nodeBudget p q c L 1
        (singlePathEquivMultiPathOne V L (blockVerificationRule p q c L)) (castSuccBounded u) *
      (arDist p c u.1.1 u.2).toReal =
    (arDist q c u.1.1 u.2).toReal * bvWeight p q c u := by
  let φ := singlePathEquivMultiPathOne V L (blockVerificationRule p q c L)
  have htarg : (outputDist q c L 1 φ).bind
      (fun w ↦ (arDist p (c ++ List.ofFn w.2) (L - w.1.1)).map (extendNonempty w)) =
      arDist p c (L + 1) := by
    rw [outputDist_singlePathEquivMultiPathOne]
    exact ((validSinglePath_iff p q c L _).mp (validSinglePath_blockVerificationRule p q c L)).2
  have hnb_eq : ∀ (k : ℕ) (hk : k ≤ L) (b : Fin k → V),
      nodeBudget p q c L 1 φ (castSuccBounded ⟨⟨k, Nat.lt_succ_of_le hk⟩, b⟩) *
        (arDist p c k b).toReal =
      tailMass (outputDist q c L 1 φ) ⟨⟨k, Nat.lt_succ_of_le hk⟩, b⟩ := by
    intro k; induction k with
    | zero =>
        intro hk b; obtain rfl : b = Fin.elim0 := Subsingleton.elim _ _
        have hemp : castSuccBounded (⟨⟨0, Nat.lt_succ_of_le hk⟩, Fin.elim0⟩ : BoundedSeq V L) =
            emptyBoundedSeq V (L + 1) := boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ Fin.elim0 j⟩
        have hpe : properExtensions
            ({(⟨⟨0, Nat.lt_succ_of_le hk⟩, Fin.elim0⟩ : BoundedSeq V L)} : Finset _) =
            Finset.univ := by
          ext w; rw [mem_properExtensions_singleton_iff]
          exact iff_of_true ⟨Nat.zero_le _, fun j ↦ Fin.elim0 j⟩ (Finset.mem_univ w)
        dsimp only [tailMass]
        rw [hemp, nodeBudget_empty, arDist_zero, PMF.pure_apply_self, ENNReal.toReal_one,
          mul_one, hpe, PMF.sum_toReal_eq_one]
    | succ k ih =>
        intro hk a
        let b : Fin k → V := Fin.init a
        let x : V := a (Fin.last k)
        have ha : a = Fin.snoc b x := (Fin.snoc_init_self a).symm
        let v_k : BoundedSeq V L := ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, b⟩
        let v_k1 : BoundedSeq V L := ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, Fin.snoc b x⟩
        have hdrop := toReal_outputDist_eq_nodeBudget_sub hp q L 1 φ (mkNonempty v_k x)
        rw [initNonempty_mkNonempty,
          show succBounded (mkNonempty v_k x) = castSuccBounded v_k1 from
            boundedSeq_eq_iff.mpr ⟨rfl, fun _ ↦ rfl⟩] at hdrop
        have har_snoc : (arDist p c ((mkNonempty v_k x).1.1 + 1) (mkNonempty v_k x).2).toReal =
            (arDist p c k b).toReal * (p (c ++ List.ofFn b) x).toReal := by
          change (arDist p c (k + 1) (Fin.snoc b x)).toReal = _
          rw [arDist_snoc, ENNReal.toReal_mul]
        rw [har_snoc] at hdrop
        have hih : nodeBudget p q c L 1 φ (castSuccBounded v_k) * (arDist p c k b).toReal =
            tailMass (outputDist q c L 1 φ) v_k := ih (Nat.le_of_succ_le hk) b
        have hrec := tailMass_snoc_add_eq p c (outputDist q c L 1 φ) htarg hk b x
        dsimp only at hrec
        have hcast : castSuccBounded ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, a⟩ =
            castSuccBounded v_k1 := boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ congrFun ha j⟩
        have hseq : (⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, a⟩ : BoundedSeq V L) = v_k1 :=
          boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ congrFun ha j⟩
        rw [hcast, hseq, show a = Fin.snoc b x from ha, arDist_snoc, ENNReal.toReal_mul]
        calc nodeBudget p q c L 1 φ (castSuccBounded v_k1) *
              ((arDist p c k b).toReal * (p (c ++ List.ofFn b) x).toReal)
          _ = nodeBudget p q c L 1 φ (castSuccBounded v_k) * (arDist p c k b).toReal *
                (p (c ++ List.ofFn b) x).toReal -
              (nodeBudget p q c L 1 φ (castSuccBounded v_k) -
                nodeBudget p q c L 1 φ (castSuccBounded v_k1)) *
                ((arDist p c k b).toReal * (p (c ++ List.ofFn b) x).toReal) := by ring
          _ = tailMass (outputDist q c L 1 φ) v_k * (p (c ++ List.ofFn b) x).toReal -
              (outputDist q c L 1 φ (mkNonempty v_k x)).toReal := by rw [hih, ← hdrop]
          _ = tailMass (outputDist q c L 1 φ) v_k1 := by linarith
  rw [← tailMass_blockVerificationRule p q c u]; exact hnb_eq u.1.1 (Fin.is_le u.1) u.2

/-- Pointwise dominance in the single-path linear program: for every feasible node-budget vector
`D` in `SinglePathLPFeasible p q c L`, `D (castSuccBounded u) * (arDist p c u.1.1 u.2).toReal` is
at most `(arDist q c u.1.1 u.2).toReal * bvWeight p q c u`. -/
theorem nodeBudget_mul_arDist_le_bvWeight_mul_arDist {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    {D : BoundedSeq V (L + 1) → ℝ} (hD : SinglePathLPFeasible p q c L D)
    (u : BoundedSeq V L) :
    D (castSuccBounded u) * (arDist p c u.1.1 u.2).toReal ≤
      (arDist q c u.1.1 u.2).toReal * bvWeight p q c u := by
  rcases (singlePathLPFeasible_iff p q c L D).mp hD with ⟨h0, hmono, _, hbound⟩
  obtain ⟨v₀, _⟩ := (p c).support_nonempty
  have haux : ∀ (k : ℕ) (hk : k ≤ L) (b : Fin k → V),
      D (castSuccBounded ⟨⟨k, Nat.lt_succ_of_le hk⟩, b⟩) * (arDist p c k b).toReal ≤
        (arDist q c k b).toReal * bvWeightAux p q c k b := by
    intro k; induction k with
    | zero =>
        intro hk b; obtain rfl : b = Fin.elim0 := Subsingleton.elim _ _
        have hemp : castSuccBounded (⟨⟨0, Nat.lt_succ_of_le hk⟩, Fin.elim0⟩ : BoundedSeq V L) =
            emptyBoundedSeq V (L + 1) := boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ Fin.elim0 j⟩
        rw [hemp, h0, arDist_zero, arDist_zero, PMF.pure_apply_self, ENNReal.toReal_one,
          bvWeightAux_zero, mul_one]
    | succ k ih =>
        intro hk a
        let b : Fin k → V := Fin.init a
        let x : V := a (Fin.last k)
        have ha : a = Fin.snoc b x := (Fin.snoc_init_self a).symm
        let v_k : BoundedSeq V L := ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, b⟩
        let v_k1 : BoundedSeq V L := ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, Fin.snoc b x⟩
        let full_a : Fin (L + 1) → V := extendNonempty (mkNonempty v_k x) (fun _ ↦ v₀)
        let i_k : Fin (L + 1) := ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
        have hcast0 : pathPrefix full_a i_k.castSucc = castSuccBounded v_k := by
          refine boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ ?_⟩
          have hj_lt : j.1 < k := j.2
          have hpp : (pathPrefix full_a i_k.castSucc).2 j =
              full_a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le i_k.castSucc)⟩ :=
            pathPrefix_snd full_a i_k.castSucc j
          have hex :=
            extendNonempty_left (mkNonempty v_k x) (fun _ ↦ v₀) ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩
          have hidx : (⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le i_k.castSucc)⟩ : Fin (L + 1)) =
              ⟨j.1, by omega⟩ := rfl
          change (pathPrefix full_a i_k.castSucc).2 j = v_k.2 ⟨j.1, hj_lt⟩
          rw [hpp, hidx]; dsimp only [full_a]; rw [hex, mkNonempty_snd]
          exact @Fin.snoc_castSucc k (fun _ ↦ V) x b ⟨j.1, hj_lt⟩
        have hcast1 : pathPrefix full_a i_k.succ = castSuccBounded v_k1 := by
          refine boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ ?_⟩
          have hpp : (pathPrefix full_a i_k.succ).2 j =
              full_a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le i_k.succ)⟩ :=
            pathPrefix_snd full_a i_k.succ j
          have hex := extendNonempty_left (mkNonempty v_k x) (fun _ ↦ v₀)
            ⟨j.1, j.2⟩
          have hidx : (⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le i_k.succ)⟩ : Fin (L + 1)) =
              ⟨j.1, by omega⟩ := rfl
          change (pathPrefix full_a i_k.succ).2 j = v_k1.2 ⟨j.1, j.2⟩
          rw [hpp, hidx]; dsimp only [full_a]; rw [hex]; rfl
        have hD_le : D (castSuccBounded v_k1) ≤ D (castSuccBounded v_k) := by
          have hm := hmono full_a i_k; rwa [hcast0, hcast1] at hm
        have hle1 : D (castSuccBounded v_k1) * (arDist p c (k + 1) (Fin.snoc b x)).toReal ≤
            (arDist q c (k + 1) (Fin.snoc b x)).toReal := hbound v_k1
        have hle2 : D (castSuccBounded v_k1) * (arDist p c (k + 1) (Fin.snoc b x)).toReal ≤
            ((arDist q c k b).toReal * bvWeightAux p q c k b) *
              (p (c ++ List.ofFn b) x).toReal := by
          calc D (castSuccBounded v_k1) * (arDist p c (k + 1) (Fin.snoc b x)).toReal
            _ ≤ D (castSuccBounded v_k) * (arDist p c (k + 1) (Fin.snoc b x)).toReal :=
                mul_le_mul_of_nonneg_right hD_le ENNReal.toReal_nonneg
            _ = (D (castSuccBounded v_k) * (arDist p c k b).toReal) *
                (p (c ++ List.ofFn b) x).toReal := by
                rw [arDist_snoc, ENNReal.toReal_mul, mul_assoc]
            _ ≤ ((arDist q c k b).toReal * bvWeightAux p q c k b) *
                (p (c ++ List.ofFn b) x).toReal :=
                mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk) b) ENNReal.toReal_nonneg
        have hstep : (arDist q c (k + 1) (Fin.snoc b x)).toReal *
            bvWeightAux p q c (k + 1) (Fin.snoc b x) =
            min (arDist q c (k + 1) (Fin.snoc b x)).toReal
              (((arDist q c k b).toReal * bvWeightAux p q c k b) *
                (p (c ++ List.ofFn b) x).toReal) := by
          rw [arDist_snoc, ENNReal.toReal_mul, mul_assoc, toReal_mul_bvWeightAux_snoc,
            mul_min_of_nonneg _ _ ENNReal.toReal_nonneg, mul_assoc]
        have hcast : castSuccBounded ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, a⟩ =
            castSuccBounded v_k1 := boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ congrFun ha j⟩
        rw [hcast, show a = Fin.snoc b x from ha, hstep]; exact le_min hle1 hle2
  have hu_eq : (⟨⟨u.1.1, Nat.lt_succ_of_le (Fin.is_le u.1)⟩, u.2⟩ : BoundedSeq V L) = u :=
    boundedSeq_eq_iff.mpr ⟨rfl, fun _ ↦ rfl⟩
  have hfin := haux u.1.1 (Fin.is_le u.1) u.2
  rw [bvWeight_def]; rwa [hu_eq] at hfin

end BVOptimality

section BVCounterexample

/-- Explicit counterexample on `Bool` (`L = 2`, full-support i.i.d. `p` and `q`) showing that
omitting the weight factor `w` in the residual mass formula breaks the conditional prefix
tail-acceptance identity (`2 / 3 ≠ 1 / 2`) and invalidates the resulting single-path verification
rule. -/
theorem exists_unweighted_bvResidualMass_failure :
    ∃ (p q : List Bool → PMF Bool),
      FullSupport p ∧ FullSupport q ∧
      let c : List Bool := []
      let L : ℕ := 2
      let rUnw : List Bool → ℝ := fun s ↦
        ∑ x : Bool, max ((p (c ++ s) x).toReal - (q (c ++ s) x).toReal) 0
      let hUnw : (Fin L → Bool) → Fin (L + 1) → ℝ := fun x i ↦
        if i.1 < L then
          let w := bvWeight p q c (pathPrefix x i)
          let r := rUnw (List.ofFn (pathPrefix x i).2)
          if 1 - w + r = 0 then 1 else r / (1 - w + r)
        else bvWeight p q c (pathPrefix x (Fin.last L))
      let stopUnw : (Fin L → Bool) → Fin (L + 1) → ℝ := fun x i ↦
        hUnw x i * ∏ j : Fin (L + 1) with i < j, (1 - hUnw x j)
      ∃ (hstop : ∀ x : Fin L → Bool,
          (∑ i : Fin (L + 1), ENNReal.ofReal (stopUnw x i)) = 1),
        let ψUnw : SinglePathRule Bool L := fun x ↦
          (PMF.ofFintype (fun i ↦ ENNReal.ofReal (stopUnw x i)) (hstop x)).bind fun i ↦
            (if i.1 < L then
              bvResidualPMF p q c (bvWeight p q c (pathPrefix x i))
                (List.ofFn (pathPrefix x i).2)
            else p (c ++ List.ofFn x)).map (mkNonempty (pathPrefix x i))
        let a₁ : Fin 1 → Bool := fun _ ↦ false
        (∑ x : Fin L → Bool with x 0 = false,
            (arDist q c L x).toReal * ∑ k : Fin (L + 1) with 1 ≤ k.1, stopUnw x k) /
          (arDist q c 1 a₁).toReal = 2 / 3 ∧
        bvWeightAux p q c 1 a₁ = 1 / 2 ∧
        ¬ ValidSinglePath p q c L ψUnw := by
  let pDist : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ ENNReal.ofReal (if b then (3 / 4 : ℝ) else 1 / 4))
    (by rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  let qDist : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2 : ℝ))
    (by rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  let p : List Bool → PMF Bool := fun _ ↦ pDist
  let q : List Bool → PMF Bool := fun _ ↦ qDist
  have hp_fs : FullSupport p := fun _ b ↦ by
    change 0 < ENNReal.ofReal (if b then (3 / 4 : ℝ) else 1 / 4)
    exact ENNReal.ofReal_pos.mpr (by cases b <;> norm_num)
  have hq_fs : FullSupport q := fun _ _ ↦ by
    change 0 < ENNReal.ofReal (1 / 2 : ℝ); exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hp_eval : ∀ (s : List Bool) (b : Bool),
      (p s b).toReal = if b then (3 / 4 : ℝ) else 1 / 4 := fun _ b ↦ by
    change (ENNReal.ofReal (if b then (3 / 4 : ℝ) else 1 / 4)).toReal = _
    exact ENNReal.toReal_ofReal (by cases b <;> norm_num)
  have hq_eval : ∀ (s : List Bool) (b : Bool), (q s b).toReal = 1 / 2 := fun _ _ ↦
    ENNReal.toReal_ofReal (by norm_num)
  refine ⟨p, q, hp_fs, hq_fs, ?_⟩; dsimp only
  let rUnw : List Bool → ℝ := fun s ↦
    ∑ x : Bool, max ((p ([] ++ s) x).toReal - (q ([] ++ s) x).toReal) 0
  let hUnw : (Fin 2 → Bool) → Fin 3 → ℝ := fun x i ↦
    if i.1 < 2 then
      let w := bvWeight p q [] (pathPrefix x i)
      let r := rUnw (List.ofFn (pathPrefix x i).2)
      if 1 - w + r = 0 then 1 else r / (1 - w + r)
    else bvWeight p q [] (pathPrefix x (Fin.last 2))
  let stopUnw : (Fin 2 → Bool) → Fin 3 → ℝ := fun x i ↦
    hUnw x i * ∏ j : Fin 3 with i < j, (1 - hUnw x j)
  have hrUnw : ∀ s : List Bool, rUnw s = 1 / 4 := fun s ↦ by
    simp only [rUnw, Fintype.sum_bool, hp_eval, hq_eval]; norm_num
  have hh0 : ∀ (x : Fin 2 → Bool) (i : Fin 3), 0 ≤ hUnw x i := fun x i ↦ by
    dsimp only [hUnw]; simp only [hrUnw]; split_ifs
    · exact zero_le_one
    · exact div_nonneg (by norm_num)
        (by have := bvWeight_le_one p q [] (pathPrefix x i); linarith)
    · exact bvWeight_nonneg p q [] _
  have hh1 : ∀ (x : Fin 2 → Bool) (i : Fin 3), hUnw x i ≤ 1 := fun x i ↦ by
    dsimp only [hUnw]; simp only [hrUnw]; split_ifs
    · exact le_rfl
    · have hw := bvWeight_le_one p q [] (pathPrefix x i)
      exact (div_le_one (by linarith)).mpr (by linarith)
    · exact bvWeight_le_one p q [] _
  have hh_zero : ∀ x : Fin 2 → Bool, hUnw x 0 = 1 := fun x ↦ by
    dsimp only [hUnw]; simp only [hrUnw, pathPrefix_zero, bvWeight_empty]; norm_num
  have hstop0 : ∀ (x : Fin 2 → Bool) (i : Fin 3), 0 ≤ stopUnw x i := fun x i ↦
    mul_nonneg (hh0 x i) (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hh1 x j))
  have hstop : ∀ x : Fin 2 → Bool, (∑ i : Fin 3, ENNReal.ofReal (stopUnw x i)) = 1 := fun x ↦ by
    have hge := sum_longestAccepted_ge' (hUnw x) 3 0 rfl (by omega)
    have huniv : (Finset.univ.filter fun j : Fin 3 ↦ 0 ≤ j.1) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ Nat.zero_le j.1
    rw [huniv, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3))
      (by rw [hh_zero x, sub_self]), sub_zero] at hge
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hstop0 x i, hge, ENNReal.ofReal_one]
  refine ⟨hstop, ?_⟩
  let ψUnw : SinglePathRule Bool 2 := fun x ↦
    (PMF.ofFintype (fun i ↦ ENNReal.ofReal (stopUnw x i)) (hstop x)).bind fun i ↦
      (if i.1 < 2 then
        bvResidualPMF p q [] (bvWeight p q [] (pathPrefix x i)) (List.ofFn (pathPrefix x i).2)
      else p ([] ++ List.ofFn x)).map (mkNonempty (pathPrefix x i))
  let a₁ : Fin 1 → Bool := fun _ ↦ false
  have hwa₁ : bvWeightAux p q [] 1 a₁ = 1 / 2 := by
    rw [bvWeightAux_succ, bvWeightAux_zero]; simp only [hp_eval, hq_eval]
    dsimp only [a₁]; norm_num
  have hqa₁ : (arDist q [] 1 a₁).toReal = 1 / 2 := by
    rw [toReal_arDist_apply, Fin.prod_univ_one]; simp only [hq_eval]
  have hq2 : ∀ x : Fin 2 → Bool, (arDist q [] 2 x).toReal = 1 / 4 := fun x ↦ by
    rw [toReal_arDist_apply, Fin.prod_univ_two]; simp only [hq_eval]; norm_num
  let x_ff : Fin 2 → Bool := fun _ ↦ false
  let x_ft : Fin 2 → Bool := Fin.snoc a₁ true
  have hfilt_x : (Finset.univ.filter fun x : Fin 2 → Bool ↦ x 0 = false) = {x_ff, x_ft} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hx0 ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ rfl) (fun e ↦ e ▸ rfl)⟩
    cases hx1 : x 1
    · left; ext j; fin_cases j <;> assumption
    · right; ext j; fin_cases j <;> assumption
  have hne_x : x_ff ≠ x_ft := fun h ↦
    Bool.noConfusion (congrFun h 1 : (false : Bool) = true)
  have htail_x : ∀ x : Fin 2 → Bool, x 0 = false →
      (∑ k : Fin 3 with 1 ≤ k.1, stopUnw x k) =
        1 - (2 / 3 : ℝ) * (1 - bvWeightAux p q [] 2 x) := fun x hx0 ↦ by
    have hge := sum_longestAccepted_ge' (hUnw x) 2 1 rfl (by omega)
    change (∑ k : Fin 3 with 1 ≤ k.1, stopUnw x k) = _ at hge
    have hprod : (∏ j : Fin 3 with 1 ≤ j.1, (1 - hUnw x j)) =
        (1 - hUnw x 1) * (1 - hUnw x 2) := by
      have hf : (Finset.univ.filter fun j : Fin 3 ↦ 1 ≤ j.1) = {1, 2} := by decide
      rw [hf, Finset.prod_pair (by decide)]
    have hpre1 : pathPrefix x 1 = ⟨1, a₁⟩ :=
      boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ by fin_cases j; exact hx0⟩
    have hh_x1 : hUnw x 1 = 1 / 3 := by
      dsimp only [hUnw]; simp only [hrUnw]
      change (if (1 : ℕ) < 2 then _ else _) = 1 / 3
      rw [ite_eq_left (by omega), hpre1, bvWeight_def]
      simp only [Fin.val_one]
      rw [hwa₁]; norm_num
    have hh_x2 : hUnw x 2 = bvWeightAux p q [] 2 x := by
      dsimp only [hUnw]
      change (if (2 : ℕ) < 2 then _ else _) = _
      rw [ite_eq_right (by omega), bvWeight_def]
      exact congrArg (bvWeightAux p q [] 2) (funext fun _ ↦ rfl)
    rw [hge, hprod, hh_x1, hh_x2]; ring
  have hw_ff : bvWeightAux p q [] 2 x_ff = 1 / 4 := by
    have hinit : Fin.init x_ff = a₁ := by ext j; fin_cases j; rfl
    rw [bvWeightAux_succ, hinit, hwa₁]; simp only [hp_eval, hq_eval]; dsimp only [x_ff]; norm_num
  have hw_ft : bvWeightAux p q [] 2 x_ft = 3 / 4 := by
    rw [bvWeightAux_snoc, hwa₁]; simp only [hp_eval, hq_eval]; norm_num
  have hsum_val : (∑ x : Fin 2 → Bool with x 0 = false,
      (arDist q [] 2 x).toReal * ∑ k : Fin 3 with 1 ≤ k.1, stopUnw x k) = 1 / 3 := by
    rw [hfilt_x, Finset.sum_pair hne_x, hq2 x_ff, hq2 x_ft,
      htail_x x_ff rfl, htail_x x_ft rfl, hw_ff, hw_ft]
    norm_num
  refine ⟨by rw [hsum_val, hqa₁]; norm_num, hwa₁, fun hval ↦ ?_⟩
  let v₁ : BoundedSeq Bool 2 := ⟨1, a₁⟩
  have hub := tailMass_le_arDist_mul_bvWeight p q [] hval v₁
  have htm := tailMass_stopRule q [] stopUnw hstop0 hstop
    (fun x i ↦ if i.1 < 2 then
      bvResidualPMF p q [] (bvWeight p q [] (pathPrefix x i)) (List.ofFn (pathPrefix x i).2)
    else p ([] ++ List.ofFn x)) v₁
  have hfilt_v₁ : (Finset.univ.filter fun x : Fin 2 → Bool ↦
      ∀ j : Fin v₁.1.1, x ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le v₁.1)⟩ = v₁.2 j) =
      Finset.univ.filter (fun x : Fin 2 → Bool ↦ x 0 = false) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h ⟨0, Nat.zero_lt_one⟩, fun hx0 j ↦ by fin_cases j; exact hx0⟩
  have hrhs_v₁ : (arDist q [] v₁.1.1 v₁.2).toReal * bvWeightAux p q [] v₁.1.1 v₁.2 =
      (arDist q [] 1 a₁).toReal * bvWeightAux p q [] 1 a₁ := rfl
  change tailMass ((arDist q [] 2).bind ψUnw) v₁ = _ at htm
  rw [hfilt_v₁, show v₁.1.1 = 1 from rfl, hsum_val] at htm
  rw [bvWeight_def, hrhs_v₁, hqa₁, hwa₁] at hub
  change tailMass ((arDist q [] 2).bind ψUnw) v₁ ≤ _ at hub
  rw [htm] at hub; linarith

end BVCounterexample

end Papers.arxiv_2602_16961
