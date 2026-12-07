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
public import Papers.arxiv_2602_16961.SkewedDraft
public import Papers.arxiv_2602_16961.VerificationDefs
public import Papers.arxiv_2602_16961.VerificationLP

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Canonical Path-Selection Decomposition and Linearized Multi-Path LP

This module formalizes context-shifted autoregressive conditional models induced by skewed draft
distributions, the composition of a randomized path selection rule with a single-path verification
rule, the canonical decomposition of arbitrary valid `K`-path verification rules into path
selection followed by valid single-path verification against the induced skewed draft model, the
resulting linearization of the submodular multi-path linear program, and a concrete counterexample
showing that canonical decomposition holds at the level of marginal output distributions rather
than pointwise kernel factorization.

## Main declarations

* `skewedConditionalModelAt`, `toReal_skewedConditionalModelAt_step`,
  `toReal_arDist_skewedConditionalModelAt_append`,
  `toReal_arDist_skewedConditionalModelAt_prefix`,
  `toReal_arDist_skewedConditionalModelAt_bounded`, `arDist_skewedConditionalModelAt`,
  `skewedConditionalModelAt_arDist_self`: context-shifted autoregressive next-token model induced
  at context `c` by a length-`L` path distribution `r`, recovery of all prefix marginals and `r`
  itself under `arDist`, and exact fixed-point identity when `r = arDist q c L`.
* `composedMultiPathRule`, `composedMultiPathRule_one`, `prefixMatching_composedMultiPathRule`,
  `outputDist_composedMultiPathRule`, `outputDist_composedMultiPathRule_eq_singlePath`,
  `blockEfficiency_composedMultiPathRule`, `nodeBudget_composedMultiPathRule`,
  `validMultiPath_composedMultiPathRule`: `K`-path verification rule formed by sampling a path
  index via `Γ` and applying single-path rule `ψ` to the chosen draft path.
* `exists_pathSelection_validSinglePath_of_validMultiPath`,
  `exists_validMultiPath_outputDist_iff`, `exists_validMultiPath_blockEfficiency_iff`: canonical
  decomposition of any valid `K`-path verification rule into path selection `Γ` and valid
  single-path verification `ψ` against `skewedConditionalModelAt q c L (skewedDraft q c L K Γ)`.
* `multiPathLPFeasible_of_realizableSkewedDraft_singlePathLPFeasible`,
  `multiPathLPFeasible_iff_exists_realizableSkewedDraft_singlePathLPFeasible`: equivalence between
  feasibility in the submodular multi-path LP and feasibility in the linearized single-path LP
  under some realizable skewed draft distribution.
* `exists_validMultiPath_not_eq_composedMultiPathRule`: explicit valid `2`-path verification rule
  over `Bool` under uniform full-support models whose kernel does not factorize pointwise as
  `composedMultiPathRule Γ ψ`, illustrating why off-selected path conditioning cancels at the
  marginal output-distribution level.

## Source correspondence

Formalizes context-shifted autoregressive skewed draft conditionals, the canonical path-selection
decomposition lemma and its appendix proof, and the linearized LP equivalence from the multi-path
linear program section and path-selection decomposition appendix of Thomas, Hidary, and Pal,
"Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling"
(`arXiv:2602.16961v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16961

open scoped BigOperators ENNReal

private lemma ennreal_eq_of_toReal_eq' {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : a.toReal = b.toReal) : a = b := by
  rcases (ENNReal.toReal_eq_toReal_iff a b).mp h with rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
  · rfl
  · exact absurd rfl hb
  · exact absurd rfl ha

section ContextShiftedSkewedModel

private lemma sum_ofReal_skewedPrefixMass_div_eq_one {V : Type*} [Fintype V] {L i : ℕ}
    (r : PMF (Fin L → V)) (hlt : i < L) (a : Fin i → V) (hpos : 0 < skewedPrefixMass r hlt.le a) :
    (∑ x : V, ENNReal.ofReal
      (skewedPrefixMass r hlt (Fin.snoc a x) / skewedPrefixMass r hlt.le a)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      div_nonneg (skewedPrefixMass_nonneg r hlt (Fin.snoc a x)) hpos.le,
    ← Finset.sum_div, sum_skewedPrefixMass_succ r hlt a, div_self hpos.ne', ENNReal.ofReal_one]

/-- Context-shifted autoregressive next-token conditional model at context `c` induced by a joint
length-`L` path distribution `r : PMF (Fin L → V)` with fallback model `q`. On histories `h`
extending `c` by fewer than `L` tokens whose suffix after `c` has positive marginal mass under
`r`, the next token is sampled from the conditional ratio of `skewedPrefixMass r`; on zero-mass
prefixes and outside the `L`-step window after `c`, it falls back to `q h`. -/
noncomputable def skewedConditionalModelAt {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ) (r : PMF (Fin L → V)) : List V → PMF V :=
  fun h : List V ↦
    let _ := Classical.decEq V
    if hc : c <+: h then
      if hlt : h.length - c.length < L then
        let a : Fin (h.length - c.length) → V :=
          fun j ↦ h[c.length + j.1]'(by have := hc.length_le; omega)
        if hpos : 0 < skewedPrefixMass r hlt.le a then
          PMF.ofFintype (fun x : V ↦ ENNReal.ofReal
              (skewedPrefixMass r hlt (Fin.snoc a x) / skewedPrefixMass r hlt.le a))
            (sum_ofReal_skewedPrefixMass_div_eq_one r hlt a hpos)
        else q h
      else q h
    else q h

/-- Definitional formula for `skewedConditionalModelAt`. -/
theorem skewedConditionalModelAt_def {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ) (r : PMF (Fin L → V)) :
    skewedConditionalModelAt q c L r = fun h : List V ↦
      let _ := Classical.decEq V
      if hc : c <+: h then
        if hlt : h.length - c.length < L then
          let a : Fin (h.length - c.length) → V :=
            fun j ↦ h[c.length + j.1]'(by have := hc.length_le; omega)
          if hpos : 0 < skewedPrefixMass r hlt.le a then
            PMF.ofFintype (fun x : V ↦ ENNReal.ofReal
                (skewedPrefixMass r hlt (Fin.snoc a x) / skewedPrefixMass r hlt.le a))
              (by rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
                    div_nonneg (skewedPrefixMass_nonneg r hlt (Fin.snoc a x)) hpos.le,
                  ← Finset.sum_div, sum_skewedPrefixMass_succ r hlt a, div_self hpos.ne',
                  ENNReal.ofReal_one])
          else q h
        else q h
      else q h := by rfl

/-- Single-step real-valued conditional probability ratio formula for `skewedConditionalModelAt`
at `c ++ List.ofFn a` when `a : Fin i → V` (`i < L`) has positive marginal mass under `r`. -/
theorem toReal_skewedConditionalModelAt_step {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) {L i : ℕ} (r : PMF (Fin L → V))
    (hlt : i < L) (a : Fin i → V) (hpos : 0 < skewedPrefixMass r hlt.le a) (x : V) :
    (skewedConditionalModelAt q c L r (c ++ List.ofFn a) x).toReal =
      skewedPrefixMass r hlt (Fin.snoc a x) / skewedPrefixMass r hlt.le a := by
  classical
  set h : List V := c ++ List.ofFn a
  have hc : c <+: h := List.prefix_append c (List.ofFn a)
  have hlen : h.length - c.length = i := by simp [h]
  have hlt' : h.length - c.length < L := hlen ▸ hlt
  let a' : Fin (h.length - c.length) → V :=
    fun j ↦ h[c.length + j.1]'(by have := hc.length_le; omega)
  have ha'_eq : ∀ j : Fin (h.length - c.length),
      a' j = a ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen⟩ := fun j ↦ by
    dsimp only [a', h]; rw [List.getElem_append_right (Nat.le_add_right c.length j.1)]; simp
  have hdenom_eq : skewedPrefixMass r hlt'.le a' = skewedPrefixMass r hlt.le a :=
    skewedPrefixMass_congr r hlt'.le hlt.le a' a hlen ha'_eq
  have hpos' : 0 < skewedPrefixMass r hlt'.le a' := hdenom_eq.symm ▸ hpos
  have hlen_succ : h.length - c.length + 1 = i + 1 := congrArg Nat.succ hlen
  have hnum_eq :
      skewedPrefixMass r hlt' (Fin.snoc a' x) = skewedPrefixMass r hlt (Fin.snoc a x) :=
    skewedPrefixMass_congr r hlt' hlt (Fin.snoc a' x) (Fin.snoc a x) hlen_succ fun j ↦ by
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · rw [Fin.snoc_last, show (⟨(Fin.last (h.length - c.length)).1,
            Nat.lt_of_lt_of_eq (Fin.last (h.length - c.length)).2 hlen_succ⟩ : Fin (i + 1)) =
            Fin.last i from Fin.ext (by simp [hlen]), Fin.snoc_last]
      · rw [Fin.snoc_castSucc, show (⟨k.castSucc.1,
            Nat.lt_of_lt_of_eq k.castSucc.2 hlen_succ⟩ : Fin (i + 1)) =
            Fin.castSucc ⟨k.1, Nat.lt_of_lt_of_eq k.2 hlen⟩ from rfl, Fin.snoc_castSucc, ha'_eq]
  have heval : skewedConditionalModelAt q c L r h = PMF.ofFintype (fun y : V ↦ ENNReal.ofReal
      (skewedPrefixMass r hlt' (Fin.snoc a' y) / skewedPrefixMass r hlt'.le a'))
      (sum_ofReal_skewedPrefixMass_div_eq_one r hlt' a' hpos') := by
    rw [skewedConditionalModelAt_def]; dsimp only; split_ifs; rfl
  rw [heval, PMF.ofFintype_apply, hnum_eq, hdenom_eq]
  exact ENNReal.toReal_ofReal (div_nonneg (skewedPrefixMass_nonneg r hlt (Fin.snoc a x)) hpos.le)

/-- Multiplicative suffix factorization for `arDist (skewedConditionalModelAt q c L r)` across
`Fin.append b z` starting from `c ++ List.ofFn b`. -/
theorem toReal_arDist_skewedConditionalModelAt_append {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) {L k m : ℕ} (r : PMF (Fin L → V))
    (hkm : k + m ≤ L) (b : Fin k → V) (z : Fin m → V) :
    skewedPrefixMass r hkm (Fin.append b z) =
      skewedPrefixMass r (Nat.le_trans (Nat.le_add_right k m) hkm) b *
        (arDist (skewedConditionalModelAt q c L r) (c ++ List.ofFn b) m z).toReal := by
  induction m with
  | zero =>
      obtain rfl : z = Fin.elim0 := Subsingleton.elim z Fin.elim0
      rw [arDist_zero, PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, mul_one]
      refine skewedPrefixMass_congr r hkm (Nat.le_trans (Nat.le_add_right k 0) hkm)
        (Fin.append b Fin.elim0) b (Nat.add_zero k) fun j ↦ ?_
      rw [show Fin.append b Fin.elim0 j = Fin.append b Fin.elim0
        (Fin.castAdd 0 ⟨j.1, Nat.lt_of_lt_of_eq j.2 (Nat.add_zero k)⟩) from
        congrArg _ (Fin.ext rfl), Fin.append_left]
  | succ m ih =>
      rw [show z = Fin.snoc (Fin.init z) (z (Fin.last m)) from (Fin.snoc_init_self z).symm,
        arDist_snoc, ENNReal.toReal_mul, ← mul_assoc]
      have hkm' : k + m ≤ L := Nat.le_of_lt hkm
      have hlt : k + m < L := hkm
      have hih : skewedPrefixMass r hkm' (Fin.append b (Fin.init z)) =
          skewedPrefixMass r (Nat.le_trans (Nat.le_add_right k (m + 1)) hkm) b *
            (arDist (skewedConditionalModelAt q c L r)
              (c ++ List.ofFn b) m (Fin.init z)).toReal := ih hkm' (Fin.init z)
      have hlist : (c ++ List.ofFn b) ++ List.ofFn (Fin.init z) =
          c ++ List.ofFn (Fin.append b (Fin.init z)) := by
        rw [List.append_assoc]; congr 1
        refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
        simp only [List.length_append, List.length_ofFn] at hj₁
        simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn]
        split_ifs with hj
        · rw [show (⟨j, hj₁⟩ : Fin (k + m)) = Fin.castAdd m ⟨j, hj⟩ from rfl, Fin.append_left]
        · rw [show (⟨j, hj₁⟩ : Fin (k + m)) = Fin.natAdd k ⟨j - k, by omega⟩ from
            Fin.ext (by dsimp; omega), Fin.append_right]
      have hassoc : k + (m + 1) = (k + m) + 1 := (Nat.add_assoc k m 1).symm
      have happend :
          skewedPrefixMass r hkm (Fin.append b (Fin.snoc (Fin.init z) (z (Fin.last m)))) =
            skewedPrefixMass r hlt (Fin.snoc (Fin.append b (Fin.init z)) (z (Fin.last m))) :=
        skewedPrefixMass_congr r hkm hlt _ _ hassoc fun j ↦ by
          simpa using congrFun (Fin.append_snoc b (Fin.init z) (z (Fin.last m)))
            ⟨j.1, Nat.lt_of_lt_of_eq j.2 hassoc⟩
      rw [← hih, hlist, happend]
      by_cases hpos : 0 < skewedPrefixMass r hkm' (Fin.append b (Fin.init z))
      · rw [toReal_skewedConditionalModelAt_step q c r hlt (Fin.append b (Fin.init z)) hpos
          (z (Fin.last m)), mul_div_cancel₀ _ hpos.ne']
      · have hzero : skewedPrefixMass r hkm' (Fin.append b (Fin.init z)) = 0 :=
          le_antisymm (not_lt.mp hpos) (skewedPrefixMass_nonneg r hkm' _)
        have hsum0 :
            (∑ x : V, skewedPrefixMass r hlt (Fin.snoc (Fin.append b (Fin.init z)) x)) = 0 := by
          rw [sum_skewedPrefixMass_succ r hlt (Fin.append b (Fin.init z)), hzero]
        rw [hzero, zero_mul, Finset.sum_eq_zero_iff_of_nonneg
          (fun x _ ↦ skewedPrefixMass_nonneg r hlt (Fin.snoc (Fin.append b (Fin.init z)) x))
          |>.mp hsum0 (z (Fin.last m)) (Finset.mem_univ _)]

/-- Every prefix marginal of `arDist (skewedConditionalModelAt q c L r) c` of length `i ≤ L`
recovers `skewedPrefixMass r`. -/
theorem toReal_arDist_skewedConditionalModelAt_prefix {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) {L i : ℕ} (r : PMF (Fin L → V))
    (hi : i ≤ L) (a : Fin i → V) :
    (arDist (skewedConditionalModelAt q c L r) c i a).toReal = skewedPrefixMass r hi a := by
  have hi0 : 0 + i ≤ L := by omega
  have happ := toReal_arDist_skewedConditionalModelAt_append q c r hi0 (Fin.elim0 : Fin 0 → V) a
  have ha : skewedPrefixMass r hi0 (Fin.append (Fin.elim0 : Fin 0 → V) a) =
      skewedPrefixMass r hi a :=
    skewedPrefixMass_congr r hi0 hi _ a (Nat.zero_add i) fun j ↦ by
      rw [show Fin.append (Fin.elim0 : Fin 0 → V) a j = Fin.append (Fin.elim0 : Fin 0 → V) a
        (Fin.natAdd 0 ⟨j.1, Nat.lt_of_lt_of_eq j.2 (Nat.zero_add i)⟩) from
        congrArg _ (Fin.ext (by simp)), Fin.append_right]
  rw [skewedPrefixMass_zero r, one_mul, List.ofFn_zero, List.append_nil, ha] at happ
  exact happ.symm

/-- On any `u : BoundedSeq V L`, the autoregressive marginal of `skewedConditionalModelAt q c L r`
from context `c` equals `skewedBoundedMass r u`. -/
theorem toReal_arDist_skewedConditionalModelAt_bounded {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) {L : ℕ} (r : PMF (Fin L → V)) (u : BoundedSeq V L) :
    (arDist (skewedConditionalModelAt q c L r) c u.1.1 u.2).toReal = skewedBoundedMass r u := by
  rw [toReal_arDist_skewedConditionalModelAt_prefix q c r (Fin.is_le u.1) u.2,
    skewedBoundedMass_apply]

/-- Running `arDist` on `skewedConditionalModelAt q c L r` from context `c` for `L` steps
reconstructs `r` identically. -/
theorem arDist_skewedConditionalModelAt {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ) (r : PMF (Fin L → V)) :
    arDist (skewedConditionalModelAt q c L r) c L = r := by
  ext Q; refine ennreal_eq_of_toReal_eq' (PMF.apply_ne_top _ Q) (PMF.apply_ne_top r Q) ?_
  rw [toReal_arDist_skewedConditionalModelAt_prefix q c r le_rfl Q, skewedPrefixMass_last]

/-- When `r` is the base autoregressive draft distribution `arDist q c L` itself, the induced
context-shifted conditional model `skewedConditionalModelAt q c L (arDist q c L)` recovers `q`
identically across all histories. -/
@[simp, grind =]
theorem skewedConditionalModelAt_arDist_self {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ) :
    skewedConditionalModelAt q c L (arDist q c L) = q := by
  classical
  funext h; rw [skewedConditionalModelAt_def]; dsimp only
  split_ifs with hc hlt hpos
  · let a : Fin (h.length - c.length) → V :=
      fun j ↦ h[c.length + j.1]'(by have := hc.length_le; omega)
    have hh_eq : c ++ List.ofFn a = h := by
      rcases hc with ⟨s, rfl⟩; congr 1
      exact List.ext_getElem (by simp [a]) fun _ _ _ ↦ by simp [a]
    have hmass_a : skewedPrefixMass (arDist q c L) hlt.le a =
        (arDist q c (h.length - c.length) a).toReal := by
      rw [skewedPrefixMass_apply, sum_toReal_arDist_prefix q c hlt.le a]
    ext x; rw [PMF.ofFintype_apply]
    have hmass_snoc : skewedPrefixMass (arDist q c L) hlt (Fin.snoc a x) =
        (arDist q c (h.length - c.length) a).toReal * (q h x).toReal := by
      rw [skewedPrefixMass_apply, sum_toReal_arDist_prefix q c hlt (Fin.snoc a x),
        arDist_snoc, ENNReal.toReal_mul, hh_eq]
    change ENNReal.ofReal (skewedPrefixMass (arDist q c L) hlt (Fin.snoc a x) /
      skewedPrefixMass (arDist q c L) hlt.le a) = q h x
    rw [hmass_snoc, hmass_a, mul_div_cancel_left₀ _ (hmass_a ▸ hpos).ne']
    exact ENNReal.ofReal_toReal (PMF.apply_ne_top (q h) x)
  · rfl
  · rfl
  · rfl

end ContextShiftedSkewedModel

section CanonicalPathDecomposition

/-- Multi-path verification rule formed by selecting a draft path index `k ~ Γ X` and running a
single-path verification rule `ψ` on the selected path `X k`. -/
noncomputable def composedMultiPathRule {V : Type*} {L K : ℕ}
    (Γ : PathSelectionRule V L K) (ψ : SinglePathRule V L) : MultiPathRule V L K :=
  fun X ↦ (Γ X).bind (fun k ↦ ψ (X k))

/-- Definitional formula for `composedMultiPathRule`. -/
theorem composedMultiPathRule_def {V : Type*} {L K : ℕ}
    (Γ : PathSelectionRule V L K) (ψ : SinglePathRule V L) :
    composedMultiPathRule Γ ψ = fun X ↦ (Γ X).bind (fun k ↦ ψ (X k)) := by rfl

/-- Pointwise evaluation of `composedMultiPathRule`. -/
@[simp, grind =]
theorem composedMultiPathRule_apply {V : Type*} {L K : ℕ}
    (Γ : PathSelectionRule V L K) (ψ : SinglePathRule V L) (X : Fin K → (Fin L → V)) :
    composedMultiPathRule Γ ψ X = (Γ X).bind (fun k ↦ ψ (X k)) := by rfl

/-- At `K = 1`, composing any path selection rule `Γ` with `ψ` coincides with the canonical
embedding `singlePathEquivMultiPathOne V L ψ`. -/
theorem composedMultiPathRule_one {V : Type*} {L : ℕ}
    (Γ : PathSelectionRule V L 1) (ψ : SinglePathRule V L) :
    composedMultiPathRule Γ ψ = singlePathEquivMultiPathOne V L ψ := by
  funext X; ext u
  rw [composedMultiPathRule_apply, singlePathEquivMultiPathOne_apply, PMF.bind_apply,
    tsum_fintype, Fin.sum_univ_one]
  rw [(Fin.sum_univ_one fun k ↦ Γ X k).symm.trans ((tsum_fintype _).symm.trans (Γ X).tsum_coe),
    one_mul]

/-- Composing any path selection rule `Γ` with a prefix-matching single-path rule `ψ` yields a
prefix-matching multi-path rule. -/
theorem prefixMatching_composedMultiPathRule {V : Type*} {L K : ℕ}
    (Γ : PathSelectionRule V L K) {ψ : SinglePathRule V L} (hψ : SinglePrefixMatching ψ) :
    PrefixMatching (composedMultiPathRule Γ ψ) := by
  rw [prefixMatching_iff]; intro X u hu
  rw [composedMultiPathRule_apply, PMF.mem_support_bind_iff] at hu
  rcases hu with ⟨k, _, huk⟩; exact ⟨k, (singlePrefixMatching_iff ψ).mp hψ (X k) u huk⟩

/-- Marginal output distribution of `composedMultiPathRule Γ ψ`: sampling `K` i.i.d. draft paths,
selecting one via `Γ`, and verifying via `ψ` equals `(skewedDraft q c L K Γ).bind ψ`. -/
theorem outputDist_composedMultiPathRule {V : Type*} [Fintype V] (q : List V → PMF V)
    (c : List V) (L K : ℕ) (Γ : PathSelectionRule V L K) (ψ : SinglePathRule V L) :
    outputDist q c L K (composedMultiPathRule Γ ψ) = (skewedDraft q c L K Γ).bind ψ := by
  rw [outputDist_def, skewedDraft_def, PMF.bind_bind]
  refine congrArg (PMF.bind (iidPaths q c L K)) (funext fun X ↦ ?_)
  rw [composedMultiPathRule_apply, PMF.bind_map]; rfl

/-- Equivalence between the `K`-path output distribution of `composedMultiPathRule Γ ψ` under `q`
and the single-path output distribution of `ψ` under the context-shifted skewed draft model
`skewedConditionalModelAt q c L (skewedDraft q c L K Γ)`. -/
theorem outputDist_composedMultiPathRule_eq_singlePath {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ)
    (Γ : PathSelectionRule V L K) (ψ : SinglePathRule V L) :
    outputDist q c L K (composedMultiPathRule Γ ψ) =
      outputDist (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c L 1
        (singlePathEquivMultiPathOne V L ψ) := by
  rw [outputDist_composedMultiPathRule, outputDist_singlePathEquivMultiPathOne,
    arDist_skewedConditionalModelAt]

/-- Block efficiency of `composedMultiPathRule Γ ψ` under `q` equals the single-path block
efficiency of `ψ` under the context-shifted skewed draft model. -/
theorem blockEfficiency_composedMultiPathRule {V : Type*} [Fintype V] (q : List V → PMF V)
    (c : List V) (L K : ℕ) (Γ : PathSelectionRule V L K) (ψ : SinglePathRule V L) :
    blockEfficiency q c L K (composedMultiPathRule Γ ψ) =
      blockEfficiency (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c L 1
        (singlePathEquivMultiPathOne V L ψ) := by
  rw [blockEfficiency_def, blockEfficiency_def, outputDist_composedMultiPathRule_eq_singlePath]

/-- Node budgets of `composedMultiPathRule Γ ψ` under `(p, q)` equal the single-path node budgets
of `ψ` under `(p, skewedConditionalModelAt q c L (skewedDraft q c L K Γ))`. -/
theorem nodeBudget_composedMultiPathRule {V : Type*} [Fintype V] (p q : List V → PMF V)
    (c : List V) (L K : ℕ) (Γ : PathSelectionRule V L K) (ψ : SinglePathRule V L) :
    nodeBudget p q c L K (composedMultiPathRule Γ ψ) =
      nodeBudget p (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c L 1
        (singlePathEquivMultiPathOne V L ψ) := by
  funext u; rw [nodeBudget_def, nodeBudget_def, outputDist_composedMultiPathRule_eq_singlePath]

/-- Composing a path selection rule `Γ` with any single-path verification rule `ψ` that is valid
against `skewedConditionalModelAt q c L (skewedDraft q c L K Γ)` yields a valid `K`-path
verification rule under `(p, q)`. -/
theorem validMultiPath_composedMultiPathRule {V : Type*} [Fintype V] (p q : List V → PMF V)
    (c : List V) (L K : ℕ) (Γ : PathSelectionRule V L K) {ψ : SinglePathRule V L}
    (hψ : ValidSinglePath p (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c L ψ) :
    ValidMultiPath p q c L K (composedMultiPathRule Γ ψ) := by
  rcases (validSinglePath_iff _ _ _ _ _).mp hψ with ⟨hpref, htarg⟩
  rw [arDist_skewedConditionalModelAt, ← outputDist_composedMultiPathRule] at htarg
  exact (validMultiPath_iff p q c L K _).mpr
    ⟨prefixMatching_composedMultiPathRule Γ hpref, (targetMatching_iff p q c L K _).mpr htarg⟩

/-- **Canonical path-selection decomposition.** Every valid `K`-path verification rule `φ`
admits a randomized path selection rule `Γ` and a single-path verification rule `ψ` valid against
the induced skewed draft model `skewedConditionalModelAt q c L (skewedDraft q c L K Γ)` such that
`composedMultiPathRule Γ ψ` is a valid `K`-path rule with identical marginal output distribution,
block efficiency, and node budgets as `φ`. -/
theorem exists_pathSelection_validSinglePath_of_validMultiPath {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    {φ : MultiPathRule V L K} (hφ : ValidMultiPath p q c L K φ) :
    ∃ (Γ : PathSelectionRule V L K) (ψ : SinglePathRule V L),
      ValidSinglePath p (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c L ψ ∧
      ValidMultiPath p q c L K (composedMultiPathRule Γ ψ) ∧
      outputDist q c L K (composedMultiPathRule Γ ψ) = outputDist q c L K φ ∧
      blockEfficiency q c L K (composedMultiPathRule Γ ψ) = blockEfficiency q c L K φ ∧
      nodeBudget p q c L K (composedMultiPathRule Γ ψ) = nodeBudget p q c L K φ := by
  classical
  rcases (validMultiPath_iff p q c L K φ).mp hφ with ⟨hpref, htarg⟩
  let M : (Fin K → (Fin L → V)) → NonemptySeq V L → Finset (Fin K) :=
    fun X u ↦ Finset.univ.filter fun k : Fin K ↦ initNonempty u ≤ pathPrefix (X k) (Fin.last L)
  have hM_card_ne : ∀ X u, (φ X u).toReal ≠ 0 → ((M X u).card : ℝ) ≠ 0 := fun X u hne ↦ by
    have hu := (PMF.mem_support_iff (φ X) u).mpr fun h0 ↦ hne (by rw [h0, ENNReal.toReal_zero])
    obtain ⟨k, hk⟩ := (prefixMatching_iff φ).mp hpref X u hu
    exact Nat.cast_ne_zero.mpr
      (Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩).ne'
  have hsum_M : ∀ X u,
      (∑ k₀ : Fin K, if k₀ ∈ M X u then (φ X u).toReal / ((M X u).card : ℝ) else 0) =
        (φ X u).toReal := fun X u ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    by_cases hne : (φ X u).toReal = 0
    · rw [hne, zero_div, mul_zero]
    · exact mul_div_cancel₀ _ (hM_card_ne X u hne)
  let wΓ : (Fin K → (Fin L → V)) → Fin K → ℝ := fun X k₀ ↦
    ∑ u : NonemptySeq V L, if k₀ ∈ M X u then (φ X u).toReal / ((M X u).card : ℝ) else 0
  have hwΓ_nonneg : ∀ X k₀, 0 ≤ wΓ X k₀ := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _); exact le_rfl]
  have hwΓ_sum : ∀ X, (∑ k₀ : Fin K, wΓ X k₀) = 1 := fun X ↦ by
    dsimp only [wΓ]; rw [Finset.sum_comm]; simp_rw [hsum_M X]; exact PMF.sum_toReal_eq_one (φ X)
  let Γ : PathSelectionRule V L K := fun X ↦
    PMF.ofFintype (fun k₀ : Fin K ↦ ENNReal.ofReal (wΓ X k₀)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k₀ _ ↦ hwΓ_nonneg X k₀, hwΓ_sum X,
        ENNReal.ofReal_one])
  have hΓ_toReal : ∀ X k₀, (Γ X k₀).toReal = wΓ X k₀ := fun X k₀ ↦
    ENNReal.toReal_ofReal (hwΓ_nonneg X k₀)
  let J : (Fin L → V) → NonemptySeq V L → ℝ := fun P u ↦
    ∑ X : Fin K → (Fin L → V), (iidPaths q c L K X).toReal *
      ∑ k₀ : Fin K, if X k₀ = P ∧ k₀ ∈ M X u then (φ X u).toReal / ((M X u).card : ℝ) else 0
  have hJ_nonneg : ∀ P u, 0 ≤ J P u := fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
      Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _); exact le_rfl]
  have hJ_support : ∀ P u, J P u ≠ 0 → initNonempty u ≤ pathPrefix P (Fin.last L) :=
    fun P u hne ↦ by
      by_contra hnot; refine hne (Finset.sum_eq_zero fun X _ ↦ ?_)
      rw [Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun ⟨hkP, hkM⟩ ↦
        hnot (hkP ▸ (Finset.mem_filter.mp hkM).2), mul_zero]
  let r : PMF (Fin L → V) := skewedDraft q c L K Γ
  have hJ_sum_u : ∀ P, (∑ u : NonemptySeq V L, J P u) = (r P).toReal := fun P ↦ by
    dsimp only [J, r]; rw [Finset.sum_comm, toReal_skewedDraft_apply]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    by_cases hkP : X k₀ = P <;> simp [hkP, hΓ_toReal, wΓ]
  have hJ_sum_P : ∀ u, (∑ P : Fin L → V, J P u) = (outputDist q c L K φ u).toReal := fun u ↦ by
    dsimp only [J]; rw [Finset.sum_comm, toReal_outputDist_apply]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
    have hinner : ∀ k₀ : Fin K,
        (∑ P : Fin L → V,
          if X k₀ = P ∧ k₀ ∈ M X u then (φ X u).toReal / ((M X u).card : ℝ) else 0) =
          if k₀ ∈ M X u then (φ X u).toReal / ((M X u).card : ℝ) else 0 := fun k₀ ↦ by
      rw [Finset.sum_eq_single (X k₀)]
      · simp
      · intro P _ hP; exact ite_eq_right fun h ↦ hP h.1.symm
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner]; exact hsum_M X u
  let ψ : SinglePathRule V L := fun P ↦
    if hpos : 0 < (r P).toReal then
      PMF.ofFintype (fun u : NonemptySeq V L ↦ ENNReal.ofReal (J P u / (r P).toReal)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ div_nonneg (hJ_nonneg P u) hpos.le,
          ← Finset.sum_div, hJ_sum_u P, div_self hpos.ne', ENNReal.ofReal_one])
    else (p c).map fun y ↦ ⟨0, Fin.snoc Fin.elim0 y⟩
  have hψ_pref : SinglePrefixMatching ψ := by
    rw [singlePrefixMatching_iff]; intro P u hu; dsimp only [ψ] at hu
    split_ifs at hu with hpos
    · rw [PMF.mem_support_iff, PMF.ofFintype_apply] at hu
      exact hJ_support P u fun h0 ↦ hu (by rw [h0, zero_div, ENNReal.ofReal_zero])
    · rw [PMF.mem_support_map_iff] at hu; obtain ⟨y, _, rfl⟩ := hu
      rw [show initNonempty (⟨0, Fin.snoc Fin.elim0 y⟩ : NonemptySeq V L) = emptyBoundedSeq V L
        from boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ Fin.elim0 j⟩]
      exact emptyBoundedSeq_le _
  have hbind_eq : r.bind ψ = outputDist q c L K φ := by
    ext u; refine ennreal_eq_of_toReal_eq' (PMF.apply_ne_top _ u) (PMF.apply_ne_top _ u) ?_
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      fun P _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top r P) (PMF.apply_ne_top _ u)]
    have hterm : ∀ P : Fin L → V, ((r P) * ψ P u).toReal = J P u := fun P ↦ by
      rw [ENNReal.toReal_mul]
      by_cases hpos : 0 < (r P).toReal
      · have hψ_eval : (ψ P u).toReal = J P u / (r P).toReal := by
          dsimp only [ψ]; rw [dite_eq_left hpos, PMF.ofFintype_apply]
          exact ENNReal.toReal_ofReal (div_nonneg (hJ_nonneg P u) hpos.le)
        rw [hψ_eval, mul_div_cancel₀ _ hpos.ne']
      · have hr0 : (r P).toReal = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
        rw [hr0, zero_mul, Finset.sum_eq_zero_iff_of_nonneg (fun u' _ ↦ hJ_nonneg P u') |>.mp
          ((hJ_sum_u P).trans hr0) u (Finset.mem_univ u)]
    simp_rw [hterm]; exact hJ_sum_P u
  have hout : outputDist q c L K (composedMultiPathRule Γ ψ) = outputDist q c L K φ :=
    (outputDist_composedMultiPathRule q c L K Γ ψ).trans hbind_eq
  have hψ_val : ValidSinglePath p (skewedConditionalModelAt q c L r) c L ψ := by
    rw [validSinglePath_iff, arDist_skewedConditionalModelAt, hbind_eq]
    exact ⟨hψ_pref, (targetMatching_iff p q c L K φ).mp htarg⟩
  refine ⟨Γ, ψ, hψ_val, validMultiPath_composedMultiPathRule p q c L K Γ hψ_val, hout, ?_, ?_⟩
  · rw [blockEfficiency_def, blockEfficiency_def, hout]
  · funext u; rw [nodeBudget_def, nodeBudget_def, hout]

/-- Equivalence between marginal output distributions realizable by valid `K`-path verification
rules and those realizable by path selection followed by valid single-path verification against
the induced skewed draft model. -/
theorem exists_validMultiPath_outputDist_iff {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (μ : PMF (NonemptySeq V L)) :
    (∃ φ : MultiPathRule V L K, ValidMultiPath p q c L K φ ∧ outputDist q c L K φ = μ) ↔
      ∃ (Γ : PathSelectionRule V L K) (ψ : SinglePathRule V L),
        ValidSinglePath p (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c L ψ ∧
          outputDist q c L K (composedMultiPathRule Γ ψ) = μ :=
  ⟨fun ⟨_, hφ, hμ⟩ ↦
      let ⟨Γ, ψ, hψ, _, hout, _, _⟩ :=
        exists_pathSelection_validSinglePath_of_validMultiPath p q c L K hφ
      ⟨Γ, ψ, hψ, hout.trans hμ⟩,
    fun ⟨Γ, ψ, hψ, hout⟩ ↦
      ⟨composedMultiPathRule Γ ψ, validMultiPath_composedMultiPathRule p q c L K Γ hψ, hout⟩⟩

/-- Equivalence between block efficiencies achievable by valid `K`-path verification rules and
those achievable by path selection followed by valid single-path verification against the induced
skewed draft model. -/
theorem exists_validMultiPath_blockEfficiency_iff {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (β : ℝ) :
    (∃ φ : MultiPathRule V L K, ValidMultiPath p q c L K φ ∧ blockEfficiency q c L K φ = β) ↔
      ∃ (Γ : PathSelectionRule V L K) (ψ : SinglePathRule V L),
        ValidSinglePath p (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c L ψ ∧
          blockEfficiency q c L K (composedMultiPathRule Γ ψ) = β :=
  ⟨fun ⟨_, hφ, hβ⟩ ↦
      let ⟨Γ, ψ, hψ, _, _, hbe, _⟩ :=
        exists_pathSelection_validSinglePath_of_validMultiPath p q c L K hφ
      ⟨Γ, ψ, hψ, hbe.trans hβ⟩,
    fun ⟨Γ, ψ, hψ, hbe⟩ ↦
      ⟨composedMultiPathRule Γ ψ, validMultiPath_composedMultiPathRule p q c L K Γ hψ, hbe⟩⟩

end CanonicalPathDecomposition

section LinearizedMultiPathLP

/-- Any node-budget vector `D` feasible in the linearized single-path LP with respect to a
realizable skewed draft distribution `r` (`K ≥ 1`) is feasible in the submodular multi-path LP. -/
theorem multiPathLPFeasible_of_realizableSkewedDraft_singlePathLPFeasible
    {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V) (L : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {r : PMF (Fin L → V)} (hr : IsRealizableSkewedDraft q c L K r) {D : BoundedSeq V (L + 1) → ℝ}
    (hD : SinglePathLPFeasible p (skewedConditionalModelAt q c L r) c L D) :
    MultiPathLPFeasible p q c L K D := by
  rcases (singlePathLPFeasible_iff _ _ _ _ _).mp hD with ⟨h0, hmono, hlast, hpt⟩
  rw [multiPathLPFeasible_iff]; refine ⟨h0, hmono, hlast, fun T hT ↦ ?_⟩
  have hrT := (isRealizableSkewedDraft_iff_antichain q c L hK r).mp hr T hT
  have hsum_le : ∑ v ∈ T, D (castSuccBounded v) * (arDist p c v.1.1 v.2).toReal ≤
      ∑ v ∈ T, skewedBoundedMass r v :=
    Finset.sum_le_sum fun v _ ↦
      (hpt v).trans_eq (toReal_arDist_skewedConditionalModelAt_bounded q c r v)
  linarith

/-- **Linearized multi-path LP characterization.** Under `FullSupportOn p c`, `1 ≤ K`, and
`[Nonempty V]`, a node-budget vector `D : BoundedSeq V (L + 1) → ℝ` is feasible in
`MultiPathLPFeasible p q c L K` if and only if there exists a realizable skewed draft distribution
`r` under which `D` is feasible in the linearized `SinglePathLPFeasible` program. -/
theorem multiPathLPFeasible_iff_exists_realizableSkewedDraft_singlePathLPFeasible
    {V : Type*} [Fintype V] [Nonempty V] (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (hp : FullSupportOn p c) (hK : 1 ≤ K) (D : BoundedSeq V (L + 1) → ℝ) :
    MultiPathLPFeasible p q c L K D ↔
      ∃ r : PMF (Fin L → V), IsRealizableSkewedDraft q c L K r ∧
        SinglePathLPFeasible p (skewedConditionalModelAt q c L r) c L D := by
  constructor
  · intro hD
    obtain ⟨φ, hφ, rfl⟩ := exists_validMultiPath_of_multiPathLPFeasible p q c L K hp hK hD
    obtain ⟨Γ, ψ, hψ, _, _, _, hnb⟩ :=
      exists_pathSelection_validSinglePath_of_validMultiPath p q c L K hφ
    refine ⟨skewedDraft q c L K Γ, ⟨Γ, rfl⟩, ?_⟩
    rw [← hnb, nodeBudget_composedMultiPathRule]
    exact singlePathLPFeasible_of_validSinglePath p
      (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c L hp ψ hψ
  · rintro ⟨r, hr, hD⟩
    exact multiPathLPFeasible_of_realizableSkewedDraft_singlePathLPFeasible p q c L hK hr hD

end LinearizedMultiPathLP

section PointwiseKernelCounterexample

private def boolSingleTokenSeq (b : Bool) : NonemptySeq Bool 1 := ⟨0, Fin.snoc Fin.elim0 b⟩
private noncomputable def boolUniformModel : List Bool → PMF Bool := fun _ ↦ uniformPMF Bool
private noncomputable def boolEqualityRule : MultiPathRule Bool 1 2 :=
  fun X ↦ PMF.pure (boolSingleTokenSeq (X 0 0 == X 1 0))

/-- There exist full-support target and draft models `p = q` over `Bool` (`L = 1`, `K = 2`) and a
valid `2`-path verification rule `φ` that does not factorize pointwise as
`composedMultiPathRule Γ ψ` for any path selection rule `Γ` and single-path rule `ψ`, showing that
canonical path-selection decomposition holds at the marginal output-distribution level rather than
pointwise across `K`-tuples of draft paths. -/
theorem exists_validMultiPath_not_eq_composedMultiPathRule :
    ∃ (p q : List Bool → PMF Bool) (φ : MultiPathRule Bool 1 2),
      FullSupport p ∧ FullSupport q ∧ ValidMultiPath p q [] 1 2 φ ∧
        ¬ ∃ (Γ : PathSelectionRule Bool 1 2) (ψ : SinglePathRule Bool 1),
          φ = composedMultiPathRule Γ ψ := by
  refine ⟨boolUniformModel, boolUniformModel, boolEqualityRule, ?_, ?_, ?_, ?_⟩
  · rw [fullSupport_def]; intro _ _; simp [boolUniformModel]
  · rw [fullSupport_def]; intro _ _; simp [boolUniformModel]
  · have hpref : PrefixMatching boolEqualityRule := by
      rw [prefixMatching_iff]; intro X u hu; dsimp only [boolEqualityRule] at hu
      rw [PMF.support_pure, Set.mem_singleton_iff] at hu; subst hu; refine ⟨0, ?_⟩
      rw [show initNonempty (boolSingleTokenSeq (X 0 0 == X 1 0)) = emptyBoundedSeq Bool 1 from
        boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ Fin.elim0 j⟩]
      exact emptyBoundedSeq_le _
    have hout : outputDist boolUniformModel [] 1 2 boolEqualityRule =
        outputDist boolUniformModel [] 1 2 (trivialMultiPathRule boolUniformModel [] 1 2) := by
      have htriv : outputDist boolUniformModel [] 1 2
          (trivialMultiPathRule boolUniformModel [] 1 2) =
            (uniformPMF Bool).map boolSingleTokenSeq := by
        rw [outputDist_def, trivialMultiPathRule_def]
        exact PMF.bind_const (iidPaths boolUniformModel [] 1 2) _
      rw [htriv]; ext u; rw [outputDist_apply, PMF.map_apply, tsum_fintype]
      let e : (Bool × Bool) ≃ (Fin 2 → (Fin 1 → Bool)) :=
        { toFun := fun p k _ ↦ if k = 0 then p.1 else p.2, invFun := fun X ↦ (X 0 0, X 1 0),
          left_inv := fun ⟨_, _⟩ ↦ rfl,
          right_inv := fun X ↦ by funext k j; fin_cases k <;> fin_cases j <;> rfl }
      have hsum_eq : (∑ X, iidPaths boolUniformModel [] 1 2 X * boolEqualityRule X u) =
          ∑ p : Bool × Bool, iidPaths boolUniformModel [] 1 2 (e p) * boolEqualityRule (e p) u :=
        (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
      have har : ∀ P : Fin 1 → Bool, arDist boolUniformModel [] 1 P = (2 : ℝ≥0∞)⁻¹ := fun P ↦ by
        rw [arDist_apply, Fin.prod_univ_one]; simp [boolUniformModel]
      have hiid : ∀ p : Bool × Bool,
          iidPaths boolUniformModel [] 1 2 (e p) = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := fun _ ↦ by
        rw [iidPaths_apply, Fin.prod_univ_two, har, har]
      have hbeq : ∀ b₁ b₂ : Bool,
          boolEqualityRule (e (b₁, b₂)) = PMF.pure (boolSingleTokenSeq (b₁ == b₂)) :=
        fun _ _ ↦ rfl
      rw [hsum_eq, Fintype.sum_prod_type]; simp_rw [hiid, hbeq, Fintype.sum_bool]
      rw [show (true == true) = true from rfl, show (false == false) = true from rfl,
        show (true == false) = false from rfl, show (false == true) = false from rfl,
        PMF.pure_apply, PMF.pure_apply, uniformPMF_apply, uniformPMF_apply,
        Fintype.card_bool, Nat.cast_ofNat]
      have hhalf :
          (2 : ℝ≥0∞)⁻¹ * 2⁻¹ * 1 + 2⁻¹ * 2⁻¹ * 0 + (2⁻¹ * 2⁻¹ * 0 + 2⁻¹ * 2⁻¹ * 1) = 2⁻¹ :=
        calc
          (2 : ℝ≥0∞)⁻¹ * 2⁻¹ * 1 + 2⁻¹ * 2⁻¹ * 0 + (2⁻¹ * 2⁻¹ * 0 + 2⁻¹ * 2⁻¹ * 1)
            = (2 : ℝ≥0∞)⁻¹ * (2⁻¹ + 2⁻¹) := by ring
          _ = (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.inv_two_add_inv_two, mul_one]
      have hhalf' :
          (2 : ℝ≥0∞)⁻¹ * 2⁻¹ * 0 + 2⁻¹ * 2⁻¹ * 1 + (2⁻¹ * 2⁻¹ * 1 + 2⁻¹ * 2⁻¹ * 0) = 2⁻¹ :=
        by simpa [add_comm] using hhalf
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) fun h ↦
          Bool.noConfusion (congrArg lastNonempty h : true = false)
      · rw [hhalf, add_zero]
      · rw [hhalf', zero_add]
      · simp
    have htriv_val := validMultiPath_trivialMultiPathRule boolUniformModel boolUniformModel
      [] 1 2 (by decide)
    have htarg : TargetMatching boolUniformModel boolUniformModel [] 1 2 boolEqualityRule := by
      rw [targetMatching_iff, hout]
      exact (targetMatching_iff _ _ _ _ _ _).mp
        ((validMultiPath_iff _ _ _ _ _ _).mp htriv_val).2
    exact (validMultiPath_iff _ _ _ _ _ _).mpr ⟨hpref, htarg⟩
  · rintro ⟨Γ, ψ, hcomp⟩
    let Pf : Fin 1 → Bool := fun _ ↦ false
    let Pt : Fin 1 → Bool := fun _ ↦ true
    let Xff : Fin 2 → (Fin 1 → Bool) := fun _ ↦ Pf
    let Xtt : Fin 2 → (Fin 1 → Bool) := fun _ ↦ Pt
    let Xft : Fin 2 → (Fin 1 → Bool) := fun k ↦ if k = 0 then Pf else Pt
    let ut : NonemptySeq Bool 1 := boolSingleTokenSeq true
    have hff : ψ Pf ut = 1 := by
      have h1 := congrArg (fun φ ↦ φ Xff ut) hcomp
      rw [show boolEqualityRule Xff = PMF.pure ut from rfl, composedMultiPathRule_apply] at h1
      dsimp only [Xff] at h1
      rw [PMF.bind_const, PMF.pure_apply, ite_eq_left rfl] at h1; exact h1.symm
    have htt : ψ Pt ut = 1 := by
      have h1 := congrArg (fun φ ↦ φ Xtt ut) hcomp
      rw [show boolEqualityRule Xtt = PMF.pure ut from rfl, composedMultiPathRule_apply] at h1
      dsimp only [Xtt] at h1
      rw [PMF.bind_const, PMF.pure_apply, ite_eq_left rfl] at h1; exact h1.symm
    have hft := congrArg (fun φ ↦ φ Xft ut) hcomp
    have hne : ut ≠ boolSingleTokenSeq false := fun h ↦
      Bool.noConfusion (congrArg lastNonempty h : true = false)
    have hlhs : boolEqualityRule Xft ut = 0 := by
      rw [show boolEqualityRule Xft = PMF.pure (boolSingleTokenSeq false) from rfl,
        PMF.pure_apply, ite_eq_right hne]
    have hrhs : composedMultiPathRule Γ ψ Xft ut = 1 := by
      rw [composedMultiPathRule_apply, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
      rw [show Xft 0 = Pf from rfl, show Xft 1 = Pt from rfl, hff, htt, mul_one, mul_one,
        ← Fin.sum_univ_two fun k ↦ Γ Xft k]
      exact (tsum_fintype _).symm.trans (Γ Xft).tsum_coe
    rw [hlhs, hrhs] at hft; exact zero_ne_one hft

end PointwiseKernelCounterexample

end Papers.arxiv_2602_16961
