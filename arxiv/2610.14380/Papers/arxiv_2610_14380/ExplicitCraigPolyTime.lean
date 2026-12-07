module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import Papers.arxiv_2610_14380.ExplicitCraigBasis

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Deterministic Polynomial-Time Certificates for Explicit Craig Lattice Bases

This module proves deterministic polynomial-time computability certificates for the explicit
Craig lattice basis generators defined in `Papers.arxiv_2610_14380.ExplicitCraigBasis`,
completing the deterministic $\mathrm{poly}(q)$-time clause of Corollary 4.7
and the deterministic $\mathrm{poly}(n)$-time padded construction of Remark 4.8.

## Main declarations

- `craigBasisList_computableInPolyTime`, `craigBasisList_polyTime`:
  deterministic polynomial-time computability of `(q, k) ↦ craigBasisList q k`.
- `explicitWanCraigBasisList_computableInPolyTime`, `explicitWanCraigBasisList_polyTime`:
  deterministic $\mathrm{poly}(q)$-time computability of `q ↦ explicitWanCraigBasisList a b q`.
- `explicitPaddedCraigBasisList_computableInPolyTime`, `explicitPaddedCraigBasisList_polyTime`:
  deterministic $\mathrm{poly}(n)$-time computability of `n ↦ explicitPaddedCraigBasisList n`.
-/

public section

namespace Papers.arxiv_2610_14380

open Turing.MultiTapeTM

section PolyTimeCertificates

open ComputableInPolyTime

private lemma foldl_select_le (P : ℕ → Bool) (m k : ℕ) (hk : k ≤ m + 1) (i : ℕ) :
    ((List.range k).take i).foldl (fun acc x ↦ if P x then x else acc) 0 ≤ m := by
  have hstep : ∀ (l : List ℕ) (acc : ℕ), acc ≤ m → l.all (· ≤ m) = true →
      l.foldl (fun acc x ↦ if P x then x else acc) acc ≤ m := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hxs
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hxs
      rw [List.foldl_cons]
      refine ih _ ?_ hxs.2
      split_ifs <;> [exact hxs.1; exact hacc]
  have htake : ((List.range k).take i).all (· ≤ m) = true := by
    rw [List.all_eq_true]
    intro x hx
    have hmem := List.mem_of_mem_take hx
    rw [List.mem_range] at hmem
    simp only [decide_eq_true_eq]
    omega
  exact hstep _ 0 (Nat.zero_le m) htake

private lemma natSqrtExec_polyTime :
    ComputableInPolyTime natSqrtExec encUnary encUnary := by
  have hfun : natSqrtExec =
      fun m ↦ (List.range (m + 1)).foldl
        (fun acc x ↦ if decide (x * x ≤ m) = true then x else acc) 0 := by
    funext m
    rw [natSqrtExec_def]
    simp only [decide_eq_true_eq]
  rw [hfun]
  refine ComputableInPolyTime.foldlWith (encP := encUnary) (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary) id' (unary_range' unary_succ) (const 0)
    (ite' (unary_le' (unary_mul' (snd' id') (snd' id')) (fst' (fst' id')))
      (snd' id') (snd' (fst' id')))
    (B := id) id'.polyBounded (fun m i _ ↦ ?_)
  simpa only [encUnary_apply, List.length_replicate, id_eq] using
    foldl_select_le (fun x ↦ decide (x * x ≤ m)) m (m + 1) le_rfl i

private lemma isPrimeBool_polyTime :
    ComputableInPolyTime isPrimeBool encUnary encBool := by
  have hfun : isPrimeBool = fun x : ℕ ↦
      decide (2 ≤ x) && !(List.range x).any (fun d ↦ decide (2 ≤ d) && decide (x % d == 0)) := by
    funext x; exact isPrimeBool_def x
  rw [hfun]
  refine bool_and' (unary_le' (const 2) id') ?_
  refine bool_not.comp (anyWithInput (unary_range' id') ?_)
  exact bool_and' (unary_le' (const 2) (snd' id'))
    (unary_beq (unary_mod' (fst' id') (snd' id')) (const 0))

private lemma largestPrimeLEExec_polyTime :
    ComputableInPolyTime largestPrimeLEExec encUnary encUnary := by
  have hfun : largestPrimeLEExec =
      fun n : ℕ ↦ (List.range (n + 1)).foldl (fun acc x ↦ if isPrimeBool x then x else acc) 0 := by
    funext n; exact largestPrimeLEExec_def n
  rw [hfun]
  refine ComputableInPolyTime.foldlWith (encP := encBool) (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary) (step := fun (_ : Bool) acc x ↦ if isPrimeBool x then x else acc)
    (const true) (unary_range' unary_succ) (const 0)
    (ite' (isPrimeBool_polyTime.comp (snd' id')) (snd' id') (snd' (fst' id')))
    (B := id) id'.polyBounded (fun n i _ ↦ ?_)
  simpa only [encUnary_apply, List.length_replicate, id_eq] using
    foldl_select_le isPrimeBool n (n + 1) le_rfl i

private lemma natModInv_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ natModInv p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hfun : (fun p : ℕ × ℕ ↦ natModInv p.1 p.2) =
      fun p : ℕ × ℕ ↦ (List.range p.1).foldl
        (fun acc x ↦ if (p.2 * x) % p.1 == 1 then x else acc) 0 := by
    funext p; exact natModInv_def p.1 p.2
  rw [hfun]
  refine ComputableInPolyTime.foldlWith (encP := encPair encUnary encUnary) (encA := encUnary)
    (encB := encUnary) (encL := encList encUnary)
    id' (unary_range' (fst' id')) (const 0) ?_
    (B := fun p : ℕ × ℕ ↦ p.1) (fst' id').polyBounded (fun p i _ ↦ ?_)
  · exact ite'
      (unary_beq
        (unary_mod' (unary_mul' (snd' (fst' (fst' id'))) (snd' id')) (fst' (fst' (fst' id'))))
        (const 1))
      (snd' id') (snd' (fst' id'))
  · simpa only [encUnary_apply, List.length_replicate] using
      foldl_select_le (fun x ↦ (p.2 * x) % p.1 == 1) p.1 p.1 (Nat.le_succ p.1) i

private lemma craigLagrangeCoeff_le (q k s r : ℕ) : craigLagrangeCoeff q k s r ≤ q := by
  by_cases hq : 0 < q
  · exact (craigLagrangeCoeff_lt hq).le
  · have hq0 : q = 0 := by omega
    subst hq0
    rw [craigLagrangeCoeff_def]
    have hinit : ((0 - (s + 1) % 0) * natModInv 0 ((r + 1) % 0)) % 0 = 0 := by simp
    have hgen : ∀ (l : List ℕ) (acc : ℕ), acc = 0 →
        l.foldl (fun acc t ↦ if t == r then acc else
          (acc * ((((0 + s - t) % 0) * natModInv 0 ((0 + r - t) % 0)) % 0)) % 0) acc = 0 := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons t ts ih =>
        intro acc h
        rw [List.foldl_cons]
        refine ih _ ?_
        split_ifs
        · exact h
        · simp [h]
    exact Nat.le_of_eq (hgen _ _ hinit)

private lemma craigLagrangeCoeff_polyTime :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ craigLagrangeCoeff x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let qf : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun x ↦ x.1.1.1
  let kf : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun x ↦ x.1.1.2
  let sf : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun x ↦ x.1.2
  let rf : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun x ↦ x.2
  have hqf : ComputableInPolyTime qf
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    fst' (fst' (fst' id'))
  have hkf : ComputableInPolyTime kf
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    snd' (fst' (fst' id'))
  have hsf : ComputableInPolyTime sf
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    snd' (fst' id')
  have hrf : ComputableInPolyTime rf
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    snd' id'
  have hinit : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦
        ((qf x - (sf x + 1) % qf x) * natModInv (qf x) ((rf x + 1) % qf x)) % qf x)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    unary_mod'
      (unary_mul'
        (unary_sub' hqf (unary_mod' (unary_add' hsf (const 1)) hqf))
        (natModInv_polyTime.comp (hqf.prod (unary_mod' (unary_add' hrf (const 1)) hqf))))
      hqf
  have hfun : (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ craigLagrangeCoeff x.1.1.1 x.1.1.2 x.1.2 x.2) =
      fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦
        (List.range (kf x - 1)).foldl
          (fun acc t ↦ if t == rf x then acc else
            (acc * ((((qf x + sf x - t) % qf x) *
              natModInv (qf x) ((qf x + rf x - t) % qf x)) % qf x)) % qf x)
          (((qf x - (sf x + 1) % qf x) * natModInv (qf x) ((rf x + 1) % qf x)) % qf x) := by
    funext x; exact craigLagrangeCoeff_def x.1.1.1 x.1.1.2 x.1.2 x.2
  rw [hfun]
  refine ComputableInPolyTime.foldlWith
    (encP := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
    (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    id' (unary_range' (unary_sub' hkf (const 1))) hinit ?_
    (B := qf) hqf.polyBounded (fun x i _ ↦ ?_)
  · refine ite' (unary_beq (snd' id') (hrf.comp (fst' (fst' id')))) (snd' (fst' id')) ?_
    have hpar_q : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ qf p.1.1)
        (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
          encUnary) encUnary) encUnary := hqf.comp (fst' (fst' id'))
    have hpar_s : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ sf p.1.1)
        (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
          encUnary) encUnary) encUnary := hsf.comp (fst' (fst' id'))
    have hpar_r : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ rf p.1.1)
        (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
          encUnary) encUnary) encUnary := hrf.comp (fst' (fst' id'))
    have hnum := unary_mod' (unary_sub' (unary_add' hpar_q hpar_s) (snd' id')) hpar_q
    have hden := natModInv_polyTime.comp
      (hpar_q.prod (unary_mod' (unary_sub' (unary_add' hpar_q hpar_r) (snd' id')) hpar_q))
    exact unary_mod' (unary_mul' (snd' (fst' id')) (unary_mod' (unary_mul' hnum hden) hpar_q))
      hpar_q
  · have hbound : ∀ (l : List ℕ) (acc : ℕ), acc ≤ qf x →
        l.foldl (fun acc t ↦ if t == rf x then acc else
          (acc * ((((qf x + sf x - t) % qf x) *
            natModInv (qf x) ((qf x + rf x - t) % qf x)) % qf x)) % qf x) acc ≤ qf x := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons t ts ih =>
        intro acc hacc
        rw [List.foldl_cons]
        refine ih _ ?_
        split_ifs
        · exact hacc
        · by_cases hq0 : qf x = 0
          · have hacc0 : acc = 0 := by omega
            simp [hq0, hacc0]
          · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)).le
    have hinit_le :
        ((qf x - (sf x + 1) % qf x) * natModInv (qf x) ((rf x + 1) % qf x)) % qf x ≤ qf x := by
      by_cases hq0 : qf x = 0
      · simp [hq0]
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)).le
    simpa only [encUnary_apply, List.length_replicate] using hbound _ _ hinit_le

private lemma craigColSumCoeff_polyTime :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ ↦ craigColSumCoeff x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let qf : (ℕ × ℕ) × ℕ → ℕ := fun x ↦ x.1.1
  let kf : (ℕ × ℕ) × ℕ → ℕ := fun x ↦ x.1.2
  have hqf : ComputableInPolyTime qf (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    fst' (fst' id')
  have hkf : ComputableInPolyTime kf (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    snd' (fst' id')
  have hfun : (fun x : (ℕ × ℕ) × ℕ ↦ craigColSumCoeff x.1.1 x.1.2 x.2) =
      fun x : (ℕ × ℕ) × ℕ ↦ (List.range (kf x - 1)).foldl
        (fun acc r ↦ acc + craigLagrangeCoeff (qf x) (kf x) x.2 r) 0 := by
    funext x; exact craigColSumCoeff_def x.1.1 x.1.2 x.2
  rw [hfun]
  refine ComputableInPolyTime.foldlWith (encP := encPair (encPair encUnary encUnary) encUnary)
    (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    id' (unary_range' (unary_sub' hkf (const 1))) (const 0) ?_
    (B := fun x : (ℕ × ℕ) × ℕ ↦ qf x * kf x) (unary_mul' hqf hkf).polyBounded
    (fun x i _ ↦ ?_)
  · refine unary_add' (snd' (fst' id')) ?_
    exact craigLagrangeCoeff_polyTime.comp ((fst' (fst' id')).prod (snd' id'))
  · have hstep_le : ∀ (l : List ℕ) (acc : ℕ),
        l.foldl (fun acc r ↦ acc + craigLagrangeCoeff (qf x) (kf x) x.2 r) acc ≤
          acc + l.length * qf x := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons r rs ih =>
        intro acc
        rw [List.foldl_cons, List.length_cons]
        have hcr : craigLagrangeCoeff (qf x) (kf x) x.2 r ≤ qf x := craigLagrangeCoeff_le _ _ _ _
        calc rs.foldl (fun acc r ↦ acc + craigLagrangeCoeff (qf x) (kf x) x.2 r)
              (acc + craigLagrangeCoeff (qf x) (kf x) x.2 r)
            ≤ (acc + craigLagrangeCoeff (qf x) (kf x) x.2 r) + rs.length * qf x := ih _
          _ ≤ acc + (rs.length + 1) * qf x := by nlinarith
    have hlen : ((List.range (kf x - 1)).take i).length ≤ kf x := by
      rw [List.length_take, List.length_range]
      exact (min_le_right _ _).trans (Nat.sub_le _ _)
    have hbound := hstep_le ((List.range (kf x - 1)).take i) 0
    have hmul : ((List.range (kf x - 1)).take i).length * qf x ≤ qf x * kf x := by
      calc ((List.range (kf x - 1)).take i).length * qf x
          ≤ kf x * qf x := Nat.mul_le_mul_right _ hlen
        _ = qf x * kf x := Nat.mul_comm _ _
    rw [zero_add] at hbound
    simpa only [encUnary_apply, List.length_replicate] using hbound.trans hmul

private lemma craigExplicitEntry_polyTime :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ craigExplicitEntry x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encIntBin := by
  let qf : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun x ↦ x.1.1.1
  let kf : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun x ↦ x.1.1.2
  let jf : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun x ↦ x.1.2
  let iF : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun x ↦ x.2
  have hqf : ComputableInPolyTime qf
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    fst' (fst' (fst' id'))
  have hkf : ComputableInPolyTime kf
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    snd' (fst' (fst' id'))
  have hjf : ComputableInPolyTime jf
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    snd' (fst' id')
  have hif : ComputableInPolyTime iF
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    snd' id'
  have hqZ : ComputableInPolyTime (fun x ↦ (qf x : ℤ))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encIntBin :=
    intBin_natCast_unary.comp hqf
  have hqNegZ : ComputableInPolyTime (fun x ↦ -(qf x : ℤ))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encIntBin :=
    intBin_neg.comp hqZ
  have hfun :
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ craigExplicitEntry x.1.1.1 x.1.1.2 x.1.2 x.2) =
      fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦
        if jf x < kf x - 1 then
          if iF x == jf x then (qf x : ℤ)
          else if iF x == qf x - 1 then -(qf x : ℤ) else 0
        else if jf x < qf x - 1 then
          if iF x < kf x - 1 then (craigLagrangeCoeff (qf x) (kf x) (jf x) (iF x) : ℤ)
          else if iF x == jf x then 1
          else if iF x == qf x - 1 then -((1 : ℤ) + (craigColSumCoeff (qf x) (kf x) (jf x) : ℤ))
          else 0
        else if iF x < 2 * kf x then 1 else 0 := by
    funext x; exact craigExplicitEntry_def x.1.1.1 x.1.1.2 x.1.2 x.2
  rw [hfun]
  refine ite_decide (unary_lt' hjf (unary_sub' hkf (const 1))) ?_ ?_
  · exact ite' (unary_beq hif hjf) hqZ
      (ite' (unary_beq hif (unary_sub' hqf (const 1))) hqNegZ (const 0))
  · refine ite_decide (unary_lt' hjf (unary_sub' hqf (const 1))) ?_ ?_
    · refine ite_decide (unary_lt' hif (unary_sub' hkf (const 1))) ?_ ?_
      · exact intBin_natCast_unary.comp craigLagrangeCoeff_polyTime
      · refine ite' (unary_beq hif hjf) (const 1)
          (ite' (unary_beq hif (unary_sub' hqf (const 1))) ?_ (const 0))
        exact intBin_neg.comp
          (intBin_add' (const 1)
            (intBin_natCast_unary.comp (craigColSumCoeff_polyTime.comp (fst' id'))))
    · exact ite_decide (unary_lt' hif (unary_mul' (const 2) hkf)) (const 1) (const 0)

/-- Multi-tape deterministic polynomial-time computability of `craigBasisList`. -/
theorem craigBasisList_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × ℕ ↦ craigBasisList p.1 p.2)
      (encPair encUnary encUnary) (encList encIntBin) := by
  have hfun : (fun p : ℕ × ℕ ↦ craigBasisList p.1 p.2) =
      fun p : ℕ × ℕ ↦
        (List.range p.1).flatMap fun j ↦ (List.range p.1).map fun i ↦
          craigExplicitEntry p.1 p.2 j i := by
    funext p; exact craigBasisList_def p.1 p.2
  rw [hfun]
  exact flatMapWithInput (unary_range' (fst' id'))
    (mapWithInput (unary_range' (fst' (fst' id'))) craigExplicitEntry_polyTime)

/-- Deterministic polynomial-time computability (`PaperLib` multi-stack predicate) of
`craigBasisList`. -/
theorem craigBasisList_polyTime :
    _root_.Computability.ComputableInPolyTime (encPair encUnary encUnary) (encList encIntBin)
      (fun p : ℕ × ℕ ↦ craigBasisList p.1 p.2) :=
  PaperLib.Computability.computableInPolyTime_of_multiTape craigBasisList_computableInPolyTime

private lemma explicitWanK_polyTime (a b : ℕ) :
    ComputableInPolyTime (explicitWanK a b) encUnary encUnary := by
  have hfun : explicitWanK a b = fun q ↦ natSqrtExec (natSqrtExec (a ^ 4 * q)) / (2 * b) := by
    funext q; exact explicitWanK_def a b q
  rw [hfun]
  exact unary_div'
    (natSqrtExec_polyTime.comp (natSqrtExec_polyTime.comp (unary_mul' (const (a ^ 4)) id')))
    (const (2 * b))

/-- Multi-tape deterministic $\mathrm{poly}(q)$-time computability of
`explicitWanCraigBasisList a b` for fixed `a, b : ℕ`. -/
theorem explicitWanCraigBasisList_computableInPolyTime (a b : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime (explicitWanCraigBasisList a b)
      encUnary (encList encIntBin) := by
  have hfun : explicitWanCraigBasisList a b = fun q ↦ craigBasisList q (explicitWanK a b q) := by
    funext q; exact explicitWanCraigBasisList_def a b q
  rw [hfun]
  exact craigBasisList_computableInPolyTime.comp (id'.prod (explicitWanK_polyTime a b))

/-- Deterministic $\mathrm{poly}(q)$-time computability (`PaperLib` multi-stack predicate) of
`explicitWanCraigBasisList a b` for Corollary 4.7 (`cor:explicit-construction`). -/
theorem explicitWanCraigBasisList_polyTime (a b : ℕ) :
    _root_.Computability.ComputableInPolyTime encUnary (encList encIntBin)
      (explicitWanCraigBasisList a b) :=
  PaperLib.Computability.computableInPolyTime_of_multiTape
    (explicitWanCraigBasisList_computableInPolyTime a b)

private lemma explicitPaddedEntry_polyTime :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ ↦ explicitPaddedEntry x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary encUnary) encUnary) encIntBin := by
  let qf : (ℕ × ℕ) × ℕ → ℕ := fun x ↦ largestPrimeLEExec x.1.1
  let kf : (ℕ × ℕ) × ℕ → ℕ := fun x ↦ explicitWanK 1 2 (qf x)
  let jf : (ℕ × ℕ) × ℕ → ℕ := fun x ↦ x.1.2
  let iF : (ℕ × ℕ) × ℕ → ℕ := fun x ↦ x.2
  have hqf : ComputableInPolyTime qf (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    largestPrimeLEExec_polyTime.comp (fst' (fst' id'))
  have hkf : ComputableInPolyTime kf (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (explicitWanK_polyTime 1 2).comp hqf
  have hjf : ComputableInPolyTime jf (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    snd' (fst' id')
  have hif : ComputableInPolyTime iF (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    snd' id'
  have hfun : (fun x : (ℕ × ℕ) × ℕ ↦ explicitPaddedEntry x.1.1 x.1.2 x.2) =
      fun x : (ℕ × ℕ) × ℕ ↦
        if jf x < qf x then
          if iF x < qf x then craigExplicitEntry (qf x) (kf x) (jf x) (iF x) else 0
        else if iF x == jf x then (2 * qf x : ℤ) else 0 := by
    funext x; exact explicitPaddedEntry_def x.1.1 x.1.2 x.2
  rw [hfun]
  refine ite_decide (unary_lt' hjf hqf) ?_ ?_
  · refine ite_decide (unary_lt' hif hqf) ?_ (const 0)
    exact craigExplicitEntry_polyTime.comp (((hqf.prod hkf).prod hjf).prod hif)
  · exact ite' (unary_beq hif hjf)
      (intBin_natCast_unary.comp (unary_mul' (const 2) hqf)) (const 0)

/-- Multi-tape deterministic $\mathrm{poly}(n)$-time computability of
`explicitPaddedCraigBasisList`. -/
theorem explicitPaddedCraigBasisList_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime explicitPaddedCraigBasisList
      encUnary (encList encIntBin) := by
  have hfun : explicitPaddedCraigBasisList =
      fun n : ℕ ↦ (List.range n).flatMap fun j ↦ (List.range n).map fun i ↦
        explicitPaddedEntry n j i := by
    funext n; exact explicitPaddedCraigBasisList_def n
  rw [hfun]
  exact flatMapWithInput (unary_range' id')
    (mapWithInput (unary_range' (fst' id')) explicitPaddedEntry_polyTime)

/-- Deterministic $\mathrm{poly}(n)$-time computability (`PaperLib` multi-stack predicate) of
`explicitPaddedCraigBasisList` for Remark 4.8. -/
theorem explicitPaddedCraigBasisList_polyTime :
    _root_.Computability.ComputableInPolyTime encUnary (encList encIntBin)
      explicitPaddedCraigBasisList :=
  PaperLib.Computability.computableInPolyTime_of_multiTape
    explicitPaddedCraigBasisList_computableInPolyTime

end PolyTimeCertificates

end Papers.arxiv_2610_14380
