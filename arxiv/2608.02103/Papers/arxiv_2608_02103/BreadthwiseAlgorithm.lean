module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2608_02103.BreadthwiseDecomposition
public import Papers.arxiv_2608_02103.KozyrevWavelets
public import Papers.arxiv_2608_02103.MonnaMap
public import Papers.arxiv_2608_02103.MonnaMeasure
public import Papers.arxiv_2608_02103.PadicDiffusion

import PaperLib.NumberTheory.Padics.DigitPeriodicity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Breadthwise Tree Algorithm, Spectral Time Evolution, and Kernel Examples

Formalizes Sections 4.2–4.3 of Bradley, Halwas, Nitsche, and Morán Ledezma,
*"$p$-Adic Diffusion and Random Walks on $[0, 1]$"* (`arXiv:2608.02103v2`), under standard Lean
axioms:

- **Section 4.2 (`decomposeQ`)**: Functional $Q$-adic upward averaging pyramid `upwardPyramid`
  and breadthwise difference extractor `decomposeQ` (repaired mean aggregation and indexing),
  Monna-order parent identity `padicRevDigits_succ_mul_add`, exact correspondence with
  `breadthLevelAvg` and `breadthComponent` (`upwardPyramid_monnaCosetList`,
  and arithmetic operation counts (`breadthwise_space_count`, `breadthwise_ops_count`), and
  spectral time evolution (`exp_padicKernelOpLp_eq_breadthwiseTimeEvolution`, eq.
  `eq:time-evolution`).
- **Section 4.3 (`gaussianKernel`, `powerKernel`)**: Kernel summability
  (`summable_gaussianKernel`, `summable_powerKernel`, `not_summable_powerKernel_of_one_le`),
  eigenvalue difference identity (`padicEigenvalue_succ_sub`), strict monotonicity for Gaussian and
  $\alpha > 0$ power-law kernels, constant eigenvalues for $\alpha = 0$, strict anti-monotonicity
  for $\alpha < 0$, and faster small-scale decay (`exp_neg_eigenvalue_lt_of_strictMono`).
-/

public section

namespace Papers.arxiv_2608_02103

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

section TreeAlgorithmAndEvolution

/-- Partition `xs` into disjoint contiguous blocks of size `q` and take each block's average. -/
def chunkAvg (q : ℕ) (xs : List ℂ) : List ℂ :=
  if xs.length = 0 ∨ q = 0 then []
  else ((xs.take q).sum / (q : ℂ)) :: chunkAvg q (xs.drop q)
termination_by xs.length
decreasing_by
  simp_wf
  rename_i h
  have h1 : 0 < xs.length := Nat.pos_of_ne_zero (fun h0 ↦ h (Or.inl h0))
  have h2 : 0 < q := Nat.pos_of_ne_zero (fun h0 ↦ h (Or.inr h0))
  simpa using Nat.sub_lt h1 h2

/-- Repaired upward averaging pyramid returning `[A^0 f, A^1 f, ..., A^d f]` for branching
factors `Q = [q₁, ..., q_d]`. -/
def upwardPyramid (Q : List ℕ) (f : List ℂ) : List (List ℂ) :=
  match Q with
  | [] => [f]
  | q :: qs =>
    let sub := upwardPyramid qs f
    match sub with
    | [] => [f]
    | top :: _ => chunkAvg q top :: sub

/-- Subtract parent level averages `prev` (branching factor `q`) from child level `cur`. -/
def subtractParents (prev : List ℂ) (q : ℕ) (cur : List ℂ) : List ℂ :=
  cur.mapIdx fun j val ↦ val - prev.getD (j / q) 0

/-- Repaired `Q`-adic breadthwise decomposition algorithm `decomposeQ` (using mean aggregation and
aligned `0..d-1` level indexing, Section 4.2, L1945–1966). -/
def decomposeQ (Q : List ℕ) (f : List ℂ) : List (List ℂ) :=
  let Af := upwardPyramid Q f
  Af.take 1 ++ (List.range Q.length).map fun i ↦
    subtractParents (Af.getD i []) (Q.getD i 1) (Af.getD (i + 1) [])

/-- `chunkAvg` on an empty list is empty. -/
@[simp] theorem chunkAvg_nil (q : ℕ) : chunkAvg q [] = [] := by simp [chunkAvg]

/-- `chunkAvg` step on a non-empty list with positive block size. -/
theorem chunkAvg_cons_of_pos {q : ℕ} (hq : 0 < q) (x : ℂ) (xs : List ℂ) :
    chunkAvg q (x :: xs) =
      (((x :: xs).take q).sum / (q : ℂ)) :: chunkAvg q ((x :: xs).drop q) := by
  rw [chunkAvg, ite_eq_right_iff.mpr (by simp [hq.ne'])]

/-- `upwardPyramid` base case on empty branching factor list. -/
@[simp] theorem upwardPyramid_nil (f : List ℂ) : upwardPyramid [] f = [f] := by rfl

/-- `upwardPyramid` recursive step. -/
@[simp] theorem upwardPyramid_cons (q : ℕ) (qs : List ℕ) (f : List ℂ) :
    upwardPyramid (q :: qs) f =
      let sub := upwardPyramid qs f
      match sub with
      | [] => [f]
      | top :: _ => chunkAvg q top :: sub := by rfl

/-- Definitional unfolding of `subtractParents`. -/
theorem subtractParents_def (prev : List ℂ) (q : ℕ) (cur : List ℂ) :
    subtractParents prev q cur = cur.mapIdx fun j val ↦ val - prev.getD (j / q) 0 := by rfl

/-- Definitional unfolding of `decomposeQ`. -/
theorem decomposeQ_def (Q : List ℕ) (f : List ℂ) :
    decomposeQ Q f =
      let Af := upwardPyramid Q f
      Af.take 1 ++ (List.range Q.length).map fun i ↦
        subtractParents (Af.getD i []) (Q.getD i 1) (Af.getD (i + 1) []) := by rfl

private lemma list_sum_eq_finset_sum (l : List ℂ) :
    l.sum = ∑ r ∈ Finset.range l.length, l.getD r 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [add_comm]

private lemma chunkAvg_length {q m : ℕ} (hq : 0 < q) {xs : List ℂ}
    (hlen : xs.length = m * q) : (chunkAvg q xs).length = m := by
  induction m generalizing xs with
  | zero => simp [chunkAvg, hlen]
  | succ m ih =>
    have hpos : 0 < xs.length := by
      rw [hlen, Nat.succ_mul]; exact add_pos_of_nonneg_of_pos (Nat.zero_le _) hq
    rw [chunkAvg, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hpos.ne', hq.ne'⟩)),
      List.length_cons]
    have hdrop : (xs.drop q).length = m * q := by
      rw [List.length_drop, hlen, Nat.succ_mul, Nat.add_sub_cancel]
    rw [ih hdrop]

private lemma chunkAvg_getD {q m k : ℕ} (hq : 0 < q) (hk : k < m) {xs : List ℂ}
    (hlen : xs.length = m * q) :
    (chunkAvg q xs).getD k 0 = (∑ r ∈ Finset.range q, xs.getD (k * q + r) 0) / (q : ℂ) := by
  induction m generalizing k xs with
  | zero => omega
  | succ m ih =>
    have hpos : 0 < xs.length := by
      rw [hlen, Nat.succ_mul]; exact add_pos_of_nonneg_of_pos (Nat.zero_le _) hq
    rw [chunkAvg, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hpos.ne', hq.ne'⟩))]
    have hq_le : q ≤ xs.length := by rw [hlen, Nat.succ_mul]; exact Nat.le_add_left q (m * q)
    rcases k with _ | k
    · simp only [List.getD_cons_zero, Nat.zero_mul, zero_add]
      congr 1
      have htlen : (xs.take q).length = q := List.length_take_of_le hq_le
      rw [list_sum_eq_finset_sum, htlen]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' := Finset.mem_range.mp hr
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hr']
    · simp only [List.getD_cons_succ]
      have hdrop : (xs.drop q).length = m * q := by
        rw [List.length_drop, hlen, Nat.succ_mul, Nat.add_sub_cancel]
      rw [ih (Nat.lt_of_succ_lt_succ hk) hdrop]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hidx_eq : q + (k * q + r) = (k + 1) * q + r := by ring
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_drop, hidx_eq]

private lemma padicRevDigits_succ_mul_add (p : ℕ) [Fact p.Prime] {ℓ k r : ℕ}
    (hr : r < p) :
    padicRevDigits p (ℓ + 1) (k * p + r) = r * p ^ ℓ + padicRevDigits p ℓ k := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have happr1 : ((k * p + r : ℕ) : ℤ_[p]).appr 1 = r := by
    rw [PadicInt.appr_natCast, pow_one, mul_comm k p, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hd0 : ((k * p + r : ℕ) : ℤ_[p]).digit 0 = r := by
    rw [PadicInt.digit_eq_appr_div, happr1, pow_zero, Nat.div_one]
  have hds (i : ℕ) : ((k * p + r : ℕ) : ℤ_[p]).digit (i + 1) = (k : ℤ_[p]).digit i := by
    rw [PadicInt.digit_eq_appr_div, PadicInt.digit_eq_appr_div, PadicInt.appr_natCast,
      PadicInt.appr_natCast]
    have hdiv : (k * p + r) % p ^ (i + 1 + 1) = (k % p ^ (i + 1)) * p + r := by
      have hpow : p ^ (i + 1 + 1) = p ^ (i + 1) * p := pow_succ p (i + 1)
      have h1 : k % p ^ (i + 1) * p + r < p ^ (i + 1) * p := by
        have := Nat.succ_le_of_lt (Nat.mod_lt k (pow_pos hp_pos (i + 1)))
        nlinarith
      have h1' : k % p ^ (i + 1) * p + r < p ^ (i + 1 + 1) := hpow ▸ h1
      have hdecomp :
          k * p + r = (k / p ^ (i + 1)) * p ^ (i + 1 + 1) + (k % p ^ (i + 1) * p + r) := by
        rw [hpow]
        have := Nat.div_add_mod k (p ^ (i + 1))
        nlinarith
      rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1']
    rw [hdiv, pow_succ' p i, ← Nat.div_div_eq_div_mul, add_comm _ r,
      Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hr, zero_add]
  rw [padicRevDigits_def, Finset.sum_range_succ']
  simp only [tsub_zero, Nat.add_sub_cancel, hd0]
  rw [add_comm _ (r * p ^ ℓ)]
  congr 1
  rw [padicRevDigits_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hds i, show ℓ - (i + 1) = ℓ - 1 - i by omega]

section MonnaTreeCorrespondence

variable (p : ℕ) [Fact p.Prime]

/-- Coset average value of `u ∈ L^2(ℤ_p, μ)` at level `ℓ` in Monna index `j` (`0` out of range). -/
def monnaCosetVal (ℓ : ℕ) (u : Lp ℂ 2 (padicIntHaar p)) (j : ℕ) : ℂ :=
  if h : j < p ^ ℓ then
    (p : ℂ) ^ ℓ *
      ∫ z in padicCoset p ℓ ⟨padicRevDigits p ℓ j, padicRevDigits_lt p h⟩,
        (u : ℤ_[p] → ℂ) z ∂padicIntHaar p
  else 0

/-- Monna-ordered length-`p^ℓ` vector representing `breadthLevelAvg p u ℓ` (L1921–1926). -/
def monnaCosetList (ℓ : ℕ) (u : Lp ℂ 2 (padicIntHaar p)) : List ℂ :=
  (List.range (p ^ ℓ)).map (monnaCosetVal p ℓ u)

lemma monnaCosetList_length (ℓ : ℕ) (u : Lp ℂ 2 (padicIntHaar p)) :
    (monnaCosetList p ℓ u).length = p ^ ℓ := by
  simp [monnaCosetList]

lemma monnaCosetList_getD (ℓ : ℕ) (u : Lp ℂ 2 (padicIntHaar p)) (j : ℕ) :
    (monnaCosetList p ℓ u).getD j 0 = monnaCosetVal p ℓ u j := by
  rw [List.getD_eq_getElem?_getD, monnaCosetList, List.getElem?_map]
  by_cases h : j < p ^ ℓ
  · rw [List.getElem?_eq_getElem (by simp [h]), List.getElem_range]
    simp [monnaCosetVal, h]
  · rw [List.getElem?_eq_none (by simp [Nat.le_of_not_lt h])]
    simp [monnaCosetVal, h]

private lemma chunkAvg_monnaCosetList (ℓ : ℕ) (u : Lp ℂ 2 (padicIntHaar p)) :
    chunkAvg p (monnaCosetList p (ℓ + 1) u) = monnaCosetList p ℓ u := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hlen1 : (monnaCosetList p (ℓ + 1) u).length = p ^ ℓ * p := by
    rw [monnaCosetList_length, pow_succ]
  have hlen_chunk : (chunkAvg p (monnaCosetList p (ℓ + 1) u)).length = p ^ ℓ :=
    chunkAvg_length hp_pos hlen1
  refine List.ext_getElem (hlen_chunk.trans (monnaCosetList_length p ℓ u).symm) fun k hk1 hk2 ↦ ?_
  have hk : k < p ^ ℓ := hlen_chunk ▸ hk1
  have hget1 : (chunkAvg p (monnaCosetList p (ℓ + 1) u))[k] =
      (chunkAvg p (monnaCosetList p (ℓ + 1) u)).getD k 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]; rfl
  have hget2 : (monnaCosetList p ℓ u)[k] = (monnaCosetList p ℓ u).getD k 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl
  rw [hget1, hget2, chunkAvg_getD hp_pos hk hlen1, monnaCosetList_getD]
  simp_rw [monnaCosetList_getD]
  let bk : ℕ := padicRevDigits p ℓ k
  have hbk : bk < p ^ ℓ := padicRevDigits_lt p hk
  have hkp_lt (r : ℕ) (hr : r < p) : k * p + r < p ^ (ℓ + 1) := by
    have : k + 1 ≤ p ^ ℓ := Nat.succ_le_of_lt hk
    calc k * p + r < k * p + p := Nat.add_lt_add_left hr _
      _ = (k + 1) * p := by ring
      _ ≤ p ^ ℓ * p := Nat.mul_le_mul_right p this
      _ = p ^ (ℓ + 1) := (pow_succ p ℓ).symm
  let child (r : ℕ) : Set ℤ_[p] :=
    if h : r < p then
      padicCoset p (ℓ + 1) ⟨padicRevDigits p (ℓ + 1) (k * p + r),
        padicRevDigits_lt p (hkp_lt r h)⟩
    else ∅
  have hchild_meas (r : ℕ) : MeasurableSet (child r) := by
    dsimp only [child]; split_ifs
    · exact measurableSet_padicCoset p (ℓ + 1) _
    · exact MeasurableSet.empty
  have hchild_disj : Set.PairwiseDisjoint (Finset.range p : Set ℕ) child := by
    intro r₁ hr₁ r₂ hr₂ hne
    have hr₁' : r₁ < p := Finset.mem_range.mp hr₁
    have hr₂' : r₂ < p := Finset.mem_range.mp hr₂
    change Disjoint (child r₁) (child r₂)
    simp only [child, hr₁', hr₂', ↓reduceDIte]
    refine padicCoset_pairwiseDisjoint p (ℓ + 1) trivial trivial ?_
    intro hfin
    have hval := congrArg Fin.val hfin
    have heq := congrArg (padicRevDigits p (ℓ + 1)) hval
    rw [padicRevDigits_padicRevDigits p (hkp_lt r₁ hr₁'),
      padicRevDigits_padicRevDigits p (hkp_lt r₂ hr₂')] at heq
    omega
  have hchild_union : (⋃ r ∈ Finset.range p, child r) = padicCoset p ℓ ⟨bk, hbk⟩ := by
    ext z
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨r, hr, hzr⟩
      simp only [child, hr, ↓reduceDIte, mem_padicCoset_iff] at hzr
      change z.appr (ℓ + 1) = padicRevDigits p (ℓ + 1) (k * p + r) at hzr
      rw [mem_padicCoset_iff]
      change z.appr ℓ = bk
      rw [← PadicInt.appr_mod_pow z (Nat.le_succ ℓ), hzr,
        padicRevDigits_succ_mul_add p hr, add_comm,
        show (bk + r * p ^ ℓ) % p ^ ℓ = bk from by
          rw [add_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbk]]
    · intro hz
      rw [mem_padicCoset_iff] at hz
      change z.appr ℓ = bk at hz
      let r := z.digit ℓ
      have hr : r < p := z.digit_lt ℓ
      refine ⟨r, hr, ?_⟩
      simp only [child, hr, ↓reduceDIte, mem_padicCoset_iff]
      have hbk_eq : padicRevDigits p ℓ k = bk := rfl
      rw [padicRevDigits_succ_mul_add p hr, hbk_eq, ← hz, add_comm (r * p ^ ℓ),
        ← PadicInt.appr_succ_eq_add_digit_mul_pow z ℓ]
  have hint_u : Integrable (u : ℤ_[p] → ℂ) (padicIntHaar p) :=
    (Lp.memLp u).integrable one_le_two
  have hsum_int :
      (∑ r ∈ Finset.range p, monnaCosetVal p (ℓ + 1) u (k * p + r)) =
        (p : ℂ) ^ (ℓ + 1) * ∫ z in padicCoset p ℓ ⟨bk, hbk⟩, (u : ℤ_[p] → ℂ) z ∂padicIntHaar p := by
    have hterm (r : ℕ) (hr : r ∈ Finset.range p) :
        monnaCosetVal p (ℓ + 1) u (k * p + r) =
          (p : ℂ) ^ (ℓ + 1) * ∫ z in child r, (u : ℤ_[p] → ℂ) z ∂padicIntHaar p := by
      have hr' := Finset.mem_range.mp hr
      simp only [monnaCosetVal, child, hkp_lt r hr', hr', ↓reduceDIte]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ← integral_biUnion_finset (Finset.range p) (fun r _ ↦ hchild_meas r) hchild_disj
        (fun r _ ↦ hint_u.integrableOn), hchild_union]
  rw [hsum_int]
  simp only [monnaCosetVal, hk, ↓reduceDIte, pow_succ]
  rw [mul_assoc, mul_comm (p : ℂ), ← mul_assoc, mul_div_cancel_right₀ _ hpC]

private lemma upwardPyramid_replicate_shift (k m : ℕ) (u : Lp ℂ 2 (padicIntHaar p)) :
    upwardPyramid (List.replicate k p) (monnaCosetList p (m + k) u) =
      List.ofFn fun i : Fin (k + 1) ↦ monnaCosetList p (m + i.1) u := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ]
    dsimp only [upwardPyramid]
    have hshift : m + (k + 1) = (m + 1) + k := by omega
    rw [hshift, ih (m + 1)]
    have hhead :
        (List.ofFn fun i : Fin (k + 1) ↦ monnaCosetList p (m + 1 + i.1) u) =
          monnaCosetList p (m + 1) u ::
            List.ofFn fun i : Fin k ↦ monnaCosetList p (m + 1 + (i.1 + 1)) u := by
      rw [List.ofFn_succ]; rfl
    rw [hhead]
    dsimp only
    rw [chunkAvg_monnaCosetList p m u]
    rw [List.ofFn_succ, Fin.val_zero, add_zero]
    congr 1
    rw [List.ofFn_succ]
    simp only [Fin.val_succ, Fin.val_zero, zero_add]
    congr 1
    exact congrArg List.ofFn
      (funext fun i ↦ congrArg (fun n ↦ monnaCosetList p n u) (by omega))

/-- **Pyramid correctness (Section 4.2)**: On the Monna-ordered vector `monnaCosetList p d u`,
row `ℓ` (`ℓ ≤ d`) of `upwardPyramid (List.replicate d p)` equals `monnaCosetList p ℓ u`, whose
entry `k` equals `breadthLevelAvg p u ℓ` on the `k`-th Monna coset at depth `ℓ`. -/
theorem upwardPyramid_monnaCosetList (d : ℕ) (u : Lp ℂ 2 (padicIntHaar p)) :
    upwardPyramid (List.replicate d p) (monnaCosetList p d u) =
      List.ofFn fun ℓ : Fin (d + 1) ↦ monnaCosetList p ℓ.1 u := by
  simpa using upwardPyramid_replicate_shift p d 0 u

private lemma decomposeQ_replicate_row_succ (d ℓ : ℕ) (hℓ : ℓ < d) (j : ℕ)
    (hj : j < p ^ (ℓ + 1)) (u : Lp ℂ 2 (padicIntHaar p)) :
    ((decomposeQ (List.replicate d p) (monnaCosetList p d u)).getD (ℓ + 1) []).getD j 0 =
      monnaCosetVal p (ℓ + 1) u j - monnaCosetVal p ℓ u (j / p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpyr := upwardPyramid_monnaCosetList p d u
  have htake : ((upwardPyramid (List.replicate d p) (monnaCosetList p d u)).take 1).length = 1 := by
    rw [hpyr, List.length_take, List.length_ofFn]; omega
  simp only [decomposeQ, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [htake]; omega), htake, show ℓ + 1 - 1 = ℓ by omega,
    List.getElem?_map, List.getElem?_range (by simpa using hℓ), Option.map_some, Option.getD_some,
    hpyr]
  have hget_pyr (m : ℕ) (hm : m ≤ d) :
      ((List.ofFn fun r : Fin (d + 1) ↦ monnaCosetList p r.1 u)[m]?).getD [] =
        monnaCosetList p m u := by
    rw [List.getElem?_ofFn]
    simp [Nat.lt_succ_of_le hm]
  rw [hget_pyr ℓ hℓ.le, hget_pyr (ℓ + 1) hℓ, List.getElem?_replicate,
    ite_eq_left_iff.mpr fun h ↦ absurd hℓ h, Option.getD_some, subtractParents,
    List.getElem?_mapIdx,
    List.getElem?_eq_getElem (by rw [monnaCosetList_length]; exact hj)]
  dsimp only [Option.map_some, Option.getD_some]
  have hget_j : (monnaCosetList p (ℓ + 1) u)[j]'(by rw [monnaCosetList_length]; exact hj) =
      monnaCosetVal p (ℓ + 1) u j := by
    have := monnaCosetList_getD p (ℓ + 1) u j
    rwa [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [monnaCosetList_length]; exact hj)] at this
  rw [hget_j, monnaCosetList_getD]

/-- **Algorithm correctness (Section 4.2)**: Row `0` of `decomposeQ` is `[∫ u]`, and for every
`ℓ < d` and Monna index `j < p ^ (ℓ + 1)`, row `ℓ + 1` at `j` equals the a.e. constant value of
`breadthComponent p u ℓ` on `padicCoset p (ℓ + 1) ⟨padicRevDigits p (ℓ + 1) j, _⟩`. -/
theorem decomposeQ_monnaCosetList_row0 (d : ℕ) (u : Lp ℂ 2 (padicIntHaar p)) :
    (decomposeQ (List.replicate d p) (monnaCosetList p d u)).getD 0 [] =
      [∫ z : ℤ_[p], (u : ℤ_[p] → ℂ) z ∂padicIntHaar p] := by
  have hpyr := upwardPyramid_monnaCosetList p d u
  have htake : ((upwardPyramid (List.replicate d p) (monnaCosetList p d u)).take 1).length = 1 := by
    rw [hpyr, List.length_take, List.length_ofFn]; omega
  rw [decomposeQ, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [htake]; exact Nat.zero_lt_one), hpyr,
    List.getElem?_take_of_lt (by omega), List.getElem?_ofFn]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, pow_zero, List.range_one, List.map_cons,
    List.map_nil, Option.getD_some, monnaCosetList, monnaCosetVal, Nat.zero_lt_one, one_mul]
  have h0 :
      padicCoset p 0 ⟨padicRevDigits p 0 0, padicRevDigits_lt p Nat.zero_lt_one⟩ = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (mem_padicCoset_iff p).mpr <| by
      have hz0 := z.appr_lt 0
      simp only [pow_zero] at hz0
      change z.appr 0 = padicRevDigits p 0 0
      simp only [padicRevDigits_def, Finset.range_zero, Finset.sum_empty]
      omega
  rw [h0, setIntegral_univ]

/-- Row `ℓ + 1` (`ℓ < d`) of `decomposeQ` matches `breadthComponent p u ℓ` a.e. on each coset. -/
theorem decomposeQ_monnaCosetList_ae_eq (d ℓ : ℕ) (hℓ : ℓ < d) (j : Fin (p ^ (ℓ + 1)))
    (u : Lp ℂ 2 (padicIntHaar p)) :
    ∀ᵐ z ∂(padicIntHaar p),
      z ∈ padicCoset p (ℓ + 1) ⟨padicRevDigits p (ℓ + 1) j.1, padicRevDigits_lt p j.2⟩ →
        (breadthComponent p u ℓ : ℤ_[p] → ℂ) z =
          ((decomposeQ (List.replicate d p)
            (monnaCosetList p d u)).getD (ℓ + 1) []).getD j.1 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hj_lt : j.1 / p < p ^ ℓ := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact j.2)
  have hj_eq : (j.1 / p) * p + j.1 % p = j.1 := by
    rw [mul_comm]; exact Nat.div_add_mod j.1 p
  have hsub :
      padicCoset p (ℓ + 1) ⟨padicRevDigits p (ℓ + 1) j.1, padicRevDigits_lt p j.2⟩ ⊆
        padicCoset p ℓ ⟨padicRevDigits p ℓ (j.1 / p), padicRevDigits_lt p hj_lt⟩ := by
    intro z hz
    rw [mem_padicCoset_iff] at hz ⊢
    change z.appr (ℓ + 1) = padicRevDigits p (ℓ + 1) j.1 at hz
    change z.appr ℓ = padicRevDigits p ℓ (j.1 / p)
    conv_lhs =>
      rw [← PadicInt.appr_mod_pow z (Nat.le_succ ℓ), hz, ← hj_eq,
        padicRevDigits_succ_mul_add p (Nat.mod_lt j.1 hp_pos)]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (padicRevDigits_lt p hj_lt)]
  have hcoset (m : ℕ) (C : Fin (p ^ m)) :
      ∀ᵐ z ∂(padicIntHaar p), z ∈ padicCoset p m C →
        (breadthLevelAvg p u m : ℤ_[p] → ℂ) z =
          (p : ℂ) ^ m * ∫ w in padicCoset p m C, (u : ℤ_[p] → ℂ) w ∂padicIntHaar p := by
    filter_upwards [breadthLevelAvg_coeFn p u m] with z hz hzc
    have hball : {w : ℤ_[p] | ‖w - z‖ ≤ (p : ℝ) ^ (-(m : ℤ))} = padicCoset p m C := by
      ext w
      change ‖w - z‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ↔ w ∈ padicCoset p m C
      rw [mem_padicCoset_iff, PadicInt.appr_eq_iff_norm_sub_le w C.2]
      have hzd : ‖z - (C.1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by rwa [padicCoset_def] at hzc
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · rw [show w - (C.1 : ℤ_[p]) = (w - z) + (z - (C.1 : ℤ_[p])) by ring]
        exact (PadicInt.nonarchimedean _ _).trans (max_le hw hzd)
      · rw [show w - z = (w - (C.1 : ℤ_[p])) + ((C.1 : ℤ_[p]) - z) by ring]
        exact (PadicInt.nonarchimedean _ _).trans
          (max_le hw (by simpa [norm_sub_rev] using hzd))
    rw [hz, hball]
  filter_upwards [Lp.coeFn_sub (breadthLevelAvg p u (ℓ + 1)) (breadthLevelAvg p u ℓ),
    hcoset (ℓ + 1) ⟨padicRevDigits p (ℓ + 1) j.1, padicRevDigits_lt p j.2⟩,
    hcoset ℓ ⟨padicRevDigits p ℓ (j.1 / p), padicRevDigits_lt p hj_lt⟩] with z hz_sub hc1 hc0 hzm
  rw [breadthComponent_eq_sub_breadthLevelAvg, hz_sub, Pi.sub_apply, hc1 hzm, hc0 (hsub hzm),
    decomposeQ_replicate_row_succ p d ℓ hℓ j.1 j.2 u]
  simp only [monnaCosetVal, j.2, hj_lt, ↓reduceDIte]

end MonnaTreeCorrespondence

section MixedRadixCorrectness

private lemma finset_range_mul_sum_eq {q B : ℕ} (g : ℕ → ℂ) :
    (∑ t ∈ Finset.range (q * B), g t) =
      ∑ u ∈ Finset.range q, ∑ r ∈ Finset.range B, g (u * B + r) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma upwardPyramid_head_ne_nil (Q : List ℕ) (f : List ℂ) :
    upwardPyramid Q f ≠ [] := by
  induction Q with
  | nil => simp
  | cons q qs ih =>
    cases h : upwardPyramid qs f <;> simp [h]

/-- Total number of rows in `upwardPyramid Q f` is `Q.length + 1`. -/
theorem upwardPyramid_length (Q : List ℕ) (f : List ℂ) :
    (upwardPyramid Q f).length = Q.length + 1 := by
  induction Q with
  | nil => simp
  | cons q qs ih =>
    cases h : upwardPyramid qs f with
    | nil => exact absurd h (upwardPyramid_head_ne_nil qs f)
    | cons top rest =>
      have hlen : (top :: rest).length = qs.length + 1 := h ▸ ih
      rw [upwardPyramid_cons, h, List.length_cons, hlen, List.length_cons]

private lemma list_take_succ_prod {Q : List ℕ} {i : ℕ} (hi : i < Q.length) :
    (Q.take (i + 1)).prod = (Q.take i).prod * Q.getD i 1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.prod_append,
    List.prod_singleton, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma list_drop_eq_mul_drop_succ {Q : List ℕ} {i : ℕ} (hi : i < Q.length) :
    (Q.drop i).prod = Q.getD i 1 * (Q.drop (i + 1)).prod := by
  rw [← List.cons_getElem_drop_succ (h := hi), List.prod_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

private lemma upwardPyramid_getD_inv (Q : List ℕ) (hQ : ∀ q ∈ Q, 0 < q) (m : ℕ) (f : List ℂ)
    (hf : f.length = m * Q.prod) {i : ℕ} (hi : i ≤ Q.length) :
    ((upwardPyramid Q f).getD i []).length = m * (Q.take i).prod ∧
      ∀ k < m * (Q.take i).prod,
        ((upwardPyramid Q f).getD i []).getD k 0 =
          (∑ r ∈ Finset.range (Q.drop i).prod, f.getD (k * (Q.drop i).prod + r) 0) /
            ((Q.drop i).prod : ℂ) := by
  induction Q generalizing m i with
  | nil =>
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp only [upwardPyramid_nil, List.getD_cons_zero, List.take_nil, List.prod_nil, mul_one,
      List.drop_nil, Finset.range_one, Finset.sum_singleton, add_zero, Nat.cast_one, div_one]
    exact ⟨by simpa using hf, fun _ _ ↦ trivial⟩
  | cons q qs ih =>
    have hq_pos : 0 < q := hQ q (by simp)
    have hqs : ∀ q' ∈ qs, 0 < q' := fun q' hq' ↦ hQ q' (by simp [hq'])
    have hf' : f.length = (m * q) * qs.prod := by
      simpa [List.prod_cons, mul_assoc] using hf
    cases hsub : upwardPyramid qs f with
    | nil => exact absurd hsub (upwardPyramid_head_ne_nil qs f)
    | cons top rest =>
      have hpyr : upwardPyramid (q :: qs) f = chunkAvg q top :: top :: rest := by
        simp [upwardPyramid_cons, hsub]
      rcases i with _ | j
      · have h0 := ih hqs (m * q) hf' (Nat.zero_le _)
        simp only [List.take_zero, List.prod_nil, mul_one, List.drop_zero] at h0
        rw [hsub, List.getD_cons_zero] at h0
        rcases h0 with ⟨htop_len, htop_get⟩
        refine ⟨by simpa [hpyr, List.take_zero, List.prod_nil, mul_one] using
          chunkAvg_length hq_pos htop_len, fun k hk ↦ ?_⟩
        simp only [List.take_zero, List.prod_nil, mul_one] at hk
        rw [hpyr, List.getD_cons_zero, chunkAvg_getD hq_pos hk htop_len, List.drop_zero,
          List.prod_cons]
        have hsum_u :
            (∑ u ∈ Finset.range q, top.getD (k * q + u) 0) =
              (∑ u ∈ Finset.range q,
                ∑ r ∈ Finset.range qs.prod, f.getD ((k * q + u) * qs.prod + r) 0) /
                (qs.prod : ℂ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hu' := Finset.mem_range.mp hu
          have hku : k * q + u < m * q := calc
            k * q + u < k * q + q := Nat.add_lt_add_left hu' _
            _ = (k + 1) * q := by ring
            _ ≤ m * q := Nat.mul_le_mul_right q hk
          exact htop_get (k * q + u) hku
        rw [hsum_u, div_div, ← Nat.cast_mul, mul_comm (qs.prod) q]
        congr 1
        rw [finset_range_mul_sum_eq]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show k * (q * qs.prod) + (u * qs.prod + r) = (k * q + u) * qs.prod + r by ring]
      · have hj := ih hqs (m * q) hf' (Nat.le_of_succ_le_succ hi)
        rw [hpyr, List.getD_cons_succ, ← hsub]
        simpa [List.take_succ_cons, List.prod_cons, List.drop_succ_cons, mul_assoc] using hj

/-- **Mixed-radix pyramid row length (Section 4.2)**: For any `Q : List ℕ` of positive branching
factors and input `f` of length `Q.prod`, row `i ≤ Q.length` of `upwardPyramid Q f` has length
`(Q.take i).prod`. -/
theorem upwardPyramid_getD_length {Q : List ℕ} (hQ : ∀ q ∈ Q, 0 < q) {f : List ℂ}
    (hf : f.length = Q.prod) {i : ℕ} (hi : i ≤ Q.length) :
    ((upwardPyramid Q f).getD i []).length = (Q.take i).prod := by
  simpa using (upwardPyramid_getD_inv Q hQ 1 f (by simpa using hf) hi).1

/-- **Mixed-radix pyramid block-average invariant (Section 4.2)**: For any positive `Q : List ℕ`
and `f` of length `Q.prod`, entry `k < (Q.take i).prod` of row `i ≤ Q.length` in `upwardPyramid Q f`
equals the arithmetic mean of the `k`-th block of size `(Q.drop i).prod` of `f`. -/
theorem upwardPyramid_getD_eq_blockAvg {Q : List ℕ} (hQ : ∀ q ∈ Q, 0 < q) {f : List ℂ}
    (hf : f.length = Q.prod) {i k : ℕ} (hi : i ≤ Q.length) (hk : k < (Q.take i).prod) :
    ((upwardPyramid Q f).getD i []).getD k 0 =
      (∑ r ∈ Finset.range (Q.drop i).prod, f.getD (k * (Q.drop i).prod + r) 0) /
        ((Q.drop i).prod : ℂ) := by
  simpa using (upwardPyramid_getD_inv Q hQ 1 f (by simpa using hf) hi).2 k (by simpa using hk)

/-- The bottom row `Q.length` of `upwardPyramid Q f` equals `f` when `f.length = Q.prod`. -/
theorem upwardPyramid_getD_last {Q : List ℕ} (hQ : ∀ q ∈ Q, 0 < q) {f : List ℂ}
    (hf : f.length = Q.prod) :
    (upwardPyramid Q f).getD Q.length [] = f := by
  have hlen := upwardPyramid_getD_length hQ hf le_rfl
  rw [List.take_length, ← hf] at hlen
  refine List.ext_getElem hlen fun k hk1 hk2 ↦ ?_
  have hk_prod : k < (Q.take Q.length).prod := by simpa [List.take_length, hf] using hk2
  have havg := upwardPyramid_getD_eq_blockAvg hQ hf le_rfl hk_prod
  simp only [List.drop_length, List.prod_nil, Finset.range_one, Finset.sum_singleton, mul_one,
    add_zero, Nat.cast_one, div_one] at havg
  have hget1 : ((upwardPyramid Q f).getD Q.length [])[k] =
      ((upwardPyramid Q f).getD Q.length []).getD k 0 := by
    conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]
    rfl
  have hget2 : f[k] = f.getD k 0 := by
    conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
    rfl
  rw [hget1, hget2, havg]

/-- Total number of rows returned by `decomposeQ Q f` is `Q.length + 1`. -/
theorem decomposeQ_length (Q : List ℕ) (f : List ℂ) :
    (decomposeQ Q f).length = Q.length + 1 := by
  have htake : ((upwardPyramid Q f).take 1).length = 1 := by
    rw [List.length_take, upwardPyramid_length]; omega
  rw [decomposeQ_def, List.length_append, htake, List.length_map, List.length_range, add_comm]

/-- For general positive `Q : List ℕ` and `f` of length `Q.prod`, row `0` of `decomposeQ Q f`
equals `[f.sum / Q.prod]`. -/
theorem decomposeQ_row0_eq_mean {Q : List ℕ} (hQ : ∀ q ∈ Q, 0 < q) {f : List ℂ}
    (hf : f.length = Q.prod) :
    (decomposeQ Q f).getD 0 [] = [f.sum / (Q.prod : ℂ)] := by
  have htake : ((upwardPyramid Q f).take 1).length = 1 := by
    rw [List.length_take, upwardPyramid_length]; omega
  have hlen0 : ((upwardPyramid Q f).getD 0 []).length = 1 := by
    simpa using upwardPyramid_getD_length hQ hf (Nat.zero_le _)
  have hval0 : ((upwardPyramid Q f).getD 0 []).getD 0 0 = f.sum / (Q.prod : ℂ) := by
    have h := upwardPyramid_getD_eq_blockAvg hQ hf (Nat.zero_le _) (k := 0) (by simp)
    simpa [list_sum_eq_finset_sum, hf] using h
  have hrow0 : (upwardPyramid Q f).getD 0 [] = [f.sum / (Q.prod : ℂ)] := by
    refine List.ext_getElem (by simpa using hlen0) fun k hk1 hk2 ↦ ?_
    have hk0 : k = 0 := by simpa using hk2
    subst hk0
    have hget1 : ((upwardPyramid Q f).getD 0 [])[0] = ((upwardPyramid Q f).getD 0 []).getD 0 0 := by
      conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]
      rfl
    rw [hget1, hval0, List.getElem_singleton]
  rw [decomposeQ_def, List.getD_eq_getElem?_getD]
  dsimp only
  rw [List.getElem?_append_left (by rw [htake]; exact Nat.zero_lt_one),
    List.getElem?_take_of_lt Nat.zero_lt_one]
  simpa [List.getD_eq_getElem?_getD] using hrow0

/-- For general positive `Q : List ℕ` and `f` of length `Q.prod`, entry `j` of row `i + 1` in
`decomposeQ Q f` (`i < Q.length`, `j < (Q.take (i + 1)).prod`) equals the pyramid difference
`Af[i + 1][j] - Af[i][j / Q[i]]`. -/
theorem decomposeQ_getD_succ_apply {Q : List ℕ} (hQ : ∀ q ∈ Q, 0 < q) {f : List ℂ}
    (hf : f.length = Q.prod) {i j : ℕ} (hi : i < Q.length) (hj : j < (Q.take (i + 1)).prod) :
    ((decomposeQ Q f).getD (i + 1) []).getD j 0 =
      ((upwardPyramid Q f).getD (i + 1) []).getD j 0 -
        ((upwardPyramid Q f).getD i []).getD (j / Q.getD i 1) 0 := by
  have htake : ((upwardPyramid Q f).take 1).length = 1 := by
    rw [List.length_take, upwardPyramid_length]; omega
  have hlen1 : ((upwardPyramid Q f).getD (i + 1) []).length = (Q.take (i + 1)).prod :=
    upwardPyramid_getD_length hQ hf (Nat.succ_le_of_lt hi)
  have hrow : (decomposeQ Q f).getD (i + 1) [] =
      subtractParents ((upwardPyramid Q f).getD i []) (Q.getD i 1)
        ((upwardPyramid Q f).getD (i + 1) []) := by
    rw [decomposeQ_def, List.getD_eq_getElem?_getD]
    dsimp only
    rw [List.getElem?_append_right (by rw [htake]; omega), htake, show i + 1 - 1 = i by omega,
      List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  rw [hrow, subtractParents_def, List.getD_eq_getElem?_getD, List.getElem?_mapIdx,
    List.getElem?_eq_getElem (hlen1.symm ▸ hj)]
  dsimp only [Option.map_some, Option.getD_some]
  conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen1.symm ▸ hj),
    Option.getD_some]

/-- **Zero sibling-sum invariant (Section 4.2)**: For general positive `Q : List ℕ` and `f` of
length `Q.prod`, summing the `Q[i]` children of parent `k` in difference row `i + 1` of
`decomposeQ Q f` yields `0`. -/
theorem decomposeQ_sibling_sum_eq_zero {Q : List ℕ} (hQ : ∀ q ∈ Q, 0 < q) {f : List ℂ}
    (hf : f.length = Q.prod) {i k : ℕ} (hi : i < Q.length) (hk : k < (Q.take i).prod) :
    ∑ r ∈ Finset.range (Q.getD i 1),
        ((decomposeQ Q f).getD (i + 1) []).getD (k * Q.getD i 1 + r) 0 = 0 := by
  have hqi_mem : Q[i] ∈ Q := List.getElem_mem hi
  have hqi_pos : 0 < Q.getD i 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hQ _ hqi_mem
  have hqi_ne : (Q.getD i 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqi_pos.ne'
  have hdrop_pos : 0 < (Q.drop (i + 1)).prod :=
    List.prod_pos fun q hq ↦ hQ q (List.mem_of_mem_drop hq)
  have hdrop_ne : ((Q.drop (i + 1)).prod : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdrop_pos.ne'
  have hchild_lt (r : ℕ) (hr : r < Q.getD i 1) : k * Q.getD i 1 + r < (Q.take (i + 1)).prod := by
    rw [list_take_succ_prod hi]
    calc k * Q.getD i 1 + r < k * Q.getD i 1 + Q.getD i 1 := Nat.add_lt_add_left hr _
      _ = (k + 1) * Q.getD i 1 := by ring
      _ ≤ (Q.take i).prod * Q.getD i 1 := Nat.mul_le_mul_right _ hk
  have hdiv_eq (r : ℕ) (hr : r < Q.getD i 1) : (k * Q.getD i 1 + r) / Q.getD i 1 = k := by
    rw [add_comm, Nat.add_mul_div_right _ _ hqi_pos, Nat.div_eq_of_lt hr, zero_add]
  have hterm (r : ℕ) (hr : r ∈ Finset.range (Q.getD i 1)) :
      ((decomposeQ Q f).getD (i + 1) []).getD (k * Q.getD i 1 + r) 0 =
        ((upwardPyramid Q f).getD (i + 1) []).getD (k * Q.getD i 1 + r) 0 -
          ((upwardPyramid Q f).getD i []).getD k 0 := by
    have hr' := Finset.mem_range.mp hr
    rw [decomposeQ_getD_succ_apply hQ hf hi (hchild_lt r hr'), hdiv_eq r hr']
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have havg_c (r : ℕ) (hr : r ∈ Finset.range (Q.getD i 1)) :
      ((upwardPyramid Q f).getD (i + 1) []).getD (k * Q.getD i 1 + r) 0 =
        (∑ s ∈ Finset.range (Q.drop (i + 1)).prod,
            f.getD ((k * Q.getD i 1 + r) * (Q.drop (i + 1)).prod + s) 0) /
          ((Q.drop (i + 1)).prod : ℂ) :=
    upwardPyramid_getD_eq_blockAvg hQ hf (Nat.succ_le_of_lt hi)
      (hchild_lt r (Finset.mem_range.mp hr))
  rw [Finset.sum_congr rfl havg_c, ← Finset.sum_div,
    upwardPyramid_getD_eq_blockAvg hQ hf hi.le hk, list_drop_eq_mul_drop_succ hi, Nat.cast_mul,
    finset_range_mul_sum_eq]
  have hsum_eq :
      (∑ u ∈ Finset.range (Q.getD i 1), ∑ s ∈ Finset.range (Q.drop (i + 1)).prod,
          f.getD (k * (Q.getD i 1 * (Q.drop (i + 1)).prod) + (u * (Q.drop (i + 1)).prod + s)) 0) =
        ∑ r ∈ Finset.range (Q.getD i 1), ∑ s ∈ Finset.range (Q.drop (i + 1)).prod,
          f.getD ((k * Q.getD i 1 + r) * (Q.drop (i + 1)).prod + s) 0 :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring_nf
  rw [← hsum_eq]
  field_simp [hqi_ne, hdrop_ne]
  simp

/-- **Exact mixed-radix reconstruction theorem (Section 4.2)**: For any list of positive branching
factors `Q : List ℕ` and any vector `f : List ℂ` of length `Q.prod`, every entry `f.getD j 0`
(`j < f.length`) is recovered by summing its ancestor entries along `decomposeQ Q f`. -/
theorem decomposeQ_reconstruct {Q : List ℕ} (hQ : ∀ q ∈ Q, 0 < q) {f : List ℂ}
    (hf : f.length = Q.prod) {j : ℕ} (hj : j < f.length) :
    ((decomposeQ Q f).getD 0 []).getD 0 0 +
        ∑ i ∈ Finset.range Q.length,
          ((decomposeQ Q f).getD (i + 1) []).getD (j / (Q.drop (i + 1)).prod) 0 =
      f.getD j 0 := by
  let anc : ℕ → ℂ := fun i ↦ ((upwardPyramid Q f).getD i []).getD (j / (Q.drop i).prod) 0
  have hj_prod : j < Q.prod := hf ▸ hj
  have hdrop_pos (k : ℕ) : 0 < (Q.drop k).prod := by
    refine List.prod_pos fun q hq ↦ hQ q (List.mem_of_mem_drop hq)
  have htake_drop (k : ℕ) : (Q.take k).prod * (Q.drop k).prod = Q.prod := by
    rw [← List.prod_append, List.take_append_drop]
  have hanc_lt (k : ℕ) : j / (Q.drop k).prod < (Q.take k).prod :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm, htake_drop]; exact hj_prod)
  have hrow0 : ((decomposeQ Q f).getD 0 []).getD 0 0 = anc 0 := by
    rw [decomposeQ_row0_eq_mean hQ hf, List.getD_cons_zero]
    dsimp only [anc]
    rw [List.drop_zero, Nat.div_eq_of_lt hj_prod]
    exact (upwardPyramid_getD_eq_blockAvg hQ hf (Nat.zero_le _) (k := 0) (by simp)
      |>.trans (by simp [list_sum_eq_finset_sum, hf])).symm
  have hdiff (i : ℕ) (hi : i ∈ Finset.range Q.length) :
      ((decomposeQ Q f).getD (i + 1) []).getD (j / (Q.drop (i + 1)).prod) 0 =
        anc (i + 1) - anc i := by
    have hi' := Finset.mem_range.mp hi
    rw [decomposeQ_getD_succ_apply hQ hf hi' (hanc_lt (i + 1))]
    dsimp only [anc]
    rw [Nat.div_div_eq_div_mul, mul_comm ((Q.drop (i + 1)).prod), ← list_drop_eq_mul_drop_succ hi']
  rw [hrow0, Finset.sum_congr rfl hdiff, Finset.sum_range_sub anc Q.length, add_sub_cancel]
  dsimp only [anc]
  rw [List.drop_length, List.prod_nil, Nat.div_one, upwardPyramid_getD_last hQ hf]

end MixedRadixCorrectness

section ComplexityAndEvolution

/-- **Space complexity (Section 4.2, L1968–1970)**:
$(p - 1) \sum_{k=0}^{d} p^k = p^{d+1} - 1$. -/
theorem breadthwise_space_count (p d : ℕ) (hp : 1 ≤ p) :
    (p - 1) * ∑ k ∈ Finset.range (d + 1), p ^ k = p ^ (d + 1) - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ p ^ (d + 1) := Nat.one_le_pow _ _ hp
    rw [Nat.sub_mul, one_mul, add_comm, ← Nat.add_sub_assoc h1,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp), ← pow_succ']

/-- **I/O-operations count (Section 4.2, L1979)**:
$(p - 1) \sum_{k=1}^{d} \frac{p^k (p + 1)}{p} = (p + 1)(p^d - 1)$. -/
theorem breadthwise_io_ops_count (p d : ℕ) (hp : 1 ≤ p) :
    (p - 1) * ∑ k ∈ Finset.Icc 1 d, (p ^ k / p * (p + 1)) = (p + 1) * (p ^ d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le d)), mul_add, ih,
      pow_succ' p d, Nat.mul_div_right _ hp]
    have h1 : 1 ≤ p ^ d := Nat.one_le_pow _ _ hp
    rw [← mul_assoc (p - 1), mul_comm (p - 1) (p ^ d), mul_assoc (p ^ d) (p - 1) (p + 1),
      mul_comm (p ^ d) ((p - 1) * (p + 1)), mul_comm (p - 1) (p + 1),
      mul_assoc (p + 1) (p - 1) (p ^ d), ← mul_add]
    congr 1
    rw [Nat.sub_mul, one_mul, add_comm, ← Nat.add_sub_assoc h1,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp)]

/-- **Flops count (Section 4.2, L1980)**:
$(p - 1) \sum_{k=1}^{d} p^k = p(p^d - 1)$. -/
theorem breadthwise_flops_count (p d : ℕ) (hp : 1 ≤ p) :
    (p - 1) * ∑ k ∈ Finset.Icc 1 d, p ^ k = p * (p ^ d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le d)), mul_add, ih,
      pow_succ' p d, ← mul_assoc, mul_comm (p - 1) p, mul_assoc p (p - 1), ← mul_add]
    congr 1
    have h1 : 1 ≤ p ^ d := Nat.one_le_pow _ _ hp
    rw [Nat.sub_mul, one_mul, add_comm, ← Nat.add_sub_assoc h1,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp)]

/-- **Arithmetic + I/O operation count (Section 4.2, L1978–1982)**:
$(p - 1) \sum_{k=1}^{d} \bigl(\frac{p^k (p + 1)}{p} + p^k\bigr) = (2p + 1)(p^d - 1)$. -/
theorem breadthwise_ops_count (p d : ℕ) (hp : 1 ≤ p) :
    (p - 1) * ∑ k ∈ Finset.Icc 1 d, (p ^ k / p * (p + 1) + p ^ k) = (2 * p + 1) * (p ^ d - 1) := by
  rw [Finset.sum_add_distrib, mul_add, breadthwise_io_ops_count p d hp,
    breadthwise_flops_count p d hp]
  ring

/-- **Eq. (`eq:time-evolution`, L1987–1989) on $\mathbb{Z}_p$**: Time evolution of
`u ∈ cosetSubspace p d` under $e^{t P_w}$ is given finitely by scaling each breadth component
`breadthComponent p u r` by $e^{-t \lambda_r}$. -/
theorem exp_padicKernelOpLp_eq_breadthwiseTimeEvolution (p : ℕ) [Fact p.Prime] (w : ℝ → ℝ)
    (hw : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |w ((p : ℝ) ^ (-(k : ℤ)))|)
    {d : ℕ} {u : Lp ℂ 2 (padicIntHaar p)} (hu : u ∈ cosetSubspace p d) (t : ℝ) :
    NormedSpace.exp (t • padicKernelOpLp p w hw) u =
      constComponent p u + ∑ r ∈ Finset.range d,
        Complex.exp ((-(t * padicEigenvalue p w r) : ℝ) : ℂ) • breadthComponent p u r := by
  have heq := breadthLevelAvg_eq_self p hu
  conv_lhs => rw [← heq, breadthLevelAvg_def]
  rw [map_add, map_sum]
  have hconst : NormedSpace.exp (t • padicKernelOpLp p w hw) (constComponent p u) =
      constComponent p u := ContinuousLinearMap.exp_apply_of_apply_eq_zero (by
    change t • padicKernelOpLp p w hw (constComponent p u) = 0
    rw [padicKernelOpLp_constComponent, smul_zero])
  have hmode (r : ℕ) : NormedSpace.exp (t • padicKernelOpLp p w hw) (breadthComponent p u r) =
      Complex.exp ((-(t * padicEigenvalue p w r) : ℝ) : ℂ) • breadthComponent p u r := by
    rw [congrFun Complex.exp_eq_exp_ℂ]
    refine (t • padicKernelOpLp p w hw).exp_apply_of_apply_eq_smul ?_
    change t • padicKernelOpLp p w hw (breadthComponent p u r) = _
    rw [padicKernelOpLp_breadthComponent, ← smul_assoc, Complex.real_smul]
    congr 1
    push_cast
    ring
  rw [hconst]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ hmode r

/-- **Eq. (`eq:time-evolution`) on $[0, 1]$**: Spectral time evolution transported to
$L^2([0, 1], \lambda)$ via the Monna pullback. -/
theorem exp_monnaKernelOpLp_eq_breadthwiseTimeEvolution (p : ℕ) [Fact p.Prime] (w : ℝ → ℝ)
    (hw : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |w ((p : ℝ) ^ (-(k : ℤ)))|)
    {d : ℕ} {u : Lp ℂ 2 (volume : Measure unitInterval)}
    (hu : monnaPullbackLIE p u ∈ cosetSubspace p d) (t : ℝ) :
    NormedSpace.exp (t • monnaKernelOpLp p w hw) u =
      (monnaPullbackLIE p).symm (constComponent p (monnaPullbackLIE p u) +
        ∑ r ∈ Finset.range d,
          Complex.exp ((-(t * padicEigenvalue p w r) : ℝ) : ℂ) •
            breadthComponent p (monnaPullbackLIE p u) r) := by
  rw [exp_monnaKernelOpLp_eq_conj, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  exact congrArg (monnaPullbackLIE p).symm
    (exp_padicKernelOpLp_eq_breadthwiseTimeEvolution p w hw hu t)

end ComplexityAndEvolution

end TreeAlgorithmAndEvolution

section ExampleKernels

variable (p : ℕ) [Fact p.Prime]

private lemma hp1k : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma hp0k : (0 : ℝ) < p := zero_lt_one.trans (hp1k p)

/-- Gaussian kernel $k_\sigma(u) = (2 \pi \sigma^2)^{-1/2} e^{-u^2 / (2\sigma^2)}$
(Section 4.3, Fig. 1). -/
def gaussianKernel (σ u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(u ^ 2) / (2 * σ ^ 2))

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def (σ u : ℝ) :
    gaussianKernel σ u =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(u ^ 2) / (2 * σ ^ 2)) := by rfl

/-- Inverse power-law kernel $k_\alpha(u) = u^{-\alpha}$ (Section 4.3, Fig. 2). -/
def powerKernel (α u : ℝ) : ℝ := u ^ (-α)

/-- Definitional unfolding of `powerKernel`. -/
theorem powerKernel_def (α u : ℝ) : powerKernel α u = u ^ (-α) := by rfl

/-- **Admissibility of the Gaussian kernel** (L2317–2321):
$\sum_{k=0}^\infty p^{-k} |k_\sigma(p^{-k})| < \infty$ for all $\sigma : \mathbb{R}$. -/
theorem summable_gaussianKernel (σ : ℝ) :
    Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |gaussianKernel σ ((p : ℝ) ^ (-(k : ℤ)))| := by
  let C := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hgeom : Summable fun k : ℕ ↦ C * ((p : ℝ)⁻¹) ^ k :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr (hp0k p).le)
      (inv_lt_one_of_one_lt₀ (hp1k p))).mul_left C
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hexp : Real.exp (-(((p : ℝ) ^ (-(k : ℤ))) ^ 2) / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, div_nonpos_iff]
    exact Or.inr ⟨neg_nonpos.mpr (sq_nonneg _), by positivity⟩
  dsimp only [gaussianKernel]
  rw [abs_mul, abs_of_nonneg hC, abs_of_pos (Real.exp_pos _)]
  calc (p : ℝ) ^ (-(k : ℤ)) * (C * Real.exp (-(((p : ℝ) ^ (-(k : ℤ))) ^ 2) / (2 * σ ^ 2)))
      ≤ (p : ℝ) ^ (-(k : ℤ)) * (C * 1) := by gcongr
    _ = C * ((p : ℝ)⁻¹) ^ k := by rw [zpow_neg, zpow_natCast, inv_pow]; ring

private lemma powerKernel_term_eq (α : ℝ) (k : ℕ) :
    (p : ℝ) ^ (-(k : ℤ)) * |powerKernel α ((p : ℝ) ^ (-(k : ℤ)))| =
      ((p : ℝ) ^ (α - 1)) ^ k := by
  have hp_pos := hp0k p
  dsimp only [powerKernel]
  have hrpos : 0 < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos hp_pos _
  rw [abs_of_pos (Real.rpow_pos_of_pos hrpos _), ← Real.rpow_intCast (p : ℝ) (-(k : ℤ)),
    ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos, ← Real.rpow_natCast ((p : ℝ) ^ (α - 1)),
    ← Real.rpow_mul hp_pos.le]
  congr 1
  simp only [Int.cast_neg, Int.cast_natCast]
  ring

/-- **Admissibility of the power-law kernel for $\alpha < 1$** (L2322–2323):
$\sum_{k=0}^\infty p^{-k} |k_\alpha(p^{-k})| < \infty$. -/
theorem summable_powerKernel {α : ℝ} (hα : α < 1) :
    Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |powerKernel α ((p : ℝ) ^ (-(k : ℤ)))| := by
  simp_rw [powerKernel_term_eq]
  have hlt : (p : ℝ) ^ (α - 1) < 1 :=
    (Real.rpow_lt_one_iff_of_pos (hp0k p)).mpr <|
      Or.inl ⟨hp1k p, sub_neg.mpr hα⟩
  exact summable_geometric_of_lt_one (Real.rpow_nonneg (hp0k p).le _) hlt

/-- **Sharpness at $\alpha \ge 1$**: for `1 ≤ α`, the power-law kernel fails $L^1$-admissibility. -/
theorem not_summable_powerKernel_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    ¬ Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |powerKernel α ((p : ℝ) ^ (-(k : ℤ)))| := by
  simp_rw [powerKernel_term_eq]
  intro hs
  have hge : ∀ k : ℕ, (1 : ℝ) ≤ ((p : ℝ) ^ (α - 1)) ^ k :=
    fun k ↦ one_le_pow₀ (Real.one_le_rpow (hp1k p).le (sub_nonneg.mpr hα))
  exact absurd (le_of_tendsto_of_tendsto' tendsto_const_nhds hs.tendsto_atTop_zero hge)
    (by norm_num)

/-- Exact step difference of Theorem 3.1 eigenvalues:
$\lambda_{r+1} - \lambda_r = p^{-(r+1)} \bigl(f(p^{-(r+1)}) - f(p^{-r})\bigr)$. -/
theorem padicEigenvalue_succ_sub (f : ℝ → ℝ) (r : ℕ) :
    padicEigenvalue p f (r + 1) - padicEigenvalue p f r =
      (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) *
        (f ((p : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) - f ((p : ℝ) ^ (-(r : ℤ)))) := by
  have hp_ne := (hp0k p).ne'
  rw [padicEigenvalue_def, padicEigenvalue_def, Finset.sum_range_succ, mul_add,
    show -((r + 1 : ℕ) : ℤ) = -(r : ℤ) + (-1 : ℤ) by omega, zpow_add₀ hp_ne, zpow_neg_one]
  ring

/-- Eigenvalues of the Gaussian kernel grow strictly monotonically in scale `r` when `σ ≠ 0`. -/
theorem strictMono_padicEigenvalue_gaussian {σ : ℝ} (hσ : σ ≠ 0) :
    StrictMono (padicEigenvalue p (gaussianKernel σ)) := by
  refine strictMono_nat_of_lt_succ fun r ↦ sub_pos.mp ?_
  rw [padicEigenvalue_succ_sub]
  refine mul_pos (zpow_pos (hp0k p) _) (sub_pos.mpr ?_)
  dsimp only [gaussianKernel]
  have hsqrt : 0 < (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ :=
    inv_pos.mpr
      (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two Real.pi_pos) (sq_pos_of_ne_zero hσ)))
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hsqrt
  have h2σ : 0 < 2 * σ ^ 2 := mul_pos zero_lt_two (sq_pos_of_ne_zero hσ)
  refine div_lt_div_of_pos_right (neg_lt_neg ?_) h2σ
  have hpow : (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) < (p : ℝ) ^ (-(r : ℤ)) :=
    (zpow_lt_zpow_iff_right₀ (hp1k p)).mpr (by omega)
  exact sq_lt_sq' (by linarith [zpow_pos (hp0k p) (-((r + 1 : ℕ) : ℤ))]) hpow

/-- Eigenvalues of the power-law kernel grow strictly monotonically in `r` when `0 < α`. -/
theorem strictMono_padicEigenvalue_power {α : ℝ} (hα : 0 < α) :
    StrictMono (padicEigenvalue p (powerKernel α)) := by
  refine strictMono_nat_of_lt_succ fun r ↦ sub_pos.mp ?_
  rw [padicEigenvalue_succ_sub]
  refine mul_pos (zpow_pos (hp0k p) _) (sub_pos.mpr ?_)
  dsimp only [powerKernel]
  rw [← Real.rpow_intCast (p : ℝ) (-(r : ℤ)), ← Real.rpow_intCast (p : ℝ) (-((r + 1 : ℕ) : ℤ)),
    ← Real.rpow_mul (hp0k p).le, ← Real.rpow_mul (hp0k p).le]
  refine (Real.strictMono_rpow_of_base_gt_one (hp1k p)) ?_
  push_cast
  nlinarith

/-- For $\alpha = 0$, the kernel `powerKernel 0` is constant `1`, so every non-constant wavelet
eigenvalue equals `1` (L2324–2326). -/
theorem padicEigenvalue_power_zero (r : ℕ) :
    padicEigenvalue p (powerKernel 0) r = 1 := by
  induction r with
  | zero => simp [padicEigenvalue_def, powerKernel]
  | succ r ih =>
    have hdiff := padicEigenvalue_succ_sub p (powerKernel 0) r
    have hzero : powerKernel 0 ((p : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) -
        powerKernel 0 ((p : ℝ) ^ (-(r : ℤ))) = 0 := by simp [powerKernel]
    rw [hzero, mul_zero, sub_eq_zero] at hdiff
    exact hdiff.trans ih

/-- Eigenvalues of the power-law kernel decrease strictly in `r` when `α < 0` (e.g. $\alpha = -1$,
L2328–2330). -/
theorem strictAnti_padicEigenvalue_power {α : ℝ} (hα : α < 0) :
    StrictAnti (padicEigenvalue p (powerKernel α)) := by
  refine strictAnti_nat_of_succ_lt fun r ↦ sub_neg.mp ?_
  rw [padicEigenvalue_succ_sub]
  refine mul_neg_of_pos_of_neg (zpow_pos (hp0k p) _) (sub_neg.mpr ?_)
  dsimp only [powerKernel]
  rw [← Real.rpow_intCast (p : ℝ) (-(r : ℤ)), ← Real.rpow_intCast (p : ℝ) (-((r + 1 : ℕ) : ℤ)),
    ← Real.rpow_mul (hp0k p).le, ← Real.rpow_mul (hp0k p).le]
  refine (Real.strictMono_rpow_of_base_gt_one (hp1k p)) ?_
  push_cast
  nlinarith

omit [Fact p.Prime] in
/-- Small-scale perturbations (`r₁ < r₂`) decay strictly faster than large-scale ones for `t > 0`
whenever `padicEigenvalue p w` is strictly increasing (L2331–2334). -/
theorem exp_neg_eigenvalue_lt_of_strictMono {w : ℝ → ℝ} (hmono : StrictMono (padicEigenvalue p w))
    {t : ℝ} (ht : 0 < t) {r₁ r₂ : ℕ} (hr : r₁ < r₂) :
    Real.exp (-(t * padicEigenvalue p w r₂)) < Real.exp (-(t * padicEigenvalue p w r₁)) :=
  Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left (hmono hr) ht))

end ExampleKernels

end

end Papers.arxiv_2608_02103
