module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Alipasha
   Montaseri, Ali Shafiee, "On the Complexity of Discounted Robust MDPs with $L_p$ Uncertainty
   Sets", arXiv:2605.07459, https://arxiv.org/abs/2605.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07459.Defs
public import Papers.arxiv_2605_07459.RootSum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.List.GetD

/-!
# Rational $L_p$-RMC Decision Problem and Appendix C.2 Gadget Analysis

This module defines the binary-encoded rational decision problem `DiscRMCLp` and proves the three
structural value lemmas of the Appendix C.2 hardness gadget (`appendix/appendix_theorem3.tex`,
lines 155–296) of `arXiv:2605.07459`:

* `DiscRMCLpInstance`, `encDiscRMCLp`, `DiscRMCLpInstance.IsValid`, `DiscRMCLpInstance.toRMC`,
  and `DiscRMCLp`: binary-encoded rational instances and decision language for discounted RMCs with
  $L_p$ uncertainty sets (`v*(s_0) ≥ λ`).
* `buildGadgetInstance`, `emptyGadgetInstance`, `pqRootSumToDiscRMCLp`: the `1 + n + 2 n M*`-state
  RMC gadget constructed from greedy `p`-th power decompositions (`appendix_theorem3.tex`,
  lines 161–199).
* `lem_absorbing_values`: absorbing state values `±u_{i,k}^{p-1}`.
* `lem_holder_lp`: Hölder duality `v*(s_i) = γ δ ‖v^{(i)}‖_{p/(p-1)}`.
* `lem_reward_norm_q`: norm identity
  `‖v^{(i)}‖_{p/(p-1)} = b_i^{(p-1)/p}`.
-/

public section

namespace Papers.arxiv_2605_07459

open Cslib.Complexity Finset Matrix PaperLib PaperLib.MarkovDecision Turing.MultiTapeTM

/-! ### Binary-Encoded Rational $L_p$-RMC Decision Problem (`DiscRMCLp`) -/

/-- Rational encoding of a finite-state discounted RMC with $L_p$ transition uncertainty sets, a
query initial state `queryState`, and a rational target threshold `threshold`
(`appendix_theorem3.tex`, lines 157–160, 339–340). -/
@[ext]
structure DiscRMCLpInstance where
  /-- Number of states `|S|`. -/
  numStates : ℕ
  /-- Rational per-step state costs `c : Fin numStates → ℚ` of length `numStates`. -/
  costs : List ℚ
  /-- Allowed successor state indices `succ(s) ⊆ Fin numStates` for each state `s`. -/
  succs : List (List ℕ)
  /-- Rational nominal transition rows `p̂_s` of shape `numStates × numStates`. -/
  nominal : List (List ℚ)
  /-- Rational $L_p$ uncertainty radii `δ_s ≥ 0` of length `numStates`. -/
  radii : List ℚ
  /-- Query state index `s_0 < numStates`. -/
  queryState : ℕ
  /-- Rational decision threshold `λ` for `v*(s_0) ≥ λ`. -/
  threshold : ℚ
  deriving DecidableEq, Repr

/-- Framed binary encoding of `DiscRMCLpInstance`. -/
enc_structure encDiscRMCLp : DiscRMCLpInstance where
  numStates : encNat,
  costs : (encList encRat),
  succs : (encList (encList encNat)),
  nominal : (encList (encList encRat)),
  radii : (encList encRat),
  queryState : encNat,
  threshold : encRat

attribute [local fun_prop]
  encDiscRMCLp_numStates_polyTime
  encDiscRMCLp_costs_polyTime
  encDiscRMCLp_succs_polyTime
  encDiscRMCLp_nominal_polyTime
  encDiscRMCLp_radii_polyTime
  encDiscRMCLp_queryState_polyTime
  encDiscRMCLp_threshold_polyTime
  encDiscRMCLp_mk_polyTime

/-- Structural well-formedness of a rational `DiscRMCLpInstance`: consistent table dimensions,
valid query state, valid successor indices, nominal rows supported on `succs[s]` summing to `1`,
and nonnegative radii. -/
structure DiscRMCLpInstance.IsValid (x : DiscRMCLpInstance) : Prop where
  /-- Nonempty state space. -/
  numStates_pos : 0 < x.numStates
  /-- `costs` has length `numStates`. -/
  costs_len : x.costs.length = x.numStates
  /-- `succs` has length `numStates`. -/
  succs_len : x.succs.length = x.numStates
  /-- `nominal` has length `numStates`. -/
  nominal_len : x.nominal.length = x.numStates
  /-- `radii` has length `numStates`. -/
  radii_len : x.radii.length = x.numStates
  /-- `queryState` is a valid state index. -/
  query_lt : x.queryState < x.numStates
  /-- Every listed successor lies in `0, …, numStates - 1`. -/
  succ_lt : ∀ s < x.numStates, ∀ t ∈ x.succs.getD s [], t < x.numStates
  /-- Every row of `nominal` has length `numStates`. -/
  nominal_row_len : ∀ s < x.numStates, (x.nominal.getD s []).length = x.numStates
  /-- Nominal transition probabilities are nonnegative. -/
  nominal_nonneg : ∀ s < x.numStates, ∀ t < x.numStates,
    0 ≤ (x.nominal.getD s []).getD t 0
  /-- Nominal transition probabilities vanish outside `succs[s]`. -/
  nominal_supp : ∀ s < x.numStates, ∀ t < x.numStates,
    t ∉ x.succs.getD s [] → (x.nominal.getD s []).getD t 0 = 0
  /-- Each nominal transition row sums to `1`. -/
  nominal_sum : ∀ s < x.numStates,
    ((List.range x.numStates).map fun t ↦ (x.nominal.getD s []).getD t 0).sum = 1
  /-- Uncertainty radii are nonnegative. -/
  radii_nonneg : ∀ s < x.numStates, 0 ≤ x.radii.getD s 0

theorem sum_fin_eq_list_range_map_rat (N : ℕ) (f : ℕ → ℚ) :
    (∑ t : Fin N, (f t.1 : ℝ)) = (((List.range N).map f).sum : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ (f t : ℝ)) N]
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Rat.cast_add, ih]

namespace DiscRMCLpInstance

/-- Real state cost vector of an instance on `Fin x.numStates`. -/
@[expose]
def realCost (x : DiscRMCLpInstance) (s : Fin x.numStates) : ℝ :=
  (x.costs.getD s.1 0 : ℝ)

/-- Successor `Finset` of state `s` on `Fin x.numStates`. -/
@[expose]
def succFinset (x : DiscRMCLpInstance) (s : Fin x.numStates) : Finset (Fin x.numStates) :=
  univ.filter fun t : Fin x.numStates ↦ t.1 ∈ x.succs.getD s.1 []

/-- Real nominal transition row of state `s` on `Fin x.numStates`. -/
@[expose]
def realNominal (x : DiscRMCLpInstance) (s t : Fin x.numStates) : ℝ :=
  ((x.nominal.getD s.1 []).getD t.1 0 : ℝ)

/-- Real uncertainty radius of state `s` on `Fin x.numStates`. -/
@[expose]
def realRadius (x : DiscRMCLpInstance) (s : Fin x.numStates) : ℝ :=
  (x.radii.getD s.1 0 : ℝ)

/-- Membership in `x.succFinset s` holds iff `t.1 ∈ x.succs.getD s.1 []`. -/
theorem mem_succFinset_iff (x : DiscRMCLpInstance) (s t : Fin x.numStates) :
    t ∈ x.succFinset s ↔ t.1 ∈ x.succs.getD s.1 [] := by
  simp [succFinset]

/-- Sum over `x.succFinset s` expressed as an indicator sum over `Fin x.numStates`. -/
theorem sum_succFinset_eq_sum_ite (x : DiscRMCLpInstance) (s : Fin x.numStates)
    (g : Fin x.numStates → ℝ) :
    ∑ t ∈ x.succFinset s, g t =
      ∑ t : Fin x.numStates, if t.1 ∈ x.succs.getD s.1 [] then g t else 0 := by
  simp [succFinset, sum_filter]

/-- `x.realRadius s = 0` iff the rational entry `x.radii.getD s.1 0` is `0`. -/
theorem realRadius_eq_zero_iff (x : DiscRMCLpInstance) (s : Fin x.numStates) :
    x.realRadius s = 0 ↔ x.radii.getD s.1 0 = 0 :=
  Rat.cast_eq_zero

/-- Rational-cast representation of `x.realRadius s`. -/
theorem realRadius_eq_ratCast (x : DiscRMCLpInstance) (s : Fin x.numStates) :
    x.realRadius s = (x.radii.getD s.1 0 : ℝ) :=
  rfl

/-- Rational-cast representation of `x.realNominal s t`. -/
theorem realNominal_eq_ratCast (x : DiscRMCLpInstance) (s t : Fin x.numStates) :
    x.realNominal s t = ((x.nominal.getD s.1 []).getD t.1 0 : ℝ) :=
  rfl

theorem realNominal_mem_simplexOnSucc (x : DiscRMCLpInstance) (hx : x.IsValid)
    (s : Fin x.numStates) :
    x.realNominal s ∈ simplexOnSucc (x.succFinset s) := by
  refine ⟨⟨fun t ↦ ?_, ?_⟩, fun t ht ↦ ?_⟩
  · exact Rat.cast_nonneg.mpr (hx.nominal_nonneg s.1 s.2 t.1 t.2)
  · unfold realNominal
    rw [sum_fin_eq_list_range_map_rat x.numStates (fun n ↦ (x.nominal.getD s.1 []).getD n 0),
      hx.nominal_sum s.1 s.2, Rat.cast_one]
  · simp only [succFinset, mem_filter, mem_univ, true_and] at ht
    unfold realNominal
    rw [hx.nominal_supp s.1 s.2 t.1 t.2 ht, Rat.cast_zero]

theorem realRadius_nonneg (x : DiscRMCLpInstance) (hx : x.IsValid) (s : Fin x.numStates) :
    0 ≤ x.realRadius s :=
  Rat.cast_nonneg.mpr (hx.radii_nonneg s.1 s.2)

/-- Mathematical `RMC (Fin x.numStates)` with $L_p$ transition uncertainty balls represented by a
valid `DiscRMCLpInstance`. -/
@[expose]
noncomputable def toRMC (x : DiscRMCLpInstance) (p : ℕ) (hx : x.IsValid) :
    RMC (Fin x.numStates) :=
  mkLpRMC (max 1 p) (le_max_left 1 p) x.realCost x.succFinset x.realNominal x.realRadius
    (x.realNominal_mem_simplexOnSucc hx) (x.realRadius_nonneg hx)

theorem toRMC_uncertainty_eq {x : DiscRMCLpInstance} {p : ℕ} (hp : 1 ≤ p) (hx : x.IsValid)
    (s : Fin x.numStates) :
    (x.toRMC p hx).uncertainty s =
      lpBallSet p (x.succFinset s) (x.realNominal s) (x.realRadius s) := by
  change lpBallSet (max 1 p) (x.succFinset s) (x.realNominal s) (x.realRadius s) = _
  rw [Nat.max_eq_right hp]

end DiscRMCLpInstance

/-- Decision language for Problem `DiscRMC` with $L_p$ uncertainty sets (`appendix_theorem3.tex`,
lines 159–160, 339–340): `x ∈ DiscRMCLp p γ` iff `x` is valid, `γ ∈ [0, 1)`, and
`v*(x.queryState) ≥ x.threshold`. -/
@[expose]
noncomputable def DiscRMCLp (p : ℕ) (γ : ℚ) : Set DiscRMCLpInstance :=
  {x | ∃ hx : x.IsValid, ∃ (hγ₀ : 0 ≤ (γ : ℝ)) (hγ₁ : (γ : ℝ) < 1),
    (x.threshold : ℝ) ≤ (x.toRMC p hx).optimalValue hγ₀ hγ₁ ⟨x.queryState, hx.query_lt⟩}

/-- Membership characterization for `DiscRMCLp p γ`. -/
theorem mem_DiscRMCLp_iff {p : ℕ} {γ : ℚ} {x : DiscRMCLpInstance} :
    x ∈ DiscRMCLp p γ ↔
      ∃ hx : x.IsValid, ∃ (hγ₀ : 0 ≤ (γ : ℝ)) (hγ₁ : (γ : ℝ) < 1),
        (x.threshold : ℝ) ≤
          (x.toRMC p hx).optimalValue hγ₀ hγ₁ ⟨x.queryState, hx.query_lt⟩ :=
  Iff.rfl

/-! ### Hölder Inequality Helper and Symmetric $L_p$ Maximization (`lem:holder_lp`) -/

private lemma real_sum_mul_le_lp_lq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    ∑ i ∈ s, f i * g i ≤
      (∑ i ∈ s, |f i| ^ p) ^ (1 / p) * (∑ i ∈ s, |g i| ^ q) ^ (1 / q) := by
  let fn : ι → NNReal := fun i ↦ ⟨|f i|, abs_nonneg _⟩
  let gn : ι → NNReal := fun i ↦ ⟨|g i|, abs_nonneg _⟩
  have hnn := NNReal.inner_le_Lp_mul_Lq s fn gn hpq
  have hreal : (↑(∑ i ∈ s, fn i * gn i) : ℝ) ≤
      ↑((∑ i ∈ s, fn i ^ p) ^ (1 / p) * (∑ i ∈ s, gn i ^ q) ^ (1 / q)) := by
    exact_mod_cast hnn
  simp only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_sum, fn, gn] at hreal
  calc
    ∑ i ∈ s, f i * g i ≤ ∑ i ∈ s, |f i * g i| := sum_le_sum fun i _ ↦ le_abs_self _
    _ = ∑ i ∈ s, |f i| * |g i| := by simp_rw [abs_mul]
    _ ≤ (∑ i ∈ s, |f i| ^ p) ^ (1 / p) * (∑ i ∈ s, |g i| ^ q) ^ (1 / q) := hreal

/-- Core symmetric $L_p$-ball expectation calculation underlying `lem:holder_lp`
(`appendix_theorem3.tex`, lines 230–272). -/
private theorem worstCaseExpect_symmetric_lpBall {S : Type*} [Fintype S] [DecidableEq S]
    {p : ℕ} (hp : 1 < p) {M : ℕ} (hM : 0 < M)
    (posSt negSt : Fin M ↪ S) (hdisj : ∀ k₁ k₂, posSt k₁ ≠ negSt k₂)
    (succ : Finset S)
    (hsucc : succ = (univ.map posSt) ∪ (univ.map negSt))
    (pHat : S → ℝ)
    (hpHat : ∀ s, pHat s = if s ∈ succ then (1 : ℝ) / (2 * (M : ℝ)) else 0)
    (v : S → ℝ) (w : Fin M → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hv_pos : ∀ k, v (posSt k) = w k) (hv_neg : ∀ k, v (negSt k) = -w k) :
    worstCaseExpect (lpBallSet p succ pHat ((1 : ℝ) / (2 * (M : ℝ)))) v =
      ((1 : ℝ) / (2 * (M : ℝ))) *
        (∑ s ∈ succ, |v s| ^ ((p : ℝ) / ((p : ℝ) - 1))) ^ (((p : ℝ) - 1) / (p : ℝ)) := by
  set δ : ℝ := (1 : ℝ) / (2 * (M : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hp1 : 1 ≤ p := hp.le
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set q : ℝ := (p : ℝ) / ((p : ℝ) - 1)
  have hq_pos : 0 < q := div_pos hp_pos hpm1_pos
  have hpq : (p : ℝ).HolderConjugate q := Real.HolderConjugate.conjExponent hp_gt1
  have hinv_q : 1 / q = ((p : ℝ) - 1) / (p : ℝ) := by dsimp only [q]; rw [one_div_div]
  have hdisj_fin : Disjoint (univ.map posSt) (univ.map negSt) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨k₁, -, rfl⟩ := mem_map.mp hx1
    obtain ⟨k₂, -, heq⟩ := mem_map.mp hx2
    exact hdisj k₁ k₂ heq.symm
  have hsum_succ : ∀ f : S → ℝ,
      ∑ s ∈ succ, f s = (∑ k : Fin M, f (posSt k)) + ∑ k : Fin M, f (negSt k) := by
    intro f
    rw [hsucc, sum_union hdisj_fin, sum_map, sum_map]
  have hpos_in_succ : ∀ k : Fin M, posSt k ∈ succ := fun k ↦ by
    rw [hsucc]; exact mem_union_left _ (mem_map_of_mem _ (mem_univ k))
  have hneg_in_succ : ∀ k : Fin M, negSt k ∈ succ := fun k ↦ by
    rw [hsucc]; exact mem_union_right _ (mem_map_of_mem _ (mem_univ k))
  have hpHat_mem : pHat ∈ simplexOnSucc succ := by
    refine ⟨⟨fun s ↦ ?_, ?_⟩, fun s hs ↦ by rw [hpHat s, ite_eq_right hs]⟩
    · rw [hpHat s]; split_ifs <;> positivity
    · rw [← sum_subset (subset_univ succ) (fun s _ hs ↦ by rw [hpHat s, ite_eq_right hs]),
        hsum_succ]
      have hpos_val : ∀ k : Fin M, pHat (posSt k) = δ := fun k ↦ by
        rw [hpHat, ite_eq_left (hpos_in_succ k)]
      have hneg_val : ∀ k : Fin M, pHat (negSt k) = δ := fun k ↦ by
        rw [hpHat, ite_eq_left (hneg_in_succ k)]
      simp_rw [hpos_val, hneg_val, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [δ]
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      field_simp [hM_ne]
      ring
  have hpHat_dot : pHat ⬝ᵥ v = 0 := by
    change ∑ s : S, pHat s * v s = 0
    rw [← sum_subset (subset_univ succ) (fun s _ hs ↦ by rw [hpHat s, ite_eq_right hs, zero_mul]),
      hsum_succ, ← sum_add_distrib]
    refine sum_eq_zero fun k _ ↦ ?_
    have hp1_k : pHat (posSt k) = δ := by rw [hpHat, ite_eq_left (hpos_in_succ k)]
    have hp2_k : pHat (negSt k) = δ := by rw [hpHat, ite_eq_left (hneg_in_succ k)]
    rw [hp1_k, hp2_k, hv_pos k, hv_neg k]
    ring
  set S_pow : ℝ := ∑ s ∈ succ, |v s| ^ q
  have hS_pow_eq : S_pow = 2 * ∑ k : Fin M, (w k) ^ q := by
    dsimp only [S_pow]
    rw [hsum_succ]
    have h1 : ∀ k : Fin M, |v (posSt k)| ^ q = (w k) ^ q := fun k ↦ by
      rw [hv_pos k, abs_of_nonneg (hw k)]
    have h2 : ∀ k : Fin M, |v (negSt k)| ^ q = (w k) ^ q := fun k ↦ by
      rw [hv_neg k, abs_neg, abs_of_nonneg (hw k)]
    simp_rw [h1, h2]
    ring
  have hS_nonneg : 0 ≤ S_pow := sum_nonneg fun s _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  have hcomp := isCompact_lpBallSet hp1 succ pHat hδ_pos.le
  have hne : (lpBallSet p succ pHat δ).Nonempty :=
    ⟨pHat, pHat_mem_lpBallSet hp1 hpHat_mem hδ_pos.le⟩
  obtain ⟨p_max, hp_max_mem, hp_max_eq, hp_max_ge⟩ := exists_mem_worstCaseExpect hcomp hne v
  rw [← hp_max_eq]
  refine le_antisymm ?_ ?_
  · have hdot_diff : p_max ⬝ᵥ v = ∑ s ∈ succ, (p_max s - pHat s) * v s := by
      have hsub : p_max ⬝ᵥ v - pHat ⬝ᵥ v = ∑ s : S, (p_max s - pHat s) * v s := by
        simp only [dotProduct, ← sum_sub_distrib, sub_mul]
      rw [hpHat_dot, sub_zero] at hsub
      rw [hsub]
      refine (sum_subset (subset_univ succ) fun s _ hs ↦ ?_).symm
      rw [hp_max_mem.1.2 s hs, hpHat_mem.2 s hs, sub_self, zero_mul]
    rw [hdot_diff]
    have hholder := real_sum_mul_le_lp_lq succ (fun s ↦ p_max s - pHat s) v hpq
    have hpow_nat : (∑ s ∈ succ, |p_max s - pHat s| ^ (p : ℝ)) =
        ∑ s ∈ succ, |p_max s - pHat s| ^ p :=
      sum_congr rfl fun s _ ↦ Real.rpow_natCast _ p
    rw [hpow_nat, hinv_q] at hholder
    exact hholder.trans (mul_le_mul_of_nonneg_right hp_max_mem.2 (Real.rpow_nonneg hS_nonneg _))
  · rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · rw [← hS0, Real.zero_rpow (by positivity), mul_zero, ← hpHat_dot]
      exact hp_max_ge pHat (pHat_mem_lpBallSet hp1 hpHat_mem hδ_pos.le)
    · set denom : ℝ := S_pow ^ (1 / (p : ℝ))
      let dStar : S → ℝ := fun s ↦
        if hs : s ∈ univ.map posSt then
          let k := (mem_map.mp hs).choose;
          δ * (w k) ^ (1 / ((p : ℝ) - 1)) / denom
        else if hs' : s ∈ univ.map negSt then
          let k := (mem_map.mp hs').choose;
          -(δ * (w k) ^ (1 / ((p : ℝ) - 1)) / denom)
        else 0
      have hd_pos : ∀ k : Fin M,
          dStar (posSt k) = δ * (w k) ^ (1 / ((p : ℝ) - 1)) / denom := by
        intro k
        have hm : posSt k ∈ univ.map posSt := mem_map_of_mem posSt (mem_univ k)
        dsimp only [dStar]
        rw [dite_eq_left hm]
        have hk_eq : (mem_map.mp hm).choose = k :=
          posSt.injective (mem_map.mp hm).choose_spec.2
        rw [hk_eq]
      have hd_neg : ∀ k : Fin M,
          dStar (negSt k) = -(δ * (w k) ^ (1 / ((p : ℝ) - 1)) / denom) := by
        intro k
        have hm1 : negSt k ∉ univ.map posSt := by
          intro hc
          obtain ⟨k', -, heq⟩ := mem_map.mp hc
          exact hdisj k' k heq
        have hm2 : negSt k ∈ univ.map negSt := mem_map_of_mem negSt (mem_univ k)
        dsimp only [dStar]
        rw [dite_eq_right hm1, dite_eq_left hm2]
        have hk_eq : (mem_map.mp hm2).choose = k :=
          negSt.injective (mem_map.mp hm2).choose_spec.2
        rw [hk_eq]
      have hd_outside : ∀ s, s ∉ succ → dStar s = 0 := by
        intro s hs
        rw [hsucc, mem_union, not_or] at hs
        dsimp only [dStar]
        rw [dite_eq_right hs.1, dite_eq_right hs.2]
      have hd_lp_sum : ∑ s ∈ succ, |dStar s| ^ p = δ ^ p := by
        rw [hsum_succ]
        have hterm : ∀ k : Fin M,
            (δ * (w k) ^ (1 / ((p : ℝ) - 1)) / denom) ^ p =
              (δ ^ p / S_pow) * (w k) ^ q := by
          intro k
          rw [div_pow, mul_pow, ← Real.rpow_natCast ((w k) ^ _), ← Real.rpow_mul (hw k)]
          have hexp : 1 / ((p : ℝ) - 1) * (p : ℝ) = q := by dsimp only [q]; ring
          have hden_p : denom ^ p = S_pow := by
            dsimp only [denom]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le,
              one_div_mul_cancel hp_pos.ne', Real.rpow_one]
          rw [hexp, hden_p]
          ring
        have h1 : ∀ k : Fin M, |dStar (posSt k)| ^ p = (δ ^ p / S_pow) * (w k) ^ q := fun k ↦ by
          rw [hd_pos k, abs_of_nonneg (by have := hw k; positivity), hterm k]
        have h2 : ∀ k : Fin M, |dStar (negSt k)| ^ p = (δ ^ p / S_pow) * (w k) ^ q := fun k ↦ by
          rw [hd_neg k, abs_neg, abs_of_nonneg (by have := hw k; positivity), hterm k]
        simp_rw [h1, h2, ← mul_sum]
        calc
          δ ^ p / S_pow * ∑ x, w x ^ q + δ ^ p / S_pow * ∑ x, w x ^ q
            = (δ ^ p / S_pow) * (2 * ∑ x, w x ^ q) := by ring
          _ = (δ ^ p / S_pow) * S_pow := by rw [← hS_pow_eq]
          _ = δ ^ p := div_mul_cancel₀ _ hS_pos.ne'
      let μStar : S → ℝ := fun s ↦ pHat s + dStar s
      have hμ_mem : μStar ∈ lpBallSet p succ pHat δ := by
        rw [mem_lpBallSet_iff_sum_pow_le hp1 hδ_pos.le]
        refine ⟨⟨⟨fun s ↦ ?_, ?_⟩, fun s hs ↦ ?_⟩, ?_⟩
        · by_cases hs : s ∈ succ
          · have hp_s : pHat s = δ := by rw [hpHat s, ite_eq_left hs]
            have hsingle : |dStar s| ^ p ≤ δ ^ p := by
              rw [← hd_lp_sum]
              exact single_le_sum (f := fun x ↦ |dStar x| ^ p)
                (fun x _ ↦ pow_nonneg (abs_nonneg (dStar x)) p) hs
            have habs_le : |dStar s| ≤ δ := by
              by_contra hgt
              push Not at hgt
              exact not_lt_of_ge hsingle (pow_lt_pow_left₀ hgt hδ_pos.le (by omega))
            dsimp only [μStar]
            rw [hp_s]
            linarith [(abs_le.mp habs_le).1]
          · dsimp only [μStar]
            rw [hpHat_mem.2 s hs, hd_outside s hs, add_zero]
        · dsimp only [μStar]
          rw [sum_add_distrib, hpHat_mem.1.2]
          have hd_zero : ∑ s : S, dStar s = 0 := by
            rw [← sum_subset (subset_univ succ) (fun s _ hs ↦ hd_outside s hs), hsum_succ,
              ← sum_add_distrib]
            exact sum_eq_zero fun k _ ↦ by rw [hd_pos k, hd_neg k]; ring
          rw [hd_zero, add_zero]
        · dsimp only [μStar]
          rw [hpHat_mem.2 s hs, hd_outside s hs, add_zero]
        · have hsub : ∑ s ∈ succ, |μStar s - pHat s| ^ p = ∑ s ∈ succ, |dStar s| ^ p :=
            sum_congr rfl fun s _ ↦ by dsimp only [μStar]; rw [add_sub_cancel_left]
          rw [hsub, hd_lp_sum]
      have hμ_dot : μStar ⬝ᵥ v = δ * S_pow ^ (((p : ℝ) - 1) / (p : ℝ)) := by
        have hsplit : μStar ⬝ᵥ v = pHat ⬝ᵥ v + ∑ s ∈ succ, dStar s * v s := by
          change ∑ s : S, (pHat s + dStar s) * v s = _
          simp_rw [add_mul]
          rw [sum_add_distrib]
          congr 1
          exact (sum_subset (subset_univ succ) fun s _ hs ↦ by rw [hd_outside s hs, zero_mul]).symm
        rw [hsplit, hpHat_dot, zero_add, hsum_succ, ← sum_add_distrib]
        have hpair : ∀ k : Fin M,
            dStar (posSt k) * v (posSt k) + dStar (negSt k) * v (negSt k) =
              (δ / denom) * (2 * (w k) ^ q) := by
          intro k
          rw [hd_pos k, hd_neg k, hv_pos k, hv_neg k]
          have hw_pow : (w k) ^ (1 / ((p : ℝ) - 1)) * w k = (w k) ^ q := by
            rcases eq_or_lt_of_le (hw k) with hw0 | hw_pos
            · rw [← hw0, mul_zero, Real.zero_rpow hq_pos.ne']
            · conv_lhs => rhs; rw [← Real.rpow_one (w k)]
              rw [← Real.rpow_add hw_pos]
              congr 1
              dsimp only [q]
              field_simp [hpm1_pos.ne']
              ring
          calc
            δ * w k ^ (1 / ((p : ℝ) - 1)) / denom * w k +
                -(δ * w k ^ (1 / ((p : ℝ) - 1)) / denom) * -w k
              = (δ / denom) * (2 * (w k ^ (1 / ((p : ℝ) - 1)) * w k)) := by ring
            _ = (δ / denom) * (2 * w k ^ q) := by rw [hw_pow]
        simp_rw [hpair, ← mul_sum, ← hS_pow_eq]
        calc
          (δ / denom) * S_pow = δ * (S_pow / S_pow ^ (1 / (p : ℝ))) := by
            dsimp only [denom]; ring
          _ = δ * (S_pow ^ (1 : ℝ) / S_pow ^ (1 / (p : ℝ))) := by rw [Real.rpow_one]
          _ = δ * S_pow ^ (1 - 1 / (p : ℝ)) := by rw [← Real.rpow_sub hS_pos]
          _ = δ * S_pow ^ (((p : ℝ) - 1) / (p : ℝ)) := by
            congr 2; field_simp [hp_pos.ne']
      rw [← hμ_dot]
      exact hp_max_ge μStar hμ_mem

/-! ### Appendix C.2 Gadget Construction (`buildGadgetInstance`) -/

/-- Padded greedy `p`-th power entry `u_{i, k}` (`appendix_theorem3.tex`, lines 169–170). -/
@[expose]
def paddedGreedyEntry (p a k : ℕ) : ℕ :=
  (greedyPowers p (2 ^ (p - 1) * a)).getD k 0

/-- Maximum greedy-decomposition length `M* = max_i M_i ≥ 1` (`appendix_theorem3.tex`, line 170). -/
@[expose]
def gadgetMStar (p : ℕ) (pos : List ℕ) : ℕ :=
  (pos.map fun a ↦ (greedyPowers p (2 ^ (p - 1) * a)).length).foldl max 1

theorem one_le_gadgetMStar (p : ℕ) (pos : List ℕ) : 1 ≤ gadgetMStar p pos := by
  unfold gadgetMStar
  have hle : ∀ (l : List ℕ) (acc : ℕ), 1 ≤ acc → 1 ≤ l.foldl max acc := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons h t ih => intro acc hacc; exact ih (max acc h) (le_max_of_le_left hacc)
  exact hle _ 1 le_rfl

theorem length_greedyPowers_le_gadgetMStar (p : ℕ) {pos : List ℕ} {a : ℕ} (ha : a ∈ pos) :
    (greedyPowers p (2 ^ (p - 1) * a)).length ≤ gadgetMStar p pos := by
  unfold gadgetMStar
  have hmem : (greedyPowers p (2 ^ (p - 1) * a)).length ∈
      pos.map fun b ↦ (greedyPowers p (2 ^ (p - 1) * b)).length :=
    List.mem_map_of_mem ha
  have hfold : ∀ (l : List ℕ) (acc x : ℕ), x ∈ l → x ≤ l.foldl max acc := by
    intro l
    induction l with
    | nil => intro _ _ hx; cases hx
    | cons h t ih =>
      intro acc x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · have hmono : ∀ (t' : List ℕ) (b : ℕ), b ≤ t'.foldl max b := by
          intro t'
          induction t' with
          | nil => intro b; exact le_rfl
          | cons c rest ihr => intro b; exact (le_max_left b c).trans (ihr _)
        exact (le_max_right acc x).trans (hmono t (max acc x))
      · exact ih (max acc h) x hxt
  exact hfold _ 1 _ hmem

theorem sum_paddedGreedyEntry_pow {p : ℕ} (hp : 1 ≤ p) {pos : List ℕ} {a : ℕ} (ha : a ∈ pos) :
    ∑ k ∈ range (gadgetMStar p pos), (paddedGreedyEntry p a k) ^ p = 2 ^ (p - 1) * a := by
  set gp := greedyPowers p (2 ^ (p - 1) * a)
  have hlen : gp.length ≤ gadgetMStar p pos := length_greedyPowers_le_gadgetMStar p ha
  have hsplit : ∑ k ∈ range (gadgetMStar p pos), (paddedGreedyEntry p a k) ^ p =
      ∑ k ∈ range gp.length, (paddedGreedyEntry p a k) ^ p := by
    refine (sum_subset (Finset.range_mono hlen) fun k _ hk ↦ ?_).symm
    have hk_ge : gp.length ≤ k := not_lt.mp (by simpa using hk)
    unfold paddedGreedyEntry
    rw [List.getD_eq_default gp 0 hk_ge, zero_pow (by omega)]
  rw [hsplit]
  have hsum_list : ∀ l : List ℕ,
      ∑ k ∈ range l.length, (l.getD k 0) ^ p = (l.map (· ^ p)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons h t ih =>
      rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      linarith [ih]
  change ∑ k ∈ range gp.length, (gp.getD k 0) ^ p = 2 ^ (p - 1) * a
  rw [hsum_list gp]
  exact ((lem_greedy_powers hp).2.1 (2 ^ (p - 1) * a)).2

/-- Trivial 1-state absorbing `DiscRMCLpInstance` used when `x.numbers` has no positive entries. -/
@[expose]
def emptyGadgetInstance (τ : ℕ) : DiscRMCLpInstance where
  numStates := 1
  costs := [0]
  succs := [[0]]
  nominal := [[1]]
  radii := [0]
  queryState := 0
  threshold := (τ : ℚ)

/-- Nonempty Appendix C.2 gadget `DiscRMCLpInstance` for `pos = [a_0, …, a_{n-1}]` (`n ≥ 1`),
exponent `p`, discount `γ`, and integer threshold `τ` (`appendix_theorem3.tex`, lines 173–199). -/
@[expose]
def buildGadgetInstance (p : ℕ) (γ : ℚ) (pos : List ℕ) (τ : ℕ) : DiscRMCLpInstance :=
  let n := pos.length
  let M := gadgetMStar p pos
  let N := 1 + n + 2 * n * M
  let costs : List ℚ :=
    [0] ++ List.replicate n 0 ++
      ((List.range n).flatMap fun i ↦
        (List.range M).flatMap fun k ↦
          let c : ℚ := (1 - γ) * ((paddedGreedyEntry p (pos.getD i 0) k : ℚ) ^ (p - 1))
          [c, -c])
  let succs : List (List ℕ) :=
    [(List.range n).map (1 + ·)] ++
      ((List.range n).map fun i ↦
        (List.range (2 * M)).map fun j ↦ 1 + n + 2 * i * M + j) ++
      ((List.range (2 * n * M)).map fun r ↦ [1 + n + r])
  let row0 : List ℚ :=
    (List.range N).map fun t ↦
      if decide (1 ≤ t ∧ t < 1 + n) then (1 : ℚ) / (n : ℚ) else 0
  let rowsTrans : List (List ℚ) :=
    (List.range n).map fun i ↦
      (List.range N).map fun t ↦
        if decide (1 + n + 2 * i * M ≤ t ∧ t < 1 + n + 2 * (i + 1) * M) then
          (1 : ℚ) / (2 * (M : ℚ))
        else 0
  let rowsAbs : List (List ℚ) :=
    (List.range (2 * n * M)).map fun r ↦
      (List.range N).map fun t ↦
        if decide (t = 1 + n + r) then 1 else 0
  let radii : List ℚ :=
    [0] ++ List.replicate n ((1 : ℚ) / (2 * (M : ℚ))) ++ List.replicate (2 * n * M) 0
  let thresh : ℚ :=
    (γ ^ 2 * ((1 : ℚ) / (2 * (M : ℚ))) * (((2 ^ (p - 1) * τ : ℕ) : ℚ))) / (n : ℚ)
  { numStates := N
    costs := costs
    succs := succs
    nominal := [row0] ++ rowsTrans ++ rowsAbs
    radii := radii
    queryState := 0
    threshold := thresh }

/-- Full polynomial-time many-one reduction from `PQRootSum p (p - 1)` to `DiscRMCLp p γ`
(`appendix_theorem3.tex`, lines 161–199). -/
@[expose]
def pqRootSumToDiscRMCLp (p : ℕ) (γ : ℚ) (x : RootSumInstance) : DiscRMCLpInstance :=
  let pos := x.numbers.filter fun a ↦ decide (0 < a)
  if pos.isEmpty then
    emptyGadgetInstance x.threshold
  else
    buildGadgetInstance p γ pos x.threshold

/-! ### Clean Indexing Lemmas & Validity of `buildGadgetInstance` -/

lemma gadget_abs_pair_lt {n M i k b : ℕ} (hi : i < n) (hk : k < M) (hb : b < 2) :
    2 * (i * M + k) + b < 2 * n * M := by
  have hm : (i + 1) * M ≤ n * M := Nat.mul_le_mul_right M hi
  rw [Nat.add_mul, Nat.one_mul] at hm
  have h1 : i * M + k + 1 ≤ n * M := by omega
  have h2 : 2 * (i * M + k + 1) ≤ 2 * (n * M) := Nat.mul_le_mul_left 2 h1
  have h3 : 2 * (n * M) = 2 * n * M := (Nat.mul_assoc 2 n M).symm
  omega

private lemma getD_threeBlock_zero {α : Type*} (d x0 : α) (mid tail : List α) :
    ([x0] ++ mid ++ tail).getD 0 d = x0 := by
  simp

private lemma getD_threeBlock_mid {α : Type*} (d x0 : α) (mid tail : List α) {i : ℕ}
    (hi : i < mid.length) :
    ([x0] ++ mid ++ tail).getD (1 + i) d = mid[i] := by
  have h1 : 1 + i < ([x0] ++ mid).length := by
    simp only [List.length_append, List.length_singleton]; omega
  have h2 : 1 + i < ([x0] ++ mid ++ tail).length := by
    simp only [List.length_append, List.length_singleton]; omega
  have hcomm : 1 + i = i + 1 := Nat.add_comm 1 i
  rw [List.getD_eq_getElem _ d h2, List.getElem_append_left h1]
  simp [hcomm]

private lemma getD_threeBlock_tail {α : Type*} (d x0 : α) (mid tail : List α) {r : ℕ}
    (hr : r < tail.length) :
    ([x0] ++ mid ++ tail).getD (1 + mid.length + r) d = tail[r] := by
  have hge : ([x0] ++ mid).length ≤ 1 + mid.length + r := by
    simp only [List.length_append, List.length_singleton]; omega
  have h2 : 1 + mid.length + r < ([x0] ++ mid ++ tail).length := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [List.getD_eq_getElem _ d h2, List.getElem_append_right hge]
  congr 1
  simp only [List.length_append, List.length_singleton]
  omega

private lemma getD_threeBlock_tail' {α : Type*} (d x0 : α) (mid tail : List α) {n r : ℕ}
    (hn : mid.length = n) (hr : r < tail.length) :
    ([x0] ++ mid ++ tail).getD (1 + n + r) d = tail[r] := by
  subst hn
  exact getD_threeBlock_tail d x0 mid tail hr

private lemma length_flatMap_range_const {α : Type*} (m L : ℕ) (f : ℕ → List α)
    (hlen : ∀ i < m, (f i).length = L) :
    ((List.range m).flatMap f).length = m * L := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
      ih (fun i hi ↦ hlen i (Nat.lt_succ_of_lt hi)),
      List.flatMap_singleton, hlen m (Nat.lt_succ_self m), Nat.succ_mul]

private lemma getD_flatMap_range_const {α : Type*} (m L : ℕ) (d : α) (f : ℕ → List α)
    (hlen : ∀ i < m, (f i).length = L) {i j : ℕ} (hi : i < m) (hj : j < L) :
    ((List.range m).flatMap f).getD (i * L + j) d = (f i).getD j d := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hl1 : ((List.range m).flatMap f).length = m * L :=
      length_flatMap_range_const m L f fun r hr ↦ hlen r (Nat.lt_succ_of_lt hr)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · have hidx_lt : i * L + j < ((List.range m).flatMap f).length := by
        rw [hl1]
        have hm1 : (i + 1) * L ≤ m * L := Nat.mul_le_mul_right L hlt
        rw [Nat.add_mul, Nat.one_mul] at hm1
        omega
      rw [List.getD_eq_getElem _ d (List.length_append .. ▸ Nat.lt_add_right _ hidx_lt),
        List.getElem_append_left hidx_lt, ← List.getD_eq_getElem _ d hidx_lt]
      exact ih (fun r hr ↦ hlen r (Nat.lt_succ_of_lt hr)) hlt
    · subst heq
      have hge : ((List.range i).flatMap f).length ≤ i * L + j := by rw [hl1]; omega
      have htot : i * L + j < (((List.range i).flatMap f) ++ f i).length := by
        rw [List.length_append, hl1, hlen i (Nat.lt_succ_self i)]; omega
      rw [List.getD_eq_getElem _ d htot, List.getElem_append_right hge]
      simp only [hl1, Nat.add_sub_cancel_left]
      rw [← List.getD_eq_getElem _ d (by rw [hlen i (Nat.lt_succ_self i)]; exact hj)]

/-- Explicit characterization of `(buildGadgetInstance p γ pos τ).succs.getD s []`. -/
lemma gadget_succs_getD (p : ℕ) (γ : ℚ) (pos : List ℕ) (τ : ℕ) :
    ((buildGadgetInstance p γ pos τ).succs.getD 0 [] =
        (List.range pos.length).map (1 + ·)) ∧
      (∀ {i : ℕ}, i < pos.length →
        (buildGadgetInstance p γ pos τ).succs.getD (1 + i) [] =
          (List.range (2 * gadgetMStar p pos)).map
            fun j ↦ 1 + pos.length + 2 * i * gadgetMStar p pos + j) ∧
      (∀ {r : ℕ}, r < 2 * pos.length * gadgetMStar p pos →
        (buildGadgetInstance p γ pos τ).succs.getD (1 + pos.length + r) [] =
          [1 + pos.length + r]) := by
  refine ⟨by dsimp only [buildGadgetInstance]; exact getD_threeBlock_zero .., ?_, ?_⟩
  · intro i hi
    dsimp only [buildGadgetInstance]
    rw [getD_threeBlock_mid _ _ _ _ (by simp only [List.length_map, List.length_range]; exact hi)]
    simp
  · intro r hr
    dsimp only [buildGadgetInstance]
    rw [getD_threeBlock_tail' _ _ _ _ (by simp only [List.length_map, List.length_range])
      (by simp only [List.length_map, List.length_range]; exact hr)]
    simp

/-- Explicit characterization of `(buildGadgetInstance p γ pos τ).nominal.getD s []`. -/
lemma gadget_nominal_getD (p : ℕ) (γ : ℚ) (pos : List ℕ) (τ : ℕ) :
    let n := pos.length
    let M := gadgetMStar p pos
    let N := 1 + n + 2 * n * M
    ((buildGadgetInstance p γ pos τ).nominal.getD 0 [] =
        (List.range N).map fun t ↦
          if decide (1 ≤ t ∧ t < 1 + n) then (1 : ℚ) / (n : ℚ) else 0) ∧
      (∀ {i : ℕ}, i < n →
        (buildGadgetInstance p γ pos τ).nominal.getD (1 + i) [] =
          (List.range N).map fun t ↦
            if decide (1 + n + 2 * i * M ≤ t ∧ t < 1 + n + 2 * (i + 1) * M) then
              (1 : ℚ) / (2 * (M : ℚ))
            else 0) ∧
      (∀ {r : ℕ}, r < 2 * n * M →
        (buildGadgetInstance p γ pos τ).nominal.getD (1 + n + r) [] =
          (List.range N).map fun t ↦
            if decide (t = 1 + n + r) then 1 else 0) := by
  dsimp only
  refine ⟨by dsimp only [buildGadgetInstance]; exact getD_threeBlock_zero .., ?_, ?_⟩
  · intro i hi
    dsimp only [buildGadgetInstance]
    rw [getD_threeBlock_mid _ _ _ _ (by simp only [List.length_map, List.length_range]; exact hi)]
    simp
  · intro r hr
    dsimp only [buildGadgetInstance]
    rw [getD_threeBlock_tail' _ _ _ _ (by simp only [List.length_map, List.length_range])
      (by simp only [List.length_map, List.length_range]; exact hr)]
    simp

/-- Explicit characterization of `(buildGadgetInstance p γ pos τ).radii.getD s 0`. -/
lemma gadget_radii_getD (p : ℕ) (γ : ℚ) (pos : List ℕ) (τ : ℕ) :
    ((buildGadgetInstance p γ pos τ).radii.getD 0 0 = 0) ∧
      (∀ {i : ℕ}, i < pos.length →
        (buildGadgetInstance p γ pos τ).radii.getD (1 + i) 0 =
          (1 : ℚ) / (2 * (gadgetMStar p pos : ℚ))) ∧
      (∀ {r : ℕ}, r < 2 * pos.length * gadgetMStar p pos →
        (buildGadgetInstance p γ pos τ).radii.getD (1 + pos.length + r) 0 = 0) := by
  refine ⟨by dsimp only [buildGadgetInstance]; exact getD_threeBlock_zero .., ?_, ?_⟩
  · intro i hi
    dsimp only [buildGadgetInstance]
    rw [getD_threeBlock_mid _ _ _ _ (by simp only [List.length_replicate]; exact hi)]
    simp
  · intro r hr
    dsimp only [buildGadgetInstance]
    rw [getD_threeBlock_tail' _ _ _ _ (by simp only [List.length_replicate])
      (by simp only [List.length_replicate]; exact hr)]
    simp

/-- Explicit characterization of `(buildGadgetInstance p γ pos τ).costs.getD s 0`. -/
lemma gadget_costs_getD (p : ℕ) (γ : ℚ) (pos : List ℕ) (τ : ℕ) :
    ((buildGadgetInstance p γ pos τ).costs.getD 0 0 = 0) ∧
      (∀ {i : ℕ}, i < pos.length →
        (buildGadgetInstance p γ pos τ).costs.getD (1 + i) 0 = 0) ∧
      (∀ {i k b : ℕ}, (hi : i < pos.length) → k < gadgetMStar p pos → b < 2 →
        (buildGadgetInstance p γ pos τ).costs.getD
          (1 + pos.length + (2 * (i * gadgetMStar p pos + k) + b)) 0 =
          if b = 0 then
            (1 - γ) * ((paddedGreedyEntry p pos[i] k : ℚ) ^ (p - 1))
          else
            -((1 - γ) * ((paddedGreedyEntry p pos[i] k : ℚ) ^ (p - 1)))) := by
  refine ⟨by dsimp only [buildGadgetInstance]; exact getD_threeBlock_zero .., ?_, ?_⟩
  · intro i hi
    dsimp only [buildGadgetInstance]
    rw [getD_threeBlock_mid _ _ _ _ (by simp only [List.length_replicate]; exact hi)]
    simp
  · intro i k b hi hk hb
    let M := gadgetMStar p pos
    let innerFn : ℕ → ℕ → List ℚ := fun i' k' ↦
      let c : ℚ := (1 - γ) * ((paddedGreedyEntry p (pos.getD i' 0) k' : ℚ) ^ (p - 1))
      [c, -c]
    let outerFn : ℕ → List ℚ := fun i' ↦ (List.range M).flatMap (innerFn i')
    have houter_len : ∀ i' < pos.length, (outerFn i').length = 2 * M := by
      intro i' _
      dsimp only [outerFn]
      rw [length_flatMap_range_const M 2 _ (fun _ _ ↦ rfl)]
      ring
    have hflat_len : ((List.range pos.length).flatMap outerFn).length = 2 * pos.length * M := by
      rw [length_flatMap_range_const pos.length (2 * M) outerFn houter_len]; ring
    have hr_lt : 2 * (i * M + k) + b < 2 * pos.length * M := gadget_abs_pair_lt hi hk hb
    change ([0] ++ List.replicate pos.length 0 ++ (List.range pos.length).flatMap outerFn).getD
        (1 + pos.length + (2 * (i * M + k) + b)) 0 = _
    rw [getD_threeBlock_tail' _ _ _ _ (by simp) (by rw [hflat_len]; exact hr_lt),
      ← List.getD_eq_getElem _ 0 (by rw [hflat_len]; exact hr_lt)]
    have hidx_eq : 2 * (i * M + k) + b = i * (2 * M) + (k * 2 + b) := by ring
    rw [hidx_eq, getD_flatMap_range_const pos.length (2 * M) 0 outerFn houter_len hi (by omega)]
    dsimp only [outerFn]
    rw [getD_flatMap_range_const M 2 0 (innerFn i) (fun _ _ ↦ rfl) hk hb]
    dsimp only [innerFn]
    rw [List.getD_eq_getElem pos 0 hi]
    rcases b with _ | b'
    · rfl
    · have hb1 : b' = 0 := by omega
      subst hb1; rfl

theorem emptyGadgetInstance_isValid (τ : ℕ) : (emptyGadgetInstance τ).IsValid where
  numStates_pos := by dsimp only [emptyGadgetInstance]; omega
  costs_len := rfl
  succs_len := rfl
  nominal_len := rfl
  radii_len := rfl
  query_lt := by dsimp only [emptyGadgetInstance]; omega
  succ_lt s hs t ht := by
    dsimp only [emptyGadgetInstance] at hs ht ⊢
    have hs0 : s = 0 := by omega
    subst hs0; simp at ht; omega
  nominal_row_len s hs := by
    dsimp only [emptyGadgetInstance] at hs ⊢
    have hs0 : s = 0 := by omega
    subst hs0; rfl
  nominal_nonneg s hs t ht := by
    dsimp only [emptyGadgetInstance] at hs ht ⊢
    have hs0 : s = 0 := by omega
    have ht0 : t = 0 := by omega
    subst hs0; subst ht0; simp
  nominal_supp s hs t ht hnot := by
    dsimp only [emptyGadgetInstance] at hs ht hnot ⊢
    have hs0 : s = 0 := by omega
    have ht0 : t = 0 := by omega
    subst hs0; subst ht0; simp at hnot
  nominal_sum s hs := by
    dsimp only [emptyGadgetInstance] at hs ⊢
    have hs0 : s = 0 := by omega
    subst hs0; simp
  radii_nonneg s hs := by
    dsimp only [emptyGadgetInstance] at hs ⊢
    have hs0 : s = 0 := by omega
    subst hs0; simp

theorem buildGadgetInstance_isValid (p : ℕ) (γ : ℚ) {pos : List ℕ} (hpos : pos ≠ [])
    (τ : ℕ) : (buildGadgetInstance p γ pos τ).IsValid := by
  have hn_pos : 0 < pos.length := List.length_pos_iff.mpr hpos
  have hM_pos : 0 < gadgetMStar p pos := one_le_gadgetMStar p pos
  have hsucc := gadget_succs_getD p γ pos τ
  have hnom := gadget_nominal_getD p γ pos τ
  have hrad := gadget_radii_getD p γ pos τ
  have hN_eq : (buildGadgetInstance p γ pos τ).numStates =
      1 + pos.length + 2 * pos.length * gadgetMStar p pos := rfl
  have hcosts_flat_len :
      (((List.range pos.length).flatMap fun i ↦
        (List.range (gadgetMStar p pos)).flatMap fun k ↦
          let c : ℚ := (1 - γ) * ((paddedGreedyEntry p (pos.getD i 0) k : ℚ) ^ (p - 1))
          [c, -c])).length = 2 * pos.length * gadgetMStar p pos := by
    rw [length_flatMap_range_const pos.length (2 * gadgetMStar p pos) _ fun _ _ ↦ ?_]
    · ring
    · rw [length_flatMap_range_const (gadgetMStar p pos) 2 _ fun _ _ ↦ rfl]; ring
  have hsum_range : ∀ (K : ℕ) (f : ℕ → ℚ), ((List.range K).map f).sum = ∑ t ∈ range K, f t := by
    intro K f
    induction K with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ihm]
  refine
    { numStates_pos := by rw [hN_eq]; omega
      costs_len := by
        dsimp only [buildGadgetInstance]
        simp only [List.length_append, List.length_singleton, List.length_replicate]
        rw [hcosts_flat_len]
      succs_len := by
        dsimp only [buildGadgetInstance]
        simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
      nominal_len := by
        dsimp only [buildGadgetInstance]
        simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
      radii_len := by
        dsimp only [buildGadgetInstance]
        simp only [List.length_append, List.length_singleton, List.length_replicate]
      query_lt := by dsimp only [buildGadgetInstance]; omega
      succ_lt := ?_
      nominal_row_len := ?_
      nominal_nonneg := ?_
      nominal_supp := ?_
      nominal_sum := ?_
      radii_nonneg := ?_ }
  · intro s hs t ht
    rw [hN_eq] at hs ⊢
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · rw [hsucc.1] at ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      have := List.mem_range.mp hi; omega
    · rcases lt_or_ge s (1 + pos.length) with hs_tr | hs_abs
      · have hi : s - 1 < pos.length := by omega
        have hs_eq : s = 1 + (s - 1) := by omega
        rw [hs_eq, hsucc.2.1 hi] at ht
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
        have hj_lt := List.mem_range.mp hj
        have hbound : 2 * (s - 1 + 1) * gadgetMStar p pos ≤
            2 * pos.length * gadgetMStar p pos :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at hbound
        omega
      · have hr : s - (1 + pos.length) < 2 * pos.length * gadgetMStar p pos := by omega
        have hs_eq : s = 1 + pos.length + (s - (1 + pos.length)) := by omega
        rw [hs_eq, hsucc.2.2 hr, List.mem_singleton] at ht
        omega
  · intro s hs
    rw [hN_eq] at hs ⊢
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · rw [hnom.1]; simp
    · rcases lt_or_ge s (1 + pos.length) with hs_tr | hs_abs
      · have hs_eq : s = 1 + (s - 1) := by omega
        rw [hs_eq, hnom.2.1 (by omega)]; simp
      · have hs_eq : s = 1 + pos.length + (s - (1 + pos.length)) := by omega
        rw [hs_eq, hnom.2.2 (by omega)]; simp
  · intro s hs t ht
    rw [hN_eq] at hs ht
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · rw [hnom.1,
        List.getD_eq_getElem _ 0 (by simp only [List.length_map, List.length_range]; exact ht),
        List.getElem_map, List.getElem_range]
      split_ifs <;> positivity
    · rcases lt_or_ge s (1 + pos.length) with hs_tr | hs_abs
      · have hs_eq : s = 1 + (s - 1) := by omega
        rw [hs_eq, hnom.2.1 (by omega),
          List.getD_eq_getElem _ 0 (by simp only [List.length_map, List.length_range]; exact ht),
          List.getElem_map, List.getElem_range]
        split_ifs <;> positivity
      · have hs_eq : s = 1 + pos.length + (s - (1 + pos.length)) := by omega
        rw [hs_eq, hnom.2.2 (by omega),
          List.getD_eq_getElem _ 0 (by simp only [List.length_map, List.length_range]; exact ht),
          List.getElem_map, List.getElem_range]
        split_ifs <;> norm_num
  · intro s hs t ht hnot
    rw [hN_eq] at hs ht
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · rw [hsucc.1] at hnot
      rw [hnom.1,
        List.getD_eq_getElem _ 0 (by simp only [List.length_map, List.length_range]; exact ht),
        List.getElem_map, List.getElem_range]
      refine ite_eq_right ?_
      simp only [decide_eq_true_eq]
      rintro ⟨h1, h2⟩
      exact hnot (List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), by omega⟩)
    · rcases lt_or_ge s (1 + pos.length) with hs_tr | hs_abs
      · have hi : s - 1 < pos.length := by omega
        have hs_eq : s = 1 + (s - 1) := by omega
        rw [hs_eq, hsucc.2.1 hi] at hnot
        rw [hs_eq, hnom.2.1 hi,
          List.getD_eq_getElem _ 0 (by simp only [List.length_map, List.length_range]; exact ht),
          List.getElem_map, List.getElem_range]
        refine ite_eq_right ?_
        simp only [decide_eq_true_eq]
        rintro ⟨hlo, hhi⟩
        refine hnot (List.mem_map.mpr ⟨t - (1 + pos.length + 2 * (s - 1) * gadgetMStar p pos),
          List.mem_range.mpr ?_, by omega⟩)
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at hhi
        omega
      · have hr : s - (1 + pos.length) < 2 * pos.length * gadgetMStar p pos := by omega
        have hs_eq : s = 1 + pos.length + (s - (1 + pos.length)) := by omega
        rw [hs_eq, hsucc.2.2 hr, List.mem_singleton] at hnot
        rw [hs_eq, hnom.2.2 hr,
          List.getD_eq_getElem _ 0 (by simp only [List.length_map, List.length_range]; exact ht),
          List.getElem_map, List.getElem_range]
        simp [hnot]
  · intro s hs
    rw [hN_eq] at hs ⊢
    rw [hsum_range]
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · have hrow : ∀ t ∈ range (1 + pos.length + 2 * pos.length * gadgetMStar p pos),
          (((buildGadgetInstance p γ pos τ).nominal.getD 0 []).getD t 0) =
            if 1 ≤ t ∧ t < 1 + pos.length then (1 : ℚ) / (pos.length : ℚ) else 0 := by
        intro t ht
        rw [hnom.1, List.getD_eq_getElem _ 0
          (by simp only [List.length_map, List.length_range]; exact mem_range.mp ht),
          List.getElem_map, List.getElem_range]
        simp
      rw [Finset.sum_congr rfl hrow]
      let emb : Fin pos.length ↪ ℕ :=
        ⟨fun i ↦ 1 + i.1, fun a b h ↦ by dsimp only at h; exact Fin.ext (by omega)⟩
      have hemb : ∀ i : Fin pos.length, emb i = 1 + i.1 := fun _ ↦ rfl
      have hsub : (range (1 + pos.length + 2 * pos.length * gadgetMStar p pos)).filter
          (fun t ↦ 1 ≤ t ∧ t < 1 + pos.length) = univ.map emb := by
        ext t
        simp only [mem_filter, mem_range, mem_map, mem_univ, true_and]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨⟨t - 1, by omega⟩, by rw [hemb]; dsimp only; omega⟩
        · rintro ⟨i, rfl⟩
          rw [hemb]
          have := i.2
          exact ⟨by omega, by omega, by omega⟩
      rw [← sum_filter, hsub, sum_map]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (by positivity)
    · rcases lt_or_ge s (1 + pos.length) with hs_tr | hs_abs
      · have hi : s - 1 < pos.length := by omega
        have hs_eq : s = 1 + (s - 1) := by omega
        have hrow : ∀ t ∈ range (1 + pos.length + 2 * pos.length * gadgetMStar p pos),
            (((buildGadgetInstance p γ pos τ).nominal.getD s []).getD t 0) =
              if 1 + pos.length + 2 * (s - 1) * gadgetMStar p pos ≤ t ∧
                  t < 1 + pos.length + 2 * (s - 1 + 1) * gadgetMStar p pos then
                (1 : ℚ) / (2 * (gadgetMStar p pos : ℚ))
              else 0 := by
          intro t ht
          rw [hs_eq, hnom.2.1 hi, List.getD_eq_getElem _ 0
            (by simp only [List.length_map, List.length_range]; exact mem_range.mp ht),
            List.getElem_map, List.getElem_range]
          simp
        rw [Finset.sum_congr rfl hrow]
        let emb : Fin (2 * gadgetMStar p pos) ↪ ℕ :=
          ⟨fun j ↦ 1 + pos.length + 2 * (s - 1) * gadgetMStar p pos + j.1,
            fun a b h ↦ by dsimp only at h; exact Fin.ext (by omega)⟩
        have hemb : ∀ j : Fin (2 * gadgetMStar p pos),
            emb j = 1 + pos.length + 2 * (s - 1) * gadgetMStar p pos + j.1 := fun _ ↦ rfl
        have hhi_le : 1 + pos.length + 2 * (s - 1 + 1) * gadgetMStar p pos ≤
            1 + pos.length + 2 * pos.length * gadgetMStar p pos := by
          have hm : 2 * (s - 1 + 1) * gadgetMStar p pos ≤
              2 * pos.length * gadgetMStar p pos :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)
          omega
        have hsub : (range (1 + pos.length + 2 * pos.length * gadgetMStar p pos)).filter
            (fun t ↦ 1 + pos.length + 2 * (s - 1) * gadgetMStar p pos ≤ t ∧
              t < 1 + pos.length + 2 * (s - 1 + 1) * gadgetMStar p pos) =
            univ.map emb := by
          ext t
          simp only [mem_filter, mem_range, mem_map, mem_univ, true_and]
          constructor
          · rintro ⟨_, h1, h2⟩
            refine ⟨⟨t - (1 + pos.length + 2 * (s - 1) * gadgetMStar p pos), ?_⟩, ?_⟩
            · rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at h2; omega
            · rw [hemb]; dsimp only; omega
          · rintro ⟨j, rfl⟩
            rw [hemb]
            have hj := j.2
            have hstep : 1 + pos.length + 2 * (s - 1) * gadgetMStar p pos + j.1 <
                1 + pos.length + 2 * (s - 1 + 1) * gadgetMStar p pos := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]; omega
            exact ⟨hstep.trans_le hhi_le, by omega, hstep⟩
        rw [← sum_filter, hsub, sum_map]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          Nat.cast_ofNat]
        exact mul_one_div_cancel (by positivity)
      · have hr : s - (1 + pos.length) < 2 * pos.length * gadgetMStar p pos := by omega
        have hs_eq : s = 1 + pos.length + (s - (1 + pos.length)) := by omega
        have hrow : ∀ t ∈ range (1 + pos.length + 2 * pos.length * gadgetMStar p pos),
            (((buildGadgetInstance p γ pos τ).nominal.getD s []).getD t 0) =
              if t = s then (1 : ℚ) else 0 := by
          intro t ht
          rw [hs_eq, hnom.2.2 hr, List.getD_eq_getElem _ 0
            (by simp only [List.length_map, List.length_range]; exact mem_range.mp ht),
            List.getElem_map, List.getElem_range]
          have hrestore : 1 + pos.length + (s - (1 + pos.length)) = s := by omega
          simp [hrestore]
        rw [Finset.sum_congr rfl hrow, sum_ite_eq' _ s, ite_eq_left (mem_range.mpr hs)]
  · intro s hs
    rw [hN_eq] at hs
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · rw [hrad.1]
    · rcases lt_or_ge s (1 + pos.length) with hs_tr | hs_abs
      · have hs_eq : s = 1 + (s - 1) := by omega
        rw [hs_eq, hrad.2.1 (by omega)]
        positivity
      · have hs_eq : s = 1 + pos.length + (s - (1 + pos.length)) := by omega
        rw [hs_eq, hrad.2.2 (by omega)]

/-! ### Lemmas `lem:absorbing_values`, `lem:holder_lp`, and `lem:reward_norm_q` -/

/-- Positive absorbing state `a^+_{i, k}` in `buildGadgetInstance p γ pos τ`. -/
@[expose]
def gadgetAbsPos (p : ℕ) (γ : ℚ) (pos : List ℕ) (τ : ℕ)
    (i : Fin pos.length) (k : Fin (gadgetMStar p pos)) :
    Fin (buildGadgetInstance p γ pos τ).numStates :=
  ⟨1 + pos.length + 2 * (i.1 * gadgetMStar p pos + k.1), by
    have hlt := gadget_abs_pair_lt i.2 k.2 (show 0 < 2 by decide)
    dsimp only [buildGadgetInstance]
    omega⟩

/-- Negative absorbing state `a^-_{i, k}` in `buildGadgetInstance p γ pos τ`. -/
@[expose]
def gadgetAbsNeg (p : ℕ) (γ : ℚ) (pos : List ℕ) (τ : ℕ)
    (i : Fin pos.length) (k : Fin (gadgetMStar p pos)) :
    Fin (buildGadgetInstance p γ pos τ).numStates :=
  ⟨1 + pos.length + 2 * (i.1 * gadgetMStar p pos + k.1) + 1, by
    have hlt := gadget_abs_pair_lt i.2 k.2 (show 1 < 2 by decide)
    dsimp only [buildGadgetInstance]
    omega⟩

/-- Transient state `s_i` (`i < n`) in `buildGadgetInstance p γ pos τ`. -/
@[expose]
def gadgetTrans (p : ℕ) (γ : ℚ) (pos : List ℕ) (τ : ℕ) (i : Fin pos.length) :
    Fin (buildGadgetInstance p γ pos τ).numStates :=
  ⟨1 + i.1, by dsimp only [buildGadgetInstance]; have := i.2; omega⟩

/-- Helper: in any `RMC`, a zero-radius self-loop state `s` has optimal value `cost s / (1 - γ)`. -/
lemma optimalValue_self_loop {S : Type*} [Fintype S] [DecidableEq S] (M : RMC S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S)
    (hloop : ∀ μ ∈ M.uncertainty s, ∀ t, μ t = if t = s then 1 else 0) :
    M.optimalValue hγ₀ hγ₁ s = M.cost s / (1 - γ) := by
  have hfp := congr_fun (M.toRobustMarkovChain.bellmanOp_optimalValue hγ₀ hγ₁) s
  change M.cost s + γ * worstCaseExpect (M.uncertainty s) (M.optimalValue hγ₀ hγ₁) =
    M.optimalValue hγ₀ hγ₁ s at hfp
  obtain ⟨μ_max, hμ_mem, hμ_eq, -⟩ := exists_mem_worstCaseExpect (M.uncertainty_compact s)
    (M.uncertainty_nonempty s) (M.optimalValue hγ₀ hγ₁)
  have hdot : μ_max ⬝ᵥ M.optimalValue hγ₀ hγ₁ = M.optimalValue hγ₀ hγ₁ s := by
    change ∑ t : S, μ_max t * M.optimalValue hγ₀ hγ₁ t = _
    simp_rw [hloop μ_max hμ_mem, ite_mul, one_mul, zero_mul, sum_ite_eq' univ s,
      ite_eq_left (mem_univ s)]
  rw [← hμ_eq, hdot] at hfp
  have h1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [eq_div_iff h1]
  linarith

lemma uncertainty_self_loop_of_radius_zero {x : DiscRMCLpInstance} {p : ℕ} (hp : 1 ≤ p)
    (hx : x.IsValid) (s : Fin x.numStates) (hr0 : x.realRadius s = 0)
    (hnom : ∀ t : Fin x.numStates, x.realNominal s t = if t = s then 1 else 0) :
    ∀ μ ∈ (x.toRMC p hx).uncertainty s, ∀ t, μ t = if t = s then 1 else 0 := by
  intro μ hμ t
  rw [x.toRMC_uncertainty_eq hp hx s, mem_lpBallSet_iff_sum_pow_le hp (le_of_eq hr0.symm),
    hr0, zero_pow (by omega)] at hμ
  by_cases hts : t ∈ x.succFinset s
  · have hsum0 : ∀ u ∈ x.succFinset s, |μ u - x.realNominal s u| ^ p = 0 :=
      (sum_eq_zero_iff_of_nonneg fun u _ ↦ pow_nonneg (abs_nonneg _) p).mp
        (le_antisymm hμ.2 (sum_nonneg fun u _ ↦ pow_nonneg (abs_nonneg _) p))
    have habs0 : |μ t - x.realNominal s t| = 0 := eq_zero_of_pow_eq_zero (hsum0 t hts)
    have heq := sub_eq_zero.mp (abs_eq_zero.mp habs0)
    rw [heq, hnom t]
  · have hμ0 := hμ.1.2 t hts
    have hn0 := (x.realNominal_mem_simplexOnSucc hx s).2 t hts
    exact hμ0.trans (hn0.symm.trans (hnom t))

/-- Threshold of `emptyGadgetInstance τ` equals `(τ : ℚ)`. -/
theorem emptyGadgetInstance_threshold (τ : ℕ) :
    (emptyGadgetInstance τ).threshold = (τ : ℚ) :=
  rfl

/-- Optimal query value of `emptyGadgetInstance τ` is `0`. -/
theorem emptyGadgetInstance_optimalValue_zero {p : ℕ} (hp : 1 ≤ p) (τ : ℕ)
    (hv : (emptyGadgetInstance τ).IsValid) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ((emptyGadgetInstance τ).toRMC p hv).optimalValue hγ₀ hγ₁
      ⟨(emptyGadgetInstance τ).queryState, hv.query_lt⟩ = 0 := by
  have hloop := uncertainty_self_loop_of_radius_zero hp hv
    ⟨(emptyGadgetInstance τ).queryState, hv.query_lt⟩
    (by simp [DiscRMCLpInstance.realRadius, emptyGadgetInstance])
    (fun t ↦ by fin_cases t; simp [DiscRMCLpInstance.realNominal, emptyGadgetInstance])
  rw [optimalValue_self_loop _ hγ₀ hγ₁ _ hloop]
  have hc0 : ((emptyGadgetInstance τ).toRMC p hv).cost
      ⟨(emptyGadgetInstance τ).queryState, hv.query_lt⟩ = 0 := by
    change (emptyGadgetInstance τ).realCost ⟨0, hv.query_lt⟩ = 0
    simp [DiscRMCLpInstance.realCost, emptyGadgetInstance]
  rw [hc0, zero_div]

/-- Threshold of `buildGadgetInstance p γ pos τ`. -/
theorem buildGadgetInstance_threshold (p : ℕ) (γ : ℚ) (pos : List ℕ) (τ : ℕ) :
    (buildGadgetInstance p γ pos τ).threshold =
      (γ ^ 2 * ((1 : ℚ) / (2 * (gadgetMStar p pos : ℚ))) *
        (((2 ^ (p - 1) * τ : ℕ) : ℚ))) / (pos.length : ℚ) :=
  rfl

/-- State index value `(gadgetTrans p γ pos τ i).1 = 1 + i.1`. -/
theorem gadgetTrans_val (p : ℕ) (γ : ℚ) (pos : List ℕ) (τ : ℕ) (i : Fin pos.length) :
    (gadgetTrans p γ pos τ i).1 = 1 + i.1 :=
  rfl

/-- When all entries of `x.numbers` are zero, `pqRootSumToDiscRMCLp` returns
`emptyGadgetInstance x.threshold`. -/
theorem pqRootSumToDiscRMCLp_of_filter_eq_nil (p : ℕ) (γ : ℚ) {x : RootSumInstance}
    (hemp : (x.numbers.filter fun a ↦ decide (0 < a)) = []) :
    pqRootSumToDiscRMCLp p γ x = emptyGadgetInstance x.threshold := by
  unfold pqRootSumToDiscRMCLp
  dsimp only
  rw [List.isEmpty_iff.mpr hemp, ite_eq_left rfl]

/-- When `x.numbers` has at least one positive entry, `pqRootSumToDiscRMCLp` returns
`buildGadgetInstance`. -/
theorem pqRootSumToDiscRMCLp_of_filter_ne_nil (p : ℕ) (γ : ℚ) {x : RootSumInstance}
    (hne : (x.numbers.filter fun a ↦ decide (0 < a)) ≠ []) :
    pqRootSumToDiscRMCLp p γ x =
      buildGadgetInstance p γ (x.numbers.filter fun a ↦ decide (0 < a)) x.threshold := by
  unfold pqRootSumToDiscRMCLp
  dsimp only
  have hf : (x.numbers.filter fun a ↦ decide (0 < a)).isEmpty = false :=
    Bool.eq_false_iff.mpr (mt List.isEmpty_iff.mp hne)
  rw [hf]
  rfl

/-- Any instance with at least one positive entry maps to a gadget RMC with at least `4` states. -/
theorem four_le_numStates_pqRootSumToDiscRMCLp (p : ℕ) (γ : ℚ) {x : RootSumInstance}
    (hne : (x.numbers.filter fun a ↦ decide (0 < a)) ≠ []) :
    4 ≤ (pqRootSumToDiscRMCLp p γ x).numStates := by
  rw [pqRootSumToDiscRMCLp_of_filter_ne_nil p γ hne]
  have hn : 1 ≤ (x.numbers.filter fun a ↦ decide (0 < a)).length :=
    List.length_pos_iff.mpr hne
  have hM : 1 ≤ gadgetMStar p (x.numbers.filter fun a ↦ decide (0 < a)) :=
    one_le_gadgetMStar p _
  have hmul : 1 * 1 ≤ (x.numbers.filter fun a ↦ decide (0 < a)).length *
      gadgetMStar p (x.numbers.filter fun a ↦ decide (0 < a)) :=
    Nat.mul_le_mul hn hM
  dsimp only [buildGadgetInstance]
  rw [Nat.mul_assoc]
  omega

private lemma gadgetTrans_succFinset_eq (p : ℕ) (γ : ℚ) (pos : List ℕ) (τ : ℕ)
    (i : Fin pos.length)
    (posEmb negEmb : Fin (gadgetMStar p pos) ↪ Fin (buildGadgetInstance p γ pos τ).numStates)
    (hposE : ∀ k, posEmb k = gadgetAbsPos p γ pos τ i k)
    (hnegE : ∀ k, negEmb k = gadgetAbsNeg p γ pos τ i k) :
    (buildGadgetInstance p γ pos τ).succFinset (gadgetTrans p γ pos τ i) =
      (univ.map posEmb) ∪ (univ.map negEmb) := by
  have hsucc_i := (gadget_succs_getD p γ pos τ).2.1 i.2
  ext t
  rw [DiscRMCLpInstance.succFinset, mem_filter]
  have hs_val : (gadgetTrans p γ pos τ i).1 = 1 + i.1 := rfl
  rw [hs_val, hsucc_i, mem_union, mem_map, mem_map]
  simp only [mem_univ, true_and, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, hjt⟩
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · left
      refine ⟨⟨j / 2, by omega⟩, ?_⟩
      rw [hposE]
      ext
      dsimp only [gadgetAbsPos]
      rw [Nat.mul_add, ← Nat.mul_assoc]
      omega
    · right
      refine ⟨⟨j / 2, by omega⟩, ?_⟩
      rw [hnegE]
      ext
      dsimp only [gadgetAbsNeg]
      rw [Nat.mul_add, ← Nat.mul_assoc]
      omega
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · rw [hposE]
      dsimp only [gadgetAbsPos]
      refine ⟨2 * k.1, by have := k.2; omega, ?_⟩
      rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    · rw [hnegE]
      dsimp only [gadgetAbsNeg]
      refine ⟨2 * k.1 + 1, by have := k.2; omega, ?_⟩
      rw [Nat.mul_add, ← Nat.mul_assoc]; omega

/-- **Lemma (`lem:absorbing_values`)** (`appendix_theorem3.tex`, lines 203–222):
in the gadget RMC `buildGadgetInstance p γ pos τ`, the positive and negative absorbing states
`a^+_{i, k}` and `a^-_{i, k}` have optimal values `+u_{i, k}^{p - 1}` and `-u_{i, k}^{p - 1}`
respectively. -/
theorem lem_absorbing_values {p : ℕ} (hp : 1 ≤ p) {γ : ℚ} {hγ₀ : 0 ≤ (γ : ℝ)} (hγ₁ : (γ : ℝ) < 1)
    {pos : List ℕ} (hpos : pos ≠ []) (τ : ℕ) (i : Fin pos.length) (k : Fin (gadgetMStar p pos)) :
    let hx := buildGadgetInstance_isValid p γ hpos τ
    let M_rmc := (buildGadgetInstance p γ pos τ).toRMC p hx
    let u := (paddedGreedyEntry p (pos[i.1]) k.1 : ℝ)
    M_rmc.optimalValue hγ₀ hγ₁ (gadgetAbsPos p γ pos τ i k) = u ^ (p - 1) ∧
      M_rmc.optimalValue hγ₀ hγ₁ (gadgetAbsNeg p γ pos τ i k) = -(u ^ (p - 1)) := by
  intro hx M_rmc u
  have h1 : (1 : ℝ) - (γ : ℝ) ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hnom := gadget_nominal_getD p γ pos τ
  have hrad := gadget_radii_getD p γ pos τ
  have hcost := gadget_costs_getD p γ pos τ
  have habs_props : ∀ (r : ℕ) (hr : r < 2 * pos.length * gadgetMStar p pos)
      (s : Fin (buildGadgetInstance p γ pos τ).numStates) (hs : s.1 = 1 + pos.length + r),
      (buildGadgetInstance p γ pos τ).realRadius s = 0 ∧
        ∀ t : Fin (buildGadgetInstance p γ pos τ).numStates,
          (buildGadgetInstance p γ pos τ).realNominal s t = if t = s then 1 else 0 := by
    intro r hr s hs
    refine ⟨?_, fun t ↦ ?_⟩
    · unfold DiscRMCLpInstance.realRadius
      rw [hs, hrad.2.2 hr, Rat.cast_zero]
    · unfold DiscRMCLpInstance.realNominal
      rw [hs, hnom.2.2 hr,
        List.getD_eq_getElem _ 0 (by simp only [List.length_map, List.length_range]; exact t.2),
        List.getElem_map, List.getElem_range]
      by_cases h : t.1 = 1 + pos.length + r <;> simp [Fin.ext_iff, hs, h]
  have hr_pos_lt := gadget_abs_pair_lt i.2 k.2 (show 0 < 2 by decide)
  have hr_neg_lt := gadget_abs_pair_lt i.2 k.2 (show 1 < 2 by decide)
  constructor
  · obtain ⟨hr0, hnom_s⟩ := habs_props _ hr_pos_lt (gadgetAbsPos p γ pos τ i k) rfl
    have hloop := uncertainty_self_loop_of_radius_zero hp hx (gadgetAbsPos p γ pos τ i k)
      hr0 hnom_s
    rw [optimalValue_self_loop M_rmc hγ₀ hγ₁ _ hloop]
    have hc_eq : M_rmc.cost (gadgetAbsPos p γ pos τ i k) =
        (((buildGadgetInstance p γ pos τ).costs.getD
          (1 + pos.length + (2 * (i.1 * gadgetMStar p pos + k.1) + 0)) 0 : ℚ) : ℝ) := rfl
    rw [hc_eq, hcost.2.2 i.2 k.2 (by decide)]
    simp only [↓reduceIte]
    push_cast
    exact mul_div_cancel_left₀ _ h1
  · obtain ⟨hr0, hnom_s⟩ := habs_props _ hr_neg_lt (gadgetAbsNeg p γ pos τ i k)
      (by dsimp only [gadgetAbsNeg]; omega)
    have hloop := uncertainty_self_loop_of_radius_zero hp hx (gadgetAbsNeg p γ pos τ i k)
      hr0 hnom_s
    rw [optimalValue_self_loop M_rmc hγ₀ hγ₁ _ hloop]
    have hc_eq : M_rmc.cost (gadgetAbsNeg p γ pos τ i k) =
        (((buildGadgetInstance p γ pos τ).costs.getD
          (1 + pos.length + (2 * (i.1 * gadgetMStar p pos + k.1) + 1)) 0 : ℚ) : ℝ) := rfl
    rw [hc_eq, hcost.2.2 i.2 k.2 (by decide)]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    push_cast
    rw [neg_div, mul_div_cancel_left₀ _ h1]

/-- **Lemma (`lem:holder_lp`)** (`appendix_theorem3.tex`, lines 226–272):
for every transient state `s_i` (`i < n`) in `buildGadgetInstance p γ pos τ` with `p > 1`, its
optimal value equals `γ * δ * ‖v^{(i)}‖_{p / (p - 1)}` where `δ = 1 / (2 M*)`. -/
theorem lem_holder_lp {p : ℕ} (hp : 1 < p) {γ : ℚ} {hγ₀ : 0 ≤ (γ : ℝ)} (hγ₁ : (γ : ℝ) < 1)
    {pos : List ℕ} (hpos : pos ≠ []) (τ : ℕ) (i : Fin pos.length) :
    let hx := buildGadgetInstance_isValid p γ hpos τ
    let M_rmc := (buildGadgetInstance p γ pos τ).toRMC p hx
    let s_i := gadgetTrans p γ pos τ i
    let M := gadgetMStar p pos
    M_rmc.optimalValue hγ₀ hγ₁ s_i =
      (γ : ℝ) * ((1 : ℝ) / (2 * (M : ℝ))) *
        (∑ t ∈ (buildGadgetInstance p γ pos τ).succFinset s_i,
          |M_rmc.optimalValue hγ₀ hγ₁ t| ^ ((p : ℝ) / ((p : ℝ) - 1))) ^
            (((p : ℝ) - 1) / (p : ℝ)) := by
  intro hx M_rmc s_i M
  have hM_pos : 0 < M := one_le_gadgetMStar p pos
  have hfp := congr_fun (M_rmc.toRobustMarkovChain.bellmanOp_optimalValue hγ₀ hγ₁) s_i
  change M_rmc.cost s_i + (γ : ℝ) * worstCaseExpect (M_rmc.uncertainty s_i)
      (M_rmc.optimalValue hγ₀ hγ₁) = M_rmc.optimalValue hγ₀ hγ₁ s_i at hfp
  have hcost_si : M_rmc.cost s_i = 0 := by
    have hc : M_rmc.cost s_i =
        (((buildGadgetInstance p γ pos τ).costs.getD (1 + i.1) 0 : ℚ) : ℝ) := rfl
    rw [hc, (gadget_costs_getD p γ pos τ).2.1 i.2, Rat.cast_zero]
  have hrad_si : (buildGadgetInstance p γ pos τ).realRadius s_i = (1 : ℝ) / (2 * (M : ℝ)) := by
    unfold DiscRMCLpInstance.realRadius
    have hs_val : s_i.1 = 1 + i.1 := rfl
    rw [hs_val, (gadget_radii_getD p γ pos τ).2.1 i.2]
    dsimp only [M]; push_cast; rfl
  let posEmb : Fin M ↪ Fin (buildGadgetInstance p γ pos τ).numStates :=
    ⟨fun k ↦ gadgetAbsPos p γ pos τ i k, fun a b h ↦ by
      have hv := congr_arg Fin.val h; dsimp only [gadgetAbsPos] at hv; exact Fin.ext (by omega)⟩
  let negEmb : Fin M ↪ Fin (buildGadgetInstance p γ pos τ).numStates :=
    ⟨fun k ↦ gadgetAbsNeg p γ pos τ i k, fun a b h ↦ by
      have hv := congr_arg Fin.val h; dsimp only [gadgetAbsNeg] at hv; exact Fin.ext (by omega)⟩
  have hdisj : ∀ k₁ k₂, posEmb k₁ ≠ negEmb k₂ := by
    intro k₁ k₂ h
    have hv : (gadgetAbsPos p γ pos τ i k₁).1 = (gadgetAbsNeg p γ pos τ i k₂).1 :=
      congr_arg Fin.val h
    dsimp only [gadgetAbsPos, gadgetAbsNeg] at hv
    omega
  have hsucc_eq : (buildGadgetInstance p γ pos τ).succFinset s_i =
      (univ.map posEmb) ∪ (univ.map negEmb) :=
    gadgetTrans_succFinset_eq p γ pos τ i posEmb negEmb (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hpHat_si : ∀ t : Fin (buildGadgetInstance p γ pos τ).numStates,
      (buildGadgetInstance p γ pos τ).realNominal s_i t =
        if t ∈ (buildGadgetInstance p γ pos τ).succFinset s_i then
          (1 : ℝ) / (2 * (M : ℝ))
        else 0 := by
    intro t
    unfold DiscRMCLpInstance.realNominal
    have hs_val : s_i.1 = 1 + i.1 := rfl
    rw [hs_val, (gadget_nominal_getD p γ pos τ).2.1 i.2,
      List.getD_eq_getElem _ 0 (by simp only [List.length_map, List.length_range]; exact t.2),
      List.getElem_map, List.getElem_range]
    have hsucc_list := (gadget_succs_getD p γ pos τ).2.1 i.2
    have hmem_iff : t ∈ (buildGadgetInstance p γ pos τ).succFinset s_i ↔
        1 + pos.length + 2 * i.1 * M ≤ t.1 ∧ t.1 < 1 + pos.length + 2 * (i.1 + 1) * M := by
      rw [DiscRMCLpInstance.succFinset, mem_filter, hs_val, hsucc_list]
      simp only [mem_univ, true_and, List.mem_map, List.mem_range]
      refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ⟨t.1 - (1 + pos.length + 2 * i.1 * M), ?_,
          by dsimp only [M] at hlo ⊢; omega⟩⟩
      · rintro ⟨j, hj, hjt⟩
        dsimp only [M] at *
        refine ⟨by omega, ?_⟩
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      · dsimp only [M] at *
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at hhi
        omega
    by_cases hmem : t ∈ (buildGadgetInstance p γ pos τ).succFinset s_i
    · have hcond : 1 + pos.length + 2 * i.1 * gadgetMStar p pos ≤ t.1 ∧
          t.1 < 1 + pos.length + 2 * (i.1 + 1) * gadgetMStar p pos := hmem_iff.mp hmem
      rw [ite_eq_left hmem, ite_eq_left (decide_eq_true hcond)]
      dsimp only [M]; push_cast; rfl
    · have hcond : ¬(1 + pos.length + 2 * i.1 * gadgetMStar p pos ≤ t.1 ∧
          t.1 < 1 + pos.length + 2 * (i.1 + 1) * gadgetMStar p pos) := mt hmem_iff.mpr hmem
      rw [ite_eq_right hmem, ite_eq_right (by simpa using hcond)]
      exact Rat.cast_zero
  let w : Fin M → ℝ := fun k ↦ (paddedGreedyEntry p pos[i.1] k.1 : ℝ) ^ (p - 1)
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ by dsimp only [w]; positivity
  have hv_abs := fun k ↦ lem_absorbing_values hp.le (hγ₀ := hγ₀) hγ₁ hpos τ i k
  have hunc_si : M_rmc.uncertainty s_i =
      lpBallSet p ((buildGadgetInstance p γ pos τ).succFinset s_i)
        ((buildGadgetInstance p γ pos τ).realNominal s_i) ((1 : ℝ) / (2 * (M : ℝ))) := by
    rw [(buildGadgetInstance p γ pos τ).toRMC_uncertainty_eq hp.le hx s_i, hrad_si]
  have hwce := worstCaseExpect_symmetric_lpBall hp hM_pos posEmb negEmb hdisj
    ((buildGadgetInstance p γ pos τ).succFinset s_i) hsucc_eq
    ((buildGadgetInstance p γ pos τ).realNominal s_i) hpHat_si
    (M_rmc.optimalValue hγ₀ hγ₁) w hw_nonneg
    (fun k ↦ (hv_abs k).1) (fun k ↦ (hv_abs k).2)
  rw [hcost_si, zero_add, hunc_si, hwce, ← mul_assoc] at hfp
  exact hfp.symm

/-- **Lemma (`lem:reward_norm_q`)** (`appendix_theorem3.tex`, lines 276–295):
for every transient state `s_i` (`i < n`) in `buildGadgetInstance p γ pos τ` with `p > 1`,
`‖v^{(i)}‖_{p / (p - 1)} = (2^p * pos[i])^{(p - 1) / p}`. -/
theorem lem_reward_norm_q {p : ℕ} (hp : 1 < p) {γ : ℚ} {hγ₀ : 0 ≤ (γ : ℝ)} (hγ₁ : (γ : ℝ) < 1)
    {pos : List ℕ} (hpos : pos ≠ []) (τ : ℕ) (i : Fin pos.length) :
    let hx := buildGadgetInstance_isValid p γ hpos τ
    let M_rmc := (buildGadgetInstance p γ pos τ).toRMC p hx
    let s_i := gadgetTrans p γ pos τ i
    (∑ t ∈ (buildGadgetInstance p γ pos τ).succFinset s_i,
      |M_rmc.optimalValue hγ₀ hγ₁ t| ^ ((p : ℝ) / ((p : ℝ) - 1))) ^
        (((p : ℝ) - 1) / (p : ℝ)) =
      (((2 ^ p * pos[i.1] : ℕ) : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) := by
  intro hx M_rmc s_i
  set M := gadgetMStar p pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  let posEmb : Fin M ↪ Fin (buildGadgetInstance p γ pos τ).numStates :=
    ⟨fun k ↦ gadgetAbsPos p γ pos τ i k, fun a b h ↦ by
      have hv := congr_arg Fin.val h; dsimp only [gadgetAbsPos] at hv; exact Fin.ext (by omega)⟩
  let negEmb : Fin M ↪ Fin (buildGadgetInstance p γ pos τ).numStates :=
    ⟨fun k ↦ gadgetAbsNeg p γ pos τ i k, fun a b h ↦ by
      have hv := congr_arg Fin.val h; dsimp only [gadgetAbsNeg] at hv; exact Fin.ext (by omega)⟩
  have hdisj_fin : Disjoint (univ.map posEmb) (univ.map negEmb) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨k₁, -, rfl⟩ := mem_map.mp hx1
    obtain ⟨k₂, -, heq⟩ := mem_map.mp hx2
    have hv : (gadgetAbsPos p γ pos τ i k₁).1 = (gadgetAbsNeg p γ pos τ i k₂).1 :=
      congr_arg Fin.val heq.symm
    dsimp only [gadgetAbsPos, gadgetAbsNeg] at hv
    omega
  have hsucc_eq : (buildGadgetInstance p γ pos τ).succFinset s_i =
      (univ.map posEmb) ∪ (univ.map negEmb) :=
    gadgetTrans_succFinset_eq p γ pos τ i posEmb negEmb (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hsucc_eq, sum_union hdisj_fin, sum_map, sum_map]
  have hv_abs := fun k ↦ lem_absorbing_values hp.le (hγ₀ := hγ₀) hγ₁ hpos τ i k
  have hterm : ∀ k : Fin M,
      ((paddedGreedyEntry p pos[i.1] k.1 : ℝ) ^ (p - 1)) ^ ((p : ℝ) / ((p : ℝ) - 1)) =
        ((paddedGreedyEntry p pos[i.1] k.1 ^ p : ℕ) : ℝ) := by
    intro k
    set u := (paddedGreedyEntry p pos[i.1] k.1 : ℝ)
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    rw [← Real.rpow_natCast u (p - 1), ← Real.rpow_mul hu_nn]
    have hexp : ((p - 1 : ℕ) : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) = (p : ℝ) := by
      have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.le]; simp
      rw [hsub, mul_div_cancel₀ _ hpm1_pos.ne']
    rw [hexp, Real.rpow_natCast, Nat.cast_pow]
  have hp_k : ∀ k : Fin M,
      |M_rmc.optimalValue hγ₀ hγ₁ (posEmb k)| ^ ((p : ℝ) / ((p : ℝ) - 1)) =
        ((paddedGreedyEntry p pos[i.1] k.1 ^ p : ℕ) : ℝ) := fun k ↦ by
    change |M_rmc.optimalValue hγ₀ hγ₁ (gadgetAbsPos p γ pos τ i k)| ^ _ = _
    rw [(hv_abs k).1, abs_of_nonneg (by positivity), hterm k]
  have hn_k : ∀ k : Fin M,
      |M_rmc.optimalValue hγ₀ hγ₁ (negEmb k)| ^ ((p : ℝ) / ((p : ℝ) - 1)) =
        ((paddedGreedyEntry p pos[i.1] k.1 ^ p : ℕ) : ℝ) := fun k ↦ by
    change |M_rmc.optimalValue hγ₀ hγ₁ (gadgetAbsNeg p γ pos τ i k)| ^ _ = _
    rw [(hv_abs k).2, abs_neg, abs_of_nonneg (by positivity), hterm k]
  simp_rw [hp_k, hn_k]
  have hsum_fin : ∑ k : Fin M, ((paddedGreedyEntry p pos[i.1] k.1 ^ p : ℕ) : ℝ) =
      ((2 ^ (p - 1) * pos[i.1] : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ ((paddedGreedyEntry p pos[i.1] k ^ p : ℕ) : ℝ)) M, ← Nat.cast_sum,
      sum_paddedGreedyEntry_pow hp.le (List.getElem_mem i.2)]
  rw [hsum_fin]
  congr 1
  have h2p : 2 ^ p * pos[i.1] = 2 * (2 ^ (p - 1) * pos[i.1]) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp.le, Nat.pow_succ']
    ring
  rw [h2p]
  push_cast
  ring

end Papers.arxiv_2605_07459
