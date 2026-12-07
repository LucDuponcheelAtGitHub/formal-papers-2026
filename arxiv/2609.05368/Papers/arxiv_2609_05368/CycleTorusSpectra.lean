module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Stamoulis, "Integrality Gap Bounds
   for the Goemans-Linial SDP on Finite Abelian Cayley Graphs", arXiv:2609.05368,
   https://arxiv.org/abs/2609.05368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05368.CyclicAveraging
public import Papers.arxiv_2609_05368.RegularMultigraphTensor

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact Cycle Values, Spectral Ratios, and Discrete Tori

This module formalizes the exact metric-relaxation, Goemans–Linial SDP, uniform sparsest-cut, and
spectral-gap values on finite cycles $C_n = \mathrm{Cay}(\mathbb{Z}_n, \{\pm 1\})$, the linear
$\Theta(n)$ gap between $\mathrm{GL}(C_n)$ and $\lambda_2(C_n)$, Cartesian box-power Cayley
multisets, and the spectral and Goemans–Linial integrality-gap bounds on discrete tori
$T_{r,k} = \mathrm{Cay}((\mathbb{Z}_r)^k, \{\pm e_1, \ldots, \pm e_k\})$ from `arXiv:2609.05368v1`
under standard Lean axioms:

1. **Cartesian box-power Cayley multisets & cyclic character helpers**: lift `boxMultiset k S` on
   `Fin k → Γ`, identification `cayley_boxMultiset_eq_boxPower` with `RegularMultigraph.boxPower`,
   multiplicative shifts `ZMod.stdAddChar.mulShift` exhausting `AddChar (ZMod r) ℂ`, and half-circle
   cut density/denominator formulas on `ZMod r`.
2. **Exact cycle values and spectral gap (`prop:cycle-exact`, `remark:gaps`)**:
   `cayleyCycleMultiset` and `cayleyCycle` for `3 ≤ n`, exact coincidence
   `metricRelaxation = glSDP = sparsestCut = 1 / avgCycleDist n` (`4 / n` for even `n`,
   `4 n / (n^2 - 1)` for odd `n`), exact spectral gap `lambda2_cayleyCycle = 1 - cos(2π / n)`, and
   two-sided linear bounds `(2 / π^2) n ≤ GL(C_n) / λ_2(C_n) ≤ (9 / 16) n`.
3. **Discrete tori (`prop:torus`)**: `torusMultiset` and `torusCayley` for `3 ≤ r` and `k ≥ 1`,
   identification `torusCayley hr k = (cayleyCycle hr).boxPower k`, exact spectral gap
   `lambda2_torusCayley = (1 - cos(2π / r)) / k`, coordinate interval cut sparsity
   `cutSparsity_torusIntervalCut`, dimension-independent integrality-gap upper bound
   `integrality_gap_torusCayley_le`, and the `r = 5` specialization `(5 + √5) / 6`.

## Main declarations

- `Papers.arxiv_2609_05368.boxMultiset`,
  `Papers.arxiv_2609_05368.isValidCayleyMultiset_boxMultiset`,
  `Papers.arxiv_2609_05368.cayley_boxMultiset_eq_boxPower`
- `Papers.arxiv_2609_05368.cayleyCycleMultiset`,
  `Papers.arxiv_2609_05368.cayleyCycle`,
  `Papers.arxiv_2609_05368.metricRelaxation_cayleyCycle`,
  `Papers.arxiv_2609_05368.glSDP_cayleyCycle`,
  `Papers.arxiv_2609_05368.sparsestCut_cayleyCycle`,
  `Papers.arxiv_2609_05368.cayleyCycle_values_of_even`,
  `Papers.arxiv_2609_05368.cayleyCycle_values_of_odd`,
  `Papers.arxiv_2609_05368.sparsestCut_div_glSDP_cayleyCycle`,
  `Papers.arxiv_2609_05368.lambda2_cayleyCycle`,
  `Papers.arxiv_2609_05368.glSDP_div_lambda2_cayleyCycle_bounds`
- `Papers.arxiv_2609_05368.torusMultiset`,
  `Papers.arxiv_2609_05368.torusCayley`,
  `Papers.arxiv_2609_05368.torusCayley_eq_boxPower`,
  `Papers.arxiv_2609_05368.isConnected_torusCayley`,
  `Papers.arxiv_2609_05368.lambda2_torusCayley`,
  `Papers.arxiv_2609_05368.torusIntervalCut`,
  `Papers.arxiv_2609_05368.cutSparsity_torusIntervalCut`,
  `Papers.arxiv_2609_05368.sparsestCut_torusCayley_le`,
  `Papers.arxiv_2609_05368.integrality_gap_torusCayley_le`,
  `Papers.arxiv_2609_05368.cos_two_pi_div_five`,
  `Papers.arxiv_2609_05368.one_sub_cos_two_pi_div_five`,
  `Papers.arxiv_2609_05368.integrality_gap_torusCayley_five_le`

## Source correspondence

Corresponds to `CayleyCharacterGeometry_Final_4_Sept.tex`:
- Section 6.2, Proposition 6.1: `cayleyCycle`,
  `metricRelaxation_cayleyCycle`, `glSDP_cayleyCycle`, `sparsestCut_cayleyCycle`,
  `cayleyCycle_values_of_even`, `cayleyCycle_values_of_odd`, `sparsestCut_div_glSDP_cayleyCycle`.
- Section 6.2, Remark 6.2: `lambda2_cayleyCycle`,
  `glSDP_div_lambda2_cayleyCycle_bounds`.
- Section 6.3, Proposition 6.3 (Eqs. (26)–(28)): `torusCayley`, `torusCayley_eq_boxPower`,
  `lambda2_torusCayley`, `cutSparsity_torusIntervalCut`, `sparsestCut_torusCayley_le`,
  `integrality_gap_torusCayley_le`, `one_sub_cos_two_pi_div_five`,
  `integrality_gap_torusCayley_five_le`. Note that `3 ≤ r` generalizes the paper's standing
  `5 ≤ r` in Section 6.3.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_05368

/-! ### 1. Cartesian Box-Power Cayley Multisets and Cyclic Group Helpers -/

section BoxMultiset

private lemma multiset_card_bind_const {α β : Type*} (T : Multiset α) (f : α → Multiset β)
    (c : ℕ) (hc : ∀ a ∈ T, (f a).card = c) : (T.bind f).card = T.card * c := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    rw [Multiset.cons_bind, Multiset.card_add, hc a (Multiset.mem_cons_self a T),
      ih fun b hb ↦ hc b (Multiset.mem_cons_of_mem hb), Multiset.card_cons]
    ring

private lemma multiset_count_bind {α β : Type*} [DecidableEq β] (T : Multiset α)
    (f : α → Multiset β) (b : β) : (T.bind f).count b = (T.map fun a ↦ (f a).count b).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp [Multiset.cons_bind, Multiset.count_add, ih]

private lemma multiset_map_bind {α β γ : Type*} (T : Multiset α) (f : α → Multiset β)
    (g : β → γ) : (T.bind f).map g = T.bind fun a ↦ (f a).map g := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp [Multiset.cons_bind, Multiset.map_add, ih]

/-- Coordinate-axis lift of a generator multiset `S` on `Γ` to `Fin k → Γ`, unioning single-axis
copies `Pi.single i <$> S` across `i : Fin k`. -/
def boxMultiset {Γ : Type*} [AddCommGroup Γ] (k : ℕ) (S : Multiset Γ) :
    Multiset (Fin k → Γ) :=
  (Finset.univ : Finset (Fin k)).val.bind fun i ↦
    S.map fun s : Γ ↦ (Pi.single i s : Fin k → Γ)

/-- Definitional unfolding of `boxMultiset`. -/
theorem boxMultiset_def {Γ : Type*} [AddCommGroup Γ] (k : ℕ) (S : Multiset Γ) :
    boxMultiset k S = (Finset.univ : Finset (Fin k)).val.bind fun i ↦
      S.map fun s : Γ ↦ (Pi.single i s : Fin k → Γ) :=
  by rfl

/-- The cardinality of `boxMultiset k S` equals `k * S.card`. -/
@[simp, grind =]
theorem card_boxMultiset {Γ : Type*} [AddCommGroup Γ] (k : ℕ) (S : Multiset Γ) :
    (boxMultiset k S).card = k * S.card := by
  rw [boxMultiset_def, multiset_card_bind_const _ _ S.card (fun _ _ ↦ Multiset.card_map _ _),
    Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- For `k ≥ 1`, `boxMultiset k S` is a valid primal Cayley multiset whenever `S` is. -/
theorem isValidCayleyMultiset_boxMultiset {Γ : Type*} [AddCommGroup Γ] (k : ℕ) [NeZero k]
    {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    IsValidCayleyMultiset (boxMultiset k S) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Multiset.card_pos, card_boxMultiset]
    exact Nat.mul_pos (NeZero.pos k) hS.card_pos
  · rw [isSymmMultiset_def, boxMultiset_def, multiset_map_bind]
    refine Multiset.bind_congr fun i _ ↦ ?_
    rw [Multiset.map_map]
    have hcomp : Neg.neg ∘ (fun s : Γ ↦ (Pi.single i s : Fin k → Γ)) =
        (fun s : Γ ↦ (Pi.single i s : Fin k → Γ)) ∘ Neg.neg := by
      ext s j; simp [Pi.single_neg]
    rw [hcomp, ← Multiset.map_map, hS.symm.map_neg]
  · intro h0
    rw [boxMultiset_def, Multiset.mem_bind] at h0
    rcases h0 with ⟨i, _, hi⟩
    rw [Multiset.mem_map] at hi
    rcases hi with ⟨s, hs, hsi⟩
    have hs0 : s = 0 := by simpa using congr_fun hsi i
    exact hS.zero_notMem (hs0 ▸ hs)

/-- The Cayley multigraph of `boxMultiset k S` coincides with the `k`-fold Cartesian box power
`hS.cayley.boxPower k`. -/
theorem cayley_boxMultiset_eq_boxPower {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (k : ℕ) [NeZero k] {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    (isValidCayleyMultiset_boxMultiset k hS).cayley = hS.cayley.boxPower k := by
  classical
  ext x y
  · rw [IsValidCayleyMultiset.cayley_def, RegularMultigraph.edgeMult_boxPower,
      edgeMult_cayleyMultigraph, boxMultiset_def, multiset_count_bind]
    have hsum : ((Finset.univ : Finset (Fin k)).val.map fun i ↦
          (S.map (fun s : Γ ↦ (Pi.single i s : Fin k → Γ))).count (y - x)).sum =
        ∑ i : Fin k, (S.map (fun s : Γ ↦ (Pi.single i s : Fin k → Γ))).count (y - x) := by rfl
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hagree : ∀ j : Fin k, j ≠ i → x j = y j
    · split_ifs
      rw [IsValidCayleyMultiset.cayley_def, edgeMult_cayleyMultigraph]
      have hsingle : y - x = (Pi.single i (y i - x i) : Fin k → Γ) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hagree j hj, hj]
      rw [hsingle]
      refine Multiset.count_map_eq_count' (fun s : Γ ↦ (Pi.single i s : Fin k → Γ)) S ?_
        (y i - x i)
      intro a b hab
      simpa using congr_fun hab i
    · split_ifs
      rw [Multiset.count_eq_zero]
      intro hmem
      rw [Multiset.mem_map] at hmem
      rcases hmem with ⟨s, _, hs⟩
      apply hagree
      intro j hj
      have hj0 := congr_fun hs j
      simp only [Pi.sub_apply, Pi.single_apply, hj, ↓reduceIte] at hj0
      exact (sub_eq_zero.mp hj0.symm).symm
  · rw [IsValidCayleyMultiset.degree_cayley, RegularMultigraph.degree_boxPower,
      IsValidCayleyMultiset.degree_cayley, card_boxMultiset]

/-- Every additive character on `ZMod r` is a multiplicative shift `ZMod.stdAddChar.mulShift j`. -/
theorem zmod_addChar_eq_mulShift {r : ℕ} [NeZero r] (χ : AddChar (ZMod r) ℂ) :
    ∃ j : ZMod r, χ = ZMod.stdAddChar.mulShift j := by
  let f : ZMod r → AddChar (ZMod r) ℂ := fun j ↦ ZMod.stdAddChar.mulShift j
  have hinj : Function.Injective f := fun j₁ j₂ hj ↦ by
    have h1 := congrArg (fun ψ : AddChar (ZMod r) ℂ ↦ ψ 1) hj
    simp only [f, AddChar.mulShift_apply, mul_one] at h1
    exact ZMod.injective_stdAddChar h1
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [ZMod.card, card_addChar_eq, ZMod.card]⟩
  exact (hbij.2 χ).imp fun _ h ↦ h.symm

/-- `ZMod.stdAddChar.mulShift j` is the trivial character `1` if and only if `j = 0`. -/
theorem zmod_mulShift_eq_one_iff {r : ℕ} [NeZero r] (j : ZMod r) :
    ZMod.stdAddChar.mulShift j = 1 ↔ j = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun ψ : AddChar (ZMod r) ℂ ↦ ψ 1) h
    simp only [AddChar.mulShift_apply, mul_one, one_apply] at h1
    rw [← (ZMod.stdAddChar (N := r)).map_zero_eq_one] at h1
    exact ZMod.injective_stdAddChar h1
  · rintro rfl; simp

/-- Real part `(ZMod.stdAddChar a).re = cos (2π a.val / r)` on `ZMod r`. -/
theorem zmod_stdAddChar_re {r : ℕ} [NeZero r] (a : ZMod r) :
    (ZMod.stdAddChar a).re = Real.cos (2 * Real.pi * (a.val : ℝ) / (r : ℝ)) := by
  have h := chordalDist_eq_two_mul_one_sub_re (q := r) 0 a
  have h2 := chordalDist_eq_two_mul_one_sub_cos (q := r) 0 a
  rw [sub_zero] at h h2
  linarith

/-- For `2 ≤ r`, the half-circle subset `halfCircleZMod r` is a nontrivial cut of `ZMod r`. -/
theorem isNontrivialCut_halfCircleZMod {r : ℕ} (hr : 2 ≤ r) :
    IsNontrivialCut (halfCircleZMod r) := by
  have : NeZero r := ⟨by omega⟩
  rw [isNontrivialCut_iff]
  refine ⟨⟨0, by rw [mem_halfCircleZMod_iff, ZMod.val_zero]; omega⟩, fun huniv ↦ ?_⟩
  have hmem : ((r / 2 : ℕ) : ZMod r) ∈ halfCircleZMod r := huniv ▸ Set.mem_univ _
  have hlt : r / 2 < r := Nat.div_lt_self (by omega) (by decide)
  rw [mem_halfCircleZMod_iff, ZMod.val_natCast_of_lt hlt] at hmem
  omega

/-- Cut density `(r / 2) / r` of `halfCircleZMod r` on `ZMod r` (`2 ≤ r`). -/
theorem cutDensity_halfCircleZMod {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
    cutDensity (halfCircleZMod r) = ((r / 2 : ℕ) : ℝ) / (r : ℝ) := by
  rw [cutDensity_def, card_halfCircleZMod hr, ZMod.card]

/-- Cut denominator `2 * (r / 2) * (r - r / 2) / r^2` of `halfCircleZMod r` (`2 ≤ r`). -/
theorem cutDenominator_halfCircleZMod {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
    cutDenominator (halfCircleZMod r) =
      2 * ((r / 2 : ℕ) : ℝ) * ((r - r / 2 : ℕ) : ℝ) / (r : ℝ) ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : r / 2 ≤ r := Nat.div_le_self r 2
  rw [cutDenominator_eq_two_mul_cutDensity, cutDensity_halfCircleZMod hr, Nat.cast_sub hle]
  field_simp

end BoxMultiset

/-! ### 2. Exact Relaxation, Cut, and Spectral Values on Cycles (`C_n`) -/

section Cycles

/-- Standard cycle generator multiset `{1, -1}` of degree `2` on `ZMod n`. -/
def cayleyCycleMultiset (n : ℕ) : Multiset (ZMod n) :=
  (1 : ZMod n) ::ₘ (-1 : ZMod n) ::ₘ 0

/-- Definitional unfolding of `cayleyCycleMultiset`. -/
theorem cayleyCycleMultiset_def (n : ℕ) :
    cayleyCycleMultiset n = (1 : ZMod n) ::ₘ (-1 : ZMod n) ::ₘ 0 :=
  by rfl

/-- Cardinality `(cayleyCycleMultiset n).card = 2`. -/
@[simp, grind =]
theorem card_cayleyCycleMultiset (n : ℕ) : (cayleyCycleMultiset n).card = 2 := by rfl

/-- For `3 ≤ n`, `cayleyCycleMultiset n` is a valid loopless symmetric Cayley multiset. -/
theorem isValidCayleyMultiset_cayleyCycleMultiset {n : ℕ} (hn : 3 ≤ n) :
    IsValidCayleyMultiset (cayleyCycleMultiset n) := by
  have : NeZero n := ⟨by omega⟩
  have h1_ne : (1 : ZMod n) ≠ 0 := fun h0 ↦ by
    have hv : (1 : ZMod n).val = 1 := by simpa using ZMod.val_natCast_of_lt (by omega : 1 < n)
    simp [h0] at hv
  refine ⟨by simp [cayleyCycleMultiset_def], ?_, ?_⟩
  · rw [isSymmMultiset_def, cayleyCycleMultiset_def, Multiset.map_cons, Multiset.map_cons,
      Multiset.map_zero, neg_neg]
    exact Multiset.cons_swap (-1 : ZMod n) (1 : ZMod n) 0
  · simp only [cayleyCycleMultiset_def, Multiset.mem_cons, Multiset.notMem_zero, or_false, not_or]
    exact ⟨h1_ne.symm, fun h : (0 : ZMod n) = -1 ↦ h1_ne (neg_eq_zero.mp h.symm)⟩

/-- Cycle Cayley graph $C_n = \mathrm{Cay}(\mathbb{Z}_n, \{+1, -1\})$ for `3 ≤ n`. -/
noncomputable def cayleyCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) : RegularMultigraph (ZMod n) :=
  (isValidCayleyMultiset_cayleyCycleMultiset hn).cayley

/-- Definitional unfolding of `cayleyCycle`. -/
theorem cayleyCycle_def {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    cayleyCycle hn = (isValidCayleyMultiset_cayleyCycleMultiset hn).cayley := by rfl

/-- Regularity degree `(cayleyCycle hn).degree = 2`. -/
@[simp, grind =]
theorem degree_cayleyCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (cayleyCycle hn).degree = 2 := by
  rw [cayleyCycle_def, IsValidCayleyMultiset.degree_cayley, card_cayleyCycleMultiset]

/-- For `3 ≤ n`, `cayleyCycle hn` is walk-connected. -/
theorem isConnected_cayleyCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (cayleyCycle hn).IsConnected := by
  rw [cayleyCycle_def, IsValidCayleyMultiset.cayley_def, isConnected_cayleyMultigraph_iff,
    AddSubgroup.eq_top_iff']
  intro x
  have h1 : (1 : ZMod n) ∈ AddSubgroup.closure {s : ZMod n | s ∈ cayleyCycleMultiset n} :=
    AddSubgroup.subset_closure (by simp [cayleyCycleMultiset_def])
  rw [show x = x.val • (1 : ZMod n) by rw [nsmul_one, ZMod.natCast_zmod_val]]
  exact (AddSubgroup.closure _).nsmul_mem h1 x.val

/-- `maxAvgCycleDist (cayleyCycleMultiset n)` equals `avgCycleDist n`. -/
theorem maxAvgCycleDist_cayleyCycleMultiset (n : ℕ) :
    maxAvgCycleDist (cayleyCycleMultiset n) = avgCycleDist n := by
  obtain ⟨s, hs, hseq⟩ := exists_mem_avgCycleDist_eq_maxAvgCycleDist
    (by simp [cayleyCycleMultiset_def] : cayleyCycleMultiset n ≠ 0)
  rw [← hseq]
  simp only [cayleyCycleMultiset_def, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hs
  rcases hs with rfl | rfl <;> [rw [addOrderOf_one_zmod]; rw [addOrderOf_neg, addOrderOf_one_zmod]]

private lemma sum_range_zmod_eq_univ {n : ℕ} [NeZero n] (g : ZMod n → ℝ) :
    (∑ l ∈ Finset.range n, g (l : ZMod n)) = ∑ y : ZMod n, g y :=
  Finset.sum_bij (fun l _ ↦ (l : ZMod n)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ ha _ hb hab ↦ (ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)).symm.trans
      ((congrArg ZMod.val hab).trans (ZMod.val_natCast_of_lt (Finset.mem_range.mp hb))))
    (fun y _ ↦ ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩)
    fun _ _ ↦ rfl

private lemma metricNumerator_cyclicAvgGraph_cayleyCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (d : ZMod n → ZMod n → ℝ) :
    (cyclicAvgGraph (cayleyCycleMultiset n)
        (isValidCayleyMultiset_cayleyCycleMultiset hn).ne_zero).metricNumerator d =
      metricDenominator d := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [metricNumerator_cyclicAvgGraph, ZMod.card, card_cayleyCycleMultiset,
    cayleyCycleMultiset_def, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero, add_zero, addOrderOf_one_zmod,
    addOrderOf_neg, addOrderOf_one_zmod]
  have hpos1 : (∑ l ∈ Finset.range n, (1 / (n : ℝ)) * ∑ x : ZMod n, d x (x + l • (1 : ZMod n))) =
      (1 / (n : ℝ)) * ∑ x : ZMod n, ∑ y : ZMod n, d x y := by
    rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [nsmul_one]; rw [sum_range_zmod_eq_univ (fun u ↦ d x (x + u)), sum_add_left_eq (d x) x]
  have hneg1 : (∑ l ∈ Finset.range n, (1 / (n : ℝ)) * ∑ x : ZMod n, d x (x + l • (-1 : ZMod n))) =
      (1 / (n : ℝ)) * ∑ x : ZMod n, ∑ y : ZMod n, d x y := by
    rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsmul : ∀ l : ℕ, x + l • (-1 : ZMod n) = x - (l : ZMod n) := fun l ↦ by
      have hneg : l • (-1 : ZMod n) = -(l : ZMod n) := eq_neg_of_add_eq_zero_left
        (by rw [← nsmul_one, ← smul_add, neg_add_cancel, smul_zero])
      rw [hneg, sub_eq_add_neg]
    simp_rw [hsmul]; rw [sum_range_zmod_eq_univ (fun u ↦ d x (x - u))]
    exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
  rw [hpos1, hneg1, metricDenominator_def, ZMod.card]; push_cast; field_simp [hn_ne]; ring

/-- Cut numerator `(cayleyCycle hn).cutNumerator (halfCircleZMod n) = 2 / n` of the half-circle
cut on `C_n` (`3 ≤ n`). -/
theorem cutNumerator_cayleyCycle_halfCircleZMod {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cayleyCycle hn).cutNumerator (halfCircleZMod n) = 2 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [cayleyCycle_def, IsValidCayleyMultiset.cayley_def,
    (cayleyMultigraph _ _ _).cutNumerator_eq_metricNumerator_cutMetric,
    metricNumerator_cayleyMultigraph_eq_sum_map, ZMod.card,
    card_cayleyCycleMultiset, cayleyCycleMultiset_def, Multiset.map_cons,
    Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_cons,
    Multiset.sum_zero, add_zero]
  have h1 : (∑ x : ZMod n, cutMetric (halfCircleZMod n) x (x + 1)) = 2 := by
    simpa [show cycleDist n 1 = 1 by rw [cycleDist_def]; omega] using
      sum_cutMetric_halfCircleZMod (by omega : 2 ≤ n) (by omega : 1 < n)
  have hm1 : (∑ x : ZMod n, cutMetric (halfCircleZMod n) x (x + (-1))) = 2 := by
    have hsym := (isGLFeasible_cutMetric (halfCircleZMod n)).isSemimetric.2.2.1
    simp_rw [show ∀ x : ZMod n, cutMetric (halfCircleZMod n) x (x + (-1)) =
        cutMetric (halfCircleZMod n) (x - 1) (x - 1 + 1) from fun x ↦ by
      rw [sub_add_cancel, ← sub_eq_add_neg, hsym]]
    rw [sum_sub_eq (fun u ↦ cutMetric (halfCircleZMod n) u (u + 1)) 1, h1]
  rw [h1, hm1]; push_cast; field_simp [hn_ne]; ring

private lemma cutSparsity_halfCircleZMod_cayleyCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cayleyCycle hn).cutSparsity (halfCircleZMod n) = 1 / avgCycleDist n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [RegularMultigraph.cutSparsity_def, cutNumerator_cayleyCycle_halfCircleZMod hn,
    cutDenominator_eq_two_mul_cutDensity, cutDensity_halfCircleZMod (by omega : 2 ≤ n)]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [avgCycleDist_of_even ⟨k, rfl⟩, show (k + k) / 2 = k by omega]
    push_cast at hn_ne ⊢; field_simp [hk_ne, hn_ne]; ring
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hsq_ne : ((2 * k + 1 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by push_cast; nlinarith
    rw [avgCycleDist_of_odd ⟨k, rfl⟩, show (2 * k + 1) / 2 = k by omega]
    push_cast at hn_ne hsq_ne ⊢
    rw [show 2 * ((k : ℝ) / (2 * (k : ℝ) + 1)) * (1 - (k : ℝ) / (2 * (k : ℝ) + 1)) =
        (2 * (k : ℝ) * ((k : ℝ) + 1)) / (2 * (k : ℝ) + 1) ^ 2 by field_simp [hn_ne]; ring]
    field_simp [hn_ne, hsq_ne, show (k : ℝ) ≠ 0 by linarith,
      show 1 + (k : ℝ) ≠ 0 by linarith]; ring

/-- Exact semimetric relaxation value `(cayleyCycle hn).metricRelaxation = 1 / avgCycleDist n`. -/
theorem metricRelaxation_cayleyCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cayleyCycle hn).metricRelaxation = 1 / avgCycleDist n := by
  have hValid := isValidCayleyMultiset_cayleyCycleMultiset hn; have := hValid.nontrivial
  have halpha_pos : 0 < avgCycleDist n := avgCycleDist_pos (by omega)
  have hlb : 1 / avgCycleDist n ≤ (cayleyCycle hn).metricRelaxation := by
    obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne (ZMod n)
    have hA : IsNontrivialCut ({x₀} : Set (ZMod n)) :=
      ⟨⟨x₀, rfl⟩, fun hu ↦ hxy.symm (by simpa using (hu ▸ Set.mem_univ y₀ : y₀ ∈ ({x₀} : Set _)))⟩
    rw [RegularMultigraph.metricRelaxation_def]
    refine le_csInf ⟨_, cutMetric {x₀}, (isGLFeasible_cutMetric _).isSemimetric,
      cutDenominator_eq_metricDenominator_cutMetric ({x₀} : Set _) ▸ cutDenominator_pos_iff.mpr hA,
      rfl⟩ ?_
    rintro r ⟨d, hd, hD, rfl⟩
    have hcmp := metricNumerator_cyclicAvgGraph_le hValid.ne_zero hValid.symm hd
    rw [metricNumerator_cyclicAvgGraph_cayleyCycle hn d, maxAvgCycleDist_cayleyCycleMultiset,
      ← hValid.cayley_def, ← cayleyCycle_def hn] at hcmp
    rw [div_le_div_iff₀ halpha_pos hD]; linarith
  exact le_antisymm ((cayleyCycle hn).metricRelaxation_le_glSDP.trans <|
    (cayleyCycle hn).glSDP_le_sparsestCut.trans (((cayleyCycle hn).sparsestCut_le_cutSparsity
      (isNontrivialCut_halfCircleZMod (by omega))).trans_eq
      (cutSparsity_halfCircleZMod_cayleyCycle hn))) hlb

/-- Exact Goemans–Linial SDP value `(cayleyCycle hn).glSDP = 1 / avgCycleDist n`. -/
theorem glSDP_cayleyCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cayleyCycle hn).glSDP = 1 / avgCycleDist n := by
  have := (isValidCayleyMultiset_cayleyCycleMultiset hn).nontrivial
  refine le_antisymm ((cayleyCycle hn).glSDP_le_sparsestCut.trans
    (((cayleyCycle hn).sparsestCut_le_cutSparsity
      (isNontrivialCut_halfCircleZMod (by omega))).trans_eq
      (cutSparsity_halfCircleZMod_cayleyCycle hn))) ?_
  rw [← metricRelaxation_cayleyCycle hn]; exact (cayleyCycle hn).metricRelaxation_le_glSDP

/-- Exact uniform sparsest cut `(cayleyCycle hn).sparsestCut = 1 / avgCycleDist n`. -/
theorem sparsestCut_cayleyCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cayleyCycle hn).sparsestCut = 1 / avgCycleDist n := by
  have := (isValidCayleyMultiset_cayleyCycleMultiset hn).nontrivial
  refine le_antisymm (((cayleyCycle hn).sparsestCut_le_cutSparsity
    (isNontrivialCut_halfCircleZMod (by omega))).trans_eq
    (cutSparsity_halfCircleZMod_cayleyCycle hn)) ?_
  rw [← glSDP_cayleyCycle hn]; exact (cayleyCycle hn).glSDP_le_sparsestCut

/-- Closed-form cycle relaxation and sparsest-cut value `4 / n` for even `n ≥ 3`. -/
theorem cayleyCycle_values_of_even {n : ℕ} [NeZero n] (hn : 3 ≤ n) (heven : Even n) :
    (cayleyCycle hn).metricRelaxation = 4 / (n : ℝ) ∧
      (cayleyCycle hn).glSDP = 4 / (n : ℝ) ∧ (cayleyCycle hn).sparsestCut = 4 / (n : ℝ) := by
  rw [metricRelaxation_cayleyCycle hn, glSDP_cayleyCycle hn, sparsestCut_cayleyCycle hn,
    show 1 / avgCycleDist n = 4 / (n : ℝ) by rw [avgCycleDist_of_even heven, one_div_div]]
  exact ⟨rfl, rfl, rfl⟩

/-- Closed-form cycle relaxation and sparsest-cut value `(4 * n) / (n ^ 2 - 1)` for odd `n ≥ 3`. -/
theorem cayleyCycle_values_of_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    (cayleyCycle hn).metricRelaxation = (4 * (n : ℝ)) / ((n : ℝ) ^ 2 - 1) ∧
      (cayleyCycle hn).glSDP = (4 * (n : ℝ)) / ((n : ℝ) ^ 2 - 1) ∧
      (cayleyCycle hn).sparsestCut = (4 * (n : ℝ)) / ((n : ℝ) ^ 2 - 1) := by
  rw [metricRelaxation_cayleyCycle hn, glSDP_cayleyCycle hn, sparsestCut_cayleyCycle hn,
    show 1 / avgCycleDist n = (4 * (n : ℝ)) / ((n : ℝ) ^ 2 - 1) by
      rw [avgCycleDist_of_odd hodd, one_div_div]]
  exact ⟨rfl, rfl, rfl⟩

/-- Exact Goemans–Linial integrality ratio `(cayleyCycle hn).sparsestCut / (cayleyCycle hn).glSDP`
equals `1`. -/
theorem sparsestCut_div_glSDP_cayleyCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cayleyCycle hn).sparsestCut / (cayleyCycle hn).glSDP = 1 := by
  rw [sparsestCut_cayleyCycle hn, glSDP_cayleyCycle hn,
    div_self (one_div_ne_zero (avgCycleDist_pos (by omega)).ne')]

private lemma charLapEigenvalue_cayleyCycleMultiset {n : ℕ} [NeZero n] (χ : AddChar (ZMod n) ℂ) :
    charLapEigenvalue (cayleyCycleMultiset n) χ = 1 - (χ 1).re := by
  rw [charLapEigenvalue_eq_one_sub_re, card_cayleyCycleMultiset]
  have hsum : ((cayleyCycleMultiset n).map fun s ↦ (χ s).re).sum = 2 * (χ 1).re := by
    simp only [cayleyCycleMultiset_def, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, add_zero, addChar_re_neg]
    ring
  rw [hsum]; push_cast; ring

/-- Exact spectral gap $\lambda_2(C_n) = 1 - \cos(2\pi / n)$ for `3 ≤ n`. -/
theorem lambda2_cayleyCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cayleyCycle hn).lambda2 = 1 - Real.cos (2 * Real.pi / (n : ℝ)) := by
  have hValid := isValidCayleyMultiset_cayleyCycleMultiset hn
  have hval1 : (1 : ZMod n).val = 1 := by simpa using ZMod.val_natCast_of_lt (by omega : 1 < n)
  have h1_ne : (ZMod.stdAddChar (N := n)) ≠ 1 := fun h ↦ by
    have h01 : (1 : ZMod n) = 0 := by
      have h1 := congrArg (fun ψ : AddChar (ZMod n) ℂ ↦ ψ 1) h
      simp only [one_apply, ← (ZMod.stdAddChar (N := n)).map_zero_eq_one] at h1
      exact ZMod.injective_stdAddChar h1
    have hv := congrArg ZMod.val h01; rw [ZMod.val_zero, hval1] at hv; omega
  have h1_eig : charLapEigenvalue (cayleyCycleMultiset n) (ZMod.stdAddChar (N := n)) =
      1 - Real.cos (2 * Real.pi / (n : ℝ)) := by
    rw [charLapEigenvalue_cayleyCycleMultiset, zmod_stdAddChar_re,
      show ((1 : ZMod n).val : ℝ) = 1 by exact_mod_cast hval1, mul_one]
  refine le_antisymm (by rw [← h1_eig, cayleyCycle_def]; exact
    hValid.charLapEigenvalue_ge_lambda2 h1_ne) ?_
  obtain ⟨χ, hχ_ne, hχ_eq⟩ := hValid.exists_ne_one_charLapEigenvalue_eq_lambda2
  rw [cayleyCycle_def, hχ_eq]
  obtain ⟨j, rfl⟩ := zmod_addChar_eq_mulShift χ
  have hj0 : j ≠ 0 := fun hj ↦ hχ_ne ((zmod_mulShift_eq_one_iff j).mpr hj)
  have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero fun hv ↦ hj0 ((ZMod.val_eq_zero j).mp hv)
  have hcos := cos_two_pi_div_le_cos_two_pi_mul_div (by omega : 2 ≤ n) hj1 (ZMod.val_lt j)
  rw [charLapEigenvalue_cayleyCycleMultiset, AddChar.mulShift_apply, mul_one, zmod_stdAddChar_re]
  linarith

/-- Two-sided linear $\Theta(n)$ bounds
$(2 / \pi^2) n \le \mathrm{GL}(C_n) / \lambda_2(C_n) \le (9 / 16) n$ for `3 ≤ n`. -/
theorem glSDP_div_lambda2_cayleyCycle_bounds {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (2 / Real.pi ^ 2) * (n : ℝ) ≤ (cayleyCycle hn).glSDP / (cayleyCycle hn).lambda2 ∧
      (cayleyCycle hn).glSDP / (cayleyCycle hn).lambda2 ≤ (9 / 16) * (n : ℝ) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set θ : ℝ := Real.pi / (n : ℝ)
  have hθ_pos : 0 < θ := div_pos hpi_pos hn_pos
  have hθ_le : θ ≤ Real.pi / 2 := by dsimp [θ]; rw [div_le_div_iff₀ hn_pos (by norm_num)]; nlinarith
  have hlam2_sin : (cayleyCycle hn).lambda2 = 2 * Real.sin θ ^ 2 := by
    rw [lambda2_cayleyCycle hn, show 2 * Real.pi / (n : ℝ) = 2 * θ by dsimp [θ]; ring,
      Real.cos_two_mul, Real.sin_sq]; ring
  have hjordan : 2 / (n : ℝ) ≤ Real.sin θ := by
    have hj := Real.mul_le_sin hθ_pos.le hθ_le
    rwa [show 2 / Real.pi * θ = 2 / (n : ℝ) by dsimp [θ]; field_simp [hpi_pos.ne']] at hj
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (div_pos (by norm_num) hn_pos) hjordan
  have hlam2_pos : 0 < (cayleyCycle hn).lambda2 := by rw [hlam2_sin]; positivity
  have hlam2_le : (cayleyCycle hn).lambda2 ≤ 2 * (Real.pi ^ 2 / (n : ℝ) ^ 2) := by
    rw [hlam2_sin]; have hsq := pow_le_pow_left₀ hsin_pos.le (Real.sin_le hθ_pos.le) 2
    linarith [show θ ^ 2 = Real.pi ^ 2 / (n : ℝ) ^ 2 by dsimp [θ]; ring]
  have hlam2_ge : 8 / (n : ℝ) ^ 2 ≤ (cayleyCycle hn).lambda2 := by
    rw [hlam2_sin]; have hsq := pow_le_pow_left₀ (by positivity) hjordan 2
    linarith [show 2 * (2 / (n : ℝ)) ^ 2 = 8 / (n : ℝ) ^ 2 by ring]
  have halpha_pos : 0 < avgCycleDist n := avgCycleDist_pos (by omega)
  have hgl_ge : 4 / (n : ℝ) ≤ (cayleyCycle hn).glSDP := by
    rw [glSDP_cayleyCycle hn, div_le_div_iff₀ hn_pos halpha_pos]
    linarith [avgCycleDist_le_div_four n]
  have halpha_ge : (2 / 9 : ℝ) * (n : ℝ) ≤ avgCycleDist n := by
    rcases Nat.even_or_odd n with heven | hodd
    · rw [avgCycleDist_of_even heven]; linarith
    · rw [avgCycleDist_of_odd hodd, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
      nlinarith
  have hgl_le : (cayleyCycle hn).glSDP ≤ 9 / (2 * (n : ℝ)) := by
    rw [glSDP_cayleyCycle hn, div_le_div_iff₀ halpha_pos (by positivity)]; linarith
  refine ⟨(le_div_iff₀ hlam2_pos).mpr ?_, (div_le_iff₀ hlam2_pos).mpr ?_⟩
  · calc (2 / Real.pi ^ 2) * (n : ℝ) * (cayleyCycle hn).lambda2
        ≤ (2 / Real.pi ^ 2) * (n : ℝ) * (2 * (Real.pi ^ 2 / (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hlam2_le (by positivity)
      _ = 4 / (n : ℝ) := by field_simp [hpi_pos.ne', hn_pos.ne']; ring
      _ ≤ (cayleyCycle hn).glSDP := hgl_ge
  · calc (cayleyCycle hn).glSDP ≤ 9 / (2 * (n : ℝ)) := hgl_le
      _ = (9 / 16) * (n : ℝ) * (8 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']; ring
      _ ≤ (9 / 16) * (n : ℝ) * (cayleyCycle hn).lambda2 :=
          mul_le_mul_of_nonneg_left hlam2_ge (by positivity)

end Cycles

/-! ### 3. Discrete Tori (`T_{r,k}`) and Specialization at `r = 5` -/

section DiscreteTori

/-- Generator multiset $\{\pm e_1, \ldots, \pm e_k\}$ of degree `2 * k` for the discrete torus
$T_{r,k} = \mathrm{Cay}((\mathbb{Z}_r)^k, \{\pm e_1, \ldots, \pm e_k\})$. -/
def torusMultiset (r k : ℕ) : Multiset (Fin k → ZMod r) :=
  (Finset.univ : Finset (Fin k)).val.bind fun i ↦
    Pi.single i (1 : ZMod r) ::ₘ Pi.single i (-1 : ZMod r) ::ₘ 0

/-- Definitional unfolding of `torusMultiset`. -/
theorem torusMultiset_def (r k : ℕ) :
    torusMultiset r k = (Finset.univ : Finset (Fin k)).val.bind fun i ↦
      Pi.single i (1 : ZMod r) ::ₘ Pi.single i (-1 : ZMod r) ::ₘ 0 :=
  by rfl

private lemma torusMultiset_eq_boxMultiset (r k : ℕ) :
    torusMultiset r k = boxMultiset k (cayleyCycleMultiset r) := by
  rw [torusMultiset_def, boxMultiset_def, cayleyCycleMultiset_def]
  exact Multiset.bind_congr fun i _ ↦ by simp

/-- The discrete torus generator multiset `torusMultiset r k` has cardinality (degree) `2 * k`. -/
@[simp, grind =]
theorem card_torusMultiset (r k : ℕ) : (torusMultiset r k).card = 2 * k := by
  rw [torusMultiset_eq_boxMultiset, card_boxMultiset, card_cayleyCycleMultiset]
  ring

/-- For `3 ≤ r` and `[NeZero k]`, `torusMultiset r k` is a valid primal Cayley multiset. -/
theorem isValidCayleyMultiset_torusMultiset {r : ℕ} (hr : 3 ≤ r)
    (k : ℕ) [NeZero k] : IsValidCayleyMultiset (torusMultiset r k) := by
  rw [torusMultiset_eq_boxMultiset]
  exact isValidCayleyMultiset_boxMultiset k (isValidCayleyMultiset_cayleyCycleMultiset hr)

/-- The discrete torus Cayley multigraph $T_{r,k} = \mathrm{Cay}((\mathbb{Z}_r)^k,
\{\pm e_1, \ldots, \pm e_k\})$ for `3 ≤ r` and `k ≥ 1`. -/
noncomputable def torusCayley {r : ℕ} [NeZero r] (hr : 3 ≤ r) (k : ℕ) [NeZero k] :
    RegularMultigraph (Fin k → ZMod r) :=
  (isValidCayleyMultiset_torusMultiset hr k).cayley

/-- Definitional unfolding of `torusCayley`. -/
theorem torusCayley_def {r : ℕ} [NeZero r] (hr : 3 ≤ r) (k : ℕ) [NeZero k] :
    torusCayley hr k = (isValidCayleyMultiset_torusMultiset hr k).cayley :=
  by rfl

/-- The regularity degree of `torusCayley hr k` equals `2 * k`. -/
@[simp, grind =]
theorem degree_torusCayley {r : ℕ} [NeZero r] (hr : 3 ≤ r) (k : ℕ) [NeZero k] :
    (torusCayley hr k).degree = 2 * k := by
  rw [torusCayley_def, IsValidCayleyMultiset.degree_cayley, card_torusMultiset]

/-- The discrete torus `torusCayley hr k` equals the `k`-fold Cartesian box power of the
$r$-cycle `cayleyCycle hr`. -/
theorem torusCayley_eq_boxPower {r : ℕ} [NeZero r] (hr : 3 ≤ r) (k : ℕ) [NeZero k] :
    torusCayley hr k = (cayleyCycle hr).boxPower k := by
  rw [torusCayley_def, cayleyCycle_def]
  have h2 : (isValidCayleyMultiset_torusMultiset hr k).cayley =
      (isValidCayleyMultiset_boxMultiset k (isValidCayleyMultiset_cayleyCycleMultiset hr)).cayley :=
    by simp only [IsValidCayleyMultiset.cayley_def, torusMultiset_eq_boxMultiset]
  rw [h2]
  exact cayley_boxMultiset_eq_boxPower k (isValidCayleyMultiset_cayleyCycleMultiset hr)

/-- Every discrete torus `torusCayley hr k` (`3 ≤ r`, `k ≥ 1`) is walk-connected. -/
theorem isConnected_torusCayley {r : ℕ} [NeZero r] (hr : 3 ≤ r) (k : ℕ) [NeZero k] :
    (torusCayley hr k).IsConnected := by
  rw [torusCayley_eq_boxPower, RegularMultigraph.isConnected_boxPower]
  exact isConnected_cayleyCycle hr

/-- Spectral gap of the discrete torus:
$\lambda_2(T_{r,k}) = (1 - \cos(2\pi / r)) / k$. -/
theorem lambda2_torusCayley {r : ℕ} [NeZero r] (hr : 3 ≤ r) (k : ℕ) [NeZero k] :
    (torusCayley hr k).lambda2 = (1 - Real.cos (2 * Real.pi / (r : ℝ))) / (k : ℝ) := by
  have : Nontrivial (ZMod r) := (isValidCayleyMultiset_cayleyCycleMultiset hr).nontrivial
  rw [torusCayley_eq_boxPower, RegularMultigraph.lambda2_boxPower, lambda2_cayleyCycle hr]

/-- Coordinate interval cut
$\{x \in (\mathbb{Z}_r)^k : x_0 \in \{0, \ldots, \lfloor r/2 \rfloor - 1\}\}$ on the discrete
torus. -/
def torusIntervalCut (r k : ℕ) [NeZero k] : Set (Fin k → ZMod r) :=
  {x : Fin k → ZMod r | (x 0).val < r / 2}

/-- Membership characterization for `torusIntervalCut`. -/
@[simp, grind =]
theorem mem_torusIntervalCut_iff {r k : ℕ} [NeZero k] (x : Fin k → ZMod r) :
    x ∈ torusIntervalCut r k ↔ (x 0).val < r / 2 :=
  by rfl

private lemma isNontrivialCut_dictator {V : Type*} (k : ℕ) [NeZero k] {B : Set V}
    (hB : IsNontrivialCut B) : IsNontrivialCut {x : Fin k → V | x 0 ∈ B} := by
  obtain ⟨b₀, hb₀⟩ := hB.1
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : V, b₁ ∉ B := by
    by_contra! hall; exact hB.2 (Set.eq_univ_of_forall hall)
  refine ⟨⟨fun _ ↦ b₀, hb₀⟩, fun hu ↦ hb₁ ?_⟩
  have hmem : (fun _ : Fin k ↦ b₁) ∈ {x : Fin k → V | x 0 ∈ B} := hu ▸ Set.mem_univ _
  exact hmem

private lemma card_fin_fun_split {α : Type*} [Fintype α] {k : ℕ} (j : Fin k) :
    Fintype.card (Fin k → α) = Fintype.card α * Fintype.card ({i : Fin k // i ≠ j} → α) := by
  rw [← Fintype.card_prod]; exact Fintype.card_congr (Equiv.piSplitAt j fun _ ↦ α)

private lemma sum_eval_fin_coord {α : Type*} [Fintype α] {k : ℕ} (j : Fin k) (g : α → ℝ) :
    (∑ x : Fin k → α, g (x j)) =
      (Fintype.card ({i : Fin k // i ≠ j} → α) : ℝ) * ∑ u : α, g u := by
  let e := Equiv.piSplitAt j (fun _ ↦ α)
  have he : ∀ u w, e.symm (u, w) j = u := fun u w ↦ by simp [e, Equiv.piSplitAt]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]

private lemma cutDenominator_dictator {V : Type*} [Fintype V] (k : ℕ) [NeZero k] (B : Set V) :
    cutDenominator {x : Fin k → V | x 0 ∈ B} = cutDenominator B := by
  classical
  by_cases hV : Nonempty V
  · have hV0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hW0 : (Fintype.card ({j : Fin k // j ≠ 0} → V) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmet : cutMetric {x : Fin k → V | x 0 ∈ B} =
        fun x y : Fin k → V ↦ cutMetric B (x 0) (y 0) := by
      ext x y; by_cases hx : x 0 ∈ B <;> by_cases hy : y 0 ∈ B <;> simp [cutMetric_apply, hx, hy]
    rw [cutDenominator_eq_metricDenominator_cutMetric,
      cutDenominator_eq_metricDenominator_cutMetric, metricDenominator_def, metricDenominator_def,
      hmet]
    simp_rw [sum_eval_fin_coord (0 : Fin k)]
    rw [← Finset.mul_sum, sum_eval_fin_coord (0 : Fin k) (fun u ↦ ∑ v : V, cutMetric B u v),
      card_fin_fun_split (0 : Fin k)]
    push_cast; field_simp
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (Fin k → V) := ⟨fun x ↦ isEmptyElim (x 0)⟩
    simp [cutDenominator_def, Fintype.card_eq_zero]

private lemma cutNumerator_boxPower_dictator {V : Type*} [Fintype V] (H : RegularMultigraph V)
    (k : ℕ) [NeZero k] (B : Set V) :
    (H.boxPower k).cutNumerator {x : Fin k → V | x 0 ∈ B} = H.cutNumerator B / (k : ℝ) := by
  classical
  by_cases hV : Nonempty V
  · have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hV0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hW0 : (Fintype.card ({j : Fin k // j ≠ 0} → V) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hd0 : (H.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.degree_pos.ne'
    have hmet : cutMetric {x : Fin k → V | x 0 ∈ B} =
        fun x y : Fin k → V ↦ cutMetric B (x 0) (y 0) := by
      ext x y; by_cases hx : x 0 ∈ B <;> by_cases hy : y 0 ∈ B <;> simp [cutMetric_apply, hx, hy]
    rw [RegularMultigraph.cutNumerator_eq_metricNumerator_cutMetric,
      RegularMultigraph.cutNumerator_eq_metricNumerator_cutMetric,
      RegularMultigraph.metricNumerator_def, RegularMultigraph.metricNumerator_def,
      RegularMultigraph.degree_boxPower]
    have hpt : ∀ x y : Fin k → V, ((H.boxPower k).edgeMult x y : ℝ) *
          cutMetric {x : Fin k → V | x 0 ∈ B} x y =
        if (∀ j : Fin k, j ≠ 0 → x j = y j) then
          (H.edgeMult (x 0) (y 0) : ℝ) * cutMetric B (x 0) (y 0) else 0 := fun x y ↦ by
      rw [hmet, RegularMultigraph.edgeMult_boxPower, Nat.cast_sum]
      have hbox : (∑ i : Fin k, ((if ∀ j : Fin k, j ≠ i → x j = y j then
          H.edgeMult (x i) (y i) else 0 : ℕ) : ℝ)) = ∑ i : Fin k,
          if ∀ j : Fin k, j ≠ i → x j = y j then (H.edgeMult (x i) (y i) : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      rw [hbox, Finset.sum_mul, Finset.sum_eq_single (0 : Fin k)]
      · split_ifs <;> simp
      · intro i _ hi
        by_cases hagree : ∀ j : Fin k, j ≠ i → x j = y j
        · simp [hagree 0 hi.symm, cutMetric_apply]
        · simp [hagree]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    have hinner : ∀ x : Fin k → V, (∑ y : Fin k → V,
          if (∀ j : Fin k, j ≠ 0 → x j = y j) then
            (H.edgeMult (x 0) (y 0) : ℝ) * cutMetric B (x 0) (y 0) else 0) =
        ∑ v : V, (H.edgeMult (x 0) v : ℝ) * cutMetric B (x 0) v := fun x ↦ by
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun (v : V) _ ↦ Function.update x 0 v)
        (fun v _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun j hj ↦ (Function.update_of_ne hj v x).symm⟩)
        (fun v₁ _ v₂ _ h ↦ by simpa using congr_fun h 0)
        (fun y hy ↦ ⟨y 0, Finset.mem_univ _, by
          ext j; by_cases hj : j = 0
          · subst hj; simp
          · rw [Function.update_of_ne hj, (Finset.mem_filter.mp hy).2 j hj]⟩)
        (fun v _ ↦ by rw [Function.update_self])).symm
    simp_rw [hpt, hinner]
    rw [sum_eval_fin_coord (0 : Fin k) (fun u ↦ ∑ v : V, (H.edgeMult u v : ℝ) * cutMetric B u v),
      card_fin_fun_split (0 : Fin k)]
    push_cast; field_simp
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (Fin k → V) := ⟨fun x ↦ isEmptyElim (x 0)⟩
    simp [RegularMultigraph.cutNumerator_def, Fintype.card_eq_zero]

/-- The coordinate interval cut `torusIntervalCut r k` is nontrivial for `3 ≤ r` and `k ≥ 1`. -/
theorem isNontrivialCut_torusIntervalCut {r : ℕ} (hr : 3 ≤ r) (k : ℕ) [NeZero k] :
    IsNontrivialCut (torusIntervalCut r k) := by
  rw [show torusIntervalCut r k = {x : Fin k → ZMod r | x 0 ∈ halfCircleZMod r} by
    ext x; simp [torusIntervalCut, mem_halfCircleZMod_iff]]
  exact isNontrivialCut_dictator k (isNontrivialCut_halfCircleZMod (by omega))

/-- Exact cut sparsity of the coordinate interval cut `torusIntervalCut r k` in `torusCayley hr k`:
$\psi_{T_{r,k}}(A) = \frac{r}{k \cdot \lfloor r/2 \rfloor (r - \lfloor r/2 \rfloor)}$. -/
theorem cutSparsity_torusIntervalCut {r : ℕ} [NeZero r] (hr : 3 ≤ r) (k : ℕ) [NeZero k] :
    (torusCayley hr k).cutSparsity (torusIntervalCut r k) =
      (r : ℝ) / ((k : ℝ) * ((r / 2 : ℕ) : ℝ) * ((r - r / 2 : ℕ) : ℝ)) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < ((r / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < ((r - r / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcut : torusIntervalCut r k = {x : Fin k → ZMod r | x 0 ∈ halfCircleZMod r} := by
    ext x; simp [torusIntervalCut, mem_halfCircleZMod_iff]
  rw [RegularMultigraph.cutSparsity_def, torusCayley_eq_boxPower, hcut,
    cutNumerator_boxPower_dictator, cutDenominator_dictator,
    cutNumerator_cayleyCycle_halfCircleZMod hr, cutDenominator_halfCircleZMod (by omega)]
  field_simp

/-- Upper bound on the uniform sparsest cut of the discrete torus:
$\psi(T_{r,k}) \le \frac{r}{k \cdot \lfloor r/2 \rfloor (r - \lfloor r/2 \rfloor)}$. -/
theorem sparsestCut_torusCayley_le {r : ℕ} [NeZero r] (hr : 3 ≤ r) (k : ℕ) [NeZero k] :
    (torusCayley hr k).sparsestCut ≤
      (r : ℝ) / ((k : ℝ) * ((r / 2 : ℕ) : ℝ) * ((r - r / 2 : ℕ) : ℝ)) := by
  rw [← cutSparsity_torusIntervalCut hr k]
  exact (torusCayley hr k).sparsestCut_le_cutSparsity (isNontrivialCut_torusIntervalCut hr k)

/-- Constant-in-`k` Goemans–Linial integrality-gap upper bound on the discrete torus `T_{r,k}`:
$\frac{\psi(T_{r,k})}{\mathrm{GL}(T_{r,k})} \le
\frac{r}{\lfloor r/2 \rfloor (r - \lfloor r/2 \rfloor)(1 - \cos(2\pi/r))}$. -/
theorem integrality_gap_torusCayley_le {r : ℕ} [NeZero r] (hr : 3 ≤ r) (k : ℕ) [NeZero k] :
    (torusCayley hr k).sparsestCut / (torusCayley hr k).glSDP ≤
      (r : ℝ) / (((r / 2 : ℕ) : ℝ) * ((r - r / 2 : ℕ) : ℝ) *
        (1 - Real.cos (2 * Real.pi / (r : ℝ)))) := by
  have : Nontrivial (Fin k → ZMod r) := (isValidCayleyMultiset_torusMultiset hr k).nontrivial
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hlam_pos : 0 < (torusCayley hr k).lambda2 :=
    ((torusCayley hr k).lambda2_pos_iff_isConnected).mpr (isConnected_torusCayley hr k)
  have hgl_ge : (torusCayley hr k).lambda2 ≤ (torusCayley hr k).glSDP :=
    (torusCayley hr k).lambda2_le_glSDP
  have hcut_nn : 0 ≤ (torusCayley hr k).sparsestCut := (torusCayley hr k).sparsestCut_nonneg
  have hdiv1 : (torusCayley hr k).sparsestCut / (torusCayley hr k).glSDP ≤
      (torusCayley hr k).sparsestCut / (torusCayley hr k).lambda2 :=
    div_le_div_of_nonneg_left hcut_nn hlam_pos hgl_ge
  have hdiv2 : (torusCayley hr k).sparsestCut / (torusCayley hr k).lambda2 ≤
      ((r : ℝ) / ((k : ℝ) * ((r / 2 : ℕ) : ℝ) * ((r - r / 2 : ℕ) : ℝ))) /
        ((1 - Real.cos (2 * Real.pi / (r : ℝ))) / (k : ℝ)) := by
    rw [← lambda2_torusCayley hr k]
    exact div_le_div_of_nonneg_right (sparsestCut_torusCayley_le hr k) hlam_pos.le
  have hrhs : ((r : ℝ) / ((k : ℝ) * ((r / 2 : ℕ) : ℝ) * ((r - r / 2 : ℕ) : ℝ))) /
      ((1 - Real.cos (2 * Real.pi / (r : ℝ))) / (k : ℝ)) =
      (r : ℝ) / (((r / 2 : ℕ) : ℝ) * ((r - r / 2 : ℕ) : ℝ) *
        (1 - Real.cos (2 * Real.pi / (r : ℝ)))) := by
    field_simp
  exact hdiv1.trans (hdiv2.trans_eq hrhs)

/-- Exact value `cos (2π / 5) = (√5 - 1) / 4`. -/
theorem cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h2θ : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h2θ, Real.cos_two_mul, Real.cos_pi_div_five]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linarith

/-- Exact value `1 - cos (2π / 5) = (5 - √5) / 4`. -/
theorem one_sub_cos_two_pi_div_five :
    1 - Real.cos (2 * Real.pi / 5) = (5 - Real.sqrt 5) / 4 := by
  rw [cos_two_pi_div_five]
  ring

/-- Explicit `r = 5` discrete-torus Goemans–Linial integrality-gap upper bound:
$\psi(T_{5,k}) / \mathrm{GL}(T_{5,k}) \le (5 + \sqrt{5}) / 6$ for every `k ≥ 1`. -/
theorem integrality_gap_torusCayley_five_le (k : ℕ) [NeZero k] :
    (torusCayley (by decide : 3 ≤ 5) k).sparsestCut /
      (torusCayley (by decide : 3 ≤ 5) k).glSDP ≤ (5 + Real.sqrt 5) / 6 := by
  have h := integrality_gap_torusCayley_le (by decide : 3 ≤ 5) k
  have hval : ((5 : ℕ) : ℝ) / (((5 / 2 : ℕ) : ℝ) * ((5 - 5 / 2 : ℕ) : ℝ) *
      (1 - Real.cos (2 * Real.pi / ((5 : ℕ) : ℝ)))) = (5 + Real.sqrt 5) / 6 := by
    norm_num only [Nat.reduceDiv, Nat.reduceSub]
    rw [one_sub_cos_two_pi_div_five]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < 5 - Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
    field_simp
    nlinarith
  exact h.trans_eq hval

end DiscreteTori

end Papers.arxiv_2609_05368
