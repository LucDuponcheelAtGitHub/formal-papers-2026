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
public import Papers.arxiv_2604_13402.HalfIntersection
public import Papers.arxiv_2604_13402.OddAndOnePoint
public import Papers.arxiv_2604_13402.EvenCase
public import PaperLib.Combinatorics.Additive.HarperIsoperimetry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concluding Remarks: Open Conjectures, Separating Examples, and Joint Non-Vacuity

This module formalizes the concluding remarks from Zixuan Xu's
*Affine Subspace Statistics in the Hypercube* (`arXiv:2604.13402v1`), together with joint
non-vacuity checks across all main theorems of the paper. All results are proved under the
standard Lean axioms.

## Main declarations

- `ConjectureFlatSEven`, `conjectureFlatSEven_def`, `conjectureFlatSEven_iff_error_bound`,
  `conjectureFlatSEven_iff_upper_bound`: Conjecture 5.1 asserting
  $\lambda^*(d, s) = (1 + o_d(1)) c(d, k)$ as $d \to \infty$ for fixed $k \ge 1$ and
  $s = j \cdot 2^k$ with $j$ odd.
- `ConjectureFlatSOne`, `conjectureFlatSOne_def`, `conjectureFlatSOne_iff_o_one`,
  `flatLimit_one_bounds`: Conjecture 5.2 asserting $\lambda^*(d, 1) = (1 + o_d(1)) e^{-1}$,
  along with the unconditional sandwich $0.2887 < \lambda^*(d, 1) \le 1/2$ for all $d \ge 1$.
- `thirdLayerSet`, `thirdResidueCount`, `thirdLayerMajority`,
  `two_thirds_le_subcubeLimit_thirdLayerMajority`,
  `flatLimit_lt_subcubeLimit_thirdLayerMajority`: the every-third-layer construction in $Q_n$
  yielding $\lambda(d, s) \ge 2/3$ for the majority parity value
  $s \in \{\lfloor 2^d / 3 \rfloor, \lceil 2^d / 3 \rceil\}$ and strict separation
  $\lambda^*(d, s) \le 1/2 < 2/3 \le \lambda(d, s)$ for all $d \ge 1$.
- `f2TwoProjMap`, `f2TwoProjSet`, `one_sub_three_pow_le_subcubeLimit`,
  `flatLimit_lt_subcubeLimit_two_pow_sub_two`: the random $\mathbb{F}_2^2$-projection
  construction yielding $\lambda(d, 2^{d-2}) \ge 1 - 3^{1-d}$ for all $d \ge 2$ and strict
  separation $\lambda^*(d, 2^{d-2}) < 1 - 3^{1-d} \le \lambda(d, 2^{d-2})$.
- `nonvacuity_halfIntersection_d4`, `nonvacuity_evenCase_d3_s2`, `nonvacuity_evenCase_d4_s6`,
  `nonvacuity_oddAndOnePoint_d4`, `nonvacuity_thirdLayer_d3_and_d4`, `nonvacuity_f2TwoProj_d4`:
  concrete non-degenerate parameter instantiations verifying joint satisfiability of hypotheses.

## Source correspondence

- Zixuan Xu, *Affine Subspace Statistics in the Hypercube*, `arXiv:2604.13402v1`:
  - Section 5.1: open conjectures for
    even $s$ and $s = 1$, and unconditional bounds on $\lambda^*(d, 1)$.
  - Section 5.2: separating constructions comparing $\lambda^*(d, s)$ and $\lambda(d, s)$ via
    every-third-layer sets and random linear projections to $\mathbb{F}_2^2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13402

open Filter
open scoped Topology BigOperators

private lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma flatRankLimit_pos (d k : ℕ) : 0 < flatRankLimit d k := by
  rw [flatRankLimit_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hi_lt : i < d := by have := Finset.mem_range.mp hi; omega
  have hpow_lt : (2 : ℝ) ^ ((i : ℤ) - (d : ℤ)) < 1 :=
    zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  linarith

section OpenConjectures

/-- **Conjecture 5.1**: For every fixed `k ≥ 1`, as `d → ∞`,
`flatLimit d s = (1 + o_d(1)) * flatRankLimit d k` uniformly over all `s = j * 2 ^ k ≤ 2 ^ d`
with `Odd j`. -/
def ConjectureFlatSEven : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d s j : ℕ, D ≤ d → k ≤ d →
    Odd j → s = j * 2 ^ k → s ≤ 2 ^ d →
    |flatLimit d s - flatRankLimit d k| ≤ ε * flatRankLimit d k

/-- Definitional expansion of `ConjectureFlatSEven`. -/
lemma conjectureFlatSEven_def :
    ConjectureFlatSEven ↔
      ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d s j : ℕ, D ≤ d → k ≤ d →
        Odd j → s = j * 2 ^ k → s ≤ 2 ^ d →
        |flatLimit d s - flatRankLimit d k| ≤ ε * flatRankLimit d k :=
  Iff.rfl

/-- Equivalent `o_d(1)` error-function formulation of `ConjectureFlatSEven`. -/
theorem conjectureFlatSEven_iff_error_bound :
    ConjectureFlatSEven ↔
      ∀ k : ℕ, 1 ≤ k → ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
        ∀ d s j : ℕ, k ≤ d → Odd j → s = j * 2 ^ k → s ≤ 2 ^ d →
          |flatLimit d s - flatRankLimit d k| ≤ r d * flatRankLimit d k := by
  classical
  constructor
  · intro hConj k hk
    let err : ℕ → ℝ := fun d ↦
      if hkd : k ≤ d then
        ((Finset.range (2 ^ d + 1)).filter
            (fun s ↦ ∃ j : ℕ, Odd j ∧ s = j * 2 ^ k)).sup'
          ⟨2 ^ k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
            have hpow : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hkd
            omega), 1, odd_one, (one_mul _).symm⟩⟩
          (fun s ↦ |flatLimit d s - flatRankLimit d k| / flatRankLimit d k)
      else 0
    refine ⟨err, ?_, ?_⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨D, hD⟩ := hConj k hk (ε / 2) (by linarith)
      refine ⟨max D k, fun d hd ↦ ?_⟩
      have hdD : D ≤ d := (le_max_left D k).trans hd
      have hdk : k ≤ d := (le_max_right D k).trans hd
      have herr_nn : 0 ≤ err d := by
        simp only [err, hdk, ↓reduceDIte]
        have hmem : 2 ^ k ∈ (Finset.range (2 ^ d + 1)).filter
            (fun s ↦ ∃ j : ℕ, Odd j ∧ s = j * 2 ^ k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
            have hpow : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hdk
            omega), 1, odd_one, (one_mul _).symm⟩
        exact le_trans (div_nonneg (abs_nonneg _) (flatRankLimit_pos d k).le)
          (Finset.le_sup'
            (fun s ↦ |flatLimit d s - flatRankLimit d k| / flatRankLimit d k) hmem)
      have herr_le : err d ≤ ε / 2 := by
        simp only [err, hdk, ↓reduceDIte]
        refine Finset.sup'_le _ _ fun s hs ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hs
        obtain ⟨hs_lt, j, hj, hs_eq⟩ := hs
        exact (div_le_iff₀ (flatRankLimit_pos d k)).mpr
          (hD d s j hdD hdk hj hs_eq (by omega))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn]
      linarith
    · intro d s j hkd hj hs_eq hsd
      simp only [err, hkd, ↓reduceDIte]
      have hmem : s ∈ (Finset.range (2 ^ d + 1)).filter
          (fun s ↦ ∃ j : ℕ, Odd j ∧ s = j * 2 ^ k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), j, hj, hs_eq⟩
      have hsup := Finset.le_sup'
        (fun s ↦ |flatLimit d s - flatRankLimit d k| / flatRankLimit d k) hmem
      exact (div_le_iff₀ (flatRankLimit_pos d k)).mp hsup
  · intro hErr k hk ε hε
    obtain ⟨r, hr_lim, hr_bd⟩ := hErr k hk
    obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp hr_lim) ε hε
    refine ⟨D, fun d s j hdD hkd hj hs_eq hsd ↦ ?_⟩
    have hrd : r d ≤ ε := by
      have hdist := hD d hdD
      rw [Real.dist_eq, sub_zero, abs_lt] at hdist
      exact hdist.2.le
    exact (hr_bd d s j hkd hj hs_eq hsd).trans
      (mul_le_mul_of_nonneg_right hrd (flatRankLimit_pos d k).le)

/-- Since `flatRankLimit d k ≤ flatLimit d s` holds unconditionally, `ConjectureFlatSEven` is
equivalent to the asymptotic upper bound `flatLimit d s ≤ (1 + ε) * flatRankLimit d k`. -/
theorem conjectureFlatSEven_iff_upper_bound :
    ConjectureFlatSEven ↔
      ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d s j : ℕ, D ≤ d → k ≤ d →
        Odd j → s = j * 2 ^ k → s ≤ 2 ^ d →
        flatLimit d s ≤ (1 + ε) * flatRankLimit d k := by
  constructor
  · intro hConj k hk ε hε
    obtain ⟨D, hD⟩ := hConj k hk ε hε
    refine ⟨D, fun d s j hdD hkd hj hs_eq hsd ↦ ?_⟩
    have hlb : flatRankLimit d k ≤ flatLimit d s := flatRankLimit_le_flatLimit hkd hs_eq hsd
    have habs := hD d s j hdD hkd hj hs_eq hsd
    rw [abs_of_nonneg (sub_nonneg.mpr hlb)] at habs
    linarith
  · intro hUb k hk ε hε
    obtain ⟨D, hD⟩ := hUb k hk ε hε
    refine ⟨D, fun d s j hdD hkd hj hs_eq hsd ↦ ?_⟩
    have hlb : flatRankLimit d k ≤ flatLimit d s := flatRankLimit_le_flatLimit hkd hs_eq hsd
    have hub := hD d s j hdD hkd hj hs_eq hsd
    rw [abs_of_nonneg (sub_nonneg.mpr hlb)]
    linarith

/-- **Conjecture 5.2**: `flatLimit d 1 → (Real.exp 1)⁻¹` as `d → ∞`.
-/
def ConjectureFlatSOne : Prop :=
  Tendsto (fun d : ℕ ↦ flatLimit d 1) atTop (𝓝 (Real.exp 1)⁻¹)

/-- Definitional expansion of `ConjectureFlatSOne`. -/
lemma conjectureFlatSOne_def :
    ConjectureFlatSOne ↔ Tendsto (fun d : ℕ ↦ flatLimit d 1) atTop (𝓝 (Real.exp 1)⁻¹) :=
  Iff.rfl

/-- Equivalent `1 + o_d(1)` multiplicative error formulation of `ConjectureFlatSOne`. -/
theorem conjectureFlatSOne_iff_o_one :
    ConjectureFlatSOne ↔
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
        ∀ d : ℕ, flatLimit d 1 = (1 + r d) * (Real.exp 1)⁻¹ := by
  constructor
  · intro hTend
    refine ⟨fun d ↦ flatLimit d 1 * Real.exp 1 - 1, ?_, fun d ↦ ?_⟩
    · have hmul : Tendsto (fun d ↦ flatLimit d 1 * Real.exp 1) atTop
          (𝓝 ((Real.exp 1)⁻¹ * Real.exp 1)) :=
        hTend.mul tendsto_const_nhds
      rw [inv_mul_cancel₀ (Real.exp_ne_zero 1)] at hmul
      simpa using hmul.sub (tendsto_const_nhds (x := (1 : ℝ)))
    · field_simp [Real.exp_ne_zero 1]
      ring
  · rintro ⟨r, hr, hEq⟩
    have hlim : Tendsto (fun d : ℕ ↦ (1 + r d) * (Real.exp 1)⁻¹) atTop
        (𝓝 ((1 + 0) * (Real.exp 1)⁻¹)) :=
      (tendsto_const_nhds.add hr).mul tendsto_const_nhds
    simp only [add_zero, one_mul] at hlim
    exact hlim.congr (fun d ↦ (hEq d).symm)

/-- Unconditional two-sided bounds on `flatLimit d 1`: for every `d ≥ 1`,
`0.2887 < flatLimit d 1 ≤ 1 / 2`. -/
theorem flatLimit_one_bounds {d : ℕ} (hd : 1 ≤ d) :
    (0.2887 : ℝ) < flatLimit d 1 ∧ flatLimit d 1 ≤ 1 / 2 := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hlb : (0.2887 : ℝ) < flatLimit d 1 :=
    (qBinomConst_two_inv_bounds.1.trans (qBinomConst_two_inv_lt_flatRankLimit_zero d)).trans_le
      (flatLimit_odd_ge h1)
  exact ⟨hlb, flatLimit_le_half_of_odd hd odd_one⟩

/-- Exact boundary value `flatLimit d 0 = 1`. -/
theorem flatLimit_zero_eq_one (d : ℕ) : flatLimit d 0 = 1 := by
  refine le_antisymm (flatLimit_le_one d 0) ?_
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_maxFlatStat d 0) ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  have hstat : flatStat n d 0 (∅ : Finset (F2Vec n)) = 1 := by
    classical
    rw [flatStat_eq_div]
    have hfilt :
        (affFinset n d).filter (fun Q ↦ ((∅ : Finset (F2Vec n)).filter (· ∈ Q)).card = 0) =
          affFinset n d := by
      ext Q
      simp
    have hpos : (0 : ℝ) < (affFinset n d).card := Nat.cast_pos.mpr (card_affFinset_pos hn)
    rw [hfilt, div_self hpos.ne']
  rw [← hstat]
  exact flatStat_le_maxFlatStat n d 0 ∅

/-- Exact boundary value `flatLimit d (2 ^ d) = 1`. -/
theorem flatLimit_two_pow_eq_one (d : ℕ) : flatLimit d (2 ^ d) = 1 := by
  have h := flatLimit_compl (d := d) (s := 0) (Nat.zero_le (2 ^ d))
  simpa [Nat.sub_zero, flatLimit_zero_eq_one d] using h

end OpenConjectures

section EveryThirdLayerSeparation

/-- The `r`-mod-`3` Hamming-weight layer of `F2Vec n` (every third layer when `r < 3`). -/
def thirdLayerSet (n r : ℕ) : Finset (F2Vec n) :=
  Finset.univ.filter (fun x : F2Vec n ↦ ZMod.hammingWeight x % 3 = r)

/-- Definitional expansion of `thirdLayerSet`. -/
lemma thirdLayerSet_def (n r : ℕ) :
    thirdLayerSet n r = Finset.univ.filter (fun x : F2Vec n ↦ ZMod.hammingWeight x % 3 = r) := by
  rfl

/-- Membership characterization for `thirdLayerSet`. -/
@[simp, grind =]
lemma mem_thirdLayerSet {n r : ℕ} {x : F2Vec n} :
    x ∈ thirdLayerSet n r ↔ ZMod.hammingWeight x % 3 = r := by
  simp [thirdLayerSet_def]

/-- Sum of binomial coefficients `d.choose j` over `j ≡ t (mod 3)`. -/
def thirdResidueCount (d t : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (d + 1)).filter (fun j ↦ j % 3 = t), d.choose j

/-- Definitional expansion of `thirdResidueCount`. -/
lemma thirdResidueCount_def (d t : ℕ) :
    thirdResidueCount d t =
      ∑ j ∈ (Finset.range (d + 1)).filter (fun j ↦ j % 3 = t), d.choose j := by
  rfl

/-- The majority intersection cardinality in `{⌊2 ^ d / 3⌋, ⌈2 ^ d / 3⌉}` achieved by two of the
three residue classes of `thirdLayerSet` on every `d`-subcube: `⌊2 ^ d / 3⌋` when `d` is even,
and `⌈2 ^ d / 3⌉ = (2 ^ d + 2) / 3` when `d` is odd. -/
def thirdLayerMajority (d : ℕ) : ℕ :=
  if d % 2 = 0 then 2 ^ d / 3 else (2 ^ d + 2) / 3

/-- Definitional expansion of `thirdLayerMajority`. -/
lemma thirdLayerMajority_def (d : ℕ) :
    thirdLayerMajority d = if d % 2 = 0 then 2 ^ d / 3 else (2 ^ d + 2) / 3 := by
  rfl

/-- `thirdLayerMajority d` lies in `{2 ^ d / 3, (2 ^ d + 2) / 3}` (`{⌊2^d/3⌋, ⌈2^d/3⌉}`). -/
theorem thirdLayerMajority_eq_floor_or_ceil (d : ℕ) :
    thirdLayerMajority d = 2 ^ d / 3 ∨ thirdLayerMajority d = (2 ^ d + 2) / 3 := by
  rw [thirdLayerMajority_def]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- When `d` is even, `thirdLayerMajority d = ⌊(2 : ℝ) ^ d / 3⌋₊`. -/
theorem thirdLayerMajority_eq_natFloor_of_even {d : ℕ} (hd : Even d) :
    thirdLayerMajority d = Nat.floor ((2 : ℝ) ^ d / 3) := by
  have hd0 : d % 2 = 0 := Nat.even_iff.mp hd
  rw [thirdLayerMajority_def, ite_eq_left_iff.mpr fun h ↦ absurd hd0 h]
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  have hle_nat : 3 * (2 ^ d / 3) ≤ 2 ^ d := Nat.mul_div_le (2 ^ d) 3
  have hlt_nat : 2 ^ d < 3 * (2 ^ d / 3 + 1) := Nat.lt_mul_div_succ (2 ^ d) (by decide)
  have hle_r : (3 : ℝ) * ((2 ^ d / 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hle_nat
  have hlt_r : (2 : ℝ) ^ d < (3 : ℝ) * (((2 ^ d / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast hlt_nat
  exact ⟨by linarith, by linarith⟩

private lemma pow_two_mod_three_of_odd {d : ℕ} (hd : Odd d) : 2 ^ d % 3 = 2 := by
  obtain ⟨m, rfl⟩ := hd
  induction m with
  | zero => decide
  | succ m ihm =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, pow_add, Nat.mul_mod, ihm]
    decide

/-- When `d` is odd, `thirdLayerMajority d = ⌈(2 : ℝ) ^ d / 3⌉₊`. -/
theorem thirdLayerMajority_eq_natCeil_of_odd {d : ℕ} (hd : Odd d) :
    thirdLayerMajority d = Nat.ceil ((2 : ℝ) ^ d / 3) := by
  have hd1 : d % 2 = 1 := Nat.odd_iff.mp hd
  rw [thirdLayerMajority_def, ite_eq_right_iff.mpr fun h ↦ by omega]
  have h2mod : 2 ^ d % 3 = 2 := pow_two_mod_three_of_odd hd
  have hpow_ge : 2 ≤ 2 ^ d := Nat.le_self_pow hd.pos.ne' 2
  have hq_pos : 1 ≤ (2 ^ d + 2) / 3 := by omega
  have hmul3 : 3 * ((2 ^ d + 2) / 3) = 2 ^ d + 1 := by omega
  have hmul3_r : (3 : ℝ) * (((2 ^ d + 2) / 3 : ℕ) : ℝ) = (2 : ℝ) ^ d + 1 := by
    exact_mod_cast hmul3
  symm
  rw [Nat.ceil_eq_iff (by omega : (2 ^ d + 2) / 3 ≠ 0)]
  have hcast1 : ((((2 ^ d + 2) / 3 - 1 : ℕ) : ℝ)) < (2 : ℝ) ^ d / 3 := by
    push_cast [hq_pos]
    linarith
  have hcast2 : (2 : ℝ) ^ d / 3 ≤ (((2 ^ d + 2) / 3 : ℕ) : ℝ) := by linarith
  exact ⟨hcast1, hcast2⟩

private lemma thirdResidueCount_succ (d : ℕ) (t : Fin 3) :
    thirdResidueCount (d + 1) t.1 =
      thirdResidueCount d t.1 + thirdResidueCount d (t + 2).1 := by
  have hrewrite : ∀ m : ℕ, ∀ s : Fin 3,
      thirdResidueCount m s.1 =
        ∑ j ∈ Finset.range (m + 1), if j % 3 = s.1 then m.choose j else 0 := fun m s ↦ by
    rw [thirdResidueCount_def, Finset.sum_filter]
  rw [hrewrite (d + 1) t, hrewrite d t, hrewrite d (t + 2)]
  rw [Finset.sum_range_succ']
  have hzero : (if 0 % 3 = t.1 then (d + 1).choose 0 else 0) =
      if 0 % 3 = t.1 then d.choose 0 else 0 := by simp
  have hstep :
      ∑ k ∈ Finset.range (d + 1),
          (if (k + 1) % 3 = t.1 then (d + 1).choose (k + 1) else 0) =
        (∑ k ∈ Finset.range (d + 1), if (k + 1) % 3 = t.1 then d.choose (k + 1) else 0) +
          ∑ k ∈ Finset.range (d + 1), if (k + 1) % 3 = t.1 then d.choose k else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [Nat.choose_succ_succ, Nat.add_comm]
    · simp
  have hfirst :
      (∑ k ∈ Finset.range (d + 1), if (k + 1) % 3 = t.1 then d.choose (k + 1) else 0) +
          (if 0 % 3 = t.1 then d.choose 0 else 0) =
        ∑ j ∈ Finset.range (d + 1), if j % 3 = t.1 then d.choose j else 0 := by
    have hsplit_succ :
        (∑ j ∈ Finset.range (d + 2), if j % 3 = t.1 then d.choose j else 0) =
          (∑ k ∈ Finset.range (d + 1), if (k + 1) % 3 = t.1 then d.choose (k + 1) else 0) +
            (if 0 % 3 = t.1 then d.choose 0 else 0) :=
      Finset.sum_range_succ' _ (d + 1)
    rw [← hsplit_succ, Finset.sum_range_succ, Nat.choose_succ_self]
    simp
  have hsecond :
      (∑ k ∈ Finset.range (d + 1), if (k + 1) % 3 = t.1 then d.choose k else 0) =
        ∑ k ∈ Finset.range (d + 1), if k % 3 = (t + 2).1 then d.choose k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : (k + 1) % 3 = t.1 ↔ k % 3 = (t + 2).1 := by
      fin_cases t <;> dsimp <;> omega
    simp only [hiff]
  rw [hzero, hstep, hsecond, add_assoc, add_comm
    (∑ k ∈ Finset.range (d + 1), if k % 3 = (t + 2).1 then d.choose k else 0) _, ← add_assoc,
    hfirst]

private lemma thirdResidueCount_pattern (d : ℕ) :
    let m := thirdLayerMajority d
    (d % 6 = 0 → thirdResidueCount d 0 = m + 1 ∧
      thirdResidueCount d 1 = m ∧ thirdResidueCount d 2 = m) ∧
    (d % 6 = 1 → thirdResidueCount d 0 = m ∧
      thirdResidueCount d 1 = m ∧ thirdResidueCount d 2 = m - 1) ∧
    (d % 6 = 2 → thirdResidueCount d 0 = m ∧
      thirdResidueCount d 1 = m + 1 ∧ thirdResidueCount d 2 = m) ∧
    (d % 6 = 3 → thirdResidueCount d 0 = m - 1 ∧
      thirdResidueCount d 1 = m ∧ thirdResidueCount d 2 = m) ∧
    (d % 6 = 4 → thirdResidueCount d 0 = m ∧
      thirdResidueCount d 1 = m ∧ thirdResidueCount d 2 = m + 1) ∧
    (d % 6 = 5 → thirdResidueCount d 0 = m ∧
      thirdResidueCount d 1 = m - 1 ∧ thirdResidueCount d 2 = m) := by
  induction d with
  | zero =>
    have h0 : thirdResidueCount 0 0 = 1 := by decide
    have h1 : thirdResidueCount 0 1 = 0 := by decide
    have h2 : thirdResidueCount 0 2 = 0 := by decide
    have hm : thirdLayerMajority 0 = 0 := by decide
    simp [h0, h1, h2, hm]
  | succ d ih =>
    have hrec0 := thirdResidueCount_succ d 0
    have hrec1 := thirdResidueCount_succ d 1
    have hrec2 := thirdResidueCount_succ d 2
    change thirdResidueCount (d + 1) 0 = thirdResidueCount d 0 + thirdResidueCount d 2 at hrec0
    change thirdResidueCount (d + 1) 1 = thirdResidueCount d 1 + thirdResidueCount d 0 at hrec1
    change thirdResidueCount (d + 1) 2 = thirdResidueCount d 2 + thirdResidueCount d 1 at hrec2
    have hsum : thirdResidueCount d 0 + thirdResidueCount d 1 + thirdResidueCount d 2 = 2 ^ d := by
      have hdisj01 : Disjoint ((Finset.range (d + 1)).filter (fun j ↦ j % 3 = 0))
          ((Finset.range (d + 1)).filter (fun j ↦ j % 3 = 1)) :=
        Finset.disjoint_filter.mpr fun j _ h0 h1 ↦ by omega
      have hdisj012 : Disjoint (((Finset.range (d + 1)).filter (fun j ↦ j % 3 = 0)) ∪
          ((Finset.range (d + 1)).filter (fun j ↦ j % 3 = 1)))
          ((Finset.range (d + 1)).filter (fun j ↦ j % 3 = 2)) :=
        Finset.disjoint_left.mpr fun j hj h2 ↦ by
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hj
          rw [Finset.mem_filter] at h2
          omega
      have hunion : (((Finset.range (d + 1)).filter (fun j ↦ j % 3 = 0)) ∪
          ((Finset.range (d + 1)).filter (fun j ↦ j % 3 = 1))) ∪
          ((Finset.range (d + 1)).filter (fun j ↦ j % 3 = 2)) = Finset.range (d + 1) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        omega
      simp only [thirdResidueCount_def]
      rw [← Finset.sum_union hdisj01, ← Finset.sum_union hdisj012, hunion, Nat.sum_range_choose]
    have hm_even : ∀ h2d : 2 ^ d = 3 * thirdLayerMajority d + 1, d % 2 = 0 →
        thirdLayerMajority (d + 1) = 2 * thirdLayerMajority d + 1 := fun h2d hd2 ↦ by
      rw [thirdLayerMajority_def, ite_eq_right_iff.mpr (by omega), pow_succ', h2d]
      omega
    have hm_odd : ∀ h2d : 2 ^ d = 3 * thirdLayerMajority d - 1, d % 2 = 1 →
        1 ≤ thirdLayerMajority d →
        thirdLayerMajority (d + 1) = 2 * thirdLayerMajority d - 1 := fun h2d hd2 _ ↦ by
      rw [thirdLayerMajority_def, ite_eq_left_iff.mpr (by omega), pow_succ', h2d]
      omega
    have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨ha0, ha1, ha2⟩ := ih.2.2.2.2.2 (by omega)
      have hge : 1 ≤ thirdLayerMajority d := by omega
      have hm := hm_odd (by omega) (by omega) hge
      omega
    · intro h
      obtain ⟨ha0, ha1, ha2⟩ := ih.1 (by omega)
      have hm := hm_even (by omega) (by omega)
      omega
    · intro h
      obtain ⟨ha0, ha1, ha2⟩ := ih.2.1 (by omega)
      have hge : 1 ≤ thirdLayerMajority d := by omega
      have hm := hm_odd (by omega) (by omega) hge
      omega
    · intro h
      obtain ⟨ha0, ha1, ha2⟩ := ih.2.2.1 (by omega)
      have hm := hm_even (by omega) (by omega)
      omega
    · intro h
      obtain ⟨ha0, ha1, ha2⟩ := ih.2.2.2.1 (by omega)
      have hge : 1 ≤ thirdLayerMajority d := by omega
      have hm := hm_odd (by omega) (by omega) hge
      omega
    · intro h
      obtain ⟨ha0, ha1, ha2⟩ := ih.2.2.2.2.1 (by omega)
      have hm := hm_even (by omega) (by omega)
      omega

/-- For every `d : ℕ`, exactly two of the three residue classes `t : Fin 3` satisfy
`thirdResidueCount d t.1 = thirdLayerMajority d`. -/
theorem card_filter_thirdResidueCount_eq_majority (d : ℕ) :
    ((Finset.univ : Finset (Fin 3)).filter
      (fun t ↦ thirdResidueCount d t.1 = thirdLayerMajority d)).card = 2 := by
  have hpat := thirdResidueCount_pattern d
  have hm_eq :
      ((Finset.univ : Finset (Fin 3)).filter
        (fun t ↦ thirdResidueCount d t.1 = thirdLayerMajority d)).card =
        (if thirdResidueCount d 0 = thirdLayerMajority d then 1 else 0) +
          (if thirdResidueCount d 1 = thirdLayerMajority d then 1 else 0) +
          (if thirdResidueCount d 2 = thirdLayerMajority d then 1 else 0) := by
    rw [Finset.card_filter]
    change (∑ t : Fin 3, if thirdResidueCount d t.1 = thirdLayerMajority d then 1 else 0) = _
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hm_eq]
  have hmod6 : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by
    omega
  rcases hmod6 with hd6 | hd6 | hd6 | hd6 | hd6 | hd6
  · obtain ⟨h0, h1, h2⟩ := hpat.1 hd6; simp [h0, h1, h2]
  · obtain ⟨h0, h1, h2⟩ := hpat.2.1 hd6
    have hm_pos : 1 ≤ thirdLayerMajority d := by
      rw [thirdLayerMajority_def, ite_eq_right_iff.mpr (by omega)]
      have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega : d ≠ 0) 2
      omega
    have hne : thirdLayerMajority d - 1 ≠ thirdLayerMajority d := by omega
    simp [h0, h1, h2, hne]
  · obtain ⟨h0, h1, h2⟩ := hpat.2.2.1 hd6; simp [h0, h1, h2]
  · obtain ⟨h0, h1, h2⟩ := hpat.2.2.2.1 hd6
    have hm_pos : 1 ≤ thirdLayerMajority d := by
      rw [thirdLayerMajority_def, ite_eq_right_iff.mpr (by omega)]
      have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega : d ≠ 0) 2
      omega
    have hne : thirdLayerMajority d - 1 ≠ thirdLayerMajority d := by omega
    simp [h0, h1, h2, hne]
  · obtain ⟨h0, h1, h2⟩ := hpat.2.2.2.2.1 hd6; simp [h0, h1, h2]
  · obtain ⟨h0, h1, h2⟩ := hpat.2.2.2.2.2 hd6
    have hm_pos : 1 ≤ thirdLayerMajority d := by
      rw [thirdLayerMajority_def, ite_eq_right_iff.mpr (by omega)]
      have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega : d ≠ 0) 2
      omega
    have hne : thirdLayerMajority d - 1 ≠ thirdLayerMajority d := by omega
    simp [h0, h1, h2, hne]

/-- For every `d ≥ 1`, `thirdLayerMajority d` is odd. -/
theorem odd_thirdLayerMajority {d : ℕ} (hd : 1 ≤ d) : Odd (thirdLayerMajority d) := by
  rw [thirdLayerMajority_def]
  split_ifs with hev
  · obtain ⟨m, hm⟩ : ∃ m, d = 2 * m := ⟨d / 2, by omega⟩
    subst hm
    have hm_pos : 1 ≤ m := by omega
    have h4mod : 2 ^ (2 * m) % 3 = 1 := by
      clear hd hev hm_pos
      induction m with
      | zero => decide
      | succ m ihm =>
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, Nat.mul_mod, ihm]
        decide
    have hpow_pos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ 2 (by decide)
    have heven_pow : 2 ∣ 2 ^ (2 * m) := dvd_pow_self 2 (by omega)
    have hdiv : 2 ^ (2 * m) = 3 * (2 ^ (2 * m) / 3) + 1 := by omega
    have hq_odd : (2 ^ (2 * m) / 3) % 2 = 1 := by omega
    exact Nat.odd_iff.mpr hq_odd
  · have h2mod : 2 ^ d % 3 = 2 := by
      have hd_odd : d % 2 = 1 := by omega
      obtain ⟨m, hm⟩ : ∃ m, d = 2 * m + 1 := ⟨d / 2, by omega⟩
      subst hm
      clear hd hev hd_odd
      induction m with
      | zero => decide
      | succ m ihm =>
        rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, pow_add, Nat.mul_mod, ihm]
        decide
    have hdiv : 2 ^ d + 2 = 3 * ((2 ^ d + 2) / 3) + 1 := by omega
    have heven_pow : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    have hq_odd : ((2 ^ d + 2) / 3) % 2 = 1 := by omega
    exact Nat.odd_iff.mpr hq_odd

/-- For every `d ≥ 1`, `1 ≤ thirdLayerMajority d`. -/
theorem thirdLayerMajority_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ thirdLayerMajority d :=
  (odd_thirdLayerMajority hd).pos

/-- For every `d ≥ 1`, `thirdLayerMajority d < 2 ^ d`. -/
theorem thirdLayerMajority_lt_two_pow {d : ℕ} (hd : 1 ≤ d) : thirdLayerMajority d < 2 ^ d := by
  have h2 : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
  rw [thirdLayerMajority_def]
  split_ifs <;> omega

private noncomputable def subcubeFreePhi {n : ℕ} (c : Subcube (Fin n)) :
    ((Subcube.isFiniteDim_of_finite c).freeFinset → ZMod 2) → F2Vec n :=
  fun g i ↦
    if hi : i ∈ (Subcube.isFiniteDim_of_finite c).freeFinset then g ⟨i, hi⟩
    else BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i

private lemma subcubeFreePhi_mem {n : ℕ} (c : Subcube (Fin n))
    (g : (Subcube.isFiniteDim_of_finite c).freeFinset → ZMod 2) :
    subcubeFreePhi c g ∈ subcubeToF2 n c := by
  rw [mem_subcubeToF2_iff_forall]
  intro i b hci
  have hni : i ∉ (Subcube.isFiniteDim_of_finite c).freeFinset := by
    simp [Subcube.mem_freeFinset_iff, hci]
  change (if hi : i ∈ (Subcube.isFiniteDim_of_finite c).freeFinset then g ⟨i, hi⟩
    else BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i) =
    BooleanFunction.boolEquivZMod2 b
  rw [dite_eq_right hni, BooleanFunction.boolFunEquivZMod2_apply,
    c.lowerVertex_mem_verts i b hci]

private lemma subcubeFreePhi_inj {n : ℕ} (c : Subcube (Fin n)) :
    Function.Injective (subcubeFreePhi c) := by
  intro g₁ g₂ h
  ext ⟨i, hi⟩
  have := congr_fun h i
  simpa [subcubeFreePhi, hi] using this

private lemma subcubeFreePhi_surj {n : ℕ} (c : Subcube (Fin n)) {x : F2Vec n}
    (hx : x ∈ subcubeToF2 n c) :
    ∃ g : (Subcube.isFiniteDim_of_finite c).freeFinset → ZMod 2, subcubeFreePhi c g = x := by
  refine ⟨fun j ↦ x j.1, funext fun i ↦ ?_⟩
  change (if hi : i ∈ (Subcube.isFiniteDim_of_finite c).freeFinset then x i
    else BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i) = x i
  split_ifs with hi
  · rfl
  · have hci : c i ≠ none := fun h ↦
      hi ((Subcube.mem_freeFinset_iff (Subcube.isFiniteDim_of_finite c)).mpr h)
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hci
    rw [BooleanFunction.boolFunEquivZMod2_apply, c.lowerVertex_mem_verts i b hb,
      (mem_subcubeToF2_iff_forall.mp hx) i b hb]

/-- For every `d`-subcube `c ∈ subcubeFinset n d` and residue `r : Fin 3`, the intersection size
`(thirdLayerSet n r.1 ∩ subcubeToF2 n c).card` equals
`thirdResidueCount d ((3 + r.1 - w₀ % 3) % 3)`, where `w₀` is the number of fixed `1`-coordinates
of `c`. -/
theorem card_thirdLayerSet_inter_subcubeToF2 {n d : ℕ} {c : Subcube (Fin n)}
    (hc : c ∈ subcubeFinset n d) (r : Fin 3) :
    let σ := (Subcube.isFiniteDim_of_finite c).freeFinset
    let w₀ := ((Finset.univ \ σ).filter
      (fun i : Fin n ↦ BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i = 1)).card
    (thirdLayerSet n r.1 ∩ subcubeToF2 n c).card =
      thirdResidueCount d ((3 + r.1 - w₀ % 3) % 3) := by
  classical
  intro σ w₀
  have hσ_card : σ.card = d := by
    rw [(Subcube.isFiniteDim_of_finite c).card_freeFinset, mem_subcubeFinset.mp hc]
  let freeWt : (σ → ZMod 2) → ℕ :=
    fun g ↦ (Finset.univ.filter (fun j : σ ↦ g j = 1)).card
  have hwt_phi : ∀ g : σ → ZMod 2, ZMod.hammingWeight (subcubeFreePhi c g) = w₀ + freeWt g := by
    intro g
    let Sfix := (Finset.univ \ σ).filter
      (fun i : Fin n ↦ BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i = 1)
    let Sfree := σ.filter (fun i : Fin n ↦ subcubeFreePhi c g i = 1)
    have hdisj : Disjoint Sfix Sfree := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter, Finset.mem_sdiff] at hi1
      rw [Finset.mem_filter] at hi2
      exact hi1.1.2 hi2.1
    have hunion : Sfix ∪ Sfree =
        Finset.univ.filter (fun i : Fin n ↦ subcubeFreePhi c g i = 1) := by
      ext i
      simp only [Sfix, Sfree, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      by_cases hi : i ∈ σ
      · simp [hi]
      · have hphi : subcubeFreePhi c g i =
            BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i := by
          change (if h : i ∈ σ then g ⟨i, h⟩
            else BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i) = _
          exact dite_eq_right hi
        simp [hi, hphi]
    have hfree_eq : Sfree.card = freeWt g := by
      refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hphi : subcubeFreePhi c g i = g ⟨i, hi.1⟩ := by
          change (if h : i ∈ σ then g ⟨i, h⟩
            else BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i) = _
          exact dite_eq_left hi.1
        exact hphi ▸ hi.2
      · intro i₁ _ i₂ _ h
        exact congrArg Subtype.val h
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨j.1, Finset.mem_filter.mpr ⟨j.2, ?_⟩, Subtype.eta j j.2⟩
        have hphi : subcubeFreePhi c g j.1 = g j := by
          change (if h : j.1 ∈ σ then g ⟨j.1, h⟩
            else BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex j.1) = _
          exact dite_eq_left j.2
        exact hphi.symm ▸ hj.2
    rw [ZMod.hammingWeight_def, show (Finset.univ.filter fun i : Fin n ↦ subcubeFreePhi c g i = 1) =
        Sfix ∪ Sfree from hunion.symm, Finset.card_union_of_disjoint hdisj, hfree_eq]
  let t : ℕ := (3 + r.1 - w₀ % 3) % 3
  have ht_iff : ∀ k : ℕ, (w₀ + k) % 3 = r.1 ↔ k % 3 = t := fun k ↦ by
    have hr3 : r.1 < 3 := r.2
    dsimp only [t]
    omega
  have hbij_phi :
      (Finset.univ.filter (fun g : σ → ZMod 2 ↦ freeWt g % 3 = t)).card =
        (thirdLayerSet n r.1 ∩ subcubeToF2 n c).card := by
    refine Finset.card_bij (fun g _ ↦ subcubeFreePhi c g) ?_
      (fun _ _ _ _ h ↦ subcubeFreePhi_inj c h) ?_
    · intro g hg
      rw [Finset.mem_filter] at hg
      rw [Finset.mem_inter, mem_thirdLayerSet]
      refine ⟨?_, subcubeFreePhi_mem c g⟩
      rw [hwt_phi g]
      exact (ht_iff (freeWt g)).mpr hg.2
    · intro x hx
      rw [Finset.mem_inter, mem_thirdLayerSet] at hx
      obtain ⟨g, rfl⟩ := subcubeFreePhi_surj c hx.2
      refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hwx : ZMod.hammingWeight (subcubeFreePhi c g) % 3 = r.1 := hx.1
      rw [hwt_phi g] at hwx
      exact (ht_iff (freeWt g)).mp hwx
  have hfib_card : ∀ k : ℕ,
      (Finset.univ.filter (fun g : σ → ZMod 2 ↦ freeWt g = k)).card = d.choose k := by
    intro k
    have hbij_pow :
        (Finset.univ.filter (fun g : σ → ZMod 2 ↦ freeWt g = k)).card =
          ((Finset.univ : Finset σ).powersetCard k).card := by
      refine Finset.card_bij' (fun g _ ↦ Finset.univ.filter (fun j : σ ↦ g j = 1))
          (fun T _ j ↦ if j ∈ T then 1 else 0) ?_ ?_ ?_ ?_
      · intro g hg
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hg).2⟩
      · intro T hT
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hTcard := (Finset.mem_powersetCard.mp hT).2
        have hfilt : Finset.univ.filter (fun j : σ ↦ (if j ∈ T then (1 : ZMod 2) else 0) = 1) =
            T := by
          ext j
          simp
        change (Finset.univ.filter (fun j : σ ↦ (if j ∈ T then (1 : ZMod 2) else 0) = 1)).card = k
        rw [hfilt, hTcard]
      · intro g _
        ext j
        rcases zmod2_cases (g j) with h0 | h1
        · simp [h0]
        · simp [h1]
      · intro T _
        ext j
        simp
    rw [hbij_pow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, hσ_card]
  rw [← hbij_phi, thirdResidueCount_def]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun g : σ → ZMod 2 ↦ freeWt g % 3 = t))
    (t := (Finset.range (d + 1)).filter (fun k ↦ k % 3 = t))
    (f := freeWt) (fun g hg ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hg ⊢
      have hle : freeWt g ≤ d := by
        calc freeWt g ≤ (Finset.univ : Finset σ).card := Finset.card_filter_le _ _
          _ = d := by rw [Finset.card_univ, Fintype.card_coe, hσ_card]
      exact ⟨Finset.mem_range.mpr (by omega), hg.2⟩)
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mod : k % 3 = t := (Finset.mem_filter.mp hk).2
  have heq_filt :
      (Finset.univ.filter (fun g : σ → ZMod 2 ↦ freeWt g % 3 = t)).filter
          (fun g ↦ freeWt g = k) =
        Finset.univ.filter (fun g : σ → ZMod 2 ↦ freeWt g = k) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hk_mod, h⟩⟩
  rw [heq_filt, hfib_card k]

/-- Averaging over the three residue classes `r : Fin 3`, `subcubeStat` of `thirdLayerSet n r.1`
at `s = thirdLayerMajority d` sums to `2` for every `d ≤ n`. -/
theorem sum_subcubeStat_thirdLayerSet {n d : ℕ} (hdn : d ≤ n) :
    ∑ r : Fin 3, subcubeStat n d (thirdLayerMajority d) (thirdLayerSet n r.1) = 2 := by
  classical
  have hpos : (0 : ℝ) < (subcubeFinset n d).card := Nat.cast_pos.mpr (card_subcubeFinset_pos hdn)
  have hstat_eq : ∀ r : Fin 3,
      subcubeStat n d (thirdLayerMajority d) (thirdLayerSet n r.1) =
        (∑ c ∈ subcubeFinset n d,
          if (thirdLayerSet n r.1 ∩ subcubeToF2 n c).card = thirdLayerMajority d
          then (1 : ℝ) else 0) / ((subcubeFinset n d).card : ℝ) := fun r ↦ by
    rw [subcubeStat_eq_div, Finset.sum_boole]
  simp_rw [hstat_eq, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
  have hinner : ∀ c ∈ subcubeFinset n d,
      (∑ r : Fin 3,
        if (thirdLayerSet n r.1 ∩ subcubeToF2 n c).card = thirdLayerMajority d
        then (1 : ℝ) else 0) = 2 := by
    intro c hc
    let σ := (Subcube.isFiniteDim_of_finite c).freeFinset
    let w₀ := ((Finset.univ \ σ).filter
      (fun i : Fin n ↦ BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i = 1)).card
    have hcard_r : ∀ r : Fin 3,
        (thirdLayerSet n r.1 ∩ subcubeToF2 n c).card =
          thirdResidueCount d ((3 + r.1 - w₀ % 3) % 3) :=
      fun r ↦ card_thirdLayerSet_inter_subcubeToF2 hc r
    let e : Fin 3 ≃ Fin 3 :=
      { toFun := fun r ↦ ⟨(3 + r.1 - w₀ % 3) % 3, Nat.mod_lt _ (by decide)⟩
        invFun := fun t ↦ ⟨(w₀ + t.1) % 3, Nat.mod_lt _ (by decide)⟩
        left_inv := fun r ↦ by ext; dsimp; omega
        right_inv := fun t ↦ by ext; dsimp; omega }
    have hbij_sum :
        (∑ r : Fin 3,
          if (thirdLayerSet n r.1 ∩ subcubeToF2 n c).card = thirdLayerMajority d
          then (1 : ℝ) else 0) =
          ∑ t : Fin 3, if thirdResidueCount d t.1 = thirdLayerMajority d then (1 : ℝ) else 0 := by
      refine Finset.sum_equiv e (fun _ ↦ by simp) fun r _ ↦ ?_
      rw [hcard_r r]
      rfl
    rw [hbij_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_thirdResidueCount_eq_majority d]
    norm_num
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  field_simp [hpos.ne']

/-- For every `d ≤ n`, there exists `r : Fin 3` such that `thirdLayerSet n r.1` achieves
`subcubeStat n d (thirdLayerMajority d) (thirdLayerSet n r.1) ≥ 2 / 3`. -/
theorem exists_thirdLayerSet_subcubeStat_ge {n d : ℕ} (hdn : d ≤ n) :
    ∃ r : Fin 3, (2 / 3 : ℝ) ≤ subcubeStat n d (thirdLayerMajority d) (thirdLayerSet n r.1) := by
  by_contra hnone
  push Not at hnone
  have hsum :
      (∑ r : Fin 3, subcubeStat n d (thirdLayerMajority d) (thirdLayerSet n r.1)) <
        ∑ _r : Fin 3, (2 / 3 : ℝ) :=
    Finset.sum_lt_sum (fun r _ ↦ (hnone r).le) ⟨0, Finset.mem_univ _, hnone 0⟩
  rw [sum_subcubeStat_thirdLayerSet hdn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  norm_num at hsum

/-- Finite-`n` lower bound for `s = thirdLayerMajority d`:
`2 / 3 ≤ maxSubcubeStat n d (thirdLayerMajority d)` for all `d ≤ n`. -/
theorem two_thirds_le_maxSubcubeStat_thirdLayerMajority {n d : ℕ} (hdn : d ≤ n) :
    (2 / 3 : ℝ) ≤ maxSubcubeStat n d (thirdLayerMajority d) := by
  obtain ⟨r, hr⟩ := exists_thirdLayerSet_subcubeStat_ge hdn
  exact hr.trans (subcubeStat_le_maxSubcubeStat n d (thirdLayerMajority d) (thirdLayerSet n r.1))

/-- Asymptotic lower bound for `s = thirdLayerMajority d`:
`2 / 3 ≤ subcubeLimit d (thirdLayerMajority d)` for every `d : ℕ`. -/
theorem two_thirds_le_subcubeLimit_thirdLayerMajority (d : ℕ) :
    (2 / 3 : ℝ) ≤ subcubeLimit d (thirdLayerMajority d) := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_maxSubcubeStat d (thirdLayerMajority d)) ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  exact two_thirds_le_maxSubcubeStat_thirdLayerMajority hn

/-- Strict separation from the every-third-layer construction: for every `d ≥ 1`,
`flatLimit d (thirdLayerMajority d) ≤ 1 / 2 < 2 / 3 ≤ subcubeLimit d (thirdLayerMajority d)`. -/
theorem flatLimit_lt_subcubeLimit_thirdLayerMajority {d : ℕ} (hd : 1 ≤ d) :
    flatLimit d (thirdLayerMajority d) ≤ 1 / 2 ∧
      (2 / 3 : ℝ) ≤ subcubeLimit d (thirdLayerMajority d) ∧
      flatLimit d (thirdLayerMajority d) < subcubeLimit d (thirdLayerMajority d) := by
  have hflat : flatLimit d (thirdLayerMajority d) ≤ 1 / 2 :=
    flatLimit_le_half_of_odd hd (odd_thirdLayerMajority hd)
  have hcube : (2 / 3 : ℝ) ≤ subcubeLimit d (thirdLayerMajority d) :=
    two_thirds_le_subcubeLimit_thirdLayerMajority d
  have hlt : flatLimit d (thirdLayerMajority d) < subcubeLimit d (thirdLayerMajority d) := by
    linarith
  exact ⟨hflat, hcube, hlt⟩

end EveryThirdLayerSeparation

section F2TwoProjectionSeparation

/-- The linear map `F2Vec n →ₗ[ZMod 2] F2Vec 2` determined by column vectors
`B : Fin n → {v : F2Vec 2 // v ≠ 0}`. -/
def f2TwoProjMap {n : ℕ} (B : Fin n → {v : F2Vec 2 // v ≠ 0}) :
    F2Vec n →ₗ[ZMod 2] F2Vec 2 where
  toFun x := ∑ i : Fin n, x i • (B i).1
  map_add' x y := by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

/-- Definitional expansion of `f2TwoProjMap`. -/
lemma f2TwoProjMap_def {n : ℕ} (B : Fin n → {v : F2Vec 2 // v ≠ 0}) :
    ⇑(f2TwoProjMap B) = fun x ↦ ∑ i : Fin n, x i • (B i).1 := by
  rfl

/-- Pointwise evaluation of `f2TwoProjMap`. -/
@[simp, grind =]
lemma f2TwoProjMap_apply {n : ℕ} (B : Fin n → {v : F2Vec 2 // v ≠ 0}) (x : F2Vec n) :
    f2TwoProjMap B x = ∑ i : Fin n, x i • (B i).1 := by
  rfl

/-- The fiber `{x : F2Vec n | f2TwoProjMap B x = v₀}` as a `Finset (F2Vec n)`. -/
def f2TwoProjSet {n : ℕ} (B : Fin n → {v : F2Vec 2 // v ≠ 0}) (v₀ : F2Vec 2) :
    Finset (F2Vec n) :=
  Finset.univ.filter (fun x ↦ f2TwoProjMap B x = v₀)

/-- Definitional expansion of `f2TwoProjSet`. -/
lemma f2TwoProjSet_def {n : ℕ} (B : Fin n → {v : F2Vec 2 // v ≠ 0}) (v₀ : F2Vec 2) :
    f2TwoProjSet B v₀ = Finset.univ.filter (fun x ↦ f2TwoProjMap B x = v₀) := by
  rfl

/-- Membership characterization for `f2TwoProjSet`. -/
@[simp, grind =]
lemma mem_f2TwoProjSet {n : ℕ} {B : Fin n → {v : F2Vec 2 // v ≠ 0}} {v₀ : F2Vec 2}
    {x : F2Vec n} : x ∈ f2TwoProjSet B v₀ ↔ f2TwoProjMap B x = v₀ := by
  simp [f2TwoProjSet_def]

private lemma span_two_distinct_nonzero_f2Two :
    ∀ u v : F2Vec 2, u ≠ 0 → v ≠ 0 → u ≠ v → ∀ y : F2Vec 2, ∃ a b : ZMod 2, a • u + b • v = y :=
  by decide

private lemma card_nonzero_f2Two : Fintype.card {v : F2Vec 2 // v ≠ 0} = 3 := by
  decide

/-- If `c ∈ subcubeFinset n d` (`2 ≤ d`) and the columns `B` restricted to the free coordinates of
`c` are not all equal, then `(f2TwoProjSet B v₀ ∩ subcubeToF2 n c).card = 2 ^ (d - 2)`. -/
theorem card_f2TwoProjSet_inter_subcubeToF2_of_not_const {n d : ℕ} (hd2 : 2 ≤ d)
    (B : Fin n → {v : F2Vec 2 // v ≠ 0}) (v₀ : F2Vec 2) {c : Subcube (Fin n)}
    (hc : c ∈ subcubeFinset n d)
    (hnc : ¬ ∃ w : {v : F2Vec 2 // v ≠ 0},
      ∀ j : (Subcube.isFiniteDim_of_finite c).freeFinset, B j.1 = w) :
    (f2TwoProjSet B v₀ ∩ subcubeToF2 n c).card = 2 ^ (d - 2) := by
  classical
  let σ := (Subcube.isFiniteDim_of_finite c).freeFinset
  have hσ_card : σ.card = d := by
    rw [(Subcube.isFiniteDim_of_finite c).card_freeFinset, mem_subcubeFinset.mp hc]
  have hσ_ne : σ.Nonempty := Finset.card_pos.mp (by omega)
  let j₀ : σ := ⟨hσ_ne.choose, hσ_ne.choose_spec⟩
  have hex : ∃ j₁ : σ, B j₁.1 ≠ B j₀.1 := by
    by_contra hall
    push Not at hall
    exact hnc ⟨B j₀.1, hall⟩
  obtain ⟨j₁, hj₁⟩ := hex
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ hj₁ (by rw [h])
  let L : (σ → ZMod 2) →ₗ[ZMod 2] F2Vec 2 :=
    { toFun := fun g ↦ ∑ j : σ, g j • (B j.1).1
      map_add' := fun g₁ g₂ ↦ by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hL_surj : Function.Surjective L := by
    intro y
    have hne_vec : (B j₀.1).1 ≠ (B j₁.1).1 := fun h ↦ hj₁ (Subtype.ext h.symm)
    obtain ⟨a, b, hab⟩ := span_two_distinct_nonzero_f2Two
      (B j₀.1).1 (B j₁.1).1 (B j₀.1).2 (B j₁.1).2 hne_vec y
    refine ⟨fun j ↦ if j = j₀ then a else if j = j₁ then b else 0, ?_⟩
    dsimp only [L]
    change (∑ j : σ, (if j = j₀ then a else if j = j₁ then b else 0) • (B j.1).1) = y
    have hj_term : ∀ j : σ,
        (if j = j₀ then a else if j = j₁ then b else 0) • (B j.1).1 =
          (if j = j₀ then a • (B j₀.1).1 else 0) +
            (if j = j₁ then b • (B j₁.1).1 else 0) := by
      intro j
      by_cases h0 : j = j₀
      · subst h0; simp [hj₀₁]
      · by_cases h1 : j = j₁
        · subst h1; simp [h0]
        · simp [h0, h1]
    simp_rw [hj_term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simpa using hab
  let y₀ : F2Vec 2 :=
    ∑ i ∈ Finset.univ \ σ, BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i • (B i).1
  have hmap_phi : ∀ g : σ → ZMod 2, f2TwoProjMap B (subcubeFreePhi c g) = L g + y₀ := by
    intro g
    rw [f2TwoProjMap_apply]
    have hdisj : Disjoint σ (Finset.univ \ σ) := disjoint_sdiff_self_right
    have hunion : σ ∪ (Finset.univ \ σ) = Finset.univ := by
      ext i; by_cases hi : i ∈ σ <;> simp
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · rw [← Finset.sum_coe_sort σ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show subcubeFreePhi c g j.1 = g j from dite_eq_left j.2]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hni : i ∉ σ := (Finset.mem_sdiff.mp hi).2
      change subcubeFreePhi c g i • (B i).1 =
        BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i • (B i).1
      rw [show subcubeFreePhi c g i =
        BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex i from dite_eq_right hni]
  obtain ⟨g₀, hg₀⟩ := hL_surj (v₀ - y₀)
  have hbij_ker :
      Fintype.card (LinearMap.ker L) = (f2TwoProjSet B v₀ ∩ subcubeToF2 n c).card := by
    refine Finset.card_bij (fun g _ ↦ subcubeFreePhi c (g.1 + g₀)) ?_ ?_ ?_
    · intro g _
      rw [Finset.mem_inter, mem_f2TwoProjSet]
      refine ⟨?_, subcubeFreePhi_mem c (g.1 + g₀)⟩
      rw [hmap_phi (g.1 + g₀), map_add, LinearMap.mem_ker.mp g.2, zero_add, hg₀, sub_add_cancel]
    · intro g₁ _ g₂ _ h
      exact Subtype.ext (add_right_cancel (subcubeFreePhi_inj c h))
    · intro x hx
      rw [Finset.mem_inter, mem_f2TwoProjSet] at hx
      obtain ⟨g, rfl⟩ := subcubeFreePhi_surj c hx.2
      have hLg : L g = v₀ - y₀ := by
        have hx' := hx.1
        rw [hmap_phi g] at hx'
        exact eq_sub_of_add_eq hx'
      refine ⟨⟨g - g₀, LinearMap.mem_ker.mpr (by rw [map_sub, hLg, hg₀, sub_self])⟩,
        Finset.mem_univ _, ?_⟩
      rw [sub_add_cancel]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker L) = d - 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, finrank_f2Vec,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hσ_card] at hrk
    omega
  rw [← hbij_ker, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hker_dim]

/-- Averaging over random nonzero column matrices `B : Fin n → {v : F2Vec 2 // v ≠ 0}`, for
`2 ≤ d ≤ n` and any `v₀ : F2Vec 2`, there exists `B` achieving
`1 - 3 ^ (1 - d) ≤ subcubeStat n d (2 ^ (d - 2)) (f2TwoProjSet B v₀)`. -/
theorem exists_f2TwoProjSet_subcubeStat_ge {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    (v₀ : F2Vec 2) :
    ∃ B : Fin n → {v : F2Vec 2 // v ≠ 0},
      1 - (3 : ℝ) ^ (1 - (d : ℤ)) ≤ subcubeStat n d (2 ^ (d - 2)) (f2TwoProjSet B v₀) := by
  classical
  let Col := {v : F2Vec 2 // v ≠ 0}
  have hcard_col : Fintype.card Col = 3 := card_nonzero_f2Two
  have hsub_pos : (0 : ℝ) < (subcubeFinset n d).card :=
    Nat.cast_pos.mpr (card_subcubeFinset_pos hdn)
  have hcol_count : ∀ c ∈ subcubeFinset n d,
      ((3 ^ d - 3) * 3 ^ (n - d) : ℕ) ≤
        ((Finset.univ : Finset (Fin n → Col)).filter
          (fun B ↦ (f2TwoProjSet B v₀ ∩ subcubeToF2 n c).card = 2 ^ (d - 2))).card := by
    intro c hc
    let σ := (Subcube.isFiniteDim_of_finite c).freeFinset
    have hσ_card : σ.card = d := by
      rw [(Subcube.isFiniteDim_of_finite c).card_freeFinset, mem_subcubeFinset.mp hc]
    have hσ_ne : σ.Nonempty := Finset.card_pos.mp (by omega)
    let j₀ : σ := ⟨hσ_ne.choose, hσ_ne.choose_spec⟩
    let splitEquiv : (Fin n → Col) ≃ (σ → Col) × ({i : Fin n // i ∉ σ} → Col) :=
      { toFun := fun B ↦ (fun j ↦ B j.1, fun k ↦ B k.1)
        invFun := fun p i ↦ if hi : i ∈ σ then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
        left_inv := fun B ↦ funext fun i ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun p ↦ Prod.ext
          (funext fun ⟨i, hi⟩ ↦ by dsimp only; exact dite_eq_left hi)
          (funext fun ⟨i, hi⟩ ↦ by dsimp only; exact dite_eq_right hi) }
    let goodσ := (Finset.univ : Finset (σ → Col)).filter (fun g ↦ ¬ ∃ w : Col, ∀ j : σ, g j = w)
    let constσ := (Finset.univ : Finset (σ → Col)).filter (fun g ↦ ∃ w : Col, ∀ j : σ, g j = w)
    have hconst_card : constσ.card = 3 := by
      rw [← hcard_col]
      refine (Finset.card_bij (fun w _ _ ↦ w) ?_ ?_ ?_).symm
      · intro w _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, fun _ ↦ rfl⟩⟩
      · intro w₁ _ w₂ _ h
        exact congr_fun h j₀
      · intro g hg
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hg).2
        exact ⟨w, Finset.mem_univ _, funext fun j ↦ (hw j).symm⟩
    have hgoodσ_card : goodσ.card = 3 ^ d - 3 := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (σ → Col))) (p := fun g ↦ ∃ w : Col, ∀ j : σ, g j = w)
      have hfun_card : Fintype.card (σ → Col) = 3 ^ d := by
        rw [Fintype.card_fun, hcard_col, Fintype.card_coe, hσ_card]
      rw [Finset.card_univ, hfun_card] at hadd
      change constσ.card + goodσ.card = 3 ^ d at hadd
      omega
    have hrest_card : Fintype.card ({i : Fin n // i ∉ σ} → Col) = 3 ^ (n - d) := by
      have hcomp_card : Fintype.card {i : Fin n // i ∉ σ} = n - d := by
        rw [Fintype.card_subtype]
        have heq : Finset.univ.filter (fun i : Fin n ↦ i ∉ σ) = Finset.univ \ σ := by
          ext i; simp
        rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hσ_card]
      rw [Fintype.card_fun, hcard_col, hcomp_card]
    have hbij_nc :
        ((Finset.univ : Finset (Fin n → Col)).filter
            (fun B ↦ ¬ ∃ w : Col, ∀ j : σ, B j.1 = w)).card =
          (3 ^ d - 3) * 3 ^ (n - d) := by
      rw [← hgoodσ_card, ← hrest_card, ← Finset.card_univ (α := {i : Fin n // i ∉ σ} → Col),
        ← Finset.card_product]
      refine Finset.card_bij (fun B _ ↦ splitEquiv B) ?_ (fun _ _ _ _ h ↦ splitEquiv.injective h)
        ?_
      · intro B hB
        rw [Finset.mem_product, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2⟩, Finset.mem_univ _⟩
      · rintro ⟨g, k⟩ hgk
        rw [Finset.mem_product, Finset.mem_filter] at hgk
        refine ⟨splitEquiv.symm (g, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          splitEquiv.apply_symm_apply (g, k)⟩
        simpa [splitEquiv] using hgk.1.2
    rw [← hbij_nc]
    refine Finset.card_le_card ?_
    intro B hB
    rw [Finset.mem_filter] at hB ⊢
    exact ⟨Finset.mem_univ _,
      card_f2TwoProjSet_inter_subcubeToF2_of_not_const hd2 B v₀ hc hB.2⟩
  have hsum_ge :
      (((3 ^ d - 3) * 3 ^ (n - d) : ℕ) : ℝ) * ((subcubeFinset n d).card : ℝ) ≤
        ∑ B : Fin n → Col,
          ((subcubeFinset n d).card : ℝ) * subcubeStat n d (2 ^ (d - 2)) (f2TwoProjSet B v₀) := by
    have hstat_sum : ∀ B : Fin n → Col,
        ((subcubeFinset n d).card : ℝ) * subcubeStat n d (2 ^ (d - 2)) (f2TwoProjSet B v₀) =
          ∑ c ∈ subcubeFinset n d,
            if (f2TwoProjSet B v₀ ∩ subcubeToF2 n c).card = 2 ^ (d - 2)
            then (1 : ℝ) else 0 := fun B ↦ by
      rw [subcubeStat_eq_div, mul_div_cancel₀ _ hsub_pos.ne', Finset.sum_boole]
    simp_rw [hstat_sum]
    rw [Finset.sum_comm]
    calc (((3 ^ d - 3) * 3 ^ (n - d) : ℕ) : ℝ) * ((subcubeFinset n d).card : ℝ)
        = ∑ _c ∈ subcubeFinset n d, (((3 ^ d - 3) * 3 ^ (n - d) : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ subcubeFinset n d,
            ∑ B : Fin n → Col,
              if (f2TwoProjSet B v₀ ∩ subcubeToF2 n c).card = 2 ^ (d - 2)
              then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          rw [Finset.sum_boole]
          exact_mod_cast hcol_count c hc
  have havg_ge :
      (3 : ℝ) ^ n * (1 - (3 : ℝ) ^ (1 - (d : ℤ))) ≤
        ∑ B : Fin n → Col, subcubeStat n d (2 ^ (d - 2)) (f2TwoProjSet B v₀) := by
    have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have h3_le : 3 ≤ 3 ^ d := by
      have : 3 ^ 2 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd2
      omega
    have hlhs :
        (((3 ^ d - 3) * 3 ^ (n - d) : ℕ) : ℝ) =
          (3 : ℝ) ^ n * (1 - (3 : ℝ) ^ (1 - (d : ℤ))) := by
      push_cast [h3_le]
      have hpow_n : (3 : ℝ) ^ n = (3 : ℝ) ^ d * (3 : ℝ) ^ (n - d) := by
        rw [← pow_add, Nat.add_sub_cancel' hdn]
      have hpow_d : (3 : ℝ) ^ d * (3 : ℝ) ^ (1 - (d : ℤ)) = 3 := by
        rw [← zpow_natCast (3 : ℝ) d, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        have hexp : (d : ℤ) + (1 - (d : ℤ)) = 1 := by omega
        rw [hexp, zpow_one]
      rw [hpow_n, mul_sub, mul_one]
      calc ((3 : ℝ) ^ d - 3) * (3 : ℝ) ^ (n - d)
          = (3 : ℝ) ^ d * (3 : ℝ) ^ (n - d) - 3 * (3 : ℝ) ^ (n - d) := by ring
        _ = (3 : ℝ) ^ d * (3 : ℝ) ^ (n - d) -
              ((3 : ℝ) ^ d * (3 : ℝ) ^ (1 - (d : ℤ))) * (3 : ℝ) ^ (n - d) := by rw [hpow_d]
        _ = (3 : ℝ) ^ d * (3 : ℝ) ^ (n - d) -
              (3 : ℝ) ^ d * (3 : ℝ) ^ (n - d) * (3 : ℝ) ^ (1 - (d : ℤ)) := by ring
    have hmul := hlhs ▸ hsum_ge
    rw [← Finset.mul_sum, mul_comm _ ((subcubeFinset n d).card : ℝ)] at hmul
    exact le_of_mul_le_mul_left hmul hsub_pos
  by_contra hnone
  push Not at hnone
  have hlt :
      (∑ B : Fin n → Col, subcubeStat n d (2 ^ (d - 2)) (f2TwoProjSet B v₀)) <
        ∑ _B : Fin n → Col, (1 - (3 : ℝ) ^ (1 - (d : ℤ))) :=
    Finset.sum_lt_sum (fun B _ ↦ (hnone B).le)
      ⟨fun _ ↦ ⟨fun i ↦ if i = 0 then 1 else 0, by decide⟩, Finset.mem_univ _,
        hnone _⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcard_col, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt
  linarith

/-- Finite-`n` lower bound for `s = 2 ^ (d - 2)`: for `2 ≤ d ≤ n`,
`1 - 3 ^ (1 - d) ≤ maxSubcubeStat n d (2 ^ (d - 2))`. -/
theorem one_sub_three_pow_le_maxSubcubeStat {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    1 - (3 : ℝ) ^ (1 - (d : ℤ)) ≤ maxSubcubeStat n d (2 ^ (d - 2)) := by
  obtain ⟨B, hB⟩ := exists_f2TwoProjSet_subcubeStat_ge hd2 hdn 0
  exact hB.trans (subcubeStat_le_maxSubcubeStat n d (2 ^ (d - 2)) (f2TwoProjSet B 0))

/-- Asymptotic lower bound for `s = 2 ^ (d - 2)`: for every `d ≥ 2`,
`1 - 3 ^ (1 - d) ≤ subcubeLimit d (2 ^ (d - 2))`. -/
theorem one_sub_three_pow_le_subcubeLimit {d : ℕ} (hd2 : 2 ≤ d) :
    1 - (3 : ℝ) ^ (1 - (d : ℤ)) ≤ subcubeLimit d (2 ^ (d - 2)) := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_maxSubcubeStat d (2 ^ (d - 2))) ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  exact one_sub_three_pow_le_maxSubcubeStat hd2 hn

private lemma two_pow_succ_sub_one_lt_three_pow {d : ℕ} (hd3 : 3 ≤ d) :
    2 ^ (d + 1) - 1 < 3 ^ d := by
  induction d, hd3 using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by decide)
    rw [pow_succ' 2 (m + 1), pow_succ' 3 m]
    omega

/-- Strict separation of `flatLimit d (2 ^ (d - 2))` from `1 - 3 ^ (1 - d)` for all `d ≥ 2`. -/
theorem flatLimit_lt_one_sub_three_pow {d : ℕ} (hd2 : 2 ≤ d) :
    flatLimit d (2 ^ (d - 2)) < 1 - (3 : ℝ) ^ (1 - (d : ℤ)) := by
  rcases eq_or_lt_of_le hd2 with rfl | hd3
  · have hflat : flatLimit 2 1 ≤ 1 / 2 := flatLimit_le_half_of_odd (by omega) odd_one
    norm_num
    linarith
  · have hd3' : 3 ≤ d := hd3
    have hsd : 2 ^ (d - 2) < 2 ^ d := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hweak := flatLimit_even_le_weak hsd odd_one
      (show 2 ^ (d - 2) = 1 * 2 ^ (d - 2) by rw [one_mul])
    rw [show d - (d - 2) = 2 by omega] at hweak
    have h2_3 : (2 : ℝ) ^ (d + 1) - 1 < (3 : ℝ) ^ d := by
      have hnat := two_pow_succ_sub_one_lt_three_pow hd3'
      have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ 2 (by decide)
      have hcast := (Nat.cast_lt (α := ℝ)).mpr hnat
      push_cast [h1] at hcast
      exact hcast
    have hpos_den : (0 : ℝ) < (2 : ℝ) ^ (d + 1) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have h3d_pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
    have hpow3 : (3 : ℝ) ^ (1 - (d : ℤ)) = 3 / (3 : ℝ) ^ d := by
      rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    have hdiv_lt : (3 : ℝ) / (3 : ℝ) ^ d < ((2 : ℝ) ^ 2 - 1) / ((2 : ℝ) ^ (d + 1) - 1) := by
      rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num]
      exact div_lt_div_of_pos_left (by norm_num) hpos_den h2_3
    linarith [hweak, hpow3, hdiv_lt]

/-- Strict separation from the `F2Vec 2`-projection construction: for every `d ≥ 2`,
`flatLimit d (2 ^ (d - 2)) < subcubeLimit d (2 ^ (d - 2))`. -/
theorem flatLimit_lt_subcubeLimit_two_pow_sub_two {d : ℕ} (hd2 : 2 ≤ d) :
    flatLimit d (2 ^ (d - 2)) < subcubeLimit d (2 ^ (d - 2)) :=
  (flatLimit_lt_one_sub_three_pow hd2).trans_le (one_sub_three_pow_le_subcubeLimit hd2)

/-- For every `d ≥ 3`, the `1 - 3 ^ (1 - d)` subcube lower bound strictly improves upon the
`1 - (1 / 4) * 2 ^ (-(d - 2)) = 1 - 2 ^ (-d)` asymptotic upper bound for
`flatLimit d (2 ^ (d - 2))`. -/
theorem three_pow_one_sub_lt_one_sub_two_pow_neg {d : ℕ} (hd3 : 3 ≤ d) :
    1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-((d : ℤ) - 2)) < 1 - (3 : ℝ) ^ (1 - (d : ℤ)) := by
  have h2_lt_3 : 2 ^ d < 3 ^ (d - 1) := by
    induction d, hd3 using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ' 2 m, pow_succ' 3 (m - 1)]
      omega
  have h2_lt_3_r : (2 : ℝ) ^ d < (3 : ℝ) ^ (d - 1) := by exact_mod_cast h2_lt_3
  have hlhs : (1 / 4 : ℝ) * (2 : ℝ) ^ (-((d : ℤ) - 2)) = ((2 : ℝ) ^ d)⁻¹ := by
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) := by norm_num
    rw [h4, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show -(2 : ℤ) + -((d : ℤ) - 2) = -(d : ℤ) by omega, zpow_neg, zpow_natCast]
  have hrhs : (3 : ℝ) ^ (1 - (d : ℤ)) = ((3 : ℝ) ^ (d - 1))⁻¹ := by
    rw [show (1 - (d : ℤ)) = -((d - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  rw [hlhs, hrhs]
  have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d) h2_lt_3_r
  linarith

end F2TwoProjectionSeparation

section JointNonVacuity

/-- Joint non-vacuity for `HalfIntersection`: at `d = 4, n = 5, s = 8 = 2 ^ (4 - 1)`,
`evenWeightHyperplane 5` achieves `flatStat 5 4 8 (evenWeightHyperplane 5) = 30 / 31 > 0`,
`flatLimit 4 8 = 15 / 16`, and `Finset.univ` (`card ≠ 16`) has strictly smaller `flatStat`. -/
theorem nonvacuity_halfIntersection_d4 :
    flatStat 5 4 8 (evenWeightHyperplane 5) = 30 / 31 ∧
      0 < flatStat 5 4 8 (evenWeightHyperplane 5) ∧
      flatLimit 4 8 = 15 / 16 ∧
      (Finset.univ : Finset (F2Vec 5)).card ≠ 2 ^ (5 - 1) ∧
      flatStat 5 4 8 (Finset.univ : Finset (F2Vec 5)) < 30 / 31 := by
  have hstat := flatStat_evenWeightHyperplane (n := 5) (d := 4) (by omega) (by omega)
  have hq4 : qBinom 2 4 4 = 1 := qBinom_self 2 4
  have hq5 : qBinom 2 5 4 = 31 := by
    rw [← qBinom_symm 2 (by omega : 4 ≤ 5), show 5 - 4 = 1 by decide, qBinom_one_right]
    decide
  have hval : 1 - ((qBinom 2 (5 - 1) 4 : ℕ) : ℝ) / ((qBinom 2 5 4 : ℕ) : ℝ) = 30 / 31 := by
    rw [show 5 - 1 = 4 by decide, hq4, hq5]
    norm_num
  rw [show 2 ^ (4 - 1) = 8 by decide] at hstat
  have hstat_eq : flatStat 5 4 8 (evenWeightHyperplane 5) = 30 / 31 := hstat.trans hval
  have hlim : flatLimit 4 8 = 15 / 16 := by
    have h := flatLimit_two_pow_sub_one (d := 4) (by omega)
    rw [show 2 ^ (4 - 1) = 8 by decide] at h
    rw [h]
    norm_num
  have hcard : (Finset.univ : Finset (F2Vec 5)).card ≠ 2 ^ (5 - 1) := by
    rw [Finset.card_univ, card_f2Vec]
    decide
  have hlt := flatStat_two_pow_sub_one_lt_of_card_ne (n := 5) (d := 4) (by omega) (by omega) hcard
  rw [show 2 ^ (4 - 1) = 8 by decide, hval] at hlt
  exact ⟨hstat_eq, by rw [hstat_eq]; norm_num, hlim, hcard, hlt⟩

/-- Joint non-vacuity for `EvenCase` (`d = 3, s = 2, j = 1, k = 1`): all hypotheses hold jointly,
yielding `21 / 32 = flatRankLimit 3 1 ≤ flatLimit 3 2 ≤ 4 / 5` and `1 / 2 ≤ flatLimit 3 2 ≤ 7 / 8`.
-/
theorem nonvacuity_evenCase_d3_s2 :
    flatRankLimit 3 1 = 21 / 32 ∧
      (21 / 32 : ℝ) ≤ flatLimit 3 2 ∧
      flatLimit 3 2 ≤ 4 / 5 ∧
      (1 / 2 : ℝ) ≤ flatLimit 3 2 ∧
      flatLimit 3 2 ≤ 7 / 8 ∧
      flatStat 4 3 2 (evenWeightHyperplane 4) ≤ 4 / 5 := by
  have hrank : flatRankLimit 3 1 = 21 / 32 := by
    rw [flatRankLimit_def, show 3 - 1 = 2 by decide, Finset.prod_range_succ,
      Finset.prod_range_one]
    norm_num
  have hlb := flatRankLimit_le_flatLimit (d := 3) (k := 1) (j := 1) (s := 2)
    (by omega) (by decide) (by decide)
  have hweak := flatLimit_even_le_weak (d := 3) (s := 2) (j := 1) (k := 1)
    (by decide) odd_one (by decide)
  have hweak_val : 1 - ((2 : ℝ) ^ (3 - 1) - 1) / ((2 : ℝ) ^ (3 + 1) - 1) = 4 / 5 := by norm_num
  rw [hweak_val] at hweak
  have h2b := flatLimit_even_one_sub_bounds (d := 3) (s := 2) (j := 1) (k := 1)
    (by decide) odd_one (by decide)
  have h2b_lb : 1 - (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 1 / 2 := by norm_num
  have h2b_ub : 1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 7 / 8 := by norm_num
  rw [h2b_lb, h2b_ub] at h2b
  have hfin := flatStat_even_le (n := 4) (d := 3) (s := 2) (j := 1) (k := 1)
    (by decide) (by omega) odd_one (by decide) (evenWeightHyperplane 4)
  rw [hweak_val] at hfin
  exact ⟨hrank, hrank ▸ hlb, hweak, h2b.1, h2b.2, hfin⟩

/-- Joint non-vacuity for `EvenCase` (`d = 4, s = 6, j = 3, k = 1`): all hypotheses hold jointly,
yielding `1 / 2 ≤ flatLimit 4 6 ≤ 24 / 31` and `flatLimit 4 6 ≤ 7 / 8`. -/
theorem nonvacuity_evenCase_d4_s6 :
    (1 / 2 : ℝ) ≤ flatLimit 4 6 ∧
      flatLimit 4 6 ≤ 24 / 31 ∧
      flatLimit 4 6 ≤ 7 / 8 := by
  have hweak := flatLimit_even_le_weak (d := 4) (s := 6) (j := 3) (k := 1)
    (by decide) (by decide) (by decide)
  have hweak_val : 1 - ((2 : ℝ) ^ (4 - 1) - 1) / ((2 : ℝ) ^ (4 + 1) - 1) = 24 / 31 := by norm_num
  rw [hweak_val] at hweak
  have h2b := flatLimit_even_one_sub_bounds (d := 4) (s := 6) (j := 3) (k := 1)
    (by decide) (by decide) (by decide)
  have h2b_lb : 1 - (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 1 / 2 := by norm_num
  have h2b_ub : 1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 7 / 8 := by norm_num
  rw [h2b_lb, h2b_ub] at h2b
  exact ⟨h2b.1, hweak, h2b.2⟩

/-- Joint non-vacuity for `OddAndOnePoint`: at `d = 4, s = 8 = 1 * 2 ^ 3`, both `flatLimit 4 9`
and `flatLimit 4 7` lie strictly in `(0.2887, 1 / 2]`, and at `n = 4, d = 3`, `symmDegSet 4 3`
has odd positive intersection with the subcube `c = ⟨fun i ↦ if i.1 = 0 then some false else none⟩`.
-/
theorem nonvacuity_oddAndOnePoint_d4 :
    (0.2887 : ℝ) < flatLimit 4 9 ∧ flatLimit 4 9 ≤ 1 / 2 ∧
      (0.2887 : ℝ) < flatLimit 4 7 ∧ flatLimit 4 7 ≤ 1 / 2 ∧
      let c : Subcube (Fin 4) := ⟨fun i ↦ if i.1 = 0 then some false else none⟩
      c ∈ subcubeFinset 4 3 ∧
      Odd ((symmDegSet 4 3 ∩ subcubeToF2 4 c).card) ∧
      0 < (symmDegSet 4 3 ∩ subcubeToF2 4 c).card := by
  have hgt := flatLimit_add_one_and_sub_one_gt_of_ge_three (d := 4) (s := 8) (j := 1) (k := 3)
    (by omega) (by decide) odd_one (by decide) (by omega)
  have h9 : flatLimit 4 9 ≤ 1 / 2 := flatLimit_le_half_of_odd (by omega) (by decide)
  have h7 : flatLimit 4 7 ≤ 1 / 2 := flatLimit_le_half_of_odd (by omega) (by decide)
  let c : Subcube (Fin 4) := ⟨fun i ↦ if i.1 = 0 then some false else none⟩
  have hc_mem : c ∈ subcubeFinset 4 3 := by
    rw [mem_subcubeFinset, ← (Subcube.isFiniteDim_of_finite c).card_freeFinset]
    have hfree : (Subcube.isFiniteDim_of_finite c).freeFinset =
        Finset.univ.filter (fun i : Fin 4 ↦ i.1 ≠ 0) := by
      ext i
      rw [Subcube.mem_freeFinset_iff, Finset.mem_filter]
      simp [c]
    rw [hfree]
    decide
  have hodd := odd_card_inter_subcubeToF2_symmDegSet hc_mem
  exact ⟨hgt.1, h9, hgt.2, h7, hc_mem, hodd, hodd.pos⟩

/-- Joint non-vacuity for the every-third-layer construction at `d = 3` (`s = 3`) and `d = 4`
(`s = 5`), together with exact positive intersection counts on `subcubeToF2 3 ⊤` and
`subcubeToF2 4 ⊤`. -/
theorem nonvacuity_thirdLayer_d3_and_d4 :
    thirdLayerMajority 3 = 3 ∧
      flatLimit 3 3 ≤ 1 / 2 ∧ (2 / 3 : ℝ) ≤ subcubeLimit 3 3 ∧ flatLimit 3 3 < subcubeLimit 3 3 ∧
      (thirdLayerSet 3 1 ∩ subcubeToF2 3 ⊤).card = 3 ∧
      thirdLayerMajority 4 = 5 ∧
      flatLimit 4 5 ≤ 1 / 2 ∧ (2 / 3 : ℝ) ≤ subcubeLimit 4 5 ∧ flatLimit 4 5 < subcubeLimit 4 5 ∧
      (thirdLayerSet 4 2 ∩ subcubeToF2 4 ⊤).card = 6 := by
  have hm3 : thirdLayerMajority 3 = 3 := by decide
  have hm4 : thirdLayerMajority 4 = 5 := by decide
  have hsep3 := flatLimit_lt_subcubeLimit_thirdLayerMajority (d := 3) (by omega)
  have hsep4 := flatLimit_lt_subcubeLimit_thirdLayerMajority (d := 4) (by omega)
  rw [hm3] at hsep3
  rw [hm4] at hsep4
  have hc3 : (⊤ : Subcube (Fin 3)) ∈ subcubeFinset 3 3 := by
    rw [mem_subcubeFinset, Subcube.dim_top, Fintype.card_fin]
  have hc4 : (⊤ : Subcube (Fin 4)) ∈ subcubeFinset 4 4 := by
    rw [mem_subcubeFinset, Subcube.dim_top, Fintype.card_fin]
  have hinter3 : (thirdLayerSet 3 1 ∩ subcubeToF2 3 ⊤).card = 3 := by
    have hcard := card_thirdLayerSet_inter_subcubeToF2 hc3 (1 : Fin 3)
    have hfree :
        (Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin 3))).freeFinset = Finset.univ := by
      rw [← Finset.coe_inj, Subcube.coe_freeFinset, Subcube.freeSet_top, Finset.coe_univ]
    have hw0 : ((Finset.univ \
        (Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin 3))).freeFinset).filter
        (fun i : Fin 3 ↦
          BooleanFunction.boolFunEquivZMod2 (Fin 3)
            (⊤ : Subcube (Fin 3)).lowerVertex i = 1)).card = 0 := by
      rw [hfree, Finset.sdiff_self, Finset.filter_empty, Finset.card_empty]
    dsimp only at hcard
    rw [hw0] at hcard
    have hres : thirdResidueCount 3 1 = 3 := by decide
    simpa [hres] using hcard
  have hinter4 : (thirdLayerSet 4 2 ∩ subcubeToF2 4 ⊤).card = 6 := by
    have hcard := card_thirdLayerSet_inter_subcubeToF2 hc4 (2 : Fin 3)
    have hfree :
        (Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin 4))).freeFinset = Finset.univ := by
      rw [← Finset.coe_inj, Subcube.coe_freeFinset, Subcube.freeSet_top, Finset.coe_univ]
    have hw0 : ((Finset.univ \
        (Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin 4))).freeFinset).filter
        (fun i : Fin 4 ↦
          BooleanFunction.boolFunEquivZMod2 (Fin 4)
            (⊤ : Subcube (Fin 4)).lowerVertex i = 1)).card = 0 := by
      rw [hfree, Finset.sdiff_self, Finset.filter_empty, Finset.card_empty]
    dsimp only at hcard
    rw [hw0] at hcard
    have hres : thirdResidueCount 4 2 = 6 := by decide
    simpa [hres] using hcard
  exact ⟨hm3, hsep3.1, hsep3.2.1, hsep3.2.2, hinter3,
    hm4, hsep4.1, hsep4.2.1, hsep4.2.2, hinter4⟩

/-- Joint non-vacuity for the `F2Vec 2`-projection construction at `d = 4, s = 4 = 2 ^ (4 - 2)`,
showing `flatLimit 4 4 ≤ 15 / 16 < 26 / 27 ≤ subcubeLimit 4 4` and an explicit 5-dimensional
column family `B` whose `0`-fiber meets `c = ⟨fun i ↦ if i.1 = 4 then some false else none⟩` in
`4` points. -/
theorem nonvacuity_f2TwoProj_d4 :
    flatLimit 4 4 ≤ 15 / 16 ∧
      (15 / 16 : ℝ) < 26 / 27 ∧
      (26 / 27 : ℝ) ≤ subcubeLimit 4 4 ∧
      flatLimit 4 4 < subcubeLimit 4 4 ∧
      let B : Fin 5 → {v : F2Vec 2 // v ≠ 0} := fun i ↦
        if i.1 = 0 then ⟨fun j ↦ if j.1 = 0 then 1 else 0, by decide⟩
        else ⟨fun j ↦ if j.1 = 1 then 1 else 0, by decide⟩
      let c : Subcube (Fin 5) := ⟨fun i ↦ if i.1 = 4 then some false else none⟩
      c ∈ subcubeFinset 5 4 ∧
      (f2TwoProjSet B 0 ∩ subcubeToF2 5 c).card = 4 := by
  have h2b := flatLimit_even_one_sub_bounds (d := 4) (s := 4) (j := 1) (k := 2)
    (by decide) odd_one (by decide)
  have hub_val : 1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-((2 : ℕ) : ℤ)) = 15 / 16 := by norm_num
  have hsub := one_sub_three_pow_le_subcubeLimit (d := 4) (by omega)
  have hsub_val : 1 - (3 : ℝ) ^ (1 - ((4 : ℕ) : ℤ)) = 26 / 27 := by norm_num
  rw [hub_val] at h2b
  rw [show 2 ^ (4 - 2) = 4 by decide, hsub_val] at hsub
  have hlt := flatLimit_lt_subcubeLimit_two_pow_sub_two (d := 4) (by omega)
  rw [show 2 ^ (4 - 2) = 4 by decide] at hlt
  let B : Fin 5 → {v : F2Vec 2 // v ≠ 0} := fun i ↦
    if i.1 = 0 then ⟨fun j ↦ if j.1 = 0 then 1 else 0, by decide⟩
    else ⟨fun j ↦ if j.1 = 1 then 1 else 0, by decide⟩
  let c : Subcube (Fin 5) := ⟨fun i ↦ if i.1 = 4 then some false else none⟩
  have hc_mem : c ∈ subcubeFinset 5 4 := by
    rw [mem_subcubeFinset, ← (Subcube.isFiniteDim_of_finite c).card_freeFinset]
    have hfree : (Subcube.isFiniteDim_of_finite c).freeFinset =
        Finset.univ.filter (fun i : Fin 5 ↦ i.1 ≠ 4) := by
      ext i
      rw [Subcube.mem_freeFinset_iff, Finset.mem_filter]
      simp [c]
    rw [hfree]
    decide
  have hnc : ¬ ∃ w : {v : F2Vec 2 // v ≠ 0},
      ∀ j : (Subcube.isFiniteDim_of_finite c).freeFinset, B j.1 = w := by
    rintro ⟨w, hw⟩
    have h0 : (0 : Fin 5) ∈ (Subcube.isFiniteDim_of_finite c).freeFinset := by
      rw [Subcube.mem_freeFinset_iff]; simp [c]
    have h1 : (1 : Fin 5) ∈ (Subcube.isFiniteDim_of_finite c).freeFinset := by
      rw [Subcube.mem_freeFinset_iff]; simp [c]
    have heq : B 0 = B 1 := (hw ⟨0, h0⟩).trans (hw ⟨1, h1⟩).symm
    have hvec : (B 0).1 0 = (B 1).1 0 := congr_fun (congrArg Subtype.val heq) 0
    revert hvec
    decide
  have hcard4 := card_f2TwoProjSet_inter_subcubeToF2_of_not_const (n := 5) (d := 4)
    (by omega) B 0 hc_mem hnc
  exact ⟨h2b.2, by norm_num, hsub, hlt, hc_mem, hcard4⟩

end JointNonVacuity

end Papers.arxiv_2604_13402
