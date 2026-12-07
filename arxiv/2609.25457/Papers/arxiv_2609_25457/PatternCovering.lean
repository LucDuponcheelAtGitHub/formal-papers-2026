module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2609_25457.Allocation
public import Papers.arxiv_2609_25457.Survivors

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2609_25457.PrimeEstimates

/-!
# Covering Prescribed Finite Sets While Keeping Prescribed Points Power-Free

Formalizes the uncovered subset $S \subseteq P$, absolute convergence of the small-prime and
exact-once logarithmic Euler series, strict positivity of the pattern probability
$\mathbb{P}(\mathcal{E}(P, \Sigma))$, the canonical-prime covering lower bound, and the full
allocation covering lower bound from Section 4.3 of Francesco Cellarosi, *Density of large holes
among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- **Uncovered pattern points & event identification**: `patternUncoveredFinset`,
  `patternUncoveredFinset_def`, `mem_patternUncoveredFinset_iff`,
  `mem_patternUncoveredFinset_iff_le`, `patternUncoveredFinset_subset`,
  `patternUncoveredFinset_congr`, `patternUncoveredFinset_anti_cutoff`,
  `patternUncoveredFinset_windowFinset`, `patternEvent_eq_setOf_subset`,
  `disjoint_of_patternUncovered_hyps`.
- **Absolute summability & Euler-product identities**:
  `summable_abs_log_one_sub_patternModCount`, `summable_log_one_sub_patternModCount`,
  `hasProd_one_sub_patternModCount_gt`, `tprod_one_sub_patternModCount_gt_pos`,
  `log_tprod_one_sub_patternModCount_gt`, `summable_card_div_pow_sub_patternModCount`,
  `summable_abs_log_one_sub_card_div_sub`, `summable_log_one_sub_card_div_sub`,
  `hasProd_one_sub_card_div_sub_gt`, `prod_primesUpTo_floor_pow_inv_eq_exp_theta`.
- **Pattern-covering probability & negative-logarithm bounds**:
  `patternCondEvent`, `patternCondEvent_def`, `measureReal_patternCondEvent`,
  `modelProb_patternEvent_ge_firstKPrimesAbove`, `modelProb_patternEvent_pos`,
  `neg_log_modelProb_patternEvent_le_firstKPrimesAbove`,
  `modelProb_patternEvent_ge_totalAllocWeight`,
  `neg_log_modelProb_patternEvent_le_totalAllocWeight`,
  `exists_pattern_lower`, `exists_pattern_prob_ge_exp`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{eq:pattern-uncovered}` (L2389–2393): `patternUncoveredFinset`,
  `mem_patternUncoveredFinset_iff`, `mem_patternUncoveredFinset_iff_le`,
  `patternUncoveredFinset_windowFinset`.
- `\label{eq:pattern-event}` (L2399–2403): `patternEvent_eq_setOf_subset`,
  `disjoint_of_patternUncovered_hyps`.
- `\label{prop:pattern-lower}` (`\label{eq:pattern-lower}`, L2382–2539):
  `summable_abs_log_one_sub_patternModCount`, `summable_abs_log_one_sub_card_div_sub`,
  `patternCondEvent`, `measureReal_patternCondEvent`,
  `modelProb_patternEvent_ge_firstKPrimesAbove`, `modelProb_patternEvent_pos`,
  `neg_log_modelProb_patternEvent_le_firstKPrimesAbove`,
  `modelProb_patternEvent_ge_totalAllocWeight`,
  `neg_log_modelProb_patternEvent_le_totalAllocWeight`,
  `exists_pattern_lower`, `exists_pattern_prob_ge_exp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Function Topology

/-! ### Uncovered subset of a prescribed finite pattern -/

section UncoveredPattern

/-- Subset $S = P \setminus \bigcup_{p \le y} (v_p + (p^r\mathbb{Z})^d)$ of points in a finite set
$P \subseteq \mathbb{Z}^d$ avoiding the prescribed residue classes $v_p$ for all primes
$p \le y$. -/
noncomputable def patternUncoveredFinset (d r : ℕ) (P : Finset (Fin d → ℤ)) (y : ℝ)
    (v : ModelSpace d r) : Finset (Fin d → ℤ) :=
  P.filter fun n ↦ ∀ p ∈ primesUpTo ⌊y⌋₊, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p

theorem patternUncoveredFinset_def (d r : ℕ) (P : Finset (Fin d → ℤ)) (y : ℝ)
    (v : ModelSpace d r) :
    patternUncoveredFinset d r P y v = P.filter fun n ↦
      ∀ p ∈ primesUpTo ⌊y⌋₊, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p := by rfl

@[simp, grind =]
theorem mem_patternUncoveredFinset_iff {d r : ℕ} {P : Finset (Fin d → ℤ)} {y : ℝ}
    {v : ModelSpace d r} {n : Fin d → ℤ} :
    n ∈ patternUncoveredFinset d r P y v ↔
      n ∈ P ∧ ∀ p ∈ primesUpTo ⌊y⌋₊, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p := by
  simp [patternUncoveredFinset]

/-- Characterization of `patternUncoveredFinset` directly in terms of $(p : \mathbb{R}) \le y$. -/
theorem mem_patternUncoveredFinset_iff_le {d r : ℕ} {P : Finset (Fin d → ℤ)} {y : ℝ}
    {v : ModelSpace d r} {n : Fin d → ℤ} :
    n ∈ patternUncoveredFinset d r P y v ↔
      n ∈ P ∧ ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ≤ y →
        (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p := by
  rw [mem_patternUncoveredFinset_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun p ↦
    imp_congr_left (mem_primesUpTo_floor_iff p y)

/-- Every uncovered point of `P` belongs to `P`. -/
theorem patternUncoveredFinset_subset (d r : ℕ) (P : Finset (Fin d → ℤ)) (y : ℝ)
    (v : ModelSpace d r) : patternUncoveredFinset d r P y v ⊆ P :=
  Finset.filter_subset _ P

/-- `patternUncoveredFinset` depends on `v p` only for primes $p \le y$. -/
theorem patternUncoveredFinset_congr {d r : ℕ} {P : Finset (Fin d → ℤ)} {y : ℝ}
    {v₁ v₂ : ModelSpace d r} (hv : ∀ p ∈ primesUpTo ⌊y⌋₊, v₁ p = v₂ p) :
    patternUncoveredFinset d r P y v₁ = patternUncoveredFinset d r P y v₂ := by
  ext n; simp only [mem_patternUncoveredFinset_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun p ↦ imp_congr_right fun hp ↦ by rw [hv p hp]

/-- Increasing the small-prime cutoff shrinks `patternUncoveredFinset`. -/
theorem patternUncoveredFinset_anti_cutoff {d r : ℕ} {P : Finset (Fin d → ℤ)} {y₁ y₂ : ℝ}
    (hy : y₁ ≤ y₂) (v : ModelSpace d r) :
    patternUncoveredFinset d r P y₂ v ⊆ patternUncoveredFinset d r P y₁ v := fun _ hn ↦ by
  rw [mem_patternUncoveredFinset_iff_le] at hn ⊢
  exact ⟨hn.1, fun p hp ↦ hn.2 p (hp.trans hy)⟩

/-- Specializing `patternUncoveredFinset` to `windowFinset d q R` recovers `uncoveredFinset`. -/
theorem patternUncoveredFinset_windowFinset (d r : ℕ) (q : ℝ≥0∞) (R y : ℝ)
    (v : ModelSpace d r) :
    patternUncoveredFinset d r (windowFinset d q R) y v = uncoveredFinset d r q R y v := by
  ext n; simp

/-- Set-inclusion form of `patternEvent d r T P`: `T` is the prescribed $r$-free set
($T \subseteq \mathcal{V}_\omega$) and `P` is the prescribed non-$r$-free set
($P \subseteq \mathcal{W}_\omega$). -/
theorem patternEvent_eq_setOf_subset (d r : ℕ) (P T : Finset (Fin d → ℤ)) :
    {ω : ModelSpace d r |
      (P : Set (Fin d → ℤ)) ⊆ randomNonRFree d r ω ∧
        (T : Set (Fin d → ℤ)) ⊆ randomRFree d r ω} = patternEvent d r T P := by
  ext ω; simp [Set.subset_def, and_comm]

/-- If `v` avoids `T` modulo $p^r$ for all primes $p \le y$ and no coset modulo $p^r$ meets both
`patternUncoveredFinset d r P y v` and `T` for primes $p > t$, then `P` and `T` are disjoint. -/
theorem disjoint_of_patternUncovered_hyps {d r : ℕ} {P T : Finset (Fin d → ℤ)} {y t : ℝ}
    {v : ModelSpace d r}
    (hvT : ∀ p ∈ primesUpTo ⌊y⌋₊, ∀ m ∈ T, (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p)
    (hST : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ patternUncoveredFinset d r P y v, ∀ m ∈ T,
      (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
        (fun i ↦ (m i : ZMod ((p : ℕ) ^ r)))) :
    Disjoint P T := by
  classical
  rw [Finset.disjoint_left]
  intro x hxP hxT
  by_cases hxS : x ∈ patternUncoveredFinset d r P y v
  · exact hST (nthPrimeAbove t 0) (lt_nthPrimeAbove t 0) x hxS x hxT rfl
  · rw [mem_patternUncoveredFinset_iff, not_and] at hxS
    have hcov := hxS hxP
    push Not at hcov
    obtain ⟨p, hp, hxp⟩ := hcov
    exact hvT p hp x hxT hxp

end UncoveredPattern

/-! ### Absolute summability of logarithmic Euler series and Chebyshev $\theta$ identity -/

section SeriesAndEulerProducts

private lemma patternModCount_div_pow_bounds {d r : ℕ} {T : Finset (Fin d → ℤ)} {p : Nat.Primes}
    (h : patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    0 ≤ (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) ∧
      (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) < 1 := by
  have hpow_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) := pow_pos (Nat.cast_pos.mpr p.prop.pos) _
  have hc_real : (patternModCount d r T p : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) := by exact_mod_cast h
  exact ⟨by positivity, (div_lt_one hpow_pos).mpr hc_real⟩

private lemma card_div_pow_sub_patternModCount_bounds {d r K : ℕ} {T : Finset (Fin d → ℤ)}
    {p : Nat.Primes} (h : K + patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    0 < ((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ) ∧
      0 ≤ (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)) ∧
      (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)) < 1 := by
  have hlt_real : (K : ℝ) + (patternModCount d r T p : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) := by
    exact_mod_cast h
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hden_pos : 0 < ((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ) := by linarith
  exact ⟨hden_pos, div_nonneg hK_nn hden_pos.le, (div_lt_one hden_pos).mpr (by linarith)⟩

/-- Absolute convergence of $\sum_{p > y} |\log(1 - c_T(p)/p^{dr})|$ when $dr > 1$ and
$c_T(p) < p^{dr}$ for all primes $p > y$. -/
theorem summable_abs_log_one_sub_patternModCount {d r : ℕ} (hdr : 1 < d * r)
    (T : Finset (Fin d → ℤ)) (y : ℝ)
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    Summable (fun p : Nat.Primes ↦
      if y < (p : ℝ) then
        |Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))|
      else 0) := by
  let f (p : Nat.Primes) : ℝ :=
    if y < (p : ℝ) then -((patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)) else 0
  have hf_sum : Summable f := by
    have hite : Summable (fun p : Nat.Primes ↦
        if y < (p : ℝ) then (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) else 0) :=
      (summable_patternAvoid_ratio hdr T).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    exact hite.neg.congr fun p ↦ by dsimp only [f]; split_ifs <;> ring
  refine (Real.summable_log_one_add_of_summable hf_sum).neg.congr fun p ↦ ?_
  dsimp only [f]
  split_ifs with hp
  · obtain ⟨hdiv_nn, hdiv_lt⟩ := patternModCount_div_pow_bounds (hc p hp)
    rw [abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith)), ← sub_eq_add_neg]
  · simp

/-- Summability of $\sum_{p > y} \log(1 - c_T(p)/p^{dr})$ when $dr > 1$ and $c_T(p) < p^{dr}$
for all primes $p > y$. -/
theorem summable_log_one_sub_patternModCount {d r : ℕ} (hdr : 1 < d * r)
    (T : Finset (Fin d → ℤ)) (y : ℝ)
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    Summable (fun p : Nat.Primes ↦
      if y < (p : ℝ) then
        Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
      else 0) :=
  Summable.of_norm ((summable_abs_log_one_sub_patternModCount hdr T y hc).congr fun _ ↦ by
    split_ifs <;> simp)

/-- Convergence of the truncated Euler product $\prod_{p > y} (1 - c_T(p)/p^{dr})$ to the
exponential of its log series. -/
theorem hasProd_one_sub_patternModCount_gt {d r : ℕ} (hdr : 1 < d * r)
    (T : Finset (Fin d → ℤ)) (y : ℝ)
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    HasProd
      (fun p : Nat.Primes ↦
        if y < (p : ℝ) then 1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) else 1)
      (Real.exp (∑' p : Nat.Primes,
        if y < (p : ℝ) then
          Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
        else 0)) := by
  refine Real.hasProd_of_hasSum_log (fun p ↦ ?_)
    ((summable_log_one_sub_patternModCount hdr T y hc).hasSum.congr_fun fun _ ↦ by
      split_ifs <;> simp)
  split_ifs with hp
  · linarith [(patternModCount_div_pow_bounds (hc p hp)).2]
  · exact zero_lt_one

/-- Strict positivity of $\prod'_{p > y} (1 - c_T(p)/p^{dr})$ when $dr > 1$ and
$c_T(p) < p^{dr}$ for all primes $p > y$. -/
theorem tprod_one_sub_patternModCount_gt_pos {d r : ℕ} (hdr : 1 < d * r)
    (T : Finset (Fin d → ℤ)) (y : ℝ)
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    0 < ∏' p : Nat.Primes,
      (if y < (p : ℝ) then
        1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) else 1) := by
  rw [(hasProd_one_sub_patternModCount_gt hdr T y hc).tprod_eq]; exact Real.exp_pos _

/-- Logarithm of $\prod'_{p > y} (1 - c_T(p)/p^{dr})$ equals the series
$\sum'_{p > y} \log(1 - c_T(p)/p^{dr})$. -/
theorem log_tprod_one_sub_patternModCount_gt {d r : ℕ} (hdr : 1 < d * r)
    (T : Finset (Fin d → ℤ)) (y : ℝ)
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    Real.log (∏' p : Nat.Primes,
      (if y < (p : ℝ) then
        1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) else 1)) =
      ∑' p : Nat.Primes,
        if y < (p : ℝ) then
          Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
        else 0 := by
  rw [(hasProd_one_sub_patternModCount_gt hdr T y hc).tprod_eq, Real.log_exp]

/-- Summability of $\sum_{p > t} K / (p^{dr} - c_T(p))$ for finite $T \subseteq \mathbb{Z}^d$
whenever $dr > 1$. -/
theorem summable_card_div_pow_sub_patternModCount {d r : ℕ} (hdr : 1 < d * r) (K : ℕ)
    (T : Finset (Fin d → ℤ)) (t : ℝ) :
    Summable (fun p : Nat.Primes ↦
      if t < (p : ℝ) then
        (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ))
      else 0) := by
  let g (p : Nat.Primes) : ℝ :=
    if t < (p : ℝ) then (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)) else 0
  let M : ℕ := 2 * T.card
  let g_fin (p : Nat.Primes) : ℝ := if p ∈ primesUpTo M then g p else 0
  let g_tail (p : Nat.Primes) : ℝ := if p ∈ primesUpTo M then 0 else g p
  have hfin : Summable g_fin :=
    summable_of_ne_finset_zero (s := primesUpTo M) fun p hp ↦ by simp only [g_fin, hp, ↓reduceIte]
  have hhdr : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hpow_sum : Summable (fun p : Nat.Primes ↦
      2 * (K : ℝ) * (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹) :=
    ((summable_prime_gt_rpow_inv 0 hhdr).congr fun p ↦ by
      simp [Nat.cast_pos.mpr p.prop.pos]).mul_left (2 * (K : ℝ))
  have h2c_lt_of_notMem {p : Nat.Primes} (hpM : p ∉ primesUpTo M) :
      2 * (patternModCount d r T p : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) := by
    have hp_gt : M < (p : ℕ) := not_le.mp (mt mem_primesUpTo_iff.mpr hpM)
    have hp_le_pow : (p : ℕ) ≤ (p : ℕ) ^ (d * r) := Nat.le_self_pow (by omega) (p : ℕ)
    have hc_le : patternModCount d r T p ≤ T.card := patternModCount_le_card d r T p
    exact_mod_cast (by omega : 2 * patternModCount d r T p < (p : ℕ) ^ (d * r))
  have htail : Summable g_tail := by
    refine hpow_sum.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
    · dsimp only [g_tail, g]
      split_ifs with hpM hpt
      · exact le_rfl
      · have h2c := h2c_lt_of_notMem hpM
        have hc_nn : (0 : ℝ) ≤ (patternModCount d r T p : ℝ) := Nat.cast_nonneg _
        exact div_nonneg (Nat.cast_nonneg K) (by linarith)
      · exact le_rfl
    · dsimp only [g_tail, g]
      split_ifs with hpM hpt
      · positivity
      · have h2c := h2c_lt_of_notMem hpM
        have hpow_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) :=
          pow_pos (Nat.cast_pos.mpr p.prop.pos) _
        rw [Real.rpow_natCast]
        calc (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ))
            ≤ (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) / 2) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg K) (half_pos hpow_pos) (by linarith)
          _ = 2 * (K : ℝ) * (((p : ℕ) : ℝ) ^ (d * r))⁻¹ := by field_simp [hpow_pos.ne']
      · positivity
  refine (hfin.add htail).congr fun p ↦ ?_
  change g_fin p + g_tail p = g p
  dsimp only [g_fin, g_tail]
  split_ifs <;> simp

/-- Absolute convergence of $\sum_{p > t} |\log(1 - K / (p^{dr} - c_T(p)))|$ when $dr > 1$ and
$K + c_T(p) < p^{dr}$ for all primes $p > t$. -/
theorem summable_abs_log_one_sub_card_div_sub {d r : ℕ} (hdr : 1 < d * r) (K : ℕ)
    (T : Finset (Fin d → ℤ)) (t : ℝ)
    (hKc : ∀ p : Nat.Primes, t < (p : ℝ) → K + patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    Summable (fun p : Nat.Primes ↦
      if t < (p : ℝ) then
        |Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)))|
      else 0) := by
  let f (p : Nat.Primes) : ℝ :=
    if t < (p : ℝ) then
      -((K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)))
    else 0
  have hf_sum : Summable f :=
    (summable_card_div_pow_sub_patternModCount hdr K T t).neg.congr fun p ↦ by
      dsimp only [f]; split_ifs <;> ring
  refine (Real.summable_log_one_add_of_summable hf_sum).neg.congr fun p ↦ ?_
  dsimp only [f]
  split_ifs with hp
  · obtain ⟨_, hdiv_nn, hdiv_lt⟩ := card_div_pow_sub_patternModCount_bounds (hKc p hp)
    rw [abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith)), ← sub_eq_add_neg]
  · simp

/-- Summability of $\sum_{p > t} \log(1 - K / (p^{dr} - c_T(p)))$ when $dr > 1$ and
$K + c_T(p) < p^{dr}$ for all primes $p > t$. -/
theorem summable_log_one_sub_card_div_sub {d r : ℕ} (hdr : 1 < d * r) (K : ℕ)
    (T : Finset (Fin d → ℤ)) (t : ℝ)
    (hKc : ∀ p : Nat.Primes, t < (p : ℝ) → K + patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    Summable (fun p : Nat.Primes ↦
      if t < (p : ℝ) then
        Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)))
      else 0) :=
  Summable.of_norm ((summable_abs_log_one_sub_card_div_sub hdr K T t hKc).congr fun _ ↦ by
    split_ifs <;> simp)

/-- Convergence of the exact-once conditional survival product
$\prod_{p > t} (1 - K / (p^{dr} - c_T(p)))$ to the exponential of its log series. -/
theorem hasProd_one_sub_card_div_sub_gt {d r : ℕ} (hdr : 1 < d * r) (K : ℕ)
    (T : Finset (Fin d → ℤ)) (t : ℝ)
    (hKc : ∀ p : Nat.Primes, t < (p : ℝ) → K + patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    HasProd
      (fun p : Nat.Primes ↦
        if t < (p : ℝ) then
          1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ))
        else 1)
      (Real.exp (∑' p : Nat.Primes,
        if t < (p : ℝ) then
          Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)))
        else 0)) := by
  refine Real.hasProd_of_hasSum_log (fun p ↦ ?_)
    ((summable_log_one_sub_card_div_sub hdr K T t hKc).hasSum.congr_fun fun _ ↦ by
      split_ifs <;> simp)
  split_ifs with hp
  · linarith [(card_div_pow_sub_patternModCount_bounds (hKc p hp)).2.2]
  · exact zero_lt_one

/-- Identity $\prod_{p \le y} p^{-s} = \exp(-s \theta(y))$ relating the small-prime product over
`primesUpTo ⌊y⌋₊` to Chebyshev's function `Chebyshev.theta y`. -/
theorem prod_primesUpTo_floor_pow_inv_eq_exp_theta (s : ℕ) (y : ℝ) :
    (∏ p ∈ primesUpTo ⌊y⌋₊, (((p : ℕ) : ℝ) ^ s)⁻¹) =
      Real.exp (-(s : ℝ) * Chebyshev.theta y) := by
  have himg : (primesUpTo ⌊y⌋₊).image (fun p : Nat.Primes ↦ (p : ℕ)) = Nat.primesLE ⌊y⌋₊ := by
    ext n; simp only [Finset.mem_image, mem_primesUpTo_iff, Nat.mem_primesLE]
    exact ⟨fun ⟨p, hpy, hp⟩ ↦ ⟨hp ▸ hpy, hp ▸ p.prop⟩, fun ⟨hny, hn⟩ ↦ ⟨⟨n, hn⟩, hny, rfl⟩⟩
  have hsum_log : (∑ p ∈ primesUpTo ⌊y⌋₊, Real.log ((p : ℕ) : ℝ)) = Chebyshev.theta y := by
    rw [Chebyshev.theta_eq_sum_primesLE, ← himg]
    exact (Finset.sum_image (f := fun n : ℕ ↦ Real.log (n : ℝ))
      fun _ _ _ _ h ↦ Nat.Primes.coe_nat_injective h).symm
  have hfac : ∀ p ∈ primesUpTo ⌊y⌋₊,
      (((p : ℕ) : ℝ) ^ s)⁻¹ = Real.exp (-(s : ℝ) * Real.log ((p : ℕ) : ℝ)) := fun p _ ↦ by
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
    rw [← Real.exp_log (inv_pos.mpr (pow_pos hp_pos s)), Real.log_inv, Real.log_pow]
    ring_nf
  rw [Finset.prod_congr rfl hfac, ← Real.exp_sum, ← Finset.mul_sum, hsum_log]

end SeriesAndEulerProducts

/-! ### Direct cylinder-measure lower bounds for `patternEvent` -/

section PatternCoveringBounds

private abbrev modCoord (d r : ℕ) (p : Nat.Primes) (x : Fin d → ℤ) : PrimeCoord d r p :=
  fun i ↦ (x i : ZMod ((p : ℕ) ^ r))

private noncomputable def resFinset (d r : ℕ) (U : Finset (Fin d → ℤ)) (p : Nat.Primes) :
    Finset (PrimeCoord d r p) :=
  U.image (modCoord d r p)

private lemma card_resFinset_eq (d r : ℕ) (U : Finset (Fin d → ℤ)) (p : Nat.Primes) :
    (resFinset d r U p).card = patternModCount d r U p := by
  rw [patternModCount_def]; rfl

private lemma measurableSet_primeCoord_singleton {d r : ℕ} {p : Nat.Primes}
    (u : PrimeCoord d r p) : MeasurableSet ({u} : Set (PrimeCoord d r p)) := by
  rw [show ({u} : Set (PrimeCoord d r p)) =
      ⋂ i : Fin d, (fun w : PrimeCoord d r p ↦ w i) ⁻¹' {u i} from by ext w; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply i)

private lemma measurableSet_primeCoord_finset_compl {d r : ℕ} {p : Nat.Primes}
    (A : Finset (PrimeCoord d r p)) : MeasurableSet (A : Set (PrimeCoord d r p))ᶜ := by
  refine MeasurableSet.compl ?_
  rw [show (A : Set (PrimeCoord d r p)) = ⋃ u ∈ A, {u} from by ext u; simp]
  exact Finset.measurableSet_biUnion _ fun u _ ↦ measurableSet_primeCoord_singleton u

private lemma measureReal_primeUnif_compl_finset (d r : ℕ) (p : Nat.Primes)
    (A : Finset (PrimeCoord d r p)) :
    (primeUnif d r p).real (A : Set (PrimeCoord d r p))ᶜ =
      1 - (A.card : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) := by
  have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
  have hA_meas : MeasurableSet (A : Set (PrimeCoord d r p)) := by
    rw [show (A : Set (PrimeCoord d r p)) = ⋃ u ∈ A, {u} from by ext u; simp]
    exact Finset.measurableSet_biUnion _ fun u _ ↦ measurableSet_primeCoord_singleton u
  have hm : primeUnif d r p (A : Set (PrimeCoord d r p)) =
      (A.card : ℝ≥0∞) * (((p : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹ := by
    rw [show (A : Set (PrimeCoord d r p)) = ⋃ u ∈ A, {u} from by ext u; simp,
      measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun u _ ↦ measurableSet_primeCoord_singleton u)]
    simp [primeUnif_singleton]
  have hcard_le : A.card ≤ (p : ℕ) ^ (d * r) := by
    calc A.card ≤ Fintype.card (PrimeCoord d r p) := Finset.card_le_univ A
      _ = ((p : ℕ) ^ r) ^ d := by simp [ZMod.card, Fintype.card_fin]
      _ = (p : ℕ) ^ (d * r) := by rw [← pow_mul, mul_comm]
  have hle : (A.card : ℝ≥0∞) * (((p : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹ ≤ 1 := by
    calc (A.card : ℝ≥0∞) * (((p : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹
        ≤ (((p : ℕ) : ℝ≥0∞) ^ (d * r)) * (((p : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹ := by
          gcongr; exact_mod_cast hcard_le
      _ = 1 := ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  rw [measureReal_def, prob_compl_eq_one_sub hA_meas, hm,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_mul_inv]

private lemma hasProd_measureReal_pi_univ (d r : ℕ)
    (C : ∀ p : Nat.Primes, Set (PrimeCoord d r p))
    (hC : ∀ p : Nat.Primes, MeasurableSet (C p)) :
    HasProd (fun p : Nat.Primes ↦ (primeUnif d r p).real (C p))
      ((modelProb d r).real (Set.univ.pi C)) := by
  let g (p : Nat.Primes) : ℝ≥0∞ := primeUnif d r p (C p)
  have hmeas : modelProb d r (Set.univ.pi C) = ∏' p : Nat.Primes, g p := by
    rw [modelProb_def]; exact Measure.infinitePi_pi_univ (primeUnif d r) hC
  have htend_enn : Tendsto (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, g p)
      atTop (𝓝 (∏' p : Nat.Primes, g p)) := by
    rw [ENNReal.tprod_eq_iInf_prod (by simp [g, prob_le_one])]
    exact tendsto_atTop_iInf (Finset.prod_anti_set_of_le_one (by simp [g, prob_le_one]))
  have htend_real : Tendsto (fun s : Finset Nat.Primes ↦ (∏ p ∈ s, g p).toReal)
      atTop (𝓝 (∏' p : Nat.Primes, g p).toReal) :=
    (ENNReal.tendsto_toReal (hmeas ▸ measure_ne_top _ _)).comp htend_enn
  rw [HasProd, SummationFilter.unconditional_filter, measureReal_def, hmeas]
  exact htend_real.congr fun s ↦ by simp only [g, ENNReal.toReal_prod, measureReal_def]

private lemma prod_le_measureReal_pi_univ {d r : ℕ}
    (C : ∀ p : Nat.Primes, Set (PrimeCoord d r p))
    (hC : ∀ p : Nat.Primes, MeasurableSet (C p))
    (b : Nat.Primes → ℝ) {B : ℝ} (hb : HasProd b B)
    (hb_nn : ∀ p, 0 ≤ b p)
    (hle : ∀ p, b p ≤ (primeUnif d r p).real (C p)) :
    B ≤ (modelProb d r).real (Set.univ.pi C) := by
  have ha := hasProd_measureReal_pi_univ d r C hC
  rw [HasProd, SummationFilter.unconditional_filter] at ha hb
  exact le_of_tendsto_of_tendsto' hb ha fun s ↦
    Finset.prod_le_prod₀ (fun p _ ↦ hb_nn p) (fun p _ ↦ hle p)

private lemma hasProd_of_forall_notMem_eq_one {α : Type*} (F : Finset α) (f : α → ℝ)
    (hf : ∀ x ∉ F, f x = 1) : HasProd f (∏ x ∈ F, f x) := by
  classical
  rw [HasProd, SummationFilter.unconditional_filter]
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨F, fun _ hs ↦
    Finset.prod_subset hs fun x _ hxF ↦ hf x hxF⟩)

private lemma hasProd_primesUpTo_floor_pow_inv (s : ℕ) (y : ℝ) :
    HasProd (fun p : Nat.Primes ↦ if p ∈ primesUpTo ⌊y⌋₊ then (((p : ℕ) : ℝ) ^ s)⁻¹ else 1)
      (Real.exp (-(s : ℝ) * Chebyshev.theta y)) := by
  have hp := hasProd_of_forall_notMem_eq_one (primesUpTo ⌊y⌋₊)
    (fun p : Nat.Primes ↦ if p ∈ primesUpTo ⌊y⌋₊ then (((p : ℕ) : ℝ) ^ s)⁻¹ else 1)
    (fun _ hp ↦ by simp only [hp, ↓reduceIte])
  have hprod : (∏ p ∈ primesUpTo ⌊y⌋₊,
      if p ∈ primesUpTo ⌊y⌋₊ then (((p : ℕ) : ℝ) ^ s)⁻¹ else 1) =
      Real.exp (-(s : ℝ) * Chebyshev.theta y) :=
    (Finset.prod_congr rfl fun _ hp ↦ by simp only [hp, ↓reduceIte]).trans
      (prod_primesUpTo_floor_pow_inv_eq_exp_theta s y)
  rwa [hprod] at hp

private lemma mem_randomRFree_of_ne_modCoord {d r : ℕ} {ω : ModelSpace d r} {m : Fin d → ℤ}
    (h : ∀ p : Nat.Primes, modCoord d r p m ≠ ω p) : m ∈ randomRFree d r ω := by
  rw [mem_randomRFree_iff]; intro p; by_contra hall; push Not at hall; exact h p (funext hall)

/-- Conditioning event $B = \bigcap_{p \le y} \{U_p = v_p\} \cap \bigcap_{p > y}
\{U_p \notin (T \bmod p^r)\}$ prescribing small-prime residue classes and avoiding $T$ at all
primes exceeding $y$. -/
noncomputable def patternCondEvent (d r : ℕ) (T : Finset (Fin d → ℤ)) (y : ℝ)
    (v : ModelSpace d r) : Set (ModelSpace d r) :=
  Set.univ.pi fun p : Nat.Primes ↦
    if p ∈ primesUpTo ⌊y⌋₊ then {v p}
    else ((T.image fun m i ↦ (m i : ZMod ((p : ℕ) ^ r)) : Finset (PrimeCoord d r p)) :
      Set (PrimeCoord d r p))ᶜ

theorem patternCondEvent_def (d r : ℕ) (T : Finset (Fin d → ℤ)) (y : ℝ)
    (v : ModelSpace d r) :
    patternCondEvent d r T y v = Set.univ.pi fun p : Nat.Primes ↦
      if p ∈ primesUpTo ⌊y⌋₊ then {v p}
      else ((T.image fun m i ↦ (m i : ZMod ((p : ℕ) ^ r)) : Finset (PrimeCoord d r p)) :
        Set (PrimeCoord d r p))ᶜ := by rfl

/-- Exact probability $\mathbb{P}(B) = \exp(-s\theta(y)) \prod'_{p > y} (1 - c_T(p)/p^s)$ of
`patternCondEvent` when $dr > 1$ and $c_T(p) < p^{dr}$ for all primes $p > y$. -/
theorem measureReal_patternCondEvent {d r : ℕ} (hdr : 1 < d * r) (T : Finset (Fin d → ℤ))
    (y : ℝ) (v : ModelSpace d r)
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    (modelProb d r).real (patternCondEvent d r T y v) =
      Real.exp (-((d * r : ℕ) : ℝ) * Chebyshev.theta y) *
        ∏' p : Nat.Primes,
          (if y < (p : ℝ) then
            1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)
          else 1) := by
  let C (p : Nat.Primes) : Set (PrimeCoord d r p) :=
    if p ∈ primesUpTo ⌊y⌋₊ then {v p} else (resFinset d r T p : Set (PrimeCoord d r p))ᶜ
  have hmeas : ∀ p : Nat.Primes, MeasurableSet (C p) := fun p ↦ by
    dsimp only [C]; split_ifs
    · exact measurableSet_primeCoord_singleton _
    · exact measurableSet_primeCoord_finset_compl _
  have ha := hasProd_measureReal_pi_univ d r C hmeas
  have hb_tail := hasProd_one_sub_patternModCount_gt hdr T y hc
  have hb := (hasProd_primesUpTo_floor_pow_inv (d * r) y).mul hb_tail
  have hfg : (fun p : Nat.Primes ↦ (primeUnif d r p).real (C p)) =
      fun p : Nat.Primes ↦
        (if p ∈ primesUpTo ⌊y⌋₊ then (((p : ℕ) : ℝ) ^ (d * r))⁻¹ else 1) *
          if y < (p : ℝ) then
            1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)
          else 1 := by
    ext p; dsimp only [C]
    by_cases hp : p ∈ primesUpTo ⌊y⌋₊
    · have hny : ¬ (y < (p : ℝ)) := not_lt.mpr ((mem_primesUpTo_floor_iff p y).mp hp)
      simp only [hp, hny, ↓reduceIte, measureReal_primeUnif_singleton, mul_one]
    · have hy : y < (p : ℝ) := not_le.mp (mt (mem_primesUpTo_floor_iff p y).mpr hp)
      simp only [hp, hy, ↓reduceIte, measureReal_primeUnif_compl_finset, card_resFinset_eq,
        one_mul]
  rw [patternCondEvent_def]
  change (modelProb d r).real (Set.univ.pi C) = _
  rw [← ha.tprod_eq, hfg, hb.tprod_eq, hb_tail.tprod_eq]

private lemma card_mul_le_measureReal_of_pairwiseDisjoint {d r : ℕ} {β : Type*} [Fintype β]
    (E : β → Set (ModelSpace d r))
    (hmeas : ∀ b, MeasurableSet (E b))
    (hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset β)) E)
    {U : Set (ModelSpace d r)} (hsub : ∀ b, E b ⊆ U)
    {w : ℝ} (hw : ∀ b, w ≤ (modelProb d r).real (E b)) :
    (Fintype.card β : ℝ) * w ≤ (modelProb d r).real U := by
  calc (Fintype.card β : ℝ) * w
      = ∑ _b ∈ (Finset.univ : Finset β), w := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ b ∈ (Finset.univ : Finset β), (modelProb d r).real (E b) :=
        Finset.sum_le_sum fun b _ ↦ hw b
    _ ≤ (modelProb d r).real U := by
        rw [← measureReal_biUnion_finset hdisj (fun b _ ↦ hmeas b)]
        exact measureReal_mono (Set.iUnion₂_subset fun b _ ↦ hsub b)

private lemma card_mul_sum_le_measureReal_of_pairwiseDisjoint {d r : ℕ} {α β : Type*} [Fintype β]
    (E : α × β → Set (ModelSpace d r))
    (hmeas : ∀ x, MeasurableSet (E x))
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set (α × β)) E)
    {U : Set (ModelSpace d r)} (hsub : ∀ x, E x ⊆ U)
    (w : α → ℝ) (hw : ∀ a b, w a ≤ (modelProb d r).real (E (a, b))) (F : Finset α) :
    (Fintype.card β : ℝ) * (∑ a ∈ F, w a) ≤ (modelProb d r).real U := by
  calc (Fintype.card β : ℝ) * (∑ a ∈ F, w a)
      = ∑ a ∈ F, ∑ _b ∈ (Finset.univ : Finset β), w a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ a ∈ F, ∑ b ∈ (Finset.univ : Finset β), (modelProb d r).real (E (a, b)) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hw a b
    _ = ∑ x ∈ F ×ˢ (Finset.univ : Finset β), (modelProb d r).real (E x) := by
        rw [Finset.sum_product]
    _ ≤ (modelProb d r).real U := by
        rw [← measureReal_biUnion_finset (hdisj.subset (Set.subset_univ _)) (fun x _ ↦ hmeas x)]
        exact measureReal_mono (Set.iUnion₂_subset fun x _ ↦ hsub x)

private noncomputable def finEquivFinset {α : Type*} (U : Finset α) {K : ℕ} (hK : U.card = K) :
    Fin K ≃ U :=
  (U.equivFinOfCardEq hK).symm

private noncomputable def canonCoordSet (d r : ℕ) (T S : Finset (Fin d → ℤ)) (y t : ℝ)
    (v : ModelSpace d r) (σ : Equiv.Perm (Fin S.card)) (p : Nat.Primes) :
    Set (PrimeCoord d r p) :=
  if p ∈ primesUpTo ⌊y⌋₊ then {v p}
  else if h : ∃ j : Fin S.card, firstKPrimesAbove t S.card j = p then
    {modCoord d r p (finEquivFinset S rfl (σ.symm h.choose)).1}
  else (resFinset d r T p : Set (PrimeCoord d r p))ᶜ

private lemma measurableSet_canonCoordSet (d r : ℕ) (T S : Finset (Fin d → ℤ)) (y t : ℝ)
    (v : ModelSpace d r) (σ : Equiv.Perm (Fin S.card)) (p : Nat.Primes) :
    MeasurableSet (canonCoordSet d r T S y t v σ p) := by
  dsimp only [canonCoordSet]
  split_ifs
  · exact measurableSet_primeCoord_singleton _
  · exact measurableSet_primeCoord_singleton _
  · exact measurableSet_primeCoord_finset_compl _

private lemma canonCoordSet_firstKPrimesAbove {d r : ℕ} (T S : Finset (Fin d → ℤ)) {y t : ℝ}
    (hyt : y ≤ t) (v : ModelSpace d r) (σ : Equiv.Perm (Fin S.card)) (j : Fin S.card) :
    canonCoordSet d r T S y t v σ (firstKPrimesAbove t S.card j) =
      {modCoord d r (firstKPrimesAbove t S.card j) (finEquivFinset S rfl (σ.symm j)).1} := by
  have hnot : firstKPrimesAbove t S.card j ∉ primesUpTo ⌊y⌋₊ := fun hj ↦ by
    linarith [(mem_primesUpTo_floor_iff _ y).mp hj, lt_firstKPrimesAbove t S.card j]
  have hinj : Function.Injective (firstKPrimesAbove t S.card) := fun _ _ h ↦
    (firstKPrimesAbove_strictMono t S.card).injective
      (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)
  dsimp only [canonCoordSet]
  split_ifs with h1
  · rw [hinj h1.choose_spec]
  · exact absurd ⟨j, rfl⟩ h1

private lemma canonCoordSet_pi_subset_patternEvent {d r : ℕ} {P T : Finset (Fin d → ℤ)}
    {y t : ℝ} (hyt : y ≤ t) (v : ModelSpace d r)
    (hvT : ∀ p ∈ primesUpTo ⌊y⌋₊, ∀ m ∈ T, (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p)
    (hST : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ patternUncoveredFinset d r P y v, ∀ m ∈ T,
      (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
        (fun i ↦ (m i : ZMod ((p : ℕ) ^ r))))
    (σ : Equiv.Perm (Fin (patternUncoveredFinset d r P y v).card)) :
    Set.univ.pi (canonCoordSet d r T (patternUncoveredFinset d r P y v) y t v σ) ⊆
      patternEvent d r T P := by
  let S := patternUncoveredFinset d r P y v
  intro ω hω
  rw [mem_patternEvent_iff]
  refine ⟨fun m hm ↦ mem_randomRFree_of_ne_modCoord fun p ↦ ?_, fun x hxP ↦ ?_⟩
  · have hωp : ω p ∈ canonCoordSet d r T S y t v σ p := hω p (Set.mem_univ p)
    dsimp only [canonCoordSet] at hωp
    split_ifs at hωp with hp1 hp2
    · rw [Set.mem_singleton_iff] at hωp; exact hωp ▸ hvT p hp1 m hm
    · obtain ⟨j, hj⟩ := hp2
      have hpt : t < (p : ℝ) := hj ▸ lt_firstKPrimesAbove t S.card j
      rw [Set.mem_singleton_iff] at hωp
      exact fun heq ↦ hST p hpt _ (finEquivFinset S rfl _).2 m hm (heq.trans hωp).symm
    · exact fun heq ↦ hωp (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, heq⟩))
  · by_cases hxS : x ∈ S
    · let i : Fin S.card := (finEquivFinset S rfl).symm ⟨x, hxS⟩
      let q := firstKPrimesAbove t S.card (σ i)
      have hωi : ω q ∈ canonCoordSet d r T S y t v σ q := hω q (Set.mem_univ q)
      rw [canonCoordSet_firstKPrimesAbove T S hyt v σ (σ i), Equiv.symm_apply_apply,
        show (finEquivFinset S rfl i).1 = x from by simp [i], Set.mem_singleton_iff] at hωi
      exact ⟨q, fun k ↦ (congrFun hωi k).symm⟩
    · have hnot : ¬ (x ∈ P ∧ ∀ p ∈ primesUpTo ⌊y⌋₊, modCoord d r p x ≠ v p) := by
        rwa [mem_patternUncoveredFinset_iff] at hxS
      push Not at hnot
      obtain ⟨p, hp, hxp⟩ := hnot hxP
      have hωp : ω p ∈ canonCoordSet d r T S y t v σ p := hω p (Set.mem_univ p)
      dsimp only [canonCoordSet] at hωp
      simp only [hp, ↓reduceIte, Set.mem_singleton_iff] at hωp
      exact ⟨p, fun k ↦ congrFun (hxp.trans hωp.symm) k⟩

private lemma pairwiseDisjoint_canonCoordSet_pi {d r : ℕ} {T S : Finset (Fin d → ℤ)}
    {y t : ℝ} (hyt : y ≤ t) (v : ModelSpace d r)
    (hS_inj : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n₁ ∈ S, ∀ n₂ ∈ S,
      (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
        (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm (Fin S.card))))
      (fun σ ↦ Set.univ.pi (canonCoordSet d r T S y t v σ)) := by
  intro σ₁ _ σ₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω hω₁ hω₂
  obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp (fun h : σ₁.symm = σ₂.symm ↦
    hne (Equiv.symm_bijective.injective h))
  let q := firstKPrimesAbove t S.card j
  have h₁ : ω q ∈ canonCoordSet d r T S y t v σ₁ q := hω₁ q (Set.mem_univ q)
  have h₂ : ω q ∈ canonCoordSet d r T S y t v σ₂ q := hω₂ q (Set.mem_univ q)
  rw [canonCoordSet_firstKPrimesAbove T S hyt v σ₁ j, Set.mem_singleton_iff] at h₁
  rw [canonCoordSet_firstKPrimesAbove T S hyt v σ₂ j, Set.mem_singleton_iff] at h₂
  exact hj ((finEquivFinset S rfl).injective (Subtype.ext
    (hS_inj q (lt_firstKPrimesAbove t S.card j) _ (finEquivFinset S rfl _).2 _
      (finEquivFinset S rfl _).2 (h₁.symm.trans h₂))))

private lemma measureReal_primeUnif_canonCoordSet_ge {d r : ℕ} {T S : Finset (Fin d → ℤ)}
    {y t : ℝ} (hyt : y ≤ t) (v : ModelSpace d r)
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r))
    (σ : Equiv.Perm (Fin S.card)) (p : Nat.Primes) :
    (if p ∈ primesUpTo ⌊y⌋₊ then (((p : ℕ) : ℝ) ^ (d * r))⁻¹ else 1) *
      (if p ∈ Finset.univ.image (firstKPrimesAbove t S.card) then
        (((p : ℕ) : ℝ) ^ (d * r))⁻¹ else 1) *
      (if y < (p : ℝ) then
        1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) else 1) ≤
      (primeUnif d r p).real (canonCoordSet d r T S y t v σ p) := by
  dsimp only [canonCoordSet]
  by_cases hp1 : p ∈ primesUpTo ⌊y⌋₊
  · have hpQ : p ∉ Finset.univ.image (firstKPrimesAbove t S.card) := fun hmem ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
      linarith [(mem_primesUpTo_floor_iff _ y).mp hp1, lt_firstKPrimesAbove t S.card j]
    have hnot_gt : ¬ (y < (p : ℝ)) := not_lt.mpr ((mem_primesUpTo_floor_iff p y).mp hp1)
    simp only [hp1, hpQ, hnot_gt, ↓reduceIte, measureReal_primeUnif_singleton, mul_one, le_rfl]
  · have hp_gt : y < (p : ℝ) := not_le.mp (mt (mem_primesUpTo_floor_iff p y).mpr hp1)
    by_cases hp2 : ∃ j : Fin S.card, firstKPrimesAbove t S.card j = p
    · have hpQ : p ∈ Finset.univ.image (firstKPrimesAbove t S.card) := by
        obtain ⟨j, rfl⟩ := hp2; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      simp only [hp1, hp2, hpQ, hp_gt, ↓reduceIte, ↓reduceDIte,
        measureReal_primeUnif_singleton, one_mul]
      exact mul_le_of_le_one_right (by positivity)
        (by linarith [(patternModCount_div_pow_bounds (hc p hp_gt)).1])
    · have hpQ : p ∉ Finset.univ.image (firstKPrimesAbove t S.card) := fun hmem ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem; exact hp2 ⟨j, rfl⟩
      simp only [hp1, hp2, hpQ, hp_gt, ↓reduceIte, ↓reduceDIte,
        measureReal_primeUnif_compl_finset, card_resFinset_eq, one_mul, le_rfl]

/-- Probability lower bound for `patternEvent d r T P` via the $K!$ canonical prime assignments
using `firstKPrimesAbove t K`. -/
theorem modelProb_patternEvent_ge_firstKPrimesAbove {d r : ℕ} (hdr : 1 < d * r)
    {P T : Finset (Fin d → ℤ)} {y t : ℝ} (hyt : y ≤ t) (v : ModelSpace d r)
    (hvT : ∀ p ∈ primesUpTo ⌊y⌋₊, ∀ m ∈ T, (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p)
    (hS_inj : ∀ p : Nat.Primes, t < (p : ℝ) →
      ∀ n₁ ∈ patternUncoveredFinset d r P y v, ∀ n₂ ∈ patternUncoveredFinset d r P y v,
        (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
          (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂)
    (hST : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ patternUncoveredFinset d r P y v, ∀ m ∈ T,
      (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
        (fun i ↦ (m i : ZMod ((p : ℕ) ^ r))))
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    let K := (patternUncoveredFinset d r P y v).card;
    (Nat.factorial K : ℝ) *
      (∏ i : Fin K, ((firstKPrimesAbove t K i : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ))) *
      Real.exp (-((d * r : ℕ) : ℝ) * Chebyshev.theta y) *
      Real.exp (∑' p : Nat.Primes,
        if y < (p : ℝ) then
          Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
        else 0) ≤
      (modelProb d r).real (patternEvent d r T P) := by
  dsimp only
  set S := patternUncoveredFinset d r P y v
  set K := S.card
  let ℓ : Fin K → Nat.Primes := firstKPrimesAbove t K
  have hℓ_inj : Function.Injective ℓ := fun _ _ h ↦
    (firstKPrimesAbove_strictMono t K).injective (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)
  let Q₀ : Finset Nat.Primes := Finset.univ.image ℓ
  let b₂ (p : Nat.Primes) : ℝ := if p ∈ Q₀ then (((p : ℕ) : ℝ) ^ (d * r))⁻¹ else 1
  have hb₂ : HasProd b₂ (∏ i : Fin K, ((ℓ i : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ))) := by
    have hp := hasProd_of_forall_notMem_eq_one Q₀ b₂ fun _ hp ↦ by simp only [b₂, hp, ↓reduceIte]
    have hprod : ∏ p ∈ Q₀, b₂ p = ∏ i : Fin K, ((ℓ i : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ)) := by
      calc ∏ p ∈ Q₀, b₂ p
          = ∏ p ∈ Finset.univ.image ℓ, (((p : ℕ) : ℝ) ^ (d * r))⁻¹ :=
            Finset.prod_congr rfl fun p hp ↦ by simp only [Q₀, b₂, hp, ↓reduceIte]
        _ = ∏ i : Fin K, (((ℓ i : ℕ) : ℝ) ^ (d * r))⁻¹ :=
            Finset.prod_image fun _ _ _ _ h ↦ hℓ_inj h
        _ = ∏ i : Fin K, ((ℓ i : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ)) :=
            Finset.prod_congr rfl fun i _ ↦ by
              have hp_pos : (0 : ℝ) < ((ℓ i : ℕ) : ℝ) := Nat.cast_pos.mpr (ℓ i).prop.pos
              rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast]
    rwa [hprod] at hp
  have hb := ((hasProd_primesUpTo_floor_pow_inv (d * r) y).mul hb₂).mul
    (hasProd_one_sub_patternModCount_gt hdr T y hc)
  have hsingle (σ : Equiv.Perm (Fin K)) :
      Real.exp (-((d * r : ℕ) : ℝ) * Chebyshev.theta y) *
        (∏ i : Fin K, ((ℓ i : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ))) *
        Real.exp (∑' p : Nat.Primes,
          if y < (p : ℝ) then
            Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
          else 0) ≤
        (modelProb d r).real (Set.univ.pi (canonCoordSet d r T S y t v σ)) := by
    refine prod_le_measureReal_pi_univ _ (measurableSet_canonCoordSet d r T S y t v σ) _ hb
      (fun p ↦ ?_) (measureReal_primeUnif_canonCoordSet_ge hyt v hc σ)
    have hb₁_nn : 0 ≤ if p ∈ primesUpTo ⌊y⌋₊ then (((p : ℕ) : ℝ) ^ (d * r))⁻¹ else 1 := by
      split_ifs <;> positivity
    have hb₂_nn : 0 ≤ b₂ p := by dsimp only [b₂]; split_ifs <;> positivity
    have hb₃_nn : 0 ≤ if y < (p : ℝ) then
        1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) else 1 := by
      split_ifs with hp
      · linarith [(patternModCount_div_pow_bounds (hc p hp)).2]
      · exact zero_le_one
    exact mul_nonneg (mul_nonneg hb₁_nn hb₂_nn) hb₃_nn
  have htot := card_mul_le_measureReal_of_pairwiseDisjoint
    (fun σ : Equiv.Perm (Fin K) ↦ Set.univ.pi (canonCoordSet d r T S y t v σ))
    (fun σ ↦ MeasurableSet.univ_pi (measurableSet_canonCoordSet d r T S y t v σ))
    (pairwiseDisjoint_canonCoordSet_pi hyt v hS_inj)
    (canonCoordSet_pi_subset_patternEvent hyt v hvT hST)
    hsingle
  rw [Fintype.card_perm, Fintype.card_fin] at htot
  linarith

/-- Strict positivity $\mathbb{P}(\mathcal{E}(P, T)) > 0$ under the pattern-covering hypotheses. -/
theorem modelProb_patternEvent_pos {d r : ℕ} (hdr : 1 < d * r)
    {P T : Finset (Fin d → ℤ)} {y t : ℝ} (hyt : y ≤ t) (v : ModelSpace d r)
    (hvT : ∀ p ∈ primesUpTo ⌊y⌋₊, ∀ m ∈ T, (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p)
    (hS_inj : ∀ p : Nat.Primes, t < (p : ℝ) →
      ∀ n₁ ∈ patternUncoveredFinset d r P y v, ∀ n₂ ∈ patternUncoveredFinset d r P y v,
        (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
          (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂)
    (hST : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ patternUncoveredFinset d r P y v, ∀ m ∈ T,
      (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
        (fun i ↦ (m i : ZMod ((p : ℕ) ^ r))))
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    0 < (modelProb d r).real (patternEvent d r T P) := by
  set K := (patternUncoveredFinset d r P y v).card
  exact (mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos K))
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (firstKPrimesAbove t K i).prop.pos) _)) (Real.exp_pos _))
    (Real.exp_pos _)).trans_le
    (modelProb_patternEvent_ge_firstKPrimesAbove hdr hyt v hvT hS_inj hST hc)

/-- Negative-logarithm upper bound for `patternEvent d r T P` in terms of `firstKPrimesAbove`. -/
theorem neg_log_modelProb_patternEvent_le_firstKPrimesAbove {d r : ℕ} (hdr : 1 < d * r)
    {P T : Finset (Fin d → ℤ)} {y t : ℝ} (hyt : y ≤ t) (v : ModelSpace d r)
    (hvT : ∀ p ∈ primesUpTo ⌊y⌋₊, ∀ m ∈ T, (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p)
    (hS_inj : ∀ p : Nat.Primes, t < (p : ℝ) →
      ∀ n₁ ∈ patternUncoveredFinset d r P y v, ∀ n₂ ∈ patternUncoveredFinset d r P y v,
        (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
          (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂)
    (hST : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ patternUncoveredFinset d r P y v, ∀ m ∈ T,
      (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
        (fun i ↦ (m i : ZMod ((p : ℕ) ^ r))))
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    let K := (patternUncoveredFinset d r P y v).card;
    -Real.log ((modelProb d r).real (patternEvent d r T P)) ≤
      -Real.log ((Nat.factorial K : ℝ) *
          ∏ i : Fin K, ((firstKPrimesAbove t K i : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ))) +
        ((d * r : ℕ) : ℝ) * Chebyshev.theta y -
        (∑' p : Nat.Primes,
          if y < (p : ℝ) then
            Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
          else 0) := by
  dsimp only
  set K := (patternUncoveredFinset d r P y v).card
  let W := (Nat.factorial K : ℝ) *
    ∏ i : Fin K, ((firstKPrimesAbove t K i : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ))
  have hW_pos : 0 < W := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos K))
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (firstKPrimesAbove t K i).prop.pos) _)
  have hge := modelProb_patternEvent_ge_firstKPrimesAbove hdr hyt v hvT hS_inj hST hc
  dsimp only at hge
  have hlog := Real.log_le_log (mul_pos (mul_pos hW_pos (Real.exp_pos _)) (Real.exp_pos _)) hge
  rw [Real.log_mul (mul_pos hW_pos (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hW_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  linarith

private abbrev AllocIdx (K : ℕ) (t : ℝ) : Type :=
  {J : Finset Nat.Primes // J.card = K ∧ ∀ p ∈ J, t < (p : ℝ)}

private noncomputable def allocCoordSet (d r : ℕ) (T S : Finset (Fin d → ℤ)) (y t : ℝ)
    (v : ModelSpace d r) (J : AllocIdx S.card t) (σ : Equiv.Perm (Fin S.card))
    (p : Nat.Primes) : Set (PrimeCoord d r p) :=
  if p ∈ primesUpTo ⌊y⌋₊ then {v p}
  else if hp : p ∈ J.1 then
    {modCoord d r p (finEquivFinset S rfl (σ.symm ((finEquivFinset J.1 J.2.1).symm ⟨p, hp⟩))).1}
  else if t < (p : ℝ) then
    ((resFinset d r T p ∪ resFinset d r S p : Finset (PrimeCoord d r p)) :
      Set (PrimeCoord d r p))ᶜ
  else (resFinset d r T p : Set (PrimeCoord d r p))ᶜ

private lemma measurableSet_allocCoordSet (d r : ℕ) (T S : Finset (Fin d → ℤ)) (y t : ℝ)
    (v : ModelSpace d r) (J : AllocIdx S.card t) (σ : Equiv.Perm (Fin S.card))
    (p : Nat.Primes) : MeasurableSet (allocCoordSet d r T S y t v J σ p) := by
  dsimp only [allocCoordSet]
  split_ifs
  · exact measurableSet_primeCoord_singleton _
  · exact measurableSet_primeCoord_singleton _
  · exact measurableSet_primeCoord_finset_compl _
  · exact measurableSet_primeCoord_finset_compl _

private lemma allocCoordSet_of_mem {d r : ℕ} (T S : Finset (Fin d → ℤ)) {y t : ℝ} (hyt : y ≤ t)
    (v : ModelSpace d r) (J : AllocIdx S.card t) (σ : Equiv.Perm (Fin S.card))
    {p : Nat.Primes} (hp : p ∈ J.1) :
    allocCoordSet d r T S y t v J σ p =
      {modCoord d r p
        (finEquivFinset S rfl (σ.symm ((finEquivFinset J.1 J.2.1).symm ⟨p, hp⟩))).1} := by
  have hnot : p ∉ primesUpTo ⌊y⌋₊ := fun hpy ↦ by
    linarith [(mem_primesUpTo_floor_iff p y).mp hpy, J.2.2 p hp]
  dsimp only [allocCoordSet]
  split_ifs; rfl

private lemma allocCoordSet_pi_subset_patternEvent {d r : ℕ} {P T : Finset (Fin d → ℤ)}
    {y t : ℝ} (hyt : y ≤ t) (v : ModelSpace d r)
    (hvT : ∀ p ∈ primesUpTo ⌊y⌋₊, ∀ m ∈ T, (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p)
    (hST : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ patternUncoveredFinset d r P y v, ∀ m ∈ T,
      (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
        (fun i ↦ (m i : ZMod ((p : ℕ) ^ r))))
    (J : AllocIdx (patternUncoveredFinset d r P y v).card t)
    (σ : Equiv.Perm (Fin (patternUncoveredFinset d r P y v).card)) :
    Set.univ.pi (allocCoordSet d r T (patternUncoveredFinset d r P y v) y t v J σ) ⊆
      patternEvent d r T P := by
  let S := patternUncoveredFinset d r P y v
  intro ω hω
  rw [mem_patternEvent_iff]
  refine ⟨fun m hm ↦ mem_randomRFree_of_ne_modCoord fun p ↦ ?_, fun z hzP ↦ ?_⟩
  · have hωp : ω p ∈ allocCoordSet d r T S y t v J σ p := hω p (Set.mem_univ p)
    dsimp only [allocCoordSet] at hωp
    split_ifs at hωp with hp1 hp2 hp3
    · rw [Set.mem_singleton_iff] at hωp; exact hωp ▸ hvT p hp1 m hm
    · rw [Set.mem_singleton_iff] at hωp
      exact fun heq ↦ hST p (J.2.2 p hp2) _ (finEquivFinset S rfl _).2 m hm (heq.trans hωp).symm
    · exact fun heq ↦ hωp (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨m, hm, heq⟩)))
    · exact fun heq ↦ hωp (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, heq⟩))
  · by_cases hzS : z ∈ S
    · let i : Fin S.card := (finEquivFinset S rfl).symm ⟨z, hzS⟩
      let q : J.1 := finEquivFinset J.1 J.2.1 (σ i)
      have hωq : ω q.1 ∈ allocCoordSet d r T S y t v J σ q.1 := hω q.1 (Set.mem_univ q.1)
      rw [allocCoordSet_of_mem T S hyt v J σ q.2, Set.mem_singleton_iff] at hωq
      have hidx : σ.symm ((finEquivFinset J.1 J.2.1).symm ⟨q.1, q.2⟩) = i := by simp [q]
      rw [hidx, show (finEquivFinset S rfl i).1 = z from by simp [i]] at hωq
      exact ⟨q.1, fun k ↦ (congrFun hωq k).symm⟩
    · have hnot : ¬ (z ∈ P ∧ ∀ p ∈ primesUpTo ⌊y⌋₊, modCoord d r p z ≠ v p) := by
        rwa [mem_patternUncoveredFinset_iff] at hzS
      push Not at hnot
      obtain ⟨p, hp, hzp⟩ := hnot hzP
      have hωp : ω p ∈ allocCoordSet d r T S y t v J σ p := hω p (Set.mem_univ p)
      dsimp only [allocCoordSet] at hωp
      simp only [hp, ↓reduceIte, Set.mem_singleton_iff] at hωp
      exact ⟨p, fun k ↦ congrFun (hzp.trans hωp.symm) k⟩

private lemma pairwiseDisjoint_allocCoordSet_pi {d r : ℕ} {T S : Finset (Fin d → ℤ)}
    {y t : ℝ} (hyt : y ≤ t) (v : ModelSpace d r)
    (hS_inj : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n₁ ∈ S, ∀ n₂ ∈ S,
      (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
        (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂) :
    Set.PairwiseDisjoint
      (Set.univ : Set (AllocIdx S.card t × Equiv.Perm (Fin S.card)))
      (fun x ↦ Set.univ.pi (allocCoordSet d r T S y t v x.1 x.2)) := by
  have hsdiff : ∀ {J₁ J₂ : AllocIdx S.card t} {σ₁ σ₂ : Equiv.Perm (Fin S.card)}
      {p : Nat.Primes}, p ∈ J₁.1 → p ∉ J₂.1 → ∀ {ω : ModelSpace d r},
      ω ∈ Set.univ.pi (allocCoordSet d r T S y t v J₁ σ₁) →
      ω ∈ Set.univ.pi (allocCoordSet d r T S y t v J₂ σ₂) → False := by
    intro J₁ J₂ σ₁ σ₂ p hp₁ hp₂ ω hω₁ hω₂
    have h₁ : ω p ∈ allocCoordSet d r T S y t v J₁ σ₁ p := hω₁ p (Set.mem_univ p)
    have h₂ : ω p ∈ allocCoordSet d r T S y t v J₂ σ₂ p := hω₂ p (Set.mem_univ p)
    rw [allocCoordSet_of_mem T S hyt v J₁ σ₁ hp₁, Set.mem_singleton_iff] at h₁
    have hnot : p ∉ primesUpTo ⌊y⌋₊ := fun hpy ↦ by
      linarith [(mem_primesUpTo_floor_iff p y).mp hpy, J₁.2.2 p hp₁]
    have hpt : t < (p : ℝ) := J₁.2.2 p hp₁
    dsimp only [allocCoordSet] at h₂
    simp only [hnot, hp₂, hpt, ↓reduceIte, ↓reduceDIte] at h₂
    exact h₂ (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_, (finEquivFinset S rfl _).2, h₁.symm⟩)))
  rintro ⟨J₁, σ₁⟩ _ ⟨J₂, σ₂⟩ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω hω₁ hω₂
  by_cases hJ : J₁ = J₂
  · subst hJ
    obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp (fun h : σ₁.symm = σ₂.symm ↦
      hne (Prod.ext rfl (Equiv.symm_bijective.injective h)))
    let q : J₁.1 := finEquivFinset J₁.1 J₁.2.1 j
    have h₁ : ω q.1 ∈ allocCoordSet d r T S y t v J₁ σ₁ q.1 := hω₁ q.1 (Set.mem_univ q.1)
    have h₂ : ω q.1 ∈ allocCoordSet d r T S y t v J₁ σ₂ q.1 := hω₂ q.1 (Set.mem_univ q.1)
    rw [allocCoordSet_of_mem T S hyt v J₁ σ₁ q.2, Set.mem_singleton_iff] at h₁
    rw [allocCoordSet_of_mem T S hyt v J₁ σ₂ q.2, Set.mem_singleton_iff] at h₂
    have hq_eq : (finEquivFinset J₁.1 J₁.2.1).symm ⟨q.1, q.2⟩ = j := by simp [q]
    rw [hq_eq] at h₁ h₂
    exact hj ((finEquivFinset S rfl).injective (Subtype.ext
      (hS_inj q.1 (J₁.2.2 q.1 q.2) _ (finEquivFinset S rfl _).2 _
        (finEquivFinset S rfl _).2 (h₁.symm.trans h₂))))
  · have hex : ∃ p, ¬ (p ∈ J₁.1 ↔ p ∈ J₂.1) := by
      by_contra! hall; exact hJ (Subtype.ext (Finset.ext hall))
    obtain ⟨p, hp⟩ := hex
    by_cases hp₁ : p ∈ J₁.1
    · exact hsdiff hp₁ (fun hp₂ ↦ hp ⟨fun _ ↦ hp₂, fun _ ↦ hp₁⟩) hω₁ hω₂
    · have hp₂ : p ∈ J₂.1 := by_contra fun hp₂ ↦
        hp ⟨fun h ↦ absurd h hp₁, fun h ↦ absurd h hp₂⟩
      exact hsdiff hp₂ hp₁ hω₂ hω₁

private lemma measureReal_primeUnif_allocCoordSet_ge {d r : ℕ} {T S : Finset (Fin d → ℤ)}
    {y t : ℝ} (hyt : y ≤ t) (v : ModelSpace d r)
    (hS_inj : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n₁ ∈ S, ∀ n₂ ∈ S,
      (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
        (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂)
    (hST : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ S, ∀ m ∈ T,
      (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
        (fun i ↦ (m i : ZMod ((p : ℕ) ^ r))))
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r))
    (hKc : ∀ p : Nat.Primes, t < (p : ℝ) → S.card + patternModCount d r T p < (p : ℕ) ^ (d * r))
    (J : AllocIdx S.card t) (σ : Equiv.Perm (Fin S.card)) (p : Nat.Primes) :
    (if p ∈ primesUpTo ⌊y⌋₊ then (((p : ℕ) : ℝ) ^ (d * r))⁻¹ else 1) *
      (if p ∈ J.1 then (((p : ℕ) : ℝ) ^ (d * r))⁻¹ else 1) *
      (if y < (p : ℝ) then
        1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) else 1) *
      (if t < (p : ℝ) then
        1 - (S.card : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ))
      else 1) ≤
      (primeUnif d r p).real (allocCoordSet d r T S y t v J σ p) := by
  by_cases hp1 : p ∈ primesUpTo ⌊y⌋₊
  · have hp_le : ((p : ℕ) : ℝ) ≤ y := (mem_primesUpTo_floor_iff p y).mp hp1
    have hpJ : p ∉ J.1 := fun hpJ ↦ by linarith [J.2.2 p hpJ]
    have hny : ¬ (y < (p : ℝ)) := not_lt.mpr hp_le
    have hnt : ¬ (t < (p : ℝ)) := not_lt.mpr (hp_le.trans hyt)
    dsimp only [allocCoordSet]
    simp only [hp1, hpJ, hny, hnt, ↓reduceIte, measureReal_primeUnif_singleton, mul_one, le_rfl]
  · have hp_y : y < (p : ℝ) := not_le.mp (mt (mem_primesUpTo_floor_iff p y).mpr hp1)
    by_cases hp2 : p ∈ J.1
    · have hp_t : t < (p : ℝ) := J.2.2 p hp2
      obtain ⟨hc_nn, hc_lt⟩ := patternModCount_div_pow_bounds (hc p hp_y)
      obtain ⟨_, hK_nn, _⟩ := card_div_pow_sub_patternModCount_bounds (hKc p hp_t)
      rw [allocCoordSet_of_mem T S hyt v J σ hp2, measureReal_primeUnif_singleton]
      simp only [hp1, hp2, hp_y, hp_t, ↓reduceIte, one_mul, mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (by nlinarith)
    · by_cases hp3 : t < (p : ℝ)
      · have hdisj_res : Disjoint (resFinset d r T p) (resFinset d r S p) := by
          rw [Finset.disjoint_left]; intro u huT huS
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp huT
          obtain ⟨n, hn, hnm⟩ := Finset.mem_image.mp huS
          exact hST p hp3 n hn m hm hnm
        have hcard_S : (resFinset d r S p).card = S.card :=
          Finset.card_image_of_injOn (fun n₁ hn₁ n₂ hn₂ h ↦ hS_inj p hp3 n₁ hn₁ n₂ hn₂ h)
        have hcard_uni :
            (resFinset d r T p ∪ resFinset d r S p).card = patternModCount d r T p + S.card := by
          rw [Finset.card_union_of_disjoint hdisj_res, card_resFinset_eq, hcard_S]
        have hpow_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) :=
          pow_pos (Nat.cast_pos.mpr p.prop.pos) _
        obtain ⟨hden_pos, _, _⟩ := card_div_pow_sub_patternModCount_bounds (hKc p hp3)
        dsimp only [allocCoordSet]
        simp only [hp1, hp2, hp3, hp_y, ↓reduceIte, ↓reduceDIte,
          measureReal_primeUnif_compl_finset, hcard_uni, Nat.cast_add, one_mul]
        field_simp [hpow_pos.ne', hden_pos.ne']
        ring_nf
        exact le_rfl
      · dsimp only [allocCoordSet]
        simp only [hp1, hp2, hp3, hp_y, ↓reduceIte, ↓reduceDIte,
          measureReal_primeUnif_compl_finset, card_resFinset_eq, one_mul, mul_one, le_rfl]

/-- Full-allocation probability lower bound for `patternEvent d r T P` via `totalAllocWeight` over
all $K$-element sets of primes exceeding $t$. -/
theorem modelProb_patternEvent_ge_totalAllocWeight {d r : ℕ} (hdr : 1 < d * r)
    {P T : Finset (Fin d → ℤ)} {y t : ℝ} (hyt : y ≤ t) (v : ModelSpace d r)
    (hvT : ∀ p ∈ primesUpTo ⌊y⌋₊, ∀ m ∈ T, (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p)
    (hS_inj : ∀ p : Nat.Primes, t < (p : ℝ) →
      ∀ n₁ ∈ patternUncoveredFinset d r P y v, ∀ n₂ ∈ patternUncoveredFinset d r P y v,
        (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
          (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂)
    (hST : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ patternUncoveredFinset d r P y v, ∀ m ∈ T,
      (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
        (fun i ↦ (m i : ZMod ((p : ℕ) ^ r))))
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r))
    (hKc : ∀ p : Nat.Primes, t < (p : ℝ) →
      (patternUncoveredFinset d r P y v).card + patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    let K := (patternUncoveredFinset d r P y v).card;
    totalAllocWeight ((d * r : ℕ) : ℝ) K t *
      Real.exp (-((d * r : ℕ) : ℝ) * Chebyshev.theta y) *
      Real.exp (∑' p : Nat.Primes,
        if y < (p : ℝ) then
          Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
        else 0) *
      Real.exp (∑' p : Nat.Primes,
        if t < (p : ℝ) then
          Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)))
        else 0) ≤
      (modelProb d r).real (patternEvent d r T P) := by
  dsimp only
  set S := patternUncoveredFinset d r P y v
  set K := S.card
  let s_real : ℝ := ((d * r : ℕ) : ℝ)
  let B₁ := Real.exp (-s_real * Chebyshev.theta y)
  let B₃ := Real.exp (∑' p : Nat.Primes,
    if y < (p : ℝ) then
      Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
    else 0)
  let B₄ := Real.exp (∑' p : Nat.Primes,
    if t < (p : ℝ) then
      Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)))
    else 0)
  let E (x : AllocIdx K t × Equiv.Perm (Fin K)) : Set (ModelSpace d r) :=
    Set.univ.pi (allocCoordSet d r T S y t v x.1 x.2)
  have hsingle (J : AllocIdx K t) (σ : Equiv.Perm (Fin K)) :
      (B₁ * B₃ * B₄) * (∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s_real)) ≤
        (modelProb d r).real (E (J, σ)) := by
    let b₂ (p : Nat.Primes) : ℝ := if p ∈ J.1 then (((p : ℕ) : ℝ) ^ (d * r))⁻¹ else 1
    have hb₂ : HasProd b₂ (∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s_real)) := by
      have hp := hasProd_of_forall_notMem_eq_one J.1 b₂ fun _ hp ↦ by
        simp only [b₂, hp, ↓reduceIte]
      have hprod : ∏ p ∈ J.1, b₂ p = ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s_real) :=
        Finset.prod_congr rfl fun p hp ↦ by
          have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
          simp only [b₂, s_real, hp, ↓reduceIte, Real.rpow_neg hp_pos.le, Real.rpow_natCast]
      rwa [hprod] at hp
    have hb := (((hasProd_primesUpTo_floor_pow_inv (d * r) y).mul hb₂).mul
      (hasProd_one_sub_patternModCount_gt hdr T y hc)).mul
      (hasProd_one_sub_card_div_sub_gt hdr K T t hKc)
    have hprod_le : B₁ * (∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s_real)) * B₃ * B₄ ≤
        (modelProb d r).real (E (J, σ)) := by
      refine prod_le_measureReal_pi_univ _ (measurableSet_allocCoordSet d r T S y t v J σ) _ hb
        (fun p ↦ ?_) (measureReal_primeUnif_allocCoordSet_ge hyt v hS_inj hST hc hKc J σ)
      have hb₁_nn : 0 ≤ if p ∈ primesUpTo ⌊y⌋₊ then (((p : ℕ) : ℝ) ^ (d * r))⁻¹ else 1 := by
        split_ifs <;> positivity
      have hb₂_nn : 0 ≤ b₂ p := by dsimp only [b₂]; split_ifs <;> positivity
      have hb₃_nn : 0 ≤ if y < (p : ℝ) then
          1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) else 1 := by
        split_ifs with hp
        · linarith [(patternModCount_div_pow_bounds (hc p hp)).2]
        · exact zero_le_one
      have hb₄_nn : 0 ≤ if t < (p : ℝ) then
          1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)) else 1 := by
        split_ifs with hp
        · linarith [(card_div_pow_sub_patternModCount_bounds (hKc p hp)).2.2]
        · exact zero_le_one
      exact mul_nonneg (mul_nonneg (mul_nonneg hb₁_nn hb₂_nn) hb₃_nn) hb₄_nn
    linarith
  have hB_pos : 0 < (Nat.factorial K : ℝ) * B₁ * B₃ * B₄ :=
    mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos K)) (Real.exp_pos _))
      (Real.exp_pos _)) (Real.exp_pos _)
  have hfinite (F : Finset (AllocIdx K t)) :
      ((Nat.factorial K : ℝ) * B₁ * B₃ * B₄) *
        ∑ J ∈ F, ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s_real) ≤
        (modelProb d r).real (patternEvent d r T P) := by
    have hsum := card_mul_sum_le_measureReal_of_pairwiseDisjoint E
      (fun x ↦ MeasurableSet.univ_pi (measurableSet_allocCoordSet d r T S y t v x.1 x.2))
      (pairwiseDisjoint_allocCoordSet_pi hyt v hS_inj)
      (fun x ↦ allocCoordSet_pi_subset_patternEvent hyt v hvT hST x.1 x.2)
      (fun J ↦ (B₁ * B₃ * B₄) * ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s_real))
      hsingle F
    rw [Fintype.card_perm, Fintype.card_fin, ← Finset.mul_sum] at hsum
    linarith
  have htsum_le : ∑' J : AllocIdx K t, ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s_real) ≤
      (modelProb d r).real (patternEvent d r T P) / ((Nat.factorial K : ℝ) * B₁ * B₃ * B₄) :=
    Real.tsum_le_of_sum_le
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      fun F ↦ (le_div_iff₀' hB_pos).mpr (hfinite F)
  have hmul := (le_div_iff₀' hB_pos).mp htsum_le
  rw [totalAllocWeight_def]
  change (Nat.factorial K : ℝ) * (∑' J : AllocIdx K t, ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s_real)) *
    B₁ * B₃ * B₄ ≤ (modelProb d r).real (patternEvent d r T P)
  linarith

/-- Full-allocation negative-logarithm upper bound for `patternEvent d r T P` in terms of
`totalAllocWeight`. -/
theorem neg_log_modelProb_patternEvent_le_totalAllocWeight {d r : ℕ} (hdr : 1 < d * r)
    {P T : Finset (Fin d → ℤ)} {y t : ℝ} (hyt : y ≤ t) (v : ModelSpace d r)
    (hvT : ∀ p ∈ primesUpTo ⌊y⌋₊, ∀ m ∈ T, (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p)
    (hS_inj : ∀ p : Nat.Primes, t < (p : ℝ) →
      ∀ n₁ ∈ patternUncoveredFinset d r P y v, ∀ n₂ ∈ patternUncoveredFinset d r P y v,
        (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
          (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂)
    (hST : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ patternUncoveredFinset d r P y v, ∀ m ∈ T,
      (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
        (fun i ↦ (m i : ZMod ((p : ℕ) ^ r))))
    (hc : ∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r))
    (hKc : ∀ p : Nat.Primes, t < (p : ℝ) →
      (patternUncoveredFinset d r P y v).card + patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    let K := (patternUncoveredFinset d r P y v).card;
    -Real.log ((modelProb d r).real (patternEvent d r T P)) ≤
      -Real.log (totalAllocWeight ((d * r : ℕ) : ℝ) K t) +
        ((d * r : ℕ) : ℝ) * Chebyshev.theta y -
        (∑' p : Nat.Primes,
          if y < (p : ℝ) then
            Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
          else 0) -
        (∑' p : Nat.Primes,
          if t < (p : ℝ) then
            Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)))
          else 0) := by
  dsimp only
  set K := (patternUncoveredFinset d r P y v).card
  have hs_gt1 : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hZ_pos := totalAllocWeight_pos hs_gt1 K t
  have hge := modelProb_patternEvent_ge_totalAllocWeight hdr hyt v hvT hS_inj hST hc hKc
  dsimp only at hge
  have hlog := Real.log_le_log
    (mul_pos (mul_pos (mul_pos hZ_pos (Real.exp_pos _)) (Real.exp_pos _)) (Real.exp_pos _)) hge
  rw [Real.log_mul (mul_pos (mul_pos hZ_pos (Real.exp_pos _)) (Real.exp_pos _)).ne'
      (Real.exp_pos _).ne',
    Real.log_mul (mul_pos hZ_pos (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hZ_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp] at hlog
  linarith

/-- Uniform covering lower bound for finite disjoint patterns $P, T \subseteq \mathbb{Z}^d$ with
prescribed $r$-free set $T$, yielding absolute constants $A_1 > 0$ and $K_1 \ge 3$ such that
$\mathbb{P}(\mathcal{E}(P, T)) > 0$, $-\log \mathbb{P}(\mathcal{E}(P, T))$ satisfies both the
$\Phi_s(K) + A_1 s K$ bound and (when $K + c_T(p) < p^s$ for $p > t$) the full-allocation
$-\log Z_{s,K}(t)$ bound. -/
theorem exists_pattern_lower :
    ∃ A₁ > 0, ∃ K₁ : ℕ, 3 ≤ K₁ ∧
      ∀ {d r : ℕ}, 2 ≤ d * r →
      ∀ (P T : Finset (Fin d → ℤ)), Disjoint P T →
      ∀ {y t : ℝ}, 2 ≤ y → y ≤ t →
      ∀ (v : ModelSpace d r),
        (∀ p ∈ primesUpTo ⌊y⌋₊, ∀ m ∈ T,
          (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p) →
        let S := patternUncoveredFinset d r P y v
        let K := S.card
        K₁ ≤ K →
        t ≤ (K : ℝ) * Real.log (K : ℝ) →
        (∀ p : Nat.Primes, t < (p : ℝ) → ∀ n₁ ∈ S, ∀ n₂ ∈ S,
          (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
            (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂) →
        (∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ S, ∀ m ∈ T,
          (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
            (fun i ↦ (m i : ZMod ((p : ℕ) ^ r)))) →
        (∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r)) →
        0 < (modelProb d r).real (patternEvent d r T P) ∧
        -Real.log ((modelProb d r).real (patternEvent d r T P)) ≤
          Phi ((d * r : ℕ) : ℝ) (K : ℝ) + A₁ * ((d * r : ℕ) : ℝ) * (K : ℝ) +
            ((d * r : ℕ) : ℝ) * Chebyshev.theta y -
            (∑' p : Nat.Primes,
              if y < (p : ℝ) then
                Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
              else 0) ∧
        ((∀ p : Nat.Primes, t < (p : ℝ) →
            K + patternModCount d r T p < (p : ℕ) ^ (d * r)) →
          -Real.log ((modelProb d r).real (patternEvent d r T P)) ≤
            -Real.log (totalAllocWeight ((d * r : ℕ) : ℝ) K t) +
              ((d * r : ℕ) : ℝ) * Chebyshev.theta y -
              (∑' p : Nat.Primes,
                if y < (p : ℝ) then
                  Real.log (1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
                else 0) -
              (∑' p : Nat.Primes,
                if t < (p : ℝ) then
                  Real.log (1 - (K : ℝ) /
                    (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r T p : ℝ)))
                else 0)) := by
  obtain ⟨A₁, hA₁_pos, K₁, hK₁_ge, halloc⟩ :=
    exists_neg_log_firstKPrimesAbove_le (C := 1) zero_lt_one
  refine ⟨A₁, hA₁_pos, K₁, hK₁_ge,
    fun {d r} hdr P T _ {y t} hy2 hyt v hvT hK ht hS_inj hST hc ↦ ?_⟩
  have hdr1 : 1 < d * r := by omega
  have ht2 : 2 ≤ t := hy2.trans hyt
  have ht1 : t ≤ 1 * ((patternUncoveredFinset d r P y v).card : ℝ) *
      Real.log ((patternUncoveredFinset d r P y v).card : ℝ) := by rwa [one_mul]
  have hpos := modelProb_patternEvent_pos hdr1 hyt v hvT hS_inj hST hc
  have hcanon :=
    neg_log_modelProb_patternEvent_le_firstKPrimesAbove hdr1 hyt v hvT hS_inj hST hc
  dsimp only at hcanon
  have hphi := (halloc (d * r) hdr (patternUncoveredFinset d r P y v).card hK t ht2 ht1).2
  refine ⟨hpos, by linarith, fun hKc ↦ ?_⟩
  have hfull := neg_log_modelProb_patternEvent_le_totalAllocWeight hdr1 hyt v hvT hS_inj hST hc hKc
  dsimp only at hfull
  exact hfull

/-- Exponential probability form of the canonical-prime pattern covering lower bound:
$\mathbb{P}(\mathcal{E}(P, T)) \ge \exp(-\Phi_s(K) - A_1 s K - s\theta(y)) \prod'_{p > y}
(1 - c_T(p)/p^s)$. -/
theorem exists_pattern_prob_ge_exp :
    ∃ A₁ > 0, ∃ K₁ : ℕ, 3 ≤ K₁ ∧
      ∀ {d r : ℕ}, 2 ≤ d * r →
      ∀ (P T : Finset (Fin d → ℤ)), Disjoint P T →
      ∀ {y t : ℝ}, 2 ≤ y → y ≤ t →
      ∀ (v : ModelSpace d r),
        (∀ p ∈ primesUpTo ⌊y⌋₊, ∀ m ∈ T,
          (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p) →
        let S := patternUncoveredFinset d r P y v
        let K := S.card
        K₁ ≤ K →
        t ≤ (K : ℝ) * Real.log (K : ℝ) →
        (∀ p : Nat.Primes, t < (p : ℝ) → ∀ n₁ ∈ S, ∀ n₂ ∈ S,
          (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
            (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂) →
        (∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ S, ∀ m ∈ T,
          (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
            (fun i ↦ (m i : ZMod ((p : ℕ) ^ r)))) →
        (∀ p : Nat.Primes, y < (p : ℝ) → patternModCount d r T p < (p : ℕ) ^ (d * r)) →
        Real.exp (-Phi ((d * r : ℕ) : ℝ) (K : ℝ) - A₁ * ((d * r : ℕ) : ℝ) * (K : ℝ) -
            ((d * r : ℕ) : ℝ) * Chebyshev.theta y) *
          (∏' p : Nat.Primes,
            if y < (p : ℝ) then
              1 - (patternModCount d r T p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)
            else 1) ≤
          (modelProb d r).real (patternEvent d r T P) := by
  obtain ⟨A₁, hA₁_pos, K₁, hK₁_ge, hpat⟩ := exists_pattern_lower
  refine ⟨A₁, hA₁_pos, K₁, hK₁_ge,
    fun {d r} hdr P T hdisj {y t} hy2 hyt v hvT hK ht hS_inj hST hc ↦ ?_⟩
  obtain ⟨hpos, hbound, _⟩ := hpat hdr P T hdisj hy2 hyt v hvT hK ht hS_inj hST hc
  have hdr1 : 1 < d * r := by omega
  rw [(hasProd_one_sub_patternModCount_gt hdr1 T y hc).tprod_eq, ← Real.exp_add,
    ← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (by linarith)

end PatternCoveringBounds

end Papers.arxiv_2609_25457
