module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2601_08535.TwoLevelGoodTuring

/-!
# Section IV & Section VI-F: Synthetic Two-Level Distribution and Conditional MSE Counterexamples

Formalizes the Section IV Model 2 synthetic two-level distribution
(`main.tex`, lines 285–292), zero two-level oracle error vs.
positive one-level oracle error and expected gain (eq. (26)), and
conditional MSE counterexamples refuting the unscaled bound of Section VI-F, eq. (51)
(lines 593–601) in Balasundaram & Thangaraj (`arXiv:2601.08535v2`), on
`EuclideanSpace ℝ (Fin d)` / `Convex.probSimplex (Fin d)` / `Convex.probSimplexInt (Fin d)`
under standard Lean axioms.

## Main declarations (in `Papers.arxiv_2601_08535`)

* `syntheticTwoLevelSet`, `syntheticTwoLevelSet_def`, `mem_syntheticTwoLevelSet_iff`,
  `mem_compl_syntheticTwoLevelSet_iff`, `card_syntheticTwoLevelSet`,
  `card_compl_syntheticTwoLevelSet`, `syntheticTwoLevelDist`, `syntheticTwoLevelDist_def`,
  `syntheticTwoLevelDist_apply`, `syntheticTwoLevelDist_of_mem`,
  `syntheticTwoLevelDist_of_mem_compl`, `subsetMass_syntheticTwoLevelDist_low`,
  `subsetMass_syntheticTwoLevelDist_high`, `syntheticTwoLevelDist_mem_probSimplexInt`,
  `syntheticTwoLevelDist_mem_probSimplex`.
* `subOracleFreqMass_syntheticTwoLevelDist_low`, `subOracleFreqMass_syntheticTwoLevelDist_high`,
  `subOracleFreqError_syntheticTwoLevelDist_low_eq_zero`,
  `subOracleFreqError_syntheticTwoLevelDist_high_eq_zero`,
  `twoLevelFreqLoss_syntheticTwoLevelDist_eq_zero`, `oracleFreqError_syntheticTwoLevelDist_eq`,
  `oracleFreqError_syntheticTwoLevelDist_pos`, `twoLevelExpectedGain_syntheticTwoLevelDist_eq`,
  `twoLevelExpectedGain_syntheticTwoLevelDist_zero_pos`.
* `subFreqTotalMass_syntheticTwoLevelDist_zero_ge`,
  `iidExpect_condDist_sq_unscaled_subGoodTuring_syntheticTwoLevelDist_ge`,
  `exists_counterexample_unscaled_subGoodTuring_condMSE`,
  `exists_counterexample_unscaled_subGoodTuring_condMSE_forall`.

## Source correspondence & formalization notes

* `main.tex`, Section IV (lines 285–292) & Section VI-F, eq. (51)
  (lines 593–601): without the factor $\pi_A$, $\hat M_0^A$ estimates
  $M_0^A / \pi_A$ rather than $M_0^A$ (while Theorem III.6 itself holds verbatim via
  `iidExpect_twoLevel_goodTuring_error_le`). On $d = 4m$, $A = [2m]$ ($\pi_A = 1/4$), and
  $\mathrm{syntheticTwoLevelDist}\,d$, the conditional MSE under $(\pi|_A)^{\otimes m}$ is
  $\ge 9/64$ for all $m \ge 1$, exceeding $2 c_0 / (m + 1)$ for
  $c_0 = \mathrm{goodTuringConstant}\,0 = 60$ at $m = 1000$ and for every $c_0 \in \mathbb{R}$.
-/

public section

open scoped BigOperators
open Convex

namespace Papers.arxiv_2601_08535

/-! ### 1. Synthetic Two-Level Partition and Distribution -/

section SyntheticTwoLevelDistribution

/-- Low-probability symbol partition $A = [d / 2] = \{i \in \mathrm{Fin}\,d : i < d / 2\}$. -/
def syntheticTwoLevelSet (d : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ i.val < d / 2
/-- Unfolding formula for `syntheticTwoLevelSet`. -/
lemma syntheticTwoLevelSet_def (d : ℕ) :
    syntheticTwoLevelSet d = Finset.univ.filter fun i : Fin d ↦ i.val < d / 2 := by rfl
/-- Membership in `syntheticTwoLevelSet d` is equivalent to $i < d / 2$. -/
@[simp, grind =] lemma mem_syntheticTwoLevelSet_iff {d : ℕ} {i : Fin d} :
    i ∈ syntheticTwoLevelSet d ↔ i.val < d / 2 := by simp [syntheticTwoLevelSet_def]
/-- Membership in `(syntheticTwoLevelSet d)ᶜ` is equivalent to $d / 2 \le i$. -/
@[grind =] lemma mem_compl_syntheticTwoLevelSet_iff {d : ℕ} {i : Fin d} :
    i ∈ (syntheticTwoLevelSet d)ᶜ ↔ d / 2 ≤ i.val := by simp [syntheticTwoLevelSet_def]
/-- The cardinality of `syntheticTwoLevelSet d` is $d / 2$. -/
lemma card_syntheticTwoLevelSet (d : ℕ) : (syntheticTwoLevelSet d).card = d / 2 := by
  have hle : d / 2 ≤ d := Nat.div_le_self d 2
  rw [Finset.card_bij (s := syntheticTwoLevelSet d) (t := Finset.range (d / 2))
    (fun (i : Fin d) _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (mem_syntheticTwoLevelSet_iff.mp hi))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hle⟩,
      mem_syntheticTwoLevelSet_iff.mpr (Finset.mem_range.mp hk), rfl⟩), Finset.card_range]
/-- When $d$ is even, the cardinality of `(syntheticTwoLevelSet d)ᶜ` is $d / 2$. -/
lemma card_compl_syntheticTwoLevelSet {d : ℕ} (hd : Even d) :
    (syntheticTwoLevelSet d)ᶜ.card = d / 2 := by
  rw [Finset.card_compl, Fintype.card_fin, card_syntheticTwoLevelSet]; obtain ⟨k, rfl⟩ := hd; omega

/-- Synthetic two-level distribution in `EuclideanSpace ℝ (Fin d)` assigning $\frac{1}{2d}$ on
$[d / 2]$ and $\frac{3}{2d}$ on $[d] \setminus [d / 2]$. -/
noncomputable def syntheticTwoLevelDist (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if i.val < d / 2 then 1 / (2 * (d : ℝ)) else 3 / (2 * (d : ℝ)))
/-- Unfolding formula for `syntheticTwoLevelDist`. -/
lemma syntheticTwoLevelDist_def (d : ℕ) :
    syntheticTwoLevelDist d = WithLp.toLp 2
      (fun i : Fin d ↦ if i.val < d / 2 then 1 / (2 * (d : ℝ)) else 3 / (2 * (d : ℝ))) := by rfl
/-- Coordinate evaluation of `syntheticTwoLevelDist`. -/
@[simp, grind =] lemma syntheticTwoLevelDist_apply (d : ℕ) (i : Fin d) :
    syntheticTwoLevelDist d i =
      if i.val < d / 2 then 1 / (2 * (d : ℝ)) else 3 / (2 * (d : ℝ)) := by rfl
/-- For $i \in [d / 2]$, $\pi_i = \frac{1}{2d}$. -/
lemma syntheticTwoLevelDist_of_mem {d : ℕ} {i : Fin d} (hi : i ∈ syntheticTwoLevelSet d) :
    syntheticTwoLevelDist d i = 1 / (2 * (d : ℝ)) := by simp [mem_syntheticTwoLevelSet_iff.mp hi]
/-- For $i \in ([d / 2])^{\mathrm{c}}$, $\pi_i = \frac{3}{2d}$. -/
lemma syntheticTwoLevelDist_of_mem_compl {d : ℕ} {i : Fin d}
    (hi : i ∈ (syntheticTwoLevelSet d)ᶜ) :
    syntheticTwoLevelDist d i = 3 / (2 * (d : ℝ)) := by
  simp [not_lt.mpr (mem_compl_syntheticTwoLevelSet_iff.mp hi)]

/-- On $A = [d / 2]$, `subsetMass (syntheticTwoLevelDist d) A = 1 / 4` for even $d \ge 2$. -/
theorem subsetMass_syntheticTwoLevelDist_low {d : ℕ} (hd2 : 2 ≤ d) (hd : Even d) :
    subsetMass (syntheticTwoLevelDist d) (syntheticTwoLevelSet d) = 1 / 4 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((d / 2 : ℕ) : ℝ) = (d : ℝ) / 2 := by
    obtain ⟨k, rfl⟩ := hd; have hk : (k + k) / 2 = k := by omega
    rw [hk]; push_cast; ring
  have hsum : subsetMass (syntheticTwoLevelDist d) (syntheticTwoLevelSet d) =
      ∑ _i ∈ syntheticTwoLevelSet d, 1 / (2 * (d : ℝ)) := by
    rw [subsetMass_def]
    exact Finset.sum_congr rfl fun _ hi ↦ syntheticTwoLevelDist_of_mem hi
  rw [hsum, Finset.sum_const, card_syntheticTwoLevelSet, nsmul_eq_mul, hcast]
  field_simp [hd0]; ring
/-- On $B = ([d / 2])^{\mathrm{c}}$, `subsetMass (syntheticTwoLevelDist d) B = 3 / 4` for even
$d \ge 2$. -/
theorem subsetMass_syntheticTwoLevelDist_high {d : ℕ} (hd2 : 2 ≤ d) (hd : Even d) :
    subsetMass (syntheticTwoLevelDist d) (syntheticTwoLevelSet d)ᶜ = 3 / 4 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((d / 2 : ℕ) : ℝ) = (d : ℝ) / 2 := by
    obtain ⟨k, rfl⟩ := hd; have hk : (k + k) / 2 = k := by omega
    rw [hk]; push_cast; ring
  have hsum : subsetMass (syntheticTwoLevelDist d) (syntheticTwoLevelSet d)ᶜ =
      ∑ _i ∈ (syntheticTwoLevelSet d)ᶜ, 3 / (2 * (d : ℝ)) := by
    rw [subsetMass_def]
    exact Finset.sum_congr rfl fun _ hi ↦ syntheticTwoLevelDist_of_mem_compl hi
  rw [hsum, Finset.sum_const, card_compl_syntheticTwoLevelSet hd, nsmul_eq_mul, hcast]
  field_simp [hd0]; ring

/-- For even $d \ge 2$, `syntheticTwoLevelDist d ∈ probSimplexInt (Fin d)`. -/
theorem syntheticTwoLevelDist_mem_probSimplexInt {d : ℕ} (hd2 : 2 ≤ d) (hd : Even d) :
    syntheticTwoLevelDist d ∈ probSimplexInt (Fin d) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mem_probSimplexInt_iff, mem_probSimplex_iff]
  have hpos : ∀ i : Fin d, 0 < syntheticTwoLevelDist d i := fun i ↦ by
    rw [syntheticTwoLevelDist_apply]; split_ifs <;> positivity
  refine ⟨⟨fun i ↦ (hpos i).le, ?_⟩, hpos⟩
  rw [← Finset.sum_add_sum_compl (syntheticTwoLevelSet d), ← subsetMass_def, ← subsetMass_def,
    subsetMass_syntheticTwoLevelDist_low hd2 hd, subsetMass_syntheticTwoLevelDist_high hd2 hd]
  norm_num
/-- For even $d \ge 2$, `syntheticTwoLevelDist d ∈ probSimplex (Fin d)`. -/
theorem syntheticTwoLevelDist_mem_probSimplex {d : ℕ} (hd2 : 2 ≤ d) (hd : Even d) :
    syntheticTwoLevelDist d ∈ probSimplex (Fin d) :=
  probSimplexInt_subset_probSimplex (Fin d) (syntheticTwoLevelDist_mem_probSimplexInt hd2 hd)

end SyntheticTwoLevelDistribution

/-! ### 2. Two-Level vs. One-Level Oracle Error and Expected Gain -/

section SyntheticOracleAndGain

/-- When $\phi_l^A(x) > 0$ for $A = [d / 2]$, $\pi_l^{(\mathrm{or}), A}(x) = \frac{1}{2d}$. -/
theorem subOracleFreqMass_syntheticTwoLevelDist_low {d n : ℕ} (l : ℕ) (x : Fin n → Fin d)
    (hφA : 0 < subProfileCount (syntheticTwoLevelSet d) l x) :
    subOracleFreqMass (syntheticTwoLevelSet d) l (syntheticTwoLevelDist d) x =
      1 / (2 * (d : ℝ)) := by
  have hφ0 : (subProfileCount (syntheticTwoLevelSet d) l x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hφA.ne'
  have hsum : subFreqTotalMass (syntheticTwoLevelSet d) l (syntheticTwoLevelDist d) x =
      ∑ _i ∈ subFreqSet (syntheticTwoLevelSet d) l x, 1 / (2 * (d : ℝ)) := by
    rw [subFreqTotalMass_def]
    exact Finset.sum_congr rfl fun _ hi ↦
      syntheticTwoLevelDist_of_mem (subFreqSet_subset (syntheticTwoLevelSet d) l x hi)
  rw [subOracleFreqMass_def, hsum, Finset.sum_const, ← subProfileCount_def, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hφ0]
/-- When $\phi_l^B(x) > 0$ for $B = ([d / 2])^{\mathrm{c}}$,
$\pi_l^{(\mathrm{or}), B}(x) = \frac{3}{2d}$. -/
theorem subOracleFreqMass_syntheticTwoLevelDist_high {d n : ℕ} (l : ℕ) (x : Fin n → Fin d)
    (hφB : 0 < subProfileCount (syntheticTwoLevelSet d)ᶜ l x) :
    subOracleFreqMass (syntheticTwoLevelSet d)ᶜ l (syntheticTwoLevelDist d) x =
      3 / (2 * (d : ℝ)) := by
  have hφ0 : (subProfileCount (syntheticTwoLevelSet d)ᶜ l x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hφB.ne'
  have hsum : subFreqTotalMass (syntheticTwoLevelSet d)ᶜ l (syntheticTwoLevelDist d) x =
      ∑ _i ∈ subFreqSet (syntheticTwoLevelSet d)ᶜ l x, 3 / (2 * (d : ℝ)) := by
    rw [subFreqTotalMass_def]
    exact Finset.sum_congr rfl fun _ hi ↦
      syntheticTwoLevelDist_of_mem_compl (subFreqSet_subset (syntheticTwoLevelSet d)ᶜ l x hi)
  rw [subOracleFreqMass_def, hsum, Finset.sum_const, ← subProfileCount_def, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hφ0]

/-- For every sample $x$ and frequency $l$, the subset oracle error on $A = [d / 2]$ is $0$. -/
theorem subOracleFreqError_syntheticTwoLevelDist_low_eq_zero {d n : ℕ} (l : ℕ)
    (x : Fin n → Fin d) :
    subOracleFreqError (syntheticTwoLevelSet d) l (syntheticTwoLevelDist d) x = 0 := by
  by_cases hφA : 0 < subProfileCount (syntheticTwoLevelSet d) l x
  · rw [subOracleFreqError_def, subOracleFreqMass_syntheticTwoLevelDist_low l x hφA]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [syntheticTwoLevelDist_of_mem (subFreqSet_subset (syntheticTwoLevelSet d) l x hi),
      sub_self, sq, zero_mul]
  · have h0 : subFreqSet (syntheticTwoLevelSet d) l x = ∅ := by
      rw [subProfileCount_def] at hφA; exact Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hφA)
    rw [subOracleFreqError_def, h0, Finset.sum_empty]
/-- For every sample $x$ and frequency $l$, the subset oracle error on $B = ([d / 2])^{\mathrm{c}}$
is $0$. -/
theorem subOracleFreqError_syntheticTwoLevelDist_high_eq_zero {d n : ℕ} (l : ℕ)
    (x : Fin n → Fin d) :
    subOracleFreqError (syntheticTwoLevelSet d)ᶜ l (syntheticTwoLevelDist d) x = 0 := by
  by_cases hφB : 0 < subProfileCount (syntheticTwoLevelSet d)ᶜ l x
  · rw [subOracleFreqError_def, subOracleFreqMass_syntheticTwoLevelDist_high l x hφB]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [syntheticTwoLevelDist_of_mem_compl (subFreqSet_subset (syntheticTwoLevelSet d)ᶜ l x hi),
      sub_self, sq, zero_mul]
  · have h0 : subFreqSet (syntheticTwoLevelSet d)ᶜ l x = ∅ := by
      rw [subProfileCount_def] at hφB; exact Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hφB)
    rw [subOracleFreqError_def, h0, Finset.sum_empty]
/-- The two-level oracle estimator $(\frac{1}{2d}, \frac{3}{2d})$ achieves zero two-level
frequency loss on `syntheticTwoLevelDist d` for every sample $x$ and frequency $l$. -/
theorem twoLevelFreqLoss_syntheticTwoLevelDist_eq_zero {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) :
    twoLevelFreqLoss (syntheticTwoLevelSet d) l (syntheticTwoLevelDist d)
      (1 / (2 * (d : ℝ))) (3 / (2 * (d : ℝ))) x = 0 := by
  rw [twoLevelFreqLoss_def, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨Finset.sum_eq_zero fun i hi ↦ ?_, Finset.sum_eq_zero fun i hi ↦ ?_⟩
  · rw [syntheticTwoLevelDist_of_mem (subFreqSet_subset (syntheticTwoLevelSet d) l x hi),
      sub_self, sq, zero_mul]
  · rw [syntheticTwoLevelDist_of_mem_compl
      (subFreqSet_subset (syntheticTwoLevelSet d)ᶜ l x hi), sub_self, sq, zero_mul]

/-- Exact one-level oracle error of `syntheticTwoLevelDist d` when $\phi_l^A(x) > 0$ and
$\phi_l^B(x) > 0$: $\frac{\phi_l^A \phi_l^B}{\phi_l} \cdot \frac{1}{d^2}$. -/
theorem oracleFreqError_syntheticTwoLevelDist_eq {d n : ℕ} (l : ℕ) (x : Fin n → Fin d)
    (hφA : 0 < subProfileCount (syntheticTwoLevelSet d) l x)
    (hφB : 0 < subProfileCount (syntheticTwoLevelSet d)ᶜ l x) :
    oracleFreqError l (syntheticTwoLevelDist d) x =
      ((subProfileCount (syntheticTwoLevelSet d) l x : ℝ) *
        (subProfileCount (syntheticTwoLevelSet d)ᶜ l x : ℝ) / (profileCount l x : ℝ)) *
        (1 / (d : ℝ) ^ 2) := by
  obtain ⟨i, _⟩ := Finset.card_pos.mp (by rwa [← subProfileCount_def])
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have h := oracleFreqError_sub_subOracleFreqError_eq_mul_sq (syntheticTwoLevelSet d) l
    (syntheticTwoLevelDist d) x hφA hφB
  rw [subOracleFreqError_syntheticTwoLevelDist_low_eq_zero,
    subOracleFreqError_syntheticTwoLevelDist_high_eq_zero, sub_zero, sub_zero,
    subOracleFreqMass_syntheticTwoLevelDist_low l x hφA,
    subOracleFreqMass_syntheticTwoLevelDist_high l x hφB] at h
  rw [h]; field_simp [hd0]; ring
/-- Whenever $d > 0$, $\phi_l^A(x) > 0$, and $\phi_l^B(x) > 0$, the one-level oracle error of
`syntheticTwoLevelDist d` is strictly positive, whereas the two-level oracle error is $0$. -/
theorem oracleFreqError_syntheticTwoLevelDist_pos {d n : ℕ} (hd : 0 < d) (l : ℕ)
    (x : Fin n → Fin d) (hφA : 0 < subProfileCount (syntheticTwoLevelSet d) l x)
    (hφB : 0 < subProfileCount (syntheticTwoLevelSet d)ᶜ l x) :
    0 < oracleFreqError l (syntheticTwoLevelDist d) x := by
  have hφ : 0 < profileCount l x := profileCount_pos_of_subProfileCount_pos hφA
  rw [oracleFreqError_syntheticTwoLevelDist_eq l x hφA hφB]; positivity

private lemma oracleFreqError_eq_zero_of_const {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (x : Fin n → Fin d) (c : ℝ) (hc : ∀ i ∈ freqSet l x, π i = c) :
    oracleFreqError l π x = 0 := by
  by_cases hφ : 0 < profileCount l x
  · have hφ0 : (profileCount l x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hφ.ne'
    have hsum : freqTotalMass l π x = ∑ _i ∈ freqSet l x, c := by
      rw [freqTotalMass_def]; exact Finset.sum_congr rfl hc
    have hor : oracleFreqMass l π x = c := by
      rw [oracleFreqMass_def, hsum, Finset.sum_const, ← profileCount_def, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hφ0]
    rw [oracleFreqError_def, hor]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hc i hi, sub_self, sq, zero_mul]
  · have h0 : freqSet l x = ∅ := by
      rw [profileCount_def] at hφ; exact Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hφ)
    rw [oracleFreqError_def, h0, Finset.sum_empty]

/-- On `syntheticTwoLevelDist d` with partition `syntheticTwoLevelSet d`, `twoLevelExpectedGain`
equals the expected one-level oracle error. -/
theorem twoLevelExpectedGain_syntheticTwoLevelDist_eq {d n : ℕ} (l : ℕ) :
    twoLevelExpectedGain (n := n) (syntheticTwoLevelSet d) l (syntheticTwoLevelDist d) =
      iidExpect (n := n) (syntheticTwoLevelDist d)
        (oracleFreqError l (syntheticTwoLevelDist d)) := by
  rw [twoLevelExpectedGain_def]
  refine congrArg (iidExpect (syntheticTwoLevelDist d)) (funext fun x ↦ ?_)
  by_cases hφ : 0 < subProfileCount (syntheticTwoLevelSet d) l x ∧
      0 < subProfileCount (syntheticTwoLevelSet d)ᶜ l x
  · obtain ⟨i, _⟩ := Finset.card_pos.mp (by rw [← subProfileCount_def]; exact hφ.1)
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
    simp only [hφ, and_self, ite_true]
    rw [oracleFreqError_syntheticTwoLevelDist_eq l x hφ.1 hφ.2,
      subOracleFreqMass_syntheticTwoLevelDist_low l x hφ.1,
      subOracleFreqMass_syntheticTwoLevelDist_high l x hφ.2]; field_simp [hd0]; ring
  · simp only [hφ, ite_false]; symm
    rcases not_and_or.mp hφ with hA0 | hB0
    · have h0 : subFreqSet (syntheticTwoLevelSet d) l x = ∅ := by
        rw [subProfileCount_def] at hA0; exact Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hA0)
      have hfreq : freqSet l x = subFreqSet (syntheticTwoLevelSet d)ᶜ l x := by
        rw [← subFreqSet_union_compl (syntheticTwoLevelSet d) l x, h0, Finset.empty_union]
      exact oracleFreqError_eq_zero_of_const l (syntheticTwoLevelDist d) x (3 / (2 * (d : ℝ)))
        fun i hi ↦ syntheticTwoLevelDist_of_mem_compl
          (subFreqSet_subset (syntheticTwoLevelSet d)ᶜ l x (hfreq ▸ hi))
    · have h0 : subFreqSet (syntheticTwoLevelSet d)ᶜ l x = ∅ := by
        rw [subProfileCount_def] at hB0; exact Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hB0)
      have hfreq : freqSet l x = subFreqSet (syntheticTwoLevelSet d) l x := by
        rw [← subFreqSet_union_compl (syntheticTwoLevelSet d) l x, h0, Finset.union_empty]
      exact oracleFreqError_eq_zero_of_const l (syntheticTwoLevelDist d) x (1 / (2 * (d : ℝ)))
        fun i hi ↦ syntheticTwoLevelDist_of_mem
          (subFreqSet_subset (syntheticTwoLevelSet d) l x (hfreq ▸ hi))

/-- For every even $d \ge 4$ and sample size $n$, the two-level expected oracle gain of
`syntheticTwoLevelDist d` at frequency $l = 0$ is strictly positive. -/
theorem twoLevelExpectedGain_syntheticTwoLevelDist_zero_pos {d : ℕ} (hd4 : 4 ≤ d) (hd : Even d)
    (n : ℕ) :
    0 < twoLevelExpectedGain (n := n) (syntheticTwoLevelSet d) 0 (syntheticTwoLevelDist d) := by
  have hπ_int := syntheticTwoLevelDist_mem_probSimplexInt (by omega : 2 ≤ d) hd
  have hπ := probSimplexInt_subset_probSimplex (Fin d) hπ_int
  let x : Fin n → Fin d := fun _ ↦ ⟨0, by omega⟩
  let i₀ : Fin d := ⟨1, by omega⟩; let j₀ : Fin d := ⟨d / 2, by omega⟩
  have hcnt_i : symbolCount i₀ x = 0 := by
    rw [symbolCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ h; have := congrArg Fin.val h; dsimp [x, i₀] at this; omega
  have hcnt_j : symbolCount j₀ x = 0 := by
    rw [symbolCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ h; have := congrArg Fin.val h; dsimp [x, j₀] at this; omega
  have hprob_pos : 0 < sampleProb (syntheticTwoLevelDist d) x := by
    rw [sampleProb_eq_prod]
    exact Finset.prod_pos fun k _ ↦ coord_pos_of_mem_probSimplexInt hπ_int (x k)
  have herr_pos : 0 < oracleFreqError 0 (syntheticTwoLevelDist d) x :=
    oracleFreqError_syntheticTwoLevelDist_pos (by omega) 0 x
      (by rw [subProfileCount_def]; exact Finset.card_pos.mpr ⟨i₀, mem_subFreqSet_iff.mpr
        ⟨hcnt_i, mem_syntheticTwoLevelSet_iff.mpr (by dsimp [i₀]; omega)⟩⟩)
      (by rw [subProfileCount_def]; exact Finset.card_pos.mpr ⟨j₀, mem_subFreqSet_iff.mpr
        ⟨hcnt_j, mem_compl_syntheticTwoLevelSet_iff.mpr (by dsimp [j₀]; omega)⟩⟩)
  rw [twoLevelExpectedGain_syntheticTwoLevelDist_eq, iidExpect_def]
  refine lt_of_lt_of_le (mul_pos hprob_pos herr_pos) (Finset.single_le_sum
    (f := fun y ↦ sampleProb (syntheticTwoLevelDist d) y *
      oracleFreqError 0 (syntheticTwoLevelDist d) y)
    (fun y _ ↦ mul_nonneg (sampleProb_nonneg hπ y)
      (by rw [oracleFreqError_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.mem_univ x))

end SyntheticOracleAndGain

/-! ### 3. Conditional MSE Counterexamples for Unscaled Good–Turing Estimation -/

section UnscaledConditionalMSECounterexamples

/-- For every $m \ge 1$ and sample $z : \mathrm{Fin}\,m \to \mathrm{Fin}\,(4m)$, at least half of
the $2m$ low-probability symbols in $A = [2m]$ are unseen in $z$, so $M_0^A(\pi, z) \ge 1 / 8$. -/
lemma subFreqTotalMass_syntheticTwoLevelDist_zero_ge {m : ℕ} (hm : 1 ≤ m)
    (z : Fin m → Fin (4 * m)) :
    (1 / 8 : ℝ) ≤
      subFreqTotalMass (syntheticTwoLevelSet (4 * m)) 0 (syntheticTwoLevelDist (4 * m)) z := by
  let A := syntheticTwoLevelSet (4 * m); let π := syntheticTwoLevelDist (4 * m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcard : (A.card : ℝ) = 2 * (m : ℝ) := by
    exact_mod_cast (show A.card = 2 * m by rw [card_syntheticTwoLevelSet]; omega)
  have hset_le : (setCount A z : ℝ) ≤ (m : ℝ) := by exact_mod_cast setCount_le A z
  have hset_eq : (setCount A z : ℝ) = ∑ i ∈ A, (symbolCount i z : ℝ) := by
    exact_mod_cast setCount_eq_sum_symbolCount A z
  have hsum : (∑ i ∈ A, (1 / (8 * (m : ℝ))) * (1 - (symbolCount i z : ℝ))) ≤
      subFreqTotalMass A 0 π z := by
    rw [subFreqTotalMass_def, subFreqSet_def, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hπi : π i = 1 / (8 * (m : ℝ)) := by rw [syntheticTwoLevelDist_of_mem hi]; push_cast; ring
    have hcnt : (1 : ℝ) - (symbolCount i z : ℝ) ≤ if i ∈ freqSet 0 z then (1 : ℝ) else 0 := by
      simp only [mem_freqSet_iff]; cases h : symbolCount i z <;> simp
    simpa [hπi] using mul_le_mul_of_nonneg_left hcnt (by positivity : (0 : ℝ) ≤ 1 / (8 * (m : ℝ)))
  refine le_trans ?_ hsum
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    hcard, ← hset_eq]
  calc (1 / 8 : ℝ) = (1 / (8 * (m : ℝ))) * (m : ℝ) := by field_simp
    _ ≤ (1 / (8 * (m : ℝ))) * (2 * (m : ℝ) - (setCount A z : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- For every $m \ge 1$, on $d = 4m$, $\pi = \mathrm{syntheticTwoLevelDist}(4m)$, and
$A = \mathrm{syntheticTwoLevelSet}(4m)$, the unscaled Good–Turing total-mass estimator $\hat M_0^A$
has conditional bias $\ge 3 / 8$ and conditional MSE $\ge 9 / 64$ under $(\pi|_A)^{\otimes m}$. -/
theorem iidExpect_condDist_sq_unscaled_subGoodTuring_syntheticTwoLevelDist_ge {m : ℕ}
    (hm : 1 ≤ m) :
    let d := 4 * m; let π := syntheticTwoLevelDist d; let A := syntheticTwoLevelSet d
    (3 / 8 : ℝ) ≤ iidExpect (n := m) (condDist π A)
      (fun z ↦ subGoodTuringTotalMass A 0 z - subFreqTotalMass A 0 π z) ∧
    (9 / 64 : ℝ) ≤ iidExpect (n := m) (condDist π A)
      (fun z ↦ (subFreqTotalMass A 0 π z - subGoodTuringTotalMass A 0 z) ^ 2) := by
  intro d π A
  have hd2 : 2 ≤ d := by omega
  have hd_even : Even d := ⟨2 * m, by omega⟩
  have hπ : π ∈ probSimplex (Fin d) := syntheticTwoLevelDist_mem_probSimplex hd2 hd_even
  have hπA_eq : subsetMass π A = 1 / 4 := subsetMass_syntheticTwoLevelDist_low hd2 hd_even
  let q := condDist π A
  have hq : q ∈ probSimplex (Fin d) := condDist_mem_probSimplex hπ (by rw [hπA_eq]; norm_num)
  have hGT_eq : iidExpect (n := m) q (subGoodTuringTotalMass A 0) =
      iidExpect (n := m) q (goodTuringTotalMass 0) := by
    rw [iidExpect_def, iidExpect_def]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : sampleProb q z = 0
    · simp [hz]
    · rw [subGoodTuringTotalMass_eq_goodTuringTotalMass_of_forall_mem hm
        (forall_mem_of_sampleProb_condDist_ne_zero hz)]
  have hM_eq : iidExpect (n := m) q (freqTotalMass 0 q) =
      4 * iidExpect (n := m) q (subFreqTotalMass A 0 π) := by
    rw [← iidExpect_const_mul]; refine congrArg (iidExpect q) (funext fun z ↦ ?_)
    have h1 := subFreqTotalMass_div_subsetMass_eq_freqTotalMass_condDist A 0 π z
    rw [hπA_eq] at h1; linarith
  have hbias_q : 0 ≤ iidExpect (n := m) q (goodTuringTotalMass 0) -
      iidExpect (n := m) q (freqTotalMass 0 q) := by
    rw [iidExpect_goodTuringTotalMass_sub_freqTotalMass (by omega : 0 < m) hq]
    exact mul_nonneg (div_nonneg (by positivity) (by norm_num))
      (iidExpect_freqTotalMass_nonneg hq 1)
  have hM_ge : (1 / 8 : ℝ) ≤ iidExpect (n := m) q (subFreqTotalMass A 0 π) := by
    have h1 := iidExpect_mono hq (fun z ↦ subFreqTotalMass_syntheticTwoLevelDist_zero_ge hm z)
    rwa [iidExpect_const hq] at h1
  have hbias : (3 / 8 : ℝ) ≤
      iidExpect (n := m) q (fun z ↦ subGoodTuringTotalMass A 0 z - subFreqTotalMass A 0 π z) := by
    rw [iidExpect_sub, hGT_eq]; linarith
  refine ⟨hbias, ?_⟩
  have hsq_eq :
      iidExpect (n := m) q (fun z ↦ (subFreqTotalMass A 0 π z - subGoodTuringTotalMass A 0 z) ^ 2) =
        iidExpect (n := m) q
          (fun z ↦ (subGoodTuringTotalMass A 0 z - subFreqTotalMass A 0 π z) ^ 2) :=
    congrArg (iidExpect q) (funext fun z ↦ by ring)
  rw [hsq_eq, iidExpect_sq_eq_var_add_sq hq]
  have hvar_nonneg : 0 ≤ iidExpect (n := m) q (fun z ↦
      (subGoodTuringTotalMass A 0 z - subFreqTotalMass A 0 π z -
        iidExpect (n := m) q
          (fun w ↦ subGoodTuringTotalMass A 0 w - subFreqTotalMass A 0 π w)) ^ 2) :=
    iidExpect_nonneg hq fun _ ↦ sq_nonneg _
  nlinarith

/-- Conditional MSE counterexample on $m = 1000$, $d = 4m = 4000$, $n = 8m = 8000$, with
$\pi = \mathrm{syntheticTwoLevelDist}\,d \in \mathrm{probSimplexInt}(\mathrm{Fin}\,d)$ and
$A = \mathrm{syntheticTwoLevelSet}\,d$: the unscaled conditional MSE exceeds
$\frac{2 c_0}{m + 1}$ for $c_0 = \mathrm{goodTuringConstant}\,0 = 60$. -/
theorem exists_counterexample_unscaled_subGoodTuring_condMSE :
    let m : ℕ := 1000; let d : ℕ := 4 * m; let n : ℕ := 8 * m
    let π : EuclideanSpace ℝ (Fin d) := syntheticTwoLevelDist d
    let A : Finset (Fin d) := syntheticTwoLevelSet d
    2 ≤ d ∧ Even d ∧ 0 + 1 ≤ m ∧ π ∈ probSimplexInt (Fin d) ∧
      0 < subsetMass π A ∧ 0 < subsetMass π Aᶜ ∧
      ((0 : ℕ) : ℝ) ≤ ((n : ℝ) / 2) * min (subsetMass π A) (subsetMass π Aᶜ) ∧
      2 * goodTuringConstant 0 / ((m : ℝ) + 1) <
        iidExpect (n := m) (condDist π A)
          (fun z ↦ (subFreqTotalMass A 0 π z - subGoodTuringTotalMass A 0 z) ^ 2) := by
  intro m d n π A
  have hd2 : 2 ≤ d := by decide
  have hd_even : Even d := ⟨2000, rfl⟩
  have hπA : subsetMass π A = 1 / 4 := subsetMass_syntheticTwoLevelDist_low hd2 hd_even
  have hπB : subsetMass π Aᶜ = 3 / 4 := subsetMass_syntheticTwoLevelDist_high hd2 hd_even
  have hmse := (iidExpect_condDist_sq_unscaled_subGoodTuring_syntheticTwoLevelDist_ge
    (m := 1000) (by decide)).2
  have hlt : 2 * goodTuringConstant 0 / ((m : ℝ) + 1) < 9 / 64 := by
    dsimp [m]; rw [goodTuringConstant_def]; norm_num
  exact ⟨hd2, hd_even, by decide, syntheticTwoLevelDist_mem_probSimplexInt hd2 hd_even,
    by linarith, by linarith, by dsimp [n, m]; rw [hπA, hπB]; norm_num, hlt.trans_le hmse⟩

/-- Universal conditional MSE counterexample: for every $c_0 \in \mathbb{R}$, there exist
$m \ge 1$, $d = 4m$, and $n = 8m$ such that on
$\pi = \mathrm{syntheticTwoLevelDist}\,d \in \mathrm{probSimplexInt}(\mathrm{Fin}\,d)$ and
$A = \mathrm{syntheticTwoLevelSet}\,d$, the unscaled conditional MSE under $(\pi|_A)^{\otimes m}$
strictly exceeds $\frac{2 c_0}{m + 1}$. -/
theorem exists_counterexample_unscaled_subGoodTuring_condMSE_forall :
    ∀ c₀ : ℝ, ∃ (m d n : ℕ), d = 4 * m ∧ n = 8 * m ∧ 2 ≤ d ∧ Even d ∧ 0 + 1 ≤ m ∧
      syntheticTwoLevelDist d ∈ probSimplexInt (Fin d) ∧
      0 < subsetMass (syntheticTwoLevelDist d) (syntheticTwoLevelSet d) ∧
      0 < subsetMass (syntheticTwoLevelDist d) (syntheticTwoLevelSet d)ᶜ ∧
      ((0 : ℕ) : ℝ) ≤ ((n : ℝ) / 2) *
        min (subsetMass (syntheticTwoLevelDist d) (syntheticTwoLevelSet d))
          (subsetMass (syntheticTwoLevelDist d) (syntheticTwoLevelSet d)ᶜ) ∧
      2 * c₀ / ((m : ℝ) + 1) <
        iidExpect (n := m) (condDist (syntheticTwoLevelDist d) (syntheticTwoLevelSet d))
          (fun z ↦ (subFreqTotalMass (syntheticTwoLevelSet d) 0 (syntheticTwoLevelDist d) z -
            subGoodTuringTotalMass (syntheticTwoLevelSet d) 0 z) ^ 2) := by
  intro c₀
  let m : ℕ := Nat.ceil (16 * max c₀ 0) + 1; let d : ℕ := 4 * m; let n : ℕ := 8 * m
  have hm : 1 ≤ m := Nat.le_add_left 1 _; have hd2 : 2 ≤ d := by omega
  have hd_even : Even d := ⟨2 * m, by omega⟩
  have hπA : subsetMass (syntheticTwoLevelDist d) (syntheticTwoLevelSet d) = 1 / 4 :=
    subsetMass_syntheticTwoLevelDist_low hd2 hd_even
  have hπB : subsetMass (syntheticTwoLevelDist d) (syntheticTwoLevelSet d)ᶜ = 3 / 4 :=
    subsetMass_syntheticTwoLevelDist_high hd2 hd_even
  have hmse := (iidExpect_condDist_sq_unscaled_subGoodTuring_syntheticTwoLevelDist_ge hm).2
  have hceil : 16 * max c₀ 0 ≤ (Nat.ceil (16 * max c₀ 0) : ℝ) := Nat.le_ceil _
  have hm_ge : 16 * max c₀ 0 + 1 ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
  have hlt : 2 * c₀ / ((m : ℝ) + 1) < 9 / 64 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hc0 : c₀ ≤ max c₀ 0 := le_max_left c₀ 0; have hmax0 : 0 ≤ max c₀ 0 := le_max_right c₀ 0
    nlinarith
  exact ⟨m, d, n, rfl, rfl, hd2, hd_even, hm, syntheticTwoLevelDist_mem_probSimplexInt hd2 hd_even,
    by linarith, by linarith, by dsimp [n]; rw [hπA, hπB]; simp only [Nat.cast_zero]; positivity,
    hlt.trans_le hmse⟩

end UnscaledConditionalMSECounterexamples

end Papers.arxiv_2601_08535
