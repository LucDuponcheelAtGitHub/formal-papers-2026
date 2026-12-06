module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Miyazaki, Eion Mulrenin, Cosmin
   Pohoata, Michael Zheng, "Improved Ramsey bounds for generalized Schur equations",
   arXiv:2605.15147, https://arxiv.org/abs/2605.15147v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15147.BalancedBounds
public import Papers.arxiv_2605_15147.ArbitraryMThreshold
public import Papers.arxiv_2605_15147.LambertZeroSum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Quantitative Bounds on the Equation Length $m$

This module formalizes Section 5 (*Quantitative aspects*) of *Improved Ramsey bounds for
generalized Schur equations* (`arXiv:2605.15147`) by Rafael Miyazaki, Eion Mulrenin, Cosmin
Pohoata, and Michael Zheng, establishing quantitative upper bounds on the balanced Schur parameter
$m \ge 1$ forced at the exact threshold $N = 2^r$ and in the large-interval regime $N \ge b^r$
($r \ge 3$, $b \ge 2 e \ln r$).

All definitions and theorems are proved under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2605_15147.exists_balancedSchurSolution_le_sub_one`: if $A \subseteq [M]$ is not
  contained in any nonzero residue class modulo $d \ge 2$, then $A$ contains a solution to
  $x_1 + \cdots + x_{m+1} = y_1 + \cdots + y_m$ with $1 \le m \le M - 1$, proved via a minimal-$m$
  primitive balanced identity, monotone sorting, and Lambert's minimal zero-sum bound.
* `Papers.arxiv_2605_15147.not_inNonzeroResidueClass_pair_sub_one` and
  `Papers.arxiv_2605_15147.sharpness_pair_sub_one`: for $M \ge 2$, the subset
  $A = \{M - 1, M\} \subseteq [M]$ avoids every nonzero residue class modulo $d \ge 2$ and attains
  the minimum balanced Schur parameter $m = M - 1$.
* `Papers.arxiv_2605_15147.exists_monoBalancedSchur_le_two_pow_sub_one` and
  `Papers.arxiv_2605_15147.balancedSchurNumber_two_pow_sub_one`: in every $r$-coloring of
  $[2^r]$, there exists a monochromatic $m$-balanced Schur solution with $1 \le m \le 2^r - 1$,
  yielding the exact value $S_{2^r - 1}(r) = 2^r$ for all $r \ge 1$.
* `Papers.arxiv_2605_15147.lt_pow_of_forall_not_hasMonoBalancedSchur_le_ceil`,
  `Papers.arxiv_2605_15147.exists_monoBalancedSchur_le_ceil_of_pow_le`, and
  `Papers.arxiv_2605_15147.exists_monoBalancedSchur_pow_le_ceil`: for $r \ge 3$ and
  $b \ge 2 e \ln r$, every $r$-coloring of $[N]$ avoiding monochromatic $m$-balanced Schur
  solutions for all $1 \le m \le \lceil m_0(r, b) \rceil$ satisfies $N < b^r$, and consequently
  every $r$-coloring of $[b^r]$ admits a monochromatic $m$-balanced Schur solution with
  $1 \le m \le \lceil m_0(r, b) \rceil$.

## Source correspondence

* Section 5 subset bound $1 \le m \le M - 1$ (lines 585–587, proof on lines 593–638):
  `exists_balancedSchurSolution_le_sub_one`.
* Section 5 quantitative $[2^r]$ corollary $1 \le m \le 2^r - 1$ (lines 587–590):
  `exists_monoBalancedSchur_le_two_pow_sub_one`.
* Section 5 sharpness remark at $A = \{M - 1, M\}$ (line 591):
  `not_inNonzeroResidueClass_pair_sub_one`, `sharpness_pair_sub_one`.
* Section 5 large-interval bound on $[b^r]$ (lines 640–651):
  `lt_pow_of_forall_not_hasMonoBalancedSchur_le_ceil`,
  `exists_monoBalancedSchur_le_ceil_of_pow_le`, `exists_monoBalancedSchur_pow_le_ceil`.

## Formalization Notes

In the concluding paragraph of Section 5 (`arXiv:2605.15147`, lines 641–651), the real parameter
$m_0(r, b)$ can be strictly less than $1$ under the stated assumptions $r \ge 3$ and
$b \ge 2 e \ln r$ (for instance at $r = 3, b = 7$; see `largeInterval_unrounded_counterexample` in
`LambertZeroSum.lean`), and even when $m_0 > 1$ is non-integral, the Theorem 1.1 bound
$(2m + 1)^r (r!)^{1/m} < b^r$ can fail for all $1 \le m \le m_0$ (for instance at $r = 20, b = 22$;
see `largeInterval_unrounded_bound_counterexample` in `LambertZeroSum.lean`). Replacing the
unrounded condition $m \le m_0$ by $1 \le m \le \lceil m_0(r, b) \rceil$ yields the sharp valid
statement proved in `lt_pow_of_forall_not_hasMonoBalancedSchur_le_ceil`,
`exists_monoBalancedSchur_le_ceil_of_pow_le`, and `exists_monoBalancedSchur_pow_le_ceil`.
-/

public section

namespace Papers.arxiv_2605_15147

/-! ### Quantitative bound `1 ≤ m ≤ M - 1` via primitive identities and Lambert's theorem -/

/-- If `A ⊆ Finset.Icc 1 M` is not contained in any nonzero residue class modulo `d ≥ 2`, then `A`
admits a balanced Schur solution `x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m` with `1 ≤ m ≤ M - 1`. -/
theorem exists_balancedSchurSolution_le_sub_one {M : ℕ} {A : Set ℕ}
    (hAM : A ⊆ (Finset.Icc 1 M : Set ℕ)) (hnot : ¬ InNonzeroResidueClass A) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M - 1 ∧ HasBalancedSchurSolution A m := by
  classical
  have hfin : A.Finite := (Finset.finite_toSet (Finset.Icc 1 M)).subset hAM
  have hpos : ∀ a ∈ A, 1 ≤ a := fun a ha ↦ (Finset.mem_Icc.mp (hAM ha)).1
  have hle_M : ∀ a ∈ A, a ≤ M := fun a ha ↦ (Finset.mem_Icc.mp (hAM ha)).2
  have hex : ∃ m : ℕ, 1 ≤ m ∧ HasBalancedSchurSolution A m :=
    exists_balancedSchurSolution_of_not_inNonzeroResidueClass hfin hpos hnot
  let m : ℕ := Nat.find hex
  obtain ⟨hm_ge1, hm_sol⟩ : 1 ≤ m ∧ HasBalancedSchurSolution A m := Nat.find_spec hex
  have hm_min : ∀ m' : ℕ, m' < m → 1 ≤ m' → ¬ HasBalancedSchurSolution A m' :=
    fun m' hlt hm' hsol ↦ Nat.find_min hex hlt ⟨hm', hsol⟩
  obtain ⟨x, y, hxA, hyA, hxy_sum⟩ :=
    hasSchurEqSolution_iff.mp (hasBalancedSchurSolution_iff.mp hm_sol)
  let k : ℕ := m + 1
  have hk_ge2 : 2 ≤ k := by omega
  let y₀ : Fin k → ℕ := Fin.cons 0 y
  have hy₀_sum : ∑ i : Fin k, y₀ i = ∑ i : Fin k, x i := by
    dsimp only [k, y₀]
    rw [Fin.sum_univ_succ]
    simp [hxy_sum]
  let σ : Equiv.Perm (Fin k) := Tuple.sort x
  let τ : Equiv.Perm (Fin k) := Tuple.sort y₀
  let p : Fin k → ℕ := x ∘ σ
  let q : Fin k → ℕ := y₀ ∘ τ
  have hp_mono : Monotone p := Tuple.monotone_sort x
  have hq_mono : Monotone q := Tuple.monotone_sort y₀
  have hpA : ∀ i : Fin k, p i ∈ A := fun i ↦ hxA (σ i)
  have hp_pos : ∀ i : Fin k, 1 ≤ p i := fun i ↦ hpos _ (hpA i)
  have hp_le : ∀ i : Fin k, p i ≤ M := fun i ↦ hle_M _ (hpA i)
  let i₀ : Fin k := τ.symm 0
  have hq_i₀ : q i₀ = 0 := by
    simp [q, i₀, y₀]
  have hqA_of_ne : ∀ i : Fin k, i ≠ i₀ → q i ∈ A := by
    intro i hi
    have hτ_ne : τ i ≠ 0 := by
      intro h0
      apply hi
      dsimp only [i₀]
      rw [← h0, Equiv.symm_apply_apply]
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hτ_ne
    dsimp only [q, Function.comp_apply]
    rw [hj]
    simpa [y₀] using hyA j
  have hq_le : ∀ i : Fin k, q i ≤ M := by
    intro i
    by_cases hi : i = i₀
    · rw [hi, hq_i₀]
      exact Nat.zero_le M
    · exact hle_M _ (hqA_of_ne i hi)
  have hpq_sum : ∑ i : Fin k, p i = ∑ i : Fin k, q i := by
    have h1 : ∑ i : Fin k, p i = ∑ i : Fin k, x i := Equiv.sum_comp σ x
    have h2 : ∑ i : Fin k, q i = ∑ i : Fin k, y₀ i := Equiv.sum_comp τ y₀
    rw [h1, h2, hy₀_sum]
  have hprim_zero : ∀ J : Finset (Fin k),
      i₀ ∈ J → J ≠ Finset.univ → ∑ i ∈ J, p i ≠ ∑ i ∈ J, q i := by
    intro J hi₀J hJ_proper hsum_eq
    let J' : Finset (Fin k) := J.erase i₀
    let m' : ℕ := J'.card
    have hJ_card : J.card = m' + 1 := by
      dsimp only [m', J']
      exact (Finset.card_erase_add_one hi₀J).symm
    have hJ_lt_k : J.card < k := by
      have hlt := Finset.card_lt_card
        (Finset.ssubset_univ_iff.mpr hJ_proper)
      simpa [Fintype.card_fin] using hlt
    have hm'_lt : m' < m := by omega
    have hq_erase : ∑ i ∈ J, q i = ∑ i ∈ J', q i := by
      have := Finset.add_sum_erase J q hi₀J
      rw [hq_i₀, zero_add] at this
      exact this.symm
    have hp_eq_q' : ∑ i ∈ J, p i = ∑ i ∈ J', q i := hsum_eq.trans hq_erase
    have hpJ_pos : 1 ≤ ∑ i ∈ J, p i := by
      calc 1 ≤ p i₀ := hp_pos i₀
        _ ≤ ∑ i ∈ J, p i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀J
    have hm'_pos : 1 ≤ m' := by
      rcases eq_or_ne m' 0 with hm'0 | hm'_ne
      · exfalso
        have hJ'_empty : J' = ∅ := Finset.card_eq_zero.mp hm'0
        rw [hJ'_empty, Finset.sum_empty] at hp_eq_q'
        omega
      · omega
    let eL : Fin (m' + 1) ≃ ↥J :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hJ_card])).symm
    let eR : Fin m' ≃ ↥J' :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, m'])).symm
    have hsol_m' : HasBalancedSchurSolution A m' := by
      rw [hasBalancedSchurSolution_iff, hasSchurEqSolution_iff]
      refine ⟨fun u ↦ p (eL u).1, fun v ↦ q (eR v).1, fun u ↦ hpA (eL u).1, ?_, ?_⟩
      · intro v
        have hv_mem : (eR v).1 ∈ J' := (eR v).2
        have hv_ne : (eR v).1 ≠ i₀ := (Finset.mem_erase.mp hv_mem).1
        exact hqA_of_ne (eR v).1 hv_ne
      · have hsumL : ∑ u : Fin (m' + 1), p (eL u).1 = ∑ i ∈ J, p i := by
          rw [Equiv.sum_comp eL (fun x : ↥J ↦ p x.1), Finset.sum_coe_sort]
        have hsumR : ∑ v : Fin m', q (eR v).1 = ∑ i ∈ J', q i := by
          rw [Equiv.sum_comp eR (fun x : ↥J' ↦ q x.1), Finset.sum_coe_sort]
        rw [hsumL, hsumR, hp_eq_q']
    exact hm_min m' hm'_lt hm'_pos hsol_m'
  let d : Fin k → ℤ := fun i ↦ (p i : ℤ) - (q i : ℤ)
  have hd_mzs : IsMinimalZeroSumSeq d := by
    rw [isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero, isZeroSumSeq_iff]
    refine ⟨?_, ?_⟩
    · simp only [d, Finset.sum_sub_distrib]
      have hpq_int : (∑ i : Fin k, (p i : ℤ)) = ∑ i : Fin k, (q i : ℤ) := by
        exact_mod_cast hpq_sum
      omega
    · intro I hI_ne hI_sum
      by_contra hI_proper
      simp only [d, Finset.sum_sub_distrib] at hI_sum
      have hI_nat : ∑ i ∈ I, p i = ∑ i ∈ I, q i := by
        have hI_int : (∑ i ∈ I, (p i : ℤ)) = ∑ i ∈ I, (q i : ℤ) := by omega
        exact_mod_cast hI_int
      by_cases hi₀I : i₀ ∈ I
      · exact hprim_zero I hi₀I hI_proper hI_nat
      · have hi₀_compl : i₀ ∈ Iᶜ := Finset.mem_compl.mpr hi₀I
        have hcompl_proper : Iᶜ ≠ Finset.univ := by
          intro huniv
          obtain ⟨u, hu⟩ := hI_ne
          have hu_compl : u ∈ Iᶜ := huniv ▸ Finset.mem_univ u
          exact (Finset.mem_compl.mp hu_compl) hu
        have hcompl_nat : ∑ i ∈ Iᶜ, p i = ∑ i ∈ Iᶜ, q i := by
          have hp_tot := Finset.sum_add_sum_compl I p
          have hq_tot := Finset.sum_add_sum_compl I q
          omega
        exact hprim_zero Iᶜ hi₀_compl hcompl_proper hcompl_nat
  let P_pos : Finset (Fin k) := Finset.univ.filter (fun i ↦ 0 < d i)
  let P_neg : Finset (Fin k) := Finset.univ.filter (fun i ↦ d i < 0)
  have hP_pos : P_pos.Nonempty := by
    obtain ⟨i, hi⟩ := isMinimalZeroSumSeq_exists_pos_of_two_le hd_mzs hk_ge2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hP_neg : P_neg.Nonempty := by
    obtain ⟨i, hi⟩ := isMinimalZeroSumSeq_exists_neg_of_two_le hd_mzs hk_ge2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let a : ℤ := P_pos.sup' hP_pos d
  let b : ℤ := P_neg.sup' hP_neg (fun i ↦ -d i)
  have ha_ub : ∀ i : Fin k, 0 < d i → d i ≤ a := fun i hi ↦
    Finset.le_sup' d (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hb_ub : ∀ i : Fin k, d i < 0 → -d i ≤ b := fun i hi ↦
    Finset.le_sup' (fun j ↦ -d j) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hk_le_ab : (k : ℤ) ≤ a + b := (lambert_card_pos_neg_le hd_mzs hk_ge2 ha_ub hb_ub).2.2
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup' hP_pos d
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup' hP_neg (fun t ↦ -d t)
  have hi_pos : 0 < d i := (Finset.mem_filter.mp hi_mem).2
  have hj_neg : d j < 0 := (Finset.mem_filter.mp hj_mem).2
  have hij_ne : i ≠ j := fun h ↦ by
    rw [h] at hi_pos
    omega
  have hab_le_M : a + b ≤ (M : ℤ) := by
    have ha_val : a = (p i : ℤ) - (q i : ℤ) := hi_eq
    have hb_val : b = (q j : ℤ) - (p j : ℤ) := by
      dsimp only [b]
      rw [hj_eq]
      dsimp only [d]
      ring
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · have hp_ij : p i ≤ p j := hp_mono hlt.le
      have hq_ij : q i ≤ q j := hq_mono hlt.le
      have hqj_M : q j ≤ M := hq_le j
      omega
    · have hp_ji : p j ≤ p i := hp_mono hgt.le
      have hq_ji : q j ≤ q i := hq_mono hgt.le
      have hpi_M : p i ≤ M := hp_le i
      omega
  have hm_le : m ≤ M - 1 := by
    have hkM : (m + 1 : ℤ) ≤ (M : ℤ) := by
      dsimp only [k] at hk_le_ab
      push_cast at hk_le_ab
      omega
    have hkM_nat : m + 1 ≤ M := by exact_mod_cast hkM
    omega
  exact ⟨m, hm_ge1, hm_le, hm_sol⟩

/-! ### Sharpness of `m ≤ M - 1` and quantitative `[2^r]` bound -/

private lemma pair_sub_one_subset_Icc {M : ℕ} (hM : 2 ≤ M) :
    ({M - 1, M} : Set ℕ) ⊆ (Finset.Icc 1 M : Set ℕ) := by
  rintro a (rfl | rfl)
  · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

private lemma not_exists_nonzero_residue_pair_sub_one {M : ℕ} (hM : 2 ≤ M) :
    ¬ ∃ d r₀ : ℕ, 1 < d ∧ 0 < r₀ ∧ r₀ < d ∧ ∀ a ∈ ({M - 1, M} : Set ℕ), a % d = r₀ := by
  rintro ⟨d, r₀, hd, _, _, hmod⟩
  have h1 : (M - 1) % d = r₀ := hmod (M - 1) (by simp)
  have h2 : M % d = r₀ := hmod M (by simp)
  have hdiv1 : d * ((M - 1) / d) + r₀ = M - 1 := by
    have := Nat.div_add_mod (M - 1) d
    omega
  have hdiv2 : d * (M / d) + r₀ = M := by
    have := Nat.div_add_mod M d
    omega
  rcases le_or_gt (M / d) ((M - 1) / d) with hle | hgt
  · have hmul : d * (M / d) ≤ d * ((M - 1) / d) := Nat.mul_le_mul_left d hle
    omega
  · have hmul : d * (((M - 1) / d) + 1) ≤ d * (M / d) := Nat.mul_le_mul_left d hgt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- For `2 ≤ M`, the subset `{M - 1, M}` does not satisfy `InNonzeroResidueClass`. -/
theorem not_inNonzeroResidueClass_pair_sub_one {M : ℕ} (hM : 2 ≤ M) :
    ¬ InNonzeroResidueClass ({M - 1, M} : Set ℕ) := by
  rw [inNonzeroResidueClass_iff_mod]
  rintro ⟨d, r₀, hd, hr0_pos, hr0_lt, hmod⟩
  exact not_exists_nonzero_residue_pair_sub_one hM ⟨d, r₀, by omega, hr0_pos, hr0_lt, hmod⟩

/-- Combined sharpness witness at `{M - 1, M}` (`2 ≤ M`): `{M - 1, M} ⊆ Finset.Icc 1 M` avoids
every nonzero residue class modulo `d ≥ 2`, admits an `(M - 1)`-balanced Schur solution, and
admits no `m`-balanced Schur solution for any `m < M - 1`. -/
theorem sharpness_pair_sub_one {M : ℕ} (hM : 2 ≤ M) :
    ({M - 1, M} : Set ℕ) ⊆ (Finset.Icc 1 M : Set ℕ) ∧
      ¬ InNonzeroResidueClass ({M - 1, M} : Set ℕ) ∧
      HasBalancedSchurSolution ({M - 1, M} : Set ℕ) (M - 1) ∧
      ∀ m : ℕ, m < M - 1 → ¬ HasBalancedSchurSolution ({M - 1, M} : Set ℕ) m :=
  ⟨pair_sub_one_subset_Icc hM, not_inNonzeroResidueClass_pair_sub_one hM,
    hasBalancedSchurSolution_pair_sub_one hM,
    fun _ hm ↦ not_hasBalancedSchurSolution_pair_sub_one_of_lt hM hm⟩

/-- **Quantitative Arbitrary-Length Threshold Bound**: for every `r : ℕ` and every `r`-coloring
`c` of `[2 ^ r]`, there exists `m : ℕ` with `1 ≤ m ≤ 2 ^ r - 1` such that `c` contains a
monochromatic solution to `x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m`. -/
theorem exists_monoBalancedSchur_le_two_pow_sub_one (r : ℕ)
    (c : ↥(Finset.Icc 1 (2 ^ r)) → Fin r) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 ^ r - 1 ∧ HasMonoBalancedSchur c m := by
  obtain ⟨m₀, _, hm₀⟩ := exists_monoBalancedSchur_two_pow r c
  obtain ⟨s, hs_sol⟩ := hasMonoSchurEq_iff.mp (hasMonoBalancedSchur_iff.mp hm₀)
  have hnot_res : ¬ InNonzeroResidueClass (colorClass c s) := fun hres ↦
    not_hasBalancedSchurSolution_of_inNonzeroResidueClass hres m₀
      (hasBalancedSchurSolution_iff.mpr hs_sol)
  obtain ⟨m, hm1, hm_le, hm_sol⟩ :=
    exists_balancedSchurSolution_le_sub_one (colorClass_subset_Icc c s) hnot_res
  exact ⟨m, hm1, hm_le,
    hasMonoBalancedSchur_iff.mpr
      (hasMonoSchurEq_iff.mpr ⟨s, hasBalancedSchurSolution_iff.mp hm_sol⟩)⟩

/-- Exact evaluation `S_{2^r - 1}(r) = 2 ^ r` for all `r ≥ 1`, obtained by padding the
quantitative `[2 ^ r]` solution of length `m ≤ 2 ^ r - 1` up to `2 ^ r - 1` and combining with
`2 ^ r ≤ S_m(r)`. -/
theorem balancedSchurNumber_two_pow_sub_one {r : ℕ} (hr : 1 ≤ r) :
    balancedSchurNumber (2 ^ r - 1) r = 2 ^ r := by
  have hm_pos : 1 ≤ 2 ^ r - 1 := by
    have h2 : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega
  apply le_antisymm
  · rw [balancedSchurNumber_le_iff hm_pos, forcesMonoBalancedSchur_iff, forcesMonoSchurEq_iff]
    intro c
    obtain ⟨m, _, hm_le, hm_sol⟩ := exists_monoBalancedSchur_le_two_pow_sub_one r c
    exact hasMonoBalancedSchur_iff.mp (hm_sol.mono_param hm_le)
  · exact two_pow_le_balancedSchurNumber hm_pos r

/-! ### Repaired large-interval quantitative bounds (`1 ≤ m ≤ ⌈m_0(r, b)⌉`) -/

/-- If `3 ≤ r`, `2 * exp 1 * log r ≤ b`, and `c : ↥(Finset.Icc 1 N) → Fin r` avoids monochromatic
`m`-balanced Schur solutions for all `1 ≤ m ≤ Nat.ceil (largeIntervalThresholdM0 r b)`, then
`(N : ℝ) < b ^ r`. -/
theorem lt_pow_of_forall_not_hasMonoBalancedSchur_le_ceil {r N : ℕ} {b : ℝ}
    (hr : 3 ≤ r) (hb : 2 * Real.exp 1 * Real.log r ≤ b)
    {c : ↥(Finset.Icc 1 N) → Fin r}
    (hc : ∀ m : ℕ, 1 ≤ m → m ≤ Nat.ceil (largeIntervalThresholdM0 r b) →
      ¬ HasMonoBalancedSchur c m) :
    (N : ℝ) < b ^ r := by
  obtain ⟨_, m, hm1, hm_le, hlt⟩ := exists_lt_pow_of_largeInterval hr hb
  exact lt_of_le_of_lt (le_of_not_hasMonoBalancedSchur hm1 (hc m hm1 hm_le)) hlt

/-- For `3 ≤ r`, `2 * exp 1 * log r ≤ b`, and `b ^ r ≤ (N : ℝ)`, every `r`-coloring of `[N]`
admits a monochromatic `m`-balanced Schur solution for some
`1 ≤ m ≤ Nat.ceil (largeIntervalThresholdM0 r b)`. -/
theorem exists_monoBalancedSchur_le_ceil_of_pow_le {r N : ℕ} {b : ℝ}
    (hr : 3 ≤ r) (hb : 2 * Real.exp 1 * Real.log r ≤ b) (hN : b ^ r ≤ (N : ℝ))
    (c : ↥(Finset.Icc 1 N) → Fin r) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Nat.ceil (largeIntervalThresholdM0 r b) ∧
      HasMonoBalancedSchur c m := by
  by_contra h
  push Not at h
  exact not_lt_of_ge hN (lt_pow_of_forall_not_hasMonoBalancedSchur_le_ceil hr hb h)

/-- Integer-base specialization on `[b ^ r]`: for `3 ≤ r` and `2 * exp 1 * log r ≤ (b : ℝ)`, every
`r`-coloring of `[b ^ r]` contains a monochromatic `m`-balanced Schur solution for some
`1 ≤ m ≤ Nat.ceil (largeIntervalThresholdM0 r b)`. -/
theorem exists_monoBalancedSchur_pow_le_ceil {r b : ℕ}
    (hr : 3 ≤ r) (hb : 2 * Real.exp 1 * Real.log r ≤ (b : ℝ))
    (c : ↥(Finset.Icc 1 (b ^ r)) → Fin r) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Nat.ceil (largeIntervalThresholdM0 r b) ∧
      HasMonoBalancedSchur c m :=
  exists_monoBalancedSchur_le_ceil_of_pow_le hr hb (by exact_mod_cast le_rfl) c

end Papers.arxiv_2605_15147

end
