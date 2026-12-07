module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.GibbsFreeEnergy
public import Papers.arxiv_2609_29891.SteadyState

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Ratio-Test Region Bounds and Multiplicative Partition Coefficients

This module proves the ratio-test necessity and sufficiency bounds relating `HasLevelSumRatioLimit`
to `regionOfExistence`, and formalizes the $\beta = 0$ equal-volume multiplicative partition
coefficients $Q_{r,s} = \lambda^r \mu^s e^{-(v(r+s))^{2/3}}$ (normalized to $1$ on monomers),
verifying all structural assumptions with $m_\infty(z, w) = \max(\lambda z, \mu w)$,
$\mathcal{E} = [0, 1/\lambda] \times [0, 1/\mu]$, and boundary mass-loss pinning, for Jens Scholten,
*Long Time Behaviour of the Two-Component Becker--Döring System*, `arXiv:2609.29891v2`.

## Main declarations

* `levelSumRatioLimit_le_one_of_mem_regionOfExistence`,
  `mem_regionOfExistence_of_levelSumRatioLimit_lt_one`: ratio-test bounds for $\mathcal{E}$.
* `multiplicativeQ`, `hasRootBounds_multiplicativeQ`, `hasBoundaryCombBounds_multiplicativeQ`,
  `isLogConcaveLevel_multiplicativeQ`, `hasLevelMaxRatioLimit_multiplicativeQ`,
  `hasLevelSumRatioLimit_multiplicativeQ`: structural and ratio-limit properties for $\beta = 0$.
* `multiplicativeQGeneral`, `not_isLogConcaveLevel_multiplicativeQGeneral`,
  `not_isLiteralLogConcaveLevel_multiplicativeQGeneral`: general two-volume ($v_1 \neq v_2$)
  multiplicative coefficients and violation of discrete level log-concavity.
* `regionOfExistence_multiplicativeQ`, `steadyStateLimit_multiplicativeQ`, `multiplicativeCoeff`:
  rectangle $\mathcal{E} = [0, 1/\lambda] \times [0, 1/\mu]$ and boundary pinning of $(z, w)$.

## Source correspondence

* Ratio-test bounds for $\mathcal{E}$: `proofs/regionOfExistencePhi.tex`,
  `examples/multiplicativeCoeff.tex`.
* Multiplicative $\beta = 0$ coefficients (`multiplicativeCoeff`, Example 3.3): `MainTheorem.tex`
  line 23, `examples/multiplicativeCoeff.tex` lines 1--10, `pictures/longTimeMultiplicative.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

open Filter Topology

/-! ### Ratio-Test Characterization of `regionOfExistence` -/

private lemma inXPlus_of_summable_weighted {c : ℕ × ℕ → ℝ} (hnn : ∀ p ∈ Omega, 0 ≤ c p)
    (hsum : Summable (fun p : Omega ↦ ((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1)) : InXPlus c :=
  inXPlus_def.mpr ⟨hnn,
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hnn p.1 p.2))
      (fun p ↦ mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_add_right p.1.1 p.1.2) (hnn p.1 p.2)) hsum,
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hnn p.1 p.2))
      (fun p ↦ mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_add_left p.1.2 p.1.1) (hnn p.1 p.2)) hsum⟩

private lemma levelSum_pos {Q : ℕ × ℕ → ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p) {z w : ℝ}
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hzw : 0 < max z w) {k : ℕ} (hk : 1 ≤ k) :
    0 < ∑ p ∈ omegaEq k, equil Q z w p := by
  have hnn : ∀ p ∈ omegaEq k, 0 ≤ equil Q z w p := fun p hp ↦ by
    have := mem_omegaEq_iff.mp hp; rw [equil_apply]
    exact mul_nonneg (mul_nonneg (pow_nonneg hz _) (pow_nonneg hw _))
      (hQ p (mem_Omega_iff.mpr (by omega))).le
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · have hm : (0, k) ∈ omegaEq k := mem_omegaEq_iff.mpr (by dsimp; omega)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn hm)
    rw [equil_apply, pow_zero, one_mul]
    exact mul_pos (pow_pos (by simpa using hzw) k) (hQ (0, k) (mem_Omega_iff.mpr (by dsimp; omega)))
  · have hm : (k, 0) ∈ omegaEq k := mem_omegaEq_iff.mpr rfl
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn hm)
    rw [equil_apply, pow_zero, mul_one]
    exact mul_pos (pow_pos hz_pos k) (hQ (k, 0) (mem_Omega_iff.mpr hk))

/-- Under `HasLevelSumRatioLimit Q mInf`, any $(z, w) \in \mathcal{E}$ with $\max(z, w) > 0$
satisfies $m_\infty(z, w) \le 1$. -/
theorem levelSumRatioLimit_le_one_of_mem_regionOfExistence {Q : ℕ × ℕ → ℝ}
    {mInf : ℝ → ℝ → ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p) (hLim : HasLevelSumRatioLimit Q mInf)
    {z w : ℝ} (hmem : (z, w) ∈ regionOfExistence Q) (hzw : 0 < max z w) :
    mInf z w ≤ 1 := by
  obtain ⟨hz, hw, heq⟩ := mem_regionOfExistence_iff.mp hmem
  obtain ⟨hm_pos_fn, hconv⟩ := hasLevelSumRatioLimit_def.mp hLim
  have hm_pos : 0 < mInf z w := hm_pos_fn z w hz hw hzw
  by_contra hgt; push Not at hgt
  set ε : ℝ := (mInf z w - 1) / (2 * mInf z w)
  obtain ⟨M₀, hM₀⟩ := hconv (max z w) (max z w) ε hzw hzw (div_pos (by linarith) (by positivity))
  set K : ℕ := max M₀ 2
  let S : ℕ → ℝ := fun k ↦ ∑ p ∈ omegaEq k, equil Q z w p
  have hSK_pos : 0 < S K := levelSum_pos hQ hz hw hzw (by omega)
  have hstep : ∀ m : ℕ, S K ≤ S (K + m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hbd := hM₀ (K + m + 1) (by omega) z w hz hw le_rfl le_rfl
      have h1ge : 1 ≤ (1 - ε) * mInf z w := by
        have hid : (1 - ε) * mInf z w = (mInf z w + 1) / 2 := by
          dsimp [ε]; field_simp [hm_pos.ne']; ring
        linarith
      have hlo : (1 - ε) * mInf z w ≤ levelSumRatio Q z w (K + m + 1) := by
        linarith [(abs_le.mp hbd).1]
      have hrat : 1 ≤ S (K + m + 1) / S (K + m) := by
        simpa [S, levelSumRatio_def] using h1ge.trans hlo
      exact ih.trans ((one_le_div (levelSum_pos hQ hz hw hzw (by omega))).mp hrat)
  set B : ℝ := ∑' p : Omega, ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1
  obtain ⟨L, hL⟩ := exists_nat_gt (B / S K)
  have hfin_le : ∑ p ∈ omegaSubFinset (K + L), ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1 ≤ B :=
    heq.summable_weighted.sum_le_tsum (omegaSubFinset (K + L))
      fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (heq.nonneg p.2)
  rw [sum_omegaSubFinset (K + L) (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) * equil Q z w p),
    sum_omegaLe_eq_sum_Icc_omegaEq] at hfin_le
  have hsum_ge : ((L + 1 : ℕ) : ℝ) * S K ≤
      ∑ n ∈ Finset.Icc 1 (K + L), ∑ p ∈ omegaEq n, ((p.1 + p.2 : ℕ) : ℝ) * equil Q z w p := by
    calc ((L + 1 : ℕ) : ℝ) * S K
        = ∑ _n ∈ Finset.Icc K (K + L), S K := by
          rw [Finset.sum_const, Nat.card_Icc, show K + L + 1 - K = L + 1 by omega, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Icc K (K + L), ∑ p ∈ omegaEq n, ((p.1 + p.2 : ℕ) : ℝ) * equil Q z w p := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnK := (Finset.mem_Icc.mp hn).1
          have hSK : S K ≤ S n := by simpa [Nat.add_sub_of_le hnK] using hstep (n - K)
          refine hSK.trans (Finset.sum_le_sum fun p hp ↦ ?_)
          have hp_eq := mem_omegaEq_iff.mp hp
          have hp_om : p ∈ Omega := mem_Omega_iff.mpr (by omega)
          have hn1 : (1 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by
            rw [hp_eq]; exact_mod_cast (by omega : 1 ≤ n)
          nlinarith [heq.nonneg hp_om]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
          fun n hn _ ↦ Finset.sum_nonneg fun p hp ↦ mul_nonneg (Nat.cast_nonneg _) <|
            heq.nonneg (mem_Omega_iff.mpr ((mem_omegaEq_iff.mp hp).symm ▸ (Finset.mem_Icc.mp hn).1))
  have hgt_B : B < ((L + 1 : ℕ) : ℝ) * S K := by
    have := (div_lt_iff₀ hSK_pos).mp hL; push_cast; linarith
  linarith

/-- Under `HasLevelSumRatioLimit Q mInf`, any non-negative $(z, w)$ with $\max(z, w) = 0$ or
$m_\infty(z, w) < 1$ lies in `regionOfExistence Q`. -/
theorem mem_regionOfExistence_of_levelSumRatioLimit_lt_one {Q : ℕ × ℕ → ℝ}
    {mInf : ℝ → ℝ → ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p) (hLim : HasLevelSumRatioLimit Q mInf)
    {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hlt : max z w = 0 ∨ mInf z w < 1) :
    (z, w) ∈ regionOfExistence Q := by
  rw [mem_regionOfExistence_iff]
  have hnn : ∀ p ∈ Omega, 0 ≤ equil Q z w p := fun p hp ↦ by
    rw [equil_apply]; exact mul_nonneg (mul_nonneg (pow_nonneg hz _) (pow_nonneg hw _)) (hQ p hp).le
  refine ⟨hz, hw, inXPlus_of_summable_weighted hnn ?_⟩
  rcases eq_or_lt_of_le (le_max_of_le_left hz) with h0 | hzw_pos
  · have hz0 : z = 0 := le_antisymm ((le_max_left z w).trans h0.symm.le) hz
    have hw0 : w = 0 := le_antisymm ((le_max_right z w).trans h0.symm.le) hw
    subst hz0 hw0
    refine summable_zero.congr fun p ↦ ?_
    have := mem_Omega_iff.mp p.2; rw [equil_apply]
    rcases Nat.eq_zero_or_pos p.1.1 with hr0 | hr_pos
    · simp [zero_pow (by omega : p.1.2 ≠ 0)]
    · simp [zero_pow hr_pos.ne']
  · have hm_lt : mInf z w < 1 := hlt.resolve_left hzw_pos.ne'
    obtain ⟨hm_pos_fn, hconv⟩ := hasLevelSumRatioLimit_def.mp hLim
    have hm_pos : 0 < mInf z w := hm_pos_fn z w hz hw hzw_pos
    set q : ℝ := (mInf z w + 1) / 2
    have hq_pos : 0 < q := by dsimp [q]; linarith
    set ε : ℝ := (q - mInf z w) / mInf z w
    obtain ⟨M₀, hM₀⟩ := hconv (max z w) (max z w) ε hzw_pos hzw_pos
      (div_pos (by dsimp [q]; linarith) hm_pos)
    set K : ℕ := max M₀ 2
    let S : ℕ → ℝ := fun k ↦ ∑ p ∈ omegaEq k, equil Q z w p
    have hstep : ∀ m : ℕ, S (K + m) ≤ (S K / q ^ K) * q ^ (K + m) := fun m ↦ by
      induction m with
      | zero => simp [div_mul_cancel₀ _ (pow_pos hq_pos K).ne']
      | succ m ih =>
        have hbd := hM₀ (K + m + 1) (by omega) z w hz hw le_rfl le_rfl
        have hhi : levelSumRatio Q z w (K + m + 1) ≤ q := by
          have hid : mInf z w + ε * mInf z w = q := by dsimp [ε]; field_simp [hm_pos.ne']; ring
          linarith [(abs_le.mp hbd).2]
        have hrat : S (K + m + 1) ≤ q * S (K + m) :=
          (div_le_iff₀ (levelSum_pos hQ hz hw hzw_pos (by omega))).mp
            (by simpa [S, levelSumRatio_def] using hhi)
        calc S (K + (m + 1)) ≤ q * ((S K / q ^ K) * q ^ (K + m)) :=
              hrat.trans (mul_le_mul_of_nonneg_left ih hq_pos.le)
          _ = (S K / q ^ K) * q ^ (K + (m + 1)) := by
              rw [show K + (m + 1) = (K + m) + 1 by omega, pow_succ]; ring
    have hgeom' : Summable (fun n : ℕ ↦ (S K / q ^ K) * ((n : ℝ) * q ^ n)) :=
      ((summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_eq_abs, abs_of_pos hq_pos]; dsimp [q]; linarith)).congr
        fun n ↦ by simp).mul_left (S K / q ^ K)
    set C_tot : ℝ := (∑ n ∈ Finset.Icc 1 K, (n : ℝ) * S n) +
      ∑' n : ℕ, (S K / q ^ K) * ((n : ℝ) * q ^ n)
    have hSK_pos : 0 < S K := levelSum_pos hQ hz hw hzw_pos (by omega)
    refine summable_of_sum_le
      (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hnn p.1 p.2)) (c := C_tot) fun F ↦ ?_
    let N := F.sup (fun p ↦ p.1.1 + p.1.2)
    have hF_sub : F ⊆ omegaSubFinset N := fun p hp ↦
      mem_omegaSubFinset_iff.mpr (Finset.le_sup (f := fun r : Omega ↦ r.1.1 + r.1.2) hp)
    have hle1 : ∑ p ∈ F, ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q z w p.1 ≤
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S n := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hF_sub
        fun p _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hnn p.1 p.2)).trans_eq ?_
      rw [sum_omegaSubFinset N (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) * equil Q z w p),
        sum_omegaLe_eq_sum_Icc_omegaEq]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp ↦ by rw [mem_omegaEq_iff.mp hp]
    classical
    refine hle1.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n : ℕ ↦ n ≤ K)]
    have h1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ n ≤ K), (n : ℝ) * S n ≤
        ∑ n ∈ Finset.Icc 1 K, (n : ℝ) * S n :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
          (Finset.mem_filter.mp hn).2⟩)
        fun n hn _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (levelSum_pos hQ hz hw hzw_pos (Finset.mem_Icc.mp hn).1).le
    have h2 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ ¬ n ≤ K), (n : ℝ) * S n ≤
        ∑' n : ℕ, (S K / q ^ K) * ((n : ℝ) * q ^ n) := by
      refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
        (hgeom'.sum_le_tsum _ fun _ _ ↦ by positivity)
      have hgtK : K < n := Nat.lt_of_not_ge (Finset.mem_filter.mp hn).2
      have hSn : S n ≤ (S K / q ^ K) * q ^ n := by
        simpa [Nat.add_sub_of_le hgtK.le] using hstep (n - K)
      linarith [mul_le_mul_of_nonneg_left hSn (Nat.cast_nonneg (α := ℝ) n)]
    dsimp [C_tot]; linarith

/-! ### Multiplicative Equal-Volume Partition Coefficients ($\beta = 0$) -/

/-- Equal-volume multiplicative partition coefficients $Q_{r,s}$: normalized to $1$ on $(1, 0)$ and
$(0, 1)$, and $\lambda^r \mu^s e^{-(v(r+s))^{2/3}}$ for $r + s \ge 2$. -/
@[expose]
noncomputable def multiplicativeQ (lam mu v : ℝ) (p : ℕ × ℕ) : ℝ :=
  if p = (1, 0) ∨ p = (0, 1) then 1
  else lam ^ p.1 * mu ^ p.2 * Real.exp (-((v * ((p.1 + p.2 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)))

lemma multiplicativeQ_def (lam mu v : ℝ) (p : ℕ × ℕ) : multiplicativeQ lam mu v p =
    if p = (1, 0) ∨ p = (0, 1) then 1
    else lam ^ p.1 * mu ^ p.2 * Real.exp (-((v * ((p.1 + p.2 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3))) := rfl

@[simp] lemma multiplicativeQ_one_zero (lam mu v : ℝ) : multiplicativeQ lam mu v (1, 0) = 1 := by
  simp [multiplicativeQ_def]

@[simp] lemma multiplicativeQ_zero_one (lam mu v : ℝ) : multiplicativeQ lam mu v (0, 1) = 1 := by
  simp [multiplicativeQ_def]

/-- Formula for `multiplicativeQ` on all clusters of total size $r + s \ge 2$. -/
lemma multiplicativeQ_of_two_le (lam mu v : ℝ) {p : ℕ × ℕ} (hp : 2 ≤ p.1 + p.2) :
    multiplicativeQ lam mu v p =
      lam ^ p.1 * mu ^ p.2 * Real.exp (-((v * ((p.1 + p.2 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3))) := by
  have hne : ¬ (p = (1, 0) ∨ p = (0, 1)) := by rintro (rfl | rfl) <;> omega
  simp [multiplicativeQ_def, hne]

/-- Strict positivity of `multiplicativeQ lam mu v` on $\Omega$ when $\lambda, \mu > 0$. -/
lemma multiplicativeQ_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (v : ℝ)
    {p : ℕ × ℕ} (_hp : p ∈ Omega) : 0 < multiplicativeQ lam mu v p := by
  rw [multiplicativeQ_def]; split_ifs
  · exact zero_lt_one
  · exact mul_pos (mul_pos (pow_pos hlam _) (pow_pos hmu _)) (Real.exp_pos _)

private lemma multiplicativeQ_swap (lam mu v : ℝ) (r s : ℕ) :
    multiplicativeQ lam mu v (r, s) = multiplicativeQ mu lam v (s, r) := by
  by_cases h : (r, s) = (1, 0) ∨ (r, s) = (0, 1)
  · rcases h with h | h <;> cases h <;> simp [multiplicativeQ_def]
  · have h' : ¬ ((s, r) = (1, 0) ∨ (s, r) = (0, 1)) := by
      rintro (h' | h') <;> apply h <;> simp_all
    simp only [multiplicativeQ_def, h, h', ↓reduceIte,
      show ((r + s : ℕ) : ℝ) = ((s + r : ℕ) : ℝ) by exact_mod_cast Nat.add_comm r s]; ring

/-- Root bounds `HasRootBounds (multiplicativeQ lam mu v)` for $\lambda, \mu, v > 0$. -/
theorem hasRootBounds_multiplicativeQ {lam mu v : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v) :
    HasRootBounds (multiplicativeQ lam mu v) := by
  rw [hasRootBounds_def]
  have hmin_pos : 0 < min lam mu := lt_min hlam hmu
  have hmax_pos : 0 < max lam mu := hlam.trans_le (le_max_left _ _)
  refine ⟨fun p hp ↦ multiplicativeQ_pos hlam hmu v hp,
    ⟨min lam mu * Real.exp (-(v ^ ((2 : ℝ) / 3))), by positivity, 2, fun p _ hp2 ↦ ?_⟩,
    ⟨max lam mu, hmax_pos, 2, fun p _ hp2 ↦ ?_⟩⟩
  · set n := p.1 + p.2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hexp_le : (v * (n : ℝ)) ^ ((2 : ℝ) / 3) ≤ v ^ ((2 : ℝ) / 3) * (n : ℝ) := by
      rw [Real.mul_rpow hv.le hn_pos.le]
      exact mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq
          (Real.rpow_one _)) (by positivity)
    have hQ_ge : (min lam mu * Real.exp (-(v ^ ((2 : ℝ) / 3)))) ^ n ≤
        multiplicativeQ lam mu v p := by
      rw [multiplicativeQ_of_two_le lam mu v hp2, mul_pow, ← Real.exp_nat_mul,
        show n = p.1 + p.2 from rfl, pow_add]
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ hmin_pos.le (min_le_left _ _) _)
          (pow_le_pow_left₀ hmin_pos.le (min_le_right _ _) _) (by positivity) (by positivity))
        (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    calc min lam mu * Real.exp (-(v ^ ((2 : ℝ) / 3)))
        = ((min lam mu * Real.exp (-(v ^ ((2 : ℝ) / 3)))) ^ n) ^ (1 / (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      _ ≤ multiplicativeQ lam mu v p ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hQ_ge (by positivity)
  · set n := p.1 + p.2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hQ_le : multiplicativeQ lam mu v p ≤ (max lam mu) ^ n := by
      rw [multiplicativeQ_of_two_le lam mu v hp2]
      have hpow : lam ^ p.1 * mu ^ p.2 ≤ (max lam mu) ^ n := by
        rw [show n = p.1 + p.2 from rfl, pow_add]
        exact mul_le_mul (pow_le_pow_left₀ hlam.le (le_max_left _ _) _)
          (pow_le_pow_left₀ hmu.le (le_max_right _ _) _) (by positivity) (by positivity)
      exact (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans hpow
    calc multiplicativeQ lam mu v p ^ (1 / (n : ℝ))
        ≤ ((max lam mu) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (multiplicativeQ_pos hlam hmu v (mem_Omega_iff.mpr (by omega))).le
            hQ_le (by positivity)
      _ = max lam mu := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hmax_pos.le,
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]

private lemma comb_fst_multiplicativeQ {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v)
    {r s : ℕ} (hrs1 : 1 ≤ r + s) :
    let L₁ := max lam (max (lam ^ 2) (lam * mu))
    (1 / L₁) * ((r + 1 : ℕ) : ℝ) / ((r + s + 1 : ℕ) : ℝ) ≤
      multiplicativeQ lam mu v (r, s) / multiplicativeQ lam mu v (r + 1, s) := by
  intro L₁
  have hden_pos : (0 : ℝ) < ((r + s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL₁_pos : 0 < L₁ := hlam.trans_le (le_max_left _ _)
  have hfrac : (1 / L₁) * ((r + 1 : ℕ) : ℝ) / ((r + s + 1 : ℕ) : ℝ) ≤ 1 / L₁ := by
    rw [mul_div_assoc]; exact mul_le_of_le_one_right (by positivity)
      ((div_le_one hden_pos).mpr (Nat.cast_le.mpr (by omega)))
  refine hfrac.trans ?_
  have hexp1 : Real.exp (-((v * (2 : ℝ)) ^ ((2 : ℝ) / 3))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rcases (by omega : r + s = 1 ∨ 2 ≤ r + s) with hsum1 | hrs2
  · rcases (by omega : (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [multiplicativeQ_one_zero,
        multiplicativeQ_of_two_le lam mu v (p := (2, 0)) (by dsimp; omega)]
      simp only [pow_zero, mul_one, add_zero, Nat.cast_ofNat]
      exact one_div_le_one_div_of_le (by positivity)
        ((mul_le_of_le_one_right (by positivity) hexp1).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    · rw [multiplicativeQ_zero_one,
        multiplicativeQ_of_two_le lam mu v (p := (1, 1)) (by dsimp; omega)]
      simp only [pow_one, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]
      exact one_div_le_one_div_of_le (by positivity)
        ((mul_le_of_le_one_right (by positivity) hexp1).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
  · rw [multiplicativeQ_of_two_le lam mu v (p := (r, s)) hrs2,
      multiplicativeQ_of_two_le lam mu v (p := (r + 1, s)) (by dsimp; omega)]
    simp only [show r + 1 + s = r + s + 1 by omega]
    have hrat : (lam ^ r * mu ^ s * Real.exp (-((v * ((r + s : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)))) /
        (lam ^ (r + 1) * mu ^ s * Real.exp (-((v * ((r + s + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)))) =
        (1 / lam) * (Real.exp (-((v * ((r + s : ℕ) : ℝ)) ^ ((2 : ℝ) / 3))) /
          Real.exp (-((v * ((r + s + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)))) := by
      rw [pow_succ lam r]; field_simp [hlam.ne', (pow_pos hlam r).ne', (pow_pos hmu s).ne']
    have hexp_inc : 1 ≤ Real.exp (-((v * ((r + s : ℕ) : ℝ)) ^ ((2 : ℝ) / 3))) /
        Real.exp (-((v * ((r + s + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3))) := by
      rw [one_le_div (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _)) hv.le) (by norm_num)
    rw [hrat]
    exact (one_div_le_one_div_of_le hlam (le_max_left _ _)).trans
      (le_mul_of_one_le_right (by positivity) hexp_inc)

/-- Boundary combinatorial lower bounds for `multiplicativeQ lam mu v`. -/
theorem hasBoundaryCombBounds_multiplicativeQ {lam mu v : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v) :
    ∃ L₁ L₂ : ℝ, HasBoundaryCombBounds (multiplicativeQ lam mu v) L₁ L₂ := by
  refine ⟨max lam (max (lam ^ 2) (lam * mu)), max mu (max (mu ^ 2) (mu * lam)),
    hasBoundaryCombBounds_def.mpr ⟨hlam.trans_le (le_max_left _ _),
      hmu.trans_le (le_max_left _ _), fun ⟨r, s⟩ hp ↦ ?_⟩⟩
  have hrs1 := mem_Omega_iff.mp hp
  refine ⟨comb_fst_multiplicativeQ hlam hmu hv hrs1, ?_⟩
  have hsw := comb_fst_multiplicativeQ hmu hlam hv (by omega : 1 ≤ s + r)
  rwa [← multiplicativeQ_swap lam mu v r s, ← multiplicativeQ_swap lam mu v r (s + 1),
    show ((s + r + 1 : ℕ) : ℝ) = ((r + s + 1 : ℕ) : ℝ) by exact_mod_cast (by omega)] at hsw

/-- Exact discrete log-concavity on every level $n \ge 2$ for `multiplicativeQ lam mu v`. -/
theorem isLogConcaveLevel_multiplicativeQ (lam mu v : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    IsLogConcaveLevel (multiplicativeQ lam mu v) n := by
  rw [isLogConcaveLevel_def]
  refine ⟨fun k r hkr hrn ↦ ?_, fun k r hkr hrn ↦ ?_⟩
  · rw [multiplicativeQ_of_two_le lam mu v (p := (r, n - r)) (by dsimp; omega),
      multiplicativeQ_of_two_le lam mu v (p := (k, n + 1 - k)) (by dsimp; omega),
      multiplicativeQ_of_two_le lam mu v (p := (r, n + 1 - r)) (by dsimp; omega),
      multiplicativeQ_of_two_le lam mu v (p := (k, n - k)) (by dsimp; omega)]
    simp only [show r + (n - r) = n by omega, show k + (n + 1 - k) = n + 1 by omega,
      show r + (n + 1 - r) = n + 1 by omega, show k + (n - k) = n by omega]
    have hpow : mu ^ (n - r) * mu ^ (n + 1 - k) = mu ^ (n + 1 - r) * mu ^ (n - k) := by
      rw [← pow_add, ← pow_add, show (n - r) + (n + 1 - k) = (n + 1 - r) + (n - k) by omega]
    exact le_of_eq (by
      calc _ = lam ^ r * lam ^ k * (mu ^ (n - r) * mu ^ (n + 1 - k)) *
            Real.exp (-((v * (n : ℝ)) ^ ((2 : ℝ) / 3))) *
            Real.exp (-((v * ((n + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3))) := by ring
        _ = _ := by rw [hpow]; ring)
  · rw [multiplicativeQ_of_two_le lam mu v (p := (r + 1, n - r)) (by dsimp; omega),
      multiplicativeQ_of_two_le lam mu v (p := (k, n - k)) (by dsimp; omega),
      multiplicativeQ_of_two_le lam mu v (p := (r, n - r)) (by dsimp; omega),
      multiplicativeQ_of_two_le lam mu v (p := (k + 1, n - k)) (by dsimp; omega)]
    simp only [show r + 1 + (n - r) = n + 1 by omega, show k + (n - k) = n by omega,
      show r + (n - r) = n by omega, show k + 1 + (n - k) = n + 1 by omega]
    have hpow : lam ^ (r + 1) * lam ^ k = lam ^ r * lam ^ (k + 1) := by
      rw [← pow_add, ← pow_add, show (r + 1) + k = r + (k + 1) by omega]
    exact le_of_eq (by
      calc _ = (lam ^ (r + 1) * lam ^ k) * mu ^ (n - r) * mu ^ (n - k) *
            Real.exp (-((v * (n : ℝ)) ^ ((2 : ℝ) / 3))) *
            Real.exp (-((v * ((n + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3))) := by ring
        _ = _ := by rw [hpow]; ring)

/-! ### Level-Maximum and Level-Sum Ratio Limits -/

private lemma exp_surface_ratio_bounds {v : ℝ} (hv : 0 < v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 3 ≤ M ∧ ∀ n ≥ M,
      let ratio := Real.exp (-((v * (n : ℝ)) ^ ((2 : ℝ) / 3))) /
        Real.exp (-((v * ((n - 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)))
      1 - δ ≤ ratio ∧ ratio ≤ 1 := by
  set d := min (1 / 2) δ
  have hd_pos : 0 < d := lt_min (by norm_num) hδ
  have h1d_pos : 0 < 1 - d := by linarith [min_le_left (1 / 2 : ℝ) δ]
  set η := -Real.log (1 - d)
  have hη_pos : 0 < η := neg_pos.mpr (Real.log_neg h1d_pos (by linarith))
  set C := ((2 : ℝ) / 3) * v ^ ((2 : ℝ) / 3)
  have hC_pos : 0 < C := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C / η) ^ 3)
  refine ⟨max 3 (N₀ + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  intro ratio
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hm_ge : N₀ ≤ n - 1 := by have := (le_max_right 3 (N₀ + 1)).trans hn; omega
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, by
    dsimp [ratio]; rw [div_le_one (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n 1)) hv.le) (by norm_num)⟩
  set a := v * ((n - 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := mul_pos hv hm_pos
  have hab : a < v * (n : ℝ) := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega)) hv
  have hderiv : ∀ x : ℝ, a ≤ x → HasDerivAt (fun t : ℝ ↦ t ^ ((2 : ℝ) / 3))
      (((2 : ℝ) / 3) * x ^ (-(1 : ℝ) / 3)) x := fun x hx ↦ by
    simpa [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num] using
      Real.hasDerivAt_rpow_const (x := x) (p := (2 : ℝ) / 3) (Or.inl (ha_pos.trans_le hx).ne')
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ ((2 : ℝ) / 3))
    (fun x ↦ ((2 : ℝ) / 3) * x ^ (-(1 : ℝ) / 3)) hab
    (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt) (fun x hx ↦ hderiv x hx.1.le)
  have hsl : (v * (n : ℝ)) ^ ((2 : ℝ) / 3) - a ^ ((2 : ℝ) / 3) =
      (((2 : ℝ) / 3) * c ^ (-(1 : ℝ) / 3)) * v := by
    have hv_step : v * (n : ℝ) - a = v := by
      dsimp [a]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    simpa [hv_step] using (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hc_eq.symm
  have hdiff : (v * (n : ℝ)) ^ ((2 : ℝ) / 3) - a ^ ((2 : ℝ) / 3) ≤
      C * ((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hc_le := Real.rpow_le_rpow_of_nonpos ha_pos hc.1.le (by norm_num : -(1 : ℝ) / 3 ≤ 0)
    have ha_pow : ((2 : ℝ) / 3) * a ^ (-(1 : ℝ) / 3) * v =
        C * ((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) := by
      dsimp [a, C]
      rw [Real.mul_rpow hv.le hm_pos.le,
        show (2 : ℝ) / 3 * (v ^ (-(1 : ℝ) / 3) * ((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) * v =
          (2 : ℝ) / 3 * (v ^ (-(1 : ℝ) / 3) * v ^ (1 : ℝ)) *
            ((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hv, show -(1 : ℝ) / 3 + 1 = 2 / 3 by norm_num]
    rw [hsl, ← ha_pow]; nlinarith
  have hm_pow : ((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) ≤ η / C := by
    have h1 : C / η ≤ ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
      calc C / η = (((C / η) ^ (3 : ℝ))) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num,
              Real.rpow_one]
        _ ≤ ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [Real.rpow_ofNat]
            exact Real.rpow_le_rpow (by positivity) (hN₀.le.trans (Nat.cast_le.mpr hm_ge))
              (by norm_num)
    have h2 := (inv_le_inv₀ (Real.rpow_pos_of_pos hm_pos _) (by positivity)).mpr h1
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hm_pos.le]
    simpa [inv_div] using h2
  have hdiff_η := hdiff.trans ((mul_le_mul_of_nonneg_left hm_pow hC_pos.le).trans_eq
    (mul_div_cancel₀ η hC_pos.ne'))
  calc 1 - δ ≤ 1 - d := by linarith [min_le_right (1 / 2 : ℝ) δ]
    _ = Real.exp (-η) := by dsimp [η]; rw [neg_neg, Real.exp_log h1d_pos]
    _ ≤ ratio := by
        dsimp [ratio]; rw [← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by dsimp [a] at hdiff_η; linarith)

private lemma max_mul_pos {lam mu z w : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz : 0 ≤ z) (hzw : 0 < max z w) : 0 < max (lam * z) (mu * w) := by
  rcases eq_or_lt_of_le hz with rfl | hzp
  · exact lt_max_of_lt_right (mul_pos hmu (by simpa using hzw))
  · exact lt_max_of_lt_left (mul_pos hlam hzp)

private lemma levelMax_multiplicativeQ {lam mu v z w : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz : 0 ≤ z) (hw : 0 ≤ w) {n : ℕ} (hn : 2 ≤ n) :
    levelMax (multiplicativeQ lam mu v) z w n =
      (max (lam * z) (mu * w)) ^ n * Real.exp (-((v * (n : ℝ)) ^ ((2 : ℝ) / 3))) := by
  rw [levelMax_def]
  set M := max (lam * z) (mu * w)
  set E := Real.exp (-((v * (n : ℝ)) ^ ((2 : ℝ) / 3)))
  have hM_nn : 0 ≤ M := le_max_of_le_left (mul_nonneg hlam.le hz)
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun p hp ↦ ?_) ?_
  · have hp_sum := mem_omegaEq_iff.mp hp
    rw [equil_apply, multiplicativeQ_of_two_le lam mu v (by omega), hp_sum,
      show z ^ p.1 * w ^ p.2 * (lam ^ p.1 * mu ^ p.2 * E) =
        (lam * z) ^ p.1 * (mu * w) ^ p.2 * E by rw [mul_pow, mul_pow]; ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← hp_sum, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg hlam.le hz) (le_max_left _ _) _)
      (pow_le_pow_left₀ (mul_nonneg hmu.le hw) (le_max_right _ _) _)
      (by positivity) (pow_nonneg hM_nn _)
  · rcases le_total (mu * w) (lam * z) with hle | hle
    · have hm : (n, 0) ∈ omegaEq n := mem_omegaEq_iff.mpr rfl
      refine le_trans ?_ (Finset.le_sup' (f := equil (multiplicativeQ lam mu v) z w) hm)
      rw [equil_apply, multiplicativeQ_of_two_le lam mu v (p := (n, 0)) (by dsimp; omega)]
      simp only [pow_zero, mul_one, add_zero]
      dsimp [M, E]; rw [max_eq_left hle, mul_pow]; exact le_of_eq (by ring)
    · have hm : (0, n) ∈ omegaEq n := mem_omegaEq_iff.mpr (by dsimp; omega)
      refine le_trans ?_ (Finset.le_sup' (f := equil (multiplicativeQ lam mu v) z w) hm)
      rw [equil_apply, multiplicativeQ_of_two_le lam mu v (p := (0, n)) (by dsimp; omega)]
      simp only [pow_zero, one_mul, zero_add]
      dsimp [M, E]; rw [max_eq_right hle, mul_pow]; exact le_of_eq (by ring)

/-- Level-maximum ratio limit $q_\infty(z, w) = \max(\lambda z, \mu w)$ for `multiplicativeQ`. -/
theorem hasLevelMaxRatioLimit_multiplicativeQ {lam mu v : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v) :
    HasLevelMaxRatioLimit (multiplicativeQ lam mu v) (fun z w ↦ max (lam * z) (mu * w)) := by
  rw [hasLevelMaxRatioLimit_def]
  refine ⟨fun _ _ hz _ hzw ↦ max_mul_pos hlam hmu hz hzw, fun η _ ε hη _ hε ↦ ?_⟩
  obtain ⟨M₀, hM₀_3, hM₀⟩ := exp_surface_ratio_bounds hv hε
  refine ⟨M₀, fun n hn z w hz hw hzw_lo _ ↦ ?_⟩
  have hn3 : 3 ≤ n := hM₀_3.trans hn
  set M := max (lam * z) (mu * w)
  have hM_pos : 0 < M := max_mul_pos hlam hmu hz (lt_of_lt_of_le hη hzw_lo)
  obtain ⟨hlo, hhi⟩ := hM₀ n hn
  rw [levelMaxRatio_def, levelMax_multiplicativeQ hlam hmu hz hw (by omega),
    levelMax_multiplicativeQ hlam hmu hz hw (by omega : 2 ≤ n - 1)]
  have hpow : M ^ n = M ^ (n - 1) * M := by rw [← pow_succ, show n - 1 + 1 = n by omega]
  have hrat : (M ^ n * Real.exp (-((v * (n : ℝ)) ^ ((2 : ℝ) / 3)))) /
      (M ^ (n - 1) * Real.exp (-((v * ((n - 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)))) =
      M * (Real.exp (-((v * (n : ℝ)) ^ ((2 : ℝ) / 3))) /
        Real.exp (-((v * ((n - 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)))) := by
    rw [hpow]; field_simp [(pow_pos hM_pos (n - 1)).ne']
  rw [hrat, abs_le]; exact ⟨by nlinarith, by nlinarith⟩

private lemma homogeneous_pow_sum_eq {x y : ℝ} (hpos : 0 < max x y) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), x ^ r * y ^ (n - r) =
      (max x y) ^ n * ∑ j ∈ Finset.range (n + 1), (min x y / max x y) ^ j := by
  rcases le_total y x with hle | hle
  · have hx_pos : 0 < x := by rwa [max_eq_left hle] at hpos
    rw [max_eq_left hle, min_eq_right hle, Finset.mul_sum,
      ← Finset.sum_range_reflect (fun j ↦ x ^ n * (y / x) ^ j) (n + 1)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ n := by have := Finset.mem_range.mp hr; omega
    have hxn : x ^ n = x ^ r * x ^ (n - r) := by rw [← pow_add, show r + (n - r) = n by omega]
    rw [show n + 1 - 1 - r = n - r by omega, div_pow,
      show x ^ n * (y ^ (n - r) / x ^ (n - r)) = (x ^ n / x ^ (n - r)) * y ^ (n - r) by ring,
      hxn, mul_div_cancel_right₀ _ (pow_pos hx_pos _).ne']
  · have hy_pos : 0 < y := by rwa [max_eq_right hle] at hpos
    rw [max_eq_right hle, min_eq_left hle, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ n := by have := Finset.mem_range.mp hr; omega
    have hyn : y ^ n = y ^ (n - r) * y ^ r := by rw [← pow_add, show n - r + r = n by omega]
    rw [div_pow, show y ^ n * (x ^ r / y ^ r) = x ^ r * (y ^ n / y ^ r) by ring,
      hyn, mul_div_cancel_right₀ _ (pow_pos hy_pos _).ne']

private lemma geom_partial_ratio_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    let G := fun k : ℕ ↦ ∑ j ∈ Finset.range k, t ^ j
    0 < G n ∧ 1 ≤ G (n + 1) / G n ∧ G (n + 1) / G n ≤ 1 + 1 / (n : ℝ) := by
  intro G
  have hGn_pos : 0 < G n := zero_lt_one.trans_le <| by
    simpa [G] using Finset.single_le_sum (fun j _ ↦ pow_nonneg ht0 j)
      (Finset.mem_range.mpr (by omega : 0 < n))
  have hrec : G (n + 1) = G n + t ^ n := Finset.sum_range_succ (fun j ↦ t ^ j) n
  have hnt_le : (n : ℝ) * t ^ n ≤ G n := by
    calc (n : ℝ) * t ^ n = ∑ _j ∈ Finset.range n, t ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range n, t ^ j := Finset.sum_le_sum fun j hj ↦
          pow_le_pow_of_le_one ht0 ht1 (Nat.le_of_lt (Finset.mem_range.mp hj))
  refine ⟨hGn_pos, ?_, ?_⟩
  · rw [hrec, add_div, div_self hGn_pos.ne']
    exact le_add_of_nonneg_right (div_nonneg (pow_nonneg ht0 n) hGn_pos.le)
  · rw [hrec, add_div, div_self hGn_pos.ne', add_le_add_iff_left,
      div_le_div_iff₀ hGn_pos (Nat.cast_pos.mpr hn), one_mul]
    linarith

/-- Level-sum ratio limit $m_\infty(z, w) = \max(\lambda z, \mu w)$ for `multiplicativeQ`. -/
theorem hasLevelSumRatioLimit_multiplicativeQ {lam mu v : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v) :
    HasLevelSumRatioLimit (multiplicativeQ lam mu v) (fun z w ↦ max (lam * z) (mu * w)) := by
  rw [hasLevelSumRatioLimit_def]
  refine ⟨fun _ _ hz _ hzw ↦ max_mul_pos hlam hmu hz hzw, fun η _ ε hη _ hε ↦ ?_⟩
  obtain ⟨M₁, hM₁_3, hM₁⟩ := exp_surface_ratio_bounds hv hε
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (1 / ε)
  refine ⟨max M₁ (M₂ + 1), fun n hn z w hz hw hzw_lo _ ↦ ?_⟩
  have hn3 : 3 ≤ n := hM₁_3.trans ((le_max_left _ _).trans hn)
  have hnM₂ : M₂ + 1 ≤ n := (le_max_right _ _).trans hn
  set M := max (lam * z) (mu * w)
  have hM_pos : 0 < M := max_mul_pos hlam hmu hz (lt_of_lt_of_le hη hzw_lo)
  set t := min (lam * z) (mu * w) / M
  have ht0 : 0 ≤ t := div_nonneg (le_min (mul_nonneg hlam.le hz) (mul_nonneg hmu.le hw)) hM_pos.le
  have ht1 : t ≤ 1 := (div_le_one hM_pos).mpr min_le_max
  have hS_eq : ∀ k ≥ 2, ∑ p ∈ omegaEq k, equil (multiplicativeQ lam mu v) z w p =
      M ^ k * Real.exp (-((v * (k : ℝ)) ^ ((2 : ℝ) / 3))) *
        ∑ j ∈ Finset.range (k + 1), t ^ j := fun k hk ↦ by
    rw [sum_omegaEq]
    have hterm : ∑ r ∈ Finset.range (k + 1), equil (multiplicativeQ lam mu v) z w (r, k - r) =
        Real.exp (-((v * (k : ℝ)) ^ ((2 : ℝ) / 3))) *
          ∑ r ∈ Finset.range (k + 1), (lam * z) ^ r * (mu * w) ^ (k - r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ k := by have := Finset.mem_range.mp hr; omega
      rw [equil_apply, multiplicativeQ_of_two_le lam mu v (p := (r, k - r)) (by dsimp; omega)]
      simp only [show r + (k - r) = k by omega]; rw [mul_pow, mul_pow]; ring
    rw [hterm, homogeneous_pow_sum_eq hM_pos k]; dsimp [M, t]; ring
  rw [levelSumRatio_def, hS_eq n (by omega), hS_eq (n - 1) (by omega),
    show n - 1 + 1 = n by omega]
  obtain ⟨hGn_pos, hG_lo, hG_hi⟩ := geom_partial_ratio_bounds ht0 ht1 (by omega : 1 ≤ n)
  obtain ⟨hE_lo, hE_hi⟩ := hM₁ n ((le_max_left _ _).trans hn)
  set G_rat := (∑ j ∈ Finset.range (n + 1), t ^ j) / (∑ j ∈ Finset.range n, t ^ j)
  set E_rat := Real.exp (-((v * (n : ℝ)) ^ ((2 : ℝ) / 3))) /
    Real.exp (-((v * ((n - 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)))
  have hpow : M ^ n = M ^ (n - 1) * M := by rw [← pow_succ, show n - 1 + 1 = n by omega]
  have hrat : (M ^ n * Real.exp (-((v * (n : ℝ)) ^ ((2 : ℝ) / 3))) *
        ∑ j ∈ Finset.range (n + 1), t ^ j) /
      (M ^ (n - 1) * Real.exp (-((v * ((n - 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3))) *
        ∑ j ∈ Finset.range n, t ^ j) = M * (G_rat * E_rat) := by
    dsimp [G_rat, E_rat]; rw [hpow]; field_simp [(pow_pos hM_pos (n - 1)).ne', hGn_pos.ne']
  have hinv_le : 1 / (n : ℝ) ≤ ε := (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n))).mpr
    (by linarith [(div_lt_iff₀ hε).mp (hM₂.trans_le (Nat.cast_le.mpr (by omega : M₂ ≤ n)))])
  have hGE_lo : 1 - ε ≤ G_rat * E_rat := by
    by_cases h1 : 0 ≤ 1 - ε
    · exact (le_mul_of_one_le_left h1 hG_lo).trans (mul_le_mul_of_nonneg_left hE_lo (by linarith))
    · exact (by linarith : 1 - ε ≤ 0).trans (mul_nonneg (by linarith) (by positivity))
  have hGE_hi : G_rat * E_rat ≤ 1 + ε :=
    (mul_le_of_le_one_right (by linarith) hE_hi).trans (by linarith)
  rw [hrat, abs_le]; exact ⟨by nlinarith, by nlinarith⟩

/-! ### Exact Rectangular Region of Existence and Boundary Mass-Loss Pinning -/

/-- Exact rectangular region of existence $\mathcal{E} = [0, 1/\lambda] \times [0, 1/\mu]$ for
`multiplicativeQ lam mu v` when $\lambda, \mu, v > 0$. -/
theorem regionOfExistence_multiplicativeQ {lam mu v : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v) :
    regionOfExistence (multiplicativeQ lam mu v) = Set.Icc 0 (1 / lam) ×ˢ Set.Icc 0 (1 / mu) := by
  set Q := multiplicativeQ lam mu v
  have hcorner : (1 / lam, 1 / mu) ∈ regionOfExistence Q := by
    rw [mem_regionOfExistence_iff]
    have hnn : ∀ p ∈ Omega, 0 ≤ equil Q (1 / lam) (1 / mu) p := fun p hp ↦ by
      rw [equil_apply]; positivity [multiplicativeQ_pos hlam hmu v hp]
    refine ⟨by positivity, by positivity, inXPlus_of_summable_weighted hnn ?_⟩
    let g_rad : ℕ → ℝ := fun n ↦ if n ≤ 1 then max (1 / lam) (1 / mu)
      else (n : ℝ) * Real.exp (-((v * (n : ℝ)) ^ ((2 : ℝ) / 3)))
    have hg_sum : Summable (fun p : Omega ↦ g_rad (p.1.1 + p.1.2)) := by
      refine summable_omega_of_radial (fun n _ ↦ by dsimp [g_rad]; split_ifs <;> positivity) ?_
      set C := (1440 : ℝ) / v ^ 4
      refine (summable_nat_add_iff 2).mp <| Summable.of_nonneg_of_le
        (fun n ↦ by dsimp [g_rad]; positivity) (fun n ↦ ?_) ((summable_nat_add_iff 2).mpr
          ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C))
      set m := n + 2
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [g_rad]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ m ≤ 1)]
      set u := (v * (m : ℝ)) ^ ((2 : ℝ) / 3)
      have hexp_ge : u ^ 6 / 720 ≤ Real.exp u := by
        have hsingle := Finset.single_le_sum (f := fun i ↦ u ^ i / (Nat.factorial i : ℝ))
          (fun i _ ↦ by positivity) (by simp : 6 ∈ Finset.range 7)
        norm_num [Nat.factorial] at hsingle
        exact hsingle.trans (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u) 7)
      have hu6 : u ^ 6 = v ^ 4 * (m : ℝ) ^ 4 := by
        dsimp [u]; rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity),
          show ((2 : ℝ) / 3) * (6 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]
      have hexp_le : Real.exp (-u) ≤ 720 / (v ^ 4 * (m : ℝ) ^ 4) := by
        rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_eq_div,
          div_le_iff₀' (Real.exp_pos u)]
        linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 720)).mp hexp_ge, hu6]
      have hm_le : ((m + 1 : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        push_cast; nlinarith
      calc ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * Real.exp (-u))
          ≤ (2 * (m : ℝ) ^ 2) * (720 / (v ^ 4 * (m : ℝ) ^ 4)) := by
            rw [← mul_assoc]; exact mul_le_mul hm_le hexp_le (by positivity) (by positivity)
        _ = C * ((m : ℝ) ^ 2)⁻¹ := by dsimp [C]; field_simp [hv.ne', hm_pos.ne']; ring
    refine Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hnn p.1 p.2)) (fun ⟨⟨r, s⟩, hp⟩ ↦ ?_) hg_sum
    have hrs1 := mem_Omega_iff.mp hp
    by_cases hle1 : r + s ≤ 1
    · rw [show g_rad (r + s) = max (1 / lam) (1 / mu) by simp [g_rad, hle1]]
      rcases (by omega : (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Q, equil_apply]
    · rw [show g_rad (r + s) = ((r + s : ℕ) : ℝ) *
          Real.exp (-((v * ((r + s : ℕ) : ℝ)) ^ ((2 : ℝ) / 3))) by simp [g_rad, hle1],
        equil_apply]
      dsimp [Q]; rw [multiplicativeQ_of_two_le lam mu v (p := (r, s)) (by dsimp; omega)]
      simp only [one_div, inv_pow]
      exact le_of_eq (by field_simp [(pow_pos hlam r).ne', (pow_pos hmu s).ne'])
  ext ⟨z, w⟩
  simp only [Set.mem_prod, Set.mem_Icc]
  constructor
  · intro hmem
    obtain ⟨hz, hw, _⟩ := mem_regionOfExistence_iff.mp hmem
    rcases eq_or_lt_of_le (le_max_of_le_left hz) with h0 | hpos
    · exact ⟨⟨hz, (le_antisymm ((le_max_left z w).trans h0.symm.le) hz) ▸ by positivity⟩,
        ⟨hw, (le_antisymm ((le_max_right z w).trans h0.symm.le) hw) ▸ by positivity⟩⟩
    · have hle := levelSumRatioLimit_le_one_of_mem_regionOfExistence
        (fun p hp ↦ multiplicativeQ_pos hlam hmu v hp)
        (hasLevelSumRatioLimit_multiplicativeQ hlam hmu hv) hmem hpos
      exact ⟨⟨hz, (le_div_iff₀' hlam).mpr ((le_max_left _ _).trans hle)⟩,
        ⟨hw, (le_div_iff₀' hmu).mpr ((le_max_right _ _).trans hle)⟩⟩
  · rintro ⟨⟨hz, hz_hi⟩, ⟨hw, hw_hi⟩⟩
    exact regionOfExistence_mono hz hw hz_hi hw_hi hcorner

/-- Boundary pinning of $(z, w)$ under mass loss for `multiplicativeQ`: Type I mass loss implies
$z = 1/\lambda$, and Type II mass loss implies $w = 1/\mu$. -/
theorem steadyStateLimit_multiplicativeQ {lam mu v ρ σ z w : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v) (_hρ : 0 < ρ) (_hσ : 0 < σ)
    (hLim : IsSteadyStateLimit (multiplicativeQ lam mu v) ρ σ z w) :
    (typeIMass (equil (multiplicativeQ lam mu v) z w) < ρ → z = 1 / lam) ∧
      (typeIIMass (equil (multiplicativeQ lam mu v) z w) < σ → w = 1 / mu) := by
  obtain ⟨hz, hw, hzw, hvar⟩ := isSteadyStateLimit_def.mp hLim
  have hmem := regionOfExistence_multiplicativeQ hlam hmu hv ▸ hzw
  refine ⟨fun hlt1 ↦ eq_of_le_of_not_lt hmem.1.2 fun h_lt ↦ ?_,
    fun hlt2 ↦ eq_of_le_of_not_lt hmem.2.2 fun h_lt ↦ ?_⟩
  · have hv1 := hvar (1 / lam) w (by positivity) hw
      (regionOfExistence_multiplicativeQ hlam hmu hv ▸ ⟨⟨by positivity, le_rfl⟩, hmem.2⟩)
    rw [div_self hw.ne', Real.log_one, zero_mul, add_zero] at hv1
    nlinarith [Real.log_neg (by positivity : 0 < z / (1 / lam))
      ((div_lt_one (by positivity)).mpr h_lt)]
  · have hv2 := hvar z (1 / mu) hz (by positivity)
      (regionOfExistence_multiplicativeQ hlam hmu hv ▸ ⟨hmem.1, ⟨by positivity, le_rfl⟩⟩)
    rw [div_self hz.ne', Real.log_one, zero_mul, zero_add] at hv2
    nlinarith [Real.log_neg (by positivity : 0 < w / (1 / mu))
      ((div_lt_one (by positivity)).mpr h_lt)]

/-- Combined summary of structural assumptions, rectangular region of existence, and boundary
mass-loss pinning for the equal-volume multiplicative partition coefficients ($\beta = 0$). -/
theorem multiplicativeCoeff {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v) :
    (multiplicativeQ lam mu v (1, 0) = 1 ∧ multiplicativeQ lam mu v (0, 1) = 1) ∧
      HasRootBounds (multiplicativeQ lam mu v) ∧
      (∃ L₁ L₂, HasBoundaryCombBounds (multiplicativeQ lam mu v) L₁ L₂) ∧
      (∀ n ≥ 2, IsLogConcaveLevel (multiplicativeQ lam mu v) n) ∧
      HasLevelSumRatioLimit (multiplicativeQ lam mu v) (fun z w ↦ max (lam * z) (mu * w)) ∧
      HasLevelMaxRatioLimit (multiplicativeQ lam mu v) (fun z w ↦ max (lam * z) (mu * w)) ∧
      regionOfExistence (multiplicativeQ lam mu v) = Set.Icc 0 (1 / lam) ×ˢ Set.Icc 0 (1 / mu) ∧
      ∀ ρ σ z w : ℝ, 0 < ρ → 0 < σ → IsSteadyStateLimit (multiplicativeQ lam mu v) ρ σ z w →
        (typeIMass (equil (multiplicativeQ lam mu v) z w) < ρ → z = 1 / lam) ∧
          (typeIIMass (equil (multiplicativeQ lam mu v) z w) < σ → w = 1 / mu) :=
  ⟨⟨multiplicativeQ_one_zero .., multiplicativeQ_zero_one ..⟩,
    hasRootBounds_multiplicativeQ hlam hmu hv, hasBoundaryCombBounds_multiplicativeQ hlam hmu hv,
    fun _ hn ↦ isLogConcaveLevel_multiplicativeQ lam mu v hn,
    hasLevelSumRatioLimit_multiplicativeQ hlam hmu hv,
    hasLevelMaxRatioLimit_multiplicativeQ hlam hmu hv,
    regionOfExistence_multiplicativeQ hlam hmu hv,
    fun _ _ _ _ hρ hσ hLim ↦ steadyStateLimit_multiplicativeQ hlam hmu hv hρ hσ hLim⟩

/-! ### General Two-Volume Multiplicative Coefficients ($v_1 \neq v_2$) -/

/-- General two-volume multiplicative partition coefficients $Q_{r,s}$: normalized to $1$ on
$(1, 0)$ and $(0, 1)$, and $\lambda^r \mu^s e^{-(v_1 r + v_2 s)^{2/3}}$ for $r + s \ge 2$. -/
@[expose]
noncomputable def multiplicativeQGeneral (lam mu v₁ v₂ : ℝ) (p : ℕ × ℕ) : ℝ :=
  if p = (1, 0) ∨ p = (0, 1) then 1
  else lam ^ p.1 * mu ^ p.2 * Real.exp (-((v₁ * (p.1 : ℝ) + v₂ * (p.2 : ℝ)) ^ ((2 : ℝ) / 3)))

lemma multiplicativeQGeneral_def (lam mu v₁ v₂ : ℝ) (p : ℕ × ℕ) :
    multiplicativeQGeneral lam mu v₁ v₂ p =
      if p = (1, 0) ∨ p = (0, 1) then 1
      else
        lam ^ p.1 * mu ^ p.2 *
          Real.exp (-((v₁ * (p.1 : ℝ) + v₂ * (p.2 : ℝ)) ^ ((2 : ℝ) / 3))) := rfl

@[simp] lemma multiplicativeQGeneral_one_zero (lam mu v₁ v₂ : ℝ) :
    multiplicativeQGeneral lam mu v₁ v₂ (1, 0) = 1 := by
  simp [multiplicativeQGeneral_def]

@[simp] lemma multiplicativeQGeneral_zero_one (lam mu v₁ v₂ : ℝ) :
    multiplicativeQGeneral lam mu v₁ v₂ (0, 1) = 1 := by
  simp [multiplicativeQGeneral_def]

/-- Formula for `multiplicativeQGeneral` on all clusters of total size $r + s \ge 2$. -/
lemma multiplicativeQGeneral_of_two_le (lam mu v₁ v₂ : ℝ) {p : ℕ × ℕ} (hp : 2 ≤ p.1 + p.2) :
    multiplicativeQGeneral lam mu v₁ v₂ p =
      lam ^ p.1 * mu ^ p.2 *
        Real.exp (-((v₁ * (p.1 : ℝ) + v₂ * (p.2 : ℝ)) ^ ((2 : ℝ) / 3))) := by
  have hne : ¬ (p = (1, 0) ∨ p = (0, 1)) := by rintro (rfl | rfl) <;> omega
  simp [multiplicativeQGeneral_def, hne]

/-- Specialization of `multiplicativeQGeneral` to equal volumes $v_1 = v_2 = v$. -/
lemma multiplicativeQGeneral_diag (lam mu v : ℝ) :
    multiplicativeQGeneral lam mu v v = multiplicativeQ lam mu v := by
  ext p
  rw [multiplicativeQGeneral_def, multiplicativeQ_def]
  split_ifs
  · rfl
  · rw [Nat.cast_add, mul_add]

private lemma multiplicativeQGeneral_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (v₁ v₂ : ℝ) (p : ℕ × ℕ) : 0 < multiplicativeQGeneral lam mu v₁ v₂ p := by
  rw [multiplicativeQGeneral_def]; split_ifs
  · exact zero_lt_one
  · exact mul_pos (mul_pos (pow_pos hlam _) (pow_pos hmu _)) (Real.exp_pos _)

private lemma rpow_two_thirds_add_lt_of_add_eq_of_mul_lt
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hsum : a₁ + b₁ = a₂ + b₂) (hmul : a₁ * b₁ < a₂ * b₂) :
    a₁ ^ ((2 : ℝ) / 3) + b₁ ^ ((2 : ℝ) / 3) < a₂ ^ ((2 : ℝ) / 3) + b₂ ^ ((2 : ℝ) / 3) := by
  set u₁ : ℝ := a₁ ^ ((1 : ℝ) / 3)
  set w₁ : ℝ := b₁ ^ ((1 : ℝ) / 3)
  set u₂ : ℝ := a₂ ^ ((1 : ℝ) / 3)
  set w₂ : ℝ := b₂ ^ ((1 : ℝ) / 3)
  have hu₁ : 0 < u₁ := Real.rpow_pos_of_pos ha₁ _
  have hw₁ : 0 < w₁ := Real.rpow_pos_of_pos hb₁ _
  have hu₂ : 0 < u₂ := Real.rpow_pos_of_pos ha₂ _
  have hw₂ : 0 < w₂ := Real.rpow_pos_of_pos hb₂ _
  have hcub : ∀ {x : ℝ}, 0 < x → (x ^ ((1 : ℝ) / 3)) ^ 3 = x := fun {x} hx ↦ by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx.le,
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hsq : ∀ {x : ℝ}, 0 < x → (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := fun {x} hx ↦ by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le,
      show ((1 : ℝ) / 3) * ((2 : ℕ) : ℝ) = (2 : ℝ) / 3 by norm_num]
  have hsum_u : u₁ ^ 3 + w₁ ^ 3 = u₂ ^ 3 + w₂ ^ 3 := by
    dsimp [u₁, w₁, u₂, w₂]
    rw [hcub ha₁, hcub hb₁, hcub ha₂, hcub hb₂, hsum]
  have hmul_u : u₁ ^ 3 * w₁ ^ 3 < u₂ ^ 3 * w₂ ^ 3 := by
    dsimp [u₁, w₁, u₂, w₂]
    rw [hcub ha₁, hcub hb₁, hcub ha₂, hcub hb₂]
    exact hmul
  rw [← hsq ha₁, ← hsq hb₁, ← hsq ha₂, ← hsq hb₂]
  change u₁ ^ 2 + w₁ ^ 2 < u₂ ^ 2 + w₂ ^ 2
  set q₁ : ℝ := u₁ * w₁
  set q₂ : ℝ := u₂ * w₂
  set X₁ : ℝ := u₁ ^ 2 + w₁ ^ 2
  set X₂ : ℝ := u₂ ^ 2 + w₂ ^ 2
  have hq₁ : 0 < q₁ := mul_pos hu₁ hw₁
  have hq₂ : 0 < q₂ := mul_pos hu₂ hw₂
  have hq_cub : q₁ ^ 3 < q₂ ^ 3 := by
    dsimp [q₁, q₂]
    linarith [show (u₁ * w₁) ^ 3 = u₁ ^ 3 * w₁ ^ 3 by ring,
      show (u₂ * w₂) ^ 3 = u₂ ^ 3 * w₂ ^ 3 by ring]
  have hq_lt : q₁ < q₂ := by
    by_contra hle
    push Not at hle
    have hfac : q₁ ^ 3 - q₂ ^ 3 = (q₁ - q₂) * (q₁ ^ 2 + q₁ * q₂ + q₂ ^ 2) := by ring
    have hpos : 0 < q₁ ^ 2 + q₁ * q₂ + q₂ ^ 2 := by positivity
    have hnn : 0 ≤ q₁ ^ 3 - q₂ ^ 3 := hfac ▸ mul_nonneg (sub_nonneg.mpr hle) hpos.le
    linarith
  by_contra hle
  push Not at hle
  have hX₂_ge : 2 * q₂ ≤ X₂ := by
    dsimp [X₂, q₂]
    linarith [sq_nonneg (u₂ - w₂)]
  have hX₁_ge : 2 * q₂ ≤ X₁ := hX₂_ge.trans hle
  have hid₁ : X₁ ^ 3 - 3 * q₁ ^ 2 * X₁ = (u₁ ^ 3 + w₁ ^ 3) ^ 2 - 2 * q₁ ^ 3 := by
    dsimp [X₁, q₁]; ring
  have hid₂ : X₂ ^ 3 - 3 * q₂ ^ 2 * X₂ = (u₂ ^ 3 + w₂ ^ 3) ^ 2 - 2 * q₂ ^ 3 := by
    dsimp [X₂, q₂]; ring
  have hdiff_nonneg : 0 ≤ (X₁ ^ 3 - 3 * q₂ ^ 2 * X₁) - (X₂ ^ 3 - 3 * q₂ ^ 2 * X₂) := by
    have hfac : (X₁ ^ 3 - 3 * q₂ ^ 2 * X₁) - (X₂ ^ 3 - 3 * q₂ ^ 2 * X₂) =
        (X₁ - X₂) * (X₁ ^ 2 + X₁ * X₂ + X₂ ^ 2 - 3 * q₂ ^ 2) := by ring
    have h1 : 4 * q₂ ^ 2 ≤ X₁ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hX₁_ge) (by linarith : 0 ≤ X₁ + 2 * q₂)]
    have h2 : 4 * q₂ ^ 2 ≤ X₂ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hX₂_ge) (by linarith : 0 ≤ X₂ + 2 * q₂)]
    have h3 : 4 * q₂ ^ 2 ≤ X₁ * X₂ := calc
      4 * q₂ ^ 2 = (2 * q₂) * (2 * q₂) := by ring
      _ ≤ X₁ * X₂ := mul_le_mul hX₁_ge hX₂_ge (by positivity) (by positivity)
    have hpos : 0 ≤ X₁ ^ 2 + X₁ * X₂ + X₂ ^ 2 - 3 * q₂ ^ 2 := by linarith [sq_nonneg q₂]
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hle) hpos
  have hdiff_neg : (X₁ ^ 3 - 3 * q₂ ^ 2 * X₁) - (X₂ ^ 3 - 3 * q₂ ^ 2 * X₂) < 0 := by
    have halg : (X₁ ^ 3 - 3 * q₂ ^ 2 * X₁) - (X₂ ^ 3 - 3 * q₂ ^ 2 * X₂) =
        (q₂ - q₁) * (2 * (q₂ ^ 2 + q₂ * q₁ + q₁ ^ 2) - 3 * (q₂ + q₁) * X₁) := by
      calc (X₁ ^ 3 - 3 * q₂ ^ 2 * X₁) - (X₂ ^ 3 - 3 * q₂ ^ 2 * X₂)
          = ((X₁ ^ 3 - 3 * q₁ ^ 2 * X₁) - 3 * (q₂ ^ 2 - q₁ ^ 2) * X₁) -
              (X₂ ^ 3 - 3 * q₂ ^ 2 * X₂) := by ring
        _ = ((u₁ ^ 3 + w₁ ^ 3) ^ 2 - 2 * q₁ ^ 3 - 3 * (q₂ ^ 2 - q₁ ^ 2) * X₁) -
              ((u₂ ^ 3 + w₂ ^ 3) ^ 2 - 2 * q₂ ^ 3) := by rw [hid₁, hid₂]
        _ = (q₂ - q₁) * (2 * (q₂ ^ 2 + q₂ * q₁ + q₁ ^ 2) - 3 * (q₂ + q₁) * X₁) := by
              rw [hsum_u]; ring
    have hX₁_mul : 6 * (q₂ + q₁) * q₂ ≤ 3 * (q₂ + q₁) * X₁ := by
      rw [show 6 * (q₂ + q₁) * q₂ = 3 * (q₂ + q₁) * (2 * q₂) by ring]
      exact mul_le_mul_of_nonneg_left hX₁_ge (by positivity)
    have hneg : 2 * (q₂ ^ 2 + q₂ * q₁ + q₁ ^ 2) - 3 * (q₂ + q₁) * X₁ < 0 := by
      have hid : 2 * (q₂ ^ 2 + q₂ * q₁ + q₁ ^ 2) - 6 * (q₂ + q₁) * q₂ =
          -(2 * (q₂ - q₁) * (q₂ + q₁) + 2 * q₂ ^ 2 + 4 * q₁ * q₂) := by ring
      have hpos_rhs : 0 < 2 * (q₂ - q₁) * (q₂ + q₁) + 2 * q₂ ^ 2 + 4 * q₁ * q₂ := by
        have hsub : 0 < q₂ - q₁ := sub_pos.mpr hq_lt
        positivity
      linarith
    rw [halg]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hq_lt) hneg
  linarith

private lemma not_exp_rpow_ineq {K a₁ b₁ a₂ b₂ : ℝ} (hK : 0 < K)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hsum : a₁ + b₁ = a₂ + b₂) (hmul : a₁ * b₁ < a₂ * b₂)
    (hle : K * (Real.exp (-(a₁ ^ ((2 : ℝ) / 3))) * Real.exp (-(b₁ ^ ((2 : ℝ) / 3)))) ≤
      K * (Real.exp (-(a₂ ^ ((2 : ℝ) / 3))) * Real.exp (-(b₂ ^ ((2 : ℝ) / 3))))) :
    False := by
  have hexp_le := le_of_mul_le_mul_left hle hK
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at hexp_le
  have hlt := rpow_two_thirds_add_lt_of_add_eq_of_mul_lt ha₁ hb₁ ha₂ hb₂ hsum hmul
  linarith

/-- For distinct positive volumes $v_1 \neq v_2$, the general multiplicative coefficients
`multiplicativeQGeneral lam mu v₁ v₂` violate `IsLogConcaveLevel` at every level $n \ge 1$. -/
theorem not_isLogConcaveLevel_multiplicativeQGeneral {lam mu v₁ v₂ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hne : v₁ ≠ v₂)
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsLogConcaveLevel (multiplicativeQGeneral lam mu v₁ v₂) n := by
  intro hConc
  rw [isLogConcaveLevel_def] at hConc
  let Q := multiplicativeQGeneral lam mu v₁ v₂
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 : Q (1, 0) * Q (0, 2) ≤ Q (1, 1) * Q (0, 1) := hConc.1 0 1 (by omega) le_rfl
    have h2 : Q (2, 0) * Q (0, 1) ≤ Q (1, 0) * Q (1, 1) := hConc.2 0 1 (by omega) le_rfl
    dsimp [Q] at h1 h2
    rw [multiplicativeQGeneral_one_zero, multiplicativeQGeneral_zero_one, one_mul, mul_one] at h1
    rw [multiplicativeQGeneral_one_zero, multiplicativeQGeneral_zero_one, mul_one, one_mul] at h2
    have hmul_le : multiplicativeQGeneral lam mu v₁ v₂ (2, 0) *
        multiplicativeQGeneral lam mu v₁ v₂ (0, 2) ≤
        multiplicativeQGeneral lam mu v₁ v₂ (1, 1) *
        multiplicativeQGeneral lam mu v₁ v₂ (1, 1) :=
      mul_le_mul h2 h1 (multiplicativeQGeneral_pos hlam hmu v₁ v₂ (0, 2)).le
        (multiplicativeQGeneral_pos hlam hmu v₁ v₂ (1, 1)).le
    rw [multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (2, 0)) (by dsimp; omega),
      multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (0, 2)) (by dsimp; omega),
      multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (1, 1)) (by dsimp; omega)] at hmul_le
    rw [show v₁ * ((2 : ℕ) : ℝ) + v₂ * ((0 : ℕ) : ℝ) = 2 * v₁ by push_cast; ring,
      show v₁ * ((0 : ℕ) : ℝ) + v₂ * ((2 : ℕ) : ℝ) = 2 * v₂ by push_cast; ring,
      show v₁ * ((1 : ℕ) : ℝ) + v₂ * ((1 : ℕ) : ℝ) = v₁ + v₂ by push_cast; ring] at hmul_le
    have hle' : (lam ^ 2 * mu ^ 2) *
        (Real.exp (-((2 * v₁) ^ ((2 : ℝ) / 3))) * Real.exp (-((2 * v₂) ^ ((2 : ℝ) / 3)))) ≤
        (lam ^ 2 * mu ^ 2) *
        (Real.exp (-((v₁ + v₂) ^ ((2 : ℝ) / 3))) *
          Real.exp (-((v₁ + v₂) ^ ((2 : ℝ) / 3)))) := calc
      (lam ^ 2 * mu ^ 2) *
          (Real.exp (-((2 * v₁) ^ ((2 : ℝ) / 3))) * Real.exp (-((2 * v₂) ^ ((2 : ℝ) / 3))))
          = (lam ^ 2 * mu ^ 0 * Real.exp (-((2 * v₁) ^ ((2 : ℝ) / 3)))) *
            (lam ^ 0 * mu ^ 2 * Real.exp (-((2 * v₂) ^ ((2 : ℝ) / 3)))) := by ring
      _ ≤ _ := hmul_le
      _ = (lam ^ 2 * mu ^ 2) *
          (Real.exp (-((v₁ + v₂) ^ ((2 : ℝ) / 3))) *
            Real.exp (-((v₁ + v₂) ^ ((2 : ℝ) / 3)))) := by ring
    exact not_exp_rpow_ineq (mul_pos (pow_pos hlam 2) (pow_pos hmu 2))
      (by positivity) (by positivity) (by positivity) (by positivity) (by ring)
      (by linarith [sq_pos_iff.mpr (sub_ne_zero.mpr hne),
        show (v₁ + v₂) * (v₁ + v₂) - (2 * v₁) * (2 * v₂) = (v₁ - v₂) ^ 2 by ring]) hle'
  · have hn_ge2 : 2 ≤ n := hn2
    set m : ℝ := ((n - 1 : ℕ) : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hn_cast : (n : ℝ) = m + 1 := by
      dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    rcases lt_or_gt_of_ne hne with hv_lt | hv_gt
    · have h1 : Q (1, n - 1) * Q (0, n + 1) ≤ Q (1, n) * Q (0, n) := by
        have hraw := hConc.1 0 1 (by omega) (by omega)
        rwa [show n + 1 - 0 = n + 1 by omega, show n + 1 - 1 = n by omega] at hraw
      dsimp [Q] at h1
      rw [multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (1, n - 1)) (by dsimp; omega),
        multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (0, n + 1)) (by dsimp; omega),
        multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (1, n)) (by dsimp; omega),
        multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (0, n)) (by dsimp; omega)] at h1
      rw [show v₁ * ((1 : ℕ) : ℝ) + v₂ * ((n - 1 : ℕ) : ℝ) = v₁ + m * v₂ by
            dsimp [m]; push_cast; ring,
        show v₁ * ((0 : ℕ) : ℝ) + v₂ * ((n + 1 : ℕ) : ℝ) = (m + 2) * v₂ by
            push_cast; rw [hn_cast]; ring,
        show v₁ * ((1 : ℕ) : ℝ) + v₂ * (n : ℝ) = v₁ + (m + 1) * v₂ by
            push_cast; rw [hn_cast]; ring,
        show v₁ * ((0 : ℕ) : ℝ) + v₂ * (n : ℝ) = (m + 1) * v₂ by
            push_cast; rw [hn_cast]; ring] at h1
      have hpow_mu : mu ^ (n - 1) * mu ^ (n + 1) = mu ^ n * mu ^ n := by
        rw [← pow_add, ← pow_add, show (n - 1) + (n + 1) = n + n by omega]
      have hle' : (lam * (mu ^ n * mu ^ n)) *
          (Real.exp (-((v₁ + m * v₂) ^ ((2 : ℝ) / 3))) *
            Real.exp (-(((m + 2) * v₂) ^ ((2 : ℝ) / 3)))) ≤
          (lam * (mu ^ n * mu ^ n)) *
          (Real.exp (-((v₁ + (m + 1) * v₂) ^ ((2 : ℝ) / 3))) *
            Real.exp (-(((m + 1) * v₂) ^ ((2 : ℝ) / 3)))) := calc
        (lam * (mu ^ n * mu ^ n)) *
            (Real.exp (-((v₁ + m * v₂) ^ ((2 : ℝ) / 3))) *
              Real.exp (-(((m + 2) * v₂) ^ ((2 : ℝ) / 3))))
            = (lam ^ 1 * mu ^ (n - 1) * Real.exp (-((v₁ + m * v₂) ^ ((2 : ℝ) / 3)))) *
              (lam ^ 0 * mu ^ (n + 1) * Real.exp (-(((m + 2) * v₂) ^ ((2 : ℝ) / 3)))) := by
              rw [← hpow_mu]; ring
        _ ≤ _ := h1
        _ = (lam * (mu ^ n * mu ^ n)) *
            (Real.exp (-((v₁ + (m + 1) * v₂) ^ ((2 : ℝ) / 3))) *
              Real.exp (-(((m + 1) * v₂) ^ ((2 : ℝ) / 3)))) := by ring
      exact not_exp_rpow_ineq (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by ring)
        (by linarith [mul_pos hv₂ (sub_pos.mpr hv_lt),
          show (v₁ + (m + 1) * v₂) * ((m + 1) * v₂) - (v₁ + m * v₂) * ((m + 2) * v₂) =
            v₂ * (v₂ - v₁) by ring]) hle'
    · have h2 : Q (2, n - 1) * Q (0, n) ≤ Q (1, n - 1) * Q (1, n) :=
        hConc.2 0 1 (by omega) (by omega)
      dsimp [Q] at h2
      rw [multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (2, n - 1)) (by dsimp; omega),
        multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (0, n)) (by dsimp; omega),
        multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (1, n - 1)) (by dsimp; omega),
        multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (1, n)) (by dsimp; omega)] at h2
      rw [show v₁ * ((2 : ℕ) : ℝ) + v₂ * ((n - 1 : ℕ) : ℝ) = 2 * v₁ + m * v₂ by
            dsimp [m]; ring,
        show v₁ * ((0 : ℕ) : ℝ) + v₂ * (n : ℝ) = (m + 1) * v₂ by
            push_cast; rw [hn_cast]; ring,
        show v₁ * ((1 : ℕ) : ℝ) + v₂ * ((n - 1 : ℕ) : ℝ) = v₁ + m * v₂ by
            dsimp [m]; push_cast; ring,
        show v₁ * ((1 : ℕ) : ℝ) + v₂ * (n : ℝ) = v₁ + (m + 1) * v₂ by
            push_cast; rw [hn_cast]; ring] at h2
      have hle' : (lam ^ 2 * (mu ^ (n - 1) * mu ^ n)) *
          (Real.exp (-((2 * v₁ + m * v₂) ^ ((2 : ℝ) / 3))) *
            Real.exp (-(((m + 1) * v₂) ^ ((2 : ℝ) / 3)))) ≤
          (lam ^ 2 * (mu ^ (n - 1) * mu ^ n)) *
          (Real.exp (-((v₁ + m * v₂) ^ ((2 : ℝ) / 3))) *
            Real.exp (-((v₁ + (m + 1) * v₂) ^ ((2 : ℝ) / 3)))) := calc
        (lam ^ 2 * (mu ^ (n - 1) * mu ^ n)) *
            (Real.exp (-((2 * v₁ + m * v₂) ^ ((2 : ℝ) / 3))) *
              Real.exp (-(((m + 1) * v₂) ^ ((2 : ℝ) / 3))))
            = (lam ^ 2 * mu ^ (n - 1) * Real.exp (-((2 * v₁ + m * v₂) ^ ((2 : ℝ) / 3)))) *
              (lam ^ 0 * mu ^ n * Real.exp (-(((m + 1) * v₂) ^ ((2 : ℝ) / 3)))) := by ring
        _ ≤ _ := h2
        _ = (lam ^ 2 * (mu ^ (n - 1) * mu ^ n)) *
            (Real.exp (-((v₁ + m * v₂) ^ ((2 : ℝ) / 3))) *
              Real.exp (-((v₁ + (m + 1) * v₂) ^ ((2 : ℝ) / 3)))) := by ring
      exact not_exp_rpow_ineq (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by ring)
        (by linarith [mul_pos hv₁ (sub_pos.mpr hv_gt),
          show (v₁ + m * v₂) * (v₁ + (m + 1) * v₂) - (2 * v₁ + m * v₂) * ((m + 1) * v₂) =
            v₁ * (v₁ - v₂) by ring]) hle'

/-- For distinct positive volumes $v_1 \neq v_2$, the general multiplicative coefficients
`multiplicativeQGeneral lam mu v₁ v₂` violate `IsLiteralLogConcaveLevel` at every level $n \ge 2$
(while at $n = 1$ the second condition $0 \le k < r < 1$ is vacuous). -/
theorem not_isLiteralLogConcaveLevel_multiplicativeQGeneral {lam mu v₁ v₂ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hne : v₁ ≠ v₂)
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsLiteralLogConcaveLevel (multiplicativeQGeneral lam mu v₁ v₂) n := by
  intro hLit
  rw [isLiteralLogConcaveLevel_def] at hLit
  let Q := multiplicativeQGeneral lam mu v₁ v₂
  have h2 : Q (2, n - 2) * Q (0, n) ≤ Q (1, n - 1) * Q (1, n - 1) := by
    have hraw := hLit.2 0 1 (by omega) (by omega)
    rwa [show n - 1 - 1 = n - 2 by omega, show n - 0 - 1 = n - 1 by omega] at hraw
  dsimp [Q] at h2
  rw [multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (2, n - 2)) (by dsimp; omega),
    multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (0, n)) (by dsimp; omega),
    multiplicativeQGeneral_of_two_le lam mu v₁ v₂ (p := (1, n - 1)) (by dsimp; omega)] at h2
  set m : ℝ := ((n - 2 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = m + 1 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  have hn_cast : (n : ℝ) = m + 2 := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  rw [show v₁ * ((2 : ℕ) : ℝ) + v₂ * ((n - 2 : ℕ) : ℝ) = 2 * v₁ + m * v₂ by
        dsimp [m]; ring,
    show v₁ * ((0 : ℕ) : ℝ) + v₂ * (n : ℝ) = (m + 2) * v₂ by
        push_cast; rw [hn_cast]; ring,
    show v₁ * ((1 : ℕ) : ℝ) + v₂ * ((n - 1 : ℕ) : ℝ) = v₁ + (m + 1) * v₂ by
        push_cast; rw [hn1_cast]; ring] at h2
  have hpow_mu : mu ^ (n - 2) * mu ^ n = mu ^ (n - 1) * mu ^ (n - 1) := by
    rw [← pow_add, ← pow_add, show (n - 2) + n = (n - 1) + (n - 1) by omega]
  have hle' : (lam ^ 2 * (mu ^ (n - 1) * mu ^ (n - 1))) *
      (Real.exp (-((2 * v₁ + m * v₂) ^ ((2 : ℝ) / 3))) *
        Real.exp (-(((m + 2) * v₂) ^ ((2 : ℝ) / 3)))) ≤
      (lam ^ 2 * (mu ^ (n - 1) * mu ^ (n - 1))) *
      (Real.exp (-((v₁ + (m + 1) * v₂) ^ ((2 : ℝ) / 3))) *
        Real.exp (-((v₁ + (m + 1) * v₂) ^ ((2 : ℝ) / 3)))) := calc
    (lam ^ 2 * (mu ^ (n - 1) * mu ^ (n - 1))) *
        (Real.exp (-((2 * v₁ + m * v₂) ^ ((2 : ℝ) / 3))) *
          Real.exp (-(((m + 2) * v₂) ^ ((2 : ℝ) / 3))))
        = (lam ^ 2 * mu ^ (n - 2) * Real.exp (-((2 * v₁ + m * v₂) ^ ((2 : ℝ) / 3)))) *
          (lam ^ 0 * mu ^ n * Real.exp (-(((m + 2) * v₂) ^ ((2 : ℝ) / 3)))) := by
          rw [← hpow_mu]; ring
    _ ≤ _ := h2
    _ = (lam ^ 2 * (mu ^ (n - 1) * mu ^ (n - 1))) *
        (Real.exp (-((v₁ + (m + 1) * v₂) ^ ((2 : ℝ) / 3))) *
          Real.exp (-((v₁ + (m + 1) * v₂) ^ ((2 : ℝ) / 3)))) := by ring
  exact not_exp_rpow_ineq (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by ring)
    (by linarith [sq_pos_iff.mpr (sub_ne_zero.mpr hne),
      show (v₁ + (m + 1) * v₂) * (v₁ + (m + 1) * v₂) - (2 * v₁ + m * v₂) * ((m + 2) * v₂) =
        (v₁ - v₂) ^ 2 by ring]) hle'

end Papers.arxiv_2609_29891
