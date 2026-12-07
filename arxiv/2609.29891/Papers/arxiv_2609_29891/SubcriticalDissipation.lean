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

public import Papers.arxiv_2609_29891.EntropySemicontinuity
public import Papers.arxiv_2609_29891.LogSobolev

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Subcritical Level-Ratio Asymptotics, Weighted Log-Sobolev Bridge, and Dissipation Bound

This module formalizes the level-sum ratio asymptotics (`mnLimit`, Lemma 2.13), uniform geometric
product-sum bounds (`boundLemmaMNEstimate`, Lemma 2.14), the reusable extended-real weighted
log-Sobolev-to-dissipation bridge, and the subcritical dissipation lower bound
(`dissipationSubcritical`, Theorem 2.16) from Section 2.3 (`mInfty.tex`) of Jens Scholten,
*Long Time Behaviour of the Two-Component Becker--Döring System*, `arXiv:2609.29891v2`.

## Main declarations

* `tendsto_const_rpow_inv`, `equil_nonneg`, `levelMax_pos`, `limsup_cofinite_equil_rpow_eq`:
  elementary $n$-th root limits, level-maximum positivity, and identification of
  $\limsup_{(r,s) \in \Omega} (\bar{c}^{z,w}_{r,s})^{1/(r+s)}$ with the level-maximum root limit.
* `mnLimit`: convergence of $m_n(z, w)$ and $(\max_{r+s=n} \bar{c}^{z,w}_{r,s})^{1/n}$ to
  $m_\infty(z, w)$ and equality with $\limsup_{(r,s) \in \Omega} (\bar{c}^{z,w}_{r,s})^{1/(r+s)}$.
* `boundLemmaMNEstimate`: uniform bound on both upward and downward products of $m_n(z, w)$ when
  $m_\infty(z, w) \le e^{-\delta}$ and $\eta \le \max(z, w) \le \rho + \sigma$.
* `ofReal_sq_sqrt_psi_sub_le_logDissKernel`, `ofReal_weighted_entropy_le_dnlin`,
  `ofReal_sum_weighted_psi_le_dnlin`: extended-real weighted log-Sobolev-to-$D^{N,1}$ bridge for
  general positive reference weights and log-concave comparison profiles.
* `dissipationSubcritical`: uniform lower bound $D^{N,1}(c) \ge 1 / K$ for subcritical monomer
  densities $m_\infty(c_{1,0}, c_{0,1}) \le e^{-\delta_3}$ with $\min(c_{1,0}, c_{0,1}) \ge \eta$.

## Source correspondence

* Level-sum ratio limit (`mnLimit`, Lemma 2.13): `mInfty.tex`, `lemmas/mnLimit.tex`,
  `proofs/mnLimit.tex`.
* Uniform product-sum estimate (`boundLemmaMNEstimate`, Lemma 2.14): `mInfty.tex`,
  `lemmas/boundLemmaMNEstimate.tex`, `proofs/boundLemmaMNEstimate.tex`.
* Subcritical dissipation lower bound (`dissipationSubcritical`, Theorem 2.16): `mInfty.tex`,
  `theorems/dissipationSubcritical.tex`, `proofs/dissipationSubcritical.tex`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open Filter Topology

namespace Papers.arxiv_2609_29891

/-! ### Elementary Convergence and Cofinite Limsup Helpers -/

/-- For any positive constant $c > 0$, $c^{1/n} \to 1$ as $n \to \infty$. -/
lemma tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ (1 / (n : ℝ))) atTop (nhds 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ Real.log c * (1 / (n : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul (Real.log c)
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp (Real.log c * (1 / (n : ℝ)))) atTop (nhds 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  exact h1.congr fun n ↦ (Real.rpow_def_of_pos hc _).symm

private lemma tendsto_succ_rpow_inv :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) atTop (nhds 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun n : ℕ ↦ 2 * Real.sqrt 2 / Real.sqrt (n : ℝ)) atTop (nhds 0))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog_sq : Real.log ((n + 1 : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
        rw [Real.log_sqrt hn1_pos.le]; ring
      have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      have hsqrt : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt hn1_le
      have hnum : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn1_pos), hlog_sq, hsqrt]
      have hdiv : 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) / (n : ℝ) =
          2 * Real.sqrt 2 / Real.sqrt (n : ℝ) := by
        conv_lhs => arg 2; rw [← Real.mul_self_sqrt hn_pos.le]
        exact mul_div_mul_right (2 * Real.sqrt 2) (Real.sqrt (n : ℝ)) (Real.sqrt_pos.mpr hn_pos).ne'
      exact (div_le_div_of_nonneg_right hnum hn_pos.le).trans_eq hdiv
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp (Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)))
      atTop (nhds 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog
  exact h1.congr fun n ↦ by rw [Real.rpow_def_of_pos (by positivity), mul_one_div]

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ i ≤ 1 / (1 - q) := by
  have hid : (1 - q) * ∑ i ∈ Finset.range m, q ^ i = 1 - q ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀' (by linarith : 0 < 1 - q), hid]; linarith [pow_nonneg hq0 m]

/-- Pointwise non-negativity of $\bar{c}^{z,w}$ on $\Omega$ for $z, w \ge 0$. -/
lemma equil_nonneg {Q : ℕ × ℕ → ℝ} {z w : ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p)
    (hz : 0 ≤ z) (hw : 0 ≤ w) {p : ℕ × ℕ} (hp : p ∈ Omega) : 0 ≤ equil Q z w p := by
  rw [equil_apply]; exact mul_nonneg (mul_nonneg (pow_nonneg hz _) (pow_nonneg hw _)) (hQ p hp).le

/-- Positivity of $\max_{r+s=n} \bar{c}^{z,w}_{r,s}$ for $n \ge 1$ and $\max(z, w) > 0$. -/
lemma levelMax_pos {Q : ℕ × ℕ → ℝ} {z w : ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p)
    (hmax : 0 < max z w) {n : ℕ} (hn : 1 ≤ n) : 0 < levelMax Q z w n := by
  rw [levelMax_def]
  rcases le_or_gt w z with hwz | hzw
  · have hz_pos : 0 < z := by simpa [max_eq_left hwz] using hmax
    have hval : 0 < equil Q z w (n, 0) := by
      rw [equil_apply, pow_zero, mul_one]
      exact mul_pos (pow_pos hz_pos n) (hQ (n, 0) (mem_Omega_iff.mpr (by omega)))
    exact hval.trans_le (Finset.le_sup' (equil Q z w) (mem_omegaEq_iff.mpr (by omega)))
  · have hw_pos : 0 < w := by simpa [max_eq_right hzw.le] using hmax
    have hval : 0 < equil Q z w (0, n) := by
      rw [equil_apply, pow_zero, one_mul]
      exact mul_pos (pow_pos hw_pos n) (hQ (0, n) (mem_Omega_iff.mpr (by omega)))
    exact hval.trans_le (Finset.le_sup' (equil Q z w) (mem_omegaEq_iff.mpr (by omega)))

/-- Whenever $(\max_{r+s=n} \bar{c}^{z,w}_{r,s})^{1/n} \to L$, the cofinite limit superior of
$(\bar{c}^{z,w}_{r,s})^{1/(r+s)}$ over $\Omega$ equals $L$. -/
theorem limsup_cofinite_equil_rpow_eq {Q : ℕ × ℕ → ℝ} {z w L : ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hLim : Tendsto (fun n : ℕ ↦ (levelMax Q z w n) ^ (1 / (n : ℝ))) atTop (nhds L)) :
    limsup (fun p : Omega ↦ (equil Q z w p.1) ^ (1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))) cofinite = L := by
  have : Infinite Omega := Infinite.of_injective
    (fun n : ℕ ↦ (⟨(n + 1, 0), mem_Omega_iff.mpr (by omega)⟩ : Omega))
    (fun _ _ h ↦ by simpa using congrArg (fun x : Omega ↦ x.1.1) h)
  let g : Omega → ℝ := fun p ↦ (equil Q z w p.1) ^ (1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))
  have hg_nn : ∀ p : Omega, 0 ≤ g p := fun p ↦ Real.rpow_nonneg (equil_nonneg hQ hz hw p.2) _
  have hge_cofin : ∀ N : ℕ, {p : Omega | N ≤ p.1.1 + p.1.2} ∈ cofinite := fun N ↦ by
    rw [mem_cofinite]
    refine (omegaSubFinset N).finite_toSet.subset fun p hp ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp
    exact Finset.mem_coe.mpr (mem_omegaSubFinset_iff.mpr (by omega))
  have hg_le : ∀ p : Omega,
      g p ≤ (levelMax Q z w (p.1.1 + p.1.2)) ^ (1 / ((p.1.1 + p.1.2 : ℕ) : ℝ)) := fun p ↦
    Real.rpow_le_rpow (equil_nonneg hQ hz hw p.2)
      (by rw [levelMax_def]; exact Finset.le_sup' (equil Q z w) (mem_omegaEq_iff.mpr rfl))
      (by positivity)
  have hBdd : IsBoundedUnder (· ≤ ·) cofinite g := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually (gt_mem_nhds (lt_add_one L)))
    exact ⟨L + 1, Filter.eventually_map.mpr
      (Filter.mem_of_superset (hge_cofin N) fun p hp ↦ (hg_le p).trans (hN _ hp).le)⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually (gt_mem_nhds (by linarith : L < L + ε)))
    exact limsup_le_of_le (isCoboundedUnder_le_of_le cofinite hg_nn)
      (Filter.mem_of_superset (hge_cofin N) fun p hp ↦ (hg_le p).trans (hN _ hp).le)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    suffices L - ε ≤ limsup g cofinite by linarith
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.mp (hLim.eventually (lt_mem_nhds (by linarith : L - ε < L)))
    refine le_limsup_of_le hBdd fun b hb ↦ ?_
    have hfreq : ∃ᶠ p in cofinite, L - ε ≤ g p := by
      rw [Filter.frequently_iff]; intro s hs
      have hfin : sᶜ.Finite := mem_cofinite.mp hs
      let n := max (max 1 N₁) (hfin.toFinset.sup (fun p : Omega ↦ p.1.1 + p.1.2) + 1)
      obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup' (omegaEq_nonempty n) (equil Q z w)
      have hq_sum : q.1 + q.2 = n := mem_omegaEq_iff.mp hq_mem
      let p : Omega := ⟨q, mem_Omega_iff.mpr (by omega)⟩
      have hp_s : p ∈ s := by
        by_contra hnot
        have hle := Finset.le_sup (f := fun x : Omega ↦ x.1.1 + x.1.2) (hfin.mem_toFinset.mpr hnot)
        dsimp only [p] at hle; rw [hq_sum] at hle; omega
      refine ⟨p, hp_s, ?_⟩
      dsimp only [g, p]; rw [hq_sum, ← hq_eq, ← levelMax_def]
      exact (hN₁ n ((le_max_right 1 N₁).trans (le_max_left _ _))).le
    obtain ⟨p, hp1, hp2⟩ := (hfreq.and_eventually hb).exists; exact hp1.trans hp2

/-! ### Lemma 2.13: Level-Sum Ratio Limit (`mnLimit`) -/

private lemma rpow_pow_inv_self {n : ℕ} {a : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a) :
    (a ^ n) ^ (1 / (n : ℝ)) = a := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hn_pos.ne', Real.rpow_one]

/-- **Lemma 2.13 (`mnLimit`)**: Under `HasLevelSumRatioLimit Q mInf` and positivity of $Q$ on
$\Omega$, for all $z, w \ge 0$ with $\max(z, w) > 0$, both $m_n(z, w)$ and
$(\max_{r+s=n} \bar{c}^{z,w}_{r,s})^{1/n}$ converge to $m_\infty(z, w)$, which equals
$\limsup_{(r,s) \in \Omega} (\bar{c}^{z,w}_{r,s})^{1/(r+s)}$. -/
theorem mnLimit {Q : ℕ × ℕ → ℝ} {mInf : ℝ → ℝ → ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hm : HasLevelSumRatioLimit Q mInf)
    {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hmax : 0 < max z w) :
    Tendsto (fun n ↦ levelSumRatio Q z w n) atTop (nhds (mInf z w)) ∧
    Tendsto (fun n ↦ (levelMax Q z w n) ^ (1 / (n : ℝ))) atTop (nhds (mInf z w)) ∧
    limsup (fun p : Omega ↦ (equil Q z w p.1) ^ (1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))) cofinite =
      mInf z w := by
  obtain ⟨hm_pos_all, hm_unif⟩ := hasLevelSumRatioLimit_def.mp hm
  have hm_pos : 0 < mInf z w := hm_pos_all z w hz hw hmax
  have htend_m : Tendsto (fun n ↦ levelSumRatio Q z w n) atTop (nhds (mInf z w)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := hm_unif (max z w) (max z w) (ε / (2 * mInf z w)) hmax hmax (by positivity)
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]; have hbd := hM n hn z w hz hw le_rfl le_rfl
    have hid : ε / (2 * mInf z w) * mInf z w = ε / 2 := by field_simp [hm_pos.ne']
    linarith
  let S : ℕ → ℝ := fun n ↦ ∑ p ∈ omegaEq n, equil Q z w p
  have hM_le_S : ∀ n ≥ 1, levelMax Q z w n ≤ S n := fun n hn ↦ by
    obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup' (omegaEq_nonempty n) (equil Q z w)
    rw [levelMax_def, hq_eq]
    exact Finset.single_le_sum (fun p hp ↦ equil_nonneg hQ hz hw (p := p)
      (mem_Omega_iff.mpr (by have := mem_omegaEq_iff.mp hp; omega))) hq_mem
  have hS_pos : ∀ n ≥ 1, 0 < S n := fun n hn ↦ (levelMax_pos hQ hmax hn).trans_le (hM_le_S n hn)
  have hS_le_M : ∀ n ≥ 1, S n ≤ ((n + 1 : ℕ) : ℝ) * levelMax Q z w n := fun n _ ↦ by
    calc S n ≤ ∑ _p ∈ omegaEq n, levelMax Q z w n :=
          Finset.sum_le_sum fun p hp ↦ by rw [levelMax_def]; exact Finset.le_sup' (equil Q z w) hp
      _ = ((n + 1 : ℕ) : ℝ) * levelMax Q z w n := by
          rw [Finset.sum_const, nsmul_eq_mul]; congr 1; exact_mod_cast (by
            rw [omegaEq_def, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
              Finset.card_range])
  have htele : ∀ M n : ℕ, 1 ≤ M → M ≤ n →
      S n = S M * ∏ k ∈ Finset.Icc (M + 1) n, levelSumRatio Q z w k := by
    intro M n hM hMn
    induction n, hMn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hu : Finset.Icc (M + 1) (k + 1) = insert (k + 1) (Finset.Icc (M + 1) k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu, Finset.prod_insert (by simp), ← mul_assoc, mul_comm (S M), mul_assoc, ← ih,
        levelSumRatio_def, show k + 1 - 1 = k by omega]
      exact (div_mul_cancel₀ (S (k + 1)) (hS_pos k (by omega)).ne').symm
  have hpow_fac : ∀ {M n : ℕ} {c : ℝ}, 0 < c → M ≤ n →
      c ^ n * (S M / c ^ M) = S M * c ^ (n - M) := fun {M} {n} {c} hc hMn ↦ by
    rw [show c ^ n = c ^ M * c ^ (n - M) by rw [← pow_add, Nat.add_sub_of_le hMn]]
    field_simp [(pow_pos hc M).ne']
  have htend_root : Tendsto (fun n ↦ (levelMax Q z w n) ^ (1 / (n : ℝ))) atTop
      (nhds (mInf z w)) := by
    rw [tendsto_order]; constructor
    · intro a ha
      rcases lt_or_ge a 0 with ha_neg | ha_nn
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact ha_neg.trans_le (Real.rpow_nonneg (levelMax_pos hQ hmax hn).le _)
      · set c := (a + mInf z w) / 2 with hc_def
        have hc_pos : 0 < c := by linarith
        obtain ⟨M₀, hM₀⟩ :=
          eventually_atTop.mp (htend_m.eventually (lt_mem_nhds (by linarith : c < mInf z w)))
        let M := max 1 M₀; have hM1 : 1 ≤ M := le_max_left _ _
        let C_lo := S M / c ^ M
        have hClo_pos : 0 < C_lo := div_pos (hS_pos M hM1) (pow_pos hc_pos M)
        have hlim_lo : Tendsto (fun n : ℕ ↦ c * (C_lo ^ (1 / (n : ℝ)) *
            (((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)))⁻¹)) atTop (nhds c) := by
          simpa only [inv_one, mul_one] using ((tendsto_const_rpow_inv hClo_pos).mul
            (tendsto_succ_rpow_inv.inv₀ one_ne_zero)).const_mul c
        filter_upwards [eventually_ge_atTop M,
          hlim_lo.eventually (lt_mem_nhds (by linarith : a < c))] with n hnM hlt
        have hn1 : 1 ≤ n := hM1.trans hnM
        have hprod : c ^ (n - M) ≤ ∏ k ∈ Finset.Icc (M + 1) n, levelSumRatio Q z w k := by
          rw [show n - M = (Finset.Icc (M + 1) n).card by rw [Nat.card_Icc]; omega,
            ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le)
            (fun k hk ↦ (hM₀ k (by have := (Finset.mem_Icc.mp hk).1; omega)).le)
        have hS_lo : c ^ n * C_lo ≤ S n := by
          rw [htele M n hM1 hnM, hpow_fac hc_pos hnM]
          exact mul_le_mul_of_nonneg_left hprod (hS_pos M hM1).le
        have hM_ge : c ^ n * C_lo * (((n + 1 : ℕ) : ℝ))⁻¹ ≤ levelMax Q z w n := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
          linarith [hS_lo, hS_le_M n hn1]
        have hrhs : c * (C_lo ^ (1 / (n : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)))⁻¹) =
            (c ^ n * C_lo * (((n + 1 : ℕ) : ℝ))⁻¹) ^ (1 / (n : ℝ)) := by
          rw [Real.mul_rpow (mul_nonneg (pow_nonneg hc_pos.le n) hClo_pos.le) (by positivity),
            Real.mul_rpow (pow_nonneg hc_pos.le n) hClo_pos.le, rpow_pow_inv_self hn1 hc_pos.le,
            Real.inv_rpow (by positivity), mul_assoc]
        exact hlt.trans_le (hrhs ▸ Real.rpow_le_rpow (by positivity) hM_ge (by positivity))
    · intro b hb
      set c := (mInf z w + b) / 2 with hc_def
      have hc_pos : 0 < c := by linarith
      obtain ⟨M₀, hM₀⟩ :=
        eventually_atTop.mp (htend_m.eventually (gt_mem_nhds (by linarith : mInf z w < c)))
      let M := max 1 M₀; have hM1 : 1 ≤ M := le_max_left _ _
      let C_hi := S M / c ^ M
      have hChi_pos : 0 < C_hi := div_pos (hS_pos M hM1) (pow_pos hc_pos M)
      have hlim_hi : Tendsto (fun n : ℕ ↦ c * C_hi ^ (1 / (n : ℝ))) atTop (nhds c) := by
        simpa only [mul_one] using (tendsto_const_rpow_inv hChi_pos).const_mul c
      filter_upwards [eventually_ge_atTop M,
        hlim_hi.eventually (gt_mem_nhds (by linarith : c < b))] with n hnM hlt
      have hn1 : 1 ≤ n := hM1.trans hnM
      have hprod : ∏ k ∈ Finset.Icc (M + 1) n, levelSumRatio Q z w k ≤ c ^ (n - M) := by
        rw [show n - M = (Finset.Icc (M + 1) n).card by rw [Nat.card_Icc]; omega,
          ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun k hk ↦ ?_)
          (fun k hk ↦ (hM₀ k (by have := (Finset.mem_Icc.mp hk).1; omega)).le)
        have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [levelSumRatio_def]
        exact div_nonneg (hS_pos k (by omega)).le (hS_pos (k - 1) (by omega)).le
      have hS_hi : S n ≤ c ^ n * C_hi := by
        rw [htele M n hM1 hnM, hpow_fac hc_pos hnM]
        exact mul_le_mul_of_nonneg_left hprod (hS_pos M hM1).le
      have hrhs : (c ^ n * C_hi) ^ (1 / (n : ℝ)) = c * C_hi ^ (1 / (n : ℝ)) := by
        rw [Real.mul_rpow (pow_nonneg hc_pos.le n) hChi_pos.le, rpow_pow_inv_self hn1 hc_pos.le]
      exact ((Real.rpow_le_rpow (levelMax_pos hQ hmax hn1).le
        ((hM_le_S n hn1).trans hS_hi) (by positivity)).trans_eq hrhs).trans_lt hlt
  exact ⟨htend_m, htend_root, limsup_cofinite_equil_rpow_eq hQ hz hw htend_root⟩

/-! ### Lemma 2.14: Uniform Product-Sum Bound (`boundLemmaMNEstimate`) -/

private lemma sum_prod_bound_of_factor {m : ℕ → ℝ} {M : ℕ} {A q : ℝ}
    (hA1 : 1 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hm_nn : ∀ n ≥ 2, 0 ≤ m n) (hm_fac : ∀ n ≥ 2, m n ≤ (if n < M then A else 1) * q)
    (N : ℕ) {p : ℕ × ℕ} (hp : p ∈ Omega) :
    (∑ k ∈ Finset.Icc (p.1 + p.2) N, ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) k, m n ≤
        A ^ M * (1 / (1 - q))) ∧
    (∑ k ∈ Finset.Icc 2 (p.1 + p.2), ∏ n ∈ Finset.Icc (k + 1) (p.1 + p.2), m n ≤
        A ^ M * (1 / (1 - q))) := by
  have hA_nn : 0 ≤ A ^ M := pow_nonneg (by linarith) _
  have hC_nn : 0 ≤ A ^ M * (1 / (1 - q)) := mul_nonneg hA_nn (by positivity)
  have hprod : ∀ k₁ k₂ : ℕ, 2 ≤ k₁ →
      ∏ n ∈ Finset.Icc k₁ k₂, m n ≤ A ^ M * q ^ (Finset.Icc k₁ k₂).card := fun k₁ k₂ hk₁ ↦ by
    have h1 : ∏ n ∈ Finset.Icc k₁ k₂, m n ≤
        ∏ n ∈ Finset.Icc k₁ k₂, (if n < M then A else 1) * q :=
      Finset.prod_le_prod₀ (fun n hn ↦ hm_nn n (hk₁.trans (Finset.mem_Icc.mp hn).1))
        (fun n hn ↦ hm_fac n (hk₁.trans (Finset.mem_Icc.mp hn).1))
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have hcard : ((Finset.Icc k₁ k₂).filter (fun n ↦ n < M)).card ≤ M :=
      (Finset.card_le_card (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)).trans
        (by rw [Finset.card_range])
    have hA : ∏ n ∈ Finset.Icc k₁ k₂, (if n < M then A else 1) ≤ A ^ M := by
      rw [← Finset.prod_filter (p := fun n ↦ n < M) (f := fun _ ↦ A), Finset.prod_const]
      exact pow_le_pow_right₀ hA1 hcard
    exact h1.trans (mul_le_mul_of_nonneg_right hA (pow_nonneg hq0 _))
  have hp1 : 1 ≤ p.1 + p.2 := mem_Omega_iff.mp hp
  constructor
  · by_cases hN : p.1 + p.2 ≤ N
    · calc ∑ k ∈ Finset.Icc (p.1 + p.2) N, ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) k, m n
          ≤ A ^ M * ∑ k ∈ Finset.Icc (p.1 + p.2) N, q ^ (k - (p.1 + p.2)) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
            have := Finset.mem_Icc.mp hk
            simpa [show (Finset.Icc (p.1 + p.2 + 1) k).card = k - (p.1 + p.2) by
              rw [Nat.card_Icc]; omega] using hprod (p.1 + p.2 + 1) k (by omega)
        _ = A ^ M * ∑ i ∈ Finset.range (N - (p.1 + p.2) + 1), q ^ i := by
            congr 1; exact Finset.sum_bij (fun k _ ↦ k - (p.1 + p.2))
              (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
              (fun _ h₁ _ h₂ h ↦ by
                have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
              (fun i hi ↦ ⟨p.1 + p.2 + i, Finset.mem_Icc.mpr
                ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
        _ ≤ A ^ M * (1 / (1 - q)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hq0 hq1 _) hA_nn
    · rw [Finset.Icc_eq_empty hN, Finset.sum_empty]; exact hC_nn
  · by_cases h2 : 2 ≤ p.1 + p.2
    · calc ∑ k ∈ Finset.Icc 2 (p.1 + p.2), ∏ n ∈ Finset.Icc (k + 1) (p.1 + p.2), m n
          ≤ A ^ M * ∑ k ∈ Finset.Icc 2 (p.1 + p.2), q ^ (p.1 + p.2 - k) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
            have := Finset.mem_Icc.mp hk
            simpa [show (Finset.Icc (k + 1) (p.1 + p.2)).card = p.1 + p.2 - k by
              rw [Nat.card_Icc]; omega] using hprod (k + 1) (p.1 + p.2) (by omega)
        _ = A ^ M * ∑ i ∈ Finset.range (p.1 + p.2 - 1), q ^ i := by
            congr 1; exact Finset.sum_bij (fun k _ ↦ p.1 + p.2 - k)
              (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
              (fun _ h₁ _ h₂ h ↦ by
                have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
              (fun i hi ↦ ⟨p.1 + p.2 - i, Finset.mem_Icc.mpr
                ⟨by have := Finset.mem_range.mp hi; omega, by omega⟩,
                by have := Finset.mem_range.mp hi; omega⟩) (fun _ _ ↦ rfl)
        _ ≤ A ^ M * (1 / (1 - q)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hq0 hq1 _) hA_nn
    · rw [Finset.Icc_eq_empty h2, Finset.sum_empty]; exact hC_nn

/-- **Lemma 2.14 (`boundLemmaMNEstimate`)**: Under root bounds on $Q$ and
`HasLevelSumRatioLimit Q mInf`, there exists $C > 0$ depending only on $(Q, \rho, \sigma, \delta,
\eta)$ bounding both upward and downward products of $m_n(z, w)$ uniformly over all
$0 \le z, w$ with $\eta \le \max(z, w) \le \rho + \sigma$ and $m_\infty(z, w) \le e^{-\delta}$. -/
theorem boundLemmaMNEstimate {Q : ℕ × ℕ → ℝ} {mInf : ℝ → ℝ → ℝ} {ρ σ δ η : ℝ}
    (hRoot : HasRootBounds Q) (hm : HasLevelSumRatioLimit Q mInf)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ C > 0, ∀ {z w : ℝ}, 0 ≤ z → 0 ≤ w → η ≤ max z w → max z w ≤ ρ + σ →
      mInf z w ≤ Real.exp (-δ) → ∀ (N : ℕ) {p : ℕ × ℕ}, p ∈ Omega →
        (∑ m ∈ Finset.Icc (p.1 + p.2) N,
            ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, levelSumRatio Q z w n ≤ C) ∧
        (∑ m ∈ Finset.Icc 2 (p.1 + p.2),
            ∏ n ∈ Finset.Icc (m + 1) (p.1 + p.2), levelSumRatio Q z w n ≤ C) := by
  have hQ := (hasRootBounds_def.mp hRoot).1
  obtain ⟨q₁, _, hq₁_pos, _, _, hq₁_le⟩ := hRoot.exists_geom_bounds
  obtain ⟨_, hm_unif⟩ := hasLevelSumRatioLimit_def.mp hm
  have hε_pos : 0 < Real.exp (δ / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  obtain ⟨M₀, hM₀⟩ := hm_unif η (ρ + σ) (Real.exp (δ / 2) - 1) hη (by positivity) hε_pos
  let M := max 2 M₀; let maxZwBound : ℝ := q₁⁻¹ * Real.exp (-δ)
  let smallBound : ℕ → ℝ := fun n ↦
    if 2 ≤ n then maxZwBound * (∑ q ∈ omegaEq n, Q q) / min (Q (n - 1, 0)) (Q (0, n - 1)) else 1
  let B₀ := (Finset.range M).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun n ↦ max 1 (smallBound n))
  have hB₀_ge1 : 1 ≤ B₀ := (le_max_left 1 (smallBound 0)).trans
    (Finset.le_sup' (fun n ↦ max 1 (smallBound n)) (Finset.mem_range.mpr (by omega)))
  let q := Real.exp (-(δ / 2)); let A := B₀ * Real.exp (δ / 2)
  have hA_ge1 : 1 ≤ A := by nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ δ / 2)]
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨A ^ M * (1 / (1 - q)), mul_pos (pow_pos (by linarith) _) (div_pos one_pos (by linarith)),
    fun {z w} hz hw hη_le hR_le hmInf_le N {p} hp ↦ ?_⟩
  have hmax_pos : 0 < max z w := hη.trans_le hη_le
  have hmax_le_bd : max z w ≤ maxZwBound := by
    have hpt : ∀ n ≥ 1, max z w * q₁ ≤ (levelMax Q z w n) ^ (1 / (n : ℝ)) := fun n hn ↦ by
      have hpow : (max z w * q₁) ^ n ≤ levelMax Q z w n := by
        rw [levelMax_def, mul_pow]
        rcases le_or_gt w z with hwz | hzw
        · rw [max_eq_left hwz]
          have hq := (hq₁_le (n, 0) (mem_Omega_iff.mpr (by omega))).1; rw [Nat.add_zero] at hq
          exact (mul_le_mul_of_nonneg_left hq (pow_nonneg hz n)).trans
            (by rw [show z ^ n * Q (n, 0) = equil Q z w (n, 0) by simp [equil_apply]]
                exact Finset.le_sup' (equil Q z w) (mem_omegaEq_iff.mpr (by omega)))
        · rw [max_eq_right hzw.le]
          have hq := (hq₁_le (0, n) (mem_Omega_iff.mpr (by omega))).1; rw [Nat.zero_add] at hq
          exact (mul_le_mul_of_nonneg_left hq (pow_nonneg hw n)).trans
            (by rw [show w ^ n * Q (0, n) = equil Q z w (0, n) by simp [equil_apply]]
                exact Finset.le_sup' (equil Q z w) (mem_omegaEq_iff.mpr (by omega)))
      exact (rpow_pow_inv_self hn (by positivity)).symm.trans_le
        (Real.rpow_le_rpow (by positivity) hpow (by positivity))
    have hlim := ge_of_tendsto (mnLimit hQ hm hz hw hmax_pos).2.1 (eventually_atTop.mpr ⟨1, hpt⟩)
    dsimp [maxZwBound]; rw [inv_mul_eq_div, le_div_iff₀ hq₁_pos]; exact hlim.trans hmInf_le
  have hm_nn : ∀ n ≥ 2, 0 ≤ levelSumRatio Q z w n := fun n hn ↦ by
    rw [levelSumRatio_def]
    exact div_nonneg
      (Finset.sum_nonneg fun r hr ↦ equil_nonneg hQ hz hw (p := r)
        (mem_Omega_iff.mpr (by have := mem_omegaEq_iff.mp hr; omega)))
      (Finset.sum_nonneg fun r hr ↦ equil_nonneg hQ hz hw (p := r)
        (mem_Omega_iff.mpr (by have := mem_omegaEq_iff.mp hr; omega)))
  have hm_fac : ∀ n ≥ 2, levelSumRatio Q z w n ≤ (if n < M then A else 1) * q := fun n hn ↦ by
    split_ifs with hlt
    · rw [show A * q = B₀ by
        dsimp [A, q]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]]
      have hnum : ∑ r ∈ omegaEq n, equil Q z w r ≤ (max z w) ^ n * ∑ r ∈ omegaEq n, Q r := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrs := mem_omegaEq_iff.mp hr; rw [equil_apply]
        have hpow : z ^ r.1 * w ^ r.2 ≤ (max z w) ^ n := by
          rw [← hrs, pow_add]; exact mul_le_mul (pow_le_pow_left₀ hz (le_max_left _ _) _)
            (pow_le_pow_left₀ hw (le_max_right _ _) _) (pow_nonneg hw _) (pow_nonneg hmax_pos.le _)
        exact mul_le_mul_of_nonneg_right hpow (hQ r (mem_Omega_iff.mpr (by omega))).le
      have hmin_pos : 0 < min (Q (n - 1, 0)) (Q (0, n - 1)) :=
        lt_min (hQ _ (mem_Omega_iff.mpr (by omega))) (hQ _ (mem_Omega_iff.mpr (by omega)))
      have hden : (max z w) ^ (n - 1) * min (Q (n - 1, 0)) (Q (0, n - 1)) ≤
          ∑ r ∈ omegaEq (n - 1), equil Q z w r := by
        have hnn : ∀ r ∈ omegaEq (n - 1), 0 ≤ equil Q z w r := fun r hr ↦ equil_nonneg hQ hz hw
          (p := r) (mem_Omega_iff.mpr (by have := mem_omegaEq_iff.mp hr; omega))
        rcases le_or_gt w z with hwz | hzw
        · exact (show _ ≤ equil Q z w (n - 1, 0) by
              rw [equil_apply, pow_zero, mul_one, max_eq_left hwz]
              exact mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg hz _)).trans
            (Finset.single_le_sum hnn (mem_omegaEq_iff.mpr (by omega)))
        · exact (show _ ≤ equil Q z w (0, n - 1) by
              rw [equil_apply, pow_zero, one_mul, max_eq_right hzw.le]
              exact mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hw _)).trans
            (Finset.single_le_sum hnn (mem_omegaEq_iff.mpr (by omega)))
      have hQsum_nn : 0 ≤ ∑ r ∈ omegaEq n, Q r := Finset.sum_nonneg fun r hr ↦
        (hQ r (mem_Omega_iff.mpr (by have := mem_omegaEq_iff.mp hr; omega))).le
      have hratio : levelSumRatio Q z w n ≤ smallBound n := by
        rw [levelSumRatio_def]; simp only [smallBound, hn, ↓reduceIte]
        have hmid : (max z w) ^ n * (∑ r ∈ omegaEq n, Q r) /
              ((max z w) ^ (n - 1) * min (Q (n - 1, 0)) (Q (0, n - 1))) =
            max z w * (∑ r ∈ omegaEq n, Q r) / min (Q (n - 1, 0)) (Q (0, n - 1)) := by
          rw [show (max z w) ^ n = (max z w) ^ (n - 1) * max z w by
            rw [← pow_succ, show n - 1 + 1 = n by omega]]
          field_simp [(pow_pos hmax_pos (n - 1)).ne', hmin_pos.ne']
        exact (div_le_div₀ (by positivity) hnum (mul_pos (pow_pos hmax_pos _) hmin_pos) hden).trans
          (hmid.trans_le (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmax_le_bd hQsum_nn) hmin_pos.le))
      exact hratio.trans ((le_max_right 1 _).trans
        (Finset.le_sup' (fun k ↦ max 1 (smallBound k)) (Finset.mem_range.mpr hlt)))
    · rw [one_mul]
      have habs := hM₀ n ((le_max_right 2 M₀).trans (not_lt.mp hlt)) z w hz hw hη_le hR_le
      have hhi : levelSumRatio Q z w n ≤ Real.exp (δ / 2) * mInf z w := by
        linarith [(abs_le.mp habs).2]
      exact (hhi.trans (mul_le_mul_of_nonneg_left hmInf_le (Real.exp_pos _).le)).trans_eq
        (by dsimp [q]; rw [← Real.exp_add]; congr 1; ring)
  exact sum_prod_bound_of_factor hA_ge1 hq0 hq1 hm_nn hm_fac N hp

/-! ### Reusable Extended-Real Weighted Log-Sobolev-to-$D^{N,1}$ Bridge -/

/-- Extended-real version of `sq_sqrt_psi_sub_le` valid for all $x, y \ge 0$ (including zeros):
$\mathrm{ofReal}((\sqrt{\Psi(x)} - \sqrt{\Psi(y)})^2) \le
\mathrm{logDissKernel}(x, y) \cdot \mathrm{ofReal}(l(\max(x, y)))$. -/
theorem ofReal_sq_sqrt_psi_sub_le_logDissKernel {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal ((Real.sqrt (psi x) - Real.sqrt (psi y)) ^ 2) ≤
      logDissKernel x y * ENNReal.ofReal (psiLogWeight (max x y)) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rcases hy.eq_or_lt with rfl | hy_pos
    · simp
    · rw [logDissKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hy_pos),
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (lt_irrefl 0),
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr (psiLogWeight_pos (lt_max_of_lt_right hy_pos))).ne']
      exact le_top
  · rcases hy.eq_or_lt with rfl | hy_pos
    · rw [logDissKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hx_pos),
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 (lt_irrefl 0),
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr (psiLogWeight_pos (lt_max_of_lt_left hx_pos))).ne']
      exact le_top
    · have hprod_nn : 0 ≤ (x - y) * Real.log (x / y) := by
        rcases le_or_gt y x with hyx | hxy
        · exact mul_nonneg (sub_nonneg.mpr hyx) (Real.log_nonneg ((one_le_div hy_pos).mpr hyx))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy.le)
            (Real.log_nonpos (div_pos hx_pos hy_pos).le ((div_le_one hy_pos).mpr hxy.le))
      rw [logDissKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hx_pos),
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx_pos, hy_pos⟩ h, ← ENNReal.ofReal_mul hprod_nn]
      exact ENNReal.ofReal_le_ofReal (sq_sqrt_psi_sub_le hx_pos hy_pos)

private lemma ofReal_edge_step_le {edW monW uq up C_edge L_w : ℝ} {n : ℕ}
    (hed : 0 ≤ edW) (hC : 0 ≤ C_edge) (huq : 0 ≤ uq) (hup : 0 ≤ up)
    (hEdge : edW ≤ C_edge * monW) (hLW : psiLogWeight (max uq up) ≤ ((n + 1 : ℕ) : ℝ) * L_w) :
    ENNReal.ofReal (edW * (Real.sqrt (psi uq) - Real.sqrt (psi up)) ^ 2) ≤
      ENNReal.ofReal (C_edge * L_w) *
        (ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * (ENNReal.ofReal monW * logDissKernel up uq)) := by
  rw [ENNReal.ofReal_mul hed]
  have h2 := ofReal_sq_sqrt_psi_sub_le_logDissKernel huq hup; rw [logDissKernel_symm] at h2
  calc ENNReal.ofReal edW * ENNReal.ofReal ((Real.sqrt (psi uq) - Real.sqrt (psi up)) ^ 2)
      ≤ ENNReal.ofReal (C_edge * monW) *
          (logDissKernel up uq * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * L_w)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hEdge)
          (h2.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hLW) _))
    _ = ENNReal.ofReal (C_edge * L_w) *
          (ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * (ENNReal.ofReal monW * logDissKernel up uq)) := by
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        ring

private lemma sum_V2_shift_fst (N : ℕ) (g : ℕ × ℕ → ℝ) (hg0 : ∀ s, g (0, s) = 0) :
    ∑ q ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2), g q =
      ∑ p ∈ omegaLe (N - 1), g (p.1 + 1, p.2) := by
  have hfilt : ∑ q ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2), g q =
      ∑ q ∈ ((omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2)).filter (fun q ↦ 1 ≤ q.1), g q := by
    symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with h1
    · rfl
    · rcases q with ⟨r, s⟩; obtain rfl : r = 0 := by dsimp at *; omega
      exact (hg0 s).symm
  rw [hfilt]; refine Finset.sum_bij (fun q _ ↦ (q.1 - 1, q.2)) (fun q hq ↦ ?_)
    (fun _ h₁ _ h₂ h ↦ ?_) (fun p hp ↦ ⟨(p.1 + 1, p.2), ?_, by ext <;> simp⟩) (fun q hq ↦ ?_)
  · rcases Finset.mem_filter.mp hq with ⟨hqV, _⟩
    rcases Finset.mem_filter.mp hqV with ⟨hq_om, hq2⟩; rcases mem_omegaLe_iff.mp hq_om with ⟨_, hqN⟩
    exact mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
  · rcases Finset.mem_filter.mp h₁ with ⟨_, h1⟩; rcases Finset.mem_filter.mp h₂ with ⟨_, h2⟩
    rw [Prod.ext_iff] at h ⊢; dsimp at h ⊢; omega
  · rcases mem_omegaLe_iff.mp hp with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_omegaLe_iff.mpr ⟨by omega, by omega⟩, by omega⟩, by simp⟩
  · rcases Finset.mem_filter.mp hq with ⟨_, hq1⟩; congr 1; exact Prod.ext (by omega) rfl

private lemma sum_V2_shift_snd (N : ℕ) (g : ℕ × ℕ → ℝ) (hg0 : ∀ r, g (r, 0) = 0) :
    ∑ q ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2), g q =
      ∑ p ∈ omegaLe (N - 1), g (p.1, p.2 + 1) := by
  have hswap : ∀ M (f : ℕ × ℕ → ℝ),
      ∑ q ∈ omegaLe M, f q = ∑ q ∈ omegaLe M, f q.swap := fun M f ↦
    Finset.sum_bij (fun q _ ↦ q.swap)
      (fun q hq ↦ mem_omegaLe_iff.mpr (by rcases mem_omegaLe_iff.mp hq with ⟨h1, h2⟩; dsimp; omega))
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun q hq ↦ ⟨q.swap, mem_omegaLe_iff.mpr
        (by rcases mem_omegaLe_iff.mp hq with ⟨h1, h2⟩; dsimp; omega), Prod.swap_swap q⟩)
      (fun _ _ ↦ rfl)
  rw [Finset.sum_filter, hswap N, Finset.sum_congr rfl (fun q _ ↦
    show (if 2 ≤ q.swap.1 + q.swap.2 then g q.swap else 0) =
      if 2 ≤ q.1 + q.2 then g q.swap else 0 by simp [add_comm]),
    ← Finset.sum_filter, sum_V2_shift_fst N (fun q ↦ g q.swap) (fun r ↦ hg0 r), hswap (N - 1)]
  rfl

/-- General weighted log-Sobolev-to-$D^{N,1}$ bridge for any positive reference weight $d$ and
normalized spanning-tree edge weights $e$ satisfying the edge comparison bounds
$e_{r+1,s} d_{r+1,s} \le C_{\mathrm{edge}} c_{1,0} \bar{c}_{r,s}$ and
$\dot{e}_{r,s+1} d_{r,s+1} \le C_{\mathrm{edge}} c_{0,1} \bar{c}_{r,s}$ on $\Omega_{\le N - 1}$. -/
theorem ofReal_weighted_entropy_le_dnlin
    {Q c d f : ℕ × ℕ → ℝ} {N : ℕ} {e : TreeEdge N → ℝ} {ρ σ η K C_edge q₁ : ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hQ10 : Q (1, 0) = 1) (hQ01 : Q (0, 1) = 1)
    (hq₁ : 0 < q₁) (hq₁_le : ∀ p ∈ Omega, q₁ ^ (p.1 + p.2) ≤ Q p) (hη : 0 < η)
    (hcMass : InXPlusMass ρ σ c) (hmin : η ≤ min (c (1, 0)) (c (0, 1)))
    (he : ∀ ed : TreeEdge N, 0 < e ed)
    (hsum : ∀ p ∈ omegaLe N, 2 ≤ p.1 + p.2 → er e p + es e p = 1)
    (hf : ∀ p ∈ omegaLe N, 0 < f p)
    (hf_div : ∀ p ∈ omegaLe N, 1 < p.1 + p.2 → p.1 + p.2 < N →
      delr (fun q ↦ eer e (q.1 + 1, q.2) / f (q.1 + 1, q.2)) p +
        dels (fun q ↦ ees e (q.1, q.2 + 1) / f (q.1, q.2 + 1)) p = 0)
    (hd : ∀ p ∈ omegaLe N, 0 < d p) (hK_nn : 0 ≤ K)
    (hK : ∀ p ∈ omegaLe N,
      treeExpect e (pathVertexSum (fun q ↦ 1 / (f q * d q)) p) *
        (f p * treeExpect e (subtreeVertexSum d p)) ≤ K)
    (hCedge_nn : 0 ≤ C_edge)
    (hEdgeR : ∀ p ∈ omegaLe (N - 1),
      er e (p.1 + 1, p.2) * d (p.1 + 1, p.2) ≤ C_edge * (c (1, 0) * cbar Q c p))
    (hEdgeS : ∀ p ∈ omegaLe (N - 1),
      es e (p.1, p.2 + 1) * d (p.1, p.2 + 1) ≤ C_edge * (c (0, 1) * cbar Q c p)) :
    ENNReal.ofReal (∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
        d p * psi (c p / cbar Q c p)) ≤
      ENNReal.ofReal (4 * K * C_edge * psiLogWeight (max 1 (ρ + σ) / min 1 (η * q₁))) *
        dnlin Q N c := by
  have hc1_ge : η ≤ c (1, 0) := hmin.trans (min_le_left _ _)
  have hc2_ge : η ≤ c (0, 1) := hmin.trans (min_le_right _ _)
  have hc1_pos : 0 < c (1, 0) := hη.trans_le hc1_ge
  have hc2_pos : 0 < c (0, 1) := hη.trans_le hc2_ge
  let u : ℕ × ℕ → ℝ := fun p ↦ c p / cbar Q c p
  have hu10 : u (1, 0) = 1 := by
    change c (1, 0) / cbar Q c (1, 0) = 1
    rw [cbar_apply, pow_one, pow_zero, mul_one, hQ10, mul_one, div_self hc1_pos.ne']
  have hu01 : u (0, 1) = 1 := by
    change c (0, 1) / cbar Q c (0, 1) = 1
    rw [cbar_apply, pow_zero, one_mul, pow_one, hQ01, mul_one, div_self hc2_pos.ne']
  have hhardy := hardyInequality he hf hf_div hd hK hu10 hu01
  let B : ℝ := max 1 (ρ + σ); let a : ℝ := min 1 (η * q₁)
  have ha_pos : 0 < a := lt_min zero_lt_one (mul_pos hη hq₁)
  have hu_nn : ∀ p ∈ Omega, 0 ≤ u p := fun p hp ↦ div_nonneg (hcMass.1.nonneg hp)
    (by rw [cbar_apply]; exact mul_nonneg (by positivity) (hQ p hp).le)
  have hu_bd : ∀ {m : ℕ} {p : ℕ × ℕ}, p ∈ Omega → p.1 + p.2 ≤ m → u p ≤ (B / a) ^ m := by
    intro m p hp hpm; have hp1 : 1 ≤ p.1 + p.2 := mem_Omega_iff.mp hp
    have hcp : c p ≤ B := by
      have hw := weighted_le_bdNorm hcMass.1 hp1
      rw [bdNorm_eq_add_masses hcMass.1, hcMass.2.1, hcMass.2.2] at hw
      exact ((le_mul_of_one_le_left (hcMass.1.nonneg hp) (by exact_mod_cast hp1)).trans hw).trans
        (le_max_right 1 _)
    have hcb : a ^ m ≤ cbar Q c p := by
      rw [cbar_apply]
      calc a ^ m ≤ a ^ (p.1 + p.2) := pow_le_pow_of_le_one ha_pos.le (min_le_left _ _) hpm
        _ ≤ (η * q₁) ^ (p.1 + p.2) := pow_le_pow_left₀ ha_pos.le (min_le_right _ _) _
        _ = η ^ p.1 * η ^ p.2 * q₁ ^ (p.1 + p.2) := by rw [mul_pow, pow_add]
        _ ≤ _ := mul_le_mul (mul_le_mul (pow_le_pow_left₀ hη.le hc1_ge _)
              (pow_le_pow_left₀ hη.le hc2_ge _) (by positivity) (by positivity))
            (hq₁_le p hp) (by positivity) (by positivity)
    change c p / cbar Q c p ≤ (B / a) ^ m; rw [div_pow]
    exact (div_le_div₀ (by positivity) hcp (pow_pos ha_pos m) hcb).trans
      (div_le_div_of_nonneg_right (le_self_pow₀ (le_max_left 1 _) (by omega)) (by positivity))
  have hLW : ∀ {n : ℕ} {p q : ℕ × ℕ}, p ∈ Omega → q ∈ Omega → p.1 + p.2 ≤ n + 1 →
      q.1 + q.2 ≤ n + 1 → psiLogWeight (max (u q) (u p)) ≤
        ((n + 1 : ℕ) : ℝ) * psiLogWeight (B / a) := fun {n} {p} {q} hp hq hpn hqn ↦ by
    have hn1_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    have hmax_nn : 0 ≤ max (u q) (u p) := le_max_of_le_right (hu_nn p hp)
    have hrpow : (max (u q) (u p)) ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤ B / a :=
      (Real.rpow_le_rpow hmax_nn (max_le (hu_bd hq hqn) (hu_bd hp hpn)) (by positivity)).trans_eq
        (rpow_pow_inv_self (by omega) (div_nonneg (zero_le_one.trans (le_max_left _ _)) ha_pos.le))
    exact (psiLogWeight_le_mul_rpow hmax_nn hn1_ge).trans (mul_le_mul_of_nonneg_left
      (strictMonoOn_psiLogWeight.monotoneOn (Set.mem_Ici.mpr (Real.rpow_nonneg hmax_nn _))
        (Set.mem_Ici.mpr (div_nonneg (zero_le_one.trans (le_max_left _ _)) ha_pos.le)) hrpow)
      (by positivity))
  let V₂ := (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2)
  let wfn : ℕ × ℕ → ℝ := fun q ↦ Real.sqrt (psi (u q))
  have hsplit : ∑ q ∈ V₂, d q * (eer e q * delr wfn q ^ 2 + ees e q * dels wfn q ^ 2) =
      ∑ p ∈ omegaLe (N - 1), (er e (p.1 + 1, p.2) * d (p.1 + 1, p.2) *
          (wfn (p.1 + 1, p.2) - wfn p) ^ 2 +
        es e (p.1, p.2 + 1) * d (p.1, p.2 + 1) * (wfn (p.1, p.2 + 1) - wfn p) ^ 2) := by
    rw [Finset.sum_add_distrib]
    have hrew : ∑ q ∈ V₂, d q * (eer e q * delr wfn q ^ 2 + ees e q * dels wfn q ^ 2) =
        (∑ q ∈ V₂, er e q * d q * delr wfn q ^ 2) + (∑ q ∈ V₂, es e q * d q * dels wfn q ^ 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      rcases Finset.mem_filter.mp hq with ⟨hq_om, hq2⟩
      simp only [eer_def, ees_def, hsum q hq_om hq2, one_ne_zero, ↓reduceIte, div_one]; ring
    rw [hrew, sum_V2_shift_fst N _ (fun s ↦ by simp), sum_V2_shift_snd N _ (fun r ↦ by simp)]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun p hp ↦ by
        rw [delr_succ_fst wfn (by have := (mem_omegaLe_iff.mp hp).1; omega)])
      (Finset.sum_congr rfl fun p hp ↦ by
        rw [dels_succ_snd wfn (by have := (mem_omegaLe_iff.mp hp).1; omega)])
  have hdir_le : ENNReal.ofReal (∑ q ∈ V₂,
        d q * (eer e q * delr wfn q ^ 2 + ees e q * dels wfn q ^ 2)) ≤
      ENNReal.ofReal (C_edge * psiLogWeight (B / a)) * dnlin Q N c := by
    rw [hsplit, ENNReal.ofReal_sum_of_nonneg (fun p hp ↦ by
      have hb := mem_omegaLe_iff.mp hp
      have h1 := (hd _ (mem_omegaLe_iff.mpr ⟨by omega, by omega⟩ : (p.1 + 1, p.2) ∈ omegaLe N)).le
      have h2 := (hd _ (mem_omegaLe_iff.mpr ⟨by omega, by omega⟩ : (p.1, p.2 + 1) ∈ omegaLe N)).le
      exact add_nonneg (mul_nonneg (mul_nonneg (er_nonneg he _) h1) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (es_nonneg he _) h2) (sq_nonneg _))),
      dnlin_eq_sum_cbar N hc1_pos hc2_pos hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hb := mem_omegaLe_iff.mp hp
    have hd1 := (hd _ (mem_omegaLe_iff.mpr ⟨by omega, by omega⟩ : (p.1 + 1, p.2) ∈ omegaLe N)).le
    have hd2 := (hd _ (mem_omegaLe_iff.mpr ⟨by omega, by omega⟩ : (p.1, p.2 + 1) ∈ omegaLe N)).le
    rw [ENNReal.ofReal_add (mul_nonneg (mul_nonneg (er_nonneg he _) hd1) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (es_nonneg he _) hd2) (sq_nonneg _)), mul_add, mul_add]
    exact add_le_add
      (ofReal_edge_step_le (mul_nonneg (er_nonneg he _) hd1) hCedge_nn
        (hu_nn _ (succ_fst_mem_Omega p)) (hu_nn p hb.1) (hEdgeR p hp)
        (hLW hb.1 (succ_fst_mem_Omega p) (by omega) (by omega)))
      (ofReal_edge_step_le (mul_nonneg (es_nonneg he _) hd2) hCedge_nn
        (hu_nn _ (succ_snd_mem_Omega p)) (hu_nn p hb.1) (hEdgeS p hp)
        (hLW hb.1 (succ_snd_mem_Omega p) (by omega) (by omega)))
  calc ENNReal.ofReal (∑ p ∈ V₂, d p * psi (u p))
      ≤ ENNReal.ofReal (4 * K) * ENNReal.ofReal (∑ q ∈ V₂,
          d q * (eer e q * delr wfn q ^ 2 + ees e q * dels wfn q ^ 2)) :=
        (ENNReal.ofReal_le_ofReal hhardy).trans_eq (ENNReal.ofReal_mul (by linarith))
    _ ≤ ENNReal.ofReal (4 * K) *
          (ENNReal.ofReal (C_edge * psiLogWeight (B / a)) * dnlin Q N c) :=
        mul_le_mul_right hdir_le _
    _ = ENNReal.ofReal (4 * K * C_edge * psiLogWeight (B / a)) * dnlin Q N c := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]; congr 2; ring

private lemma edge_bound_step {d_p d_q c_mon cbar_p w_ed m_val C_m η C_edge : ℝ}
    (hdp : 0 < d_p) (hdq_le : d_p ≤ cbar_p) (hcb_nn : 0 ≤ cbar_p)
    (hη : 0 < η) (hmon_ge : η ≤ c_mon) (hCm : 0 ≤ C_m) (hCm_le : C_m / η ≤ C_edge)
    (hw_le : w_ed * (d_q / d_p) ≤ m_val) (hm_le : m_val ≤ C_m) :
    w_ed * d_q ≤ C_edge * (c_mon * cbar_p) := by
  have h1 : w_ed * d_q ≤ m_val * d_p := by
    have hmul := mul_le_mul_of_nonneg_right hw_le hdp.le
    rwa [mul_assoc, div_mul_cancel₀ _ hdp.ne'] at hmul
  have h2 : C_m ≤ (C_m / η) * c_mon := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]; exact mul_le_mul_of_nonneg_left hmon_ge hCm
  have h3 : C_m * cbar_p ≤ (C_m / η) * c_mon * cbar_p := mul_le_mul_of_nonneg_right h2 hcb_nn
  have h4 : (C_m / η) * c_mon * cbar_p ≤ C_edge * (c_mon * cbar_p) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hCm_le
      (mul_nonneg (hη.trans_le hmon_ge).le hcb_nn)
  exact (h1.trans ((mul_le_mul_of_nonneg_right hm_le hdp.le).trans
    (mul_le_mul_of_nonneg_left hdq_le hCm))).trans (h3.trans h4)

private lemma low_edge_bound_step {w_ed d_q c_mon cbar_p q_ratio C_edge : ℝ}
    (hw1 : w_ed ≤ 1) (hdq_nn : 0 ≤ d_q) (hc_nn : 0 ≤ c_mon) (hcb_nn : 0 ≤ cbar_p)
    (hdq_eq : d_q = c_mon * cbar_p * q_ratio) (hq_le : q_ratio ≤ C_edge) :
    w_ed * d_q ≤ C_edge * (c_mon * cbar_p) :=
  (mul_le_mul_of_nonneg_right hw1 hdq_nn).trans
    ((by rw [one_mul, hdq_eq]; ring : 1 * d_q = q_ratio * (c_mon * cbar_p)).trans_le
      (mul_le_mul_of_nonneg_right hq_le (mul_nonneg hc_nn hcb_nn)))

/-- Turnkey log-Sobolev-to-$D^{N,1}$ estimate for any positive log-concave comparison profile $Q'$
agreeing with $Q$ on $\Omega_{\le L'}$ and dominated pointwise by $Q$ on $\Omega$, with a constant
independent of $Q'$, $c$, and $N$. -/
theorem ofReal_sum_weighted_psi_le_dnlin
    {Q Q' c : ℕ × ℕ → ℝ} {L' N : ℕ} {ρ σ η C_m C_sum q₁ : ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hQ10 : Q (1, 0) = 1) (hQ01 : Q (0, 1) = 1)
    (hq₁ : 0 < q₁) (hq₁_le : ∀ p ∈ Omega, q₁ ^ (p.1 + p.2) ≤ Q p)
    (hQ'pos : ∀ p ∈ Omega, 0 < Q' p)
    (hL' : 1 ≤ L') (hConc' : ∀ n ≥ L', IsLogConcaveLevel Q' n)
    (hEq_low : ∀ p ∈ omegaLe L', Q' p = Q p) (hLe_all : ∀ p ∈ Omega, Q' p ≤ Q p)
    (hη : 0 < η) (hcMass : InXPlusMass ρ σ c) (hmin : η ≤ min (c (1, 0)) (c (0, 1)))
    (hCm : 0 ≤ C_m) (hCsum : 0 ≤ C_sum)
    (hm_hi : ∀ n, L' < n → n ≤ N → levelSumRatio Q' (c (1, 0)) (c (0, 1)) n ≤ C_m)
    (hSum_bd : ∀ p ∈ omegaLe N,
      (∑ m ∈ Finset.Icc (p.1 + p.2) N,
        ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, levelSumRatio Q' (c (1, 0)) (c (0, 1)) n ≤ C_sum) ∧
      (∑ m ∈ Finset.Icc 2 (p.1 + p.2),
        ∏ n ∈ Finset.Icc (m + 1) (p.1 + p.2), levelSumRatio Q' (c (1, 0)) (c (0, 1)) n ≤ C_sum)) :
    let C_low := (omegaLe L').sup' ⟨(1, 0), mem_omegaLe_iff.mpr ⟨by omega, hL'⟩⟩
      (fun p ↦ max (Q (p.1 + 1, p.2) / Q p) (Q (p.1, p.2 + 1) / Q p))
    let C_edge := max C_low (C_m / η)
    let L_w := psiLogWeight (max 1 (ρ + σ) / min 1 (η * q₁))
    let K_mn := (mnEstimatesConst Q L' defaultLowEr * C_sum) ^ 2
    ENNReal.ofReal (∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
        equil Q' (c (1, 0)) (c (0, 1)) p * psi (c p / cbar Q c p)) ≤
      ENNReal.ofReal (4 * K_mn * C_edge * L_w) * dnlin Q N c := by
  intro C_low C_edge L_w K_mn
  have hc1_ge : η ≤ c (1, 0) := hmin.trans (min_le_left _ _)
  have hc2_ge : η ≤ c (0, 1) := hmin.trans (min_le_right _ _)
  have hc1_pos : 0 < c (1, 0) := hη.trans_le hc1_ge
  have hc2_pos : 0 < c (0, 1) := hη.trans_le hc2_ge
  obtain ⟨hCmn_pos, hMN⟩ := MNEstimates_with_const hL' hQ'pos hConc'
    (fun m hm2 _ ↦ defaultLowEr_bdry m hm2) (fun p hr hs _ ↦ defaultLowEr_interior hr hs)
  obtain ⟨he_pos, hsum, hSub, hPath⟩ := hMN N hc1_pos hc2_pos
  let e := concavityTreeEdgeWeight Q' L' defaultLowEr (c (1, 0)) (c (0, 1)) N
  let d := equil Q' (c (1, 0)) (c (0, 1)); let f := frsWeight e d
  have hCmn_eq := mnEstimatesConst_congr (Q₁ := Q') (Q₂ := Q) (L := L') defaultLowEr hEq_low
  have hd_pos : ∀ p ∈ omegaLe N, 0 < d p := fun p hp ↦ by
    change 0 < equil Q' (c (1, 0)) (c (0, 1)) p; rw [equil_apply]
    exact mul_pos (mul_pos (pow_pos hc1_pos _) (pow_pos hc2_pos _))
      (hQ'pos p (mem_Omega_of_mem_omegaLe hp))
  have hd_le_cbar : ∀ p ∈ Omega, d p ≤ cbar Q c p := fun p hp ↦ by
    change equil Q' (c (1, 0)) (c (0, 1)) p ≤ cbar Q c p; rw [equil_apply, cbar_apply]
    exact mul_le_mul_of_nonneg_left (hLe_all p hp) (by positivity)
  have hK_bd : ∀ p ∈ omegaLe N,
      treeExpect e (pathVertexSum (fun q ↦ 1 / (f q * d q)) p) *
        (f p * treeExpect e (subtreeVertexSum d p)) ≤ K_mn := fun p hp ↦ by
    have h1 := hSub p hp; have h2 := hPath p hp; rw [hCmn_eq] at h1 h2
    have hCmn_pos' : 0 < mnEstimatesConst Q L' defaultLowEr := hCmn_eq ▸ hCmn_pos
    have h1' : treeExpect e (subtreeVertexSum d p) / d p ≤
        mnEstimatesConst Q L' defaultLowEr * C_sum := by
      rw [div_le_iff₀ (hd_pos p hp)]
      have hmul := mul_le_mul_of_nonneg_left (hSum_bd p hp).1
        (mul_nonneg hCmn_pos'.le (hd_pos p hp).le)
      linarith [h1.trans hmul]
    have h2' := h2.trans (mul_le_mul_of_nonneg_left (hSum_bd p hp).2 hCmn_pos'.le)
    have hEsub_nn : 0 ≤ treeExpect e (subtreeVertexSum d p) :=
      Finset.sum_nonneg fun T _ ↦ mul_nonneg (treeProb_pos he_pos T).le
        (Finset.sum_nonneg fun q hq ↦ (hd_pos q (mem_treeSubtree_iff.mp hq).2.1).le)
    rw [show treeExpect e (pathVertexSum (fun q ↦ 1 / (f q * d q)) p) *
          (f p * treeExpect e (subtreeVertexSum d p)) =
        (f p * d p * treeExpect e (pathVertexSum (fun q ↦ 1 / (f q * d q)) p)) *
          (treeExpect e (subtreeVertexSum d p) / d p) by field_simp [(hd_pos p hp).ne']]
    dsimp only [K_mn]; rw [sq]
    exact mul_le_mul h2' h1' (div_nonneg hEsub_nn (hd_pos p hp).le) (mul_nonneg hCmn_pos'.le hCsum)
  have hdef_le1 : ∀ q : ℕ × ℕ, defaultLowEr q ≤ 1 ∧ 1 - defaultLowEr q ≤ 1 := fun q ↦ by
    rw [defaultLowEr_def]; split_ifs <;> norm_num
  have hcb_nn : ∀ p ∈ Omega, 0 ≤ cbar Q c p := fun p hp ↦ by
    rw [cbar_apply]; exact mul_nonneg (by positivity) (hQ p hp).le
  have hEdgeR : ∀ p ∈ omegaLe (N - 1),
      er e (p.1 + 1, p.2) * d (p.1 + 1, p.2) ≤ C_edge * (c (1, 0) * cbar Q c p) := fun p hp ↦ by
    have hb := mem_omegaLe_iff.mp hp
    have hp1 : (p.1 + 1, p.2) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
    rw [show er e (p.1 + 1, p.2) = if p.1 + 1 + p.2 ≤ L' then defaultLowEr (p.1 + 1, p.2)
        else canonicalEdgeEr Q' (c (1, 0)) (c (0, 1)) (p.1 + 1, p.2) by
      simp only [er_def, hp1, show 2 ≤ p.1 + 1 + p.2 by omega, show 1 ≤ p.1 + 1 by omega,
        ↓reduceDIte, e, concavityTreeEdgeWeight_def]; simp [inHorizEdge_def]]
    by_cases hle : p.1 + 1 + p.2 ≤ L'
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      refine low_edge_bound_step (hdef_le1 _).1 (hd_pos _ hp1).le hc1_pos.le (hcb_nn p hb.1) ?_
        (((le_max_left _ _).trans (Finset.le_sup' (f := fun q ↦
          max (Q (q.1 + 1, q.2) / Q q) (Q (q.1, q.2 + 1) / Q q))
          (mem_omegaLe_iff.mpr ⟨hb.1, by omega⟩))).trans (le_max_left _ _))
      change equil Q' (c (1, 0)) (c (0, 1)) (p.1 + 1, p.2) = _
      rw [equil_apply, hEq_low _ (mem_omegaLe_iff.mpr ⟨by omega, hle⟩), cbar_apply, pow_succ]
      field_simp [(hQ p hb.1).ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      obtain ⟨_, hes_pos, hid⟩ := (existsUnique_edge_weights_of_isLogConcaveLevel hQ'pos
        hc1_pos hc2_pos (by omega) (hConc' _ (by omega))).1.2.2 p (mem_omegaEq_iff.mpr rfl)
      have hdp := hd_pos p (mem_omegaLe_iff.mpr ⟨hb.1, by omega⟩)
      have hd2 := hd_pos (p.1, p.2 + 1) (mem_omegaLe_iff.mpr ⟨by omega, by omega⟩)
      exact edge_bound_step hdp (hd_le_cbar p hb.1) (hcb_nn p hb.1) hη hc1_ge hCm (le_max_right _ _)
        (le_of_add_le_of_nonneg_left hid.le (mul_nonneg hes_pos.le (div_nonneg hd2.le hdp.le)))
        (hm_hi _ (by omega) (by omega))
  have hEdgeS : ∀ p ∈ omegaLe (N - 1),
      es e (p.1, p.2 + 1) * d (p.1, p.2 + 1) ≤ C_edge * (c (0, 1) * cbar Q c p) := fun p hp ↦ by
    have hb := mem_omegaLe_iff.mp hp
    have hp2 : (p.1, p.2 + 1) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
    rw [show es e (p.1, p.2 + 1) = 1 - if p.1 + (p.2 + 1) ≤ L' then defaultLowEr (p.1, p.2 + 1)
        else canonicalEdgeEr Q' (c (1, 0)) (c (0, 1)) (p.1, p.2 + 1) by
      simp only [es_def, hp2, show 2 ≤ p.1 + (p.2 + 1) by omega, show 1 ≤ p.2 + 1 by omega,
        ↓reduceDIte, e, concavityTreeEdgeWeight_def]; simp [inVertEdge_def]]
    by_cases hle : p.1 + (p.2 + 1) ≤ L'
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      refine low_edge_bound_step (hdef_le1 _).2 (hd_pos _ hp2).le hc2_pos.le (hcb_nn p hb.1) ?_
        (((le_max_right _ _).trans (Finset.le_sup' (f := fun q ↦
          max (Q (q.1 + 1, q.2) / Q q) (Q (q.1, q.2 + 1) / Q q))
          (mem_omegaLe_iff.mpr ⟨hb.1, by omega⟩))).trans (le_max_left _ _))
      change equil Q' (c (1, 0)) (c (0, 1)) (p.1, p.2 + 1) = _
      rw [equil_apply, hEq_low _ (mem_omegaLe_iff.mpr ⟨by omega, hle⟩), cbar_apply, pow_succ]
      field_simp [(hQ p hb.1).ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      obtain ⟨her_pos, _, hid⟩ := (existsUnique_edge_weights_of_isLogConcaveLevel hQ'pos
        hc1_pos hc2_pos (by omega) (hConc' _ (by omega))).1.2.2 p (mem_omegaEq_iff.mpr rfl)
      have hdp := hd_pos p (mem_omegaLe_iff.mpr ⟨hb.1, by omega⟩)
      have hd1 := hd_pos (p.1 + 1, p.2) (mem_omegaLe_iff.mpr ⟨by omega, by omega⟩)
      exact edge_bound_step hdp (hd_le_cbar p hb.1) (hcb_nn p hb.1) hη hc2_ge hCm (le_max_right _ _)
        (le_of_add_le_of_nonneg_right hid.le (mul_nonneg her_pos.le (div_nonneg hd1.le hdp.le)))
        (hm_hi _ (by omega) (by omega))
  exact ofReal_weighted_entropy_le_dnlin hQ hQ10 hQ01 hq₁ hq₁_le hη hcMass hmin
    he_pos hsum (fun p hp ↦ frsWeight_pos he_pos hd_pos hp)
    (fun p hp h2 hlt ↦ frsWeight_div_eq_zero he_pos hsum hp h2 hlt)
    hd_pos (sq_nonneg _) hK_bd ((div_nonneg hCm hη.le).trans (le_max_right _ _)) hEdgeR hEdgeS

/-! ### Theorem 2.16: Subcritical Dissipation Estimate (`dissipationSubcritical`) -/

/-- **Theorem 2.16 (`dissipationSubcritical`)**: Under root bounds, monomer normalization
$Q_{1,0} = Q_{0,1} = 1$, uniform level-sum ratio convergence `HasLevelSumRatioLimit Q mInf`, and
level log-concavity for $n \ge L$, there exist $K > 0$, $\delta_2 > 0$, and $M \in \mathbb{N}$ such
that every $c \in X^+_{\rho,\sigma}$ with $m_\infty(c_{1,0}, c_{0,1}) \le e^{-\delta_3}$,
$\min(c_{1,0}, c_{0,1}) \ge \eta$, $\mathrm{tailMass}_{N+1}(c) \le \delta_2$, and
$H[c \mid \bar{c}^{z,w}] > \delta$ satisfies $D^{N,1}(c) \ge 1 / K$ for all $N \ge M$. -/
theorem dissipationSubcritical {Q : ℕ × ℕ → ℝ} {mInf : ℝ → ℝ → ℝ} {L : ℕ}
    {ρ σ z w δ δ₃ η : ℝ}
    (hRoot : HasRootBounds Q) (hQ10 : Q (1, 0) = 1) (hQ01 : Q (0, 1) = 1)
    (hm : HasLevelSumRatioLimit Q mInf)
    (hL : 1 ≤ L) (hConc : ∀ n ≥ L, IsLogConcaveLevel Q n)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hLim : IsSteadyStateLimit Q ρ σ z w)
    (hδ : 0 < δ) (hδ₃ : 0 < δ₃) (hη : 0 < η) :
    ∃ K > 0, ∃ δ₂ > 0, ∃ M : ℕ, ∀ (N : ℕ) (c : ℕ × ℕ → ℝ),
      M ≤ N → InXPlusMass ρ σ c → mInf (c (1, 0)) (c (0, 1)) ≤ Real.exp (-δ₃) →
      η ≤ min (c (1, 0)) (c (0, 1)) → tailMass (N + 1) c ≤ δ₂ →
      δ < relEntropy c (equil Q z w) → ENNReal.ofReal (1 / K) ≤ dnlin Q N c := by
  have hQ := (hasRootBounds_def.mp hRoot).1
  obtain ⟨q₁, _, hq₁, _, _, hq₁_le⟩ := hRoot.exists_geom_bounds
  obtain ⟨M, _, δ₁, _, δ₂, hδ₂, hSemicont⟩ :=
    relativeEntropySemicontinuity_le hRoot hρ hσ hLim (ε := δ / 2) (by positivity)
  obtain ⟨C_sum, hCsum_pos, hMN_bd⟩ := boundLemmaMNEstimate hRoot hm hρ hσ hδ₃ hη
  let C_low := (omegaLe L).sup' ⟨(1, 0), mem_omegaLe_iff.mpr ⟨by omega, hL⟩⟩
    (fun p ↦ max (Q (p.1 + 1, p.2) / Q p) (Q (p.1, p.2 + 1) / Q p))
  let C_edge := max C_low (C_sum / η)
  let L_w := psiLogWeight (max 1 (ρ + σ) / min 1 (η * q₁))
  let K_mn := (mnEstimatesConst Q L defaultLowEr * C_sum) ^ 2
  let C_tot := 4 * K_mn * C_edge * L_w
  have hCmn_pos : 0 < mnEstimatesConst Q L defaultLowEr :=
    (MNEstimates_with_const hL hQ hConc (fun m hm2 _ ↦ defaultLowEr_bdry m hm2)
      (fun p hr hs _ ↦ defaultLowEr_interior hr hs)).1
  have hLw_pos : 0 < L_w := psiLogWeight_pos (div_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    (lt_min one_pos (mul_pos hη hq₁)))
  have hCtot_pos : 0 < C_tot := mul_pos (mul_pos (mul_pos (by norm_num)
    (sq_pos_of_pos (mul_pos hCmn_pos hCsum_pos)))
    ((div_pos hCsum_pos hη).trans_le (le_max_right _ _))) hLw_pos
  refine ⟨2 * C_tot / δ, by positivity, δ₂, hδ₂, M, fun N c hMN hcMass hmInf_le hmin htail hH ↦ ?_⟩
  have hc1_ge : η ≤ c (1, 0) := hmin.trans (min_le_left _ _)
  have hc2_ge : η ≤ c (0, 1) := hmin.trans (min_le_right _ _)
  have hc1_pos : 0 < c (1, 0) := hη.trans_le hc1_ge
  have hc2_pos : 0 < c (0, 1) := hη.trans_le hc2_ge
  have hmax_lo : η ≤ max (c (1, 0)) (c (0, 1)) := hc1_ge.trans (le_max_left _ _)
  have hmax_hi : max (c (1, 0)) (c (0, 1)) ≤ ρ + σ :=
    max_le (by linarith [hcMass.2.1 ▸ monomer_fst_le_typeIMass hcMass.1])
      (by linarith [hcMass.2.2 ▸ monomer_snd_le_typeIIMass hcMass.1])
  obtain ⟨_, _, hH_semi⟩ := hSemicont N c hcMass hc1_pos hc2_pos htail
  have hΓ_sub : semicontGamma Q c M N δ₁ ⊆ omegaLe N := fun p hp ↦ by
    rcases mem_semicontGamma_iff.mp hp with ⟨hp_om, hleM | ⟨hleN, _⟩⟩
    · exact mem_omegaLe_iff.mpr ⟨hp_om, hleM.trans hMN⟩
    · exact mem_omegaLe_iff.mpr ⟨hp_om, hleN⟩
  have hH_le : δ / 2 ≤ ∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
      equil Q (c (1, 0)) (c (0, 1)) p * psi (c p / cbar Q c p) := by
    have h2 : relEntropyOn (semicontGamma Q c M N δ₁) c (cbar Q c) ≤
        ∑ p ∈ omegaLe N, cbar Q c p * psi (c p / cbar Q c p) := by
      rw [relEntropyOn_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hΓ_sub fun p hp _ ↦
        mul_nonneg (by
          rw [cbar_apply]
          exact mul_nonneg (by positivity) (hQ p (mem_Omega_of_mem_omegaLe hp)).le) (psi_nonneg _)
    have h3 : ∑ p ∈ omegaLe N, cbar Q c p * psi (c p / cbar Q c p) =
        ∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
          equil Q (c (1, 0)) (c (0, 1)) p * psi (c p / cbar Q c p) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hb := mem_omegaLe_iff.mp hp
      split_ifs with h2'
      · simp [equil_apply, cbar_apply]
      · rcases p with ⟨r, s⟩
        rcases (by omega : r = 1 ∧ s = 0 ∨ r = 0 ∧ s = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [show c (1, 0) / cbar Q c (1, 0) = 1 by
            rw [cbar_apply, pow_one, pow_zero, mul_one, hQ10, mul_one, div_self hc1_pos.ne'],
            psi_one, mul_zero]
        · rw [show c (0, 1) / cbar Q c (0, 1) = 1 by
            rw [cbar_apply, pow_zero, one_mul, pow_one, hQ01, mul_one, div_self hc2_pos.ne'],
            psi_one, mul_zero]
    linarith
  have hm_hi : ∀ n, L < n → n ≤ N → levelSumRatio Q (c (1, 0)) (c (0, 1)) n ≤ C_sum := by
    intro n hnL _
    have hbd := (hMN_bd hc1_pos.le hc2_pos.le hmax_lo hmax_hi hmInf_le n
      (p := (n - 1, 0)) (mem_Omega_iff.mpr (by omega))).1
    have hsing := Finset.single_le_sum (s := Finset.Icc (n - 1 + 0) n)
      (f := fun m ↦ ∏ k ∈ Finset.Icc (n - 1 + 0 + 1) m, levelSumRatio Q (c (1, 0)) (c (0, 1)) k)
      (fun m _ ↦ Finset.prod_nonneg fun k hk ↦ by
        have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [levelSumRatio_def]
        exact div_nonneg
          (Finset.sum_nonneg fun q hq ↦ equil_nonneg hQ hc1_pos.le hc2_pos.le (p := q)
            (mem_Omega_iff.mpr (by have := mem_omegaEq_iff.mp hq; omega)))
          (Finset.sum_nonneg fun q hq ↦ equil_nonneg hQ hc1_pos.le hc2_pos.le (p := q)
            (mem_Omega_iff.mpr (by have := mem_omegaEq_iff.mp hq; omega))))
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [show Finset.Icc (n - 1 + 0 + 1) n = {n} by
      ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega,
      Finset.prod_singleton] at hsing
    exact hsing.trans hbd
  have hmain : ENNReal.ofReal (δ / 2) ≤ ENNReal.ofReal C_tot * dnlin Q N c :=
    (ENNReal.ofReal_le_ofReal hH_le).trans (ofReal_sum_weighted_psi_le_dnlin (Q := Q) (Q' := Q)
      (L' := L) (N := N) hQ hQ10 hQ01 hq₁ (fun p hp ↦ (hq₁_le p hp).1) hQ hL hConc (fun _ _ ↦ rfl)
      (fun _ _ ↦ le_rfl) hη hcMass hmin hCsum_pos.le hCsum_pos.le hm_hi
      (fun p hp ↦ hMN_bd hc1_pos.le hc2_pos.le hmax_lo hmax_hi hmInf_le N
        (mem_Omega_of_mem_omegaLe hp)))
  calc ENNReal.ofReal (1 / (2 * C_tot / δ))
      = ENNReal.ofReal C_tot⁻¹ * ENNReal.ofReal (δ / 2) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hCtot_pos.le)]; congr 1
        field_simp [hCtot_pos.ne', hδ.ne']
    _ ≤ ENNReal.ofReal C_tot⁻¹ * (ENNReal.ofReal C_tot * dnlin Q N c) := mul_le_mul_right hmain _
    _ = dnlin Q N c := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hCtot_pos.le),
          inv_mul_cancel₀ hCtot_pos.ne', ENNReal.ofReal_one, one_mul]

end Papers.arxiv_2609_29891
