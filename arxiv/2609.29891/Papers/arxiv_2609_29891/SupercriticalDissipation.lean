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

public import Papers.arxiv_2609_29891.SubcriticalDissipation
public import Papers.arxiv_2609_29891.CutoffConstruction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Supercritical Level-Maximum Asymptotics and Cut-off Applicability

This module formalizes the level-maximum ratio asymptotics (`maxQuotientLimit`, Lemma 2.25),
monotonicity, positive homogeneity, and equality with $m_\infty$, uniform convergence of
$(\max_{r+s=n} \bar{c}^{z,w}_{r,s})^{1/n}$ (`maxcbarLimit`, Proposition 2.26), and verification of
the supercritical cut-off hypotheses (`supercritIsApplicable_ratio_bound` and
`supercritIsApplicable`, Proposition 2.27) from Section 2.4.3 (`Supercriticality.tex`) of Jens
Scholten, *Long Time Behaviour of the Two-Component Becker--Döring System*, `arXiv:2609.29891v2`.

## Main declarations

* `maxQuotientLimit`: convergence of $q_n(z, w)$ and $(\max_{r+s=n} \bar{c}^{z,w}_{r,s})^{1/n}$ to
  $q_\infty(z, w)$, and equality with $\limsup_{(r,s) \in \Omega} (\bar{c}^{z,w}_{r,s})^{1/(r+s)}$.
* `qInf_mono`, `qInf_smul`, `mInf_eq_qInf`: monotonicity and positive homogeneity of $q_\infty$,
  and equality $m_\infty(z, w) = q_\infty(z, w)$.
* `maxcbarLimit`: uniform relative convergence of $(\max_{r+s=n} \bar{c}^{z,w}_{r,s})^{1/n}$ to
  $q_\infty(z, w)$ on compact monomer-density annuli $\eta \le \max(z, w) \le R$.
* `supercritIsApplicable_ratio_bound`: global upper bound on $Q_{r,s} / Q_{r+1,s}$ and
  $Q_{r,s} / Q_{r,s+1}$ over $\Omega$.
* `supercritIsApplicable`: uniform verification of all assumptions of the supercritical cut-off
  lemmas for both $\hat{c}$ and $\mathring{c}$.

## Source correspondence

* Level-maximum ratio limit (`maxQuotientLimit`, Lemma 2.25): `Supercriticality.tex`,
  `lemmas/maxQuotientLimit.tex`.
* Uniform convergence of $n$-th roots (`maxcbarLimit`, Proposition 2.26): `Supercriticality.tex`,
  `propositions/maxcbarLimit.tex`, `proofs/maxcbarLimit.tex`.
* Checking cut-off assumptions (`supercritIsApplicable_ratio_bound`, `supercritIsApplicable`,
  Proposition 2.27): `Supercriticality.tex`, `propositions/supercritIsApplicable.tex`,
  `proofs/supercritIsApplicable.tex`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2609_29891

/-! ### Elementary `levelMax` and Coordinate-Swap Helpers -/

private lemma rpow_pow_inv_self {n : ℕ} {a : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a) :
    (a ^ n) ^ (1 / (n : ℝ)) = a := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hn_pos.ne', Real.rpow_one]

private lemma levelMax_tele {Q : ℕ × ℕ → ℝ} {z w : ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hmax : 0 < max z w) {M n : ℕ} (hM : 1 ≤ M) (hMn : M ≤ n) :
    levelMax Q z w n = levelMax Q z w M * ∏ k ∈ Finset.Icc (M + 1) n, levelMaxRatio Q z w k := by
  induction n, hMn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hu : Finset.Icc (M + 1) (k + 1) = insert (k + 1) (Finset.Icc (M + 1) k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu, Finset.prod_insert (by simp), ← mul_assoc, mul_comm (levelMax Q z w M), mul_assoc, ← ih,
      levelMaxRatio_def, show k + 1 - 1 = k by omega]
    exact (div_mul_cancel₀ _ (levelMax_pos hQ hmax (by omega)).ne').symm

private lemma levelMax_smul (Q : ℕ × ℕ → ℝ) {z w lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    levelMax Q (lam * z) (lam * w) n = lam ^ n * levelMax Q z w n := by
  have heq : ∀ p ∈ omegaEq n, equil Q (lam * z) (lam * w) p = lam ^ n * equil Q z w p := by
    intro p hp; have hps := mem_omegaEq_iff.mp hp
    rw [equil_apply, equil_apply, mul_pow, mul_pow, ← hps, pow_add]; ring
  refine le_antisymm ?_ ?_
  · rw [levelMax_def]; refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rw [heq p hp]
    exact mul_le_mul_of_nonneg_left (by rw [levelMax_def]; exact Finset.le_sup' (equil Q z w) hp)
      (pow_nonneg hlam n)
  · obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup' (omegaEq_nonempty n) (equil Q z w)
    rw [levelMax_def, hq_eq, ← heq q hq_mem, levelMax_def]
    exact Finset.le_sup' (equil Q (lam * z) (lam * w)) hq_mem

private lemma levelMax_eq_zero_fst {Q : ℕ × ℕ → ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p)
    {w : ℝ} (hw : 0 ≤ w) {n : ℕ} (hn : 1 ≤ n) :
    levelMax Q 0 w n = w ^ n * Q (0, n) := by
  refine le_antisymm ?_ ?_
  · rw [levelMax_def]; refine Finset.sup'_le _ _ fun p hp ↦ ?_
    have hps := mem_omegaEq_iff.mp hp
    rcases Nat.eq_zero_or_pos p.1 with hr0 | hr_pos
    · have hp_eq : p = (0, n) := Prod.ext hr0 (by omega)
      rw [hp_eq, equil_apply, pow_zero, one_mul]
    · rw [equil_apply, zero_pow hr_pos.ne', zero_mul, zero_mul]
      exact mul_nonneg (pow_nonneg hw n) (hQ (0, n) (mem_Omega_iff.mpr (by omega))).le
  · rw [levelMax_def]
    have h1 : w ^ n * Q (0, n) = equil Q 0 w (0, n) := by rw [equil_apply, pow_zero, one_mul]
    rw [h1]; exact Finset.le_sup' (equil Q 0 w) (mem_omegaEq_iff.mpr (by omega))

private lemma levelMax_swap (Q : ℕ × ℕ → ℝ) (z w : ℝ) (n : ℕ) :
    levelMax (fun p ↦ Q p.swap) w z n = levelMax Q z w n := by
  have heq : ∀ p : ℕ × ℕ, equil (fun q ↦ Q q.swap) w z p = equil Q z w p.swap := fun ⟨r, s⟩ ↦ by
    simp only [equil_apply, Prod.swap]; ring
  have hmem : ∀ {p : ℕ × ℕ}, p ∈ omegaEq n → p.swap ∈ omegaEq n := fun {p} hp ↦
    mem_omegaEq_iff.mpr (by have := mem_omegaEq_iff.mp hp; dsimp; omega)
  refine le_antisymm ?_ ?_
  · rw [levelMax_def]; refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rw [heq p, levelMax_def]; exact Finset.le_sup' (equil Q z w) (hmem hp)
  · rw [levelMax_def]; refine Finset.sup'_le _ _ fun p hp ↦ ?_
    have h1 : equil Q z w p = equil (fun q ↦ Q q.swap) w z p.swap := by
      rw [heq p.swap, Prod.swap_swap]
    rw [h1, levelMax_def]; exact Finset.le_sup' (equil (fun q ↦ Q q.swap) w z) (hmem hp)

private lemma levelMax_eq_zero_snd {Q : ℕ × ℕ → ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p)
    {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    levelMax Q z 0 n = z ^ n * Q (n, 0) := by
  have hQ' : ∀ p ∈ Omega, 0 < Q p.swap := fun p hp ↦
    hQ p.swap (mem_Omega_iff.mpr (by have := mem_Omega_iff.mp hp; dsimp; omega))
  rw [← levelMax_swap Q z 0 n, levelMax_eq_zero_fst hQ' hz hn]; rfl

private lemma equil_rMaxRight_eq_levelMax {Q : ℕ × ℕ → ℝ} {z w : ℝ} (n : ℕ) :
    equil Q z w (rMaxRight (equil Q z w) n, n - rMaxRight (equil Q z w) n) = levelMax Q z w n := by
  refine le_antisymm ?_ ?_
  · rw [levelMax_def]
    exact Finset.le_sup' (equil Q z w)
      (mem_omegaEq_iff.mpr (by have := rMaxRight_le (equil Q z w) n; omega))
  · rw [levelMax_def]; refine Finset.sup'_le _ _ fun p hp ↦ ?_
    have hps := mem_omegaEq_iff.mp hp
    have hp_eq : p = (p.1, n - p.1) := Prod.ext rfl (by omega)
    rw [hp_eq]; exact le_at_rMaxRight (equil Q z w) (by omega)

private lemma continuous_finset_sup' {α : Type*} {s : Finset α}
    (hs : s.Nonempty) {f : α → ℝ → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun t ↦ s.sup' hs (fun a ↦ f a t)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hrew : (fun t ↦ (s.cons a ha).sup' (Finset.cons_nonempty ha) (fun b ↦ f b t)) =
        fun t ↦ max (f a t) (s.sup' hs (fun b ↦ f b t)) := by
      ext t; exact Finset.sup'_cons hs (fun b ↦ f b t)
    rw [hrew]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-! ### Lemma 2.25: Level-Maximum Ratio Limit (`maxQuotientLimit`) -/

/-- **Lemma 2.25 (`maxQuotientLimit`)**: Under `HasLevelMaxRatioLimit Q qInf` and positivity of $Q$
on $\Omega$, for all $z, w \ge 0$ with $\max(z, w) > 0$, both $q_n(z, w)$ and
$(\max_{r+s=n} \bar{c}^{z,w}_{r,s})^{1/n}$ converge to $q_\infty(z, w)$, which equals
$\limsup_{(r,s) \in \Omega} (\bar{c}^{z,w}_{r,s})^{1/(r+s)}$. -/
theorem maxQuotientLimit {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hq : HasLevelMaxRatioLimit Q qInf)
    {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hmax : 0 < max z w) :
    Tendsto (fun n ↦ levelMaxRatio Q z w n) atTop (nhds (qInf z w)) ∧
    Tendsto (fun n ↦ (levelMax Q z w n) ^ (1 / (n : ℝ))) atTop (nhds (qInf z w)) ∧
    limsup (fun p : Omega ↦ (equil Q z w p.1) ^ (1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))) cofinite =
      qInf z w := by
  obtain ⟨hq_pos_all, hq_unif⟩ := hasLevelMaxRatioLimit_def.mp hq
  have hq_pos : 0 < qInf z w := hq_pos_all z w hz hw hmax
  have htend_q : Tendsto (fun n ↦ levelMaxRatio Q z w n) atTop (nhds (qInf z w)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := hq_unif (max z w) (max z w) (ε / (2 * qInf z w)) hmax hmax (by positivity)
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]; have hbd := hM n hn z w hz hw le_rfl le_rfl
    have hid : ε / (2 * qInf z w) * qInf z w = ε / 2 := by field_simp [hq_pos.ne']
    linarith
  have hpow_fac : ∀ {M n : ℕ} {c : ℝ}, 0 < c → M ≤ n →
      c ^ n * (levelMax Q z w M / c ^ M) = levelMax Q z w M * c ^ (n - M) :=
    fun {M} {n} {c} hc hMn ↦ by
    rw [show c ^ n = c ^ M * c ^ (n - M) by rw [← pow_add, Nat.add_sub_of_le hMn]]
    field_simp [(pow_pos hc M).ne']
  have htend_root : Tendsto (fun n ↦ (levelMax Q z w n) ^ (1 / (n : ℝ))) atTop
      (nhds (qInf z w)) := by
    rw [tendsto_order]; constructor
    · intro a ha
      rcases lt_or_ge a 0 with ha_neg | ha_nn
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact ha_neg.trans_le (Real.rpow_nonneg (levelMax_pos hQ hmax hn).le _)
      · set c := (a + qInf z w) / 2 with hc_def
        have hc_pos : 0 < c := by linarith
        obtain ⟨M₀, hM₀⟩ :=
          eventually_atTop.mp (htend_q.eventually (lt_mem_nhds (by linarith : c < qInf z w)))
        let M := max 1 M₀; have hM1 : 1 ≤ M := le_max_left _ _
        let C_lo := levelMax Q z w M / c ^ M
        have hClo_pos : 0 < C_lo := div_pos (levelMax_pos hQ hmax hM1) (pow_pos hc_pos M)
        have hlim_lo : Tendsto (fun n : ℕ ↦ c * C_lo ^ (1 / (n : ℝ))) atTop (nhds c) := by
          simpa only [mul_one] using (tendsto_const_rpow_inv hClo_pos).const_mul c
        filter_upwards [eventually_ge_atTop M,
          hlim_lo.eventually (lt_mem_nhds (by linarith : a < c))] with n hnM hlt
        have hn1 : 1 ≤ n := hM1.trans hnM
        have hprod : c ^ (n - M) ≤ ∏ k ∈ Finset.Icc (M + 1) n, levelMaxRatio Q z w k := by
          rw [show n - M = (Finset.Icc (M + 1) n).card by rw [Nat.card_Icc]; omega,
            ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le)
            (fun k hk ↦ (hM₀ k (by have := (Finset.mem_Icc.mp hk).1; omega)).le)
        have hM_lo : c ^ n * C_lo ≤ levelMax Q z w n := by
          rw [levelMax_tele hQ hmax hM1 hnM, hpow_fac hc_pos hnM]
          exact mul_le_mul_of_nonneg_left hprod (levelMax_pos hQ hmax hM1).le
        have hrhs : c * C_lo ^ (1 / (n : ℝ)) = (c ^ n * C_lo) ^ (1 / (n : ℝ)) := by
          rw [Real.mul_rpow (pow_nonneg hc_pos.le n) hClo_pos.le, rpow_pow_inv_self hn1 hc_pos.le]
        exact hlt.trans_le (hrhs ▸ Real.rpow_le_rpow (by positivity) hM_lo (by positivity))
    · intro b hb
      set c := (qInf z w + b) / 2 with hc_def
      have hc_pos : 0 < c := by linarith
      obtain ⟨M₀, hM₀⟩ :=
        eventually_atTop.mp (htend_q.eventually (gt_mem_nhds (by linarith : qInf z w < c)))
      let M := max 1 M₀; have hM1 : 1 ≤ M := le_max_left _ _
      let C_hi := levelMax Q z w M / c ^ M
      have hChi_pos : 0 < C_hi := div_pos (levelMax_pos hQ hmax hM1) (pow_pos hc_pos M)
      have hlim_hi : Tendsto (fun n : ℕ ↦ c * C_hi ^ (1 / (n : ℝ))) atTop (nhds c) := by
        simpa only [mul_one] using (tendsto_const_rpow_inv hChi_pos).const_mul c
      filter_upwards [eventually_ge_atTop M,
        hlim_hi.eventually (gt_mem_nhds (by linarith : c < b))] with n hnM hlt
      have hn1 : 1 ≤ n := hM1.trans hnM
      have hprod : ∏ k ∈ Finset.Icc (M + 1) n, levelMaxRatio Q z w k ≤ c ^ (n - M) := by
        rw [show n - M = (Finset.Icc (M + 1) n).card by rw [Nat.card_Icc]; omega,
          ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun k hk ↦ ?_)
          (fun k hk ↦ (hM₀ k (by have := (Finset.mem_Icc.mp hk).1; omega)).le)
        have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [levelMaxRatio_def]
        exact div_nonneg (levelMax_pos hQ hmax (by omega)).le (levelMax_pos hQ hmax (by omega)).le
      have hM_hi : levelMax Q z w n ≤ c ^ n * C_hi := by
        rw [levelMax_tele hQ hmax hM1 hnM, hpow_fac hc_pos hnM]
        exact mul_le_mul_of_nonneg_left hprod (levelMax_pos hQ hmax hM1).le
      have hrhs : (c ^ n * C_hi) ^ (1 / (n : ℝ)) = c * C_hi ^ (1 / (n : ℝ)) := by
        rw [Real.mul_rpow (pow_nonneg hc_pos.le n) hChi_pos.le, rpow_pow_inv_self hn1 hc_pos.le]
      exact ((Real.rpow_le_rpow (levelMax_pos hQ hmax hn1).le hM_hi (by positivity)).trans_eq
        hrhs).trans_lt hlt
  exact ⟨htend_q, htend_root, limsup_cofinite_equil_rpow_eq hQ hz hw htend_root⟩

/-- Monotonicity of $q_\infty(z, w)$ in both monomer densities. -/
theorem qInf_mono {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hq : HasLevelMaxRatioLimit Q qInf)
    {z₁ z₂ w₁ w₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂)
    (hmax₁ : 0 < max z₁ w₁) : qInf z₁ w₁ ≤ qInf z₂ w₂ := by
  have hmax₂ : 0 < max z₂ w₂ := hmax₁.trans_le (max_le_max hz hw)
  refine le_of_tendsto_of_tendsto (maxQuotientLimit hQ hq hz₁ hw₁ hmax₁).2.1
    (maxQuotientLimit hQ hq (hz₁.trans hz) (hw₁.trans hw) hmax₂).2.1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Real.rpow_le_rpow (levelMax_pos hQ hmax₁ hn).le ?_ (by positivity)
  rw [levelMax_def]; refine Finset.sup'_le _ _ fun p hp ↦ ?_
  have hp_om : p ∈ Omega := mem_Omega_iff.mpr (by have := mem_omegaEq_iff.mp hp; omega)
  have hle : equil Q z₁ w₁ p ≤ equil Q z₂ w₂ p := by
    rw [equil_apply, equil_apply]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hz₁ hz _)
      (pow_le_pow_left₀ hw₁ hw _) (pow_nonneg hw₁ _) (pow_nonneg (hz₁.trans hz) _)) (hQ p hp_om).le
  exact hle.trans (by rw [levelMax_def]; exact Finset.le_sup' (equil Q z₂ w₂) hp)

/-- Positive homogeneity $q_\infty(\lambda z, \lambda w) = \lambda q_\infty(z, w)$ for
$\lambda > 0$. -/
theorem qInf_smul {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hq : HasLevelMaxRatioLimit Q qInf)
    {z w lam : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hmax : 0 < max z w) (hlam : 0 < lam) :
    qInf (lam * z) (lam * w) = lam * qInf z w := by
  have hmax' : 0 < max (lam * z) (lam * w) := by
    rw [← mul_max_of_nonneg z w hlam.le]; exact mul_pos hlam hmax
  have h1 := (maxQuotientLimit hQ hq (mul_nonneg hlam.le hz) (mul_nonneg hlam.le hw) hmax').2.1
  have h2 : Tendsto (fun n : ℕ ↦ (levelMax Q (lam * z) (lam * w) n) ^ (1 / (n : ℝ))) atTop
      (nhds (lam * qInf z w)) := by
    refine ((maxQuotientLimit hQ hq hz hw hmax).2.1.const_mul lam).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [levelMax_smul Q hlam.le n,
      Real.mul_rpow (pow_nonneg hlam.le n) (levelMax_pos hQ hmax hn).le,
      rpow_pow_inv_self hn hlam.le]
  exact tendsto_nhds_unique h1 h2

/-- Equality $m_\infty(z, w) = q_\infty(z, w)$ whenever both limits exist. -/
theorem mInf_eq_qInf {Q : ℕ × ℕ → ℝ} {mInf qInf : ℝ → ℝ → ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hm : HasLevelSumRatioLimit Q mInf)
    (hq : HasLevelMaxRatioLimit Q qInf)
    {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hmax : 0 < max z w) :
    mInf z w = qInf z w :=
  tendsto_nhds_unique (mnLimit hQ hm hz hw hmax).2.1 (maxQuotientLimit hQ hq hz hw hmax).2.1

/-! ### Proposition 2.26: Uniform Convergence of $(\max_{r+s=n} \bar{c}^{z,w}_{r,s})^{1/n}$ -/

/-- **Proposition 2.26 (`maxcbarLimit`)**: Under root bounds and `HasLevelMaxRatioLimit Q qInf`,
$(\max_{r+s=n} \bar{c}^{z,w}_{r,s})^{1/n}$ converges to $q_\infty(z, w)$ with relative error
uniform over $\eta \le \max(z, w) \le R$. -/
theorem maxcbarLimit {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ}
    (hRoot : HasRootBounds Q) (hq : HasLevelMaxRatioLimit Q qInf)
    {η R ε : ℝ} (hη : 0 < η) (hR : 0 < R) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z w : ℝ, 0 ≤ z → 0 ≤ w → η ≤ max z w → max z w ≤ R →
      |(levelMax Q z w n) ^ (1 / (n : ℝ)) - qInf z w| ≤ ε * qInf z w := by
  have hQ := (hasRootBounds_def.mp hRoot).1
  obtain ⟨hq_pos_all, hq_unif⟩ := hasLevelMaxRatioLimit_def.mp hq
  let r := min (ε / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_lt1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let δ_e := min (Real.log (1 + ε) / 2) (-Real.log (1 - r) / 2)
  have hδe_pos : 0 < δ_e := lt_min (div_pos (Real.log_pos (by linarith)) two_pos)
    (div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) two_pos)
  have hexp_hi : Real.exp (2 * δ_e) ≤ 1 + ε := by
    have h1 : 2 * δ_e ≤ Real.log (1 + ε) := by
      linarith [min_le_left (Real.log (1 + ε) / 2) (-Real.log (1 - r) / 2)]
    exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (by linarith))
  have hexp_lo : 1 - ε ≤ Real.exp (-2 * δ_e) := by
    have h1 : Real.log (1 - r) ≤ -2 * δ_e := by
      linarith [min_le_right (Real.log (1 + ε) / 2) (-Real.log (1 - r) / 2)]
    exact (by linarith [min_le_left (ε / 2) (1 / 2)] : 1 - ε ≤ 1 - r).trans
      ((Real.exp_log (by linarith : 0 < 1 - r)).symm.trans_le (Real.exp_le_exp.mpr h1))
  let ε_q := min (Real.exp δ_e - 1) (1 - Real.exp (-δ_e))
  have hεq_pos : 0 < ε_q := lt_min (sub_pos.mpr (Real.one_lt_exp_iff.mpr hδe_pos))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  obtain ⟨M₀, hM₀⟩ := hq_unif η R ε_q hη hR hεq_pos
  let M := max 1 M₀; have hM1 : 1 ≤ M := le_max_left _ _
  have hq10 : 0 < qInf 1 0 := hq_pos_all 1 0 zero_le_one le_rfl (by norm_num)
  have hq01 : 0 < qInf 0 1 := hq_pos_all 0 1 le_rfl zero_le_one (by norm_num)
  have hq11 : 0 < qInf 1 1 := hq_pos_all 1 1 zero_le_one zero_le_one (by norm_num)
  let m_q := min (qInf 1 0) (qInf 0 1); have hmq_pos : 0 < m_q := lt_min hq10 hq01
  let C_hi := Real.exp (-δ_e * (M : ℝ)) * levelMax Q 1 1 M / m_q ^ M
  have hChi_pos : 0 < C_hi := div_pos (mul_pos (Real.exp_pos _)
    (levelMax_pos hQ (by norm_num : (0 : ℝ) < max 1 1) hM1)) (pow_pos hmq_pos M)
  let C_lo := Real.exp (δ_e * (M : ℝ)) * min (Q (M, 0)) (Q (0, M)) / qInf 1 1 ^ M
  have hClo_pos : 0 < C_lo := div_pos (mul_pos (Real.exp_pos _) (lt_min
    (hQ (M, 0) (mem_Omega_iff.mpr (by omega))) (hQ (0, M) (mem_Omega_iff.mpr (by omega)))))
    (pow_pos hq11 M)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_const_rpow_inv hChi_pos).eventually
    (gt_mem_nhds (Real.one_lt_exp_iff.mpr hδe_pos)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_const_rpow_inv hClo_pos).eventually
    (lt_mem_nhds (Real.exp_lt_one_iff.mpr (by linarith : -δ_e < 0))))
  refine ⟨max M (max N₁ N₂), fun n hn z w hz hw hη_le hR_le ↦ ?_⟩
  have hnM : M ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := hM1.trans hnM
  have hmax_pos : 0 < max z w := hη.trans_le hη_le
  have hq_pos : 0 < qInf z w := hq_pos_all z w hz hw hmax_pos
  have hq_lo : max z w * m_q ≤ qInf z w := by
    rcases le_or_gt w z with hwz | hzw
    · have hz_pos : 0 < z := by simpa [max_eq_left hwz] using hmax_pos
      rw [max_eq_left hwz]
      calc z * m_q ≤ z * qInf 1 0 := mul_le_mul_of_nonneg_left (min_le_left _ _) hz
        _ = qInf z 0 := by simpa [mul_one, mul_zero] using (qInf_smul hQ hq zero_le_one le_rfl
            (by norm_num) hz_pos).symm
        _ ≤ qInf z w := qInf_mono hQ hq hz le_rfl le_rfl hw (by simpa [max_eq_left hz] using hz_pos)
    · have hw_pos : 0 < w := by simpa [max_eq_right hzw.le] using hmax_pos
      rw [max_eq_right hzw.le]
      calc w * m_q ≤ w * qInf 0 1 := mul_le_mul_of_nonneg_left (min_le_right _ _) hw
        _ = qInf 0 w := by simpa [mul_one, mul_zero] using (qInf_smul hQ hq le_rfl zero_le_one
            (by norm_num) hw_pos).symm
        _ ≤ qInf z w :=
            qInf_mono hQ hq le_rfl hz hw le_rfl (by simpa [max_eq_right hw] using hw_pos)
  have hq_hi : qInf z w ≤ max z w * qInf 1 1 := by
    calc qInf z w ≤ qInf (max z w) (max z w) :=
          qInf_mono hQ hq hz (le_max_left _ _) hw (le_max_right _ _) hmax_pos
      _ = max z w * qInf 1 1 := by
            simpa [mul_one] using
              qInf_smul hQ hq zero_le_one zero_le_one (by norm_num) hmax_pos
  have hratio_bd : ∀ k ∈ Finset.Icc (M + 1) n,
      qInf z w * Real.exp (-δ_e) ≤ levelMaxRatio Q z w k ∧
      levelMaxRatio Q z w k ≤ qInf z w * Real.exp δ_e := fun k hk ↦ by
    have hkM : M₀ ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have habs := abs_le.mp (hM₀ k hkM z w hz hw hη_le hR_le)
    have h1 : ε_q * qInf z w ≤ (Real.exp δ_e - 1) * qInf z w :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hq_pos.le
    have h2 : ε_q * qInf z w ≤ (1 - Real.exp (-δ_e)) * qInf z w :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hq_pos.le
    exact ⟨by linarith, by linarith⟩
  have hcard : (Finset.Icc (M + 1) n).card = n - M := by rw [Nat.card_Icc]; omega
  rw [abs_le]; constructor
  · have hprod_lo : (qInf z w * Real.exp (-δ_e)) ^ (n - M) ≤
        ∏ k ∈ Finset.Icc (M + 1) n, levelMaxRatio Q z w k := by
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ (hratio_bd k hk).1
    have hM_lo : (max z w) ^ M * min (Q (M, 0)) (Q (0, M)) ≤ levelMax Q z w M := by
      rw [levelMax_def]
      rcases le_or_gt w z with hwz | hzw
      · rw [max_eq_left hwz]
        exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg hz M)).trans
          (by rw [show z ^ M * Q (M, 0) = equil Q z w (M, 0) by simp [equil_apply]]
              exact Finset.le_sup' (equil Q z w) (mem_omegaEq_iff.mpr (by omega)))
      · rw [max_eq_right hzw.le]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hw M)).trans
          (by rw [show w ^ M * Q (0, M) = equil Q z w (0, M) by simp [equil_apply]]
              exact Finset.le_sup' (equil Q z w) (mem_omegaEq_iff.mpr (by omega)))
    have hpow_lo : (qInf z w * Real.exp (-δ_e)) ^ n * C_lo ≤ levelMax Q z w n := by
      rw [levelMax_tele hQ hmax_pos hM1 hnM]
      have hfac : (qInf z w * Real.exp (-δ_e)) ^ n * C_lo ≤
          levelMax Q z w M * (qInf z w * Real.exp (-δ_e)) ^ (n - M) := by
        rw [show (qInf z w * Real.exp (-δ_e)) ^ n = (qInf z w * Real.exp (-δ_e)) ^ M *
            (qInf z w * Real.exp (-δ_e)) ^ (n - M) by rw [← pow_add, Nat.add_sub_of_le hnM],
          mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hexp_c : Real.exp (-δ_e) ^ M * Real.exp (δ_e * (M : ℝ)) = 1 := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; simp [mul_comm]
        have hqM : qInf z w ^ M ≤ (max z w) ^ M * qInf 1 1 ^ M := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hq_pos.le hq_hi M
        calc (qInf z w * Real.exp (-δ_e)) ^ M * C_lo
            = qInf z w ^ M * (min (Q (M, 0)) (Q (0, M)) / qInf 1 1 ^ M) := by
              dsimp [C_lo]; rw [mul_pow]
              linear_combination
                qInf z w ^ M * (min (Q (M, 0)) (Q (0, M)) / qInf 1 1 ^ M) * hexp_c
          _ ≤ ((max z w) ^ M * qInf 1 1 ^ M) * (min (Q (M, 0)) (Q (0, M)) / qInf 1 1 ^ M) :=
              mul_le_mul_of_nonneg_right hqM (div_nonneg (le_min
                (hQ (M, 0) (mem_Omega_iff.mpr (by omega))).le
                (hQ (0, M) (mem_Omega_iff.mpr (by omega))).le) (by positivity))
          _ = (max z w) ^ M * min (Q (M, 0)) (Q (0, M)) := by
              field_simp [(pow_pos hq11 M).ne']
          _ ≤ levelMax Q z w M := hM_lo
      exact hfac.trans (mul_le_mul_of_nonneg_left hprod_lo (levelMax_pos hQ hmax_pos hM1).le)
    have hr := Real.rpow_le_rpow (by positivity) hpow_lo (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [Real.mul_rpow (by positivity) hClo_pos.le, rpow_pow_inv_self hn1 (by positivity)] at hr
    have hstep : qInf z w * Real.exp (-2 * δ_e) ≤ (levelMax Q z w n) ^ (1 / (n : ℝ)) := by
      have h2 := (hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right M _).trans hn))).le
      calc qInf z w * Real.exp (-2 * δ_e)
          = qInf z w * Real.exp (-δ_e) * Real.exp (-δ_e) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ qInf z w * Real.exp (-δ_e) * C_lo ^ (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (levelMax Q z w n) ^ (1 / (n : ℝ)) := hr
    nlinarith
  · have hprod_hi : ∏ k ∈ Finset.Icc (M + 1) n, levelMaxRatio Q z w k ≤
        (qInf z w * Real.exp δ_e) ^ (n - M) := by
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) fun k hk ↦ (hratio_bd k hk).2
      have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [levelMaxRatio_def]
      exact div_nonneg (levelMax_pos hQ hmax_pos (by omega)).le
        (levelMax_pos hQ hmax_pos (by omega)).le
    have hM_hi : levelMax Q z w M ≤ (max z w) ^ M * levelMax Q 1 1 M := by
      rw [levelMax_def]; refine Finset.sup'_le _ _ fun p hp ↦ ?_
      have hps := mem_omegaEq_iff.mp hp
      have h1 : equil Q z w p ≤ (max z w) ^ M * equil Q 1 1 p := by
        rw [equil_apply, equil_apply, one_pow, one_pow, one_mul, one_mul, ← hps, pow_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hz (le_max_left _ _) _)
          (pow_le_pow_left₀ hw (le_max_right _ _) _) (pow_nonneg hw _) (pow_nonneg hmax_pos.le _))
          (hQ p (mem_Omega_iff.mpr (by omega))).le
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by rw [levelMax_def]; exact Finset.le_sup' (equil Q 1 1) hp) (pow_nonneg hmax_pos.le M))
    have hpow_hi : levelMax Q z w n ≤ (qInf z w * Real.exp δ_e) ^ n * C_hi := by
      rw [levelMax_tele hQ hmax_pos hM1 hnM]
      refine (mul_le_mul_of_nonneg_left hprod_hi (levelMax_pos hQ hmax_pos hM1).le).trans ?_
      rw [show (qInf z w * Real.exp δ_e) ^ n = (qInf z w * Real.exp δ_e) ^ M *
          (qInf z w * Real.exp δ_e) ^ (n - M) by rw [← pow_add, Nat.add_sub_of_le hnM],
        mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hexp_c : Real.exp δ_e ^ M * Real.exp (-δ_e * (M : ℝ)) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        have hzero : (M : ℝ) * δ_e + -δ_e * (M : ℝ) = 0 := by ring
        rw [hzero, Real.exp_zero]
      have hqM : (max z w) ^ M * m_q ^ M ≤ qInf z w ^ M := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hq_lo M
      calc levelMax Q z w M
          ≤ (max z w) ^ M * levelMax Q 1 1 M := hM_hi
        _ = ((max z w) ^ M * m_q ^ M) * (levelMax Q 1 1 M / m_q ^ M) := by
            field_simp [(pow_pos hmq_pos M).ne']
        _ ≤ qInf z w ^ M * (levelMax Q 1 1 M / m_q ^ M) :=
            mul_le_mul_of_nonneg_right hqM (div_nonneg
              (levelMax_pos hQ (by norm_num : (0 : ℝ) < max 1 1) hM1).le (by positivity))
        _ = (qInf z w * Real.exp δ_e) ^ M * C_hi := by
            dsimp [C_hi]; rw [mul_pow]
            linear_combination -(qInf z w ^ M * (levelMax Q 1 1 M / m_q ^ M)) * hexp_c
    have hr := Real.rpow_le_rpow (levelMax_pos hQ hmax_pos hn1).le hpow_hi
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [Real.mul_rpow (by positivity) hChi_pos.le, rpow_pow_inv_self hn1 (by positivity)] at hr
    have hstep : (levelMax Q z w n) ^ (1 / (n : ℝ)) ≤ qInf z w * Real.exp (2 * δ_e) := by
      have h1 := (hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right M _).trans hn))).le
      calc (levelMax Q z w n) ^ (1 / (n : ℝ))
          ≤ qInf z w * Real.exp δ_e * C_hi ^ (1 / (n : ℝ)) := hr
        _ ≤ qInf z w * Real.exp δ_e * Real.exp δ_e := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = qInf z w * Real.exp (2 * δ_e) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    nlinarith

/-! ### Proposition 2.27: Verification of Cut-off Assumptions (`supercritIsApplicable`) -/

/-- **Proposition 2.27 (Part 1)**: Under root bounds, level log-concavity for $n \ge L$, and
`HasLevelMaxRatioLimit Q qInf`, the adjacent coefficient ratios $Q_{r,s} / Q_{r+1,s}$ and
$Q_{r,s} / Q_{r,s+1}$ are uniformly bounded over $\Omega$. -/
theorem supercritIsApplicable_ratio_bound {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ} {L : ℕ}
    (hRoot : HasRootBounds Q) (hL : 1 ≤ L) (hConc : ∀ n ≥ L, IsLogConcaveLevel Q n)
    (hq : HasLevelMaxRatioLimit Q qInf) :
    ∃ C > 0, ∀ p ∈ Omega, Q p / Q (p.1 + 1, p.2) ≤ C ∧ Q p / Q (p.1, p.2 + 1) ≤ C := by
  have hQ := (hasRootBounds_def.mp hRoot).1
  obtain ⟨hq_pos_all, _⟩ := hasLevelMaxRatioLimit_def.mp hq
  have hq10 : 0 < qInf 1 0 := hq_pos_all 1 0 zero_le_one le_rfl (by norm_num)
  have hq01 : 0 < qInf 0 1 := hq_pos_all 0 1 le_rfl zero_le_one (by norm_num)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((maxQuotientLimit hQ hq zero_le_one le_rfl
    (by norm_num)).1.eventually (lt_mem_nhds (by linarith : qInf 1 0 / 2 < qInf 1 0)))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((maxQuotientLimit hQ hq le_rfl zero_le_one
    (by norm_num)).1.eventually (lt_mem_nhds (by linarith : qInf 0 1 / 2 < qInf 0 1)))
  let M := max L (max M₁ M₂)
  let C_low := (omegaLe M).sup' ⟨(1, 0), mem_omegaLe_iff.mpr ⟨by omega, by omega⟩⟩
    (fun p ↦ max (Q p / Q (p.1 + 1, p.2)) (Q p / Q (p.1, p.2 + 1)))
  let C := max C_low (max (2 / qInf 1 0) (2 / qInf 0 1))
  refine ⟨C, (div_pos two_pos hq10).trans_le ((le_max_left _ _).trans (le_max_right _ _)),
    fun p hp ↦ ?_⟩
  by_cases hle : p.1 + p.2 ≤ M
  · have hmem : p ∈ omegaLe M := mem_omegaLe_iff.mpr ⟨hp, hle⟩
    have hsup := Finset.le_sup' (f := fun q ↦ max (Q q / Q (q.1 + 1, q.2))
      (Q q / Q (q.1, q.2 + 1))) hmem
    exact ⟨((le_max_left _ _).trans hsup).trans (le_max_left _ _),
      ((le_max_right _ _).trans hsup).trans (le_max_left _ _)⟩
  · have hn : M < p.1 + p.2 := not_le.mp hle
    let n := p.1 + p.2
    have hQp := hQ p hp
    have hQp1 := hQ (p.1 + 1, p.2) (succ_fst_mem_Omega p)
    have hQp2 := hQ (p.1, p.2 + 1) (succ_snd_mem_Omega p)
    constructor
    · have hq_n : qInf 1 0 / 2 ≤ Q (n + 1, 0) / Q (n, 0) := by
        have h1 := (hM₁ (n + 1) (by omega)).le
        rw [levelMaxRatio_def, show n + 1 - 1 = n by omega,
          levelMax_eq_zero_snd hQ zero_le_one (by omega),
          levelMax_eq_zero_snd hQ zero_le_one (by omega), one_pow, one_pow, one_mul, one_mul] at h1
        exact h1
      have hcmp : Q (n + 1, 0) / Q (n, 0) ≤ Q (p.1 + 1, p.2) / Q p := by
        rcases eq_or_lt_of_le (show p.1 ≤ n by omega) with heq | hlt
        · have hp_eq : p = (n, 0) := Prod.ext heq (by omega)
          rw [hp_eq]
        · have hlc := (isLogConcaveLevel_def.mp (hConc n (by omega))).2 p.1 n hlt le_rfl
          rw [Nat.sub_self, show n - p.1 = p.2 by omega] at hlc
          exact (div_le_div_iff₀ (hQ (n, 0) (mem_Omega_iff.mpr (by omega))) hQp).mpr (by linarith)
      have hinv : Q p / Q (p.1 + 1, p.2) ≤ 2 / qInf 1 0 := by
        have hstep : qInf 1 0 / 2 ≤ Q (p.1 + 1, p.2) / Q p := hq_n.trans hcmp
        rw [div_le_div_iff₀ hQp1 hq10]; rw [div_le_div_iff₀ two_pos hQp] at hstep; linarith
      exact hinv.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hq_n : qInf 0 1 / 2 ≤ Q (0, n + 1) / Q (0, n) := by
        have h1 := (hM₂ (n + 1) (by omega)).le
        rw [levelMaxRatio_def, show n + 1 - 1 = n by omega,
          levelMax_eq_zero_fst hQ zero_le_one (by omega),
          levelMax_eq_zero_fst hQ zero_le_one (by omega), one_pow, one_pow, one_mul, one_mul] at h1
        exact h1
      have hcmp : Q (0, n + 1) / Q (0, n) ≤ Q (p.1, p.2 + 1) / Q p := by
        rcases Nat.eq_zero_or_pos p.1 with hr0 | hlt
        · have hp_eq : p = (0, n) := Prod.ext hr0 (by omega)
          rw [hp_eq]
        · have hlc := (isLogConcaveLevel_def.mp (hConc n (by omega))).1 0 p.1 hlt (by omega)
          rw [Nat.sub_zero, Nat.sub_zero, show n - p.1 = p.2 by omega,
            show n + 1 - p.1 = p.2 + 1 by omega] at hlc
          exact (div_le_div_iff₀ (hQ (0, n) (mem_Omega_iff.mpr (by omega))) hQp).mpr (by linarith)
      have hinv : Q p / Q (p.1, p.2 + 1) ≤ 2 / qInf 0 1 := by
        have hstep : qInf 0 1 / 2 ≤ Q (p.1, p.2 + 1) / Q p := hq_n.trans hcmp
        rw [div_le_div_iff₀ hQp2 hq01]; rw [div_le_div_iff₀ two_pos hQp] at hstep; linarith
      exact hinv.trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma tendsto_floor_div_log {c A : ℝ} (hc : 0 < c) (hA : 2 ≤ A) :
    Tendsto (fun n : ℕ ↦ Nat.floor (c * (n : ℝ) / Real.log (A * (n : ℝ))) - 1) atTop atTop := by
  have hA_pos : 0 < A := by linarith
  have hreal : Tendsto (fun n : ℕ ↦ c * (n : ℝ) / Real.log (A * (n : ℝ))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (div_pos hc (mul_pos two_pos (Real.sqrt_pos.mpr hA_pos))))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hAn_gt1 : 1 < A * (n : ℝ) := by nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have hlog_pos : 0 < Real.log (A * (n : ℝ)) := Real.log_pos hAn_gt1
    have hlog_le : Real.log (A * (n : ℝ)) ≤ 2 * Real.sqrt A * Real.sqrt (n : ℝ) := by
      have hsq : Real.log (A * (n : ℝ)) = 2 * Real.log (Real.sqrt (A * (n : ℝ))) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (mul_pos hA_pos hn_pos))
      rw [Real.sqrt_mul hA_pos.le] at h1 hsq; linarith
    calc c / (2 * Real.sqrt A) * Real.sqrt (n : ℝ)
        = c * (n : ℝ) / (2 * Real.sqrt A * Real.sqrt (n : ℝ)) := by
          have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          have hneA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
          field_simp [hne, hneA]
          rw [Real.sq_sqrt hn_pos.le]
      _ ≤ c * (n : ℝ) / Real.log (A * (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
  rw [Filter.tendsto_atTop]; intro B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hreal.eventually_ge_atTop ((B + 1 : ℕ) : ℝ))
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
    have hfl : B + 1 ≤ Nat.floor (c * (n : ℝ) / Real.log (A * (n : ℝ))) := Nat.le_floor (hN n hn)
    omega⟩

private theorem supercritIsApplicable_core {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ} {L : ℕ}
    {lam mu η δ₁ ρ σ : ℝ}
    (hRoot : HasRootBounds Q) (hL : 1 ≤ L) (hConc : ∀ n ≥ L, IsLogConcaveLevel Q n)
    (hq : HasLevelMaxRatioLimit Q qInf) (hComb : HasBoundaryCombBounds Q lam mu)
    (hη : 0 < η) (hδ₁ : 0 < δ₁) (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ M : ℕ, max 2 L ≤ M ∧ ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧
      ∀ z w : ℝ, η ≤ z → η ≤ w → z ≤ ρ → w ≤ σ →
        Real.exp (-(δ₁ / 2)) ≤ qInf z w → qInf 0 w ≤ Real.exp (-(3 / 4 * δ₁)) →
        (∀ n ≥ M, HasSuperThreshold (equil Q z w) δ₁ n) ∧
        (∀ n > M, 0 < rStarLower (equil Q z w) δ₁ n →
          Real.exp (-δ₁) ≤
            equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n) /
              equil Q z w (rStarLower (equil Q z w) δ₁ n - 1,
                n - rStarLower (equil Q z w) δ₁ n)) ∧
        (∀ n ≥ M,
          equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n + 1) /
            equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n) ≤
              Real.exp (-(δ₁ / 4))) ∧
        (∀ n ≥ M,
          (g n : ℤ) ≤
            (rMaxRight (equil Q z w) n : ℤ) - (rStarLower (equil Q z w) δ₁ n : ℤ)) := by
  have hQ := (hasRootBounds_def.mp hRoot).1
  obtain ⟨hq_pos_all, hq_unif⟩ := hasLevelMaxRatioLimit_def.mp hq
  obtain ⟨hlam, _, hCombB⟩ := hasBoundaryCombBounds_def.mp hComb
  obtain ⟨C_Q, hCQ_pos, hCQ⟩ := supercritIsApplicable_ratio_bound hRoot hL hConc hq
  let R := ρ + σ; have hR : 0 < R := by positivity
  obtain ⟨M₁, hM₁⟩ := maxcbarLimit hRoot hq hη hR
    (ε := 1 - Real.exp (-(δ₁ / 16))) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  obtain ⟨M₂, hM₂⟩ := maxcbarLimit hRoot hq hη hR
    (ε := Real.exp (δ₁ / 16) - 1) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  obtain ⟨M₃, hM₃⟩ := maxcbarLimit hRoot hq hη hR
    (ε := 1 - Real.exp (-(δ₁ / 4))) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  obtain ⟨M₄, hM₄⟩ := hq_unif η R (1 - Real.exp (-(δ₁ / 2))) hη hR
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  obtain ⟨M₅, hM₅⟩ := hq_unif η R (Real.exp (δ₁ / 4) - 1) hη hR
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  let M := max (max 2 L) (max (max M₁ M₂) (max M₃ (max M₄ M₅)))
  let A : ℝ := max 2 (C_Q * lam * ρ / η)
  let g : ℕ → ℕ := fun n ↦ Nat.floor ((δ₁ / 8) * (n : ℝ) / Real.log (A * (n : ℝ))) - 1
  refine ⟨M, le_max_left _ _, g, tendsto_floor_div_log (by positivity) (le_max_left _ _),
    fun z w hzη hwη hzρ hwσ hq_hi hq0_lo ↦ ?_⟩
  have hz_pos : 0 < z := hη.trans_le hzη
  have hw_pos : 0 < w := hη.trans_le hwη
  have hmax_lo : η ≤ max z w := hzη.trans (le_max_left _ _)
  have hmax_hi : max z w ≤ R := max_le (by linarith) (by linarith)
  have hcb_pos : ∀ p ∈ Omega, 0 < equil Q z w p := fun p hp ↦ by
    rw [equil_apply]; exact mul_pos (mul_pos (pow_pos hz_pos _) (pow_pos hw_pos _)) (hQ p hp)
  have hmax_ge_916 : ∀ n ≥ M,
      Real.exp (-(9 / 16 * δ₁) * (n : ℝ)) ≤ levelMax Q z w n := fun n hn ↦ by
    have hn1 : 1 ≤ n := by omega
    have habs := abs_le.mp (hM₁ n (by omega) z w hz_pos.le hw_pos.le hmax_lo hmax_hi)
    have h1 : Real.exp (-(9 / 16 * δ₁)) ≤ (levelMax Q z w n) ^ (1 / (n : ℝ)) := by
      have hq_step : Real.exp (-(δ₁ / 16)) * qInf z w ≤ (levelMax Q z w n) ^ (1 / (n : ℝ)) := by
        linarith
      calc Real.exp (-(9 / 16 * δ₁)) = Real.exp (-(δ₁ / 16)) * Real.exp (-(δ₁ / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(δ₁ / 16)) * qInf z w := mul_le_mul_of_nonneg_left hq_hi (Real.exp_pos _).le
        _ ≤ (levelMax Q z w n) ^ (1 / (n : ℝ)) := hq_step
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
    have hL_eq : Real.exp (-(9 / 16 * δ₁)) ^ n = Real.exp (-(9 / 16 * δ₁) * (n : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hR_eq : ((levelMax Q z w n) ^ (1 / (n : ℝ))) ^ n = levelMax Q z w n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (levelMax_pos hQ (hη.trans_le hmax_lo) hn1).le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    rwa [hL_eq, hR_eq] at hpow
  have hSuper : ∀ n ≥ M, HasSuperThreshold (equil Q z w) δ₁ n := fun n hn ↦ by
    refine ⟨rMaxRight (equil Q z w) n, rMaxRight_le _ n, ?_⟩
    rw [equil_rMaxRight_eq_levelMax]
    exact (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans (hmax_ge_916 n hn)
  have hGrowth : ∀ n > M, 0 < rStarLower (equil Q z w) δ₁ n →
      Real.exp (-δ₁) ≤
        equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n) /
          equil Q z w (rStarLower (equil Q z w) δ₁ n - 1,
            n - rStarLower (equil Q z w) δ₁ n) := fun n hn hr_pos ↦ by
    let rS := rStarLower (equil Q z w) δ₁ n; let rM := rMaxRight (equil Q z w) n
    have hrS_le : rS ≤ rM := rStarLower_le_rMaxRight (hSuper n hn.le)
    have hrM_le : rM ≤ n := rMaxRight_le _ n
    have hq_ge : Real.exp (-δ₁) ≤ levelMaxRatio Q z w n := by
      have habs := abs_le.mp (hM₄ n (by omega) z w hz_pos.le hw_pos.le hmax_lo hmax_hi)
      calc Real.exp (-δ₁) = Real.exp (-(δ₁ / 2)) * Real.exp (-(δ₁ / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(δ₁ / 2)) * qInf z w := mul_le_mul_of_nonneg_left hq_hi (Real.exp_pos _).le
        _ ≤ levelMaxRatio Q z w n := by linarith
    have hrm_ge : levelMaxRatio Q z w n ≤
        equil Q z w (rM, n - rM) / equil Q z w (rM - 1, n - rM) := by
      rw [levelMaxRatio_def, equil_rMaxRight_eq_levelMax]
      refine div_le_div_of_nonneg_left (levelMax_pos hQ (hη.trans_le hmax_lo) (by omega)).le
        (hcb_pos _ (mem_Omega_iff.mpr (by omega))) ?_
      rw [levelMax_def]; exact Finset.le_sup' (equil Q z w) (mem_omegaEq_iff.mpr (by omega))
    have hcmp : equil Q z w (rM, n - rM) / equil Q z w (rM - 1, n - rM) ≤
        equil Q z w (rS, n - rS) / equil Q z w (rS - 1, n - rS) := by
      rcases eq_or_lt_of_le hrS_le with heq | hlt
      · rw [heq]
      · have hlc := (isLogConcaveLevel_def.mp
          ((isLogConcaveLevel_equil_iff hz_pos hw_pos).mpr (hConc (n - 1) (by omega)))).2
          (rS - 1) (rM - 1) (by omega) (by omega)
        rw [show rM - 1 + 1 = rM by omega, show n - 1 - (rM - 1) = n - rM by omega,
          show n - 1 - (rS - 1) = n - rS by omega, show rS - 1 + 1 = rS by omega] at hlc
        exact (div_le_div_iff₀ (hcb_pos _ (mem_Omega_iff.mpr (by omega)))
          (hcb_pos _ (mem_Omega_iff.mpr (by omega)))).mpr (by linarith)
    exact (hq_ge.trans hrm_ge).trans hcmp
  have hSmall : ∀ n ≥ M,
      equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n + 1) /
        equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n) ≤
          Real.exp (-(δ₁ / 4)) := fun n hn ↦ by
    let rS := rStarLower (equil Q z w) δ₁ n
    rcases Nat.eq_zero_or_pos rS with hr0 | hr_pos
    · have hrew : equil Q z w (rS, n - rS + 1) / equil Q z w (rS, n - rS) =
          levelMaxRatio Q 0 w (n + 1) := by
        rw [hr0, Nat.sub_zero, levelMaxRatio_def, show n + 1 - 1 = n by omega,
          levelMax_eq_zero_fst hQ hw_pos.le (by omega),
          levelMax_eq_zero_fst hQ hw_pos.le (by omega), equil_apply, equil_apply,
          pow_zero, one_mul, one_mul]
      rw [hrew]
      have hmax0_lo : η ≤ max 0 w := hwη.trans (le_max_right _ _)
      have hmax0_hi : max 0 w ≤ R := max_le hR.le (by linarith)
      have habs := abs_le.mp (hM₅ (n + 1) (by omega) 0 w le_rfl hw_pos.le hmax0_lo hmax0_hi)
      calc levelMaxRatio Q 0 w (n + 1)
          ≤ Real.exp (δ₁ / 4) * qInf 0 w := by linarith
        _ ≤ Real.exp (δ₁ / 4) * Real.exp (-(3 / 4 * δ₁)) :=
            mul_le_mul_of_nonneg_left hq0_lo (Real.exp_pos _).le
        _ ≤ Real.exp (-(δ₁ / 4)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    · let f : ℝ → ℝ := fun t ↦ levelMax Q (t * z) w n
      have hf_cont : Continuous f := by
        refine continuous_finset_sup' (omegaEq_nonempty n) fun p _ ↦ ?_
        have h1 : (fun t : ℝ ↦ equil Q (t * z) w p) =
            fun t ↦ (t * z) ^ p.1 * w ^ p.2 * Q p := by ext t; rw [equil_apply]
        rw [h1]; exact (((continuous_id.mul continuous_const).pow p.1).mul continuous_const).mul
          continuous_const
      have hf0 : f 0 < Real.exp (-δ₁ * (n : ℝ)) := by
        have hlt := lt_exp_of_lt_rStarLower (d := equil Q z w) (δ₁ := δ₁) (n := n) hr_pos
        rw [Nat.sub_zero, equil_apply, pow_zero, one_mul] at hlt
        simpa [f, zero_mul, levelMax_eq_zero_fst hQ hw_pos.le (show 1 ≤ n by omega)] using hlt
      have hf1 : Real.exp (-δ₁ * (n : ℝ)) ≤ f 1 := by
        simpa [f, one_mul] using (Real.exp_le_exp.mpr
          (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans (hmax_ge_916 n hn)
      obtain ⟨ε, ⟨hε0, hε1⟩, hε_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
        hf_cont.continuousOn ⟨hf0.le, hf1⟩
      have hε_pos : 0 < ε := lt_of_le_of_ne hε0 fun h0 ↦ by rw [← h0] at hε_eq; linarith
      let rT := rMaxRight (equil Q (ε * z) w) n
      have hrT_le : rT ≤ n := rMaxRight_le _ n
      have hrT_eq : equil Q (ε * z) w (rT, n - rT) = Real.exp (-δ₁ * (n : ℝ)) := by
        rw [equil_rMaxRight_eq_levelMax]; exact hε_eq
      have hrS_le_rT : rS ≤ rT := by
        refine (rStarLower_spec (hSuper n hn)).2.2 rT hrT_le ?_
        rw [← hrT_eq, equil_apply, equil_apply, mul_pow]
        have hεp : ε ^ rT ≤ 1 := pow_le_one₀ hε0 hε1
        have hnn : 0 ≤ z ^ rT * w ^ (n - rT) * Q (rT, n - rT) :=
          mul_nonneg (by positivity) (hQ _ (mem_Omega_iff.mpr (by omega))).le
        calc ε ^ rT * z ^ rT * w ^ (n - rT) * Q (rT, n - rT)
            = ε ^ rT * (z ^ rT * w ^ (n - rT) * Q (rT, n - rT)) := by ring
          _ ≤ 1 * (z ^ rT * w ^ (n - rT) * Q (rT, n - rT)) := mul_le_mul_of_nonneg_right hεp hnn
          _ = _ := one_mul _
      have hstep1 : equil Q z w (rS, n - rS + 1) / equil Q z w (rS, n - rS) ≤
          equil Q z w (rT, n - rT + 1) / equil Q z w (rT, n - rT) := by
        rcases eq_or_lt_of_le hrS_le_rT with heq | hlt
        · rw [heq]
        · have hlc := (isLogConcaveLevel_def.mp
            ((isLogConcaveLevel_equil_iff hz_pos hw_pos).mpr (hConc n (by omega)))).1
            rS rT hlt hrT_le
          rw [show n + 1 - rS = n - rS + 1 by omega, show n + 1 - rT = n - rT + 1 by omega] at hlc
          exact (div_le_div_iff₀ (hcb_pos _ (mem_Omega_iff.mpr (by omega)))
            (hcb_pos _ (mem_Omega_iff.mpr (by omega)))).mpr (by linarith)
      have hstep2 : equil Q z w (rT, n - rT + 1) / equil Q z w (rT, n - rT) ≤
          levelMaxRatio Q (ε * z) w (n + 1) := by
        have hcancel : equil Q z w (rT, n - rT + 1) / equil Q z w (rT, n - rT) =
            equil Q (ε * z) w (rT, n - rT + 1) / equil Q (ε * z) w (rT, n - rT) := by
          simp only [equil_apply, mul_pow]
          field_simp [hz_pos.ne', hw_pos.ne', hε_pos.ne',
            (hQ (rT, n - rT) (mem_Omega_iff.mpr (by omega))).ne']
        rw [hcancel, levelMaxRatio_def, show n + 1 - 1 = n by omega,
          ← equil_rMaxRight_eq_levelMax (Q := Q) (z := ε * z) (w := w) n]
        refine div_le_div_of_nonneg_right ?_ (by rw [hrT_eq]; positivity)
        rw [levelMax_def]; exact Finset.le_sup' (equil Q (ε * z) w) (mem_omegaEq_iff.mpr (by omega))
      have hmaxε_lo : η ≤ max (ε * z) w := hwη.trans (le_max_right _ _)
      have hmaxε_hi : max (ε * z) w ≤ R :=
        max_le ((mul_le_of_le_one_left hz_pos.le hε1).trans (by linarith)) (by linarith)
      have habs5 := abs_le.mp (hM₅ (n + 1) (by omega) (ε * z) w (by positivity) hw_pos.le
        hmaxε_lo hmaxε_hi)
      have habs3 := abs_le.mp (hM₃ n (by omega) (ε * z) w (by positivity) hw_pos.le
        hmaxε_lo hmaxε_hi)
      have hrootε : (levelMax Q (ε * z) w n) ^ (1 / (n : ℝ)) = Real.exp (-δ₁) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        change f ε ^ (1 / (n : ℝ)) = _
        rw [hε_eq, ← Real.exp_mul]; congr 1; field_simp [hn_pos.ne']
      have hqε_le : qInf (ε * z) w ≤ Real.exp (-(3 / 4 * δ₁)) := by
        have h1 : Real.exp (-(δ₁ / 4)) * qInf (ε * z) w ≤ Real.exp (-δ₁) := by linarith [hrootε]
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (δ₁ / 4)).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
          ← Real.exp_add] at h2
        exact h2.trans_eq (by congr 1; ring)
      calc equil Q z w (rS, n - rS + 1) / equil Q z w (rS, n - rS)
          ≤ levelMaxRatio Q (ε * z) w (n + 1) := hstep1.trans hstep2
        _ ≤ Real.exp (δ₁ / 4) * qInf (ε * z) w := by linarith
        _ ≤ Real.exp (δ₁ / 4) * Real.exp (-(3 / 4 * δ₁)) :=
            mul_le_mul_of_nonneg_left hqε_le (Real.exp_pos _).le
        _ ≤ Real.exp (-(δ₁ / 4)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hWidth : ∀ n ≥ M,
      (g n : ℤ) ≤ (rMaxRight (equil Q z w) n : ℤ) - (rStarLower (equil Q z w) δ₁ n : ℤ) := by
    intro n hn
    have hstep_diag : ∀ a b : ℕ, a ≤ b → b ≤ n →
        equil Q z w (b, n - b) ≤ (A * (n : ℝ)) ^ (b - a) * equil Q z w (a, n - a) := by
      intro a b hab hbn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [Nat.add_sub_cancel_left]
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : a + k < n := by omega
        have hratio : equil Q z w (a + k + 1, n - (a + k + 1)) /
            equil Q z w (a + k, n - (a + k)) ≤ A * (n : ℝ) := by
          let q := (a + k, n - (a + k + 1))
          have hq_om : q ∈ Omega := mem_Omega_iff.mpr (by dsimp [q]; omega)
          have hcb := (hCombB q hq_om).1
          have hq_sum : q.1 + q.2 + 1 = n := by dsimp [q]; omega
          have hQ1 : Q (q.1 + 1, q.2) / Q q ≤ lam * (n : ℝ) := by
            have h1 : (1 : ℝ) ≤ ((q.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q.1 + 1)
            have h2 : (1 / lam) * (1 / (n : ℝ)) ≤ Q q / Q (q.1 + 1, q.2) := by
              rw [← hq_sum]
              exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity))
                (by positivity)).trans (by simpa [mul_div_assoc] using hcb)
            have hQ1_pos := hQ (q.1 + 1, q.2) (succ_fst_mem_Omega q)
            have hQq_pos := hQ q hq_om
            rw [div_le_iff₀ hQq_pos]
            have h3 := (le_div_iff₀ hQ1_pos).mp h2
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hlam hn_pos).le
            have hsimp : lam * (n : ℝ) * (1 / lam * (1 / (n : ℝ)) * Q (q.1 + 1, q.2)) =
                Q (q.1 + 1, q.2) := by field_simp [hlam.ne', hn_pos.ne']
            linarith
          have hQ2 : Q q / Q (q.1, q.2 + 1) ≤ C_Q := (hCQ q hq_om).2
          have hQprod : Q (a + k + 1, n - (a + k + 1)) / Q (a + k, n - (a + k)) ≤
              C_Q * lam * (n : ℝ) := by
            have hs_eq : q.2 + 1 = n - (a + k) := by dsimp [q]; omega
            have hfac_eq : Q (a + k + 1, n - (a + k + 1)) / Q (a + k, n - (a + k)) =
                (Q (q.1 + 1, q.2) / Q q) * (Q q / Q (q.1, q.2 + 1)) := by
              dsimp [q]; rw [hs_eq, div_mul_div_cancel₀ (hQ q hq_om).ne']
            rw [hfac_eq]
            exact (mul_le_mul hQ1 hQ2 (div_nonneg (hQ q hq_om).le
              (hQ (q.1, q.2 + 1) (succ_snd_mem_Omega q)).le) (by positivity)).trans_eq (by ring)
          have hzw_le : z / w ≤ ρ / η := div_le_div₀ hρ.le hzρ hη hwη
          have heq_r : equil Q z w (a + k + 1, n - (a + k + 1)) /
              equil Q z w (a + k, n - (a + k)) =
              (z / w) * (Q (a + k + 1, n - (a + k + 1)) / Q (a + k, n - (a + k))) := by
            rw [equil_apply, equil_apply, show n - (a + k) = n - (a + k + 1) + 1 by omega,
              pow_succ, pow_succ]
            field_simp [hz_pos.ne', hw_pos.ne',
              (hQ (a + k, n - (a + k + 1) + 1) (mem_Omega_iff.mpr (by omega))).ne']
          rw [heq_r]
          calc (z / w) * (Q (a + k + 1, n - (a + k + 1)) / Q (a + k, n - (a + k)))
              ≤ (ρ / η) * (C_Q * lam * (n : ℝ)) := mul_le_mul hzw_le hQprod
                (div_nonneg (hQ _ (mem_Omega_iff.mpr (by omega))).le
                  (hQ _ (mem_Omega_iff.mpr (by omega))).le) (by positivity)
            _ = (C_Q * lam * ρ / η) * (n : ℝ) := by ring
            _ ≤ A * (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n)
        have hstep := (div_le_iff₀ (hcb_pos _ (mem_Omega_iff.mpr (by omega)))).mp hratio
        have hih : A * (n : ℝ) * equil Q z w (a + k, n - (a + k)) ≤
            A * (n : ℝ) * ((A * (n : ℝ)) ^ k * equil Q z w (a, n - a)) :=
          mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) (by positivity)
        rw [pow_succ']
        exact hstep.trans (hih.trans_eq (by ring))
    let rS := rStarLower (equil Q z w) δ₁ n; let rM := rMaxRight (equil Q z w) n
    have hrS_le : rS ≤ rM := rStarLower_le_rMaxRight (hSuper n hn)
    have hrM_le : rM ≤ n := rMaxRight_le _ n
    have hAn_gt1 : 1 < A * (n : ℝ) := by
      have hA2 : 2 ≤ A := le_max_left _ _
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith
    have hlog_pos : 0 < Real.log (A * (n : ℝ)) := Real.log_pos hAn_gt1
    suffices hnat : g n ≤ rM - rS by omega
    have hfloor_le : ∀ m : ℕ, Real.exp ((δ₁ / 8) * (n : ℝ)) ≤ (A * (n : ℝ)) ^ m →
        Nat.floor ((δ₁ / 8) * (n : ℝ) / Real.log (A * (n : ℝ))) ≤ m := fun m hexp ↦ by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hlog_pos]
      have hlg := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp, Real.log_pow] at hlg
    rcases Nat.eq_zero_or_pos rS with hr0 | hr_pos
    · have hc0_le : equil Q z w (0, n) ≤ Real.exp (-(11 / 16 * δ₁) * (n : ℝ)) := by
        have habs := abs_le.mp (hM₂ n (by omega) 0 w le_rfl hw_pos.le
          (hwη.trans (le_max_right _ _)) (max_le hR.le (by linarith)))
        have h1 : (levelMax Q 0 w n) ^ (1 / (n : ℝ)) ≤ Real.exp (-(11 / 16 * δ₁)) := by
          have hhi : (levelMax Q 0 w n) ^ (1 / (n : ℝ)) ≤ Real.exp (δ₁ / 16) * qInf 0 w := by
            linarith
          calc (levelMax Q 0 w n) ^ (1 / (n : ℝ))
              ≤ Real.exp (δ₁ / 16) * Real.exp (-(3 / 4 * δ₁)) :=
                hhi.trans (mul_le_mul_of_nonneg_left hq0_lo (Real.exp_pos _).le)
            _ = Real.exp (-(11 / 16 * δ₁)) := by rw [← Real.exp_add]; congr 1; ring
        have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (levelMax_pos hQ
          (hw_pos.trans_le (le_max_right _ _)) (by omega)).le _) h1 n
        have hL_eq : ((levelMax Q 0 w n) ^ (1 / (n : ℝ))) ^ n = equil Q z w (0, n) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (levelMax_pos hQ
            (hw_pos.trans_le (le_max_right _ _)) (by omega)).le, one_div_mul_cancel hn_pos.ne',
            Real.rpow_one, levelMax_eq_zero_fst hQ hw_pos.le (by omega), equil_apply, pow_zero,
            one_mul]
        have hR_eq : Real.exp (-(11 / 16 * δ₁)) ^ n = Real.exp (-(11 / 16 * δ₁) * (n : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rwa [hL_eq, hR_eq] at hpow
      have hdiag := hstep_diag 0 rM (Nat.zero_le _) hrM_le
      rw [Nat.sub_zero, Nat.sub_zero, equil_rMaxRight_eq_levelMax] at hdiag
      have hexp : Real.exp ((δ₁ / 8) * (n : ℝ)) ≤ (A * (n : ℝ)) ^ rM := by
        have h1 : Real.exp (-(9 / 16 * δ₁) * (n : ℝ)) ≤
            (A * (n : ℝ)) ^ rM * Real.exp (-(11 / 16 * δ₁) * (n : ℝ)) :=
          (hmax_ge_916 n hn).trans (hdiag.trans (mul_le_mul_of_nonneg_left hc0_le (by positivity)))
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (11 / 16 * δ₁ * (n : ℝ))).le
        rw [← Real.exp_add, mul_assoc ((A * (n : ℝ)) ^ rM), ← Real.exp_add] at h2
        have hL : -(9 / 16 * δ₁) * (n : ℝ) + 11 / 16 * δ₁ * (n : ℝ) = (δ₁ / 8) * (n : ℝ) := by ring
        have hR : -(11 / 16 * δ₁) * (n : ℝ) + 11 / 16 * δ₁ * (n : ℝ) = 0 := by ring
        rw [hL, hR, Real.exp_zero, mul_one] at h2; exact h2
      have := hfloor_le rM hexp; dsimp [g]; omega
    · have hlt := lt_exp_of_lt_rStarLower (d := equil Q z w) (δ₁ := δ₁) (n := n)
        (show rS - 1 < rS by omega)
      have hdiag := hstep_diag (rS - 1) rM (by omega) hrM_le
      rw [equil_rMaxRight_eq_levelMax] at hdiag
      have hexp : Real.exp ((δ₁ / 8) * (n : ℝ)) ≤ (A * (n : ℝ)) ^ (rM - (rS - 1)) := by
        have h1 : Real.exp (-(9 / 16 * δ₁) * (n : ℝ)) ≤
            (A * (n : ℝ)) ^ (rM - (rS - 1)) * Real.exp (-δ₁ * (n : ℝ)) :=
          (hmax_ge_916 n hn).trans (hdiag.trans (mul_le_mul_of_nonneg_left hlt.le (by positivity)))
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (δ₁ * (n : ℝ))).le
        rw [← Real.exp_add, mul_assoc ((A * (n : ℝ)) ^ (rM - (rS - 1))), ← Real.exp_add] at h2
        have hL : -(9 / 16 * δ₁) * (n : ℝ) + δ₁ * (n : ℝ) = (7 / 16 * δ₁) * (n : ℝ) := by ring
        have hR : -δ₁ * (n : ℝ) + δ₁ * (n : ℝ) = 0 := by ring
        rw [hL, hR, Real.exp_zero, mul_one] at h2
        exact (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans h2
      have := hfloor_le (rM - (rS - 1)) hexp; dsimp [g]; omega
  exact ⟨hSuper, hGrowth, hSmall, hWidth⟩

private lemma hasRootBounds_swap {Q : ℕ × ℕ → ℝ} (hRoot : HasRootBounds Q) :
    HasRootBounds (fun p ↦ Q p.swap) := by
  obtain ⟨hQ, ⟨qMin, hqMin, N₁, hN₁⟩, ⟨qMax, hqMax, N₂, hN₂⟩⟩ := hasRootBounds_def.mp hRoot
  have hsw : ∀ {p : ℕ × ℕ}, p ∈ Omega → p.swap ∈ Omega := fun {p} hp ↦
    mem_Omega_iff.mpr (by have := mem_Omega_iff.mp hp; dsimp; omega)
  refine hasRootBounds_def.mpr ⟨fun p hp ↦ hQ p.swap (hsw hp),
    ⟨qMin, hqMin, N₁, fun p hp hge ↦ ?_⟩, ⟨qMax, hqMax, N₂, fun p hp hge ↦ ?_⟩⟩
  · simpa [Prod.swap, add_comm] using hN₁ p.swap (hsw hp) (by dsimp; omega)
  · simpa [Prod.swap, add_comm] using hN₂ p.swap (hsw hp) (by dsimp; omega)

private lemma hasLevelMaxRatioLimit_swap {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ}
    (hq : HasLevelMaxRatioLimit Q qInf) :
    HasLevelMaxRatioLimit (fun p ↦ Q p.swap) (fun z w ↦ qInf w z) := by
  obtain ⟨hpos, hunif⟩ := hasLevelMaxRatioLimit_def.mp hq
  refine hasLevelMaxRatioLimit_def.mpr ⟨fun z w hz hw hm ↦ hpos w z hw hz (by rwa [max_comm]),
    fun η R ε hη hR hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := hunif η R ε hη hR hε
  refine ⟨M, fun n hn z w hz hw h1 h2 ↦ ?_⟩
  have hrew : levelMaxRatio (fun p ↦ Q p.swap) z w n = levelMaxRatio Q w z n := by
    rw [levelMaxRatio_def, levelMaxRatio_def, levelMax_swap, levelMax_swap]
  rw [hrew]; exact hM n hn w z hw hz (by rwa [max_comm]) (by rwa [max_comm])

private lemma hasBoundaryCombBounds_swap {Q : ℕ × ℕ → ℝ} {lam mu : ℝ}
    (hComb : HasBoundaryCombBounds Q lam mu) :
    HasBoundaryCombBounds (fun p ↦ Q p.swap) mu lam := by
  obtain ⟨hlam, hmu, hB⟩ := hasBoundaryCombBounds_def.mp hComb
  refine hasBoundaryCombBounds_def.mpr ⟨hmu, hlam, fun p hp ↦ ?_⟩
  have hsw : p.swap ∈ Omega := mem_Omega_iff.mpr (by have := mem_Omega_iff.mp hp; dsimp; omega)
  obtain ⟨h1, h2⟩ := hB p.swap hsw
  exact ⟨by simpa [Prod.swap, add_comm p.1 p.2] using h2,
    by simpa [Prod.swap, add_comm p.1 p.2] using h1⟩

/-- **Proposition 2.27 (Part 2, `supercritIsApplicable`)**: Under root bounds, level log-concavity
for $n \ge L$, `HasLevelMaxRatioLimit Q qInf`, and combinatorial boundary bounds, for fixed
$\eta, \delta_1, \rho, \sigma > 0$, there exist $M \ge \max(1, L)$ and a diverging sequence
$g : \mathbb{N} \to \mathbb{N}$ verifying all assumptions of the supercritical cut-off lemmas for
both $\hat{c}$ (case (i)) and $\mathring{c}$ (case (ii)). -/
theorem supercritIsApplicable {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ} {L : ℕ}
    {lam mu η δ₁ ρ σ : ℝ}
    (hRoot : HasRootBounds Q) (hL : 1 ≤ L) (hConc : ∀ n ≥ L, IsLogConcaveLevel Q n)
    (hq : HasLevelMaxRatioLimit Q qInf) (hComb : HasBoundaryCombBounds Q lam mu)
    (hη : 0 < η) (hδ₁ : 0 < δ₁) (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ M : ℕ, max 1 L ≤ M ∧ ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧
      (∀ c : ℕ × ℕ → ℝ, InXPlusMass ρ σ c → η ≤ min (c (1, 0)) (c (0, 1)) →
        Real.exp (-(δ₁ / 2)) ≤ qInf (c (1, 0)) (c (0, 1)) →
        qInf 0 (c (0, 1)) ≤ Real.exp (-(3 / 4 * δ₁)) →
        let cb := equil Q (c (1, 0)) (c (0, 1))
        (∀ n ≥ M, HasSuperThreshold cb δ₁ n) ∧
        (∀ n > M, 0 < rStarLower cb δ₁ n →
          Real.exp (-δ₁) ≤
            cb (rStarLower cb δ₁ n, n - rStarLower cb δ₁ n) /
              cb (rStarLower cb δ₁ n - 1, n - rStarLower cb δ₁ n)) ∧
        (∀ n ≥ M,
          cb (rStarLower cb δ₁ n, n - rStarLower cb δ₁ n + 1) /
            cb (rStarLower cb δ₁ n, n - rStarLower cb δ₁ n) ≤ Real.exp (-(δ₁ / 4))) ∧
        (∀ n ≥ M, (g n : ℤ) ≤ (rMaxRight cb n : ℤ) - (rStarLower cb δ₁ n : ℤ))) ∧
      (∀ c : ℕ × ℕ → ℝ, InXPlusMass ρ σ c → η ≤ min (c (1, 0)) (c (0, 1)) →
        Real.exp (-(δ₁ / 2)) ≤ qInf (c (1, 0)) (c (0, 1)) →
        qInf (c (1, 0)) 0 ≤ Real.exp (-(3 / 4 * δ₁)) →
        let cb := equil Q (c (1, 0)) (c (0, 1))
        (∀ n ≥ M, HasSuperThreshold cb δ₁ n) ∧
        (∀ n > M, 0 < sStarLower cb δ₁ n →
          Real.exp (-δ₁) ≤
            cb (n - sStarLower cb δ₁ n, sStarLower cb δ₁ n) /
              cb (n - sStarLower cb δ₁ n, sStarLower cb δ₁ n - 1)) ∧
        (∀ n ≥ M,
          cb (n - sStarLower cb δ₁ n + 1, sStarLower cb δ₁ n) /
            cb (n - sStarLower cb δ₁ n, sStarLower cb δ₁ n) ≤ Real.exp (-(δ₁ / 4))) ∧
        (∀ n ≥ M, (g n : ℤ) ≤ (sMaxRight cb n : ℤ) - (sStarLower cb δ₁ n : ℤ))) := by
  obtain ⟨M₁, hM₁, g₁, hg₁, hCase1⟩ :=
    supercritIsApplicable_core hRoot hL hConc hq hComb hη hδ₁ hρ hσ
  obtain ⟨M₂, hM₂, g₂, hg₂, hCase2⟩ :=
    supercritIsApplicable_core (hasRootBounds_swap hRoot) hL
      (fun n hn ↦ isLogConcaveLevel_swap_iff.mpr (hConc n hn))
      (hasLevelMaxRatioLimit_swap hq) (hasBoundaryCombBounds_swap hComb) hη hδ₁ hσ hρ
  let M := max M₁ M₂
  let g : ℕ → ℕ := fun n ↦ min (g₁ n) (g₂ n)
  have hg : Tendsto g atTop atTop := Filter.tendsto_atTop.mpr fun B ↦
    ((hg₁.eventually_ge_atTop B).and (hg₂.eventually_ge_atTop B)).mono fun _ ⟨h1, h2⟩ ↦ le_min h1 h2
  refine ⟨M, by omega, g, hg, ?_, ?_⟩
  · intro c hcMass hmin hq_hi hq0_lo
    obtain ⟨h1, h2, h3, h4⟩ := hCase1 (c (1, 0)) (c (0, 1)) (hmin.trans (min_le_left _ _))
      (hmin.trans (min_le_right _ _)) (hcMass.2.1 ▸ monomer_fst_le_typeIMass hcMass.1)
      (hcMass.2.2 ▸ monomer_snd_le_typeIIMass hcMass.1) hq_hi hq0_lo
    exact ⟨fun n hn ↦ h1 n (by omega), fun n hn hr ↦ h2 n (by omega) hr,
      fun n hn ↦ h3 n (by omega), fun n hn ↦ (by exact_mod_cast min_le_left (g₁ n) (g₂ n) :
        (g n : ℤ) ≤ (g₁ n : ℤ)).trans (h4 n (by omega))⟩
  · intro c hcMass hmin hq_hi hq0_lo
    obtain ⟨h1, h2, h3, h4⟩ := hCase2 (c (0, 1)) (c (1, 0)) (hmin.trans (min_le_right _ _))
      (hmin.trans (min_le_left _ _)) (hcMass.2.2 ▸ monomer_snd_le_typeIIMass hcMass.1)
      (hcMass.2.1 ▸ monomer_fst_le_typeIMass hcMass.1) hq_hi hq0_lo
    have heq_cb : equil (fun p ↦ Q p.swap) (c (0, 1)) (c (1, 0)) =
        fun p ↦ equil Q (c (1, 0)) (c (0, 1)) p.swap := by
      ext ⟨s, r⟩; simp only [equil_apply, Prod.swap]; ring
    have hsStar : ∀ n, rStarLower (equil (fun p ↦ Q p.swap) (c (0, 1)) (c (1, 0))) δ₁ n =
        sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n := fun n ↦ by
      rw [heq_cb, sStarLower_eq_rStarLower_swap]
    have hsMax : ∀ n, rMaxRight (equil (fun p ↦ Q p.swap) (c (0, 1)) (c (1, 0))) n =
        sMaxRight (equil Q (c (1, 0)) (c (0, 1))) n := fun n ↦ by
      rw [heq_cb, sMaxRight_eq_rMaxRight_swap]
    refine ⟨fun n hn ↦ ?_, fun n hn hs ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · have h := h1 n (by omega); rw [heq_cb, hasSuperThreshold_swap_iff] at h; exact h
    · have h := h2 n (by omega) (by rwa [hsStar n])
      rw [hsStar n, heq_cb] at h; exact h
    · have h := h3 n (by omega)
      rw [hsStar n, heq_cb] at h; exact h
    · have h := h4 n (by omega); rw [hsMax n, hsStar n] at h
      exact (by exact_mod_cast min_le_right (g₁ n) (g₂ n) : (g n : ℤ) ≤ (g₂ n : ℤ)).trans h

end Papers.arxiv_2609_29891
