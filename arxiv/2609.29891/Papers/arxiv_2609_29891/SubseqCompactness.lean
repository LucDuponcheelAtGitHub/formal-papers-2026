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

public import Papers.arxiv_2609_29891.LimitPassage

import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Subsequence Compactness for Truncated Becker--Döring Solutions

This module establishes the Arzelà--Ascoli diagonal compactness and subsequence extraction theorem
(`exists_subseq_isGlobalMildSolution_of_truncated`) turning sequences of finite-dimensional
truncated Becker--Döring solutions (`TruncatedODE.lean`) with a uniform superlinear moment bound
into global mild solutions (`IsGlobalMildSolution`), under standard Lean axioms.

## Main declarations

* `exists_subseq_isGlobalMildSolution_of_truncated`: subsequence extraction from truncated
  solutions with uniform superlinear moment bound to a global mild solution with compact-uniform
  coordinate convergence and strong `bdNorm` convergence at every $t \ge 0$.

## Source correspondence

* Compactness and subsequence extraction underlying Theorem 1.2 (`mcBDCauchy`): `Introduction.tex`
  lines 76–78 (`arXiv:2609.29891v2`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal Interval

namespace Papers.arxiv_2609_29891

/-- **Compactness and subsequence extraction from truncated Becker--Döring solutions**:
given a sequence of $N_k$-truncated solutions (`TruncatedSolution`) with $2 \le N_k$,
$N_k \to \infty$, non-negative initial data $c^{0,k}_p \to c^0_p$ on $\Omega$, and a uniform
superlinear moment bound $\sum_{p \in \Omega_{\le N_k}} g(r+s) c_p^{0,k} \le G_0$ for a
superlinear weight $g$, there exist a strictly increasing subsequence $\varphi$ and a global
mild solution $c$ with initial datum $c^0$ such that $c^{\varphi(k)}_p \to c_p$ uniformly on
every compact interval $[0, T]$ for all $p \in \Omega$, and
$\|c^{\varphi(k)}(t) - c(t)\| \to 0$ in `bdNorm` for every $t \ge 0$. -/
theorem exists_subseq_isGlobalMildSolution_of_truncated
    {a aDot b bDot c0 : ℕ × ℕ → ℝ}
    (hCoag : HasSublinearCoag a aDot)
    (hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    (hc0 : InXPlus c0)
    {N : ℕ → ℕ} (hN_ge2 : ∀ k, 2 ≤ N k) (hN_top : Filter.Tendsto N Filter.atTop Filter.atTop)
    {c0N : ℕ → ℕ × ℕ → ℝ}
    (hc0N_nn : ∀ k, ∀ p ∈ omegaLe (N k), 0 ≤ c0N k p)
    (hc0N_lim : ∀ p ∈ Omega, Filter.Tendsto (fun k ↦ c0N k p) Filter.atTop (nhds (c0 p)))
    (sol : ∀ k, TruncatedSolution a aDot b bDot (N k) (c0N k))
    {g : ℕ → ℝ} {Kg G₀ : ℝ} (hKg : 0 ≤ Kg)
    (hg1 : g 1 = 1) (hg_inc : ∀ n : ℕ, 1 ≤ n → 1 ≤ g (n + 1) - g n)
    (hg_growth : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (g (n + 1) - g n) ≤ Kg * g n)
    (hg_super : Filter.Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) Filter.atTop Filter.atTop)
    (hG₀ : ∀ k, ∑ p ∈ omegaLe (N k), g (p.1 + p.2) * c0N k p ≤ G₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ → ℕ × ℕ → ℝ,
      IsGlobalMildSolution a aDot b bDot c0 c ∧
      (∀ T ≥ 0, ∀ p ∈ Omega,
        TendstoUniformlyOn (fun k t ↦ (sol (φ k)).c t p) (fun t ↦ c t p)
          Filter.atTop (Set.Icc 0 T)) ∧
      (∀ t ≥ 0, Filter.Tendsto (fun k ↦ bdNorm (fun p ↦ (sol (φ k)).c t p - c t p))
        Filter.atTop (nhds 0)) := by
  obtain ⟨ha_nn, C, hC⟩ := hCoag
  have hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧
      0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) := fun p hp ↦
    ⟨(ha_nn p hp).1, (ha_nn p hp).2, (hb p hp).1, (hb p hp).2⟩
  have hC_nn : 0 ≤ C := by
    have h10 := hC (1, 0) one_zero_mem_Omega; have h0 := hRates (1, 0) one_zero_mem_Omega
    norm_num at h10; linarith
  have hg_ge_id : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ g n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp [hg1]
    | succ k hk ih => push_cast; linarith [hg_inc k hk]
  have hG₀_nn : 0 ≤ G₀ := (Finset.sum_nonneg fun p hp ↦ mul_nonneg
    (le_trans (Nat.cast_nonneg _) (hg_ge_id _ (mem_omegaLe_iff.mp hp).1))
    (hc0N_nn 0 p hp)).trans (hG₀ 0)
  have hmass_le_G0 : ∀ k, typeIMassTrunc (N k) (c0N k) + typeIIMassTrunc (N k) (c0N k) ≤ G₀ :=
    fun k ↦ by
      rw [typeIMassTrunc_def, typeIIMassTrunc_def, ← Finset.sum_add_distrib]
      calc ∑ p ∈ omegaLe (N k), ((p.1 : ℝ) * c0N k p + (p.2 : ℝ) * c0N k p)
          = ∑ p ∈ omegaLe (N k), ((p.1 + p.2 : ℕ) : ℝ) * c0N k p :=
            Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
        _ ≤ ∑ p ∈ omegaLe (N k), g (p.1 + p.2) * c0N k p := Finset.sum_le_sum fun p hp ↦
            mul_le_mul_of_nonneg_right (hg_ge_id _ (mem_omegaLe_iff.mp hp).1) (hc0N_nn k p hp)
        _ ≤ G₀ := hG₀ k
  have hcoord_le : ∀ k, ∀ t ≥ 0, ∀ p, (sol k).c t p ≤ G₀ := fun k t ht p ↦
    ((sol k).coord_le_mass (hN_ge2 k) ht p).trans (hmass_le_G0 k)
  have hmom_le : ∀ k, ∀ t ≥ 0,
      ∑ p ∈ omegaLe (N k), g (p.1 + p.2) * (sol k).c t p ≤
        Real.exp (Kg * C * G₀ * t) * G₀ := fun k t ht ↦ by
    have h1 := (sol k).superlinear_moment_le (hN_ge2 k) hRates hC hKg hg1 hg_inc hg_growth ht
    have h2 : Real.exp (Kg * C * (typeIMassTrunc (N k) (c0N k) +
          typeIIMassTrunc (N k) (c0N k)) * t) ≤ Real.exp (Kg * C * G₀ * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmass_le_G0 k) (mul_nonneg hKg hC_nn)) ht)
    exact h1.trans (mul_le_mul h2 (hG₀ k) (Finset.sum_nonneg fun p hp ↦ mul_nonneg
      (le_trans (Nat.cast_nonneg _) (hg_ge_id _ (mem_omegaLe_iff.mp hp).1)) (hc0N_nn k p hp))
      (Real.exp_pos _).le)
  have hge2_lip : ∀ p : ℕ × ℕ, 2 ≤ p.1 + p.2 → ∃ L : ℝ, 0 ≤ L ∧
      ∀ k, ∀ s ≥ 0, ∀ t ≥ 0, |(sol k).c t p - (sol k).c s p| ≤ L * |t - s| := fun p hp2 ↦ by
    have hM : ∀ q : ℕ × ℕ, ∃ Mq : ℝ, 0 ≤ Mq ∧
        ∀ k, ∀ τ ≥ 0, |truncFluxR a b (N k) ((sol k).c τ) q| ≤ Mq ∧
          |truncFluxS aDot bDot (N k) ((sol k).c τ) q| ≤ Mq := fun q ↦ by
      let Mq : ℝ := max (|a q| * G₀ ^ 2 + |b (q.1 + 1, q.2)| * G₀)
        (|aDot q| * G₀ ^ 2 + |bDot (q.1, q.2 + 1)| * G₀)
      refine ⟨Mq, le_trans (by positivity) (le_max_left _ _), fun k τ hτ ↦ ⟨?_, ?_⟩⟩
      · rw [truncFluxR_def]; split_ifs
        · exact (flux_abs_le_bound (sol k) hG₀_nn hτ (hcoord_le k τ hτ) _ _ _ _ _).trans
            (le_max_left _ _)
        · simp only [abs_zero]; exact le_trans (by positivity) (le_max_left _ _)
      · rw [truncFluxS_def]; split_ifs
        · exact (flux_abs_le_bound (sol k) hG₀_nn hτ (hcoord_le k τ hτ) _ _ _ _ _).trans
            (le_max_right _ _)
        · simp only [abs_zero]; exact le_trans (by positivity) (le_max_left _ _)
    obtain ⟨M1, hM1, hb1⟩ := hM p; obtain ⟨M2, hM2, hb2⟩ := hM (p.1 - 1, p.2)
    obtain ⟨M3, hM3, hb3⟩ := hM (p.1, p.2 - 1)
    refine ⟨2 * M1 + M2 + M3, by linarith, fun k s hs t ht ↦ ?_⟩
    by_cases hpN : p ∈ omegaLe (N k)
    · refine abs_sub_le_of_deriv_bound (fun τ hτ ↦ ⟨truncRHS a aDot b bDot (N k) ((sol k).c τ) p,
        (sol k).hasDerivAt τ hτ p hpN, ?_⟩) hs ht
      have hne10 : p ≠ (1, 0) := fun h ↦ by subst h; simp at hp2
      have hne01 : p ≠ (0, 1) := fun h ↦ by subst h; simp at hp2
      rw [truncRHS_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne10),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne01),
        ite_eq_left_iff.mpr (fun h ↦ absurd hpN h), abs_neg]
      have hExt_le : ∀ (F : ℕ × ℕ → ℝ) (q : ℕ × ℕ) (M : ℝ), 0 ≤ M → |F q| ≤ M →
          |extOmega F q| ≤ M := fun F q M hM hF ↦ by
        rw [extOmega_def]; split_ifs; exacts [hF, by simpa using hM]
      have hR : |delr (truncFluxR a b (N k) ((sol k).c τ)) p| ≤ M1 + M2 := by
        rw [delr_def]; refine (abs_sub _ _).trans (add_le_add
          (hExt_le _ p M1 hM1 (hb1 k τ hτ).1) ?_)
        split_ifs; exacts [by simpa using hM2, hExt_le _ _ M2 hM2 (hb2 k τ hτ).1]
      have hS : |dels (truncFluxS aDot bDot (N k) ((sol k).c τ)) p| ≤ M1 + M3 := by
        rw [dels_def]; refine (abs_sub _ _).trans (add_le_add
          (hExt_le _ p M1 hM1 (hb1 k τ hτ).2) ?_)
        split_ifs; exacts [by simpa using hM3, hExt_le _ _ M3 hM3 (hb3 k τ hτ).2]
      exact (abs_add_le _ _).trans (by linarith)
    · rw [(sol k).support t p hpN, (sol k).support s p hpN, sub_self, abs_zero]
      exact mul_nonneg (by linarith) (abs_nonneg _)
  let P2 := {p : ℕ × ℕ // 2 ≤ p.1 + p.2}
  let eIdx : ℕ → P2 × ℕ := fun j ↦ (Encodable.decode₂ (P2 × ℕ) j).getD (⟨(2, 0), by norm_num⟩, 0)
  have heIdx_surj : Function.Surjective eIdx := fun x ↦
    ⟨Encodable.encode x, by simp [eIdx, Encodable.decode₂_encode]⟩
  let toUnit : P2 × ℕ → ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun idx k ↦
    ⟨fun x ↦ (sol k).c (((idx.2 + 1 : ℕ) : ℝ) * x.1) idx.1.1, by
      obtain ⟨L, hL, hlip⟩ := hge2_lip idx.1.1 idx.1.2
      let s : ℝ := ((idx.2 + 1 : ℕ) : ℝ); have hs : 0 ≤ s := by positivity
      refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (L * s + 1), by positivity, fun y hy ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq] at hy; rw [Real.dist_eq]
      have hbd := hlip k (s * x.1) (mul_nonneg hs x.2.1) (s * y.1) (mul_nonneg hs y.2.1)
      have hfac : |s * y.1 - s * x.1| = s * |y.1 - x.1| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hs]
      rw [hfac, ← mul_assoc] at hbd; have h1 := mul_le_mul_of_nonneg_left hy.le (mul_nonneg hL hs)
      have h2 : (L * s) * (ε / (L * s + 1)) < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by nlinarith : (0 : ℝ) < L * s + 1)]; nlinarith
      exact hbd.trans_lt (h1.trans_lt h2)⟩
  have hsub_single : ∀ (idx : P2 × ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ v : C(Set.Icc (0 : ℝ) 1, ℝ), ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
        Filter.Tendsto (fun n ↦ toUnit idx (ψ (ψ' n))) Filter.atTop (nhds v) := fun idx ψ _ ↦ by
    obtain ⟨L, hL, hlip⟩ := hge2_lip idx.1.1 idx.1.2
    let s : ℝ := ((idx.2 + 1 : ℕ) : ℝ); have hs : 0 ≤ s := by positivity
    have hFp_eq : Equicontinuous fun k ↦ ⇑(toUnit idx (ψ k)) := by
      refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ (L * s) * r)
        (by
          have h0 : Filter.Tendsto (fun r : ℝ ↦ (L * s) * r) (nhds 0) (nhds ((L * s) * 0)) :=
            (Filter.tendsto_id (x := nhds (0 : ℝ))).const_mul (L * s)
          rwa [mul_zero] at h0) _ fun x y k ↦ ?_
      rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      have hbd := hlip (ψ k) (s * y.1) (mul_nonneg hs y.2.1) (s * x.1) (mul_nonneg hs x.2.1)
      have hfac : |s * x.1 - s * y.1| = s * |x.1 - y.1| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hs]
      simpa only [toUnit, ContinuousMap.coe_mk, hfac, mul_assoc] using hbd
    obtain ⟨gp, -, ψ', hψ', hlim⟩ :=
      (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hFp_eq fun x ↦
        ⟨Set.Icc (-G₀) G₀, isCompact_Icc, fun k ↦ abs_le.mp (by
          change |(sol (ψ k)).c (s * x.1) idx.1.1| ≤ G₀
          rw [abs_of_nonneg ((sol (ψ k)).nonneg _ (mul_nonneg hs x.2.1) idx.1.1)]
          exact hcoord_le (ψ k) _ (mul_nonneg hs x.2.1) idx.1.1)⟩).tendsto_subseq
        fun k ↦ subset_closure (Set.mem_range_self k)
    exact ⟨gp, ψ', hψ', hlim⟩
  obtain ⟨φ, hφ, hlim_all⟩ := TauCeti.extraction_forall_exists_tendsto
    (X := C(Set.Icc (0 : ℝ) 1, ℝ)) (l := nhds)
    (x := fun j k ↦ toUnit (eIdx j) k) fun j ψ hψ ↦ hsub_single (eIdx j) ψ hψ
  have hge2_unif : ∀ p : ℕ × ℕ, 2 ≤ p.1 + p.2 → ∃ v : ℝ → ℝ, ∀ T ≥ 0,
      TendstoUniformlyOn (fun k t ↦ (sol (φ k)).c t p) v Filter.atTop (Set.Icc 0 T) := by
    intro p hp2
    have hm_unif : ∀ m : ℕ, ∃ gm : C(Set.Icc (0 : ℝ) 1, ℝ),
        TendstoUniformly (fun k (x : Set.Icc (0 : ℝ) 1) ↦
          (sol (φ k)).c (((m + 1 : ℕ) : ℝ) * x.1) p) gm Filter.atTop := fun m ↦ by
      obtain ⟨j, hj⟩ := heIdx_surj (⟨p, hp2⟩, m); obtain ⟨gm, hgm⟩ := hlim_all j
      rw [ContinuousMap.tendsto_iff_tendstoUniformly] at hgm
      exact ⟨gm, by simpa only [toUnit, hj, ContinuousMap.coe_mk] using hgm⟩
    choose gm hgm using hm_unif
    have hdiv_mem : ∀ {t : ℝ}, 0 ≤ t → ∀ {m : ℕ}, t ≤ ((m + 1 : ℕ) : ℝ) →
        t / ((m + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun {_} ht {_} hm ↦
      ⟨div_nonneg ht (by positivity), (div_le_one (by positivity)).mpr hm⟩
    have hceil_le : ∀ t : ℝ, t ≤ ((⌈t⌉₊ + 1 : ℕ) : ℝ) := fun t ↦
      (Nat.le_ceil t).trans (by push_cast; linarith)
    let v : ℝ → ℝ := fun t ↦ if ht : 0 ≤ t then
      gm ⌈t⌉₊ ⟨t / ((⌈t⌉₊ + 1 : ℕ) : ℝ), hdiv_mem ht (hceil_le t)⟩ else 0
    refine ⟨v, fun T hT ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt T; have hsm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hTm : T ≤ ((m + 1 : ℕ) : ℝ) := hm.le.trans (by push_cast; linarith)
    have hgm_eq : ∀ t (ht : t ∈ Set.Icc 0 T),
        gm m ⟨t / ((m + 1 : ℕ) : ℝ), hdiv_mem ht.1 (ht.2.trans hTm)⟩ = v t := fun t ht ↦ by
      have hst_pos : (0 : ℝ) < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := by positivity
      have h1 : Filter.Tendsto (fun k ↦ (sol (φ k)).c t p) Filter.atTop
          (nhds (gm m ⟨t / ((m + 1 : ℕ) : ℝ), hdiv_mem ht.1 (ht.2.trans hTm)⟩)) :=
        ((hgm m).tendsto_at ⟨t / ((m + 1 : ℕ) : ℝ), hdiv_mem ht.1 (ht.2.trans hTm)⟩).congr
          fun k ↦ by dsimp only; rw [mul_div_cancel₀ t hsm_pos.ne']
      have h2 : Filter.Tendsto (fun k ↦ (sol (φ k)).c t p) Filter.atTop
          (nhds (gm ⌈t⌉₊ ⟨t / ((⌈t⌉₊ + 1 : ℕ) : ℝ), hdiv_mem ht.1 (hceil_le t)⟩)) :=
        ((hgm ⌈t⌉₊).tendsto_at ⟨t / ((⌈t⌉₊ + 1 : ℕ) : ℝ), hdiv_mem ht.1 (hceil_le t)⟩).congr
          fun k ↦ by dsimp only; rw [mul_div_cancel₀ t hst_pos.ne']
      have hv_eq : v t = gm ⌈t⌉₊ ⟨t / ((⌈t⌉₊ + 1 : ℕ) : ℝ), hdiv_mem ht.1 (hceil_le t)⟩ := by
        dsimp only [v]; split_ifs with h0; exacts [rfl, absurd ht.1 h0]
      rw [hv_eq]; exact tendsto_nhds_unique h1 h2
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp (hgm m) ε hε] with k hk t ht
    rw [← hgm_eq t ht]; have hstep := hk ⟨t / ((m + 1 : ℕ) : ℝ), hdiv_mem ht.1 (ht.2.trans hTm)⟩
    rwa [mul_div_cancel₀ t hsm_pos.ne'] at hstep
  choose vge2 hvge2 using hge2_unif
  have htail_tight : ∀ T ≥ 0, ∀ ε > 0, ∃ M : ℕ, 2 ≤ M ∧
      ∀ k, ∀ t ∈ Set.Icc 0 T,
        ∑ p ∈ (omegaLe (N (φ k))).filter (fun p ↦ M ≤ p.1 + p.2),
          ((p.1 + p.2 : ℕ) : ℝ) * (sol (φ k)).c t p ≤ ε := fun T _ ε hε ↦ by
    let E : ℝ := Real.exp (Kg * C * G₀ * T) * G₀
    have hE_nn : 0 ≤ E := mul_nonneg (Real.exp_pos _).le hG₀_nn
    obtain ⟨M0, hM0⟩ := (Filter.tendsto_atTop_atTop.mp hg_super) ((E + 1) / ε)
    refine ⟨max M0 2, le_max_right _ _, fun k t ht ↦ ?_⟩
    have hmom_t : ∑ p ∈ omegaLe (N (φ k)), g (p.1 + p.2) * (sol (φ k)).c t p ≤ E :=
      (hmom_le (φ k) t ht.1).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
          (mul_nonneg (mul_nonneg hKg hC_nn) hG₀_nn))) hG₀_nn)
    have hsum1 : ((E + 1) / ε) *
        ∑ p ∈ (omegaLe (N (φ k))).filter (fun p ↦ max M0 2 ≤ p.1 + p.2),
          ((p.1 + p.2 : ℕ) : ℝ) * (sol (φ k)).c t p ≤ E := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦
          mul_nonneg (le_trans (Nat.cast_nonneg _) (hg_ge_id _ (mem_omegaLe_iff.mp hp).1))
            ((sol (φ k)).nonneg t ht.1 p)).trans hmom_t)
      have hp_pos : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 0 < p.1 + p.2)
      have hdiv := (le_div_iff₀ hp_pos).mp (hM0 (p.1 + p.2)
        (le_trans (le_max_left _ _) (Finset.mem_filter.mp hp).2))
      have hm := mul_le_mul_of_nonneg_right hdiv ((sol (φ k)).nonneg t ht.1 p); linarith
    refine ((le_div_iff₀' (by positivity : 0 < (E + 1) / ε)).mpr hsum1).trans ?_
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < E + 1)]; nlinarith
  have hinit_mass_lim : Filter.Tendsto (fun k ↦ typeIMassTrunc (N (φ k)) (c0N (φ k)))
      Filter.atTop (nhds (typeIMass c0)) ∧
      Filter.Tendsto (fun k ↦ typeIIMassTrunc (N (φ k)) (c0N (φ k)))
      Filter.atTop (nhds (typeIIMass c0)) := by
    have hboth : ∀ (w : ℕ × ℕ → ℝ) (hw : (w = fun p ↦ (p.1 : ℝ)) ∨ (w = fun p ↦ (p.2 : ℝ))),
        Filter.Tendsto (fun k ↦ ∑ p ∈ omegaLe (N (φ k)), w p * c0N (φ k) p)
          Filter.atTop (nhds (∑' p : Omega, w p.1 * c0 p.1)) := fun w hw ↦ by
      have hw_le : ∀ p : ℕ × ℕ, 0 ≤ w p ∧ w p ≤ ((p.1 + p.2 : ℕ) : ℝ) := fun p ↦ by
        rcases hw with rfl | rfl
        · exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_add_right p.1 p.2)⟩
        · exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_add_left p.2 p.1)⟩
      have hsum_w : Summable (fun p : Omega ↦ w p.1 * c0 p.1) := by
        rcases hw with rfl | rfl; exacts [hc0.summable_fst, hc0.summable_snd]
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M1, _, hM1⟩ := htail_tight 0 le_rfl (ε / 4) (by positivity)
      obtain ⟨M2, hM2⟩ := Metric.tendsto_atTop.mp
        (tendsto_sum_omegaLe (fun p ↦ w p * c0 p) hsum_w) (ε / 4) (by positivity)
      let M : ℕ := max M1 (max M2 2)
      obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp (tendsto_finsetSum (omegaLe M) fun p hp ↦
        ((hc0N_lim p (mem_Omega_of_mem_omegaLe hp)).comp hφ.tendsto_atTop).const_mul (w p))
        (ε / 4) (by positivity)
      obtain ⟨K2, hK2⟩ := Filter.tendsto_atTop_atTop.mp (hN_top.comp hφ.tendsto_atTop) M
      refine ⟨max K1 K2, fun k hk ↦ ?_⟩
      have hNM : M ≤ N (φ k) := hK2 k (le_trans (le_max_right _ _) hk)
      have hsplit := omegaLe_split_filter hNM (fun p ↦ w p * c0N (φ k) p)
      have htail_k : |∑ p ∈ (omegaLe (N (φ k))).filter (fun p ↦ M + 1 ≤ p.1 + p.2),
          w p * c0N (φ k) p| ≤ ε / 4 := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun p hp ↦
          mul_nonneg (hw_le p).1 (hc0N_nn (φ k) p (Finset.mem_filter.mp hp).1))]
        have hsubF : (omegaLe (N (φ k))).filter (fun p ↦ M + 1 ≤ p.1 + p.2) ⊆
            (omegaLe (N (φ k))).filter (fun p ↦ M1 ≤ p.1 + p.2) := fun p hp ↦ by
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, le_trans (le_max_left M1 _) (Nat.le_of_succ_le hp.2)⟩
        refine ((Finset.sum_le_sum fun p hp ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsubF fun p _ _ ↦
            mul_nonneg (Nat.cast_nonneg _) ((sol (φ k)).nonneg 0 le_rfl p))).trans
          (hM1 k 0 ⟨le_rfl, le_rfl⟩)
        rw [(sol (φ k)).init p (Finset.mem_filter.mp hp).1]
        exact mul_le_mul_of_nonneg_right (hw_le p).2 (hc0N_nn (φ k) p (Finset.mem_filter.mp hp).1)
      have hmid : |(∑ p ∈ omegaLe M, w p * c0N (φ k) p) - ∑ p ∈ omegaLe M, w p * c0 p| < ε / 4 := by
        simpa [Real.dist_eq] using hK1 k (le_trans (le_max_left _ _) hk)
      have hc0_tail : |(∑ p ∈ omegaLe M, w p * c0 p) - ∑' p : Omega, w p.1 * c0 p.1| < ε / 4 := by
        simpa [Real.dist_eq] using hM2 M (le_trans (le_max_left M2 2) (le_max_right M1 _))
      rw [Real.dist_eq, hsplit]; rw [abs_lt] at hmid hc0_tail ⊢; rw [abs_le] at htail_k
      constructor <;> linarith
    exact ⟨hboth (fun p ↦ (p.1 : ℝ)) (Or.inl rfl), hboth (fun p ↦ (p.2 : ℝ)) (Or.inr rfl)⟩
  let cGe2 : ℝ → ℕ × ℕ → ℝ := fun t p ↦ if hp : 2 ≤ p.1 + p.2 then vge2 p hp t else 0
  have hcGe2_nn : ∀ t ≥ 0, ∀ p : ℕ × ℕ, 0 ≤ cGe2 t p := fun t ht p ↦ by
    dsimp only [cGe2]; split_ifs with hp2
    · exact ge_of_tendsto ((hvge2 p hp2 t ht).tendsto_at ⟨ht, le_rfl⟩)
        (Filter.Eventually.of_forall fun k ↦ (sol (φ k)).nonneg t ht p)
    · exact le_rfl
  have hcGe2_sum : ∀ t ≥ 0, Summable (fun p : Omega ↦ ((p.1.1 + p.1.2 : ℕ) : ℝ) * cGe2 t p.1) :=
    fun t ht ↦ summable_of_sum_le (c := G₀)
      (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hcGe2_nn t ht p.1)) fun u ↦ by
      have hlim : Filter.Tendsto (fun k ↦ ∑ p ∈ u,
          ((p.1.1 + p.1.2 : ℕ) : ℝ) * (if 2 ≤ p.1.1 + p.1.2 then (sol (φ k)).c t p.1 else 0))
          Filter.atTop (nhds (∑ p ∈ u, ((p.1.1 + p.1.2 : ℕ) : ℝ) * cGe2 t p.1)) :=
        tendsto_finsetSum u fun p _ ↦ by
          dsimp only [cGe2]; split_ifs with hp2
          · exact ((hvge2 p.1 hp2 t ht).tendsto_at ⟨ht, le_rfl⟩).const_mul _
          · exact tendsto_const_nhds
      refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
      have hle1 : ∑ p ∈ u, ((p.1.1 + p.1.2 : ℕ) : ℝ) *
          (if 2 ≤ p.1.1 + p.1.2 then (sol (φ k)).c t p.1 else 0) ≤
          ∑ p ∈ u, ((p.1.1 + p.1.2 : ℕ) : ℝ) * (sol (φ k)).c t p.1 :=
        Finset.sum_le_sum fun p _ ↦ by
          split_ifs
          · exact le_rfl
          · rw [mul_zero]; exact mul_nonneg (Nat.cast_nonneg _) ((sol (φ k)).nonneg t ht p.1)
      have hsum_k : Summable (fun p : Omega ↦
          ((p.1.1 + p.1.2 : ℕ) : ℝ) * |(sol (φ k)).c t p.1|) :=
        summable_of_ne_finset_zero (s := omegaSubFinset (N (φ k))) fun p hp ↦ by
          have hnot : p.1 ∉ omegaLe (N (φ k)) := fun hle ↦
            hp (by simp only [mem_omegaSubFinset_iff]; exact (mem_omegaLe_iff.mp hle).2)
          simp [(sol (φ k)).support t p.1 hnot]
      have hle2 : ∑ p ∈ u, ((p.1.1 + p.1.2 : ℕ) : ℝ) * (sol (φ k)).c t p.1 ≤
          bdNorm ((sol (φ k)).c t) := by
        rw [bdNorm_def, show ∑ p ∈ u, ((p.1.1 + p.1.2 : ℕ) : ℝ) * (sol (φ k)).c t p.1 =
            ∑ p ∈ u, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |(sol (φ k)).c t p.1| from
          Finset.sum_congr rfl fun p _ ↦ (by rw [abs_of_nonneg ((sol (φ k)).nonneg t ht p.1)])]
        exact hsum_k.sum_le_tsum u fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      rw [(sol (φ k)).bdNorm_eq (hN_ge2 (φ k)) ht] at hle2
      exact (hle1.trans hle2).trans (hmass_le_G0 (φ k))
  let c : ℝ → ℕ × ℕ → ℝ := fun t p ↦
    if p = (1, 0) then typeIMass c0 - ∑' q : Omega, (q.1.1 : ℝ) * cGe2 t q.1
    else if p = (0, 1) then typeIIMass c0 - ∑' q : Omega, (q.1.2 : ℝ) * cGe2 t q.1
    else cGe2 t p
  have hunif_all : ∀ T ≥ 0, ∀ p ∈ Omega,
      TendstoUniformlyOn (fun k t ↦ (sol (φ k)).c t p) (fun t ↦ c t p)
        Filter.atTop (Set.Icc 0 T) := fun T hT p hp ↦ by
    have hmon_unif : ∀ (w : ℕ × ℕ → ℝ) (p0 : ℕ × ℕ),
        (p0 = (1, 0) ∧ w = fun q ↦ (q.1 : ℝ)) ∨ (p0 = (0, 1) ∧ w = fun q ↦ (q.2 : ℝ)) →
        TendstoUniformlyOn (fun k t ↦ (sol (φ k)).c t p0) (fun t ↦ c t p0)
          Filter.atTop (Set.Icc 0 T) := fun w p0 hcase ↦ by
      have hw_le : ∀ q : ℕ × ℕ, 0 ≤ w q ∧ w q ≤ ((q.1 + q.2 : ℕ) : ℝ) := fun q ↦ by
        rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_add_right q.1 q.2)⟩
        · exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_add_left q.2 q.1)⟩
      have hmass_k : ∀ k, ∀ t ≥ 0, (sol (φ k)).c t p0 =
          (∑ q ∈ omegaLe (N (φ k)), w q * c0N (φ k) q) -
            ∑ q ∈ (omegaLe (N (φ k))).filter (fun q ↦ 2 ≤ q.1 + q.2),
              w q * (sol (φ k)).c t q := fun k t ht ↦ by
        have htot : ∑ q ∈ omegaLe (N (φ k)), w q * (sol (φ k)).c t q =
            ∑ q ∈ omegaLe (N (φ k)), w q * c0N (φ k) q := by
          rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact (sol (φ k)).typeIMass_eq (hN_ge2 (φ k)) ht
          · exact (sol (φ k)).typeIIMass_eq (hN_ge2 (φ k)) ht
        have hsp1 := omegaLe_split_filter (le_trans (by decide : 1 ≤ 2) (hN_ge2 (φ k)))
          (fun q ↦ w q * (sol (φ k)).c t q)
        have h1eq : omegaLe 1 = {(1, 0), (0, 1)} := by
          ext ⟨r, s⟩; simp only [mem_omegaLe_iff, Finset.mem_insert, Finset.mem_singleton,
            Prod.ext_iff]; omega
        rw [h1eq, Finset.sum_pair (by decide)] at hsp1; rw [hsp1] at htot
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (dsimp only at htot; norm_num at htot; linarith)
      have hc_p0 : ∀ t ≥ 0, c t p0 =
          (∑' q : Omega, w q.1 * c0 q.1) - ∑' q : Omega, w q.1 * cGe2 t q.1 := fun t _ ↦ by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [c, typeIMass_def]
        · simp [c, typeIIMass_def]
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨M, _, hM_tight⟩ := htail_tight T hT (ε / 4) (by positivity)
      let Sfin : Finset (ℕ × ℕ) := (omegaLe M).filter (fun q ↦ 2 ≤ q.1 + q.2)
      have htail_lim_c : ∀ t ∈ Set.Icc 0 T,
          (∑' q : Omega, w q.1 * cGe2 t q.1) - ∑ q ∈ Sfin, w q * cGe2 t q ≤ ε / 4 := fun t ht ↦ by
        have hsum_w : Summable (fun q : Omega ↦ w q.1 * cGe2 t q.1) :=
          Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (hw_le q.1).1 (hcGe2_nn t ht.1 q.1))
            (fun q ↦ mul_le_mul_of_nonneg_right (hw_le q.1).2 (hcGe2_nn t ht.1 q.1))
            (hcGe2_sum t ht.1)
        have hsum_M : ∑ q ∈ omegaLe M, w q * cGe2 t q = ∑ q ∈ Sfin, w q * cGe2 t q := by
          dsimp only [Sfin]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp only [cGe2]; split_ifs <;> simp
        rw [← hsum_M]
        refine le_of_tendsto ((tendsto_sum_omegaLe (fun q ↦ w q * cGe2 t q) hsum_w).sub
          tendsto_const_nhds) (Filter.eventually_atTop.mpr ⟨M, fun R hRM ↦ ?_⟩)
        rw [omegaLe_split_filter hRM (fun q ↦ w q * cGe2 t q), add_sub_cancel_left]
        have hlimR : Filter.Tendsto (fun k ↦
            ∑ q ∈ (omegaLe R).filter (fun q ↦ M + 1 ≤ q.1 + q.2), w q * (sol (φ k)).c t q)
            Filter.atTop
            (nhds (∑ q ∈ (omegaLe R).filter (fun q ↦ M + 1 ≤ q.1 + q.2), w q * cGe2 t q)) :=
          tendsto_finsetSum _ fun q hq ↦ by
            have hq2 : 2 ≤ q.1 + q.2 := by have := (Finset.mem_filter.mp hq).2; omega
            rw [show cGe2 t q = vge2 q hq2 t from (by dsimp only [cGe2]; simp [hq2])]
            exact ((hvge2 q hq2 t ht.1).tendsto_at ⟨ht.1, le_rfl⟩).const_mul (w q)
        refine le_of_tendsto hlimR ?_
        obtain ⟨KR, hKR⟩ := Filter.tendsto_atTop_atTop.mp (hN_top.comp hφ.tendsto_atTop) R
        filter_upwards [Filter.eventually_ge_atTop KR] with k hk
        have hNR : R ≤ N (φ k) := hKR k hk
        have hsubR : (omegaLe R).filter (fun q ↦ M + 1 ≤ q.1 + q.2) ⊆
            (omegaLe (N (φ k))).filter (fun q ↦ M ≤ q.1 + q.2) := fun q hq ↦ by
          simp only [Finset.mem_filter, mem_omegaLe_iff] at hq ⊢; omega
        exact ((Finset.sum_le_sum fun q _ ↦
            mul_le_mul_of_nonneg_right (hw_le q).2 ((sol (φ k)).nonneg t ht.1 q)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsubR fun q _ _ ↦
            mul_nonneg (Nat.cast_nonneg _) ((sol (φ k)).nonneg t ht.1 q))).trans
          (hM_tight k t ht)
      obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp
        (show Filter.Tendsto (fun k ↦ ∑ q ∈ omegaLe (N (φ k)), w q * c0N (φ k) q)
            Filter.atTop (nhds (∑' q : Omega, w q.1 * c0 q.1)) by
          rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [hinit_mass_lim.1, hinit_mass_lim.2])
        (ε / 4) (by positivity)
      obtain ⟨K2, hK2⟩ := Filter.tendsto_atTop_atTop.mp (hN_top.comp hφ.tendsto_atTop) M
      let den : ℝ := 4 * ((Sfin.card + 1 : ℕ) : ℝ); have hden_pos : 0 < den := by positivity
      have hSfin_unif : ∀ q ∈ Sfin, ∀ᶠ k in Filter.atTop, ∀ t ∈ Set.Icc 0 T,
          |w q * (sol (φ k)).c t q - w q * cGe2 t q| < ε / den := fun q hq ↦ by
        have hq2 : 2 ≤ q.1 + q.2 := (Finset.mem_filter.mp hq).2; have hwq := (hw_le q).1
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hvge2 q hq2 T hT)
          (ε / (den * (w q + 1))) (div_pos hε (mul_pos hden_pos (by linarith)))] with k hk t ht
        have h1 := hk t ht; rw [Real.dist_eq, abs_sub_comm] at h1
        rw [show cGe2 t q = vge2 q hq2 t by dsimp only [cGe2]; simp [hq2], ← mul_sub,
          abs_mul, abs_of_nonneg hwq]
        refine (mul_le_mul_of_nonneg_left h1.le hwq).trans_lt ?_
        rw [← mul_div_assoc, div_lt_div_iff₀ (mul_pos hden_pos (by linarith)) hden_pos]
        nlinarith [mul_pos hε hden_pos]
      filter_upwards [Filter.eventually_ge_atTop (max K1 K2),
        (Filter.eventually_all_finset Sfin).mpr hSfin_unif] with k hk hSk t ht
      have hNM : M ≤ N (φ k) := hK2 k (le_trans (le_max_right _ _) hk)
      have hm_err : |(∑ q ∈ omegaLe (N (φ k)), w q * c0N (φ k) q) -
          ∑' q : Omega, w q.1 * c0 q.1| < ε / 4 := by
        simpa [Real.dist_eq] using hK1 k (le_trans (le_max_left _ _) hk)
      have hfin_err : |(∑ q ∈ Sfin, w q * (sol (φ k)).c t q) - ∑ q ∈ Sfin, w q * cGe2 t q| <
          ε / 4 := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ q ∈ Sfin, (w q * (sol (φ k)).c t q - w q * cGe2 t q)|
            ≤ ∑ q ∈ Sfin, |w q * (sol (φ k)).c t q - w q * cGe2 t q| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q ∈ Sfin, (ε / den) := Finset.sum_le_sum fun q hq ↦ (hSk q hq t ht).le
          _ = (Sfin.card : ℝ) * (ε / den) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ε / 4 := by
              rw [← mul_div_assoc, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
              dsimp only [den]; push_cast; nlinarith
      have htail_k_err : (∑ q ∈ (omegaLe (N (φ k))).filter (fun q ↦ 2 ≤ q.1 + q.2),
            w q * (sol (φ k)).c t q) - ∑ q ∈ Sfin, w q * (sol (φ k)).c t q ≤ ε / 4 := by
        have hun : (omegaLe (N (φ k))).filter (fun q ↦ 2 ≤ q.1 + q.2) =
            Sfin ∪ (omegaLe (N (φ k))).filter (fun q ↦ M + 1 ≤ q.1 + q.2) := by
          ext q; simp only [Finset.mem_union, Finset.mem_filter, mem_omegaLe_iff, Sfin]; omega
        have hdj : Disjoint Sfin ((omegaLe (N (φ k))).filter (fun q ↦ M + 1 ≤ q.1 + q.2)) :=
          Finset.disjoint_left.mpr fun q h1 h2 ↦ by
            simp only [Sfin, Finset.mem_filter, mem_omegaLe_iff] at h1
            simp only [Finset.mem_filter] at h2; omega
        rw [hun, Finset.sum_union hdj, add_sub_cancel_left]
        have hsub' : (omegaLe (N (φ k))).filter (fun q ↦ M + 1 ≤ q.1 + q.2) ⊆
            (omegaLe (N (φ k))).filter (fun q ↦ M ≤ q.1 + q.2) := fun q hq ↦ by
          simp only [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, by omega⟩
        exact ((Finset.sum_le_sum fun q _ ↦
            mul_le_mul_of_nonneg_right (hw_le q).2 ((sol (φ k)).nonneg t ht.1 q)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun q _ _ ↦
            mul_nonneg (Nat.cast_nonneg _) ((sol (φ k)).nonneg t ht.1 q))).trans
          (hM_tight k t ht)
      have htail_k_nn : 0 ≤ (∑ q ∈ (omegaLe (N (φ k))).filter (fun q ↦ 2 ≤ q.1 + q.2),
            w q * (sol (φ k)).c t q) - ∑ q ∈ Sfin, w q * (sol (φ k)).c t q :=
        sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ by
          simp only [Sfin, Finset.mem_filter, mem_omegaLe_iff] at hq ⊢; omega) fun q _ _ ↦
          mul_nonneg (hw_le q).1 ((sol (φ k)).nonneg t ht.1 q))
      have htail_c_nn : 0 ≤ (∑' q : Omega, w q.1 * cGe2 t q.1) - ∑ q ∈ Sfin, w q * cGe2 t q := by
        have hsum_w : Summable (fun q : Omega ↦ w q.1 * cGe2 t q.1) :=
          Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (hw_le q.1).1 (hcGe2_nn t ht.1 q.1))
            (fun q ↦ mul_le_mul_of_nonneg_right (hw_le q.1).2 (hcGe2_nn t ht.1 q.1))
            (hcGe2_sum t ht.1)
        have hsum_M : ∑ q ∈ Sfin, w q * cGe2 t q =
            ∑ q ∈ omegaSubFinset M, w q.1 * cGe2 t q.1 := by
          rw [sum_omegaSubFinset M (fun q ↦ w q * cGe2 t q), Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp only [cGe2]; split_ifs <;> simp
        rw [hsum_M]; exact sub_nonneg.mpr (hsum_w.sum_le_tsum (omegaSubFinset M) fun q _ ↦
          mul_nonneg (hw_le q.1).1 (hcGe2_nn t ht.1 q.1))
      rw [Real.dist_eq, hc_p0 t ht.1, hmass_k k t ht.1]; have h1 := htail_lim_c t ht
      rw [abs_lt] at hm_err hfin_err ⊢; constructor <;> linarith
    by_cases hp10 : p = (1, 0)
    · subst hp10; exact hmon_unif (fun q ↦ (q.1 : ℝ)) (1, 0) (Or.inl ⟨rfl, rfl⟩)
    · by_cases hp01 : p = (0, 1)
      · subst hp01; exact hmon_unif (fun q ↦ (q.2 : ℝ)) (0, 1) (Or.inr ⟨rfl, rfl⟩)
      · have hp2 : 2 ≤ p.1 + p.2 := by
          have := mem_Omega_iff.mp hp; by_contra hlt
          rcases (show (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 1) by omega) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hp10 (Prod.ext h1 h2)
          · exact hp01 (Prod.ext h1 h2)
        exact (hvge2 p hp2 T hT).congr_right fun t _ ↦ by
          dsimp only [c, cGe2]; simp [hp10, hp01, hp2]
  have hc_nn : ∀ t ≥ 0, ∀ p ∈ Omega, 0 ≤ c t p := fun t ht p hp ↦
    ge_of_tendsto ((hunif_all t ht p hp).tendsto_at ⟨ht, le_rfl⟩)
      (Filter.Eventually.of_forall fun k ↦ (sol (φ k)).nonneg t ht p)
  have hc_X : ∀ t ≥ 0, InXPlus (c t) := fun t ht ↦ by
    have hsum_w : Summable (fun p : Omega ↦ ((p.1.1 + p.1.2 : ℕ) : ℝ) * c t p.1) := by
      have hdiff : Summable (fun p : Omega ↦ ((p.1.1 + p.1.2 : ℕ) : ℝ) * c t p.1 -
          ((p.1.1 + p.1.2 : ℕ) : ℝ) * cGe2 t p.1) :=
        summable_of_ne_finset_zero (s := omegaSubFinset 1) fun p hp ↦ by
          have hp2 : 2 ≤ p.1.1 + p.1.2 := by
            have h1 := p.2; simp only [mem_omegaSubFinset_iff] at hp; omega
          have hne10 : p.1 ≠ (1, 0) := fun h ↦ by rw [h] at hp2; simp at hp2
          have hne01 : p.1 ≠ (0, 1) := fun h ↦ by rw [h] at hp2; simp at hp2
          dsimp only [c]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne10),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne01), sub_self]
      simpa using hdiff.add (hcGe2_sum t ht)
    exact ⟨hc_nn t ht,
      Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hc_nn t ht p.1 p.2))
        (fun p ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right p.1.1 p.1.2))
          (hc_nn t ht p.1 p.2)) hsum_w,
      Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hc_nn t ht p.1 p.2))
        (fun p ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left p.1.2 p.1.1))
          (hc_nn t ht p.1 p.2)) hsum_w⟩
  have hc_mass : ∀ t ≥ 0, typeIMass (c t) = typeIMass c0 ∧ typeIIMass (c t) = typeIIMass c0 :=
    fun t ht ↦ by
      have hsplit_w : ∀ (w : ℕ × ℕ → ℝ) (p0 : ℕ × ℕ),
          (p0 = (1, 0) ∧ w = fun q ↦ (q.1 : ℝ)) ∨ (p0 = (0, 1) ∧ w = fun q ↦ (q.2 : ℝ)) →
          ∑' q : Omega, w q.1 * c t q.1 = c t p0 + ∑' q : Omega, w q.1 * cGe2 t q.1 :=
        fun w p0 hcase ↦ by
          have hsc : Summable (fun q : Omega ↦ w q.1 * c t q.1) := by
            rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact (hc_X t ht).summable_fst
            · exact (hc_X t ht).summable_snd
          have hsg : Summable (fun q : Omega ↦ w q.1 * cGe2 t q.1) := by
            rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Summable.of_nonneg_of_le
                (fun q ↦ mul_nonneg (Nat.cast_nonneg _) (hcGe2_nn t ht q.1))
                (fun q ↦ mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (Nat.le_add_right q.1.1 q.1.2)) (hcGe2_nn t ht q.1))
                (hcGe2_sum t ht)
            · exact Summable.of_nonneg_of_le
                (fun q ↦ mul_nonneg (Nat.cast_nonneg _) (hcGe2_nn t ht q.1))
                (fun q ↦ mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (Nat.le_add_left q.1.2 q.1.1)) (hcGe2_nn t ht q.1))
                (hcGe2_sum t ht)
          have hfin1 : ∑ p ∈ omegaSubFinset 1, w p.1 * c t p.1 = c t p0 := by
            rw [sum_omegaSubFinset 1 (fun p ↦ w p * c t p),
              show omegaLe 1 = {(1, 0), (0, 1)} by
                ext ⟨r, s⟩; simp only [mem_omegaLe_iff, Finset.mem_insert, Finset.mem_singleton,
                  Prod.ext_iff]; omega,
              Finset.sum_pair (by decide)]
            rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          have hfinG : ∑ p ∈ omegaSubFinset 1, w p.1 * cGe2 t p.1 = 0 :=
            Finset.sum_eq_zero fun p hp ↦ by
              have hle1 : p.1.1 + p.1.2 ≤ 1 := mem_omegaSubFinset_iff.mp hp
              dsimp only [cGe2]; rw [dite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
          have hcompl :
              (∑' p : ((omegaSubFinset 1 : Set Omega)ᶜ : Set Omega), w p.1.1 * c t p.1.1) =
              ∑' p : ((omegaSubFinset 1 : Set Omega)ᶜ : Set Omega), w p.1.1 * cGe2 t p.1.1 :=
            tsum_congr fun p ↦ by
              have hp2 : 2 ≤ p.1.1.1 + p.1.1.2 := by
                have h1 := p.1.2; have h2 : p.1 ∉ omegaSubFinset 1 := p.2
                simp only [mem_omegaSubFinset_iff] at h2; omega
              have hne10 : p.1.1 ≠ (1, 0) := fun h ↦ by rw [h] at hp2; simp at hp2
              have hne01 : p.1.1 ≠ (0, 1) := fun h ↦ by rw [h] at hp2; simp at hp2
              dsimp only [c]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne10),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hne01)]
          rw [← hsc.sum_add_tsum_compl (s := omegaSubFinset 1), hfin1, hcompl,
            ← hsg.sum_add_tsum_compl (s := omegaSubFinset 1), hfinG, zero_add]
      exact ⟨by rw [typeIMass_def, hsplit_w _ (1, 0) (Or.inl ⟨rfl, rfl⟩)]; dsimp only [c]; simp,
        by rw [typeIIMass_def, hsplit_w _ (0, 1) (Or.inr ⟨rfl, rfl⟩)]; dsimp only [c]; simp⟩
  have hc_init : ∀ p ∈ Omega, c 0 p = c0 p := fun p hp ↦ by
    have h1 := (hunif_all 0 le_rfl p hp).tendsto_at ⟨le_rfl, le_rfl⟩
    have h2 := (hc0N_lim p hp).comp hφ.tendsto_atTop
    have hev : ∀ᶠ k in Filter.atTop, (sol (φ k)).c 0 p = c0N (φ k) p := by
      obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp (hN_top.comp hφ.tendsto_atTop) (p.1 + p.2)
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      exact (sol (φ k)).init p (mem_omegaLe_iff.mpr ⟨mem_Omega_iff.mp hp, hK k hk⟩)
    exact tendsto_nhds_unique (h1.congr' hev) h2
  have hc_cont : ∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) (Set.Ici 0) := fun p hp t ht ↦ by
    have ht0 : 0 ≤ t := ht
    have hT : ContinuousOn (fun τ ↦ c τ p) (Set.Icc 0 (t + 1)) :=
      (hunif_all (t + 1) (by linarith) p hp).continuousOn
        ((Filter.Eventually.of_forall fun k ↦ by
          by_cases hpN : p ∈ omegaLe (N (φ k))
          · exact fun τ hτ ↦ ((sol (φ k)).hasDerivAt τ hτ.1 p hpN).continuousAt.continuousWithinAt
          · exact continuousOn_const.congr fun τ _ ↦ (sol (φ k)).support τ p hpN).frequently)
    have hnhds : Set.Icc 0 (t + 1) ∈ nhdsWithin t (Set.Ici 0) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio (t + 1), Iio_mem_nhds (by linarith), fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
    exact (hT t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  have hbdNorm_conv : ∀ t ≥ 0,
      Filter.Tendsto (fun k ↦ bdNorm (fun p ↦ (sol (φ k)).c t p - c t p))
        Filter.atTop (nhds 0) := fun t ht ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M1, _, hM1⟩ := htail_tight t ht (ε / 3) (by positivity)
    obtain ⟨M2, _, hM2⟩ := exists_tailMass_le (hc_X t ht) (ε := ε / 3) (by positivity)
    let M : ℕ := max M1 M2
    have hfin_lim : Filter.Tendsto (fun k ↦
        ∑ p ∈ omegaLe M, ((p.1 + p.2 : ℕ) : ℝ) * |(sol (φ k)).c t p - c t p|)
        Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∑ p ∈ omegaLe M, ((p.1 + p.2 : ℕ) : ℝ) * |c t p - c t p| by simp]
      exact tendsto_finsetSum _ fun p hp ↦
        ((((hunif_all t ht p (mem_Omega_of_mem_omegaLe hp)).tendsto_at ⟨ht, le_rfl⟩).sub
          tendsto_const_nhds).abs).const_mul _
    obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 3) (by positivity)
    obtain ⟨K2, hK2⟩ := Filter.tendsto_atTop_atTop.mp (hN_top.comp hφ.tendsto_atTop) M
    refine ⟨max K1 K2, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (bdNorm_nonneg _)]
    have hsum_k : Summable (fun p : Omega ↦ ((p.1.1 + p.1.2 : ℕ) : ℝ) * (sol (φ k)).c t p.1) :=
      summable_of_ne_finset_zero (s := omegaSubFinset (N (φ k))) fun p hp ↦ by
        have hnot : p.1 ∉ omegaLe (N (φ k)) := fun hle ↦
          hp (by simp only [mem_omegaSubFinset_iff]; exact (mem_omegaLe_iff.mp hle).2)
        simp [(sol (φ k)).support t p.1 hnot]
    have hsum_diff : Summable (fun p : Omega ↦
        ((p.1.1 + p.1.2 : ℕ) : ℝ) * |(sol (φ k)).c t p.1 - c t p.1|) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
        (fun p ↦ by
          have htri := abs_sub ((sol (φ k)).c t p.1) (c t p.1)
          rw [abs_of_nonneg ((sol (φ k)).nonneg t ht p.1),
            abs_of_nonneg (hc_nn t ht p.1 p.2)] at htri
          have := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (p.1.1 + p.1.2)); linarith)
        (hsum_k.add (hc_X t ht).summable_weighted)
    rw [bdNorm_def, ← hsum_diff.sum_add_tsum_compl (s := omegaSubFinset M),
      sum_omegaSubFinset M (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) * |(sol (φ k)).c t p - c t p|)]
    have hpart1 : ∑ p ∈ omegaLe M, ((p.1 + p.2 : ℕ) : ℝ) * |(sol (φ k)).c t p - c t p| < ε / 3 := by
      have h := hK1 k (le_trans (le_max_left _ _) hk)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))] at h
    have hle_sum : ∑' p : ((omegaSubFinset M : Set Omega)ᶜ : Set Omega),
        ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * |(sol (φ k)).c t p.1.1 - c t p.1.1| ≤
        (∑' p : ((omegaSubFinset M : Set Omega)ᶜ : Set Omega),
          ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * (sol (φ k)).c t p.1.1) +
        ∑' p : ((omegaSubFinset M : Set Omega)ᶜ : Set Omega),
          ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * c t p.1.1 := by
      have hk_c : Summable (fun p : ((omegaSubFinset M : Set Omega)ᶜ : Set Omega) ↦
          ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * (sol (φ k)).c t p.1.1) := hsum_k.subtype _
      have hc_c : Summable (fun p : ((omegaSubFinset M : Set Omega)ᶜ : Set Omega) ↦
          ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * c t p.1.1) := (hc_X t ht).summable_weighted.subtype _
      rw [← hk_c.tsum_add hc_c]
      refine (hsum_diff.subtype _).tsum_le_tsum (fun p ↦ ?_) (hk_c.add hc_c)
      have htri := abs_sub ((sol (φ k)).c t p.1.1) (c t p.1.1)
      rw [abs_of_nonneg ((sol (φ k)).nonneg t ht p.1.1),
        abs_of_nonneg (hc_nn t ht p.1.1 p.1.2)] at htri
      have := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (p.1.1.1 + p.1.1.2)); linarith
    have hk_tail : ∑' p : ((omegaSubFinset M : Set Omega)ᶜ : Set Omega),
        ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * (sol (φ k)).c t p.1.1 ≤ ε / 3 := by
      have hts_eq : ∑' p : ((omegaSubFinset M : Set Omega)ᶜ : Set Omega),
          ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * (sol (φ k)).c t p.1.1 =
          ∑ p ∈ (omegaLe (N (φ k))).filter (fun p ↦ M + 1 ≤ p.1 + p.2),
            ((p.1 + p.2 : ℕ) : ℝ) * (sol (φ k)).c t p := by
        rw [tsum_eq_sum (s := (omegaSubFinset (N (φ k))).subtype _) (fun p hp ↦ by
          have hnot : p.1.1 ∉ omegaLe (N (φ k)) := fun hle ↦
            hp (by simp only [Finset.mem_subtype, mem_omegaSubFinset_iff]
                   exact (mem_omegaLe_iff.mp hle).2)
          rw [(sol (φ k)).support t p.1.1 hnot, mul_zero])]
        refine Finset.sum_bij (fun p _ ↦ p.1.1) (fun p hp ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_subtype, mem_omegaSubFinset_iff] at hp
          have hnotM : ¬ p.1.1.1 + p.1.1.2 ≤ M := by
            have h2 : p.1 ∉ omegaSubFinset M := p.2
            simp only [mem_omegaSubFinset_iff] at h2; exact h2
          simp only [Finset.mem_filter, mem_omegaLe_iff]; exact ⟨⟨p.1.2, hp⟩, by omega⟩
        · simp only [Finset.mem_filter, mem_omegaLe_iff] at hp
          exact ⟨⟨⟨p, hp.1.1⟩, by
              change ⟨p, hp.1.1⟩ ∉ omegaSubFinset M; simp only [mem_omegaSubFinset_iff]; omega⟩,
            by simp only [Finset.mem_subtype, mem_omegaSubFinset_iff]; exact hp.1.2, rfl⟩
      rw [hts_eq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
        simp only [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, le_trans (le_max_left M1 M2) (Nat.le_of_succ_le hp.2)⟩) fun p _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) ((sol (φ k)).nonneg t ht p)).trans (hM1 k t ⟨ht, le_rfl⟩)
    have hc_tail : ∑' p : ((omegaSubFinset M : Set Omega)ᶜ : Set Omega),
        ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * c t p.1.1 ≤ ε / 3 := by
      let e : ((omegaSubFinset M : Set Omega)ᶜ : Set Omega) ≃
          {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ M + 1 ≤ p.1 + p.2} :=
        { toFun := fun q ↦ ⟨q.1.1, q.1.2, by
            have h2 : q.1 ∉ omegaSubFinset M := q.2
            simp only [mem_omegaSubFinset_iff] at h2; omega⟩
          invFun := fun q ↦ ⟨⟨q.1, q.2.1⟩, by
            change ⟨q.1, q.2.1⟩ ∉ omegaSubFinset M; simp only [mem_omegaSubFinset_iff]; omega⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [show ∑' p : ((omegaSubFinset M : Set Omega)ᶜ : Set Omega),
          ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * c t p.1.1 = tailMass (M + 1) (c t) by
        rw [tailMass_def, ← e.tsum_eq]; rfl]
      exact (tailMass_anti (hc_X t ht)
        (le_trans (le_max_right M1 M2) (Nat.le_succ M))).trans hM2
    linarith
  have hge2_mild : ∀ t ≥ 0, ∀ p : ℕ × ℕ, 2 ≤ p.1 + p.2 →
      c t p = c0 p - ∫ τ in (0 : ℝ)..t,
        (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p) :=
    fun _ ht _ hp2 ↦ pass_ge2_mild hN_top hφ sol hG₀_nn hcoord_le hc_init hunif_all ht hp2
  have hW_int : ∀ t ≥ 0,
      (∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)),
        Summable (fun p : Omega ↦ (a p.1 + aDot p.1) * c τ p.1 +
          b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
          bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) ∧
      MeasureTheory.IntegrableOn (fun τ ↦ ∑' p : Omega, ((a p.1 + aDot p.1) * c τ p.1 +
        b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
        bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) (Set.Icc 0 t) MeasureTheory.volume :=
    fun _ ht ↦ pass_integrable_W hRates hC hC_nn hN_ge2 hN_top hφ sol hmass_le_G0 hcoord_le
      hc_nn hc_X hc_mass hc_cont hunif_all ht
  have hcB : ∀ t ≥ 0, bdNorm (c t) ≤ typeIMass c0 + typeIIMass c0 := fun t ht ↦ by
    rw [bdNorm_eq_add_masses (hc_X t ht), (hc_mass t ht).1, (hc_mass t ht).2]
  have hGlobal : IsGlobalMildSolution a aDot b bDot c0 c := by
    rw [isGlobalMildSolution_def, isMildSolution_def]
    refine ⟨by simp, fun t ht ↦ hc_X t (by simpa using ht), hc_init,
      fun p hp ↦ by simpa only [timeDom_top] using hc_cont p hp,
      ⟨typeIMass c0 + typeIIMass c0, fun t ht ↦ hcB t (by simpa using ht)⟩,
      fun t ht ↦ hW_int t (by simpa using ht), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := by simpa using ht
    obtain ⟨h10, h01⟩ := recover_monomer_eq hRates hc_X hcB hc_init hc_cont hc_mass hW_int
      hge2_mild ht0
    exact ⟨h10, h01, hge2_mild t ht0⟩
  exact ⟨φ, hφ, c, hGlobal, hunif_all, hbdNorm_conv⟩

end Papers.arxiv_2609_29891
