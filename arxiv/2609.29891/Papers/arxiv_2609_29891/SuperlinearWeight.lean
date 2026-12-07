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

public import Papers.arxiv_2609_29891.TruncatedODE

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# De la Vallée Poussin Superlinear Weight for $X^+$

This module constructs a convex superlinear weight $g : \mathbb{N} \to \mathbb{R}$ adapted to any
initial datum $c^0 \in X^+$ (`exists_superlinear_weight`), together with basic tail-mass
approximation helpers (`tendsto_sum_omegaLe`, `exists_tailMass_le`, `tailMass_anti`) under
standard Lean axioms.

## Main declarations

* `tendsto_sum_omegaLe`: convergence of truncated sums $\sum_{p \in \Omega_{\le N}} F_p$ to
  $\sum_{p \in \Omega} F_p$ for summable $F$.
* `exists_tailMass_le`: vanishing tail mass $\mathrm{tailMass}_M(c^0) \le \varepsilon$ for
  $c^0 \in X^+$.
* `tailMass_anti`: antitonicity of `tailMass` with respect to the cutoff index.
* `exists_superlinear_weight`: de la Vallée Poussin construction of a superlinear weight $g$ with
  $g(1) = 1$, $1 \le g(n+1) - g(n)$, $n (g(n+1) - g(n)) \le 2 g(n)$, $g(n)/n \to \infty$, and
  $\sum_{p \in \Omega} g(r+s) c^0_p < \infty$.

## Source correspondence

* De la Vallée Poussin superlinear moment method underlying Theorem 1.2 (`mcBDCauchy`):
  `Introduction.tex` lines 76–78 (`arXiv:2609.29891v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

/-! ### Truncated Sum Convergence and Tail Mass Estimates -/

/-- For any summable function $F$ on $\Omega$, the truncated sums $\sum_{p \in \Omega_{\le N}} F_p$
converge to $\sum_{p \in \Omega} F_p$ as $N \to \infty$. -/
lemma tendsto_sum_omegaLe (F : ℕ × ℕ → ℝ) (hF : Summable (fun p : Omega ↦ F p.1)) :
    Filter.Tendsto (fun N ↦ ∑ p ∈ omegaLe N, F p) Filter.atTop (nhds (∑' p : Omega, F p.1)) :=
  (hF.hasSum.comp (Filter.tendsto_atTop_finset_of_monotone
    (fun _ _ hMN _ hp ↦ by simp only [mem_omegaSubFinset_iff] at hp ⊢; exact hp.trans hMN)
    fun p ↦ ⟨p.1.1 + p.1.2, by simp⟩)).congr fun N ↦ sum_omegaSubFinset N F

/-- Every configuration $c^0 \in X^+$ has arbitrarily small tail mass above a large cutoff $M$. -/
lemma exists_tailMass_le {c0 : ℕ × ℕ → ℝ} (hc0 : InXPlus c0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ tailMass M c0 ≤ ε := by
  have ht := tendsto_sum_omegaLe (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) * c0 p) hc0.summable_weighted
  have hts : ∑' p : Omega, ((p.1.1 + p.1.2 : ℕ) : ℝ) * c0 p.1 = bdNorm c0 := by
    rw [bdNorm_def]; exact tsum_congr fun p ↦ by rw [abs_of_nonneg (hc0.nonneg p.2)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hts ▸ ht) ε hε
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  have htr : ∑ p ∈ omegaLe N, ((p.1 + p.2 : ℕ) : ℝ) * c0 p =
      typeIMassTrunc N c0 + typeIIMassTrunc N c0 := by
    rw [typeIMassTrunc_def, typeIIMassTrunc_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hdist := hN N le_rfl
  rw [Real.dist_eq, htr, bdNorm_eq_trunc_add_tail hc0 N] at hdist
  have hnn : 0 ≤ tailMass (N + 1) c0 := by
    rw [tailMass_def]; exact tsum_nonneg fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hc0.nonneg p.2.1)
  rw [show typeIMassTrunc N c0 + typeIIMassTrunc N c0 -
      (typeIMassTrunc N c0 + typeIIMassTrunc N c0 + tailMass (N + 1) c0) = -tailMass (N + 1) c0
      by ring, abs_neg, abs_of_nonneg hnn] at hdist
  exact hdist.le

/-- The tail mass `tailMass M c0` of $c^0 \in X^+$ is antitone in the cutoff $M$. -/
lemma tailMass_anti {c0 : ℕ × ℕ → ℝ} (hc0 : InXPlus c0) {M₁ M₂ : ℕ}
    (hM : M₁ ≤ M₂) : tailMass M₂ c0 ≤ tailMass M₁ c0 := by
  rw [tailMass_def, tailMass_def]
  have h1 : Function.Injective (fun q : {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ M₁ ≤ p.1 + p.2} ↦
      (⟨q.1, q.2.1⟩ : Omega)) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; exact Subtype.ext (Subtype.mk.inj h)
  have h2 : Function.Injective (fun q : {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ M₂ ≤ p.1 + p.2} ↦
      (⟨q.1, q.2.1, le_trans hM q.2.2⟩ : {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ M₁ ≤ p.1 + p.2})) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; exact Subtype.ext (Subtype.mk.inj h)
  exact tsum_comp_le_tsum_of_inj (hc0.summable_weighted.comp_injective h1)
    (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hc0.nonneg p.2.1)) h2

/-! ### De la Vallée Poussin Superlinear Weight Construction -/

private def dlvpSeq (M0 : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 2 (M0 0)
  | k + 1 => max (2 * dlvpSeq M0 k) (M0 (k + 1))

private def dlvpWeight (m : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) + ∑ k ∈ Finset.range n, if m k ≤ n then ((n - m k : ℕ) : ℝ) else 0

/-- **De la Vallée Poussin superlinear weight**: for every $c^0 \in X^+$, there exists a
superlinear weight $g : \mathbb{N} \to \mathbb{R}$ with $g(1) = 1$, $1 \le g(n+1) - g(n)$,
$n (g(n+1) - g(n)) \le 2 g(n)$, $g(n)/n \to \infty$, and
$\sum_{p \in \Omega} g(r+s) c^0_p < \infty$. -/
theorem exists_superlinear_weight {c0 : ℕ × ℕ → ℝ} (hc0 : InXPlus c0) :
    ∃ g : ℕ → ℝ, g 1 = 1 ∧ (∀ n : ℕ, 1 ≤ n → 1 ≤ g (n + 1) - g n) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) * (g (n + 1) - g n) ≤ 2 * g n) ∧
      Filter.Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) Filter.atTop Filter.atTop ∧
      Summable (fun p : Omega ↦ g (p.1.1 + p.1.2) * c0 p.1) := by
  choose M0 _ hM0_tail using fun k : ℕ ↦
    exists_tailMass_le hc0 (ε := (1 / 2 : ℝ) ^ k) (by positivity)
  let m : ℕ → ℕ := dlvpSeq M0
  have hm_ge2 : ∀ k, 2 ≤ m k := fun k ↦ by
    induction k with
    | zero => exact le_max_left 2 _
    | succ k _ => exact le_trans (by omega : 2 ≤ 2 * m k) (le_max_left _ _)
  have hm_dbl : ∀ k, 2 * m k ≤ m (k + 1) := fun k ↦ le_max_left _ _
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ by
    have := hm_ge2 k; have := hm_dbl k; omega
  have hm_pow : ∀ k, k + 2 ≤ m k := fun k ↦ by
    induction k with
    | zero => exact hm_ge2 0
    | succ k ih => have := hm_dbl k; omega
  have hm_tail : ∀ k, tailMass (m k) c0 ≤ (1 / 2 : ℝ) ^ k := fun k ↦
    (tailMass_anti hc0 (by cases k <;> exact le_max_right _ _)).trans (hM0_tail k)
  let g : ℕ → ℝ := dlvpWeight m
  have hg_diff : ∀ n, g (n + 1) - g n =
      1 + ∑ k ∈ Finset.range n, if m k ≤ n then (1 : ℝ) else 0 := fun n ↦ by
    have hnot : ¬ m n ≤ n + 1 := by have := hm_pow n; omega
    dsimp only [g, dlvpWeight]
    rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), add_zero]; push_cast
    have hsub : (∑ k ∈ Finset.range n, if m k ≤ n + 1 then ((n + 1 - m k : ℕ) : ℝ) else 0) -
        (∑ k ∈ Finset.range n, if m k ≤ n then ((n - m k : ℕ) : ℝ) else 0) =
        ∑ k ∈ Finset.range n, if m k ≤ n then (1 : ℝ) else 0 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hle : m k ≤ n
      · have hle' : m k ≤ n + 1 := by omega
        simp only [hle, hle', ↓reduceIte]
        have : ((n + 1 - m k : ℕ) : ℝ) = ((n - m k : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : n + 1 - m k = n - m k + 1)
        linarith
      · by_cases heq : m k = n + 1
        · simp [heq]
        · have hnot' : ¬ m k ≤ n + 1 := by omega
          simp [hle, hnot']
    linarith [hsub]
  have hlb : ∀ {K n : ℕ}, K ≤ n → (∀ k < K, 2 * m k ≤ n) →
      (K : ℝ) * ((n : ℝ) / 2) ≤
        ∑ k ∈ Finset.range n, if m k ≤ n then ((n - m k : ℕ) : ℝ) else 0 :=
    fun {K n} hKn h2 ↦ by
      calc (K : ℝ) * ((n : ℝ) / 2) = ∑ _k ∈ Finset.range K, ((n : ℝ) / 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range K, if m k ≤ n then ((n - m k : ℕ) : ℝ) else 0 :=
            Finset.sum_le_sum fun k hk ↦ by
              have h2k := h2 k (Finset.mem_range.mp hk)
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m k ≤ n) h)]
              have : (n : ℝ) ≤ 2 * ((n - m k : ℕ) : ℝ) := by
                exact_mod_cast (by omega : n ≤ 2 * (n - m k))
              linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKn) fun _ _ _ ↦ by
            split_ifs <;> positivity
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · have : ¬ m 0 ≤ 1 := by have := hm_ge2 0; omega
    simp [g, dlvpWeight, this]
  · intro n _; rw [hg_diff n]
    linarith [Finset.sum_nonneg (s := Finset.range n)
      (f := fun k ↦ if m k ≤ n then (1 : ℝ) else 0) fun _ _ ↦ by split_ifs <;> norm_num]
  · intro n _; rw [hg_diff n]
    by_cases hlt0 : n < m 0
    · have hz : ∀ f : ℕ → ℝ, (∑ k ∈ Finset.range n, if m k ≤ n then f k else 0) = 0 := fun f ↦
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := hm_strict.monotone (Nat.zero_le k); omega
      dsimp only [g, dlvpWeight]; rw [hz _, hz _]; linarith
    · push Not at hlt0
      let S := (Finset.range n).filter (fun k ↦ m k ≤ n)
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have := hm_ge2 0; omega), hlt0⟩⟩
      let K := S.max' hS_ne
      have hK_le : m K ≤ n := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hK_lt : n < m (K + 1) := by
        by_contra hge; push Not at hge
        have : K + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (by have := hm_pow (K + 1); omega), hge⟩
        have := Finset.le_max' S _ this; omega
      have hKn : K < n := by have := hm_pow K; omega
      have hfilt : S = Finset.range (K + 1) := by
        ext k; simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨_, hk⟩ ↦ by
            by_contra hge; have := hm_strict.monotone (by omega : K + 1 ≤ k); omega,
          fun hk ↦ ⟨by omega, (hm_strict.monotone (by omega : k ≤ K)).trans hK_le⟩⟩
      have hdiff_eq :
          ∑ k ∈ Finset.range n, (if m k ≤ n then (1 : ℝ) else 0) = ((K + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, show (Finset.range n).filter (fun k ↦ m k ≤ n) = S from rfl,
          hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hsum_ge := hlb hKn.le fun k hk ↦
        (hm_dbl k).trans ((hm_strict.monotone (by omega : k + 1 ≤ K)).trans hK_le)
      rw [hdiff_eq]; dsimp only [g, dlvpWeight]; push_cast at hsum_ge ⊢; linarith
  · rw [Filter.tendsto_atTop_atTop]; intro B
    obtain ⟨K, hK⟩ := exists_nat_gt (max (2 * B) 0)
    refine ⟨2 * m K, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have := hm_ge2 K; exact_mod_cast (by omega : 0 < n)
    have hgn_ge := hlb (by have := hm_pow K; omega : K + 1 ≤ n) fun k hk ↦
      (Nat.mul_le_mul_left 2 (hm_strict.monotone (Nat.lt_succ_iff.mp hk))).trans hn
    rw [le_div_iff₀ hn_pos]; dsimp only [g, dlvpWeight]
    have hK_ge : 2 * B ≤ (K : ℝ) := (le_max_left _ 0).trans hK.le
    have hprod := mul_le_mul_of_nonneg_right
      (by push_cast; linarith : B ≤ 1 + ((K + 1 : ℕ) : ℝ) / 2) hn_pos.le
    push_cast at hgn_ge hprod ⊢; linarith
  · refine summable_of_sum_le (c := bdNorm c0 + 2)
      (fun p ↦ mul_nonneg (add_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)) (hc0.nonneg p.2)) fun u ↦ ?_
    let N : ℕ := u.sup (fun p : Omega ↦ p.1.1 + p.1.2)
    have hsum_le : ∑ p ∈ u, g (p.1.1 + p.1.2) * c0 p.1 ≤
        (∑ p ∈ u, ((p.1.1 + p.1.2 : ℕ) : ℝ) * c0 p.1) +
        ∑ k ∈ Finset.range N, ∑ p ∈ u,
          if m k ≤ p.1.1 + p.1.2 then ((p.1.1 + p.1.2 : ℕ) : ℝ) * c0 p.1 else 0 := by
      rw [← Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      dsimp only [g, dlvpWeight]; rw [add_mul, Finset.sum_mul]
      have hsub := Finset.range_mono (Finset.le_sup (f := fun p : Omega ↦ p.1.1 + p.1.2) hp)
      have hle1 : ∑ k ∈ Finset.range (p.1.1 + p.1.2),
            (if m k ≤ p.1.1 + p.1.2 then ((p.1.1 + p.1.2 - m k : ℕ) : ℝ) else 0) * c0 p.1 ≤
          ∑ k ∈ Finset.range N,
            if m k ≤ p.1.1 + p.1.2 then ((p.1.1 + p.1.2 : ℕ) : ℝ) * c0 p.1 else 0 :=
        (Finset.sum_le_sum fun k _ ↦ by
          split_ifs
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (hc0.nonneg p.2)
          · simp).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
            split_ifs
            · exact mul_nonneg (Nat.cast_nonneg _) (hc0.nonneg p.2)
            · exact le_rfl)
      linarith
    have h1 : ∑ p ∈ u, ((p.1.1 + p.1.2 : ℕ) : ℝ) * c0 p.1 ≤ bdNorm c0 := by
      rw [bdNorm_def, show ∑ p ∈ u, ((p.1.1 + p.1.2 : ℕ) : ℝ) * c0 p.1 =
          ∑ p ∈ u, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |c0 p.1| from
        Finset.sum_congr rfl fun p _ ↦ by rw [abs_of_nonneg (hc0.nonneg p.2)]]
      exact hc0.summable_norm.sum_le_tsum u fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have h2 : ∑ k ∈ Finset.range N, ∑ p ∈ u,
        (if m k ≤ p.1.1 + p.1.2 then ((p.1.1 + p.1.2 : ℕ) : ℝ) * c0 p.1 else 0) ≤ 2 := by
      have hk_le : ∀ k ∈ Finset.range N,
          ∑ p ∈ u, (if m k ≤ p.1.1 + p.1.2 then ((p.1.1 + p.1.2 : ℕ) : ℝ) * c0 p.1 else 0) ≤
            (1 / 2 : ℝ) ^ k := fun k _ ↦ by
        rw [← Finset.sum_filter]
        let uF := u.filter (fun p : Omega ↦ m k ≤ p.1.1 + p.1.2)
        let u' : Finset {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ m k ≤ p.1 + p.2} := uF.attach.map
          ⟨fun q : {x : Omega // x ∈ uF} ↦ ⟨q.1.1, q.1.2, (Finset.mem_filter.mp q.2).2⟩,
            by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
        have hinj : Function.Injective
            (fun q : {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ m k ≤ p.1 + p.2} ↦ (⟨q.1, q.2.1⟩ : Omega)) := by
          rintro ⟨_, _⟩ ⟨_, _⟩ h; exact Subtype.ext (Subtype.mk.inj h)
        have hsum_k := hc0.summable_weighted.comp_injective hinj
        change ∑ p ∈ uF, ((p.1.1 + p.1.2 : ℕ) : ℝ) * c0 p.1 ≤ _
        rw [show ∑ p ∈ uF, ((p.1.1 + p.1.2 : ℕ) : ℝ) * c0 p.1 =
            ∑ p ∈ u', ((p.1.1 + p.1.2 : ℕ) : ℝ) * c0 p.1 from by
          simp only [u', Finset.sum_map]; exact (Finset.sum_attach _ _).symm]
        exact (hsum_k.sum_le_tsum u' fun p _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hc0.nonneg p.2.1)).trans
          (by rw [← tailMass_def]; exact hm_tail k)
      have hgeom := summable_geometric_two.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      rw [tsum_geometric_two] at hgeom
      exact (Finset.sum_le_sum hk_le).trans hgeom
    linarith

end Papers.arxiv_2609_29891
