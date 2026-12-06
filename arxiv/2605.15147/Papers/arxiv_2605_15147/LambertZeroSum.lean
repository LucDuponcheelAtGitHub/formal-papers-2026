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

public import Papers.arxiv_2605_15147.Defs
public import PaperLib.RingTheory.DedekindDomain.DavenportConstant
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lambert's Minimal Zero-Sum Bound and Quantitative Threshold Estimates

This module formalizes the combinatorial and analytic building blocks for Section 5 (*Quantitative
aspects*) of *Improved Ramsey bounds for generalized Schur equations* (`arXiv:2605.15147`) by
Rafael Miyazaki, Eion Mulrenin, Cosmin Pohoata, and Michael Zheng.

All definitions and theorems are proved under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2605_15147.isMinimalZeroSumSeq_exists_pos_of_two_le`,
  `Papers.arxiv_2605_15147.isMinimalZeroSumSeq_exists_neg_of_two_le`, and
  `Papers.arxiv_2605_15147.lambert_card_pos_neg_le`: Lambert's greedy partial-sum reordering
  bound on positive and negative term counts of minimal zero-sum sequences over `ℤ`
  (`IsMinimalZeroSumSeq`).
* `Papers.arxiv_2605_15147.hasBalancedSchurSolution_pair_sub_one` and
  `Papers.arxiv_2605_15147.not_hasBalancedSchurSolution_pair_sub_one_of_lt`: extremal witness
  $A = \{M - 1, M\} \subseteq [M]$ attaining minimum balanced Schur parameter $m = M - 1$.
* `Papers.arxiv_2605_15147.largeIntervalThresholdM0`: the large-interval real parameter
  $m_0(r, b) = \frac{\ln r}{\ln(b / (2 \ln r)) + \ln \ln(b / (2 \ln r))}$.
* `Papers.arxiv_2605_15147.largeInterval_unrounded_counterexample`,
  `Papers.arxiv_2605_15147.largeInterval_unrounded_bound_counterexample`, and
  `Papers.arxiv_2605_15147.exists_lt_pow_of_largeInterval`: concrete counterexamples at
  $(r, b) = (3, 7)$ (where $m_0 < 1$) and $(r, b) = (20, 22)$ (where $1 < m_0 < 2$ yet the
  Theorem 1.1 bound fails for all $1 \le m \le m_0$), together with the ceiling-rounded analytic
  bound $(2m + 1)^r (r!)^{1/m} < b^r$ for some $1 \le m \le \lceil m_0 \rceil$.

## Source correspondence

* Section 5 minimal zero-sum bound (Lambert's theorem, lines 616–627):
  `isMinimalZeroSumSeq_exists_pos_of_two_le`, `isMinimalZeroSumSeq_exists_neg_of_two_le`,
  `lambert_card_pos_neg_le` (stated on `IsMinimalZeroSumSeq` from
  `PaperLib.RingTheory.DedekindDomain.DavenportConstant`).
* Section 5 sharpness remark at $A = \{M - 1, M\}$ (lines 591–592):
  `hasBalancedSchurSolution_pair_sub_one`, `not_hasBalancedSchurSolution_pair_sub_one_of_lt`.
* Section 5 large-interval parameter $m_0$ and analytic estimate (lines 640–651):
  `largeIntervalThresholdM0`, `exists_lt_pow_of_largeInterval`.

## Formalization Notes

In the concluding paragraph of Section 5 (`arXiv:2605.15147`), for $r \ge 3$ and
$b \ge 2 e \ln r$, the real quantity $m_0$ need not be $\ge 1$ (or an integer): at $r = 3$ and
$b = 7 \ge 2 e \ln 3 \approx 5.973$, one has $m_0 \approx 0.841 < 1$, so no positive integer $m$
satisfies $m \le m_0$ (`largeInterval_unrounded_counterexample`). Even when $m_0 > 1$, the
displayed chain writes $(2m_0)^r$ in place of $(2m + 1)^r$ and treats $m_0$ as if it were an
integer; at $r = 20$ and $b = 22 \ge 2 e \ln 20$, one has $1 < m_0 < 2$, yet for every integer
$1 \le m \le m_0$ (namely $m = 1$), $(2m + 1)^r (r!)^{1/m} > b^r$
(`largeInterval_unrounded_bound_counterexample`). Replacing $m \le m_0$ by
$1 \le m \le \lceil m_0 \rceil$ restores the strict inequality $(2m + 1)^r (r!)^{1/m} < b^r$
for all $r \ge 3$ and $b \ge 2 e \ln r$ (`exists_lt_pow_of_largeInterval`).
-/

public section

namespace Papers.arxiv_2605_15147

/-! ### Minimal zero-sum sequences over `ℤ` and Lambert's bound -/

/-- Every minimal zero-sum sequence `d : Fin k → ℤ` of length `k ≥ 2` has at least one positive
entry. -/
theorem isMinimalZeroSumSeq_exists_pos_of_two_le {k : ℕ} {d : Fin k → ℤ}
    (hd : IsMinimalZeroSumSeq d) (hk : 2 ≤ k) : ∃ i : Fin k, 0 < d i := by
  by_contra! hle
  have hlt : ∀ i : Fin k, d i < 0 := fun i ↦
    lt_of_le_of_ne (hle i) (hd.ne_zero hk i)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_neg : ∑ i : Fin k, d i < 0 := Finset.sum_neg (fun i _ ↦ hlt i) hne
  exact absurd (isZeroSumSeq_iff.mp hd.isZeroSumSeq) (ne_of_lt hsum_neg)

/-- Every minimal zero-sum sequence `d : Fin k → ℤ` of length `k ≥ 2` has at least one negative
entry. -/
theorem isMinimalZeroSumSeq_exists_neg_of_two_le {k : ℕ} {d : Fin k → ℤ}
    (hd : IsMinimalZeroSumSeq d) (hk : 2 ≤ k) : ∃ i : Fin k, d i < 0 := by
  by_contra! hge
  have hgt : ∀ i : Fin k, 0 < d i := fun i ↦
    lt_of_le_of_ne (hge i) (hd.ne_zero hk i).symm
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_pos : 0 < ∑ i : Fin k, d i := Finset.sum_pos (fun i _ ↦ hgt i) hne
  exact absurd (isZeroSumSeq_iff.mp hd.isZeroSumSeq) (ne_of_gt hsum_pos)

private lemma sum_filter_lt_castSucc {r : ℕ} (g : Fin (r + 1) → ℤ) (t : Fin r) :
    ∑ j ∈ (Finset.univ : Finset (Fin (r + 1))).filter (· < Fin.castSucc t), g j =
      ∑ j ∈ (Finset.univ : Finset (Fin r)).filter (· < t), g (Fin.castSucc j) := by
  have himg : (Finset.univ : Finset (Fin (r + 1))).filter (· < Fin.castSucc t) =
      ((Finset.univ : Finset (Fin r)).filter (· < t)).image Fin.castSucc := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨⟨x.1, lt_trans hx t.2⟩, ?_, ?_⟩
      · exact hx
      · ext; rfl
    · rintro ⟨j, hj, rfl⟩
      exact Fin.castSucc_lt_castSucc_iff.mpr hj
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective r h)]

private lemma sum_filter_lt_last {r : ℕ} (g : Fin (r + 1) → ℤ) :
    ∑ j ∈ (Finset.univ : Finset (Fin (r + 1))).filter (· < Fin.last r), g j =
      ∑ j : Fin r, g (Fin.castSucc j) := by
  have himg : (Finset.univ : Finset (Fin (r + 1))).filter (· < Fin.last r) =
      (Finset.univ : Finset (Fin r)).image Fin.castSucc := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨⟨x.1, hx⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact Fin.castSucc_lt_last j
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective r h)]

/-- **Lambert's minimal zero-sum theorem**: if `d : Fin k → ℤ` (`2 ≤ k`) is a minimal zero-sum
sequence with all positive entries bounded above by `a` and all negative entries bounded below by
`-b`, then at most `b` entries of `d` are positive, at most `a` entries of `d` are negative, and
`k ≤ a + b`. -/
theorem lambert_card_pos_neg_le {k : ℕ} {d : Fin k → ℤ}
    (hd : IsMinimalZeroSumSeq d) (hk : 2 ≤ k) {a b : ℤ}
    (ha : ∀ i, 0 < d i → d i ≤ a) (hb : ∀ i, d i < 0 → -d i ≤ b) :
    ((Finset.univ.filter fun i : Fin k ↦ 0 < d i).card : ℤ) ≤ b ∧
      ((Finset.univ.filter fun i : Fin k ↦ d i < 0).card : ℤ) ≤ a ∧
      (k : ℤ) ≤ a + b := by
  classical
  have hd_sum : ∑ i : Fin k, d i = 0 := isZeroSumSeq_iff.mp hd.isZeroSumSeq
  have hd_min : ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, d i ≠ 0 :=
    fun I hne hproper hsum ↦
      hproper ((isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp hd).2 I hne hsum)
  have ha_pos : 1 ≤ a := by
    obtain ⟨i, hi⟩ := isMinimalZeroSumSeq_exists_pos_of_two_le hd hk
    have := ha i hi
    omega
  have hb_pos : 1 ≤ b := by
    obtain ⟨i, hi⟩ := isMinimalZeroSumSeq_exists_neg_of_two_le hd hk
    have := hb i hi
    omega
  have hd_ne : ∀ i : Fin k, d i ≠ 0 := hd.ne_zero hk
  have hex : ∀ r : ℕ, r ≤ k →
      ∃ f : Fin r → Fin k, Function.Injective f ∧
        ∀ t : Fin r,
          let st : ℤ := ∑ j ∈ Finset.univ.filter (· < t), d (f j);
          -b < st ∧ st ≤ a ∧ (0 < d (f t) ↔ st ≤ 0) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun t ↦ Fin.elim0 t⟩
    | succ r ih =>
      intro hr1
      obtain ⟨f, hf_inj, hf_prop⟩ := ih (by omega)
      let S : Finset (Fin k) := Finset.univ.image f
      have hS_card : S.card = r := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      let sr : ℤ := ∑ j : Fin r, d (f j)
      have hsr_eq_S : sr = ∑ i ∈ S, d i :=
        (Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)).symm
      have hsr_compl : ∑ i ∈ Sᶜ, d i = -sr := by
        have htot : ∑ i ∈ S, d i + ∑ i ∈ Sᶜ, d i = 0 := by
          rw [Finset.sum_add_sum_compl, hd_sum]
        omega
      have hsr_bounds : -b < sr ∧ sr ≤ a := by
        rcases eq_or_ne r 0 with rfl | hr_ne
        · simp only [sr, Finset.univ_eq_empty, Finset.sum_empty]
          omega
        · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne
          have hlast_prop := hf_prop (Fin.last r')
          dsimp only at hlast_prop
          rw [sum_filter_lt_last] at hlast_prop
          have hsr_split : sr = (∑ j : Fin r', d (f (Fin.castSucc j))) + d (f (Fin.last r')) :=
            Fin.sum_univ_castSucc (fun j ↦ d (f j))
          have hne_last : d (f (Fin.last r')) ≠ 0 := hd_ne (f (Fin.last r'))
          by_cases hle0 : (∑ j : Fin r', d (f (Fin.castSucc j))) ≤ 0
          · have hpos_last : 0 < d (f (Fin.last r')) := hlast_prop.2.2.mpr hle0
            have hle_a : d (f (Fin.last r')) ≤ a := ha _ hpos_last
            omega
          · have hnot_pos : ¬ 0 < d (f (Fin.last r')) := fun hp ↦ hle0 (hlast_prop.2.2.mp hp)
            have hneg_last : d (f (Fin.last r')) < 0 := by omega
            have hle_b : -d (f (Fin.last r')) ≤ b := hb _ hneg_last
            omega
      have hnext : ∃ x : Fin k, x ∈ Sᶜ ∧ (0 < d x ↔ sr ≤ 0) := by
        by_cases hsr_le : sr ≤ 0
        · rcases eq_or_ne r 0 with rfl | hr_ne
          · obtain ⟨x, hx⟩ := isMinimalZeroSumSeq_exists_pos_of_two_le hd hk
            refine ⟨x, ?_, by simp [hx, hsr_le]⟩
            simp [S]
          · have hS_nonempty : S.Nonempty := ⟨f ⟨0, by omega⟩, by simp [S]⟩
            have hS_ne_univ : S ≠ Finset.univ := by
              intro huniv
              rw [huniv, Finset.card_univ, Fintype.card_fin] at hS_card
              omega
            have hsr_ne : sr ≠ 0 := by
              rw [hsr_eq_S]
              exact hd_min S hS_nonempty hS_ne_univ
            have hsum_pos : 0 < ∑ i ∈ Sᶜ, d i := by omega
            have hex_pos : ∃ x ∈ Sᶜ, 0 < d x := by
              by_contra! hall
              have hle : ∑ i ∈ Sᶜ, d i ≤ 0 := Finset.sum_nonpos hall
              omega
            obtain ⟨x, hxS, hdx⟩ := hex_pos
            exact ⟨x, hxS, by simp [hdx, hsr_le]⟩
        · have hsum_neg : ∑ i ∈ Sᶜ, d i < 0 := by omega
          have hex_neg : ∃ x ∈ Sᶜ, d x < 0 := by
            by_contra! hall
            have hge : 0 ≤ ∑ i ∈ Sᶜ, d i := Finset.sum_nonneg hall
            omega
          obtain ⟨x, hxS, hdx⟩ := hex_neg
          refine ⟨x, hxS, ?_⟩
          have hnot : ¬ 0 < d x := by omega
          simp [hnot, hsr_le]
      obtain ⟨x_next, hx_compl, hx_iff⟩ := hnext
      have hx_not_mem : x_next ∉ S := Finset.mem_compl.mp hx_compl
      let f' : Fin (r + 1) → Fin k := Fin.snoc f x_next
      refine ⟨f', ?_, ?_⟩
      · intro u v
        refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u
        · refine Fin.lastCases (fun _ ↦ rfl) (fun v₀ huv ↦ ?_) v
          simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at huv
          exact (hx_not_mem (huv ▸ Finset.mem_image_of_mem f (Finset.mem_univ v₀))).elim
        · refine Fin.lastCases (fun huv ↦ ?_) (fun v₀ huv ↦ ?_) v
          · simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at huv
            exact (hx_not_mem (huv.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ u₀))).elim
          · simp only [f', Fin.snoc_castSucc] at huv
            exact congrArg Fin.castSucc (hf_inj huv)
      · intro t
        refine Fin.lastCases ?_ (fun t₀ ↦ ?_) t
        · dsimp only
          rw [sum_filter_lt_last]
          simp only [f', Fin.snoc_castSucc, Fin.snoc_last]
          exact ⟨hsr_bounds.1, hsr_bounds.2, hx_iff⟩
        · dsimp only
          rw [sum_filter_lt_castSucc]
          simp only [f', Fin.snoc_castSucc]
          exact hf_prop t₀
  obtain ⟨f, hf_inj, hf_prop⟩ := hex k le_rfl
  let s : Fin k → ℤ := fun t ↦ ∑ j ∈ Finset.univ.filter (· < t), d (f j)
  have hs_inj : Function.Injective s := by
    intro u v huv
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exfalso
      let J : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ u ≤ j ∧ j < v)
      have hsplit : Finset.univ.filter (· < v) = Finset.univ.filter (· < u) ∪ J := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, J]
        omega
      have hdisj : Disjoint (Finset.univ.filter (· < u)) J := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, J] at hj1 hj2
        omega
      have hJ_sum : ∑ j ∈ J, d (f j) = 0 := by
        have h1 : s v = s u + ∑ j ∈ J, d (f j) := by
          dsimp only [s]
          rw [hsplit, Finset.sum_union hdisj]
        omega
      have himg_sum : ∑ i ∈ J.image f, d i = 0 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h), hJ_sum]
      have himg_ne : (J.image f).Nonempty := by
        refine ⟨f u, Finset.mem_image_of_mem f ?_⟩
        simp [J, hlt]
      have himg_proper : J.image f ≠ Finset.univ := by
        intro huniv
        have hcard1 : (J.image f).card = J.card := Finset.card_image_of_injective J hf_inj
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard1
        have hv_not : v ∉ J := by simp [J]
        have hlt_card : J.card < (Finset.univ : Finset (Fin k)).card :=
          Finset.card_lt_card
            (Finset.ssubset_univ_iff.mpr (fun hJ ↦ hv_not (hJ.symm ▸ Finset.mem_univ v)))
        rw [Finset.card_univ, Fintype.card_fin] at hlt_card
        omega
      exact hd_min (J.image f) himg_ne himg_proper himg_sum
    · rfl
    · exfalso
      let J : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ v ≤ j ∧ j < u)
      have hsplit : Finset.univ.filter (· < u) = Finset.univ.filter (· < v) ∪ J := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, J]
        omega
      have hdisj : Disjoint (Finset.univ.filter (· < v)) J := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, J] at hj1 hj2
        omega
      have hJ_sum : ∑ j ∈ J, d (f j) = 0 := by
        have h1 : s u = s v + ∑ j ∈ J, d (f j) := by
          dsimp only [s]
          rw [hsplit, Finset.sum_union hdisj]
        omega
      have himg_sum : ∑ i ∈ J.image f, d i = 0 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h), hJ_sum]
      have himg_ne : (J.image f).Nonempty := by
        refine ⟨f v, Finset.mem_image_of_mem f ?_⟩
        simp [J, hgt]
      have himg_proper : J.image f ≠ Finset.univ := by
        intro huniv
        have hcard1 : (J.image f).card = J.card := Finset.card_image_of_injective J hf_inj
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard1
        have hu_not : u ∉ J := by simp [J]
        have hlt_card : J.card < (Finset.univ : Finset (Fin k)).card :=
          Finset.card_lt_card
            (Finset.ssubset_univ_iff.mpr (fun hJ ↦ hu_not (hJ.symm ▸ Finset.mem_univ u)))
        rw [Finset.card_univ, Fintype.card_fin] at hlt_card
        omega
      exact hd_min (J.image f) himg_ne himg_proper himg_sum
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  let e : Fin k ≃ Fin k := Equiv.ofBijective f hf_bij
  have hpos_card_eq : (Finset.univ.filter fun i : Fin k ↦ 0 < d i).card =
      (Finset.univ.filter fun t : Fin k ↦ s t ≤ 0).card := by
    have h1 : (Finset.univ.filter fun i : Fin k ↦ 0 < d i) =
        (Finset.univ.filter fun t : Fin k ↦ 0 < d (f t)).image f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx ↦ ⟨e.symm x, by
        have hfx : f (e.symm x) = x := e.apply_symm_apply x
        exact hfx.symm ▸ hx, e.apply_symm_apply x⟩,
        fun ⟨t, ht, htx⟩ ↦ htx ▸ ht⟩
    rw [h1, Finset.card_image_of_injective _ hf_inj]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hf_prop t).2.2
  have hneg_card_eq : (Finset.univ.filter fun i : Fin k ↦ d i < 0).card =
      (Finset.univ.filter fun t : Fin k ↦ 0 < s t).card := by
    have h1 : (Finset.univ.filter fun i : Fin k ↦ d i < 0) =
        (Finset.univ.filter fun t : Fin k ↦ d (f t) < 0).image f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx ↦ ⟨e.symm x, by
        have hfx : f (e.symm x) = x := e.apply_symm_apply x
        exact hfx.symm ▸ hx, e.apply_symm_apply x⟩,
        fun ⟨t, ht, htx⟩ ↦ htx ▸ ht⟩
    rw [h1, Finset.card_image_of_injective _ hf_inj]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hne_t : d (f t) ≠ 0 := hd_ne (f t)
    have hiff : 0 < d (f t) ↔ s t ≤ 0 := (hf_prop t).2.2
    omega
  have hpos_le : ((Finset.univ.filter fun i : Fin k ↦ 0 < d i).card : ℤ) ≤ b := by
    rw [hpos_card_eq, ← Finset.card_image_of_injective _ hs_inj]
    have hsub : (Finset.univ.filter fun t : Fin k ↦ s t ≤ 0).image s ⊆ Finset.Icc (-b + 1) 0 := by
      rintro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      have ht_le : s t ≤ 0 := (Finset.mem_filter.mp ht).2
      have ht_gt : -b < s t := (hf_prop t).1
      exact Finset.mem_Icc.mpr ⟨by omega, ht_le⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard_le
    omega
  have hneg_le : ((Finset.univ.filter fun i : Fin k ↦ d i < 0).card : ℤ) ≤ a := by
    rw [hneg_card_eq, ← Finset.card_image_of_injective _ hs_inj]
    have hsub : (Finset.univ.filter fun t : Fin k ↦ 0 < s t).image s ⊆ Finset.Icc 1 a := by
      rintro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      have ht_gt : 0 < s t := (Finset.mem_filter.mp ht).2
      have ht_le : s t ≤ a := (hf_prop t).2.1
      exact Finset.mem_Icc.mpr ⟨by omega, ht_le⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard_le
    omega
  have hk_sum : k = (Finset.univ.filter fun i : Fin k ↦ 0 < d i).card +
      (Finset.univ.filter fun i : Fin k ↦ d i < 0).card := by
    have hunion : (Finset.univ : Finset (Fin k)) =
        (Finset.univ.filter fun i : Fin k ↦ 0 < d i) ∪
          (Finset.univ.filter fun i : Fin k ↦ d i < 0) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      have := hd_ne i
      omega
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin k ↦ 0 < d i)
        (Finset.univ.filter fun i : Fin k ↦ d i < 0) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj] at hcard
    exact hcard
  exact ⟨hpos_le, hneg_le, by omega⟩

/-! ### Extremal sharpness of `m ≤ M - 1` at `A = {M - 1, M}` -/

/-- For `2 ≤ M`, `{M - 1, M}` admits a balanced Schur solution at `m = M - 1` via `M` copies of
`M - 1` and `M - 1` copies of `M`. -/
theorem hasBalancedSchurSolution_pair_sub_one {M : ℕ} (hM : 2 ≤ M) :
    HasBalancedSchurSolution ({M - 1, M} : Set ℕ) (M - 1) := by
  rw [hasBalancedSchurSolution_iff, hasSchurEqSolution_iff]
  refine ⟨fun _ ↦ M - 1, fun _ ↦ M, fun _ ↦ by simp, fun _ ↦ by simp, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hM1 : M - 1 + 1 = M := by omega
  rw [hM1, Nat.mul_comm]

/-- For `2 ≤ M` and `m < M - 1`, `{M - 1, M}` admits no `m`-balanced Schur solution. -/
theorem not_hasBalancedSchurSolution_pair_sub_one_of_lt {M m : ℕ}
    (hM : 2 ≤ M) (hm : m < M - 1) :
    ¬ HasBalancedSchurSolution ({M - 1, M} : Set ℕ) m := by
  intro h
  rw [hasBalancedSchurSolution_iff, hasSchurEqSolution_iff] at h
  obtain ⟨x, y, hx, hy, hsum⟩ := h
  have hx_ge : ∀ i : Fin (m + 1), M - 1 ≤ x i := by
    intro i
    have hxi := hx i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi
    rcases hxi with hxi | hxi <;> omega
  have hy_le : ∀ j : Fin m, y j ≤ M := by
    intro j
    have hyj := hy j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyj
    rcases hyj with hyj | hyj <;> omega
  have hsum_ge : (m + 1) * (M - 1) ≤ ∑ i : Fin (m + 1), x i := by
    simpa [Finset.sum_const, smul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hx_ge i)
  have hsum_le : ∑ j : Fin m, y j ≤ m * M := by
    simpa [Finset.sum_const, smul_eq_mul] using
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hy_le j)
  have hineq : (m + 1) * (M - 1) ≤ m * M := by omega
  have hM1 : M - 1 + 1 = M := by omega
  nlinarith

/-! ### Large-interval threshold `m_0`, counterexample, and repaired inequality -/

/-- The large-interval threshold parameter
`m_0(r, b) = log r / (log (b / (2 * log r)) + log (log (b / (2 * log r))))`. -/
@[nolint defsWithUnderscore]
noncomputable def largeIntervalThresholdM0 (r : ℕ) (b : ℝ) : ℝ :=
  Real.log r /
    (Real.log (b / (2 * Real.log r)) + Real.log (Real.log (b / (2 * Real.log r))))

/-- Definitional equality for `largeIntervalThresholdM0`. -/
lemma largeIntervalThresholdM0_def (r : ℕ) (b : ℝ) :
    largeIntervalThresholdM0 r b =
      Real.log r /
        (Real.log (b / (2 * Real.log r)) + Real.log (Real.log (b / (2 * Real.log r)))) := by rfl

private lemma log_three_bounds : (21 : ℝ) / 20 < Real.log 3 ∧ Real.log 3 < 11 / 10 := by
  have hexp_gt : (2.7182818 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hexp_lt : Real.exp 1 < (2.72 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  constructor
  · have hpow : (Real.exp 1) ^ 21 < (3 : ℝ) ^ 20 := by
      calc (Real.exp 1) ^ 21 < (2.72 : ℝ) ^ 21 :=
            pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by decide)
        _ < (3 : ℝ) ^ 20 := by norm_num
    rw [← Real.exp_nat_mul] at hpow
    have hlog := Real.log_lt_log (Real.exp_pos _) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  · have hpow : (3 : ℝ) ^ 10 < (Real.exp 1) ^ 11 := by
      calc (3 : ℝ) ^ 10 < (2.7182818 : ℝ) ^ 11 := by norm_num
        _ < (Real.exp 1) ^ 11 := pow_lt_pow_left₀ hexp_gt (by positivity) (by decide)
    rw [← Real.exp_nat_mul] at hpow
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hlog
    norm_num at hlog
    linarith

/-- Concrete counterexample at `r = 3` and `b = 7` to the unrounded inequality `m ≤ m_0`: the
hypotheses `3 ≤ r` and `2 * exp 1 * log r ≤ b` hold, yet `largeIntervalThresholdM0 3 7 < 1`, so
under the constant coloring of `[7^3]` no `m : ℕ` with `(m : ℝ) ≤ m_0` admits a monochromatic
`m`-balanced Schur solution. -/
theorem largeInterval_unrounded_counterexample :
    (3 : ℕ) ≤ 3 ∧
      2 * Real.exp 1 * Real.log (3 : ℕ) ≤ (7 : ℝ) ∧
      largeIntervalThresholdM0 3 7 < 1 ∧
      ∃ c : ↥(Finset.Icc 1 (7 ^ 3)) → Fin 3,
        ∀ m : ℕ, (m : ℝ) ≤ largeIntervalThresholdM0 3 7 → ¬ HasMonoBalancedSchur c m := by
  obtain ⟨hlog3_gt, hlog3_lt⟩ := log_three_bounds
  have hexp_lt : Real.exp 1 < (2.72 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hcast3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have hb_cond : 2 * Real.exp 1 * Real.log (3 : ℕ) ≤ (7 : ℝ) := by
    rw [hcast3]
    have hpos_exp : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hm0_lt : largeIntervalThresholdM0 3 7 < 1 := by
    rw [largeIntervalThresholdM0_def, hcast3]
    set x : ℝ := (7 : ℝ) / (2 * Real.log 3)
    have hlog3_pos : 0 < Real.log 3 := by linarith
    have hx_gt3 : (3 : ℝ) < x := by
      dsimp only [x]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlogx_gt_log3 : Real.log 3 < Real.log x :=
      Real.log_lt_log (by positivity) hx_gt3
    have hlogx_gt1 : 1 < Real.log x := by linarith
    have hloglogx_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    have hden_pos : 0 < Real.log x + Real.log (Real.log x) := by linarith
    rw [div_lt_one hden_pos]
    linarith
  refine ⟨le_rfl, hb_cond, hm0_lt, ⟨fun _ ↦ 0, fun m hm hc ↦ ?_⟩⟩
  have hm_lt1 : (m : ℝ) < 1 := lt_of_le_of_lt hm hm0_lt
  have hm_lt1_nat : m < 1 := by exact_mod_cast hm_lt1
  have hm_zero : m = 0 := by omega
  subst hm_zero
  rw [hasMonoBalancedSchur_iff, hasMonoSchurEq_iff] at hc
  obtain ⟨j, hj⟩ := hc
  rw [hasSchurEqSolution_iff] at hj
  obtain ⟨x, y, hx, _, hsum⟩ := hj
  have hx0_pos : 1 ≤ x 0 := pos_of_mem_colorClass (hx 0)
  rw [Fin.sum_univ_one] at hsum
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  omega

/-- Concrete counterexample at `r = 20` and `b = 22` showing that even when `1 ≤ m_0`, the
Theorem 1.1 bound `(2 * m + 1) ^ r * (r!) ^ (1 / m) < b ^ r` fails for every integer `1 ≤ m ≤ m_0`:
here `2 * exp 1 * log 20 ≤ 22` and `1 < m_0 < 2`, so the only candidate is `m = 1`, for which
`22 ^ 20 < 3 ^ 20 * 20!`. Thus rounding up to `⌈m_0⌉` is strictly necessary even in the `m_0 ≥ 1`
regime. -/
theorem largeInterval_unrounded_bound_counterexample :
    (3 : ℕ) ≤ 20 ∧
      2 * Real.exp 1 * Real.log (20 : ℕ) ≤ (22 : ℝ) ∧
      1 < largeIntervalThresholdM0 20 22 ∧
      largeIntervalThresholdM0 20 22 < 2 ∧
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ largeIntervalThresholdM0 20 22 →
        (22 : ℝ) ^ 20 <
          (2 * m + 1 : ℝ) ^ 20 * ((20 : ℕ).factorial : ℝ) ^ (1 / (m : ℝ)) := by
  have hexp_gt : (2.7182818 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hexp_lt : Real.exp 1 < (2.72 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hcast20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
  have hlog20_gt : (14 : ℝ) / 5 < Real.log 20 := by
    have hpow : (Real.exp 1) ^ 14 < (20 : ℝ) ^ 5 := by
      calc (Real.exp 1) ^ 14 < (2.72 : ℝ) ^ 14 :=
            pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by decide)
        _ < (20 : ℝ) ^ 5 := by norm_num
    rw [← Real.exp_nat_mul] at hpow
    have hlog := Real.log_lt_log (Real.exp_pos _) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hlog20_lt : Real.log 20 < 3 := by
    have hpow : (20 : ℝ) < (Real.exp 1) ^ 3 := by
      calc (20 : ℝ) < (2.7182818 : ℝ) ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ hexp_gt (by positivity) (by decide)
    rw [← Real.exp_nat_mul] at hpow
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_exp] at hlog
    norm_num at hlog
    linarith
  have hb_cond : 2 * Real.exp 1 * Real.log (20 : ℕ) ≤ (22 : ℝ) := by
    rw [hcast20]
    have hpos_exp : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  set x : ℝ := (22 : ℝ) / (2 * Real.log 20)
  have hlog20_pos : 0 < Real.log 20 := by linarith
  have hx_gt : (11 : ℝ) / 3 < x := by
    dsimp only [x]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hx_lt4 : x < 4 := by
    dsimp only [x]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_gt : (9 : ℝ) / 7 < Real.log x := by
    have hpow : (Real.exp 1) ^ 9 < ((11 : ℝ) / 3) ^ 7 := by
      calc (Real.exp 1) ^ 9 < (2.72 : ℝ) ^ 9 :=
            pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by decide)
        _ < ((11 : ℝ) / 3) ^ 7 := by norm_num
    rw [← Real.exp_nat_mul] at hpow
    have hlog := Real.log_lt_log (Real.exp_pos _) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    have hlt_x : Real.log ((11 : ℝ) / 3) < Real.log x := Real.log_lt_log (by positivity) hx_gt
    norm_num at hlog
    linarith
  have hlogx_lt : Real.log x < 7 / 5 := by
    have hpow : (4 : ℝ) ^ 5 < (Real.exp 1) ^ 7 := by
      calc (4 : ℝ) ^ 5 < (2.7182818 : ℝ) ^ 7 := by norm_num
        _ < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ hexp_gt (by positivity) (by decide)
    rw [← Real.exp_nat_mul] at hpow
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    have hx_lt : Real.log x < Real.log 4 := Real.log_lt_log hx_pos hx_lt4
    norm_num at hlog
    linarith
  have hloglogx_gt : (1 : ℝ) / 4 < Real.log (Real.log x) := by
    have hpow : Real.exp 1 < ((9 : ℝ) / 7) ^ 4 := by
      calc Real.exp 1 < (2.72 : ℝ) := hexp_lt
        _ < ((9 : ℝ) / 7) ^ 4 := by norm_num
    have hlog := Real.log_lt_log (Real.exp_pos _) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    have hlt_lx : Real.log ((9 : ℝ) / 7) < Real.log (Real.log x) :=
      Real.log_lt_log (by positivity) hlogx_gt
    norm_num at hlog
    linarith
  have hloglogx_lt : Real.log (Real.log x) < 2 / 5 := by
    have hlogx_pos : 0 < Real.log x := by linarith
    have h1 := Real.log_le_sub_one_of_pos hlogx_pos
    linarith
  have hden_pos : 0 < Real.log x + Real.log (Real.log x) := by linarith
  have hm0_gt1 : 1 < largeIntervalThresholdM0 20 22 := by
    rw [largeIntervalThresholdM0_def, hcast20]
    change 1 < Real.log 20 / (Real.log x + Real.log (Real.log x))
    rw [one_lt_div hden_pos]
    linarith
  have hm0_lt2 : largeIntervalThresholdM0 20 22 < 2 := by
    rw [largeIntervalThresholdM0_def, hcast20]
    change Real.log 20 / (Real.log x + Real.log (Real.log x)) < 2
    rw [div_lt_iff₀ hden_pos]
    linarith
  refine ⟨by decide, hb_cond, hm0_gt1, hm0_lt2, fun m hm1 hm_le ↦ ?_⟩
  have hm_lt2 : (m : ℝ) < 2 := lt_of_le_of_lt hm_le hm0_lt2
  have hm_lt2_nat : m < 2 := by exact_mod_cast hm_lt2
  have hm_eq1 : m = 1 := by omega
  subst hm_eq1
  simp only [Nat.cast_one, div_one, Real.rpow_one]
  norm_num [Nat.factorial]

private lemma two_mul_pow_le_succ_pow {r : ℕ} (hr : 1 ≤ r) :
    2 * (r : ℝ) ^ r ≤ (r + 1 : ℝ) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hge_neg2 : (-2 : ℝ) ≤ 1 / (r : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
    linarith
  have hbern : 1 + (r : ℝ) * (1 / (r : ℝ)) ≤ (1 + 1 / (r : ℝ)) ^ r :=
    one_add_mul_le_pow hge_neg2 r
  have h1 : (1 + (r : ℝ) * (1 / (r : ℝ))) = 2 := by
    field_simp
    ring
  rw [h1] at hbern
  have h2 : (1 + 1 / (r : ℝ)) ^ r * (r : ℝ) ^ r = (r + 1 : ℝ) ^ r := by
    rw [← mul_pow]
    congr 1
    field_simp
  nlinarith [pow_pos hr_pos r]

private lemma three_pow_mul_factorial_lt_two_mul_pow {r : ℕ} (hr : 3 ≤ r) :
    (3 : ℝ) ^ r * (r.factorial : ℝ) < (2 * (r : ℝ)) ^ r := by
  refine Nat.le_induction ?_ ?_ r hr
  · norm_num [Nat.factorial]
  · intro k hk ih
    have hk1 : 1 ≤ k := by omega
    have hpow := two_mul_pow_le_succ_pow hk1
    have hstep : (2 * ((k + 1 : ℕ) : ℝ)) ^ (k + 1) =
        2 * (k + 1 : ℝ) * 2 ^ k * (k + 1 : ℝ) ^ k := by
      push_cast
      rw [mul_pow, pow_succ, pow_succ]
      ring
    have hge : 4 * (k + 1 : ℝ) * (2 * (k : ℝ)) ^ k ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
      rw [hstep, mul_pow]
      have hpos : 0 < (k + 1 : ℝ) * (2 : ℝ) ^ k := by positivity
      nlinarith
    have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hlt : (3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) <
        4 * (k + 1 : ℝ) * (2 * (k : ℝ)) ^ k := by
      rw [pow_succ, hfac]
      have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      nlinarith [ (by positivity : (0 : ℝ) < (3 : ℝ) ^ k * (k.factorial : ℝ)) ]
    linarith

private lemma factorial_le_half_pow {r : ℕ} (hr : 6 ≤ r) :
    (r.factorial : ℝ) ≤ ((r : ℝ) / 2) ^ r := by
  refine Nat.le_induction ?_ ?_ r hr
  · norm_num [Nat.factorial]
  · intro k hk ih
    have hk1 : 1 ≤ k := by omega
    have hpow := two_mul_pow_le_succ_pow hk1
    have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hdiv : (((k + 1 : ℕ) : ℝ) / 2) ^ (k + 1) =
        ((k + 1 : ℝ) / 2) * ((k + 1 : ℝ) ^ k / (2 : ℝ) ^ k) := by
      push_cast
      rw [pow_succ, div_pow]
      ring
    rw [hfac, hdiv]
    rw [div_pow] at ih
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hstep1 : (k.factorial : ℝ) * (2 : ℝ) ^ k ≤ (k : ℝ) ^ k :=
      (le_div_iff₀ h2pos).mp ih
    have hstep2 : 2 * ((k.factorial : ℝ) * (2 : ℝ) ^ k) ≤ (k + 1 : ℝ) ^ k := by linarith
    have hstep3 : 2 * (k.factorial : ℝ) ≤ (k + 1 : ℝ) ^ k / (2 : ℝ) ^ k :=
      (le_div_iff₀ h2pos).mpr (by linarith)
    nlinarith

private lemma cubic_taylor_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
  have hsum := Real.sum_le_exp_of_nonneg ht 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum
  linarith

/-- **Repaired large-interval analytic bound**: for every `r ≥ 3` and `b ≥ 2 * exp 1 * log r`, we
have `0 < largeIntervalThresholdM0 r b`, and there exists `m : ℕ` with
`1 ≤ m ≤ Nat.ceil (largeIntervalThresholdM0 r b)` such that
`(2 * m + 1)^r * (r!)^{1/m} < b^r`. -/
theorem exists_lt_pow_of_largeInterval {r : ℕ} {b : ℝ}
    (hr : 3 ≤ r) (hb : 2 * Real.exp 1 * Real.log r ≤ b) :
    0 < largeIntervalThresholdM0 r b ∧
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ Nat.ceil (largeIntervalThresholdM0 r b) ∧
        (2 * m + 1 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) < b ^ r := by
  have hexp_gt : (2.7182818 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hexp_lt : Real.exp 1 < (2.7182819 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog3_gt : (21 : ℝ) / 20 < Real.log 3 := log_three_bounds.1
  have hlogr_ge_log3 : Real.log 3 ≤ Real.log r :=
    Real.log_le_log (by positivity) hr_ge3
  have hlogr_gt1 : 1 < Real.log r := by linarith
  have hlogr_pos : 0 < Real.log r := by linarith
  set x : ℝ := b / (2 * Real.log r)
  have hx_ge_e : Real.exp 1 ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_ge_e
  set u : ℝ := Real.log x
  have hu_ge1 : 1 ≤ u := by
    have := Real.log_le_log (Real.exp_pos 1) hx_ge_e
    rwa [Real.log_exp] at this
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  have hlogu_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu_ge1
  have hden_ge1 : 1 ≤ u + Real.log u := by linarith
  have hden_pos : 0 < u + Real.log u := by linarith
  set m₀ : ℝ := largeIntervalThresholdM0 r b
  have hm0_eq : m₀ = Real.log r / (u + Real.log u) := rfl
  have hm0_pos : 0 < m₀ := div_pos hlogr_pos hden_pos
  have hceil_ge1 : 1 ≤ Nat.ceil m₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hm0_pos).ne'
  refine ⟨hm0_pos, ?_⟩
  have hb_eq : b = 2 * Real.log r * x := by
    dsimp only [x]
    field_simp
  by_cases hm0_le1 : m₀ ≤ 1
  · refine ⟨1, le_rfl, hceil_ge1, ?_⟩
    simp only [Nat.cast_one, div_one, Real.rpow_one]
    have hlogr_le : Real.log r ≤ u + Real.log u :=
      (div_le_one hden_pos).mp (hm0_eq ▸ hm0_le1)
    have hxu_eq : u + Real.log u = Real.log (x * u) := by
      rw [Real.log_mul hx_pos.ne' hu_pos.ne']
    have hr_le_xu : (r : ℝ) ≤ x * u := by
      have hexp_le := Real.exp_le_exp.mpr (hxu_eq ▸ hlogr_le)
      rwa [Real.exp_log (by positivity), Real.exp_log (mul_pos hx_pos hu_pos)] at hexp_le
    have h2r_le_b : 2 * (r : ℝ) ≤ b := by
      rcases le_or_gt x (r : ℝ) with hxr | hrx
      · have hu_le : u ≤ Real.log r := Real.log_le_log hx_pos hxr
        have hmul : x * u ≤ x * Real.log r := mul_le_mul_of_nonneg_left hu_le hx_pos.le
        linarith
      · have h1 : 2 * (r : ℝ) < 2 * x := by linarith
        have h2 : 2 * x ≤ 2 * Real.log r * x := by nlinarith
        linarith
    have hfac_lt := three_pow_mul_factorial_lt_two_mul_pow hr
    have hpow_le : (2 * (r : ℝ)) ^ r ≤ b ^ r := pow_le_pow_left₀ (by positivity) h2r_le_b r
    norm_num
    linarith
  · push Not at hm0_le1
    by_cases hr4 : r ≤ 4
    · refine ⟨1, le_rfl, hceil_ge1, ?_⟩
      simp only [Nat.cast_one, div_one, Real.rpow_one]
      have hr_cases : r = 3 ∨ r = 4 := by omega
      rcases hr_cases with rfl | rfl
      · have hb_cast : 2 * Real.exp 1 * Real.log 3 ≤ b := by simpa using hb
        have hb_gt : (5.7 : ℝ) < b := by nlinarith
        have hpow : (5.7 : ℝ) ^ 3 < b ^ 3 := pow_lt_pow_left₀ hb_gt (by positivity) (by decide)
        norm_num [Nat.factorial] at hpow ⊢
        linarith
      · have hlog4_gt : (11 : ℝ) / 8 < Real.log 4 := by
          have hpow : (Real.exp 1) ^ 11 < (4 : ℝ) ^ 8 := by
            calc (Real.exp 1) ^ 11 < (2.72 : ℝ) ^ 11 :=
                  pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by decide)
              _ < (4 : ℝ) ^ 8 := by norm_num
          rw [← Real.exp_nat_mul] at hpow
          have hlog := Real.log_lt_log (Real.exp_pos _) hpow
          rw [Real.log_exp, Real.log_pow] at hlog
          norm_num at hlog
          linarith
        have hb_cast : 2 * Real.exp 1 * Real.log 4 ≤ b := by simpa using hb
        have hb_gt : (7.4 : ℝ) < b := by nlinarith
        have hpow : (7.4 : ℝ) ^ 4 < b ^ 4 := pow_lt_pow_left₀ hb_gt (by positivity) (by decide)
        norm_num [Nat.factorial] at hpow ⊢
        linarith
    · by_cases hr5 : r = 5
      · subst hr5
        have hlog5_bounds : (8 : ℝ) / 5 < Real.log 5 ∧ Real.log 5 < 2 := by
          constructor
          · have hpow : (Real.exp 1) ^ 8 < (5 : ℝ) ^ 5 := by
              calc (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 :=
                    pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by decide)
                _ < (5 : ℝ) ^ 5 := by norm_num
            rw [← Real.exp_nat_mul] at hpow
            have hlog := Real.log_lt_log (Real.exp_pos _) hpow
            rw [Real.log_exp, Real.log_pow] at hlog
            norm_num at hlog
            linarith
          · have hpow : (5 : ℝ) < (Real.exp 1) ^ 2 := by
              calc (5 : ℝ) < (2.7182818 : ℝ) ^ 2 := by norm_num
                _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ hexp_gt (by positivity) (by decide)
            rw [← Real.exp_nat_mul] at hpow
            have hlog := Real.log_lt_log (by positivity) hpow
            rw [Real.log_exp] at hlog
            norm_num at hlog
            linarith
        have hcast5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
        have hm0_lt2 : m₀ < 2 := by
          rw [hm0_eq, hcast5, div_lt_iff₀ hden_pos]
          nlinarith [hlog5_bounds.2]
        have hm_eq2 : Nat.ceil m₀ = 2 := by
          apply le_antisymm
          · exact Nat.ceil_le.mpr (by norm_num; exact hm0_lt2.le)
          · exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hm0_le1))
        refine ⟨2, by decide, hm_eq2.symm.le, ?_⟩
        have hb_cast : 2 * Real.exp 1 * Real.log 5 ≤ b := by simpa using hb
        have hb_gt : (8.6 : ℝ) < b := by nlinarith [hlog5_bounds.1]
        have hsq : (((2 * (2 : ℕ) + 1 : ℝ) ^ 5 *
              ((5 : ℕ).factorial : ℝ) ^ (1 / ((2 : ℕ) : ℝ)))) ^ 2 < (b ^ 5) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (((5 : ℕ).factorial : ℝ) ^ _),
            ← Real.rpow_mul (by positivity)]
          norm_num [Nat.factorial]
          have hpow10 : (8.6 : ℝ) ^ 10 < b ^ 10 :=
            pow_lt_pow_left₀ hb_gt (by positivity) (by decide)
          have hb10 : (b ^ 5) ^ 2 = b ^ 10 := by ring
          rw [hb10]
          linarith [(by norm_num : (375000000 : ℝ) < (8.6 : ℝ) ^ 10)]
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      · have hr6 : 6 ≤ r := by omega
        obtain ⟨m, hm_def⟩ : ∃ m : ℕ, Nat.ceil m₀ = m := ⟨_, rfl⟩
        have hm_ge2 : 2 ≤ m :=
          hm_def ▸ Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hm0_le1))
        have hm0_le_m : m₀ ≤ (m : ℝ) := hm_def ▸ Nat.le_ceil m₀
        have hm_sub_lt : (m : ℝ) - 1 < m₀ := by
          have hlt : m - 1 < Nat.ceil m₀ := by omega
          have hcast : ((m - 1 : ℕ) : ℝ) < m₀ := Nat.lt_ceil.mp hlt
          have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 :=
            by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
          linarith
        refine ⟨m, by omega, hm_def.symm.le, ?_⟩
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hfac_le := factorial_le_half_pow hr6
        have hfac_rpow : ((r.factorial : ℝ) ^ (1 / (m : ℝ))) ≤
            (((r : ℝ) / 2) ^ (1 / (m : ℝ))) ^ r := by
          calc (r.factorial : ℝ) ^ (1 / (m : ℝ))
              ≤ (((r : ℝ) / 2) ^ r) ^ (1 / (m : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hfac_le (by positivity)
            _ = ((r : ℝ) / 2) ^ ((r : ℝ) * (1 / (m : ℝ))) := by
                rw [← Real.rpow_natCast ((r : ℝ) / 2), ← Real.rpow_mul (by positivity)]
            _ = (((r : ℝ) / 2) ^ (1 / (m : ℝ))) ^ r := by
                rw [← Real.rpow_natCast (((r : ℝ) / 2) ^ _), ← Real.rpow_mul (by positivity),
                  mul_comm]
        suffices hbase : (2 * (m : ℝ) + 1) * ((r : ℝ) / 2) ^ (1 / (m : ℝ)) < b by
          calc (2 * (m : ℝ) + 1) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ))
              ≤ (2 * (m : ℝ) + 1) ^ r * (((r : ℝ) / 2) ^ (1 / (m : ℝ))) ^ r :=
                mul_le_mul_of_nonneg_left hfac_rpow (by positivity)
            _ = ((2 * (m : ℝ) + 1) * ((r : ℝ) / 2) ^ (1 / (m : ℝ))) ^ r := (mul_pow _ _ r).symm
            _ < b ^ r := pow_lt_pow_left₀ hbase (by positivity) (by omega)
        have hlog2_gt : (9 : ℝ) / 13 < Real.log 2 := by
          have hpow : (Real.exp 1) ^ 9 < (2 : ℝ) ^ 13 := by
            calc (Real.exp 1) ^ 9 < (2.7182819 : ℝ) ^ 9 :=
                  pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by decide)
              _ < (2 : ℝ) ^ 13 := by norm_num
          rw [← Real.exp_nat_mul] at hpow
          have hlog := Real.log_lt_log (Real.exp_pos _) hpow
          rw [Real.log_exp, Real.log_pow] at hlog
          norm_num at hlog
          linarith
        have hlogr_eq : Real.log r = m₀ * (u + Real.log u) := by
          rw [hm0_eq]
          exact (div_mul_cancel₀ _ hden_pos.ne').symm
        have hb_exp : b = 2 * m₀ * (u + Real.log u) * Real.exp u := by
          have hx_exp : x = Real.exp u := (Real.exp_log hx_pos).symm
          rw [hb_eq, hlogr_eq, hx_exp]
          ring
        have hr_half_pos : 0 < (r : ℝ) / 2 := by positivity
        have hrpow_eq : ((r : ℝ) / 2) ^ (1 / (m : ℝ)) =
            Real.exp ((Real.log r - Real.log 2) / (m : ℝ)) := by
          rw [Real.rpow_def_of_pos hr_half_pos, Real.log_div (by positivity) (by norm_num)]
          ring_nf
        have hexp_logu : Real.exp ((m₀ / (m : ℝ)) * Real.log u) ≤ u + Real.log u := by
          have hle_logu : (m₀ / (m : ℝ)) * Real.log u ≤ Real.log u := by
            have hfrac_le : m₀ / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hm0_le_m
            exact mul_le_of_le_one_left hlogu_nonneg hfrac_le
          calc Real.exp ((m₀ / (m : ℝ)) * Real.log u)
              ≤ Real.exp (Real.log u) := Real.exp_le_exp.mpr hle_logu
            _ = u := Real.exp_log hu_pos
            _ ≤ u + Real.log u := by linarith
        suffices hratio : (2 * (m : ℝ) + 1) / (2 * m₀) <
            Real.exp ((((m : ℝ) - m₀) * u + Real.log 2) / (m : ℝ)) by
          have hmul1 : 2 * (m : ℝ) + 1 <
              2 * m₀ * Real.exp ((((m : ℝ) - m₀) * u + Real.log 2) / (m : ℝ)) := by
            have h2m0 : 0 < 2 * m₀ := by positivity
            linarith [(div_lt_iff₀ h2m0).mp hratio]
          have hexp_prod : Real.exp ((((m : ℝ) - m₀) * u + Real.log 2) / (m : ℝ)) *
              Real.exp ((m₀ * u - Real.log 2) / (m : ℝ)) = Real.exp u := by
            rw [← Real.exp_add]
            congr 1
            field_simp
            ring
          have hsplit_rpow : ((r : ℝ) / 2) ^ (1 / (m : ℝ)) ≤
              (u + Real.log u) * Real.exp ((m₀ * u - Real.log 2) / (m : ℝ)) := by
            rw [hrpow_eq, hlogr_eq]
            have hsplit_arg : (m₀ * (u + Real.log u) - Real.log 2) / (m : ℝ) =
                (m₀ / (m : ℝ)) * Real.log u + (m₀ * u - Real.log 2) / (m : ℝ) := by
              field_simp
              ring
            rw [hsplit_arg, Real.exp_add]
            exact mul_le_mul_of_nonneg_right hexp_logu (Real.exp_pos _).le
          calc (2 * (m : ℝ) + 1) * ((r : ℝ) / 2) ^ (1 / (m : ℝ))
              ≤ (2 * (m : ℝ) + 1) *
                  ((u + Real.log u) * Real.exp ((m₀ * u - Real.log 2) / (m : ℝ))) :=
                mul_le_mul_of_nonneg_left hsplit_rpow (by positivity)
            _ < (2 * m₀ * Real.exp ((((m : ℝ) - m₀) * u + Real.log 2) / (m : ℝ))) *
                  ((u + Real.log u) * Real.exp ((m₀ * u - Real.log 2) / (m : ℝ))) :=
                mul_lt_mul_of_pos_right hmul1 (mul_pos hden_pos (Real.exp_pos _))
            _ = 2 * m₀ * (u + Real.log u) *
                  (Real.exp ((((m : ℝ) - m₀) * u + Real.log 2) / (m : ℝ)) *
                    Real.exp ((m₀ * u - Real.log 2) / (m : ℝ))) := by ring
            _ = b := by rw [hexp_prod, hb_exp]
        set s : ℝ := (m : ℝ) - m₀
        have hs_nonneg : 0 ≤ s := by linarith
        have hs_lt1 : s < 1 := by linarith
        have h2m0_pos : 0 < 2 * m₀ := by positivity
        rcases eq_or_ne m 2 with rfl | hm_ne2
        · have hm2_cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
          have hm0_def : m₀ = 2 - s := by
            dsimp [s]
            ring
          by_cases hs34 : s ≤ 3 / 4
          · set t : ℝ := (s + 9 / 13) / 2
            have ht_pos : 0 ≤ t := by dsimp [t]; linarith
            have ht_lt : t < (s * u + Real.log 2) / ((2 : ℕ) : ℝ) := by
              rw [hm2_cast]
              have hsu : s ≤ s * u := le_mul_of_one_le_right hs_nonneg hu_ge1
              dsimp [t]
              linarith
            have hcub : (2 * ((2 : ℕ) : ℝ) + 1) / (2 * m₀) ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
              rw [hm2_cast, div_le_iff₀ h2m0_pos]
              have hident : ((1 + t + t ^ 2 / 2 + t ^ 3 / 6) * (2 * m₀) - (2 * (2 : ℝ) + 1)) *
                  ((6 : ℝ) * 26 ^ 3) =
                  68748 - 1458 * s - 77298 * s ^ 2 - 26702 * s ^ 3 - 4394 * s ^ 4 := by
                rw [hm0_def]
                dsimp [t]
                ring
              have hs2 : s ^ 2 ≤ (3 / 4) ^ 2 := by
                simpa using pow_le_pow_left₀ hs_nonneg hs34 2
              have hs3 : s ^ 3 ≤ (3 / 4) ^ 3 := pow_le_pow_left₀ hs_nonneg hs34 3
              have hs4 : s ^ 4 ≤ (3 / 4) ^ 4 := pow_le_pow_left₀ hs_nonneg hs34 4
              have hrhs_pos : 0 ≤ ((1 + t + t ^ 2 / 2 + t ^ 3 / 6) * (2 * m₀) -
                  (2 * (2 : ℝ) + 1)) * ((6 : ℝ) * 26 ^ 3) := by
                rw [hident]
                norm_num at hs2 hs3 hs4
                linarith
              have hc_pos : (0 : ℝ) < (6 : ℝ) * 26 ^ 3 := by positivity
              have hdiff_nonneg : 0 ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6) * (2 * m₀) -
                  (2 * (2 : ℝ) + 1) := nonneg_of_mul_nonneg_left hrhs_pos hc_pos
              linarith
            exact lt_of_le_of_lt (hcub.trans (cubic_taylor_le_exp ht_pos))
              (Real.exp_lt_exp.mpr ht_lt)
          · push Not at hs34
            have hlog6_gt : (7 : ℝ) / 4 < Real.log 6 := by
              have hpow : (Real.exp 1) ^ 7 < (6 : ℝ) ^ 4 := by
                calc (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 :=
                      pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by decide)
                  _ < (6 : ℝ) ^ 4 := by norm_num
              rw [← Real.exp_nat_mul] at hpow
              have hlog := Real.log_lt_log (Real.exp_pos _) hpow
              rw [Real.log_exp, Real.log_pow] at hlog
              norm_num at hlog
              linarith
            have hlogr_ge_log6 : Real.log 6 ≤ Real.log r :=
              Real.log_le_log (by positivity) (by exact_mod_cast hr6)
            have hm0_lt54 : m₀ < 5 / 4 := by linarith
            have hden_gt : (7 : ℝ) / 5 < u + Real.log u := by
              have h1 : (7 : ℝ) / 4 < m₀ * (u + Real.log u) := by linarith
              have h2 : m₀ * (u + Real.log u) < (5 / 4) * (u + Real.log u) :=
                mul_lt_mul_of_pos_right hm0_lt54 hden_pos
              linarith
            have hlogu_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
            have hu_gt65 : (6 : ℝ) / 5 < u := by linarith
            set t : ℝ := ((6 / 5) * s + 9 / 13) / 2
            have ht_pos : 0 ≤ t := by dsimp [t]; linarith
            have ht_lt : t < (s * u + Real.log 2) / ((2 : ℕ) : ℝ) := by
              rw [hm2_cast]
              have hs_pos : 0 < s := by linarith
              have hsu : s * (6 / 5) < s * u := mul_lt_mul_of_pos_left hu_gt65 hs_pos
              dsimp [t]
              linarith
            set z : ℝ := 1 - s
            have hz_pos : 0 < z := by dsimp [z]; linarith
            have hz_le1 : z ≤ 1 := by dsimp [z]; linarith
            have hcub : (2 * ((2 : ℕ) : ℝ) + 1) / (2 * m₀) ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
              rw [hm2_cast, div_le_iff₀ h2m0_pos]
              have hs_def : s = 1 - z := by dsimp [z]; ring
              have hident : ((1 + t + t ^ 2 / 2 + t ^ 3 / 6) * (2 * m₀) - (2 * (2 : ℝ) + 1)) *
                  ((6 : ℝ) * 130 ^ 3) =
                  920754 + z * (28965342 - 28629900 * z) +
                    z ^ 3 * (8286408 - 949104 * z) := by
                rw [hm0_def]
                dsimp [t]
                rw [hs_def]
                ring
              have hterm1 : 0 ≤ z * (28965342 - 28629900 * z) :=
                mul_nonneg hz_pos.le (by linarith)
              have hterm2 : 0 ≤ z ^ 3 * (8286408 - 949104 * z) :=
                mul_nonneg (by positivity) (by linarith)
              have hrhs_pos : 0 ≤ ((1 + t + t ^ 2 / 2 + t ^ 3 / 6) * (2 * m₀) -
                  (2 * (2 : ℝ) + 1)) * ((6 : ℝ) * 130 ^ 3) := by linarith
              have hc_pos : (0 : ℝ) < (6 : ℝ) * 130 ^ 3 := by positivity
              have hdiff_nonneg : 0 ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6) * (2 * m₀) -
                  (2 * (2 : ℝ) + 1) := nonneg_of_mul_nonneg_left hrhs_pos hc_pos
              linarith
            exact lt_of_le_of_lt (hcub.trans (cubic_taylor_le_exp ht_pos))
              (Real.exp_lt_exp.mpr ht_lt)
        · have hm_ge3 : 3 ≤ m := by omega
          set y : ℝ := (m : ℝ) - 3
          have hy_nonneg : 0 ≤ y := by
            have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
            dsimp [y]
            linarith
          set t : ℝ := (s + 9 / 13) / (m : ℝ)
          have ht_pos : 0 ≤ t := div_nonneg (by linarith) hm_pos.le
          have ht_lt : t < (((m : ℝ) - m₀) * u + Real.log 2) / (m : ℝ) := by
            apply div_lt_div_of_pos_right _ hm_pos
            have hsu : s ≤ ((m : ℝ) - m₀) * u := le_mul_of_one_le_right hs_nonneg hu_ge1
            linarith
          have hcub : (2 * (m : ℝ) + 1) / (2 * m₀) ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
            rw [div_le_iff₀ h2m0_pos]
            have hm_y : (m : ℝ) = y + 3 := by dsimp [y]; ring
            have hm0_ys : m₀ = y + 3 - s := by dsimp [y, s]; ring
            have hm3_pos : 0 < 6 * (13 * (m : ℝ)) ^ 3 := by positivity
            have hident : ((1 + t + t ^ 2 / 2 + t ^ 3 / 6) * (2 * m₀) - (2 * (m : ℝ) + 1)) *
                (6 * (13 * (m : ℝ)) ^ 3) =
                (5070 * y ^ 3 + 38766 * y ^ 2 + 79250 * y + 4450) +
                  4394 * (1 - s ^ 4) +
                  (8788 * y + 35490) * (1 - s ^ 3) +
                  (13182 * y ^ 2 + 88218 * y + 152334) * (1 - s ^ 2) +
                  1458 * (1 - s) := by
              dsimp [t]
              rw [hm0_ys, hm_y]
              field_simp
              ring
            have hs_le1 : s ≤ 1 := hs_lt1.le
            have hs2 : s ^ 2 ≤ 1 := by
              simpa using pow_le_pow_left₀ hs_nonneg hs_le1 2
            have hs3 : s ^ 3 ≤ 1 := by
              simpa using pow_le_pow_left₀ hs_nonneg hs_le1 3
            have hs4 : s ^ 4 ≤ 1 := by
              simpa using pow_le_pow_left₀ hs_nonneg hs_le1 4
            have hrhs_pos : 0 ≤ ((1 + t + t ^ 2 / 2 + t ^ 3 / 6) * (2 * m₀) - (2 * (m : ℝ) + 1)) *
                (6 * (13 * (m : ℝ)) ^ 3) := by
              rw [hident]
              have hbase_y : 0 ≤ 5070 * y ^ 3 + 38766 * y ^ 2 + 79250 * y + 4450 := by positivity
              have ht4 : 0 ≤ 4394 * (1 - s ^ 4) := mul_nonneg (by norm_num) (by linarith)
              have ht3 : 0 ≤ (8788 * y + 35490) * (1 - s ^ 3) :=
                mul_nonneg (by positivity) (by linarith)
              have ht2 : 0 ≤ (13182 * y ^ 2 + 88218 * y + 152334) * (1 - s ^ 2) :=
                mul_nonneg (by positivity) (by linarith)
              have ht1 : 0 ≤ 1458 * (1 - s) := mul_nonneg (by norm_num) (by linarith)
              linarith
            have hdiff_nonneg : 0 ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6) * (2 * m₀) -
                (2 * (m : ℝ) + 1) := nonneg_of_mul_nonneg_left hrhs_pos hm3_pos
            linarith
          exact lt_of_le_of_lt (hcub.trans (cubic_taylor_le_exp ht_pos))
            (Real.exp_lt_exp.mpr ht_lt)

end Papers.arxiv_2605_15147

end
