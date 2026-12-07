module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.Setup
public import Papers.arxiv_2605_09471.OracleRate

import Mathlib.Basic.Real.Basic

/-!
# Tradeoff Objective, Configuration Sets, and Norm Sub-Gaussian Tail

Formalizes the foundational definitions, minimizer characterization, separated transfer class, and
norm sub-Gaussian concentration lemma supporting Section 4.3 of
`JMLR-sections/adaptable-config.tex` and
`JMLR-supp/supp-sec-4.tex`:

1. **Tradeoff objective and threshold characterization**:
   `tradeoffObj`, two-sided equivalence with `oracleRateTerm`, an explicit tie counterexample
   `minimizer_iff_bias_counterexample`, and the repaired inclusion-greatest minimizer equivalence
   `isGreatestMinimizer_tradeoffObj_iff`.
2. **Configuration sets and separated transfer class**:
   `configSetHT`, `configSetH`, `mem_configSetH_implies_oracleOptimal`,
   `oracleRate_mem_configSetH_le_two_mul_targetVar`, `separatedTransferClass`, and moment API.
3. **Directional-to-norm sub-Gaussian concentration**:
   `norm_subgaussian_tail_of_directional` (exact `c = 2 * √(2 * log 5)` for all `1 ≤ d`) and
   `norm_subgaussian_tail_of_directional_with_prefactor`.

## Source correspondence

- `JMLR-sections/adaptable-config.tex`:
  - Lemma 20: `tradeoffObj`, `minimizer_iff_bias_counterexample`,
    `isGreatestMinimizer_tradeoffObj_iff`, `tradeoffObj_minimizer_of_threshold`.
  - Eq. (4.7) and Definition of `\mathcal{P}'`:
    `configSetHT`, `configSetH`, `separatedTransferClass`.
- `JMLR-supp/supp-sec-4.tex`:
  - Appendix C.4 (proof of Lemma 20): `isGreatestMinimizer_tradeoffObj_iff`.
  - Lemma 37: `norm_subgaussian_tail_of_directional`.

## Formalization notes

1. Lemma 20 (`adaptable-config.tex:587-593`) omits the
   inclusion-greatest minimizer requirement when ties occur: at `d = 1, m = 1, τ = 1,
   n = ![1, 1], h = ![1]`, `{0}` minimizes `tradeoffObj` (`tradeoffObj {0} = 1 =
   tradeoffObj {0, 1}`), yet `1 ∉ {0}` fails `max 0 (1 * √1) < 1`
   (`minimizer_iff_bias_counterexample`). Requiring `S_star` to be the inclusion-greatest
   minimizer yields an exact iff (`isGreatestMinimizer_tradeoffObj_iff`).
2. The definition of `\mathcal{P}'` (`adaptable-config.tex:617-623`) writes `k ∈ A` / `k ∉ A`
   in item 2 instead of `k ∈ S` / `k ∉ S`; `separatedTransferClass` uses `S`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2605_09471

/-! ### 1. Tradeoff Objective and Minimizer Characterization -/

section TradeoffObjective

/-- Max-form bias-variance tradeoff objective
`f(S) := h_S^2 ∨ (d * τ^2 / N_S)` (`adaptable-config.tex:585`). -/
def tradeoffObj (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (S : Finset (Fin (m + 1))) : ℝ :=
  max (((insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h)) ^ 2)
    ((d : ℝ) * τ ^ 2 / ∑ k ∈ S, (n k : ℝ))

/-- Definitional expansion of `tradeoffObj`. -/
lemma tradeoffObj_def (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ : ℝ) :
    tradeoffObj d m h n τ = fun S ↦
      max (((insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h)) ^ 2)
        ((d : ℝ) * τ ^ 2 / ∑ k ∈ S, (n k : ℝ)) := by rfl

/-- Pointwise evaluation of `tradeoffObj`. -/
@[simp, grind =]
theorem tradeoffObj_apply (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (S : Finset (Fin (m + 1))) :
    tradeoffObj d m h n τ S =
      max (((insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h)) ^ 2)
        ((d : ℝ) * τ ^ 2 / ∑ k ∈ S, (n k : ℝ)) := by rfl

/-- `oracleRateTerm` is bounded above by `2 * tradeoffObj`. -/
theorem oracleRateTerm_le_two_mul_tradeoffObj (d m : ℕ) (h : Fin m → ℝ)
    (n : Fin (m + 1) → ℕ) (τ : ℝ) (S : Finset (Fin (m + 1))) :
    oracleRateTerm d m h n τ S ≤ 2 * tradeoffObj d m h n τ S := by
  let a := ((insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h)) ^ 2
  let b := (d : ℝ) * τ ^ 2 / ∑ k ∈ S, (n k : ℝ)
  rw [oracleRateTerm_def, tradeoffObj_apply]
  exact (add_le_add (le_max_right a b) (le_max_left a b)).trans_eq (two_mul (max a b)).symm

/-- `tradeoffObj` is bounded above by `oracleRateTerm`. -/
theorem tradeoffObj_le_oracleRateTerm (d m : ℕ) (h : Fin m → ℝ)
    (n : Fin (m + 1) → ℕ) (τ : ℝ) (S : Finset (Fin (m + 1))) :
    tradeoffObj d m h n τ S ≤ oracleRateTerm d m h n τ S := by
  rw [tradeoffObj_apply, oracleRateTerm_def]
  exact max_le (le_add_of_nonneg_left (div_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))) (le_add_of_nonneg_right (sq_nonneg _))

/-- **Note witness for Lemma 20 (`adaptable-config.tex:587-593`)**:
at `d = 1, m = 1, τ = 1, n = ![1, 1], h = ![1]`, `{0} ∈ sourceSubsets 1` is a minimizer of
`tradeoffObj` (tying with `{0, 1}` at value `1`), yet `1 ∉ {0}` fails the strict separation
`1 > max 0 (1 * √(1 / 1))`. -/
theorem minimizer_iff_bias_counterexample :
    let h : Fin 1 → ℝ := ![1]
    let n : Fin 2 → ℕ := ![1, 1]
    ({0} : Finset (Fin 2)) ∈ sourceSubsets 1 ∧
      (∀ S ∈ sourceSubsets 1, tradeoffObj 1 1 h n 1 {0} ≤ tradeoffObj 1 1 h n 1 S) ∧
      tradeoffObj 1 1 h n 1 {0} = tradeoffObj 1 1 h n 1 Finset.univ ∧
      (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) ∧
      ¬ (max ((insert 0 ({0} : Finset (Fin 2))).sup'
            (Finset.insert_nonempty 0 ({0} : Finset (Fin 2))) (padBias h))
          (1 * Real.sqrt ((1 : ℝ) / ∑ j ∈ ({0} : Finset (Fin 2)), (n j : ℝ))) <
        padBias h 1) := by
  intro h n
  have hpad0 : padBias h 0 = 0 := padBias_zero h
  have hpad1 : padBias h 1 = 1 := by
    change padBias h (0 : Fin 1).succ = 1; rw [padBias_succ]; simp [h]
  have hval0 : tradeoffObj 1 1 h n 1 {0} = 1 := by simp [tradeoffObj_apply, hpad0, n]
  have hsup_univ : (insert (0 : Fin 2) (Finset.univ : Finset (Fin 2))).sup'
      (Finset.insert_nonempty 0 Finset.univ) (padBias h) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> simp [hpad0, hpad1])
      (hpad1 ▸ Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem (Finset.mem_univ (1 : Fin 2))))
  have hval_univ : tradeoffObj 1 1 h n 1 Finset.univ = 1 := by
    rw [tradeoffObj_apply, hsup_univ, Fin.sum_univ_two]; norm_num [n]
  refine ⟨singleton_zero_mem_sourceSubsets 1, fun S hS ↦ ?_, hval0.trans hval_univ.symm, by decide,
    by simp [hpad0, hpad1, n]⟩
  have h0S : (0 : Fin 2) ∈ S := (mem_sourceSubsets_iff 1 S).mp hS
  by_cases h1S : (1 : Fin 2) ∈ S
  · rw [show S = Finset.univ by ext k; fin_cases k <;> simp [h0S, h1S], hval0, hval_univ]
  · rw [show S = {0} by ext k; fin_cases k <;> simp [h0S, h1S]]

private lemma sum_n_pos_of_zero_mem {m : ℕ} {n : Fin (m + 1) → ℕ}
    (hn : ∀ k, 1 ≤ n k) {S : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∈ S) :
    0 < ∑ k ∈ S, (n k : ℝ) :=
  lt_of_lt_of_le (by exact_mod_cast hn 0)
    (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) h0)

private lemma sum_n_lt_insert {m : ℕ} {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k)
    {S : Finset (Fin (m + 1))} {k : Fin (m + 1)} (hk : k ∉ S) :
    ∑ j ∈ S, (n j : ℝ) < ∑ j ∈ insert k S, (n j : ℝ) := by
  rw [Finset.sum_insert hk]; linarith [show (0 : ℝ) < n k by exact_mod_cast hn k]

private lemma sup'_padBias_nonneg {m : ℕ} (h : Fin m → ℝ) (S : Finset (Fin (m + 1))) :
    0 ≤ (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) := by
  have h0 := Finset.le_sup' (padBias h) (Finset.mem_insert_self 0 S); rwa [padBias_zero] at h0

/-- Sufficiency direction of the repaired Lemma 20: if `S_star`
satisfies the level-set, crossover, and outer-separation conditions, then `S_star` is the
inclusion-greatest minimizer of `tradeoffObj` over `sourceSubsets m`. -/
theorem tradeoffObj_minimizer_of_threshold {d m : ℕ} {h : Fin m → ℝ}
    (hh : ∀ k, 0 ≤ h k) {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ)
    {S_star : Finset (Fin (m + 1))} (hS_star : S_star ∈ sourceSubsets m)
    (hlevel : S_star = Finset.univ.filter (fun k ↦ padBias h k ≤
      (insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h)))
    (hcross :
      (insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h) = 0 ∨
      ((insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h)) ^ 2 ≤
        (d : ℝ) * τ ^ 2 / ∑ k ∈ Finset.univ.filter (fun k ↦ padBias h k <
          (insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h)), (n k : ℝ))
    (hsep : ∀ k ∉ S_star,
      max ((insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h))
        (τ * Real.sqrt ((d : ℝ) / ∑ j ∈ S_star, (n j : ℝ))) < padBias h k) :
    (∀ S ∈ sourceSubsets m, tradeoffObj d m h n τ S_star ≤ tradeoffObj d m h n τ S) ∧
      (∀ S' ∈ sourceSubsets m,
        tradeoffObj d m h n τ S' = tradeoffObj d m h n τ S_star → S' ⊆ S_star) := by
  let h_star : ℝ := (insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h)
  have hh_star_nn : 0 ≤ h_star := sup'_padBias_nonneg h S_star
  have hNS_pos : 0 < ∑ j ∈ S_star, (n j : ℝ) :=
    sum_n_pos_of_zero_mem hn ((mem_sourceSubsets_iff m S_star).mp hS_star)
  have hstrict_out : ∀ S ∈ sourceSubsets m, ¬ (S ⊆ S_star) →
      tradeoffObj d m h n τ S_star < tradeoffObj d m h n τ S := by
    intro S _ hnot; obtain ⟨k, hkS, hk_not⟩ := Finset.not_subset.mp hnot
    have hk_sep := hsep k hk_not
    have hsq_lt : max (h_star ^ 2) ((d : ℝ) * τ ^ 2 / ∑ j ∈ S_star, (n j : ℝ)) <
        (padBias h k) ^ 2 := by
      rw [show (d : ℝ) * τ ^ 2 / ∑ j ∈ S_star, (n j : ℝ) =
          (τ * Real.sqrt ((d : ℝ) / ∑ j ∈ S_star, (n j : ℝ))) ^ 2 by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring]
      exact max_lt (pow_lt_pow_left₀ ((le_max_left _ _).trans_lt hk_sep) hh_star_nn two_ne_zero)
        (pow_lt_pow_left₀ ((le_max_right _ _).trans_lt hk_sep) (by positivity) two_ne_zero)
    rw [tradeoffObj_apply, tradeoffObj_apply]
    exact lt_max_of_lt_left (hsq_lt.trans_le (pow_le_pow_left₀ (padBias_nonneg hh k)
      (Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem hkS)) 2))
  have hmin : ∀ S ∈ sourceSubsets m, tradeoffObj d m h n τ S_star ≤ tradeoffObj d m h n τ S := by
    intro S hS; by_cases hsub : S ⊆ S_star
    · have hNS_pos' := sum_n_pos_of_zero_mem hn ((mem_sourceSubsets_iff m S).mp hS)
      have hV_ge := div_le_div_of_nonneg_left (by positivity : 0 ≤ (d : ℝ) * τ ^ 2) hNS_pos'
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _)
      rw [tradeoffObj_apply, tradeoffObj_apply]; rcases hcross with h0 | hle_cross
      · rw [show h_star ^ 2 = 0 by simp [show h_star = 0 from h0], max_eq_right (by positivity)]
        exact le_max_of_le_right hV_ge
      · by_cases hhit : ∃ k ∈ S, padBias h k = h_star
        · obtain ⟨k, hkS, hkeq⟩ := hhit
          exact max_le (le_max_of_le_left (pow_le_pow_left₀ hh_star_nn
            (hkeq ▸ Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem hkS)) 2))
            (le_max_of_le_right hV_ge)
        · have hS_lt : S ⊆ Finset.univ.filter (fun k ↦ padBias h k < h_star) := fun k hkS ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_le_of_ne
              (by have := hsub hkS; rw [hlevel] at this; exact (Finset.mem_filter.mp this).2)
              fun heq ↦ hhit ⟨k, hkS, heq⟩⟩
          exact max_le (le_max_of_le_right (hle_cross.trans (div_le_div_of_nonneg_left
            (by positivity) hNS_pos' (Finset.sum_le_sum_of_subset_of_nonneg hS_lt fun _ _ _ ↦
              Nat.cast_nonneg _)))) (le_max_of_le_right hV_ge)
    · exact (hstrict_out S hS hsub).le
  exact ⟨hmin, fun S' hS' heq ↦ by by_contra hnot; linarith [hstrict_out S' hS' hnot]⟩

/-- **Repaired Lemma 20 (`adaptable-config.tex:587-593`)**:
`S_star ∈ sourceSubsets m` is the inclusion-greatest minimizer of `tradeoffObj d m h n τ` on
`sourceSubsets m` if and only if `S_star = {k | padBias h k ≤ h_star}`, either `h_star = 0` or
`h_star ^ 2 ≤ d * τ ^ 2 / ∑_{k : h_k < h_star} n_k`, and every `k ∉ S_star` satisfies
`max h_star (τ * √(d / N_{S_star})) < padBias h k`. -/
theorem isGreatestMinimizer_tradeoffObj_iff {d m : ℕ} (hd : 1 ≤ d) {h : Fin m → ℝ}
    (hh : ∀ k, 0 ≤ h k) {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ)
    {S_star : Finset (Fin (m + 1))} (hS_star : S_star ∈ sourceSubsets m) :
    ((∀ S ∈ sourceSubsets m, tradeoffObj d m h n τ S_star ≤ tradeoffObj d m h n τ S) ∧
      (∀ S' ∈ sourceSubsets m,
        tradeoffObj d m h n τ S' = tradeoffObj d m h n τ S_star → S' ⊆ S_star)) ↔
      (S_star = Finset.univ.filter (fun k ↦ padBias h k ≤
          (insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h)) ∧
        ((insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h) = 0 ∨
          ((insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h)) ^ 2 ≤
            (d : ℝ) * τ ^ 2 / ∑ k ∈ Finset.univ.filter (fun k ↦ padBias h k <
              (insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h)),
              (n k : ℝ)) ∧
        ∀ k ∉ S_star,
          max ((insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h))
            (τ * Real.sqrt ((d : ℝ) / ∑ j ∈ S_star, (n j : ℝ))) < padBias h k) := by
  refine ⟨fun ⟨hmin, hgreat⟩ ↦ ?_,
    fun ⟨h1, h2, h3⟩ ↦ tradeoffObj_minimizer_of_threshold hh hn hτ hS_star h1 h2 h3⟩
  let h_star : ℝ := (insert 0 S_star).sup' (Finset.insert_nonempty 0 S_star) (padBias h)
  have hh_star_nn : 0 ≤ h_star := sup'_padBias_nonneg h S_star
  have h0_Sstar : (0 : Fin (m + 1)) ∈ S_star := (mem_sourceSubsets_iff m S_star).mp hS_star
  have hNS_pos : 0 < ∑ j ∈ S_star, (n j : ℝ) := sum_n_pos_of_zero_mem hn h0_Sstar
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hlevel : S_star = Finset.univ.filter (fun k ↦ padBias h k ≤ h_star) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hk ↦ Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem hk), fun hle ↦ ?_⟩
    by_contra hk_not; let S' := insert k S_star
    have hS'_mem : S' ∈ sourceSubsets m :=
      (mem_sourceSubsets_iff m S').mpr (Finset.mem_insert_of_mem h0_Sstar)
    have hsup_eq : (insert 0 S').sup' (Finset.insert_nonempty 0 S') (padBias h) = h_star :=
      le_antisymm (Finset.sup'_le _ _ fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · rwa [padBias_zero]
        · rcases Finset.mem_insert.mp hj' with rfl | hj'' <;>
            [exact hle; exact Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem hj'')])
        (Finset.sup'_le _ _ fun j hj ↦ Finset.le_sup' (padBias h)
          (Finset.insert_subset_insert 0 (Finset.subset_insert k S_star) hj))
    have hV_lt := div_lt_div_of_pos_left (by positivity : 0 < (d : ℝ) * τ ^ 2) hNS_pos
      (sum_n_lt_insert hn hk_not)
    have hle_obj : tradeoffObj d m h n τ S' ≤ tradeoffObj d m h n τ S_star := by
      rw [tradeoffObj_apply, tradeoffObj_apply, hsup_eq]
      exact max_le (le_max_left _ _) (le_max_of_le_right hV_lt.le)
    exact hk_not (hgreat S' hS'_mem (le_antisymm hle_obj (hmin S' hS'_mem))
      (Finset.mem_insert_self k S_star))
  have hcross : h_star = 0 ∨ h_star ^ 2 ≤
      (d : ℝ) * τ ^ 2 / ∑ k ∈ Finset.univ.filter (fun k ↦ padBias h k < h_star), (n k : ℝ) := by
    rcases hh_star_nn.eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · right; let T := Finset.univ.filter (fun k ↦ padBias h k < h_star)
      have hT_mem : T ∈ sourceSubsets m := (mem_sourceSubsets_iff m T).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa [padBias_zero] using hpos⟩)
      have hsupT_lt : (insert 0 T).sup' (Finset.insert_nonempty 0 T) (padBias h) < h_star :=
        (Finset.sup'_lt_iff (Finset.insert_nonempty 0 T)).mpr fun k hk ↦ by
          rcases Finset.mem_insert.mp hk with rfl | hkT <;>
            [rwa [padBias_zero]; exact (Finset.mem_filter.mp hkT).2]
      have hsq_le : h_star ^ 2 ≤ tradeoffObj d m h n τ S_star := by
        rw [tradeoffObj_apply]; exact le_max_left _ _
      have hT_lt := (pow_lt_pow_left₀ (n := 2) hsupT_lt (sup'_padBias_nonneg h T)
        two_ne_zero).trans_le (hsq_le.trans (hmin T hT_mem))
      rw [tradeoffObj_apply] at hT_lt
      have hT_lt_V := (lt_max_iff.mp hT_lt).resolve_left (lt_irrefl _)
      rw [← show tradeoffObj d m h n τ T = (d : ℝ) * τ ^ 2 / ∑ k ∈ T, (n k : ℝ) by
        rw [tradeoffObj_apply]; exact max_eq_right hT_lt_V.le]
      exact hsq_le.trans (hmin T hT_mem)
  refine ⟨hlevel, hcross, fun k hk_not ↦ ?_⟩
  have hk_gt : h_star < padBias h k := by
    by_contra hle; push Not at hle
    exact hk_not (by rw [hlevel]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩)
  let S' := insert k S_star
  have hS'_mem : S' ∈ sourceSubsets m :=
    (mem_sourceSubsets_iff m S').mpr (Finset.mem_insert_of_mem h0_Sstar)
  have hlt_obj : tradeoffObj d m h n τ S_star < tradeoffObj d m h n τ S' :=
    lt_of_le_of_ne (hmin S' hS'_mem) fun heq ↦ hk_not
      ((hgreat S' hS'_mem heq.symm) (Finset.mem_insert_self k S_star))
  have hV_lt := div_lt_div_of_pos_left (by positivity : 0 < (d : ℝ) * τ ^ 2) hNS_pos
    (sum_n_lt_insert hn hk_not)
  have hV_le_obj : (d : ℝ) * τ ^ 2 / ∑ j ∈ S_star, (n j : ℝ) ≤ tradeoffObj d m h n τ S_star := by
    rw [tradeoffObj_apply]; exact le_max_right _ _
  have hsup'_eq : (insert 0 S').sup' (Finset.insert_nonempty 0 S') (padBias h) = padBias h k :=
    le_antisymm (Finset.sup'_le _ _ fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rw [padBias_zero]; exact padBias_nonneg hh k
      · rcases Finset.mem_insert.mp hj' with rfl | hj'' <;>
          [exact le_rfl; exact (Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem hj'')).trans
            hk_gt.le])
      (Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem (Finset.mem_insert_self k S_star)))
  have hV_le_sq : (d : ℝ) * τ ^ 2 / ∑ j ∈ S', (n j : ℝ) ≤ (padBias h k) ^ 2 := by
    have h1 := hV_lt.trans_le (hV_le_obj.trans hlt_obj.le)
    rw [tradeoffObj_apply, hsup'_eq] at h1
    exact ((lt_max_iff.mp h1).resolve_right (lt_irrefl _)).le
  have hV_lt_sq : (d : ℝ) * τ ^ 2 / ∑ j ∈ S_star, (n j : ℝ) < (padBias h k) ^ 2 := by
    rw [← show tradeoffObj d m h n τ S' = (padBias h k) ^ 2 by
      rw [tradeoffObj_apply, hsup'_eq]; exact max_eq_left hV_le_sq]
    exact hV_le_obj.trans_lt hlt_obj
  refine max_lt hk_gt (lt_of_pow_lt_pow_left₀ 2 (padBias_nonneg hh k) ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith [show τ ^ 2 * ((d : ℝ) / ∑ j ∈ S_star, (n j : ℝ)) =
    (d : ℝ) * τ ^ 2 / ∑ j ∈ S_star, (n j : ℝ) by ring]

end TradeoffObjective

/-! ### 2. Configuration Sets `configSetHT`, `configSetH`, and `separatedTransferClass` -/

section ConfigSetsAndClass

/-- Parametric bias configuration set `\mathcal{H}(S, T, h)` (`adaptable-config.tex:594-600`).
Requires `0 ∈ T`, `T ⊂ S`, `0 ≤ h_thr ≤ τ √(d / N_T)`, `h_k < h_thr` for `k.succ ∈ T`,
`h_k = h_thr` for `k.succ ∈ S \ T`, and `h_k > max h_thr (τ √(d / N_S))` for `k.succ ∉ S`. -/
def configSetHT (d m : ℕ) (S T : Finset (Fin (m + 1))) (h_thr : ℝ)
    (n : Fin (m + 1) → ℕ) (τ : ℝ) : Set (Fin m → ℝ) :=
  {h | (0 : Fin (m + 1)) ∈ T ∧ T ⊂ S ∧
    0 ≤ h_thr ∧ h_thr ≤ τ * Real.sqrt ((d : ℝ) / ∑ k ∈ T, (n k : ℝ)) ∧
    ∀ k : Fin m, 0 ≤ h k ∧ (k.succ ∈ T → h k < h_thr) ∧ (k.succ ∈ S \ T → h k = h_thr) ∧
      (k.succ ∉ S → max h_thr (τ * Real.sqrt ((d : ℝ) / ∑ j ∈ S, (n j : ℝ))) < h k)}

/-- Definitional expansion of `configSetHT`. -/
lemma configSetHT_def (d m : ℕ) (S T : Finset (Fin (m + 1))) (h_thr : ℝ)
    (n : Fin (m + 1) → ℕ) (τ : ℝ) :
    configSetHT d m S T h_thr n τ =
      {h | (0 : Fin (m + 1)) ∈ T ∧ T ⊂ S ∧
        0 ≤ h_thr ∧ h_thr ≤ τ * Real.sqrt ((d : ℝ) / ∑ k ∈ T, (n k : ℝ)) ∧
        ∀ k : Fin m, 0 ≤ h k ∧ (k.succ ∈ T → h k < h_thr) ∧ (k.succ ∈ S \ T → h k = h_thr) ∧
          (k.succ ∉ S → max h_thr (τ * Real.sqrt ((d : ℝ) / ∑ j ∈ S, (n j : ℝ))) < h k)} := by
  rfl

/-- Membership characterization for `configSetHT`. -/
@[simp, grind =]
theorem mem_configSetH_T_iff (d m : ℕ) (S T : Finset (Fin (m + 1))) (h_thr : ℝ)
    (n : Fin (m + 1) → ℕ) (τ : ℝ) (h : Fin m → ℝ) :
    h ∈ configSetHT d m S T h_thr n τ ↔
      (0 : Fin (m + 1)) ∈ T ∧ T ⊂ S ∧
        0 ≤ h_thr ∧ h_thr ≤ τ * Real.sqrt ((d : ℝ) / ∑ k ∈ T, (n k : ℝ)) ∧
        ∀ k : Fin m, 0 ≤ h k ∧ (k.succ ∈ T → h k < h_thr) ∧ (k.succ ∈ S \ T → h k = h_thr) ∧
          (k.succ ∉ S → max h_thr (τ * Real.sqrt ((d : ℝ) / ∑ j ∈ S, (n j : ℝ))) < h k) := by
  rfl

/-- Union bias configuration set `\mathcal{H}(S)` (`adaptable-config.tex:603-606`), with the
base case `S = {0}` defined as `{h | ∀ k, τ √(d / n₀) < h k}`. -/
def configSetH (d m : ℕ) (S : Finset (Fin (m + 1))) (n : Fin (m + 1) → ℕ) (τ : ℝ) :
    Set (Fin m → ℝ) :=
  if S = {0} then {h | ∀ k : Fin m, τ * Real.sqrt ((d : ℝ) / (n 0 : ℝ)) < h k}
  else ⋃ T : Finset (Fin (m + 1)), ⋃ h_thr : ℝ, configSetHT d m S T h_thr n τ

/-- Definitional expansion of `configSetH`. -/
lemma configSetH_def (d m : ℕ) (S : Finset (Fin (m + 1))) (n : Fin (m + 1) → ℕ) (τ : ℝ) :
    configSetH d m S n τ =
      if S = {0} then {h | ∀ k : Fin m, τ * Real.sqrt ((d : ℝ) / (n 0 : ℝ)) < h k}
      else ⋃ T : Finset (Fin (m + 1)), ⋃ h_thr : ℝ, configSetHT d m S T h_thr n τ := by rfl

/-- Membership characterization for `configSetH`. -/
@[simp, grind =]
theorem mem_configSetH_iff (d m : ℕ) (S : Finset (Fin (m + 1))) (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (h : Fin m → ℝ) :
    h ∈ configSetH d m S n τ ↔
      (if S = {0} then ∀ k : Fin m, τ * Real.sqrt ((d : ℝ) / (n 0 : ℝ)) < h k
       else ∃ T h_thr, h ∈ configSetHT d m S T h_thr n τ) := by
  rw [configSetH_def]; split_ifs <;> simp

/-- Every `h ∈ configSetH d m S n τ` makes `S` belong to `sourceSubsets m`, gives `0 ≤ h k`,
makes `S` the inclusion-greatest minimizer of `tradeoffObj`, and satisfies
`oracleRate d m h n τ ≤ 2 * tradeoffObj d m h n τ S`. -/
theorem mem_configSetH_implies_oracleOptimal {d m : ℕ} (hd : 1 ≤ d) {S : Finset (Fin (m + 1))}
    {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ) {h : Fin m → ℝ}
    (hh_mem : h ∈ configSetH d m S n τ) :
    S ∈ sourceSubsets m ∧ (∀ k, 0 ≤ h k) ∧
      ((∀ S' ∈ sourceSubsets m, tradeoffObj d m h n τ S ≤ tradeoffObj d m h n τ S') ∧
        (∀ S' ∈ sourceSubsets m,
          tradeoffObj d m h n τ S' = tradeoffObj d m h n τ S → S' ⊆ S)) ∧
      oracleRate d m h n τ ≤ 2 * tradeoffObj d m h n τ S := by
  rw [mem_configSetH_iff] at hh_mem
  by_cases hS0 : S = {0}
  · subst hS0; simp only [↓reduceIte] at hh_mem
    have hh_nn : ∀ k, 0 ≤ h k := fun k ↦ (by positivity : 0 ≤ τ * _).trans (hh_mem k).le
    have hS_mem := singleton_zero_mem_sourceSubsets m
    have hsup0 : (insert (0 : Fin (m + 1)) ({0} : Finset (Fin (m + 1)))).sup'
        (Finset.insert_nonempty 0 {0}) (padBias h) = 0 := by simp
    have hlevel : ({0} : Finset (Fin (m + 1))) = Finset.univ.filter (fun k ↦ padBias h k ≤ 0) := by
      ext k; cases k using Fin.cases with
      | zero => simp | succ j => simp [(lt_of_le_of_lt (by positivity) (hh_mem j)).not_ge]
    have hsep : ∀ k ∉ ({0} : Finset (Fin (m + 1))),
        max (0 : ℝ) (τ * Real.sqrt ((d : ℝ) / ∑ j ∈ ({0} : Finset (Fin (m + 1))), (n j : ℝ))) <
          padBias h k := fun k hk ↦ by
      cases k using Fin.cases with
      | zero => exact absurd (Finset.mem_singleton_self 0) hk
      | succ j =>
          rw [padBias_succ, Finset.sum_singleton, max_eq_right (by positivity)]
          exact hh_mem j
    exact ⟨hS_mem, hh_nn, (isGreatestMinimizer_tradeoffObj_iff hd hh_nn hn hτ hS_mem).mpr
      ⟨by rwa [hsup0], Or.inl hsup0, by rwa [hsup0]⟩, (oracleRate_le d m h n τ hS_mem).trans
        (oracleRateTerm_le_two_mul_tradeoffObj d m h n τ {0})⟩
  · simp only [hS0, ↓reduceIte] at hh_mem
    obtain ⟨T, h_thr, h0T, hTS, hthr0, hthr_le, hcoords⟩ := hh_mem
    have hh_nn : ∀ k, 0 ≤ h k := fun k ↦ (hcoords k).1
    have h0S : (0 : Fin (m + 1)) ∈ S := hTS.le h0T
    have hS_mem : S ∈ sourceSubsets m := (mem_sourceSubsets_iff m S).mpr h0S
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin m, j.succ ∈ S \ T := by
      obtain ⟨k, hkS, hkT⟩ := Finset.not_subset.mp hTS.not_subset
      cases k using Fin.cases with
      | zero => exact absurd h0T hkT | succ j => exact ⟨j, Finset.mem_sdiff.mpr ⟨hkS, hkT⟩⟩
    have hsup_eq : (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) = h_thr := by
      refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
      · rw [Finset.insert_eq_of_mem h0S] at hk
        cases k using Fin.cases with
        | zero => rwa [padBias_zero]
        | succ j => by_cases hjT : j.succ ∈ T <;>
            [exact ((hcoords j).2.1 hjT).le;
              exact ((hcoords j).2.2.1 (Finset.mem_sdiff.mpr ⟨hk, hjT⟩)).le]
      · rw [← (hcoords j₀).2.2.1 hj₀, ← padBias_succ h j₀]
        exact Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hj₀).1)
    have hlevel : S = Finset.univ.filter (fun k ↦ padBias h k ≤ h_thr) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hkS ↦ hsup_eq ▸ Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem hkS),
        fun hle ↦ ?_⟩
      by_contra hk_not; cases k using Fin.cases with
      | zero => exact hk_not h0S
      | succ j => rw [padBias_succ] at hle; linarith [(hcoords j).2.2.2 hk_not,
          le_max_left h_thr (τ * Real.sqrt ((d : ℝ) / ∑ i ∈ S, (n i : ℝ)))]
    have hcross : h_thr = 0 ∨ h_thr ^ 2 ≤ (d : ℝ) * τ ^ 2 /
        ∑ k ∈ Finset.univ.filter (fun k ↦ padBias h k < h_thr), (n k : ℝ) := by
      rcases hthr0.eq_or_lt with rfl | _; · exact Or.inl rfl
      right
      have hT_eq : T = Finset.univ.filter (fun k ↦ padBias h k < h_thr) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hkT ↦ by cases k using Fin.cases with
          | zero => rwa [padBias_zero] | succ j => exact (hcoords j).2.1 hkT, fun hk_lt ↦ ?_⟩
        by_contra hkT; cases k using Fin.cases with | zero => exact hkT h0T | succ j =>
          by_cases hjS : j.succ ∈ S
          · linarith [(hcoords j).2.2.1 (Finset.mem_sdiff.mpr ⟨hjS, hkT⟩), padBias_succ h j]
          · linarith [(hcoords j).2.2.2 hjS,
              le_max_left h_thr (τ * Real.sqrt ((d : ℝ) / ∑ i ∈ S, (n i : ℝ))), padBias_succ h j]
      rw [← hT_eq]; have _ := sum_n_pos_of_zero_mem hn h0T
      have hsq := pow_le_pow_left₀ hthr0 hthr_le 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith [show τ ^ 2 * ((d : ℝ) / ∑ k ∈ T, (n k : ℝ)) =
        (d : ℝ) * τ ^ 2 / ∑ k ∈ T, (n k : ℝ) by ring]
    have hsep : ∀ k ∉ S, max h_thr (τ * Real.sqrt ((d : ℝ) / ∑ j ∈ S, (n j : ℝ))) <
        padBias h k := fun k hk ↦ by
      cases k using Fin.cases with
      | zero => exact absurd h0S hk | succ j => exact (hcoords j).2.2.2 hk
    exact ⟨hS_mem, hh_nn, (isGreatestMinimizer_tradeoffObj_iff hd hh_nn hn hτ hS_mem).mpr
      ⟨by rwa [hsup_eq], by rwa [hsup_eq], by rwa [hsup_eq]⟩,
      (oracleRate_le d m h n τ hS_mem).trans (oracleRateTerm_le_two_mul_tradeoffObj d m h n τ S)⟩

/-- For any `h ∈ configSetH d m S n τ` (with `1 ≤ n j`, `0 < τ`) and any active source domain
`k.succ ∈ S`, `h k ≤ τ * √(d / n₀)` (`supp-sec-4.tex:1132`). -/
theorem oracleRate_mem_configSetH_le_two_mul_targetVar {d m : ℕ} {S : Finset (Fin (m + 1))}
    {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ) {h : Fin m → ℝ}
    (hh_mem : h ∈ configSetH d m S n τ) {k : Fin m} (hk : k.succ ∈ S) :
    h k ≤ τ * Real.sqrt ((d : ℝ) / (n 0 : ℝ)) := by
  rw [mem_configSetH_iff] at hh_mem
  by_cases hS0 : S = {0}
  · subst hS0; simp only [Finset.mem_singleton, Fin.succ_ne_zero] at hk
  · simp only [hS0, ↓reduceIte] at hh_mem
    obtain ⟨T, h_thr, h0T, _, _, hthr_le, hcoords⟩ := hh_mem
    have hthr_le_0 : h_thr ≤ τ * Real.sqrt ((d : ℝ) / (n 0 : ℝ)) :=
      hthr_le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
        (Nat.cast_nonneg d) (by exact_mod_cast hn 0)
        (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) h0T))) hτ.le)
    by_cases hkT : k.succ ∈ T
    · exact ((hcoords k).2.1 hkT).le.trans hthr_le_0
    · exact ((hcoords k).2.2.1 (Finset.mem_sdiff.mpr ⟨hk, hkT⟩)).le.trans hthr_le_0

/-- Separated multi-source transfer probability class `\mathcal{P}'(\mathbf{h}, \mathbf{n},
\tau, \kappa, S)` (`adaptable-config.tex:617-623`), correcting `k ∈ A`/`k ∉ A` to `k ∈ S`/`k ∉ S`.
Each `P ∈ separatedTransferClass` is a centered independent sub-Gaussian family with
`‖θ_{k+1} - θ_0‖ ≤ h_k` for `k.succ ∈ S` and pairwise separation
`κ τ max (√(d / n₀)) (√(d / n_{k+1})) < ‖θ_{k+1} - θ_0‖` for `k.succ ∉ S`. -/
def separatedTransferClass (d m : ℕ) (S : Finset (Fin (m + 1))) (h : Fin m → ℝ)
    (n : Fin (m + 1) → ℕ) (τ Cτ κ : ℝ) :
    Set (Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))) :=
  {P | IsProbabilityMeasure P ∧ 0 < τ ∧ 0 < Cτ ∧ 0 < κ ∧ (∀ k, 1 ≤ n k) ∧
    iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) P ∧
    ∃ θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d),
      (∀ k : Fin m, k.succ ∈ S → ‖θ k.succ - θ 0‖ ≤ h k) ∧
      (∀ k : Fin m, k.succ ∉ S →
        κ * τ * max (Real.sqrt ((d : ℝ) / (n 0 : ℝ))) (Real.sqrt ((d : ℝ) / (n k.succ : ℝ))) <
          ‖θ k.succ - θ 0‖) ∧
      (∀ k, ∫ ω, ω k ∂P = θ k) ∧
      ∀ (k : Fin (m + 1)) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 → ∀ t > 0,
        P.real {ω | t < ⟪a, ω k - θ k⟫_ℝ} ≤ Cτ * Real.exp (-(n k : ℝ) * t ^ 2 / (2 * τ ^ 2))}

/-- Definitional expansion of `separatedTransferClass`. -/
lemma separatedTransferClass_def (d m : ℕ) (S : Finset (Fin (m + 1))) (h : Fin m → ℝ)
    (n : Fin (m + 1) → ℕ) (τ Cτ κ : ℝ) :
    separatedTransferClass d m S h n τ Cτ κ =
      {P | IsProbabilityMeasure P ∧ 0 < τ ∧ 0 < Cτ ∧ 0 < κ ∧ (∀ k, 1 ≤ n k) ∧
        iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) P ∧
        ∃ θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d),
          (∀ k : Fin m, k.succ ∈ S → ‖θ k.succ - θ 0‖ ≤ h k) ∧
          (∀ k : Fin m, k.succ ∉ S →
            κ * τ * max (Real.sqrt ((d : ℝ) / (n 0 : ℝ)))
              (Real.sqrt ((d : ℝ) / (n k.succ : ℝ))) < ‖θ k.succ - θ 0‖) ∧
          (∀ k, ∫ ω, ω k ∂P = θ k) ∧
          ∀ (k : Fin (m + 1)) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 → ∀ t > 0,
            P.real {ω | t < ⟪a, ω k - θ k⟫_ℝ} ≤
              Cτ * Real.exp (-(n k : ℝ) * t ^ 2 / (2 * τ ^ 2))} := by rfl

/-- Membership characterization for `separatedTransferClass`. -/
@[simp, grind =]
theorem mem_separatedTransferClass_iff (d m : ℕ) (S : Finset (Fin (m + 1))) (h : Fin m → ℝ)
    (n : Fin (m + 1) → ℕ) (τ Cτ κ : ℝ)
    (P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))) :
    P ∈ separatedTransferClass d m S h n τ Cτ κ ↔
      IsProbabilityMeasure P ∧ 0 < τ ∧ 0 < Cτ ∧ 0 < κ ∧ (∀ k, 1 ≤ n k) ∧
        iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) P ∧
        ∃ θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d),
          (∀ k : Fin m, k.succ ∈ S → ‖θ k.succ - θ 0‖ ≤ h k) ∧
          (∀ k : Fin m, k.succ ∉ S →
            κ * τ * max (Real.sqrt ((d : ℝ) / (n 0 : ℝ)))
              (Real.sqrt ((d : ℝ) / (n k.succ : ℝ))) < ‖θ k.succ - θ 0‖) ∧
          (∀ k, ∫ ω, ω k ∂P = θ k) ∧
          ∀ (k : Fin (m + 1)) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 → ∀ t > 0,
            P.real {ω | t < ⟪a, ω k - θ k⟫_ℝ} ≤
              Cτ * Real.exp (-(n k : ℝ) * t ^ 2 / (2 * τ ^ 2)) := by rfl

section SeparatedTransferClassAPI

variable {d m : ℕ} {S : Finset (Fin (m + 1))} {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ}
  {τ Cτ κ : ℝ} {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}

/-- Every distribution in `separatedTransferClass` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_separatedTransferClass
    (hP : P ∈ separatedTransferClass d m S h n τ Cτ κ) : IsProbabilityMeasure P := hP.1

/-- Coordinate estimators under `separatedTransferClass` are mutually independent. -/
theorem iIndepFun_of_mem_separatedTransferClass
    (hP : P ∈ separatedTransferClass d m S h n τ Cτ κ) :
    iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) P :=
  hP.2.2.2.2.2.1

/-- Every distribution in `separatedTransferClass d m S h n τ Cτ κ` belongs to `transferClass`
under the effective bias vector
`k ↦ if k.succ ∈ S then h k else ‖∫ ω, ω k.succ ∂P - targetMean P‖`. -/
theorem mem_transferClass_effective_of_mem_separatedTransferClass
    (hP : P ∈ separatedTransferClass d m S h n τ Cτ κ) :
    P ∈ transferClass d m
      (fun k : Fin m ↦ if k.succ ∈ S then h k else ‖∫ ω, ω k.succ ∂P - targetMean P‖) n τ Cτ := by
  rw [mem_separatedTransferClass_iff] at hP
  obtain ⟨hprob, hτ, hCτ, _, hn, hindep, θ, hbin, _, hmean, htail⟩ := hP
  refine ⟨hprob, hτ, hCτ, hn, hindep, θ, fun k ↦ ?_, hmean, htail⟩
  by_cases hkS : k.succ ∈ S
  · simp only [hkS, ↓reduceIte]; exact hbin k hkS
  · simp only [hkS, ↓reduceIte, targetMean_def, hmean 0, hmean k.succ, le_rfl]

/-- Coordinate estimators are integrable under any distribution in `separatedTransferClass`. -/
theorem integrable_coord_of_mem_separatedTransferClass
    (hP : P ∈ separatedTransferClass d m S h n τ Cτ κ) (k : Fin (m + 1)) :
    Integrable (fun ω ↦ ω k) P :=
  integrable_coord_of_mem_transferClass
    (mem_transferClass_effective_of_mem_separatedTransferClass hP) k

/-- Fourth-moment Euclidean norm bound for any distribution in `separatedTransferClass`. -/
theorem integral_norm_sub_pow_four_le_of_mem_separatedTransferClass
    (hP : P ∈ separatedTransferClass d m S h n τ Cτ κ) (k : Fin (m + 1)) :
    ∫ ω, ‖ω k - ∫ ω', ω' k ∂P‖ ^ 4 ∂P ≤
      32 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n k : ℝ)) ^ 2 :=
  integral_norm_sub_pow_four_le_of_mem_transferClass
    (mem_transferClass_effective_of_mem_separatedTransferClass hP) k

/-- Oracle subset-weighted MSE bound at the true active set `S` under `separatedTransferClass`. -/
theorem oracleSubsetWeightedEstimator_transferRiskReal_le_of_mem_separatedTransferClass
    (hP : P ∈ separatedTransferClass d m S h n τ Cτ κ) (hS : S ∈ sourceSubsets m) :
    transferRiskReal (oracleSubsetWeightedEstimator n S) (targetMean P) P ≤
      max (4 * Cτ) 1 * oracleRateTerm d m h n τ S := by
  have hbound := oracleSubsetWeightedEstimator_transferRiskReal_le
    (mem_transferClass_effective_of_mem_separatedTransferClass hP) hS
  have hsup_eq : (insert 0 S).sup' (Finset.insert_nonempty 0 S)
        (padBias fun k : Fin m ↦ if k.succ ∈ S then h k else ‖∫ ω, ω k.succ ∂P - targetMean P‖) =
      (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) := by
    refine Finset.sup'_congr (Finset.insert_nonempty 0 S) rfl fun k hk ↦ ?_
    rw [Finset.insert_eq_of_mem ((mem_sourceSubsets_iff m S).mp hS)] at hk
    cases k using Fin.cases with
    | zero => simp only [padBias_zero]
    | succ j => rw [padBias_succ, padBias_succ, ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]
  rwa [oracleRateTerm_def, hsup_eq, ← oracleRateTerm_def] at hbound

end SeparatedTransferClassAPI

end ConfigSetsAndClass

/-! ### 3. Norm Sub-Gaussian Concentration -/

section NormConcentration

/-- Directional-to-norm sub-Gaussian tail lifting with arbitrary prefactor `C > 0` for all
dimensions `1 ≤ d` (via `measureReal_norm_gt_le_euclideanSpace` at `ε = 1 / 8`). -/
theorem norm_subgaussian_tail_of_directional_with_prefactor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (htail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
      P.real {ω | t < ⟪a, X ω⟫_ℝ} ≤ C * Real.exp (-t ^ 2 / β ^ 2))
    {t : ℝ} (ht : 2 * Real.sqrt (Real.log (max C 1) + 2 * Real.log 5) * β * Real.sqrt d < t) :
    P.real {ω | t < ‖X ω‖} ≤ Real.exp (-t ^ 2 / (2 * β ^ 2)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogC : 0 ≤ Real.log (max C 1) := Real.log_nonneg (le_max_right C 1)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  let L := Real.log (max C 1) + 2 * Real.log 5; have hL_pos : 0 < L := by linarith
  let σ : ℝ := β / Real.sqrt 2
  have h2σ2 : 2 * σ ^ 2 = β ^ 2 := by dsimp [σ]; rw [div_pow, Real.sq_sqrt zero_le_two]; field_simp
  have hnet := measureReal_norm_gt_le_euclideanSpace hd hC (σ := σ)
    (fun a ha s hs ↦ by rw [h2σ2]; exact htail a ha s hs) (ε := 1 / 8) (by norm_num) (by norm_num)
    (lt_of_le_of_lt (by positivity) ht)
  have hpref_le : C * (1 + 2 / (1 / 8 : ℝ)) ^ d ≤
      Real.exp (Real.log (max C 1) + 2 * (d : ℝ) * Real.log 5) := by
    have h17 : (17 : ℝ) ^ d ≤ Real.exp (2 * (d : ℝ) * Real.log 5) := by
      refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (17 : ℝ) ≤ 5 ^ 2) d).trans_eq ?_
      rw [← pow_mul, ← Real.rpow_natCast (5 : ℝ) (2 * d), Real.rpow_def_of_pos (by norm_num)]
      congr 1; push_cast; ring
    rw [show (1 + 2 / (1 / 8 : ℝ) : ℝ) = 17 by norm_num, Real.exp_add]
    exact mul_le_mul ((le_max_left C 1).trans_eq (Real.exp_log
      (zero_lt_one.trans_le (le_max_right C 1))).symm) h17 (by positivity) (Real.exp_nonneg _)
  have ht2_gt : 4 * L * β ^ 2 * (d : ℝ) < t ^ 2 := by
    have hsq := pow_lt_pow_left₀ (n := 2) ht (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt (Nat.cast_nonneg d)]
      at hsq
    linarith
  have hdiv_gt : Real.log (max C 1) + 2 * (d : ℝ) * Real.log 5 <
      (17 / 64 : ℝ) * (t ^ 2 / β ^ 2) := by
    have hrhs : Real.log (max C 1) + 2 * (d : ℝ) * Real.log 5 ≤ (17 / 16 : ℝ) * (d : ℝ) * L := by
      dsimp [L]; nlinarith
    have h2 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ht2_gt
      (by positivity : (0 : ℝ) < 17 / 64)) (sq_pos_of_pos hβ)
    rw [show (17 / 64 : ℝ) * (4 * L * β ^ 2 * (d : ℝ)) / β ^ 2 = (17 / 16 : ℝ) * (d : ℝ) * L by
      field_simp [hβ.ne']; norm_num] at h2
    linarith [show (17 / 64 : ℝ) * t ^ 2 / β ^ 2 = (17 / 64 : ℝ) * (t ^ 2 / β ^ 2) by ring]
  refine hnet.trans ((mul_le_mul_of_nonneg_right hpref_le (Real.exp_nonneg _)).trans ?_)
  rw [← Real.exp_add, h2σ2]; exact Real.exp_le_exp.mpr (by linarith [hdiv_gt,
    show -(1 - 1 / 8 : ℝ) ^ 2 * t ^ 2 / β ^ 2 = -(49 / 64 : ℝ) * (t ^ 2 / β ^ 2) by ring,
    show -t ^ 2 / (2 * β ^ 2) = -(1 / 2 : ℝ) * (t ^ 2 / β ^ 2) by ring])

/-- **Norm sub-Gaussian concentration (Lemma 37, `supp-sec-4.tex:1246-1252`)**:
for every `1 ≤ d`, `0 < β`, if `∀ a, ‖a‖ = 1 → ∀ t > 0, P{⟨a, X⟩ > t} ≤ exp(-t² / β²)`, then
for all `t > 2 * √(2 * log 5) * β * √d`, `P{‖X‖ > t} ≤ exp(-t² / (2 * β²))`. -/
theorem norm_subgaussian_tail_of_directional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {X : Ω → EuclideanSpace ℝ (Fin d)}
    {β : ℝ} (hβ : 0 < β)
    (htail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
      P.real {ω | t < ⟪a, X ω⟫_ℝ} ≤ Real.exp (-t ^ 2 / β ^ 2))
    {t : ℝ} (ht : 2 * Real.sqrt (2 * Real.log 5) * β * Real.sqrt d < t) :
    P.real {ω | t < ‖X ω‖} ≤ Real.exp (-t ^ 2 / (2 * β ^ 2)) :=
  norm_subgaussian_tail_of_directional_with_prefactor hd zero_lt_one hβ
    (fun a ha s hs ↦ by simpa only [one_mul] using htail a ha s hs)
    (by simpa only [max_self, Real.log_one, zero_add] using ht)

end NormConcentration

end Papers.arxiv_2605_09471

end
