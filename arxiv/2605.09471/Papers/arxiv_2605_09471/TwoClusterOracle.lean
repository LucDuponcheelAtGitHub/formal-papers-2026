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

import Mathlib.Basic.Real.Basic

/-!
# Two-Cluster Bias Configuration and Oracle Minimax Rate Characterization

Formalizes the two-cluster source bias configuration `twoClusterBiasVec` and the oracle minimax
rate equivalence (Eq. (4.5), `adaptable-config.tex:396-420`) from Section
4.2 of `arXiv:2605.09471v1` under standard Lean axioms.

## Main declarations

- `twoClusterMinSize`, `twoClusterBiasVec`, `embedSourceSubset`, and their `_def` / `@[simp]` API.
- `oracleRate_twoClusterBiasVec_eq_min_four`, `oracleRate_twoClusterBiasVec_eq`,
  `oracleRate_twoClusterBiasVec_fourTerm_bounds`: four-subset reduction and closed-form bounds.
- `twoClusterOracleBenchmark`, `twoClusterOracleRateMin`,
  `oracleRate_twoClusterBiasVec_le_benchmark`: verbatim vs. repaired two-cluster oracle benchmarks.
- `not_exists_const_mul_twoClusterOracleBenchmark_le_oracleRate`,
  `oracleRate_twoClusterBiasVec_equiv`: counterexample showing `b₁² ∨ b₂²` fails as a lower bound
  and the sharp `(1 / 2, 1 / c_bal)` two-sided equivalence for `twoClusterOracleRateMin`.

## Source correspondence

- `JMLR-sections/adaptable-config.tex`:
  - Two-cluster setup and `h^{\mathrm{cl}}` (lines 396–415): `twoClusterMinSize`,
    `twoClusterBiasVec`, `mem_biasBall_twoClusterBiasVec`,
    `oracleRate_twoClusterBiasVec_eq_min_four`, `oracleRate_twoClusterBiasVec_eq`,
    `oracleRate_twoClusterBiasVec_fourTerm_bounds`.
  - Eq. (4.5) (lines 416–420): `twoClusterOracleBenchmark`,
    `twoClusterOracleRateMin`, `oracleRate_twoClusterBiasVec_le_benchmark`,
    `not_exists_const_mul_twoClusterOracleBenchmark_le_oracleRate`,
    `oracleRate_twoClusterBiasVec_equiv`.

## Formalization notes

In `adaptable-config.tex:418`, simplifying the four-subset
minimum `\min\{d\tau^2/n, d\tau^2/(m_1 n) + b_1^2, d\tau^2/(m_2 n) + b_2^2,
d\tau^2/(m n) + b_1^2 \vee b_2^2\}` under `m_{\min} \ge c m` yields `b_1^2 \wedge b_2^2`
(`min (b₁ ^ 2) (b₂ ^ 2)`, formalized as `twoClusterOracleRateMin`) rather than `b_1^2 \vee b_2^2`
(`max (b₁ ^ 2) (b₂ ^ 2)`, formalized as `twoClusterOracleBenchmark`): when `b_1 = 0` and `b_2 = 1`
with `m_1 = m_2 = m / 2`, pooling cluster `G_1` achieves rate `O(d\tau^2 / (m n))` while
`twoClusterOracleBenchmark` stays bounded below by `\min(d\tau^2 / n, 1)`
(`not_exists_const_mul_twoClusterOracleBenchmark_le_oracleRate`).
-/

public section

noncomputable section

open Real Set
open scoped BigOperators

namespace Papers.arxiv_2605_09471

section TwoClusterOracleRate

/-- Minimum cluster cardinality `m_{\min} := |G_1| \wedge (m - |G_1|)` of a two-cluster partition
`(G₁, G₁ᶜ)` of `Fin m`. -/
def twoClusterMinSize (m : ℕ) (G₁ : Finset (Fin m)) : ℕ :=
  min G₁.card (m - G₁.card)

lemma twoClusterMinSize_def (m : ℕ) (G₁ : Finset (Fin m)) :
    twoClusterMinSize m G₁ = min G₁.card (m - G₁.card) := by rfl

/-- Identification of `twoClusterMinSize m G₁` with `min G₁.card G₁ᶜ.card`. -/
theorem twoClusterMinSize_eq_min_card_compl (m : ℕ) (G₁ : Finset (Fin m)) :
    twoClusterMinSize m G₁ = min G₁.card G₁ᶜ.card := by
  rw [twoClusterMinSize_def, Finset.card_compl, Fintype.card_fin]

@[simp]
theorem twoClusterMinSize_compl (m : ℕ) (G₁ : Finset (Fin m)) :
    twoClusterMinSize m G₁ᶜ = twoClusterMinSize m G₁ := by
  rw [twoClusterMinSize_eq_min_card_compl, compl_compl, min_comm,
    ← twoClusterMinSize_eq_min_card_compl]

/-- Twice the smaller cluster size never exceeds `m`. -/
theorem twoClusterMinSize_le_half (m : ℕ) (G₁ : Finset (Fin m)) :
    2 * twoClusterMinSize m G₁ ≤ m := by
  have hle : G₁.card ≤ m := (Finset.card_le_univ G₁).trans_eq (Fintype.card_fin m)
  rw [twoClusterMinSize_def]
  omega

/-- Two-cluster source bias vector `h^{\mathrm{cl}}_k = b₁` for `k ∈ G₁` and `b₂` for `k ∉ G₁`
(`adaptable-config.tex:405-410`). -/
def twoClusterBiasVec {m : ℕ} (G₁ : Finset (Fin m)) (b₁ b₂ : ℝ) : Fin m → ℝ :=
  fun k ↦ if k ∈ G₁ then b₁ else b₂

lemma twoClusterBiasVec_def {m : ℕ} (G₁ : Finset (Fin m)) (b₁ b₂ : ℝ) :
    twoClusterBiasVec G₁ b₁ b₂ = fun k ↦ if k ∈ G₁ then b₁ else b₂ := by rfl

@[simp]
theorem twoClusterBiasVec_apply {m : ℕ} (G₁ : Finset (Fin m)) (b₁ b₂ : ℝ) (k : Fin m) :
    twoClusterBiasVec G₁ b₁ b₂ k = if k ∈ G₁ then b₁ else b₂ := by rfl

@[simp]
theorem twoClusterBiasVec_compl {m : ℕ} (G₁ : Finset (Fin m)) (b₁ b₂ : ℝ) :
    twoClusterBiasVec G₁ᶜ b₂ b₁ = twoClusterBiasVec G₁ b₁ b₂ := by
  ext k; by_cases hk : k ∈ G₁ <;> simp [hk]

/-- Nonnegativity of `twoClusterBiasVec` from nonnegative cluster bias bounds. -/
theorem twoClusterBiasVec_nonneg {m : ℕ} (G₁ : Finset (Fin m)) {b₁ b₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (k : Fin m) :
    0 ≤ twoClusterBiasVec G₁ b₁ b₂ k := by
  rw [twoClusterBiasVec_apply]; split_ifs <;> assumption

/-- Any parameter tuple whose source coordinates lie at centers `μ₁` on `G₁` and `μ₂` on `G₁ᶜ`
within distances `b₁, b₂` of `θ₀ = θ 0` belongs to
`biasBall d m (twoClusterBiasVec G₁ b₁ b₂)`. -/
theorem mem_biasBall_twoClusterBiasVec_of_le {d m : ℕ} {G₁ : Finset (Fin m)}
    {θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {θ₀ μ₁ μ₂ : EuclideanSpace ℝ (Fin d)}
    {b₁ b₂ : ℝ} (hθ₀ : θ 0 = θ₀)
    (hθ₁ : ∀ k ∈ G₁, θ k.succ = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k.succ = μ₂)
    (hb₁ : ‖θ₀ - μ₁‖ ≤ b₁) (hb₂ : ‖θ₀ - μ₂‖ ≤ b₂) :
    θ ∈ biasBall d m (twoClusterBiasVec G₁ b₁ b₂) := by
  rw [mem_biasBall_iff]
  intro k
  by_cases hk : k ∈ G₁
  · rw [hθ₁ k hk, hθ₀, norm_sub_rev, twoClusterBiasVec_apply,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]
    exact hb₁
  · rw [hθ₂ k hk, hθ₀, norm_sub_rev, twoClusterBiasVec_apply,
      ite_eq_right_iff.mpr fun hin ↦ absurd hin hk]
    exact hb₂

/-- Exact-distance embedding of a two-cluster parameter tuple into
`biasBall d m (twoClusterBiasVec G₁ b₁ b₂)` (`adaptable-config.tex:401-410`). -/
theorem mem_biasBall_twoClusterBiasVec {d m : ℕ} {G₁ : Finset (Fin m)}
    {θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {θ₀ μ₁ μ₂ : EuclideanSpace ℝ (Fin d)}
    {b₁ b₂ : ℝ} (hθ₀ : θ 0 = θ₀)
    (hθ₁ : ∀ k ∈ G₁, θ k.succ = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k.succ = μ₂)
    (hb₁ : b₁ = ‖θ₀ - μ₁‖) (hb₂ : b₂ = ‖θ₀ - μ₂‖) :
    θ ∈ biasBall d m (twoClusterBiasVec G₁ b₁ b₂) :=
  mem_biasBall_twoClusterBiasVec_of_le hθ₀ hθ₁ hθ₂ hb₁.symm.le hb₂.symm.le

/-- Embedding of a source subset `A ⊆ Fin m` into `Fin (m + 1)` by adjoining target index `0`. -/
def embedSourceSubset {m : ℕ} (A : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  insert 0 (A.image Fin.succ)

lemma embedSourceSubset_def {m : ℕ} (A : Finset (Fin m)) :
    embedSourceSubset A = insert 0 (A.image Fin.succ) := by rfl

@[simp]
theorem zero_mem_embedSourceSubset {m : ℕ} (A : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∈ embedSourceSubset A :=
  Finset.mem_insert_self 0 _

@[simp]
theorem succ_mem_embedSourceSubset_iff {m : ℕ} (A : Finset (Fin m)) (k : Fin m) :
    k.succ ∈ embedSourceSubset A ↔ k ∈ A := by
  simp [embedSourceSubset_def, Fin.succ_ne_zero]

/-- Every `embedSourceSubset A` belongs to `sourceSubsets m`. -/
theorem embedSourceSubset_mem_sourceSubsets {m : ℕ} (A : Finset (Fin m)) :
    embedSourceSubset A ∈ sourceSubsets m := by
  rw [mem_sourceSubsets_iff]; exact zero_mem_embedSourceSubset A

@[simp]
theorem embedSourceSubset_empty {m : ℕ} :
    embedSourceSubset (∅ : Finset (Fin m)) = {0} := by
  simp [embedSourceSubset_def]

@[simp]
theorem embedSourceSubset_univ {m : ℕ} :
    embedSourceSubset (Finset.univ : Finset (Fin m)) = Finset.univ := by
  ext x; cases x using Fin.cases <;> simp [embedSourceSubset_def]

@[simp]
theorem card_embedSourceSubset {m : ℕ} (A : Finset (Fin m)) :
    (embedSourceSubset A).card = A.card + 1 := by
  rw [embedSourceSubset_def, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective A (Fin.succ_injective m)]
  simp [Fin.succ_ne_zero]

/-- Four-subset reduction of `oracleRate` under `twoClusterBiasVec G₁ b₁ b₂`
(`adaptable-config.tex:412-415`): for any sample-size vector `n` with `1 ≤ n 0` and
`0 ≤ b₁, b₂`, `oracleRate` equals the minimum of `oracleRateTerm` over `{0}`,
`embedSourceSubset G₁`, `embedSourceSubset G₁ᶜ`, and `Finset.univ`. -/
theorem oracleRate_twoClusterBiasVec_eq_min_four (d m : ℕ) (G₁ : Finset (Fin m))
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    {n : Fin (m + 1) → ℕ} (hn₀ : 1 ≤ n 0) (τ : ℝ) :
    let h := twoClusterBiasVec G₁ b₁ b₂
    oracleRate d m h n τ =
      min (oracleRateTerm d m h n τ {0})
        (min (oracleRateTerm d m h n τ (embedSourceSubset G₁))
          (min (oracleRateTerm d m h n τ (embedSourceSubset G₁ᶜ))
            (oracleRateTerm d m h n τ Finset.univ))) := by
  intro h
  apply le_antisymm
  · refine le_min (oracleRate_le d m h n τ (singleton_zero_mem_sourceSubsets m))
      (le_min (oracleRate_le d m h n τ (embedSourceSubset_mem_sourceSubsets G₁))
        (le_min (oracleRate_le d m h n τ (embedSourceSubset_mem_sourceSubsets G₁ᶜ))
          (oracleRate_le d m h n τ (univ_mem_sourceSubsets m))))
  · refine le_oracleRate d m h n τ fun S hS ↦ ?_
    have h0S : (0 : Fin (m + 1)) ∈ S := (mem_sourceSubsets_iff m S).mp hS
    have hNS_pos : 0 < ∑ k ∈ S, (n k : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast hn₀)
        (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (n k)) h0S)
    have hmono_term : ∀ T : Finset (Fin (m + 1)), S ⊆ T →
        (insert 0 T).sup' (Finset.insert_nonempty 0 T) (padBias h) ≤
          (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) →
        oracleRateTerm d m h n τ T ≤ oracleRateTerm d m h n τ S := fun T hST hsup ↦ by
      rw [oracleRateTerm_def, oracleRateTerm_def]
      have hsum_le : ∑ k ∈ S, (n k : ℝ) ≤ ∑ k ∈ T, (n k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hST fun k _ _ ↦ Nat.cast_nonneg (n k)
      have hdiv : (d : ℝ) * τ ^ 2 / (∑ k ∈ T, (n k : ℝ)) ≤
          (d : ℝ) * τ ^ 2 / (∑ k ∈ S, (n k : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hNS_pos hsum_le
      have hsup_nn :
          0 ≤ (insert 0 T).sup' (Finset.insert_nonempty 0 T) (padBias h) := by
        simpa only [padBias_zero] using
          Finset.le_sup' (padBias h) (Finset.mem_insert_self 0 T)
      exact add_le_add hdiv (pow_le_pow_left₀ hsup_nn hsup 2)
    by_cases h1 : ∃ j ∈ G₁, j.succ ∈ S <;> by_cases h2 : ∃ j ∈ G₁ᶜ, j.succ ∈ S
    · obtain ⟨j₁, hj₁G, hj₁S⟩ := h1
      obtain ⟨j₂, hj₂G, hj₂S⟩ := h2
      have hb₁_le : b₁ ≤ (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) := by
        have hm : j₁.succ ∈ insert 0 S := Finset.mem_insert_of_mem hj₁S
        have hle := Finset.le_sup' (padBias h) hm
        dsimp only [h] at hle
        rwa [padBias_succ, twoClusterBiasVec_apply,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hj₁G hnot] at hle
      have hb₂_le : b₂ ≤ (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) := by
        have hj₂n : j₂ ∉ G₁ := Finset.mem_compl.mp hj₂G
        have hm : j₂.succ ∈ insert 0 S := Finset.mem_insert_of_mem hj₂S
        have hle := Finset.le_sup' (padBias h) hm
        dsimp only [h] at hle
        rwa [padBias_succ, twoClusterBiasVec_apply,
          ite_eq_right_iff.mpr fun hin ↦ absurd hin hj₂n] at hle
      have hT_le : oracleRateTerm d m h n τ Finset.univ ≤ oracleRateTerm d m h n τ S := by
        refine hmono_term Finset.univ (Finset.subset_univ S)
          (Finset.sup'_le _ _ fun x _ ↦ ?_)
        cases x using Fin.cases with
        | zero => rw [padBias_zero]; exact hb₁.trans hb₁_le
        | succ j =>
          dsimp only [h]
          rw [padBias_succ, twoClusterBiasVec_apply]
          split_ifs <;> assumption
      exact (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans hT_le))
    · obtain ⟨j₁, hj₁G, hj₁S⟩ := h1
      push Not at h2
      have hsub : S ⊆ embedSourceSubset G₁ := fun x hx ↦ by
        cases x using Fin.cases with
        | zero => exact zero_mem_embedSourceSubset G₁
        | succ j =>
          rw [succ_mem_embedSourceSubset_iff]
          by_contra hjn
          exact h2 j (Finset.mem_compl.mpr hjn) hx
      have hb₁_le : b₁ ≤ (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) := by
        have hm : j₁.succ ∈ insert 0 S := Finset.mem_insert_of_mem hj₁S
        have hle := Finset.le_sup' (padBias h) hm
        dsimp only [h] at hle
        rwa [padBias_succ, twoClusterBiasVec_apply,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hj₁G hnot] at hle
      have hT_le :
          oracleRateTerm d m h n τ (embedSourceSubset G₁) ≤ oracleRateTerm d m h n τ S := by
        refine hmono_term (embedSourceSubset G₁) hsub (Finset.sup'_le _ _ fun x hx ↦ ?_)
        cases x using Fin.cases with
        | zero => rw [padBias_zero]; exact hb₁.trans hb₁_le
        | succ j =>
          have hjG : j ∈ G₁ := by
            simpa [embedSourceSubset_def, Fin.succ_ne_zero] using hx
          dsimp only [h]
          rw [padBias_succ, twoClusterBiasVec_apply,
            ite_eq_left_iff.mpr fun hnot ↦ absurd hjG hnot]
          exact hb₁_le
      exact (min_le_right _ _).trans ((min_le_left _ _).trans hT_le)
    · obtain ⟨j₂, hj₂G, hj₂S⟩ := h2
      push Not at h1
      have hsub : S ⊆ embedSourceSubset G₁ᶜ := fun x hx ↦ by
        cases x using Fin.cases with
        | zero => exact zero_mem_embedSourceSubset G₁ᶜ
        | succ j =>
          rw [succ_mem_embedSourceSubset_iff, Finset.mem_compl]
          exact fun hjG ↦ h1 j hjG hx
      have hb₂_le : b₂ ≤ (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) := by
        have hj₂n : j₂ ∉ G₁ := Finset.mem_compl.mp hj₂G
        have hm : j₂.succ ∈ insert 0 S := Finset.mem_insert_of_mem hj₂S
        have hle := Finset.le_sup' (padBias h) hm
        dsimp only [h] at hle
        rwa [padBias_succ, twoClusterBiasVec_apply,
          ite_eq_right_iff.mpr fun hin ↦ absurd hin hj₂n] at hle
      have hT_le :
          oracleRateTerm d m h n τ (embedSourceSubset G₁ᶜ) ≤ oracleRateTerm d m h n τ S := by
        refine hmono_term (embedSourceSubset G₁ᶜ) hsub (Finset.sup'_le _ _ fun x hx ↦ ?_)
        cases x using Fin.cases with
        | zero => rw [padBias_zero]; exact hb₂.trans hb₂_le
        | succ j =>
          have hjGc : j ∈ G₁ᶜ := by
            simpa [embedSourceSubset_def, Fin.succ_ne_zero] using hx
          have hjn : j ∉ G₁ := Finset.mem_compl.mp hjGc
          dsimp only [h]
          rw [padBias_succ, twoClusterBiasVec_apply,
            ite_eq_right_iff.mpr fun hin ↦ absurd hin hjn]
          exact hb₂_le
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans hT_le))
    · push Not at h1 h2
      have hS0 : S = {0} := by
        ext x; constructor
        · intro hx
          cases x using Fin.cases with
          | zero => simp
          | succ j =>
            by_cases hj : j ∈ G₁
            · exact (h1 j hj hx).elim
            · exact (h2 j (Finset.mem_compl.mpr hj) hx).elim
        · intro hx; simpa [Finset.mem_singleton.mp hx] using h0S
      rw [hS0]; exact min_le_left _ _

/-- Closed-form four-branch evaluation of `oracleRate` under equal domain sample sizes
`n k = n_dom` (`1 ≤ n_dom`, `0 ≤ b₁, b₂`). -/
theorem oracleRate_twoClusterBiasVec_eq (d m : ℕ) (G₁ : Finset (Fin m))
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    {n : Fin (m + 1) → ℕ} {n_dom : ℕ} (hn_dom : 1 ≤ n_dom) (hn : ∀ k, n k = n_dom) (τ : ℝ) :
    oracleRate d m (twoClusterBiasVec G₁ b₁ b₂) n τ =
      min ((d : ℝ) * τ ^ 2 / (n_dom : ℝ))
        (min ((d : ℝ) * τ ^ 2 / (((G₁.card : ℝ) + 1) * (n_dom : ℝ)) + b₁ ^ 2)
          (min ((d : ℝ) * τ ^ 2 / (((G₁ᶜ.card : ℝ) + 1) * (n_dom : ℝ)) + b₂ ^ 2)
            ((d : ℝ) * τ ^ 2 / (((m : ℝ) + 1) * (n_dom : ℝ)) +
              max (b₁ ^ 2) (b₂ ^ 2)))) := by
  let h := twoClusterBiasVec G₁ b₁ b₂
  have hn0 : 1 ≤ n 0 := hn 0 ▸ hn_dom
  rw [oracleRate_twoClusterBiasVec_eq_min_four d m G₁ hb₁ hb₂ hn0 τ]
  have hsum_eq : ∀ A : Finset (Fin m),
      ∑ k ∈ embedSourceSubset A, (n k : ℝ) = ((A.card : ℝ) + 1) * (n_dom : ℝ) := fun A ↦ by
    simp [hn, Finset.sum_const, nsmul_eq_mul, card_embedSourceSubset, Nat.cast_add]
  have hterm_le : ∀ (A : Finset (Fin m)) {B : ℝ}, 0 ≤ B → (∀ j ∈ A, h j ≤ B) →
      oracleRateTerm d m h n τ (embedSourceSubset A) ≤
        (d : ℝ) * τ ^ 2 / (((A.card : ℝ) + 1) * (n_dom : ℝ)) + B ^ 2 :=
    fun A B hB hAB ↦ by
      rw [oracleRateTerm_def, hsum_eq A]
      have hsup_nn : 0 ≤ (insert 0 (embedSourceSubset A)).sup'
          (Finset.insert_nonempty 0 _) (padBias h) := by
        simpa only [padBias_zero] using
          Finset.le_sup' (padBias h) (Finset.mem_insert_self 0 (embedSourceSubset A))
      have hsup_le : (insert 0 (embedSourceSubset A)).sup'
          (Finset.insert_nonempty 0 _) (padBias h) ≤ B := by
        refine Finset.sup'_le _ _ fun x hx ↦ ?_
        cases x using Fin.cases with
        | zero => rw [padBias_zero]; exact hB
        | succ j =>
          have hjA : j ∈ A := by simpa [embedSourceSubset_def, Fin.succ_ne_zero] using hx
          rw [padBias_succ]; exact hAB j hjA
      exact add_le_add le_rfl (pow_le_pow_left₀ hsup_nn hsup_le 2)
  have hmax_sq : (max b₁ b₂) ^ 2 = max (b₁ ^ 2) (b₂ ^ 2) := by
    rcases le_total b₁ b₂ with hle | hle
    · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ hb₁ hle 2)]
    · rw [max_eq_left hle, max_eq_left (pow_le_pow_left₀ hb₂ hle 2)]
  have h0_eq : oracleRateTerm d m h n τ {0} = (d : ℝ) * τ ^ 2 / (n_dom : ℝ) := by
    simp [hn]
  apply le_antisymm
  · refine le_min ((min_le_left _ _).trans_eq h0_eq) (le_min ?_ (le_min ?_ ?_))
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (hterm_le G₁ hb₁ fun j hj ↦ by simp [h, hj])
    · exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
        (hterm_le G₁ᶜ hb₂ fun j hj ↦ by simp [h, Finset.mem_compl.mp hj])
    · have huniv :=
          hterm_le Finset.univ (le_trans hb₁ (le_max_left b₁ b₂)) fun j _ ↦ by
            dsimp only [h]
            rw [twoClusterBiasVec_apply]
            split_ifs
            · exact le_max_left b₁ b₂
            · exact le_max_right b₁ b₂
      rw [embedSourceSubset_univ, Finset.card_univ, Fintype.card_fin, hmax_sq] at huniv
      exact ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))).trans huniv
  · set R := min ((d : ℝ) * τ ^ 2 / (n_dom : ℝ))
      (min ((d : ℝ) * τ ^ 2 / (((G₁.card : ℝ) + 1) * (n_dom : ℝ)) + b₁ ^ 2)
        (min ((d : ℝ) * τ ^ 2 / (((G₁ᶜ.card : ℝ) + 1) * (n_dom : ℝ)) + b₂ ^ 2)
          ((d : ℝ) * τ ^ 2 / (((m : ℝ) + 1) * (n_dom : ℝ)) +
            max (b₁ ^ 2) (b₂ ^ 2))))
    have hR1 : R ≤ oracleRateTerm d m h n τ {0} := h0_eq.symm ▸ min_le_left _ _
    have hRG1 : R ≤ oracleRateTerm d m h n τ (embedSourceSubset G₁) := by
      rcases G₁.eq_empty_or_nonempty with rfl | ⟨j₁, hj₁⟩
      · simpa using hR1
      · have hge : b₁ ≤ (insert 0 (embedSourceSubset G₁)).sup'
            (Finset.insert_nonempty 0 _) (padBias h) := by
          have hm : j₁.succ ∈ insert 0 (embedSourceSubset G₁) :=
            Finset.mem_insert_of_mem ((succ_mem_embedSourceSubset_iff G₁ j₁).mpr hj₁)
          have hle := Finset.le_sup' (padBias h) hm
          dsimp only [h] at hle
          rwa [padBias_succ, twoClusterBiasVec_apply,
            ite_eq_left_iff.mpr fun hnot ↦ absurd hj₁ hnot] at hle
        have hsq : b₁ ^ 2 ≤ ((insert 0 (embedSourceSubset G₁)).sup'
            (Finset.insert_nonempty 0 _) (padBias h)) ^ 2 :=
          pow_le_pow_left₀ hb₁ hge 2
        refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
        rw [oracleRateTerm_def, hsum_eq G₁]; linarith
    have hRG2 : R ≤ oracleRateTerm d m h n τ (embedSourceSubset G₁ᶜ) := by
      rcases G₁ᶜ.eq_empty_or_nonempty with hGc | ⟨j₂, hj₂⟩
      · rw [hGc, embedSourceSubset_empty]; exact hR1
      · have hge : b₂ ≤ (insert 0 (embedSourceSubset G₁ᶜ)).sup'
            (Finset.insert_nonempty 0 _) (padBias h) := by
          have hm : j₂.succ ∈ insert 0 (embedSourceSubset G₁ᶜ) :=
            Finset.mem_insert_of_mem ((succ_mem_embedSourceSubset_iff G₁ᶜ j₂).mpr hj₂)
          have hjn : j₂ ∉ G₁ := Finset.mem_compl.mp hj₂
          have hle := Finset.le_sup' (padBias h) hm
          dsimp only [h] at hle
          rwa [padBias_succ, twoClusterBiasVec_apply,
            ite_eq_right_iff.mpr fun hin ↦ absurd hin hjn] at hle
        have hsq : b₂ ^ 2 ≤ ((insert 0 (embedSourceSubset G₁ᶜ)).sup'
            (Finset.insert_nonempty 0 _) (padBias h)) ^ 2 :=
          pow_le_pow_left₀ hb₂ hge 2
        refine ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))).trans ?_
        rw [oracleRateTerm_def, hsum_eq G₁ᶜ]; linarith
    refine le_min hR1 (le_min hRG1 (le_min hRG2 ?_))
    rcases G₁.eq_empty_or_nonempty with rfl | ⟨j₁, hj₁⟩
    · have hcompl_univ : (∅ : Finset (Fin m))ᶜ = Finset.univ := Finset.compl_empty
      simpa [hcompl_univ] using hRG2
    · rcases G₁ᶜ.eq_empty_or_nonempty with hGc | ⟨j₂, hj₂⟩
      · have hG1_univ : G₁ = Finset.univ := by
          rw [← compl_compl G₁, hGc, Finset.compl_empty]
        dsimp only [h] at hRG1
        simpa [hG1_univ] using hRG1
      · have hb₁_le : b₁ ≤ (insert 0 (Finset.univ : Finset (Fin (m + 1)))).sup'
            (Finset.insert_nonempty 0 _) (padBias h) := by
          have hm : j₁.succ ∈ insert 0 (Finset.univ : Finset (Fin (m + 1))) :=
            Finset.mem_insert_of_mem (Finset.mem_univ j₁.succ)
          have hle := Finset.le_sup' (padBias h) hm
          dsimp only [h] at hle
          rwa [padBias_succ, twoClusterBiasVec_apply,
            ite_eq_left_iff.mpr fun hnot ↦ absurd hj₁ hnot] at hle
        have hb₂_le : b₂ ≤ (insert 0 (Finset.univ : Finset (Fin (m + 1)))).sup'
            (Finset.insert_nonempty 0 _) (padBias h) := by
          have hjn : j₂ ∉ G₁ := Finset.mem_compl.mp hj₂
          have hm : j₂.succ ∈ insert 0 (Finset.univ : Finset (Fin (m + 1))) :=
            Finset.mem_insert_of_mem (Finset.mem_univ j₂.succ)
          have hle := Finset.le_sup' (padBias h) hm
          dsimp only [h] at hle
          rwa [padBias_succ, twoClusterBiasVec_apply,
            ite_eq_right_iff.mpr fun hin ↦ absurd hin hjn] at hle
        have hsq : max (b₁ ^ 2) (b₂ ^ 2) ≤
            ((insert 0 (Finset.univ : Finset (Fin (m + 1)))).sup'
              (Finset.insert_nonempty 0 _) (padBias h)) ^ 2 := by
          rw [← hmax_sq]
          exact pow_le_pow_left₀ (hb₁.trans (le_max_left b₁ b₂)) (max_le hb₁_le hb₂_le) 2
        have hsum_u : ∑ k : Fin (m + 1), (n k : ℝ) = ((m : ℝ) + 1) * (n_dom : ℝ) := by
          simpa [embedSourceSubset_univ, Finset.card_univ, Fintype.card_fin] using
            hsum_eq Finset.univ
        refine ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))).trans ?_
        rw [oracleRateTerm_def, hsum_u]; linarith

/-- Explicit `(1 / 2, 1)` two-sided comparison matching `adaptable-config.tex:414` (where source
denominators are written `m₁ n, m₂ n, m n` rather than `(m₁ + 1) n, (m₂ + 1) n, (m + 1) n`). -/
theorem oracleRate_twoClusterBiasVec_fourTerm_bounds (d m : ℕ) (G₁ : Finset (Fin m))
    (hm₁ : 1 ≤ G₁.card) (hm₂ : 1 ≤ m - G₁.card)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    {n : Fin (m + 1) → ℕ} {n_dom : ℕ} (hn_dom : 1 ≤ n_dom) (hn : ∀ k, n k = n_dom) (τ : ℝ) :
    let R₄ := min ((d : ℝ) * τ ^ 2 / (n_dom : ℝ))
      (min ((d : ℝ) * τ ^ 2 / ((G₁.card : ℝ) * (n_dom : ℝ)) + b₁ ^ 2)
        (min ((d : ℝ) * τ ^ 2 / ((G₁ᶜ.card : ℝ) * (n_dom : ℝ)) + b₂ ^ 2)
          ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ)) + max (b₁ ^ 2) (b₂ ^ 2))))
    (1 / 2 : ℝ) * R₄ ≤ oracleRate d m (twoClusterBiasVec G₁ b₁ b₂) n τ ∧
      oracleRate d m (twoClusterBiasVec G₁ b₁ b₂) n τ ≤ R₄ := by
  intro R₄
  rw [oracleRate_twoClusterBiasVec_eq d m G₁ hb₁ hb₂ hn_dom hn τ]
  have hm : 1 ≤ m := by omega
  have hGc : 1 ≤ G₁ᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; exact hm₂
  have hn_pos : (0 : ℝ) < n_dom := Nat.cast_pos.mpr hn_dom
  have hterm_bounds : ∀ {k : ℕ}, 1 ≤ k → ∀ {B : ℝ}, 0 ≤ B →
      (1 / 2 : ℝ) * ((d : ℝ) * τ ^ 2 / ((k : ℝ) * (n_dom : ℝ)) + B) ≤
        (d : ℝ) * τ ^ 2 / (((k : ℝ) + 1) * (n_dom : ℝ)) + B ∧
      (d : ℝ) * τ ^ 2 / (((k : ℝ) + 1) * (n_dom : ℝ)) + B ≤
        (d : ℝ) * τ ^ 2 / ((k : ℝ) * (n_dom : ℝ)) + B := fun {k} hk {B} hB ↦ by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < k := by linarith
    have hup : (d : ℝ) * τ ^ 2 / (((k : ℝ) + 1) * (n_dom : ℝ)) ≤
        (d : ℝ) * τ ^ 2 / ((k : ℝ) * (n_dom : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hlo : (1 / 2 : ℝ) * ((d : ℝ) * τ ^ 2 / ((k : ℝ) * (n_dom : ℝ))) ≤
        (d : ℝ) * τ ^ 2 / (((k : ℝ) + 1) * (n_dom : ℝ)) := by
      rw [show (1 / 2 : ℝ) * ((d : ℝ) * τ ^ 2 / ((k : ℝ) * (n_dom : ℝ))) =
          (d : ℝ) * τ ^ 2 / ((2 * (k : ℝ)) * (n_dom : ℝ)) by
        field_simp [hk_pos.ne', hn_pos.ne']]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hl1, hu1⟩ := hterm_bounds hm₁ (B := b₁ ^ 2) (sq_nonneg b₁)
  obtain ⟨hl2, hu2⟩ := hterm_bounds hGc (B := b₂ ^ 2) (sq_nonneg b₂)
  obtain ⟨hl3, hu3⟩ := hterm_bounds hm (B := max (b₁ ^ 2) (b₂ ^ 2))
    (le_max_of_le_left (sq_nonneg b₁))
  constructor
  · refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · have hle : R₄ ≤ (d : ℝ) * τ ^ 2 / (n_dom : ℝ) := min_le_left _ _
      have hnn : 0 ≤ (d : ℝ) * τ ^ 2 / (n_dom : ℝ) := by positivity
      linarith
    · have hle : R₄ ≤ (d : ℝ) * τ ^ 2 / ((G₁.card : ℝ) * (n_dom : ℝ)) + b₁ ^ 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · have hle : R₄ ≤ (d : ℝ) * τ ^ 2 / ((G₁ᶜ.card : ℝ) * (n_dom : ℝ)) + b₂ ^ 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    · have hle :
          R₄ ≤ (d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ)) + max (b₁ ^ 2) (b₂ ^ 2) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
  · exact min_le_min le_rfl (min_le_min hu1 (min_le_min hu2 hu3))

/-- Verbatim benchmark `M_{\mathrm{cl}} := \min(d\tau^2 / n, d\tau^2 / (m n) + \max(b_1^2, b_2^2))`
defined in Eq. (4.5) (`adaptable-config.tex:418`). -/
def twoClusterOracleBenchmark (d m n : ℕ) (τ b₁ b₂ : ℝ) : ℝ :=
  min ((d : ℝ) * τ ^ 2 / (n : ℝ))
    ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n : ℝ)) + max (b₁ ^ 2) (b₂ ^ 2))

lemma twoClusterOracleBenchmark_def (d m n : ℕ) (τ b₁ b₂ : ℝ) :
    twoClusterOracleBenchmark d m n τ b₁ b₂ =
      min ((d : ℝ) * τ ^ 2 / (n : ℝ))
        ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n : ℝ)) + max (b₁ ^ 2) (b₂ ^ 2)) := by rfl

/-- Repaired balanced two-cluster oracle rate
`M_{\mathrm{cl}}^{\wedge} := \min(d\tau^2 / n, d\tau^2 / (m n) + \min(b_1^2, b_2^2))`. -/
def twoClusterOracleRateMin (d m n : ℕ) (τ b₁ b₂ : ℝ) : ℝ :=
  min ((d : ℝ) * τ ^ 2 / (n : ℝ))
    ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n : ℝ)) + min (b₁ ^ 2) (b₂ ^ 2))

lemma twoClusterOracleRateMin_def (d m n : ℕ) (τ b₁ b₂ : ℝ) :
    twoClusterOracleRateMin d m n τ b₁ b₂ =
      min ((d : ℝ) * τ ^ 2 / (n : ℝ))
        ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n : ℝ)) + min (b₁ ^ 2) (b₂ ^ 2)) := by rfl

/-- `twoClusterOracleRateMin` is always nonnegative. -/
theorem twoClusterOracleRateMin_nonneg (d m n : ℕ) (τ b₁ b₂ : ℝ) :
    0 ≤ twoClusterOracleRateMin d m n τ b₁ b₂ := by
  rw [twoClusterOracleRateMin_def]
  exact le_min (by positivity)
    (add_nonneg (by positivity) (le_min (sq_nonneg b₁) (sq_nonneg b₂)))

/-- `twoClusterOracleBenchmark` is always nonnegative. -/
theorem twoClusterOracleBenchmark_nonneg (d m n : ℕ) (τ b₁ b₂ : ℝ) :
    0 ≤ twoClusterOracleBenchmark d m n τ b₁ b₂ := by
  rw [twoClusterOracleBenchmark_def]
  exact le_min (by positivity)
    (add_nonneg (by positivity) (le_max_of_le_left (sq_nonneg b₁)))

/-- `twoClusterOracleRateMin` never exceeds `twoClusterOracleBenchmark`. -/
theorem twoClusterOracleRateMin_le_twoClusterOracleBenchmark (d m n : ℕ) (τ b₁ b₂ : ℝ) :
    twoClusterOracleRateMin d m n τ b₁ b₂ ≤ twoClusterOracleBenchmark d m n τ b₁ b₂ :=
  min_le_min le_rfl (add_le_add le_rfl (min_le_max))

/-- Upper bound `oracleRate ≤ twoClusterOracleBenchmark` (`adaptable-config.tex:418`). -/
theorem oracleRate_twoClusterBiasVec_le_benchmark (d m : ℕ) (hm : 1 ≤ m)
    (G₁ : Finset (Fin m)) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    {n : Fin (m + 1) → ℕ} {n_dom : ℕ} (hn_dom : 1 ≤ n_dom) (hn : ∀ k, n k = n_dom) (τ : ℝ) :
    oracleRate d m (twoClusterBiasVec G₁ b₁ b₂) n τ ≤
      twoClusterOracleBenchmark d m n_dom τ b₁ b₂ := by
  rw [oracleRate_twoClusterBiasVec_eq d m G₁ hb₁ hb₂ hn_dom hn τ, twoClusterOracleBenchmark_def]
  refine min_le_min le_rfl ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n_dom := Nat.cast_pos.mpr hn_dom
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
    le_rfl

/-- **Counterexample to the lower-bound direction of Eq. (4.5) with
`b₁² ∨ b₂²`**: for every constant `c₀ > 0`, there exist a balanced two-cluster configuration
(`2 ≤ m`, `twoClusterMinSize m G₁ = m / 2`), equal sample sizes `n_dom = 1`, `d = 1`, `τ = 1`,
and a genuine two-cluster parameter tuple `θ ∈ biasBall 1 m (twoClusterBiasVec G₁ b₁ b₂)` with
`b₁ = ‖θ 0 - μ₁‖ = 0` and `b₂ = ‖θ 0 - μ₂‖ = 1` such that
`oracleRate < c₀ * twoClusterOracleBenchmark`. -/
theorem not_exists_const_mul_twoClusterOracleBenchmark_le_oracleRate :
    ∀ {c₀ : ℝ}, 0 < c₀ →
      ∃ (m : ℕ) (G₁ : Finset (Fin m)) (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin 1))
        (μ₁ μ₂ : EuclideanSpace ℝ (Fin 1)),
        2 ≤ m ∧ (1 / 2 : ℝ) * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ) ∧
        (∀ k ∈ G₁, θ k.succ = μ₁) ∧ (∀ k ∉ G₁, θ k.succ = μ₂) ∧
        θ ∈ biasBall 1 m (twoClusterBiasVec G₁ ‖θ 0 - μ₁‖ ‖θ 0 - μ₂‖) ∧
        oracleRate 1 m (twoClusterBiasVec G₁ ‖θ 0 - μ₁‖ ‖θ 0 - μ₂‖) (fun _ ↦ 1) 1 <
          c₀ * twoClusterOracleBenchmark 1 m 1 1 ‖θ 0 - μ₁‖ ‖θ 0 - μ₂‖ := by
  intro c₀ hc₀
  let k : ℕ := Nat.ceil (1 / c₀) + 1
  let m : ℕ := 2 * k
  have hm2 : 2 ≤ m := by omega
  let G₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k
  have hG₁_card : G₁.card = k := by
    have heq : G₁ = Finset.map ⟨fun i : Fin k ↦ (⟨i.1, by omega⟩ : Fin m),
        fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩ Finset.univ := by
      ext i
      simp only [G₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ by subst hj; exact j.2⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hmin : twoClusterMinSize m G₁ = k := by
    rw [twoClusterMinSize_def, hG₁_card, show m - k = k by omega, min_self]
  let μ₁ : EuclideanSpace ℝ (Fin 1) := 0
  let μ₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let θ : Fin (m + 1) → EuclideanSpace ℝ (Fin 1) :=
    Fin.cases 0 (fun j ↦ if j ∈ G₁ then μ₁ else μ₂)
  have hθ0 : θ 0 = 0 := rfl
  have hb₁ : ‖θ 0 - μ₁‖ = 0 := by simp [hθ0, μ₁]
  have hb₂ : ‖θ 0 - μ₂‖ = 1 := by simp [hθ0, μ₂]
  have hθ₁ : ∀ j ∈ G₁, θ j.succ = μ₁ := fun j hj ↦ by simp [θ, hj]
  have hθ₂ : ∀ j ∉ G₁, θ j.succ = μ₂ := fun j hj ↦ by simp [θ, hj]
  refine ⟨m, G₁, θ, μ₁, μ₂, hm2, ?_, hθ₁, hθ₂,
    mem_biasBall_twoClusterBiasVec rfl hθ₁ hθ₂ rfl rfl, ?_⟩
  · rw [hmin]; push_cast [m]; linarith
  · rw [hb₁, hb₂]
    have hbench : twoClusterOracleBenchmark 1 m 1 1 0 1 = 1 := by
      rw [twoClusterOracleBenchmark_def]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hpos : 0 < (1 : ℝ) * 1 ^ 2 / ((m : ℝ) * 1) := by positivity
      have hmax : max ((0 : ℝ) ^ 2) ((1 : ℝ) ^ 2) = 1 := by norm_num
      rw [hmax]
      norm_num
    have horacle : oracleRate 1 m (twoClusterBiasVec G₁ 0 1) (fun _ ↦ 1) 1 ≤
        1 / ((k : ℝ) + 1) := by
      rw [oracleRate_twoClusterBiasVec_eq 1 m G₁ le_rfl zero_le_one (le_refl 1)
        (fun _ ↦ rfl) 1, hG₁_card]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (by ring)
    rw [hbench, mul_one]
    refine horacle.trans_lt ?_
    have hceil : 1 / c₀ ≤ (Nat.ceil (1 / c₀) : ℝ) := Nat.le_ceil (1 / c₀)
    have hk_gt : 1 / c₀ < (k : ℝ) + 1 := by
      have : (k : ℝ) = (Nat.ceil (1 / c₀) : ℝ) + 1 := by push_cast [k]; ring
      linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmul : 1 < c₀ * ((k : ℝ) + 1) := by
      have h' := (div_lt_iff₀ hc₀).mp hk_gt
      rwa [mul_comm] at h'
    exact (div_lt_iff₀ hk1_pos).mpr hmul

/-- **Balanced Two-Cluster Oracle Rate Equivalence**:
under equal domain sample sizes `n k = n_dom` (`1 ≤ n_dom`, `1 ≤ m`, `0 ≤ b₁, b₂`) and cluster
balance `c_bal * m ≤ twoClusterMinSize m G₁` (`0 < c_bal`), `oracleRate` is equivalent up to
explicit constants `(1 / 2, 1 / c_bal)` to `twoClusterOracleRateMin d m n_dom τ b₁ b₂`. -/
theorem oracleRate_twoClusterBiasVec_equiv (d m : ℕ) (hm : 1 ≤ m) (G₁ : Finset (Fin m))
    {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    {n : Fin (m + 1) → ℕ} {n_dom : ℕ} (hn_dom : 1 ≤ n_dom) (hn : ∀ k, n k = n_dom) (τ : ℝ) :
    (1 / 2 : ℝ) * twoClusterOracleRateMin d m n_dom τ b₁ b₂ ≤
        oracleRate d m (twoClusterBiasVec G₁ b₁ b₂) n τ ∧
      oracleRate d m (twoClusterBiasVec G₁ b₁ b₂) n τ ≤
        (1 / c_bal) * twoClusterOracleRateMin d m n_dom τ b₁ b₂ := by
  rw [oracleRate_twoClusterBiasVec_eq d m G₁ hb₁ hb₂ hn_dom hn τ, twoClusterOracleRateMin_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n_dom := Nat.cast_pos.mpr hn_dom
  have hc_le_half : c_bal ≤ 1 / 2 := by
    have h2 : (2 : ℝ) * (twoClusterMinSize m G₁ : ℝ) ≤ m := by
      exact_mod_cast twoClusterMinSize_le_half m G₁
    nlinarith
  have h1_le_inv : 1 ≤ 1 / c_bal := (le_div_iff₀ hc_bal).mpr (by linarith)
  have hm1_le : (G₁.card : ℝ) ≤ m := by
    exact_mod_cast (Finset.card_le_univ G₁).trans_eq (Fintype.card_fin m)
  have hm2_le : (G₁ᶜ.card : ℝ) ≤ m := by
    exact_mod_cast (Finset.card_le_univ G₁ᶜ).trans_eq (Fintype.card_fin m)
  have hm1_ge : c_bal * (m : ℝ) ≤ (G₁.card : ℝ) :=
    hbal.trans (by
      rw [twoClusterMinSize_eq_min_card_compl]
      exact_mod_cast Nat.min_le_left G₁.card G₁ᶜ.card)
  have hm2_ge : c_bal * (m : ℝ) ≤ (G₁ᶜ.card : ℝ) :=
    hbal.trans (by
      rw [twoClusterMinSize_eq_min_card_compl]
      exact_mod_cast Nat.min_le_right G₁.card G₁ᶜ.card)
  set M₀ := min ((d : ℝ) * τ ^ 2 / (n_dom : ℝ))
    ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ)) + min (b₁ ^ 2) (b₂ ^ 2))
  constructor
  · have hlo_card : ∀ {k : ℝ}, 0 ≤ k → k ≤ m → ∀ {B : ℝ}, min (b₁ ^ 2) (b₂ ^ 2) ≤ B →
        (1 / 2 : ℝ) * M₀ ≤ (d : ℝ) * τ ^ 2 / ((k + 1) * (n_dom : ℝ)) + B :=
      fun {k} hk0 hkm {B} hB ↦ by
        have hdiv : (1 / 2 : ℝ) * ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ))) ≤
            (d : ℝ) * τ ^ 2 / ((k + 1) * (n_dom : ℝ)) := by
          rw [show (1 / 2 : ℝ) * ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ))) =
              (d : ℝ) * τ ^ 2 / ((2 * (m : ℝ)) * (n_dom : ℝ)) by
            field_simp [hm_pos.ne', hn_pos.ne']]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        have hM : M₀ ≤ (d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ)) + min (b₁ ^ 2) (b₂ ^ 2) :=
          min_le_right _ _
        have hmin_nn : 0 ≤ min (b₁ ^ 2) (b₂ ^ 2) := le_min (sq_nonneg b₁) (sq_nonneg b₂)
        linarith
    refine le_min ?_ (le_min (hlo_card (Nat.cast_nonneg _) hm1_le (min_le_left _ _))
      (le_min (hlo_card (Nat.cast_nonneg _) hm2_le (min_le_right _ _))
        (hlo_card hm_pos.le le_rfl (min_le_max))))
    have hM : M₀ ≤ (d : ℝ) * τ ^ 2 / (n_dom : ℝ) := min_le_left _ _
    have hnn : 0 ≤ (d : ℝ) * τ ^ 2 / (n_dom : ℝ) := by positivity
    linarith
  · have hup_branch : ∀ {k : ℝ}, c_bal * (m : ℝ) ≤ k → ∀ {B : ℝ}, 0 ≤ B →
        (d : ℝ) * τ ^ 2 / ((k + 1) * (n_dom : ℝ)) + B ≤
          (1 / c_bal) * ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ)) + B) :=
      fun {k} hkc {B} hB ↦ by
        have hcm_pos : 0 < c_bal * (m : ℝ) := by positivity
        have hdiv : (d : ℝ) * τ ^ 2 / ((k + 1) * (n_dom : ℝ)) ≤
            (1 / c_bal) * ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ))) := by
          rw [show (1 / c_bal) * ((d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_dom : ℝ))) =
              (d : ℝ) * τ ^ 2 / ((c_bal * (m : ℝ)) * (n_dom : ℝ)) by
            field_simp [hc_bal.ne', hm_pos.ne', hn_pos.ne']]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        have hB_le : B ≤ (1 / c_bal) * B := by nlinarith
        linarith
    have hleft_le : (d : ℝ) * τ ^ 2 / (n_dom : ℝ) ≤
        (1 / c_bal) * ((d : ℝ) * τ ^ 2 / (n_dom : ℝ)) := by
      have hnn : 0 ≤ (d : ℝ) * τ ^ 2 / (n_dom : ℝ) := by positivity
      nlinarith
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ((min_le_left _ _).trans hleft_le) ?_
    rcases le_total (b₁ ^ 2) (b₂ ^ 2) with hle | hle
    · rw [min_eq_left hle]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (hup_branch hm1_ge (sq_nonneg b₁))
    · rw [min_eq_right hle]
      exact ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))).trans
        (hup_branch hm2_ge (sq_nonneg b₂))

end TwoClusterOracleRate

end Papers.arxiv_2605_09471

end
