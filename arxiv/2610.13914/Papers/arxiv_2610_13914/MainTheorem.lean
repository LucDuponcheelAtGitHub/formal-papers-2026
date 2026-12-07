module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tati V D N Eswar and Jithin Ravi, "Heterogeneous Demand-Private Coded Caching: Exact
Characterization for Two Users and Two Files", arXiv:2610.13914 (v1),
https://arxiv.org/abs/2610.13914. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_13914.Achievability
public import Papers.arxiv_2610_13914.Converse

import Mathlib.Tactic.Linarith

/-!
# Exact Demand-Private Memory–Rate Trade-off for Two Users and Two Files

Combines the convex-hull memory-sharing achievability (`Papers.arxiv_2610_13914.Achievability`)
and the information-theoretic converse (`Papers.arxiv_2610_13914.Converse`) to establish the
exact demand-private memory–rate trade-off for two users and two files ($N = K = 2$) with
heterogeneous file sizes and cache capacities (`results.tex`, Theorem 2
and Corollary 1), together with operational cache-saturation and
zero-privacy-penalty corollaries (`discussion.tex`, Section V).

## Main declarations

- `Papers.arxiv_2610_13914.exact_tradeoff_iff`,
  `Papers.arxiv_2610_13914.exact_tradeoff_iff_nonneg`: Theorem 2,
  proving that for $N = K = 2$ and $0 \le F_1 \le F_0$, a normalized memory–rate tuple
  $(M_0, M_1, R) \ge 0$ is achievable with demand privacy if and only if `(DP1)`–`(DP8)` hold.
- `Papers.arxiv_2610_13914.exact_tradeoff_swap_files_iff`,
  `exact_tradeoff_swap_files_iff_nonneg`: Corollary 1, characterizing the achievable region for
  $0 \le F_0 \le F_1$
  by exchanging $F_0$ and $F_1$ in `(DP1)`–`(DP8)`.
- `Papers.arxiv_2610_13914.exact_tradeoff_general_iff`,
  `Papers.arxiv_2610_13914.exact_tradeoff_general_iff_nonneg`: complete $N = K = 2$
  characterization for arbitrary nonnegative file sizes $F_0, F_1 \ge 0$ via `max F₀ F₁` and
  `min F₀ F₁`.
- `Papers.arxiv_2610_13914.optPrivateRate`,
  `Papers.arxiv_2610_13914.optPrivateRate_eq_dpMinRate`,
  `Papers.arxiv_2610_13914.optPrivateRate_eq_satThreshold_of_ge`,
  `Papers.arxiv_2610_13914.optPrivateRate_eq_nonPrivate_of_mem_upper`: optimal normalized
  demand-private rate $R^{*p}(M_0, M_1; F_0, F_1)$, cache-saturation invariance above
  $M_1^{\mathrm{sat}}(M_0)$, and zero privacy rate penalty in regions $\mathcal{R}_7 \cup
  \mathcal{R}_8$ (`discussion.tex`, Section V).
- `Papers.arxiv_2610_13914.oneShot_drs_overhead_example`: concrete witness showing the $2$-bit
  one-shot broadcast overhead of `RestrictedDemandNonPrivateScheme.toDemandPrivateScheme` on
  `schemeV6 ![1, 1]` versus normalized rate $0$ (`apdx.tex`, line 17).
- `Papers.arxiv_2610_13914.exact_tradeoff_heterogeneous_witness`: unconditional non-degenerate
  strictly heterogeneous witness ($0 < F_1 < F_0$, $0 < M_0 < M_1$, $R > 0$) for Theorem 2.

## Source correspondence

In `results.tex`, `discussion.tex`, and `apdx.tex`:
- Theorem 2 (`results.tex`, Section III-B):
  `exact_tradeoff_iff`, `exact_tradeoff_iff_nonneg`, `exact_tradeoff_heterogeneous_witness`.
- Corollary 1 (`results.tex`, Section III-B):
  `exact_tradeoff_swap_files_iff`, `exact_tradeoff_swap_files_iff_nonneg`,
  `exact_tradeoff_general_iff`, `exact_tradeoff_general_iff_nonneg`.
- Section V (`discussion.tex`): `optPrivateRate`, `optPrivateRate_eq_dpMinRate`,
  `optPrivateRate_eq_satThreshold_of_ge`, `optPrivateRate_eq_nonPrivate_of_mem_upper`.
- Appendix A (`apdx.tex`, line 17): `oneShot_drs_overhead_example`.

## Formalization Notes

Nonnegativity of bit-lengths ($0 \le F_1 \le F_0$ and $0 \le M_0, M_1, R$) is stated explicitly.
Both one-shot vs. blocklength-normalized discrepancies (`model.tex` eqs. (6)–(7) vs.
`converse.tex` eq. (59), witnessed by `exists_oneShot_violating_dp1` in `Model.lean`; and
`apdx.tex` line 17, witnessed by `oneShot_drs_overhead_example` below) are resolved under the
normalized blocklength-$n$ formulation `IsAchievablePrivateTuple`.
-/

public section

noncomputable section

open Filter Set

namespace Papers.arxiv_2610_13914

section ExactTradeoff

/-- Exact demand-private memory–rate trade-off for two users and two files when
$0 \le F_1 \le F_0$ and $M_0, M_1, R \ge 0$: the normalized tuple $(M_0, M_1, R)$ is achievable with
demand privacy if and only if `(DP1)`–`(DP8)` hold (`SatisfiesDPBounds F₀ F₁ M₀ M₁ R`). -/
theorem exact_tradeoff_iff {F₀ F₁ M₀ M₁ R : ℝ}
    (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hR : 0 ≤ R) :
    IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R ↔ SatisfiesDPBounds F₀ F₁ M₀ M₁ R :=
  ⟨isAchievablePrivateTuple_imp_satisfiesDPBounds F₀ F₁ M₀ M₁ R,
   isAchievablePrivateTuple_of_satisfiesDPBounds hF₁ hF hM₀ hM₁ hR⟩

/-- Any achievable normalized tuple $(2, 2, (M_0, M_1), (F_0, F_1), R)$ automatically has
$M_0 \ge 0$, $M_1 \ge 0$, and $R \ge 0$ because physical cache and broadcast bit-lengths are
nonnegative integers. -/
theorem isAchievablePrivateTuple_nonneg {M₀ M₁ F₀ F₁ R : ℝ}
    (h : IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R) :
    0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ R := by
  obtain ⟨n, _, M_seq, sch, hn, _, _, _, hM, hR, _⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm⟩ := (hM 0 ε hε).exists
    have hpos : (0 : ℝ) ≤ (M_seq m 0 : ℝ) / (n m : ℝ) := by positivity
    simp only [Matrix.cons_val_zero] at hm
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm⟩ := (hM 1 ε hε).exists
    have hpos : (0 : ℝ) ≤ (M_seq m 1 : ℝ) / (n m : ℝ) := by positivity
    simp at hm
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm⟩ := (hR ε hε).exists
    have hpos : (0 : ℝ) ≤ ((sch m).maxRate : ℝ) / (n m : ℝ) := by positivity
    linarith

/-- Exact demand-private memory–rate trade-off for $0 \le F_1 \le F_0$ and arbitrary
$M_0, M_1, R \in \mathbb{R}$: $(M_0, M_1, R)$ is achievable with demand privacy for $N = K = 2$ if
and only if $M_0 \ge 0$, $M_1 \ge 0$, $R \ge 0$, and `(DP1)`–`(DP8)` hold. -/
theorem exact_tradeoff_iff_nonneg {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀) (M₀ M₁ R : ℝ) :
    IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R ↔
      0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ R ∧ SatisfiesDPBounds F₀ F₁ M₀ M₁ R := by
  constructor
  · intro h
    obtain ⟨hM₀, hM₁, hR⟩ := isAchievablePrivateTuple_nonneg h
    exact ⟨hM₀, hM₁, hR, isAchievablePrivateTuple_imp_satisfiesDPBounds F₀ F₁ M₀ M₁ R h⟩
  · rintro ⟨hM₀, hM₁, hR, hDP⟩
    exact isAchievablePrivateTuple_of_satisfiesDPBounds hF₁ hF hM₀ hM₁ hR hDP

/-- File-swapped characterization for $0 \le F_0 \le F_1$ and $M_0, M_1, R \ge 0$: the normalized
tuple $(M_0, M_1, R)$ is achievable with demand privacy for $N = K = 2$ if and only if
`(DP1)`–`(DP8)` hold with $F_0$ and $F_1$ exchanged (`SatisfiesDPBounds F₁ F₀ M₀ M₁ R`). -/
theorem exact_tradeoff_swap_files_iff {F₀ F₁ M₀ M₁ R : ℝ}
    (hF₀ : 0 ≤ F₀) (hF : F₀ ≤ F₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hR : 0 ≤ R) :
    IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R ↔ SatisfiesDPBounds F₁ F₀ M₀ M₁ R := by
  rw [← isAchievablePrivateTuple_swap_files M₀ M₁ F₀ F₁ R]
  exact exact_tradeoff_iff hF₀ hF hM₀ hM₁ hR

/-- File-swapped characterization for $0 \le F_0 \le F_1$ and arbitrary
$M_0, M_1, R \in \mathbb{R}$: $(M_0, M_1, R)$ is achievable with demand privacy for $N = K = 2$ if
and only if $M_0 \ge 0$, $M_1 \ge 0$, $R \ge 0$, and `SatisfiesDPBounds F₁ F₀ M₀ M₁ R` holds. -/
theorem exact_tradeoff_swap_files_iff_nonneg {F₀ F₁ : ℝ} (hF₀ : 0 ≤ F₀) (hF : F₀ ≤ F₁)
    (M₀ M₁ R : ℝ) :
    IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R ↔
      0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ R ∧ SatisfiesDPBounds F₁ F₀ M₀ M₁ R := by
  rw [← isAchievablePrivateTuple_swap_files M₀ M₁ F₀ F₁ R]
  exact exact_tradeoff_iff_nonneg hF₀ hF M₀ M₁ R

/-- Complete $N = K = 2$ demand-private trade-off for arbitrary nonnegative file sizes
$F_0, F_1 \ge 0$ and nonnegative $(M_0, M_1, R)$: $(M_0, M_1, R)$ is achievable with demand privacy
if and only if `SatisfiesDPBounds (max F₀ F₁) (min F₀ F₁) M₀ M₁ R`. -/
theorem exact_tradeoff_general_iff {F₀ F₁ M₀ M₁ R : ℝ}
    (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hR : 0 ≤ R) :
    IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R ↔
      SatisfiesDPBounds (max F₀ F₁) (min F₀ F₁) M₀ M₁ R := by
  rcases le_total F₁ F₀ with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact exact_tradeoff_iff hF₁ h hM₀ hM₁ hR
  · rw [max_eq_right h, min_eq_left h]
    exact exact_tradeoff_swap_files_iff hF₀ h hM₀ hM₁ hR

/-- Complete $N = K = 2$ demand-private trade-off for arbitrary nonnegative file sizes
$F_0, F_1 \ge 0$ and arbitrary $(M_0, M_1, R) \in \mathbb{R}^3$. -/
theorem exact_tradeoff_general_iff_nonneg {F₀ F₁ : ℝ} (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁)
    (M₀ M₁ R : ℝ) :
    IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R ↔
      0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ R ∧ SatisfiesDPBounds (max F₀ F₁) (min F₀ F₁) M₀ M₁ R := by
  rcases le_total F₁ F₀ with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact exact_tradeoff_iff_nonneg hF₁ h M₀ M₁ R
  · rw [max_eq_right h, min_eq_left h]
    exact exact_tradeoff_swap_files_iff_nonneg hF₀ h M₀ M₁ R

end ExactTradeoff

section OptimalRateAndDiscussion

/-- Optimal normalized demand-private transmission rate $R^{*p}(M_0, M_1; F_0, F_1) =
\inf \{R \in \mathbb{R} : (2, 2, (M_0, M_1), (F_0, F_1), R) \text{ is achievable}\}$. -/
@[expose] def optPrivateRate (F₀ F₁ M₀ M₁ : ℝ) : ℝ :=
  sInf {R : ℝ | IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R}

/-- Definitional unfolding of `optPrivateRate`. -/
lemma optPrivateRate_def (F₀ F₁ M₀ M₁ : ℝ) :
    optPrivateRate F₀ F₁ M₀ M₁ =
      sInf {R : ℝ | IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R} := rfl

/-- For $0 \le F_1 \le F_0$ and $M_0, M_1 \ge 0$, the optimal normalized demand-private rate
equals $\max(0, \mathrm{dpMinRate}(F_0, F_1, M_0, M_1))$. -/
theorem optPrivateRate_eq_max_zero_dpMinRate {F₀ F₁ M₀ M₁ : ℝ}
    (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) :
    optPrivateRate F₀ F₁ M₀ M₁ = max 0 (dpMinRate F₀ F₁ M₀ M₁) := by
  let S : Set ℝ := {R : ℝ | IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R}
  let R₀ : ℝ := max 0 (dpMinRate F₀ F₁ M₀ M₁)
  have hmem : R₀ ∈ S := by
    change IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R₀
    rw [exact_tradeoff_iff hF₁ hF hM₀ hM₁ (le_max_left 0 _),
      satisfiesDPBounds_iff_dpMinRate_le]
    exact le_max_right 0 _
  have hlb : ∀ R ∈ S, R₀ ≤ R := by
    intro R hR
    obtain ⟨_, _, hR0, hDP⟩ := (exact_tradeoff_iff_nonneg hF₁ hF M₀ M₁ R).1 hR
    rw [satisfiesDPBounds_iff_dpMinRate_le] at hDP
    exact max_le hR0 hDP
  exact le_antisymm (csInf_le ⟨R₀, hlb⟩ hmem) (le_csInf ⟨R₀, hmem⟩ hlb)

/-- On the cache square $(M_0, M_1) \in [0, F_0 + F_1]^2$ with $0 \le F_1 \le F_0$, the optimal
normalized demand-private rate equals `dpMinRate F₀ F₁ M₀ M₁`. -/
theorem optPrivateRate_eq_dpMinRate {F₀ F₁ M₀ M₁ : ℝ}
    (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀)
    (hM₀ : M₀ ∈ Icc 0 (F₀ + F₁)) (hM₁ : M₁ ∈ Icc 0 (F₀ + F₁)) :
    optPrivateRate F₀ F₁ M₀ M₁ = dpMinRate F₀ F₁ M₀ M₁ := by
  rw [optPrivateRate_eq_max_zero_dpMinRate hF₁ hF hM₀.1 hM₁.1]
  have hnonneg : 0 ≤ dpMinRate F₀ F₁ M₀ M₁ := by
    have h6 := dpBound_le_dpMinRate F₀ F₁ M₀ M₁ 6
    simp only [dpBound_six] at h6
    linarith [hM₀.2]
  exact max_eq_right hnonneg

/-- File-swap invariance of the optimal normalized demand-private rate for all
$F_0, F_1, M_0, M_1 \in \mathbb{R}$. -/
theorem optPrivateRate_swap_files (F₀ F₁ M₀ M₁ : ℝ) :
    optPrivateRate F₁ F₀ M₀ M₁ = optPrivateRate F₀ F₁ M₀ M₁ := by
  have hset : {R : ℝ | IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₁, F₀] R} =
      {R : ℝ | IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R} := by
    ext R
    exact isAchievablePrivateTuple_swap_files M₀ M₁ F₀ F₁ R
  simp only [optPrivateRate_def, hset]

/-- User-swap invariance of the optimal normalized demand-private rate for $F_0, F_1 \ge 0$ and
$M_0, M_1 \ge 0$. -/
theorem optPrivateRate_swap_users {F₀ F₁ M₀ M₁ : ℝ}
    (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) :
    optPrivateRate F₀ F₁ M₁ M₀ = optPrivateRate F₀ F₁ M₀ M₁ := by
  have hset : {R : ℝ | IsAchievablePrivateTuple 2 2 ![M₁, M₀] ![F₀, F₁] R} =
      {R : ℝ | IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R} := by
    ext R
    simp only [Set.mem_ofPred_eq]
    by_cases hR : 0 ≤ R
    · rw [exact_tradeoff_general_iff hF₀ hF₁ hM₁ hM₀ hR,
        exact_tradeoff_general_iff hF₀ hF₁ hM₀ hM₁ hR,
        satisfiesDPBounds_iff_dpMinRate_le, satisfiesDPBounds_iff_dpMinRate_le,
        dpMinRate_swap]
    · push Not at hR
      constructor
      · intro h; exact absurd (isAchievablePrivateTuple_nonneg h).2.2 (not_le.mpr hR)
      · intro h; exact absurd (isAchievablePrivateTuple_nonneg h).2.2 (not_le.mpr hR)
  simp only [optPrivateRate_def, hset]

/-- Cache saturation: for $0 \le F_1 \le F_0$ and $M_0 \in [0, F_0 + F_1]$, once User 1's cache
reaches the saturation threshold $M_1^{\mathrm{sat}}(M_0)$, increasing $M_1$ up to $F_0 + F_1$
yields no further reduction in the optimal demand-private transmission rate. -/
theorem optPrivateRate_eq_satThreshold_of_ge {F₀ F₁ M₀ M₁ : ℝ}
    (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀)
    (hM₀ : M₀ ∈ Icc 0 (F₀ + F₁)) (hM₁_le : M₁ ≤ F₀ + F₁)
    (hsat : satThreshold F₀ F₁ M₀ ≤ M₁) :
    optPrivateRate F₀ F₁ M₀ M₁ = optPrivateRate F₀ F₁ M₀ (satThreshold F₀ F₁ M₀) := by
  have hsat_mem := satThreshold_mem_Icc hF₁ hF hM₀
  have hM₁_mem : M₁ ∈ Icc 0 (F₀ + F₁) := ⟨le_trans hM₀.1 (le_trans hsat_mem.1 hsat), hM₁_le⟩
  rw [optPrivateRate_eq_dpMinRate hF₁ hF hM₀ hM₁_mem,
    optPrivateRate_eq_dpMinRate hF₁ hF hM₀ ⟨le_trans hM₀.1 hsat_mem.1, hsat_mem.2⟩]
  exact dpMinRate_eq_satThreshold_of_ge hF₁ hF hM₀ hM₁_le hsat

/-- Zero privacy rate penalty on $\mathcal{R}_7 \cup \mathcal{R}_8$: when $0 \le F_1 \le F_0$ and
$(M_0, M_1) \in \mathcal{R}_7 \cup \mathcal{R}_8$, the optimal demand-private transmission rate
coincides with the non-private lower bound
$\max\bigl(\tfrac{1}{2}(F_0 + F_1 - M_0),\, \tfrac{1}{2}(F_0 + F_1 - M_1)\bigr)$. -/
theorem optPrivateRate_eq_nonPrivate_of_mem_upper {F₀ F₁ M₀ M₁ : ℝ}
    (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀)
    (hp : (M₀, M₁) ∈ dpRegion F₀ F₁ 6 ∪ dpRegion F₀ F₁ 7) :
    optPrivateRate F₀ F₁ M₀ M₁ =
      max (dpBound F₀ F₁ M₀ M₁ 6) (dpBound F₀ F₁ M₀ M₁ 7) := by
  have hsq : M₀ ∈ Icc 0 (F₀ + F₁) ∧ M₁ ∈ Icc 0 (F₀ + F₁) := by
    rcases hp with h6 | h7
    · exact ⟨((mem_dpRegion_iff F₀ F₁ 6 (M₀, M₁)).1 h6).1,
        ((mem_dpRegion_iff F₀ F₁ 6 (M₀, M₁)).1 h6).2.1⟩
    · exact ⟨((mem_dpRegion_iff F₀ F₁ 7 (M₀, M₁)).1 h7).1,
        ((mem_dpRegion_iff F₀ F₁ 7 (M₀, M₁)).1 h7).2.1⟩
  rw [optPrivateRate_eq_dpMinRate hF₁ hF hsq.1 hsq.2]
  exact dpMinRate_eq_nonPrivate_of_mem_upper hp

end OptimalRateAndDiscussion

section OneShotOverheadWitness

/-- One-shot virtual-user broadcast overhead witness: applying the one-shot reduction
`RestrictedDemandNonPrivateScheme.toDemandPrivateScheme` to the zero-rate
$(2, 4, (2, 2, 2, 2), (1, 1), 0)$ $\mathcal{D}_{\mathcal{RS}}$-non-private scheme
`schemeV6 ![1, 1]` yields a demand-private scheme with `maxRate = 2 > 0` bits (because
$\overline{S} \ominus \overline{D} \in \{0, 1\}^2$ is appended to the broadcast), whereas the
normalized blocklength-$n$ reduction `IsAchievablePrivateTuple.of_restrictedDemand_seq` achieves
normalized rate $0$. -/
theorem oneShot_drs_overhead_example :
    ((schemeV6 ![1, 1]).toDemandPrivateScheme (uniformDemandPMF 2 2)).maxRate = 2 ∧
      IsAchievablePrivateTuple 2 2 ![2, 2] ![1, 1] 0 := by
  refine ⟨?_, ?_⟩
  · have hbits : demandBits 2 2 = 2 := by
      rw [demandBits_def, show Nat.clog 2 2 = 1 by decide]
    rw [DemandPrivateScheme.maxRate_def]
    refine le_antisymm (Finset.sup_le fun d _ => ?_) ?_
    · change 0 + demandBits 2 2 ≤ 2
      omega
    · have h0 := Finset.le_sup
        (f := ((schemeV6 ![1, 1]).toDemandPrivateScheme (uniformDemandPMF 2 2)).rate)
        (Finset.mem_univ (fun _ : Fin 2 => (0 : Fin 2)))
      have h0_eq : ((schemeV6 ![1, 1]).toDemandPrivateScheme
          (uniformDemandPMF 2 2)).rate (fun _ : Fin 2 => (0 : Fin 2)) = 2 := by
        change 0 + demandBits 2 2 = 2
        omega
      omega
  · exact (exact_tradeoff_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl).2 (by intro i; fin_cases i <;> simp [dpBound_def] <;> norm_num)

end OneShotOverheadWitness

/-- Unconditional non-degenerate strictly heterogeneous witness ($0 < F_1 < F_0$, $0 < M_0 < M_1$,
$R > 0$) for Theorem 2: $(M_0, M_1, R) = (3, 6, 7)$ is demand-private achievable for
$(F_0, F_1) = (7, 6)$ and satisfies `(DP1)`–`(DP8)`. -/
theorem exact_tradeoff_heterogeneous_witness :
    IsAchievablePrivateTuple 2 2 ![3, 6] ![7, 6] 7 ∧ SatisfiesDPBounds 7 6 3 6 7 := by
  have hdp : SatisfiesDPBounds 7 6 3 6 7 := by
    intro i; fin_cases i <;> simp [dpBound_def] <;> norm_num
  exact ⟨(exact_tradeoff_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 hdp, hdp⟩

end Papers.arxiv_2610_13914
end
