module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentu Song, Kui Cai, Tony Q. S. Quek, "On
   the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel",
   arXiv:2601.07547 (v2), https://arxiv.org/abs/2601.07547. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07547.WordReversal

/-!
# Adjacent-Swap Run Decompositions, Central Run-Excess Parameters, and Subsequence Distances

This module formalizes Section III.A Remark 4 (`\label{rem-form-run}`, Eqs. (8)–(11):
`\label{eq-seqx-form}`),
Example 1, and Remark 5 together with Table 1
and its word-reversal right-side counterpart from Wentu Song, Kui Cai, and Tony Q. S. Quek, *On
the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel*,
`arXiv:2601.07547v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07547.IsAdjacentSwapRuns`,
  `Papers.arxiv_2601_07547.exists_isAdjacentSwapRuns`,
  `Papers.arxiv_2601_07547.IsAdjacentSwapRuns.endpoints_i1_i2`:
  joint run-endpoint decompositions of an adjacent-swap pair $(\bm x, \bm x')$ and exact central
  endpoint identities $j_\tau = i_1 = j'_{\tau'}$ with $i_2$ in run $\tau + 1$ of $\bm x$ and run
  $\tau' + 1$ of $\bm x'$.
* `Papers.arxiv_2601_07547.sigma1`, `Papers.arxiv_2601_07547.sigma2`,
  `Papers.arxiv_2601_07547.eq_seqx_form`, `Papers.arxiv_2601_07547.eq_seqxp_form`,
  `Papers.arxiv_2601_07547.form_x_xp_1`, `Papers.arxiv_2601_07547.form_x_xp_2`:
  central run-excess parameters $\sigma_1, \sigma_2, \sigma'_1, \sigma'_2$ and the four canonical
  run decompositions of Eqs. (8)–(11).
* `Papers.arxiv_2601_07547.IsAdjacentSwapRuns.rev`,
  `Papers.arxiv_2601_07547.IsAdjacentSwapRuns.sigma1_rev_left`,
  `Papers.arxiv_2601_07547.IsAdjacentSwapRuns.sigma2_rev_left`,
  `Papers.arxiv_2601_07547.IsAdjacentSwapRuns.sigma1_rev_right`,
  `Papers.arxiv_2601_07547.IsAdjacentSwapRuns.sigma2_rev_right`,
  `Papers.arxiv_2601_07547.IsAdjacentSwapRuns.sigma1_mul_sigma1'_eq_zero`,
  `Papers.arxiv_2601_07547.IsAdjacentSwapRuns.sigma2_mul_sigma2'_eq_zero`,
  `Papers.arxiv_2601_07547.IsAdjacentSwapRuns.numRuns_le_sub`:
  word-reversal symmetry swapping $(\sigma_1, \sigma_2)$ and $(\sigma'_1, \sigma'_2)$,
  orthogonality $\sigma_1 \sigma'_1 = \sigma_2 \sigma'_2 = 0$, and run-count bound
  $m \le n - \sigma_1 - \sigma_2$.
* `Papers.arxiv_2601_07547.rem_form_run_decomp`,
  `Papers.arxiv_2601_07547.rem_form_run_eSingle_left`,
  `Papers.arxiv_2601_07547.rem_form_run_eSingle_left_of_sigma1_eq_zero`,
  `Papers.arxiv_2601_07547.rem_form_run_eSingle_right`,
  `Papers.arxiv_2601_07547.rem_form_run_eSingle_right_of_sigma2_eq_zero`,
  `Papers.arxiv_2601_07547.IsAdjacentSwapRuns.runIndex_xp_left`:
  run-indexed decompositions of $B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')$ and $E^{j_i}$, plus exact
  run-index alignment between $\bm x$ and $\bm x'$.
* `Papers.arxiv_2601_07547.exmSeqX`, `Papers.arxiv_2601_07547.exmSeqXp`,
  `Papers.arxiv_2601_07547.exm_xxp_form`:
  concrete length-$17$ binary benchmark verifying $(\tau, \tau') = (3, 4)$ ($0$-based) and
  $(\sigma_1, \sigma'_1, \sigma_2, \sigma'_2) = (2, 0, 0, 3)$.
* `Papers.arxiv_2601_07547.rem_dst_subseq_left`,
  `Papers.arxiv_2601_07547.rem_dst_subseq_step`,
  `Papers.arxiv_2601_07547.rem_dst_subseq_i1`,
  `Papers.arxiv_2601_07547.rem_dst_subseq_i2`,
  `Papers.arxiv_2601_07547.rem_dst_subseq_right`,
  `Papers.arxiv_2601_07547.rem_dst_subseq_right_same`,
  `Papers.arxiv_2601_07547.rem_dst_subseq_right_step`,
  `Papers.arxiv_2601_07547.rem_dst_subseq_right_i1`,
  `Papers.arxiv_2601_07547.rem_dst_subseq_right_i2`,
  `Papers.arxiv_2601_07547.rem_dst_subseq_right_cross`:
  exact Hamming distances between single-deletion subsequences for all left-run entries of Table 1
  and their symmetric right-run counterparts.

## Source correspondence

* Section III.A, Remark 4 (`\label{rem-form-run}`, Eqs. (8)–(11), lines 1006–1090):
  `IsAdjacentSwapRuns`, `exists_isAdjacentSwapRuns`, `IsAdjacentSwapRuns.endpoints_i1_i2`,
  `sigma1`, `sigma2`, `eq_seqx_form`, `eq_seqxp_form`, `form_x_xp_1`, `form_x_xp_2`,
  `rem_form_run_decomp`, `rem_form_run_eSingle_left`, `rem_form_run_eSingle_right`,
  `IsAdjacentSwapRuns.numRuns_le_sub`.
* Section III.A, Example 1 (`\label{exm-xxp-form}`, lines 1092–1109): `exmSeqX`, `exmSeqXp`,
  `exm_xxp_form`, `IsAdjacentSwapRuns.sigma1_mul_sigma1'_eq_zero`,
  `IsAdjacentSwapRuns.sigma2_mul_sigma2'_eq_zero`.
* Section III.A, Remark 5, lines 1111–1171, and Table 1 (lines
  1173–1202): `rem_dst_subseq_left`, `rem_dst_subseq_step`, `rem_dst_subseq_i1`,
  `rem_dst_subseq_i2`, `rem_dst_subseq_right`, `rem_form_run_eSingle_left_of_sigma1_eq_zero`,
  `rem_dst_subseq_right_same`, `rem_dst_subseq_right_step`, `rem_dst_subseq_right_i1`,
  `rem_dst_subseq_right_i2`, `rem_dst_subseq_right_cross`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Run Decompositions and Central Run-Excess Parameters -/

/-- Canonical run membership for `hj : IsRunEndpoints x j`: every coordinate $p$ belongs to run
$r = \mathrm{runIndex}(\bm x, p)$ of $j$. -/
theorem IsRunEndpoints.mem_run_of_runIndex {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) (p : Fin n) :
    ∃ r : Fin m, r.val = runIndex x p ∧
      (∀ hr : 0 < r.val, j ⟨r.val - 1, by omega⟩ < p) ∧ p ≤ j r := by
  have hm := hj.card_eq_numRuns
  have hlt_idx := runIndex_lt_numRuns x p
  let r : Fin m := ⟨runIndex x p, hlt_idx.trans_eq hm.symm⟩
  refine ⟨r, rfl, ?_, ?_⟩
  · intro hr
    by_contra hge; push Not at hge
    have hsub : (runEndpoints x).filter (fun e ↦ e < p) ⊆
        (Finset.Iio (⟨runIndex x p - 1, by omega⟩ : Fin (numRuns x))).map
          (runEnd x).toEmbedding := fun e he ↦ by
      rw [Finset.mem_filter] at he
      obtain ⟨s_m, hs_m⟩ := (isRunEndpoints_iff_range.mp hj).2 e |>.mpr he.1
      let s : Fin (numRuns x) := ⟨s_m.val, s_m.isLt.trans_eq hm⟩
      have hs_eq : runEnd x s = e := by rw [← hj.eq_runEnd s_m, hs_m]
      have hj_prev : j ⟨r.val - 1, by omega⟩ = runEnd x ⟨runIndex x p - 1, by omega⟩ :=
        hj.eq_runEnd ⟨r.val - 1, by omega⟩
      exact Finset.mem_map.mpr ⟨s, Finset.mem_Iio.mpr ((runEnd x).strictMono.lt_iff_lt.mp
        (by rw [hs_eq, ← hj_prev]; exact lt_of_lt_of_le he.2 hge)), hs_eq⟩
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Fin.card_Iio, ← runIndex_def] at hcard
    have : r.val = runIndex x p := rfl; omega
  · by_contra hlt; push Not at hlt
    have hjr : j r = runEnd x ⟨runIndex x p, hlt_idx⟩ := hj.eq_runEnd r
    have hsub : (Finset.Iic ⟨runIndex x p, hlt_idx⟩).map (runEnd x).toEmbedding ⊆
        (runEndpoints x).filter (fun e ↦ e < p) := fun e he ↦ by
      rcases Finset.mem_map.mp he with ⟨s, hs, rfl⟩
      exact Finset.mem_filter.mpr ⟨runEnd_mem_runEndpoints x s,
        lt_of_le_of_lt (hjr ▸ (runEnd x).monotone (Finset.mem_Iic.mp hs)) hlt⟩
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Fin.card_Iic, ← runIndex_def] at hcard; omega

/-- The run index of the $r$-th run right-endpoint $j_r$ equals $r$. -/
@[simp]
theorem IsRunEndpoints.runIndex_eq {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) (r : Fin m) :
    runIndex x (j r) = r.val := by
  obtain ⟨hmono, hrange⟩ := isRunEndpoints_iff_range.mp hj
  have hf : (runEndpoints x).filter (fun e ↦ e < j r) =
      (Finset.Iio r).map ⟨j, hmono.injective⟩ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨he, hlt⟩ ↦ let ⟨s, hs_e⟩ := (hrange e).mpr he
        ⟨s, hmono.lt_iff_lt.mp (by rwa [hs_e]), hs_e⟩,
      fun ⟨s, hs_lt, hs_e⟩ ↦ ⟨(hrange e).mp ⟨s, hs_e⟩, hs_e ▸ hmono hs_lt⟩⟩
  rw [runIndex_def, hf, Finset.card_map, Fin.card_Iio]

/-- Run-endpoint configuration of two words $\bm x, \bm x' \in \Sigma_q^n$ satisfying
`IsAdjacentSwap x x' i₁ i₂`, where $j$ enumerates all run right-endpoints of $\bm x$, $j'$
enumerates all run right-endpoints of $\bm x'$, and $i_1$ belongs to the $\tau$-th run of $\bm x$
and the $\tau'$-th run of $\bm x'$. -/
def IsAdjacentSwapRuns {n q m m' : ℕ} (x x' : Fin n → Fin q) (i₁ i₂ : Fin n)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (τ : Fin m) (τ' : Fin m') : Prop :=
  IsAdjacentSwap x x' i₁ i₂ ∧ IsRunEndpoints x j ∧ IsRunEndpoints x' j' ∧
    (∀ h : 0 < τ.val, j ⟨τ.val - 1, by omega⟩ < i₁) ∧ i₁ ≤ j τ ∧
    (∀ h : 0 < τ'.val, j' ⟨τ'.val - 1, by omega⟩ < i₁) ∧ i₁ ≤ j' τ'

theorem isAdjacentSwapRuns_def {n q m m' : ℕ} (x x' : Fin n → Fin q) (i₁ i₂ : Fin n)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (τ : Fin m) (τ' : Fin m') :
    IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ' =
      (IsAdjacentSwap x x' i₁ i₂ ∧ IsRunEndpoints x j ∧ IsRunEndpoints x' j' ∧
        (∀ h : 0 < τ.val, j ⟨τ.val - 1, by omega⟩ < i₁) ∧ i₁ ≤ j τ ∧
        (∀ h : 0 < τ'.val, j' ⟨τ'.val - 1, by omega⟩ < i₁) ∧ i₁ ≤ j' τ') := by rfl

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

@[simp, grind =]
theorem isAdjacentSwapRuns_iff :
    IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ' ↔
      IsAdjacentSwap x x' i₁ i₂ ∧ IsRunEndpoints x j ∧ IsRunEndpoints x' j' ∧
        (∀ h : 0 < τ.val, j ⟨τ.val - 1, by omega⟩ < i₁) ∧ i₁ ≤ j τ ∧
        (∀ h : 0 < τ'.val, j' ⟨τ'.val - 1, by omega⟩ < i₁) ∧ i₁ ≤ j' τ' := Iff.rfl

theorem IsAdjacentSwapRuns.swap (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    IsAdjacentSwap x x' i₁ i₂ := hs.1

theorem IsAdjacentSwapRuns.isRunEndpoints_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    IsRunEndpoints x j := hs.2.1

theorem IsAdjacentSwapRuns.isRunEndpoints_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    IsRunEndpoints x' j' := hs.2.2.1

theorem IsAdjacentSwapRuns.prev_lt_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h : 0 < τ.val) : j ⟨τ.val - 1, by omega⟩ < i₁ := hs.2.2.2.1 h

theorem IsAdjacentSwapRuns.le_end_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    i₁ ≤ j τ := hs.2.2.2.2.1

theorem IsAdjacentSwapRuns.prev_lt_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h : 0 < τ'.val) : j' ⟨τ'.val - 1, by omega⟩ < i₁ := hs.2.2.2.2.2.1 h

theorem IsAdjacentSwapRuns.le_end_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    i₁ ≤ j' τ' := hs.2.2.2.2.2.2

/-- Swapping the roles of $\bm x$ and $\bm x'$ preserves `IsAdjacentSwapRuns`. -/
theorem IsAdjacentSwapRuns.symm (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    IsAdjacentSwapRuns x' x i₁ i₂ j' j τ' τ :=
  ⟨hs.swap.symm, hs.isRunEndpoints_right, hs.isRunEndpoints_left,
    hs.prev_lt_right, hs.le_end_right, hs.prev_lt_left, hs.le_end_left⟩

/-- Canonical existence of `IsAdjacentSwapRuns` for any adjacent-swap pair. -/
theorem exists_isAdjacentSwapRuns (hswap : IsAdjacentSwap x x' i₁ i₂) :
    IsAdjacentSwapRuns x x' i₁ i₂ (runEnd x) (runEnd x')
      ⟨runIndex x i₁, runIndex_lt_numRuns x i₁⟩
      ⟨runIndex x' i₁, runIndex_lt_numRuns x' i₁⟩ := by
  obtain ⟨hconsec, ha, hb, hne_ab, _⟩ := rem_both_i1_i2 hswap
  have hi₁_end_x : i₁ ∈ runEndpoints x := mem_runEndpoints.mpr fun h ↦ by
    have heq : (⟨i₁.val + 1, h⟩ : Fin n) = i₂ := Fin.ext hconsec.symm
    rwa [heq]
  have hi₁_end_xp : i₁ ∈ runEndpoints x' := mem_runEndpoints.mpr fun h ↦ by
    have heq : (⟨i₁.val + 1, h⟩ : Fin n) = i₂ := Fin.ext hconsec.symm
    rw [heq, ← hb, ← ha]; exact hne_ab.symm
  have htau_eq : ∀ {w : Fin n → Fin q} (hw : i₁ ∈ runEndpoints w),
      runEnd w ⟨runIndex w i₁, runIndex_lt_numRuns w i₁⟩ = i₁ := fun {w} hw ↦ by
    obtain ⟨r, hr⟩ := (isRunEndpoints_iff_range.mp (isRunEndpoints_runEnd w)).2 i₁ |>.mpr hw
    have hidx : runIndex w i₁ = r.val := by
      rw [← hr]; exact (isRunEndpoints_runEnd w).runIndex_eq r
    exact (congrArg (runEnd w) (Fin.ext hidx)).trans hr
  refine ⟨hswap, isRunEndpoints_runEnd x, isRunEndpoints_runEnd x',
    fun h ↦ lt_of_lt_of_eq ((runEnd x).strictMono (Fin.mk_lt_mk.mpr (by dsimp at h ⊢; omega)))
      (htau_eq hi₁_end_x),
    (htau_eq hi₁_end_x).ge,
    fun h ↦ lt_of_lt_of_eq ((runEnd x').strictMono (Fin.mk_lt_mk.mpr (by dsimp at h ⊢; omega)))
      (htau_eq hi₁_end_xp),
    (htau_eq hi₁_end_xp).ge⟩

/-- In `IsAdjacentSwapRuns`, $i_1$ is the exact right endpoint $j_\tau = i_1 = j'_{\tau'}$, and
both $\tau + 1 < m$ and $\tau' + 1 < m'$ hold with $i_2$ in run $\tau + 1$ of $\bm x$ and run
$\tau' + 1$ of $\bm x'$. -/
theorem IsAdjacentSwapRuns.endpoints_i1_i2 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    j τ = i₁ ∧ j' τ' = i₁ ∧ τ.val + 1 < m ∧ τ'.val + 1 < m' ∧
      (∀ h : τ.val + 1 < m, i₂ ≤ j ⟨τ.val + 1, h⟩) ∧
      (∀ h : τ'.val + 1 < m', i₂ ≤ j' ⟨τ'.val + 1, h⟩) := by
  obtain ⟨hswap, hj, hj', hlo, hhi, hlo', hhi'⟩ := hs
  obtain ⟨hconsec, ha, hb, hne_ab, _⟩ := rem_both_i1_i2 hswap
  obtain ⟨hmono, hend, hconst, _⟩ := isRunEndpoints_def x j ▸ hj
  obtain ⟨hmono', hend', hconst', _⟩ := isRunEndpoints_def x' j' ▸ hj'
  have hjτ : j τ = i₁ := by
    by_contra hne
    have hlt : i₁ < j τ := lt_of_le_of_ne hhi (Ne.symm hne)
    have hi₂_le : i₂ ≤ j τ := Fin.le_iff_val_le_val.mpr
      (by have : i₁.val < (j τ).val := hlt; omega)
    exact hne_ab (hconst τ i₁ i₂ hlo hhi (fun h ↦ lt_trans (hlo h) hswap.lt) hi₂_le)
  have hj'τ' : j' τ' = i₁ := by
    by_contra hne
    have hlt : i₁ < j' τ' := lt_of_le_of_ne hhi' (Ne.symm hne)
    have hi₂_le : i₂ ≤ j' τ' := Fin.le_iff_val_le_val.mpr
      (by have : i₁.val < (j' τ').val := hlt; omega)
    exact hne_ab.symm (hb.trans
      ((hconst' τ' i₁ i₂ hlo' hhi' (fun h ↦ lt_trans (hlo' h) hswap.lt) hi₂_le).trans ha.symm))
  have hτ_lt : τ.val + 1 < m := by
    rcases hend with ⟨rfl, _⟩ | ⟨_, hlast⟩
    · exact Fin.elim0 i₁
    · by_contra hge
      have heq : τ = ⟨m - 1, by omega⟩ := Fin.ext (show τ.val = m - 1 by omega)
      rw [heq] at hjτ
      have := congrArg Fin.val hjτ; have := i₂.isLt; omega
  have hτ'_lt : τ'.val + 1 < m' := by
    rcases hend' with ⟨rfl, _⟩ | ⟨_, hlast'⟩
    · exact Fin.elim0 i₁
    · by_contra hge
      have heq : τ' = ⟨m' - 1, by omega⟩ := Fin.ext (show τ'.val = m' - 1 by omega)
      rw [heq] at hj'τ'
      have := congrArg Fin.val hj'τ'; have := i₂.isLt; omega
  refine ⟨hjτ, hj'τ', hτ_lt, hτ'_lt, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : (j τ).val < (j ⟨τ.val + 1, h⟩).val := hmono (Fin.mk_lt_mk.mpr (by omega))
    rw [hjτ] at hlt; exact Fin.le_iff_val_le_val.mpr (by omega)
  · have hlt : (j' τ').val < (j' ⟨τ'.val + 1, h⟩).val := hmono' (Fin.mk_lt_mk.mpr (by omega))
    rw [hj'τ'] at hlt; exact Fin.le_iff_val_le_val.mpr (by omega)

theorem IsAdjacentSwapRuns.end_eq_i1_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    j τ = i₁ := hs.endpoints_i1_i2.1

theorem IsAdjacentSwapRuns.end_eq_i1_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    j' τ' = i₁ := hs.endpoints_i1_i2.2.1

theorem IsAdjacentSwapRuns.tau_succ_lt_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    τ.val + 1 < m := hs.endpoints_i1_i2.2.2.1

theorem IsAdjacentSwapRuns.tau_succ_lt_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    τ'.val + 1 < m' := hs.endpoints_i1_i2.2.2.2.1

theorem IsAdjacentSwapRuns.i2_le_succ_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h : τ.val + 1 < m) : i₂ ≤ j ⟨τ.val + 1, h⟩ := hs.endpoints_i1_i2.2.2.2.2.1 h

theorem IsAdjacentSwapRuns.i2_le_succ_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h : τ'.val + 1 < m') : i₂ ≤ j' ⟨τ'.val + 1, h⟩ := hs.endpoints_i1_i2.2.2.2.2.2 h

theorem IsAdjacentSwapRuns.prev_succ_lt (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτ : 0 < τ.val) : (j ⟨τ.val - 1, by omega⟩).val + 1 < n := by
  have : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hs.prev_lt_left hτ
  have := i₁.isLt; omega

theorem IsAdjacentSwapRuns.i2_succ_lt (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτ : τ.val + 2 < m) : i₂.val + 1 < n := by
  have hτ1 : τ.val + 1 < m := by omega
  have hlt : (j ⟨τ.val + 1, hτ1⟩).val < (j ⟨τ.val + 2, hτ⟩).val :=
    (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1 (Fin.mk_lt_mk.mpr (by omega))
  have hle : i₂.val ≤ (j ⟨τ.val + 1, hτ1⟩).val := hs.i2_le_succ_left hτ1
  have := (j ⟨τ.val + 2, hτ⟩).isLt; omega

/-- Excess length $\sigma_1 = k_\tau - 1 \ge 0$ of the $\tau$-th run before $j_\tau$. -/
def sigma1 (j : Fin m → Fin n) (τ : Fin m) : ℕ :=
  (j τ).val - if h : 0 < τ.val then (j ⟨τ.val - 1, by omega⟩).val + 1 else 0

/-- Excess length $\sigma_2 = k_{\tau+1} - 1 \ge 0$ of the $(\tau + 1)$-th run after
$j_\tau + 1$. -/
def sigma2 (j : Fin m → Fin n) (τ : Fin m) : ℕ :=
  if h : τ.val + 1 < m then (j ⟨τ.val + 1, h⟩).val - (j τ).val - 1 else 0

theorem sigma1_def (j : Fin m → Fin n) (τ : Fin m) :
    sigma1 j τ =
      (j τ).val - if h : 0 < τ.val then (j ⟨τ.val - 1, by omega⟩).val + 1 else 0 := by rfl

theorem sigma1_of_pos (j : Fin m → Fin n) {τ : Fin m} (h : 0 < τ.val) :
    sigma1 j τ = (j τ).val - ((j ⟨τ.val - 1, by omega⟩).val + 1) := by
  rw [sigma1_def]; split_ifs; rfl

theorem sigma1_of_eq_zero (j : Fin m → Fin n) {τ : Fin m} (h : τ.val = 0) :
    sigma1 j τ = (j τ).val := by
  rw [sigma1_def, dite_eq_right_iff.mpr (by omega), Nat.sub_zero]

theorem sigma2_def (j : Fin m → Fin n) (τ : Fin m) :
    sigma2 j τ = if h : τ.val + 1 < m then (j ⟨τ.val + 1, h⟩).val - (j τ).val - 1 else 0 := by rfl

theorem sigma2_of_lt (j : Fin m → Fin n) {τ : Fin m} (h : τ.val + 1 < m) :
    sigma2 j τ = (j ⟨τ.val + 1, h⟩).val - (j τ).val - 1 := by
  rw [sigma2_def]; split_ifs; rfl

theorem sigma2_of_not_lt (j : Fin m → Fin n) {τ : Fin m} (h : ¬ (τ.val + 1 < m)) :
    sigma2 j τ = 0 := by
  rw [sigma2_def, dite_eq_right_iff.mpr fun hlt ↦ absurd hlt h]

/-- Pointwise run decomposition of $\bm x$ around $(i_1, i_2)$: the $\tau$-th run of $\bm x$ is
$[i_1 - \sigma_1, i_1]$ with constant symbol $x_{i_1}$, and the $(\tau + 1)$-th run of $\bm x$ is
$[i_2, i_2 + \sigma_2]$ with constant symbol $x_{i_2}$. -/
theorem eq_seqx_form (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    sigma1 j τ ≤ i₁.val ∧
      (j ⟨τ.val + 1, hs.tau_succ_lt_left⟩).val = i₂.val + sigma2 j τ ∧
      (∀ k : Fin n, i₁.val - sigma1 j τ ≤ k.val → k.val ≤ i₁.val → x k = x i₁) ∧
      (∀ k : Fin n, i₂.val ≤ k.val → k.val ≤ i₂.val + sigma2 j τ → x k = x i₂) := by
  have hjτ := hs.end_eq_i1_left
  have hτ1 := hs.tau_succ_lt_left
  have hi₂_le : i₂.val ≤ (j ⟨τ.val + 1, hτ1⟩).val := hs.i2_le_succ_left hτ1
  have hconsec := hs.swap.consec
  obtain ⟨_, _, hconst, _⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  have hs1_le : sigma1 j τ ≤ i₁.val := by rw [sigma1_def, hjτ]; exact Nat.sub_le _ _
  have hs2_eq : (j ⟨τ.val + 1, hτ1⟩).val = i₂.val + sigma2 j τ := by
    rw [sigma2_of_lt j hτ1, hjτ]; omega
  refine ⟨hs1_le, hs2_eq, fun k hk1 hk2 ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
  · refine hconst τ k i₁ (fun hpos ↦ ?_) (Fin.le_iff_val_le_val.mpr (by rw [hjτ]; exact hk2))
      hs.prev_lt_left (by rw [hjτ])
    have hprev : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hs.prev_lt_left hpos
    rw [sigma1_of_pos j hpos, hjτ] at hk1
    exact Fin.lt_def.mpr (by omega)
  · exact hconst ⟨τ.val + 1, hτ1⟩ k i₂
      (fun _ ↦ Fin.lt_def.mpr (by change (j τ).val < k.val; rw [hjτ]; omega))
      (Fin.le_iff_val_le_val.mpr (by omega))
      (fun _ ↦ Fin.lt_def.mpr (by change (j τ).val < i₂.val; rw [hjτ]; omega))
      (hs.i2_le_succ_left hτ1)

/-- Pointwise run decomposition of $\bm x'$ around $(i_1, i_2)$: the $\tau'$-th run of $\bm x'$ is
$[i_1 - \sigma'_1, i_1]$ with constant symbol $x_{i_2}$, and the $(\tau' + 1)$-th run of $\bm x'$
is $[i_2, i_2 + \sigma'_2]$ with constant symbol $x_{i_1}$. -/
theorem eq_seqxp_form (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    sigma1 j' τ' ≤ i₁.val ∧
      (j' ⟨τ'.val + 1, hs.tau_succ_lt_right⟩).val = i₂.val + sigma2 j' τ' ∧
      (∀ k : Fin n, i₁.val - sigma1 j' τ' ≤ k.val → k.val ≤ i₁.val → x' k = x i₂) ∧
      (∀ k : Fin n, i₂.val ≤ k.val → k.val ≤ i₂.val + sigma2 j' τ' → x' k = x i₁) := by
  obtain ⟨hs1, hs2, hc1, hc2⟩ := eq_seqx_form hs.symm
  obtain ⟨_, ha, hb, _, _⟩ := rem_both_i1_i2 hs.swap
  exact ⟨hs1, hs2, fun k hk1 hk2 ↦ (hc1 k hk1 hk2).trans hb.symm,
    fun k hk1 hk2 ↦ (hc2 k hk1 hk2).trans ha.symm⟩

/-- First joint run form of $(\bm x, \bm x')$, expressing the shared prefix ending in $a^{\sigma_1}$
and shared suffix starting with $a^{\sigma'_2}$, along with the adjacent-run separations
$a \neq \bar{x}_{\tau-1}$ and $a \neq \tilde{x}_{\tau'+2}$. -/
theorem form_x_xp_1 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    (∀ k : Fin n, k.val < i₁.val → x' k = x k) ∧
      (∀ k : Fin n, i₁.val - sigma1 j τ ≤ k.val → k.val < i₁.val →
        x k = x i₁ ∧ x' k = x i₁) ∧
      (x' i₁ = x i₂ ∧ x' i₂ = x i₁ ∧ x i₁ ≠ x i₂) ∧
      (∀ k : Fin n, i₂.val < k.val → x k = x' k) ∧
      (∀ k : Fin n, i₂.val < k.val → k.val ≤ i₂.val + sigma2 j' τ' →
        x k = x i₁ ∧ x' k = x i₁) ∧
      (∀ h : 0 < τ.val, x (j ⟨τ.val - 1, by omega⟩) ≠ x i₁) ∧
      (∀ h : τ'.val + 2 < m', x' (j' ⟨τ'.val + 2, h⟩) ≠ x i₁) := by
  obtain ⟨hconsec, ha, hb, hne_ab, heq_out⟩ := rem_both_i1_i2 hs.swap
  obtain ⟨_, _, hcx1, _⟩ := eq_seqx_form hs
  obtain ⟨_, hs2', _, hcxp2⟩ := eq_seqxp_form hs
  obtain ⟨_, _, hconst, hsep⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  obtain ⟨hmono', _, hconst', hsep'⟩ := isRunEndpoints_def x' j' ▸ hs.isRunEndpoints_right
  refine ⟨fun k hk ↦ (heq_out k (Fin.ne_of_lt (Fin.lt_def.mpr hk))
      (Fin.ne_of_lt (Fin.lt_def.mpr (by omega)))).symm,
    fun k hk1 hk2 ↦ ?_, ⟨hb.symm, ha.symm, hne_ab⟩,
    fun k hk ↦ heq_out k (Fin.ne_of_gt (Fin.lt_def.mpr (by omega))) (Fin.ne_of_gt hk),
    fun k hk1 hk2 ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx := hcx1 k hk1 (le_of_lt hk2)
    have hxp := heq_out k (Fin.ne_of_lt (Fin.lt_def.mpr hk2))
      (Fin.ne_of_lt (Fin.lt_def.mpr (by omega)))
    exact ⟨hx, hxp.symm.trans hx⟩
  · have hxp := hcxp2 k (le_of_lt hk1) hk2
    have hx := heq_out k (Fin.ne_of_gt (Fin.lt_def.mpr (by omega))) (Fin.ne_of_gt hk1)
    exact ⟨hx.trans hxp, hxp⟩
  · have hsucc_lt := hs.prev_succ_lt h
    have hne := hsep ⟨τ.val - 1, by omega⟩ hsucc_lt
    have heq : x ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hsucc_lt⟩ = x i₁ :=
      hconst τ ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hsucc_lt⟩ i₁
        (fun _ ↦ Fin.lt_def.mpr (Nat.lt_succ_self _))
        (Fin.le_iff_val_le_val.mpr (by
          dsimp; rw [hs.end_eq_i1_left]
          have : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hs.prev_lt_left h; omega))
        hs.prev_lt_left (by rw [hs.end_eq_i1_left])
    rwa [heq] at hne
  · have hτ'1 := hs.tau_succ_lt_right
    have hlt_end : (j' ⟨τ'.val + 1, hτ'1⟩).val < (j' ⟨τ'.val + 2, h⟩).val :=
      hmono' (Fin.mk_lt_mk.mpr (by omega))
    have hsucc_lt : (j' ⟨τ'.val + 1, hτ'1⟩).val + 1 < n := by
      have := (j' ⟨τ'.val + 2, h⟩).isLt; omega
    have hne := hsep' ⟨τ'.val + 1, hτ'1⟩ hsucc_lt
    have heq_left : x' (j' ⟨τ'.val + 1, hτ'1⟩) = x i₁ :=
      hcxp2 (j' ⟨τ'.val + 1, hτ'1⟩) (hs.i2_le_succ_right hτ'1) (by omega)
    have heq_right : x' ⟨(j' ⟨τ'.val + 1, hτ'1⟩).val + 1, hsucc_lt⟩ = x' (j' ⟨τ'.val + 2, h⟩) :=
      hconst' ⟨τ'.val + 2, h⟩ ⟨(j' ⟨τ'.val + 1, hτ'1⟩).val + 1, hsucc_lt⟩ (j' ⟨τ'.val + 2, h⟩)
        (fun _ ↦ Fin.lt_def.mpr (Nat.lt_succ_self _))
        (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        (fun _ ↦ hmono' (Fin.mk_lt_mk.mpr (by dsimp; omega))) le_rfl
    exact fun habs ↦ hne (heq_left.trans (habs.symm.trans heq_right.symm))

/-- Second joint run form of $(\bm x, \bm x')$, expressing the shared prefix ending in
$b^{\sigma'_1}$ and shared suffix starting with $b^{\sigma_2}$, along with the adjacent-run
separations $b \neq \tilde{x}_{\tau'-1}$ and $b \neq \bar{x}_{\tau+2}$. -/
theorem form_x_xp_2 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    (∀ k : Fin n, i₁.val - sigma1 j' τ' ≤ k.val → k.val < i₁.val →
        x k = x i₂ ∧ x' k = x i₂) ∧
      (∀ k : Fin n, i₂.val < k.val → k.val ≤ i₂.val + sigma2 j τ →
        x k = x i₂ ∧ x' k = x i₂) ∧
      (∀ h : 0 < τ'.val, x' (j' ⟨τ'.val - 1, by omega⟩) ≠ x i₂) ∧
      (∀ h : τ.val + 2 < m, x (j ⟨τ.val + 2, h⟩) ≠ x i₂) := by
  obtain ⟨_, hc1, _, _, hc2, hsep1, hsep2⟩ := form_x_xp_1 hs.symm
  obtain ⟨_, _, hb, _, _⟩ := rem_both_i1_i2 hs.swap
  exact ⟨fun k hk1 hk2 ↦ ⟨(hc1 k hk1 hk2).2.trans hb.symm, (hc1 k hk1 hk2).1.trans hb.symm⟩,
    fun k hk1 hk2 ↦ ⟨(hc2 k hk1 hk2).2.trans hb.symm, (hc2 k hk1 hk2).1.trans hb.symm⟩,
    fun h ↦ hb ▸ hsep1 h, fun h ↦ hb ▸ hsep2 h⟩

/-- Reversal symmetry of `IsAdjacentSwapRuns`, mapping $\tau$ to $\langle m - 2 - \tau, \_\rangle$
and $\tau'$ to $\langle m' - 2 - \tau', \_\rangle$. -/
theorem IsAdjacentSwapRuns.rev (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    IsAdjacentSwapRuns (revWord x) (revWord x') i₂.rev i₁.rev
      (revRunEnd hs.isRunEndpoints_left) (revRunEnd hs.isRunEndpoints_right)
      ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩
      ⟨m' - 2 - τ'.val, by have := hs.tau_succ_lt_right; omega⟩ := by
  have hjτ := hs.end_eq_i1_left
  have hj'τ' := hs.end_eq_i1_right
  have hτ1 := hs.tau_succ_lt_left
  have hτ'1 := hs.tau_succ_lt_right
  have hconsec := hs.swap.consec
  let τ_r : Fin m := ⟨m - 2 - τ.val, by omega⟩
  let τ'_r : Fin m' := ⟨m' - 2 - τ'.val, by omega⟩
  have hj_rev_τ : revRunEnd hs.isRunEndpoints_left τ_r = i₂.rev := by
    have hlt : τ_r.val + 1 < m := by dsimp [τ_r]; omega
    ext
    rw [val_revRunEnd_of_lt hs.isRunEndpoints_left hlt, Fin.val_rev]
    have hidx : (⟨m - 2 - τ_r.val, by omega⟩ : Fin m) = τ := Fin.ext (by dsimp [τ_r]; omega)
    rw [hidx, hjτ]; omega
  have hj'_rev_τ' : revRunEnd hs.isRunEndpoints_right τ'_r = i₂.rev := by
    have hlt : τ'_r.val + 1 < m' := by dsimp [τ'_r]; omega
    ext
    rw [val_revRunEnd_of_lt hs.isRunEndpoints_right hlt, Fin.val_rev]
    have hidx : (⟨m' - 2 - τ'_r.val, by omega⟩ : Fin m') = τ' := Fin.ext (by dsimp [τ'_r]; omega)
    rw [hidx, hj'τ']; omega
  have hmono_r := (isRunEndpoints_def _ _ ▸ hs.isRunEndpoints_left.rev).1
  have hmono_r' := (isRunEndpoints_def _ _ ▸ hs.isRunEndpoints_right.rev).1
  refine ⟨hs.swap.rev, hs.isRunEndpoints_left.rev, hs.isRunEndpoints_right.rev,
    fun h ↦ hj_rev_τ ▸ hmono_r (Fin.mk_lt_mk.mpr (by dsimp [τ_r] at h ⊢; omega)), hj_rev_τ.ge,
    fun h ↦ hj'_rev_τ' ▸ hmono_r' (Fin.mk_lt_mk.mpr (by dsimp [τ'_r] at h ⊢; omega)),
    hj'_rev_τ'.ge⟩

/-- Word reversal maps $\sigma_1$ of $\mathrm{rev}(\bm x)$ at $m - 2 - \tau$ to $\sigma_2$ of
$\bm x$ at $\tau$. -/
theorem IsAdjacentSwapRuns.sigma1_rev_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    sigma1 (revRunEnd hs.isRunEndpoints_left)
      ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ = sigma2 j τ := by
  have hjτ := hs.end_eq_i1_left
  have hτ1 := hs.tau_succ_lt_left
  have hconsec := hs.swap.consec
  let τ_r : Fin m := ⟨m - 2 - τ.val, by omega⟩
  have hj_rev_τ : revRunEnd hs.isRunEndpoints_left τ_r = i₂.rev := hs.rev.end_eq_i1_left
  obtain ⟨hmono, hend, _, _⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  rcases hend with ⟨rfl, _⟩ | ⟨_, hlast⟩
  · exact Fin.elim0 i₁
  · by_cases hpos : 0 < τ_r.val
    · rw [sigma1_of_pos _ hpos, hj_rev_τ, sigma2_of_lt j hτ1, Fin.val_rev]
      have hlt : (⟨τ_r.val - 1, by omega⟩ : Fin m).val + 1 < m := by dsimp [τ_r]; omega
      rw [val_revRunEnd_of_lt hs.isRunEndpoints_left hlt]
      have hidx : (⟨m - 2 - (⟨τ_r.val - 1, by omega⟩ : Fin m).val, by omega⟩ : Fin m) =
          ⟨τ.val + 1, hτ1⟩ := Fin.ext (by dsimp [τ_r] at hpos ⊢; omega)
      rw [hidx, hjτ]
      have hle2 : i₂.val ≤ (j ⟨τ.val + 1, hτ1⟩).val := hs.i2_le_succ_left hτ1
      have hlt_last : (j ⟨τ.val + 1, hτ1⟩).val < (j ⟨m - 1, by omega⟩).val :=
        hmono (Fin.mk_lt_mk.mpr (by dsimp [τ_r] at hpos; omega))
      omega
    · rw [sigma1_of_eq_zero _ (by omega), hj_rev_τ, sigma2_of_lt j hτ1, Fin.val_rev]
      have hτ1_eq : (⟨τ.val + 1, hτ1⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; dsimp [τ_r] at hpos; omega)
      rw [hτ1_eq, hjτ]; omega

/-- Word reversal maps $\sigma_2$ of $\mathrm{rev}(\bm x)$ at $m - 2 - \tau$ to $\sigma_1$ of
$\bm x$ at $\tau$. -/
theorem IsAdjacentSwapRuns.sigma2_rev_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    sigma2 (revRunEnd hs.isRunEndpoints_left)
      ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ = sigma1 j τ := by
  have hjτ := hs.end_eq_i1_left
  have hτ1 := hs.tau_succ_lt_left
  have hconsec := hs.swap.consec
  let τ_r : Fin m := ⟨m - 2 - τ.val, by omega⟩
  have hlt_r : τ_r.val + 1 < m := by dsimp [τ_r]; omega
  have hj_rev_τ : revRunEnd hs.isRunEndpoints_left τ_r = i₂.rev := hs.rev.end_eq_i1_left
  by_cases h0 : 0 < τ.val
  · rw [sigma2_of_lt _ hlt_r, sigma1_of_pos j h0, hj_rev_τ, Fin.val_rev, hjτ]
    have hlt_succ : (⟨τ_r.val + 1, hlt_r⟩ : Fin m).val + 1 < m := by dsimp [τ_r]; omega
    rw [val_revRunEnd_of_lt hs.isRunEndpoints_left hlt_succ]
    have hidx : (⟨m - 2 - (⟨τ_r.val + 1, hlt_r⟩ : Fin m).val, by omega⟩ : Fin m) =
        ⟨τ.val - 1, by omega⟩ := Fin.ext (by simp only [τ_r]; omega)
    rw [hidx]
    have hlo : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hs.prev_lt_left h0
    have := i₂.isLt; omega
  · rw [sigma2_of_lt _ hlt_r, sigma1_of_eq_zero j (by omega), hj_rev_τ, Fin.val_rev, hjτ]
    have hnot_lt : ¬ ((⟨τ_r.val + 1, hlt_r⟩ : Fin m).val + 1 < m) := by dsimp [τ_r]; omega
    rw [val_revRunEnd_of_not_lt hs.isRunEndpoints_left hnot_lt]
    have := i₂.isLt; omega

/-- Word reversal maps $\sigma_1$ of $\mathrm{rev}(\bm x')$ at $m' - 2 - \tau'$ to $\sigma_2$ of
$\bm x'$ at $\tau'$. -/
theorem IsAdjacentSwapRuns.sigma1_rev_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    sigma1 (revRunEnd hs.isRunEndpoints_right)
      ⟨m' - 2 - τ'.val, by have := hs.tau_succ_lt_right; omega⟩ = sigma2 j' τ' :=
  hs.symm.sigma1_rev_left

/-- Word reversal maps $\sigma_2$ of $\mathrm{rev}(\bm x')$ at $m' - 2 - \tau'$ to $\sigma_1$ of
$\bm x'$ at $\tau'$. -/
theorem IsAdjacentSwapRuns.sigma2_rev_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    sigma2 (revRunEnd hs.isRunEndpoints_right)
      ⟨m' - 2 - τ'.val, by have := hs.tau_succ_lt_right; omega⟩ = sigma1 j' τ' :=
  hs.symm.sigma2_rev_left

/-- For any right-side run index $r \ge \tau + 2$ of $\bm x$, deleting
`revRunEnd hs.isRunEndpoints_left r.rev` from $\mathrm{rev}(\bm x')$ equals reversing
$\bm x'_{[n]\setminus\{j_r\}}$, because $\bm x$ and $\bm x'$ agree on the entire $r$-th run of
$\bm x$. -/
theorem IsAdjacentSwapRuns.deleteAt_revWord_xp_of_ge (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {r : Fin m} (hr : τ.val + 2 ≤ r.val) :
    TauCeti.deleteAt (revWord x') (revRunEnd hs.isRunEndpoints_left r.rev) =
      revWord (TauCeti.deleteAt x' (j r)) := by
  rw [← deleteAt_revWord]
  obtain ⟨hmono, hend, hconst, _⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  obtain ⟨_, _, _, _, heq_out⟩ := rem_both_i1_i2 hs.swap
  have hτ1 := hs.tau_succ_lt_left
  have hi₂_le := hs.i2_le_succ_left hτ1
  rcases hend with ⟨rfl, rfl⟩ | ⟨_, hlast⟩
  · exact Fin.elim0 r
  · symm
    have hr_lt : r.rev.val + 1 < m := by rw [Fin.val_rev]; omega
    have hval := val_revRunEnd_of_lt hs.isRunEndpoints_left hr_lt
    have heq_idx : (⟨m - 2 - r.rev.val, by omega⟩ : Fin m) = ⟨r.val - 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [heq_idx] at hval
    refine deleteAt_eq_of_const_on_Icc ?_ fun k hk1 hk2 ↦ ?_
    · rw [Fin.le_iff_val_le_val, Fin.val_rev, hval]
      have hlt : (j ⟨r.val - 1, by omega⟩).val < (j r).val := hmono (Fin.mk_lt_mk.mpr (by omega))
      have := (j r).isLt; omega
    · simp only [revWord_apply, Fin.rev_rev]
      rw [Fin.le_iff_val_le_val, Fin.val_rev] at hk1
      rw [Fin.le_iff_val_le_val, hval] at hk2
      have hk_hi : k.rev ≤ j r := by
        rw [Fin.le_iff_val_le_val, Fin.val_rev]
        have := k.isLt; have := (j r).isLt; omega
      have hk_lo : j ⟨r.val - 1, by omega⟩ < k.rev := by
        rw [Fin.lt_def, Fin.val_rev]
        have hlt_last : (j ⟨r.val - 1, by omega⟩).val < (j ⟨m - 1, by omega⟩).val :=
          hmono (Fin.mk_lt_mk.mpr (by omega))
        omega
      have hj_prev_ge : i₂ ≤ j ⟨r.val - 1, by omega⟩ :=
        le_trans hi₂_le (hmono.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
      have hk_gt_i₂ : i₂ < k.rev := lt_of_le_of_lt hj_prev_ge hk_lo
      have hjr_gt_i₂ : i₂ < j r :=
        lt_of_le_of_lt hj_prev_ge (hmono (Fin.mk_lt_mk.mpr (by omega)))
      rw [← heq_out k.rev (Fin.ne_of_gt (lt_trans hs.swap.lt hk_gt_i₂)) (Fin.ne_of_gt hk_gt_i₂),
        ← heq_out (j r) (Fin.ne_of_gt (lt_trans hs.swap.lt hjr_gt_i₂)) (Fin.ne_of_gt hjr_gt_i₂)]
      exact hconst r k.rev (j r) (fun _ ↦ hk_lo) hk_hi
        (fun _ ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) le_rfl

/-- Orthogonality $\sigma_1 \sigma'_1 = 0$ of the left central run-excess parameters. -/
theorem IsAdjacentSwapRuns.sigma1_mul_sigma1'_eq_zero
    (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    sigma1 j τ * sigma1 j' τ' = 0 := by
  rcases Nat.eq_zero_or_pos (sigma1 j τ) with h0 | hpos
  · rw [h0, zero_mul]
  · suffices sigma1 j' τ' = 0 by rw [this, mul_zero]
    obtain ⟨_, hcx1, ⟨hb_xp, _, hne_ab⟩, _⟩ := form_x_xp_1 hs
    have hs1_le := (eq_seqx_form hs).1
    have hi₁_pos : 0 < i₁.val := by omega
    let prev : Fin n := ⟨i₁.val - 1, by omega⟩
    have hprev_xp : prev ∈ runEndpoints x' := mem_runEndpoints.mpr fun h ↦ by
      have heq_i₁ : (⟨prev.val + 1, h⟩ : Fin n) = i₁ := Fin.ext (by dsimp [prev]; omega)
      rw [heq_i₁, (hcx1 prev (by dsimp [prev]; omega) (by dsimp [prev]; omega)).2, hb_xp]
      exact hne_ab
    obtain ⟨hmono', hrange'⟩ := isRunEndpoints_iff_range.mp hs.isRunEndpoints_right
    obtain ⟨s', hs'⟩ := (hrange' prev).mpr hprev_xp
    have hs'_lt : s' < τ' := hmono'.lt_iff_lt.mp
      (by rw [hs', hs.end_eq_i1_right]; exact Fin.lt_def.mpr (by dsimp [prev]; omega))
    have hτ'_pos : 0 < τ'.val := by have := hs'_lt.le; omega
    have hj'_ge : i₁.val - 1 ≤ (j' ⟨τ'.val - 1, by omega⟩).val := by
      have hle : s' ≤ ⟨τ'.val - 1, by omega⟩ :=
        Fin.le_iff_val_le_val.mpr (by dsimp; have : s'.val < τ'.val := hs'_lt; omega)
      have := hmono'.monotone hle; rwa [hs'] at this
    have hj'_lt : (j' ⟨τ'.val - 1, by omega⟩).val < i₁.val := hs.prev_lt_right hτ'_pos
    rw [sigma1_of_pos j' hτ'_pos, hs.end_eq_i1_right]; omega

/-- Orthogonality $\sigma_2 \sigma'_2 = 0$ of the right central run-excess parameters. -/
theorem IsAdjacentSwapRuns.sigma2_mul_sigma2'_eq_zero
    (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    sigma2 j τ * sigma2 j' τ' = 0 := by
  rw [← hs.sigma1_rev_left, ← hs.sigma1_rev_right]
  exact hs.rev.sigma1_mul_sigma1'_eq_zero

/-- Run-count upper bound $m \le n - \sigma_1 - \sigma_2$ for any adjacent-swap run decomposition.
-/
theorem IsAdjacentSwapRuns.numRuns_le_sub (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    m ≤ n - sigma1 j τ - sigma2 j τ := by
  obtain ⟨hs1_le, hs2_eq, hcx1, hcx2⟩ := eq_seqx_form hs
  have hm_eq := hs.isRunEndpoints_left.card_eq_numRuns
  have hconsec := hs.swap.consec
  let S₁ : Finset (Fin n) :=
    Finset.univ.filter (fun p ↦ i₁.val - sigma1 j τ ≤ p.val ∧ p.val < i₁.val)
  let S₂ : Finset (Fin n) :=
    Finset.univ.filter (fun p ↦ i₂.val ≤ p.val ∧ p.val < i₂.val + sigma2 j τ)
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rw [Finset.mem_filter] at hp1 hp2; omega
  have hdisj_end : Disjoint (runEndpoints x) (S₁ ∪ S₂) :=
    Finset.disjoint_left.mpr fun p hp_end hp_u ↦ by
      rcases Finset.mem_union.mp hp_u with hp1 | hp2
      · rw [Finset.mem_filter] at hp1
        have hp_succ : p.val + 1 < n := by have := i₁.isLt; omega
        have heq := (hcx1 p hp1.2.1 (le_of_lt hp1.2.2)).trans
          (hcx1 ⟨p.val + 1, hp_succ⟩ (by dsimp; omega) (by dsimp; omega)).symm
        exact mem_runEndpoints.mp hp_end hp_succ heq
      · rw [Finset.mem_filter] at hp2
        have hp_succ : p.val + 1 < n := by
          have := (j ⟨τ.val + 1, hs.tau_succ_lt_left⟩).isLt; omega
        have heq := (hcx2 p hp2.2.1 (le_of_lt hp2.2.2)).trans
          (hcx2 ⟨p.val + 1, hp_succ⟩ (by dsimp; omega) (by dsimp; omega)).symm
        exact mem_runEndpoints.mp hp_end hp_succ heq
  have hc1 : S₁.card = sigma1 j τ := by
    have hbij : S₁.card = (Finset.Ico (i₁.val - sigma1 j τ) i₁.val).card :=
      Finset.card_bij (fun p _ ↦ p.val)
        (fun p hp ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_Ico.mp hk).2 i₁.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]; omega
  have hc2 : S₂.card = sigma2 j τ := by
    have hlt_end := (j ⟨τ.val + 1, hs.tau_succ_lt_left⟩).isLt
    have hbij : S₂.card = (Finset.Ico i₂.val (i₂.val + sigma2 j τ)).card :=
      Finset.card_bij (fun p _ ↦ p.val)
        (fun p hp ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := (Finset.mem_Ico.mp hk).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]; omega
  have hsum : (runEndpoints x).card + (S₁.card + S₂.card) ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj_end]
    simpa using Finset.card_le_univ (runEndpoints x ∪ (S₁ ∪ S₂))
  rw [← numRuns_def, ← hm_eq, hc1, hc2] at hsum; omega

/-- Symmetric run-count upper bound $m' \le n - \sigma'_1 - \sigma'_2$ on $\bm x'$. -/
theorem IsAdjacentSwapRuns.numRuns_xp_le_sub (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    m' ≤ n - sigma1 j' τ' - sigma2 j' τ' :=
  hs.symm.numRuns_le_sub

private lemma eSingleS_two_eq_eSingle (x x' : Fin n → Fin q) (p : Fin n) :
    eSingleS 2 x x' p = eSingle x x' p := by
  ext v; simp

/-- Decomposition $B^{\mathrm{DS}}_{1,2}(\bm x, \bm x') = \big(\bigcup_{\ell < \tau} E^{j_\ell}\big)
\cup E^{i_1} \cup E^{i_2} \cup \big(\bigcup_{\ell \ge \tau + 2} E^{j_\ell}\big)$. -/
theorem rem_form_run_decomp (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    delSubBallInter 1 2 x x' =
      ((Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.val < τ.val)).biUnion
          (fun ℓ ↦ eSingle x x' (j ℓ))) ∪
        (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪
        ((Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val)).biUnion
          (fun ℓ ↦ eSingle x x' (j ℓ))) := by
  have hjτ := hs.end_eq_i1_left
  have hτ1 := hs.tau_succ_lt_left
  have hi₂_le := hs.i2_le_succ_left hτ1
  have hcov := (delSubBallInter_one_eq_biUnion_of_const_cover 2 x x' j j'
    hs.isRunEndpoints_left.const_cover hs.isRunEndpoints_right.const_cover).1
  have heq_i₂ : TauCeti.deleteAt x (j ⟨τ.val + 1, hτ1⟩) = TauCeti.deleteAt x i₂ := by
    symm
    obtain ⟨_, _, hconst, _⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
    exact deleteAt_eq_of_const_on_Icc hi₂_le fun k hk1 hk2 ↦
      hconst ⟨τ.val + 1, hτ1⟩ k i₂
        (fun _ ↦ lt_of_lt_of_le (by change j τ < i₂; rw [hjτ]; exact hs.swap.lt) hk1) hk2
        (fun _ ↦ by change j τ < i₂; rw [hjτ]; exact hs.swap.lt) hi₂_le
  have he_τ : eSingle x x' (j τ) = eSingle x x' i₁ := by rw [hjτ]
  have he_τ1 : eSingle x x' (j ⟨τ.val + 1, hτ1⟩) = eSingle x x' i₂ := by
    ext v; simp only [mem_eSingle, ePair_def, heq_i₂]
  rw [hcov]
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter,
    eSingleS_two_eq_eSingle]
  constructor
  · rintro ⟨r, hr⟩
    by_cases h1 : r.val < τ.val
    · exact Or.inl (Or.inl ⟨r, h1, hr⟩)
    · by_cases h2 : r.val = τ.val
      · exact Or.inl (Or.inr (Or.inl (he_τ ▸ Fin.ext h2 ▸ hr)))
      · by_cases h3 : r.val = τ.val + 1
        · exact Or.inl (Or.inr (Or.inr (he_τ1 ▸ (Fin.ext h3 : r = ⟨τ.val + 1, hτ1⟩) ▸ hr)))
        · exact Or.inr ⟨r, by omega, hr⟩
  · rintro ((⟨r, _, hr⟩ | (hr | hr)) | ⟨r, _, hr⟩)
    · exact ⟨r, hr⟩
    · exact ⟨τ, he_τ.symm ▸ hr⟩
    · exact ⟨⟨τ.val + 1, hτ1⟩, he_τ1.symm ▸ hr⟩
    · exact ⟨r, hr⟩

/-- Decomposition of $E^{j_i}$ for $i < \tau$:
$E^{j_i} = \big(\bigcup_{\ell < \tau} E^{j_i}_{j_\ell}\big) \cup E^{j_i}_{j_{\tau-1}+1} \cup
E^{j_i}_{i_1} \cup E^{j_i}_{i_2} \cup \big(\bigcup_{\ell' \ge \tau'+2} E^{j_i}_{j'_{\ell'}}\big)$.
-/
theorem rem_form_run_eSingle_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (i : Fin m) (hi : i.val < τ.val) :
    eSingle x x' (j i) =
      ((Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.val < τ.val)).biUnion
          (fun ℓ ↦ ePair x x' (j i) (j ℓ))) ∪
        ePair x x' (j i) ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt (by omega)⟩ ∪
        ePair x x' (j i) i₁ ∪
        ePair x x' (j i) i₂ ∪
        ((Finset.univ.filter (fun ℓ' : Fin m' ↦ τ'.val + 2 ≤ ℓ'.val)).biUnion
          (fun ℓ' ↦ ePair x x' (j i) (j' ℓ'))) := by
  have hjτ := hs.end_eq_i1_left
  have hj'τ' := hs.end_eq_i1_right
  have hτ'1 := hs.tau_succ_lt_right
  have hi₂_le' := hs.i2_le_succ_right hτ'1
  obtain ⟨hconsec, _, _, _, heq_out⟩ := rem_both_i1_i2 hs.swap
  obtain ⟨hmono, _, hconst, _⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  obtain ⟨hmono', _, hconst', _⟩ := isRunEndpoints_def x' j' ▸ hs.isRunEndpoints_right
  refine Finset.Subset.antisymm ?_ ?_
  · intro v hv
    obtain ⟨p', hp'⟩ := mem_eSingle.mp hv
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_ge p'.val i₁.val with hp_lt | hp_ge
    · rcases le_or_gt p' (j ⟨τ.val - 1, by omega⟩) with hp_le_prev | hp_gt_prev
      · obtain ⟨r, _, hr_lo, hr_hi⟩ := hs.isRunEndpoints_left.mem_run_of_runIndex p'
        have hr_lt : r.val < τ.val := by
          by_contra hge
          have hle_prev : j ⟨τ.val - 1, by omega⟩ ≤ j ⟨r.val - 1, by omega⟩ :=
            hmono.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
          exact not_lt_of_ge hp_le_prev (lt_of_le_of_lt hle_prev (hr_lo (by omega)))
        have hjr_lt : (j r).val < i₁.val := by rw [← hjτ]; exact hmono (Fin.mk_lt_mk.mpr hr_lt)
        have hdel : TauCeti.deleteAt x' p' = TauCeti.deleteAt x' (j r) := by
          refine deleteAt_eq_of_const_on_Icc hr_hi fun k hk1 hk2 ↦ ?_
          have hk_lt : k.val < i₁.val := lt_of_le_of_lt hk2 hjr_lt
          rw [← heq_out k (Fin.ne_of_lt (Fin.lt_def.mpr hk_lt))
              (Fin.ne_of_lt (Fin.lt_def.mpr (by omega))),
            ← heq_out p' (Fin.ne_of_lt (Fin.lt_def.mpr hp_lt))
              (Fin.ne_of_lt (Fin.lt_def.mpr (by omega)))]
          exact hconst r k p' (fun h ↦ lt_of_lt_of_le (hr_lo h) hk1) hk2 hr_lo hr_hi
        exact Or.inl (Or.inl (Or.inl (Or.inl
          ⟨r, hr_lt, by rwa [ePair_def, ← hdel, ← ePair_def]⟩)))
      · let q₀ : Fin n := ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt (by omega)⟩
        have hq₀_le : q₀ ≤ p' := Fin.le_iff_val_le_val.mpr
          (by dsimp [q₀]; have : (j ⟨τ.val - 1, by omega⟩).val < p'.val := hp_gt_prev; omega)
        have hdel : TauCeti.deleteAt x' q₀ = TauCeti.deleteAt x' p' := by
          refine deleteAt_eq_of_const_on_Icc hq₀_le fun k hk1 hk2 ↦ ?_
          have hk_lt : k.val < i₁.val := lt_of_le_of_lt hk2 hp_lt
          have hq₀_lt : q₀.val < i₁.val := lt_of_le_of_lt hq₀_le hp_lt
          rw [← heq_out k (Fin.ne_of_lt (Fin.lt_def.mpr hk_lt))
              (Fin.ne_of_lt (Fin.lt_def.mpr (by omega))),
            ← heq_out q₀ (Fin.ne_of_lt (Fin.lt_def.mpr hq₀_lt))
              (Fin.ne_of_lt (Fin.lt_def.mpr (by omega)))]
          exact hconst τ k q₀
            (fun _ ↦ lt_of_lt_of_le (Fin.lt_def.mpr (Nat.lt_succ_self _)) hk1)
            (Fin.le_iff_val_le_val.mpr (by rw [hjτ]; omega))
            (fun _ ↦ Fin.lt_def.mpr (Nat.lt_succ_self _))
            (Fin.le_iff_val_le_val.mpr (by rw [hjτ]; omega))
        exact Or.inl (Or.inl (Or.inl (Or.inr (by rwa [ePair_def, hdel, ← ePair_def]))))
    · rcases eq_or_lt_of_le hp_ge with hp_eq | hp_gt_i₁
      · exact Or.inl (Or.inl (Or.inr (Fin.ext hp_eq.symm ▸ hp')))
      · have hi₂_le_p : i₂ ≤ p' := Fin.le_iff_val_le_val.mpr (by omega)
        rcases le_or_gt p' (j' ⟨τ'.val + 1, hτ'1⟩) with hp_le_next | hp_gt_next
        · have hdel : TauCeti.deleteAt x' i₂ = TauCeti.deleteAt x' p' :=
            deleteAt_eq_of_const_on_Icc hi₂_le_p fun k hk1 hk2 ↦
              hconst' ⟨τ'.val + 1, hτ'1⟩ k i₂
                (fun _ ↦ lt_of_lt_of_le (by change j' τ' < i₂; rw [hj'τ']; exact hs.swap.lt) hk1)
                (le_trans hk2 hp_le_next)
                (fun _ ↦ by change j' τ' < i₂; rw [hj'τ']; exact hs.swap.lt) hi₂_le'
          exact Or.inl (Or.inr (by rwa [ePair_def, hdel, ← ePair_def]))
        · obtain ⟨r', _, hr'_lo, hr'_hi⟩ := hs.isRunEndpoints_right.mem_run_of_runIndex p'
          have hr'_ge : τ'.val + 2 ≤ r'.val := by
            by_contra hlt
            have hle_next : j' r' ≤ j' ⟨τ'.val + 1, hτ'1⟩ :=
              hmono'.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
            exact not_lt_of_ge (le_trans hr'_hi hle_next) hp_gt_next
          have hdel : TauCeti.deleteAt x' p' = TauCeti.deleteAt x' (j' r') :=
            deleteAt_eq_of_const_on_Icc hr'_hi fun k hk1 hk2 ↦
              hconst' r' k p' (fun h ↦ lt_of_lt_of_le (hr'_lo h) hk1) hk2 hr'_lo hr'_hi
          exact Or.inr ⟨r', hr'_ge, by rwa [ePair_def, ← hdel, ← ePair_def]⟩
  · intro v hv
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    rcases hv with (((⟨ℓ, _, h⟩ | h) | h) | h) | ⟨ℓ', _, h⟩ <;>
      exact ePair_subset_eSingle _ _ _ _ h

/-- When $\sigma_1 = 0$, $j_{\tau-1} + 1 = i_1$, so $E^{j_i}_{j_{\tau-1}+1}$ merges into
$E^{j_i}_{i_1}$. -/
theorem rem_form_run_eSingle_left_of_sigma1_eq_zero (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₁ : sigma1 j τ = 0) (i : Fin m) (hi : i.val < τ.val) :
    eSingle x x' (j i) =
      ((Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.val < τ.val)).biUnion
          (fun ℓ ↦ ePair x x' (j i) (j ℓ))) ∪
        ePair x x' (j i) i₁ ∪
        ePair x x' (j i) i₂ ∪
        ((Finset.univ.filter (fun ℓ' : Fin m' ↦ τ'.val + 2 ≤ ℓ'.val)).biUnion
          (fun ℓ' ↦ ePair x x' (j i) (j' ℓ'))) := by
  rw [rem_form_run_eSingle_left hs i hi]
  have hpos : 0 < τ.val := by omega
  have hlt : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hs.prev_lt_left hpos
  rw [sigma1_of_pos j hpos, hs.end_eq_i1_left] at hσ₁
  have heq : (⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt hpos⟩ : Fin n) = i₁ :=
    Fin.ext (by dsimp; omega)
  rw [heq, Finset.union_assoc _ (ePair x x' (j i) i₁) (ePair x x' (j i) i₁),
    Finset.union_idempotent]

/-- Decomposition of $E^{j_i}$ for $i \ge \tau + 2$:
$E^{j_i} = \big(\bigcup_{\ell' < \tau'} E^{j_i}_{j'_{\ell'}}\big) \cup E^{j_i}_{i_1} \cup
E^{j_i}_{i_2} \cup E^{j_i}_{i_2+1} \cup \big(\bigcup_{\ell \ge \tau+2} E^{j_i}_{j_\ell}\big)$. -/
theorem rem_form_run_eSingle_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (i : Fin m) (hi : τ.val + 2 ≤ i.val) :
    eSingle x x' (j i) =
      ((Finset.univ.filter (fun ℓ' : Fin m' ↦ ℓ'.val < τ'.val)).biUnion
          (fun ℓ' ↦ ePair x x' (j i) (j' ℓ'))) ∪
        ePair x x' (j i) i₁ ∪
        ePair x x' (j i) i₂ ∪
        ePair x x' (j i) ⟨i₂.val + 1, hs.i2_succ_lt (by have := i.isLt; omega)⟩ ∪
        ((Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val)).biUnion
          (fun ℓ ↦ ePair x x' (j i) (j ℓ))) := by
  have hjτ := hs.end_eq_i1_left
  have hj'τ' := hs.end_eq_i1_right
  have hτ1 := hs.tau_succ_lt_left
  have hi₂_le := hs.i2_le_succ_left hτ1
  obtain ⟨hconsec, _, _, _, heq_out⟩ := rem_both_i1_i2 hs.swap
  obtain ⟨hmono, _, hconst, _⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  obtain ⟨hmono', _, hconst', _⟩ := isRunEndpoints_def x' j' ▸ hs.isRunEndpoints_right
  refine Finset.Subset.antisymm ?_ ?_
  · intro v hv
    obtain ⟨p', hp'⟩ := mem_eSingle.mp hv
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases le_or_gt p' i₁ with hp_le_i₁ | hp_gt_i₁
    · obtain ⟨r', _, hr'_lo, hr'_hi⟩ := hs.isRunEndpoints_right.mem_run_of_runIndex p'
      rcases lt_or_ge r'.val τ'.val with hr'_lt | hr'_ge
      · have hdel : TauCeti.deleteAt x' p' = TauCeti.deleteAt x' (j' r') :=
          deleteAt_eq_of_const_on_Icc hr'_hi fun k hk1 hk2 ↦
            hconst' r' k p' (fun h ↦ lt_of_lt_of_le (hr'_lo h) hk1) hk2 hr'_lo hr'_hi
        exact Or.inl (Or.inl (Or.inl (Or.inl
          ⟨r', hr'_lt, by rwa [ePair_def, ← hdel, ← ePair_def]⟩)))
      · have hr'_eq : r' = τ' := by
          refine le_antisymm ?_ (Fin.le_iff_val_le_val.mpr hr'_ge)
          by_contra hgt; push Not at hgt
          have hle_τ' : j' τ' ≤ j' ⟨r'.val - 1, by omega⟩ :=
            hmono'.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
          rw [hj'τ'] at hle_τ'
          exact not_lt_of_ge hp_le_i₁ (lt_of_le_of_lt hle_τ' (hr'_lo (by omega)))
        subst hr'_eq
        have hdel : TauCeti.deleteAt x' p' = TauCeti.deleteAt x' i₁ :=
          deleteAt_eq_of_const_on_Icc hp_le_i₁ fun k hk1 hk2 ↦
            hconst' r' k p' (fun h ↦ lt_of_lt_of_le (hr'_lo h) hk1)
              (hj'τ'.symm ▸ hk2) hr'_lo hr'_hi
        exact Or.inl (Or.inl (Or.inl (Or.inr (by rwa [ePair_def, ← hdel, ← ePair_def]))))
    · rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mpr
          (show i₂.val ≤ p'.val by have : i₁.val < p'.val := hp_gt_i₁; omega)) with
          hp_i₂ | hp_gt_i₂
      · exact Or.inl (Or.inl (Or.inr (hp_i₂ ▸ hp')))
      · rcases le_or_gt p' (j ⟨τ.val + 1, hτ1⟩) with hp_le_next | hp_gt_next
        · let q₀ : Fin n := ⟨i₂.val + 1, hs.i2_succ_lt (by have := i.isLt; omega)⟩
          have hq₀_le : q₀ ≤ p' := Fin.le_iff_val_le_val.mpr
            (by dsimp [q₀]; have : i₂.val < p'.val := hp_gt_i₂; omega)
          have hdel : TauCeti.deleteAt x' q₀ = TauCeti.deleteAt x' p' := by
            refine deleteAt_eq_of_const_on_Icc hq₀_le fun k hk1 hk2 ↦ ?_
            have hk_gt : i₂.val < k.val :=
              lt_of_lt_of_le (Fin.lt_def.mpr (Nat.lt_succ_self _)) hk1
            have hq₀_gt : i₂.val < q₀.val := Nat.lt_succ_self _
            rw [← heq_out k (Fin.ne_of_gt (Fin.lt_def.mpr (by omega)))
                (Fin.ne_of_gt (Fin.lt_def.mpr hk_gt)),
              ← heq_out q₀ (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [q₀]; omega)))
                (Fin.ne_of_gt (Fin.lt_def.mpr hq₀_gt))]
            exact hconst ⟨τ.val + 1, hτ1⟩ k q₀
              (fun _ ↦ Fin.lt_def.mpr (by change (j τ).val < k.val; rw [hjτ]; omega))
              (le_trans hk2 hp_le_next)
              (fun _ ↦ Fin.lt_def.mpr (by change (j τ).val < i₂.val + 1; rw [hjτ]; omega))
              (le_trans hq₀_le hp_le_next)
          exact Or.inl (Or.inr (by rwa [ePair_def, hdel, ← ePair_def]))
        · obtain ⟨r, _, hr_lo, hr_hi⟩ := hs.isRunEndpoints_left.mem_run_of_runIndex p'
          have hr_ge : τ.val + 2 ≤ r.val := by
            by_contra hlt
            have hle_next : j r ≤ j ⟨τ.val + 1, hτ1⟩ :=
              hmono.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
            exact not_lt_of_ge (le_trans hr_hi hle_next) hp_gt_next
          have hp'_gt_i₂ : i₂ < p' := lt_of_le_of_lt hi₂_le hp_gt_next
          have hp'_gt_i₁ : i₁ < p' := lt_trans hs.swap.lt hp'_gt_i₂
          have hdel : TauCeti.deleteAt x' p' = TauCeti.deleteAt x' (j r) := by
            refine deleteAt_eq_of_const_on_Icc hr_hi fun k hk1 hk2 ↦ ?_
            have hk_gt : i₂.val < k.val := lt_of_lt_of_le hp'_gt_i₂ hk1
            rw [← heq_out k (Fin.ne_of_gt (Fin.lt_def.mpr (by omega)))
                (Fin.ne_of_gt (Fin.lt_def.mpr hk_gt)),
              ← heq_out p' (Fin.ne_of_gt hp'_gt_i₁) (Fin.ne_of_gt hp'_gt_i₂)]
            exact hconst r k p' (fun h ↦ lt_of_lt_of_le (hr_lo h) hk1) hk2 hr_lo hr_hi
          exact Or.inr ⟨r, hr_ge, by rwa [ePair_def, ← hdel, ← ePair_def]⟩
  · intro v hv
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    rcases hv with (((⟨ℓ', _, h⟩ | h) | h) | h) | ⟨ℓ, _, h⟩ <;>
      exact ePair_subset_eSingle _ _ _ _ h

/-- When $\sigma_2 = 0$, $i_2 + 1$ belongs to run $\tau + 2$ of $\bm x$ (where $\bm x'$ agrees
with $\bm x$), so $E^{j_i}_{i_2+1}$ is absorbed into $\bigcup_{\ell \ge \tau+2} E^{j_i}_{j_\ell}$.
-/
theorem rem_form_run_eSingle_right_of_sigma2_eq_zero (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₂ : sigma2 j τ = 0) (i : Fin m) (hi : τ.val + 2 ≤ i.val) :
    eSingle x x' (j i) =
      ((Finset.univ.filter (fun ℓ' : Fin m' ↦ ℓ'.val < τ'.val)).biUnion
          (fun ℓ' ↦ ePair x x' (j i) (j' ℓ'))) ∪
        ePair x x' (j i) i₁ ∪
        ePair x x' (j i) i₂ ∪
        ((Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val)).biUnion
          (fun ℓ ↦ ePair x x' (j i) (j ℓ))) := by
  rw [rem_form_run_eSingle_right hs i hi]
  have hτ2 : τ.val + 2 < m := by have := i.isLt; omega
  have hτ1 := hs.tau_succ_lt_left
  have hs2_eq := (eq_seqx_form hs).2.1
  rw [hσ₂, add_zero] at hs2_eq
  obtain ⟨_, _, _, heq_gt, _⟩ := form_x_xp_1 hs
  obtain ⟨hmono, _, hconst, _⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  let q₀ : Fin n := ⟨i₂.val + 1, hs.i2_succ_lt hτ2⟩
  have hq₀_le : q₀ ≤ j ⟨τ.val + 2, hτ2⟩ := Fin.le_iff_val_le_val.mpr (by
    dsimp [q₀]
    have : (j ⟨τ.val + 1, hτ1⟩).val < (j ⟨τ.val + 2, hτ2⟩).val :=
      hmono (Fin.mk_lt_mk.mpr (by omega))
    omega)
  have hdel : TauCeti.deleteAt x' q₀ = TauCeti.deleteAt x' (j ⟨τ.val + 2, hτ2⟩) := by
    refine deleteAt_eq_of_const_on_Icc hq₀_le fun k hk1 hk2 ↦ ?_
    have hk_gt : i₂.val < k.val := lt_of_lt_of_le (Fin.lt_def.mpr (Nat.lt_succ_self _)) hk1
    rw [← heq_gt k hk_gt, ← heq_gt q₀ (Nat.lt_succ_self _)]
    exact hconst ⟨τ.val + 2, hτ2⟩ k q₀
      (fun _ ↦ Fin.lt_def.mpr (by change (j ⟨τ.val + 1, _⟩).val < k.val; omega)) hk2
      (fun _ ↦ Fin.lt_def.mpr (by change (j ⟨τ.val + 1, _⟩).val < i₂.val + 1; omega)) hq₀_le
  have hsub : ePair x x' (j i) q₀ ⊆
      (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val)).biUnion
        (fun ℓ ↦ ePair x x' (j i) (j ℓ)) := fun v hv ↦
    Finset.mem_biUnion.mpr ⟨⟨τ.val + 2, hτ2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, by rwa [ePair_def, ← hdel, ← ePair_def]⟩
  ext v; simp only [Finset.mem_union]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl (fun h2 ↦ Or.inr (hsub h2))) Or.inr,
    fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr⟩

/-- Exact relation between $\tau'$ and $\tau$, and run indices in $\bm x'$ of the left run
endpoints $j_\ell$ ($\ell < \tau$). -/
theorem IsAdjacentSwapRuns.runIndex_xp_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    (0 < sigma1 j τ →
        τ'.val = τ.val + 1 ∧ ∀ ℓ : Fin m, ℓ.val < τ.val → runIndex x' (j ℓ) = ℓ.val) ∧
      (sigma1 j τ = 0 → 1 ≤ τ.val →
        (τ'.val = τ.val ∨ τ'.val + 1 = τ.val) ∧
          ∀ ℓ : Fin m, ℓ.val + 1 < τ.val → runIndex x' (j ℓ) = ℓ.val) := by
  have hjτ := hs.end_eq_i1_left
  have hj'τ' := hs.end_eq_i1_right
  obtain ⟨heq_lt, hcx1, ⟨hb_xp, _, hne_ab⟩, _⟩ := form_x_xp_1 hs
  obtain ⟨hmono, hrange⟩ := isRunEndpoints_iff_range.mp hs.isRunEndpoints_left
  have hend_iff : ∀ e : Fin n, e.val + 1 < i₁.val →
      (e ∈ runEndpoints x ↔ e ∈ runEndpoints x') := fun e he ↦ by
    rw [mem_runEndpoints, mem_runEndpoints]
    exact ⟨fun h h1 ↦ by rw [heq_lt e (by omega), heq_lt ⟨e.val + 1, h1⟩ he]; exact h h1,
      fun h h1 ↦ by rw [← heq_lt e (by omega), ← heq_lt ⟨e.val + 1, h1⟩ he]; exact h h1⟩
  have hidx_eq_of_lt : ∀ p : Fin n, p.val < i₁.val → runIndex x' p = runIndex x p := fun p hp ↦ by
    rw [runIndex_def, runIndex_def]; congr 1; ext e; simp only [Finset.mem_filter]
    exact ⟨fun ⟨he, hlt⟩ ↦ ⟨(hend_iff e (by have : e.val < p.val := hlt; omega)).mpr he, hlt⟩,
      fun ⟨he, hlt⟩ ↦ ⟨(hend_iff e (by have : e.val < p.val := hlt; omega)).mp he, hlt⟩⟩
  have hτ'_val : τ'.val = runIndex x' i₁ := by
    rw [← hj'τ', hs.isRunEndpoints_right.runIndex_eq τ']
  have hτ_val : τ.val = runIndex x i₁ := by
    rw [← hjτ, hs.isRunEndpoints_left.runIndex_eq τ]
  constructor
  · intro hpos
    have hs1_le := (eq_seqx_form hs).1
    have hi₁_pos : 0 < i₁.val := by omega
    let prev : Fin n := ⟨i₁.val - 1, by omega⟩
    have hprev_not_x : prev ∉ runEndpoints x := by
      rw [notMem_runEndpoints_iff]
      have hsucc : prev.val + 1 < n := by dsimp [prev]; have := i₁.isLt; omega
      refine ⟨hsucc, ?_⟩
      have heq_i₁ : (⟨prev.val + 1, hsucc⟩ : Fin n) = i₁ := Fin.ext (by dsimp [prev]; omega)
      rw [heq_i₁]; exact (hcx1 prev (by dsimp [prev]; omega) (by dsimp [prev]; omega)).1
    have hprev_xp : prev ∈ runEndpoints x' := mem_runEndpoints.mpr fun h1 ↦ by
      have heq_i₁ : (⟨prev.val + 1, h1⟩ : Fin n) = i₁ := Fin.ext (by dsimp [prev]; omega)
      rw [heq_i₁, (hcx1 prev (by dsimp [prev]; omega) (by dsimp [prev]; omega)).2, hb_xp]
      exact hne_ab
    have hfx : (runEndpoints x).filter (fun e ↦ e < i₁) =
        (runEndpoints x).filter (fun e ↦ e < prev) := by
      ext e; simp only [Finset.mem_filter]
      refine ⟨fun ⟨he, hlt⟩ ↦ ⟨he, ?_⟩,
        fun ⟨he, hlt⟩ ↦ ⟨he, lt_trans hlt (Fin.lt_def.mpr (by dsimp [prev]; omega))⟩⟩
      have he_ne : e ≠ prev := fun h ↦ hprev_not_x (h ▸ he)
      exact Fin.lt_def.mpr (by
        dsimp [prev]; have : e.val < i₁.val := hlt
        have : e.val ≠ i₁.val - 1 := fun hv ↦ he_ne (Fin.ext hv); omega)
    have hfxp : (runEndpoints x').filter (fun e ↦ e < i₁) =
        insert prev ((runEndpoints x').filter (fun e ↦ e < prev)) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨he, hlt⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le
            (show e.val ≤ i₁.val - 1 by have : e.val < i₁.val := hlt; omega) with heq | hlt'
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨he, Fin.lt_def.mpr hlt'⟩
      · rintro (rfl | ⟨he, hlt⟩)
        · exact ⟨hprev_xp, Fin.lt_def.mpr (by dsimp [prev]; omega)⟩
        · exact ⟨he, lt_trans hlt (Fin.lt_def.mpr (by dsimp [prev]; omega))⟩
    have hcard_prev := hidx_eq_of_lt prev (by dsimp [prev]; omega)
    rw [runIndex_def, runIndex_def] at hcard_prev
    refine ⟨?_, fun ℓ hℓ ↦ ?_⟩
    · rw [hτ'_val, hτ_val, runIndex_def, runIndex_def, hfx, hfxp,
        Finset.card_insert_of_notMem (by simp), hcard_prev, add_comm]
    · have hjℓ_lt : (j ℓ).val < i₁.val := by rw [← hjτ]; exact hmono (Fin.mk_lt_mk.mpr hℓ)
      rw [hidx_eq_of_lt (j ℓ) hjℓ_lt, hs.isRunEndpoints_left.runIndex_eq ℓ]
  · intro h0 hτ1
    have hj_prev_eq : (j ⟨τ.val - 1, by omega⟩).val + 1 = i₁.val := by
      have hlt : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hs.prev_lt_left hτ1
      rw [sigma1_of_pos j hτ1, hjτ] at h0; omega
    let prev : Fin n := j ⟨τ.val - 1, by omega⟩
    have hfx : (runEndpoints x).filter (fun e ↦ e < i₁) =
        insert prev ((runEndpoints x).filter (fun e ↦ e < prev)) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨he, hlt⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le
            (show e.val ≤ prev.val by have : e.val < i₁.val := hlt; omega) with heq | hlt'
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨he, Fin.lt_def.mpr hlt'⟩
      · rintro (rfl | ⟨he, hlt⟩)
        · exact ⟨(hrange prev).mp ⟨⟨τ.val - 1, by omega⟩, rfl⟩, Fin.lt_def.mpr (by omega)⟩
        · exact ⟨he, lt_trans hlt (Fin.lt_def.mpr (by omega))⟩
    have hcard_prev := hidx_eq_of_lt prev (by omega)
    rw [runIndex_def, runIndex_def] at hcard_prev
    refine ⟨?_, fun ℓ hℓ ↦ ?_⟩
    · by_cases hprev_xp : prev ∈ runEndpoints x'
      · have hfxp : (runEndpoints x').filter (fun e ↦ e < i₁) =
            insert prev ((runEndpoints x').filter (fun e ↦ e < prev)) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert]
          refine ⟨fun ⟨he, hlt⟩ ↦ ?_, ?_⟩
          · rcases eq_or_lt_of_le
                (show e.val ≤ prev.val by have : e.val < i₁.val := hlt; omega) with heq | hlt'
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr ⟨he, Fin.lt_def.mpr hlt'⟩
          · rintro (rfl | ⟨he, hlt⟩)
            · exact ⟨hprev_xp, Fin.lt_def.mpr (by omega)⟩
            · exact ⟨he, lt_trans hlt (Fin.lt_def.mpr (by omega))⟩
        left
        rw [hτ'_val, hτ_val, runIndex_def, runIndex_def, hfx, hfxp,
          Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
          hcard_prev]
      · have hfxp : (runEndpoints x').filter (fun e ↦ e < i₁) =
            (runEndpoints x').filter (fun e ↦ e < prev) := by
          ext e; simp only [Finset.mem_filter]
          refine ⟨fun ⟨he, hlt⟩ ↦ ⟨he, ?_⟩,
            fun ⟨he, hlt⟩ ↦ ⟨he, lt_trans hlt (Fin.lt_def.mpr (by omega))⟩⟩
          have he_ne : e ≠ prev := fun h ↦ hprev_xp (h ▸ he)
          exact Fin.lt_def.mpr (by
            have : e.val < i₁.val := hlt
            have : e.val ≠ prev.val := fun hv ↦ he_ne (Fin.ext hv); omega)
        right
        rw [hτ'_val, hτ_val, runIndex_def, runIndex_def, hfx, hfxp,
          Finset.card_insert_of_notMem (by simp), hcard_prev, add_comm]
    · have hjℓ_lt : (j ℓ).val < i₁.val := by
        rw [← hjτ]; exact hmono (Fin.mk_lt_mk.mpr (by omega))
      rw [hidx_eq_of_lt (j ℓ) hjℓ_lt, hs.isRunEndpoints_left.runIndex_eq ℓ]

end

/-! ### Concrete Binary Benchmark -/

/-- First binary sequence $\bm x = 00010111011100111 \in \Sigma_2^{17}$ of the worked run-form
benchmark. -/
def exmSeqX : Fin 17 → Fin 2 :=
  ![0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1]

theorem exmSeqX_def :
    exmSeqX = ![0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1] := by rfl

/-- Second binary sequence $\bm x' = 00010110111100111 \in \Sigma_2^{17}$ of the worked run-form
benchmark. -/
def exmSeqXp : Fin 17 → Fin 2 :=
  ![0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1]

theorem exmSeqXp_def :
    exmSeqXp = ![0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1] := by rfl

private lemma runEndpoints_exmSeqX :
    runEndpoints exmSeqX =
      {⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨16, by decide⟩} := by
  ext k; rw [mem_runEndpoints]; fin_cases k <;> decide

private lemma runEndpoints_exmSeqXp :
    runEndpoints exmSeqXp =
      {⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩,
       ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨16, by decide⟩} := by
  ext k; rw [mem_runEndpoints]; fin_cases k <;> decide

theorem numRuns_exmSeqX : numRuns exmSeqX = 8 := by
  rw [numRuns_def, runEndpoints_exmSeqX]; decide

theorem numRuns_exmSeqXp : numRuns exmSeqXp = 8 := by
  rw [numRuns_def, runEndpoints_exmSeqXp]; decide

/-- Verification of all run counts, zero-based central run indices ($\tau = 3$, $\tau' = 4$,
corresponding to $1$-based $\tau = 4$, $\tau' = 5$), and run-excess parameters
$(\sigma_1, \sigma'_1, \sigma_2, \sigma'_2) = (2, 0, 0, 3)$ on `exmSeqX` and `exmSeqXp`. -/
theorem exm_xxp_form :
    IsAdjacentSwap exmSeqX exmSeqXp ⟨7, by decide⟩ ⟨8, by decide⟩ ∧
      numRuns exmSeqX = 8 ∧
      numRuns exmSeqXp = 8 ∧
      runIndex exmSeqX ⟨7, by decide⟩ = 3 ∧
      runIndex exmSeqXp ⟨7, by decide⟩ = 4 ∧
      sigma1 (runEnd exmSeqX) ⟨3, by rw [numRuns_exmSeqX]; decide⟩ = 2 ∧
      sigma1 (runEnd exmSeqXp) ⟨4, by rw [numRuns_exmSeqXp]; decide⟩ = 0 ∧
      sigma2 (runEnd exmSeqX) ⟨3, by rw [numRuns_exmSeqX]; decide⟩ = 0 ∧
      sigma2 (runEnd exmSeqXp) ⟨4, by rw [numRuns_exmSeqXp]; decide⟩ = 3 := by
  have h1 : IsAdjacentSwap exmSeqX exmSeqXp ⟨7, by decide⟩ ⟨8, by decide⟩ := by
    rw [isAdjacentSwap_def]
    refine ⟨?_, by decide, ?_, ?_⟩
    · ext k; rw [mem_diffSupp]; fin_cases k <;> decide
    · funext k; rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]; fin_cases k <;> decide
    · funext k; rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]; fin_cases k <;> decide
  have hrun_eq : ∀ {w : Fin 17 → Fin 2} (r : Fin (numRuns w)) (v : Fin 17),
      ((runEndpoints w).filter (fun e ↦ e < v)).card = r.val →
      v ∈ runEndpoints w → runEnd w r = v := fun {w} r v hcard hv ↦ by
    obtain ⟨s, hs⟩ := (isRunEndpoints_iff_range.mp (isRunEndpoints_runEnd w)).2 v |>.mpr hv
    have hrs : r = s := Fin.ext (by
      rw [← (isRunEndpoints_runEnd w).runIndex_eq s, hs, runIndex_def, hcard])
    rwa [hrs]
  have hx2 : runEnd exmSeqX ⟨2, by rw [numRuns_exmSeqX]; decide⟩ = ⟨4, by decide⟩ :=
    hrun_eq _ _ (by rw [runEndpoints_exmSeqX]; decide) (by rw [runEndpoints_exmSeqX]; decide)
  have hx3 : runEnd exmSeqX ⟨3, by rw [numRuns_exmSeqX]; decide⟩ = ⟨7, by decide⟩ :=
    hrun_eq _ _ (by rw [runEndpoints_exmSeqX]; decide) (by rw [runEndpoints_exmSeqX]; decide)
  have hx4 : runEnd exmSeqX ⟨4, by rw [numRuns_exmSeqX]; decide⟩ = ⟨8, by decide⟩ :=
    hrun_eq _ _ (by rw [runEndpoints_exmSeqX]; decide) (by rw [runEndpoints_exmSeqX]; decide)
  have hxp3 : runEnd exmSeqXp ⟨3, by rw [numRuns_exmSeqXp]; decide⟩ = ⟨6, by decide⟩ :=
    hrun_eq _ _ (by rw [runEndpoints_exmSeqXp]; decide) (by rw [runEndpoints_exmSeqXp]; decide)
  have hxp4 : runEnd exmSeqXp ⟨4, by rw [numRuns_exmSeqXp]; decide⟩ = ⟨7, by decide⟩ :=
    hrun_eq _ _ (by rw [runEndpoints_exmSeqXp]; decide) (by rw [runEndpoints_exmSeqXp]; decide)
  have hxp5 : runEnd exmSeqXp ⟨5, by rw [numRuns_exmSeqXp]; decide⟩ = ⟨11, by decide⟩ :=
    hrun_eq _ _ (by rw [runEndpoints_exmSeqXp]; decide) (by rw [runEndpoints_exmSeqXp]; decide)
  refine ⟨h1, numRuns_exmSeqX, numRuns_exmSeqXp,
    by rw [runIndex_def, runEndpoints_exmSeqX]; decide,
    by rw [runIndex_def, runEndpoints_exmSeqXp]; decide, ?_, ?_, ?_, ?_⟩
  · rw [sigma1_of_pos _ (by decide)]; dsimp only; rw [hx2, hx3]; decide
  · rw [sigma1_of_pos _ (by decide)]; dsimp only; rw [hxp3, hxp4]; decide
  · have hlt : (⟨3, by rw [numRuns_exmSeqX]; decide⟩ : Fin (numRuns exmSeqX)).val + 1 <
        numRuns exmSeqX := by change 3 + 1 < numRuns exmSeqX; rw [numRuns_exmSeqX]; decide
    rw [sigma2_of_lt _ hlt]; dsimp only; rw [hx3, hx4]; decide
  · have hlt : (⟨4, by rw [numRuns_exmSeqXp]; decide⟩ : Fin (numRuns exmSeqXp)).val + 1 <
        numRuns exmSeqXp := by change 4 + 1 < numRuns exmSeqXp; rw [numRuns_exmSeqXp]; decide
    rw [sigma2_of_lt _ hlt]; dsimp only; rw [hxp4, hxp5]; decide

/-! ### Deleted Subsequence Hamming Distances -/

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

/-- Exact Hamming distance $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_\ell\}},
\bm x'_{[n]\setminus\{j_{\ell'}\}}) = |\ell' - \ell| + 2$ for any two left run indices
$\ell, \ell' < \tau$. -/
theorem rem_dst_subseq_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') {ℓ ℓ' : Fin m}
    (hℓ : ℓ.val < τ.val) (hℓ' : ℓ'.val < τ.val) :
    hammingDist (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x' (j ℓ')) =
      ((ℓ'.val : ℤ) - (ℓ.val : ℤ)).natAbs + 2 := by
  have hjτ := hs.end_eq_i1_left
  obtain ⟨heq_lt, _⟩ := form_x_xp_1 hs
  obtain ⟨hmono, _⟩ := isRunEndpoints_iff_range.mp hs.isRunEndpoints_left
  have hhelper : ∀ {a b : Fin m}, a ≤ b → b.val < τ.val →
      (diffSupp x x' \ Finset.Icc (j a) (j b)).card = 2 ∧
        deltaRight x x' (j a) (j b) = b.val - a.val ∧
        deltaLeft x x' (j a) (j b) = b.val - a.val := by
    intro a b hab hb
    have hjb_lt : (j b).val < i₁.val := by rw [← hjτ]; exact hmono (Fin.mk_lt_mk.mpr hb)
    have hconsec := hs.swap.consec
    have hsdiff : diffSupp x x' \ Finset.Icc (j a) (j b) = {i₁, i₂} := by
      rw [hs.swap.diffSupp_eq, Finset.sdiff_eq_self_iff_disjoint]
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      rw [Finset.mem_insert, Finset.mem_singleton] at hp1
      have : p.val ≤ (j b).val := (Finset.mem_Icc.mp hp2).2
      rcases hp1 with rfl | rfl <;> omega
    have hcard2 : (diffSupp x x' \ Finset.Icc (j a) (j b)).card = 2 := by
      rw [hsdiff, Finset.card_pair hs.swap.lt.ne]
    have hdr : deltaRight x x' (j a) (j b) = deltaRight x x (j a) (j b) := by
      rw [deltaRight_def, deltaRight_def]; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
        rw [heq_lt ⟨k.val, by omega⟩ (by dsimp; omega)]
    have hdl : deltaLeft x x' (j a) (j b) = deltaRight x x (j a) (j b) := by
      rw [deltaLeft_def, deltaRight_def]; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
        rw [heq_lt ⟨k.val + 1, by omega⟩ (by dsimp; omega)]
    rw [deltaRight_self_eq_runIndex_sub x (hmono.monotone hab),
      hs.isRunEndpoints_left.runIndex_eq b, hs.isRunEndpoints_left.runIndex_eq a] at hdr hdl
    exact ⟨hcard2, hdr, hdl⟩
  rcases le_or_gt ℓ ℓ' with hle | hgt
  · obtain ⟨hc, hdr, _⟩ := hhelper hle hℓ'
    rw [hammingDist_deleteAt_of_le x x' (hmono.monotone hle), hc, hdr]
    have : ℓ.val ≤ ℓ'.val := hle; omega
  · obtain ⟨hc, _, hdl⟩ := hhelper hgt.le hℓ
    rw [hammingDist_deleteAt_of_gt x x' (hmono hgt), hc, hdl]
    have : ℓ'.val < ℓ.val := hgt; omega

/-- Exact Hamming distance $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_\ell\}},
\bm x'_{[n]\setminus\{j_{\tau-1}+1\}}) = (\tau - \ell) + 2$ for $\ell < \tau$ when
$\sigma_1 > 0$. -/
theorem rem_dst_subseq_step (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₁ : 0 < sigma1 j τ) {ℓ : Fin m} (hℓ : ℓ.val < τ.val) :
    hammingDist (TauCeti.deleteAt x (j ℓ))
        (TauCeti.deleteAt x' ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt (by omega)⟩) =
      (τ.val - ℓ.val) + 2 := by
  have hjτ := hs.end_eq_i1_left
  have hconsec := hs.swap.consec
  obtain ⟨heq_lt, _⟩ := form_x_xp_1 hs
  obtain ⟨hmono, _⟩ := isRunEndpoints_iff_range.mp hs.isRunEndpoints_left
  let q₀ : Fin n := ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt (by omega)⟩
  have hq₀_lt : q₀.val < i₁.val := by
    rw [sigma1_of_pos j (by omega), hjτ] at hσ₁; dsimp [q₀]; omega
  have hjℓ_le_q₀ : j ℓ ≤ q₀ := Fin.le_iff_val_le_val.mpr (by
    dsimp [q₀]
    have : (j ℓ).val ≤ (j ⟨τ.val - 1, by omega⟩).val :=
      hmono.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
    omega)
  rw [hammingDist_deleteAt_of_le x x' hjℓ_le_q₀]
  have hsdiff : diffSupp x x' \ Finset.Icc (j ℓ) q₀ = {i₁, i₂} := by
    rw [hs.swap.diffSupp_eq, Finset.sdiff_eq_self_iff_disjoint]
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hp1
    have : p.val ≤ q₀.val := (Finset.mem_Icc.mp hp2).2
    rcases hp1 with rfl | rfl <;> omega
  have hdr : deltaRight x x' (j ℓ) q₀ = deltaRight x x (j ℓ) q₀ := by
    rw [deltaRight_def, deltaRight_def]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
      rw [heq_lt ⟨k.val, by omega⟩ (by dsimp; omega)]
  have hidx_diff :
      hammingDist (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x q₀) = τ.val - ℓ.val := by
    have h := hammingDist_deleteAt_self_of_mem_run hs.isRunEndpoints_left
      (r₁ := ℓ) (r₂ := τ) (p₁ := j ℓ) (p₂ := q₀)
      (fun hr ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) le_rfl
      (fun _ ↦ Fin.lt_def.mpr (by dsimp [q₀]; omega))
      (Fin.le_iff_val_le_val.mpr (by rw [hjτ]; omega))
    rw [h]; omega
  rw [hammingDist_deleteAt_of_le x x hjℓ_le_q₀, diffSupp_self, Finset.empty_sdiff,
    Finset.card_empty, zero_add] at hidx_diff
  rw [hsdiff, Finset.card_pair hs.swap.lt.ne, hdr, hidx_diff, add_comm]

/-- Exact Hamming distance $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_\ell\}},
\bm x'_{[n]\setminus\{i_1\}}) = (\tau - \ell) + 1$ for $\ell < \tau$. -/
theorem rem_dst_subseq_i1 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') {ℓ : Fin m}
    (hℓ : ℓ.val < τ.val) :
    hammingDist (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x' i₁) = (τ.val - ℓ.val) + 1 := by
  have hjτ := hs.end_eq_i1_left
  have hτ1 := hs.tau_succ_lt_left
  obtain ⟨hmono, _⟩ := isRunEndpoints_iff_range.mp hs.isRunEndpoints_left
  rw [← hs.swap.deleteAt_second]
  have h := hammingDist_deleteAt_self_of_mem_run hs.isRunEndpoints_left
    (r₁ := ℓ) (r₂ := ⟨τ.val + 1, hτ1⟩) (p₁ := j ℓ) (p₂ := i₂)
    (fun hr ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) le_rfl
    (fun _ ↦ by change j τ < i₂; rw [hjτ]; exact hs.swap.lt) (hs.i2_le_succ_left hτ1)
  rw [h]; dsimp; omega

/-- Exact Hamming distance $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_\ell\}},
\bm x'_{[n]\setminus\{i_2\}}) = \tau - \ell$ for $\ell < \tau$. -/
theorem rem_dst_subseq_i2 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') {ℓ : Fin m}
    (hℓ : ℓ.val < τ.val) :
    hammingDist (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x' i₂) = τ.val - ℓ.val := by
  have hjτ := hs.end_eq_i1_left
  obtain ⟨hmono, _⟩ := isRunEndpoints_iff_range.mp hs.isRunEndpoints_left
  rw [← hs.swap.deleteAt_first]
  have h := hammingDist_deleteAt_self_of_mem_run hs.isRunEndpoints_left
    (r₁ := ℓ) (r₂ := τ) (p₁ := j ℓ) (p₂ := i₁)
    (fun hr ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) le_rfl
    hs.prev_lt_left (by rw [hjτ])
  rw [h]; omega

/-- Exact Hamming distance $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_\ell\}},
\bm x'_{[n]\setminus\{j'_{\ell'}\}}) = (\tau - 1 - \ell) + 2 + (\ell' - (\tau' + 2))$ for
$\ell < \tau$ and $\ell' \ge \tau' + 2$. -/
theorem rem_dst_subseq_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} {ℓ' : Fin m'} (hℓ : ℓ.val < τ.val) (hℓ' : τ'.val + 2 ≤ ℓ'.val) :
    hammingDist (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x' (j' ℓ')) =
      (τ.val - 1 - ℓ.val) + 2 + (ℓ'.val - (τ'.val + 2)) := by
  have hjτ := hs.end_eq_i1_left
  have hj'τ' := hs.end_eq_i1_right
  have hτ'1 := hs.tau_succ_lt_right
  have hi₂_le' := hs.i2_le_succ_right hτ'1
  have hconsec := hs.swap.consec
  obtain ⟨heq_lt, _, ⟨hb_xp, _⟩, heq_gt, _⟩ := form_x_xp_1 hs
  obtain ⟨hmono, _⟩ := isRunEndpoints_iff_range.mp hs.isRunEndpoints_left
  obtain ⟨hmono', _⟩ := isRunEndpoints_iff_range.mp hs.isRunEndpoints_right
  have hjℓ_lt : j ℓ < i₁ := by rw [← hjτ]; exact hmono (Fin.mk_lt_mk.mpr hℓ)
  have hi₂_lt : i₂ < j' ℓ' :=
    lt_of_le_of_lt hi₂_le' (hmono' (Fin.mk_lt_mk.mpr (by omega)))
  have hjℓ_le_j' : j ℓ ≤ j' ℓ' := le_of_lt (lt_trans hjℓ_lt (lt_trans hs.swap.lt hi₂_lt))
  rw [hammingDist_deleteAt_of_le x x' hjℓ_le_j']
  have hsdiff : (diffSupp x x' \ Finset.Icc (j ℓ) (j' ℓ')).card = 0 := by
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, hs.swap.diffSupp_eq]
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Finset.mem_Icc.mpr ⟨le_of_lt hjℓ_lt, le_of_lt (lt_trans hs.swap.lt hi₂_lt)⟩
    · rw [Finset.mem_singleton.mp hp']
      exact Finset.mem_Icc.mpr ⟨le_of_lt (lt_trans hjℓ_lt hs.swap.lt), le_of_lt hi₂_lt⟩
  rw [hsdiff, zero_add,
    deltaRight_split x x' (le_of_lt hjℓ_lt) (le_of_lt (lt_trans hs.swap.lt hi₂_lt)),
    deltaRight_split x x' (le_of_lt hs.swap.lt) (le_of_lt hi₂_lt)]
  have hd1 : deltaRight x x' (j ℓ) i₁ = τ.val - ℓ.val := by
    have heq : deltaRight x x' (j ℓ) i₁ = deltaRight x x (j ℓ) i₁ := by
      rw [deltaRight_def, deltaRight_def]; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun _ ↦ and_congr_right fun hk ↦ by
        rw [heq_lt ⟨k.val, by omega⟩ (by dsimp; exact hk)]
    have hself := hammingDist_deleteAt_self_of_mem_run hs.isRunEndpoints_left
      (r₁ := ℓ) (r₂ := τ) (p₁ := j ℓ) (p₂ := i₁)
      (fun hr ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) le_rfl hs.prev_lt_left (by rw [hjτ])
    rw [hammingDist_deleteAt_of_le x x (le_of_lt hjℓ_lt), diffSupp_self, Finset.empty_sdiff,
      Finset.card_empty, zero_add] at hself
    rw [heq, hself]; omega
  have hd2 : deltaRight x x' i₁ i₂ = 0 := by
    have hi₁_succ : i₁.val + 1 < n := by have := i₂.isLt; omega
    have hi₂_eq : i₂ = ⟨i₁.val + 1, hi₁_succ⟩ := Fin.ext hconsec
    rw [hi₂_eq, deltaRight_step x x' i₁ hi₁_succ, ← hi₂_eq,
      ite_eq_right_iff.mpr fun h ↦ absurd hb_xp h]
  have hd3 : deltaRight x x' i₂ (j' ℓ') = ℓ'.val - (τ'.val + 1) := by
    have heq : deltaRight x x' i₂ (j' ℓ') = deltaRight x' x' i₂ (j' ℓ') := by
      rw [deltaRight_def, deltaRight_def]; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hk1 ↦ and_congr_right fun _ ↦ by
        rw [heq_gt ⟨k.val + 1, by omega⟩ (by dsimp; omega)]
    have hself := hammingDist_deleteAt_self_of_mem_run hs.isRunEndpoints_right
      (r₁ := ⟨τ'.val + 1, hτ'1⟩) (r₂ := ℓ') (p₁ := i₂) (p₂ := j' ℓ')
      (fun _ ↦ by change j' τ' < i₂; rw [hj'τ']; exact hs.swap.lt) hi₂_le'
      (fun hr ↦ hmono' (Fin.mk_lt_mk.mpr (by omega))) le_rfl
    rw [hammingDist_deleteAt_of_le x' x' (le_of_lt hi₂_lt), diffSupp_self, Finset.empty_sdiff,
      Finset.card_empty, zero_add] at hself
    rw [heq, hself]; dsimp; omega
  rw [hd1, hd2, hd3]; omega

/-- Symmetric right-side Hamming distance $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_\ell\}},
\bm x'_{[n]\setminus\{j_{\ell'}\}}) = |\ell' - \ell| + 2$ for $\ell, \ell' \ge \tau + 2$
via word reversal. -/
theorem rem_dst_subseq_right_same (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') {ℓ ℓ' : Fin m}
    (hℓ : τ.val + 2 ≤ ℓ.val) (hℓ' : τ.val + 2 ≤ ℓ'.val) :
    hammingDist (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x' (j ℓ')) =
      ((ℓ'.val : ℤ) - (ℓ.val : ℤ)).natAbs + 2 := by
  have hℓ_r : ℓ.rev.val < (⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ : Fin m).val := by
    rw [Fin.val_rev]; dsimp; omega
  have hℓ'_r :
      ℓ'.rev.val < (⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ : Fin m).val := by
    rw [Fin.val_rev]; dsimp; omega
  have h := rem_dst_subseq_left hs.rev hℓ_r hℓ'_r
  rw [deleteAt_revWord_revRunEnd, hs.deleteAt_revWord_xp_of_ge hℓ', hammingDist_revWord] at h
  rw [h, Fin.val_rev, Fin.val_rev]
  have := ℓ.isLt; have := ℓ'.isLt; omega

/-- Symmetric right-side Hamming distance $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_\ell\}},
\bm x'_{[n]\setminus\{i_2+1\}}) = (\ell - (\tau + 1)) + 2$ for $\ell \ge \tau + 2$ when
$\sigma_2 > 0$. -/
theorem rem_dst_subseq_right_step (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₂ : 0 < sigma2 j τ) {ℓ : Fin m} (hℓ : τ.val + 2 ≤ ℓ.val) :
    hammingDist (TauCeti.deleteAt x (j ℓ))
        (TauCeti.deleteAt x' ⟨i₂.val + 1, hs.i2_succ_lt (by have := ℓ.isLt; omega)⟩) =
      (ℓ.val - (τ.val + 1)) + 2 := by
  have hτ2 : τ.val + 2 < m := by have := ℓ.isLt; omega
  have hτ1 := hs.tau_succ_lt_left
  have hs2_eq := (eq_seqx_form hs).2.1
  have hcxp_b := (form_x_xp_2 hs).2.1
  obtain ⟨hmono, hend, _, _⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  let τ_r : Fin m := ⟨m - 2 - τ.val, by omega⟩
  have hσ₁_r : 0 < sigma1 (revRunEnd hs.isRunEndpoints_left) τ_r := by rwa [hs.sigma1_rev_left]
  have hℓ_r : ℓ.rev.val < τ_r.val := by rw [Fin.val_rev]; dsimp [τ_r]; omega
  have h := rem_dst_subseq_step hs.rev hσ₁_r hℓ_r
  rw [deleteAt_revWord_revRunEnd] at h
  have hstep_eq :
      (⟨(revRunEnd hs.isRunEndpoints_left ⟨τ_r.val - 1, by omega⟩).val + 1,
          hs.rev.prev_succ_lt (by omega)⟩ : Fin n) = (j ⟨τ.val + 1, hτ1⟩).rev := by
    rcases hend with ⟨rfl, _⟩ | ⟨_, hlast⟩
    · exact Fin.elim0 i₁
    · have hlt_r : (⟨τ_r.val - 1, by omega⟩ : Fin m).val + 1 < m := by dsimp [τ_r]; omega
      ext; simp only [Fin.val_rev]
      rw [val_revRunEnd_of_lt hs.isRunEndpoints_left hlt_r]
      have hidx : (⟨m - 2 - (⟨τ_r.val - 1, by omega⟩ : Fin m).val, by omega⟩ : Fin m) =
          ⟨τ.val + 1, hτ1⟩ := Fin.ext (by dsimp [τ_r]; omega)
      rw [hidx]
      have hlt_last : (j ⟨τ.val + 1, hτ1⟩).val < (j ⟨m - 1, by omega⟩).val :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      omega
  rw [hstep_eq, deleteAt_revWord, hammingDist_revWord] at h
  have hdel_xp : TauCeti.deleteAt x' ⟨i₂.val + 1, hs.i2_succ_lt hτ2⟩ =
      TauCeti.deleteAt x' (j ⟨τ.val + 1, hτ1⟩) := by
    have hle : (⟨i₂.val + 1, hs.i2_succ_lt hτ2⟩ : Fin n) ≤ j ⟨τ.val + 1, hτ1⟩ :=
      Fin.le_iff_val_le_val.mpr (by dsimp; omega)
    refine deleteAt_eq_of_const_on_Icc hle fun k hk1 hk2 ↦ ?_
    have hk_gt : i₂.val < k.val := lt_of_lt_of_le (Fin.lt_def.mpr (Nat.lt_succ_self _)) hk1
    exact (hcxp_b k hk_gt (by have : k.val ≤ (j ⟨τ.val + 1, hτ1⟩).val := hk2; omega)).2.trans
      (hcxp_b ⟨i₂.val + 1, hs.i2_succ_lt hτ2⟩ (Nat.lt_succ_self _) (by dsimp; omega)).2.symm
  rw [hdel_xp, h, Fin.val_rev]
  dsimp [τ_r]; omega

/-- Symmetric right-side Hamming distance $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_\ell\}},
\bm x'_{[n]\setminus\{i_1\}}) = \ell - (\tau + 1)$ for $\ell \ge \tau + 2$. -/
theorem rem_dst_subseq_right_i1 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') {ℓ : Fin m}
    (hℓ : τ.val + 2 ≤ ℓ.val) :
    hammingDist (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x' i₁) = ℓ.val - (τ.val + 1) := by
  have hℓ_r : ℓ.rev.val < (⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ : Fin m).val := by
    rw [Fin.val_rev]; dsimp; omega
  have h := rem_dst_subseq_i2 hs.rev hℓ_r
  rw [deleteAt_revWord_revRunEnd, deleteAt_revWord, hammingDist_revWord, Fin.val_rev] at h
  rw [h]; dsimp; have := ℓ.isLt; omega

/-- Symmetric right-side Hamming distance $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_\ell\}},
\bm x'_{[n]\setminus\{i_2\}}) = \ell - \tau$ for $\ell \ge \tau + 2$. -/
theorem rem_dst_subseq_right_i2 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') {ℓ : Fin m}
    (hℓ : τ.val + 2 ≤ ℓ.val) :
    hammingDist (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x' i₂) = ℓ.val - τ.val := by
  have hℓ_r : ℓ.rev.val < (⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ : Fin m).val := by
    rw [Fin.val_rev]; dsimp; omega
  have h := rem_dst_subseq_i1 hs.rev hℓ_r
  rw [deleteAt_revWord_revRunEnd, deleteAt_revWord, hammingDist_revWord, Fin.val_rev] at h
  rw [h]; dsimp; have := ℓ.isLt; omega

/-- Symmetric right-side cross Hamming distance $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_\ell\}},
\bm x'_{[n]\setminus\{j'_{\ell'}\}}) = (\ell - (\tau + 2)) + 2 + (\tau' - 1 - \ell')$ for
$\ell \ge \tau + 2$ and $\ell' < \tau'$ via word reversal. -/
theorem rem_dst_subseq_right_cross (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} {ℓ' : Fin m'} (hℓ : τ.val + 2 ≤ ℓ.val) (hℓ' : ℓ'.val < τ'.val) :
    hammingDist (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x' (j' ℓ')) =
      (ℓ.val - (τ.val + 2)) + 2 + (τ'.val - 1 - ℓ'.val) := by
  have hℓ_r : ℓ.rev.val < (⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ : Fin m).val := by
    rw [Fin.val_rev]; dsimp; omega
  have hℓ'_r : (⟨m' - 2 - τ'.val, by have := hs.tau_succ_lt_right; omega⟩ : Fin m').val + 2 ≤
      ℓ'.rev.val := by
    rw [Fin.val_rev]; dsimp; have := hs.tau_succ_lt_right; omega
  have h := rem_dst_subseq_right hs.rev hℓ_r hℓ'_r
  rw [deleteAt_revWord_revRunEnd, deleteAt_revWord_revRunEnd, hammingDist_revWord,
    Fin.val_rev, Fin.val_rev] at h
  rw [h]; dsimp; have := ℓ.isLt; have := hs.tau_succ_lt_right; omega

end

end Papers.arxiv_2601_07547
