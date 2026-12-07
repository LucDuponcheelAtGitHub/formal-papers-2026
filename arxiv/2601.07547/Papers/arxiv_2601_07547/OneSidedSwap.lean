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

public import Papers.arxiv_2601_07547.AdjacentSwap
public import Papers.arxiv_2601_07547.DeletionRuns

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Sided Cross-Deletion Equality Bounds (Section III.B)

Formalizes Section III.B (`\label{eq1-pf-main-thm}`, Eq. (12)) of Wentu Song, Kui Cai, and
Tony Q. S. Quek, *On the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution
Channel*, `arXiv:2601.07547v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07547.one_sided_form`,
  `Papers.arxiv_2601_07547.one_sided_deltaLeft_i1_i2`,
  `Papers.arxiv_2601_07547.one_sided_decomp`,
  `Papers.arxiv_2601_07547.one_sided_eSingle_i1`,
  `Papers.arxiv_2601_07547.one_sided_eSingle_i2_dist`,
  `Papers.arxiv_2601_07547.one_sided_eSingle_i2_card`,
  `Papers.arxiv_2601_07547.one_sided_left_subset`,
  `Papers.arxiv_2601_07547.one_sided_right_subset`,
  `Papers.arxiv_2601_07547.one_sided_card_le_xi`,
  `Papers.arxiv_2601_07547.eq1_pf_main_thm`:
  structural characterization, run decomposition, $\xi$-volume upper bound, and quadratic bound
  for $|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')|$ in the one-sided cross-deletion equality case.

## Source correspondence

* Section III.B (lines 1403–1506), Eq. (12): `one_sided_form`, `one_sided_deltaLeft_i1_i2`,
  `one_sided_decomp`, `one_sided_eSingle_i1`, `one_sided_eSingle_i2_dist`,
  `one_sided_eSingle_i2_card`, `one_sided_left_subset`, `one_sided_right_subset`,
  `one_sided_card_le_xi`, `eq1_pf_main_thm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Common Cardinality and Quadratic-Comparison Helpers -/

private lemma two_le_q_of_pos_hammingDist {n q : ℕ} {x x' : Fin n → Fin q}
    (h : 0 < hammingDist x x') : 2 ≤ q := by
  by_contra hlt
  have heq : x = x' := funext fun k ↦
    Fin.ext (by have := (x k).isLt; have := (x' k).isLt; omega)
  rw [heq, hammingDist_self] at h; omega

private lemma card_delSubBallInter_le_pow {n q : ℕ} (x x' : Fin n → Fin q) :
    (delSubBallInter 1 2 x x').card ≤ q ^ (n - 1) := by
  simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ (delSubBallInter 1 2 x x')

private lemma eSingleS_two_eq_eSingle {n q : ℕ} (x x' : Fin n → Fin q) (p : Fin n) :
    eSingleS 2 x x' p = eSingle x x' p := by ext v; simp

private lemma runIndex_eq_of_mem_run {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {r : Fin m} {p : Fin n}
    (hlo : ∀ hr : 0 < r.val, j ⟨r.val - 1, by omega⟩ < p) (hhi : p ≤ j r) :
    runIndex x p = r.val := by
  obtain ⟨s, hs_eq, hs_lo, hs_hi⟩ := hj.mem_run_of_runIndex p
  have hmono := (isRunEndpoints_def x j ▸ hj).1
  have hsr : s = r := by
    rcases lt_trichotomy s.val r.val with hlt | heq | hgt
    · have hle : s ≤ ⟨r.val - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      exact absurd (lt_of_le_of_lt (hmono.monotone hle) (hlo (by omega))) (not_lt_of_ge hs_hi)
    · exact Fin.ext heq
    · have hle : r ≤ ⟨s.val - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      exact absurd (lt_of_le_of_lt (hmono.monotone hle) (hs_lo (by omega))) (not_lt_of_ge hhi)
  rw [← hs_eq, hsr]

private lemma dist_le_four_of_mem_ePair {n q : ℕ} {x x' : Fin n → Fin q} {a b : Fin n}
    {v : Fin (n - 1) → Fin q} (hv : v ∈ ePair x x' a b) :
    hammingDist (TauCeti.deleteAt x a) (TauCeti.deleteAt x' b) ≤ 4 := by
  by_contra hgt; push Not at hgt
  rw [ePair_def, subBallInter_eq_empty_of_gt rfl hgt] at hv; simp at hv

private lemma card_biUnion_filter_le {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → Finset β) (B : ℕ) (hB : ∀ a ∈ S, (f a).card ≤ B) :
    (S.biUnion f).card ≤ S.card * B :=
  le_trans Finset.card_biUnion_le
    (le_trans (Finset.sum_le_sum hB) (by rw [Finset.sum_const, smul_eq_mul]))

private lemma deleteAt_eq_runEnd_of_mem {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {r : Fin m} {p : Fin n}
    (hlo : ∀ h : 0 < r.val, j ⟨r.val - 1, by omega⟩ < p) (hhi : p ≤ j r) :
    TauCeti.deleteAt x p = TauCeti.deleteAt x (j r) :=
  deleteAt_eq_of_const_on_Icc hhi fun k hk1 hk2 ↦
    (isRunEndpoints_def x j ▸ hj).2.2.1 r k p (fun h ↦ lt_of_lt_of_le (hlo h) hk1) hk2 hlo hhi

private lemma deleteAt_xp_eq_runEnd_of_mem {n q m : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} (hj : IsRunEndpoints x j) {r : Fin m} {p : Fin n}
    (hlo : ∀ h : 0 < r.val, j ⟨r.val - 1, by omega⟩ < p) (hhi : p ≤ j r)
    (heq : ∀ k : Fin n, p ≤ k → k ≤ j r → x k = x' k) :
    TauCeti.deleteAt x' p = TauCeti.deleteAt x' (j r) :=
  deleteAt_eq_of_const_on_Icc hhi fun k hk1 hk2 ↦ by
    rw [← heq k hk1 hk2, ← heq p le_rfl hhi]
    exact (isRunEndpoints_def x j ▸ hj).2.2.1 r k p
      (fun h ↦ lt_of_lt_of_le (hlo h) hk1) hk2 hlo hhi

private lemma card_ePair_le_xi_three_two {n q : ℕ} (hq : 2 ≤ q)
    {x x' : Fin n → Fin q} {a b : Fin n}
    (hd : 3 ≤ hammingDist (TauCeti.deleteAt x a) (TauCeti.deleteAt x' b)) :
    (ePair x x' a b).card ≤ xi q (n - 1) 3 2 := by
  set d' := hammingDist (TauCeti.deleteAt x a) (TauCeti.deleteAt x' b)
  rcases Nat.lt_trichotomy d' 4 with h3 | h4 | h5
  · rw [ePair_def, card_subBallInter_eq_xi 2 (show d' = 3 by omega) (by omega)]
  · rw [ePair_def, card_subBallInter_eq_xi 2 h4 (by omega)]
    exact xi_four_two_le_xi_three_two hq _
  · rw [ePair_def, lem_sub_int_size_of_gt rfl h5]; exact Nat.zero_le _

private lemma card_ePair_le_xi_two_two {n q : ℕ} (hq : 2 ≤ q) (hn : 4 ≤ n)
    {x x' : Fin n → Fin q} {a b : Fin n}
    (hd : 2 ≤ hammingDist (TauCeti.deleteAt x a) (TauCeti.deleteAt x' b)) :
    (ePair x x' a b).card ≤ xi q (n - 1) 2 2 := by
  rcases eq_or_lt_of_le hd with h2 | h3
  · rw [ePair_def, card_subBallInter_eq_xi 2 h2.symm (by omega)]
  · exact le_trans (card_ePair_le_xi_three_two hq h3) (xi_three_two_le_xi_two_two hq hn)

private lemma card_ePair_le_xi_one_two {n q : ℕ} (hq : 2 ≤ q) (hn : 4 ≤ n)
    {x x' : Fin n → Fin q} {a b : Fin n}
    (hd : 1 ≤ hammingDist (TauCeti.deleteAt x a) (TauCeti.deleteAt x' b)) :
    (ePair x x' a b).card ≤ xi q (n - 1) 1 2 := by
  rcases eq_or_lt_of_le hd with h1 | h2
  · rw [ePair_def, card_subBallInter_eq_xi 2 h1.symm (by omega)]
  · exact le_trans (card_ePair_le_xi_two_two hq hn h2) (xi_two_two_le_xi_one_two hq (by omega))

private lemma final_bound_from_quad {q : ℕ} (hq : 2 ≤ q) (A B C0 : ℤ) (hA : 1 ≤ A)
    (P : ℕ → ℕ → Prop) (hle4 : ∀ n : ℕ, n < 4 → ∀ v : ℕ, P n v → v ≤ q ^ 2)
    (hge4 : ∀ n : ℕ, 4 ≤ n → ∀ v : ℕ, P n v →
      2 * (v : ℤ) ≤ 2 * (((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
        (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ)) -
        (A * (n : ℤ) ^ 2 + B * (n : ℤ) + C0)) :
    ∃ C : ℤ, ∀ n : ℕ, ∀ v : ℕ, P n v →
      (v : ℤ) ≤ ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
        (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C := by
  let C_hi : ℤ := max 0 (B ^ 2 - C0)
  let C_lo : ℤ := (q : ℤ) ^ 2 + 3 * (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5)
  refine ⟨max C_hi C_lo, fun n v hv ↦ ?_⟩
  by_cases hn : 4 ≤ n
  · have h2 := hge4 n hn v hv
    have hmul : 0 ≤ 4 * A * (A * (n : ℤ) ^ 2 + B * (n : ℤ) + B ^ 2) := by
      have h1 : 0 ≤ (2 * A * (n : ℤ) + B) ^ 2 := sq_nonneg _
      have h2' : 0 ≤ (4 * A - 1) * B ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
      linarith [show 4 * A * (A * (n : ℤ) ^ 2 + B * (n : ℤ) + B ^ 2) =
        (2 * A * (n : ℤ) + B) ^ 2 + (4 * A - 1) * B ^ 2 by ring]
    have hq0 : 0 ≤ A * (n : ℤ) ^ 2 + B * (n : ℤ) + B ^ 2 := by
      by_contra! h
      have := mul_neg_of_pos_of_neg (by omega : 0 < 4 * A) h; linarith
    have hc0 : 0 ≤ C_hi := le_max_left _ _
    have hcb : B ^ 2 - C0 ≤ C_hi := le_max_right _ _
    have hchi : C_hi ≤ max C_hi C_lo := le_max_left _ _; linarith
  · have hv_le : (v : ℤ) ≤ (q : ℤ) ^ 2 := by exact_mod_cast hle4 n (by omega) v hv
    have hq2 : (2 : ℤ) ≤ (q : ℤ) := by omega
    have h1 : 0 ≤ ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    have hn3 : (n : ℤ) ≤ 3 := by omega
    have hpos : 0 ≤ 3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5 := by nlinarith
    have h2 : (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) ≤
        3 * (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) := by nlinarith
    have hclo : C_lo ≤ max C_hi C_lo := le_max_right _ _
    dsimp only [C_lo] at hclo; linarith

/-! ### Section III.B: One-Sided Cross-Deletion Equality -/

/-- Structural form of $(\bm x, \bm x')$ when $\mathrm{supp}(\bm x - \bm x') = \{i_1, i_2\}$
with $i_1 < i_2$ and $\bm x_{[n]\setminus\{i_1\}} = \bm x'_{[n]\setminus\{i_2\}}$. -/
theorem one_sided_form {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂) :
    (∀ k : Fin n, k < i₁ → x k = x' k) ∧ (∀ k : Fin n, i₂ < k → x k = x' k) ∧
      (∀ k : Fin n, i₁ < k → k ≤ i₂ → x k = x' i₁) ∧
      (∀ k : Fin n, i₁ ≤ k → k < i₂ → x' k = x' i₁) ∧
      x i₁ ≠ x' i₁ ∧ x' i₁ ≠ x' i₂ ∧
      (TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁ → i₂.val = i₁.val + 1 → x i₁ ≠ x' i₂) := by
  have hi2_n := i₂.isLt; have hi1_n := i₁.isLt; have hi12_v : i₁.val < i₂.val := hi12
  have hout : ∀ k : Fin n, k ≠ i₁ → k ≠ i₂ → x k = x' k := fun k h1 h2 ↦
    notMem_diffSupp.mp (by rw [hS]; simp [h1, h2])
  have hstep : ∀ {k : ℕ} (hk1 : i₁.val ≤ k) (hk2 : k < i₂.val),
      x ⟨k + 1, by omega⟩ = x' ⟨k, by omega⟩ := fun {k} hk1 hk2 ↦ by
    have h := congrFun hd1 ⟨k, by omega⟩
    rwa [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply,
      show Fin.deleteIdx i₁ ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ from
        Fin.ext (Fin.deleteIdx_of_ge hk1),
      show Fin.deleteIdx i₂ ⟨k, by omega⟩ = ⟨k, by omega⟩ from
        Fin.ext (Fin.deleteIdx_of_lt hk2)] at h
  have hxp_const : ∀ t : ℕ, ∀ (ht : t < i₂.val) (hle : i₁.val ≤ t),
      x' ⟨t, by omega⟩ = x' i₁ := by
    intro t
    induction t with
    | zero =>
      intro ht hle
      have hi1_0 : i₁ = ⟨0, i₁.pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hle)
      rw [hi1_0]
    | succ t ih =>
      intro ht hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [show (⟨t + 1, by omega⟩ : Fin n) = i₁ from Fin.ext heq.symm]
      · exact (hout ⟨t + 1, by omega⟩ (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega)))
          (Fin.ne_of_lt (Fin.lt_def.mpr ht))).symm.trans
          ((hstep (by omega) (by omega)).trans (ih (by omega) (by omega)))
  have hxp_c : ∀ k : Fin n, i₁ ≤ k → k < i₂ → x' k = x' i₁ :=
    fun k hk1 hk2 ↦ hxp_const k.val hk2 hk1
  have hx_c : ∀ k : Fin n, i₁ < k → k ≤ i₂ → x k = x' i₁ := fun k hk1 hk2 ↦ by
    have hk1_v : i₁.val < k.val := hk1; have hk2_v : k.val ≤ i₂.val := hk2
    have hk_n := k.isLt
    have hst := hstep (k := k.val - 1) (by omega) (by omega)
    rw [show (⟨(k.val - 1) + 1, by omega⟩ : Fin n) = k from
      Fin.ext (Nat.sub_add_cancel (by omega))] at hst
    exact hst.trans (hxp_const (k.val - 1) (by omega) (by omega))
  have hab : x i₁ ≠ x' i₁ := mem_diffSupp.mp (hS ▸ by simp)
  have hbc : x' i₁ ≠ x' i₂ := by
    have := mem_diffSupp.mp (hS ▸ by simp : i₂ ∈ diffSupp x x'); rwa [← hx_c i₂ hi12 le_rfl]
  refine ⟨fun k hk ↦ hout k hk.ne (lt_trans hk hi12).ne,
    fun k hk ↦ hout k (lt_trans hi12 hk).ne.symm hk.ne.symm, hx_c, hxp_c, hab, hbc, ?_⟩
  intro hd2 hconsec heq_ac; apply hd2; funext r; have hr_n := r.isLt
  rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]
  rcases lt_trichotomy r.val i₁.val with hlt | heq | hgt
  · rw [show Fin.deleteIdx i₂ r = ⟨r.val, by omega⟩ from Fin.ext (Fin.deleteIdx_of_lt (by omega)),
      show Fin.deleteIdx i₁ r = ⟨r.val, by omega⟩ from Fin.ext (Fin.deleteIdx_of_lt hlt)]
    exact hout ⟨r.val, by omega⟩ (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega)))
      (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega)))
  · rw [show Fin.deleteIdx i₂ r = i₁ from Fin.ext ((Fin.deleteIdx_of_lt (by omega)).trans heq),
      show Fin.deleteIdx i₁ r = i₂ from Fin.ext ((Fin.deleteIdx_of_ge (by omega)).trans
        (by omega)), heq_ac]
  · rw [show Fin.deleteIdx i₂ r = ⟨r.val + 1, by omega⟩ from
        Fin.ext (Fin.deleteIdx_of_ge (by omega)),
      show Fin.deleteIdx i₁ r = ⟨r.val + 1, by omega⟩ from
        Fin.ext (Fin.deleteIdx_of_ge (by omega))]
    exact hout ⟨r.val + 1, by omega⟩ (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega)))
      (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega)))

/-- Exact evaluation of $\Delta'_{[i_1, i_2]}$ in the one-sided cross-deletion equality case. -/
theorem one_sided_deltaLeft_i1_i2 {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂)
    (hd2 : TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁) :
    1 ≤ deltaLeft x x' i₁ i₂ ∧ deltaLeft x x' i₁ i₂ ≤ 2 ∧
      (i₂.val = i₁.val + 1 → deltaLeft x x' i₁ i₂ = 1) ∧
      (i₁.val + 1 < i₂.val → deltaLeft x x' i₁ i₂ = 2) := by
  obtain ⟨_, _, hx_c, hxp_c, _, _, hac⟩ := one_sided_form hS hi12 hd1
  have hi2_n := i₂.isLt; have hi12_v : i₁.val < i₂.val := hi12
  have hc1 : i₂.val = i₁.val + 1 → deltaLeft x x' i₁ i₂ = 1 := fun hconsec ↦ by
    rw [deltaLeft_def]
    let k₀ : Fin (n - 1) := ⟨i₁.val, by omega⟩
    have hf : Finset.univ.filter (fun k : Fin (n - 1) ↦ i₁.val ≤ k.val ∧ k.val < i₂.val ∧
        x ⟨k.val, by omega⟩ ≠ x' ⟨k.val + 1, by omega⟩) = {k₀} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨h1, h2, _⟩ ↦ Fin.ext (by dsimp [k₀]; omega), fun h ↦ ?_⟩; subst h
      exact ⟨le_rfl, by dsimp [k₀]; omega, by
        rw [show (⟨k₀.val, by omega⟩ : Fin n) = i₁ from rfl,
          show (⟨k₀.val + 1, by omega⟩ : Fin n) = i₂ from Fin.ext hconsec.symm]
        exact hac hd2 hconsec⟩
    rw [hf, Finset.card_singleton]
  have hc2 : i₁.val + 1 < i₂.val → deltaLeft x x' i₁ i₂ = 2 := fun hgt ↦ by
    rw [deltaLeft_def]
    let k₁ : Fin (n - 1) := ⟨i₁.val, by omega⟩
    let k₂ : Fin (n - 1) := ⟨i₂.val - 1, by omega⟩
    have hne : k₁ ≠ k₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
    have hf : Finset.univ.filter (fun k : Fin (n - 1) ↦ i₁.val ≤ k.val ∧ k.val < i₂.val ∧
        x ⟨k.val, by omega⟩ ≠ x' ⟨k.val + 1, by omega⟩) = {k₁, k₂} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2, hne_x⟩; have hk_n := k.isLt
        by_cases hk1 : k.val = i₁.val
        · exact Or.inl (Fin.ext hk1)
        · by_cases hk2 : k.val = i₂.val - 1
          · exact Or.inr (Fin.ext hk2)
          · exact absurd ((hx_c ⟨k.val, by omega⟩ (Fin.lt_def.mpr (show i₁.val < k.val by omega))
              (Fin.le_iff_val_le_val.mpr (show k.val ≤ i₂.val by omega))).trans
              ((hxp_c ⟨k.val + 1, by omega⟩ (Fin.le_iff_val_le_val.mpr (show i₁.val ≤ k.val + 1
                by omega)) (Fin.lt_def.mpr (show k.val + 1 < i₂.val by omega))).symm)) hne_x
      · rintro (rfl | rfl)
        · refine ⟨le_rfl, by dsimp [k₁]; omega, ?_⟩
          have hk1v : k₁.val = i₁.val := rfl
          have hxp := hxp_c ⟨k₁.val + 1, by omega⟩
            (Fin.le_iff_val_le_val.mpr (show i₁.val ≤ k₁.val + 1 by omega))
            (Fin.lt_def.mpr (show k₁.val + 1 < i₂.val by omega))
          change x i₁ ≠ x' ⟨k₁.val + 1, by omega⟩; rwa [hxp]
        · refine ⟨by dsimp [k₂]; omega, by dsimp [k₂]; omega, ?_⟩
          have hk2v : k₂.val = i₂.val - 1 := rfl
          have hx := hx_c ⟨k₂.val, by omega⟩ (Fin.lt_def.mpr (show i₁.val < k₂.val by omega))
            (Fin.le_iff_val_le_val.mpr (show k₂.val ≤ i₂.val by omega))
          have h2 : (⟨k₂.val + 1, by omega⟩ : Fin n) = i₂ := Fin.ext (by dsimp [k₂]; omega)
          change x ⟨k₂.val, by omega⟩ ≠ x' ⟨k₂.val + 1, by omega⟩; rwa [hx, h2]
    rw [hf, Finset.card_pair hne]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi12_v) with heq | hgt
  · have := hc1 heq.symm; exact ⟨by omega, by omega, hc1, fun h ↦ absurd heq.symm (by omega)⟩
  · have := hc2 hgt; exact ⟨by omega, by omega, fun h ↦ absurd h (by omega), hc2⟩

private lemma one_sided_runEndpoints {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂) :
    let τ : Fin m := ⟨runIndex x i₁, (runIndex_lt_numRuns x i₁).trans_eq hj.card_eq_numRuns.symm⟩
    let τ' : Fin m' :=
      ⟨runIndex x' i₁, (runIndex_lt_numRuns x' i₁).trans_eq hj'.card_eq_numRuns.symm⟩
    j τ = i₁ ∧ τ.val + 1 < m ∧ (∀ h : τ.val + 1 < m, i₂ ≤ j ⟨τ.val + 1, h⟩) ∧
      j' τ' = ⟨i₂.val - 1, by have := i₂.isLt; omega⟩ ∧ τ'.val + 1 < m' ∧
      (∀ h : τ'.val + 1 < m', i₂ ≤ j' ⟨τ'.val + 1, h⟩) ∧
      (∀ h : τ.val + 1 < m, TauCeti.deleteAt x (j ⟨τ.val + 1, h⟩) = TauCeti.deleteAt x i₂) ∧
      TauCeti.deleteAt x' (j' τ') = TauCeti.deleteAt x' i₁ ∧
      (∀ h : τ'.val + 1 < m',
        TauCeti.deleteAt x' (j' ⟨τ'.val + 1, h⟩) = TauCeti.deleteAt x' i₂) := by
  intro τ τ'
  have hi2_n := i₂.isLt; have hi12_v : i₁.val < i₂.val := hi12
  obtain ⟨_, _, hx_c, hxp_c, hab, hbc, _⟩ := one_sided_form hS hi12 hd1
  obtain ⟨hmono, hend, hconst, hsep⟩ := isRunEndpoints_def x j ▸ hj
  obtain ⟨hmono', hend', hconst', hsep'⟩ := isRunEndpoints_def x' j' ▸ hj'
  obtain ⟨τ0, hτ_eq, hτ_lo0, hτ_hi0⟩ := hj.mem_run_of_runIndex i₁
  have hτ_r : τ0 = τ := Fin.ext hτ_eq
  have hτ_lo : ∀ h : 0 < τ.val, j ⟨τ.val - 1, by omega⟩ < i₁ := hτ_r ▸ hτ_lo0
  have hτ_hi : i₁ ≤ j τ := hτ_r ▸ hτ_hi0
  obtain ⟨τ'0, hτ'_eq, hτ'_lo0, hτ'_hi0⟩ := hj'.mem_run_of_runIndex i₁
  have hτ'_r : τ'0 = τ' := Fin.ext hτ'_eq
  have hτ'_lo : ∀ h : 0 < τ'.val, j' ⟨τ'.val - 1, by omega⟩ < i₁ := hτ'_r ▸ hτ'_lo0
  have hτ'_hi : i₁ ≤ j' τ' := hτ'_r ▸ hτ'_hi0
  have hjτ : j τ = i₁ := by
    by_contra hne
    have hlt : i₁ < j τ := lt_of_le_of_ne hτ_hi (Ne.symm hne)
    have hlt_v : i₁.val < (j τ).val := hlt
    exact hab ((hconst τ i₁ ⟨i₁.val + 1, by omega⟩ hτ_lo hτ_hi
      (fun h ↦ lt_trans (hτ_lo h) (Fin.lt_def.mpr (Nat.lt_succ_self _)))
      (Fin.le_iff_val_le_val.mpr (by dsimp; omega))).trans
      (hx_c _ (Fin.lt_def.mpr (Nat.lt_succ_self _))
        (Fin.le_iff_val_le_val.mpr (by dsimp; omega))))
  have hτ1 : τ.val + 1 < m := by
    rcases hend with ⟨rfl, _⟩ | ⟨hm_pos, hlast⟩
    · exact Fin.elim0 i₁
    · by_contra hge
      have hτ_m := τ.isLt
      rw [show τ = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp [τ]; omega)] at hjτ
      have hjv := congrArg Fin.val hjτ; omega
  have hi2_le : ∀ h : τ.val + 1 < m, i₂ ≤ j ⟨τ.val + 1, h⟩ := fun h ↦ by
    by_contra hlt; push Not at hlt
    have hgt : j τ < j ⟨τ.val + 1, h⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    rw [hjτ] at hgt; have hj_v : (j ⟨τ.val + 1, h⟩).val < i₂.val := hlt
    have hj_n := (j ⟨τ.val + 1, h⟩).isLt
    exact hsep ⟨τ.val + 1, h⟩ (by omega) ((hx_c _ hgt hlt.le).trans (hx_c _
      (lt_trans hgt (Fin.lt_def.mpr (Nat.lt_succ_self _)))
      (Fin.le_iff_val_le_val.mpr (by dsimp; omega))).symm)
  let p_prev : Fin n := ⟨i₂.val - 1, by omega⟩
  have hp_v : p_prev.val = i₂.val - 1 := rfl
  have hj'τ' : j' τ' = p_prev := by
    rcases lt_trichotomy (j' τ') p_prev with hlt | heq | hgt
    · exfalso; have hlt_v : (j' τ').val < p_prev.val := hlt
      have hτ'_v : i₁.val ≤ (j' τ').val := hτ'_hi
      exact hsep' τ' (by omega) ((hxp_c (j' τ') hτ'_hi (Fin.lt_def.mpr (by omega))).trans
        (hxp_c ⟨(j' τ').val + 1, by omega⟩
          (Fin.le_iff_val_le_val.mpr (show i₁.val ≤ (j' τ').val + 1 by omega))
          (Fin.lt_def.mpr (show (j' τ').val + 1 < i₂.val by omega))).symm)
    · exact heq
    · exfalso
      have hp_lo : ∀ h : 0 < τ'.val, j' ⟨τ'.val - 1, by omega⟩ < p_prev := fun h ↦
        lt_of_lt_of_le (hτ'_lo h) (Fin.le_iff_val_le_val.mpr (by omega))
      have hgt_v : p_prev.val < (j' τ').val := hgt
      have hi2_le' : i₂ ≤ j' τ' := Fin.le_iff_val_le_val.mpr (by omega)
      have hc := hconst' τ' p_prev i₂ hp_lo hgt.le
        (fun h ↦ lt_of_lt_of_le (hτ'_lo h) hi12.le) hi2_le'
      exact hbc ((hxp_c p_prev (Fin.le_iff_val_le_val.mpr (show i₁.val ≤ p_prev.val by omega))
        (Fin.lt_def.mpr (show p_prev.val < i₂.val by omega))).symm.trans hc)
  have hτ'1 : τ'.val + 1 < m' := by
    rcases hend' with ⟨rfl, _⟩ | ⟨hm'_pos, hlast'⟩
    · exact Fin.elim0 i₁
    · by_contra hge
      have hτ'_m := τ'.isLt
      rw [show τ' = ⟨m' - 1, by omega⟩ from Fin.ext (by dsimp [τ']; omega)] at hj'τ'
      have hj'v := congrArg Fin.val hj'τ'; dsimp [p_prev] at hj'v; omega
  have hi2_le' : ∀ h : τ'.val + 1 < m', i₂ ≤ j' ⟨τ'.val + 1, h⟩ := fun h ↦ by
    have hlt : j' τ' < j' ⟨τ'.val + 1, h⟩ := hmono' (Fin.mk_lt_mk.mpr (Nat.lt_succ_self τ'.val))
    rw [hj'τ'] at hlt
    have hlt_v : p_prev.val < (j' ⟨τ'.val + 1, h⟩).val := hlt
    exact Fin.le_iff_val_le_val.mpr (by omega)
  have hj'τ'_lt : j' τ' < i₂ := by rw [hj'τ']; exact Fin.lt_def.mpr (by omega)
  exact ⟨hjτ, hτ1, hi2_le, hj'τ', hτ'1, hi2_le',
    fun h ↦ (deleteAt_eq_runEnd_of_mem hj (fun _ ↦ hjτ ▸ hi12) (hi2_le h)).symm,
    (deleteAt_eq_runEnd_of_mem hj' hτ'_lo hτ'_hi).symm,
    fun h ↦ (deleteAt_eq_runEnd_of_mem hj' (fun _ ↦ hj'τ'_lt) (hi2_le' h)).symm⟩

private lemma deltaRight_one_sided_i1_i2 {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂) : deltaRight x x' i₁ i₂ = 0 := by
  obtain ⟨_, _, hx_c, hxp_c, _⟩ := one_sided_form hS hi12 hd1
  rw [deltaRight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro k _ ⟨hk1, hk2, hne⟩; apply hne
  exact (hxp_c ⟨k.val, by omega⟩ (Fin.le_iff_val_le_val.mpr hk1) (Fin.lt_def.mpr hk2)).trans
    (hx_c ⟨k.val + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      (Fin.le_iff_val_le_val.mpr (by dsimp; omega))).symm

private lemma deltaRight_eq_self_left {n q : ℕ} {x x' : Fin n → Fin q} {a b : Fin n}
    (h : ∀ k : Fin n, a ≤ k → k < b → x k = x' k) :
    deltaRight x x' a b = deltaRight x x a b := by
  rw [deltaRight_def, deltaRight_def]; congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun ht1 ↦ and_congr_right fun ht2 ↦ by
    rw [h ⟨t.val, by omega⟩ (Fin.le_iff_val_le_val.mpr ht1) (Fin.lt_def.mpr ht2)]

private lemma deltaRight_eq_self_right {n q : ℕ} {x x' : Fin n → Fin q} {a b : Fin n}
    (h : ∀ k : Fin n, a < k → k ≤ b → x k = x' k) :
    deltaRight x x' a b = deltaRight x' x' a b := by
  rw [deltaRight_def, deltaRight_def]; congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun ht1 ↦ and_congr_right fun ht2 ↦ by
    rw [h ⟨t.val + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      (Fin.le_iff_val_le_val.mpr (by dsimp; omega))]

private lemma sdiff_pair_eq_empty {n : ℕ} {S : Finset (Fin n)} {i₁ i₂ a b : Fin n}
    (hS : S = {i₁, i₂}) (ha1 : a ≤ i₁) (hi12 : i₁ < i₂) (hi2b : i₂ ≤ b) :
    S \ Finset.Icc a b = ∅ := by
  rw [hS, Finset.sdiff_eq_empty_iff_subset]; intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · exact Finset.mem_Icc.mpr ⟨ha1, le_trans hi12.le hi2b⟩
  · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_Icc.mpr ⟨le_trans ha1 hi12.le, hi2b⟩

private lemma sdiff_pair_lt_i1 {n : ℕ} {S : Finset (Fin n)} {i₁ i₂ a b : Fin n}
    (hS : S = {i₁, i₂}) (hi12 : i₁ < i₂) (hb : b < i₁) : S \ Finset.Icc a b = {i₁, i₂} := by
  rw [hS, Finset.sdiff_eq_self_iff_disjoint]; refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
  have hp_le := (Finset.mem_Icc.mp hp2).2
  rcases Finset.mem_insert.mp hp1 with rfl | hp'
  · exact not_lt_of_ge hp_le hb
  · rw [Finset.mem_singleton.mp hp'] at hp_le; exact not_lt_of_ge hp_le (lt_trans hb hi12)

private lemma sdiff_pair_gt_i2 {n : ℕ} {S : Finset (Fin n)} {i₁ i₂ a b : Fin n}
    (hS : S = {i₁, i₂}) (hi12 : i₁ < i₂) (ha : i₂ < a) : S \ Finset.Icc a b = {i₁, i₂} := by
  rw [hS, Finset.sdiff_eq_self_iff_disjoint]; refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
  have ha_le := (Finset.mem_Icc.mp hp2).1
  rcases Finset.mem_insert.mp hp1 with rfl | hp'
  · exact not_lt_of_ge ha_le (lt_trans hi12 ha)
  · rw [Finset.mem_singleton.mp hp'] at ha_le; exact not_lt_of_ge ha_le ha

private lemma collapse_ePair_disjoint_range {n q m : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    {j : Fin m → Fin n} (hj : IsRunEndpoints x j) (hi12 : i₁ < i₂)
    (hS : diffSupp x x' = {i₁, i₂}) {i r : Fin m} (hne : i ≠ r)
    (hside : (∀ a : Fin m, a ≤ max i r → j a < i₁) ∨
      (∀ a : Fin m, min i r ≤ a → 0 < a.val ∧ i₂ ≤ j ⟨a.val - 1, by omega⟩))
    (hdist : hammingDist (TauCeti.deleteAt x (j i)) (TauCeti.deleteAt x' (j r)) =
      ((r.val : ℤ) - (i.val : ℤ)).natAbs + 2) :
    ePair x x' (j i) (j r) ⊆ ePair x x' (j i) (j i) ∪ ePair x x' (j r) (j r) := by
  by_cases hfar : 3 ≤ ((r.val : ℤ) - (i.val : ℤ)).natAbs
  · rw [ePair_def, subBallInter_eq_empty_of_gt rfl (by omega)]; exact Finset.empty_subset _
  · have hi12_v : i₁.val < i₂.val := hi12; have hi_m := i.isLt; have hr_m := r.isLt
    have hdisj : ∀ (lo hi : Fin m), lo = min i r → hi = max i r →
        ∀ p ∈ ({i₁, i₂} : Finset (Fin n)),
          ¬ ((if h : 0 < lo.val then (j ⟨lo.val - 1, by omega⟩).val + 1 else 0) ≤ p.val ∧
            p.val ≤ (j hi).val) := by
      intro lo hi hlo hhi p hp ⟨h1, h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hside with hL | hR
      · have hji := hL hi (hhi ▸ le_rfl)
        rcases hp with rfl | rfl <;> [exact not_lt_of_ge h2 hji;
          exact not_lt_of_ge h2 (lt_trans hji hi12)]
      · obtain ⟨hpos, hge⟩ := hR lo (hlo ▸ le_rfl)
        rw [dite_eq_left_of_eq_true (eq_true hpos)] at h1
        have hge_v : i₂.val ≤ (j ⟨lo.val - 1, by omega⟩).val := hge
        rcases hp with rfl | rfl <;> omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt_v : i.val < r.val := hlt
      rcases (show r.val - i.val = 1 ∨ r.val - i.val = 2 by omega) with h1 | h2
      · have hlt' : i.val + 1 < m := by omega
        have hr_eq : r = ⟨i.val + 1, hlt'⟩ := Fin.ext (show r.val = i.val + 1 by omega)
        subst hr_eq
        exact lem_d2_smpl_two_next hj hi12 hS _
          (hdisj i ⟨i.val + 1, hlt'⟩ (min_eq_left hlt.le).symm (max_eq_right hlt.le).symm)
      · have hlt' : i.val + 2 < m := by omega
        have hr_eq : r = ⟨i.val + 2, hlt'⟩ := Fin.ext (show r.val = i.val + 2 by omega)
        subst hr_eq
        exact lem_d2_smpl_two_next_two hj hi12 hS _
          (hdisj i ⟨i.val + 2, hlt'⟩ (min_eq_left hlt.le).symm (max_eq_right hlt.le).symm)
    · have hgt_v : r.val < i.val := hgt
      rcases (show i.val - r.val = 1 ∨ i.val - r.val = 2 by omega) with h1 | h2
      · have hsub1 : i.val - 1 < m := by omega
        have hr_eq : r = ⟨i.val - 1, hsub1⟩ := Fin.ext (show r.val = i.val - 1 by omega)
        subst hr_eq
        refine lem_d2_smpl_one_prev hj hi12 hS (by omega) fun p hp ⟨hp1, hp2⟩ ↦
          hdisj ⟨i.val - 1, hsub1⟩ i (min_eq_right hgt.le).symm
            (max_eq_left hgt.le).symm p hp ⟨?_, hp2⟩
        by_cases h1lt : 1 < i.val
        · have h0lt : 0 < (⟨i.val - 1, hsub1⟩ : Fin m).val := by dsimp; omega
          rw [dite_eq_left_of_eq_true (eq_true h1lt)] at hp1
          rw [dite_eq_left_of_eq_true (eq_true h0lt)]
          rwa [show (⟨(⟨i.val - 1, hsub1⟩ : Fin m).val - 1, by omega⟩ : Fin m) =
            ⟨i.val - 2, by omega⟩ from Fin.ext (by dsimp; omega)]
        · have h0not : ¬ 0 < (⟨i.val - 1, hsub1⟩ : Fin m).val := by dsimp; omega
          rw [dite_eq_right_of_eq_false (eq_false h0not)]; exact Nat.zero_le _
      · have hsub2 : i.val - 2 < m := by omega
        have hr_eq : r = ⟨i.val - 2, hsub2⟩ := Fin.ext (show r.val = i.val - 2 by omega)
        subst hr_eq
        refine lem_d2_smpl_one_prev_two hj hi12 hS (by omega) fun p hp ⟨hp1, hp2⟩ ↦
          hdisj ⟨i.val - 2, hsub2⟩ i (min_eq_right hgt.le).symm
            (max_eq_left hgt.le).symm p hp ⟨?_, hp2⟩
        by_cases h2lt : 2 < i.val
        · have h0lt : 0 < (⟨i.val - 2, hsub2⟩ : Fin m).val := by dsimp; omega
          rw [dite_eq_left_of_eq_true (eq_true h2lt)] at hp1
          rw [dite_eq_left_of_eq_true (eq_true h0lt)]
          rwa [show (⟨(⟨i.val - 2, hsub2⟩ : Fin m).val - 1, by omega⟩ : Fin m) =
            ⟨i.val - 3, by omega⟩ from Fin.ext (by dsimp; omega)]
        · have h0not : ¬ 0 < (⟨i.val - 2, hsub2⟩ : Fin m).val := by dsimp; omega
          rw [dite_eq_right_of_eq_false (eq_false h0not)]; exact Nat.zero_le _

private lemma dist_same_side {n q m : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (hi12 : i₁ < i₂) {j : Fin m → Fin n} (hj : IsRunEndpoints x j) {i r : Fin m}
    (hdisj : diffSupp x x' \ Finset.uIcc (j i) (j r) = {i₁, i₂})
    (heq : ∀ k : Fin n, min (j i) (j r) ≤ k → k ≤ max (j i) (j r) → x k = x' k) :
    hammingDist (TauCeti.deleteAt x (j i)) (TauCeti.deleteAt x' (j r)) =
      ((r.val : ℤ) - (i.val : ℤ)).natAbs + 2 := by
  have hmono := (isRunEndpoints_def x j ▸ hj).1
  rcases le_or_gt i r with hle | hgt
  · have hm := hmono.monotone hle; rw [Finset.uIcc_of_le hm] at hdisj
    rw [hammingDist_deleteAt_of_le x x' hm, hdisj, Finset.card_pair hi12.ne,
      deltaRight_eq_self_left fun k _ h2 ↦ heq k (by rwa [min_eq_left hm])
        (by rw [max_eq_right hm]; exact h2.le),
      deltaRight_self_eq_runIndex_sub x hm, hj.runIndex_eq r, hj.runIndex_eq i]
    have : i.val ≤ r.val := hle; omega
  · have hm := hmono hgt; rw [Finset.uIcc_of_ge hm.le] at hdisj
    rw [hammingDist_deleteAt_of_gt x x' hm, hdisj, Finset.card_pair hi12.ne,
      deltaLeft_eq_deltaRight_swap, deltaRight_eq_self_right fun k h1 _ ↦
        (heq k (by rw [min_eq_right hm.le]; exact h1.le) (by rwa [max_eq_left hm.le])).symm,
      deltaRight_self_eq_runIndex_sub x hm.le, hj.runIndex_eq i, hj.runIndex_eq r]
    have : r.val < i.val := hgt; omega

private lemma one_sided_dist_lt_i1_i1 {n q m : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    {j : Fin m → Fin n} (hj : IsRunEndpoints x j) (hS : diffSupp x x' = {i₁, i₂})
    (hi12 : i₁ < i₂) (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂)
    {r : Fin m} (hr : r.val < runIndex x i₁) :
    hammingDist (TauCeti.deleteAt x (j r)) (TauCeti.deleteAt x' i₁) =
      1 + (runIndex x i₁ - r.val) := by
  obtain ⟨hx_lt, _⟩ := one_sided_form hS hi12 hd1
  have hjτ := (one_sided_runEndpoints hj (isRunEndpoints_runEnd x') hS hi12 hd1).1
  have hjr_lt : j r < i₁ := hjτ ▸ (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr hr)
  have hs : diffSupp x x' \ Finset.Icc (j r) i₁ = {i₂} := by
    rw [hS]; ext p
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    refine ⟨fun ⟨h, hn⟩ ↦ h.elim (fun hp ↦ absurd ⟨hp ▸ hjr_lt.le, hp ▸ le_rfl⟩ hn) id, ?_⟩
    rintro rfl; exact ⟨Or.inr rfl, fun ⟨_, h2⟩ ↦ not_lt_of_ge h2 hi12⟩
  rw [hammingDist_deleteAt_of_le x x' hjr_lt.le, hs, Finset.card_singleton,
    deltaRight_eq_self_left fun k _ hk2 ↦ hx_lt k hk2,
    deltaRight_self_eq_runIndex_sub x hjr_lt.le, hj.runIndex_eq r]

private lemma one_sided_dist_cross_lr {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂)
    {r : Fin m} {ℓ' : Fin m'} (hr : r.val < runIndex x i₁)
    (hℓ' : runIndex x' i₁ + 2 ≤ ℓ'.val) :
    hammingDist (TauCeti.deleteAt x (j r)) (TauCeti.deleteAt x' (j' ℓ')) =
      (runIndex x i₁ - r.val) + (ℓ'.val - (runIndex x' i₁ + 1)) := by
  obtain ⟨hx_lt, hx_gt, _⟩ := one_sided_form hS hi12 hd1
  obtain ⟨hjτ, _, _, hj'τ', hτ'1, hi2_le', _⟩ := one_sided_runEndpoints hj hj' hS hi12 hd1
  have hjr_lt : j r < i₁ := hjτ ▸ (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr hr)
  have hi2_lt : i₂ < j' ℓ' := lt_of_le_of_lt (hi2_le' hτ'1)
    ((isRunEndpoints_def x' j' ▸ hj').1 (Fin.mk_lt_mk.mpr (by dsimp; omega)))
  have hi2_idx : runIndex x' i₂ = runIndex x' i₁ + 1 := by
    refine runIndex_eq_of_mem_run hj' (r := ⟨runIndex x' i₁ + 1, hτ'1⟩) ?_ (hi2_le' hτ'1)
    intro _; rw [show (⟨runIndex x' i₁ + 1 - 1, by omega⟩ : Fin m') =
      ⟨runIndex x' i₁, (runIndex_lt_numRuns x' i₁).trans_eq hj'.card_eq_numRuns.symm⟩ from
        Fin.ext rfl, hj'τ']
    exact Fin.lt_def.mpr (by dsimp; have : i₁.val < i₂.val := hi12; omega)
  rw [hammingDist_deleteAt_of_le x x' (le_trans hjr_lt.le (le_trans hi12.le hi2_lt.le)),
    sdiff_pair_eq_empty hS hjr_lt.le hi12 hi2_lt.le, Finset.card_empty, zero_add,
    deltaRight_split x x' hjr_lt.le (le_trans hi12.le hi2_lt.le),
    deltaRight_split x x' hi12.le hi2_lt.le,
    deltaRight_eq_self_left fun k _ hk2 ↦ hx_lt k hk2,
    deltaRight_self_eq_runIndex_sub x hjr_lt.le, hj.runIndex_eq r,
    deltaRight_one_sided_i1_i2 hS hi12 hd1,
    deltaRight_eq_self_right fun k hk1 _ ↦ hx_gt k hk1,
    deltaRight_self_eq_runIndex_sub x' hi2_lt.le, hj'.runIndex_eq ℓ', hi2_idx]
  omega

private lemma one_sided_dist_gt_i1 {n q m : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    {j : Fin m → Fin n} (hj : IsRunEndpoints x j) (hS : diffSupp x x' = {i₁, i₂})
    (hi12 : i₁ < i₂) (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂)
    {r : Fin m} (hr : runIndex x i₁ + 2 ≤ r.val) :
    hammingDist (TauCeti.deleteAt x (j r)) (TauCeti.deleteAt x' i₁) =
      deltaLeft x x' i₁ i₂ + (r.val - (runIndex x i₁ + 1)) := by
  obtain ⟨_, hx_gt, _⟩ := one_sided_form hS hi12 hd1
  obtain ⟨hjτ, hτ1, hi2_le, _⟩ :=
    one_sided_runEndpoints hj (isRunEndpoints_runEnd x') hS hi12 hd1
  have hi2_lt : i₂ < j r := lt_of_le_of_lt (hi2_le hτ1)
    ((isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (by dsimp; omega)))
  have hi2_idx : runIndex x i₂ = runIndex x i₁ + 1 := by
    refine runIndex_eq_of_mem_run hj (r := ⟨runIndex x i₁ + 1, hτ1⟩) ?_ (hi2_le hτ1)
    intro _; rw [show (⟨runIndex x i₁ + 1 - 1, by omega⟩ : Fin m) =
      ⟨runIndex x i₁, (runIndex_lt_numRuns x i₁).trans_eq hj.card_eq_numRuns.symm⟩ from
        Fin.ext rfl, hjτ]
    exact hi12
  have hdr2 : deltaLeft x x' i₂ (j r) = r.val - (runIndex x i₁ + 1) := by
    rw [deltaLeft_eq_deltaRight_swap,
      deltaRight_eq_self_right fun k hk1 _ ↦ (hx_gt k hk1).symm,
      deltaRight_self_eq_runIndex_sub x hi2_lt.le, hj.runIndex_eq r, hi2_idx]
  rw [hammingDist_deleteAt_of_gt x x' (lt_trans hi12 hi2_lt),
    sdiff_pair_eq_empty hS le_rfl hi12 hi2_lt.le, Finset.card_empty, zero_add,
    deltaLeft_split x x' hi12.le hi2_lt.le, hdr2]

/-- Run-indexed decomposition of $B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')$ in the one-sided
cross-deletion equality case. -/
theorem one_sided_decomp {n q m : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    {j : Fin m → Fin n} (hj : IsRunEndpoints x j)
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂) :
    let τ : Fin m := ⟨runIndex x i₁, (runIndex_lt_numRuns x i₁).trans_eq hj.card_eq_numRuns.symm⟩
    delSubBallInter 1 2 x x' =
      ((Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.val < τ.val)).biUnion
          (fun ℓ ↦ eSingle x x' (j ℓ))) ∪
        (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪
        ((Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val)).biUnion
          (fun ℓ ↦ eSingle x x' (j ℓ))) := by
  intro τ
  obtain ⟨hjτ, hτ1, _, _, _, _, hdel_x, _, _⟩ :=
    one_sided_runEndpoints hj (isRunEndpoints_runEnd x') hS hi12 hd1
  have hdx : TauCeti.deleteAt x (j ⟨τ.val + 1, hτ1⟩) = TauCeti.deleteAt x i₂ := hdel_x hτ1
  have he_τ : eSingle x x' (j τ) = eSingle x x' i₁ := by rw [hjτ]
  have he_τ1 : eSingle x x' (j ⟨τ.val + 1, hτ1⟩) = eSingle x x' i₂ := by
    ext v; simp only [mem_eSingle, ePair_def, hdx]
  rw [(delSubBallInter_one_eq_biUnion_of_const_cover 2 x x' j (runEnd x')
    hj.const_cover (isRunEndpoints_runEnd x').const_cover).1]
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_filter, eSingleS_two_eq_eSingle]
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

/-- Exact characterization and cardinality of $E^{i_1}$ in Section III.B. -/
theorem one_sided_eSingle_i1 {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂) :
    eSingle x x' i₁ = subBallFinset 2 (TauCeti.deleteAt x i₁) ∧
      (eSingle x x' i₁).card = xi0 q (n - 1) 2 :=
  ⟨(eSingle_eq_subBallFinset_of_deleteAt_eq hd1).1, card_eSingle_of_deleteAt_eq hd1⟩

/-- Exact Hamming distances between $\bm x_{[n]\setminus\{i_2\}}$ and
$\bm x'_{[n]\setminus\{j'_{r'}\}}$ across all run endpoints $r'$ of $\bm x'$ in Section III.B. -/
theorem one_sided_eSingle_i2_dist {n q m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    {j' : Fin m' → Fin n} (hj' : IsRunEndpoints x' j')
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂) :
    let τ' : Fin m' :=
      ⟨runIndex x' i₁, (runIndex_lt_numRuns x' i₁).trans_eq hj'.card_eq_numRuns.symm⟩
    (∀ r' : Fin m', r'.val < τ'.val →
      hammingDist (TauCeti.deleteAt x i₂) (TauCeti.deleteAt x' (j' r')) =
        (τ'.val - r'.val) + deltaLeft x x' i₁ i₂) ∧
    hammingDist (TauCeti.deleteAt x i₂) (TauCeti.deleteAt x' (j' τ')) = deltaLeft x x' i₁ i₂ ∧
    (∀ h : τ'.val + 1 < m',
      hammingDist (TauCeti.deleteAt x i₂) (TauCeti.deleteAt x' (j' ⟨τ'.val + 1, h⟩)) = 1) ∧
    (∀ r' : Fin m', τ'.val + 2 ≤ r'.val →
      hammingDist (TauCeti.deleteAt x i₂) (TauCeti.deleteAt x' (j' r')) = r'.val - τ'.val) := by
  intro τ'
  obtain ⟨_, _, _, hj'τ', hτ'1, hi2_le', _, hdel_xp1, hdel_xp2⟩ :=
    one_sided_runEndpoints (isRunEndpoints_runEnd x) hj' hS hi12 hd1
  obtain ⟨hx_lt, hx_gt, _⟩ := one_sided_form hS hi12 hd1
  have hmono' := (isRunEndpoints_def x' j' ▸ hj').1
  obtain ⟨τ'0, hτ'_eq, hτ'_lo0, _⟩ := hj'.mem_run_of_runIndex i₁
  have hτ'_r : τ'0 = τ' := Fin.ext hτ'_eq
  have hτ'_lo : ∀ h : 0 < τ'.val, j' ⟨τ'.val - 1, by omega⟩ < i₁ := hτ'_r ▸ hτ'_lo0
  have hi2_idx : runIndex x' i₂ = τ'.val + 1 := by
    refine runIndex_eq_of_mem_run hj' (r := ⟨τ'.val + 1, hτ'1⟩) ?_ (hi2_le' hτ'1)
    intro _; rw [show (⟨τ'.val + 1 - 1, by omega⟩ : Fin m') = τ' from Fin.ext rfl, hj'τ']
    exact Fin.lt_def.mpr (by dsimp; have : i₁.val < i₂.val := hi12; omega)
  have hdi1 : hammingDist (TauCeti.deleteAt x i₂) (TauCeti.deleteAt x' i₁) =
      deltaLeft x x' i₁ i₂ := by
    rw [hammingDist_deleteAt_of_gt x x' hi12, sdiff_pair_eq_empty hS le_rfl hi12 le_rfl,
      Finset.card_empty, zero_add]
  refine ⟨fun r' hr' ↦ ?_, ?_, fun h ↦ ?_, fun r' hr' ↦ ?_⟩
  · have hτ'_pos : 0 < τ'.val := by omega
    have hle' : r' ≤ ⟨τ'.val - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    have hj'r'_lt : j' r' < i₁ := lt_of_le_of_lt (hmono'.monotone hle') (hτ'_lo hτ'_pos)
    rw [hammingDist_deleteAt_of_gt x x' (lt_trans hj'r'_lt hi12),
      sdiff_pair_eq_empty hS hj'r'_lt.le hi12 le_rfl, Finset.card_empty, zero_add,
      deltaLeft_split x x' hj'r'_lt.le hi12.le, deltaLeft_eq_deltaRight_swap,
      deltaRight_eq_self_left fun k _ hk2 ↦ (hx_lt k hk2).symm,
      deltaRight_self_eq_runIndex_sub x' hj'r'_lt.le, hj'.runIndex_eq r']
  · rw [hdel_xp1, hdi1]
  · rw [hdel_xp2 h, hammingDist_deleteAt_of_le x x' le_rfl]
    have hs : diffSupp x x' \ Finset.Icc i₂ i₂ = {i₁} := by
      rw [hS, Finset.Icc_self]; ext p; simp [hi12.ne]
    rw [hs, Finset.card_singleton, deltaRight_self, add_zero]
  · have hlt' : ⟨τ'.val + 1, hτ'1⟩ < r' := Fin.mk_lt_mk.mpr (by omega)
    have hi2_lt : i₂ < j' r' := lt_of_le_of_lt (hi2_le' hτ'1) (hmono' hlt')
    have hs : diffSupp x x' \ Finset.Icc i₂ (j' r') = {i₁} := by
      rw [hS]; ext p
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
      refine ⟨fun ⟨h, hn⟩ ↦ h.elim id (fun hp ↦ absurd ⟨hp ▸ le_rfl, hp ▸ hi2_lt.le⟩ hn), ?_⟩
      rintro rfl; exact ⟨Or.inl rfl, fun ⟨h1, _⟩ ↦ not_lt_of_ge h1 hi12⟩
    rw [hammingDist_deleteAt_of_le x x' hi2_lt.le, hs, Finset.card_singleton,
      deltaRight_eq_self_right fun k hk1 _ ↦ hx_gt k hk1,
      deltaRight_self_eq_runIndex_sub x' hi2_lt.le, hj'.runIndex_eq r', hi2_idx]
    omega

/-- Upper bound on $|E^{i_2}|$ in Section III.B. -/
theorem one_sided_eSingle_i2_card {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂)
    (hd2 : TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁) (hn : 4 ≤ n) :
    (eSingle x x' i₂).card ≤
      2 * xi q (n - 1) 1 2 + 2 * xi q (n - 1) 2 2 + 4 * xi q (n - 1) 3 2 := by
  have hq : 2 ≤ q := two_le_q_of_pos_hammingDist
    (by rw [← card_diffSupp_eq_hammingDist, hS, Finset.card_pair hi12.ne]; omega)
  let j' := runEnd x'; have hj' := isRunEndpoints_runEnd x'
  let τ' : Fin (numRuns x') := ⟨runIndex x' i₁, runIndex_lt_numRuns x' i₁⟩
  have hτ'_val : τ'.val = runIndex x' i₁ := rfl
  obtain ⟨hd_lt, hd_eq, hd_s1, hd_ge⟩ := one_sided_eSingle_i2_dist hj' hS hi12 hd1
  obtain ⟨hdl1, _, _, _⟩ := one_sided_deltaLeft_i1_i2 hS hi12 hd1 hd2
  have hτ'1 := (one_sided_runEndpoints (isRunEndpoints_runEnd x) hj' hS hi12 hd1).2.2.2.2.1
  let term : ℕ → Finset (Fin (n - 1) → Fin q) := fun k ↦
    if h : 3 ≤ τ'.val + k ∧ τ'.val + k - 3 < numRuns x' then
      ePair x x' i₂ (j' ⟨τ'.val + k - 3, h.2⟩) else ∅
  have hcov : eSingle x x' i₂ ⊆ (Finset.range 8).biUnion term := fun v hv ↦ by
    rw [← eSingleS_two_eq_eSingle,
      eSingleS_eq_biUnion_of_const_cover 2 x x' i₂ j' hj'.const_cover] at hv
    obtain ⟨r', _, hr'⟩ := Finset.mem_biUnion.mp hv
    rw [ePairS_def, ← ePair_def] at hr'
    have hd_le := dist_le_four_of_mem_ePair hr'
    have hbounds : 3 ≤ r'.val + 3 ∧ r'.val + 3 ≤ τ'.val + 7 ∧ τ'.val ≤ r'.val + 3 := by
      rcases lt_trichotomy r'.val τ'.val with h1 | h1 | h1
      · have hhd := hd_lt r' h1; dsimp only at hhd; rw [← hτ'_val] at hhd
        rw [hhd] at hd_le; omega
      · omega
      · by_cases h2 : r'.val = τ'.val + 1
        · omega
        · have hhd := hd_ge r' (by omega); dsimp only at hhd; rw [← hτ'_val] at hhd
          rw [hhd] at hd_le; omega
    refine Finset.mem_biUnion.mpr ⟨r'.val + 3 - τ'.val, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp only [term]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    rwa [show (⟨τ'.val + (r'.val + 3 - τ'.val) - 3, by omega⟩ : Fin (numRuns x')) = r'
      from Fin.ext (by dsimp; omega)]
  have hbd : ∀ k ∈ Finset.range 8, (term k).card ≤
      if k = 3 ∨ k = 4 then xi q (n - 1) 1 2
      else if k = 2 ∨ k = 5 then xi q (n - 1) 2 2 else xi q (n - 1) 3 2 := fun k hk8 ↦ by
    have hk_lt : k < 8 := Finset.mem_range.mp hk8
    dsimp only [term]; split_ifs with hb h34 h25
    · rcases h34 with rfl | rfl
      · have hr' : (⟨τ'.val + 3 - 3, hb.2⟩ : Fin (numRuns x')) = τ' := Fin.ext (by dsimp; omega)
        rw [hr']; exact card_ePair_le_xi_one_two hq hn (by rw [hd_eq]; exact hdl1)
      · have hr' : (⟨τ'.val + 4 - 3, hb.2⟩ : Fin (numRuns x')) = ⟨τ'.val + 1, hτ'1⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hr']; exact card_ePair_le_xi_one_two hq hn (by rw [hd_s1 hτ'1])
    · rcases h25 with rfl | rfl
      · have h_ge := hb.1
        refine card_ePair_le_xi_two_two hq hn ?_
        rw [hd_lt _ (show (⟨τ'.val + 2 - 3, hb.2⟩ : Fin (numRuns x')).val < τ'.val by
          change τ'.val + 2 - 3 < τ'.val; omega)]
        change 2 ≤ (τ'.val - (τ'.val + 2 - 3)) + deltaLeft x x' i₁ i₂; omega
      · refine card_ePair_le_xi_two_two hq hn ?_
        rw [hd_ge _ (show τ'.val + 2 ≤ (⟨τ'.val + 5 - 3, hb.2⟩ : Fin (numRuns x')).val by
          change τ'.val + 2 ≤ τ'.val + 5 - 3; omega)]
        change 2 ≤ (τ'.val + 5 - 3) - τ'.val; omega
    · refine card_ePair_le_xi_three_two hq ?_
      have hk : k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7 := by omega
      have h_ge := hb.1
      rcases hk with rfl | rfl | rfl | rfl
      · rw [hd_lt _ (show (⟨τ'.val + 0 - 3, hb.2⟩ : Fin (numRuns x')).val < τ'.val by
          change τ'.val + 0 - 3 < τ'.val; omega)]
        change 3 ≤ (τ'.val - (τ'.val + 0 - 3)) + deltaLeft x x' i₁ i₂; omega
      · rw [hd_lt _ (show (⟨τ'.val + 1 - 3, hb.2⟩ : Fin (numRuns x')).val < τ'.val by
          change τ'.val + 1 - 3 < τ'.val; omega)]
        change 3 ≤ (τ'.val - (τ'.val + 1 - 3)) + deltaLeft x x' i₁ i₂; omega
      · rw [hd_ge _ (show τ'.val + 2 ≤ (⟨τ'.val + 6 - 3, hb.2⟩ : Fin (numRuns x')).val by
          change τ'.val + 2 ≤ τ'.val + 6 - 3; omega)]
        change 3 ≤ (τ'.val + 6 - 3) - τ'.val; omega
      · rw [hd_ge _ (show τ'.val + 2 ≤ (⟨τ'.val + 7 - 3, hb.2⟩ : Fin (numRuns x')).val by
          change τ'.val + 2 ≤ τ'.val + 7 - 3; omega)]
        change 3 ≤ (τ'.val + 7 - 3) - τ'.val; omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have hsum : (eSingle x x' i₂).card ≤ ∑ k ∈ Finset.range 8, (term k).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hsum' := le_trans hsum (Finset.sum_le_sum hbd)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum'
  norm_num at hsum'; omega

private lemma card_filter_sub_le {m : ℕ} (S : Finset (Fin m)) (f : Fin m → ℕ) (a b : ℕ)
    (hm : ∀ x ∈ S, a ≤ f x ∧ f x ≤ b) (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    S.card ≤ b + 1 - a := by
  rw [← Nat.card_Icc a b]
  exact Finset.card_le_card_of_injOn f (fun x hx ↦ Finset.mem_Icc.mpr (hm x hx)) hinj

/-- Left-run containment in Section III.B. -/
theorem one_sided_left_subset {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂) :
    let τ : Fin m := ⟨runIndex x i₁, (runIndex_lt_numRuns x i₁).trans_eq hj.card_eq_numRuns.symm⟩
    let τ' : Fin m' :=
      ⟨runIndex x' i₁, (runIndex_lt_numRuns x' i₁).trans_eq hj'.card_eq_numRuns.symm⟩
    ∃ A : Finset (Fin (n - 1) → Fin q), A.card ≤ 9 * xi q (n - 1) 3 2 ∧
      (Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.val < τ.val)).biUnion
          (fun ℓ ↦ eSingle x x' (j ℓ)) ⊆
        ((Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.val < τ.val)).biUnion
            (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ))) ∪
          eSingle x x' i₁ ∪
          runEPair x x' j j' ((τ.val : ℤ) - 1) (τ'.val : ℤ) ∪
          runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2) ∪ A := by
  intro τ τ'
  have hτ_val : τ.val = runIndex x i₁ := rfl
  have hτ'_val : τ'.val = runIndex x' i₁ := rfl
  have hq : 2 ≤ q := two_le_q_of_pos_hammingDist
    (by rw [← card_diffSupp_eq_hammingDist, hS, Finset.card_pair hi12.ne]; omega)
  obtain ⟨hjτ, _, _, hj'τ', hτ'1, hi2_le', _, hdel_xp1, hdel_xp2⟩ :=
    one_sided_runEndpoints hj hj' hS hi12 hd1
  obtain ⟨hx_lt, _, _, hxp_c, _⟩ := one_sided_form hS hi12 hd1
  have hmono := (isRunEndpoints_def x j ▸ hj).1; have hmono' := (isRunEndpoints_def x' j' ▸ hj').1
  have hconst := (isRunEndpoints_def x j ▸ hj).2.2.1
  have hconst' := (isRunEndpoints_def x' j' ▸ hj').2.2.1
  obtain ⟨τ0, hτ_eq, hτ_lo0, _⟩ := hj.mem_run_of_runIndex i₁
  have hτ_r : τ0 = τ := Fin.ext hτ_eq
  have hτ_lo' : ∀ h : 0 < τ.val, j ⟨τ.val - 1, by omega⟩ < i₁ := hτ_r ▸ hτ_lo0
  have hdist_step : ∀ {r : Fin m} {q₀ : Fin n}, r.val < τ.val →
      j ⟨τ.val - 1, by omega⟩ < q₀ → q₀ < i₁ →
      hammingDist (TauCeti.deleteAt x (j r)) (TauCeti.deleteAt x' q₀) = 2 + (τ.val - r.val) := by
    intro r q₀ hr hq₀_lo hq₀_hi
    have hr_le : r ≤ ⟨τ.val - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    have hjr_le := le_trans (hmono.monotone hr_le) hq₀_lo.le
    rw [hammingDist_deleteAt_of_le x x' hjr_le, sdiff_pair_lt_i1 hS hi12 hq₀_hi,
      Finset.card_pair hi12.ne,
      deltaRight_eq_self_left fun k _ hk2 ↦ hx_lt k (lt_trans hk2 hq₀_hi),
      deltaRight_self_eq_runIndex_sub x hjr_le, hj.runIndex_eq r,
      runIndex_eq_of_mem_run hj (fun _ ↦ hq₀_lo) (hjτ.symm ▸ hq₀_hi.le)]
  let S₁ := Finset.univ.filter fun i : Fin m ↦ i.val < τ.val ∧ τ.val - i.val ≤ 2
  let P₁ := if hτ : 0 < τ.val then
      let q₀ : Fin n := ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, by
        have hlt : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hτ_lo' hτ
        have := i₁.isLt; omega⟩
      if _ : q₀ < i₁ then S₁.biUnion fun i ↦ ePair x x' (j i) q₀ else ∅ else ∅
  let S₂ := Finset.univ.filter fun i : Fin m ↦ i.val < τ.val ∧ 2 ≤ τ.val - i.val ∧ τ.val - i.val ≤ 3
  let P₂ := S₂.biUnion fun i ↦ ePair x x' (j i) i₁
  let S₃ : Finset (Fin m × Fin m') := Finset.univ.filter fun p ↦
    p.1.val < τ.val ∧ τ'.val + 2 ≤ p.2.val ∧
      3 ≤ (τ.val - p.1.val) + (p.2.val - (τ'.val + 1)) ∧
      (τ.val - p.1.val) + (p.2.val - (τ'.val + 1)) ≤ 4
  let P₃ := S₃.biUnion fun p ↦ ePair x x' (j p.1) (j' p.2)
  refine ⟨P₁ ∪ P₂ ∪ P₃, ?_, ?_⟩
  · have hS1 : S₁.card ≤ 2 := card_filter_sub_le S₁ (fun i ↦ τ.val - i.val) 1 2
      (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega)
      (fun a ha b hb heq ↦ Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
    have hS2 : S₂.card ≤ 2 := card_filter_sub_le S₂ (fun i ↦ τ.val - i.val) 2 3
      (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega)
      (fun a ha b hb heq ↦ Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
    have hS3 : S₃.card ≤ 5 := by
      let T : Finset (ℕ × ℕ) :=
        ((Finset.Icc 1 3) ×ˢ Finset.Icc 1 3).filter fun ab ↦ 3 ≤ ab.1 + ab.2 ∧ ab.1 + ab.2 ≤ 4
      rw [show (5 : ℕ) = T.card from by dsimp [T]; decide]
      exact Finset.card_le_card_of_injOn (fun p ↦ (τ.val - p.1.val, p.2.val - (τ'.val + 1)))
        (fun p hp ↦ by
          have := (Finset.mem_filter.mp hp).2
          simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          omega)
        (fun a ha b hb heq ↦ by
          have hha := (Finset.mem_filter.mp ha).2; have hhb := (Finset.mem_filter.mp hb).2
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    have hP1 : P₁.card ≤ 2 * xi q (n - 1) 3 2 := by
      dsimp [P₁]; split_ifs with hτ hq₀
      · refine le_trans (card_biUnion_filter_le _ _ _ fun i hi ↦ ?_) (Nat.mul_le_mul_right _ hS1)
        have hii := (Finset.mem_filter.mp hi).2
        refine card_ePair_le_xi_three_two hq ?_
        rw [hdist_step hii.1 (Fin.lt_def.mpr (Nat.lt_succ_self _)) hq₀]; omega
      · simp
      · simp
    have hP2 : P₂.card ≤ 2 * xi q (n - 1) 3 2 := by
      refine le_trans (card_biUnion_filter_le _ _ _ fun i hi ↦ ?_) (Nat.mul_le_mul_right _ hS2)
      have hii := (Finset.mem_filter.mp hi).2
      refine card_ePair_le_xi_three_two hq ?_
      rw [one_sided_dist_lt_i1_i1 hj hS hi12 hd1 hii.1]; omega
    have hP3 : P₃.card ≤ 5 * xi q (n - 1) 3 2 := by
      refine le_trans (card_biUnion_filter_le _ _ _ fun p hp ↦ ?_) (Nat.mul_le_mul_right _ hS3)
      have hpp := (Finset.mem_filter.mp hp).2
      refine card_ePair_le_xi_three_two hq ?_
      rw [one_sided_dist_cross_lr hj hj' hS hi12 hd1 hpp.1 hpp.2.1]; omega
    have := Finset.card_union_le (P₁ ∪ P₂) P₃; have := Finset.card_union_le P₁ P₂; omega
  · intro v hv
    obtain ⟨i, hi_f, hv_i⟩ := Finset.mem_biUnion.mp hv
    have hi : i.val < τ.val := (Finset.mem_filter.mp hi_f).2
    have hτ_pos : 0 < τ.val := by omega
    obtain ⟨p', hp'⟩ := mem_eSingle.mp hv_i
    have hji_lt : j i < i₁ := hjτ ▸ hmono (Fin.mk_lt_mk.mpr hi)
    simp only [Finset.mem_union]
    rcases le_or_gt p' (j ⟨τ.val - 1, by omega⟩) with hp_le | hp_gt
    · obtain ⟨r, _, hr_lo, hr_hi⟩ := hj.mem_run_of_runIndex p'
      have hr_lt : r.val < τ.val := by
        by_contra hge
        have hle : (⟨τ.val - 1, by omega⟩ : Fin m) ≤ ⟨r.val - 1, by omega⟩ :=
          Fin.mk_le_mk.mpr (by omega)
        exact not_lt_of_ge hp_le (lt_of_le_of_lt (hmono.monotone hle) (hr_lo (by omega)))
      have hjr_lt : j r < i₁ := hjτ ▸ hmono (Fin.mk_lt_mk.mpr hr_lt)
      have hdel := deleteAt_xp_eq_runEnd_of_mem hj hr_lo hr_hi
        (fun k _ hk2 ↦ hx_lt k (lt_of_le_of_lt hk2 hjr_lt))
      have hv_r : v ∈ ePair x x' (j i) (j r) := by rwa [ePair_def, ← hdel, ← ePair_def]
      refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      by_cases hri : r = i
      · subst hri
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩, hv_r⟩
      · have hs : diffSupp x x' \ Finset.uIcc (j i) (j r) = {i₁, i₂} := by
          rcases le_total (j i) (j r) with hle | hle
          · rw [Finset.uIcc_of_le hle]; exact sdiff_pair_lt_i1 hS hi12 hjr_lt
          · rw [Finset.uIcc_of_ge hle]; exact sdiff_pair_lt_i1 hS hi12 hji_lt
        have hcol := collapse_ePair_disjoint_range hj hi12 hS (Ne.symm hri)
          (Or.inl fun a ha ↦ hjτ ▸ hmono (lt_of_le_of_lt ha (max_lt hi hr_lt)))
          (dist_same_side hi12 hj hs fun k _ hk2 ↦
            hx_lt k (lt_of_le_of_lt hk2 (max_lt hji_lt hjr_lt)))
        rcases Finset.mem_union.mp (hcol hv_r) with hw | hw
        · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hw⟩
        · exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩, hw⟩
    · rcases lt_or_ge p' i₁ with hp_lt_i1 | hp_ge_i1
      · let q₀ : Fin n := ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, by
          have hlt : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hτ_lo' hτ_pos
          have := i₁.isLt; omega⟩
        have hp_gt_v : (j ⟨τ.val - 1, by omega⟩).val < p'.val := hp_gt
        have hq₀_le : q₀ ≤ p' := Fin.le_iff_val_le_val.mpr (by dsimp [q₀]; omega)
        have hq₀_lt : q₀ < i₁ := lt_of_le_of_lt hq₀_le hp_lt_i1
        have hdel : TauCeti.deleteAt x' q₀ = TauCeti.deleteAt x' p' :=
          deleteAt_eq_of_const_on_Icc hq₀_le fun k hk1 hk2 ↦ by
            rw [← hx_lt k (lt_of_le_of_lt hk2 hp_lt_i1), ← hx_lt q₀ hq₀_lt]
            exact hconst τ k q₀ (fun _ ↦ lt_of_lt_of_le (Fin.lt_def.mpr (Nat.lt_succ_self _)) hk1)
              (le_trans hk2 (hjτ.symm ▸ hp_lt_i1.le))
              (fun _ ↦ Fin.lt_def.mpr (Nat.lt_succ_self _)) (hjτ.symm ▸ hq₀_lt.le)
        have hv_q0 : v ∈ ePair x x' (j i) q₀ := by rwa [ePair_def, hdel, ← ePair_def]
        have hd_le := dist_le_four_of_mem_ePair hv_q0
        rw [hdist_step hi (Fin.lt_def.mpr (Nat.lt_succ_self _)) hq₀_lt] at hd_le
        refine Or.inr (Or.inl (Or.inl ?_))
        dsimp [P₁]; rw [dite_eq_left_of_eq_true (eq_true hτ_pos)]
        change v ∈ if q₀ < i₁ then S₁.biUnion (fun i ↦ ePair x x' (j i) q₀) else ∅
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq₀_lt h), Finset.mem_biUnion]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, by omega⟩, hv_q0⟩
      · rcases lt_or_ge p' i₂ with hp_lt_i2 | hp_ge_i2
        · have hdel : TauCeti.deleteAt x' p' = TauCeti.deleteAt x' i₁ :=
            (deleteAt_eq_of_const_on_Icc hp_ge_i1 fun t ht1 ht2 ↦
              hxp_c t ht1 (lt_of_le_of_lt ht2 hp_lt_i2)).symm
          have hv_i1 : v ∈ ePair x x' (j i) i₁ := by rwa [ePair_def, ← hdel, ← ePair_def]
          have hd_le := dist_le_four_of_mem_ePair hv_i1
          rw [one_sided_dist_lt_i1_i1 hj hS hi12 hd1 hi] at hd_le
          by_cases h1 : τ.val - i.val = 1
          · refine Or.inl (Or.inl (Or.inr ?_))
            rw [runEPair_of_bounds x x' j j' (by omega),
              show (⟨((τ.val : ℤ) - 1).toNat, by omega⟩ : Fin m) = i from
                Fin.ext (by dsimp; omega),
              show (⟨(τ'.val : ℤ).toNat, τ'.isLt⟩ : Fin m') = τ' from Fin.ext rfl]
            rwa [ePair_def, hdel_xp1, ← ePair_def]
          · refine Or.inr (Or.inl (Or.inr ?_))
            exact Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, by omega⟩, hv_i1⟩
        · rcases le_or_gt p' (j' ⟨τ'.val + 1, hτ'1⟩) with hp_le_next | hp_gt_next
          · have hlo' : ∀ h : 0 < τ'.val + 1, j' ⟨(τ'.val + 1) - 1, by omega⟩ < i₂ := fun _ ↦ by
              rw [show (⟨(τ'.val + 1) - 1, by omega⟩ : Fin m') = τ' from Fin.ext rfl, hj'τ']
              exact Fin.lt_def.mpr (by dsimp; have : i₁.val < i₂.val := hi12; omega)
            have hdel := (deleteAt_eq_of_const_on_Icc hp_ge_i2 fun t ht1 ht2 ↦
              hconst' ⟨τ'.val + 1, hτ'1⟩ t i₂ (fun h ↦ lt_of_lt_of_le (hlo' h) ht1)
                (le_trans ht2 hp_le_next) hlo' (hi2_le' hτ'1)).symm
            refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
            rw [(one_sided_eSingle_i1 hd1).1, hd1]
            exact ePair_subset_subBall_right x x' (j i) i₂ (by rwa [ePair_def, ← hdel, ← ePair_def])
          · obtain ⟨ℓ', _, hℓ'_lo, hℓ'_hi⟩ := hj'.mem_run_of_runIndex p'
            have hℓ'_ge : τ'.val + 2 ≤ ℓ'.val := by
              by_contra hlt
              have hle' : ℓ' ≤ ⟨τ'.val + 1, hτ'1⟩ := Fin.mk_le_mk.mpr (by omega)
              exact not_lt_of_ge (le_trans hℓ'_hi (hmono'.monotone hle')) hp_gt_next
            have hdel := deleteAt_eq_runEnd_of_mem hj' hℓ'_lo hℓ'_hi
            have hv_ℓ' : v ∈ ePair x x' (j i) (j' ℓ') := by rwa [ePair_def, ← hdel, ← ePair_def]
            have hd_le := dist_le_four_of_mem_ePair hv_ℓ'
            rw [one_sided_dist_cross_lr hj hj' hS hi12 hd1 hi hℓ'_ge, ← hτ'_val] at hd_le
            by_cases h2 : τ.val - i.val = 1 ∧ ℓ'.val - (τ'.val + 1) = 1
            · refine Or.inl (Or.inr ?_)
              rw [runEPair_of_bounds x x' j j' (by omega),
                show (⟨((τ.val : ℤ) - 1).toNat, by omega⟩ : Fin m) = i from
                  Fin.ext (by dsimp; omega),
                show (⟨((τ'.val : ℤ) + 2).toNat, by omega⟩ : Fin m') = ℓ' from
                  Fin.ext (by dsimp; omega)]
              exact hv_ℓ'
            · refine Or.inr (Or.inr ?_)
              exact Finset.mem_biUnion.mpr ⟨(i, ℓ'), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by dsimp only; omega⟩, hv_ℓ'⟩

/-- Right-run containment in Section III.B. -/
theorem one_sided_right_subset {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂)
    (hd2 : TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁) :
    let τ : Fin m := ⟨runIndex x i₁, (runIndex_lt_numRuns x i₁).trans_eq hj.card_eq_numRuns.symm⟩
    let τ' : Fin m' :=
      ⟨runIndex x' i₁, (runIndex_lt_numRuns x' i₁).trans_eq hj'.card_eq_numRuns.symm⟩
    ∃ A : Finset (Fin (n - 1) → Fin q), A.card ≤ 7 * xi q (n - 1) 3 2 ∧
      (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val)).biUnion
          (fun ℓ ↦ eSingle x x' (j ℓ)) ⊆
        ((Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val)).biUnion
            (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ))) ∪
          eSingle x x' i₁ ∪
          runEPair x x' j j' ((τ.val : ℤ) + 2) (τ'.val : ℤ) ∪ A := by
  intro τ τ'
  have hτ_val : τ.val = runIndex x i₁ := rfl
  have hτ'_val : τ'.val = runIndex x' i₁ := rfl
  have hq : 2 ≤ q := two_le_q_of_pos_hammingDist
    (by rw [← card_diffSupp_eq_hammingDist, hS, Finset.card_pair hi12.ne]; omega)
  obtain ⟨hjτ, hτ1, hi2_le, hj'τ', hτ'1, hi2_le', _, hdel_xp1, hdel_xp2⟩ :=
    one_sided_runEndpoints hj hj' hS hi12 hd1
  obtain ⟨hx_lt, hx_gt, _⟩ := one_sided_form hS hi12 hd1
  obtain ⟨hdl1, _, _, _⟩ := one_sided_deltaLeft_i1_i2 hS hi12 hd1 hd2
  have hmono := (isRunEndpoints_def x j ▸ hj).1; have hmono' := (isRunEndpoints_def x' j' ▸ hj').1
  obtain ⟨τ'0, hτ'_eq, hτ'_lo0, _⟩ := hj'.mem_run_of_runIndex i₁
  have hτ'_r : τ'0 = τ' := Fin.ext hτ'_eq
  have hτ'_lo : ∀ h : 0 < τ'.val, j' ⟨τ'.val - 1, by omega⟩ < i₁ := hτ'_r ▸ hτ'_lo0
  have hi2_idx : runIndex x i₂ = τ.val + 1 := by
    refine runIndex_eq_of_mem_run hj (r := ⟨τ.val + 1, hτ1⟩) ?_ (hi2_le hτ1)
    intro _; rw [show (⟨τ.val + 1 - 1, by omega⟩ : Fin m) = τ from Fin.ext rfl, hjτ]; exact hi12
  have hdist_cross : ∀ {r : Fin m} {ℓ' : Fin m'}, τ.val + 2 ≤ r.val → ℓ'.val < τ'.val →
      hammingDist (TauCeti.deleteAt x (j r)) (TauCeti.deleteAt x' (j' ℓ')) =
        (τ'.val - ℓ'.val) + deltaLeft x x' i₁ i₂ + (r.val - (τ.val + 1)) := by
    intro r ℓ' hr hℓ'
    have hτ'_pos : 0 < τ'.val := by omega
    have hle' : ℓ' ≤ ⟨τ'.val - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    have hj'ℓ'_lt : j' ℓ' < i₁ := lt_of_le_of_lt (hmono'.monotone hle') (hτ'_lo hτ'_pos)
    have hlt_r : ⟨τ.val + 1, hτ1⟩ < r := Fin.mk_lt_mk.mpr (by omega)
    have hi2_lt : i₂ < j r := lt_of_le_of_lt (hi2_le hτ1) (hmono hlt_r)
    have hdr_r : deltaLeft x x' i₂ (j r) = r.val - (τ.val + 1) := by
      rw [deltaLeft_eq_deltaRight_swap, deltaRight_eq_self_right fun k hk1 _ ↦ (hx_gt k hk1).symm,
        deltaRight_self_eq_runIndex_sub x hi2_lt.le, hj.runIndex_eq r, hi2_idx]
    have hdr_l : deltaLeft x x' (j' ℓ') i₁ = τ'.val - ℓ'.val := by
      rw [deltaLeft_eq_deltaRight_swap, deltaRight_eq_self_left fun k _ hk2 ↦ (hx_lt k hk2).symm,
        deltaRight_self_eq_runIndex_sub x' hj'ℓ'_lt.le, hj'.runIndex_eq ℓ']
    rw [hammingDist_deleteAt_of_gt x x' (lt_trans hj'ℓ'_lt (lt_trans hi12 hi2_lt)),
      sdiff_pair_eq_empty hS hj'ℓ'_lt.le hi12 hi2_lt.le, Finset.card_empty, zero_add,
      deltaLeft_split x x' hj'ℓ'_lt.le (le_trans hi12.le hi2_lt.le),
      deltaLeft_split x x' hi12.le hi2_lt.le, hdr_l, hdr_r]; omega
  have hdist_step : ∀ {r : Fin m}, τ.val + 2 ≤ r.val → i₂ < j ⟨τ.val + 1, hτ1⟩ →
      hammingDist (TauCeti.deleteAt x (j r)) (TauCeti.deleteAt x' (j ⟨τ.val + 1, hτ1⟩)) =
        2 + (r.val - (τ.val + 1)) := by
    intro r hr hi2_lt_j
    have hlt_r : j ⟨τ.val + 1, hτ1⟩ < j r := hmono (Fin.mk_lt_mk.mpr (by omega))
    rw [hammingDist_deleteAt_of_gt x x' hlt_r, sdiff_pair_gt_i2 hS hi12 hi2_lt_j,
      Finset.card_pair hi12.ne, deltaLeft_eq_deltaRight_swap,
      deltaRight_eq_self_right fun k hk1 _ ↦ (hx_gt k (lt_trans hi2_lt_j hk1)).symm,
      deltaRight_self_eq_runIndex_sub x hlt_r.le, hj.runIndex_eq r,
      hj.runIndex_eq ⟨τ.val + 1, hτ1⟩]
  let S₁ : Finset (Fin m × Fin m') := Finset.univ.filter fun p ↦
    τ.val + 2 ≤ p.1.val ∧ p.2.val < τ'.val ∧ (p.1.val - (τ.val + 1)) + (τ'.val - p.2.val) ≤ 3
  let P₁ := S₁.biUnion fun p ↦ ePair x x' (j p.1) (j' p.2)
  let S₂ := Finset.univ.filter fun i : Fin m ↦ τ.val + 3 ≤ i.val ∧ i.val ≤ τ.val + 4
  let P₂ := S₂.biUnion fun i ↦ ePair x x' (j i) i₁
  let S₃ := Finset.univ.filter fun i : Fin m ↦ τ.val + 2 ≤ i.val ∧ i.val ≤ τ.val + 3
  let P₃ := if _ : i₂ < j ⟨τ.val + 1, hτ1⟩ then
      S₃.biUnion fun i ↦ ePair x x' (j i) (j ⟨τ.val + 1, hτ1⟩) else ∅
  refine ⟨P₁ ∪ P₂ ∪ P₃, ?_, ?_⟩
  · have hS1 : S₁.card ≤ 3 := by
      let T : Finset (ℕ × ℕ) :=
        ((Finset.Icc 1 2) ×ˢ Finset.Icc 1 2).filter fun ab ↦ ab.1 + ab.2 ≤ 3
      rw [show (3 : ℕ) = T.card from by dsimp [T]; decide]
      exact Finset.card_le_card_of_injOn (fun p ↦ (p.1.val - (τ.val + 1), τ'.val - p.2.val))
        (fun p hp ↦ by
          have := (Finset.mem_filter.mp hp).2
          simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          omega)
        (fun a ha b hb heq ↦ by
          have hha := (Finset.mem_filter.mp ha).2; have hhb := (Finset.mem_filter.mp hb).2
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    have hS2 : S₂.card ≤ 2 := (card_filter_sub_le S₂ Fin.val (τ.val + 3) (τ.val + 4)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)).trans (by omega)
    have hS3 : S₃.card ≤ 2 := (card_filter_sub_le S₃ Fin.val (τ.val + 2) (τ.val + 3)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)).trans (by omega)
    have hP1 : P₁.card ≤ 3 * xi q (n - 1) 3 2 := by
      refine le_trans (card_biUnion_filter_le _ _ _ fun p hp ↦ ?_) (Nat.mul_le_mul_right _ hS1)
      have hpp := (Finset.mem_filter.mp hp).2
      refine card_ePair_le_xi_three_two hq ?_
      rw [hdist_cross hpp.1 hpp.2.1]; omega
    have hP2 : P₂.card ≤ 2 * xi q (n - 1) 3 2 := by
      refine le_trans (card_biUnion_filter_le _ _ _ fun i hi ↦ ?_) (Nat.mul_le_mul_right _ hS2)
      have hii := (Finset.mem_filter.mp hi).2
      refine card_ePair_le_xi_three_two hq ?_
      rw [one_sided_dist_gt_i1 hj hS hi12 hd1 (by omega)]; omega
    have hP3 : P₃.card ≤ 2 * xi q (n - 1) 3 2 := by
      dsimp [P₃]; split_ifs with hσ₂
      · refine le_trans (card_biUnion_filter_le _ _ _ fun i hi ↦ ?_) (Nat.mul_le_mul_right _ hS3)
        have hii := (Finset.mem_filter.mp hi).2
        refine card_ePair_le_xi_three_two hq ?_
        rw [hdist_step hii.1 hσ₂]; omega
      · simp
    have := Finset.card_union_le (P₁ ∪ P₂) P₃; have := Finset.card_union_le P₁ P₂; omega
  · intro v hv
    obtain ⟨i, hi_f, hv_i⟩ := Finset.mem_biUnion.mp hv
    have hi : τ.val + 2 ≤ i.val := (Finset.mem_filter.mp hi_f).2
    have hi2_ji : i₂ < j i := lt_of_le_of_lt (hi2_le hτ1) (hmono (Fin.mk_lt_mk.mpr (by omega)))
    obtain ⟨p', hp'⟩ := mem_eSingle.mp hv_i
    obtain ⟨ℓ', _, hℓ'_lo, hℓ'_hi⟩ := hj'.mem_run_of_runIndex p'
    have hdel_xp := deleteAt_eq_runEnd_of_mem hj' hℓ'_lo hℓ'_hi
    simp only [Finset.mem_union]
    rcases lt_trichotomy ℓ'.val τ'.val with hlt | heq | hgt
    · have hv_ℓ' : v ∈ ePair x x' (j i) (j' ℓ') := by rwa [ePair_def, ← hdel_xp, ← ePair_def]
      have hd_le := dist_le_four_of_mem_ePair hv_ℓ'
      rw [hdist_cross hi hlt] at hd_le
      exact Or.inr (Or.inl (Or.inl (Finset.mem_biUnion.mpr ⟨(i, ℓ'),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, hv_ℓ'⟩)))
    · have hℓ'τ' : ℓ' = τ' := Fin.ext heq
      rw [hℓ'τ'] at hdel_xp
      have hv_i1 : v ∈ ePair x x' (j i) i₁ := by
        rwa [ePair_def, ← hdel_xp1, ← hdel_xp, ← ePair_def]
      have hd_le := dist_le_four_of_mem_ePair hv_i1
      rw [one_sided_dist_gt_i1 hj hS hi12 hd1 hi] at hd_le
      by_cases h1 : i.val = τ.val + 2
      · refine Or.inl (Or.inr ?_)
        rw [runEPair_of_bounds x x' j j' (by omega),
          show (⟨((τ.val : ℤ) + 2).toNat, by omega⟩ : Fin m) = i from Fin.ext (by dsimp; omega),
          show (⟨(τ'.val : ℤ).toNat, τ'.isLt⟩ : Fin m') = τ' from Fin.ext rfl]
        rwa [ePair_def, hdel_xp1, ← ePair_def]
      · exact Or.inr (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hv_i1⟩)))
    · by_cases h1 : ℓ'.val = τ'.val + 1
      · have hℓ'1 : ℓ' = ⟨τ'.val + 1, hτ'1⟩ := Fin.ext h1
        rw [hℓ'1] at hdel_xp
        have hv_i2 : v ∈ ePair x x' (j i) i₂ := by
          rwa [ePair_def, ← hdel_xp2 hτ'1, ← hdel_xp, ← ePair_def]
        refine Or.inl (Or.inl (Or.inr ?_))
        rw [(one_sided_eSingle_i1 hd1).1, hd1]
        exact ePair_subset_subBall_right x x' (j i) i₂ hv_i2
      · have hle_next : (⟨τ'.val + 1, hτ'1⟩ : Fin m') ≤ ⟨ℓ'.val - 1, by omega⟩ :=
          Fin.mk_le_mk.mpr (by omega)
        have hj'_gt : j' ⟨τ'.val + 1, hτ'1⟩ < p' :=
          lt_of_le_of_lt (hmono'.monotone hle_next) (hℓ'_lo (by omega))
        have hi2_lt_p' : i₂ < p' := lt_of_le_of_lt (hi2_le' hτ'1) hj'_gt
        rcases le_or_gt p' (j ⟨τ.val + 1, hτ1⟩) with hp_le | hp_gt
        · have hi2_lt_j : i₂ < j ⟨τ.val + 1, hτ1⟩ := lt_of_lt_of_le hi2_lt_p' hp_le
          have hdel := deleteAt_xp_eq_runEnd_of_mem hj (r := ⟨τ.val + 1, hτ1⟩)
            (fun _ ↦ by rw [show (⟨(τ.val + 1) - 1, by omega⟩ : Fin m) = τ from Fin.ext rfl, hjτ]
                        exact lt_trans hi12 hi2_lt_p')
            hp_le (fun k hk1 _ ↦ hx_gt k (lt_of_lt_of_le hi2_lt_p' hk1))
          have hv_j : v ∈ ePair x x' (j i) (j ⟨τ.val + 1, hτ1⟩) := by
            rwa [ePair_def, ← hdel, ← ePair_def]
          have hd_le := dist_le_four_of_mem_ePair hv_j
          rw [hdist_step hi hi2_lt_j] at hd_le
          refine Or.inr (Or.inr ?_)
          dsimp [P₃]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi2_lt_j h]
          exact Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, by omega⟩, hv_j⟩
        · obtain ⟨r, _, hr_lo, hr_hi⟩ := hj.mem_run_of_runIndex p'
          have hr_ge : τ.val + 2 ≤ r.val := by
            by_contra hlt
            have hle_next_x : r ≤ ⟨τ.val + 1, hτ1⟩ := Fin.mk_le_mk.mpr (by omega)
            exact not_lt_of_ge (le_trans hr_hi (hmono.monotone hle_next_x)) hp_gt
          have hi2_jr : i₂ < j r :=
            lt_of_le_of_lt (hi2_le hτ1) (hmono (Fin.mk_lt_mk.mpr (by omega)))
          have hdel := deleteAt_xp_eq_runEnd_of_mem hj hr_lo hr_hi
            (fun k hk1 _ ↦ hx_gt k (lt_of_lt_of_le hi2_lt_p' hk1))
          have hv_r : v ∈ ePair x x' (j i) (j r) := by rwa [ePair_def, ← hdel, ← ePair_def]
          refine Or.inl (Or.inl (Or.inl ?_))
          by_cases hri : r = i
          · subst hri
            exact Finset.mem_biUnion.mpr
              ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_ge⟩, hv_r⟩
          · have hs : diffSupp x x' \ Finset.uIcc (j i) (j r) = {i₁, i₂} := by
              rcases le_total (j i) (j r) with hle | hle
              · rw [Finset.uIcc_of_le hle]; exact sdiff_pair_gt_i2 hS hi12 hi2_ji
              · rw [Finset.uIcc_of_ge hle]; exact sdiff_pair_gt_i2 hS hi12 hi2_jr
            have hcol := collapse_ePair_disjoint_range hj hi12 hS (Ne.symm hri)
              (Or.inr fun a ha ↦ by
                have ha_v : τ.val + 2 ≤ a.val := by
                  rcases min_le_iff.mp ha with h | h <;>
                    [exact le_trans hi h; exact le_trans hr_ge h]
                exact ⟨by omega, le_trans (hi2_le hτ1)
                  (hmono.monotone (Fin.mk_le_mk.mpr (by dsimp; omega)))⟩)
              (dist_same_side hi12 hj hs fun k hk1 _ ↦
                hx_gt k (lt_of_lt_of_le (lt_min hi2_ji hi2_jr) hk1))
            rcases Finset.mem_union.mp (hcol hv_r) with hw | hw
            · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hw⟩
            · exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_ge⟩, hw⟩

/-- Volume upper bound in terms of $\xi^{q,n-1}_{d',2}$ for the one-sided cross-deletion
equality case in Section III.B. -/
theorem one_sided_card_le_xi {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂)
    (hd2 : TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁) (hn : 4 ≤ n) :
    (delSubBallInter 1 2 x x').card ≤
      xi0 q (n - 1) 2 + 2 * xi q (n - 1) 1 2 + (numRuns x + 3) * xi q (n - 1) 2 2 +
        20 * xi q (n - 1) 3 2 := by
  have hq : 2 ≤ q := two_le_q_of_pos_hammingDist
    (by rw [← card_diffSupp_eq_hammingDist, hS, Finset.card_pair hi12.ne]; omega)
  let j := runEnd x; let j' := runEnd x'
  have hj := isRunEndpoints_runEnd x; have hj' := isRunEndpoints_runEnd x'
  let τ : Fin (numRuns x) := ⟨runIndex x i₁, runIndex_lt_numRuns x i₁⟩
  let τ' : Fin (numRuns x') := ⟨runIndex x' i₁, runIndex_lt_numRuns x' i₁⟩
  have hτ_val : τ.val = runIndex x i₁ := rfl
  have hτ'_val : τ'.val = runIndex x' i₁ := rfl
  obtain ⟨hjτ, hτ1, hi2_le, _, hτ'1, _, _, hdel_xp1, _⟩ :=
    one_sided_runEndpoints hj hj' hS hi12 hd1
  obtain ⟨hx_lt, hx_gt, _⟩ := one_sided_form hS hi12 hd1
  obtain ⟨hdl1, _, _, _⟩ := one_sided_deltaLeft_i1_i2 hS hi12 hd1 hd2
  obtain ⟨A, hA_card, hA_sub⟩ := one_sided_left_subset hj hj' hS hi12 hd1
  obtain ⟨A', hA'_card, hA'_sub⟩ := one_sided_right_subset hj hj' hS hi12 hd1 hd2
  let L := (Finset.univ.filter (fun ℓ : Fin (numRuns x) ↦ ℓ.val < τ.val)).biUnion
    (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ))
  let R := (Finset.univ.filter (fun ℓ : Fin (numRuns x) ↦ τ.val + 2 ≤ ℓ.val)).biUnion
    (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ))
  let B₁ := runEPair x x' j j' ((τ.val : ℤ) - 1) (τ'.val : ℤ)
  let B₂ := runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)
  let B₃ := runEPair x x' j j' ((τ.val : ℤ) + 2) (τ'.val : ℤ)
  have hsub : delSubBallInter 1 2 x x' ⊆
      L ∪ R ∪ eSingle x x' i₁ ∪ eSingle x x' i₂ ∪ B₁ ∪ B₂ ∪ B₃ ∪ A ∪ A' := by
    intro v hv; rw [one_sided_decomp hj hS hi12 hd1] at hv
    simp only [Finset.mem_union] at hv ⊢
    rcases hv with (hvL | (hvi1 | hvi2)) | hvR
    · have hv' := hA_sub hvL; simp only [Finset.mem_union] at hv'
      rcases hv' with (((hL | hi1) | hB1) | hB2) | hA
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hL)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi1))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hB1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hB2)))
      · exact Or.inl (Or.inr hA)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hvi1))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hvi2)))))
    · have hv' := hA'_sub hvR; simp only [Finset.mem_union] at hv'
      rcases hv' with ((hR | hi1) | hB3) | hA'
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hR)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi1))))))
      · exact Or.inl (Or.inl (Or.inr hB3))
      · exact Or.inr hA'
  have hL_f : (Finset.univ.filter (fun ℓ : Fin (numRuns x) ↦ ℓ.val < τ.val)).card ≤ τ.val := by
    refine le_trans (Finset.card_le_card_of_injOn Fin.val
      (fun ℓ hℓ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2)
      (fun _ _ _ _ h ↦ Fin.ext h)) (Finset.card_range τ.val).le
  have hL_card : L.card ≤ τ.val * xi q (n - 1) 2 2 := by
    refine le_trans (card_biUnion_filter_le _ _ _ fun ℓ hℓ ↦ ?_) (Nat.mul_le_mul_right _ hL_f)
    have hjℓ : j ℓ < i₁ := hjτ ▸ (isRunEndpoints_def x j ▸ hj).1
      (Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hℓ).2)
    exact card_ePair_le_xi_two_two hq hn (by
      rw [dist_same_side hi12 hj
        (by rw [Finset.uIcc_of_le le_rfl]; exact sdiff_pair_lt_i1 hS hi12 hjℓ)
        fun k _ hk2 ↦ hx_lt k (lt_of_le_of_lt (by simpa using hk2) hjℓ)]; omega)
  have hR_f : (Finset.univ.filter
      (fun ℓ : Fin (numRuns x) ↦ τ.val + 2 ≤ ℓ.val)).card ≤ numRuns x - (τ.val + 2) := by
    refine le_trans (Finset.card_le_card_of_injOn (fun ℓ ↦ ℓ.val - (τ.val + 2))
      (fun ℓ hℓ ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_filter.mp hℓ).2; have := ℓ.isLt; dsimp only; omega))
      (fun a ha b hb heq ↦ Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        dsimp only at heq; omega))) (Finset.card_range _).le
  have hR_card : R.card ≤ (numRuns x - (τ.val + 2)) * xi q (n - 1) 2 2 := by
    refine le_trans (card_biUnion_filter_le _ _ _ fun ℓ hℓ ↦ ?_) (Nat.mul_le_mul_right _ hR_f)
    have hi2_ℓ : i₂ < j ℓ := lt_of_le_of_lt (hi2_le hτ1)
      ((isRunEndpoints_def x j ▸ hj).1
        (Fin.mk_lt_mk.mpr (by have := (Finset.mem_filter.mp hℓ).2; omega)))
    exact card_ePair_le_xi_two_two hq hn (by
      rw [dist_same_side hi12 hj
        (by rw [Finset.uIcc_of_le le_rfl]; exact sdiff_pair_gt_i2 hS hi12 hi2_ℓ)
        fun k hk1 _ ↦ hx_gt k (lt_of_lt_of_le hi2_ℓ (by simpa using hk1))]; omega)
  have hB1 : B₁.card ≤ xi q (n - 1) 2 2 := by
    dsimp [B₁]
    by_cases hb : 0 ≤ (τ.val : ℤ) - 1 ∧ (τ.val : ℤ) - 1 < numRuns x ∧
        0 ≤ (τ'.val : ℤ) ∧ (τ'.val : ℤ) < numRuns x'
    · rw [runEPair_of_bounds x x' j j' hb,
        show (⟨(τ'.val : ℤ).toNat, by omega⟩ : Fin (numRuns x')) = τ' from Fin.ext rfl,
        ePair_def, hdel_xp1, ← ePair_def]
      exact card_ePair_le_xi_two_two hq hn
        (by rw [one_sided_dist_lt_i1_i1 hj hS hi12 hd1 (by dsimp; omega)]; dsimp; omega)
    · rw [runEPair_eq_empty_of_out x x' j j' hb]; simp
  have hB2 : B₂.card ≤ xi q (n - 1) 2 2 := by
    dsimp [B₂]
    by_cases hb : 0 ≤ (τ.val : ℤ) - 1 ∧ (τ.val : ℤ) - 1 < numRuns x ∧
        0 ≤ (τ'.val : ℤ) + 2 ∧ (τ'.val : ℤ) + 2 < numRuns x'
    · rw [runEPair_of_bounds x x' j j' hb]
      exact card_ePair_le_xi_two_two hq hn
        (by rw [one_sided_dist_cross_lr hj hj' hS hi12 hd1 (by dsimp; omega) (by dsimp; omega)]
            dsimp; omega)
    · rw [runEPair_eq_empty_of_out x x' j j' hb]; simp
  have hB3 : B₃.card ≤ xi q (n - 1) 2 2 := by
    dsimp [B₃]
    by_cases hb : 0 ≤ (τ.val : ℤ) + 2 ∧ (τ.val : ℤ) + 2 < numRuns x ∧
        0 ≤ (τ'.val : ℤ) ∧ (τ'.val : ℤ) < numRuns x'
    · rw [runEPair_of_bounds x x' j j' hb,
        show (⟨(τ'.val : ℤ).toNat, by omega⟩ : Fin (numRuns x')) = τ' from Fin.ext rfl,
        ePair_def, hdel_xp1, ← ePair_def]
      exact card_ePair_le_xi_two_two hq hn
        (by rw [one_sided_dist_gt_i1 hj hS hi12 hd1 (by dsimp; omega)]; dsimp; omega)
    · rw [runEPair_eq_empty_of_out x x' j j' hb]; simp
  have hU : (delSubBallInter 1 2 x x').card ≤ L.card + R.card + (eSingle x x' i₁).card +
      (eSingle x x' i₂).card + B₁.card + B₂.card + B₃.card + A.card + A'.card := by
    have := Finset.card_le_card hsub
    have := Finset.card_union_le (L ∪ R ∪ eSingle x x' i₁ ∪ eSingle x x' i₂ ∪ B₁ ∪ B₂ ∪ B₃ ∪ A) A'
    have := Finset.card_union_le (L ∪ R ∪ eSingle x x' i₁ ∪ eSingle x x' i₂ ∪ B₁ ∪ B₂ ∪ B₃) A
    have := Finset.card_union_le (L ∪ R ∪ eSingle x x' i₁ ∪ eSingle x x' i₂ ∪ B₁ ∪ B₂) B₃
    have := Finset.card_union_le (L ∪ R ∪ eSingle x x' i₁ ∪ eSingle x x' i₂ ∪ B₁) B₂
    have := Finset.card_union_le (L ∪ R ∪ eSingle x x' i₁ ∪ eSingle x x' i₂) B₁
    have := Finset.card_union_le (L ∪ R ∪ eSingle x x' i₁) (eSingle x x' i₂)
    have := Finset.card_union_le (L ∪ R) (eSingle x x' i₁)
    have := Finset.card_union_le L R; omega
  have hi1 := (one_sided_eSingle_i1 hd1).2
  have hi2 := one_sided_eSingle_i2_card hS hi12 hd1 hd2 hn
  have hmul : (τ.val + (numRuns x - (τ.val + 2)) + 2 + 3) * xi q (n - 1) 2 2 ≤
      (numRuns x + 3) * xi q (n - 1) 2 2 :=
    Nat.mul_le_mul_right _ (by omega)
  calc (delSubBallInter 1 2 x x').card
      ≤ L.card + R.card + (eSingle x x' i₁).card + (eSingle x x' i₂).card +
          B₁.card + B₂.card + B₃.card + A.card + A'.card := hU
    _ ≤ τ.val * xi q (n - 1) 2 2 + (numRuns x - (τ.val + 2)) * xi q (n - 1) 2 2 +
          xi0 q (n - 1) 2 + (2 * xi q (n - 1) 1 2 + 2 * xi q (n - 1) 2 2 + 4 * xi q (n - 1) 3 2) +
          xi q (n - 1) 2 2 + xi q (n - 1) 2 2 + xi q (n - 1) 2 2 +
          9 * xi q (n - 1) 3 2 + 7 * xi q (n - 1) 3 2 := by omega
    _ = xi0 q (n - 1) 2 + 2 * xi q (n - 1) 1 2 +
          (τ.val + (numRuns x - (τ.val + 2)) + 2 + 3) * xi q (n - 1) 2 2 +
          20 * xi q (n - 1) 3 2 := by ring
    _ ≤ xi0 q (n - 1) 2 + 2 * xi q (n - 1) 1 2 + (numRuns x + 3) * xi q (n - 1) 2 2 +
          20 * xi q (n - 1) 3 2 := by omega

/-- Eq. (12): quadratic upper bound on
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')|$ in the one-sided cross-deletion equality case. -/
theorem eq1_pf_main_thm (q : ℕ) :
    ∃ C : ℤ, ∀ (n : ℕ) (x x' : Fin n → Fin q) (i₁ i₂ : Fin n),
      diffSupp x x' = {i₁, i₂} → i₁ < i₂ →
      ((TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂ ∧
          TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁) ∨
        (TauCeti.deleteAt x i₁ ≠ TauCeti.deleteAt x' i₂ ∧
          TauCeti.deleteAt x i₂ = TauCeti.deleteAt x' i₁)) →
      ((delSubBallInter 1 2 x x').card : ℤ) ≤
        ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C := by
  by_cases hq : 2 ≤ q
  · let P : ℕ → ℕ → Prop := fun n v ↦ ∃ x x' : Fin n → Fin q, ∃ i₁ i₂ : Fin n,
      diffSupp x x' = {i₁, i₂} ∧ i₁ < i₂ ∧
      ((TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂ ∧
          TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁) ∨
        (TauCeti.deleteAt x i₁ ≠ TauCeti.deleteAt x' i₂ ∧
          TauCeti.deleteAt x i₂ = TauCeti.deleteAt x' i₁)) ∧
      (delSubBallInter 1 2 x x').card = v
    have hA : (1 : ℤ) ≤ ((q : ℤ) - 1) ^ 2 := by
      have : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
      nlinarith
    obtain ⟨C, hC⟩ := final_bound_from_quad hq (((q : ℤ) - 1) ^ 2)
      (-(9 * (q : ℤ) ^ 2 + 14 * (q : ℤ) - 15)) (-(210 * (q : ℤ) - 198)) hA P
      (by
        rintro n hn v ⟨x, x', _, _, _, _, _, hv⟩
        rw [← hv]
        exact le_trans (card_delSubBallInter_le_pow x x')
          (Nat.pow_le_pow_right (by omega) (by omega)))
      (by
        rintro n hn v ⟨x, x', i₁, i₂, hS, hi12, hcond, hv⟩
        rw [← hv]
        have hmain : ∀ (y y' : Fin n → Fin q), diffSupp y y' = {i₁, i₂} →
            TauCeti.deleteAt y i₁ = TauCeti.deleteAt y' i₂ →
            TauCeti.deleteAt y i₂ ≠ TauCeti.deleteAt y' i₁ →
            2 * ((delSubBallInter 1 2 y y').card : ℤ) ≤
              2 * (((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
                (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ)) -
                (((q : ℤ) - 1) ^ 2 * (n : ℤ) ^ 2 +
                  (-(9 * (q : ℤ) ^ 2 + 14 * (q : ℤ) - 15)) * (n : ℤ) +
                  (-(210 * (q : ℤ) - 198))) := by
          intro y y' hyS hy1 hy2
          have hcard := one_sided_card_le_xi hyS hi12 hy1 hy2 hn
          have hm_le : ((numRuns y : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast numRuns_le_length y
          have h0 := xi0_two_sub_one_mul_two hq (by omega : 1 ≤ n)
          have h1 := xi_one_two_int hq (by omega : 2 ≤ n)
          have h2 := xi_two_two_int hq (by omega : 3 ≤ n)
          have h3 := congrArg (Nat.cast : ℕ → ℤ) (xi_three_two hq (n - 1))
          have hq1 : 6 ≤ 6 * q := by omega
          rw [Nat.cast_sub hq1] at h3; push_cast at h3
          have hcard_z : ((delSubBallInter 1 2 y y').card : ℤ) ≤
              ((xi0 q (n - 1) 2 : ℕ) : ℤ) + 2 * ((xi q (n - 1) 1 2 : ℕ) : ℤ) +
                (((numRuns y : ℕ) : ℤ) + 3) * ((xi q (n - 1) 2 2 : ℕ) : ℤ) +
                20 * ((xi q (n - 1) 3 2 : ℕ) : ℤ) := by exact_mod_cast hcard
          have hmul_le : (((numRuns y : ℕ) : ℤ) + 3) * ((xi q (n - 1) 2 2 : ℕ) : ℤ) ≤
              ((n : ℤ) + 3) * ((xi q (n - 1) 2 2 : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Int.natCast_nonneg _)
          nlinarith
        rcases hcond with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
        · exact hmain x x' hS hd1 hd2
        · rw [delSubBallInter_comm]
          exact hmain x' x ((diffSupp_comm x' x).trans hS) hd2.symm hd1.symm)
    exact ⟨C, fun n x x' i₁ i₂ hS hi12 hcond ↦ hC n _ ⟨x, x', i₁, i₂, hS, hi12, hcond, rfl⟩⟩
  · refine ⟨0, fun n x x' i₁ i₂ hS hi12 _ ↦ False.elim ?_⟩
    exact hq (two_le_q_of_pos_hammingDist
      (by rw [← card_diffSupp_eq_hammingDist, hS, Finset.card_pair hi12.ne]; omega))

end Papers.arxiv_2601_07547
