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
public import Papers.arxiv_2601_07547.OneSidedSwap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Swap Pairwise Error-Ball Intersection Bounds (Sections III.C and IV.A–C)

Formalizes the pairwise error-ball intersection upper bounds
$\big|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')\big| \le (q^2 - 1) n^2 - (3q^2 + 5q - 5) n + O_q(1)$
for all non-adjacent-swap sequence pairs $(\bm x, \bm x') \in \Sigma_q^n \times \Sigma_q^n$ with
$d_{\mathrm{H}}(\bm x, \bm x') \ge 2$ from Sections III.C and IV.A–C of Wentu Song, Kui Cai, and
Tony Q. S. Quek, *On the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution
Channel*, `arXiv:2601.07547v2`, combining with Section III.B (`OneSidedSwap.lean`) under standard
Lean axioms.

## Main declarations

* Unified Lemma-3 framework: `runPairSet`, `runPairSetLe`, `runPairSetGt`, `card_runPairSet_eq`,
  `card_delSubBallInter_le_sum_runPairSet`, `card_runPairSetLe_of_lt`, `card_runPairSetGt_of_lt`,
  `card_runPairSet_of_lt`, `card_runPairSetLe_eq`, `card_runPairSetGt_eq`,
  `card_runPairSet_of_five_le`.
* Sections III.C and IV.A–C (Tables 2–5 and `\label{eq2-pf-main-thm}`–`\label{eq5-pf-main-thm}`):
  `table2_bounds`, `eq2_pf_main_thm_xi`, `eq2_pf_main_thm_poly`, `eq2_pf_main_thm`,
  `table3_bounds`, `eq3_pf_main_thm_xi`, `eq3_pf_main_thm_poly`, `eq3_pf_main_thm`,
  `table4_bounds`, `eq4_pf_main_thm_xi`, `eq4_pf_main_thm_poly`, `eq4_pf_main_thm`,
  `table5_bounds`, `eq5_pf_main_thm_xi`, `eq5_pf_main_thm_poly`, `eq5_pf_main_thm`,
  and `non_swap_delSubBallInter_le`.

## Source correspondence

* Section III.C (lines 1508–1671), Table 2 & Eq. (13): `table2_bounds`, `eq2_pf_main_thm*`.
* Section IV.A (lines 1698–1852), Table 3 & Eq. (14): `table3_bounds`, `eq3_pf_main_thm*`.
* Section IV.B (lines 1853–1968), Table 4 & Eq. (15): `table4_bounds`, `eq4_pf_main_thm*`.
* Section IV.C (lines 1970–2089), Table 5 & Eq. (16): `table5_bounds`, `eq5_pf_main_thm*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Common Cardinality Helpers -/

private lemma two_le_q_of_pos_hammingDist {n q : ℕ} {x x' : Fin n → Fin q}
    (h : 0 < hammingDist x x') : 2 ≤ q := by
  by_contra hlt
  have heq : x = x' := funext fun k ↦
    Fin.ext (by have := (x k).isLt; have := (x' k).isLt; omega)
  rw [heq, hammingDist_self] at h; omega

private lemma le_n_of_hammingDist {n q : ℕ} (x x' : Fin n → Fin q) :
    hammingDist x x' ≤ n := by
  simpa [card_diffSupp_eq_hammingDist] using Finset.card_le_univ (diffSupp x x')

private lemma card_delSubBallInter_le_pow {n q : ℕ} (x x' : Fin n → Fin q) :
    (delSubBallInter 1 2 x x').card ≤ q ^ (n - 1) := by
  simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ (delSubBallInter 1 2 x x')

private lemma sdiff_pair_eq_empty {n : ℕ} {S : Finset (Fin n)} {i₁ i₂ a b : Fin n}
    (hS : S = {i₁, i₂}) (ha1 : a ≤ i₁) (hi12 : i₁ < i₂) (hi2b : i₂ ≤ b) :
    S \ Finset.Icc a b = ∅ := by
  rw [hS, Finset.sdiff_eq_empty_iff_subset]; intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · exact Finset.mem_Icc.mpr ⟨ha1, le_trans hi12.le hi2b⟩
  · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_Icc.mpr ⟨le_trans ha1 hi12.le, hi2b⟩

/-! ### Unified Lemma-3 Run-Endpoint Pair-Counting Framework -/

/-- Run-endpoint index pairs $(r, r')$ with `|diffSupp x x' \ uIcc (j r) (j' r')| = k` and
deleted Hamming distance `d'`. -/
def runPairSet {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (k d' : ℕ) : Finset (Fin m × Fin m') :=
  Finset.univ.filter fun p ↦
    (diffSupp x x' \ Finset.uIcc (j p.1) (j' p.2)).card = k ∧
      hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d'

theorem runPairSet_def {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (k d' : ℕ) :
    runPairSet x x' j j' k d' =
      Finset.univ.filter fun p ↦
        (diffSupp x x' \ Finset.uIcc (j p.1) (j' p.2)).card = k ∧
          hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d' := by rfl

@[simp, grind =]
theorem mem_runPairSet {n q m m' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n} {k d' : ℕ} {p : Fin m × Fin m'} :
    p ∈ runPairSet x x' j j' k d' ↔
      (diffSupp x x' \ Finset.uIcc (j p.1) (j' p.2)).card = k ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d' := by
  simp only [runPairSet_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Run-endpoint index pairs in `runPairSet` with $j_r \le j'_{r'}$. -/
def runPairSetLe {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (k d' : ℕ) : Finset (Fin m × Fin m') :=
  (runPairSet x x' j j' k d').filter fun p ↦ j p.1 ≤ j' p.2

theorem runPairSetLe_def {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (k d' : ℕ) :
    runPairSetLe x x' j j' k d' =
      (runPairSet x x' j j' k d').filter fun p ↦ j p.1 ≤ j' p.2 := by rfl

@[simp, grind =]
theorem mem_runPairSetLe {n q m m' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n} {k d' : ℕ} {p : Fin m × Fin m'} :
    p ∈ runPairSetLe x x' j j' k d' ↔ p ∈ runPairSet x x' j j' k d' ∧ j p.1 ≤ j' p.2 := by
  rw [runPairSetLe_def, Finset.mem_filter]

/-- Run-endpoint index pairs in `runPairSet` with $j_r > j'_{r'}$. -/
def runPairSetGt {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (k d' : ℕ) : Finset (Fin m × Fin m') :=
  (runPairSet x x' j j' k d').filter fun p ↦ j' p.2 < j p.1

theorem runPairSetGt_def {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (k d' : ℕ) :
    runPairSetGt x x' j j' k d' =
      (runPairSet x x' j j' k d').filter fun p ↦ j' p.2 < j p.1 := by rfl

@[simp, grind =]
theorem mem_runPairSetGt {n q m m' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n} {k d' : ℕ} {p : Fin m × Fin m'} :
    p ∈ runPairSetGt x x' j j' k d' ↔ p ∈ runPairSet x x' j j' k d' ∧ j' p.2 < j p.1 := by
  rw [runPairSetGt_def, Finset.mem_filter]

/-- Decomposition of `|runPairSet|` into $j_r \le j'_{r'}$ and $j_r > j'_{r'}$. -/
theorem card_runPairSet_eq {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (k d' : ℕ) :
    (runPairSet x x' j j' k d').card =
      (runPairSetLe x x' j j' k d').card + (runPairSetGt x x' j j' k d').card := by
  have hunion : runPairSet x x' j j' k d' =
      runPairSetLe x x' j j' k d' ∪ runPairSetGt x x' j j' k d' := by
    ext p; simp only [runPairSetLe, runPairSetGt, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp ↦ (le_or_gt (j p.1) (j' p.2)).elim (fun h ↦ Or.inl ⟨hp, h⟩)
      (fun h ↦ Or.inr ⟨hp, h⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (runPairSetLe x x' j j' k d') (runPairSetGt x x' j j' k d') :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_sdiff_uIcc_le_dist {n q : ℕ} {x x' : Fin n → Fin q} (a b : Fin n) :
    (diffSupp x x' \ Finset.uIcc a b).card ≤
      hammingDist (TauCeti.deleteAt x a) (TauCeti.deleteAt x' b) := by
  rcases le_or_gt a b with hle | hgt
  · rw [Finset.uIcc_of_le hle, hammingDist_deleteAt_of_le x x' hle]; exact Nat.le_add_right _ _
  · rw [Finset.uIcc_of_ge hgt.le, hammingDist_deleteAt_of_gt x x' hgt]; exact Nat.le_add_right _ _

/-- Upper bound on `|B^{\mathrm{DS}}_{1,2}(x, x')|` via `runPairSet` summed over $k \le \min(d, 4)$
and $d' \in \{0, 1, 2, 3, 4\}$. -/
theorem card_delSubBallInter_le_sum_runPairSet {n q m m' d : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hd : hammingDist x x' = d) :
    (delSubBallInter 1 2 x x').card ≤
      (∑ k ∈ Finset.Icc 0 (min d 4), (runPairSet x x' j j' k 0).card) * xi0 q (n - 1) 2 +
      (∑ k ∈ Finset.Icc 0 (min d 4), (runPairSet x x' j j' k 1).card) * xi q (n - 1) 1 2 +
      (∑ k ∈ Finset.Icc 0 (min d 4), (runPairSet x x' j j' k 2).card) * xi q (n - 1) 2 2 +
      (∑ k ∈ Finset.Icc 0 (min d 4), (runPairSet x x' j j' k 3).card) * xi q (n - 1) 3 2 +
      (∑ k ∈ Finset.Icc 0 (min d 4), (runPairSet x x' j j' k 4).card) * xi q (n - 1) 4 2 := by
  have hcov := (delSubBallInter_one_eq_biUnion_of_const_cover 2 x x' j j'
    hj.const_cover hj'.const_cover).2
  have hle1 : (delSubBallInter 1 2 x x').card ≤
      ∑ p : Fin m × Fin m', (ePair x x' (j p.1) (j' p.2)).card := by
    rw [hcov]
    refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum fun r _ ↦
      Finset.card_biUnion_le) ?_)
    rw [Fintype.sum_prod_type]
    refine le_of_eq (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_)
    rw [ePair_def, ePairS_def]
  let w : ℕ → ℕ := fun d' ↦ if d' = 0 then xi0 q (n - 1) 2 else xi q (n - 1) d' 2
  have hterm : ∀ p : Fin m × Fin m', (ePair x x' (j p.1) (j' p.2)).card ≤
      ∑ d' ∈ Finset.Icc 0 4, ∑ k ∈ Finset.Icc 0 (min d 4),
        if p ∈ runPairSet x x' j j' k d' then w d' else 0 := fun p ↦ by
    set dp := hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2))
    set kp := (diffSupp x x' \ Finset.uIcc (j p.1) (j' p.2)).card
    by_cases h4 : 4 < dp
    · rw [ePair_def, lem_sub_int_size_of_gt rfl h4]; exact Nat.zero_le _
    · have hdp4 : dp ≤ 4 := by omega
      have hkd : kp ≤ d := by
        rw [← hd, ← card_diffSupp_eq_hammingDist]; exact Finset.card_le_card Finset.sdiff_subset
      have hk4 : kp ≤ 4 := le_trans (card_sdiff_uIcc_le_dist _ _) hdp4
      have hp_mem : p ∈ runPairSet x x' j j' kp dp :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
      have hcard_e : (ePair x x' (j p.1) (j' p.2)).card = w dp := by
        rcases Nat.eq_zero_or_pos dp with hd0 | hd1
        · have heq := hammingDist_eq_zero.mp hd0
          rw [ePair_def, heq, subBallInter_self, card_subBallFinset]; simp [w, hd0]
        · have hdp_eq : hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) =
              dp := rfl
          rw [ePair_def, card_subBallInter_eq_xi 2 hdp_eq hd1]
          simp [w, Nat.ne_of_gt hd1]
      rw [hcard_e]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hdp4⟩))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_min hkd hk4⟩))
      simp [hp_mem]
  have hsum := le_trans hle1 (Finset.sum_le_sum fun p _ ↦ hterm p)
  rw [Finset.sum_comm] at hsum
  have hinner : ∀ d' : ℕ, (∑ p : Fin m × Fin m', ∑ k ∈ Finset.Icc 0 (min d 4),
      if p ∈ runPairSet x x' j j' k d' then w d' else 0) =
      (∑ k ∈ Finset.Icc 0 (min d 4), (runPairSet x x' j j' k d').card) * w d' := fun d' ↦ by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul]
  simp_rw [hinner] at hsum
  have h5 : (Finset.Icc 0 4 : Finset ℕ) = {0, 1, 2, 3, 4} := by decide
  rw [h5] at hsum
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    w, ↓reduceIte] at hsum
  simpa [add_assoc] using hsum

private lemma diffSuppEmb_comm_apply {n q d : ℕ} (x x' : Fin n → Fin q)
    (hd : hammingDist x x' = d) (hd' : hammingDist x' x = d) (s : Fin d) :
    diffSuppEmb x' x hd' s = diffSuppEmb x x' hd s := by
  have h : ⇑(diffSuppEmb x x' hd) =
      ⇑((diffSupp x' x).orderEmbOfFin (by rw [card_diffSupp_eq_hammingDist, hd'])) :=
    Finset.orderEmbOfFin_unique (by rw [card_diffSupp_eq_hammingDist, hd'])
      (fun t ↦ by rw [diffSupp_comm]; exact diffSuppEmb_mem x x' hd t)
      (diffSuppEmb_strictMono x x' hd)
  rw [diffSuppEmb_def x' x hd']
  exact (congrFun h s).symm

/-- Unified bound on `|runPairSetLe|` for $k < d$ via Part 4 of Lemma 3. -/
theorem card_runPairSetLe_of_lt {n q m m' d k d' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hd : hammingDist x x' = d) (hk : k < d) :
    (runPairSetLe x x' j j' k d').card ≤
      ∑ t : Fin (k + 1),
        let lam : Fin d := ⟨t.val, by omega⟩
        let lam' : Fin d := ⟨t.val + (d - 1 - k), by omega⟩
        if d' < k + deltaRight x x' (diffSuppEmb x x' hd lam) (diffSuppEmb x x' hd lam') then 0
        else d' - k - deltaRight x x' (diffSuppEmb x x' hd lam) (diffSuppEmb x x' hd lam') + 1 := by
  let i := diffSuppEmb x x' hd
  have hi_mono := diffSuppEmb_strictMono x x' hd
  have hi_supp := image_univ_diffSuppEmb x x' hd
  let B : Fin (k + 1) → Finset (Fin m × Fin m') := fun t ↦
    let lam : Fin d := ⟨t.val, by omega⟩
    let lam' : Fin d := ⟨t.val + (d - 1 - k), by omega⟩
    Finset.univ.filter fun p ↦
      (∀ h : 0 < lam.val, i ⟨lam.val - 1, by omega⟩ < j p.1) ∧ j p.1 ≤ i lam ∧
        i lam' ≤ j' p.2 ∧ (∀ h : lam'.val + 1 < d, j' p.2 < i ⟨lam'.val + 1, h⟩) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d'
  have hsub : runPairSetLe x x' j j' k d' ⊆ Finset.univ.biUnion B := fun p hp ↦ by
    simp only [runPairSetLe, runPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨hcard, hdist⟩, hle⟩
    rw [Finset.uIcc_of_le hle] at hcard
    let S_in := Finset.univ.filter fun s : Fin d ↦ j p.1 ≤ i s ∧ i s ≤ j' p.2
    have hsdiff : diffSupp x x' \ Finset.Icc (j p.1) (j' p.2) = (Finset.univ \ S_in).image i := by
      ext q; rw [← hi_supp, Finset.mem_sdiff, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨⟨s, _, rfl⟩, hnot⟩
        exact ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs ↦ hnot
          (Finset.mem_Icc.mpr (Finset.mem_filter.mp hs).2)⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩; rw [Finset.mem_sdiff] at hs
        exact ⟨⟨s, Finset.mem_univ _, rfl⟩, fun hq ↦
          hs.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hq⟩)⟩
    rw [hsdiff, Finset.card_image_of_injective _ hi_mono.injective,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin] at hcard
    have hSin_le : S_in.card ≤ d := by simpa using Finset.card_le_univ S_in
    have hSin_ne : S_in.Nonempty := Finset.card_pos.mp (by omega)
    let lam := S_in.min' hSin_ne
    let lam' := S_in.max' hSin_ne
    have hlam_mem := (Finset.mem_filter.mp (Finset.min'_mem S_in hSin_ne)).2
    have hlam'_mem := (Finset.mem_filter.mp (Finset.max'_mem S_in hSin_ne)).2
    have hIcc : S_in = Finset.Icc lam lam' := by
      ext s; simp only [Finset.mem_Icc]
      refine ⟨fun hs ↦ ⟨Finset.min'_le _ _ hs, Finset.le_max' _ _ hs⟩, fun ⟨h1, h2⟩ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          le_trans hlam_mem.1 (hi_mono.monotone h1), le_trans (hi_mono.monotone h2) hlam'_mem.2⟩⟩
    have hlam_le : lam ≤ lam' := Finset.min'_le _ _ (Finset.max'_mem S_in hSin_ne)
    have hlam_v : lam.val ≤ lam'.val := hlam_le
    rw [hIcc, Fin.card_Icc] at hcard
    have hlam_k : lam.val ≤ k := by omega
    let t : Fin (k + 1) := ⟨lam.val, by omega⟩
    have ht1 : (⟨t.val, by omega⟩ : Fin d) = lam := Fin.ext rfl
    have ht2 : (⟨t.val + (d - 1 - k), by omega⟩ : Fin d) = lam' := Fin.ext (by dsimp [t]; omega)
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, hdist⟩⟩
    · intro hpos
      have hpos' : 0 < lam.val := by simpa [t] using hpos
      have hi_eq : (⟨(⟨t.val, by omega⟩ : Fin d).val - 1, by omega⟩ : Fin d) =
          ⟨lam.val - 1, by omega⟩ := Fin.ext rfl
      rw [hi_eq]
      let s₀ : Fin d := ⟨lam.val - 1, by omega⟩
      have hs₀_not : s₀ ∉ S_in := fun hs ↦
        not_le_of_gt (Fin.lt_def.mpr (Nat.sub_lt hpos' Nat.one_pos)) (Finset.min'_le _ _ hs)
      have hs₀_lt : s₀ < lam := Fin.lt_def.mpr (Nat.sub_lt hpos' Nat.one_pos)
      have hs₀_le : i s₀ ≤ j' p.2 :=
        le_trans (hi_mono.monotone (le_trans hs₀_lt.le hlam_le)) hlam'_mem.2
      by_contra hge; push Not at hge
      exact hs₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hs₀_le⟩)
    · exact ht1.symm ▸ hlam_mem.1
    · exact ht2.symm ▸ hlam'_mem.2
    · intro hlt
      have hlt' : lam'.val + 1 < d := by rw [← ht2]; exact hlt
      have hi_eq : (⟨(⟨t.val + (d - 1 - k), by omega⟩ : Fin d).val + 1, hlt⟩ : Fin d) =
          ⟨lam'.val + 1, hlt'⟩ := Fin.ext (by dsimp [t]; omega)
      rw [hi_eq]
      let s₁ : Fin d := ⟨lam'.val + 1, hlt'⟩
      have hs₁_not : s₁ ∉ S_in := fun hs ↦
        not_le_of_gt (Fin.lt_def.mpr (Nat.lt_succ_self lam'.val)) (Finset.le_max' _ _ hs)
      have hs₁_gt : lam' < s₁ := Fin.lt_def.mpr (Nat.lt_succ_self lam'.val)
      have hs₁_ge : j p.1 ≤ i s₁ :=
        le_trans hlam_mem.1 (hi_mono.monotone (le_trans hlam_le hs₁_gt.le))
      by_contra hle'; push Not at hle'
      exact hs₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_ge, hle'⟩)
  refine le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t _ ↦ ?_))
  let lam : Fin d := ⟨t.val, by omega⟩
  let lam' : Fin d := ⟨t.val + (d - 1 - k), by omega⟩
  have hlam : lam ≤ lam' := Fin.mk_le_mk.mpr (Nat.le_add_right _ _)
  have hcard_i : (diffSupp x x' \ Finset.Icc (i lam) (i lam')).card = k := by
    rw [card_diffSupp_sdiff_Icc_eq hi_mono hi_supp hlam]; dsimp [lam, lam']; omega
  dsimp only [B]; split_ifs with hlt
  · rw [lem_dtn_jpj_run_four_empty hj hj' hi_mono hi_supp hlam (by rwa [hcard_i])]
  · exact (lem_dtn_jpj_run_four_card hj hj' hi_mono hi_supp hlam d').trans (by rw [hcard_i])

/-- Symmetric unified bound on `|runPairSetGt|` for $k < d$ via word/role symmetry. -/
theorem card_runPairSetGt_of_lt {n q m m' d k d' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hd : hammingDist x x' = d) (hk : k < d) :
    (runPairSetGt x x' j j' k d').card ≤
      ∑ t : Fin (k + 1),
        let lam : Fin d := ⟨t.val, by omega⟩
        let lam' : Fin d := ⟨t.val + (d - 1 - k), by omega⟩
        if d' < k + deltaLeft x x' (diffSuppEmb x x' hd lam) (diffSuppEmb x x' hd lam') then 0
        else d' - k - deltaLeft x x' (diffSuppEmb x x' hd lam) (diffSuppEmb x x' hd lam') + 1 := by
  have hd' : hammingDist x' x = d := by rwa [hammingDist_comm]
  have hle : (runPairSetGt x x' j j' k d').card ≤ (runPairSetLe x' x j' j k d').card := by
    refine Finset.card_le_card_of_injOn Prod.swap (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
    simp only [runPairSetGt, runPairSetLe, runPairSet, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    refine ⟨⟨?_, ?_⟩, hp.2.le⟩
    · rw [diffSupp_comm, Finset.uIcc_comm]; exact hp.1.1
    · rw [hammingDist_comm]; exact hp.1.2
  refine hle.trans (le_trans (card_runPairSetLe_of_lt hj' hj hd' hk) (le_of_eq ?_))
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only
  rw [deltaLeft_eq_deltaRight_swap, diffSuppEmb_comm_apply x x' hd hd',
    diffSuppEmb_comm_apply x x' hd hd']

/-- Coarse $k < d$ bound `2 * (k + 1) * (if d' < k then 0 else d' - k + 1)` on `|runPairSet|`. -/
theorem card_runPairSet_of_lt {n q m m' d k d' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hd : hammingDist x x' = d) (hk : k < d) :
    (runPairSet x x' j j' k d').card ≤
      2 * (k + 1) * (if d' < k then 0 else d' - k + 1) := by
  let B := if d' < k then 0 else d' - k + 1
  have hterm : ∀ a : ℕ, (if d' < k + a then 0 else d' - k - a + 1) ≤ B := fun a ↦ by
    dsimp [B]; split_ifs <;> omega
  have h1 := (card_runPairSetLe_of_lt hj hj' hd hk).trans
    (Finset.sum_le_sum fun t _ ↦ hterm _)
  have h2 := (card_runPairSetGt_of_lt hj hj' hd hk).trans
    (Finset.sum_le_sum fun t _ ↦ hterm _)
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1 h2
  calc (runPairSet x x' j j' k d').card
      = (runPairSetLe x x' j j' k d').card + (runPairSetGt x x' j j' k d').card :=
        card_runPairSet_eq x x' j j' k d'
    _ ≤ (k + 1) * B + (k + 1) * B := Nat.add_le_add h1 h2
    _ = 2 * (k + 1) * B := by ring

private lemma sdiff_card_eq_iff_disjoint {n : ℕ} {S T : Finset (Fin n)} :
    (S \ T).card = S.card ↔ Disjoint S T := by
  constructor
  · intro h; rw [← Finset.sdiff_eq_self_iff_disjoint]
    exact Finset.eq_of_subset_of_card_le Finset.sdiff_subset h.ge
  · intro h; rw [Finset.sdiff_eq_self_of_disjoint h]

/-- Lemma 3 (Parts 1–3) bound for `runPairSetLe` when $k = d$. -/
theorem card_runPairSetLe_eq {n q m m' d d' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hd : hammingDist x x' = d) :
    (runPairSetLe x x' j j' d d').card ≤ if d' < d then 0 else n - d := by
  have hS : (diffSupp x x').card = d := by rw [card_diffSupp_eq_hammingDist, hd]
  split_ifs with hlt
  · rw [← lem_dtn_jpj_run_one_card j j' hd hlt]
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [runPairSetLe, runPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨sdiff_card_eq_iff_disjoint.mp (hp.1.1.trans hS.symm), hp.1.2⟩
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · refine le_trans (Finset.card_le_card fun p hp ↦ ?_) (lem_dtn_jpj_run_two_card hj hj' hd)
      simp only [runPairSetLe, runPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨sdiff_card_eq_iff_disjoint.mp (hp.1.1.trans hS.symm), hp.1.2⟩
    · refine le_trans (Finset.card_le_card fun p hp ↦ ?_) (lem_dtn_jpj_run_three_lt hj hj' hd d')
      simp only [runPairSetLe, runPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hdisj : Disjoint (diffSupp x x') (Finset.Icc (j p.1) (j' p.2)) := by
        rw [← Finset.uIcc_of_le hp.2]; exact sdiff_card_eq_iff_disjoint.mp (hp.1.1.trans hS.symm)
      refine ⟨lt_of_le_of_ne hp.2 fun heq ↦ ?_, hdisj, hp.1.2⟩
      have h2 := (lem_dtn_jpj_run_two_iff hj hj' hd (by rwa [Finset.uIcc_of_le hp.2])).mpr heq
      omega

/-- Lemma 3 (Parts 1–3) bound for `runPairSetGt` when $k = d$. -/
theorem card_runPairSetGt_eq {n q m m' d d' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hd : hammingDist x x' = d) :
    (runPairSetGt x x' j j' d d').card ≤ if d' ≤ d then 0 else n - d := by
  have hS : (diffSupp x x').card = d := by rw [card_diffSupp_eq_hammingDist, hd]
  split_ifs with hle
  · rcases lt_or_eq_of_le hle with hlt | rfl
    · rw [← lem_dtn_jpj_run_one_card j j' hd hlt]
      refine Finset.card_le_card fun p hp ↦ ?_
      simp only [runPairSetGt, runPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨sdiff_card_eq_iff_disjoint.mp (hp.1.1.trans hS.symm), hp.1.2⟩
    · refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))
      intro p hp hgt
      rw [mem_runPairSet] at hp
      have heq := (lem_dtn_jpj_run_two_iff hj hj' hd
        (sdiff_card_eq_iff_disjoint.mp (hp.1.trans hS.symm))).mp hp.2
      exact ne_of_gt hgt heq
  · refine le_trans (Finset.card_le_card fun p hp ↦ ?_) (lem_dtn_jpj_run_three_gt hj hj' hd d')
    simp only [runPairSetGt, runPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [Finset.uIcc_of_ge hp.2.le] at hp
    exact ⟨hp.2, sdiff_card_eq_iff_disjoint.mp (hp.1.1.trans hS.symm), hp.1.2⟩

/-- For $d \ge 5$, `runPairSet x x' j j' k d'` vanishes whenever $k \ge 5$ and $d' \le 4$. -/
theorem card_runPairSet_of_five_le {n q m m' k d' : ℕ} {x x' : Fin n → Fin q}
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (hk : 5 ≤ k) (hd' : d' ≤ 4) :
    (runPairSet x x' j j' k d').card = 0 := by
  rw [runPairSet_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p _ ⟨h1, h2⟩
  have := card_sdiff_uIcc_le_dist (x := x) (x' := x') (j p.1) (j' p.2); omega

/-! ### Shared Polynomial Reduction Helper -/

private lemma quad_neg_at_n {A B : ℤ} (hA : 1 ≤ A) (n : ℕ) :
    0 ≤ A * (n : ℤ) ^ 2 + B * (n : ℤ) + B ^ 2 := by
  have h1 : 0 ≤ (2 * A * (n : ℤ) + B) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (4 * A - 1) * B ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  have hmul : 4 * A * (A * (n : ℤ) ^ 2 + B * (n : ℤ) + B ^ 2) =
      (2 * A * (n : ℤ) + B) ^ 2 + (4 * A - 1) * B ^ 2 := by ring
  by_contra! h
  have := mul_neg_of_pos_of_neg (by omega : 0 < 4 * A) h; linarith

private lemma bound_from_exact_poly {q : ℕ} (hq : 2 ≤ q) (n_min : ℕ)
    (P : ℕ → ℕ → Prop)
    (hle : ∀ n : ℕ, n < n_min → ∀ v : ℕ, P n v → v ≤ q ^ (n - 1))
    (A B C0 : ℤ) (hA : 1 ≤ A)
    (hge : ∀ n : ℕ, n_min ≤ n → ∀ v : ℕ, P n v →
      (v : ℤ) ≤ ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
        (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) -
        (A * (n : ℤ) ^ 2 + B * (n : ℤ) + C0)) :
    ∃ C : ℤ, ∀ n : ℕ, ∀ v : ℕ, P n v →
      (v : ℤ) ≤ ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
        (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C := by
  let C_hi : ℤ := max 0 (B ^ 2 - C0)
  let C_lo : ℤ := (q : ℤ) ^ n_min + (n_min : ℤ) * (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5)
  refine ⟨max C_hi C_lo, fun n v hv ↦ ?_⟩
  by_cases hn : n_min ≤ n
  · have := hge n hn v hv
    have := quad_neg_at_n hA (B := B) n
    have : B ^ 2 - C0 ≤ max C_hi C_lo := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  · have hpow : (v : ℤ) ≤ (q : ℤ) ^ (n - 1) := by exact_mod_cast hle n (by omega) v hv
    have hpow2 : (q : ℤ) ^ (n - 1) ≤ (q : ℤ) ^ n_min :=
      Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))
    have hq2 : (2 : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hq
    have h1 : 0 ≤ ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    have hpos : 0 ≤ 3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5 := by nlinarith
    have h2 : (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) ≤
        (n_min : ℤ) * (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (show (n : ℤ) ≤ (n_min : ℤ) by omega) hpos
    have : C_lo ≤ max C_hi C_lo := le_max_right _ _
    dsimp only [C_lo] at this; linarith

/-! ### Section III.C: Table 2 and Eq. (13) ($d = 2$, Neither Cross-Deletion Equal) -/

/-- Table 2 row and column pair-count bounds for $d = 2$ when both
$\bm x_{[n]\setminus\{i_1\}} \neq \bm x'_{[n]\setminus\{i_2\}}$ and
$\bm x_{[n]\setminus\{i_2\}} \neq \bm x'_{[n]\setminus\{i_1\}}$. -/
theorem table2_bounds {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ ≠ TauCeti.deleteAt x' i₂)
    (hd2 : TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁) :
    (∀ d' : ℕ, (runPairSetLe x x' j j' 0 d').card ≤ if d' = 0 then 0 else d') ∧
    (∀ d' : ℕ, (runPairSetLe x x' j j' 1 d').card ≤ if d' = 0 then 0 else 2 * d') ∧
    (∀ d' : ℕ, (runPairSetLe x x' j j' 2 d').card ≤ if d' < 2 then 0 else n - 2) ∧
    (∀ d' : ℕ, (runPairSetGt x x' j j' 0 d').card ≤ if d' = 0 then 0 else d') ∧
    (∀ d' : ℕ, (runPairSetGt x x' j j' 1 d').card ≤ if d' = 0 then 0 else 2 * d') ∧
    (∀ d' : ℕ, (runPairSetGt x x' j j' 2 d').card ≤ if d' ≤ 2 then 0 else n - 2) ∧
    (∑ k ∈ Finset.Icc 0 2, (runPairSet x x' j j' k 0).card) = 0 ∧
    (∑ k ∈ Finset.Icc 0 2, (runPairSet x x' j j' k 1).card) ≤ 6 ∧
    (∑ k ∈ Finset.Icc 0 2, (runPairSet x x' j j' k 2).card) ≤ n + 10 ∧
    (∑ k ∈ Finset.Icc 0 2, (runPairSet x x' j j' k 3).card) ≤ 2 * n + 14 ∧
    (∑ k ∈ Finset.Icc 0 2, (runPairSet x x' j j' k 4).card) ≤ 2 * n + 20 := by
  have hd : hammingDist x x' = 2 := by
    rw [← card_diffSupp_eq_hammingDist, hS, Finset.card_pair hi12.ne]
  have hn2 : 2 ≤ n := by have := i₂.isLt; have : i₁.val < i₂.val := hi12; omega
  have hdr : 0 < deltaRight x x' i₁ i₂ := by
    have h0 : 0 < hammingDist (TauCeti.deleteAt x i₁) (TauCeti.deleteAt x' i₂) :=
      Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp hd1)
    rw [hammingDist_deleteAt_of_le x x' hi12.le, sdiff_pair_eq_empty hS le_rfl hi12 le_rfl,
      Finset.card_empty, zero_add] at h0; exact h0
  have hdl : 0 < deltaLeft x x' i₁ i₂ := by
    have h0 : 0 < hammingDist (TauCeti.deleteAt x i₂) (TauCeti.deleteAt x' i₁) :=
      Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp hd2)
    rw [hammingDist_deleteAt_of_gt x x' hi12, sdiff_pair_eq_empty hS le_rfl hi12 le_rfl,
      Finset.card_empty, zero_add] at h0; exact h0
  let emb := diffSuppEmb x x' hd
  have himg := image_univ_diffSuppEmb x x' hd
  have hemb0 : emb 0 = i₁ := by
    have h0m : emb 0 ∈ ({i₁, i₂} : Finset (Fin n)) :=
      hS ▸ himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h1m : emb 1 ∈ ({i₁, i₂} : Finset (Fin n)) :=
      hS ▸ himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hlt := diffSuppEmb_strictMono x x' hd (by decide : (0 : Fin 2) < 1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0m h1m
    rcases h0m with h0 | h0
    · exact h0
    · rcases h1m with h1 | h1
      · exfalso; rw [h0, h1] at hlt; exact lt_asymm hi12 hlt
      · exfalso; rw [h0, h1] at hlt; exact lt_irrefl _ hlt
  have hemb1 : emb 1 = i₂ := by
    have h1m : emb 1 ∈ ({i₁, i₂} : Finset (Fin n)) :=
      hS ▸ himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hlt := diffSuppEmb_strictMono x x' hd (by decide : (0 : Fin 2) < 1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1m
    rcases h1m with h1 | h1
    · exfalso; rw [hemb0, h1] at hlt; exact lt_irrefl _ hlt
    · exact h1
  have hL0 : ∀ d', (runPairSetLe x x' j j' 0 d').card ≤ if d' = 0 then 0 else d' := fun d' ↦ by
    refine (card_runPairSetLe_of_lt hj hj' hd (by omega)).trans ?_
    rw [Fin.sum_univ_one]
    have hl0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := Fin.ext rfl
    have hl1 : (⟨(0 : Fin 1).val + (2 - 1 - 0), by omega⟩ : Fin 2) = 1 := Fin.ext rfl
    dsimp only; rw [hl0, hl1, hemb0, hemb1]; split_ifs <;> omega
  have hG0 : ∀ d', (runPairSetGt x x' j j' 0 d').card ≤ if d' = 0 then 0 else d' := fun d' ↦ by
    refine (card_runPairSetGt_of_lt hj hj' hd (by omega)).trans ?_
    rw [Fin.sum_univ_one]
    have hl0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := Fin.ext rfl
    have hl1 : (⟨(0 : Fin 1).val + (2 - 1 - 0), by omega⟩ : Fin 2) = 1 := Fin.ext rfl
    dsimp only; rw [hl0, hl1, hemb0, hemb1]; split_ifs <;> omega
  have hL1 : ∀ d', (runPairSetLe x x' j j' 1 d').card ≤ if d' = 0 then 0 else 2 * d' := fun d' ↦ by
    refine (card_runPairSetLe_of_lt hj hj' hd (by omega)).trans ?_
    have hle : ∀ t : Fin 2, (if d' < 1 + deltaRight x x' (emb ⟨t.val, by omega⟩)
        (emb ⟨t.val + (2 - 1 - 1), by omega⟩) then 0
        else d' - 1 - deltaRight x x' (emb ⟨t.val, by omega⟩)
          (emb ⟨t.val + (2 - 1 - 1), by omega⟩) + 1) ≤ if d' = 0 then 0 else d' := fun t ↦ by
      split_ifs <;> omega
    refine (Finset.sum_le_sum fun t _ ↦ hle t).trans ?_
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]; split_ifs <;> omega
  have hG1 : ∀ d', (runPairSetGt x x' j j' 1 d').card ≤ if d' = 0 then 0 else 2 * d' := fun d' ↦ by
    refine (card_runPairSetGt_of_lt hj hj' hd (by omega)).trans ?_
    have hle : ∀ t : Fin 2, (if d' < 1 + deltaLeft x x' (emb ⟨t.val, by omega⟩)
        (emb ⟨t.val + (2 - 1 - 1), by omega⟩) then 0
        else d' - 1 - deltaLeft x x' (emb ⟨t.val, by omega⟩)
          (emb ⟨t.val + (2 - 1 - 1), by omega⟩) + 1) ≤ if d' = 0 then 0 else d' := fun t ↦ by
      split_ifs <;> omega
    refine (Finset.sum_le_sum fun t _ ↦ hle t).trans ?_
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]; split_ifs <;> omega
  have hL2 : ∀ d', (runPairSetLe x x' j j' 2 d').card ≤ if d' < 2 then 0 else n - 2 := fun d' ↦
    card_runPairSetLe_eq hj hj' hd
  have hG2 : ∀ d', (runPairSetGt x x' j j' 2 d').card ≤ if d' ≤ 2 then 0 else n - 2 := fun d' ↦
    card_runPairSetGt_eq hj hj' hd
  have hsum : ∀ d', ∑ k ∈ Finset.Icc 0 2, (runPairSet x x' j j' k d').card =
      ((runPairSetLe x x' j j' 0 d').card + (runPairSetGt x x' j j' 0 d').card) +
      ((runPairSetLe x x' j j' 1 d').card + (runPairSetGt x x' j j' 1 d').card) +
      ((runPairSetLe x x' j j' 2 d').card + (runPairSetGt x x' j j' 2 d').card) := fun d' ↦ by
    rw [show (Finset.Icc 0 2 : Finset ℕ) = {0, 1, 2} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      card_runPairSet_eq, add_assoc]
  refine ⟨hL0, hL1, hL2, hG0, hG1, hG2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum 0]
    have hl0 := hL0 0; have hl1 := hL1 0; have hl2 := hL2 0
    have hg0 := hG0 0; have hg1 := hG1 0; have hg2 := hG2 0
    simp only [↓reduceIte, show (0 : ℕ) < 2 by decide,
      show (0 : ℕ) ≤ 2 by decide] at hl0 hl1 hl2 hg0 hg1 hg2
    omega
  · rw [hsum 1]
    have hl0 := hL0 1; have hl1 := hL1 1; have hl2 := hL2 1
    have hg0 := hG0 1; have hg1 := hG1 1; have hg2 := hG2 1
    simp only [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) < 2 by decide,
      show (1 : ℕ) ≤ 2 by decide, ↓reduceIte] at hl0 hl1 hl2 hg0 hg1 hg2
    omega
  · rw [hsum 2]
    have hl0 := hL0 2; have hl1 := hL1 2; have hl2 := hL2 2
    have hg0 := hG0 2; have hg1 := hG1 2; have hg2 := hG2 2
    simp only [show (2 : ℕ) ≠ 0 by decide, show ¬ (2 < 2) by decide,
      show (2 : ℕ) ≤ 2 by decide, ↓reduceIte] at hl0 hl1 hl2 hg0 hg1 hg2
    omega
  · rw [hsum 3]
    have hl0 := hL0 3; have hl1 := hL1 3; have hl2 := hL2 3
    have hg0 := hG0 3; have hg1 := hG1 3; have hg2 := hG2 3
    simp only [show (3 : ℕ) ≠ 0 by decide, show ¬ (3 < 2) by decide,
      show ¬ (3 ≤ 2) by decide, ↓reduceIte] at hl0 hl1 hl2 hg0 hg1 hg2
    omega
  · rw [hsum 4]
    have hl0 := hL0 4; have hl1 := hL1 4; have hl2 := hL2 4
    have hg0 := hG0 4; have hg1 := hG1 4; have hg2 := hG2 4
    simp only [show (4 : ℕ) ≠ 0 by decide, show ¬ (4 < 2) by decide,
      show ¬ (4 ≤ 2) by decide, ↓reduceIte] at hl0 hl1 hl2 hg0 hg1 hg2
    omega

/-- $\xi$-volume upper bound in Eq. (13) (Section III.C). -/
theorem eq2_pf_main_thm_xi {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ ≠ TauCeti.deleteAt x' i₂)
    (hd2 : TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁) :
    (delSubBallInter 1 2 x x').card ≤
      6 * xi q (n - 1) 1 2 + (n + 10) * xi q (n - 1) 2 2 +
        (2 * n + 14) * xi q (n - 1) 3 2 + (2 * n + 20) * xi q (n - 1) 4 2 := by
  have hd : hammingDist x x' = 2 := by
    rw [← card_diffSupp_eq_hammingDist, hS, Finset.card_pair hi12.ne]
  obtain ⟨_, _, _, _, _, _, ht0, ht1, ht2, ht3, ht4⟩ :=
    table2_bounds (isRunEndpoints_runEnd x) (isRunEndpoints_runEnd x') hS hi12 hd1 hd2
  have hmain := card_delSubBallInter_le_sum_runPairSet
    (isRunEndpoints_runEnd x) (isRunEndpoints_runEnd x') hd
  rw [show min 2 4 = 2 from by decide, ht0, zero_mul, zero_add] at hmain
  exact hmain.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ ht1) (Nat.mul_le_mul_right _ ht2))
    (Nat.mul_le_mul_right _ ht3)) (Nat.mul_le_mul_right _ ht4))

/-- Explicit polynomial expansion in Eq. (13) (Section III.C) for $n \ge 3$. -/
theorem eq2_pf_main_thm_poly {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (hd1 : TauCeti.deleteAt x i₁ ≠ TauCeti.deleteAt x' i₂)
    (hd2 : TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁) (hn : 3 ≤ n) :
    ((delSubBallInter 1 2 x x').card : ℤ) ≤
      2 * ((q : ℤ) - 1) * (n : ℤ) ^ 2 +
        (7 * (q : ℤ) ^ 2 + 20 * (q : ℤ) - 14) * (n : ℤ) +
        (-2 * (q : ℤ) ^ 2 + 42 * (q : ℤ) + 96) := by
  have hq : 2 ≤ q := two_le_q_of_pos_hammingDist
    (by rw [← card_diffSupp_eq_hammingDist, hS, Finset.card_pair hi12.ne]; omega)
  have hxi : ((delSubBallInter 1 2 x x').card : ℤ) ≤
      6 * ((xi q (n - 1) 1 2 : ℕ) : ℤ) +
        ((n : ℤ) + 10) * ((xi q (n - 1) 2 2 : ℕ) : ℤ) +
        (2 * (n : ℤ) + 14) * ((xi q (n - 1) 3 2 : ℕ) : ℤ) +
        (2 * (n : ℤ) + 20) * ((xi q (n - 1) 4 2 : ℕ) : ℤ) := by
    exact_mod_cast eq2_pf_main_thm_xi hS hi12 hd1 hd2
  have h1 := xi_one_two_int hq (by omega : 2 ≤ n)
  have h2 := xi_two_two_int hq hn
  have h3 := congrArg (Nat.cast : ℕ → ℤ) (xi_three_two hq (n - 1))
  rw [Nat.cast_sub (by omega : 6 ≤ 6 * q)] at h3; push_cast at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) (xi_four_two q (n - 1)); push_cast at h4
  rw [h1, h2, h3, h4] at hxi; linarith

/-- Eq. (13): quadratic upper bound on
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')|$ for $d = 2$ when neither cross-deletion equality holds. -/
theorem eq2_pf_main_thm (q : ℕ) :
    ∃ C : ℤ, ∀ (n : ℕ) (x x' : Fin n → Fin q) (i₁ i₂ : Fin n),
      diffSupp x x' = {i₁, i₂} → i₁ < i₂ →
      TauCeti.deleteAt x i₁ ≠ TauCeti.deleteAt x' i₂ →
      TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁ →
      ((delSubBallInter 1 2 x x').card : ℤ) ≤
        ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C := by
  by_cases hq : 2 ≤ q
  · let P : ℕ → ℕ → Prop := fun n v ↦ ∃ x x' : Fin n → Fin q, ∃ i₁ i₂ : Fin n,
      diffSupp x x' = {i₁, i₂} ∧ i₁ < i₂ ∧
      TauCeti.deleteAt x i₁ ≠ TauCeti.deleteAt x' i₂ ∧
      TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁ ∧
      (delSubBallInter 1 2 x x').card = v
    have hA : (1 : ℤ) ≤ ((q : ℤ) - 1) ^ 2 := by
      have : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
      nlinarith
    refine bound_from_exact_poly hq 3 P (fun n _ v ⟨x, x', _, _, _, _, _, _, hv⟩ ↦ by
        rw [← hv]; exact card_delSubBallInter_le_pow x x')
      (((q : ℤ) - 1) ^ 2) (-(10 * (q : ℤ) ^ 2 + 25 * (q : ℤ) - 19))
      (-(-2 * (q : ℤ) ^ 2 + 42 * (q : ℤ) + 96)) hA
      (fun n hn v ⟨x, x', i₁, i₂, hS, hi12, hd1, hd2, hv⟩ ↦ by
        rw [← hv]; have hp := eq2_pf_main_thm_poly hS hi12 hd1 hd2 hn; linarith)
      |> fun ⟨C, hC⟩ ↦ ⟨C, fun n x x' i₁ i₂ hS hi12 hd1 hd2 ↦
        hC n _ ⟨x, x', i₁, i₂, hS, hi12, hd1, hd2, rfl⟩⟩
  · refine ⟨0, fun n x x' i₁ i₂ hS hi12 _ _ ↦ False.elim ?_⟩
    exact hq (two_le_q_of_pos_hammingDist
      (by rw [← card_diffSupp_eq_hammingDist, hS, Finset.card_pair hi12.ne]; omega))

/-! ### Section IV.A: Table 3 and Eq. (14) ($d = 3$) -/

/-- Table 3 row and column pair-count bounds for $d_{\mathrm{H}}(\bm x, \bm x') = 3$. -/
theorem table3_bounds {n q m m' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j') (hd : hammingDist x x' = 3) :
    (∀ k < 3, ∀ d' : ℕ,
      (runPairSetLe x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1) ∧
      (runPairSetGt x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1)) ∧
    (∀ d' : ℕ, (runPairSetLe x x' j j' 3 d').card ≤ if d' < 3 then 0 else n - 3) ∧
    (∀ d' : ℕ, (runPairSetGt x x' j j' 3 d').card ≤ if d' ≤ 3 then 0 else n - 3) ∧
    (∑ k ∈ Finset.Icc 0 3, (runPairSet x x' j j' k 0).card) ≤ 2 ∧
    (∑ k ∈ Finset.Icc 0 3, (runPairSet x x' j j' k 1).card) ≤ 8 ∧
    (∑ k ∈ Finset.Icc 0 3, (runPairSet x x' j j' k 2).card) ≤ 20 ∧
    (∑ k ∈ Finset.Icc 0 3, (runPairSet x x' j j' k 3).card) ≤ n + 29 ∧
    (∑ k ∈ Finset.Icc 0 3, (runPairSet x x' j j' k 4).card) ≤ 2 * n + 38 := by
  have hn3 : 3 ≤ n := hd ▸ le_n_of_hammingDist x x'
  have hlt_k : ∀ k < 3, ∀ d' : ℕ,
      (runPairSetLe x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1) ∧
      (runPairSetGt x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1) :=
    fun k hk d' ↦ by
      have hterm : ∀ a : ℕ, (if d' < k + a then 0 else d' - k - a + 1) ≤
          if d' < k then 0 else d' - k + 1 := fun a ↦ by split_ifs <;> omega
      refine ⟨(card_runPairSetLe_of_lt hj hj' hd hk).trans ?_,
        (card_runPairSetGt_of_lt hj hj' hd hk).trans ?_⟩ <;>
        · refine (Finset.sum_le_sum fun t _ ↦ hterm _).trans ?_
          simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, le_rfl]
  have hL3 := fun d' ↦ card_runPairSetLe_eq hj hj' hd (d' := d')
  have hG3 := fun d' ↦ card_runPairSetGt_eq hj hj' hd (d' := d')
  have hk_bd : ∀ k ∈ ({0, 1, 2} : Finset ℕ), ∀ d' : ℕ,
      (runPairSet x x' j j' k d').card ≤ 2 * (k + 1) * (if d' < k then 0 else d' - k + 1) :=
    fun k hk d' ↦ by
      have hk3 : k < 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
      exact card_runPairSet_of_lt hj hj' hd hk3
  have hsum : ∀ d' : ℕ, ∑ k ∈ Finset.Icc 0 3, (runPairSet x x' j j' k d').card =
      (runPairSet x x' j j' 0 d').card + (runPairSet x x' j j' 1 d').card +
      (runPairSet x x' j j' 2 d').card +
      ((runPairSetLe x x' j j' 3 d').card + (runPairSetGt x x' j j' 3 d').card) := fun d' ↦ by
    rw [show (Finset.Icc 0 3 : Finset ℕ) = {0, 1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      card_runPairSet_eq, add_assoc]
  refine ⟨hlt_k, hL3, hG3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum 0]
    have h0 := hk_bd 0 (by decide) 0; have h1 := hk_bd 1 (by decide) 0
    have h2 := hk_bd 2 (by decide) 0; have hl := hL3 0; have hg := hG3 0
    simp only [show ¬ ((0 : ℕ) < 0) by decide, show (0 : ℕ) < 1 by decide,
      show (0 : ℕ) < 2 by decide, show (0 : ℕ) < 3 by decide, show (0 : ℕ) ≤ 3 by decide,
      ↓reduceIte] at h0 h1 h2 hl hg
    omega
  · rw [hsum 1]
    have h0 := hk_bd 0 (by decide) 1; have h1 := hk_bd 1 (by decide) 1
    have h2 := hk_bd 2 (by decide) 1; have hl := hL3 1; have hg := hG3 1
    simp only [show ¬ ((1 : ℕ) < 0) by decide, show ¬ ((1 : ℕ) < 1) by decide,
      show (1 : ℕ) < 2 by decide, show (1 : ℕ) < 3 by decide, show (1 : ℕ) ≤ 3 by decide,
      ↓reduceIte] at h0 h1 h2 hl hg
    omega
  · rw [hsum 2]
    have h0 := hk_bd 0 (by decide) 2; have h1 := hk_bd 1 (by decide) 2
    have h2 := hk_bd 2 (by decide) 2; have hl := hL3 2; have hg := hG3 2
    simp only [show ¬ ((2 : ℕ) < 0) by decide, show ¬ ((2 : ℕ) < 1) by decide,
      show ¬ ((2 : ℕ) < 2) by decide, show (2 : ℕ) < 3 by decide, show (2 : ℕ) ≤ 3 by decide,
      ↓reduceIte] at h0 h1 h2 hl hg
    omega
  · rw [hsum 3]
    have h0 := hk_bd 0 (by decide) 3; have h1 := hk_bd 1 (by decide) 3
    have h2 := hk_bd 2 (by decide) 3; have hl := hL3 3; have hg := hG3 3
    simp only [show ¬ ((3 : ℕ) < 0) by decide, show ¬ ((3 : ℕ) < 1) by decide,
      show ¬ ((3 : ℕ) < 2) by decide, show ¬ ((3 : ℕ) < 3) by decide, show (3 : ℕ) ≤ 3 by decide,
      ↓reduceIte] at h0 h1 h2 hl hg
    omega
  · rw [hsum 4]
    have h0 := hk_bd 0 (by decide) 4; have h1 := hk_bd 1 (by decide) 4
    have h2 := hk_bd 2 (by decide) 4; have hl := hL3 4; have hg := hG3 4
    simp only [show ¬ ((4 : ℕ) < 0) by decide, show ¬ ((4 : ℕ) < 1) by decide,
      show ¬ ((4 : ℕ) < 2) by decide, show ¬ ((4 : ℕ) < 3) by decide,
      show ¬ ((4 : ℕ) ≤ 3) by decide, ↓reduceIte] at h0 h1 h2 hl hg
    omega

/-- $\xi$-volume upper bound in Eq. (14) (Section IV.A). -/
theorem eq3_pf_main_thm_xi {n q : ℕ} {x x' : Fin n → Fin q} (hd : hammingDist x x' = 3) :
    (delSubBallInter 1 2 x x').card ≤
      2 * xi0 q (n - 1) 2 + 8 * xi q (n - 1) 1 2 + 20 * xi q (n - 1) 2 2 +
        (n + 29) * xi q (n - 1) 3 2 + (2 * n + 38) * xi q (n - 1) 4 2 := by
  obtain ⟨_, _, _, ht0, ht1, ht2, ht3, ht4⟩ :=
    table3_bounds (isRunEndpoints_runEnd x) (isRunEndpoints_runEnd x') hd
  have hmain := card_delSubBallInter_le_sum_runPairSet
    (isRunEndpoints_runEnd x) (isRunEndpoints_runEnd x') hd
  rw [show min 3 4 = 3 from by decide] at hmain
  exact hmain.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ ht0) (Nat.mul_le_mul_right _ ht1)) (Nat.mul_le_mul_right _ ht2))
    (Nat.mul_le_mul_right _ ht3)) (Nat.mul_le_mul_right _ ht4))

/-- Explicit polynomial expansion in Eq. (14) (Section IV.A). -/
theorem eq3_pf_main_thm_poly {n q : ℕ} {x x' : Fin n → Fin q} (hd : hammingDist x x' = 3) :
    ((delSubBallInter 1 2 x x').card : ℤ) ≤
      ((q : ℤ) - 1) ^ 2 * (n : ℤ) ^ 2 +
        (5 * (q : ℤ) ^ 2 + 46 * (q : ℤ) - 39) * (n : ℤ) +
        (6 * (q : ℤ) ^ 2 + 72 * (q : ℤ) + 180) := by
  have hq : 2 ≤ q := two_le_q_of_pos_hammingDist (hd ▸ (by decide : 0 < 3))
  have hn : 3 ≤ n := hd ▸ le_n_of_hammingDist x x'
  have hxi : ((delSubBallInter 1 2 x x').card : ℤ) ≤
      2 * ((xi0 q (n - 1) 2 : ℕ) : ℤ) + 8 * ((xi q (n - 1) 1 2 : ℕ) : ℤ) +
        20 * ((xi q (n - 1) 2 2 : ℕ) : ℤ) +
        ((n : ℤ) + 29) * ((xi q (n - 1) 3 2 : ℕ) : ℤ) +
        (2 * (n : ℤ) + 38) * ((xi q (n - 1) 4 2 : ℕ) : ℤ) := by
    exact_mod_cast eq3_pf_main_thm_xi hd
  have h0 := xi0_two_sub_one_mul_two hq (by omega : 1 ≤ n)
  have h1 := xi_one_two_int hq (by omega : 2 ≤ n)
  have h2 := xi_two_two_int hq hn
  have h3 := congrArg (Nat.cast : ℕ → ℤ) (xi_three_two hq (n - 1))
  rw [Nat.cast_sub (by omega : 6 ≤ 6 * q)] at h3; push_cast at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) (xi_four_two q (n - 1)); push_cast at h4
  rw [mul_comm 2 ((xi0 q (n - 1) 2 : ℕ) : ℤ), h0, h1, h2, h3, h4] at hxi
  linarith

/-- Eq. (14): quadratic upper bound on
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')|$ for $d = 3$. -/
theorem eq3_pf_main_thm (q : ℕ) :
    ∃ C : ℤ, ∀ (n : ℕ) (x x' : Fin n → Fin q),
      hammingDist x x' = 3 →
      ((delSubBallInter 1 2 x x').card : ℤ) ≤
        ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C := by
  by_cases hq : 2 ≤ q
  · let P : ℕ → ℕ → Prop := fun n v ↦ ∃ x x' : Fin n → Fin q,
      hammingDist x x' = 3 ∧ (delSubBallInter 1 2 x x').card = v
    have hA : (1 : ℤ) ≤ 2 * ((q : ℤ) - 1) := by omega
    refine bound_from_exact_poly hq 3 P (fun n hn v ⟨x, x', hd, _⟩ ↦ by
        have := hd ▸ le_n_of_hammingDist x x'; omega)
      (2 * ((q : ℤ) - 1)) (-(8 * (q : ℤ) ^ 2 + 51 * (q : ℤ) - 44))
      (-(6 * (q : ℤ) ^ 2 + 72 * (q : ℤ) + 180)) hA
      (fun n _ v ⟨x, x', hd, hv⟩ ↦ by rw [← hv]; have hp := eq3_pf_main_thm_poly hd; linarith)
      |> fun ⟨C, hC⟩ ↦ ⟨C, fun n x x' hd ↦ hC n _ ⟨x, x', hd, rfl⟩⟩
  · exact ⟨0, fun n x x' hd ↦
      False.elim (hq (two_le_q_of_pos_hammingDist (hd ▸ (by decide : 0 < 3))))⟩

/-! ### Section IV.B: Table 4 and Eq. (15) ($d = 4$) -/

/-- Table 4 row and column pair-count bounds for $d_{\mathrm{H}}(\bm x, \bm x') = 4$. -/
theorem table4_bounds {n q m m' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j') (hd : hammingDist x x' = 4) :
    (∀ k < 4, ∀ d' : ℕ,
      (runPairSetLe x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1) ∧
      (runPairSetGt x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1)) ∧
    (∀ d' : ℕ, (runPairSetLe x x' j j' 4 d').card ≤ if d' < 4 then 0 else n - 4) ∧
    (∀ d' : ℕ, (runPairSetGt x x' j j' 4 d').card ≤ if d' ≤ 4 then 0 else n - 4) ∧
    (∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k 0).card) ≤ 2 ∧
    (∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k 1).card) ≤ 8 ∧
    (∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k 2).card) ≤ 20 ∧
    (∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k 3).card) ≤ 40 ∧
    (∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k 4).card) ≤ n + 56 := by
  have hn4 : 4 ≤ n := hd ▸ le_n_of_hammingDist x x'
  have hlt_k : ∀ k < 4, ∀ d' : ℕ,
      (runPairSetLe x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1) ∧
      (runPairSetGt x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1) :=
    fun k hk d' ↦ by
      have hterm : ∀ a : ℕ, (if d' < k + a then 0 else d' - k - a + 1) ≤
          if d' < k then 0 else d' - k + 1 := fun a ↦ by split_ifs <;> omega
      refine ⟨(card_runPairSetLe_of_lt hj hj' hd hk).trans ?_,
        (card_runPairSetGt_of_lt hj hj' hd hk).trans ?_⟩ <;>
        · refine (Finset.sum_le_sum fun t _ ↦ hterm _).trans ?_
          simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, le_rfl]
  have hL4 := fun d' ↦ card_runPairSetLe_eq hj hj' hd (d' := d')
  have hG4 := fun d' ↦ card_runPairSetGt_eq hj hj' hd (d' := d')
  have hk_bd : ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ d' : ℕ,
      (runPairSet x x' j j' k d').card ≤ 2 * (k + 1) * (if d' < k then 0 else d' - k + 1) :=
    fun k hk d' ↦ by
      have hk4 : k < 4 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
      exact card_runPairSet_of_lt hj hj' hd hk4
  have hsum : ∀ d' : ℕ, ∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k d').card =
      (runPairSet x x' j j' 0 d').card + (runPairSet x x' j j' 1 d').card +
      (runPairSet x x' j j' 2 d').card + (runPairSet x x' j j' 3 d').card +
      ((runPairSetLe x x' j j' 4 d').card + (runPairSetGt x x' j j' 4 d').card) := fun d' ↦ by
    rw [show (Finset.Icc 0 4 : Finset ℕ) = {0, 1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      card_runPairSet_eq, add_assoc]
  refine ⟨hlt_k, hL4, hG4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum 0]
    have h0 := hk_bd 0 (by decide) 0; have h1 := hk_bd 1 (by decide) 0
    have h2 := hk_bd 2 (by decide) 0; have h3 := hk_bd 3 (by decide) 0
    have hl := hL4 0; have hg := hG4 0
    simp only [show ¬ ((0 : ℕ) < 0) by decide, show (0 : ℕ) < 1 by decide,
      show (0 : ℕ) < 2 by decide, show (0 : ℕ) < 3 by decide, show (0 : ℕ) < 4 by decide,
      show (0 : ℕ) ≤ 4 by decide, ↓reduceIte] at h0 h1 h2 h3 hl hg
    omega
  · rw [hsum 1]
    have h0 := hk_bd 0 (by decide) 1; have h1 := hk_bd 1 (by decide) 1
    have h2 := hk_bd 2 (by decide) 1; have h3 := hk_bd 3 (by decide) 1
    have hl := hL4 1; have hg := hG4 1
    simp only [show ¬ ((1 : ℕ) < 0) by decide, show ¬ ((1 : ℕ) < 1) by decide,
      show (1 : ℕ) < 2 by decide, show (1 : ℕ) < 3 by decide, show (1 : ℕ) < 4 by decide,
      show (1 : ℕ) ≤ 4 by decide, ↓reduceIte] at h0 h1 h2 h3 hl hg
    omega
  · rw [hsum 2]
    have h0 := hk_bd 0 (by decide) 2; have h1 := hk_bd 1 (by decide) 2
    have h2 := hk_bd 2 (by decide) 2; have h3 := hk_bd 3 (by decide) 2
    have hl := hL4 2; have hg := hG4 2
    simp only [show ¬ ((2 : ℕ) < 0) by decide, show ¬ ((2 : ℕ) < 1) by decide,
      show ¬ ((2 : ℕ) < 2) by decide, show (2 : ℕ) < 3 by decide, show (2 : ℕ) < 4 by decide,
      show (2 : ℕ) ≤ 4 by decide, ↓reduceIte] at h0 h1 h2 h3 hl hg
    omega
  · rw [hsum 3]
    have h0 := hk_bd 0 (by decide) 3; have h1 := hk_bd 1 (by decide) 3
    have h2 := hk_bd 2 (by decide) 3; have h3 := hk_bd 3 (by decide) 3
    have hl := hL4 3; have hg := hG4 3
    simp only [show ¬ ((3 : ℕ) < 0) by decide, show ¬ ((3 : ℕ) < 1) by decide,
      show ¬ ((3 : ℕ) < 2) by decide, show ¬ ((3 : ℕ) < 3) by decide, show (3 : ℕ) < 4 by decide,
      show (3 : ℕ) ≤ 4 by decide, ↓reduceIte] at h0 h1 h2 h3 hl hg
    omega
  · rw [hsum 4]
    have h0 := hk_bd 0 (by decide) 4; have h1 := hk_bd 1 (by decide) 4
    have h2 := hk_bd 2 (by decide) 4; have h3 := hk_bd 3 (by decide) 4
    have hl := hL4 4; have hg := hG4 4
    simp only [show ¬ ((4 : ℕ) < 0) by decide, show ¬ ((4 : ℕ) < 1) by decide,
      show ¬ ((4 : ℕ) < 2) by decide, show ¬ ((4 : ℕ) < 3) by decide,
      show ¬ ((4 : ℕ) < 4) by decide, show (4 : ℕ) ≤ 4 by decide, ↓reduceIte] at h0 h1 h2 h3 hl hg
    omega

/-- $\xi$-volume upper bound in Eq. (15) (Section IV.B). -/
theorem eq4_pf_main_thm_xi {n q : ℕ} {x x' : Fin n → Fin q} (hd : hammingDist x x' = 4) :
    (delSubBallInter 1 2 x x').card ≤
      2 * xi0 q (n - 1) 2 + 8 * xi q (n - 1) 1 2 + 20 * xi q (n - 1) 2 2 +
        40 * xi q (n - 1) 3 2 + (n + 56) * xi q (n - 1) 4 2 := by
  obtain ⟨_, _, _, ht0, ht1, ht2, ht3, ht4⟩ :=
    table4_bounds (isRunEndpoints_runEnd x) (isRunEndpoints_runEnd x') hd
  have hmain := card_delSubBallInter_le_sum_runPairSet
    (isRunEndpoints_runEnd x) (isRunEndpoints_runEnd x') hd
  rw [show min 4 4 = 4 from by decide] at hmain
  exact hmain.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ ht0) (Nat.mul_le_mul_right _ ht1)) (Nat.mul_le_mul_right _ ht2))
    (Nat.mul_le_mul_right _ ht3)) (Nat.mul_le_mul_right _ ht4))

/-- Explicit polynomial expansion in Eq. (15) (Section IV.B). -/
theorem eq4_pf_main_thm_poly {n q : ℕ} {x x' : Fin n → Fin q} (hd : hammingDist x x' = 4) :
    ((delSubBallInter 1 2 x x').card : ℤ) ≤
      ((q : ℤ) - 1) ^ 2 * (n : ℤ) ^ 2 +
        (5 * (q : ℤ) ^ 2 + 40 * (q : ℤ) - 39) * (n : ℤ) +
        (6 * (q : ℤ) ^ 2 + 138 * (q : ℤ) + 222) := by
  have hq : 2 ≤ q := two_le_q_of_pos_hammingDist (hd ▸ (by decide : 0 < 4))
  have hn : 4 ≤ n := hd ▸ le_n_of_hammingDist x x'
  have hxi : ((delSubBallInter 1 2 x x').card : ℤ) ≤
      2 * ((xi0 q (n - 1) 2 : ℕ) : ℤ) + 8 * ((xi q (n - 1) 1 2 : ℕ) : ℤ) +
        20 * ((xi q (n - 1) 2 2 : ℕ) : ℤ) + 40 * ((xi q (n - 1) 3 2 : ℕ) : ℤ) +
        ((n : ℤ) + 56) * ((xi q (n - 1) 4 2 : ℕ) : ℤ) := by
    exact_mod_cast eq4_pf_main_thm_xi hd
  have h0 := xi0_two_sub_one_mul_two hq (by omega : 1 ≤ n)
  have h1 := xi_one_two_int hq (by omega : 2 ≤ n)
  have h2 := xi_two_two_int hq (by omega : 3 ≤ n)
  have h3 := congrArg (Nat.cast : ℕ → ℤ) (xi_three_two hq (n - 1))
  rw [Nat.cast_sub (by omega : 6 ≤ 6 * q)] at h3; push_cast at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) (xi_four_two q (n - 1)); push_cast at h4
  rw [mul_comm 2 ((xi0 q (n - 1) 2 : ℕ) : ℤ), h0, h1, h2, h3, h4] at hxi
  linarith

/-- Eq. (15): quadratic upper bound on
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')|$ for $d = 4$. -/
theorem eq4_pf_main_thm (q : ℕ) :
    ∃ C : ℤ, ∀ (n : ℕ) (x x' : Fin n → Fin q),
      hammingDist x x' = 4 →
      ((delSubBallInter 1 2 x x').card : ℤ) ≤
        ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C := by
  by_cases hq : 2 ≤ q
  · let P : ℕ → ℕ → Prop := fun n v ↦ ∃ x x' : Fin n → Fin q,
      hammingDist x x' = 4 ∧ (delSubBallInter 1 2 x x').card = v
    have hA : (1 : ℤ) ≤ 2 * ((q : ℤ) - 1) := by omega
    refine bound_from_exact_poly hq 4 P (fun n hn v ⟨x, x', hd, _⟩ ↦ by
        have := hd ▸ le_n_of_hammingDist x x'; omega)
      (2 * ((q : ℤ) - 1)) (-(8 * (q : ℤ) ^ 2 + 45 * (q : ℤ) - 44))
      (-(6 * (q : ℤ) ^ 2 + 138 * (q : ℤ) + 222)) hA
      (fun n _ v ⟨x, x', hd, hv⟩ ↦ by rw [← hv]; have hp := eq4_pf_main_thm_poly hd; linarith)
      |> fun ⟨C, hC⟩ ↦ ⟨C, fun n x x' hd ↦ hC n _ ⟨x, x', hd, rfl⟩⟩
  · exact ⟨0, fun n x x' hd ↦
      False.elim (hq (two_le_q_of_pos_hammingDist (hd ▸ (by decide : 0 < 4))))⟩

/-! ### Section IV.C: Table 5 and Eq. (16) ($d \ge 5$) -/

/-- Table 5 row and column pair-count bounds for $d_{\mathrm{H}}(\bm x, \bm x') \ge 5$. -/
theorem table5_bounds {n q m m' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j') (hd : 5 ≤ hammingDist x x') :
    (∀ k ≤ 4, ∀ d' : ℕ,
      (runPairSetLe x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1) ∧
      (runPairSetGt x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1)) ∧
    (∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k 0).card) ≤ 2 ∧
    (∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k 1).card) ≤ 8 ∧
    (∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k 2).card) ≤ 20 ∧
    (∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k 3).card) ≤ 40 ∧
    (∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k 4).card) ≤ 70 := by
  set d := hammingDist x x'
  have hlt_k : ∀ k ≤ 4, ∀ d' : ℕ,
      (runPairSetLe x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1) ∧
      (runPairSetGt x x' j j' k d').card ≤ (k + 1) * (if d' < k then 0 else d' - k + 1) :=
    fun k hk d' ↦ by
      have hk_lt : k < d := by omega
      have hterm : ∀ a : ℕ, (if d' < k + a then 0 else d' - k - a + 1) ≤
          if d' < k then 0 else d' - k + 1 := fun a ↦ by split_ifs <;> omega
      refine ⟨(card_runPairSetLe_of_lt hj hj' rfl hk_lt).trans ?_,
        (card_runPairSetGt_of_lt hj hj' rfl hk_lt).trans ?_⟩ <;>
        · refine (Finset.sum_le_sum fun t _ ↦ hterm _).trans ?_
          simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, le_rfl]
  have hk_bd : ∀ k ∈ ({0, 1, 2, 3, 4} : Finset ℕ), ∀ d' : ℕ,
      (runPairSet x x' j j' k d').card ≤ 2 * (k + 1) * (if d' < k then 0 else d' - k + 1) :=
    fun k hk d' ↦ by
      have hkd : k < d := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
      exact card_runPairSet_of_lt hj hj' rfl hkd
  have hsum : ∀ d' : ℕ, ∑ k ∈ Finset.Icc 0 4, (runPairSet x x' j j' k d').card =
      (runPairSet x x' j j' 0 d').card + (runPairSet x x' j j' 1 d').card +
      (runPairSet x x' j j' 2 d').card + (runPairSet x x' j j' 3 d').card +
      (runPairSet x x' j j' 4 d').card := fun d' ↦ by
    rw [show (Finset.Icc 0 4 : Finset ℕ) = {0, 1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      add_assoc]
  refine ⟨hlt_k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum 0]
    have h0 := hk_bd 0 (by decide) 0; have h1 := hk_bd 1 (by decide) 0
    have h2 := hk_bd 2 (by decide) 0; have h3 := hk_bd 3 (by decide) 0
    have h4 := hk_bd 4 (by decide) 0
    simp only [show ¬ ((0 : ℕ) < 0) by decide, show (0 : ℕ) < 1 by decide,
      show (0 : ℕ) < 2 by decide, show (0 : ℕ) < 3 by decide, show (0 : ℕ) < 4 by decide,
      ↓reduceIte] at h0 h1 h2 h3 h4
    omega
  · rw [hsum 1]
    have h0 := hk_bd 0 (by decide) 1; have h1 := hk_bd 1 (by decide) 1
    have h2 := hk_bd 2 (by decide) 1; have h3 := hk_bd 3 (by decide) 1
    have h4 := hk_bd 4 (by decide) 1
    simp only [show ¬ ((1 : ℕ) < 0) by decide, show ¬ ((1 : ℕ) < 1) by decide,
      show (1 : ℕ) < 2 by decide, show (1 : ℕ) < 3 by decide, show (1 : ℕ) < 4 by decide,
      ↓reduceIte] at h0 h1 h2 h3 h4
    omega
  · rw [hsum 2]
    have h0 := hk_bd 0 (by decide) 2; have h1 := hk_bd 1 (by decide) 2
    have h2 := hk_bd 2 (by decide) 2; have h3 := hk_bd 3 (by decide) 2
    have h4 := hk_bd 4 (by decide) 2
    simp only [show ¬ ((2 : ℕ) < 0) by decide, show ¬ ((2 : ℕ) < 1) by decide,
      show ¬ ((2 : ℕ) < 2) by decide, show (2 : ℕ) < 3 by decide, show (2 : ℕ) < 4 by decide,
      ↓reduceIte] at h0 h1 h2 h3 h4
    omega
  · rw [hsum 3]
    have h0 := hk_bd 0 (by decide) 3; have h1 := hk_bd 1 (by decide) 3
    have h2 := hk_bd 2 (by decide) 3; have h3 := hk_bd 3 (by decide) 3
    have h4 := hk_bd 4 (by decide) 3
    simp only [show ¬ ((3 : ℕ) < 0) by decide, show ¬ ((3 : ℕ) < 1) by decide,
      show ¬ ((3 : ℕ) < 2) by decide, show ¬ ((3 : ℕ) < 3) by decide, show (3 : ℕ) < 4 by decide,
      ↓reduceIte] at h0 h1 h2 h3 h4
    omega
  · rw [hsum 4]
    have h0 := hk_bd 0 (by decide) 4; have h1 := hk_bd 1 (by decide) 4
    have h2 := hk_bd 2 (by decide) 4; have h3 := hk_bd 3 (by decide) 4
    have h4 := hk_bd 4 (by decide) 4
    simp only [show ¬ ((4 : ℕ) < 0) by decide, show ¬ ((4 : ℕ) < 1) by decide,
      show ¬ ((4 : ℕ) < 2) by decide, show ¬ ((4 : ℕ) < 3) by decide,
      show ¬ ((4 : ℕ) < 4) by decide, ↓reduceIte] at h0 h1 h2 h3 h4
    omega

/-- $\xi$-volume upper bound in Eq. (16) (Section IV.C). -/
theorem eq5_pf_main_thm_xi {n q : ℕ} {x x' : Fin n → Fin q} (hd : 5 ≤ hammingDist x x') :
    (delSubBallInter 1 2 x x').card ≤
      2 * xi0 q (n - 1) 2 + 8 * xi q (n - 1) 1 2 + 20 * xi q (n - 1) 2 2 +
        40 * xi q (n - 1) 3 2 + 70 * xi q (n - 1) 4 2 := by
  obtain ⟨_, ht0, ht1, ht2, ht3, ht4⟩ :=
    table5_bounds (isRunEndpoints_runEnd x) (isRunEndpoints_runEnd x') hd
  have hmain := card_delSubBallInter_le_sum_runPairSet
    (isRunEndpoints_runEnd x) (isRunEndpoints_runEnd x') rfl
  rw [show min (hammingDist x x') 4 = 4 from by omega] at hmain
  exact hmain.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ ht0) (Nat.mul_le_mul_right _ ht1)) (Nat.mul_le_mul_right _ ht2))
    (Nat.mul_le_mul_right _ ht3)) (Nat.mul_le_mul_right _ ht4))

/-- Explicit polynomial expansion in Eq. (16) (Section IV.C). -/
theorem eq5_pf_main_thm_poly {n q : ℕ} {x x' : Fin n → Fin q} (hd : 5 ≤ hammingDist x x') :
    ((delSubBallInter 1 2 x x').card : ℤ) ≤
      ((q : ℤ) - 1) ^ 2 * (n : ℤ) ^ 2 +
        (5 * (q : ℤ) ^ 2 + 40 * (q : ℤ) - 45) * (n : ℤ) +
        (6 * (q : ℤ) ^ 2 + 138 * (q : ℤ) + 306) := by
  have hq : 2 ≤ q := two_le_q_of_pos_hammingDist (Nat.lt_of_lt_of_le (by decide) hd)
  have hn : 5 ≤ n := le_trans hd (le_n_of_hammingDist x x')
  have hxi : ((delSubBallInter 1 2 x x').card : ℤ) ≤
      2 * ((xi0 q (n - 1) 2 : ℕ) : ℤ) + 8 * ((xi q (n - 1) 1 2 : ℕ) : ℤ) +
        20 * ((xi q (n - 1) 2 2 : ℕ) : ℤ) + 40 * ((xi q (n - 1) 3 2 : ℕ) : ℤ) +
        70 * ((xi q (n - 1) 4 2 : ℕ) : ℤ) := by
    exact_mod_cast eq5_pf_main_thm_xi hd
  have h0 := xi0_two_sub_one_mul_two hq (by omega : 1 ≤ n)
  have h1 := xi_one_two_int hq (by omega : 2 ≤ n)
  have h2 := xi_two_two_int hq (by omega : 3 ≤ n)
  have h3 := congrArg (Nat.cast : ℕ → ℤ) (xi_three_two hq (n - 1))
  rw [Nat.cast_sub (by omega : 6 ≤ 6 * q)] at h3; push_cast at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) (xi_four_two q (n - 1)); push_cast at h4
  rw [mul_comm 2 ((xi0 q (n - 1) 2 : ℕ) : ℤ), h0, h1, h2, h3, h4] at hxi
  linarith

/-- Eq. (16): quadratic upper bound on
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')|$ for $d \ge 5$. -/
theorem eq5_pf_main_thm (q : ℕ) :
    ∃ C : ℤ, ∀ (n : ℕ) (x x' : Fin n → Fin q),
      5 ≤ hammingDist x x' →
      ((delSubBallInter 1 2 x x').card : ℤ) ≤
        ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C := by
  by_cases hq : 2 ≤ q
  · let P : ℕ → ℕ → Prop := fun n v ↦ ∃ x x' : Fin n → Fin q,
      5 ≤ hammingDist x x' ∧ (delSubBallInter 1 2 x x').card = v
    have hA : (1 : ℤ) ≤ 2 * ((q : ℤ) - 1) := by omega
    refine bound_from_exact_poly hq 5 P (fun n hn v ⟨x, x', hd, _⟩ ↦ by
        have := le_trans hd (le_n_of_hammingDist x x'); omega)
      (2 * ((q : ℤ) - 1)) (-(8 * (q : ℤ) ^ 2 + 45 * (q : ℤ) - 50))
      (-(6 * (q : ℤ) ^ 2 + 138 * (q : ℤ) + 306)) hA
      (fun n _ v ⟨x, x', hd, hv⟩ ↦ by rw [← hv]; have hp := eq5_pf_main_thm_poly hd; linarith)
      |> fun ⟨C, hC⟩ ↦ ⟨C, fun n x x' hd ↦ hC n _ ⟨x, x', hd, rfl⟩⟩
  · exact ⟨0, fun n x x' hd ↦
      False.elim (hq (two_le_q_of_pos_hammingDist (Nat.lt_of_lt_of_le (by decide) hd)))⟩

/-! ### Unified Pairwise Bound for All Non-Adjacent-Swap Pairs ($d \ge 2$) -/

/-- Unified upper bound $|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| \le
(q^2 - 1)n^2 - (3q^2 + 5q - 5)n + O_q(1)$ covering all pairs $(\bm x, \bm x')$ with
$d_{\mathrm{H}}(\bm x, \bm x') \ge 2$ that are not adjacent swaps (Sections III.B–C and IV.A–C). -/
theorem non_swap_delSubBallInter_le (q : ℕ) :
    ∃ C : ℤ, ∀ (n : ℕ) (x x' : Fin n → Fin q),
      2 ≤ hammingDist x x' →
      (¬ ∃ i₁ i₂ : Fin n, IsAdjacentSwap x x' i₁ i₂) →
      ((delSubBallInter 1 2 x x').card : ℤ) ≤
        ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C := by
  obtain ⟨C₁, hC₁⟩ := eq1_pf_main_thm q
  obtain ⟨C₂, hC₂⟩ := eq2_pf_main_thm q
  obtain ⟨C₃, hC₃⟩ := eq3_pf_main_thm q
  obtain ⟨C₄, hC₄⟩ := eq4_pf_main_thm q
  obtain ⟨C₅, hC₅⟩ := eq5_pf_main_thm q
  refine ⟨max C₁ (max C₂ (max C₃ (max C₄ C₅))), fun n x x' hd hnot ↦ ?_⟩
  rcases (show hammingDist x x' = 2 ∨ hammingDist x x' = 3 ∨ hammingDist x x' = 4 ∨
      5 ≤ hammingDist x x' by omega) with h2 | h3 | h4 | h5
  · rw [← card_diffSupp_eq_hammingDist] at h2
    obtain ⟨a, b, hab, hS_ab⟩ := Finset.card_eq_two.mp h2
    have hpair : ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ diffSupp x x' = {i₁, i₂} := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, hS_ab⟩
      · exact ⟨b, a, hgt, hS_ab.trans (Finset.pair_comm a b)⟩
    obtain ⟨i₁, i₂, hi12, hS⟩ := hpair
    by_cases h1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂
    · have h2' : TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁ := fun heq ↦
        hnot ⟨i₁, i₂, isAdjacentSwap_iff.mpr ⟨hS, hi12, h1, heq⟩⟩
      exact (hC₁ n x x' i₁ i₂ hS hi12 (Or.inl ⟨h1, h2'⟩)).trans
        (by linarith [le_max_left C₁ (max C₂ (max C₃ (max C₄ C₅)))])
    · by_cases h2' : TauCeti.deleteAt x i₂ = TauCeti.deleteAt x' i₁
      · exact (hC₁ n x x' i₁ i₂ hS hi12 (Or.inr ⟨h1, h2'⟩)).trans
          (by linarith [le_max_left C₁ (max C₂ (max C₃ (max C₄ C₅)))])
      · exact (hC₂ n x x' i₁ i₂ hS hi12 h1 h2').trans (by
          linarith [le_trans (le_max_left C₂ (max C₃ (max C₄ C₅)))
            (le_max_right C₁ (max C₂ (max C₃ (max C₄ C₅))))])
  · exact (hC₃ n x x' h3).trans (by
      linarith [le_trans (le_max_left C₃ (max C₄ C₅))
        (le_trans (le_max_right C₂ _) (le_max_right C₁ _))])
  · exact (hC₄ n x x' h4).trans (by
      linarith [le_trans (le_max_left C₄ C₅)
        (le_trans (le_max_right C₃ _) (le_trans (le_max_right C₂ _) (le_max_right C₁ _)))])
  · exact (hC₅ n x x' h5).trans (by
      linarith [le_trans (le_max_right C₄ C₅)
        (le_trans (le_max_right C₃ _) (le_trans (le_max_right C₂ _) (le_max_right C₁ _)))])

end Papers.arxiv_2601_07547
