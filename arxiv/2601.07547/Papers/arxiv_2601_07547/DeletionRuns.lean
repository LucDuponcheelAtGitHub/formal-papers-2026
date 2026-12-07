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

public import Mathlib.Order.Interval.Finset.Basic
public import Papers.arxiv_2601_07547.RunDefs
public import Papers.arxiv_2601_07547.SubstitutionInter

/-!
# Run-Endpoint Deletion Distances and Adjacent-Run Ball Simplifications

This module formalizes Lemma 3 from Section II.B and Lemma 4 together with Remark 2 from Section
III of Wentu Song, Kui Cai, and Tony Q. S. Quek, *On the Sequence Reconstruction Problem for the
Single-Deletion Two-Substitution Channel*, `arXiv:2601.07547v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07547.diffSuppEmb`: canonical strictly increasing enumeration
  $i_1 < i_2 < \dots < i_d$ of $\mathrm{supp}(\bm x - \bm x')$.
* `Papers.arxiv_2601_07547.lem_dtn_jpj_run_one`,
  `Papers.arxiv_2601_07547.lem_dtn_jpj_run_one_card`: Part 1 of Lemma 3 (nonexistence of
  run-endpoint pairs with deleted Hamming distance $d' < d$ on intervals disjoint from
  $\mathrm{supp}(\bm x - \bm x')$).
* `Papers.arxiv_2601_07547.lem_dtn_jpj_run_two_iff`,
  `Papers.arxiv_2601_07547.lem_dtn_jpj_run_two_card`: Part 2 of Lemma 3 (characterization
  $j_r = j'_{r'}$ and $n - d$ upper bound at deleted Hamming distance $d$).
* `Papers.arxiv_2601_07547.lem_dtn_jpj_run_three_lt`,
  `Papers.arxiv_2601_07547.lem_dtn_jpj_run_three_gt`: Part 3 of Lemma 3 ($n - d$ upper bounds
  for $j_r < j'_{r'}$ and $j_r > j'_{r'}$ on intervals disjoint from
  $\mathrm{supp}(\bm x - \bm x')$).
* `Papers.arxiv_2601_07547.hammingDist_deleteAt_of_mem_gap_right`,
  `Papers.arxiv_2601_07547.lem_dtn_jpj_run_four_empty`,
  `Papers.arxiv_2601_07547.lem_dtn_jpj_run_four_card`: Part 4 of Lemma 3 (exact deleted
  distance and pair-count bounds when $i_{\lambda-1} < j_r \le i_\lambda \le i_{\lambda'} \le
  j'_{r'} < i_{\lambda'+1}$).
* `Papers.arxiv_2601_07547.hammingDist_deleteAt_of_mem_gap_left`,
  `Papers.arxiv_2601_07547.lem_dtn_jpj_run_five_empty`,
  `Papers.arxiv_2601_07547.lem_dtn_jpj_run_five_card`: Part 5 of Lemma 3 (symmetric bounds when
  $i_{\lambda-1} < j'_{r'} \le i_\lambda \le i_{\lambda'} \le j_r < i_{\lambda'+1}$).
* `Papers.arxiv_2601_07547.lem_d2_smpl_one_prev`,
  `Papers.arxiv_2601_07547.lem_d2_smpl_one_prev_two`,
  `Papers.arxiv_2601_07547.lem_d2_smpl_two_next`,
  `Papers.arxiv_2601_07547.lem_d2_smpl_two_next_two`: Parts 1 and 2 of Lemma 4 (adjacent-run
  inclusions $E^{j_\ell}_{j_{\ell'}} \subseteq E^{j_\ell}_{j_\ell} \cup E^{j_{\ell'}}_{j_{\ell'}}$
  for $|\ell - \ell'| \in \{1, 2\}$ when $d = 2$).
* `Papers.arxiv_2601_07547.rem_d2_smpl_one_prev`,
  `Papers.arxiv_2601_07547.rem_d2_smpl_one_prev_two`,
  `Papers.arxiv_2601_07547.rem_d2_smpl_two_next`,
  `Papers.arxiv_2601_07547.rem_d2_smpl_two_next_two`: Remark 2 (extension of Lemma 4 from run
  right-endpoints to arbitrary positions inside the respective runs).

## Source correspondence

* Section II.B, Lemma 3 (`\label{lem-dtn-jpj-run}`, lines 571–755):
  `lem_dtn_jpj_run_one`, `lem_dtn_jpj_run_one_card`, `lem_dtn_jpj_run_two_iff`,
  `lem_dtn_jpj_run_two_card`, `lem_dtn_jpj_run_three_lt`, `lem_dtn_jpj_run_three_gt`,
  `hammingDist_deleteAt_of_mem_gap_right`, `lem_dtn_jpj_run_four_empty`,
  `lem_dtn_jpj_run_four_card`, `hammingDist_deleteAt_of_mem_gap_left`,
  `lem_dtn_jpj_run_five_empty`, `lem_dtn_jpj_run_five_card`.
* Section III, Lemma 4 (`\label{lem-d2-smpl}`, lines 776–950):
  `lem_d2_smpl_one_prev`, `lem_d2_smpl_one_prev_two`, `lem_d2_smpl_two_next`,
  `lem_d2_smpl_two_next_two`.
* Section III, Remark 2 (lines 952–970):
  `rem_d2_smpl_one_prev`, `rem_d2_smpl_one_prev_two`, `rem_d2_smpl_two_next`,
  `rem_d2_smpl_two_next_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Run-Endpoint Deletion Distances and Pair Counts -/

/-- Canonical strictly increasing enumeration $i_1 < i_2 < \dots < i_d$ of
$\mathrm{supp}(\bm x - \bm x')$ when $d_{\mathrm{H}}(\bm x, \bm x') = d$. -/
noncomputable def diffSuppEmb {n q d : ℕ} (x x' : Fin n → Fin q)
    (hd : hammingDist x x' = d) : Fin d ↪o Fin n :=
  (diffSupp x x').orderEmbOfFin (by rw [card_diffSupp_eq_hammingDist, hd])

/-- Unfolding equation for `diffSuppEmb` in terms of `Finset.orderEmbOfFin`. -/
theorem diffSuppEmb_def {n q d : ℕ} (x x' : Fin n → Fin q) (hd : hammingDist x x' = d) :
    diffSuppEmb x x' hd =
      (diffSupp x x').orderEmbOfFin (by rw [card_diffSupp_eq_hammingDist, hd]) := by
  rfl

/-- The canonical enumeration `diffSuppEmb` of $\mathrm{supp}(\bm x - \bm x')$ is strictly
monotone. -/
theorem diffSuppEmb_strictMono {n q d : ℕ} (x x' : Fin n → Fin q)
    (hd : hammingDist x x' = d) :
    StrictMono (diffSuppEmb x x' hd) :=
  (diffSuppEmb x x' hd).strictMono

/-- Every coordinate produced by `diffSuppEmb` belongs to $\mathrm{supp}(\bm x - \bm x')$. -/
theorem diffSuppEmb_mem {n q d : ℕ} (x x' : Fin n → Fin q)
    (hd : hammingDist x x' = d) (lam : Fin d) :
    diffSuppEmb x x' hd lam ∈ diffSupp x x' :=
  Finset.orderEmbOfFin_mem (diffSupp x x') _ lam

/-- The image of `Fin d` under `diffSuppEmb` equals $\mathrm{supp}(\bm x - \bm x')$. -/
@[simp]
theorem image_univ_diffSuppEmb {n q d : ℕ} (x x' : Fin n → Fin q)
    (hd : hammingDist x x' = d) :
    Finset.univ.image (diffSuppEmb x x' hd) = diffSupp x x' := by
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hrange :=
    Finset.range_orderEmbOfFin (diffSupp x x') (by rw [card_diffSupp_eq_hammingDist, hd])
  change p ∈ Set.range (diffSuppEmb x x' hd) ↔ p ∈ diffSupp x x'
  rw [diffSuppEmb_def, hrange]
  exact Finset.mem_coe

/-- If $\mathrm{supp}(\bm x - \bm x')$ is disjoint from the unordered closed interval between $p$
and $p'$, then deleting $p$ from $\bm x$ and $p'$ from $\bm x'$ cannot decrease their Hamming
distance below $d_{\mathrm{H}}(\bm x, \bm x')$. -/
theorem le_hammingDist_deleteAt_of_disjoint_uIcc {n q : ℕ} {x x' : Fin n → Fin q}
    {p p' : Fin n} (hdisj : Disjoint (diffSupp x x') (Finset.uIcc p p')) :
    hammingDist x x' ≤ hammingDist (TauCeti.deleteAt x p) (TauCeti.deleteAt x' p') := by
  rcases le_or_gt p p' with hle | hgt
  · rw [Finset.uIcc_of_le hle] at hdisj
    rw [hammingDist_deleteAt_of_le x x' hle, Finset.sdiff_eq_self_of_disjoint hdisj,
      card_diffSupp_eq_hammingDist]
    exact Nat.le_add_right _ _
  · rw [Finset.uIcc_of_ge hgt.le] at hdisj
    rw [hammingDist_deleteAt_of_gt x x' hgt, Finset.sdiff_eq_self_of_disjoint hdisj,
      card_diffSupp_eq_hammingDist]
    exact Nat.le_add_right _ _

/-- If $d_{\mathrm{H}}(\bm x, \bm x') = d$ and $d' < d$, no pair of deletion positions
$(j_r, j'_{r'})$ whose unordered interval is disjoint from $\mathrm{supp}(\bm x - \bm x')$ can
achieve $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_r\}}, \bm x'_{[n]\setminus\{j'_{r'}\}}) = d'$. -/
theorem lem_dtn_jpj_run_one {n q m m' d d' : ℕ} {x x' : Fin n → Fin q}
    (j : Fin m → Fin n) (j' : Fin m' → Fin n)
    (hd : hammingDist x x' = d) (hd' : d' < d) :
    ¬ ∃ p : Fin m × Fin m',
      Disjoint (diffSupp x x') (Finset.uIcc (j p.1) (j' p.2)) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d' := by
  rintro ⟨⟨r, r'⟩, hdisj, hdist⟩
  have hle := le_hammingDist_deleteAt_of_disjoint_uIcc hdisj
  omega

/-- If $d_{\mathrm{H}}(\bm x, \bm x') = d$ and $d' < d$, the number of index pairs $(r, r')$ whose
unordered endpoint interval $[j_r, j'_{r'}] \cup [j'_{r'}, j_r]$ is disjoint from
$\mathrm{supp}(\bm x - \bm x')$ and whose deleted Hamming distance equals $d'$ is zero. -/
theorem lem_dtn_jpj_run_one_card {n q m m' d d' : ℕ} {x x' : Fin n → Fin q}
    (j : Fin m → Fin n) (j' : Fin m' → Fin n)
    (hd : hammingDist x x' = d) (hd' : d' < d) :
    ((Finset.univ : Finset (Fin m × Fin m')).filter (fun p ↦
      Disjoint (diffSupp x x') (Finset.uIcc (j p.1) (j' p.2)) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d')).card =
      0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  exact lem_dtn_jpj_run_one j j' hd hd' ⟨p, hp⟩

/-- When $\mathrm{supp}(\bm x - \bm x')$ is disjoint from the unordered interval between run
right-endpoints $j_r$ of $\bm x$ and $j'_{r'}$ of $\bm x'$ and $d_{\mathrm{H}}(\bm x, \bm x') = d$,
$d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_r\}}, \bm x'_{[n]\setminus\{j'_{r'}\}}) = d$ holds if and
only if $j_r = j'_{r'}$. -/
theorem lem_dtn_jpj_run_two_iff {n q m m' d : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hd : hammingDist x x' = d) {r : Fin m} {r' : Fin m'}
    (hdisj : Disjoint (diffSupp x x') (Finset.uIcc (j r) (j' r'))) :
    hammingDist (TauCeti.deleteAt x (j r)) (TauCeti.deleteAt x' (j' r')) = d ↔
      j r = j' r' := by
  constructor
  · intro hdist
    rcases lt_trichotomy (j r) (j' r') with hlt | heq | hgt
    · exfalso
      rw [Finset.uIcc_of_le hlt.le] at hdisj
      rw [hammingDist_deleteAt_of_le x x' hlt.le, Finset.sdiff_eq_self_of_disjoint hdisj,
        card_diffSupp_eq_hammingDist, hd] at hdist
      have hdelta : deltaRight x x' (j r) (j' r') = 0 := by omega
      rw [deltaRight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hdelta
      have hjr_lt : (j r).val < (j' r').val := hlt
      have hjr1 : (j r).val + 1 < n := by have := (j' r').isLt; omega
      let k₀ : Fin (n - 1) := ⟨(j r).val, by omega⟩
      have hk := hdelta (Finset.mem_univ k₀)
      push Not at hk
      have hx'_eq : x' (j r) = x ⟨(j r).val + 1, hjr1⟩ := hk le_rfl hjr_lt
      have hjr_not : j r ∉ diffSupp x x' :=
        Finset.disjoint_right.mp hdisj (Finset.mem_Icc.mpr ⟨le_rfl, hlt.le⟩)
      have hxx' : x (j r) = x' (j r) := notMem_diffSupp.mp hjr_not
      exact (isRunEndpoints_def x j ▸ hj).2.2.2 r hjr1 (hxx'.trans hx'_eq)
    · exact heq
    · exfalso
      rw [Finset.uIcc_of_ge hgt.le] at hdisj
      rw [hammingDist_deleteAt_of_gt x x' hgt, Finset.sdiff_eq_self_of_disjoint hdisj,
        card_diffSupp_eq_hammingDist, hd] at hdist
      have hdelta : deltaLeft x x' (j' r') (j r) = 0 := by omega
      rw [deltaLeft_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hdelta
      have hj'r'_lt : (j' r').val < (j r).val := hgt
      have hj'r'1 : (j' r').val + 1 < n := by have := (j r).isLt; omega
      let k₀ : Fin (n - 1) := ⟨(j' r').val, by omega⟩
      have hk := hdelta (Finset.mem_univ k₀)
      push Not at hk
      have hx_eq : x (j' r') = x' ⟨(j' r').val + 1, hj'r'1⟩ := hk le_rfl hj'r'_lt
      have hj'r'_not : j' r' ∉ diffSupp x x' :=
        Finset.disjoint_right.mp hdisj (Finset.mem_Icc.mpr ⟨le_rfl, hgt.le⟩)
      have hxx' : x (j' r') = x' (j' r') := notMem_diffSupp.mp hj'r'_not
      exact (isRunEndpoints_def x' j' ▸ hj').2.2.2 r' hj'r'1 (hxx'.symm.trans hx_eq)
  · intro heq
    rw [heq] at hdisj ⊢
    rw [Finset.uIcc_self] at hdisj
    rw [hammingDist_deleteAt_of_le x x' le_rfl, Finset.Icc_self,
      Finset.sdiff_eq_self_of_disjoint hdisj, card_diffSupp_eq_hammingDist, hd, deltaRight_self,
      add_zero]

/-- When $d_{\mathrm{H}}(\bm x, \bm x') = d$, at most $n - d$ run-endpoint pairs $(j_r, j'_{r'})$
have $\mathrm{supp}(\bm x - \bm x')$ disjoint from their unordered interval and deleted Hamming
distance equal to $d$. -/
theorem lem_dtn_jpj_run_two_card {n q m m' d : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hd : hammingDist x x' = d) :
    ((Finset.univ : Finset (Fin m × Fin m')).filter (fun p ↦
      Disjoint (diffSupp x x') (Finset.uIcc (j p.1) (j' p.2)) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d)).card ≤
      n - d := by
  have hsub : (Finset.univ \ diffSupp x x').card = n - d := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_diffSupp_eq_hammingDist, hd]
  rw [← hsub]
  refine Finset.card_le_card_of_injOn (fun p ↦ j p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hj_eq : j p.1 = j' p.2 := (lem_dtn_jpj_run_two_iff hj hj' hd hp.1).mp hp.2
    have hmem_uIcc : j p.1 ∈ Finset.uIcc (j p.1) (j' p.2) := by
      rw [hj_eq, Finset.uIcc_self]; exact Finset.mem_singleton_self _
    exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, Finset.disjoint_right.mp hp.1 hmem_uIcc⟩)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    dsimp only at heq
    have hr1 : p₁.1 = p₂.1 := (isRunEndpoints_def x j ▸ hj).1.injective heq
    have hj'1 : j' p₁.2 = j p₁.1 := ((lem_dtn_jpj_run_two_iff hj hj' hd hp₁.1).mp hp₁.2).symm
    have hj'2 : j' p₂.2 = j p₂.1 := ((lem_dtn_jpj_run_two_iff hj hj' hd hp₂.1).mp hp₂.2).symm
    have hr2 : p₁.2 = p₂.2 := (isRunEndpoints_def x' j' ▸ hj').1.injective
      (hj'1.trans (heq.trans hj'2.symm))
    exact Prod.ext hr1 hr2

private lemma unique_right_endpoint_of_disjoint_Icc {n q m' d : ℕ} {x x' : Fin n → Fin q}
    {j' : Fin m' → Fin n} (hj' : IsRunEndpoints x' j') (hd : hammingDist x x' = d)
    {p : Fin n} {r₁' r₂' : Fin m'} {d' : ℕ}
    (hlt₁ : p < j' r₁') (hdisj₁ : Disjoint (diffSupp x x') (Finset.Icc p (j' r₁')))
    (hdist₁ : hammingDist (TauCeti.deleteAt x p) (TauCeti.deleteAt x' (j' r₁')) = d')
    (hlt₂ : p < j' r₂') (hdisj₂ : Disjoint (diffSupp x x') (Finset.Icc p (j' r₂')))
    (hdist₂ : hammingDist (TauCeti.deleteAt x p) (TauCeti.deleteAt x' (j' r₂')) = d') :
    r₁' = r₂' := by
  have haux : ∀ {a b : Fin m'}, a < b →
      p < j' a → Disjoint (diffSupp x x') (Finset.Icc p (j' a)) →
      hammingDist (TauCeti.deleteAt x p) (TauCeti.deleteAt x' (j' a)) = d' →
      p < j' b → Disjoint (diffSupp x x') (Finset.Icc p (j' b)) →
      hammingDist (TauCeti.deleteAt x p) (TauCeti.deleteAt x' (j' b)) = d' → False := by
    intro a b hab hp_a hda hdist_a _ hdb hdist_b
    have hja_lt_jb : j' a < j' b := (isRunEndpoints_def x' j' ▸ hj').1 hab
    rw [hammingDist_deleteAt_of_le x x' hp_a.le, Finset.sdiff_eq_self_of_disjoint hda,
      card_diffSupp_eq_hammingDist, hd] at hdist_a
    rw [hammingDist_deleteAt_of_le x x' (lt_trans hp_a hja_lt_jb).le,
      Finset.sdiff_eq_self_of_disjoint hdb, card_diffSupp_eq_hammingDist, hd] at hdist_b
    have hsplit := deltaRight_split x x' hp_a.le hja_lt_jb.le
    have hzero : deltaRight x x' (j' a) (j' b) = 0 := by omega
    rw [deltaRight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    have hlt_val : (j' a).val < (j' b).val := hja_lt_jb
    have hja1 : (j' a).val + 1 < n := by have := (j' b).isLt; omega
    let k₀ : Fin (n - 1) := ⟨(j' a).val, by omega⟩
    have hk := hzero (Finset.mem_univ k₀)
    push Not at hk
    have hx'_eq : x' (j' a) = x ⟨(j' a).val + 1, hja1⟩ := hk le_rfl hlt_val
    have hmem_Icc : (⟨(j' a).val + 1, hja1⟩ : Fin n) ∈ Finset.Icc p (j' b) :=
      Finset.mem_Icc.mpr
        ⟨Fin.le_iff_val_le_val.mpr (show p.val ≤ (j' a).val + 1 by
            have : p.val < (j' a).val := hp_a; omega),
          Fin.le_iff_val_le_val.mpr (show (j' a).val + 1 ≤ (j' b).val by omega)⟩
    have hxx' : x ⟨(j' a).val + 1, hja1⟩ = x' ⟨(j' a).val + 1, hja1⟩ :=
      notMem_diffSupp.mp (Finset.disjoint_right.mp hdb hmem_Icc)
    exact (isRunEndpoints_def x' j' ▸ hj').2.2.2 a hja1 (hx'_eq.trans hxx')
  rcases lt_trichotomy r₁' r₂' with hlt | heq | hgt
  · exact False.elim (haux hlt hlt₁ hdisj₁ hdist₁ hlt₂ hdisj₂ hdist₂)
  · exact heq
  · exact False.elim (haux hgt hlt₂ hdisj₂ hdist₂ hlt₁ hdisj₁ hdist₁)

/-- When $d_{\mathrm{H}}(\bm x, \bm x') = d$, for any $d'$, at most $n - d$ run-endpoint pairs
$(j_r, j'_{r'})$ satisfy $j_r < j'_{r'}$, $\mathrm{supp}(\bm x - \bm x') \cap [j_r, j'_{r'}] =
\emptyset$, and $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_r\}}, \bm x'_{[n]\setminus\{j'_{r'}\}}) =
d'$. -/
theorem lem_dtn_jpj_run_three_lt {n q m m' d : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hd : hammingDist x x' = d) (d' : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m')).filter (fun p ↦
      j p.1 < j' p.2 ∧ Disjoint (diffSupp x x') (Finset.Icc (j p.1) (j' p.2)) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d')).card ≤
      n - d := by
  have hsub : (Finset.univ \ diffSupp x x').card = n - d := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_diffSupp_eq_hammingDist, hd]
  rw [← hsub]
  refine Finset.card_le_card_of_injOn (fun p ↦ j p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, Finset.disjoint_right.mp hp.2.1 (Finset.mem_Icc.mpr ⟨le_rfl, hp.1.le⟩)⟩)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    dsimp only at heq
    have hr1 : p₁.1 = p₂.1 := (isRunEndpoints_def x j ▸ hj).1.injective heq
    rw [← heq] at hp₂
    have hr2 : p₁.2 = p₂.2 := unique_right_endpoint_of_disjoint_Icc hj' hd
      hp₁.1 hp₁.2.1 hp₁.2.2 hp₂.1 hp₂.2.1 hp₂.2.2
    exact Prod.ext hr1 hr2

/-- When $d_{\mathrm{H}}(\bm x, \bm x') = d$, for any $d'$, at most $n - d$ run-endpoint pairs
$(j_r, j'_{r'})$ satisfy $j'_{r'} < j_r$, $\mathrm{supp}(\bm x - \bm x') \cap [j'_{r'}, j_r] =
\emptyset$, and $d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_r\}}, \bm x'_{[n]\setminus\{j'_{r'}\}}) =
d'$. -/
theorem lem_dtn_jpj_run_three_gt {n q m m' d : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    (hd : hammingDist x x' = d) (d' : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m')).filter (fun p ↦
      j' p.2 < j p.1 ∧ Disjoint (diffSupp x x') (Finset.Icc (j' p.2) (j p.1)) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d')).card ≤
      n - d := by
  have hd_swap : hammingDist x' x = d := by rwa [hammingDist_comm]
  have hbij : ((Finset.univ : Finset (Fin m × Fin m')).filter (fun p ↦
      j' p.2 < j p.1 ∧ Disjoint (diffSupp x x') (Finset.Icc (j' p.2) (j p.1)) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d')).card =
    ((Finset.univ : Finset (Fin m' × Fin m)).filter (fun q ↦
      j' q.1 < j q.2 ∧ Disjoint (diffSupp x' x) (Finset.Icc (j' q.1) (j q.2)) ∧
        hammingDist (TauCeti.deleteAt x' (j' q.1)) (TauCeti.deleteAt x (j q.2)) = d')).card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ Prod.swap_injective h) (fun q hq ↦ ⟨q.swap, ?_, Prod.swap_swap q⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [diffSupp_comm, hammingDist_comm]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rwa [diffSupp_comm, hammingDist_comm]
  rw [hbij]
  exact lem_dtn_jpj_run_three_lt hj' hj hd_swap d'

/-- Cardinality formula $S_{[i_\lambda, i_{\lambda'}]} = d - (\lambda' - \lambda + 1)$ for the
number of difference coordinates outside $[i_\lambda, i_{\lambda'}]$. -/
theorem card_diffSupp_sdiff_Icc_eq {n q d : ℕ} {x x' : Fin n → Fin q} {i : Fin d → Fin n}
    (hi_mono : StrictMono i) (hi_supp : Finset.univ.image i = diffSupp x x')
    {lam lam' : Fin d} (hlam : lam ≤ lam') :
    (diffSupp x x' \ Finset.Icc (i lam) (i lam')).card = d - (lam'.val - lam.val + 1) := by
  have heq : diffSupp x x' \ Finset.Icc (i lam) (i lam') =
      (Finset.univ \ Finset.Icc lam lam').image i := by
    ext p
    rw [← hi_supp, Finset.mem_sdiff, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, _, rfl⟩, hnot⟩
      refine ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs ↦ hnot ?_⟩, rfl⟩
      rw [Finset.mem_Icc] at hs ⊢
      exact ⟨hi_mono.monotone hs.1, hi_mono.monotone hs.2⟩
    · rintro ⟨s, hs, rfl⟩
      rw [Finset.mem_sdiff] at hs
      refine ⟨⟨s, Finset.mem_univ _, rfl⟩, fun hmem ↦ hs.2 ?_⟩
      rw [Finset.mem_Icc] at hmem ⊢
      exact ⟨hi_mono.le_iff_le.mp hmem.1, hi_mono.le_iff_le.mp hmem.2⟩
  rw [heq, Finset.card_image_of_injective _ hi_mono.injective,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Fin.card_Icc]
  have hle : lam.val ≤ lam'.val := hlam
  omega

private lemma runIndex_apply_eq_val {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) (r : Fin m) :
    runIndex x (j r) = r.val := by
  obtain ⟨hmono, hrange⟩ := isRunEndpoints_iff_range.mp hj
  have heq : (runEndpoints x).filter (fun e ↦ e < j r) =
      (Finset.Iio r).map ⟨j, hmono.injective⟩ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hend, hlt⟩ ↦ let ⟨s, hs⟩ := (hrange e).mpr hend
        ⟨s, hmono.lt_iff_lt.mp (hs ▸ hlt), hs⟩,
      fun ⟨s, hs, hse⟩ ↦ ⟨hse ▸ (hrange (j s)).mp ⟨s, rfl⟩, hse ▸ hmono hs⟩⟩
  rw [runIndex_def, heq, Finset.card_map, Fin.card_Iio]

/-- When $i_{\lambda-1} < j_r \le i_\lambda \le i_{\lambda'} \le j'_{r'} < i_{\lambda'+1}$, we
have $r \le \tau = \mathrm{runIndex}(\bm x, i_\lambda)$,
$\tau' = \mathrm{runIndex}(\bm x', i_{\lambda'}) \le r'$, and
$d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_r\}}, \bm x'_{[n]\setminus\{j'_{r'}\}}) =
S_{[i_\lambda, i_{\lambda'}]} + (\tau - r) + \Delta_{[i_\lambda, i_{\lambda'}]} + (r' - \tau')$. -/
theorem hammingDist_deleteAt_of_mem_gap_right {n q m m' d : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    {i : Fin d → Fin n} (hi_mono : StrictMono i) (hi_supp : Finset.univ.image i = diffSupp x x')
    {lam lam' : Fin d} (hlam : lam ≤ lam') {r : Fin m} {r' : Fin m'}
    (hlo : ∀ h : 0 < lam.val, i ⟨lam.val - 1, by omega⟩ < j r) (hjr : j r ≤ i lam)
    (hj'r' : i lam' ≤ j' r') (hhi : ∀ h : lam'.val + 1 < d, j' r' < i ⟨lam'.val + 1, h⟩) :
    r.val ≤ runIndex x (i lam) ∧
      runIndex x' (i lam') ≤ r'.val ∧
      hammingDist (TauCeti.deleteAt x (j r)) (TauCeti.deleteAt x' (j' r')) =
        (diffSupp x x' \ Finset.Icc (i lam) (i lam')).card +
          (runIndex x (i lam) - r.val) + deltaRight x x' (i lam) (i lam') +
          (r'.val - runIndex x' (i lam')) := by
  have hilam_le : i lam ≤ i lam' := hi_mono.monotone hlam
  have hjr_le_j'r' : j r ≤ j' r' := le_trans hjr (le_trans hilam_le hj'r')
  have hr_le : r.val ≤ runIndex x (i lam) := by
    rw [← runIndex_apply_eq_val hj r]; exact mono_runIndex x hjr
  have hr'_ge : runIndex x' (i lam') ≤ r'.val := by
    rw [← runIndex_apply_eq_val hj' r']; exact mono_runIndex x' hj'r'
  refine ⟨hr_le, hr'_ge, ?_⟩
  have hsdiff : diffSupp x x' \ Finset.Icc (j r) (j' r') =
      diffSupp x x' \ Finset.Icc (i lam) (i lam') := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_Icc]
    refine ⟨fun ⟨hp, hnot⟩ ↦ ⟨hp, fun ⟨h1, h2⟩ ↦ hnot ⟨le_trans hjr h1, le_trans h2 hj'r'⟩⟩,
      fun ⟨hp, hnot⟩ ↦ ⟨hp, fun ⟨h1, h2⟩ ↦ hnot ?_⟩⟩
    rw [← hi_supp, Finset.mem_image] at hp
    rcases hp with ⟨s, _, rfl⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hs_lt : s < lam := hi_mono.lt_iff_lt.mp hlt
      have hpos : 0 < lam.val := by have := hs_lt.le; omega
      have hs_le : s ≤ ⟨lam.val - 1, by omega⟩ :=
        Fin.le_iff_val_le_val.mpr (show s.val ≤ lam.val - 1 by
          have : s.val < lam.val := hs_lt; omega)
      exact not_lt_of_ge h1 (lt_of_le_of_lt (hi_mono.monotone hs_le) (hlo hpos))
    · by_contra hgt; push Not at hgt
      have hs_gt : lam' < s := hi_mono.lt_iff_lt.mp hgt
      have hlt_d : lam'.val + 1 < d := by have := s.isLt; have : lam'.val < s.val := hs_gt; omega
      have hs_ge : (⟨lam'.val + 1, hlt_d⟩ : Fin d) ≤ s :=
        Fin.le_iff_val_le_val.mpr (show lam'.val + 1 ≤ s.val by
          have : lam'.val < s.val := hs_gt; omega)
      exact not_lt_of_ge h2 (lt_of_lt_of_le (hhi hlt_d) (hi_mono.monotone hs_ge))
  have hd_left : deltaRight x x' (j r) (i lam) = runIndex x (i lam) - r.val := by
    have heq_self : deltaRight x x' (j r) (i lam) = deltaRight x x (j r) (i lam) := by
      rw [deltaRight_def, deltaRight_def]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hk_eq : (j r).val ≤ k.val → k.val < (i lam).val →
          x ⟨k.val, by omega⟩ = x' ⟨k.val, by omega⟩ := by
        intro h1 h2
        refine notMem_diffSupp.mp ?_
        rw [← hi_supp, Finset.mem_image]; push Not
        intro s _ heq_s
        have his_val : (i s).val = k.val := congrArg Fin.val heq_s
        have hs_lt : s < lam := hi_mono.lt_iff_lt.mp
          (Fin.lt_def.mpr (by omega))
        have hpos : 0 < lam.val := by have := hs_lt.le; omega
        have hs_le : s ≤ ⟨lam.val - 1, by omega⟩ :=
          Fin.le_iff_val_le_val.mpr (show s.val ≤ lam.val - 1 by
            have : s.val < lam.val := hs_lt; omega)
        have hlt_jr : (i s).val < (j r).val :=
          lt_of_le_of_lt (hi_mono.monotone hs_le) (hlo hpos)
        omega
      exact ⟨fun ⟨h1, h2, hne⟩ ↦ ⟨h1, h2, hk_eq h1 h2 ▸ hne⟩,
        fun ⟨h1, h2, hne⟩ ↦ ⟨h1, h2, (hk_eq h1 h2).symm ▸ hne⟩⟩
    rw [heq_self, deltaRight_self_eq_runIndex_sub x hjr, runIndex_apply_eq_val hj r]
  have hd_right : deltaRight x x' (i lam') (j' r') = r'.val - runIndex x' (i lam') := by
    have heq_self : deltaRight x x' (i lam') (j' r') = deltaRight x' x' (i lam') (j' r') := by
      rw [deltaRight_def, deltaRight_def]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hk1_eq : (i lam').val ≤ k.val → k.val < (j' r').val →
          x ⟨k.val + 1, by omega⟩ = x' ⟨k.val + 1, by omega⟩ := by
        intro h1 h2
        refine notMem_diffSupp.mp ?_
        rw [← hi_supp, Finset.mem_image]; push Not
        intro s _ heq_s
        have his_val : (i s).val = k.val + 1 := congrArg Fin.val heq_s
        have hs_gt : lam' < s := hi_mono.lt_iff_lt.mp
          (Fin.lt_def.mpr (by omega))
        have hlt_d : lam'.val + 1 < d := by
          have := s.isLt; have : lam'.val < s.val := hs_gt; omega
        have hs_ge : (⟨lam'.val + 1, hlt_d⟩ : Fin d) ≤ s :=
          Fin.le_iff_val_le_val.mpr (show lam'.val + 1 ≤ s.val by
            have : lam'.val < s.val := hs_gt; omega)
        have hgt_j'r' : (j' r').val < (i s).val :=
          lt_of_lt_of_le (hhi hlt_d) (hi_mono.monotone hs_ge)
        omega
      exact ⟨fun ⟨h1, h2, hne⟩ ↦ ⟨h1, h2, hk1_eq h1 h2 ▸ hne⟩,
        fun ⟨h1, h2, hne⟩ ↦ ⟨h1, h2, (hk1_eq h1 h2).symm ▸ hne⟩⟩
    rw [heq_self, deltaRight_self_eq_runIndex_sub x' hj'r', runIndex_apply_eq_val hj' r']
  rw [hammingDist_deleteAt_of_le x x' hjr_le_j'r', hsdiff,
    deltaRight_split x x' hjr (le_trans hilam_le hj'r'),
    deltaRight_split x x' hilam_le hj'r', hd_left, hd_right]
  omega

/-- For $d' < S_{[i_\lambda, i_{\lambda'}]} + \Delta_{[i_\lambda, i_{\lambda'}]}$, no run-endpoint
pair $(j_r, j'_{r'})$ satisfies $i_{\lambda-1} < j_r \le i_\lambda \le i_{\lambda'} \le j'_{r'} <
i_{\lambda'+1}$ and
$d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_r\}}, \bm x'_{[n]\setminus\{j'_{r'}\}}) = d'$. -/
theorem lem_dtn_jpj_run_four_empty {n q m m' d d' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    {i : Fin d → Fin n} (hi_mono : StrictMono i) (hi_supp : Finset.univ.image i = diffSupp x x')
    {lam lam' : Fin d} (hlam : lam ≤ lam')
    (hd' : d' < (diffSupp x x' \ Finset.Icc (i lam) (i lam')).card +
      deltaRight x x' (i lam) (i lam')) :
    ((Finset.univ : Finset (Fin m × Fin m')).filter (fun p ↦
      (∀ h : 0 < lam.val, i ⟨lam.val - 1, by omega⟩ < j p.1) ∧ j p.1 ≤ i lam ∧
        i lam' ≤ j' p.2 ∧ (∀ h : lam'.val + 1 < d, j' p.2 < i ⟨lam'.val + 1, h⟩) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d')).card =
      0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨r, r'⟩ _ ⟨hlo, hjr, hj'r', hhi, hdist⟩
  obtain ⟨_, _, hform⟩ :=
    hammingDist_deleteAt_of_mem_gap_right hj hj' hi_mono hi_supp hlam hlo hjr hj'r' hhi
  omega

/-- For any $d'$, at most $d' - S_{[i_\lambda, i_{\lambda'}]} - \Delta_{[i_\lambda, i_{\lambda'}]}
+ 1$ run-endpoint pairs $(j_r, j'_{r'})$ satisfy $i_{\lambda-1} < j_r \le i_\lambda \le
i_{\lambda'} \le j'_{r'} < i_{\lambda'+1}$ and
$d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_r\}}, \bm x'_{[n]\setminus\{j'_{r'}\}}) = d'$. -/
theorem lem_dtn_jpj_run_four_card {n q m m' d : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    {i : Fin d → Fin n} (hi_mono : StrictMono i) (hi_supp : Finset.univ.image i = diffSupp x x')
    {lam lam' : Fin d} (hlam : lam ≤ lam') (d' : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m')).filter (fun p ↦
      (∀ h : 0 < lam.val, i ⟨lam.val - 1, by omega⟩ < j p.1) ∧ j p.1 ≤ i lam ∧
        i lam' ≤ j' p.2 ∧ (∀ h : lam'.val + 1 < d, j' p.2 < i ⟨lam'.val + 1, h⟩) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d')).card ≤
      d' - (diffSupp x x' \ Finset.Icc (i lam) (i lam')).card -
        deltaRight x x' (i lam) (i lam') + 1 := by
  rw [← Finset.card_range
    (d' - (diffSupp x x' \ Finset.Icc (i lam) (i lam')).card -
      deltaRight x x' (i lam) (i lam') + 1)]
  refine Finset.card_le_card_of_injOn (fun p ↦ runIndex x (i lam) - p.1.val)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨_, _, hform⟩ := hammingDist_deleteAt_of_mem_gap_right hj hj' hi_mono hi_supp hlam
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only
    have hdist := hp.2.2.2.2
    omega
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    dsimp only at heq
    obtain ⟨hr₁, hr₁', hform₁⟩ := hammingDist_deleteAt_of_mem_gap_right hj hj' hi_mono hi_supp
      hlam hp₁.1 hp₁.2.1 hp₁.2.2.1 hp₁.2.2.2.1
    obtain ⟨hr₂, hr₂', hform₂⟩ := hammingDist_deleteAt_of_mem_gap_right hj hj' hi_mono hi_supp
      hlam hp₂.1 hp₂.2.1 hp₂.2.2.1 hp₂.2.2.2.1
    have hdist₁ := hp₁.2.2.2.2
    have hdist₂ := hp₂.2.2.2.2
    have h1 : p₁.1.val = p₂.1.val := by omega
    have h2 : p₁.2.val = p₂.2.val := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- When $i_{\lambda-1} < j'_{r'} \le i_\lambda \le i_{\lambda'} \le j_r < i_{\lambda'+1}$, we
have $r' \le \tau' = \mathrm{runIndex}(\bm x', i_\lambda)$,
$\tau = \mathrm{runIndex}(\bm x, i_{\lambda'}) \le r$, and
$d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_r\}}, \bm x'_{[n]\setminus\{j'_{r'}\}}) =
S_{[i_\lambda, i_{\lambda'}]} + (\tau' - r') + \Delta'_{[i_\lambda, i_{\lambda'}]} + (r - \tau)$.
-/
theorem hammingDist_deleteAt_of_mem_gap_left {n q m m' d : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    {i : Fin d → Fin n} (hi_mono : StrictMono i) (hi_supp : Finset.univ.image i = diffSupp x x')
    {lam lam' : Fin d} (hlam : lam ≤ lam') {r : Fin m} {r' : Fin m'}
    (hlo : ∀ h : 0 < lam.val, i ⟨lam.val - 1, by omega⟩ < j' r') (hj'r' : j' r' ≤ i lam)
    (hjr : i lam' ≤ j r) (hhi : ∀ h : lam'.val + 1 < d, j r < i ⟨lam'.val + 1, h⟩) :
    r'.val ≤ runIndex x' (i lam) ∧
      runIndex x (i lam') ≤ r.val ∧
      hammingDist (TauCeti.deleteAt x (j r)) (TauCeti.deleteAt x' (j' r')) =
        (diffSupp x x' \ Finset.Icc (i lam) (i lam')).card +
          (runIndex x' (i lam) - r'.val) + deltaLeft x x' (i lam) (i lam') +
          (r.val - runIndex x (i lam')) := by
  have hi_supp' : Finset.univ.image i = diffSupp x' x := by rwa [diffSupp_comm]
  obtain ⟨hr', hr, hform⟩ :=
    hammingDist_deleteAt_of_mem_gap_right hj' hj hi_mono hi_supp' hlam hlo hj'r' hjr hhi
  rw [hammingDist_comm, diffSupp_comm x' x, ← deltaLeft_eq_deltaRight_swap] at hform
  exact ⟨hr', hr, hform⟩

/-- For $d' < S_{[i_\lambda, i_{\lambda'}]} + \Delta'_{[i_\lambda, i_{\lambda'}]}$, no run-endpoint
pair $(j_r, j'_{r'})$ satisfies $i_{\lambda-1} < j'_{r'} \le i_\lambda \le i_{\lambda'} \le j_r <
i_{\lambda'+1}$ and
$d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_r\}}, \bm x'_{[n]\setminus\{j'_{r'}\}}) = d'$. -/
theorem lem_dtn_jpj_run_five_empty {n q m m' d d' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    {i : Fin d → Fin n} (hi_mono : StrictMono i) (hi_supp : Finset.univ.image i = diffSupp x x')
    {lam lam' : Fin d} (hlam : lam ≤ lam')
    (hd' : d' < (diffSupp x x' \ Finset.Icc (i lam) (i lam')).card +
      deltaLeft x x' (i lam) (i lam')) :
    ((Finset.univ : Finset (Fin m × Fin m')).filter (fun p ↦
      (∀ h : 0 < lam.val, i ⟨lam.val - 1, by omega⟩ < j' p.2) ∧ j' p.2 ≤ i lam ∧
        i lam' ≤ j p.1 ∧ (∀ h : lam'.val + 1 < d, j p.1 < i ⟨lam'.val + 1, h⟩) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d')).card =
      0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨r, r'⟩ _ ⟨hlo, hj'r', hjr, hhi, hdist⟩
  obtain ⟨_, _, hform⟩ :=
    hammingDist_deleteAt_of_mem_gap_left hj hj' hi_mono hi_supp hlam hlo hj'r' hjr hhi
  omega

/-- For any $d'$, at most $d' - S_{[i_\lambda, i_{\lambda'}]} - \Delta'_{[i_\lambda, i_{\lambda'}]}
+ 1$ run-endpoint pairs $(j_r, j'_{r'})$ satisfy $i_{\lambda-1} < j'_{r'} \le i_\lambda \le
i_{\lambda'} \le j_r < i_{\lambda'+1}$ and
$d_{\mathrm{H}}(\bm x_{[n]\setminus\{j_r\}}, \bm x'_{[n]\setminus\{j'_{r'}\}}) = d'$. -/
theorem lem_dtn_jpj_run_five_card {n q m m' d : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j')
    {i : Fin d → Fin n} (hi_mono : StrictMono i) (hi_supp : Finset.univ.image i = diffSupp x x')
    {lam lam' : Fin d} (hlam : lam ≤ lam') (d' : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m')).filter (fun p ↦
      (∀ h : 0 < lam.val, i ⟨lam.val - 1, by omega⟩ < j' p.2) ∧ j' p.2 ≤ i lam ∧
        i lam' ≤ j p.1 ∧ (∀ h : lam'.val + 1 < d, j p.1 < i ⟨lam'.val + 1, h⟩) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d')).card ≤
      d' - (diffSupp x x' \ Finset.Icc (i lam) (i lam')).card -
        deltaLeft x x' (i lam) (i lam') + 1 := by
  have hi_supp' : Finset.univ.image i = diffSupp x' x := by rwa [diffSupp_comm]
  have hbij : ((Finset.univ : Finset (Fin m × Fin m')).filter (fun p ↦
      (∀ h : 0 < lam.val, i ⟨lam.val - 1, by omega⟩ < j' p.2) ∧ j' p.2 ≤ i lam ∧
        i lam' ≤ j p.1 ∧ (∀ h : lam'.val + 1 < d, j p.1 < i ⟨lam'.val + 1, h⟩) ∧
        hammingDist (TauCeti.deleteAt x (j p.1)) (TauCeti.deleteAt x' (j' p.2)) = d')).card =
    ((Finset.univ : Finset (Fin m' × Fin m)).filter (fun q ↦
      (∀ h : 0 < lam.val, i ⟨lam.val - 1, by omega⟩ < j' q.1) ∧ j' q.1 ≤ i lam ∧
        i lam' ≤ j q.2 ∧ (∀ h : lam'.val + 1 < d, j q.2 < i ⟨lam'.val + 1, h⟩) ∧
        hammingDist (TauCeti.deleteAt x' (j' q.1)) (TauCeti.deleteAt x (j q.2)) = d')).card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ Prod.swap_injective h) (fun q hq ↦ ⟨q.swap, ?_, Prod.swap_swap q⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [hammingDist_comm]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rwa [hammingDist_comm]
  rw [hbij, diffSupp_comm x x', deltaLeft_eq_deltaRight_swap]
  exact lem_dtn_jpj_run_four_card hj' hj hi_mono hi_supp' hlam d'

/-! ### Adjacent-Run Simplifications for $d = 2$ -/

private def shiftIdx {n : ℕ} (hi t : Fin n) (hne : t ≠ hi) : Fin (n - 1) :=
  if hlt : t.val < hi.val then
    ⟨t.val, by have := hi.isLt; omega⟩
  else
    ⟨t.val - 1, by
      have := t.isLt
      have hne_val : t.val ≠ hi.val := fun h ↦ hne (Fin.ext h)
      omega⟩

private lemma deleteIdx_shiftIdx_of_not_mem_Icc {n : ℕ} {lo hi p t : Fin n}
    (hlo : lo ≤ p) (hhi : p ≤ hi) (hnot : ¬ (lo ≤ t ∧ t ≤ hi)) (hne : t ≠ hi) :
    Fin.deleteIdx p (shiftIdx hi t hne) = t := by
  have hlo_val : lo.val ≤ p.val := hlo
  have hhi_val : p.val ≤ hi.val := hhi
  unfold shiftIdx
  split_ifs with hlt
  · have ht_lt_lo : t.val < lo.val := by
      by_contra hge
      exact hnot ⟨Fin.le_iff_val_le_val.mpr (by omega), Fin.le_iff_val_le_val.mpr (by omega)⟩
    have hk_lt : (⟨t.val, by have := hi.isLt; omega⟩ : Fin (n - 1)).val < p.val := by
      change t.val < p.val; omega
    exact Fin.ext (Fin.deleteIdx_of_lt hk_lt)
  · have hne_val : t.val ≠ hi.val := fun h ↦ hne (Fin.ext h)
    have hhi_lt_t : hi.val < t.val := by omega
    have hk_ge : p.val ≤ (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin (n - 1)).val := by
      change p.val ≤ t.val - 1; omega
    apply Fin.ext
    rw [Fin.deleteIdx_of_ge hk_ge]
    change t.val - 1 + 1 = t.val
    omega

private lemma ne_shiftIdx_of_mem_Ico {n : ℕ} {lo hi t : Fin n}
    (hnot : ¬ (lo ≤ t ∧ t ≤ hi)) (hne : t ≠ hi) {k : Fin (n - 1)}
    (h1 : lo.val ≤ k.val) (h2 : k.val < hi.val) :
    k ≠ shiftIdx hi t hne := fun h ↦ by
  have hd : (Fin.deleteIdx hi k).val = t.val :=
    congrArg Fin.val ((congrArg (Fin.deleteIdx hi) h).trans
      (deleteIdx_shiftIdx_of_not_mem_Icc (Fin.le_iff_val_le_val.mpr (by omega)) le_rfl hnot hne))
  rw [Fin.deleteIdx_of_lt h2] at hd
  exact hnot ⟨Fin.le_iff_val_le_val.mpr (by omega), Fin.le_iff_val_le_val.mpr (by omega)⟩

private lemma deleteIdx_eq_outside_Ico {n : ℕ} {lo hi : Fin n} (hle : lo ≤ hi)
    {k : Fin (n - 1)} (hk : ¬ (lo.val ≤ k.val ∧ k.val < hi.val)) :
    Fin.deleteIdx lo k = Fin.deleteIdx hi k := by
  have hle_val : lo.val ≤ hi.val := hle
  rcases lt_or_ge k.val lo.val with hlt | hge
  · exact Fin.ext ((Fin.deleteIdx_of_lt hlt).trans
      (Fin.deleteIdx_of_lt (lt_of_lt_of_le hlt hle_val)).symm)
  · have hge_hi : hi.val ≤ k.val := by omega
    exact Fin.ext ((Fin.deleteIdx_of_ge hge).trans (Fin.deleteIdx_of_ge hge_hi).symm)

private lemma deleteAt_at_step {n q : ℕ} {x x' : Fin n → Fin q} {p₁ a b hi : Fin n}
    (hp₁a : p₁ ≤ a) (hab : a < b) (hbhi : b ≤ hi)
    (hxx' : ∀ c : Fin n, p₁ ≤ c → c ≤ hi → x c = x' c)
    (hconst : ∀ c : Fin n, a < c → c ≤ b → x c = x b)
    {k : Fin (n - 1)} (hk : k.val = a.val) :
    TauCeti.deleteAt x hi k = x a ∧ TauCeti.deleteAt x' hi k = x a ∧
      TauCeti.deleteAt x p₁ k = x b ∧ TauCeti.deleteAt x' p₁ k = x b := by
  have ha_lt_b : a.val < b.val := hab
  have hb_le_hi : b.val ≤ hi.val := hbhi
  have hp₁_le_a : p₁.val ≤ a.val := hp₁a
  have hd_hi : Fin.deleteIdx hi k = a :=
    Fin.ext ((Fin.deleteIdx_of_lt (show k.val < hi.val by omega)).trans hk)
  have hd_p₁ : Fin.deleteIdx p₁ k = ⟨a.val + 1, by have := hi.isLt; omega⟩ :=
    Fin.ext ((Fin.deleteIdx_of_ge (show p₁.val ≤ k.val by omega)).trans (congrArg (· + 1) hk))
  have hc_gt : a < ⟨a.val + 1, by have := hi.isLt; omega⟩ :=
    Fin.lt_def.mpr (Nat.lt_succ_self a.val)
  have hc_le : (⟨a.val + 1, by have := hi.isLt; omega⟩ : Fin n) ≤ b :=
    Fin.le_iff_val_le_val.mpr (show a.val + 1 ≤ b.val by omega)
  have hx_c : x ⟨a.val + 1, by have := hi.isLt; omega⟩ = x b := hconst _ hc_gt hc_le
  have hx'_c : x' ⟨a.val + 1, by have := hi.isLt; omega⟩ = x b :=
    (hxx' _ (le_trans hp₁a hc_gt.le) (le_trans hc_le hbhi)).symm.trans hx_c
  exact ⟨by simp [TauCeti.deleteAt_apply, hd_hi],
    by simp [TauCeti.deleteAt_apply, hd_hi, ← hxx' a hp₁a (le_trans hab.le hbhi)],
    by simp [TauCeti.deleteAt_apply, hd_p₁, hx_c],
    by simp [TauCeti.deleteAt_apply, hd_p₁, hx'_c]⟩

private lemma deleteAt_inside_step {n q : ℕ} {x x' : Fin n → Fin q} {p₁ a b hi : Fin n}
    (hp₁a : p₁ ≤ a) (hbhi : b ≤ hi)
    (hxx' : ∀ c : Fin n, p₁ ≤ c → c ≤ hi → x c = x' c)
    (hconst : ∀ c : Fin n, a < c → c ≤ b → x c = x b)
    {k : Fin (n - 1)} (hak : a.val < k.val) (hkb : k.val < b.val) :
    TauCeti.deleteAt x hi k = TauCeti.deleteAt x' hi k ∧
      TauCeti.deleteAt x' hi k = TauCeti.deleteAt x p₁ k ∧
      TauCeti.deleteAt x p₁ k = TauCeti.deleteAt x' p₁ k := by
  have hb_le_hi : b.val ≤ hi.val := hbhi
  have hp₁_le_a : p₁.val ≤ a.val := hp₁a
  have hd_hi : Fin.deleteIdx hi k = ⟨k.val, by have := hi.isLt; omega⟩ :=
    Fin.ext (Fin.deleteIdx_of_lt (show k.val < hi.val by omega))
  have hd_p₁ : Fin.deleteIdx p₁ k = ⟨k.val + 1, by have := hi.isLt; omega⟩ :=
    Fin.ext (Fin.deleteIdx_of_ge (show p₁.val ≤ k.val by omega))
  have hc1_gt : a < ⟨k.val, by have := hi.isLt; omega⟩ := Fin.lt_def.mpr hak
  have hc1_le : (⟨k.val, by have := hi.isLt; omega⟩ : Fin n) ≤ b :=
    Fin.le_iff_val_le_val.mpr (show k.val ≤ b.val by omega)
  have hc2_gt : a < ⟨k.val + 1, by have := hi.isLt; omega⟩ :=
    Fin.lt_def.mpr (show a.val < k.val + 1 by omega)
  have hc2_le : (⟨k.val + 1, by have := hi.isLt; omega⟩ : Fin n) ≤ b :=
    Fin.le_iff_val_le_val.mpr (show k.val + 1 ≤ b.val by omega)
  have h1 := hconst _ hc1_gt hc1_le
  have h2 := (hxx' _ (le_trans hp₁a hc1_gt.le) (le_trans hc1_le hbhi)).symm.trans h1
  have h3 := hconst _ hc2_gt hc2_le
  have h4 := (hxx' _ (le_trans hp₁a hc2_gt.le) (le_trans hc2_le hbhi)).symm.trans h3
  simp [TauCeti.deleteAt_apply, hd_hi, hd_p₁, h1, h2, h3, h4]

private lemma hammingDist_le_two_of_subset_pair {m q : ℕ} {w v : Fin m → Fin q}
    (a b : Fin m) (h : ∀ k : Fin m, w k ≠ v k → k = a ∨ k = b) :
    hammingDist w v ≤ 2 := by
  have hsub : Finset.univ.filter (fun k ↦ w k ≠ v k) ⊆ {a, b} := fun k hk ↦ by
    rw [Finset.mem_filter] at hk
    rcases h k hk.2 with rfl | rfl <;> simp
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le a {b}) (by simp))

private lemma hammingDist_le_two_of_eq_outside {m q : ℕ} {w v : Fin m → Fin q}
    {S : Finset (Fin m)} (hout : ∀ k ∉ S, v k = w k) (a b : Fin m)
    (hS : ∀ k ∈ S, k ≠ a → k ≠ b → v k = w k) :
    hammingDist w v ≤ 2 :=
  hammingDist_le_two_of_subset_pair a b fun k hne ↦ by
    by_cases hk : k ∈ S
    · by_contra hab; push Not at hab
      exact hne (hS k hk hab.1 hab.2).symm
    · exact False.elim (hne (hout k hk).symm)

private lemma hammingDist_le_two_triple {m q : ℕ} {w v : Fin m → Fin q} {c₁ c₂ c₃ : Fin m}
    (hout : ∀ k ∉ ({c₁, c₂, c₃} : Finset (Fin m)), v k = w k) (a b : Fin m)
    (h₁ : c₁ = a ∨ c₁ = b ∨ v c₁ = w c₁) (h₂ : c₂ = a ∨ c₂ = b ∨ v c₂ = w c₂)
    (h₃ : c₃ = a ∨ c₃ = b ∨ v c₃ = w c₃) :
    hammingDist w v ≤ 2 :=
  hammingDist_le_two_of_eq_outside hout a b fun k hk hka hkb ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact (h₁.resolve_left hka).resolve_left hkb
    · exact (h₂.resolve_left hka).resolve_left hkb
    · exact (h₃.resolve_left hka).resolve_left hkb

private lemma hammingDist_le_two_quad {m q : ℕ} {w v : Fin m → Fin q} {c₁ c₂ c₃ c₄ : Fin m}
    (hout : ∀ k ∉ ({c₁, c₂, c₃, c₄} : Finset (Fin m)), v k = w k) (a b : Fin m)
    (h₁ : c₁ = a ∨ c₁ = b ∨ v c₁ = w c₁) (h₂ : c₂ = a ∨ c₂ = b ∨ v c₂ = w c₂)
    (h₃ : c₃ = a ∨ c₃ = b ∨ v c₃ = w c₃) (h₄ : c₄ = a ∨ c₄ = b ∨ v c₄ = w c₄) :
    hammingDist w v ≤ 2 :=
  hammingDist_le_two_of_eq_outside hout a b fun k hk hka hkb ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (h₁.resolve_left hka).resolve_left hkb
    · exact (h₂.resolve_left hka).resolve_left hkb
    · exact (h₃.resolve_left hka).resolve_left hkb
    · exact (h₄.resolve_left hka).resolve_left hkb

private lemma ePair_subset_union_of_two_adj {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (hne12 : i₁ ≠ i₂) (hS : diffSupp x x' = {i₁, i₂}) {p₁ hi : Fin n} (hp : p₁ < hi)
    (hdisj : ∀ t ∈ ({i₁, i₂} : Finset (Fin n)), ¬ (p₁ ≤ t ∧ t ≤ hi))
    (hconst₂ : ∀ c : Fin n, p₁ < c → c ≤ hi → x c = x hi)
    (hsep : x p₁ ≠ x hi) :
    ePair x x' hi p₁ ⊆ ePair x x' hi hi ∪ ePair x x' p₁ p₁ := by
  have hi₁_not : ¬ (p₁ ≤ i₁ ∧ i₁ ≤ hi) := hdisj i₁ (by simp)
  have hi₂_not : ¬ (p₁ ≤ i₂ ∧ i₂ ≤ hi) := hdisj i₂ (by simp)
  have hi₁_ne : i₁ ≠ hi := fun h ↦ hi₁_not ⟨h ▸ hp.le, h ▸ le_rfl⟩
  have hi₂_ne : i₂ ≠ hi := fun h ↦ hi₂_not ⟨h ▸ hp.le, h ▸ le_rfl⟩
  have hp_val : p₁.val < hi.val := hp
  let k₀ : Fin (n - 1) := ⟨p₁.val, by have := hi.isLt; omega⟩
  set s₁ : Fin (n - 1) := shiftIdx hi i₁ hi₁_ne
  set s₂ : Fin (n - 1) := shiftIdx hi i₂ hi₂_ne
  have hs₁_hi : Fin.deleteIdx hi s₁ = i₁ :=
    deleteIdx_shiftIdx_of_not_mem_Icc hp.le le_rfl hi₁_not hi₁_ne
  have hs₁_p₁ : Fin.deleteIdx p₁ s₁ = i₁ :=
    deleteIdx_shiftIdx_of_not_mem_Icc le_rfl hp.le hi₁_not hi₁_ne
  have hs₂_hi : Fin.deleteIdx hi s₂ = i₂ :=
    deleteIdx_shiftIdx_of_not_mem_Icc hp.le le_rfl hi₂_not hi₂_ne
  have hs₂_p₁ : Fin.deleteIdx p₁ s₂ = i₂ :=
    deleteIdx_shiftIdx_of_not_mem_Icc le_rfl hp.le hi₂_not hi₂_ne
  have hk₀_s₁ : k₀ ≠ s₁ := ne_shiftIdx_of_mem_Ico hi₁_not hi₁_ne le_rfl hp_val
  have hk₀_s₂ : k₀ ≠ s₂ := ne_shiftIdx_of_mem_Ico hi₂_not hi₂_ne le_rfl hp_val
  have hs₁_s₂ : s₁ ≠ s₂ := fun h ↦ hne12 (hs₁_hi.symm.trans ((congrArg _ h).trans hs₂_hi))
  rw [ePair_def, ePair_def, ePair_def]
  set u := TauCeti.deleteAt x hi
  set u' := TauCeti.deleteAt x' p₁
  set u₁ := TauCeti.deleteAt x' hi
  set u₂ := TauCeti.deleteAt x p₁
  have hx_eq_x'_on_Icc : ∀ c : Fin n, p₁ ≤ c → c ≤ hi → x c = x' c := fun c hc1 hc2 ↦ by
    refine notMem_diffSupp.mp ?_
    rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ hi₁_not ⟨h ▸ hc1, h ▸ hc2⟩, fun h ↦ hi₂_not ⟨h ▸ hc1, h ▸ hc2⟩⟩
  have hk₀_vals : u k₀ = x p₁ ∧ u₁ k₀ = x p₁ ∧ u₂ k₀ = x hi ∧ u' k₀ = x hi :=
    deleteAt_at_step le_rfl hp le_rfl hx_eq_x'_on_Icc hconst₂ rfl
  have hs₁_vals : u s₁ = x i₁ ∧ u₁ s₁ = x' i₁ ∧ u₂ s₁ = x i₁ ∧ u' s₁ = x' i₁ :=
    ⟨by simp [u, TauCeti.deleteAt_apply, hs₁_hi], by simp [u₁, TauCeti.deleteAt_apply, hs₁_hi],
      by simp [u₂, TauCeti.deleteAt_apply, hs₁_p₁], by simp [u', TauCeti.deleteAt_apply, hs₁_p₁]⟩
  have hs₂_vals : u s₂ = x i₂ ∧ u₁ s₂ = x' i₂ ∧ u₂ s₂ = x i₂ ∧ u' s₂ = x' i₂ :=
    ⟨by simp [u, TauCeti.deleteAt_apply, hs₂_hi], by simp [u₁, TauCeti.deleteAt_apply, hs₂_hi],
      by simp [u₂, TauCeti.deleteAt_apply, hs₂_p₁], by simp [u', TauCeti.deleteAt_apply, hs₂_p₁]⟩
  have houtside : ∀ k : Fin (n - 1), k ∉ ({k₀, s₁, s₂} : Finset (Fin (n - 1))) →
      u k = u₁ k ∧ u₁ k = u₂ k ∧ u₂ k = u' k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; push Not at hk
    by_cases hIco : p₁.val ≤ k.val ∧ k.val < hi.val
    · have hk_gt : p₁.val < k.val := by
        have hne_val : k.val ≠ p₁.val := fun h ↦ hk.1 (Fin.ext h)
        omega
      exact deleteAt_inside_step le_rfl le_rfl hx_eq_x'_on_Icc hconst₂ hk_gt hIco.2
    · have hd_eq := deleteIdx_eq_outside_Ico hp.le hIco
      have hidx_not : Fin.deleteIdx hi k ∉ diffSupp x x' := by
        rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨fun h ↦ hk.2.1 (Fin.deleteIdx_injective hi (h.trans hs₁_hi.symm)),
          fun h ↦ hk.2.2 (Fin.deleteIdx_injective hi (h.trans hs₂_hi.symm))⟩
      have hxx' := notMem_diffSupp.mp hidx_not
      simp [u, u₁, u₂, u', TauCeti.deleteAt_apply, hd_eq, hxx']
  have hdiff_uu' : diffSupp u u' = {k₀, s₁, s₂} := by
    have hi₁_diff : x i₁ ≠ x' i₁ := mem_diffSupp.mp (hS ▸ by simp)
    have hi₂_diff : x i₂ ≠ x' i₂ := mem_diffSupp.mp (hS ▸ by simp)
    ext k
    by_cases hk : k ∈ ({k₀, s₁, s₂} : Finset (Fin (n - 1)))
    · simp only [hk, iff_true, mem_diffSupp]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · rw [hk₀_vals.1, hk₀_vals.2.2.2]; exact hsep
      · rw [hs₁_vals.1, hs₁_vals.2.2.2]; exact hi₁_diff
      · rw [hs₂_vals.1, hs₂_vals.2.2.2]; exact hi₂_diff
    · simp only [hk, iff_false, notMem_diffSupp]
      obtain ⟨h1, h2, h3⟩ := houtside k hk
      exact h1.trans (h2.trans h3)
  intro v hv
  have hv_mem := mem_subBallInter.mp hv
  obtain ⟨hv_out, hv_cases⟩ :=
    (mem_subBallInter_two_of_diffSupp_triple hk₀_s₁ hk₀_s₂ hs₁_s₂ hdiff_uu' v).mp hv
  have hout₁ : ∀ k ∉ ({k₀, s₁, s₂} : Finset (Fin (n - 1))), v k = u₁ k :=
    fun k hk ↦ (hv_out k hk).trans (houtside k hk).1
  have hout₂ : ∀ k ∉ ({k₀, s₁, s₂} : Finset (Fin (n - 1))), v k = u₂ k :=
    fun k hk ↦ (hout₁ k hk).trans (houtside k hk).2.1
  have eu₁_k₀ : u k₀ = u₁ k₀ := hk₀_vals.1.trans hk₀_vals.2.1.symm
  have eu₁_s₁ : u' s₁ = u₁ s₁ := hs₁_vals.2.2.2.trans hs₁_vals.2.1.symm
  have eu₁_s₂ : u' s₂ = u₁ s₂ := hs₂_vals.2.2.2.trans hs₂_vals.2.1.symm
  have eu₂_k₀ : u' k₀ = u₂ k₀ := hk₀_vals.2.2.2.trans hk₀_vals.2.2.1.symm
  have eu₂_s₁ : u s₁ = u₂ s₁ := hs₁_vals.1.trans hs₁_vals.2.2.1.symm
  have eu₂_s₂ : u s₂ = u₂ s₂ := hs₂_vals.1.trans hs₂_vals.2.2.1.symm
  rw [Finset.mem_union, mem_subBallInter, mem_subBallInter]
  rcases hv_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hv_mem.1, hammingDist_le_two_triple hout₁ k₀ s₁
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (h2.trans eu₁_s₂)))⟩
  · exact Or.inl ⟨hv_mem.1, hammingDist_le_two_triple hout₁ k₀ s₂
      (Or.inl rfl) (Or.inr (Or.inr (h1.trans eu₁_s₁))) (Or.inr (Or.inl rfl))⟩
  · exact Or.inl ⟨hv_mem.1, hammingDist_le_two_triple hout₁ s₁ s₁
      (Or.inr (Or.inr (h1.trans eu₁_k₀))) (Or.inl rfl) (Or.inr (Or.inr (h2.trans eu₁_s₂)))⟩
  · exact Or.inr ⟨hammingDist_le_two_triple hout₂ s₁ s₁
      (Or.inr (Or.inr (h1.trans eu₂_k₀))) (Or.inl rfl) (Or.inr (Or.inr (h2.trans eu₂_s₂))),
      hv_mem.2⟩
  · exact Or.inl ⟨hv_mem.1, hammingDist_le_two_triple hout₁ s₂ s₂
      (Or.inr (Or.inr (h1.trans eu₁_k₀))) (Or.inr (Or.inr (h2.trans eu₁_s₁))) (Or.inl rfl)⟩
  · exact Or.inr ⟨hammingDist_le_two_triple hout₂ s₂ s₂
      (Or.inr (Or.inr (h1.trans eu₂_k₀))) (Or.inr (Or.inr (h2.trans eu₂_s₁))) (Or.inl rfl),
      hv_mem.2⟩

private lemma ePair_subset_union_of_three_adj {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (hne12 : i₁ ≠ i₂) (hS : diffSupp x x' = {i₁, i₂}) {p₁ p₂ hi : Fin n}
    (hp₁₂ : p₁ < p₂) (hp₂₃ : p₂ < hi)
    (hdisj : ∀ t ∈ ({i₁, i₂} : Finset (Fin n)), ¬ (p₁ ≤ t ∧ t ≤ hi))
    (hconst₂ : ∀ c : Fin n, p₁ < c → c ≤ p₂ → x c = x p₂)
    (hconst₃ : ∀ c : Fin n, p₂ < c → c ≤ hi → x c = x hi)
    (hsep₁ : x p₁ ≠ x p₂) (hsep₂ : x p₂ ≠ x hi) :
    ePair x x' hi p₁ ⊆ ePair x x' hi hi ∪ ePair x x' p₁ p₁ := by
  have hp : p₁ < hi := lt_trans hp₁₂ hp₂₃
  have hi₁_not : ¬ (p₁ ≤ i₁ ∧ i₁ ≤ hi) := hdisj i₁ (by simp)
  have hi₂_not : ¬ (p₁ ≤ i₂ ∧ i₂ ≤ hi) := hdisj i₂ (by simp)
  have hi₁_ne : i₁ ≠ hi := fun h ↦ hi₁_not ⟨h ▸ hp.le, h ▸ le_rfl⟩
  have hi₂_ne : i₂ ≠ hi := fun h ↦ hi₂_not ⟨h ▸ hp.le, h ▸ le_rfl⟩
  have hp₁₂_val : p₁.val < p₂.val := hp₁₂
  have hp₂₃_val : p₂.val < hi.val := hp₂₃
  let k₁ : Fin (n - 1) := ⟨p₁.val, by have := hi.isLt; omega⟩
  let k₂ : Fin (n - 1) := ⟨p₂.val, by have := hi.isLt; omega⟩
  set s₁ : Fin (n - 1) := shiftIdx hi i₁ hi₁_ne
  set s₂ : Fin (n - 1) := shiftIdx hi i₂ hi₂_ne
  have hs₁_hi : Fin.deleteIdx hi s₁ = i₁ :=
    deleteIdx_shiftIdx_of_not_mem_Icc hp.le le_rfl hi₁_not hi₁_ne
  have hs₁_p₁ : Fin.deleteIdx p₁ s₁ = i₁ :=
    deleteIdx_shiftIdx_of_not_mem_Icc le_rfl hp.le hi₁_not hi₁_ne
  have hs₂_hi : Fin.deleteIdx hi s₂ = i₂ :=
    deleteIdx_shiftIdx_of_not_mem_Icc hp.le le_rfl hi₂_not hi₂_ne
  have hs₂_p₁ : Fin.deleteIdx p₁ s₂ = i₂ :=
    deleteIdx_shiftIdx_of_not_mem_Icc le_rfl hp.le hi₂_not hi₂_ne
  have hk₁_k₂ : k₁ ≠ k₂ := fun h ↦ hp₁₂.ne (Fin.ext (Fin.mk.inj h))
  have hk₁_s₁ : k₁ ≠ s₁ :=
    ne_shiftIdx_of_mem_Ico hi₁_not hi₁_ne le_rfl (show p₁.val < hi.val by omega)
  have hk₁_s₂ : k₁ ≠ s₂ :=
    ne_shiftIdx_of_mem_Ico hi₂_not hi₂_ne le_rfl (show p₁.val < hi.val by omega)
  have hk₂_s₁ : k₂ ≠ s₁ :=
    ne_shiftIdx_of_mem_Ico hi₁_not hi₁_ne (show p₁.val ≤ p₂.val by omega) hp₂₃_val
  have hk₂_s₂ : k₂ ≠ s₂ :=
    ne_shiftIdx_of_mem_Ico hi₂_not hi₂_ne (show p₁.val ≤ p₂.val by omega) hp₂₃_val
  have hs₁_s₂ : s₁ ≠ s₂ := fun h ↦ hne12 (hs₁_hi.symm.trans ((congrArg _ h).trans hs₂_hi))
  rw [ePair_def, ePair_def, ePair_def]
  set u := TauCeti.deleteAt x hi
  set u' := TauCeti.deleteAt x' p₁
  set u₁ := TauCeti.deleteAt x' hi
  set u₂ := TauCeti.deleteAt x p₁
  have hx_eq_x'_on_Icc : ∀ c : Fin n, p₁ ≤ c → c ≤ hi → x c = x' c := fun c hc1 hc2 ↦ by
    refine notMem_diffSupp.mp ?_
    rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ hi₁_not ⟨h ▸ hc1, h ▸ hc2⟩, fun h ↦ hi₂_not ⟨h ▸ hc1, h ▸ hc2⟩⟩
  have hk₁_vals : u k₁ = x p₁ ∧ u₁ k₁ = x p₁ ∧ u₂ k₁ = x p₂ ∧ u' k₁ = x p₂ :=
    deleteAt_at_step le_rfl hp₁₂ hp₂₃.le hx_eq_x'_on_Icc hconst₂ rfl
  have hk₂_vals : u k₂ = x p₂ ∧ u₁ k₂ = x p₂ ∧ u₂ k₂ = x hi ∧ u' k₂ = x hi :=
    deleteAt_at_step hp₁₂.le hp₂₃ le_rfl hx_eq_x'_on_Icc hconst₃ rfl
  have hs₁_vals : u s₁ = x i₁ ∧ u₁ s₁ = x' i₁ ∧ u₂ s₁ = x i₁ ∧ u' s₁ = x' i₁ :=
    ⟨by simp [u, TauCeti.deleteAt_apply, hs₁_hi], by simp [u₁, TauCeti.deleteAt_apply, hs₁_hi],
      by simp [u₂, TauCeti.deleteAt_apply, hs₁_p₁], by simp [u', TauCeti.deleteAt_apply, hs₁_p₁]⟩
  have hs₂_vals : u s₂ = x i₂ ∧ u₁ s₂ = x' i₂ ∧ u₂ s₂ = x i₂ ∧ u' s₂ = x' i₂ :=
    ⟨by simp [u, TauCeti.deleteAt_apply, hs₂_hi], by simp [u₁, TauCeti.deleteAt_apply, hs₂_hi],
      by simp [u₂, TauCeti.deleteAt_apply, hs₂_p₁], by simp [u', TauCeti.deleteAt_apply, hs₂_p₁]⟩
  have houtside : ∀ k : Fin (n - 1), k ∉ ({k₁, k₂, s₁, s₂} : Finset (Fin (n - 1))) →
      u k = u₁ k ∧ u₁ k = u₂ k ∧ u₂ k = u' k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; push Not at hk
    by_cases hIco : p₁.val ≤ k.val ∧ k.val < hi.val
    · have hne1 : k.val ≠ p₁.val := fun h ↦ hk.1 (Fin.ext h)
      have hne2 : k.val ≠ p₂.val := fun h ↦ hk.2.1 (Fin.ext h)
      rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · exact deleteAt_inside_step le_rfl hp₂₃.le hx_eq_x'_on_Icc hconst₂
          (show p₁.val < k.val by omega) hlt2
      · exact deleteAt_inside_step hp₁₂.le le_rfl hx_eq_x'_on_Icc hconst₃ hgt2 hIco.2
    · have hd_eq := deleteIdx_eq_outside_Ico hp.le hIco
      have hidx_not : Fin.deleteIdx hi k ∉ diffSupp x x' := by
        rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨fun h ↦ hk.2.2.1 (Fin.deleteIdx_injective hi (h.trans hs₁_hi.symm)),
          fun h ↦ hk.2.2.2 (Fin.deleteIdx_injective hi (h.trans hs₂_hi.symm))⟩
      have hxx' := notMem_diffSupp.mp hidx_not
      simp [u, u₁, u₂, u', TauCeti.deleteAt_apply, hd_eq, hxx']
  have hdiff_uu' : diffSupp u u' = {k₁, k₂, s₁, s₂} := by
    have hi₁_diff : x i₁ ≠ x' i₁ := mem_diffSupp.mp (hS ▸ by simp)
    have hi₂_diff : x i₂ ≠ x' i₂ := mem_diffSupp.mp (hS ▸ by simp)
    ext k
    by_cases hk : k ∈ ({k₁, k₂, s₁, s₂} : Finset (Fin (n - 1)))
    · simp only [hk, iff_true, mem_diffSupp]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · rw [hk₁_vals.1, hk₁_vals.2.2.2]; exact hsep₁
      · rw [hk₂_vals.1, hk₂_vals.2.2.2]; exact hsep₂
      · rw [hs₁_vals.1, hs₁_vals.2.2.2]; exact hi₁_diff
      · rw [hs₂_vals.1, hs₂_vals.2.2.2]; exact hi₂_diff
    · simp only [hk, iff_false, notMem_diffSupp]
      obtain ⟨h1, h2, h3⟩ := houtside k hk
      exact h1.trans (h2.trans h3)
  intro v hv
  have hv_mem := mem_subBallInter.mp hv
  obtain ⟨hv_out, hv_cases⟩ :=
    (mem_subBallInter_two_of_diffSupp_quad hk₁_k₂ hk₁_s₁ hk₁_s₂ hk₂_s₁ hk₂_s₂ hs₁_s₂
      hdiff_uu' v).mp hv
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hv_cases
  have hout₁ : ∀ k ∉ ({k₁, k₂, s₁, s₂} : Finset (Fin (n - 1))), v k = u₁ k :=
    fun k hk ↦ (hv_out k hk).trans (houtside k hk).1
  have hout₂ : ∀ k ∉ ({k₁, k₂, s₁, s₂} : Finset (Fin (n - 1))), v k = u₂ k :=
    fun k hk ↦ (hout₁ k hk).trans (houtside k hk).2.1
  have eu₁_k₁ : u k₁ = u₁ k₁ := hk₁_vals.1.trans hk₁_vals.2.1.symm
  have eu₁_k₂ : u k₂ = u₁ k₂ := hk₂_vals.1.trans hk₂_vals.2.1.symm
  have eu₁_s₁ : u' s₁ = u₁ s₁ := hs₁_vals.2.2.2.trans hs₁_vals.2.1.symm
  have eu₁_s₂ : u' s₂ = u₁ s₂ := hs₂_vals.2.2.2.trans hs₂_vals.2.1.symm
  have eu₂_k₁ : u' k₁ = u₂ k₁ := hk₁_vals.2.2.2.trans hk₁_vals.2.2.1.symm
  have eu₂_k₂ : u' k₂ = u₂ k₂ := hk₂_vals.2.2.2.trans hk₂_vals.2.2.1.symm
  have eu₂_s₁ : u s₁ = u₂ s₁ := hs₁_vals.1.trans hs₁_vals.2.2.1.symm
  have eu₂_s₂ : u s₂ = u₂ s₂ := hs₂_vals.1.trans hs₂_vals.2.2.1.symm
  rw [Finset.mem_union, mem_subBallInter, mem_subBallInter]
  rcases hv_cases with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨hv_mem.1, hammingDist_le_two_quad hout₁ k₁ k₁
      (Or.inl rfl) (Or.inr (Or.inr (h2.trans eu₁_k₂)))
      (Or.inr (Or.inr (h3.trans eu₁_s₁))) (Or.inr (Or.inr (h4.trans eu₁_s₂)))⟩
  · exact Or.inl ⟨hv_mem.1, hammingDist_le_two_quad hout₁ k₂ s₁
      (Or.inr (Or.inr (h1.trans eu₁_k₁))) (Or.inl rfl)
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (h4.trans eu₁_s₂)))⟩
  · exact Or.inl ⟨hv_mem.1, hammingDist_le_two_quad hout₁ k₂ s₂
      (Or.inr (Or.inr (h1.trans eu₁_k₁))) (Or.inl rfl)
      (Or.inr (Or.inr (h3.trans eu₁_s₁))) (Or.inr (Or.inl rfl))⟩
  · exact Or.inl ⟨hv_mem.1, hammingDist_le_two_quad hout₁ k₁ s₁
      (Or.inl rfl) (Or.inr (Or.inr (h2.trans eu₁_k₂)))
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (h4.trans eu₁_s₂)))⟩
  · exact Or.inl ⟨hv_mem.1, hammingDist_le_two_quad hout₁ k₁ s₂
      (Or.inl rfl) (Or.inr (Or.inr (h2.trans eu₁_k₂)))
      (Or.inr (Or.inr (h3.trans eu₁_s₁))) (Or.inr (Or.inl rfl))⟩
  · exact Or.inr ⟨hammingDist_le_two_quad hout₂ k₁ k₁
      (Or.inl rfl) (Or.inr (Or.inr (h2.trans eu₂_k₂)))
      (Or.inr (Or.inr (h3.trans eu₂_s₁))) (Or.inr (Or.inr (h4.trans eu₂_s₂))), hv_mem.2⟩

private lemma run_step_const_and_sep {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {r : Fin m} (hr : 1 ≤ r.val) :
    j ⟨r.val - 1, by omega⟩ < j r ∧
      (∀ c : Fin n, j ⟨r.val - 1, by omega⟩ < c → c ≤ j r → x c = x (j r)) ∧
      x (j ⟨r.val - 1, by omega⟩) ≠ x (j r) := by
  obtain ⟨hmono, _, hconst, hsep⟩ := isRunEndpoints_def x j ▸ hj
  have hlt : j ⟨r.val - 1, by omega⟩ < j r := hmono (Fin.mk_lt_mk.mpr (by omega))
  have hc_fn : ∀ c : Fin n, j ⟨r.val - 1, by omega⟩ < c → c ≤ j r → x c = x (j r) :=
    fun c hc1 hc2 ↦ hconst r c (j r) (fun _ ↦ hc1) hc2 (fun _ ↦ hlt) le_rfl
  have hlt_val : (j ⟨r.val - 1, by omega⟩).val < (j r).val := hlt
  have h1 : (j ⟨r.val - 1, by omega⟩).val + 1 < n := by have := (j r).isLt; omega
  have hnext_eq : x ⟨(j ⟨r.val - 1, by omega⟩).val + 1, h1⟩ = x (j r) :=
    hc_fn _ (Fin.lt_def.mpr (Nat.lt_succ_self _))
      (Fin.le_iff_val_le_val.mpr (show (j ⟨r.val - 1, by omega⟩).val + 1 ≤ (j r).val by omega))
  exact ⟨hlt, hc_fn, fun heq ↦ hsep ⟨r.val - 1, by omega⟩ h1 (heq.trans hnext_eq.symm)⟩

/-- When $\mathrm{supp}(\bm x - \bm x') = \{i_1, i_2\}$ with $i_1 < i_2$ is disjoint from
$[j_{\ell-2} + 1, j_\ell]$, we have
$E^{j_\ell}_{j_{\ell-1}} \subseteq E^{j_\ell}_{j_\ell} \cup E^{j_{\ell-1}}_{j_{\ell-1}}$. -/
theorem lem_d2_smpl_one_prev {n q m : ℕ} {x x' : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {i₁ i₂ : Fin n} (hi₁₂ : i₁ < i₂)
    (hS : diffSupp x x' = {i₁, i₂}) {ℓ : Fin m} (hℓ : 1 ≤ ℓ.val)
    (hdisj : ∀ p ∈ ({i₁, i₂} : Finset (Fin n)),
      ¬ ((if h : 1 < ℓ.val then (j ⟨ℓ.val - 2, by omega⟩).val + 1 else 0) ≤ p.val ∧
        p.val ≤ (j ℓ).val)) :
    ePair x x' (j ℓ) (j ⟨ℓ.val - 1, by omega⟩) ⊆
      ePair x x' (j ℓ) (j ℓ) ∪
        ePair x x' (j ⟨ℓ.val - 1, by omega⟩) (j ⟨ℓ.val - 1, by omega⟩) := by
  obtain ⟨hlt, hconst, hsep⟩ := run_step_const_and_sep hj hℓ
  have hlo_le : (if h : 1 < ℓ.val then (j ⟨ℓ.val - 2, by omega⟩).val + 1 else 0) ≤
      (j ⟨ℓ.val - 1, by omega⟩).val := by
    split_ifs with h
    · have hlt2 : (j ⟨ℓ.val - 2, by omega⟩).val < (j ⟨ℓ.val - 1, by omega⟩).val :=
        (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (by omega))
      omega
    · exact Nat.zero_le _
  exact ePair_subset_union_of_two_adj hi₁₂.ne hS hlt
    (fun t ht ⟨h1, h2⟩ ↦ hdisj t ht ⟨le_trans hlo_le h1, h2⟩) hconst hsep

/-- When $\mathrm{supp}(\bm x - \bm x') = \{i_1, i_2\}$ with $i_1 < i_2$ is disjoint from
$[j_{\ell-3} + 1, j_\ell]$, we have
$E^{j_\ell}_{j_{\ell-2}} \subseteq E^{j_\ell}_{j_\ell} \cup E^{j_{\ell-2}}_{j_{\ell-2}}$. -/
theorem lem_d2_smpl_one_prev_two {n q m : ℕ} {x x' : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {i₁ i₂ : Fin n} (hi₁₂ : i₁ < i₂)
    (hS : diffSupp x x' = {i₁, i₂}) {ℓ : Fin m} (hℓ : 2 ≤ ℓ.val)
    (hdisj : ∀ p ∈ ({i₁, i₂} : Finset (Fin n)),
      ¬ ((if h : 2 < ℓ.val then (j ⟨ℓ.val - 3, by omega⟩).val + 1 else 0) ≤ p.val ∧
        p.val ≤ (j ℓ).val)) :
    ePair x x' (j ℓ) (j ⟨ℓ.val - 2, by omega⟩) ⊆
      ePair x x' (j ℓ) (j ℓ) ∪
        ePair x x' (j ⟨ℓ.val - 2, by omega⟩) (j ⟨ℓ.val - 2, by omega⟩) := by
  obtain ⟨hlt₁, hconst₂, hsep₁⟩ :=
    run_step_const_and_sep hj (r := ⟨ℓ.val - 1, by omega⟩) (by change 1 ≤ ℓ.val - 1; omega)
  obtain ⟨hlt₂, hconst₃, hsep₂⟩ := run_step_const_and_sep hj (r := ℓ) (by omega)
  have hidx_eq : (⟨(⟨ℓ.val - 1, by omega⟩ : Fin m).val - 1, by omega⟩ : Fin m) =
      ⟨ℓ.val - 2, by omega⟩ := Fin.ext (show ℓ.val - 1 - 1 = ℓ.val - 2 by omega)
  rw [hidx_eq] at hlt₁ hconst₂ hsep₁
  have hlo_le : (if h : 2 < ℓ.val then (j ⟨ℓ.val - 3, by omega⟩).val + 1 else 0) ≤
      (j ⟨ℓ.val - 2, by omega⟩).val := by
    split_ifs with h
    · have hlt3 : (j ⟨ℓ.val - 3, by omega⟩).val < (j ⟨ℓ.val - 2, by omega⟩).val :=
        (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (by omega))
      omega
    · exact Nat.zero_le _
  exact ePair_subset_union_of_three_adj hi₁₂.ne hS hlt₁ hlt₂
    (fun t ht ⟨h1, h2⟩ ↦ hdisj t ht ⟨le_trans hlo_le h1, h2⟩) hconst₂ hconst₃ hsep₁ hsep₂

/-- When $\mathrm{supp}(\bm x - \bm x') = \{i_1, i_2\}$ with $i_1 < i_2$ is disjoint from
$[j_{\ell-1} + 1, j_{\ell+1}]$, we have
$E^{j_\ell}_{j_{\ell+1}} \subseteq E^{j_\ell}_{j_\ell} \cup E^{j_{\ell+1}}_{j_{\ell+1}}$. -/
theorem lem_d2_smpl_two_next {n q m : ℕ} {x x' : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {i₁ i₂ : Fin n} (hi₁₂ : i₁ < i₂)
    (hS : diffSupp x x' = {i₁, i₂}) {ℓ : Fin m} (hℓ : ℓ.val + 1 < m)
    (hdisj : ∀ p ∈ ({i₁, i₂} : Finset (Fin n)),
      ¬ ((if h : 0 < ℓ.val then (j ⟨ℓ.val - 1, by omega⟩).val + 1 else 0) ≤ p.val ∧
        p.val ≤ (j ⟨ℓ.val + 1, hℓ⟩).val)) :
    ePair x x' (j ℓ) (j ⟨ℓ.val + 1, hℓ⟩) ⊆
      ePair x x' (j ℓ) (j ℓ) ∪ ePair x x' (j ⟨ℓ.val + 1, hℓ⟩) (j ⟨ℓ.val + 1, hℓ⟩) := by
  let ℓ₁ : Fin m := ⟨ℓ.val + 1, hℓ⟩
  obtain ⟨hlt, hconst, hsep⟩ :=
    run_step_const_and_sep hj (r := ℓ₁) (by change 1 ≤ ℓ.val + 1; omega)
  have hidx_eq : (⟨ℓ₁.val - 1, by omega⟩ : Fin m) = ℓ := Fin.ext (Nat.add_sub_cancel ℓ.val 1)
  rw [hidx_eq] at hlt hconst hsep
  have hlo_le : (if h : 0 < ℓ.val then (j ⟨ℓ.val - 1, by omega⟩).val + 1 else 0) ≤ (j ℓ).val := by
    split_ifs with h
    · have hlt0 : (j ⟨ℓ.val - 1, by omega⟩).val < (j ℓ).val :=
        (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (by omega))
      omega
    · exact Nat.zero_le _
  have hdisj' : ∀ t ∈ ({i₁, i₂} : Finset (Fin n)), ¬ (j ℓ ≤ t ∧ t ≤ j ℓ₁) :=
    fun t ht ⟨h1, h2⟩ ↦ hdisj t ht ⟨le_trans hlo_le h1, h2⟩
  have hxx' : ∀ c : Fin n, j ℓ ≤ c → c ≤ j ℓ₁ → x' c = x c := fun c hc1 hc2 ↦ by
    refine (notMem_diffSupp.mp ?_).symm
    rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ hdisj' i₁ (by simp) ⟨h ▸ hc1, h ▸ hc2⟩,
      fun h ↦ hdisj' i₂ (by simp) ⟨h ▸ hc1, h ▸ hc2⟩⟩
  have hsub := ePair_subset_union_of_two_adj hi₁₂.ne (diffSupp_comm x' x ▸ hS) hlt hdisj'
    (fun c hc1 hc2 ↦
      (hxx' c hc1.le hc2).trans ((hconst c hc1 hc2).trans (hxx' _ hlt.le le_rfl).symm))
    (fun heq ↦ hsep ((hxx' _ le_rfl hlt.le).symm.trans (heq.trans (hxx' _ hlt.le le_rfl))))
  rw [ePair_comm, ePair_comm x (x' := x') (j ℓ), ePair_comm x (x' := x') (j ℓ₁),
    Finset.union_comm]
  exact hsub

/-- When $\mathrm{supp}(\bm x - \bm x') = \{i_1, i_2\}$ with $i_1 < i_2$ is disjoint from
$[j_{\ell-1} + 1, j_{\ell+2}]$, we have
$E^{j_\ell}_{j_{\ell+2}} \subseteq E^{j_\ell}_{j_\ell} \cup E^{j_{\ell+2}}_{j_{\ell+2}}$. -/
theorem lem_d2_smpl_two_next_two {n q m : ℕ} {x x' : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {i₁ i₂ : Fin n} (hi₁₂ : i₁ < i₂)
    (hS : diffSupp x x' = {i₁, i₂}) {ℓ : Fin m} (hℓ : ℓ.val + 2 < m)
    (hdisj : ∀ p ∈ ({i₁, i₂} : Finset (Fin n)),
      ¬ ((if h : 0 < ℓ.val then (j ⟨ℓ.val - 1, by omega⟩).val + 1 else 0) ≤ p.val ∧
        p.val ≤ (j ⟨ℓ.val + 2, hℓ⟩).val)) :
    ePair x x' (j ℓ) (j ⟨ℓ.val + 2, hℓ⟩) ⊆
      ePair x x' (j ℓ) (j ℓ) ∪ ePair x x' (j ⟨ℓ.val + 2, hℓ⟩) (j ⟨ℓ.val + 2, hℓ⟩) := by
  let ℓ₁ : Fin m := ⟨ℓ.val + 1, by omega⟩
  let ℓ₂ : Fin m := ⟨ℓ.val + 2, hℓ⟩
  obtain ⟨hlt₁, hconst₂, hsep₁⟩ :=
    run_step_const_and_sep hj (r := ℓ₁) (by change 1 ≤ ℓ.val + 1; omega)
  obtain ⟨hlt₂, hconst₃, hsep₂⟩ :=
    run_step_const_and_sep hj (r := ℓ₂) (by change 1 ≤ ℓ.val + 2; omega)
  have hidx₁ : (⟨ℓ₁.val - 1, by omega⟩ : Fin m) = ℓ := Fin.ext (Nat.add_sub_cancel ℓ.val 1)
  have hidx₂ : (⟨ℓ₂.val - 1, by omega⟩ : Fin m) = ℓ₁ :=
    Fin.ext (show ℓ.val + 2 - 1 = ℓ.val + 1 by omega)
  rw [hidx₁] at hlt₁ hconst₂ hsep₁
  rw [hidx₂] at hlt₂ hconst₃ hsep₂
  have hlo_le : (if h : 0 < ℓ.val then (j ⟨ℓ.val - 1, by omega⟩).val + 1 else 0) ≤ (j ℓ).val := by
    split_ifs with h
    · have hlt0 : (j ⟨ℓ.val - 1, by omega⟩).val < (j ℓ).val :=
        (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (by omega))
      omega
    · exact Nat.zero_le _
  have hdisj' : ∀ t ∈ ({i₁, i₂} : Finset (Fin n)), ¬ (j ℓ ≤ t ∧ t ≤ j ℓ₂) :=
    fun t ht ⟨h1, h2⟩ ↦ hdisj t ht ⟨le_trans hlo_le h1, h2⟩
  have hlt : j ℓ < j ℓ₂ := lt_trans hlt₁ hlt₂
  have hxx' : ∀ c : Fin n, j ℓ ≤ c → c ≤ j ℓ₂ → x' c = x c := fun c hc1 hc2 ↦ by
    refine (notMem_diffSupp.mp ?_).symm
    rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ hdisj' i₁ (by simp) ⟨h ▸ hc1, h ▸ hc2⟩,
      fun h ↦ hdisj' i₂ (by simp) ⟨h ▸ hc1, h ▸ hc2⟩⟩
  have hsub := ePair_subset_union_of_three_adj hi₁₂.ne (diffSupp_comm x' x ▸ hS) hlt₁ hlt₂ hdisj'
    (fun c hc1 hc2 ↦ (hxx' c hc1.le (le_trans hc2 hlt₂.le)).trans
      ((hconst₂ c hc1 hc2).trans (hxx' _ hlt₁.le hlt₂.le).symm))
    (fun c hc1 hc2 ↦ (hxx' c (le_trans hlt₁.le hc1.le) hc2).trans
      ((hconst₃ c hc1 hc2).trans (hxx' _ hlt.le le_rfl).symm))
    (fun heq ↦ hsep₁ ((hxx' _ le_rfl hlt.le).symm.trans (heq.trans (hxx' _ hlt₁.le hlt₂.le))))
    (fun heq ↦ hsep₂ ((hxx' _ hlt₁.le hlt₂.le).symm.trans (heq.trans (hxx' _ hlt.le le_rfl))))
  rw [ePair_comm, ePair_comm x (x' := x') (j ℓ), ePair_comm x (x' := x') (j ℓ₂),
    Finset.union_comm]
  exact hsub

private lemma deleteAt_eq_runEnd_of_disjoint {n q m : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} (hj : IsRunEndpoints x j) {r : Fin m} {p : Fin n}
    (hp_lo : ∀ hr : 0 < r.val, j ⟨r.val - 1, by omega⟩ < p) (hp_hi : p ≤ j r)
    (hdisj_run : ∀ c : Fin n, p ≤ c → c ≤ j r → c ∉ diffSupp x x') :
    TauCeti.deleteAt x p = TauCeti.deleteAt x (j r) ∧
      TauCeti.deleteAt x' p = TauCeti.deleteAt x' (j r) := by
  have hconst_x : ∀ c : Fin n, p ≤ c → c ≤ j r → x c = x p := fun c hc1 hc2 ↦
    (isRunEndpoints_def x j ▸ hj).2.2.1 r c p
      (fun hr ↦ lt_of_lt_of_le (hp_lo hr) hc1) hc2 hp_lo hp_hi
  refine ⟨deleteAt_eq_of_const_on_Icc hp_hi hconst_x,
    deleteAt_eq_of_const_on_Icc hp_hi fun c hc1 hc2 ↦ ?_⟩
  exact (notMem_diffSupp.mp (hdisj_run c hc1 hc2)).symm.trans
    ((hconst_x c hc1 hc2).trans (notMem_diffSupp.mp (hdisj_run p le_rfl hp_hi)))

/-- When $\mathrm{supp}(\bm x - \bm x') = \{i_1, i_2\}$ with $i_1 < i_2$ is disjoint from
$[j_{\ell-2} + 1, j_\ell]$, for any $p$ in the $\ell$-th run and $p'$ in the $(\ell - 1)$-th run
of $\bm x$, $E^p_{p'} = E^{j_\ell}_{j_{\ell-1}} \subseteq E^p_p \cup E^{p'}_{p'}$. -/
theorem rem_d2_smpl_one_prev {n q m : ℕ} {x x' : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {i₁ i₂ : Fin n} (hi₁₂ : i₁ < i₂)
    (hS : diffSupp x x' = {i₁, i₂}) {ℓ : Fin m} (hℓ : 1 ≤ ℓ.val)
    (hdisj : ∀ t ∈ ({i₁, i₂} : Finset (Fin n)),
      ¬ ((if h : 1 < ℓ.val then (j ⟨ℓ.val - 2, by omega⟩).val + 1 else 0) ≤ t.val ∧
        t.val ≤ (j ℓ).val))
    {p p' : Fin n} (hp_lo : j ⟨ℓ.val - 1, by omega⟩ < p) (hp_hi : p ≤ j ℓ)
    (hp'_lo : ∀ h : 1 < ℓ.val, j ⟨ℓ.val - 2, by omega⟩ < p')
    (hp'_hi : p' ≤ j ⟨ℓ.val - 1, by omega⟩) :
    ePair x x' p p' = ePair x x' (j ℓ) (j ⟨ℓ.val - 1, by omega⟩) ∧
      ePair x x' p p = ePair x x' (j ℓ) (j ℓ) ∧
      ePair x x' p' p' = ePair x x' (j ⟨ℓ.val - 1, by omega⟩) (j ⟨ℓ.val - 1, by omega⟩) ∧
      ePair x x' p p' ⊆ ePair x x' p p ∪ ePair x x' p' p' := by
  let ℓ₁ : Fin m := ⟨ℓ.val - 1, by omega⟩
  have hp_ge_lo : (if h : 1 < ℓ.val then (j ⟨ℓ.val - 2, by omega⟩).val + 1 else 0) ≤ p.val := by
    split_ifs with h
    · have hlt2 : (j ⟨ℓ.val - 2, by omega⟩).val < (j ℓ₁).val :=
        (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (by omega))
      have : (j ℓ₁).val < p.val := hp_lo; omega
    · exact Nat.zero_le _
  have hp'_ge_lo : (if h : 1 < ℓ.val then (j ⟨ℓ.val - 2, by omega⟩).val + 1 else 0) ≤ p'.val := by
    split_ifs with h
    · have : (j ⟨ℓ.val - 2, by omega⟩).val < p'.val := hp'_lo h; omega
    · exact Nat.zero_le _
  have hℓ₁_lt : (j ℓ₁).val < (j ℓ).val :=
    (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨hxp, hx'p⟩ := deleteAt_eq_runEnd_of_disjoint hj (fun _ ↦ hp_lo) hp_hi fun c hc1 hc2 hc ↦
    hdisj c (hS ▸ hc) ⟨le_trans hp_ge_lo hc1, hc2⟩
  obtain ⟨hxp', hx'p'⟩ := deleteAt_eq_runEnd_of_disjoint hj (r := ℓ₁)
    (fun hr ↦ by
      have h1 : 1 < ℓ.val := by change 0 < ℓ.val - 1 at hr; omega
      have hidx : (⟨ℓ₁.val - 1, by omega⟩ : Fin m) = ⟨ℓ.val - 2, by omega⟩ :=
        Fin.ext (show ℓ.val - 1 - 1 = ℓ.val - 2 by omega)
      rw [hidx]; exact hp'_lo h1)
    hp'_hi fun c hc1 hc2 hc ↦
      hdisj c (hS ▸ hc) ⟨le_trans hp'_ge_lo hc1, le_trans hc2 (le_of_lt hℓ₁_lt)⟩
  have heq₁ : ePair x x' p p' = ePair x x' (j ℓ) (j ℓ₁) := by
    rw [ePair_def, ePair_def, hxp, hx'p']
  have heq₂ : ePair x x' p p = ePair x x' (j ℓ) (j ℓ) := by
    rw [ePair_def, ePair_def, hxp, hx'p]
  have heq₃ : ePair x x' p' p' = ePair x x' (j ℓ₁) (j ℓ₁) := by
    rw [ePair_def, ePair_def, hxp', hx'p']
  exact ⟨heq₁, heq₂, heq₃, heq₁ ▸ heq₂ ▸ heq₃ ▸ lem_d2_smpl_one_prev hj hi₁₂ hS hℓ hdisj⟩

/-- When $\mathrm{supp}(\bm x - \bm x') = \{i_1, i_2\}$ with $i_1 < i_2$ is disjoint from
$[j_{\ell-3} + 1, j_\ell]$, for any $p$ in the $\ell$-th run and $p'$ in the $(\ell - 2)$-th run
of $\bm x$, $E^p_{p'} = E^{j_\ell}_{j_{\ell-2}} \subseteq E^p_p \cup E^{p'}_{p'}$. -/
theorem rem_d2_smpl_one_prev_two {n q m : ℕ} {x x' : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {i₁ i₂ : Fin n} (hi₁₂ : i₁ < i₂)
    (hS : diffSupp x x' = {i₁, i₂}) {ℓ : Fin m} (hℓ : 2 ≤ ℓ.val)
    (hdisj : ∀ t ∈ ({i₁, i₂} : Finset (Fin n)),
      ¬ ((if h : 2 < ℓ.val then (j ⟨ℓ.val - 3, by omega⟩).val + 1 else 0) ≤ t.val ∧
        t.val ≤ (j ℓ).val))
    {p p' : Fin n} (hp_lo : j ⟨ℓ.val - 1, by omega⟩ < p) (hp_hi : p ≤ j ℓ)
    (hp'_lo : ∀ h : 2 < ℓ.val, j ⟨ℓ.val - 3, by omega⟩ < p')
    (hp'_hi : p' ≤ j ⟨ℓ.val - 2, by omega⟩) :
    ePair x x' p p' = ePair x x' (j ℓ) (j ⟨ℓ.val - 2, by omega⟩) ∧
      ePair x x' p p = ePair x x' (j ℓ) (j ℓ) ∧
      ePair x x' p' p' = ePair x x' (j ⟨ℓ.val - 2, by omega⟩) (j ⟨ℓ.val - 2, by omega⟩) ∧
      ePair x x' p p' ⊆ ePair x x' p p ∪ ePair x x' p' p' := by
  let ℓ₂ : Fin m := ⟨ℓ.val - 2, by omega⟩
  have hp_ge_lo : (if h : 2 < ℓ.val then (j ⟨ℓ.val - 3, by omega⟩).val + 1 else 0) ≤ p.val := by
    split_ifs with h
    · have hlt3 : (j ⟨ℓ.val - 3, by omega⟩).val < (j ⟨ℓ.val - 1, by omega⟩).val :=
        (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (by omega))
      have : (j ⟨ℓ.val - 1, by omega⟩).val < p.val := hp_lo; omega
    · exact Nat.zero_le _
  have hp'_ge_lo : (if h : 2 < ℓ.val then (j ⟨ℓ.val - 3, by omega⟩).val + 1 else 0) ≤ p'.val := by
    split_ifs with h
    · have : (j ⟨ℓ.val - 3, by omega⟩).val < p'.val := hp'_lo h; omega
    · exact Nat.zero_le _
  have hℓ₂_lt : (j ℓ₂).val < (j ℓ).val :=
    (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨hxp, hx'p⟩ := deleteAt_eq_runEnd_of_disjoint hj (fun _ ↦ hp_lo) hp_hi fun c hc1 hc2 hc ↦
    hdisj c (hS ▸ hc) ⟨le_trans hp_ge_lo hc1, hc2⟩
  obtain ⟨hxp', hx'p'⟩ := deleteAt_eq_runEnd_of_disjoint hj (r := ℓ₂)
    (fun hr ↦ by
      have h1 : 2 < ℓ.val := by change 0 < ℓ.val - 2 at hr; omega
      have hidx : (⟨ℓ₂.val - 1, by omega⟩ : Fin m) = ⟨ℓ.val - 3, by omega⟩ :=
        Fin.ext (show ℓ.val - 2 - 1 = ℓ.val - 3 by omega)
      rw [hidx]; exact hp'_lo h1)
    hp'_hi fun c hc1 hc2 hc ↦
      hdisj c (hS ▸ hc) ⟨le_trans hp'_ge_lo hc1, le_trans hc2 (le_of_lt hℓ₂_lt)⟩
  have heq₁ : ePair x x' p p' = ePair x x' (j ℓ) (j ℓ₂) := by
    rw [ePair_def, ePair_def, hxp, hx'p']
  have heq₂ : ePair x x' p p = ePair x x' (j ℓ) (j ℓ) := by
    rw [ePair_def, ePair_def, hxp, hx'p]
  have heq₃ : ePair x x' p' p' = ePair x x' (j ℓ₂) (j ℓ₂) := by
    rw [ePair_def, ePair_def, hxp', hx'p']
  exact ⟨heq₁, heq₂, heq₃, heq₁ ▸ heq₂ ▸ heq₃ ▸ lem_d2_smpl_one_prev_two hj hi₁₂ hS hℓ hdisj⟩

/-- When $\mathrm{supp}(\bm x - \bm x') = \{i_1, i_2\}$ with $i_1 < i_2$ is disjoint from
$[j_{\ell-1} + 1, j_{\ell+1}]$, for any $p$ in the $\ell$-th run and $p'$ in the $(\ell + 1)$-th
run of $\bm x$, $E^p_{p'} = E^{j_\ell}_{j_{\ell+1}} \subseteq E^p_p \cup E^{p'}_{p'}$. -/
theorem rem_d2_smpl_two_next {n q m : ℕ} {x x' : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {i₁ i₂ : Fin n} (hi₁₂ : i₁ < i₂)
    (hS : diffSupp x x' = {i₁, i₂}) {ℓ : Fin m} (hℓ : ℓ.val + 1 < m)
    (hdisj : ∀ t ∈ ({i₁, i₂} : Finset (Fin n)),
      ¬ ((if h : 0 < ℓ.val then (j ⟨ℓ.val - 1, by omega⟩).val + 1 else 0) ≤ t.val ∧
        t.val ≤ (j ⟨ℓ.val + 1, hℓ⟩).val))
    {p p' : Fin n} (hp_lo : ∀ h : 0 < ℓ.val, j ⟨ℓ.val - 1, by omega⟩ < p) (hp_hi : p ≤ j ℓ)
    (hp'_lo : j ℓ < p') (hp'_hi : p' ≤ j ⟨ℓ.val + 1, hℓ⟩) :
    ePair x x' p p' = ePair x x' (j ℓ) (j ⟨ℓ.val + 1, hℓ⟩) ∧
      ePair x x' p p = ePair x x' (j ℓ) (j ℓ) ∧
      ePair x x' p' p' = ePair x x' (j ⟨ℓ.val + 1, hℓ⟩) (j ⟨ℓ.val + 1, hℓ⟩) ∧
      ePair x x' p p' ⊆ ePair x x' p p ∪ ePair x x' p' p' := by
  let ℓ₁ : Fin m := ⟨ℓ.val + 1, hℓ⟩
  have hp_ge_lo : (if h : 0 < ℓ.val then (j ⟨ℓ.val - 1, by omega⟩).val + 1 else 0) ≤ p.val := by
    split_ifs with h
    · have : (j ⟨ℓ.val - 1, by omega⟩).val < p.val := hp_lo h; omega
    · exact Nat.zero_le _
  have hℓ_lt : (j ℓ).val < (j ℓ₁).val :=
    (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self ℓ.val))
  have hp'_ge_lo : (if h : 0 < ℓ.val then (j ⟨ℓ.val - 1, by omega⟩).val + 1 else 0) ≤ p'.val := by
    have : p.val ≤ (j ℓ).val := hp_hi; have : (j ℓ).val < p'.val := hp'_lo; omega
  obtain ⟨hxp, hx'p⟩ := deleteAt_eq_runEnd_of_disjoint hj hp_lo hp_hi fun c hc1 hc2 hc ↦
    hdisj c (hS ▸ hc) ⟨le_trans hp_ge_lo hc1, le_trans hc2 (le_of_lt hℓ_lt)⟩
  obtain ⟨hxp', hx'p'⟩ := deleteAt_eq_runEnd_of_disjoint hj (r := ℓ₁)
    (fun _ ↦ by
      have hidx : (⟨ℓ₁.val - 1, by omega⟩ : Fin m) = ℓ := Fin.ext (Nat.add_sub_cancel ℓ.val 1)
      rw [hidx]; exact hp'_lo)
    hp'_hi fun c hc1 hc2 hc ↦ hdisj c (hS ▸ hc) ⟨le_trans hp'_ge_lo hc1, hc2⟩
  have heq₁ : ePair x x' p p' = ePair x x' (j ℓ) (j ℓ₁) := by
    rw [ePair_def, ePair_def, hxp, hx'p']
  have heq₂ : ePair x x' p p = ePair x x' (j ℓ) (j ℓ) := by
    rw [ePair_def, ePair_def, hxp, hx'p]
  have heq₃ : ePair x x' p' p' = ePair x x' (j ℓ₁) (j ℓ₁) := by
    rw [ePair_def, ePair_def, hxp', hx'p']
  exact ⟨heq₁, heq₂, heq₃, heq₁ ▸ heq₂ ▸ heq₃ ▸ lem_d2_smpl_two_next hj hi₁₂ hS hℓ hdisj⟩

/-- When $\mathrm{supp}(\bm x - \bm x') = \{i_1, i_2\}$ with $i_1 < i_2$ is disjoint from
$[j_{\ell-1} + 1, j_{\ell+2}]$, for any $p$ in the $\ell$-th run and $p'$ in the $(\ell + 2)$-th
run of $\bm x$, $E^p_{p'} = E^{j_\ell}_{j_{\ell+2}} \subseteq E^p_p \cup E^{p'}_{p'}$. -/
theorem rem_d2_smpl_two_next_two {n q m : ℕ} {x x' : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {i₁ i₂ : Fin n} (hi₁₂ : i₁ < i₂)
    (hS : diffSupp x x' = {i₁, i₂}) {ℓ : Fin m} (hℓ : ℓ.val + 2 < m)
    (hdisj : ∀ t ∈ ({i₁, i₂} : Finset (Fin n)),
      ¬ ((if h : 0 < ℓ.val then (j ⟨ℓ.val - 1, by omega⟩).val + 1 else 0) ≤ t.val ∧
        t.val ≤ (j ⟨ℓ.val + 2, hℓ⟩).val))
    {p p' : Fin n} (hp_lo : ∀ h : 0 < ℓ.val, j ⟨ℓ.val - 1, by omega⟩ < p) (hp_hi : p ≤ j ℓ)
    (hp'_lo : j ⟨ℓ.val + 1, by omega⟩ < p') (hp'_hi : p' ≤ j ⟨ℓ.val + 2, hℓ⟩) :
    ePair x x' p p' = ePair x x' (j ℓ) (j ⟨ℓ.val + 2, hℓ⟩) ∧
      ePair x x' p p = ePair x x' (j ℓ) (j ℓ) ∧
      ePair x x' p' p' = ePair x x' (j ⟨ℓ.val + 2, hℓ⟩) (j ⟨ℓ.val + 2, hℓ⟩) ∧
      ePair x x' p p' ⊆ ePair x x' p p ∪ ePair x x' p' p' := by
  let ℓ₂ : Fin m := ⟨ℓ.val + 2, hℓ⟩
  have hp_ge_lo : (if h : 0 < ℓ.val then (j ⟨ℓ.val - 1, by omega⟩).val + 1 else 0) ≤ p.val := by
    split_ifs with h
    · have : (j ⟨ℓ.val - 1, by omega⟩).val < p.val := hp_lo h; omega
    · exact Nat.zero_le _
  have hℓ_lt₁ : (j ℓ).val < (j ⟨ℓ.val + 1, by omega⟩).val :=
    (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self ℓ.val))
  have hℓ_lt₂ : (j ℓ).val < (j ℓ₂).val :=
    (isRunEndpoints_def x j ▸ hj).1 (Fin.mk_lt_mk.mpr (by omega))
  have hp'_ge_lo : (if h : 0 < ℓ.val then (j ⟨ℓ.val - 1, by omega⟩).val + 1 else 0) ≤ p'.val := by
    have : p.val ≤ (j ℓ).val := hp_hi
    have : (j ⟨ℓ.val + 1, by omega⟩).val < p'.val := hp'_lo
    omega
  obtain ⟨hxp, hx'p⟩ := deleteAt_eq_runEnd_of_disjoint hj hp_lo hp_hi fun c hc1 hc2 hc ↦
    hdisj c (hS ▸ hc) ⟨le_trans hp_ge_lo hc1, le_trans hc2 (le_of_lt hℓ_lt₂)⟩
  obtain ⟨hxp', hx'p'⟩ := deleteAt_eq_runEnd_of_disjoint hj (r := ℓ₂)
    (fun _ ↦ by
      have hidx : (⟨ℓ₂.val - 1, by omega⟩ : Fin m) = ⟨ℓ.val + 1, by omega⟩ :=
        Fin.ext (show ℓ.val + 2 - 1 = ℓ.val + 1 by omega)
      rw [hidx]; exact hp'_lo)
    hp'_hi fun c hc1 hc2 hc ↦ hdisj c (hS ▸ hc) ⟨le_trans hp'_ge_lo hc1, hc2⟩
  have heq₁ : ePair x x' p p' = ePair x x' (j ℓ) (j ℓ₂) := by
    rw [ePair_def, ePair_def, hxp, hx'p']
  have heq₂ : ePair x x' p p = ePair x x' (j ℓ) (j ℓ) := by
    rw [ePair_def, ePair_def, hxp, hx'p]
  have heq₃ : ePair x x' p' p' = ePair x x' (j ℓ₂) (j ℓ₂) := by
    rw [ePair_def, ePair_def, hxp', hx'p']
  exact ⟨heq₁, heq₂, heq₃, heq₁ ▸ heq₂ ▸ heq₃ ▸ lem_d2_smpl_two_next_two hj hi₁₂ hS hℓ hdisj⟩

end Papers.arxiv_2601_07547
