module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Siejwa, "Closure operators on
   semilattice-ordered semigroups and spectrality of induced operations", arXiv:2607.25674 (v2),
   https://arxiv.org/abs/2607.25674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_25674.Applications

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Separation of Separate Spectrality from Joint Spectrality

This module completes Section 6, Example 6.3
(`\label{separate_spectrality_does_not_imply_joint}`, `main.tex:747-767`) of Damian Siejwa,
*Closure operators on semilattice-ordered semigroups and spectrality of induced operations*
(`arXiv:2607.25674v2`):

1. Finite generating sets `genSetMz z y` of cardinality at most `2` for the upsets
   `M_z(y) = {x ∈ E | z ≤ μ(x, y)}` (`card_genSetMz_le_two`, `le_muE_iff_exists_genSetMz`,
   `mem_inducedOp_principalDj_inr_iff`).
2. Spectrality of all right translations `R_J` (`isSpectralMap_rightTrans_counterexampleS`) and all
   left translations `L_I` (`isSpectralMap_leftTrans_counterexampleS`) on
   `DjClosedSpace CounterexampleS`.
3. Non-spectrality of the binary operation `⋆_dj : X_dj × X_dj → X_dj`
   (`not_isSpectralMap_inducedMap_counterexampleS`) and combined summary theorem
   (`separate_spectrality_does_not_imply_joint`).

## Main declarations

- `Papers.«arxiv-2607.25674».genSetMz`
- `Papers.«arxiv-2607.25674».card_genSetMz_le_two`
- `Papers.«arxiv-2607.25674».le_muE_iff_exists_genSetMz`
- `Papers.«arxiv-2607.25674».mem_inducedOp_principalDj_inr_iff`
- `Papers.«arxiv-2607.25674».isSpectralMap_rightTrans_counterexampleS`
- `Papers.«arxiv-2607.25674».isSpectralMap_leftTrans_counterexampleS`
- `Papers.«arxiv-2607.25674».not_isSpectralMap_inducedMap_counterexampleS`
- `Papers.«arxiv-2607.25674».separate_spectrality_does_not_imply_joint`

## Source correspondence

- `main.tex` (`arXiv:2607.25674v2`), Section 6, Example 6.3
  (`\label{separate_spectrality_does_not_imply_joint}`, `\label{claimed_equivalence}`,
  `\label{finite_criterion_for_joint_spectrality}`, `main.tex:747-767`):
  - Upset generation (`\label{claimed_equivalence}`, `main.tex:747-760`): `genSetMz`,
    `card_genSetMz_le_two`, `le_muE_iff_exists_genSetMz`, `mem_inducedOp_principalDj_inr_iff`.
  - Spectrality of translations (`main.tex:747-762`):
    `isSpectralMap_rightTrans_counterexampleS`, `isSpectralMap_leftTrans_counterexampleS`.
  - Non-spectrality of `⋆_dj` (`\label{finite_criterion_for_joint_spectrality}`,
    `main.tex:762-767`): `not_isSpectralMap_inducedMap_counterexampleS`,
    `separate_spectrality_does_not_imply_joint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25674

open Set Topology TopologicalSpace

/-! ### Finite upset generators `G_z(y)` of cardinality at most `2` -/

/-- Generating finite set `G_z(y) ⊆ E` (of cardinality at most `2`) for the upset
`M_z(y) = {x ∈ E | z ≤ μ(x, y)}` (`z ≠ 0`). -/
def genSetMz (z : CounterexampleZ) (y : CounterexampleE) : Finset CounterexampleE :=
  match y with
  | .infty => {.d}
  | .d =>
    match z with
    | .s m => {.e m}
    | _ => {.infty}
  | .e j =>
    match z with
    | .zero => {.d}
    | .r k => if k = j then {.d} else {.e j}
    | .s i => if i = j then {.e j} else {.e j, .e i}
    | .t n m _ => if n = j then {.e j, .e m} else {.e j}
    | .one => {.e j}

/-- Every generating set `genSetMz z y` has cardinality at most `2`. -/
theorem card_genSetMz_le_two (z : CounterexampleZ) (y : CounterexampleE) :
    (genSetMz z y).card ≤ 2 := by
  cases y with
  | infty => simp [genSetMz]
  | d => cases z <;> simp [genSetMz]
  | e j =>
    cases z with
    | zero => simp [genSetMz]
    | r k => by_cases h : k = j <;> simp [genSetMz, h]
    | s i =>
      by_cases h : i = j
      · simp [genSetMz, h]
      · simp only [genSetMz, h, ↓reduceIte]
        exact Finset.card_insert_le _ _
    | t n m _ =>
      by_cases h : n = j
      · simp only [genSetMz, h, ↓reduceIte]
        exact Finset.card_insert_le _ _
      · simp [genSetMz, h]
    | one => simp [genSetMz]

private lemma not_r_le_s (n m : ℕ) : ¬ (CounterexampleZ.r n ≤ CounterexampleZ.s m) := by
  intro hle
  let p : CounterexampleZ.OffDiag := ⟨(n + m + 1, m), by omega⟩
  have hp1 : p ∈ CounterexampleZ.toOffDiagSet (.r n) := by
    simp only [CounterexampleZ.toOffDiagSet, Set.mem_ofPred, ne_eq, p]; omega
  have hp2 : p ∉ CounterexampleZ.toOffDiagSet (.s m) := by
    simp [CounterexampleZ.toOffDiagSet, p]
  exact hp2 (hle hp1)

private lemma not_s_le_r (m n : ℕ) : ¬ (CounterexampleZ.s m ≤ CounterexampleZ.r n) := by
  intro hle
  let p : CounterexampleZ.OffDiag := ⟨(n, n + m + 1), by omega⟩
  have hp1 : p ∈ CounterexampleZ.toOffDiagSet (.s m) := by
    simp only [CounterexampleZ.toOffDiagSet, Set.mem_ofPred, ne_eq, p]; omega
  have hp2 : p ∉ CounterexampleZ.toOffDiagSet (.r n) := by
    simp [CounterexampleZ.toOffDiagSet, p]
  exact hp2 (hle hp1)

private lemma not_t_le_r (n m : ℕ) (h : n ≠ m) (k : ℕ) :
    ¬ (CounterexampleZ.t n m h ≤ CounterexampleZ.r k) := by
  intro hle
  let b : ℕ := if m = k + 1 then k + 2 else k + 1
  let p : CounterexampleZ.OffDiag := ⟨(k, b), by simp only [ne_eq, b]; split_ifs <;> omega⟩
  have hp1 : p ∈ CounterexampleZ.toOffDiagSet (.t n m h) := by
    simp only [CounterexampleZ.toOffDiagSet, Set.mem_compl_iff, Set.mem_singleton_iff,
      Subtype.ext_iff, Prod.ext_iff, p, b]
    intro hp
    rcases hp with ⟨rfl, hbm⟩
    split_ifs at hbm <;> omega
  have hp2 : p ∉ CounterexampleZ.toOffDiagSet (.r k) := by
    simp [CounterexampleZ.toOffDiagSet, p]
  exact hp2 (hle hp1)

private lemma not_t_le_s (n m : ℕ) (h : n ≠ m) (k : ℕ) :
    ¬ (CounterexampleZ.t n m h ≤ CounterexampleZ.s k) := by
  intro hle
  let a : ℕ := if n = k + 1 then k + 2 else k + 1
  let p : CounterexampleZ.OffDiag := ⟨(a, k), by simp only [ne_eq, a]; split_ifs <;> omega⟩
  have hp1 : p ∈ CounterexampleZ.toOffDiagSet (.t n m h) := by
    simp only [CounterexampleZ.toOffDiagSet, Set.mem_compl_iff, Set.mem_singleton_iff,
      Subtype.ext_iff, Prod.ext_iff, p, a]
    intro hp
    rcases hp with ⟨han, rfl⟩
    split_ifs at han <;> omega
  have hp2 : p ∉ CounterexampleZ.toOffDiagSet (.s k) := by
    simp [CounterexampleZ.toOffDiagSet, p]
  exact hp2 (hle hp1)

private lemma r_le_r_iff (k j : ℕ) :
    CounterexampleZ.r k ≤ CounterexampleZ.r j ↔ k = j := by
  constructor
  · intro hle
    by_contra hne
    let p : CounterexampleZ.OffDiag := ⟨(j, j + 1), by omega⟩
    have hp1 : p ∈ CounterexampleZ.toOffDiagSet (.r k) := by
      simp only [CounterexampleZ.toOffDiagSet, Set.mem_ofPred, ne_eq, p]; omega
    have hp2 : p ∉ CounterexampleZ.toOffDiagSet (.r j) := by
      simp [CounterexampleZ.toOffDiagSet, p]
    exact hp2 (hle hp1)
  · rintro rfl; exact le_rfl

private lemma s_le_s_iff (k j : ℕ) :
    CounterexampleZ.s k ≤ CounterexampleZ.s j ↔ k = j := by
  constructor
  · intro hle
    by_contra hne
    let p : CounterexampleZ.OffDiag := ⟨(j + 1, j), by omega⟩
    have hp1 : p ∈ CounterexampleZ.toOffDiagSet (.s k) := by
      simp only [CounterexampleZ.toOffDiagSet, Set.mem_ofPred, ne_eq, p]; omega
    have hp2 : p ∉ CounterexampleZ.toOffDiagSet (.s j) := by
      simp [CounterexampleZ.toOffDiagSet, p]
    exact hp2 (hle hp1)
  · rintro rfl; exact le_rfl

private lemma r_le_t_iff (k a b : ℕ) (h : a ≠ b) :
    CounterexampleZ.r k ≤ CounterexampleZ.t a b h ↔ k = a := by
  constructor
  · intro hle
    by_contra hka
    let p : CounterexampleZ.OffDiag := ⟨(a, b), h⟩
    have hp1 : p ∈ CounterexampleZ.toOffDiagSet (.r k) := by
      simp [CounterexampleZ.toOffDiagSet, p, Ne.symm hka]
    have hp2 : p ∉ CounterexampleZ.toOffDiagSet (.t a b h) := by
      simp [CounterexampleZ.toOffDiagSet, p]
    exact hp2 (hle hp1)
  · rintro rfl
    exact (CounterexampleZ.order_chains h).1.2.1.le

private lemma s_le_t_iff (k a b : ℕ) (h : a ≠ b) :
    CounterexampleZ.s k ≤ CounterexampleZ.t a b h ↔ k = b := by
  constructor
  · intro hle
    by_contra hkb
    let p : CounterexampleZ.OffDiag := ⟨(a, b), h⟩
    have hp1 : p ∈ CounterexampleZ.toOffDiagSet (.s k) := by
      simp [CounterexampleZ.toOffDiagSet, p, Ne.symm hkb]
    have hp2 : p ∉ CounterexampleZ.toOffDiagSet (.t a b h) := by
      simp [CounterexampleZ.toOffDiagSet, p]
    exact hp2 (hle hp1)
  · rintro rfl
    exact (CounterexampleZ.order_chains h).2.2.1.le

private lemma t_le_t_iff (n₁ m₁ : ℕ) (h₁ : n₁ ≠ m₁) (n₂ m₂ : ℕ) (h₂ : n₂ ≠ m₂) :
    CounterexampleZ.t n₁ m₁ h₁ ≤ CounterexampleZ.t n₂ m₂ h₂ ↔ n₁ = n₂ ∧ m₁ = m₂ := by
  constructor
  · intro hle
    by_contra hne
    let p₂ : CounterexampleZ.OffDiag := ⟨(n₂, m₂), h₂⟩
    have hp1 : p₂ ∈ CounterexampleZ.toOffDiagSet (.t n₁ m₁ h₁) := by
      simp only [CounterexampleZ.toOffDiagSet, Set.mem_compl_iff, Set.mem_singleton_iff,
        Subtype.ext_iff, Prod.ext_iff, p₂]
      exact fun heq ↦ hne ⟨heq.1.symm, heq.2.symm⟩
    have hp2 : p₂ ∉ CounterexampleZ.toOffDiagSet (.t n₂ m₂ h₂) := by
      simp [CounterexampleZ.toOffDiagSet, p₂]
    exact hp2 (hle hp1)
  · rintro ⟨rfl, rfl⟩; exact le_rfl

private lemma not_one_le_of_ne_one {z : CounterexampleZ} (hz : z ≠ .one) :
    ¬ (CounterexampleZ.one ≤ z) := by
  intro hle
  exact hz (le_antisymm (CounterexampleZ.le_one z) hle)

private lemma le_muE_d_iff {z : CounterexampleZ} (hz : z ≠ .zero) (x : CounterexampleE) :
    z ≤ muE x .d ↔ ∃ g ∈ genSetMz z .d, g ≤ x := by
  have hmu : muE x .d = sigmaE x := CounterexampleZ.zero_sup (sigmaE x)
  rw [hmu]
  cases z with
  | zero => exact False.elim (hz rfl)
  | s m =>
    simp only [genSetMz, Finset.mem_singleton, exists_eq_left]
    cases x with
    | d =>
      simp only [sigmaE]
      have hlt := (CounterexampleZ.order_chains (Nat.succ_ne_self m)).2.1
      exact ⟨fun h ↦ False.elim (hlt.not_ge h), fun h ↦ False.elim h⟩
    | e k =>
      simp only [sigmaE, s_le_s_iff, CounterexampleE.e_le_e]
    | infty => simp [sigmaE]
  | r n =>
    simp only [genSetMz, Finset.mem_singleton, exists_eq_left]
    cases x with
    | d =>
      simp only [sigmaE]
      have hlt := (CounterexampleZ.order_chains (Nat.ne_of_lt (Nat.lt_succ_self n))).1.1
      exact ⟨fun h ↦ False.elim (hlt.not_ge h), fun h ↦ False.elim h⟩
    | e k =>
      simp only [sigmaE]
      exact ⟨fun h ↦ False.elim (not_r_le_s n k h), fun h ↦ False.elim h⟩
    | infty => simp [sigmaE]
  | t n m hnm =>
    simp only [genSetMz, Finset.mem_singleton, exists_eq_left]
    cases x with
    | d =>
      simp only [sigmaE]
      have hpos : CounterexampleZ.zero < .t n m hnm :=
        (CounterexampleZ.order_chains hnm).1.1.trans (CounterexampleZ.order_chains hnm).1.2.1
      exact ⟨fun h ↦ False.elim (hpos.not_ge h), fun h ↦ False.elim h⟩
    | e k =>
      simp only [sigmaE]
      exact ⟨fun h ↦ False.elim (not_t_le_s n m hnm k h), fun h ↦ False.elim h⟩
    | infty => simp [sigmaE]
  | one =>
    simp only [genSetMz, Finset.mem_singleton, exists_eq_left]
    cases x with
    | d =>
      simp only [sigmaE]
      exact ⟨fun h ↦ False.elim (not_one_le_of_ne_one CounterexampleZ.noConfusion h),
        fun h ↦ False.elim h⟩
    | e k =>
      simp only [sigmaE]
      exact ⟨fun h ↦ False.elim (not_one_le_of_ne_one CounterexampleZ.noConfusion h),
        fun h ↦ False.elim h⟩
    | infty => simp [sigmaE]

private lemma le_muE_e_iff {z : CounterexampleZ} (hz : z ≠ .zero) (x : CounterexampleE) (j : ℕ) :
    z ≤ muE x (.e j) ↔ ∃ g ∈ genSetMz z (.e j), g ≤ x := by
  have hmu_d : muE .d (.e j) = .r j := CounterexampleZ.sup_zero (.r j)
  have hmu_inf : muE .infty (.e j) = .one := CounterexampleZ.sup_one (.r j)
  have hmu_eq : muE (.e j) (.e j) = .one := by
    change CounterexampleZ.r j ⊔ .s j = .one
    simp [CounterexampleZ.r_sup_s]
  have hmu_ne : ∀ {i : ℕ} (hij : j ≠ i), muE (.e i) (.e j) = .t j i hij := by
    intro i hij
    change CounterexampleZ.r j ⊔ .s i = .t j i hij
    simp [CounterexampleZ.r_sup_s, hij]
  cases z with
  | zero => exact False.elim (hz rfl)
  | r k =>
    by_cases hkj : k = j
    · subst hkj
      simp only [genSetMz, ↓reduceIte, Finset.mem_singleton, exists_eq_left,
        CounterexampleE.d_le, iff_true]
      exact le_sup_left
    · simp only [genSetMz, hkj, ↓reduceIte, Finset.mem_singleton, exists_eq_left]
      cases x with
      | d =>
        rw [hmu_d, r_le_r_iff]
        exact ⟨fun h ↦ False.elim (hkj h), fun h ↦ False.elim h⟩
      | infty => rw [hmu_inf]; simp
      | e i =>
        by_cases hij : j = i
        · subst hij; rw [hmu_eq]; simp
        · rw [hmu_ne hij, r_le_t_iff]
          exact ⟨fun h ↦ False.elim (hkj h), fun h ↦ False.elim (hij h)⟩
  | s i =>
    by_cases hij : i = j
    · subst hij
      simp only [genSetMz, ↓reduceIte, Finset.mem_singleton, exists_eq_left]
      cases x with
      | d =>
        rw [hmu_d]
        exact ⟨fun h ↦ False.elim (not_s_le_r i i h), fun h ↦ False.elim h⟩
      | infty => rw [hmu_inf]; simp
      | e k =>
        by_cases hik : i = k
        · subst hik; rw [hmu_eq]; simp
        · rw [hmu_ne hik, s_le_t_iff]
          exact ⟨fun h ↦ False.elim (hik h), fun h ↦ False.elim (hik h)⟩
    · simp only [genSetMz, hij, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left]
      cases x with
      | d =>
        rw [hmu_d]
        exact ⟨fun h ↦ False.elim (not_s_le_r i j h),
          fun h ↦ h.elim False.elim False.elim⟩
      | infty => rw [hmu_inf]; simp
      | e k =>
        by_cases hjk : j = k
        · subst hjk; rw [hmu_eq]; simp
        · rw [hmu_ne hjk, s_le_t_iff]
          simp only [CounterexampleE.e_le_e, hjk, false_or]
  | t n m hnm =>
    by_cases hnj : n = j
    · subst hnj
      simp only [genSetMz, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left]
      cases x with
      | d =>
        rw [hmu_d]
        exact ⟨fun h ↦ False.elim (not_t_le_r n m hnm n h),
          fun h ↦ h.elim False.elim False.elim⟩
      | infty => rw [hmu_inf]; simp
      | e k =>
        by_cases hnk : n = k
        · subst hnk; rw [hmu_eq]; simp
        · rw [hmu_ne hnk, t_le_t_iff]
          simp only [true_and, CounterexampleE.e_le_e, hnk, false_or]
    · simp only [genSetMz, hnj, ↓reduceIte, Finset.mem_singleton, exists_eq_left]
      cases x with
      | d =>
        rw [hmu_d]
        exact ⟨fun h ↦ False.elim (not_t_le_r n m hnm j h), fun h ↦ False.elim h⟩
      | infty => rw [hmu_inf]; simp
      | e k =>
        by_cases hjk : j = k
        · subst hjk; rw [hmu_eq]; simp
        · rw [hmu_ne hjk, t_le_t_iff]
          exact ⟨fun h ↦ False.elim (hnj h.1), fun h ↦ False.elim (hjk h)⟩
  | one =>
    simp only [genSetMz, Finset.mem_singleton, exists_eq_left]
    cases x with
    | d =>
      rw [hmu_d]
      exact ⟨fun h ↦ False.elim (not_one_le_of_ne_one CounterexampleZ.noConfusion h),
        fun h ↦ False.elim h⟩
    | infty => rw [hmu_inf]; simp
    | e k =>
      by_cases hjk : j = k
      · subst hjk; rw [hmu_eq]; simp
      · rw [hmu_ne hjk]
        exact ⟨fun h ↦ False.elim (not_one_le_of_ne_one CounterexampleZ.noConfusion h),
          fun h ↦ False.elim (hjk h)⟩

/-- Exact upset-generation characterization `z ≤ μ(x, y) ↔ ∃ g ∈ genSetMz z y, g ≤ x` for all
`z ≠ 0` and `x, y ∈ E`. -/
theorem le_muE_iff_exists_genSetMz {z : CounterexampleZ} (hz : z ≠ .zero)
    (x y : CounterexampleE) :
    z ≤ muE x y ↔ ∃ g ∈ genSetMz z y, g ≤ x := by
  cases y with
  | infty =>
    have hmu : muE x .infty = .one := CounterexampleZ.one_sup (sigmaE x)
    rw [hmu]
    simp [genSetMz]
  | d => exact le_muE_d_iff hz x
  | e j => exact le_muE_e_iff hz x j

/-- For `J = principalDj (CounterexampleS.inr y)` and `z ≠ 0`,
`CounterexampleS.inl z ∈ I ⋆ J ↔ ∃ g ∈ genSetMz z y, CounterexampleS.inr g ∈ I`. -/
theorem mem_inducedOp_principalDj_inr_iff {z : CounterexampleZ} (hz : z ≠ .zero)
    (y : CounterexampleE) (I : DjClosedSpace CounterexampleS) :
    CounterexampleS.inl z ∈
        (inducedOp downwardJoinClosure I (principalDj (.inr y))).carrier ↔
      ∃ g ∈ genSetMz z y, CounterexampleS.inr g ∈ I.carrier := by
  rcases djClosedSpace_counterexampleS_eq_empty_or_principal I with rfl | ⟨a, rfl⟩
  · simp
  · rw [inducedOp_principalDj]
    cases a with
    | inl w =>
      rw [CounterexampleS.inl_mul, carrier_principalDj, Set.mem_ofPred,
        CounterexampleS.inl_le_inl]
      constructor
      · intro hle
        have hz0 : z = .zero := le_antisymm hle (CounterexampleZ.zero_le z)
        exact False.elim (hz hz0)
      · rintro ⟨_, _, hg⟩
        exact False.elim hg
    | inr x =>
      rw [CounterexampleS.inr_mul_inr, carrier_principalDj, Set.mem_ofPred,
        CounterexampleS.inl_le_inl]
      exact le_muE_iff_exists_genSetMz hz x y

/-! ### Spectrality of all translations and non-spectrality of `⋆_dj` -/

/-- Every right translation `R_J` on `DjClosedSpace CounterexampleS` is spectral. -/
theorem isSpectralMap_rightTrans_counterexampleS (J : DjClosedSpace CounterexampleS) :
    IsSpectralMap
      (rightTrans (downwardJoinClosure : ClosureOperator (Set CounterexampleS)) J) := by
  classical
  have halg := (downward_join_closure_is_algebraic CounterexampleS).1
  rw [criterion_for_separate_spectrality halg J]
  have hsingle : ∀ s : CounterexampleS, ∃ 𝒢 : Finset (Finset CounterexampleS),
      ∀ I : DjClosedSpace CounterexampleS,
        s ∈ (inducedOp downwardJoinClosure I J).carrier ↔
          ∃ G ∈ 𝒢, (G : Set CounterexampleS) ⊆ I.carrier := by
    intro s
    rcases djClosedSpace_counterexampleS_eq_empty_or_principal J with rfl | ⟨b, rfl⟩
    · refine ⟨∅, fun I ↦ ?_⟩
      simp
    · cases b with
      | inl z₀ =>
        by_cases hs0 : s = .inl .zero
        · subst hs0
          refine ⟨{{.inl .zero}}, fun I ↦ ?_⟩
          simp only [Finset.mem_singleton, exists_eq_left, Finset.coe_singleton,
            Set.singleton_subset_iff]
          rcases djClosedSpace_counterexampleS_eq_empty_or_principal I with rfl | ⟨a, rfl⟩
          · simp
          · rw [inducedOp_principalDj]
            have hmul : a * (.inl z₀ : CounterexampleS) = .inl .zero := by cases a <;> rfl
            rw [hmul]
            simp [CounterexampleS.zero_le]
        · refine ⟨∅, fun I ↦ ?_⟩
          simp only [Finset.notMem_empty, false_and, exists_false, iff_false]
          rcases djClosedSpace_counterexampleS_eq_empty_or_principal I with rfl | ⟨a, rfl⟩
          · simp
          · rw [inducedOp_principalDj]
            have hmul : a * (.inl z₀ : CounterexampleS) = .inl .zero := by cases a <;> rfl
            rw [hmul, carrier_principalDj, Set.mem_ofPred]
            intro hle
            exact hs0 (le_antisymm hle (CounterexampleS.zero_le s))
      | inr y =>
        cases s with
        | inr _ =>
          refine ⟨∅, fun I ↦ ?_⟩
          simp only [Finset.notMem_empty, false_and, exists_false, iff_false]
          rcases djClosedSpace_counterexampleS_eq_empty_or_principal I with rfl | ⟨a, rfl⟩
          · simp
          · rw [inducedOp_principalDj, carrier_principalDj, Set.mem_ofPred]
            cases a with
            | inl _ => exact fun h ↦ h
            | inr _ => exact fun h ↦ h
        | inl z =>
          by_cases hz0 : z = .zero
          · subst hz0
            refine ⟨{{.inl .zero}}, fun I ↦ ?_⟩
            simp only [Finset.mem_singleton, exists_eq_left, Finset.coe_singleton,
              Set.singleton_subset_iff]
            rcases djClosedSpace_counterexampleS_eq_empty_or_principal I with rfl | ⟨a, rfl⟩
            · simp
            · rw [inducedOp_principalDj]
              simp [CounterexampleS.zero_le]
          · refine ⟨(genSetMz z y).image fun g ↦ ({(.inr g : CounterexampleS)} : Finset _),
              fun I ↦ ?_⟩
            rw [mem_inducedOp_principalDj_inr_iff hz0 y I]
            simp [Finset.mem_image, Set.singleton_subset_iff]
  intro F
  by_cases hF : F.Nonempty
  · obtain ⟨𝒢, h𝒢⟩ := hsingle (F.sup' hF id)
    refine ⟨𝒢, fun I ↦ ?_⟩
    rw [← h𝒢 I]
    obtain ⟨hlow, hsup⟩ := downwardJoinClosure_isClosed_iff.1
      (inducedOp downwardJoinClosure I J).2
    constructor
    · intro hsub
      exact hsup.finsetSup'_mem hF fun x hx ↦ hsub hx
    · intro hmem x hx
      exact hlow (Finset.le_sup' id hx) hmem
  · refine ⟨{∅}, fun I ↦ ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.1 hF]
    simp

private def swapDj (I : DjClosedSpace CounterexampleS) : DjClosedSpace CounterexampleS :=
  ⟨⟨CounterexampleS.swap ⁻¹' I.carrier⟩, by
    obtain ⟨hlow, hsup⟩ := downwardJoinClosure_isClosed_iff.1 I.2
    refine downwardJoinClosure_isClosed_iff.2 ⟨?_, ?_⟩
    · intro a b hba ha
      exact hlow (CounterexampleS.swap_le_swap_iff.2 hba) ha
    · intro a ha b hb
      change CounterexampleS.swap (a ⊔ b) ∈ I.carrier
      rw [CounterexampleS.swap_sup]
      exact hsup ha hb⟩

private lemma swapDj_swapDj (I : DjClosedSpace CounterexampleS) :
    swapDj (swapDj I) = I := by
  apply ClosedSpace.ext
  ext a
  change CounterexampleS.swap (CounterexampleS.swap a) ∈ I.carrier ↔ a ∈ I.carrier
  rw [CounterexampleS.swap_swap]

private lemma isSpectralMap_swapDj : IsSpectralMap swapDj := by
  classical
  have halg := (downward_join_closure_is_algebraic CounterexampleS).1
  have _ : SpectralSpace (DjClosedSpace CounterexampleS) := halg.spectralSpace
  refine isSpectralMap_to_closedSpace_of_forall_finset fun F ↦ ?_
  have hpre : swapDj ⁻¹' subbasicOpen downwardJoinClosure (F : Set CounterexampleS) =
      subbasicOpen downwardJoinClosure
        ((F.image CounterexampleS.swap : Finset CounterexampleS) : Set CounterexampleS) := by
    ext I
    simp only [Set.mem_preimage, mem_subbasicOpen_iff, Finset.coe_image, Set.image_subset_iff]
    rfl
  rw [hpre]
  exact ⟨isOpen_subbasicOpen downwardJoinClosure _,
    quasi_compactness_of_subbasic_opens halg _⟩

private lemma swapDj_principalDj (a : CounterexampleS) :
    swapDj (principalDj a) = principalDj (CounterexampleS.swap a) := by
  apply ClosedSpace.ext
  ext x
  change CounterexampleS.swap x ≤ a ↔ x ≤ CounterexampleS.swap a
  rw [← CounterexampleS.swap_le_swap_iff, CounterexampleS.swap_swap]

private lemma swapDj_inducedOp (I J : DjClosedSpace CounterexampleS) :
    swapDj (inducedOp downwardJoinClosure I J) =
      inducedOp downwardJoinClosure (swapDj J) (swapDj I) := by
  rcases djClosedSpace_counterexampleS_eq_empty_or_principal I with rfl | ⟨a, rfl⟩
  · have hemp : swapDj emptyDj = emptyDj := ClosedSpace.ext rfl
    rw [inducedOp_emptyDj_left, hemp, inducedOp_emptyDj_right]
  · rcases djClosedSpace_counterexampleS_eq_empty_or_principal J with rfl | ⟨b, rfl⟩
    · have hemp : swapDj emptyDj = emptyDj := ClosedSpace.ext rfl
      rw [inducedOp_emptyDj_right, hemp, inducedOp_emptyDj_left]
    · rw [inducedOp_principalDj, swapDj_principalDj, swapDj_principalDj, swapDj_principalDj,
        inducedOp_principalDj, CounterexampleS.swap_mul]

/-- Every left translation `L_I` on `DjClosedSpace CounterexampleS` is spectral. -/
theorem isSpectralMap_leftTrans_counterexampleS (I : DjClosedSpace CounterexampleS) :
    IsSpectralMap
      (leftTrans (downwardJoinClosure : ClosureOperator (Set CounterexampleS)) I) := by
  have heq : leftTrans downwardJoinClosure I =
      swapDj ∘ rightTrans downwardJoinClosure (swapDj I) ∘ swapDj := by
    funext J
    simp only [Function.comp_apply, leftTrans_apply, rightTrans_apply]
    calc
      inducedOp downwardJoinClosure I J =
          swapDj (swapDj (inducedOp downwardJoinClosure I J)) := (swapDj_swapDj _).symm
      _ = swapDj (inducedOp downwardJoinClosure (swapDj J) (swapDj I)) := by
          rw [swapDj_inducedOp]
  rw [heq]
  exact isSpectralMap_swapDj.comp
    ((isSpectralMap_rightTrans_counterexampleS (swapDj I)).comp isSpectralMap_swapDj)

/-- On `DjClosedSpace CounterexampleS`, the induced binary operation `⋆_dj` is not spectral. -/
theorem not_isSpectralMap_inducedMap_counterexampleS :
    ¬ IsSpectralMap
      (inducedMap (downwardJoinClosure : ClosureOperator (Set CounterexampleS))) := by
  have halg := (downward_join_closure_is_algebraic CounterexampleS).1
  rw [criterion_for_joint_spectrality halg]
  intro hcrit
  obtain ⟨P, hP⟩ := hcrit ({(.inl .one : CounterexampleS)} : Finset CounterexampleS)
  let In : ℕ → DjClosedSpace CounterexampleS := fun n ↦ principalDj (.inr (.e n))
  let Id : DjClosedSpace CounterexampleS := principalDj (.inr .d)
  have hone_in_In : ∀ n : ℕ,
      (({(.inl .one : CounterexampleS)} : Finset CounterexampleS) : Set CounterexampleS) ⊆
        (inducedOp downwardJoinClosure (In n) (In n)).carrier := by
    intro n
    rw [Finset.coe_singleton, Set.singleton_subset_iff, inducedOp_principalDj]
    have hmul : CounterexampleS.inr (.e n) * .inr (.e n) = .inl .one := by
      rw [CounterexampleS.inr_mul_inr]
      change CounterexampleS.inl (CounterexampleZ.r n ⊔ .s n) = .inl .one
      simp [CounterexampleZ.r_sup_s]
    rw [hmul, carrier_principalDj, Set.mem_ofPred]
  have hex_p : ∀ n : ℕ, ∃ p : P,
      (p.1.1 : Set CounterexampleS) ⊆ (In n).carrier ∧
        (p.1.2 : Set CounterexampleS) ⊆ (In n).carrier := by
    intro n
    obtain ⟨p, hpP, hp1, hp2⟩ := (hP (In n) (In n)).1 (hone_in_In n)
    exact ⟨⟨p, hpP⟩, hp1, hp2⟩
  choose idx hidx using hex_p
  have _ : Finite P := Finset.finite_toSet P
  obtain ⟨n₁, n₂, hne, heq_idx⟩ := Finite.exists_ne_map_eq_of_infinite idx
  have hinter : (In n₁).carrier ∩ (In n₂).carrier ⊆ Id.carrier := by
    rintro a ⟨h1, h2⟩
    rw [carrier_principalDj, Set.mem_ofPred]
    cases a with
    | inl _ => trivial
    | inr x =>
      cases x with
      | d => exact le_rfl
      | infty => exact False.elim h1
      | e k =>
        have hk1 : k = n₁ := h1
        have hk2 : k = n₂ := h2
        exact False.elim (hne (hk1.symm.trans hk2))
  let p := idx n₁
  have hp1_Id : (p.1.1 : Set CounterexampleS) ⊆ Id.carrier := fun x hx ↦
    hinter ⟨(hidx n₁).1 hx, (heq_idx ▸ (hidx n₂).1) hx⟩
  have hp2_Id : (p.1.2 : Set CounterexampleS) ⊆ Id.carrier := fun x hx ↦
    hinter ⟨(hidx n₁).2 hx, (heq_idx ▸ (hidx n₂).2) hx⟩
  have hone_in_Id :
      (({(.inl .one : CounterexampleS)} : Finset CounterexampleS) : Set CounterexampleS) ⊆
        (inducedOp downwardJoinClosure Id Id).carrier :=
    (hP Id Id).2 ⟨p.1, p.2, hp1_Id, hp2_Id⟩
  rw [Finset.coe_singleton, Set.singleton_subset_iff, inducedOp_principalDj] at hone_in_Id
  have hmul_d : CounterexampleS.inr .d * .inr .d = .inl .zero := rfl
  rw [hmul_d, carrier_principalDj, Set.mem_ofPred, CounterexampleS.inl_le_inl] at hone_in_Id
  exact not_one_le_of_ne_one (by decide) hone_in_Id

/-- Separation of separate spectrality from joint spectrality for algebraic multiplicative closure
operators: on `CounterexampleS` with `downwardJoinClosure`, every left translation and every right
translation is spectral, whereas `⋆_dj : X_dj × X_dj → X_dj` is not spectral. -/
theorem separate_spectrality_does_not_imply_joint :
    IsAlgebraicClosure (downwardJoinClosure : ClosureOperator (Set CounterexampleS)) ∧
      IsMultiplicativeClosure (downwardJoinClosure : ClosureOperator (Set CounterexampleS)) ∧
      (∀ I : DjClosedSpace CounterexampleS,
        IsSpectralMap (leftTrans downwardJoinClosure I)) ∧
      (∀ J : DjClosedSpace CounterexampleS,
        IsSpectralMap (rightTrans downwardJoinClosure J)) ∧
      ¬ IsSpectralMap
        (inducedMap (downwardJoinClosure : ClosureOperator (Set CounterexampleS))) :=
  ⟨(downward_join_closure_is_algebraic CounterexampleS).1,
   (downward_join_closure_is_algebraic CounterexampleS).2,
   isSpectralMap_leftTrans_counterexampleS,
   isSpectralMap_rightTrans_counterexampleS,
   not_isSpectralMap_inducedMap_counterexampleS⟩

end Papers.arxiv_2607_25674
