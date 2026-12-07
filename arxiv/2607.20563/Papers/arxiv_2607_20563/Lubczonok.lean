module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayaz Daraby, Hasan Haddadzadeh, "A
   Parametric Theory of Vector Spaces with Applications to Fuzzy Vector Spaces",
   arXiv:2607.20563 (v1), https://arxiv.org/abs/2607.20563. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_20563.Defs

/-!
# Preliminaries on Fuzzy Numbers, Lubczonok Spaces, and Filtrations (`arXiv:2607.20563`)

This module develops the preliminary results from Section 2 of Daraby and Haddadzadeh
(`arXiv:2607.20563v1`):

1. **Zadeh $\alpha$-cuts and fuzzy numbers (`Definition 2.1`, `Definition 2.2`)**:
   - `isFuzzyNumber_tentFuzzySet`, `zadehAlphaCut_tentFuzzySet`, `fuzzyNumberLower_tentFuzzySet`,
     and `fuzzyNumberUpper_tentFuzzySet`, showing that the symmetric tent fuzzy set defines a
     canonical fuzzy number on $\mathbb{R}$ with explicit $\alpha$-cut endpoints.
2. **Lubczonok fuzzy vector spaces (`Definition 2.3`, `Proposition 2.1`)**:
   - Fundamental properties of `IsLubczonokFuzzySubspace` and `LubczonokFuzzyVectorSpace`:
     maximality at zero (`ν v ≤ ν 0`), nonzero scalar invariance (`a ≠ 0 → ν (a • v) = ν v`),
     negation invariance (`ν (-v) = ν v`), closure under addition and subtraction, and the
     subspace characterization of level cuts.
   - `IsLubczonokFuzzySubspace.apply_add_eq_min_of_ne` (`Proposition 2.1`, Lubczonok 1990):
     if $\nu(v) \ne \nu(w)$, then $\nu(v + w) = \min(\nu(v), \nu(w))$.
   - `IsLubczonokFuzzySubspace.apply_sum_eq_min_of_pairwise_ne` and
     `IsLubczonokFuzzySubspace.apply_sum_smul_eq_inf_support`: the finite linear combination
     minimum formula $\nu(\sum_i c_i e_i) = \min\{\nu(e_i) : c_i \ne 0\}$ for vectors with
     pairwise distinct membership grades.
3. **Subspace filtrations (`Definition 2.4`)**:
   - Carrier union characterization `mem_iSup_iff_exists_mem_of_antitone` and
     `isExhaustiveSubspaceFiltration_iff_iUnion_eq_univ` for decreasing subspace filtrations
     $\{V_\alpha\}_{\alpha \in (0, 1]}$, together with the level-cut filtration of a Lubczonok
     fuzzy vector space and non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `tentFuzzySet`, `isFuzzyNumber_tentFuzzySet`, `fuzzyNumberLower_tentFuzzySet`,
  `fuzzyNumberUpper_tentFuzzySet`.
- `IsLubczonokFuzzySubspace.apply_le_zero`, `IsLubczonokFuzzySubspace.apply_smul_eq`,
  `IsLubczonokFuzzySubspace.apply_neg`, `IsLubczonokFuzzySubspace.min_le_add`,
  `IsLubczonokFuzzySubspace.apply_add_eq_min_of_ne`,
  `IsLubczonokFuzzySubspace.apply_sum_eq_min_of_pairwise_ne`,
  `IsLubczonokFuzzySubspace.apply_sum_smul_eq_inf_support`.
- `LubczonokFuzzyVectorSpace.apply_add_eq_min_of_ne`,
  `LubczonokFuzzyVectorSpace.levelSubspace_antitone`,
  `LubczonokFuzzyVectorSpace.isSubspaceFiltration_posLevelSubspace`.
- `mem_iSup_iff_exists_mem_of_antitone`, `isExhaustiveSubspaceFiltration_iff_iUnion_eq_univ`,
  `exists_lubczonokFuzzyVectorSpace_finTwo`.

## Source correspondence

Corresponds to `FUZZY_VECTOR.tex`:
- Section 2 (`Definition 2.1`, `Definition 2.2`, `Definition 2.3`, `Proposition 2.1`,
  `Definition 2.4`, lines 79--139).
- Section 5 (`Theorem 5.2` proof ingredient on finite linear combinations, lines 1505--1509).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20563

open unitInterval

section FuzzyNumbers

/-- The symmetric tent membership function on `ℝ` bundled as `FuzzySet.LFuzzySet unitInterval ℝ`. -/
@[expose] noncomputable def tentFuzzySet : FuzzySet.LFuzzySet unitInterval ℝ where
  memGrade z := ⟨FuzzySet.tentMembership z,
    FuzzySet.isUnitIntervalValued_tentMembership.mem_Icc (Set.mem_univ z)⟩

/-- Real coercion of `tentFuzzySet z` equals `FuzzySet.tentMembership z`. -/
@[simp, grind =] lemma val_tentFuzzySet (z : ℝ) :
    (tentFuzzySet z : ℝ) = FuzzySet.tentMembership z := rfl

/-- The symmetric tent fuzzy set is a fuzzy number in the sense of `Definition 2.2`. -/
theorem isFuzzyNumber_tentFuzzySet : IsFuzzyNumber tentFuzzySet := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact FuzzySet.isNormalizedMembership_tentMembership
  · exact FuzzySet.isConvexFuzzySet_tentMembership
  · exact FuzzySet.continuous_tentMembership.upperSemicontinuous
  · have hsupp : FuzzySet.fuzzySupport (fun x ↦ (tentFuzzySet x : ℝ)) Set.univ =
        Set.Ioo (-1 : ℝ) 1 := by
      ext z
      simp [val_tentFuzzySet, FuzzySet.tentMembership_apply, sub_pos, abs_lt]
    rw [hsupp, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact isCompact_Icc

/-- For `α ∈ (0, 1]`, the Zadeh `α`-cut of `tentFuzzySet` is `Set.Icc (α - 1) (1 - α)`. -/
theorem zadehAlphaCut_tentFuzzySet (α : Set.Ioc (0 : ℝ) 1) :
    zadehAlphaCut tentFuzzySet α = Set.Icc ((α : ℝ) - 1) (1 - (α : ℝ)) := by
  ext z
  rw [mem_zadehAlphaCut_real_iff, val_tentFuzzySet, FuzzySet.tentMembership_apply, le_max_iff,
    or_iff_right (not_le.mpr α.2.1), le_sub_comm, abs_le, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Lower endpoint `u̲(α) = α - 1` of `tentFuzzySet` for `α ∈ (0, 1]`. -/
theorem fuzzyNumberLower_tentFuzzySet (α : Set.Ioc (0 : ℝ) 1) :
    fuzzyNumberLower tentFuzzySet α = (α : ℝ) - 1 := by
  have hle : (α : ℝ) - 1 ≤ 1 - (α : ℝ) := by linarith [α.2.2]
  rw [fuzzyNumberLower_apply, zadehAlphaCut_tentFuzzySet, Set.image_id, csInf_Icc hle]

/-- Upper endpoint `ū(α) = 1 - α` of `tentFuzzySet` for `α ∈ (0, 1]`. -/
theorem fuzzyNumberUpper_tentFuzzySet (α : Set.Ioc (0 : ℝ) 1) :
    fuzzyNumberUpper tentFuzzySet α = 1 - (α : ℝ) := by
  have hle : (α : ℝ) - 1 ≤ 1 - (α : ℝ) := by linarith [α.2.2]
  rw [fuzzyNumberUpper_apply, zadehAlphaCut_tentFuzzySet, Set.image_id, csSup_Icc hle]

end FuzzyNumbers

section LubczonokTheory

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

namespace IsLubczonokFuzzySubspace

/-- Every Lubczonok fuzzy subspace attains its global maximum at `0`: `ν v ≤ ν 0`. -/
theorem apply_le_zero {ν : FuzzySet.LFuzzySet unitInterval V}
    (hν : IsLubczonokFuzzySubspace 𝕜 ν) (v : V) : ν v ≤ ν 0 := by
  have h := hν 0 0 v v
  simpa only [zero_smul, add_zero, min_self] using h

/-- Scalar multiplication by any `a : 𝕜` cannot decrease membership grade: `ν v ≤ ν (a • v)`. -/
theorem le_apply_smul {ν : FuzzySet.LFuzzySet unitInterval V}
    (hν : IsLubczonokFuzzySubspace 𝕜 ν) (a : 𝕜) (v : V) : ν v ≤ ν (a • v) := by
  have h := hν a 0 v 0
  rw [zero_smul, add_zero, min_eq_left (apply_le_zero hν v)] at h
  exact h

/-- Nonzero scalar invariance: for `a ≠ 0`, `ν (a • v) = ν v`. -/
theorem apply_smul_eq {ν : FuzzySet.LFuzzySet unitInterval V}
    (hν : IsLubczonokFuzzySubspace 𝕜 ν) {a : 𝕜} (ha : a ≠ 0) (v : V) :
    ν (a • v) = ν v := by
  refine le_antisymm ?_ (le_apply_smul hν a v)
  have h := le_apply_smul hν a⁻¹ (a • v)
  rwa [inv_smul_smul₀ ha] at h

/-- Negation invariance: `ν (-v) = ν v`. -/
theorem apply_neg {ν : FuzzySet.LFuzzySet unitInterval V}
    (hν : IsLubczonokFuzzySubspace 𝕜 ν) (v : V) : ν (-v) = ν v := by
  simpa using apply_smul_eq hν (neg_ne_zero.mpr (one_ne_zero (α := 𝕜))) v

/-- Superlevel closure under vector addition: `min (ν v) (ν w) ≤ ν (v + w)`. -/
theorem min_le_add {ν : FuzzySet.LFuzzySet unitInterval V}
    (hν : IsLubczonokFuzzySubspace 𝕜 ν) (v w : V) : min (ν v) (ν w) ≤ ν (v + w) := by
  simpa only [one_smul] using hν 1 1 v w

/-- Superlevel closure under vector subtraction: `min (ν v) (ν w) ≤ ν (v - w)`. -/
theorem min_le_sub {ν : FuzzySet.LFuzzySet unitInterval V}
    (hν : IsLubczonokFuzzySubspace 𝕜 ν) (v w : V) : min (ν v) (ν w) ≤ ν (v - w) := by
  simpa [sub_eq_add_neg] using hν 1 (-1) v w

/-- **Proposition 2.1** (Lubczonok 1990): If `(V, ν)` is a Lubczonok fuzzy vector space and
`ν v ≠ ν w`, then `ν (v + w) = min (ν v) (ν w)`. -/
theorem apply_add_eq_min_of_ne {ν : FuzzySet.LFuzzySet unitInterval V}
    (hν : IsLubczonokFuzzySubspace 𝕜 ν) {v w : V} (hne : ν v ≠ ν w) :
    ν (v + w) = min (ν v) (ν w) := by
  refine le_antisymm ?_ (min_le_add hν v w)
  rcases lt_trichotomy (ν v) (ν w) with hlt | heq | hgt
  · rw [min_eq_left hlt.le]
    have h := hν 1 (-1) (v + w) w
    have hvw : (1 : 𝕜) • (v + w) + (-1 : 𝕜) • w = v := by
      simp [add_assoc]
    rw [hvw, min_le_iff] at h
    exact h.resolve_right (not_le.mpr hlt)
  · exact (hne heq).elim
  · rw [min_eq_right hgt.le]
    have h := hν 1 (-1) (v + w) v
    have hvw : (1 : 𝕜) • (v + w) + (-1 : 𝕜) • v = w := by simp
    rw [hvw, min_le_iff] at h
    exact h.resolve_right (not_le.mpr hgt)

/-- Finite sum formula for vectors with pairwise distinct membership grades: if `u : ι → V` has
pairwise distinct `ν (u i)` on a nonempty finite set `s`, then
`ν (∑ i ∈ s, u i) = s.inf' hne (fun i ↦ ν (u i))`. -/
theorem apply_sum_eq_min_of_pairwise_ne {ι : Type*}
    {ν : FuzzySet.LFuzzySet unitInterval V} (hν : IsLubczonokFuzzySubspace 𝕜 ν)
    {s : Finset ι} (hne : s.Nonempty) {u : ι → V}
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ν (u i) ≠ ν (u j)) :
    ν (∑ i ∈ s, u i) = s.inf' hne (fun i ↦ ν (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · have hdist_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ν (u i) ≠ ν (u j) :=
        fun i hi j hj hij ↦
          hdist i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      have ih_eq := ih hs hdist_s
      obtain ⟨j, hj, hmin_j⟩ := Finset.exists_mem_eq_inf' hs (fun i ↦ ν (u i))
      have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
      have hne_aj : ν (u a) ≠ ν (∑ i ∈ s, u i) := by
        rw [ih_eq, hmin_j]
        exact hdist a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) haj
      rw [Finset.sum_insert ha, apply_add_eq_min_of_ne hν hne_aj, ih_eq,
        Finset.inf'_insert hs]

/-- Finite linear combination formula (`Theorem 5.2` proof ingredient): if `e : ι → V` has
pairwise distinct membership grades `ν (e i)` and `c : ι → 𝕜` has nonempty support
`s = Finset.univ.filter (fun i ↦ c i ≠ 0)`, then
`ν (∑ i, c i • e i) = s.inf' hs (fun i ↦ ν (e i))`. -/
theorem apply_sum_smul_eq_inf_support {ι : Type*} [Fintype ι] [DecidableEq 𝕜]
    {ν : FuzzySet.LFuzzySet unitInterval V} (hν : IsLubczonokFuzzySubspace 𝕜 ν)
    {e : ι → V} (hdist : ∀ i j : ι, i ≠ j → ν (e i) ≠ ν (e j))
    {c : ι → 𝕜} (hs : (Finset.univ.filter (fun i ↦ c i ≠ 0)).Nonempty) :
    ν (∑ i : ι, c i • e i) =
      (Finset.univ.filter (fun i ↦ c i ≠ 0)).inf' hs (fun i ↦ ν (e i)) := by
  let supp := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hsum : (∑ i : ι, c i • e i) = ∑ i ∈ supp, c i • e i := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
    have hci : c i = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hci]
  rw [hsum]
  have hdist_supp : ∀ i ∈ supp, ∀ j ∈ supp, i ≠ j → ν (c i • e i) ≠ ν (c j • e j) := by
    intro i hi j hj hij
    have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [apply_smul_eq hν hci, apply_smul_eq hν hcj]
    exact hdist i j hij
  rw [apply_sum_eq_min_of_pairwise_ne hν hs hdist_supp]
  refine Finset.inf'_congr hs rfl fun i hi ↦ ?_
  exact apply_smul_eq hν (Finset.mem_filter.mp hi).2 (e i)

end IsLubczonokFuzzySubspace

namespace LubczonokFuzzyVectorSpace

/-- Maximality at zero for bundled `LubczonokFuzzyVectorSpace`: `E v ≤ E 0`. -/
lemma apply_le_zero (E : LubczonokFuzzyVectorSpace 𝕜 V) (v : V) : E v ≤ E 0 :=
  E.isLubczonokFuzzySubspace.apply_le_zero v

/-- Nonzero scalar invariance for bundled `LubczonokFuzzyVectorSpace`. -/
lemma apply_smul_eq (E : LubczonokFuzzyVectorSpace 𝕜 V) {a : 𝕜} (ha : a ≠ 0) (v : V) :
    E (a • v) = E v :=
  E.isLubczonokFuzzySubspace.apply_smul_eq ha v

/-- **Proposition 2.1** for bundled `LubczonokFuzzyVectorSpace`: if `E v ≠ E w`, then
`E (v + w) = min (E v) (E w)`. -/
theorem apply_add_eq_min_of_ne (E : LubczonokFuzzyVectorSpace 𝕜 V) {v w : V}
    (hne : E v ≠ E w) : E (v + w) = min (E v) (E w) :=
  E.isLubczonokFuzzySubspace.apply_add_eq_min_of_ne hne

/-- The level subspaces `E.levelSubspace α hα` are antitone in `α`. -/
theorem levelSubspace_antitone (E : LubczonokFuzzyVectorSpace 𝕜 V) {α₁ α₂ : unitInterval}
    (h₁ : α₁ ≤ E 0) (h₂ : α₂ ≤ E 0) (hle : α₁ ≤ α₂) :
    E.levelSubspace α₂ h₂ ≤ E.levelSubspace α₁ h₁ :=
  fun v hv ↦ by
    change α₁ ≤ E.toLFuzzySet v
    exact le_trans hle hv

/-- When `E 0 = 1`, the `(0, 1]`-indexed level subspaces form an `IsSubspaceFiltration`. -/
theorem isSubspaceFiltration_posLevelSubspace (E : LubczonokFuzzyVectorSpace 𝕜 V)
    (h0 : E 0 = 1) :
    IsSubspaceFiltration (fun α : Set.Ioc (0 : ℝ) 1 ↦
      E.posLevelSubspace α (le_trans unitInterval.le_one' h0.symm.le)) :=
  fun _ _ hle ↦
    E.levelSubspace_antitone
      (le_trans unitInterval.le_one' h0.symm.le)
      (le_trans unitInterval.le_one' h0.symm.le)
      (posUnitToUnit_strictMono.monotone hle)

end LubczonokFuzzyVectorSpace

end LubczonokTheory

section Filtrations

variable {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- For an antitone family `F : Set.Ioc (0 : ℝ) 1 → Submodule 𝕜 V`, an element belongs to
`⨆ α, F α` if and only if it belongs to `F α` for some `α ∈ (0, 1]`. -/
theorem mem_iSup_iff_exists_mem_of_antitone {F : Set.Ioc (0 : ℝ) 1 → Submodule 𝕜 V}
    (hF : IsSubspaceFiltration F) {v : V} :
    v ∈ (⨆ α : Set.Ioc (0 : ℝ) 1, F α) ↔ ∃ α : Set.Ioc (0 : ℝ) 1, v ∈ F α := by
  refine ⟨fun hv ↦ ?_, fun ⟨α, hα⟩ ↦ Submodule.mem_iSup_of_mem α hα⟩
  let U : Submodule 𝕜 V :=
    { carrier := ⋃ α : Set.Ioc (0 : ℝ) 1, (F α : Set V)
      zero_mem' := Set.mem_iUnion.mpr ⟨posUnitOne, (F posUnitOne).zero_mem⟩
      add_mem' := by
        rintro x y hx hy
        obtain ⟨α₁, hx₁⟩ := Set.mem_iUnion.mp hx
        obtain ⟨α₂, hy₂⟩ := Set.mem_iUnion.mp hy
        let α := min α₁ α₂
        refine Set.mem_iUnion.mpr ⟨α, (F α).add_mem ?_ ?_⟩
        · exact hF (min_le_left α₁ α₂) hx₁
        · exact hF (min_le_right α₁ α₂) hy₂
      smul_mem' := by
        rintro c x hx
        obtain ⟨α, hxα⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨α, (F α).smul_mem c hxα⟩ }
  have hle : (⨆ α : Set.Ioc (0 : ℝ) 1, F α) ≤ U :=
    iSup_le fun α _ h ↦ Set.mem_iUnion.mpr ⟨α, h⟩
  exact Set.mem_iUnion.mp (hle hv)

/-- An `IsSubspaceFiltration F` is exhaustive (`⨆ α, F α = ⊤`) if and only if the set-theoretic
union `⋃ α, (F α : Set V)` equals `Set.univ`. -/
theorem isExhaustiveSubspaceFiltration_iff_iUnion_eq_univ
    {F : Set.Ioc (0 : ℝ) 1 → Submodule 𝕜 V} :
    IsExhaustiveSubspaceFiltration F ↔
      IsSubspaceFiltration F ∧ (⋃ α : Set.Ioc (0 : ℝ) 1, (F α : Set V)) = Set.univ := by
  refine ⟨fun ⟨hF, htop⟩ ↦ ⟨hF, ?_⟩, fun ⟨hF, huniv⟩ ↦ ⟨hF, ?_⟩⟩
  · ext v
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion, SetLike.mem_coe]
    rw [← mem_iSup_iff_exists_mem_of_antitone hF, htop]
    exact Submodule.mem_top
  · rw [eq_top_iff]
    intro v _
    rw [mem_iSup_iff_exists_mem_of_antitone hF]
    have hv : v ∈ ⋃ α : Set.Ioc (0 : ℝ) 1, (F α : Set V) := by rw [huniv]; trivial
    exact Set.mem_iUnion.mp hv

end Filtrations

section Witnesses

/-- Auxiliary three-valued membership function on `EuclideanSpace ℝ (Fin 2)` used in
`witnessLubczonokFinTwo`. -/
noncomputable def witnessGradeFinTwo (v : EuclideanSpace ℝ (Fin 2)) : unitInterval :=
  by classical exact if v = 0 then 1
    else if v.ofLp 1 = 0 then ⟨4 / 5, by norm_num, by norm_num⟩
    else ⟨2 / 5, by norm_num, by norm_num⟩

/-- `witnessGradeFinTwo 0 = 1`. -/
lemma witnessGradeFinTwo_zero : witnessGradeFinTwo 0 = 1 := by
  classical simp [witnessGradeFinTwo]

/-- `witnessGradeFinTwo v = 4/5` on the punctured first coordinate axis. -/
lemma witnessGradeFinTwo_axis {v : EuclideanSpace ℝ (Fin 2)} (hv0 : v ≠ 0)
    (hv1 : v.ofLp 1 = 0) :
    witnessGradeFinTwo v = ⟨4 / 5, by norm_num, by norm_num⟩ := by
  classical simp [witnessGradeFinTwo, hv0, hv1]

/-- `witnessGradeFinTwo v = 2/5` off the first coordinate axis. -/
lemma witnessGradeFinTwo_off {v : EuclideanSpace ℝ (Fin 2)} (hv1 : v.ofLp 1 ≠ 0) :
    witnessGradeFinTwo v = ⟨2 / 5, by norm_num, by norm_num⟩ := by
  classical
  have hv0 : v ≠ 0 := fun h ↦ hv1 (by simp [h])
  simp [witnessGradeFinTwo, hv0, hv1]

/-- Concrete non-vacuity witness: a non-crisp Lubczonok fuzzy vector space on
`EuclideanSpace ℝ (Fin 2)` taking values `1` at `0`, `4/5` on the first coordinate axis, and
`2/5` outside it. -/
@[expose] noncomputable def witnessLubczonokFinTwo :
    LubczonokFuzzyVectorSpace ℝ (EuclideanSpace ℝ (Fin 2)) where
  toLFuzzySet := { memGrade := witnessGradeFinTwo }
  min_le_linearComb' a b x y := by
    dsimp only
    by_cases hcomb : a • x + b • y = 0
    · rw [hcomb, witnessGradeFinTwo_zero]
      exact unitInterval.le_one'
    · by_cases h1 : (a • x + b • y).ofLp 1 = 0
      · rw [witnessGradeFinTwo_axis hcomb h1]
        by_cases hx1 : x.ofLp 1 = 0
        · by_cases hy1 : y.ofLp 1 = 0
          · by_cases hx0 : x = 0
            · subst hx0
              have hy0 : y ≠ 0 := fun h ↦ hcomb (by simp [h])
              rw [witnessGradeFinTwo_axis hy0 hy1]
              exact min_le_right _ _
            · rw [witnessGradeFinTwo_axis hx0 hx1]
              exact min_le_left _ _
          · rw [witnessGradeFinTwo_off hy1]
            exact (min_le_right _ _).trans (by change (2 / 5 : ℝ) ≤ 4 / 5; norm_num)
        · rw [witnessGradeFinTwo_off hx1]
          exact (min_le_left _ _).trans (by change (2 / 5 : ℝ) ≤ 4 / 5; norm_num)
      · rw [witnessGradeFinTwo_off h1]
        by_cases hx1 : x.ofLp 1 = 0
        · have hy1 : y.ofLp 1 ≠ 0 := fun hy1 ↦ h1 (by simp [hx1, hy1])
          rw [witnessGradeFinTwo_off hy1]
          exact min_le_right _ _
        · rw [witnessGradeFinTwo_off hx1]
          exact min_le_left _ _

/-- Existence of a non-trivial Lubczonok fuzzy vector space on `EuclideanSpace ℝ (Fin 2)`
attaining three distinct grades `0 < 2/5 < 4/5 < 1`. -/
theorem exists_lubczonokFuzzyVectorSpace_finTwo :
    ∃ (E : LubczonokFuzzyVectorSpace ℝ (EuclideanSpace ℝ (Fin 2)))
      (v w : EuclideanSpace ℝ (Fin 2)),
      0 < E w ∧ E w < E v ∧ E v < E 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hv0 : v ≠ 0 := by
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp (0 : Fin 2)) h
    simp [v] at h0
  have hv1 : v.ofLp 1 = 0 := by simp [v]
  have hw1 : w.ofLp 1 ≠ 0 := by simp [w]
  refine ⟨witnessLubczonokFinTwo, v, w, ?_, ?_, ?_⟩
  · change (0 : ℝ) < (witnessGradeFinTwo w : ℝ)
    rw [witnessGradeFinTwo_off hw1]; norm_num
  · change (witnessGradeFinTwo w : ℝ) < (witnessGradeFinTwo v : ℝ)
    rw [witnessGradeFinTwo_off hw1, witnessGradeFinTwo_axis hv0 hv1]; norm_num
  · change (witnessGradeFinTwo v : ℝ) < (witnessGradeFinTwo 0 : ℝ)
    rw [witnessGradeFinTwo_axis hv0 hv1, witnessGradeFinTwo_zero]; norm_num

end Witnesses

end Papers.arxiv_2607_20563
