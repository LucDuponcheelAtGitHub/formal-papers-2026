module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan DeWolfe, Paweł Prałat, François
   Théberge, "A Pragmatic Method for Comparing Clusterings with Overlaps and Outliers",
   arXiv:2602.14855 (v2), https://arxiv.org/abs/2602.14855v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14855.Robustness

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Unguarded Robustness Formulations

Compiling counterexamples on genuine finite-set clusterings (`Clustering (Fin n)`) demonstrating
the exact necessity of the side conditions added to the robustness bounds in `Robustness.lean`:

1. **Removal asymmetry** (`errata_thm_robust_removal_asymmetry`): removing `x ∈ c` from `c ∈ C₁`
   without collision preserves `|C₁|` while leaving `gammaAdd C₁ C₂ c x = 0`, yet `|fStarWO C₁ C₂ -
   fStarWO (removeFromCluster C₁ c x hce) C₂|` remains bounded below by `1 / 140 - 7 / (2 * n)`
   as `n → ∞`, falsifying any `K * robustBound n ... (gammaAdd C₁ C₂ c x)` bound.
2. **Cluster merge under addition or removal** (`errata_lem_two_merge`, `errata_thm_robust_merge`,
   `errata_lem_two_remove_merge`, `errata_thm_robust_remove_merge`): adding `x ∉ c` to `c ∈ C₁`
   when `insert x c ∈ C₁`, or removing `x ∈ c` from `c ∈ C₁` when `c.erase x ∈ C₁`, merges two
   existing clusters, falsifying both the `O(1 / A)` bound on `asymWeightedFStar` and the
   `Gamma`-controlled `robustBound` when `|Ctilde| ≠ |C₁|`.
3. **Empty initial clustering in Lemma 4** (`lem_two_empty_counterexample`): when `C₁ = ∅`,
   `A = C₁.totalSize = 0` gives `1 / A = 0` under real division while creating `{x}` can shift
   `asymWeightedFStar` by `1`.

## Main declarations

- `Papers.arxiv_2602_14855.errata_thm_robust_removal_asymmetry`: removal asymmetry counterexample.
- `Papers.arxiv_2602_14855.errata_lem_two_merge`: cluster-merge counterexample under addition for
  $\hat{F}^*_w$.
- `Papers.arxiv_2602_14855.errata_thm_robust_merge`: cluster-merge counterexample under addition for
  $F^*_{wo}$.
- `Papers.arxiv_2602_14855.errata_lem_two_remove_merge`: cluster-merge counterexample under
  removal for $\hat{F}^*_w$.
- `Papers.arxiv_2602_14855.errata_thm_robust_remove_merge`: cluster-merge counterexample under
  removal for $F^*_{wo}$.
- `Papers.arxiv_2602_14855.lem_two_empty_counterexample`: empty-clustering ($A = 0$) necessity
  witness for Lemma 4.

## Source correspondence

- Section 4 (*Properties*, `main.tex` lines 209–234) and Appendix A (*Proof of Theorem 3*,
  `app:proof`, `main.tex` lines 363–532, `arXiv:2602.14855v2`): counterexamples to the unguarded
  formulations of `thm:robust` (`Theorem 3`) and `lem:two` (`Lemma 4`).

## Formalization notes

All declarations correspond directly to the boundary-condition clarifications documented in
`Papers/arxiv_2602_14855/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2602_14855

section RemovalAsymmetryConstruction

private abbrev RemObj (m : ℕ) := Fin 4 ⊕ (Fin m × Fin 4)

private def remTarget (m : ℕ) : Finset (RemObj m) := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3}

private def remTargetErased (m : ℕ) : Finset (RemObj m) := {Sum.inl 0, Sum.inl 1, Sum.inl 2}

private def remD {m : ℕ} (k : Fin m) : Finset (RemObj m) :=
  {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr (k, 0), Sum.inr (k, 2), Sum.inr (k, 3)}

private def remE {m : ℕ} (k : Fin m) : Finset (RemObj m) :=
  {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr (k, 0), Sum.inr (k, 1)}

private lemma remTarget_erase_eq (m : ℕ) : (remTarget m).erase (Sum.inl 3) = remTargetErased m := by
  ext y; simp only [Finset.mem_erase, remTarget, remTargetErased, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp_all,
    fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩

private def remC₁ (m : ℕ) : Clustering (RemObj m) where
  clusters := insert (remTarget m) (Finset.univ.image remD)
  nonempty_mem _ hd := (Finset.mem_insert.mp hd).elim
    (fun h ↦ h ▸ ⟨Sum.inl 0, by simp [remTarget]⟩)
    (fun hd' ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp hd'; hk ▸ ⟨Sum.inl 0, by simp [remD]⟩)

private def remC₂ (m : ℕ) : Clustering (RemObj m) where
  clusters := Finset.univ.image remE
  nonempty_mem _ hd :=
    let ⟨k, _, hk⟩ := Finset.mem_image.mp hd; hk ▸ ⟨Sum.inl 0, by simp [remE]⟩

private lemma remTargetErased_notMem_remC₁ (m : ℕ) : remTargetErased m ∉ remC₁ m := by
  simp only [Clustering.mem_iff, remC₁, Finset.mem_insert, Finset.mem_image]
  rintro (h | ⟨k, _, h⟩) <;> have hc := congrArg Finset.card h <;>
    simp [remTargetErased, remTarget, remD] at hc

private lemma fStar_remE_remTarget {m : ℕ} (k : Fin m) : fStar (remE k) (remTarget m) = 1 / 2 := by
  rw [fStar_def,
    show remE k ∩ remTarget m = {Sum.inl 0, Sum.inl 1, Sum.inl 2} by
      ext (a | ⟨j, b⟩)
      · fin_cases a <;> simp [remE, remTarget]
      · fin_cases b <;> simp [remE, remTarget],
    show remE k ∪ remTarget m =
      {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr (k, 0), Sum.inr (k, 1)} by
      ext y; simp only [Finset.mem_union, remE, remTarget, Finset.mem_insert,
        Finset.mem_singleton]; tauto]
  simp; norm_num

private lemma fStar_remE_remD_self {m : ℕ} (k : Fin m) : fStar (remE k) (remD k) = 4 / 7 := by
  rw [fStar_def,
    show remE k ∩ remD k = {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr (k, 0)} by
      ext (a | ⟨j, b⟩)
      · fin_cases a <;> simp [remE, remD]
      · by_cases hj : j = k <;> fin_cases b <;> simp [remE, remD, hj],
    show remE k ∪ remD k = {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr (k, 0),
      Sum.inr (k, 1), Sum.inr (k, 2), Sum.inr (k, 3)} by
      ext y; simp only [Finset.mem_union, remE, remD, Finset.mem_insert,
        Finset.mem_singleton]; tauto]
  simp

private lemma fStar_remE_remD_ne {m : ℕ} {k j : Fin m} (hkj : k ≠ j) :
    fStar (remE k) (remD j) = 3 / 8 := by
  rw [fStar_def,
    show remE k ∩ remD j = {Sum.inl 0, Sum.inl 1, Sum.inl 2} by
      ext (a | ⟨l, b⟩)
      · fin_cases a <;> simp [remE, remD]
      · by_cases hlk : l = k
        · subst hlk; fin_cases b <;> simp [remE, remD, hkj]
        · fin_cases b <;> simp [remE, remD, hlk],
    show remE k ∪ remD j = {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr (k, 0),
      Sum.inr (k, 1), Sum.inr (j, 0), Sum.inr (j, 2), Sum.inr (j, 3)} by
      ext y; simp only [Finset.mem_union, remE, remD, Finset.mem_insert,
        Finset.mem_singleton]; tauto]
  simp [hkj]

private lemma fStar_remE_remTargetErased {m : ℕ} (k : Fin m) :
    fStar (remE k) (remTargetErased m) = 3 / 5 := by
  rw [fStar_def,
    show remE k ∩ remTargetErased m = {Sum.inl 0, Sum.inl 1, Sum.inl 2} by
      ext (a | ⟨j, b⟩)
      · fin_cases a <;> simp [remE, remTargetErased]
      · fin_cases b <;> simp [remE, remTargetErased],
    show remE k ∪ remTargetErased m = remE k by
      ext y; simp only [Finset.mem_union, remE, remTargetErased, Finset.mem_insert,
        Finset.mem_singleton]; tauto]
  simp [remE]

private lemma clusterMatchScore_remE_remC₁ {m : ℕ} (k : Fin m) :
    clusterMatchScore (remE k) (remC₁ m) = 4 / 7 := by
  apply le_antisymm
  · refine (clusterMatchScore_le_iff (by norm_num)).mpr fun d hd ↦ ?_
    simp only [Clustering.mem_iff, remC₁, Finset.mem_insert, Finset.mem_image] at hd
    rcases hd with rfl | ⟨j, _, rfl⟩
    · rw [fStar_remE_remTarget]; norm_num
    · by_cases hkj : k = j
      · subst hkj; rw [fStar_remE_remD_self]
      · rw [fStar_remE_remD_ne hkj]; norm_num
  · rw [← fStar_remE_remD_self k]
    exact fStar_le_clusterMatchScore (by simp [Clustering.mem_iff, remC₁])

private lemma clusterMatchScore_remE_removed {m : ℕ} (k : Fin m)
    (hce : ((remTarget m).erase (Sum.inl 3)).Nonempty) :
    clusterMatchScore (remE k) (removeFromCluster (remC₁ m) (remTarget m) (Sum.inl 3) hce) =
      3 / 5 := by
  apply le_antisymm
  · refine (clusterMatchScore_le_iff (by norm_num)).mpr fun d hd ↦ ?_
    rcases (mem_removeFromCluster_iff hce).mp hd with rfl | ⟨_, hd1⟩
    · rw [remTarget_erase_eq, fStar_remE_remTargetErased]
    · simp only [Clustering.mem_iff, remC₁, Finset.mem_insert, Finset.mem_image] at hd1
      rcases hd1 with rfl | ⟨j, _, rfl⟩
      · rw [fStar_remE_remTarget]; norm_num
      · by_cases hkj : k = j
        · subst hkj; rw [fStar_remE_remD_self]; norm_num
        · rw [fStar_remE_remD_ne hkj]; norm_num
  · rw [← fStar_remE_remTargetErased k, ← remTarget_erase_eq]
    exact fStar_le_clusterMatchScore ((mem_removeFromCluster_iff hce).mpr (Or.inl rfl))

private lemma asymWeightedFStar_remC₂_const {m : ℕ} (hm : 0 < m)
    (C : Clustering (RemObj m)) (q : ℝ) (hq : ∀ k : Fin m, clusterMatchScore (remE k) C = q) :
    asymWeightedFStar (remC₂ m) C = q := by
  have hne : (remC₂ m).clusters.Nonempty := ⟨remE ⟨0, hm⟩, by simp [remC₂]⟩
  rw [asymWeightedFStar_def]
  have ht : ∀ d ∈ (remC₂ m).clusters, ((d.card : ℝ) / ((remC₂ m).totalSize : ℝ)) *
      clusterMatchScore d C = ((d.card : ℝ) / ((remC₂ m).totalSize : ℝ)) * q := fun d hd ↦ by
    simp only [remC₂, Finset.mem_image] at hd; rcases hd with ⟨k, _, rfl⟩; rw [hq k]
  rw [Finset.sum_congr rfl ht, ← Finset.sum_mul, sum_card_div_totalSize hne, one_mul]

private lemma card_covered_remC₂ {m : ℕ} (hm : 0 < m) : 2 * m + 2 ≤ (remC₂ m).covered.card := by
  set S : Finset (RemObj m) :=
    (Finset.univ : Finset (Fin m)).biUnion (fun k ↦ {Sum.inr (k, 0), Sum.inr (k, 1)})
  have hsub : S ⊆ (remC₂ m).covered := fun y hy ↦ by
    rcases Finset.mem_biUnion.mp hy with ⟨k, _, hyk⟩
    refine Clustering.mem_covered_iff.mpr ⟨remE k, by simp [Clustering.mem_iff, remC₂], ?_⟩
    rcases Finset.mem_insert.mp hyk with rfl | hyk'
    · simp [remE]
    · simp [remE, Finset.mem_singleton.mp hyk']
  have hcardS : S.card = 2 * m := by
    rw [Finset.card_biUnion]
    · simp [Finset.sum_const, mul_comm]
    · intro k₁ _ k₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro y hy₁ hy₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
      rcases hy₁ with rfl | rfl <;> rcases hy₂ with h | h <;>
        exact hne (Prod.ext_iff.mp (Sum.inr.inj h)).1
  have h01 : insert (Sum.inl 0) (insert (Sum.inl 1) S) ⊆ (remC₂ m).covered := by
    intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact Clustering.mem_covered_iff.mpr ⟨remE ⟨0, hm⟩, by simp [Clustering.mem_iff, remC₂],
        by simp [remE]⟩
    · rcases Finset.mem_insert.mp hy1 with rfl | hyS
      · exact Clustering.mem_covered_iff.mpr ⟨remE ⟨0, hm⟩, by simp [Clustering.mem_iff, remC₂],
          by simp [remE]⟩
      · exact hsub hyS
  have hc : (insert (Sum.inl 0) (insert (Sum.inl 1) S)).card = 2 * m + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [S]), Finset.card_insert_of_notMem (by simp [S]),
      hcardS]
  exact hc ▸ Finset.card_le_card h01

private lemma remObj_fStarWO_lower {m : ℕ} (hm : 0 < m) :
    1 / 140 - 7 / (2 * (Fintype.card (RemObj m) : ℝ)) ≤
      |fStarWO (remC₁ m) (remC₂ m) -
        fStarWO (removeFromCluster (remC₁ m) (remTarget m) (Sum.inl 3) (by
          rw [remTarget_erase_eq]; exact ⟨Sum.inl 0, by simp [remTargetErased]⟩)) (remC₂ m)| := by
  have hce0 : ((remTarget m).erase (Sum.inl 3)).Nonempty := by
    rw [remTarget_erase_eq]; exact ⟨Sum.inl 0, by simp [remTargetErased]⟩
  set Ctilde0 := removeFromCluster (remC₁ m) (remTarget m) (Sum.inl 3) hce0
  have hc0 : remTarget m ∈ remC₁ m := by simp [Clustering.mem_iff, remC₁]
  have hx0 : (Sum.inl 3 : RemObj m) ∈ remTarget m := by simp [remTarget]
  have hrem0 : (remTarget m).erase (Sum.inl 3) ∉ remC₁ m :=
    (remTarget_erase_eq m).symm ▸ remTargetErased_notMem_remC₁ m
  have heq_add : addToCluster Ctilde0 ((remTarget m).erase (Sum.inl 3)) (Sum.inl 3) = remC₁ m :=
    addToCluster_removeFromCluster hc0 hx0 hce0 hrem0
  have hc'0 : (remTarget m).erase (Sum.inl 3) ∈ Ctilde0 :=
    (mem_removeFromCluster_iff hce0).mpr (Or.inl rfl)
  have hx'0 : (Sum.inl 3 : RemObj m) ∉ (remTarget m).erase (Sum.inl 3) :=
    Finset.notMem_erase _ _
  have hins'0 : insert (Sum.inl 3) ((remTarget m).erase (Sum.inl 3)) ∉ Ctilde0 := by
    rw [Finset.insert_erase hx0, mem_removeFromCluster_iff hce0]
    exact fun h ↦ h.elim (fun h1 ↦ Finset.notMem_erase (Sum.inl 3) (remTarget m) (h1 ▸ hx0))
      (fun ⟨hne, _⟩ ↦ hne rfl)
  have hout0 : (remC₁ m).outliers = Ctilde0.outliers.erase (Sum.inl 3) := by
    have ho := outliers_addToCluster (C := Ctilde0) hc'0 (x := Sum.inl 3); rwa [heq_add] at ho
  have hN_eq : (Fintype.card (RemObj m) : ℝ) = 4 * (m : ℝ) + 4 := by simp [RemObj]; ring
  have hN_pos : (0 : ℝ) < (Fintype.card (RemObj m) : ℝ) := by
    linarith [show (0 : ℝ) < (m : ℝ) from Nat.cast_pos.mpr hm]
  have hb_dir1 : |asymFStarWO Ctilde0 (remC₂ m) - asymFStarWO (remC₁ m) (remC₂ m)| ≤
      6 / (Fintype.card (RemObj m) : ℝ) := by
    have hb := abs_asymFStarWO_sub_addToCluster_le Ctilde0 (remC₂ m) hc'0 hx'0 hins'0
    rwa [heq_add] at hb
  have hout_dir2 : ((remC₂ m).outliers.card : ℝ) / (Fintype.card (RemObj m) : ℝ) *
      |fStar (remC₂ m).outliers Ctilde0.outliers -
        fStar (remC₂ m).outliers (remC₁ m).outliers| ≤ 1 / (Fintype.card (RemObj m) : ℝ) := by
    by_cases hO₂ : (remC₂ m).outliers.Nonempty
    · have hxOt : (Sum.inl 3 : RemObj m) ∈ Ctilde0.outliers := by
        rw [Clustering.mem_outliers_iff]; intro d hd
        rcases (mem_removeFromCluster_iff hce0).mp hd with rfl | ⟨hne, hd1⟩
        · rw [remTarget_erase_eq]; simp [remTargetErased]
        · simp only [Clustering.mem_iff, remC₁, Finset.mem_insert, Finset.mem_image] at hd1
          rcases hd1 with rfl | ⟨k, _, rfl⟩
          · exact (hne rfl).elim
          · simp [remD]
      have hf : |fStar (remC₂ m).outliers Ctilde0.outliers -
          fStar (remC₂ m).outliers (remC₁ m).outliers| ≤ 1 / ((remC₂ m).outliers.card : ℝ) := by
        rw [fStar_comm (remC₂ m).outliers Ctilde0.outliers,
          fStar_comm (remC₂ m).outliers (remC₁ m).outliers,
          show Ctilde0.outliers = insert (Sum.inl 3) (remC₁ m).outliers by
            rw [hout0, Finset.insert_erase hxOt], abs_sub_comm]
        exact abs_fStar_sub_fStar_insert_le_right (hout0 ▸ Finset.notMem_erase _ _) hO₂
      have hO₂_pos : (0 : ℝ) < ((remC₂ m).outliers.card : ℝ) := Nat.cast_pos.mpr hO₂.card_pos
      calc _ ≤ ((remC₂ m).outliers.card : ℝ) / (Fintype.card (RemObj m) : ℝ) *
              (1 / ((remC₂ m).outliers.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hf (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        _ = 1 / (Fintype.card (RemObj m) : ℝ) := by field_simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hO₂
      rw [hO₂, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
      exact div_nonneg zero_le_one hN_pos.le
  have hcov_half : (1 / 2 : ℝ) ≤
      ((Finset.univ \ (remC₂ m).outliers).card : ℝ) / (Fintype.card (RemObj m) : ℝ) := by
    rw [Clustering.univ_sdiff_outliers, le_div_iff₀ hN_pos, hN_eq]
    linarith [show (2 * (m : ℝ) + 2) ≤ ((remC₂ m).covered.card : ℝ) by
      exact_mod_cast card_covered_remC₂ hm]
  have haw_diff : |asymWeightedFStar (remC₂ m) (remC₁ m) -
      asymWeightedFStar (remC₂ m) Ctilde0| = 1 / 35 := by
    rw [asymWeightedFStar_remC₂_const hm (remC₁ m) (4 / 7) clusterMatchScore_remE_remC₁,
      asymWeightedFStar_remC₂_const hm Ctilde0 (3 / 5)
        (fun k ↦ clusterMatchScore_remE_removed k hce0)]
    norm_num
  have hb_dir2 : 1 / 70 - 1 / (Fintype.card (RemObj m) : ℝ) ≤
      |asymFStarWO (remC₂ m) (remC₁ m) - asymFStarWO (remC₂ m) Ctilde0| := by
    have hrev := abs_sub_abs_le_abs_sub
      (((Finset.univ \ (remC₂ m).outliers).card : ℝ) / (Fintype.card (RemObj m) : ℝ) *
        (asymWeightedFStar (remC₂ m) (remC₁ m) - asymWeightedFStar (remC₂ m) Ctilde0))
      (((remC₂ m).outliers.card : ℝ) / (Fintype.card (RemObj m) : ℝ) *
        (fStar (remC₂ m).outliers Ctilde0.outliers - fStar (remC₂ m).outliers (remC₁ m).outliers))
    rw [show ((Finset.univ \ (remC₂ m).outliers).card : ℝ) / (Fintype.card (RemObj m) : ℝ) *
        (asymWeightedFStar (remC₂ m) (remC₁ m) - asymWeightedFStar (remC₂ m) Ctilde0) -
        ((remC₂ m).outliers.card : ℝ) / (Fintype.card (RemObj m) : ℝ) *
          (fStar (remC₂ m).outliers Ctilde0.outliers -
            fStar (remC₂ m).outliers (remC₁ m).outliers) =
        asymFStarWO (remC₂ m) (remC₁ m) - asymFStarWO (remC₂ m) Ctilde0 by
        rw [asymFStarWO_def, asymFStarWO_def]; ring,
      abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le),
      abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le)] at hrev
    have hlow : 1 / 70 ≤ ((Finset.univ \ (remC₂ m).outliers).card : ℝ) /
        (Fintype.card (RemObj m) : ℝ) *
        |asymWeightedFStar (remC₂ m) (remC₁ m) - asymWeightedFStar (remC₂ m) Ctilde0| := by
      rw [haw_diff]; linarith
    linarith
  have hrev := abs_sub_abs_le_abs_sub
    ((1 / 2 : ℝ) * (asymFStarWO (remC₂ m) (remC₁ m) - asymFStarWO (remC₂ m) Ctilde0))
    ((1 / 2 : ℝ) * (asymFStarWO Ctilde0 (remC₂ m) - asymFStarWO (remC₁ m) (remC₂ m)))
  rw [show (1 / 2 : ℝ) * (asymFStarWO (remC₂ m) (remC₁ m) - asymFStarWO (remC₂ m) Ctilde0) -
      (1 / 2 : ℝ) * (asymFStarWO Ctilde0 (remC₂ m) - asymFStarWO (remC₁ m) (remC₂ m)) =
      fStarWO (remC₁ m) (remC₂ m) - fStarWO Ctilde0 (remC₂ m) by
      rw [fStarWO_def, fStarWO_def]; ring,
    abs_mul, abs_mul, abs_of_nonneg (by norm_num)] at hrev
  rw [show 1 / 140 - 7 / (2 * (Fintype.card (RemObj m) : ℝ)) =
    (1 / 2 : ℝ) * (1 / 70 - 1 / (Fintype.card (RemObj m) : ℝ)) -
      (1 / 2 : ℝ) * (6 / (Fintype.card (RemObj m) : ℝ)) by ring]
  linarith

end RemovalAsymmetryConstruction

/-- Counterexample showing that the unguarded removal statement in the original theorem fails
when using `gammaAdd` (evaluated before removal) instead of `gammaRemove`, even though
`|(removeFromCluster C₁ c x hce).clusters| = |C₁.clusters|` and `0 < C₂.totalSize`. -/
theorem errata_thm_robust_removal_asymmetry :
    ∀ K : ℝ, ∃ n : ℕ, ∃ _ : NeZero n, ∃ C₁ C₂ : Clustering (Fin n),
      ∃ c ∈ C₁, ∃ x ∈ c, ∃ hce : (c.erase x).Nonempty,
        c.erase x ∉ C₁ ∧ (removeFromCluster C₁ c x hce).clusters.card = C₁.clusters.card ∧
        0 < C₂.totalSize ∧ gammaAdd C₁ C₂ c x = 0 ∧
        K * robustBound n (Finset.univ \ C₂.outliers).card C₂.totalSize (gammaAdd C₁ C₂ c x) <
          |fStarWO C₁ C₂ - fStarWO (removeFromCluster C₁ c x hce) C₂| := by
  intro K; obtain ⟨m₀, hm₀⟩ := exists_nat_gt (35 * (max K 0 + 4)); set m : ℕ := m₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos m₀
  have hm_gt : 35 * (max K 0 + 4) < (m : ℝ) := by
    have : (m₀ : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self m₀
    linarith
  set n : ℕ := 4 * m + 4; have : NeZero n := ⟨by omega⟩
  have hcardX : Fintype.card (RemObj m) = n := by simp [RemObj, n]; ring
  let e : RemObj m ≃ Fin n := Fintype.equivFinOfCardEq hcardX
  let f : RemObj m ↪ Fin n := e.toEmbedding
  have hce0 : ((remTarget m).erase (Sum.inl 3)).Nonempty := by
    rw [remTarget_erase_eq]; exact ⟨Sum.inl 0, by simp [remTargetErased]⟩
  let C₁ := (remC₁ m).map f; let C₂ := (remC₂ m).map f
  let c := (remTarget m).map f; let x := f (Sum.inl 3)
  have hc : c ∈ C₁ := Clustering.mem_map_iff.mpr ⟨remTarget m, by simp [Clustering.mem_iff, remC₁],
    rfl⟩
  have hx : x ∈ c := Finset.mem_map_of_mem f (by simp [remTarget])
  have hce : (c.erase x).Nonempty := by
    rw [← Finset.map_erase]
    exact ⟨f (Sum.inl 0), Finset.mem_map.mpr ⟨Sum.inl 0, by simp [remTarget], rfl⟩⟩
  have hrem : c.erase x ∉ C₁ := by
    rw [← Finset.map_erase, Clustering.mem_map_iff]; rintro ⟨d, hd, heqd⟩
    have hrem0 : (remTarget m).erase (Sum.inl 3) ∉ remC₁ m :=
      (remTarget_erase_eq m).symm ▸ remTargetErased_notMem_remC₁ m
    exact hrem0 ((Finset.map_injective f heqd) ▸ hd)
  have hcard_eq : (removeFromCluster C₁ c x hce).clusters.card = C₁.clusters.card :=
    card_clusters_removeFromCluster hc hce hrem
  have hts2 : 0 < C₂.totalSize := by
    rw [Clustering.totalSize_map]
    exact (remC₂ m).totalSize_pos_iff.mpr ⟨remE ⟨0, hm_pos⟩, by simp [remC₂]⟩
  have hgamma : gammaAdd C₁ C₂ c x = 0 := by
    rw [gammaAdd_map, gammaAdd_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd; simp only [remC₂, Finset.mem_image] at hd
    rcases hd with ⟨k, _, rfl⟩; push Not
    exact ⟨by rw [fStar_remE_remTarget, clusterMatchScore_remE_remC₁]; norm_num, by simp [remE]⟩
  have hCtilde : removeFromCluster C₁ c x hce =
      (removeFromCluster (remC₁ m) (remTarget m) (Sum.inl 3) hce0).map f :=
    (removeFromCluster_map f (remC₁ m) (remTarget m) (Sum.inl 3) hce0 hce).symm
  have hfwo_low := remObj_fStarWO_lower hm_pos; rw [hcardX] at hfwo_low
  refine ⟨n, inferInstance, C₁, C₂, c, hc, x, hx, hce, hrem, hcard_eq, hts2, hgamma, ?_⟩
  rw [fStarWO_map_equiv e (remC₁ m) (remC₂ m), hCtilde,
    fStarWO_map_equiv e _ (remC₂ m), hgamma]
  simp only [robustBound_def, Nat.cast_zero, mul_zero, zero_div, max_eq_left zero_le_one, mul_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hlt : K * (1 / (n : ℝ)) < 1 / 140 - 7 / (2 * (n : ℝ)) := by
    rw [← sub_pos, show 1 / 140 - 7 / (2 * (n : ℝ)) - K * (1 / (n : ℝ)) =
      ((n : ℝ) / 140 - (K + 7 / 2)) / (n : ℝ) by field_simp; ring]
    have hn_eq : (n : ℝ) = 4 * (m : ℝ) + 4 := by exact_mod_cast rfl
    have hK : K ≤ max K 0 := le_max_left K 0
    exact div_pos (by linarith) hn_pos
  exact lt_of_lt_of_le hlt hfwo_low

section MergeConstruction

private def mergeSmallEmb (m : ℕ) : Fin m ↪ Fin (2 * m + 1) :=
  ⟨fun i ↦ ⟨i.val, by have hi := i.isLt; omega⟩,
   fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; exact hv)⟩

private def mergeOtherEmb (m : ℕ) : Fin m ↪ Fin (2 * m + 1) :=
  ⟨fun i ↦ ⟨m + 1 + i.val, by have hi := i.isLt; omega⟩,
   fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩

private lemma mergeSmallEmb_val {m : ℕ} (i : Fin m) : (mergeSmallEmb m i).val = i.val := rfl

private lemma mergeOtherEmb_val {m : ℕ} (i : Fin m) :
    (mergeOtherEmb m i).val = m + 1 + i.val := rfl

private def mergeSmall (m : ℕ) : Finset (Fin (2 * m + 1)) :=
  (Finset.univ : Finset (Fin m)).map (mergeSmallEmb m)

private def mergeOther (m : ℕ) : Finset (Fin (2 * m + 1)) :=
  (Finset.univ : Finset (Fin m)).map (mergeOtherEmb m)

private def mergeX (m : ℕ) : Fin (2 * m + 1) := ⟨m, by omega⟩

private def mergeBig (m : ℕ) : Finset (Fin (2 * m + 1)) := insert (mergeX m) (mergeSmall m)

private lemma mergeX_notMem_mergeSmall (m : ℕ) : mergeX m ∉ mergeSmall m := by
  rw [mergeSmall, Finset.mem_map]; rintro ⟨a, _, ha⟩
  have hv := congrArg Fin.val ha; rw [mergeSmallEmb_val] at hv; simp [mergeX] at hv; omega

private lemma mergeX_notMem_mergeOther (m : ℕ) : mergeX m ∉ mergeOther m := by
  rw [mergeOther, Finset.mem_map]; rintro ⟨a, _, ha⟩
  have hv := congrArg Fin.val ha; rw [mergeOtherEmb_val] at hv; simp [mergeX] at hv; omega

private lemma card_mergeSmall (m : ℕ) : (mergeSmall m).card = m := by simp [mergeSmall]

private lemma card_mergeOther (m : ℕ) : (mergeOther m).card = m := by simp [mergeOther]

private lemma card_mergeBig (m : ℕ) : (mergeBig m).card = m + 1 := by
  rw [mergeBig, Finset.card_insert_of_notMem (mergeX_notMem_mergeSmall m), card_mergeSmall]

private lemma mergeSmall_lt {m : ℕ} {i : Fin (2 * m + 1)} (hi : i ∈ mergeSmall m) : i.val < m := by
  rw [mergeSmall, Finset.mem_map] at hi; rcases hi with ⟨a, _, rfl⟩; exact a.isLt

private lemma mergeOther_gt {m : ℕ} {i : Fin (2 * m + 1)} (hi : i ∈ mergeOther m) : m < i.val := by
  rw [mergeOther, Finset.mem_map] at hi; rcases hi with ⟨a, _, rfl⟩; rw [mergeOtherEmb_val]; omega

private lemma mergeBig_le {m : ℕ} {i : Fin (2 * m + 1)} (hi : i ∈ mergeBig m) : i.val ≤ m := by
  rcases Finset.mem_insert.mp hi with rfl | hi'; · simp [mergeX]
  · exact (mergeSmall_lt hi').le

private lemma mergeSmall_ne_mergeBig (m : ℕ) : mergeSmall m ≠ mergeBig m := by
  intro h; have hc := congrArg Finset.card h; rw [card_mergeSmall, card_mergeBig] at hc; omega

private lemma mergeSmall_ne_mergeOther {m : ℕ} (hm : 0 < m) : mergeSmall m ≠ mergeOther m := by
  intro h; have hx : mergeSmallEmb m ⟨0, hm⟩ ∈ mergeSmall m :=
    Finset.mem_map.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩
  rw [h] at hx; have := mergeSmall_lt (Finset.mem_map.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩)
  have := mergeOther_gt hx; omega

private lemma mergeBig_ne_mergeOther (m : ℕ) : mergeBig m ≠ mergeOther m := by
  intro h; have hc := congrArg Finset.card h; rw [card_mergeBig, card_mergeOther] at hc; omega

private lemma mergeOther_nonempty {m : ℕ} (hm : 0 < m) : (mergeOther m).Nonempty :=
  ⟨mergeOtherEmb m ⟨0, hm⟩, Finset.mem_map.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩

private def mergeC₁ {m : ℕ} (hm : 0 < m) : Clustering (Fin (2 * m + 1)) where
  clusters := {mergeSmall m, mergeBig m, mergeOther m}
  nonempty_mem _ hd := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨mergeSmallEmb m ⟨0, hm⟩, Finset.mem_map.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
    · exact ⟨mergeX m, Finset.mem_insert_self _ _⟩
    · exact mergeOther_nonempty hm

private def mergeC₂ {m : ℕ} (hm : 0 < m) : Clustering (Fin (2 * m + 1)) where
  clusters := {mergeOther m}
  nonempty_mem _ hd := (Finset.mem_singleton.mp hd) ▸ mergeOther_nonempty hm

private lemma merge_clusters_tilde {m : ℕ} (hm : 0 < m) :
    (addToCluster (mergeC₁ hm) (mergeSmall m) (mergeX m)).clusters =
      {mergeBig m, mergeOther m} := by
  ext d; simp only [← Clustering.mem_iff, mem_addToCluster_iff]; rw [← mergeBig]
  simp only [Clustering.mem_iff, mergeC₁, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim Or.inl (fun ⟨hne, h1⟩ ↦ h1.elim (absurd · hne) (·.elim Or.inl Or.inr)),
    fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr ⟨h2 ▸ (mergeSmall_ne_mergeOther hm).symm,
      Or.inr (Or.inr h2)⟩)⟩

private lemma merge_outliers_C₁ {m : ℕ} (hm : 0 < m) : (mergeC₁ hm).outliers = ∅ := by
  ext i; simp only [Clustering.mem_outliers_iff, Clustering.mem_iff, mergeC₁, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty, iff_false, not_forall, not_not]
  by_cases hi1 : i.val < m
  · exact ⟨mergeBig m, Or.inr (Or.inl rfl), Finset.mem_insert_of_mem
      (Finset.mem_map.mpr ⟨⟨i.val, hi1⟩, Finset.mem_univ _, Fin.ext rfl⟩)⟩
  · by_cases hi2 : i.val = m
    · exact ⟨mergeBig m, Or.inr (Or.inl rfl),
        (Fin.ext hi2 : i = mergeX m) ▸ Finset.mem_insert_self (mergeX m) (mergeSmall m)⟩
    · exact ⟨mergeOther m, Or.inr (Or.inr rfl), Finset.mem_map.mpr ⟨⟨i.val - (m + 1), by omega⟩,
        Finset.mem_univ _, Fin.ext (by rw [mergeOtherEmb_val]; dsimp; omega)⟩⟩

private lemma merge_diff_asymWeighted_low {m : ℕ} (hm : 0 < m) :
    (1 / 12 : ℝ) ≤ |asymWeightedFStar (mergeC₁ hm) (mergeC₂ hm) -
      asymWeightedFStar (addToCluster (mergeC₁ hm) (mergeSmall m) (mergeX m)) (mergeC₂ hm)| := by
  have hs0 : fStar (mergeSmall m) (mergeOther m) = 0 := by
    rw [fStar_eq_zero_iff, Finset.disjoint_left]; intro i h1 h2
    have := mergeSmall_lt h1; have := mergeOther_gt h2; omega
  have hb0 : fStar (mergeBig m) (mergeOther m) = 0 := by
    rw [fStar_eq_zero_iff, Finset.disjoint_left]; intro i h1 h2
    have := mergeBig_le h1; have := mergeOther_gt h2; omega
  have h1 : mergeSmall m ∉ ({mergeBig m, mergeOther m} : Finset _) := by
    simp [mergeSmall_ne_mergeBig, mergeSmall_ne_mergeOther hm]
  have h2 : mergeBig m ∉ ({mergeOther m} : Finset _) := by simp [mergeBig_ne_mergeOther]
  have hts1 : (mergeC₁ hm).totalSize = 3 * m + 1 := by
    rw [Clustering.totalSize_def]
    change (({mergeSmall m, mergeBig m, mergeOther m} : Finset _).sum Finset.card) = _
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      card_mergeSmall, card_mergeBig, card_mergeOther]; ring
  have hts2 : (addToCluster (mergeC₁ hm) (mergeSmall m) (mergeX m)).totalSize = 2 * m + 1 := by
    rw [Clustering.totalSize_def, merge_clusters_tilde hm, Finset.sum_insert h2,
      Finset.sum_singleton, card_mergeBig, card_mergeOther]; ring
  have hcms_o : clusterMatchScore (mergeOther m) (mergeC₂ hm) = 1 :=
    clusterMatchScore_eq_one_iff.mpr ⟨mergeOther_nonempty hm, by simp [Clustering.mem_iff, mergeC₂]⟩
  have haw1 : asymWeightedFStar (mergeC₁ hm) (mergeC₂ hm) = (m : ℝ) / (3 * (m : ℝ) + 1) := by
    rw [asymWeightedFStar_def, hts1]
    change (({mergeSmall m, mergeBig m, mergeOther m} : Finset _).sum _) = _
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      show clusterMatchScore (mergeSmall m) (mergeC₂ hm) = 0 by
        rw [clusterMatchScore_def]; split_ifs <;> simp [mergeC₂, hs0],
      show clusterMatchScore (mergeBig m) (mergeC₂ hm) = 0 by
        rw [clusterMatchScore_def]; split_ifs <;> simp [mergeC₂, hb0],
      hcms_o, card_mergeOther]; push_cast; ring
  have haw2 : asymWeightedFStar (addToCluster (mergeC₁ hm) (mergeSmall m) (mergeX m))
      (mergeC₂ hm) = (m : ℝ) / (2 * (m : ℝ) + 1) := by
    rw [asymWeightedFStar_def, hts2, merge_clusters_tilde hm, Finset.sum_insert h2,
      Finset.sum_singleton,
      show clusterMatchScore (mergeBig m) (mergeC₂ hm) = 0 by
        rw [clusterMatchScore_def]; split_ifs <;> simp [mergeC₂, hb0],
      hcms_o, card_mergeOther]; push_cast; ring
  rw [haw1, haw2, abs_sub_comm]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (2 * (m : ℝ) + 1) * (3 * (m : ℝ) + 1) := by positivity
  rw [show (m : ℝ) / (2 * (m : ℝ) + 1) - (m : ℝ) / (3 * (m : ℝ) + 1) =
    (m : ℝ) ^ 2 / ((2 * (m : ℝ) + 1) * (3 * (m : ℝ) + 1)) by field_simp; ring,
    abs_of_nonneg (by positivity), le_div_iff₀ hpos]; nlinarith

private lemma exists_merge_param (K : ℝ) : ∃ m : ℕ, 0 < m ∧ 12 * max K 0 < (m : ℝ) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (12 * max K 0)
  exact ⟨m₀ + 1, Nat.succ_pos m₀, lt_trans hm₀ (by exact_mod_cast Nat.lt_succ_self m₀)⟩

private lemma mergeBig_erase_mergeX (m : ℕ) :
    (mergeBig m).erase (mergeX m) = mergeSmall m :=
  Finset.erase_insert (mergeX_notMem_mergeSmall m)

private lemma mergeSmall_nonempty {m : ℕ} (hm : 0 < m) : (mergeSmall m).Nonempty :=
  ⟨mergeSmallEmb m ⟨0, hm⟩, Finset.mem_map.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩

private lemma merge_clusters_remove_tilde {m : ℕ} (hm : 0 < m)
    (hce : ((mergeBig m).erase (mergeX m)).Nonempty) :
    (removeFromCluster (mergeC₁ hm) (mergeBig m) (mergeX m) hce).clusters =
      {mergeSmall m, mergeOther m} := by
  ext d; simp only [← Clustering.mem_iff, mem_removeFromCluster_iff hce]
  rw [mergeBig_erase_mergeX]
  simp only [Clustering.mem_iff, mergeC₁, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim Or.inl (fun ⟨hne, h1⟩ ↦
      h1.elim Or.inl (fun h2 ↦ h2.elim (absurd · hne) Or.inr)),
    fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr ⟨h2 ▸ (mergeBig_ne_mergeOther m).symm,
      Or.inr (Or.inr h2)⟩)⟩

private lemma merge_remove_outliers {m : ℕ} (hm : 0 < m)
    (hce : ((mergeBig m).erase (mergeX m)).Nonempty) :
    (removeFromCluster (mergeC₁ hm) (mergeBig m) (mergeX m) hce).outliers = {mergeX m} := by
  ext i
  have hcl := merge_clusters_remove_tilde hm hce
  have hmem : ∀ c, c ∈ removeFromCluster (mergeC₁ hm) (mergeBig m) (mergeX m) hce ↔
      c = mergeSmall m ∨ c = mergeOther m := by
    intro c; rw [Clustering.mem_iff, hcl, Finset.mem_insert, Finset.mem_singleton]
  rw [Clustering.mem_outliers_iff, Finset.mem_singleton]
  constructor
  · intro hi
    by_contra hne
    have hval : i.val ≠ m := fun hv ↦ hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hi (mergeSmall m) ((hmem _).mpr (Or.inl rfl))
        (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    · exact hi (mergeOther m) ((hmem _).mpr (Or.inr rfl))
        (Finset.mem_map.mpr ⟨⟨i.val - (m + 1), by omega⟩, Finset.mem_univ _,
          Fin.ext (by rw [mergeOtherEmb_val]; dsimp; omega)⟩)
  · rintro rfl c hc
    rcases (hmem c).mp hc with rfl | rfl
    · exact mergeX_notMem_mergeSmall m
    · exact mergeX_notMem_mergeOther m

private lemma merge_asymWeighted_C₁ {m : ℕ} (hm : 0 < m) :
    asymWeightedFStar (mergeC₁ hm) (mergeC₂ hm) = (m : ℝ) / (3 * (m : ℝ) + 1) := by
  have hs0 : fStar (mergeSmall m) (mergeOther m) = 0 := by
    rw [fStar_eq_zero_iff, Finset.disjoint_left]; intro i h1 h2
    have := mergeSmall_lt h1; have := mergeOther_gt h2; omega
  have hb0 : fStar (mergeBig m) (mergeOther m) = 0 := by
    rw [fStar_eq_zero_iff, Finset.disjoint_left]; intro i h1 h2
    have := mergeBig_le h1; have := mergeOther_gt h2; omega
  have h1 : mergeSmall m ∉ ({mergeBig m, mergeOther m} : Finset _) := by
    simp [mergeSmall_ne_mergeBig, mergeSmall_ne_mergeOther hm]
  have h2 : mergeBig m ∉ ({mergeOther m} : Finset _) := by simp [mergeBig_ne_mergeOther]
  have hts1 : (mergeC₁ hm).totalSize = 3 * m + 1 := by
    rw [Clustering.totalSize_def]
    change (({mergeSmall m, mergeBig m, mergeOther m} : Finset _).sum Finset.card) = _
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      card_mergeSmall, card_mergeBig, card_mergeOther]; ring
  have hcms_o : clusterMatchScore (mergeOther m) (mergeC₂ hm) = 1 :=
    clusterMatchScore_eq_one_iff.mpr ⟨mergeOther_nonempty hm, by simp [Clustering.mem_iff, mergeC₂]⟩
  rw [asymWeightedFStar_def, hts1]
  change (({mergeSmall m, mergeBig m, mergeOther m} : Finset _).sum _) = _
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
    show clusterMatchScore (mergeSmall m) (mergeC₂ hm) = 0 by
      rw [clusterMatchScore_def]; split_ifs <;> simp [mergeC₂, hs0],
    show clusterMatchScore (mergeBig m) (mergeC₂ hm) = 0 by
      rw [clusterMatchScore_def]; split_ifs <;> simp [mergeC₂, hb0],
    hcms_o, card_mergeOther]; push_cast; ring

private lemma merge_asymWeighted_remove_tilde {m : ℕ} (hm : 0 < m)
    (hce : ((mergeBig m).erase (mergeX m)).Nonempty) :
    asymWeightedFStar (removeFromCluster (mergeC₁ hm) (mergeBig m) (mergeX m) hce)
      (mergeC₂ hm) = 1 / 2 := by
  have hs0 : fStar (mergeSmall m) (mergeOther m) = 0 := by
    rw [fStar_eq_zero_iff, Finset.disjoint_left]; intro i h1 h2
    have := mergeSmall_lt h1; have := mergeOther_gt h2; omega
  have h12 : mergeSmall m ∉ ({mergeOther m} : Finset _) := by
    simp [mergeSmall_ne_mergeOther hm]
  have hts : (removeFromCluster (mergeC₁ hm) (mergeBig m) (mergeX m) hce).totalSize = 2 * m := by
    rw [Clustering.totalSize_def, merge_clusters_remove_tilde hm hce, Finset.sum_insert h12,
      Finset.sum_singleton, card_mergeSmall, card_mergeOther]; ring
  have hcms_o : clusterMatchScore (mergeOther m) (mergeC₂ hm) = 1 :=
    clusterMatchScore_eq_one_iff.mpr ⟨mergeOther_nonempty hm, by simp [Clustering.mem_iff, mergeC₂]⟩
  rw [asymWeightedFStar_def, hts, merge_clusters_remove_tilde hm hce, Finset.sum_insert h12,
    Finset.sum_singleton,
    show clusterMatchScore (mergeSmall m) (mergeC₂ hm) = 0 by
      rw [clusterMatchScore_def]; split_ifs <;> simp [mergeC₂, hs0],
    hcms_o, card_mergeOther]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  push_cast; field_simp; ring

private lemma merge_diff_asymWeighted_remove_low {m : ℕ} (hm : 0 < m)
    (hce : ((mergeBig m).erase (mergeX m)).Nonempty) :
    (1 / 12 : ℝ) ≤ |asymWeightedFStar (mergeC₁ hm) (mergeC₂ hm) -
      asymWeightedFStar (removeFromCluster (mergeC₁ hm) (mergeBig m) (mergeX m) hce)
        (mergeC₂ hm)| := by
  rw [merge_asymWeighted_C₁ hm, merge_asymWeighted_remove_tilde hm hce, abs_sub_comm]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < 2 * (3 * (m : ℝ) + 1) := by positivity
  rw [show (1 / 2 : ℝ) - (m : ℝ) / (3 * (m : ℝ) + 1) =
    ((m : ℝ) + 1) / (2 * (3 * (m : ℝ) + 1)) by field_simp; ring,
    abs_of_nonneg (by positivity), le_div_iff₀ hpos]
  linarith

end MergeConstruction

/-- Counterexample showing that the $\mathcal{O}(1/A)$ bound for $\hat{F}^*_w$ fails when adding
`x` causes the modified cluster `insert x c` to merge with an existing cluster in `C₁`. -/
theorem errata_lem_two_merge :
    ∀ K : ℝ, ∃ n : ℕ, ∃ C₁ C₂ : Clustering (Fin n), ∃ c ∈ C₁, ∃ x ∉ c,
      insert x c ∈ C₁ ∧ 0 < C₁.totalSize ∧
      K * (1 / (C₁.totalSize : ℝ)) <
        |asymWeightedFStar C₁ C₂ - asymWeightedFStar (addToCluster C₁ c x) C₂| := by
  intro K; obtain ⟨m, hm_pos, hm_gt⟩ := exists_merge_param K
  let C₁ := mergeC₁ hm_pos; let C₂ := mergeC₂ hm_pos
  have hc : mergeSmall m ∈ C₁ := by simp [Clustering.mem_iff, C₁, mergeC₁]
  have hts_pos : 0 < C₁.totalSize := C₁.totalSize_pos_iff.mpr ⟨mergeSmall m, hc⟩
  have hts_ge : (m : ℝ) ≤ (C₁.totalSize : ℝ) := by
    have hcard := C₁.card_le_totalSize hc; rw [card_mergeSmall] at hcard; exact_mod_cast hcard
  have htsR_pos : (0 : ℝ) < (C₁.totalSize : ℝ) := Nat.cast_pos.mpr hts_pos
  have hlt : K * (1 / (C₁.totalSize : ℝ)) < 1 / 12 := by
    have hK : K ≤ max K 0 := le_max_left K 0; rw [mul_one_div, div_lt_iff₀ htsR_pos]; linarith
  exact ⟨2 * m + 1, C₁, C₂, mergeSmall m, hc, mergeX m, mergeX_notMem_mergeSmall m,
    by change mergeBig m ∈ C₁; simp [Clustering.mem_iff, C₁, mergeC₁],
    hts_pos, lt_of_lt_of_le hlt (merge_diff_asymWeighted_low hm_pos)⟩

/-- Counterexample showing that the unguarded theorem fails when adding `x` merges two existing
clusters in `C₁`, changing `|C₁|` while `Gamma = 0`. -/
theorem errata_thm_robust_merge :
    ∀ K : ℝ, ∃ n : ℕ, ∃ _ : NeZero n, ∃ C₁ C₂ : Clustering (Fin n),
      ∃ c ∈ C₁, ∃ x ∉ c, insert x c ∈ C₁ ∧
        (addToCluster C₁ c x).clusters.card ≠ C₁.clusters.card ∧
        0 < C₂.totalSize ∧ gammaSingleton C₂ x = 0 ∧
        K * robustBound n (Finset.univ \ C₂.outliers).card C₂.totalSize (gammaSingleton C₂ x) <
          |fStarWO C₁ C₂ - fStarWO (addToCluster C₁ c x) C₂| := by
  intro K; obtain ⟨m, hm_pos, hm_gt⟩ := exists_merge_param K
  set n : ℕ := 2 * m + 1; have : NeZero n := ⟨by omega⟩
  let C₁ := mergeC₁ hm_pos; let C₂ := mergeC₂ hm_pos; let c := mergeSmall m; let x := mergeX m
  have hc : c ∈ C₁ := by simp [Clustering.mem_iff, C₁, mergeC₁, c]
  have hins : insert x c ∈ C₁ := by change mergeBig m ∈ C₁; simp [Clustering.mem_iff, C₁, mergeC₁]
  have hcard_ne : (addToCluster C₁ c x).clusters.card ≠ C₁.clusters.card := by
    have h1 : (addToCluster C₁ c x).clusters.card = 2 := by
      dsimp [C₁, c, x]
      rw [merge_clusters_tilde hm_pos, Finset.card_pair (mergeBig_ne_mergeOther m)]
    have h2 : C₁.clusters.card = 3 := by
      dsimp [C₁, mergeC₁]
      rw [Finset.card_insert_of_notMem (by
          simp [mergeSmall_ne_mergeBig, mergeSmall_ne_mergeOther hm_pos]),
        Finset.card_insert_of_notMem (by simp [mergeBig_ne_mergeOther]), Finset.card_singleton]
    omega
  have hts2 : 0 < C₂.totalSize := C₂.totalSize_pos_iff.mpr ⟨mergeOther m, by simp [C₂, mergeC₂]⟩
  have hgamma : gammaSingleton C₂ x = 0 := by
    rw [gammaSingleton_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd; simp only [C₂, mergeC₂, Finset.mem_singleton] at hd; subst hd
    exact mergeX_notMem_mergeOther m
  have hout2 : (addToCluster C₁ c x).outliers = ∅ := by
    dsimp [C₁, c, x]; rw [outliers_addToCluster (by simp [Clustering.mem_iff, mergeC₁]),
      merge_outliers_C₁ hm_pos, Finset.erase_empty]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have haw_no_out : ∀ C : Clustering (Fin n), C.outliers = ∅ →
      asymFStarWO C C₂ = asymWeightedFStar C C₂ := fun C hC ↦ by
    rw [asymFStarWO_def, hC]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, Finset.sdiff_empty,
      Finset.card_univ, Fintype.card_fin, zero_add, div_self hn_pos.ne', one_mul]
  have haw_right : asymFStarWO C₂ C₁ = asymFStarWO C₂ (addToCluster C₁ c x) := by
    have heq_w : asymWeightedFStar C₂ C₁ = asymWeightedFStar C₂ (addToCluster C₁ c x) := by
      rw [asymWeightedFStar_def, asymWeightedFStar_def]
      change (({mergeOther m} : Finset _).sum _) = (({mergeOther m} : Finset _).sum _)
      rw [Finset.sum_singleton, Finset.sum_singleton,
        clusterMatchScore_eq_one_iff.mpr ⟨mergeOther_nonempty hm_pos,
          by simp [Clustering.mem_iff, C₁, mergeC₁]⟩,
        clusterMatchScore_eq_one_iff.mpr ⟨mergeOther_nonempty hm_pos, by
          rw [Clustering.mem_iff]; dsimp [C₁, c, x]; rw [merge_clusters_tilde hm_pos]; simp⟩]
    rw [asymFStarWO_def, asymFStarWO_def, merge_outliers_C₁ hm_pos, hout2, heq_w]
  have hlow : (1 / 24 : ℝ) ≤ |fStarWO C₁ C₂ - fStarWO (addToCluster C₁ c x) C₂| := by
    rw [show fStarWO C₁ C₂ - fStarWO (addToCluster C₁ c x) C₂ =
        (1 / 2 : ℝ) * (asymWeightedFStar C₁ C₂ - asymWeightedFStar (addToCluster C₁ c x) C₂) by
        rw [fStarWO_def, fStarWO_def, haw_no_out C₁ (merge_outliers_C₁ hm_pos),
          haw_no_out (addToCluster C₁ c x) hout2, haw_right]; ring,
      abs_mul, abs_of_nonneg (by norm_num)]; linarith [merge_diff_asymWeighted_low hm_pos]
  have hlt : K * robustBound n (Finset.univ \ C₂.outliers).card C₂.totalSize
      (gammaSingleton C₂ x) < 1 / 24 := by
    simp only [robustBound_def, hgamma, Nat.cast_zero, mul_zero, zero_div, max_eq_left zero_le_one,
      mul_one, mul_one_div]; rw [div_lt_iff₀ hn_pos]
    have hK : K ≤ max K 0 := le_max_left K 0
    have hn_eq : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  exact ⟨n, inferInstance, C₁, C₂, c, hc, x, mergeX_notMem_mergeSmall m, hins, hcard_ne,
    hts2, hgamma, lt_of_lt_of_le hlt hlow⟩

/-- Counterexample showing that the $\mathcal{O}(1/A)$ bound for $\hat{F}^*_w$ fails when removing
`x` causes the modified cluster `c.erase x` to merge with an existing cluster in `C₁`. -/
theorem errata_lem_two_remove_merge :
    ∀ K : ℝ, ∃ n : ℕ, ∃ C₁ C₂ : Clustering (Fin n),
      ∃ c ∈ C₁, ∃ x ∈ c, ∃ hce : (c.erase x).Nonempty,
        c.erase x ∈ C₁ ∧ 0 < C₁.totalSize ∧
        K * (1 / (C₁.totalSize : ℝ)) <
          |asymWeightedFStar C₁ C₂ - asymWeightedFStar (removeFromCluster C₁ c x hce) C₂| := by
  intro K; obtain ⟨m, hm_pos, hm_gt⟩ := exists_merge_param K
  let C₁ := mergeC₁ hm_pos; let C₂ := mergeC₂ hm_pos; let c := mergeBig m; let x := mergeX m
  have hc : c ∈ C₁ := by simp [Clustering.mem_iff, C₁, mergeC₁, c]
  have hx : x ∈ c := Finset.mem_insert_self _ _
  have hce : (c.erase x).Nonempty := by
    dsimp [c, x]; rw [mergeBig_erase_mergeX]; exact mergeSmall_nonempty hm_pos
  have hrem : c.erase x ∈ C₁ := by
    dsimp [c, x]; rw [mergeBig_erase_mergeX]; simp [Clustering.mem_iff, C₁, mergeC₁]
  have hts_pos : 0 < C₁.totalSize := C₁.totalSize_pos_iff.mpr ⟨c, hc⟩
  have hts_ge : (m : ℝ) ≤ (C₁.totalSize : ℝ) := by
    have hcard := C₁.card_le_totalSize (show mergeSmall m ∈ C₁ by
      simp [Clustering.mem_iff, C₁, mergeC₁])
    rw [card_mergeSmall] at hcard; exact_mod_cast hcard
  have htsR_pos : (0 : ℝ) < (C₁.totalSize : ℝ) := Nat.cast_pos.mpr hts_pos
  have hlt : K * (1 / (C₁.totalSize : ℝ)) < 1 / 12 := by
    have hK : K ≤ max K 0 := le_max_left K 0; rw [mul_one_div, div_lt_iff₀ htsR_pos]; linarith
  exact ⟨2 * m + 1, C₁, C₂, c, hc, x, hx, hce, hrem, hts_pos,
    lt_of_lt_of_le hlt (merge_diff_asymWeighted_remove_low hm_pos hce)⟩

/-- Counterexample showing that the unguarded theorem fails when removing `x` merges two existing
clusters in `C₁`, changing `|C₁|` while `Gamma = 0`. -/
theorem errata_thm_robust_remove_merge :
    ∀ K : ℝ, ∃ n : ℕ, ∃ _ : NeZero n, ∃ C₁ C₂ : Clustering (Fin n),
      ∃ c ∈ C₁, ∃ x ∈ c, ∃ hce : (c.erase x).Nonempty,
        c.erase x ∈ C₁ ∧
        (removeFromCluster C₁ c x hce).clusters.card ≠ C₁.clusters.card ∧
        0 < C₂.totalSize ∧ gammaSingleton C₂ x = 0 ∧
        K * robustBound n (Finset.univ \ C₂.outliers).card C₂.totalSize
            (gammaSingleton C₂ x) <
          |fStarWO C₁ C₂ - fStarWO (removeFromCluster C₁ c x hce) C₂| := by
  intro K; obtain ⟨m, hm_pos, hm_gt⟩ := exists_merge_param K
  set n : ℕ := 2 * m + 1; have : NeZero n := ⟨by omega⟩
  let C₁ := mergeC₁ hm_pos; let C₂ := mergeC₂ hm_pos; let c := mergeBig m; let x := mergeX m
  have hc : c ∈ C₁ := by simp [Clustering.mem_iff, C₁, mergeC₁, c]
  have hx : x ∈ c := Finset.mem_insert_self _ _
  have hce : (c.erase x).Nonempty := by
    dsimp [c, x]; rw [mergeBig_erase_mergeX]; exact mergeSmall_nonempty hm_pos
  have hrem : c.erase x ∈ C₁ := by
    dsimp [c, x]; rw [mergeBig_erase_mergeX]; simp [Clustering.mem_iff, C₁, mergeC₁]
  have hcard_ne : (removeFromCluster C₁ c x hce).clusters.card ≠ C₁.clusters.card := by
    have h1 : (removeFromCluster C₁ c x hce).clusters.card = 2 := by
      dsimp [C₁, c, x]
      rw [merge_clusters_remove_tilde hm_pos hce,
        Finset.card_pair (mergeSmall_ne_mergeOther hm_pos)]
    have h2 : C₁.clusters.card = 3 := by
      dsimp [C₁, mergeC₁]
      rw [Finset.card_insert_of_notMem (by
          simp [mergeSmall_ne_mergeBig, mergeSmall_ne_mergeOther hm_pos]),
        Finset.card_insert_of_notMem (by simp [mergeBig_ne_mergeOther]), Finset.card_singleton]
    omega
  have hts2 : 0 < C₂.totalSize := C₂.totalSize_pos_iff.mpr ⟨mergeOther m, by simp [C₂, mergeC₂]⟩
  have hgamma : gammaSingleton C₂ x = 0 := by
    rw [gammaSingleton_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd; simp only [C₂, mergeC₂, Finset.mem_singleton] at hd; subst hd
    exact mergeX_notMem_mergeOther m
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have haw1 : asymFStarWO C₁ C₂ = (m : ℝ) / (3 * (m : ℝ) + 1) := by
    rw [asymFStarWO_def, merge_outliers_C₁ hm_pos]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, Finset.sdiff_empty,
      Finset.card_univ, Fintype.card_fin, zero_add]
    rw [div_self (by positivity), one_mul]
    exact merge_asymWeighted_C₁ hm_pos
  have haw_tilde : (m : ℝ) / (2 * (m : ℝ) + 1) ≤
      asymFStarWO (removeFromCluster C₁ c x hce) C₂ := by
    rw [asymFStarWO_def]
    have hout : (removeFromCluster C₁ c x hce).outliers = {x} :=
      merge_remove_outliers hm_pos hce
    have hsdiff : (Finset.univ \ (removeFromCluster C₁ c x hce).outliers).card = 2 * m := by
      rw [hout, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_singleton]
      omega
    have ht1 : 0 ≤ (((removeFromCluster C₁ c x hce).outliers.card : ℝ) / (n : ℝ)) *
        fStar (removeFromCluster C₁ c x hce).outliers C₂.outliers :=
      mul_nonneg (by positivity) (fStar_nonneg _ _)
    have hw : asymWeightedFStar (removeFromCluster C₁ c x hce) C₂ = 1 / 2 :=
      merge_asymWeighted_remove_tilde hm_pos hce
    rw [hsdiff, hw, Fintype.card_fin]
    have hmul : (((2 * m : ℕ) : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) =
        (m : ℝ) / (2 * (m : ℝ) + 1) := by
      have hn_eq : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
      push_cast; rw [hn_eq]; ring
    linarith
  have haw_right : asymFStarWO C₂ C₁ ≤ asymFStarWO C₂ (removeFromCluster C₁ c x hce) := by
    have heq_w : asymWeightedFStar C₂ C₁ =
        asymWeightedFStar C₂ (removeFromCluster C₁ c x hce) := by
      rw [asymWeightedFStar_def, asymWeightedFStar_def]
      change (({mergeOther m} : Finset _).sum _) = (({mergeOther m} : Finset _).sum _)
      rw [Finset.sum_singleton, Finset.sum_singleton,
        clusterMatchScore_eq_one_iff.mpr ⟨mergeOther_nonempty hm_pos,
          by simp [Clustering.mem_iff, C₁, mergeC₁]⟩,
        clusterMatchScore_eq_one_iff.mpr ⟨mergeOther_nonempty hm_pos, by
          rw [Clustering.mem_iff]; dsimp [C₁, c, x]
          rw [merge_clusters_remove_tilde hm_pos hce]; simp⟩]
    rw [asymFStarWO_def, asymFStarWO_def, merge_outliers_C₁ hm_pos, fStar_empty_right, mul_zero,
      zero_add, heq_w]
    have ht1 : 0 ≤ ((C₂.outliers.card : ℝ) / (Fintype.card (Fin n) : ℝ)) *
        fStar C₂.outliers (removeFromCluster C₁ c x hce).outliers :=
      mul_nonneg (by positivity) (fStar_nonneg _ _)
    linarith
  have hdiff_left : (1 / 12 : ℝ) ≤
      asymFStarWO (removeFromCluster C₁ c x hce) C₂ - asymFStarWO C₁ C₂ := by
    have hgap : (1 / 12 : ℝ) ≤
        (m : ℝ) / (2 * (m : ℝ) + 1) - (m : ℝ) / (3 * (m : ℝ) + 1) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hpos : 0 < (2 * (m : ℝ) + 1) * (3 * (m : ℝ) + 1) := by positivity
      rw [show (m : ℝ) / (2 * (m : ℝ) + 1) - (m : ℝ) / (3 * (m : ℝ) + 1) =
        (m : ℝ) ^ 2 / ((2 * (m : ℝ) + 1) * (3 * (m : ℝ) + 1)) by field_simp; ring,
        le_div_iff₀ hpos]
      nlinarith
    linarith
  have hlow : (1 / 24 : ℝ) ≤
      |fStarWO C₁ C₂ - fStarWO (removeFromCluster C₁ c x hce) C₂| := by
    have hf : (1 / 24 : ℝ) ≤
        fStarWO (removeFromCluster C₁ c x hce) C₂ - fStarWO C₁ C₂ := by
      rw [fStarWO_def, fStarWO_def]; linarith
    rw [abs_sub_comm]; exact le_trans hf (le_abs_self _)
  have hlt : K * robustBound n (Finset.univ \ C₂.outliers).card C₂.totalSize
      (gammaSingleton C₂ x) < 1 / 24 := by
    simp only [robustBound_def, hgamma, Nat.cast_zero, mul_zero, zero_div, max_eq_left zero_le_one,
      mul_one, mul_one_div]; rw [div_lt_iff₀ hn_pos]
    have hK : K ≤ max K 0 := le_max_left K 0
    have hn_eq : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  exact ⟨n, inferInstance, C₁, C₂, c, hc, x, hx, hce, hrem, hcard_ne,
    hts2, hgamma, lt_of_lt_of_le hlt hlow⟩

/-- Necessity witness for the `C₁.clusters.Nonempty` (`A > 0`) guard in Lemma 4 (`lem:two`):
when `C₁ = ∅`, `A = C₁.totalSize = 0` gives `1 / A = 0` under Lean's totalized real division while
creating a singleton cluster `{x}` changes $\hat{F}^*_w$ by `1`. -/
theorem lem_two_empty_counterexample :
    ∀ K : ℝ, ∃ C₂ : Clustering (Fin 2), ∃ x : Fin 2,
      {x} ∉ (∅ : Clustering (Fin 2)) ∧
      K * (1 / ((∅ : Clustering (Fin 2)).totalSize : ℝ)) <
        |asymWeightedFStar (∅ : Clustering (Fin 2)) C₂ -
          asymWeightedFStar (addSingletonCluster (∅ : Clustering (Fin 2)) x) C₂| := by
  intro K
  let C₂ : Clustering (Fin 2) := Clustering.singleton {0} (Finset.singleton_nonempty 0)
  have haw : asymWeightedFStar (addSingletonCluster (∅ : Clustering (Fin 2)) 0) C₂ = 1 := by
    have heq : addSingletonCluster (∅ : Clustering (Fin 2)) 0 = C₂ := by
      ext c; simp [← Clustering.mem_iff, C₂]
    rw [heq]
    exact asymWeightedFStar_self (by simp [C₂, Clustering.clusters_singleton])
  refine ⟨C₂, 0, Clustering.notMem_empty _, ?_⟩
  rw [Clustering.totalSize_empty, Nat.cast_zero, div_zero, mul_zero,
    asymWeightedFStar_empty_left, haw]
  norm_num

end Papers.arxiv_2602_14855
