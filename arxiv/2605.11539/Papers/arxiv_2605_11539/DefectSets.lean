module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11539.Tightness

import Mathlib.Tactic

/-!
# Defect Sets, Boundary Claims, and Stabilization for the Noisy Min-Max Game

This module formalizes the combinatorial atypical-value vertex sets, boundary rules, and
stabilization lemma from Section 4 of Angel, Ray, and Spinka (`arXiv:2605.11539v1`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11539.defectPosSetRad`, `Papers.arxiv_2605_11539.defectNegSetRad`,
  `Papers.arxiv_2605_11539.posDefectSet`, `Papers.arxiv_2605_11539.negDefectSet`:
  atypical-value vertex sets $S_n^+, S_n^-$.
* `Papers.arxiv_2605_11539.defect_boundary_rules_of_horizon`,
  `Papers.arxiv_2605_11539.cl_boundary_values_pos_even`,
  `Papers.arxiv_2605_11539.cl_boundary_values_neg_odd`,
  `Papers.arxiv_2605_11539.cl_boundary_values_pos_odd`,
  `Papers.arxiv_2605_11539.cl_boundary_values_neg_even`: boundary-value combinatorial claims
  (`cl:boundary-values`).
* `Papers.arxiv_2605_11539.posDefectUnion`, `Papers.arxiv_2605_11539.negDefectUnion`,
  `Papers.arxiv_2605_11539.finiteDefectSet`, `Papers.arxiv_2605_11539.totalDefectSet`,
  `Papers.arxiv_2605_11539.rootConnectedComp`, `Papers.arxiv_2605_11539.finiteDefectRootComp`,
  `Papers.arxiv_2605_11539.defectRootComp`: defect unions and root-connected clusters $K_N, K$.
* `Papers.arxiv_2605_11539.gameValueAt_stabilizes_of_defectRootComp_subset_ball`,
  `Papers.arxiv_2605_11539.gameValue_stabilizes_of_defectRootComp_subset_ball`:
  stabilization when $K \subseteq B_{2N - 2}$ (`lem:stabilization`).

## Source correspondence

* Section 4, Claim (`cl:boundary-values`) and Lemma (`lem:stabilization`, `minmax_tree.tex`,
  lines 513–568).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11539

/-! ### 1. Defect Sets and Boundary Claims -/

/-- General-game positive atypical-value vertex set on ball $B_{r(n)}$:
$S_n^+(W; r) := \{v \in B_{r(n)} \mid W_n(v) > 0\}$. -/
noncomputable def defectPosSetRad {d : ℕ} (rad : ℕ → ℕ)
    (W : ℕ → CookieSpace d → TreeVertex d → ℤ) (n : ℕ) (ω : CookieSpace d) :
    Finset (TreeVertex d) := by
  classical
  exact (treeBall d (rad n)).filter fun v ↦ 0 < W n ω v

/-- General-game negative atypical-value vertex set on ball $B_{r(n)}$:
$S_n^-(W; r) := \{v \in B_{r(n)} \mid W_n(v) < -1\}$. -/
noncomputable def defectNegSetRad {d : ℕ} (rad : ℕ → ℕ)
    (W : ℕ → CookieSpace d → TreeVertex d → ℤ) (n : ℕ) (ω : CookieSpace d) :
    Finset (TreeVertex d) := by
  classical
  exact (treeBall d (rad n)).filter fun v ↦ W n ω v < -1

/-- General-game positive atypical-value vertex set
$S_n^+(W) := \{v \in B_{2n} \mid W_n(v) > 0\}$. -/
noncomputable def defectPosSet {d : ℕ} (W : ℕ → CookieSpace d → TreeVertex d → ℤ)
    (n : ℕ) (ω : CookieSpace d) : Finset (TreeVertex d) :=
  defectPosSetRad (fun m ↦ 2 * m) W n ω

/-- General-game negative atypical-value vertex set
$S_n^-(W) := \{v \in B_{2n} \mid W_n(v) < -1\}$. -/
noncomputable def defectNegSet {d : ℕ} (W : ℕ → CookieSpace d → TreeVertex d → ℤ)
    (n : ℕ) (ω : CookieSpace d) : Finset (TreeVertex d) :=
  defectNegSetRad (fun m ↦ 2 * m) W n ω

/-- The positive atypical-value vertex set $S_n^+(\omega) := \{v \in B_{2n} \mid V_n(v) > 0\}$. -/
noncomputable def posDefectSet {d : ℕ} (n : ℕ) (ω : CookieSpace d) : Finset (TreeVertex d) :=
  defectPosSet (fun m η v ↦ gameValueAt m η v) n ω

/-- The negative atypical-value vertex set
$S_n^-(\omega) := \{v \in B_{2n} \mid V_n(v) < -1\}$. -/
noncomputable def negDefectSet {d : ℕ} (n : ℕ) (ω : CookieSpace d) : Finset (TreeVertex d) :=
  defectNegSet (fun m η v ↦ gameValueAt m η v) n ω

theorem defectPosSetRad_def {d : ℕ} (rad : ℕ → ℕ)
    (W : ℕ → CookieSpace d → TreeVertex d → ℤ) (n : ℕ) (ω : CookieSpace d) :
    defectPosSetRad rad W n ω =
      @Finset.filter (TreeVertex d) (fun v ↦ 0 < W n ω v)
        (Classical.decPred _) (treeBall d (rad n)) := by
  ext v
  classical
  simp [defectPosSetRad]

theorem defectNegSetRad_def {d : ℕ} (rad : ℕ → ℕ)
    (W : ℕ → CookieSpace d → TreeVertex d → ℤ) (n : ℕ) (ω : CookieSpace d) :
    defectNegSetRad rad W n ω =
      @Finset.filter (TreeVertex d) (fun v ↦ W n ω v < -1)
        (Classical.decPred _) (treeBall d (rad n)) := by
  ext v
  classical
  simp [defectNegSetRad]

theorem defectPosSet_def {d : ℕ} (W : ℕ → CookieSpace d → TreeVertex d → ℤ)
    (n : ℕ) (ω : CookieSpace d) :
    defectPosSet W n ω = defectPosSetRad (fun m ↦ 2 * m) W n ω := by rfl

theorem defectNegSet_def {d : ℕ} (W : ℕ → CookieSpace d → TreeVertex d → ℤ)
    (n : ℕ) (ω : CookieSpace d) :
    defectNegSet W n ω = defectNegSetRad (fun m ↦ 2 * m) W n ω := by rfl

theorem posDefectSet_def {d : ℕ} (n : ℕ) (ω : CookieSpace d) :
    posDefectSet n ω = defectPosSet (fun m η v ↦ gameValueAt m η v) n ω := by rfl

theorem negDefectSet_def {d : ℕ} (n : ℕ) (ω : CookieSpace d) :
    negDefectSet n ω = defectNegSet (fun m η v ↦ gameValueAt m η v) n ω := by rfl

@[simp, grind =]
theorem mem_defectPosSetRad_iff {d : ℕ} {rad : ℕ → ℕ}
    {W : ℕ → CookieSpace d → TreeVertex d → ℤ} {n : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ defectPosSetRad rad W n ω ↔ v.length ≤ rad n ∧ 0 < W n ω v := by
  classical
  simp [defectPosSetRad, mem_treeBall_iff, vertexHeight_def]

@[simp, grind =]
theorem mem_defectNegSetRad_iff {d : ℕ} {rad : ℕ → ℕ}
    {W : ℕ → CookieSpace d → TreeVertex d → ℤ} {n : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ defectNegSetRad rad W n ω ↔ v.length ≤ rad n ∧ W n ω v < -1 := by
  classical
  simp [defectNegSetRad, mem_treeBall_iff, vertexHeight_def]

@[simp, grind =]
theorem mem_defectPosSet_iff {d : ℕ} {W : ℕ → CookieSpace d → TreeVertex d → ℤ}
    {n : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ defectPosSet W n ω ↔ v.length ≤ 2 * n ∧ 0 < W n ω v :=
  mem_defectPosSetRad_iff

@[simp, grind =]
theorem mem_defectNegSet_iff {d : ℕ} {W : ℕ → CookieSpace d → TreeVertex d → ℤ}
    {n : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ defectNegSet W n ω ↔ v.length ≤ 2 * n ∧ W n ω v < -1 :=
  mem_defectNegSetRad_iff

@[simp, grind =]
theorem mem_posDefectSet_iff {d : ℕ} {n : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ posDefectSet n ω ↔ v.length ≤ 2 * n ∧ 0 < gameValueAt n ω v :=
  mem_defectPosSet_iff

@[simp, grind =]
theorem mem_negDefectSet_iff {d : ℕ} {n : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ negDefectSet n ω ↔ v.length ≤ 2 * n ∧ gameValueAt n ω v < -1 :=
  mem_defectNegSet_iff

/-- Boundary values at height `2n` do not belong to `posDefectSet n ω` or `negDefectSet n ω`. -/
theorem notMem_defectSet_of_height_eq {d : ℕ} {n : ℕ} {ω : CookieSpace d} {v : TreeVertex d}
    (hv : 2 * n ≤ v.length) :
    v ∉ posDefectSet n ω ∧ v ∉ negDefectSet n ω := by
  have hval : gameValueAt n ω v = 0 := by
    rw [gameValueAt_def, horizonGameValue_of_le _ _ hv]
  simp [mem_posDefectSet_iff, mem_negDefectSet_iff, hval]

/-- Generic boundary-value rules for any game family `W n ω v = horizonGameValue (τ n ω) (2n) ω v`
satisfying parity and `τ n ω v ≤ 0` on `L_{2n}`. -/
theorem defect_boundary_rules_of_horizon {d : ℕ} (hd : 1 ≤ d)
    (τ : ℕ → CookieSpace d → TreeVertex d → ℤ)
    (hτ_even : ∀ n ω v, (∀ w, IsCookieVal (edgeCookie ω w)) → v.length = 2 * n → Even (τ n ω v))
    (hτ_le0 : ∀ n ω v, (∀ w, IsCookieVal (edgeCookie ω w)) → v.length = 2 * n → τ n ω v ≤ 0)
    (hτ_leaf_neg : ∀ n ω v u, (∀ w, IsCookieVal (edgeCookie ω w)) →
      v.length = 2 * n → τ n ω v < -1 → u ∈ treeChildren v → edgeCookie ω u = -1) :
    let W := fun n ω v ↦ horizonGameValue (τ n ω) (2 * n) ω v
    ∀ {n : ℕ} {ω : CookieSpace d}, (∀ w, IsCookieVal (edgeCookie ω w)) →
      (∀ {v}, v ∈ defectPosSet W n ω → IsEvenVertex v →
        ∃ u ∈ treeChildren v, u ∈ defectPosSet W n ω) ∧
      (∀ {v}, v ∈ defectNegSet W n ω → IsOddVertex v →
        ∃ u ∈ treeChildren v, u ∈ defectNegSet W n ω) ∧
      (∀ {v u}, v ∈ defectPosSet W n ω → IsOddVertex v →
        u ∈ treeChildren v → u ∉ defectPosSet W n ω → W n ω u = 0 ∧ edgeCookie ω u = 1) ∧
      (∀ {v u}, v ∈ defectNegSet W n ω → IsEvenVertex v →
        u ∈ treeChildren v → u ∉ defectNegSet W n ω →
          edgeCookie ω u = -1 ∧ (v.length < 2 * n → W n ω u = -1)) := by
  intro W n ω hω
  have hpar : ∀ {v : TreeVertex d}, v.length ≤ 2 * n → (Even (W n ω v) ↔ Even v.length) := by
    intro v hv
    exact even_horizonGameValue_iff hd (τ n ω) hω
      (fun w hw ↦ by simpa [hw] using hτ_even n ω w hω hw) hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv heven
    obtain ⟨hlen, hpos⟩ := mem_defectPosSet_iff.mp hv
    have hvlt : v.length < 2 * n := by
      rcases eq_or_lt_of_le hlen with heq | hlt
      · have hval : W n ω v = τ n ω v := horizonGameValue_of_le _ _ (by omega)
        have hle := hτ_le0 n ω v hω heq
        omega
      · exact hlt
    have hge2 : 2 ≤ W n ω v := by
      have hev_len : Even v.length := by simpa [isEvenVertex_iff, vertexHeight_def] using heven
      rcases (hpar hlen).mpr hev_len with ⟨r, hr⟩
      omega
    have hmax := horizonGameValue_even_eq_max' hd (τ n ω) ω hvlt heven
    set S := Finset.univ.image fun i : Fin d ↦ childCookie ω v i + W n ω (treeChild v i)
    have hne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem S hne)
    have hle_sum : 2 ≤ childCookie ω v i + W n ω (treeChild v i) := by
      change W n ω v = S.max' hne at hmax
      omega
    have hcook : childCookie ω v i ≤ 1 := by
      rw [← edgeCookie_treeChild_eq_childCookie]
      rcases (isCookieVal_def _).mp (hω (treeChild v i)) with h1 | hm1 <;> omega
    exact ⟨treeChild v i, mem_treeChildren_iff.mpr ⟨i, rfl⟩,
      mem_defectPosSet_iff.mpr ⟨by simp [treeChild_def]; omega, by omega⟩⟩
  · intro v hv hodd
    obtain ⟨hlen, hlt⟩ := mem_defectNegSet_iff.mp hv
    have hodd_v : ¬Even v.length := by
      simpa [isEvenVertex_iff, vertexHeight_def] using not_isEvenVertex_iff.mpr hodd
    have hvlt : v.length < 2 * n := by
      rcases eq_or_lt_of_le hlen with heq | hlt'
      · exact absurd (heq ▸ even_two_mul n) hodd_v
      · exact hlt'
    have hle_m3 : W n ω v ≤ -3 := by
      have hodd_W : Odd (W n ω v) := Int.not_even_iff_odd.mp (mt (hpar hlen).mp hodd_v)
      rcases hodd_W with ⟨r, hr⟩; omega
    have hmin := horizonGameValue_odd_eq_min' hd (τ n ω) ω hvlt hodd
    set S := Finset.univ.image fun i : Fin d ↦ childCookie ω v i + W n ω (treeChild v i)
    have hne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hne)
    have hle_sum : childCookie ω v i + W n ω (treeChild v i) ≤ -3 := by
      change W n ω v = S.min' hne at hmin
      omega
    have hcook : -1 ≤ childCookie ω v i := by
      rw [← edgeCookie_treeChild_eq_childCookie]
      rcases (isCookieVal_def _).mp (hω (treeChild v i)) with h1 | hm1 <;> omega
    exact ⟨treeChild v i, mem_treeChildren_iff.mpr ⟨i, rfl⟩,
      mem_defectNegSet_iff.mpr ⟨by simp [treeChild_def]; omega, by omega⟩⟩
  · intro v u hv hodd hu hu_not
    obtain ⟨hlen, hpos⟩ := mem_defectPosSet_iff.mp hv
    obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu
    have hodd_v : ¬Even v.length := by
      simpa [isEvenVertex_iff, vertexHeight_def] using not_isEvenVertex_iff.mpr hodd
    have hvlt : v.length < 2 * n := by
      rcases eq_or_lt_of_le hlen with heq | hlt
      · exact absurd (heq ▸ even_two_mul n) hodd_v
      · exact hlt
    have hge1 : 1 ≤ W n ω v := by
      have hodd_W : Odd (W n ω v) := Int.not_even_iff_odd.mp (mt (hpar hlen).mp hodd_v)
      rcases hodd_W with ⟨r, hr⟩; omega
    have hmin := horizonGameValue_odd_eq_min' hd (τ n ω) ω hvlt hodd
    have hchild_ge : 1 ≤ childCookie ω v i + W n ω (treeChild v i) := by
      have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem
        (fun j : Fin d ↦ childCookie ω v j + horizonGameValue (τ n ω) (2 * n) ω (treeChild v j))
        (Finset.mem_univ i))
      dsimp [W] at hge1 hmin ⊢
      omega
    have huc_len : (treeChild v i).length ≤ 2 * n := by simp [treeChild_def]; omega
    have huc_le0 : W n ω (treeChild v i) ≤ 0 := by
      by_contra hgt
      exact hu_not (mem_defectPosSet_iff.mpr ⟨huc_len, by omega⟩)
    have hpar_u : Even (W n ω (treeChild v i)) :=
      (hpar huc_len).mpr (by simpa [isEvenVertex_iff, vertexHeight_def] using
        isEvenVertex_treeChild_iff.mpr hodd)
    have hcook : edgeCookie ω (treeChild v i) = 1 ∨ edgeCookie ω (treeChild v i) = -1 :=
      (isCookieVal_def _).mp (hω (treeChild v i))
    rw [edgeCookie_treeChild_eq_childCookie] at hcook
    have hval0 : W n ω (treeChild v i) = 0 := by
      rcases hcook with h1 | hm1 <;> rcases hpar_u with ⟨r, hr⟩ <;> omega
    have hc1 : edgeCookie ω (treeChild v i) = 1 := by
      rw [edgeCookie_treeChild_eq_childCookie]
      rcases hcook with h1 | hm1 <;> omega
    exact ⟨hval0, hc1⟩
  · intro v u hv heven hu hu_not
    obtain ⟨hlen, hlt⟩ := mem_defectNegSet_iff.mp hv
    rcases eq_or_lt_of_le hlen with heq | hvlt
    · have hval : W n ω v = τ n ω v := horizonGameValue_of_le _ _ (by omega)
      refine ⟨hτ_leaf_neg n ω v u hω heq (hval ▸ hlt) hu, fun hlt' ↦ absurd heq hlt'.ne⟩
    · obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu
      have hev_v : Even v.length := by simpa [isEvenVertex_iff, vertexHeight_def] using heven
      have hle_m2 : W n ω v ≤ -2 := by
        rcases (hpar hlen).mpr hev_v with ⟨r, hr⟩; omega
      have hmax := horizonGameValue_even_eq_max' hd (τ n ω) ω hvlt heven
      have hchild_le : childCookie ω v i + W n ω (treeChild v i) ≤ -2 := by
        have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem
          (fun j : Fin d ↦ childCookie ω v j + horizonGameValue (τ n ω) (2 * n) ω (treeChild v j))
          (Finset.mem_univ i))
        dsimp [W] at hle_m2 hmax ⊢
        omega
      have huc_len : (treeChild v i).length ≤ 2 * n := by simp [treeChild_def]; omega
      have huc_ge_m1 : -1 ≤ W n ω (treeChild v i) := by
        by_contra hlt'
        exact hu_not (mem_defectNegSet_iff.mpr ⟨huc_len, by omega⟩)
      have hodd_u : Odd (W n ω (treeChild v i)) := by
        have hnot_ev : ¬Even (treeChild v i).length := by
          simpa [isEvenVertex_iff, vertexHeight_def] using
            not_isEvenVertex_iff.mpr (isOddVertex_treeChild_iff.mpr heven)
        exact Int.not_even_iff_odd.mp (mt (hpar huc_len).mp hnot_ev)
      have hcook : edgeCookie ω (treeChild v i) = 1 ∨ edgeCookie ω (treeChild v i) = -1 :=
        (isCookieVal_def _).mp (hω (treeChild v i))
      rw [edgeCookie_treeChild_eq_childCookie] at hcook
      have hval_m1 : W n ω (treeChild v i) = -1 := by
        rcases hcook with h1 | hm1 <;> rcases hodd_u with ⟨r, hr⟩ <;> omega
      have hc_m1 : edgeCookie ω (treeChild v i) = -1 := by
        rw [edgeCookie_treeChild_eq_childCookie]
        rcases hcook with h1 | hm1 <;> omega
      exact ⟨hc_m1, fun _ ↦ hval_m1⟩

/-- If `v ∈ posDefectSet n ω` and `v` is even, then some child of `v` is in `posDefectSet n ω`. -/
theorem cl_boundary_values_pos_even {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {ω : CookieSpace d}
    (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w)) {v : TreeVertex d}
    (hv : v ∈ posDefectSet n ω) (heven : IsEvenVertex v) :
    ∃ u ∈ treeChildren v, u ∈ posDefectSet n ω := by
  obtain ⟨h, _, _, _⟩ := defect_boundary_rules_of_horizon hd (fun _ _ _ ↦ 0)
    (fun _ _ _ _ _ ↦ Even.zero) (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ _ _ _ _ h ↦ by simp at h) (n := n) hω
  simpa only [posDefectSet_def, gameValueAt_def] using
    h (by simpa only [posDefectSet_def, gameValueAt_def] using hv) heven

/-- If `v ∈ negDefectSet n ω` and `v` is odd, then some child of `v` is in `negDefectSet n ω`. -/
theorem cl_boundary_values_neg_odd {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {ω : CookieSpace d}
    (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w)) {v : TreeVertex d}
    (hv : v ∈ negDefectSet n ω) (hodd : IsOddVertex v) :
    ∃ u ∈ treeChildren v, u ∈ negDefectSet n ω := by
  obtain ⟨_, h, _, _⟩ := defect_boundary_rules_of_horizon hd (fun _ _ _ ↦ 0)
    (fun _ _ _ _ _ ↦ Even.zero) (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ _ _ _ _ h ↦ by simp at h) (n := n) hω
  simpa only [negDefectSet_def, gameValueAt_def] using
    h (by simpa only [negDefectSet_def, gameValueAt_def] using hv) hodd

/-- If `v ∈ posDefectSet n ω` and `v` is odd, then every child `u` of `v` outside `posDefectSet n ω`
has `gameValueAt n ω u = 0` and `edgeCookie ω u = 1`. -/
theorem cl_boundary_values_pos_odd {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {ω : CookieSpace d}
    (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w)) {v : TreeVertex d}
    (hv : v ∈ posDefectSet n ω) (hodd : IsOddVertex v)
    {u : TreeVertex d} (hu : u ∈ treeChildren v) (hu_not : u ∉ posDefectSet n ω) :
    gameValueAt n ω u = 0 ∧ edgeCookie ω u = 1 := by
  obtain ⟨_, _, h, _⟩ := defect_boundary_rules_of_horizon hd (fun _ _ _ ↦ 0)
    (fun _ _ _ _ _ ↦ Even.zero) (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ _ _ _ _ h ↦ by simp at h) (n := n) hω
  simpa only [posDefectSet_def, gameValueAt_def] using
    h (by simpa only [posDefectSet_def, gameValueAt_def] using hv) hodd hu
      (by simpa only [posDefectSet_def, gameValueAt_def] using hu_not)

/-- If `v ∈ negDefectSet n ω` and `v` is even, then every child `u` of `v` outside
`negDefectSet n ω` has `gameValueAt n ω u = -1` and `edgeCookie ω u = -1`. -/
theorem cl_boundary_values_neg_even {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {ω : CookieSpace d}
    (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w)) {v : TreeVertex d}
    (hv : v ∈ negDefectSet n ω) (heven : IsEvenVertex v)
    {u : TreeVertex d} (hu : u ∈ treeChildren v) (hu_not : u ∉ negDefectSet n ω) :
    gameValueAt n ω u = -1 ∧ edgeCookie ω u = -1 := by
  obtain ⟨_, _, _, h⟩ := defect_boundary_rules_of_horizon hd (fun _ _ _ ↦ 0)
    (fun _ _ _ _ _ ↦ Even.zero) (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ _ _ _ _ h ↦ by simp at h) (n := n) hω
  have hvlt : v.length < 2 * n := by
    have hlen := (mem_negDefectSet_iff.mp hv).1
    rcases eq_or_lt_of_le hlen with heq | hlt
    · exact absurd (mem_negDefectSet_iff.mp hv).2 (by
        rw [gameValueAt_def, horizonGameValue_of_le _ _ (by omega)]; decide)
    · exact hlt
  have hres := h (by simpa only [negDefectSet_def, gameValueAt_def] using hv) heven hu
    (by simpa only [negDefectSet_def, gameValueAt_def] using hu_not)
  exact ⟨by simpa only [gameValueAt_def] using hres.2 hvlt, hres.1⟩

/-! ### 2. Defect Unions, Root Clusters, and Stabilization -/

/-- The union of positive defect sets up to horizon `N`:
$\mathcal{S}_N^+ := \bigcup_{n \le N} S_n^+$. -/
noncomputable def posDefectUnion {d : ℕ} (N : ℕ) (ω : CookieSpace d) : Finset (TreeVertex d) := by
  classical
  exact (Finset.range (N + 1)).biUnion fun n ↦ posDefectSet n ω

/-- The union of negative defect sets up to horizon `N`:
$\mathcal{S}_N^- := \bigcup_{n \le N} S_n^-$. -/
noncomputable def negDefectUnion {d : ℕ} (N : ℕ) (ω : CookieSpace d) : Finset (TreeVertex d) := by
  classical
  exact (Finset.range (N + 1)).biUnion fun n ↦ negDefectSet n ω

/-- The combined defect union up to horizon `N`:
$\mathcal{S}_N := \mathcal{S}_N^+ \cup \mathcal{S}_N^-$. -/
noncomputable def finiteDefectSet {d : ℕ} (N : ℕ) (ω : CookieSpace d) : Finset (TreeVertex d) :=
  posDefectUnion N ω ∪ negDefectUnion N ω

/-- The total infinite-horizon defect set $S(\omega) := \bigcup_{n \ge 0} (S_n^+ \cup S_n^-)$. -/
def totalDefectSet {d : ℕ} (ω : CookieSpace d) : Set (TreeVertex d) :=
  {v | ∃ n : ℕ, v ∈ posDefectSet n ω ∨ v ∈ negDefectSet n ω}

theorem posDefectUnion_def {d : ℕ} (N : ℕ) (ω : CookieSpace d) :
    posDefectUnion N ω =
      @Finset.biUnion ℕ (TreeVertex d) (Classical.decEq _) (Finset.range (N + 1))
        (fun n ↦ posDefectSet n ω) := by
  ext v
  classical
  simp [posDefectUnion]

theorem negDefectUnion_def {d : ℕ} (N : ℕ) (ω : CookieSpace d) :
    negDefectUnion N ω =
      @Finset.biUnion ℕ (TreeVertex d) (Classical.decEq _) (Finset.range (N + 1))
        (fun n ↦ negDefectSet n ω) := by
  ext v
  classical
  simp [negDefectUnion]

theorem finiteDefectSet_def {d : ℕ} (N : ℕ) (ω : CookieSpace d) :
    finiteDefectSet N ω = posDefectUnion N ω ∪ negDefectUnion N ω := by rfl

theorem totalDefectSet_def {d : ℕ} (ω : CookieSpace d) :
    totalDefectSet ω = {v | ∃ n : ℕ, v ∈ posDefectSet n ω ∨ v ∈ negDefectSet n ω} := by rfl

@[simp, grind =]
theorem mem_posDefectUnion_iff {d N : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ posDefectUnion N ω ↔ ∃ n ≤ N, v ∈ posDefectSet n ω := by
  classical
  simp [posDefectUnion]

@[simp, grind =]
theorem mem_negDefectUnion_iff {d N : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ negDefectUnion N ω ↔ ∃ n ≤ N, v ∈ negDefectSet n ω := by
  classical
  simp [negDefectUnion]

@[simp, grind =]
theorem mem_finiteDefectSet_iff {d N : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ finiteDefectSet N ω ↔ ∃ n ≤ N, v ∈ posDefectSet n ω ∨ v ∈ negDefectSet n ω := by
  classical
  simp only [finiteDefectSet, Finset.mem_union, mem_posDefectUnion_iff, mem_negDefectUnion_iff]
  constructor
  · rintro (⟨n, hn, hv⟩ | ⟨n, hn, hv⟩)
    · exact ⟨n, hn, Or.inl hv⟩
    · exact ⟨n, hn, Or.inr hv⟩
  · rintro ⟨n, hn, hv | hv⟩
    · exact Or.inl ⟨n, hn, hv⟩
    · exact Or.inr ⟨n, hn, hv⟩

theorem mem_totalDefectSet_iff {d : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ totalDefectSet ω ↔ ∃ n : ℕ, v ∈ posDefectSet n ω ∨ v ∈ negDefectSet n ω := by
  exact Iff.rfl

theorem finiteDefectSet_subset_ball {d : ℕ} (N : ℕ) (ω : CookieSpace d) :
    finiteDefectSet N ω ⊆ treeBall d (2 * N) := by
  intro v hv
  obtain ⟨n, hn, hv' | hv'⟩ := mem_finiteDefectSet_iff.mp hv
  · have hlen := (mem_posDefectSet_iff.mp hv').1
    exact mem_treeBall_iff.mpr (by rw [vertexHeight_def]; omega)
  · have hlen := (mem_negDefectSet_iff.mp hv').1
    exact mem_treeBall_iff.mpr (by rw [vertexHeight_def]; omega)

/-- Connected component of the root in a subset `S : Set (TreeVertex d)`: consists of all
vertices `v` whose entire ancestor prefix chain lies in `S`. -/
def rootConnectedComp {d : ℕ} (S : Set (TreeVertex d)) : Set (TreeVertex d) :=
  {v : TreeVertex d | ∀ u : TreeVertex d, u <+: v → u ∈ S}

/-- Finite root component $K_N(\omega)$ of $\mathcal{S}_N(\omega)$. -/
noncomputable def finiteDefectRootComp {d : ℕ} (N : ℕ) (ω : CookieSpace d) :
    Finset (TreeVertex d) := by
  classical
  exact (finiteDefectSet N ω).filter fun v ↦
    ∀ u ∈ (treeBall d (2 * N)), u <+: v → u ∈ finiteDefectSet N ω

/-- Infinite-horizon root component $K(\omega)$ of $S(\omega)$. -/
def defectRootComp {d : ℕ} (ω : CookieSpace d) : Set (TreeVertex d) :=
  rootConnectedComp (totalDefectSet ω)

theorem rootConnectedComp_def {d : ℕ} (S : Set (TreeVertex d)) :
    rootConnectedComp S = {v : TreeVertex d | ∀ u : TreeVertex d, u <+: v → u ∈ S} := by rfl

theorem defectRootComp_def {d : ℕ} (ω : CookieSpace d) :
    defectRootComp ω = rootConnectedComp (totalDefectSet ω) := by rfl

theorem mem_finiteDefectRootComp_iff {d N : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ finiteDefectRootComp N ω ↔
      ∀ u : TreeVertex d, u <+: v → u ∈ finiteDefectSet N ω := by
  classical
  simp only [finiteDefectRootComp, Finset.mem_filter]
  constructor
  · rintro ⟨hv, hpref⟩ u huv
    have hlen : u.length ≤ (2 * N) := by
      have hvlen : v.length ≤ 2 * N := by
        simpa [mem_treeBall_iff, vertexHeight_def] using finiteDefectSet_subset_ball N ω hv
      exact huv.length_le.trans hvlen
    exact hpref u (mem_treeBall_iff.mpr (by rw [vertexHeight_def]; exact hlen)) huv
  · intro hpref
    have hv : v ∈ finiteDefectSet N ω := hpref v List.prefix_rfl
    refine ⟨hv, fun u _ huv ↦ hpref u huv⟩

theorem finiteDefectRootComp_mono {d : ℕ} {M N : ℕ} (hMN : M ≤ N) (ω : CookieSpace d) :
    finiteDefectRootComp M ω ⊆ finiteDefectRootComp N ω := by
  intro v hv
  rw [mem_finiteDefectRootComp_iff] at hv ⊢
  intro u huv
  obtain ⟨n, hn, hmem⟩ := mem_finiteDefectSet_iff.mp (hv u huv)
  exact mem_finiteDefectSet_iff.mpr ⟨n, hn.trans hMN, hmem⟩

theorem finiteDefectRootComp_subset_defectRootComp {d : ℕ} (N : ℕ) (ω : CookieSpace d) :
    (finiteDefectRootComp N ω : Set (TreeVertex d)) ⊆ defectRootComp ω := by
  intro v hv u huv
  rw [Finset.mem_coe, mem_finiteDefectRootComp_iff] at hv
  obtain ⟨n, _, hmem⟩ := mem_finiteDefectSet_iff.mp (hv u huv)
  exact ⟨n, hmem⟩

theorem mem_defectRootComp_iff_exists_finiteDefectRootComp {d : ℕ} {ω : CookieSpace d}
    {v : TreeVertex d} :
    v ∈ defectRootComp ω ↔ ∃ N : ℕ, v ∈ finiteDefectRootComp N ω := by
  constructor
  · intro hv
    have htake : ∀ m ∈ Finset.range (v.length + 1),
        ∃ n : ℕ, v.take m ∈ posDefectSet n ω ∨ v.take m ∈ negDefectSet n ω :=
      fun m _ ↦ hv (v.take m) (List.take_prefix m v)
    choose fn hfn using htake
    let N : ℕ := (Finset.range (v.length + 1)).attach.sup fun m ↦ fn m.1 m.2
    refine ⟨N, mem_finiteDefectRootComp_iff.mpr fun u huv ↦ ?_⟩
    have hlen : u.length ∈ Finset.range (v.length + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le huv.length_le)
    have hu_eq : u = v.take u.length := by
      rcases huv with ⟨t, rfl⟩
      simp
    rw [hu_eq]
    have hleN : fn u.length hlen ≤ N :=
      Finset.le_sup (f := fun m : {x // x ∈ Finset.range (v.length + 1)} ↦ fn m.1 m.2)
        (Finset.mem_attach _ ⟨u.length, hlen⟩)
    exact mem_finiteDefectSet_iff.mpr ⟨fn u.length hlen, hleN, hfn u.length hlen⟩
  · rintro ⟨N, hN⟩
    exact finiteDefectRootComp_subset_defectRootComp N ω hN

theorem finiteDefectRootComp_connected {d N : ℕ} (ω : CookieSpace d)
    (hne : (finiteDefectRootComp N ω).Nonempty) :
    treeRoot d ∈ finiteDefectRootComp N ω ∧
      ((dAryTreeGraph d).induce (finiteDefectRootComp N ω : Set (TreeVertex d))).Connected := by
  have hroot : treeRoot d ∈ finiteDefectRootComp N ω := by
    obtain ⟨v, hv⟩ := hne
    rw [mem_finiteDefectRootComp_iff] at hv ⊢
    intro u hu
    have hu_root : u = treeRoot d := by
      have : u = [] := List.prefix_nil.mp (by simpa [treeRoot_def] using hu)
      simpa [treeRoot_def] using this
    subst hu_root
    exact hv (treeRoot d) (by simp [treeRoot_def])
  refine ⟨hroot, ?_⟩
  let G := (dAryTreeGraph d).induce (finiteDefectRootComp N ω : Set (TreeVertex d))
  have hreach_root : ∀ (k : ℕ) (v : TreeVertex d) (hv : v ∈ finiteDefectRootComp N ω),
      v.length = k → G.Reachable ⟨treeRoot d, hroot⟩ ⟨v, hv⟩ := by
    intro k
    induction k with
    | zero =>
      intro v hv hlen
      have hv_eq : v = treeRoot d := by
        rw [treeRoot_def]; exact List.eq_nil_of_length_eq_zero hlen
      subst hv_eq; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro v hv hlen
      have hne_root : v ≠ treeRoot d := by
        intro h; rw [h, treeRoot_def] at hlen; simp at hlen
      obtain ⟨i, hi⟩ := exists_treeChild_treeParent hne_root
      have hp_pref : treeParent v <+: v := ⟨[i], by simpa [treeChild_def] using hi.symm⟩
      have hp_mem : treeParent v ∈ finiteDefectRootComp N ω := by
        rw [mem_finiteDefectRootComp_iff] at hv ⊢
        intro u hu; exact hv u (hu.trans hp_pref)
      have hp_len : (treeParent v).length = k := by
        have h := vertexHeight_treeParent hne_root
        rw [vertexHeight_def, vertexHeight_def] at h; omega
      have hstep : G.Adj ⟨treeParent v, hp_mem⟩ ⟨v, hv⟩ :=
        dAryTreeGraph_adj_treeParent hne_root
      exact (ih (treeParent v) hp_mem hp_len).trans hstep.reachable
  have : Nonempty (finiteDefectRootComp N ω : Set (TreeVertex d)) := ⟨⟨treeRoot d, hroot⟩⟩
  exact ⟨fun u v ↦ (hreach_root u.1.length u.1 u.2 rfl).symm.trans
    (hreach_root v.1.length v.1 v.2 rfl)⟩

theorem finiteDefectRootComp_subset_finiteDefectSet {d N : ℕ} (ω : CookieSpace d) :
    finiteDefectRootComp N ω ⊆ finiteDefectSet N ω :=
  fun _ hv ↦ (mem_finiteDefectRootComp_iff.mp hv) _ List.prefix_rfl

private lemma prefix_append_singleton_or {α : Type*} {u v : List α} {a : α}
    (h : u <+: v ++ [a]) : u <+: v ∨ u = v ++ [a] := by
  rcases h with ⟨t, ht⟩
  cases t with
  | nil => exact Or.inr (by simpa using ht)
  | cons b t' =>
    left
    have hlen : u.length ≤ v.length := by
      have hl := congrArg List.length ht
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      omega
    have h1 : (u ++ b :: t').take u.length = u := by simp
    have h2 : (v ++ [a]).take u.length = v.take u.length := List.take_append_of_le_length hlen
    rw [← h1, ht, h2]
    exact List.take_prefix u.length v

theorem treeChild_mem_finiteDefectRootComp_of_mem {d N : ℕ} {ω : CookieSpace d}
    {v : TreeVertex d} (hv : v ∈ finiteDefectRootComp N ω) {i : Fin d}
    (hc : treeChild v i ∈ finiteDefectSet N ω) :
    treeChild v i ∈ finiteDefectRootComp N ω := by
  rw [mem_finiteDefectRootComp_iff] at hv ⊢
  intro u hu
  rcases prefix_append_singleton_or (by simpa [treeChild_def] using hu) with hpref | heq
  · exact hv u hpref
  · have hu_eq : u = treeChild v i := by simpa [treeChild_def] using heq
    rwa [hu_eq]

/-- For any `v ∉ totalDefectSet ω` and `n : ℕ` with `v.length ≤ 2 * n`, `gameValueAt n ω v` equals
`0` if `v` is even and `-1` if `v` is odd. -/
theorem gameValueAt_eq_default_of_notMem_totalDefectSet {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w)) {v : TreeVertex d}
    (hv_not : v ∉ totalDefectSet ω) {n : ℕ} (hn : v.length ≤ 2 * n) :
    gameValueAt n ω v = if Even v.length then 0 else -1 := by
  have hnot_pos : v ∉ posDefectSet n ω := fun h ↦ hv_not ⟨n, Or.inl h⟩
  have hnot_neg : v ∉ negDefectSet n ω := fun h ↦ hv_not ⟨n, Or.inr h⟩
  have hle0 : gameValueAt n ω v ≤ 0 := by
    by_contra hgt
    exact hnot_pos (mem_posDefectSet_iff.mpr ⟨hn, by omega⟩)
  have hge_m1 : -1 ≤ gameValueAt n ω v := by
    by_contra hlt
    exact hnot_neg (mem_negDefectSet_iff.mpr ⟨hn, by omega⟩)
  have hpar := even_gameValueAt_iff hd n hω hn
  by_cases hev : Even v.length
  · rw [ite_eq_left hev]
    rcases hpar.mpr hev with ⟨r, hr⟩
    omega
  · rw [ite_eq_right hev]
    have hodd : Odd (gameValueAt n ω v) :=
      Int.not_even_iff_odd.mp (mt hpar.mp hev)
    rcases hodd with ⟨r, hr⟩
    omega

/-- **Stabilization (`lem:stabilization`)**: if $d \ge 1$, edge cookies are $\pm 1$, and
$K(\omega) \subseteq B_{2N - 2}$ (with $N \ge 1$), then for all $n \ge N$, $V_n(v) = V_N(v)$ on
$K(\omega) \cup \partial K(\omega)$, and in particular $V_n(\omega) = V_N(\omega)$. -/
theorem gameValueAt_stabilizes_of_defectRootComp_subset_ball {d : ℕ} (hd : 1 ≤ d)
    {ω : CookieSpace d} (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w))
    {N : ℕ} (hN : 1 ≤ N)
    (hK : defectRootComp ω ⊆ (treeBall d (2 * N - 2) : Set (TreeVertex d))) :
    ∀ n : ℕ, N ≤ n → ∀ v : TreeVertex d,
      (v ∈ defectRootComp ω ∨ (v ≠ treeRoot d ∧ treeParent v ∈ defectRootComp ω)) →
      gameValueAt n ω v = gameValueAt N ω v := by
  intro n hn v hv
  have hv_len : v.length ≤ 2 * N - 1 := by
    rcases hv with hvK | ⟨hne, hpK⟩
    · have hvb : v ∈ treeBall d (2 * N - 2) := hK hvK
      rw [mem_treeBall_iff, vertexHeight_def] at hvb
      omega
    · have hpb : treeParent v ∈ treeBall d (2 * N - 2) := hK hpK
      rw [mem_treeBall_iff, vertexHeight_def] at hpb
      have hlen_p := vertexHeight_treeParent hne
      rw [vertexHeight_def, vertexHeight_def] at hlen_p
      omega
  have hrec : ∀ k : ℕ, ∀ w : TreeVertex d, (2 * N - 1) - w.length = k →
      (w ∈ defectRootComp ω ∨ (w ≠ treeRoot d ∧ treeParent w ∈ defectRootComp ω)) →
      gameValueAt n ω w = gameValueAt N ω w := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hk hw
      by_cases hwK : w ∈ defectRootComp ω
      · have hw_len : w.length ≤ 2 * N - 2 := by
          have hwb : w ∈ treeBall d (2 * N - 2) := hK hwK
          simpa [mem_treeBall_iff, vertexHeight_def] using hwb
        have hw_ltN : w.length < 2 * N := by omega
        have hw_ltn : w.length < 2 * n := by omega
        have hchild_eq : ∀ i : Fin d,
            childCookie ω w i + gameValueAt n ω (treeChild w i) =
              childCookie ω w i + gameValueAt N ω (treeChild w i) := by
          intro i
          have hci_mem : treeChild w i ∈ defectRootComp ω ∨
              (treeChild w i ≠ treeRoot d ∧ treeParent (treeChild w i) ∈ defectRootComp ω) :=
            Or.inr ⟨treeChild_ne_treeRoot w i, by simpa using hwK⟩
          have ihc := ih ((2 * N - 1) - (treeChild w i).length)
            (by simp [treeChild_def]; omega) (treeChild w i) rfl hci_mem
          rw [ihc]
        rcases isEvenVertex_or_isOddVertex w with heven | hodd
        · rw [gameValueAt_def, gameValueAt_def,
            horizonGameValue_even_eq_max' hd (fun _ ↦ 0) ω hw_ltn heven,
            horizonGameValue_even_eq_max' hd (fun _ ↦ 0) ω hw_ltN heven]
          congr 1
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨i, rfl⟩
          · exact ⟨i, by rw [← gameValueAt_def, ← gameValueAt_def, hchild_eq i]⟩
          · exact ⟨i, by rw [← gameValueAt_def, ← gameValueAt_def, hchild_eq i]⟩
        · rw [gameValueAt_def, gameValueAt_def,
            horizonGameValue_odd_eq_min' hd (fun _ ↦ 0) ω hw_ltn hodd,
            horizonGameValue_odd_eq_min' hd (fun _ ↦ 0) ω hw_ltN hodd]
          congr 1
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨i, rfl⟩
          · exact ⟨i, by rw [← gameValueAt_def, ← gameValueAt_def, hchild_eq i]⟩
          · exact ⟨i, by rw [← gameValueAt_def, ← gameValueAt_def, hchild_eq i]⟩
      · have hw_not_S : w ∉ totalDefectSet ω := by
          rcases hw with hwK' | ⟨hne, hpK⟩
          · exact (hwK hwK').elim
          · intro hwS
            apply hwK
            intro u hu
            rcases hu with ⟨t, ht⟩
            cases t with
            | nil =>
              have huw : u = w := by simpa using ht
              rwa [huw]
            | cons a t' =>
              have hu_pref_p : u <+: treeParent w := by
                have hlen_u : u.length ≤ (treeParent w).length := by
                  have hlen_w := vertexHeight_treeParent hne
                  rw [vertexHeight_def, vertexHeight_def] at hlen_w
                  have hlen_ht := congrArg List.length ht
                  simp only [List.length_append, List.length_cons] at hlen_ht
                  omega
                have hpref_w : u <+: w := ⟨a :: t', ht⟩
                obtain ⟨i, hi⟩ := exists_treeChild_treeParent hne
                have heq_w : w = treeParent w ++ [i] := by simpa [treeChild_def] using hi
                rw [heq_w] at hpref_w
                rcases prefix_append_singleton_or hpref_w with hp | heq
                · exact hp
                · have hl := congrArg List.length heq
                  simp only [List.length_append, List.length_singleton] at hl
                  omega
              exact hpK u hu_pref_p
        have hw_len : w.length ≤ 2 * N - 1 := by
          rcases hw with hwK' | ⟨hne, hpK⟩
          · exact (hwK hwK').elim
          · have hpb : treeParent w ∈ treeBall d (2 * N - 2) := hK hpK
            rw [mem_treeBall_iff, vertexHeight_def] at hpb
            have hlen_w := vertexHeight_treeParent hne
            rw [vertexHeight_def, vertexHeight_def] at hlen_w
            omega
        rw [gameValueAt_eq_default_of_notMem_totalDefectSet hd hω hw_not_S (by omega),
          gameValueAt_eq_default_of_notMem_totalDefectSet hd hω hw_not_S (by omega)]
  exact hrec _ v rfl hv

theorem gameValue_stabilizes_of_defectRootComp_subset_ball {d : ℕ} (hd : 1 ≤ d)
    {ω : CookieSpace d} (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w))
    {N : ℕ} (hN : 1 ≤ N)
    (hK : defectRootComp ω ⊆ (treeBall d (2 * N - 2) : Set (TreeVertex d))) :
    ∀ n : ℕ, N ≤ n → gameValue n ω = gameValue N ω := by
  intro n hn
  by_cases hroot : treeRoot d ∈ defectRootComp ω
  · simpa [gameValue_def] using
      gameValueAt_stabilizes_of_defectRootComp_subset_ball hd hω hN hK n hn (treeRoot d)
        (Or.inl hroot)
  · have hnotS : treeRoot d ∉ totalDefectSet ω := fun hS ↦ by
      apply hroot
      intro u hu
      have hu_eq : u = treeRoot d := by
        have := List.prefix_nil.mp (by simpa [treeRoot_def] using hu)
        simpa [treeRoot_def] using this
      rwa [hu_eq]
    have h1 := gameValueAt_eq_default_of_notMem_totalDefectSet hd hω hnotS
      (n := n) (by simp [treeRoot_def])
    have h2 := gameValueAt_eq_default_of_notMem_totalDefectSet hd hω hnotS
      (n := N) (by simp [treeRoot_def])
    simp only [gameValue_def, treeRoot_def, List.length_nil, Even.zero, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2]


end Papers.arxiv_2605_11539
