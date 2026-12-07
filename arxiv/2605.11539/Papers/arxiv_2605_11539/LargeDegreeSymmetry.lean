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

public import Papers.arxiv_2605_11539.LargeDegree

import Mathlib.Tactic

/-!
# Large-Degree Reflection Symmetry, Fixed Point, and Endogenous Invariant RTP

This module formalizes the reflection symmetry of the limiting distribution for $d \ge 15$
(`thm:R-symmetry`), the reflection fixed-point property in Theorem 1.4(iii) (`thm:fixed-points`),
and the invariant recursive tree process (RTP) and endogeny corollary from Section 1.1 and
Section 4.1 of Angel, Ray, and Spinka (`arXiv:2605.11539v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11539.ae_eventually_eq_oddHorizonGameValueAt`,
  `Papers.arxiv_2605_11539.tendsto_oddHorizonGameValueAt_ae`: almost-sure eventual equality
  $V'_n(v) = V_n(v) + 1$ and convergence $V'_n(v) \to V_\infty(v) + 1$ for $d \ge 15$.
* `Papers.arxiv_2605_11539.limitChildGameCdf`,
  `Papers.arxiv_2605_11539.identDistrib_limitGameValue_neg_child_sub_one`,
  `Papers.arxiv_2605_11539.thm_R_symmetry`,
  `Papers.arxiv_2605_11539.psiOp_limitGameCdf_eq`,
  `Papers.arxiv_2605_11539.phiPrimeOp_limitGameCdf_eq_reflectOp`,
  `Papers.arxiv_2605_11539.exists_evenIntCdf_fixedPoint_reflect_of_fifteen_le`: reflection
  symmetry $V_\infty(\rho) \stackrel{d}{=} -V_\infty(u) - 1$, CDF identities
  $F = \Phi F' = R F'$, $F' = \Phi' F = R F$, and Theorem 1.4(iii) reflection fixed point.
* `Papers.arxiv_2605_11539.twoStepMinMaxOp`,
  `Papers.arxiv_2605_11539.ballEdges`,
  `Papers.arxiv_2605_11539.IsInvariantMinMaxRTP`,
  `Papers.arxiv_2605_11539.IsEndogenousRTP`,
  `Papers.arxiv_2605_11539.isInvariantMinMaxRTP_limitGameValueAt`,
  `Papers.arxiv_2605_11539.ae_eq_limitGameValue_comp_of_isInvariantMinMaxRTP`,
  `Papers.arxiv_2605_11539.isEndogenousRTP_of_isInvariantMinMaxRTP`,
  `Papers.arxiv_2605_11539.isEndogenousRTP_limitGameValueAt`: the two-step min-max RDE,
  invariant RTP formulation, canonical realization on `CookieSpace d`, and endogeny for all
  invariant RTPs with the limiting law for $d \ge 15$.

## Source correspondence

* Section 1.1, Corollary (`minmax_tree.tex`, lines 194–225): invariant RTP for the two-step
  min-max RDE and endogeny for $d \ge 15$.
* Section 1, Theorem 1.4(iii) (`thm:fixed-points`, `minmax_tree.tex`, lines 114–116) and
  Section 4.1, Theorem 4.4 (`thm:R-symmetry`, `minmax_tree.tex`, lines 607–621).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11539

/-! ### 1. Shifted Odd-Horizon Comparison and Almost-Sure Convergence ($d \ge 15$) -/

private lemma horizonGameValue_const_shift {d : ℕ} (hd : 1 ≤ d) (c : ℤ) (m : ℕ)
    (ω : CookieSpace d) (v : TreeVertex d) :
    horizonGameValue (fun _ ↦ c) m ω v = horizonGameValue (fun _ ↦ 0) m ω v + c := by
  have hrec : ∀ k (w : TreeVertex d), m - w.length = k →
      horizonGameValue (fun _ ↦ c) m ω w = horizonGameValue (fun _ ↦ 0) m ω w + c := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hk
      by_cases hw : m ≤ w.length
      · rw [horizonGameValue_of_le _ _ hw, horizonGameValue_of_le _ _ hw, zero_add]
      · have hwlt : w.length < m := Nat.lt_of_not_ge hw
        have hchild : ∀ i : Fin d,
            childCookie ω w i + horizonGameValue (fun _ ↦ c) m ω (treeChild w i) =
              (childCookie ω w i + horizonGameValue (fun _ ↦ 0) m ω (treeChild w i)) + c := by
          intro i
          rw [ih (m - (treeChild w i).length) (by simp [treeChild_def]; omega) _ rfl]
          ring
        rcases isEvenVertex_or_isOddVertex w with heven | hodd
        · rw [horizonGameValue_even_eq_sup hd _ _ hwlt heven,
            horizonGameValue_even_eq_sup hd _ _ hwlt heven]
          apply le_antisymm
          · exact Finset.sup'_le _ _ fun i _ ↦ by
              rw [hchild i]
              exact add_le_add_left (Finset.le_sup' (f := fun j ↦
                childCookie ω w j + horizonGameValue (fun _ ↦ 0) m ω (treeChild w j))
                (Finset.mem_univ i)) c
          · refine le_sub_iff_add_le.mp (Finset.sup'_le _ _ fun i _ ↦ ?_)
            rw [le_sub_iff_add_le, ← hchild i]
            exact Finset.le_sup' (f := fun j ↦
              childCookie ω w j + horizonGameValue (fun _ ↦ c) m ω (treeChild w j))
              (Finset.mem_univ i)
        · rw [horizonGameValue_odd_eq_inf hd _ _ hwlt hodd,
            horizonGameValue_odd_eq_inf hd _ _ hwlt hodd]
          apply le_antisymm
          · refine sub_le_iff_le_add.mp (Finset.le_inf' _ _ fun i _ ↦ ?_)
            rw [sub_le_iff_le_add, ← hchild i]
            exact Finset.inf'_le (f := fun j ↦
              childCookie ω w j + horizonGameValue (fun _ ↦ c) m ω (treeChild w j))
              (Finset.mem_univ i)
          · exact Finset.le_inf' _ _ fun i _ ↦ by
              rw [hchild i]
              exact add_le_add_left (Finset.inf'_le (f := fun j ↦
                childCookie ω w j + horizonGameValue (fun _ ↦ 0) m ω (treeChild w j))
                (Finset.mem_univ i)) c
  exact hrec _ v rfl

private lemma oddHorizonGameValueAt_sub_one_eq_horizon {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    (ω : CookieSpace d) (v : TreeVertex d) :
    oddHorizonGameValueAt n ω v - 1 = horizonGameValue (fun _ ↦ -1) (2 * n + 1) ω v := by
  rw [oddHorizonGameValueAt_def, horizonGameValue_const_shift hd (-1) (2 * n + 1) ω v,
    sub_eq_add_neg]

private lemma even_oddHorizonGameValueAt_sub_one_iff {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {ω : CookieSpace d} (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w))
    {v : TreeVertex d} (hv : v.length ≤ 2 * n + 1) :
    Even (oddHorizonGameValueAt n ω v - 1) ↔ Even v.length := by
  rw [oddHorizonGameValueAt_sub_one_eq_horizon hd n ω v]
  exact even_horizonGameValue_iff hd (fun _ ↦ -1) hω (fun _ _ ↦ by
    have h1 : ¬Even (-1 : ℤ) := by decide
    have h2 : ¬Even (2 * n + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨n, rfl⟩
    exact iff_of_false h1 h2) hv

private lemma defectPosSetRad_gameValueAt_oddRad_eq {d : ℕ} (n : ℕ) (ω : CookieSpace d) :
    defectPosSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω =
      posDefectSet n ω := by
  ext v
  simp only [mem_defectPosSetRad_iff, mem_posDefectSet_iff]
  constructor
  · rintro ⟨hlen, hpos⟩
    refine ⟨?_, hpos⟩
    by_contra hgt
    have hge : 2 * n ≤ v.length := by omega
    have h0 : gameValueAt n ω v = 0 := by rw [gameValueAt_def, horizonGameValue_of_le _ _ hge]
    omega
  · rintro ⟨hlen, hpos⟩
    exact ⟨by omega, hpos⟩

private lemma defectNegSetRad_gameValueAt_oddRad_eq {d : ℕ} (n : ℕ) (ω : CookieSpace d) :
    defectNegSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω =
      negDefectSet n ω := by
  ext v
  simp only [mem_defectNegSetRad_iff, mem_negDefectSet_iff]
  constructor
  · rintro ⟨hlen, hneg⟩
    refine ⟨?_, hneg⟩
    by_contra hgt
    have hge : 2 * n ≤ v.length := by omega
    have h0 : gameValueAt n ω v = 0 := by rw [gameValueAt_def, horizonGameValue_of_le _ _ hge]
    omega
  · rintro ⟨hlen, hneg⟩
    exact ⟨by omega, hneg⟩

private lemma gameValueAt_oddRad_boundary_rules {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {ω : CookieSpace d}
    (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w)) :
    (∀ {v}, v ∈ defectPosSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω →
      IsEvenVertex v →
      ∃ u ∈ treeChildren v,
        u ∈ defectPosSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω) ∧
    (∀ {v}, v ∈ defectNegSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω →
      IsOddVertex v →
      ∃ u ∈ treeChildren v,
        u ∈ defectNegSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω) ∧
    (∀ {v u}, v ∈ defectPosSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω →
      IsOddVertex v → u ∈ treeChildren v →
      u ∉ defectPosSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω →
      edgeCookie ω u = 1) ∧
    (∀ {v u}, v ∈ defectNegSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω →
      IsEvenVertex v → u ∈ treeChildren v →
      u ∉ defectNegSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω →
      edgeCookie ω u = -1) := by
  simp only [defectPosSetRad_gameValueAt_oddRad_eq, defectNegSetRad_gameValueAt_oddRad_eq]
  exact ⟨fun hv he ↦ cl_boundary_values_pos_even hd hω hv he,
    fun hv ho ↦ cl_boundary_values_neg_odd hd hω hv ho,
    fun hv ho hu hun ↦ (cl_boundary_values_pos_odd hd hω hv ho hu hun).2,
    fun hv he hu hun ↦ (cl_boundary_values_neg_even hd hω hv he hu hun).2⟩

private lemma oddHorizonSubOne_boundary_rules {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {ω : CookieSpace d}
    (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w)) :
    let rad := fun m : ℕ ↦ 2 * m + 1
    let W₂ := fun m (η : CookieSpace d) (v : TreeVertex d) ↦ oddHorizonGameValueAt m η v - 1
    (∀ {v}, v ∈ defectPosSetRad rad W₂ n ω → IsEvenVertex v →
      ∃ u ∈ treeChildren v, u ∈ defectPosSetRad rad W₂ n ω) ∧
    (∀ {v}, v ∈ defectNegSetRad rad W₂ n ω → IsOddVertex v →
      ∃ u ∈ treeChildren v, u ∈ defectNegSetRad rad W₂ n ω) ∧
    (∀ {v u}, v ∈ defectPosSetRad rad W₂ n ω → IsOddVertex v → u ∈ treeChildren v →
      u ∉ defectPosSetRad rad W₂ n ω → edgeCookie ω u = 1) ∧
    (∀ {v u}, v ∈ defectNegSetRad rad W₂ n ω → IsEvenVertex v → u ∈ treeChildren v →
      u ∉ defectNegSetRad rad W₂ n ω → edgeCookie ω u = -1) := by
  intro rad W₂
  have hW₂_eq : ∀ w : TreeVertex d, W₂ n ω w = horizonGameValue (fun _ ↦ -1) (2 * n + 1) ω w :=
    fun w ↦ oddHorizonGameValueAt_sub_one_eq_horizon hd n ω w
  have hpar : ∀ {w : TreeVertex d}, w.length ≤ 2 * n + 1 → (Even (W₂ n ω w) ↔ Even w.length) :=
    fun hw ↦ even_oddHorizonGameValueAt_sub_one_iff hd n hω hw
  have hlt_of_pos : ∀ {v : TreeVertex d}, v ∈ defectPosSetRad rad W₂ n ω → v.length < 2 * n + 1 :=
    fun {v} hv ↦ by
      obtain ⟨hlen, hpos⟩ := mem_defectPosSetRad_iff.mp hv
      dsimp only [rad] at hlen
      rcases eq_or_lt_of_le hlen with heq | hlt
      · have hval : W₂ n ω v = -1 := by
          rw [hW₂_eq, horizonGameValue_of_le _ _ (by omega)]
        omega
      · exact hlt
  have hlt_of_neg : ∀ {v : TreeVertex d}, v ∈ defectNegSetRad rad W₂ n ω → v.length < 2 * n + 1 :=
    fun {v} hv ↦ by
      obtain ⟨hlen, hneg⟩ := mem_defectNegSetRad_iff.mp hv
      dsimp only [rad] at hlen
      rcases eq_or_lt_of_le hlen with heq | hlt
      · have hval : W₂ n ω v = -1 := by
          rw [hW₂_eq, horizonGameValue_of_le _ _ (by omega)]
        omega
      · exact hlt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv heven
    obtain ⟨hlen, hpos⟩ := mem_defectPosSetRad_iff.mp hv
    have hvlt : v.length < 2 * n + 1 := hlt_of_pos hv
    have hge2 : 2 ≤ W₂ n ω v := by
      have hev_len : Even v.length := by simpa [isEvenVertex_iff, vertexHeight_def] using heven
      rcases (hpar hlen).mpr hev_len with ⟨r, hr⟩
      omega
    have hmax := horizonGameValue_even_eq_max' hd (fun _ ↦ -1) ω hvlt heven
    set S := Finset.univ.image fun i : Fin d ↦ childCookie ω v i + W₂ n ω (treeChild v i)
    have hne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem S hne)
    have hval_eq : W₂ n ω v = S.max' hne := by
      rw [hW₂_eq, hmax]
      congr 1
      ext z
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨j, rfl⟩ <;> exact ⟨j, by rw [hW₂_eq]⟩
    have hcook : childCookie ω v i ≤ 1 := by
      rw [← edgeCookie_treeChild_eq_childCookie]
      rcases (isCookieVal_def _).mp (hω (treeChild v i)) with h1 | hm1 <;> omega
    exact ⟨treeChild v i, mem_treeChildren_iff.mpr ⟨i, rfl⟩,
      mem_defectPosSetRad_iff.mpr ⟨by simp [treeChild_def, rad]; omega, by omega⟩⟩
  · intro v hv hodd
    obtain ⟨hlen, hneg⟩ := mem_defectNegSetRad_iff.mp hv
    have hvlt : v.length < 2 * n + 1 := hlt_of_neg hv
    have hle_m3 : W₂ n ω v ≤ -3 := by
      have hodd_v : ¬Even v.length := by
        simpa [isEvenVertex_iff, vertexHeight_def] using not_isEvenVertex_iff.mpr hodd
      have hodd_W : Odd (W₂ n ω v) := Int.not_even_iff_odd.mp (mt (hpar hlen).mp hodd_v)
      rcases hodd_W with ⟨r, hr⟩
      omega
    have hmin := horizonGameValue_odd_eq_min' hd (fun _ ↦ -1) ω hvlt hodd
    set S := Finset.univ.image fun i : Fin d ↦ childCookie ω v i + W₂ n ω (treeChild v i)
    have hne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hne)
    have hval_eq : W₂ n ω v = S.min' hne := by
      rw [hW₂_eq, hmin]
      congr 1
      ext z
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨j, rfl⟩ <;> exact ⟨j, by rw [hW₂_eq]⟩
    have hcook : -1 ≤ childCookie ω v i := by
      rw [← edgeCookie_treeChild_eq_childCookie]
      rcases (isCookieVal_def _).mp (hω (treeChild v i)) with h1 | hm1 <;> omega
    exact ⟨treeChild v i, mem_treeChildren_iff.mpr ⟨i, rfl⟩,
      mem_defectNegSetRad_iff.mpr ⟨by simp [treeChild_def, rad]; omega, by omega⟩⟩
  · intro v u hv hodd hu hu_not
    obtain ⟨hlen, hpos⟩ := mem_defectPosSetRad_iff.mp hv
    obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu
    have hvlt : v.length < 2 * n + 1 := hlt_of_pos hv
    have hge1 : 1 ≤ W₂ n ω v := by omega
    have hmin := horizonGameValue_odd_eq_min' hd (fun _ ↦ -1) ω hvlt hodd
    have hchild_ge : 1 ≤ childCookie ω v i + W₂ n ω (treeChild v i) := by
      have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem
        (fun j : Fin d ↦ childCookie ω v j + horizonGameValue (fun _ ↦ -1) (2 * n + 1) ω
          (treeChild v j)) (Finset.mem_univ i))
      rw [hW₂_eq] at hge1 ⊢
      omega
    have huc_len : (treeChild v i).length ≤ 2 * n + 1 := by simp [treeChild_def]; omega
    have huc_le0 : W₂ n ω (treeChild v i) ≤ 0 := by
      by_contra hgt
      exact hu_not (mem_defectPosSetRad_iff.mpr ⟨huc_len, by omega⟩)
    have hcook : edgeCookie ω (treeChild v i) = 1 ∨ edgeCookie ω (treeChild v i) = -1 :=
      (isCookieVal_def _).mp (hω (treeChild v i))
    rw [edgeCookie_treeChild_eq_childCookie] at hcook ⊢
    rcases hcook with h1 | hm1 <;> omega
  · intro v u hv heven hu hu_not
    obtain ⟨hlen, hneg⟩ := mem_defectNegSetRad_iff.mp hv
    obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu
    have hvlt : v.length < 2 * n + 1 := hlt_of_neg hv
    have hle_m2 : W₂ n ω v ≤ -2 := by omega
    have hmax := horizonGameValue_even_eq_max' hd (fun _ ↦ -1) ω hvlt heven
    have hchild_le : childCookie ω v i + W₂ n ω (treeChild v i) ≤ -2 := by
      have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem
        (fun j : Fin d ↦ childCookie ω v j + horizonGameValue (fun _ ↦ -1) (2 * n + 1) ω
          (treeChild v j)) (Finset.mem_univ i))
      rw [hW₂_eq] at hle_m2 ⊢
      omega
    have huc_len : (treeChild v i).length ≤ 2 * n + 1 := by simp [treeChild_def]; omega
    have huc_ge_m1 : -1 ≤ W₂ n ω (treeChild v i) := by
      by_contra hlt'
      exact hu_not (mem_defectNegSetRad_iff.mpr ⟨huc_len, by omega⟩)
    have hcook : edgeCookie ω (treeChild v i) = 1 ∨ edgeCookie ω (treeChild v i) = -1 :=
      (isCookieVal_def _).mp (hω (treeChild v i))
    rw [edgeCookie_treeChild_eq_childCookie] at hcook ⊢
    rcases hcook with h1 | hm1 <;> omega

private lemma prefix_append_singleton_or' {α : Type*} {u v : List α} {a : α}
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

private lemma oddHorizonSubOne_eq_gameValueAt_of_jointComp_subset_ball {d : ℕ} (hd : 1 ≤ d)
    {ω : CookieSpace d} (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w))
    {N : ℕ} (hN : 1 ≤ N)
    (hK : rootConnectedComp {v | ∃ n : ℕ,
        v ∈ defectPosSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω ∨
        v ∈ defectNegSetRad (fun m ↦ 2 * m + 1) (fun m η v ↦ gameValueAt m η v) n ω ∨
        v ∈ defectPosSetRad (fun m ↦ 2 * m + 1)
          (fun m η v ↦ oddHorizonGameValueAt m η v - 1) n ω ∨
        v ∈ defectNegSetRad (fun m ↦ 2 * m + 1)
          (fun m η v ↦ oddHorizonGameValueAt m η v - 1) n ω} ⊆
        (treeBall d (2 * N - 2) : Set (TreeVertex d))) :
    ∀ n : ℕ, N ≤ n →
      oddHorizonGameValueAt n ω (treeRoot d) = gameValueAt n ω (treeRoot d) + 1 := by
  let rad : ℕ → ℕ := fun m ↦ 2 * m + 1
  let W₁ : ℕ → CookieSpace d → TreeVertex d → ℤ := fun m η v ↦ gameValueAt m η v
  let W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ := fun m η v ↦ oddHorizonGameValueAt m η v - 1
  let S : Set (TreeVertex d) := {v | ∃ n : ℕ,
    v ∈ defectPosSetRad rad W₁ n ω ∨ v ∈ defectNegSetRad rad W₁ n ω ∨
    v ∈ defectPosSetRad rad W₂ n ω ∨ v ∈ defectNegSetRad rad W₂ n ω}
  let K : Set (TreeVertex d) := rootConnectedComp S
  have hdef : ∀ {w : TreeVertex d} {n : ℕ}, w ∉ S → w.length ≤ 2 * n →
      W₂ n ω w = W₁ n ω w := by
    intro w n hw hlen
    have h1 : -1 ≤ W₁ n ω w ∧ W₁ n ω w ≤ 0 := by
      constructor
      · by_contra hlt
        exact hw ⟨n, Or.inr (Or.inl
          (mem_defectNegSetRad_iff.mpr ⟨by dsimp [rad]; omega, by omega⟩))⟩
      · by_contra hgt
        exact hw ⟨n, Or.inl (mem_defectPosSetRad_iff.mpr ⟨by dsimp [rad]; omega, by omega⟩)⟩
    have h2 : -1 ≤ W₂ n ω w ∧ W₂ n ω w ≤ 0 := by
      constructor
      · by_contra hlt
        exact hw ⟨n, Or.inr (Or.inr (Or.inr
          (mem_defectNegSetRad_iff.mpr ⟨by dsimp [rad]; omega, by omega⟩)))⟩
      · by_contra hgt
        exact hw ⟨n, Or.inr (Or.inr (Or.inl
          (mem_defectPosSetRad_iff.mpr ⟨by dsimp [rad]; omega, by omega⟩)))⟩
    have hp1 : Even (W₁ n ω w) ↔ Even w.length := even_gameValueAt_iff hd n hω hlen
    have hp2 : Even (W₂ n ω w) ↔ Even w.length :=
      even_oddHorizonGameValueAt_sub_one_iff hd n hω (by omega)
    by_cases hev : Even w.length
    · rcases hp1.mpr hev with ⟨r₁, hr₁⟩
      rcases hp2.mpr hev with ⟨r₂, hr₂⟩
      omega
    · rcases Int.not_even_iff_odd.mp (mt hp1.mp hev) with ⟨r₁, hr₁⟩
      rcases Int.not_even_iff_odd.mp (mt hp2.mp hev) with ⟨r₂, hr₂⟩
      omega
  intro n hn
  suffices hsub1 : W₂ n ω (treeRoot d) = W₁ n ω (treeRoot d) by
    dsimp [W₁, W₂] at hsub1
    omega
  by_cases hroot : treeRoot d ∈ K
  · have hrec : ∀ k : ℕ, ∀ w : TreeVertex d, (2 * N - 1) - w.length = k →
        (w ∈ K ∨ (w ≠ treeRoot d ∧ treeParent w ∈ K)) → W₂ n ω w = W₁ n ω w := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro w hk hw
        by_cases hwK : w ∈ K
        · have hw_len : w.length ≤ 2 * N - 2 := by
            have hwb : w ∈ treeBall d (2 * N - 2) := hK hwK
            simpa [mem_treeBall_iff, vertexHeight_def] using hwb
          have hw_ltn : w.length < 2 * n := by omega
          have hw_ltn2 : w.length < 2 * n + 1 := by omega
          have hchild_eq : ∀ i : Fin d,
              childCookie ω w i + W₂ n ω (treeChild w i) =
                childCookie ω w i + W₁ n ω (treeChild w i) := by
            intro i
            have hci_mem : treeChild w i ∈ K ∨
                (treeChild w i ≠ treeRoot d ∧ treeParent (treeChild w i) ∈ K) :=
              Or.inr ⟨treeChild_ne_treeRoot w i, by simpa using hwK⟩
            rw [ih ((2 * N - 1) - (treeChild w i).length)
              (by simp [treeChild_def]; omega) (treeChild w i) rfl hci_mem]
          rcases isEvenVertex_or_isOddVertex w with heven | hodd
          · dsimp only [W₁, W₂] at hchild_eq ⊢
            rw [oddHorizonGameValueAt_sub_one_eq_horizon hd n ω w, gameValueAt_def,
              horizonGameValue_even_eq_sup hd _ _ hw_ltn2 heven,
              horizonGameValue_even_eq_sup hd _ _ hw_ltn heven]
            refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
            rw [← oddHorizonGameValueAt_sub_one_eq_horizon hd n ω (treeChild w i),
              ← gameValueAt_def]
            exact hchild_eq i
          · dsimp only [W₁, W₂] at hchild_eq ⊢
            rw [oddHorizonGameValueAt_sub_one_eq_horizon hd n ω w, gameValueAt_def,
              horizonGameValue_odd_eq_inf hd _ _ hw_ltn2 hodd,
              horizonGameValue_odd_eq_inf hd _ _ hw_ltn hodd]
            refine Finset.inf'_congr _ rfl fun i _ ↦ ?_
            rw [← oddHorizonGameValueAt_sub_one_eq_horizon hd n ω (treeChild w i),
              ← gameValueAt_def]
            exact hchild_eq i
        · have hw_not_S : w ∉ S := by
            rcases hw with hwK' | ⟨hne, hpK⟩
            · exact (hwK hwK').elim
            · intro hwS
              apply hwK
              dsimp only [K]
              rw [rootConnectedComp_def]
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
                  obtain ⟨i, hi⟩ := exists_treeChild_treeParent hne
                  have heq_w : w = treeParent w ++ [i] := by simpa [treeChild_def] using hi
                  have hpref_w : u <+: treeParent w ++ [i] := by rw [← heq_w]; exact ⟨a :: t', ht⟩
                  rcases prefix_append_singleton_or' hpref_w with hp | heq
                  · exact hp
                  · have hl := congrArg List.length heq
                    simp only [List.length_append, List.length_singleton] at hl
                    omega
                dsimp only [K] at hpK
                rw [rootConnectedComp_def] at hpK
                exact hpK u hu_pref_p
          have hw_len : w.length ≤ 2 * N - 1 := by
            rcases hw with hwK' | ⟨hne, hpK⟩
            · exact (hwK hwK').elim
            · have hpb : treeParent w ∈ treeBall d (2 * N - 2) := hK hpK
              rw [mem_treeBall_iff, vertexHeight_def] at hpb
              have hlen_w := vertexHeight_treeParent hne
              rw [vertexHeight_def, vertexHeight_def] at hlen_w
              omega
          exact hdef hw_not_S (by omega)
    exact hrec _ (treeRoot d) rfl (Or.inl hroot)
  · have hnotS : treeRoot d ∉ S := fun hS ↦ by
      apply hroot
      dsimp only [K]
      rw [rootConnectedComp_def]
      intro u hu
      have hu_eq : u = treeRoot d := by
        have := List.prefix_nil.mp (by simpa [treeRoot_def] using hu)
        simpa [treeRoot_def] using this
      rwa [hu_eq]
    exact hdef hnotS (by simp [treeRoot_def])

/-- For $d \ge 15$, almost surely eventually $V'_n(\rho) = V_n(\rho) + 1$. -/
theorem ae_eventually_eq_oddHorizonGameValueAt_root {d : ℕ} (hd : 15 ≤ d) :
    ∀ᵐ ω ∂(cookieMeasure d),
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        oddHorizonGameValueAt n ω (treeRoot d) = gameValueAt n ω (treeRoot d) + 1 := by
  have hd1 : 1 ≤ d := by omega
  have hmono : Monotone (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp; omega
  have hae := ae_finite_pairRootCompRad hd (fun m ↦ 2 * m + 1) hmono
    (fun m η v ↦ gameValueAt m η v) (fun m η v ↦ oddHorizonGameValueAt m η v - 1)
    (fun hω ↦ gameValueAt_oddRad_boundary_rules hd1 hω)
    (fun hω ↦ oddHorizonSubOne_boundary_rules hd1 hω)
  filter_upwards [ae_forall_isCookieVal_edgeCookie d, hae] with ω hω ⟨N, hN, hK⟩
  exact ⟨N, oddHorizonSubOne_eq_gameValueAt_of_jointComp_subset_ball hd1 hω hN hK⟩

private lemma oddHorizonGameValueAt_eq_subtreeShift {d : ℕ} {n j : ℕ} (hj : j ≤ n)
    (ω : CookieSpace d) {u : TreeVertex d} (hu : u.length = 2 * j) :
    oddHorizonGameValueAt n ω u =
      oddHorizonGameValueAt (n - j) (subtreeShift u ω) (treeRoot d) := by
  rw [oddHorizonGameValueAt_def, oddHorizonGameValueAt_def]
  have h1 := horizonGameValue_subtreeShift_even (fun _ : TreeVertex d ↦ (0 : ℤ))
    (m := 2 * n + 1) ω (by rw [hu]; exact even_two_mul j) (treeRoot d)
  have hlen : 2 * n + 1 - u.length = 2 * (n - j) + 1 := by omega
  rw [hlen] at h1
  simpa [treeRoot_def] using h1.symm

/-- For $d \ge 15$ and every vertex $v \in \mathbb{T}_d$, almost surely eventually
$V'_n(v) = V_n(v) + 1$. -/
theorem ae_eventually_eq_oddHorizonGameValueAt {d : ℕ} (hd : 15 ≤ d) (v : TreeVertex d) :
    ∀ᵐ ω ∂(cookieMeasure d),
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → oddHorizonGameValueAt n ω v = gameValueAt n ω v + 1 := by
  have hd1 : 1 ≤ d := by omega
  rcases isEvenVertex_or_isOddVertex v with heven | hodd
  · obtain ⟨j, hj⟩ := by simpa [isEvenVertex_iff, vertexHeight_def] using heven
    have hj' : v.length = 2 * j := by omega
    have hmp := measurePreserving_subtreeShift (d := d) v
    have hae := hmp.quasiMeasurePreserving.ae (ae_eventually_eq_oddHorizonGameValueAt_root hd)
    filter_upwards [hae] with ω ⟨N, hN⟩
    refine ⟨N + j, fun n hn ↦ ?_⟩
    rw [oddHorizonGameValueAt_eq_subtreeShift (j := j) (by omega) ω hj',
      gameValueAt_eq_gameValue_subtreeShift (j := j) ω hj', gameValue_def]
    exact hN (n - j) (by omega)
  · have hae_children : ∀ i : Fin d, ∀ᵐ ω ∂(cookieMeasure d),
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          oddHorizonGameValueAt n ω (treeChild v i) = gameValueAt n ω (treeChild v i) + 1 := by
      intro i
      have hchild_even : IsEvenVertex (treeChild v i) := isEvenVertex_treeChild_iff.mpr hodd
      obtain ⟨j, hj⟩ := by simpa [isEvenVertex_iff, vertexHeight_def] using hchild_even
      have hj' : (treeChild v i).length = 2 * j := by omega
      have hmp := measurePreserving_subtreeShift (d := d) (treeChild v i)
      have hae := hmp.quasiMeasurePreserving.ae (ae_eventually_eq_oddHorizonGameValueAt_root hd)
      filter_upwards [hae] with ω ⟨N, hN⟩
      refine ⟨N + j, fun n hn ↦ ?_⟩
      rw [oddHorizonGameValueAt_eq_subtreeShift (j := j) (by omega) ω hj',
        gameValueAt_eq_gameValue_subtreeShift (j := j) ω hj', gameValue_def]
      exact hN (n - j) (by omega)
    filter_upwards [ae_all_iff.mpr hae_children] with ω hω
    choose fn hfn using hω
    let M : ℕ := (Finset.univ : Finset (Fin d)).sup fn
    let N₀ : ℕ := max M v.length + 1
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hv_ltn : v.length < 2 * n := by dsimp [N₀] at hn; omega
    have hv_ltn2 : v.length < 2 * n + 1 := by omega
    suffices hsub : oddHorizonGameValueAt n ω v - 1 = gameValueAt n ω v by omega
    rw [oddHorizonGameValueAt_sub_one_eq_horizon hd1 n ω v, gameValueAt_def,
      horizonGameValue_odd_eq_inf hd1 _ _ hv_ltn2 hodd,
      horizonGameValue_odd_eq_inf hd1 _ _ hv_ltn hodd]
    refine Finset.inf'_congr _ rfl fun i _ ↦ ?_
    have hfi : fn i ≤ n :=
      (Finset.le_sup (Finset.mem_univ i)).trans ((by dsimp [N₀]; omega : M ≤ N₀).trans hn)
    have hi := hfn i n hfi
    rw [← oddHorizonGameValueAt_sub_one_eq_horizon hd1 n ω (treeChild v i), ← gameValueAt_def]
    omega

/-- For $d \ge 15$ and every vertex $v \in \mathbb{T}_d$, $V'_n(v) \to V_\infty(v) + 1$ almost
surely as $n \to \infty$. -/
theorem tendsto_oddHorizonGameValueAt_ae {d : ℕ} (hd : 15 ≤ d) (v : TreeVertex d) :
    ∀ᵐ ω ∂(cookieMeasure d),
      Tendsto (fun n : ℕ ↦ oddHorizonGameValueAt n ω v) atTop (𝓝 (limitGameValueAt ω v + 1)) := by
  filter_upwards [ae_eventually_eq_oddHorizonGameValueAt hd v,
    ae_eventually_eq_gameValueAt_of_fifteen_le hd v] with ω ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
  have hev_V : ∀ᶠ n : ℕ in atTop, gameValueAt n ω v = gameValueAt N₂ ω v :=
    eventually_atTop.mpr ⟨N₂, hN₂⟩
  rw [limitGameValueAt_eq_of_eventually_eq hev_V]
  have hev_V' : ∀ᶠ n : ℕ in atTop,
      gameValueAt N₂ ω v + 1 = oddHorizonGameValueAt n ω v := by
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [hN₁ n (le_of_max_le_left hn), hN₂ n (le_of_max_le_right hn)]
  exact tendsto_const_nhds.congr' hev_V'

/-! ### 2. Reflection Symmetry (`thm:R-symmetry`) and Fixed Point (`thm:fixed-points`(iii)) -/

private lemma tendsto_probReal_preimage_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℤ} {Y : Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (hY : Measurable Y)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω) atTop (𝓝 (Y ω))) (s : Set ℤ) :
    Tendsto (fun n : ℕ ↦ P.real (X n ⁻¹' s)) atTop (𝓝 (P.real (Y ⁻¹' s))) := by
  let E : ℕ → Set Ω := fun N ↦ {ω | ∀ n : ℕ, N ≤ n → X n ω = Y ω}
  have hE_meas : ∀ N : ℕ, MeasurableSet (E N) := fun N ↦ by
    have : E N = ⋂ n ≥ N, {ω | X n ω = Y ω} := by ext ω; simp [E]
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ measurableSet_eq_fun (hX n) hY
  have hE_mono : Monotone E := fun M N hMN ω hω n hn ↦ hω n (hMN.trans hn)
  have hE_union : P (⋃ N : ℕ, E N) = 1 := by
    have hcompl_null : P (⋃ N : ℕ, E N)ᶜ = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hconv)
      intro ht
      rw [nhds_discrete, tendsto_pure, eventually_atTop] at ht
      exact hω (Set.mem_iUnion.mpr ht)
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion hE_meas)]
    exact hcompl_null
  have hEc_lim : Tendsto (fun N : ℕ ↦ P.real (E N)ᶜ) atTop (𝓝 0) := by
    have hE_lim0 : Tendsto (fun N : ℕ ↦ P (E N)) atTop (𝓝 1) := by
      rw [← hE_union]
      exact tendsto_measure_iUnion_atTop hE_mono
    have hE_lim : Tendsto (fun N : ℕ ↦ P.real (E N)) atTop (𝓝 1) := by
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hE_lim0
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hE_lim
    rw [sub_self] at h1
    exact h1.congr fun N ↦ (probReal_compl_eq_one_sub (hE_meas N)).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hEc_lim ε hε)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hdist_N : P.real (E N)ᶜ < ε := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN N le_rfl
  have hsub1 : X n ⁻¹' s ⊆ Y ⁻¹' s ∪ (E N)ᶜ := fun ω hω ↦ by
    by_cases hEω : ω ∈ E N
    · left; simpa [hEω n hn] using hω
    · exact Or.inr hEω
  have hsub2 : Y ⁻¹' s ⊆ X n ⁻¹' s ∪ (E N)ᶜ := fun ω hω ↦ by
    by_cases hEω : ω ∈ E N
    · left; simpa [hEω n hn] using hω
    · exact Or.inr hEω
  have h1 : P.real (X n ⁻¹' s) ≤ P.real (Y ⁻¹' s) + P.real (E N)ᶜ :=
    (measureReal_mono hsub1 (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h2 : P.real (Y ⁻¹' s) ≤ P.real (X n ⁻¹' s) + P.real (E N)ᶜ :=
    (measureReal_mono hsub2 (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The limiting child CDF $F'(k) = \Pr(V_\infty(u) \le k)$ for the $i$-th child
$u = \mathrm{treeChild}(\rho, i)$ of the root. -/
noncomputable def limitChildGameCdf (d : ℕ) (i : Fin d) : ℤ → ℝ :=
  intCdf (cookieMeasure d) (fun ω ↦ limitGameValueAt ω (treeChild (treeRoot d) i))

theorem limitChildGameCdf_def (d : ℕ) (i : Fin d) :
    limitChildGameCdf d i =
      intCdf (cookieMeasure d) (fun ω ↦ limitGameValueAt ω (treeChild (treeRoot d) i)) := by
  rfl

@[simp, grind =]
theorem limitChildGameCdf_apply (d : ℕ) (i : Fin d) (k : ℤ) :
    limitChildGameCdf d i k =
      (cookieMeasure d).real {ω | limitGameValueAt ω (treeChild (treeRoot d) i) ≤ k} := by
  rw [limitChildGameCdf_def, intCdf_apply]

/-- `limitChildGameCdf d i` is a valid integer cumulative distribution function. -/
theorem isIntCdf_limitChildGameCdf (d : ℕ) (i : Fin d) : IsIntCdf (limitChildGameCdf d i) := by
  rw [limitChildGameCdf_def]
  exact isIntCdf_intCdf (cookieMeasure d)
    (measurable_limitGameValueAt (treeChild (treeRoot d) i)).aemeasurable

/-- Pointwise convergence of the finite-horizon root CDFs $F_{2n}(k) \to F_\infty(k)$ for
$d \ge 15$. -/
theorem tendsto_gameCdf_limitGameCdf {d : ℕ} (hd : 15 ≤ d) (k : ℤ) :
    Tendsto (fun n : ℕ ↦ gameCdf d n k) atTop (𝓝 (limitGameCdf d k)) := by
  have h := tendsto_probReal_preimage_of_ae_tendsto (fun n ↦ measurable_gameValue n)
    (measurable_limitGameValue d) (tendsto_gameValue_limitGameValue_ae hd) (Iic k)
  have hfun : (fun n : ℕ ↦ gameCdf d n k) =
      fun n ↦ (cookieMeasure d).real (gameValue n ⁻¹' Iic k) :=
    funext fun n ↦ by rw [gameCdf_apply]; rfl
  have hlim : limitGameCdf d k = (cookieMeasure d).real (limitGameValue ⁻¹' Iic k) := by
    rw [limitGameCdf_def, intCdf_apply]; rfl
  rw [hfun, hlim]
  exact h

/-- Pointwise convergence of the finite-horizon child CDFs $F_{2n-1}(k) \to F'(k)$ for
$d \ge 15$. -/
theorem tendsto_oddChildGameCdf_limitChildGameCdf {d : ℕ} (hd : 15 ≤ d) (i : Fin d) (k : ℤ) :
    Tendsto (fun n : ℕ ↦ oddChildGameCdf d n i k) atTop (𝓝 (limitChildGameCdf d i k)) := by
  have h := tendsto_probReal_preimage_of_ae_tendsto
    (fun n ↦ measurable_gameValueAt n (treeChild (treeRoot d) i))
    (measurable_limitGameValueAt (treeChild (treeRoot d) i))
    (tendsto_gameValueAt_limitGameValueAt_ae hd (treeChild (treeRoot d) i)) (Iic k)
  have hfun : (fun n : ℕ ↦ oddChildGameCdf d n i k) =
      fun n ↦ (cookieMeasure d).real
        ((fun ω ↦ gameValueAt n ω (treeChild (treeRoot d) i)) ⁻¹' Iic k) :=
    funext fun n ↦ by rw [oddChildGameCdf_apply]; rfl
  have hlim : limitChildGameCdf d i k =
      (cookieMeasure d).real
        ((fun ω ↦ limitGameValueAt ω (treeChild (treeRoot d) i)) ⁻¹' Iic k) := by
    rw [limitChildGameCdf_apply]; rfl
  rw [hfun, hlim]
  exact h

/-- **Reflection distributional symmetry (`thm:R-symmetry`, part 1)**: for $d \ge 15$ and any
child $u = \mathrm{treeChild}(\rho, i)$ of the root,
$V_\infty(\rho) \stackrel{d}{=} -V_\infty(u) - 1$. -/
theorem identDistrib_limitGameValue_neg_child_sub_one {d : ℕ} (hd : 15 ≤ d) (i : Fin d) :
    IdentDistrib (@limitGameValue d)
      (fun ω ↦ -limitGameValueAt ω (treeChild (treeRoot d) i) - 1)
      (cookieMeasure d) (cookieMeasure d) := by
  let u : TreeVertex d := treeChild (treeRoot d) i
  have hm_lim : Measurable (@limitGameValue d) := measurable_limitGameValue d
  have hm_u1 : Measurable (fun ω : CookieSpace d ↦ limitGameValueAt ω u + 1) :=
    (measurable_limitGameValueAt u).add_const 1
  have hm_neg : Measurable (fun ω : CookieSpace d ↦ -limitGameValue ω) := hm_lim.neg
  have hm_neg_n : ∀ n : ℕ, Measurable (fun ω : CookieSpace d ↦ -gameValue n ω) :=
    fun n ↦ (measurable_gameValue n).neg
  have hconv_neg : ∀ᵐ ω ∂(cookieMeasure d),
      Tendsto (fun n : ℕ ↦ -gameValue n ω) atTop (𝓝 (-limitGameValue ω)) := by
    filter_upwards [tendsto_gameValue_limitGameValue_ae hd] with ω hω
    exact hω.neg
  have hid_u1 : IdentDistrib (fun ω ↦ limitGameValueAt ω u + 1) (fun ω ↦ -limitGameValue ω)
      (cookieMeasure d) (cookieMeasure d) := by
    refine ⟨hm_u1.aemeasurable, hm_neg.aemeasurable, ?_⟩
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hm_u1 hs, Measure.map_apply hm_neg hs]
    have hlim1 := tendsto_probReal_preimage_of_ae_tendsto
      (fun n ↦ measurable_oddHorizonGameValueAt n u) hm_u1
      (tendsto_oddHorizonGameValueAt_ae hd u) s
    have hlim2 := tendsto_probReal_preimage_of_ae_tendsto hm_neg_n hm_neg hconv_neg s
    have heq_n : ∀ n : ℕ,
        (cookieMeasure d).real ((fun ω ↦ oddHorizonGameValueAt n ω u) ⁻¹' s) =
          (cookieMeasure d).real ((fun ω ↦ -gameValue n ω) ⁻¹' s) := fun n ↦ by
      have hid := identDistrib_oddHorizonGameValueAt_child_neg_gameValue n i
      rw [measureReal_def, measureReal_def,
        ← Measure.map_apply (measurable_oddHorizonGameValueAt n u) hs,
        ← Measure.map_apply (hm_neg_n n) hs, hid.map_eq]
    have hreal_eq :
        (cookieMeasure d).real ((fun ω ↦ limitGameValueAt ω u + 1) ⁻¹' s) =
          (cookieMeasure d).real ((fun ω ↦ -limitGameValue ω) ⁻¹' s) :=
      tendsto_nhds_unique (by simpa only [heq_n] using hlim1) hlim2
    rw [measureReal_def, measureReal_def] at hreal_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq
  have hid_flip := (hid_u1.comp (measurable_neg : Measurable fun x : ℤ ↦ -x)).symm
  have h1 : (fun x : ℤ ↦ -x) ∘ (fun ω : CookieSpace d ↦ -limitGameValue ω) =
      @limitGameValue d := by
    ext ω; simp
  have h2 : (fun x : ℤ ↦ -x) ∘ (fun ω : CookieSpace d ↦ limitGameValueAt ω u + 1) =
      fun ω ↦ -limitGameValueAt ω u - 1 := by
    ext ω; simp only [Function.comp_apply]; omega
  rwa [h1, h2] at hid_flip

/-- **Reflection symmetry (`thm:R-symmetry`)**: for $d \ge 15$ and any child
$u = \mathrm{treeChild}(\rho, i)$ of the root, the limiting root and child CDFs
$F = F_\infty$ and $F' = F'_\infty$ satisfy
$F = \Phi F' = R F'$ and $F' = \Phi' F = R F$. -/
theorem thm_R_symmetry {d : ℕ} (hd : 15 ≤ d) (i : Fin d) :
    limitGameCdf d = phiOp d (limitChildGameCdf d i) ∧
    limitGameCdf d = reflectOp (limitChildGameCdf d i) ∧
    limitChildGameCdf d i = phiPrimeOp d (limitGameCdf d) ∧
    limitChildGameCdf d i = reflectOp (limitGameCdf d) := by
  have hF_phi : limitGameCdf d = phiOp d (limitChildGameCdf d i) := by
    ext k
    have hlim_l : Tendsto (fun n : ℕ ↦ gameCdf d (n + 1) k) atTop (𝓝 (limitGameCdf d k)) :=
      (tendsto_gameCdf_limitGameCdf hd k).comp (tendsto_add_atTop_nat 1)
    have hlim_r : Tendsto (fun n : ℕ ↦ phiOp d (oddChildGameCdf d (n + 1) i) k) atTop
        (𝓝 (phiOp d (limitChildGameCdf d i) k)) := by
      simp only [phiOp_apply]
      have hm1 := (tendsto_oddChildGameCdf_limitChildGameCdf hd i (k - 1)).comp
        (tendsto_add_atTop_nat 1)
      have hp1 := (tendsto_oddChildGameCdf_limitChildGameCdf hd i (k + 1)).comp
        (tendsto_add_atTop_nat 1)
      exact ((hm1.add hp1).div_const 2).pow d
    have heq_n : (fun n : ℕ ↦ gameCdf d (n + 1) k) =
        fun n : ℕ ↦ phiOp d (oddChildGameCdf d (n + 1) i) k :=
      funext fun n ↦ congrFun (gameCdf_succ_eq_phiOp n i) k
    exact tendsto_nhds_unique (heq_n ▸ hlim_l) hlim_r
  have hF'_phi' : limitChildGameCdf d i = phiPrimeOp d (limitGameCdf d) := by
    ext k
    have hlim_l : Tendsto (fun n : ℕ ↦ oddChildGameCdf d (n + 1) i k) atTop
        (𝓝 (limitChildGameCdf d i k)) :=
      (tendsto_oddChildGameCdf_limitChildGameCdf hd i k).comp (tendsto_add_atTop_nat 1)
    have hlim_r : Tendsto (fun n : ℕ ↦ phiPrimeOp d (gameCdf d n) k) atTop
        (𝓝 (phiPrimeOp d (limitGameCdf d) k)) := by
      simp only [phiPrimeOp_apply]
      have hm1 := tendsto_gameCdf_limitGameCdf hd (k - 1)
      have hp1 := tendsto_gameCdf_limitGameCdf hd (k + 1)
      exact tendsto_const_nhds.sub ((tendsto_const_nhds.sub ((hm1.add hp1).div_const 2)).pow d)
    have heq_n : (fun n : ℕ ↦ oddChildGameCdf d (n + 1) i k) =
        fun n : ℕ ↦ phiPrimeOp d (gameCdf d n) k :=
      funext fun n ↦ congrFun (oddChildGameCdf_succ n i) k
    exact tendsto_nhds_unique (heq_n ▸ hlim_l) hlim_r
  have hF_ref : limitGameCdf d = reflectOp (limitChildGameCdf d i) := by
    ext k
    rw [limitGameCdf_def, intCdf_apply, reflectOp_apply, limitChildGameCdf_apply]
    have hid := identDistrib_limitGameValue_neg_child_sub_one hd i
    have hcdf_eq : (cookieMeasure d).real {ω | limitGameValue ω ≤ k} =
        (cookieMeasure d).real {ω | -limitGameValueAt ω (treeChild (treeRoot d) i) - 1 ≤ k} := by
      have hm1 : Measurable (@limitGameValue d) := measurable_limitGameValue d
      have hm2 : Measurable (fun ω : CookieSpace d ↦
          -limitGameValueAt ω (treeChild (treeRoot d) i) - 1) :=
        (measurable_limitGameValueAt (treeChild (treeRoot d) i)).neg.sub_const 1
      change (cookieMeasure d).real ((@limitGameValue d) ⁻¹' Iic k) =
        (cookieMeasure d).real
          ((fun ω ↦ -limitGameValueAt ω (treeChild (treeRoot d) i) - 1) ⁻¹' Iic k)
      rw [measureReal_def, measureReal_def,
        ← Measure.map_apply hm1 MeasurableSet.of_discrete,
        ← Measure.map_apply hm2 MeasurableSet.of_discrete, hid.map_eq]
    rw [hcdf_eq]
    have hcompl :
        {ω : CookieSpace d | -limitGameValueAt ω (treeChild (treeRoot d) i) - 1 ≤ k} =
          {ω : CookieSpace d | limitGameValueAt ω (treeChild (treeRoot d) i) ≤ -k - 2}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      omega
    have hm_set : MeasurableSet
        {ω : CookieSpace d | limitGameValueAt ω (treeChild (treeRoot d) i) ≤ -k - 2} :=
      measurable_limitGameValueAt (treeChild (treeRoot d) i)
        (MeasurableSet.of_discrete (s := Iic (-k - 2)))
    rw [hcompl, probReal_compl_eq_one_sub hm_set]
  have hF'_ref : limitChildGameCdf d i = reflectOp (limitGameCdf d) := by
    rw [hF_ref, reflectOp_comp_reflectOp]
  exact ⟨hF_phi, hF_ref, hF'_phi', hF'_ref⟩

/-- For $d \ge 15$, the limiting CDF `limitGameCdf d` is a fixed point of $\Psi$:
$\Psi(F_\infty) = F_\infty$. -/
theorem psiOp_limitGameCdf_eq {d : ℕ} (hd : 15 ≤ d) :
    psiOp d (limitGameCdf d) = limitGameCdf d := by
  let i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨h1, _, h3, _⟩ := thm_R_symmetry hd i₀
  rw [psiOp_def, ← h3, ← h1]

/-- For $d \ge 15$, the limiting CDF `limitGameCdf d` satisfies the reflection fixed-point identity
$\Phi'(F_\infty) = R F_\infty$ (Theorem 1.4(iii)). -/
theorem phiPrimeOp_limitGameCdf_eq_reflectOp {d : ℕ} (hd : 15 ≤ d) :
    phiPrimeOp d (limitGameCdf d) = reflectOp (limitGameCdf d) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨_, _, h3, h4⟩ := thm_R_symmetry hd i₀
  rw [← h3, h4]

/-- **Theorem 1.4(iii) (reflection fixed point, first part)**: for $d \ge 15$, there exists an
even integer CDF $F$ (namely `limitGameCdf d`) that is a fixed point of $\Psi$ and satisfies
$\Phi' F = R F$. -/
theorem exists_evenIntCdf_fixedPoint_reflect_of_fifteen_le {d : ℕ} (hd : 15 ≤ d) :
    ∃ F : ℤ → ℝ, IsEvenIntCdf F ∧ psiOp d F = F ∧ phiPrimeOp d F = reflectOp F :=
  ⟨limitGameCdf d, isEvenIntCdf_limitGameCdf hd, psiOp_limitGameCdf_eq hd,
    phiPrimeOp_limitGameCdf_eq_reflectOp hd⟩

/-! ### 3. Invariant Min-Max Recursive Tree Process and Endogeny Corollary -/

/-- Two-step min-max RDE map $g((X_e)_{e \in \mathcal{S}_v}, (V_u)_{u \in \mathcal{S}'_v})$
on the $d$-ary tree: $\max_{i \in \mathrm{Fin}\, d} (c_1(i) + \min_{j \in \mathrm{Fin}\, d}
(c_2(i, j) + z(i, j)))$ for $d \ge 1$ (and $0$ for $d = 0$). -/
def twoStepMinMaxOp (d : ℕ) (c₁ : Fin d → ℤ) (c₂ : Fin d → Fin d → ℤ)
    (z : Fin d → Fin d → ℤ) : ℤ :=
  if hd : 1 ≤ d then
    let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    Finset.univ.sup' hne fun i ↦
      c₁ i + Finset.univ.inf' hne fun j ↦ c₂ i j + z i j
  else
    0

theorem twoStepMinMaxOp_def (d : ℕ) (c₁ : Fin d → ℤ) (c₂ : Fin d → Fin d → ℤ)
    (z : Fin d → Fin d → ℤ) :
    twoStepMinMaxOp d c₁ c₂ z =
      if hd : 1 ≤ d then
        let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        Finset.univ.sup' hne fun i ↦
          c₁ i + Finset.univ.inf' hne fun j ↦ c₂ i j + z i j
      else
        0 := by rfl

theorem twoStepMinMaxOp_of_one_le {d : ℕ} (hd : 1 ≤ d) (c₁ : Fin d → ℤ)
    (c₂ : Fin d → Fin d → ℤ) (z : Fin d → Fin d → ℤ) :
    twoStepMinMaxOp d c₁ c₂ z =
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i ↦
        c₁ i + Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun j ↦ c₂ i j + z i j := by
  rw [twoStepMinMaxOp_def, dite_eq_left hd]

/-- The finite set of tree edges (indexed by non-root vertices) at height at most `m`. -/
def ballEdges (d m : ℕ) : Finset (NonRootTreeVertex d) :=
  ((treeBall d m).erase (treeRoot d)).attach.image fun v ↦ ⟨v.1, (Finset.mem_erase.mp v.2).1⟩

theorem ballEdges_def (d m : ℕ) :
    ballEdges d m = ((treeBall d m).erase (treeRoot d)).attach.image
      fun v ↦ ⟨v.1, (Finset.mem_erase.mp v.2).1⟩ := by rfl

@[simp, grind =]
theorem mem_ballEdges_iff {d m : ℕ} {e : NonRootTreeVertex d} :
    e ∈ ballEdges d m ↔ e.1.length ≤ m := by
  simp only [ballEdges_def, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_erase, mem_treeBall_iff, vertexHeight_def]
  constructor
  · rintro ⟨v, ⟨_, hlen⟩, hv⟩
    have hev : v = e.1 := congrArg Subtype.val hv
    exact hev ▸ hlen
  · intro hlen
    exact ⟨e.1, ⟨e.2, hlen⟩, rfl⟩

/-- Every vertex in `treeLevel d (2 * m)` is an even vertex. -/
theorem isEvenVertex_of_mem_treeLevel_two_mul {d m : ℕ} {v : TreeVertex d}
    (hv : v ∈ treeLevel d (2 * m)) : IsEvenVertex v := by
  rw [isEvenVertex_iff, mem_treeLevel_iff.mp hv]
  exact even_two_mul m

/-- An invariant recursive tree process (RTP) for the two-step noisy min-max RDE on the $d$-ary
tree with marginal law $\mu$ on $\mathbb{Z}$ (`minmax_tree.tex`, lines 194–225):
1. the cookie field $X$ has law `cookieMeasure d`;
2. for every even vertex $v$, $Z_v$ almost surely satisfies the two-step min-max RDE in terms of
   the depth-2 edge cookies below $v$ and the grandchildren of $v$;
3. at every even level $2m$, the variables $(Z_v)_{v \in L_{2m}}$ are mutually independent, each
   has law $\mu$, and the tuple $(Z_v)_{v \in L_{2m}}$ is independent of all edge cookies at
   height $\le 2m$. -/
def IsInvariantMinMaxRTP (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → CookieSpace d) (Z : {v : TreeVertex d // IsEvenVertex v} → Ω → ℤ)
    (μ : Measure ℤ) : Prop :=
  HasLaw X (cookieMeasure d) P ∧
  (∀ v : {v : TreeVertex d // IsEvenVertex v},
    ∀ᵐ ω ∂P, Z v ω = twoStepMinMaxOp d
      (fun i ↦ childCookie (X ω) v.1 i)
      (fun i j ↦ childCookie (X ω) (treeChild v.1 i) j)
      (fun i j ↦ Z ⟨treeChild (treeChild v.1 i) j,
        isEvenVertex_treeChild_iff.mpr (isOddVertex_treeChild_iff.mpr v.2)⟩ ω)) ∧
  (∀ m : ℕ,
    iIndepFun
      (fun (v : treeLevel d (2 * m)) ω ↦
        Z ⟨v.1, isEvenVertex_of_mem_treeLevel_two_mul v.2⟩ ω) P ∧
    (∀ v : treeLevel d (2 * m),
      HasLaw (Z ⟨v.1, isEvenVertex_of_mem_treeLevel_two_mul v.2⟩) μ P) ∧
    IndepFun
      (fun ω (v : treeLevel d (2 * m)) ↦
        Z ⟨v.1, isEvenVertex_of_mem_treeLevel_two_mul v.2⟩ ω)
      (fun ω (e : ballEdges d (2 * m)) ↦ X ω e.1) P)

theorem isInvariantMinMaxRTP_def (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → CookieSpace d) (Z : {v : TreeVertex d // IsEvenVertex v} → Ω → ℤ)
    (μ : Measure ℤ) :
    IsInvariantMinMaxRTP d P X Z μ ↔
      HasLaw X (cookieMeasure d) P ∧
      (∀ v : {v : TreeVertex d // IsEvenVertex v},
        ∀ᵐ ω ∂P, Z v ω = twoStepMinMaxOp d
          (fun i ↦ childCookie (X ω) v.1 i)
          (fun i j ↦ childCookie (X ω) (treeChild v.1 i) j)
          (fun i j ↦ Z ⟨treeChild (treeChild v.1 i) j,
            isEvenVertex_treeChild_iff.mpr (isOddVertex_treeChild_iff.mpr v.2)⟩ ω)) ∧
      (∀ m : ℕ,
        iIndepFun
          (fun (v : treeLevel d (2 * m)) ω ↦
            Z ⟨v.1, isEvenVertex_of_mem_treeLevel_two_mul v.2⟩ ω) P ∧
        (∀ v : treeLevel d (2 * m),
          HasLaw (Z ⟨v.1, isEvenVertex_of_mem_treeLevel_two_mul v.2⟩) μ P) ∧
        IndepFun
          (fun ω (v : treeLevel d (2 * m)) ↦
            Z ⟨v.1, isEvenVertex_of_mem_treeLevel_two_mul v.2⟩ ω)
          (fun ω (e : ballEdges d (2 * m)) ↦ X ω e.1) P) := Iff.rfl

/-- An invariant RTP $(X, Z)$ on $(\Omega, P)$ is **endogenous** (Aldous–Bandyopadhyay;
`minmax_tree.tex`, line 207) if the root value $Z_\rho$ agrees almost surely with a measurable
function of the cookie field $X$. -/
def IsEndogenousRTP {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → CookieSpace d) (Z : {v : TreeVertex d // IsEvenVertex v} → Ω → ℤ) : Prop :=
  ∃ f : CookieSpace d → ℤ, Measurable f ∧ Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ =ᵐ[P] f ∘ X

theorem isEndogenousRTP_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → CookieSpace d) (Z : {v : TreeVertex d // IsEvenVertex v} → Ω → ℤ) :
    IsEndogenousRTP P X Z ↔
      ∃ f : CookieSpace d → ℤ, Measurable f ∧
        Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ =ᵐ[P] f ∘ X := Iff.rfl

/-- Pointwise subtree-shift identity for `limitGameValueAt`: for every even vertex $v$ and every
cookie configuration $\omega$, $V_\infty(v)(\omega) = V_\infty(\rho)(\mathrm{subtreeShift}\, v\,
\omega)$. In particular, $V_\infty(v)$ depends only on cookies strictly below $v$. -/
theorem limitGameValueAt_eq_limitGameValue_subtreeShift {d : ℕ} (ω : CookieSpace d)
    {v : TreeVertex d} (hv : IsEvenVertex v) :
    limitGameValueAt ω v = limitGameValue (subtreeShift v ω) := by
  obtain ⟨j, hj⟩ := by simpa [isEvenVertex_iff, vertexHeight_def] using hv
  have hj' : v.length = 2 * j := by omega
  rw [limitGameValueAt_def, limitGameValue_def, limitGameValueAt_def]
  have hiff : ∀ a : ℤ,
      Tendsto (fun n : ℕ ↦ gameValueAt n ω v) atTop (𝓝 a) ↔
        Tendsto (fun k : ℕ ↦ gameValueAt k (subtreeShift v ω) (treeRoot d)) atTop (𝓝 a) := by
    intro a
    constructor
    · intro h
      have h1 := h.comp (tendsto_add_atTop_nat j)
      refine h1.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [gameValueAt_eq_gameValue_subtreeShift (j := j) ω hj', Nat.add_sub_cancel, gameValue_def]
    · intro h
      have hsub : Tendsto (fun n : ℕ ↦ n - j) atTop atTop :=
        tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + j, fun n hn ↦ by omega⟩
      refine (h.comp hsub).congr' (eventually_atTop.mpr ⟨j, fun n hn ↦ ?_⟩)
      dsimp only [Function.comp_apply]
      rw [gameValueAt_eq_gameValue_subtreeShift (j := j) ω hj', gameValue_def]
  by_cases hconv : ∃ a : ℤ,
      Tendsto (fun k : ℕ ↦ gameValueAt k (subtreeShift v ω) (treeRoot d)) atTop (𝓝 a)
  · obtain ⟨a, ha⟩ := hconv
    rw [((hiff a).mpr ha).limUnder_eq, ha.limUnder_eq]
  · have hnot : ¬∃ a : ℤ, Tendsto (fun n : ℕ ↦ gameValueAt n ω v) atTop (𝓝 a) := by
      rintro ⟨a, ha⟩
      exact hconv ⟨a, (hiff a).mp ha⟩
    rw [limUnder_of_not_tendsto hnot, limUnder_of_not_tendsto hconv]

/-- For $d \ge 15$ and every even vertex $v$, `limitGameValueAt` almost surely satisfies the
two-step min-max RDE. -/
theorem limitGameValueAt_ae_eq_twoStepMinMaxOp {d : ℕ} (hd : 15 ≤ d) {v : TreeVertex d}
    (hv : IsEvenVertex v) :
    ∀ᵐ ω ∂(cookieMeasure d),
      limitGameValueAt ω v = twoStepMinMaxOp d
        (fun i ↦ childCookie ω v i)
        (fun i j ↦ childCookie ω (treeChild v i) j)
        (fun i j ↦ limitGameValueAt ω (treeChild (treeChild v i) j)) := by
  have hd1 : 1 ≤ d := by omega
  have hall : ∀ i : Fin d, ∀ᵐ ω ∂(cookieMeasure d),
      limitGameValueAt ω (treeChild v i) =
        (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd1⟩, Finset.mem_univ _⟩
          (fun j ↦ childCookie ω (treeChild v i) j +
            limitGameValueAt ω (treeChild (treeChild v i) j)) := by
    intro i
    have hnot : ¬IsEvenVertex (treeChild v i) :=
      not_isEvenVertex_iff.mpr (isOddVertex_treeChild_iff.mpr hv)
    filter_upwards [limitGameValueAt_ae_eq_minmax hd (treeChild v i)] with ω hω
    simp only [hnot, ↓reduceIte] at hω
    exact hω
  filter_upwards [limitGameValueAt_ae_eq_minmax hd v, ae_all_iff.mpr hall] with ω hv_eq hc_eq
  rw [twoStepMinMaxOp_of_one_le hd1]
  simp only [hv, ↓reduceIte] at hv_eq
  rw [hv_eq]
  refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
  rw [hc_eq i]

private lemma iIndepFun_cookieSpace_sigma {d : ℕ} {ι : Type*} {κ : ι → Type*}
    (emb : (Σ i : ι, κ i) → NonRootTreeVertex d) (hemb : Function.Injective emb) :
    iIndepFun (fun (i : ι) (ω : CookieSpace d) (j : κ i) ↦ ω (emb ⟨i, j⟩))
      (cookieMeasure d) := by
  have hm : ∀ i : ι, Measurable (fun (ω : CookieSpace d) (j : κ i) ↦ ω (emb ⟨i, j⟩)) :=
    fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (emb ⟨i, j⟩)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have h1 : (cookieMeasure d).map (fun (ω : CookieSpace d) (p : Σ i : ι, κ i) ↦ ω (emb p)) =
      Measure.infinitePi (fun _ : Σ i : ι, κ i ↦ cookieBaseMeasure) := by
    rw [cookieMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj hemb
  have h2 : (cookieMeasure d).map (fun (ω : CookieSpace d) (i : ι) (j : κ i) ↦ ω (emb ⟨i, j⟩)) =
      Measure.infinitePi (fun i : ι ↦ Measure.infinitePi (fun _ : κ i ↦ cookieBaseMeasure)) := by
    let e := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) ↦ ℤ)
    have hcomp : (fun (ω : CookieSpace d) (i : ι) (j : κ i) ↦ ω (emb ⟨i, j⟩)) =
        (⇑e) ∘ (fun ω p ↦ ω (emb p)) := rfl
    rw [hcomp, ← Measure.map_map e.measurable (Measurable.of_eval fun p ↦ measurable_pi_apply _),
      h1, Measure.infinitePi_map_piCurry (fun (i : ι) (_ : κ i) ↦ cookieBaseMeasure)]
  have hmarg : ∀ i : ι,
      (cookieMeasure d).map (fun (ω : CookieSpace d) (j : κ i) ↦ ω (emb ⟨i, j⟩)) =
      Measure.infinitePi (fun _ : κ i ↦ cookieBaseMeasure) := fun i ↦ by
    rw [cookieMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (fun j₁ j₂ h ↦ by
      have := hemb h
      exact eq_of_heq (Sigma.mk.inj this).2)
  rw [h2]
  simp_rw [hmarg]

private def appendNonRoot {d : ℕ} (v : TreeVertex d) (e : NonRootTreeVertex d) :
    NonRootTreeVertex d :=
  ⟨v ++ e.1, fun h ↦ by
    have h0 : v ++ e.1 = [] := h.trans (treeRoot_def d)
    exact e.2 ((List.append_eq_nil_iff.mp h0).2.trans (treeRoot_def d).symm)⟩

private lemma appendNonRoot_same_level_inj {d m : ℕ}
    {v₁ v₂ : treeLevel d m} {e₁ e₂ : NonRootTreeVertex d}
    (h : appendNonRoot v₁.1 e₁ = appendNonRoot v₂.1 e₂) : v₁ = v₂ ∧ e₁ = e₂ := by
  have hval : v₁.1 ++ e₁.1 = v₂.1 ++ e₂.1 := congrArg Subtype.val h
  have hl1 : v₁.1.length = m := by simpa [vertexHeight_def] using mem_treeLevel_iff.mp v₁.2
  have hl2 : v₂.1.length = m := by simpa [vertexHeight_def] using mem_treeLevel_iff.mp v₂.2
  have hv_eq : v₁.1 = v₂.1 := by
    have htake : (v₁.1 ++ e₁.1).take v₁.1.length = (v₂.1 ++ e₂.1).take v₂.1.length := by
      rw [hl1, hl2, hval]
    simpa only [List.take_left] using htake
  have he_eq : e₁.1 = e₂.1 := by
    rw [hv_eq] at hval
    exact List.append_cancel_left hval
  exact ⟨Subtype.ext hv_eq, Subtype.ext he_eq⟩

/-- At every even level $2m$, the limiting values $(V_\infty(v))_{v \in L_{2m}}$ are mutually
independent under `cookieMeasure d`. -/
theorem iIndepFun_limitGameValueAt_evenLevel (d m : ℕ) :
    iIndepFun (fun (v : treeLevel d (2 * m)) (ω : CookieSpace d) ↦ limitGameValueAt ω v.1)
      (cookieMeasure d) := by
  let emb : (Σ _ : treeLevel d (2 * m), NonRootTreeVertex d) → NonRootTreeVertex d :=
    fun p ↦ appendNonRoot p.1.1 p.2
  have hemb : Function.Injective emb := fun ⟨v₁, e₁⟩ ⟨v₂, e₂⟩ h ↦ by
    obtain ⟨hv, he⟩ := appendNonRoot_same_level_inj h
    subst hv; subst he; rfl
  have hind := (iIndepFun_cookieSpace_sigma emb hemb).comp
    (fun _ ↦ @limitGameValue d) (fun _ ↦ measurable_limitGameValue d)
  have heq : (fun (v : treeLevel d (2 * m)) ↦
      (@limitGameValue d) ∘ fun (ω : CookieSpace d) (e : NonRootTreeVertex d) ↦ ω (emb ⟨v, e⟩)) =
      fun (v : treeLevel d (2 * m)) (ω : CookieSpace d) ↦ limitGameValueAt ω v.1 := by
    ext v ω
    rw [limitGameValueAt_eq_limitGameValue_subtreeShift ω
      (isEvenVertex_of_mem_treeLevel_two_mul v.2), subtreeShift_def]
    rfl
  rwa [heq] at hind

/-- At every even level $2m$, the tuple $(V_\infty(v))_{v \in L_{2m}}$ is independent of all edge
cookies at height $\le 2m$ under `cookieMeasure d`. -/
theorem indepFun_limitGameValueAt_evenLevel_ballEdges (d m : ℕ) :
    IndepFun
      (fun (ω : CookieSpace d) (v : treeLevel d (2 * m)) ↦ limitGameValueAt ω v.1)
      (fun (ω : CookieSpace d) (e : ballEdges d (2 * m)) ↦ ω e.1)
      (cookieMeasure d) := by
  let κ : Bool → Type := fun b ↦
    if b then treeLevel d (2 * m) × NonRootTreeVertex d else ballEdges d (2 * m)
  let emb : (Σ b : Bool, κ b) → NonRootTreeVertex d
    | ⟨true, (v, e)⟩ => appendNonRoot v.1 e
    | ⟨false, e⟩ => e.1
  have hemb : Function.Injective emb := by
    rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
    cases b₁ <;> cases b₂
    · exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))
    · exfalso
      rcases x₂ with ⟨v, e⟩
      have hlen1 : x₁.1.1.length ≤ 2 * m := mem_ballEdges_iff.mp x₁.2
      have hvlen : v.1.length = 2 * m := by simpa [vertexHeight_def] using mem_treeLevel_iff.mp v.2
      have he_pos : 0 < e.1.length := by
        by_contra h0
        have hnil : e.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact e.2 (hnil.trans (treeRoot_def d).symm)
      have hlen_eq : x₁.1.1.length = v.1.length + e.1.length := by
        simpa [emb, appendNonRoot] using congrArg (fun z : NonRootTreeVertex d ↦ z.1.length) h
      omega
    · exfalso
      rcases x₁ with ⟨v, e⟩
      have hlen2 : x₂.1.1.length ≤ 2 * m := mem_ballEdges_iff.mp x₂.2
      have hvlen : v.1.length = 2 * m := by simpa [vertexHeight_def] using mem_treeLevel_iff.mp v.2
      have he_pos : 0 < e.1.length := by
        by_contra h0
        have hnil : e.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact e.2 (hnil.trans (treeRoot_def d).symm)
      have hlen_eq : v.1.length + e.1.length = x₂.1.1.length := by
        simpa [emb, appendNonRoot] using congrArg (fun z : NonRootTreeVertex d ↦ z.1.length) h
      omega
    · rcases x₁ with ⟨v₁, e₁⟩
      rcases x₂ with ⟨v₂, e₂⟩
      obtain ⟨hv, he⟩ := appendNonRoot_same_level_inj h
      subst hv; subst he; rfl
  have hind := (iIndepFun_cookieSpace_sigma emb hemb).indepFun (show true ≠ false by decide)
  let g₁ : (κ true → ℤ) → (treeLevel d (2 * m) → ℤ) :=
    fun f v ↦ limitGameValue (fun e ↦ f (v, e))
  have hg₁ : Measurable g₁ := Measurable.of_eval fun v ↦
    (measurable_limitGameValue d).comp (Measurable.of_eval fun e ↦ measurable_pi_apply (v, e))
  have hind' := hind.comp hg₁ measurable_id
  have h1 : g₁ ∘ (fun (ω : CookieSpace d) (j : κ true) ↦ ω (emb ⟨true, j⟩)) =
      fun (ω : CookieSpace d) (v : treeLevel d (2 * m)) ↦ limitGameValueAt ω v.1 := by
    ext ω v
    rw [limitGameValueAt_eq_limitGameValue_subtreeShift ω
      (isEvenVertex_of_mem_treeLevel_two_mul v.2), subtreeShift_def]
    rfl
  rwa [h1] at hind'

/-- For $d \ge 15$, the canonical limiting process `(CookieSpace d, cookieMeasure d, id,
limitGameValueAt)` is an invariant recursive tree process for the limiting root law
`(cookieMeasure d).map limitGameValue`. -/
theorem isInvariantMinMaxRTP_limitGameValueAt {d : ℕ} (hd : 15 ≤ d) :
    IsInvariantMinMaxRTP d (cookieMeasure d) id
      (fun (v : {v : TreeVertex d // IsEvenVertex v}) ω ↦ limitGameValueAt ω v.1)
      ((cookieMeasure d).map (@limitGameValue d)) := by
  refine ⟨⟨aemeasurable_id, Measure.map_id⟩,
    fun v ↦ limitGameValueAt_ae_eq_twoStepMinMaxOp hd v.2, fun m ↦ ⟨?_, ?_, ?_⟩⟩
  · exact iIndepFun_limitGameValueAt_evenLevel d m
  · intro v
    refine ⟨(measurable_limitGameValueAt v.1).aemeasurable, ?_⟩
    exact (identDistrib_limitGameValueAt_even hd
      (isEvenVertex_of_mem_treeLevel_two_mul v.2)).map_eq
  · exact indepFun_limitGameValueAt_evenLevel_ballEdges d m

private def extendBallCookies (d m : ℕ) (c : ballEdges d (2 * m) → ℤ) : CookieSpace d :=
  fun e ↦ if he : e ∈ ballEdges d (2 * m) then c ⟨e, he⟩ else 1

private def extendLevelVals (d m : ℕ) (z : treeLevel d (2 * m) → ℤ) : TreeVertex d → ℤ :=
  fun v ↦ if hv : v ∈ treeLevel d (2 * m) then z ⟨v, hv⟩ else 0

private lemma unroll_isInvariantMinMaxRTP {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → CookieSpace d}
    {Z : {v : TreeVertex d // IsEvenVertex v} → Ω → ℤ} {μ : Measure ℤ}
    (hRTP : IsInvariantMinMaxRTP d P X Z μ) (m : ℕ) :
    ∀ᵐ ω ∂P, Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ ω =
      horizonGameValue
        (extendLevelVals d m fun v ↦ Z ⟨v.1, isEvenVertex_of_mem_treeLevel_two_mul v.2⟩ ω)
        (2 * m)
        (extendBallCookies d m fun e ↦ X ω e.1)
        (treeRoot d) := by
  have hrec : ∀ k : ℕ, ∀ v : TreeVertex d, (hv : IsEvenVertex v) →
      v.length ≤ 2 * m → 2 * m - v.length = 2 * k →
      ∀ᵐ ω ∂P, Z ⟨v, hv⟩ ω =
        horizonGameValue
          (extendLevelVals d m fun w ↦ Z ⟨w.1, isEvenVertex_of_mem_treeLevel_two_mul w.2⟩ ω)
          (2 * m)
          (extendBallCookies d m fun e ↦ X ω e.1) v := by
    intro k
    induction k with
    | zero =>
      intro v hv hlen hk
      have hveq : v.length = 2 * m := by omega
      have hmem : v ∈ treeLevel d (2 * m) := by
        simpa [mem_treeLevel_iff, vertexHeight_def] using hveq
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [horizonGameValue_of_le _ _ (by omega), extendLevelVals, dite_eq_left hmem]
    | succ k ih =>
      intro v hv hlen hk
      have hvlt : v.length < 2 * m := by omega
      have hgc : ∀ p : Fin d × Fin d, ∀ᵐ ω ∂P,
          Z ⟨treeChild (treeChild v p.1) p.2,
            isEvenVertex_treeChild_iff.mpr (isOddVertex_treeChild_iff.mpr hv)⟩ ω =
          horizonGameValue
            (extendLevelVals d m fun w ↦ Z ⟨w.1, isEvenVertex_of_mem_treeLevel_two_mul w.2⟩ ω)
            (2 * m)
            (extendBallCookies d m fun e ↦ X ω e.1) (treeChild (treeChild v p.1) p.2) := by
        rintro ⟨i, j⟩
        exact ih (treeChild (treeChild v i) j)
          (isEvenVertex_treeChild_iff.mpr (isOddVertex_treeChild_iff.mpr hv))
          (by simp [treeChild_def]; omega) (by simp [treeChild_def]; omega)
      filter_upwards [hRTP.2.1 ⟨v, hv⟩, ae_all_iff.mpr hgc] with ω hstep hgc_ω
      rw [hstep, twoStepMinMaxOp_of_one_le hd,
        horizonGameValue_even_eq_sup hd _ _ hvlt hv]
      refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
      have hc1_len : (treeChild v i).length ≤ 2 * m := by simp [treeChild_def]; omega
      have hc1_lt : (treeChild v i).length < 2 * m := by simp [treeChild_def]; omega
      have hc1_mem : (⟨treeChild v i, treeChild_ne_treeRoot v i⟩ : NonRootTreeVertex d) ∈
          ballEdges d (2 * m) := mem_ballEdges_iff.mpr hc1_len
      have hcook1 : childCookie (extendBallCookies d m fun e ↦ X ω e.1) v i =
          childCookie (X ω) v i := by
        simp [childCookie_def, extendBallCookies, hc1_mem]
      rw [hcook1, horizonGameValue_odd_eq_inf hd _ _ hc1_lt (isOddVertex_treeChild_iff.mpr hv)]
      congr 1
      refine Finset.inf'_congr _ rfl fun j _ ↦ ?_
      have hc2_len : (treeChild (treeChild v i) j).length ≤ 2 * m := by
        simp [treeChild_def]; omega
      have hc2_mem : (⟨treeChild (treeChild v i) j,
          treeChild_ne_treeRoot (treeChild v i) j⟩ : NonRootTreeVertex d) ∈
          ballEdges d (2 * m) := mem_ballEdges_iff.mpr hc2_len
      have hcook2 : childCookie (extendBallCookies d m fun e ↦ X ω e.1) (treeChild v i) j =
          childCookie (X ω) (treeChild v i) j := by
        simp [childCookie_def, extendBallCookies, hc2_mem]
      rw [hcook2, hgc_ω (i, j)]
  exact hrec m (treeRoot d) (isEvenVertex_treeRoot d) (by simp [treeRoot_def])
    (by simp [treeRoot_def])

private lemma prob_root_ne_gameValue_eq_of_isInvariantMinMaxRTP {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → CookieSpace d} {Z : {v : TreeVertex d // IsEvenVertex v} → Ω → ℤ}
    {μ : Measure ℤ} (hR : IsInvariantMinMaxRTP d P X Z μ) :
    P.real {ω | Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ ω ≠ gameValue m (X ω)} =
      ((Measure.pi fun _ : treeLevel d (2 * m) ↦ μ).prod
        ((cookieMeasure d).map fun (η : CookieSpace d) (e : ballEdges d (2 * m)) ↦ η e.1)).real
        {p : (treeLevel d (2 * m) → ℤ) × (ballEdges d (2 * m) → ℤ) |
          horizonGameValue (extendLevelVals d m p.1) (2 * m) (extendBallCookies d m p.2)
            (treeRoot d) ≠ gameValue m (extendBallCookies d m p.2)} := by
  let ballRes : CookieSpace d → (ballEdges d (2 * m) → ℤ) := fun η e ↦ η e.1
  have hballRes_meas : Measurable ballRes := Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  let badSet : Set ((treeLevel d (2 * m) → ℤ) × (ballEdges d (2 * m) → ℤ)) :=
    {p | horizonGameValue (extendLevelVals d m p.1) (2 * m) (extendBallCookies d m p.2)
        (treeRoot d) ≠ gameValue m (extendBallCookies d m p.2)}
  have hbad_meas : MeasurableSet badSet := MeasurableSet.of_discrete
  have hgame_local : ∀ η : CookieSpace d,
      gameValue m η = gameValue m (extendBallCookies d m (ballRes η)) := fun η ↦ by
    rw [gameValue_def, gameValue_def, gameValueAt_def, gameValueAt_def]
    refine horizonGameValue_congr_subtree (fun _ ↦ 0) fun w _ hne hlen ↦ ?_
    have hmem : (⟨w, hne⟩ : NonRootTreeVertex d) ∈ ballEdges d (2 * m) :=
      mem_ballEdges_iff.mpr hlen
    simp [edgeCookie_def, hne, extendBallCookies, ballRes, hmem]
  let Zlvl : Ω → (treeLevel d (2 * m) → ℤ) :=
    fun ω v ↦ Z ⟨v.1, isEvenVertex_of_mem_treeLevel_two_mul v.2⟩ ω
  let Bval : Ω → (ballEdges d (2 * m) → ℤ) := fun ω ↦ ballRes (X ω)
  have hZlvl_ae : AEMeasurable Zlvl P :=
    aemeasurable_pi_iff.mpr fun v ↦ (hR.2.2 m).2.1 v |>.aemeasurable
  have hBval_ae : AEMeasurable Bval P := hballRes_meas.comp_aemeasurable hR.1.aemeasurable
  have hZlvl_map : P.map Zlvl = Measure.pi fun _ : treeLevel d (2 * m) ↦ μ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun v ↦ ((hR.2.2 m).2.1 v).aemeasurable)).mp
      (hR.2.2 m).1]
    congr 1
    funext v
    exact ((hR.2.2 m).2.1 v).map_eq
  have hBval_map : P.map Bval = (cookieMeasure d).map ballRes := by
    change P.map (ballRes ∘ X) = (cookieMeasure d).map ballRes
    rw [← AEMeasurable.map_map_of_aemeasurable hballRes_meas.aemeasurable hR.1.aemeasurable,
      hR.1.map_eq]
  have hprod_map : P.map (fun ω ↦ (Zlvl ω, Bval ω)) =
      (Measure.pi fun _ : treeLevel d (2 * m) ↦ μ).prod ((cookieMeasure d).map ballRes) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZlvl_ae hBval_ae).mp (hR.2.2 m).2.2,
      hZlvl_map, hBval_map]
  have hae_set : {ω | Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ ω ≠ gameValue m (X ω)} =ᵐ[P]
      (fun ω ↦ (Zlvl ω, Bval ω)) ⁻¹' badSet := by
    filter_upwards [unroll_isInvariantMinMaxRTP hd hR m] with ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, badSet, Zlvl, Bval]
    rw [hω, hgame_local (X ω)]
  rw [measureReal_congr hae_set, measureReal_def, measureReal_def,
    ← hprod_map, Measure.map_apply_of_aemeasurable (hZlvl_ae.prodMk hBval_ae) hbad_meas]

/-- **Uniqueness / endogeny identity for arbitrary invariant RTPs**: for $d \ge 15$, any invariant
RTP $(X, Z)$ on any probability space $(\Omega, P)$ whose marginal law is the limiting game law
`(cookieMeasure d).map limitGameValue` satisfies $Z_\rho = V_\infty \circ X$ almost surely. -/
theorem ae_eq_limitGameValue_comp_of_isInvariantMinMaxRTP {d : ℕ} (hd : 15 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → CookieSpace d}
    {Z : {v : TreeVertex d // IsEvenVertex v} → Ω → ℤ}
    (hRTP : IsInvariantMinMaxRTP d P X Z ((cookieMeasure d).map (@limitGameValue d))) :
    Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ =ᵐ[P] (@limitGameValue d) ∘ X := by
  have hd1 : 1 ≤ d := by omega
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by
      rw [← Set.preimage_univ (f := X),
        ← Measure.map_apply_of_aemeasurable hRTP.1.aemeasurable MeasurableSet.univ,
        hRTP.1.map_eq, measure_univ]⟩
  have hcanon := isInvariantMinMaxRTP_limitGameValueAt hd
  have hprob_eq_m : ∀ m : ℕ,
      P.real {ω | Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ ω ≠ gameValue m (X ω)} =
        (cookieMeasure d).real {η | limitGameValue η ≠ gameValue m η} := fun m ↦ by
    have h1 := prob_root_ne_gameValue_eq_of_isInvariantMinMaxRTP hd1 m hRTP
    have h2 := prob_root_ne_gameValue_eq_of_isInvariantMinMaxRTP hd1 m hcanon
    have h2' : (cookieMeasure d).real {η | limitGameValue η ≠ gameValue m η} =
        ((Measure.pi fun _ : treeLevel d (2 * m) ↦ (cookieMeasure d).map (@limitGameValue d)).prod
          ((cookieMeasure d).map fun (η : CookieSpace d) (e : ballEdges d (2 * m)) ↦ η e.1)).real
          {p : (treeLevel d (2 * m) → ℤ) × (ballEdges d (2 * m) → ℤ) |
            horizonGameValue (extendLevelVals d m p.1) (2 * m) (extendBallCookies d m p.2)
              (treeRoot d) ≠ gameValue m (extendBallCookies d m p.2)} := by
      simpa only [limitGameValue_def, id_eq] using h2
    exact h1.trans h2'.symm
  have htail_zero :
      Tendsto (fun m : ℕ ↦ (cookieMeasure d).real {η | limitGameValue η ≠ gameValue m η})
        atTop (𝓝 0) := by
    let E : ℕ → Set (CookieSpace d) :=
      fun N ↦ {η | ∀ n : ℕ, N ≤ n → gameValue n η = limitGameValue η}
    have hE_meas : ∀ N : ℕ, MeasurableSet (E N) := fun N ↦ by
      have : E N = ⋂ n ≥ N, {η | gameValue n η = limitGameValue η} := by ext η; simp [E]
      rw [this]
      exact MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
        measurableSet_eq_fun (measurable_gameValue n) (measurable_limitGameValue d)
    have hE_mono : Monotone E := fun M N hMN η hη n hn ↦ hη n (hMN.trans hn)
    have hE_union : (cookieMeasure d) (⋃ N : ℕ, E N) = 1 := by
      have hcompl_null : (cookieMeasure d) (⋃ N : ℕ, E N)ᶜ = 0 := by
        refine measure_mono_null (fun η hη ↦ ?_)
          (ae_iff.mp (tendsto_gameValue_limitGameValue_ae hd))
        intro ht
        rw [nhds_discrete, tendsto_pure, eventually_atTop] at ht
        exact hη (Set.mem_iUnion.mpr ht)
      rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion hE_meas)]
      exact hcompl_null
    have hEc_lim : Tendsto (fun N : ℕ ↦ (cookieMeasure d).real (E N)ᶜ) atTop (𝓝 0) := by
      have hE_lim0 : Tendsto (fun N : ℕ ↦ (cookieMeasure d) (E N)) atTop (𝓝 1) := by
        rw [← hE_union]
        exact tendsto_measure_iUnion_atTop hE_mono
      have hE_lim : Tendsto (fun N : ℕ ↦ (cookieMeasure d).real (E N)) atTop (𝓝 1) := by
        simpa [measureReal_def, Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hE_lim0
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hE_lim
      rw [sub_self] at h1
      exact h1.congr fun N ↦ (probReal_compl_eq_one_sub (hE_meas N)).symm
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hEc_lim
    refine measureReal_mono (fun η hη hEm ↦ hη (hEm m le_rfl).symm) (measure_ne_top _ _)
  have hle_m : ∀ m : ℕ,
      P.real {ω | Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ ω ≠ limitGameValue (X ω)} ≤
        2 * (cookieMeasure d).real {η | limitGameValue η ≠ gameValue m η} := by
    intro m
    have hsub : {ω | Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ ω ≠ limitGameValue (X ω)} ⊆
        {ω | Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ ω ≠ gameValue m (X ω)} ∪
          {ω | gameValue m (X ω) ≠ limitGameValue (X ω)} := by
      intro ω hω
      by_cases h1 : Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ ω = gameValue m (X ω)
      · right; exact fun h2 ↦ hω (h1.trans h2)
      · exact Or.inl h1
    have hsecond : P.real {ω | gameValue m (X ω) ≠ limitGameValue (X ω)} =
        (cookieMeasure d).real {η | limitGameValue η ≠ gameValue m η} := by
      have hm_set : MeasurableSet {η : CookieSpace d | limitGameValue η ≠ gameValue m η} :=
        (measurableSet_eq_fun (measurable_limitGameValue d) (measurable_gameValue m)).compl
      have hpre : {ω | gameValue m (X ω) ≠ limitGameValue (X ω)} =
          X ⁻¹' {η : CookieSpace d | limitGameValue η ≠ gameValue m η} := by
        ext ω; simp [ne_comm]
      rw [hpre, measureReal_def, measureReal_def,
        ← Measure.map_apply_of_aemeasurable hRTP.1.aemeasurable hm_set, hRTP.1.map_eq]
    have hbound :=
      (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    rw [hprob_eq_m m, hsecond] at hbound
    linarith
  have hreal0 :
      P.real {ω | Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ ω ≠ limitGameValue (X ω)} = 0 :=
    le_antisymm (ge_of_tendsto (by simpa using htail_zero.const_mul 2)
      (Filter.Eventually.of_forall hle_m)) measureReal_nonneg
  rw [measureReal_def] at hreal0
  have hnull : P {ω | Z ⟨treeRoot d, isEvenVertex_treeRoot d⟩ ω ≠ limitGameValue (X ω)} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)
  exact ae_iff.mpr hnull

/-- **Endogeny Corollary (`minmax_tree.tex`, lines 223–225)**: for $d \ge 15$, every invariant
recursive tree process corresponding to the limiting distribution `(cookieMeasure d).map
limitGameValue` of the noisy min-max game is endogenous. -/
theorem isEndogenousRTP_of_isInvariantMinMaxRTP {d : ℕ} (hd : 15 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → CookieSpace d}
    {Z : {v : TreeVertex d // IsEvenVertex v} → Ω → ℤ}
    (hRTP : IsInvariantMinMaxRTP d P X Z ((cookieMeasure d).map (@limitGameValue d))) :
    IsEndogenousRTP P X Z :=
  ⟨@limitGameValue d, measurable_limitGameValue d,
    ae_eq_limitGameValue_comp_of_isInvariantMinMaxRTP hd hRTP⟩

/-- For $d \ge 15$, the canonical limiting invariant RTP on `CookieSpace d` is endogenous. -/
theorem isEndogenousRTP_limitGameValueAt {d : ℕ} (hd : 15 ≤ d) :
    IsEndogenousRTP (cookieMeasure d) id
      (fun (v : {v : TreeVertex d // IsEvenVertex v}) ω ↦ limitGameValueAt ω v.1) :=
  isEndogenousRTP_of_isInvariantMinMaxRTP hd (isInvariantMinMaxRTP_limitGameValueAt hd)

end Papers.arxiv_2605_11539
