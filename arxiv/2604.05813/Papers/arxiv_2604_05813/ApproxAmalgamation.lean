module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judyta Bąk, Joanna Garbulińska-Węgrzyn,
   and Michał Popławski, "Topological size of the set of universal and ultrahomogeneous
   retractions on the Urysohn space", arXiv:2604.05813 (v1),
   https://arxiv.org/abs/2604.05813v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2604_05813.RatApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximate Amalgamation, Exact-Commuting Extension, and Close-Copy Pasting

This module formalizes the remaining Section 3 amalgamation and pasting results of Bąk,
Garbulińska-Węgrzyn, and Popławski (`arXiv:2604.05813v1`) used in the proof of Theorem 3.8,
under standard Lean axioms.

## Main declarations

- `exists_commuting_triple_extension` (Lemma 3.5): extending an
  `ε`-commuting embedding `i : A → RationalUrysohn` to an exact-commuting finite retraction
  triple `(X, R, P)` inside `CompleteUrysohn`.
- `exists_approx_amalgamation` (Lemma 3.6): approximate amalgamation of a finite
  retraction triple `(C, R, P)` and a one-point triple `(B, r', p')` agreeing within `ε` on
  `C ∩ B = A`.
- `exists_close_copy_extension` (Proposition 3.7): metric and retraction-triple
  pasting of an `n`-copy space with a close copy at exact bridge distance `ε`.
-/

public section

namespace Papers.arxiv_2604_05813

open Set Filter Topology Metric

/-! ### Exact-Commuting Finite Triple Extension -/

/-- **Exact-commuting finite triple extension**: given a $1$-Lipschitz retraction
`U : LipschitzRetraction`, a finite metric space `A` with maps `(r, p)`, and an isometric embedding
`i : A → RationalUrysohn` that intertwines `(r, p)` with `(U, retractDist U)` up to `< ε`, there
exist a finite metric space `X`, a retraction triple `(R, P)` on `X`, an isometric embedding
`e : A → X`, and an isometric embedding `I : X → CompleteUrysohn` such that:
- `I (e a) = CompleteUrysohn.coeRat (i a)` for all `a : A`,
- `U (I x) = I (R x)` and `retractDist U (I x) = P x` for all `x : X`,
- `dist (R (e a)) (e (r a)) < ε` and `|p a - P (e a)| < ε` for all `a : A`. -/
theorem exists_commuting_triple_extension (U : LipschitzRetraction) {ε : ℝ}
    {A : Type*} [MetricSpace A] [Finite A] (r : A → A) (p : A → ℝ)
    (i : A → RationalUrysohn) (hi : Isometry i)
    (hcomm : ∀ a : A, dist (U (CompleteUrysohn.coeRat (i a)))
      (CompleteUrysohn.coeRat (i (r a))) < ε)
    (hdist : ∀ a : A, |retractDist U (CompleteUrysohn.coeRat (i a)) - p a| < ε) :
    ∃ (X : Type) (_ : MetricSpace X), Finite X ∧
      ∃ (R : X → X) (P : X → ℝ) (e : A → X) (I : X → CompleteUrysohn),
        IsRetractionTriple R P ∧ Isometry e ∧ Isometry I ∧
        (∀ a : A, I (e a) = CompleteUrysohn.coeRat (i a)) ∧
        (∀ x : X, U (I x) = I (R x)) ∧ (∀ x : X, retractDist U (I x) = P x) ∧
        (∀ a : A, dist (R (e a)) (e (r a)) < ε) ∧ (∀ a : A, |p a - P (e a)| < ε) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let imgA : Finset CompleteUrysohn := Finset.univ.image fun a : A ↦ CompleteUrysohn.coeRat (i a)
  let Y : Finset CompleteUrysohn := imgA ∪ imgA.image (fun z ↦ U z)
  let X : Type := {y : CompleteUrysohn // y ∈ Y}
  have hY_U : ∀ x : X, U x.1 ∈ Y := fun x ↦ by
    rcases Finset.mem_union.mp x.2 with hx1 | hx2
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun z ↦ U z) hx1)
    · obtain ⟨w, _, hw_eq⟩ := Finset.mem_image.mp hx2
      have hUeq : U x.1 = x.1 := by rw [← hw_eq, U.idem]
      rw [hUeq]; exact x.2
  let R : X → X := fun x ↦ ⟨U x.1, hY_U x⟩
  let P : X → ℝ := fun x ↦ retractDist U x.1
  let e : A → X := fun a ↦
    ⟨CompleteUrysohn.coeRat (i a),
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩
  have htr_X : IsRetractionTriple R P :=
    U.isRetractionTriple.restrict (A := (Y : Set CompleteUrysohn)) fun y hy ↦ hY_U ⟨y, hy⟩
  refine ⟨X, inferInstance, inferInstance, R, P, e, Subtype.val, htr_X, ?_, isometry_subtype_coe,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun a ↦ hcomm a,
    fun a ↦ by rw [abs_sub_comm]; exact hdist a⟩
  exact isometry_iff_dist_eq.mpr fun a₁ a₂ ↦ by
    change dist (CompleteUrysohn.coeRat (i a₁)) (CompleteUrysohn.coeRat (i a₂)) = dist a₁ a₂
    rw [CompleteUrysohn.dist_coeRat, hi.dist_eq]

/-! ### Approximate Amalgamation of Finite Retraction Triples -/

private def liftTripleMetric {Z : Type*} (M : MetricFun Z) (R' : Z → Z) (P' : Z → ℝ) :
    MetricFun Z where
  d x y := max (M.d x y) (max (M.d (R' x) (R' y)) |P' x - P' y|)
  dist_self x := by simp [M.dist_self]
  eq_of_dist_eq_zero {x y} h0 :=
    M.eq_of_dist_eq_zero (le_antisymm ((le_max_left _ _).trans h0.le) (M.dist_nonneg x y))
  dist_comm x y := by simp only [M.dist_comm, abs_sub_comm]
  dist_triangle x y z :=
    max_le (le_trans (M.dist_triangle x y z) (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (max_le (le_trans (M.dist_triangle (R' x) (R' y) (R' z))
          (add_le_add ((le_max_left _ _).trans (le_max_right _ _))
            ((le_max_left _ _).trans (le_max_right _ _))))
        (le_trans (by
            have h := abs_add_le (P' x - P' y) (P' y - P' z); rwa [sub_add_sub_cancel] at h)
          (add_le_add ((le_max_right _ _).trans (le_max_right _ _))
            ((le_max_right _ _).trans (le_max_right _ _)))))

private lemma liftTripleMetric_r_lip {Z : Type*} (M : MetricFun Z) {R' : Z → Z} {P' : Z → ℝ}
    (hidem : ∀ x, R' (R' x) = R' x) (hzero : ∀ x, P' x = 0 ↔ R' x = x) (x y : Z) :
    (liftTripleMetric M R' P').d (R' x) (R' y) ≤ (liftTripleMetric M R' P').d x y := by
  have hPx0 : P' (R' x) = 0 := (hzero (R' x)).mpr (hidem x)
  have hPy0 : P' (R' y) = 0 := (hzero (R' y)).mpr (hidem y)
  change max (M.d (R' x) (R' y)) (max (M.d (R' (R' x)) (R' (R' y))) |P' (R' x) - P' (R' y)|) ≤ _
  rw [hidem x, hidem y, hPx0, hPy0, sub_self, abs_zero]
  exact max_le ((le_max_left _ _).trans (le_max_right _ _))
    (max_le ((le_max_left _ _).trans (le_max_right _ _))
      ((abs_nonneg _).trans ((le_max_right _ _).trans (le_max_right _ _))))

/-- **Approximate amalgamation of finite retraction triples**: given `ε > 0`, subsets
`C, B, A : Set Z` and `b : Z` satisfying `C ∪ B = Set.univ`, `C ∩ B = A`, `B = A ∪ {b}`, `b ∉ A`,
a metric `M : MetricFun Z`, and retraction triples `((M.restrict C), R, P)` on `C` and
`((M.restrict B), r', p')` on `B` (with `A` invariant under `r'`) agreeing within `≤ ε` on `A`,
there exist a metric `ρ : MetricFun Z` and a retraction triple `(R', P')` on `ρ` extending
`(M|_C, R, P)` on `C`, satisfying `|ρ.d x y - M.d x y| < 2 * ε` on `B × B`,
`ρ.d (R' x) (r' x) ≤ ε`, and `|P' x - p' x| ≤ ε` on `B`. -/
theorem exists_approx_amalgamation {Z : Type*} {C B A : Set Z} {b : Z}
    (hcov : C ∪ B = Set.univ) (hinter : C ∩ B = A) (hB : B = A ∪ {b}) (hbA : b ∉ A)
    (M : MetricFun Z)
    (R : C → C) (P : C → ℝ) (htrC : (M.restrict C).IsTriple R P)
    (r' : B → B) (p' : B → ℝ) (htrB : (M.restrict B).IsTriple r' p')
    (hr'A : ∀ (a : Z) (ha : a ∈ A), (r' ⟨a, hB.symm ▸ Set.mem_union_left {b} ha⟩).1 ∈ A)
    {ε : ℝ} (hε : 0 < ε)
    (hR_close : ∀ (a : Z) (ha : a ∈ A),
      M.d (R ⟨a, (hinter.symm ▸ ha).1⟩).1
        (r' ⟨a, hB.symm ▸ Set.mem_union_left {b} ha⟩).1 ≤ ε)
    (hP_close : ∀ (a : Z) (ha : a ∈ A),
      |P ⟨a, (hinter.symm ▸ ha).1⟩ - p' ⟨a, hB.symm ▸ Set.mem_union_left {b} ha⟩| ≤ ε) :
    ∃ (ρ : MetricFun Z) (R' : Z → Z) (P' : Z → ℝ),
      ρ.IsTriple R' P' ∧
      (∀ x ∈ C, ∀ y ∈ C, ρ.d x y = M.d x y) ∧
      (∀ (x : Z) (hx : x ∈ C), R' x = (R ⟨x, hx⟩).1) ∧
      (∀ (x : Z) (hx : x ∈ C), P' x = P ⟨x, hx⟩) ∧
      (∀ x ∈ B, ∀ y ∈ B, |ρ.d x y - M.d x y| < 2 * ε) ∧
      (∀ (x : Z) (hx : x ∈ B), ρ.d (R' x) (r' ⟨x, hx⟩).1 ≤ ε) ∧
      (∀ (x : Z) (hx : x ∈ B), |P' x - p' ⟨x, hx⟩| ≤ ε) := by
  classical
  have hbB : b ∈ B := hB.symm ▸ Set.mem_union_right A (Set.mem_singleton b)
  have hbC : b ∉ C := fun h ↦ hbA (hinter ▸ ⟨h, hbB⟩)
  have hmemA_of_mem_B_ne_b : ∀ {x : Z}, x ∈ B → x ≠ b → x ∈ A := fun {x} hxB hxb ↦ by
    rcases (hB ▸ hxB : x ∈ A ∪ {b}) with hxA | hxb'
    · exact hxA
    · exact False.elim (hxb (Set.mem_singleton_iff.mp hxb'))
  have hmemC_of_ne_b : ∀ x : Z, x ≠ b → x ∈ C := fun x hxb ↦ by
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxC | hxB
    · exact hxC
    · exact (hinter.symm ▸ hmemA_of_mem_B_ne_b hxB hxb).1
  let rbVal : Z := (r' ⟨b, hbB⟩).1; have hrb_memB : rbVal ∈ B := (r' ⟨b, hbB⟩).2
  let rbTarget : Z :=
    if hrb : rbVal = b then b
    else (R ⟨rbVal, (hinter.symm ▸ hmemA_of_mem_B_ne_b hrb_memB hrb).1⟩).1
  let pbTarget : ℝ := if rbVal = b then 0 else max (p' ⟨b, hbB⟩) (M.d b rbTarget / 2)
  let R' : Z → Z := fun x ↦ if hxC : x ∈ C then (R ⟨x, hxC⟩).1 else rbTarget
  let P' : Z → ℝ := fun x ↦ if hxC : x ∈ C then P ⟨x, hxC⟩ else pbTarget
  have hR'_C : ∀ (x : Z) (hx : x ∈ C), R' x = (R ⟨x, hx⟩).1 := fun x hx ↦ by
    dsimp only [R']; split_ifs; rfl
  have hP'_C : ∀ (x : Z) (hx : x ∈ C), P' x = P ⟨x, hx⟩ := fun x hx ↦ by
    dsimp only [P']; split_ifs; rfl
  have hR'_b : R' b = rbTarget := by dsimp only [R']; split_ifs; rfl
  have hP'_b : P' b = pbTarget := by dsimp only [P']; split_ifs; rfl
  have hb_props :
      R' rbTarget = rbTarget ∧ P' rbTarget = 0 ∧ 0 ≤ pbTarget ∧ (pbTarget = 0 ↔ rbTarget = b) ∧
      M.d b rbTarget ≤ 2 * pbTarget ∧ |pbTarget - p' ⟨b, hbB⟩| ≤ ε / 2 ∧
      (∀ a (ha : a ∈ A), M.d (R ⟨a, (hinter.symm ▸ ha).1⟩).1 rbTarget ≤ M.d a b + ε) ∧
      ((rbTarget = b ∧ rbVal = b) ∨ (rbTarget ∈ C ∧ rbVal ∈ C ∧ M.d rbTarget rbVal ≤ ε)) := by
    by_cases hrb : rbVal = b
    · have hrt : rbTarget = b := by dsimp only [rbTarget]; split_ifs; rfl
      have hpt : pbTarget = 0 := by dsimp only [pbTarget]; split_ifs; rfl
      have hpb0 : p' ⟨b, hbB⟩ = 0 := (htrB.p_zero_iff ⟨b, hbB⟩).mpr (Subtype.ext hrb)
      refine ⟨by rw [hrt, hR'_b, hrt], by rw [hrt, hP'_b, hpt], by rw [hpt],
        by rw [hpt, hrt]; simp, by rw [hrt, hpt, M.dist_self]; norm_num,
        by rw [hpt, hpb0, sub_self, abs_zero]; positivity, fun a ha ↦ ?_, Or.inl ⟨hrt, hrb⟩⟩
      rw [hrt]; have haB : a ∈ B := hB.symm ▸ Set.mem_union_left {b} ha
      have hr2 : M.d (r' ⟨a, haB⟩).1 b ≤ M.d a b := by
        have h := htrB.r_lip ⟨a, haB⟩ ⟨b, hbB⟩
        change M.d (r' ⟨a, haB⟩).1 rbVal ≤ M.d a b at h; rwa [hrb] at h
      linarith [M.dist_triangle (R ⟨a, (hinter.symm ▸ ha).1⟩).1 (r' ⟨a, haB⟩).1 b, hR_close a ha]
    · have hrbA : rbVal ∈ A := hmemA_of_mem_B_ne_b hrb_memB hrb
      have hrbC : rbVal ∈ C := (hinter.symm ▸ hrbA).1
      let c₀ : C := R ⟨rbVal, hrbC⟩
      have hrt : rbTarget = c₀.1 := by dsimp only [rbTarget]; split_ifs; rfl
      have hpt : pbTarget = max (p' ⟨b, hbB⟩) (M.d b c₀.1 / 2) := by
        dsimp only [pbTarget]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrb, hrt]
      have hpb_pos : 0 < p' ⟨b, hbB⟩ :=
        lt_of_le_of_ne (htrB.p_nonneg ⟨b, hbB⟩) fun h0 ↦
          hrb (congrArg Subtype.val ((htrB.p_zero_iff ⟨b, hbB⟩).mp h0.symm))
      have hpt_pos : 0 < pbTarget := hpb_pos.trans_le (hpt ▸ le_max_left _ _)
      have hMc₀_rb : M.d c₀.1 rbVal ≤ ε := by
        have hr_idem_b : (r' ⟨rbVal, hB.symm ▸ Set.mem_union_left {b} hrbA⟩).1 = rbVal :=
          congrArg Subtype.val (htrB.r_idem ⟨b, hbB⟩)
        have h := hR_close rbVal hrbA; rwa [hr_idem_b] at h
      have hpt_le : pbTarget ≤ p' ⟨b, hbB⟩ + ε / 2 := by
        rw [hpt]; have htri := M.dist_triangle b rbVal c₀.1; rw [M.dist_comm rbVal c₀.1] at htri
        have hd_b : M.d b rbVal ≤ 2 * p' ⟨b, hbB⟩ := htrB.dist_r_le_two_mul_p ⟨b, hbB⟩
        exact max_le (by linarith) (by linarith)
      refine ⟨by rw [hrt, hR'_C c₀.1 c₀.2]; exact congrArg Subtype.val (htrC.r_idem ⟨rbVal, hrbC⟩),
        by rw [hrt, hP'_C c₀.1 c₀.2]; exact htrC.p_r_eq_zero ⟨rbVal, hrbC⟩, hpt_pos.le,
        ⟨fun h0 ↦ absurd h0 (ne_of_gt hpt_pos), fun h0 ↦ absurd (h0 ▸ hrt ▸ c₀.2) hbC⟩,
        by rw [hrt, hpt]; linarith [le_max_right (p' ⟨b, hbB⟩) (M.d b c₀.1 / 2)],
        by have hge : p' ⟨b, hbB⟩ ≤ pbTarget := hpt ▸ le_max_left _ _
           rw [abs_le]; exact ⟨by linarith, by linarith⟩,
        fun a ha ↦ ?_, Or.inr ⟨hrt ▸ c₀.2, hrbC, hrt ▸ hMc₀_rb⟩⟩
      rw [hrt]; have haC : a ∈ C := (hinter.symm ▸ ha).1
      have haB : a ∈ B := hB.symm ▸ Set.mem_union_left {b} ha
      have hraA : (r' ⟨a, haB⟩).1 ∈ A := hr'A a ha
      have hraC : (r' ⟨a, haB⟩).1 ∈ C := by
        have hmem := hraA; rw [← hinter] at hmem; exact hmem.1
      have hstep1 : M.d (R ⟨a, haC⟩).1 (R ⟨(r' ⟨a, haB⟩).1, hraC⟩).1 ≤ ε := by
        have h := htrC.r_lip (R ⟨a, haC⟩) ⟨(r' ⟨a, haB⟩).1, hraC⟩
        change M.d (R (R ⟨a, haC⟩)).1 (R ⟨(r' ⟨a, haB⟩).1, hraC⟩).1 ≤
          M.d (R ⟨a, haC⟩).1 (r' ⟨a, haB⟩).1 at h
        rw [htrC.r_idem ⟨a, haC⟩] at h; exact h.trans (hR_close a ha)
      have hstep2 : M.d (R ⟨(r' ⟨a, haB⟩).1, hraC⟩).1 c₀.1 ≤ M.d a b :=
        (htrC.r_lip ⟨(r' ⟨a, haB⟩).1, hraC⟩ ⟨rbVal, hrbC⟩).trans (htrB.r_lip ⟨a, haB⟩ ⟨b, hbB⟩)
      linarith [M.dist_triangle (R ⟨a, haC⟩).1 (R ⟨(r' ⟨a, haB⟩).1, hraC⟩).1 c₀.1]
  obtain ⟨hR'_rt, hP'_rt, hpt_nn, hpt_zero, hdoucha_b, hpt_close, hR_ab, hrb_end⟩ := hb_props
  have hR'_idem : ∀ x : Z, R' (R' x) = R' x := fun x ↦ by
    by_cases hxC : x ∈ C
    · rw [hR'_C x hxC, hR'_C _ (R ⟨x, hxC⟩).2]; exact congrArg Subtype.val (htrC.r_idem ⟨x, hxC⟩)
    · have hxb : x = b := by_contra fun h ↦ hxC (hmemC_of_ne_b x h)
      rw [hxb, hR'_b, hR'_rt]
  have hP'_nonneg : ∀ x : Z, 0 ≤ P' x := fun x ↦ by
    dsimp only [P']; split_ifs with hxC; exacts [htrC.p_nonneg ⟨x, hxC⟩, hpt_nn]
  have hP'_zero : ∀ x : Z, P' x = 0 ↔ R' x = x := fun x ↦ by
    by_cases hxC : x ∈ C
    · rw [hP'_C x hxC, hR'_C x hxC, htrC.p_zero_iff ⟨x, hxC⟩]
      exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    · have hxb : x = b := by_contra fun h ↦ hxC (hmemC_of_ne_b x h)
      rw [hxb, hP'_b, hR'_b]; exact hpt_zero
  let ρ : MetricFun Z := liftTripleMetric M R' P'
  have hρ_on_C : ∀ x ∈ C, ∀ y ∈ C, ρ.d x y = M.d x y := fun x hx y hy ↦ by
    change max (M.d x y) (max (M.d (R' x) (R' y)) |P' x - P' y|) = M.d x y
    rw [hR'_C x hx, hR'_C y hy, hP'_C x hx, hP'_C y hy]
    exact max_eq_left (max_le (htrC.r_lip ⟨x, hx⟩ ⟨y, hy⟩) (htrC.p_lip ⟨x, hx⟩ ⟨y, hy⟩))
  have hρ_doucha : ∀ x : Z, ρ.d x (R' x) ≤ 2 * P' x := fun x ↦ by
    by_cases hxC : x ∈ C
    · rw [hR'_C x hxC, hρ_on_C x hxC (R ⟨x, hxC⟩).1 (R ⟨x, hxC⟩).2, hP'_C x hxC]
      exact htrC.dist_r_le_two_mul_p ⟨x, hxC⟩
    · have hxb : x = b := by_contra fun h ↦ hxC (hmemC_of_ne_b x h)
      rw [hxb]
      change max (M.d b (R' b)) (max (M.d (R' b) (R' (R' b))) |P' b - P' (R' b)|) ≤ 2 * P' b
      rw [hR'_b, hR'_rt, hP'_rt, hP'_b, M.dist_self, sub_zero, abs_of_nonneg hpt_nn]
      exact max_le hdoucha_b (max_le (by linarith) (by linarith))
  refine ⟨ρ, R', P', ⟨liftTripleMetric_r_lip M hR'_idem hP'_zero, hR'_idem,
    fun x y ↦ (le_max_right _ _).trans (le_max_right _ _), hP'_nonneg, hP'_zero, hρ_doucha⟩,
    hρ_on_C, hR'_C, hP'_C, ?_, ?_, ?_⟩
  · intro x hx y hy; rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    have haux : ∀ a (ha : a ∈ A), ρ.d a b - M.d a b < 2 * ε := fun a ha ↦ by
      have haC : a ∈ C := (hinter.symm ▸ ha).1
      have haB : a ∈ B := hB.symm ▸ Set.mem_union_left {b} ha
      have h1 : M.d (R' a) (R' b) ≤ M.d a b + ε := by rw [hR'_C a haC, hR'_b]; exact hR_ab a ha
      have h2 : |P' a - P' b| ≤ M.d a b + 3 / 2 * ε := by
        rw [hP'_C a haC, hP'_b]
        have ht1 := abs_add_le (P ⟨a, haC⟩ - p' ⟨a, haB⟩) (p' ⟨a, haB⟩ - pbTarget)
        rw [sub_add_sub_cancel] at ht1
        have ht2 := abs_add_le (p' ⟨a, haB⟩ - p' ⟨b, hbB⟩) (p' ⟨b, hbB⟩ - pbTarget)
        rw [sub_add_sub_cancel, abs_sub_comm (p' ⟨b, hbB⟩) pbTarget] at ht2
        have hc1 := hP_close a ha
        have hc2 : |p' ⟨a, haB⟩ - p' ⟨b, hbB⟩| ≤ M.d a b := htrB.p_lip ⟨a, haB⟩ ⟨b, hbB⟩
        linarith
      change max (M.d a b) (max (M.d (R' a) (R' b)) |P' a - P' b|) - M.d a b < 2 * ε
      have hmax : max (M.d a b) (max (M.d (R' a) (R' b)) |P' a - P' b|) ≤ M.d a b + 3 / 2 * ε :=
        max_le (by linarith) (max_le (by linarith) h2)
      linarith
    by_cases hxb : x = b <;> by_cases hyb : y = b
    · rw [hxb, hyb, ρ.dist_self, M.dist_self]; linarith
    · rw [hxb, ρ.dist_comm b y, M.dist_comm b y]; exact haux y (hmemA_of_mem_B_ne_b hy hyb)
    · rw [hyb]; exact haux x (hmemA_of_mem_B_ne_b hx hxb)
    · rw [hρ_on_C x (hmemC_of_ne_b x hxb) y (hmemC_of_ne_b y hyb)]; linarith
  · intro x hx; by_cases hxb : x = b
    · subst hxb; have hsub : (⟨x, hx⟩ : B) = ⟨x, hbB⟩ := rfl; rw [hsub, hR'_b]
      change ρ.d rbTarget rbVal ≤ ε
      rcases hrb_end with ⟨h1, h2⟩ | ⟨hc1, hc2, hle⟩
      · rw [h1, h2, ρ.dist_self]; exact hε.le
      · rw [hρ_on_C rbTarget hc1 rbVal hc2]; exact hle
    · have hxA := hmemA_of_mem_B_ne_b hx hxb; have hxC : x ∈ C := (hinter.symm ▸ hxA).1
      have hsub : (⟨x, hx⟩ : B) = ⟨x, hB.symm ▸ Set.mem_union_left {b} hxA⟩ := rfl
      have hr'memA := hr'A x hxA
      have hr'memC : (r' ⟨x, hB.symm ▸ Set.mem_union_left {b} hxA⟩).1 ∈ C :=
        ((Set.ext_iff.mp hinter _).mpr hr'memA).1
      rw [hsub, hR'_C x hxC, hρ_on_C (R ⟨x, hxC⟩).1 (R ⟨x, hxC⟩).2 _ hr'memC]
      exact hR_close x hxA
  · intro x hx; by_cases hxb : x = b
    · subst hxb; have hsub : (⟨x, hx⟩ : B) = ⟨x, hbB⟩ := rfl; rw [hsub, hP'_b]; linarith
    · have hxA := hmemA_of_mem_B_ne_b hx hxb
      have hsub : (⟨x, hx⟩ : B) = ⟨x, hB.symm ▸ Set.mem_union_left {b} hxA⟩ := rfl
      rw [hsub, hP'_C x (hinter.symm ▸ hxA).1]; exact hP_close x hxA

/-! ### Metric and Retraction-Triple Pasting with a Close Copy -/

/-- **Metric pasting with a close copy**: given `n ≥ 1`, a type `X` covered by `n` copies
`x : Fin n → Fin m ↪ X` carrying a retraction triple `(d_n, r_n, p_n)`, a disjoint copy `X'`
enumerated by `y : Fin m ≃ X'` carrying a retraction triple `(d, r, p)`, and `ε > 0` such that:
- `|d_n (x ⟨0, hn⟩ j) (x ⟨0, hn⟩ k) - d (y j) (y k)| ≤ ε` for all `j, k : Fin m`,
- `r_n` preserves each `Set.range (x i)` and acts compatibly in indices with `r`,
- `|p_n (x i j) - p (y j)| < ε` for all `i : Fin n` and `j : Fin m`,
there exist a metric `d_next : MetricFun (X ⊕ X')` and a finite retraction triple
`(r_next, p_next)` on `X ⊕ X'` extending both `(d_n, r_n, p_n)` and `(d, r, p)` such that
`d_next (Sum.inl (x ⟨0, hn⟩ j)) (Sum.inr (y j)) = ε` for all `j : Fin m`. -/
theorem exists_close_copy_extension {X X' : Type*} {n m : ℕ} (hn : 0 < n)
    (x : Fin n → Fin m ↪ X) (hcov : (⋃ i, Set.range (x i)) = Set.univ) (y : Fin m ≃ X')
    (d_n : MetricFun X) (r_n : X → X) (p_n : X → ℝ) (htr_n : d_n.IsTriple r_n p_n)
    (d : MetricFun X') (r : X' → X') (p : X' → ℝ) (htr : d.IsTriple r p)
    {ε : ℝ} (hε : 0 < ε)
    (hdist : ∀ j k : Fin m, |d_n.d (x ⟨0, hn⟩ j) (x ⟨0, hn⟩ k) - d.d (y j) (y k)| ≤ ε)
    (hr_inv : ∀ (i : Fin n) (j : Fin m), r_n (x i j) ∈ Set.range (x i))
    (hr_match : ∀ (i : Fin n) (j k : Fin m), r_n (x i j) = x i k → r (y j) = y k)
    (hp_close : ∀ (i : Fin n) (j : Fin m), |p_n (x i j) - p (y j)| < ε) :
    ∃ (d_next : MetricFun (X ⊕ X')) (r_next : X ⊕ X' → X ⊕ X') (p_next : X ⊕ X' → ℝ),
      Finite (X ⊕ X') ∧
      d_next.IsTriple r_next p_next ∧
      (∀ u v : X, d_next.d (Sum.inl u) (Sum.inl v) = d_n.d u v) ∧
      (∀ u v : X', d_next.d (Sum.inr u) (Sum.inr v) = d.d u v) ∧
      (∀ u : X, r_next (Sum.inl u) = Sum.inl (r_n u)) ∧
      (∀ u : X', r_next (Sum.inr u) = Sum.inr (r u)) ∧
      (∀ u : X, p_next (Sum.inl u) = p_n u) ∧
      (∀ u : X', p_next (Sum.inr u) = p u) ∧
      (∀ j : Fin m, d_next.d (Sum.inl (x ⟨0, hn⟩ j)) (Sum.inr (y j)) = ε) := by
  classical
  have hX_fin : Finite X :=
    Set.finite_univ_iff.mp (hcov ▸ Set.finite_iUnion fun i ↦ Set.finite_range (x i))
  have : Fintype X := Fintype.ofFinite X
  have : Fintype X' := Fintype.ofEquiv (Fin m) y
  have hSum_fin : Finite (X ⊕ X') := inferInstance
  let r_next : X ⊕ X' → X ⊕ X' := Sum.map r_n r
  let p_next : X ⊕ X' → ℝ := Sum.elim p_n p
  by_cases hm : m = 0
  · subst hm; have hX'emp : IsEmpty X' := y.symm.isEmpty
    let d_next : MetricFun (X ⊕ X') :=
      { d := fun u v ↦ match u, v with
          | Sum.inl a, Sum.inl b => d_n.d a b | Sum.inr a, _ | _, Sum.inr a => isEmptyElim a
        dist_self := fun u ↦ by
          cases u with | inl a => exact d_n.dist_self a | inr b => exact isEmptyElim b
        eq_of_dist_eq_zero := fun {u v} h ↦ by
          cases u with
          | inl a => cases v with
            | inl b => exact congrArg Sum.inl (d_n.eq_of_dist_eq_zero h)
            | inr b => exact isEmptyElim b
          | inr a => exact isEmptyElim a
        dist_comm := fun u v ↦ by
          cases u with
          | inl a => cases v with
            | inl b => exact d_n.dist_comm a b | inr b => exact isEmptyElim b
          | inr a => exact isEmptyElim a
        dist_triangle := fun u v w ↦ by
          cases u with
          | inl a => cases v with
            | inl b => cases w with
              | inl c => exact d_n.dist_triangle a b c | inr c => exact isEmptyElim c
            | inr b => exact isEmptyElim b
          | inr a => exact isEmptyElim a }
    refine ⟨d_next, r_next, p_next, hSum_fin,
      ⟨fun u v ↦ by
        cases u with
        | inl a => cases v with
          | inl b => exact htr_n.r_lip a b | inr b => exact isEmptyElim b
        | inr a => exact isEmptyElim a,
       fun u ↦ by
        cases u with
        | inl a => exact congrArg Sum.inl (htr_n.r_idem a) | inr a => exact isEmptyElim a,
       fun u v ↦ by
        cases u with
        | inl a => cases v with
          | inl b => exact htr_n.p_lip a b | inr b => exact isEmptyElim b
        | inr a => exact isEmptyElim a,
       fun u ↦ by cases u with | inl a => exact htr_n.p_nonneg a | inr a => exact isEmptyElim a,
       fun u ↦ by
        cases u with
        | inl a => simpa [r_next, p_next] using htr_n.p_zero_iff a
        | inr a => exact isEmptyElim a,
       fun u ↦ by
        cases u with
        | inl a => exact htr_n.dist_r_le_two_mul_p a | inr a => exact isEmptyElim a⟩,
      fun _ _ ↦ rfl, fun u ↦ isEmptyElim u, fun _ ↦ rfl, fun u ↦ isEmptyElim u,
      fun _ ↦ rfl, fun u ↦ isEmptyElim u, fun j ↦ j.elim0⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hFin_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let i₀ : Fin n := ⟨0, hn⟩; let x1 : Fin m → X := fun j ↦ x i₀ j
  choose ρ_idx hρ_idx using hr_inv i₀
  have hr_y_idx : ∀ j : Fin m, r (y j) = y (ρ_idx j) :=
    fun j ↦ hr_match i₀ j (ρ_idx j) (hρ_idx j).symm
  let d_next : MetricFun (X ⊕ X') :=
    bridgeMetricFun d_n d Finset.univ hFin_ne x1 y hε fun j _ k _ ↦ by linarith [hdist j k]
  have hbridge_r_lip : ∀ u v,
      bridgeDist d_n d Finset.univ hFin_ne x1 y ε (r_n u) (r v) ≤
        bridgeDist d_n d Finset.univ hFin_ne x1 y ε u v := fun u v ↦ by
    obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_inf' hFin_ne
      fun q : Fin m ↦ d_n.d u (x1 q) + ε + d.d (y q) v
    have hle : bridgeDist d_n d Finset.univ hFin_ne x1 y ε (r_n u) (r v) ≤
        d_n.d (r_n u) (x1 (ρ_idx q)) + ε + d.d (y (ρ_idx q)) (r v) :=
      Finset.inf'_le (s := Finset.univ)
        (f := fun k : Fin m ↦ d_n.d (r_n u) (x1 k) + ε + d.d (y k) (r v))
        (Finset.mem_univ (ρ_idx q))
    change bridgeDist d_n d Finset.univ hFin_ne x1 y ε (r_n u) (r v) ≤
      d_n.d (r_n u) ((x i₀) (ρ_idx q)) + ε + d.d (y (ρ_idx q)) (r v) at hle
    rw [hρ_idx q, ← hr_y_idx q] at hle
    change bridgeDist d_n d Finset.univ hFin_ne x1 y ε (r_n u) (r v) ≤ Finset.univ.inf' hFin_ne _
    linarith [htr_n.r_lip u (x1 q), htr.r_lip (y q) v]
  have hbridge_p_lip : ∀ u v,
      |p_n u - p v| ≤ bridgeDist d_n d Finset.univ hFin_ne x1 y ε u v := fun u v ↦ by
    obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_inf' hFin_ne
      fun q : Fin m ↦ d_n.d u (x1 q) + ε + d.d (y q) v
    have ht1 := abs_add_le (p_n u - p_n (x1 q)) (p_n (x1 q) - p v); rw [sub_add_sub_cancel] at ht1
    have ht2 := abs_add_le (p_n (x1 q) - p (y q)) (p (y q) - p v); rw [sub_add_sub_cancel] at ht2
    change |p_n u - p v| ≤ Finset.univ.inf' hFin_ne _
    linarith [htr_n.p_lip u (x1 q), hp_close i₀ q, htr.p_lip (y q) v]
  refine ⟨d_next, r_next, p_next, hSum_fin, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun j ↦ bridgeDist_anchor d_n d Finset.univ hFin_ne x1 y ε (Finset.mem_univ j)⟩
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · cases u with
    | inl a => cases v with | inl b => exact htr_n.r_lip a b | inr b => exact hbridge_r_lip a b
    | inr a => cases v with | inl b => exact hbridge_r_lip b a | inr b => exact htr.r_lip a b
  · cases u with
    | inl a => exact congrArg Sum.inl (htr_n.r_idem a)
    | inr a => exact congrArg Sum.inr (htr.r_idem a)
  · cases u with
    | inl a => cases v with | inl b => exact htr_n.p_lip a b | inr b => exact hbridge_p_lip a b
    | inr a => cases v with
      | inl b => rw [abs_sub_comm]; exact hbridge_p_lip b a | inr b => exact htr.p_lip a b
  · cases u with | inl a => exact htr_n.p_nonneg a | inr a => exact htr.p_nonneg a
  · cases u with
    | inl a => simpa [r_next, p_next] using htr_n.p_zero_iff a
    | inr a => simpa [r_next, p_next] using htr.p_zero_iff a
  · cases u with
    | inl a => exact htr_n.dist_r_le_two_mul_p a
    | inr a => exact htr.dist_r_le_two_mul_p a

end Papers.arxiv_2604_05813
