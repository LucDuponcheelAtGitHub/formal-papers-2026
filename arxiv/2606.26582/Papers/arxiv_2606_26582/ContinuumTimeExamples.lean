module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26582.ContinuumTree
public import Papers.arxiv_2606_26582.ContinuumTreeExamples
public import Papers.arxiv_2606_26582.TransitiveReduction

/-!
# Section 10: Continuum-Time Examples and Zeno Pathologies

Formalization of Section 10 of Shravan Luckraz, "Time Structure in
Infinite Extensive Games" (`arXiv:2606.26582v3`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Section 10.1 (`twoPeakA`, `twoPeakV`, `twoPeakB`, `TwoPeakAVB`,
  `twoPeak_AVB_transitiveReduction`, `twoPeakAVB_treeHeight_strictMono`): finite subtree
  $\{A, V, B\}$ of `ExcursionTree twoPeakExcursion`, interval-finiteness `(H)`, unique transitive
  reduction $\{(V, A), (V, B)\}$, and strict `treeHeight` labeling.
- Section 10.2 (`ratUnit_denselyOrdered`, `ratUnit_no_covBy`,
  `ratUnit_not_exists_isTransitiveReduction`, `ratUnit_exists_strictMono_real`, and `≃o`
  generalizations): dense order $\mathbb{Q} \cap [0, 1]$ with a real time labeling but no covers
  and no transitive reduction.
- Section 10.3 (`zenoTime`, `ZenoTimeOrder`, `zenoTimeOrder_not_isIntervalFinite`,
  `zenoTimeOrder_not_exists_nat_rank`, `zenoTimeOrder_not_exists_isTransitiveReduction`,
  `twoPeak_zeno_distinct_limits`, `zenoSawExcursion`, `zenoSaw_distinct_equal_height_tendsto`):
  Zeno accumulation at $t_n = 1 - 2^{-n}$ and $t_\infty = 1$, failure of interval-finiteness and
  discrete ranks, and continuous height assigning identical limits to distinct classes.

## Source correspondence

- `newtreeinfinite.tex`, lines 664–681.
-/

public section

namespace Papers.arxiv_2606_26582

open Filter Metric Set Topology

/-! ## Section 10.1: Piecewise-linear continuum tree finite subtree `{A, V, B}` -/

section PiecewiseLinearSubtree

private noncomputable def ptQuarter : Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
private noncomputable def ptHalf : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def ptThreeQuarter : Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩

/-- Left peak class $A = [1/4]$ in `ExcursionTree twoPeakExcursion`. -/
noncomputable def twoPeakA : ExcursionTree twoPeakExcursion :=
  excursionProj twoPeakExcursion ⟨1 / 4, by norm_num, by norm_num⟩

/-- Definitional expansion of `twoPeakA`. -/
theorem twoPeakA_def :
    twoPeakA = excursionProj twoPeakExcursion ⟨1 / 4, by norm_num, by norm_num⟩ := by
  unfold twoPeakA; rfl

/-- Interior valley class $V = [1/2]$ in `ExcursionTree twoPeakExcursion`. -/
noncomputable def twoPeakV : ExcursionTree twoPeakExcursion :=
  excursionProj twoPeakExcursion ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional expansion of `twoPeakV`. -/
theorem twoPeakV_def :
    twoPeakV = excursionProj twoPeakExcursion ⟨1 / 2, by norm_num, by norm_num⟩ := by
  unfold twoPeakV; rfl

/-- Right peak class $B = [3/4]$ in `ExcursionTree twoPeakExcursion`. -/
noncomputable def twoPeakB : ExcursionTree twoPeakExcursion :=
  excursionProj twoPeakExcursion ⟨3 / 4, by norm_num, by norm_num⟩

/-- Definitional expansion of `twoPeakB`. -/
theorem twoPeakB_def :
    twoPeakB = excursionProj twoPeakExcursion ⟨3 / 4, by norm_num, by norm_num⟩ := by
  unfold twoPeakB; rfl

private lemma twoPeak_at_quarter : twoPeakExcursion ptQuarter = 1 := by
  rw [twoPeakExcursion_apply]; dsimp [ptQuarter]; norm_num

private lemma twoPeak_at_half : twoPeakExcursion ptHalf = 1 / 2 := by
  rw [twoPeakExcursion_apply]; dsimp [ptHalf]; norm_num

private lemma twoPeak_at_threeQuarter : twoPeakExcursion ptThreeQuarter = 1 := by
  rw [twoPeakExcursion_apply]; dsimp [ptThreeQuarter]; norm_num

private lemma excursionMin_twoPeak_mid (s t : Icc (0 : ℝ) 1) (hs1 : 1 / 4 ≤ s.1)
    (hs2 : s.1 ≤ 3 / 4) (ht1 : 1 / 4 ≤ t.1) (ht2 : t.1 ≤ 3 / 4)
    (hm : ptHalf ∈ uIcc s t) : excursionMin twoPeakExcursion s t = 1 / 2 := by
  refine le_antisymm (twoPeak_at_half ▸ excursionMin_le_of_mem_uIcc _ hm)
    (le_excursionMin _ fun u hu ↦ ?_)
  have ⟨hu1, hu2⟩ : 1 / 4 ≤ u.1 ∧ u.1 ≤ 3 / 4 := by
    rcases le_total s t with h | h
    · rw [uIcc_of_le h] at hu; exact ⟨hs1.trans hu.1, (show u.1 ≤ t.1 from hu.2).trans ht2⟩
    · rw [uIcc_of_ge h] at hu; exact ⟨ht1.trans hu.1, (show u.1 ≤ s.1 from hu.2).trans hs2⟩
  rw [twoPeakExcursion_apply]
  exact le_min (by linarith) (le_min (by linarith [abs_nonneg (u.1 - 1 / 2)]) (by linarith))

private lemma hm_q_h : excursionMin twoPeakExcursion ptQuarter ptHalf = 1 / 2 :=
  excursionMin_twoPeak_mid ptQuarter ptHalf (by norm_num [ptQuarter]) (by norm_num [ptQuarter])
    (by norm_num [ptHalf]) (by norm_num [ptHalf]) right_mem_uIcc

private lemma hm_h_tq : excursionMin twoPeakExcursion ptHalf ptThreeQuarter = 1 / 2 :=
  excursionMin_twoPeak_mid ptHalf ptThreeQuarter (by norm_num [ptHalf]) (by norm_num [ptHalf])
    (by norm_num [ptThreeQuarter]) (by norm_num [ptThreeQuarter]) left_mem_uIcc

private lemma hm_q_tq : excursionMin twoPeakExcursion ptQuarter ptThreeQuarter = 1 / 2 :=
  excursionMin_twoPeak_mid ptQuarter ptThreeQuarter (by norm_num [ptQuarter])
    (by norm_num [ptQuarter]) (by norm_num [ptThreeQuarter]) (by norm_num [ptThreeQuarter]) <| by
      have h : ptQuarter ≤ ptThreeQuarter := by change (1 / 4 : ℝ) ≤ 3 / 4; norm_num
      rw [uIcc_of_le h]
      exact ⟨by norm_num [ptQuarter, ptHalf], by norm_num [ptHalf, ptThreeQuarter]⟩

/-- Exact pairwise tree distances among $A = [1/4]$, $V = [1/2]$, and $B = [3/4]$. -/
theorem twoPeak_AVB_distances :
    dist twoPeakA twoPeakV = 1 / 2 ∧
      dist twoPeakV twoPeakB = 1 / 2 ∧ dist twoPeakA twoPeakB = 1 := by
  rw [twoPeakA_def, twoPeakV_def, twoPeakB_def]
  change dist (excursionProj twoPeakExcursion ptQuarter) (excursionProj _ ptHalf) = 1 / 2 ∧
    dist (excursionProj twoPeakExcursion ptHalf) (excursionProj _ ptThreeQuarter) = 1 / 2 ∧
    dist (excursionProj twoPeakExcursion ptQuarter) (excursionProj _ ptThreeQuarter) = 1
  simp only [dist_excursionProj, excursionDist_def, twoPeak_at_quarter, twoPeak_at_half,
    twoPeak_at_threeQuarter, hm_q_h, hm_h_tq, hm_q_tq]; norm_num

/-- Distinctness of $A = [1/4]$, $V = [1/2]$, and $B = [3/4]$ in
`ExcursionTree twoPeakExcursion`. -/
theorem twoPeak_AVB_distinct :
    twoPeakA ≠ twoPeakV ∧ twoPeakV ≠ twoPeakB ∧ twoPeakA ≠ twoPeakB := by
  obtain ⟨hAV, hVB, hAB⟩ := twoPeak_AVB_distances
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    [rw [h, dist_self] at hAV; rw [h, dist_self] at hVB; rw [h, dist_self] at hAB] <;>
    norm_num at *

/-- The valley $V = [1/2]$ lies on the metric geodesic segment $[A, B]$. -/
theorem twoPeak_V_mem_metricSegment_AB :
    twoPeakV ∈ Metric.metricSegment (ExcursionTree twoPeakExcursion) twoPeakA twoPeakB := by
  rw [Metric.mem_metricSegment_iff]; obtain ⟨hAV, hVB, hAB⟩ := twoPeak_AVB_distances; linarith

/-- Strict prefix relation $V < A$ in `ExcursionTree twoPeakExcursion`. -/
theorem twoPeak_V_lt_A : twoPeakV < twoPeakA := by
  rw [excursionTree_lt_iff, twoPeakV_def, twoPeakA_def, treePrefix_excursionProj_iff]
  refine ⟨twoPeak_AVB_distinct.1.symm, ?_⟩
  change excursionMin twoPeakExcursion ptHalf ptQuarter = twoPeakExcursion ptHalf
  rw [excursionMin_comm, hm_q_h, twoPeak_at_half]

/-- Strict prefix relation $V < B$ in `ExcursionTree twoPeakExcursion`. -/
theorem twoPeak_V_lt_B : twoPeakV < twoPeakB := by
  rw [excursionTree_lt_iff, twoPeakV_def, twoPeakB_def, treePrefix_excursionProj_iff]
  refine ⟨twoPeak_AVB_distinct.2.1, ?_⟩
  change excursionMin twoPeakExcursion ptHalf ptThreeQuarter = twoPeakExcursion ptHalf
  rw [hm_h_tq, twoPeak_at_half]

/-- The two peaks $A$ and $B$ are incomparable under the rooted prefix order. -/
theorem twoPeak_AB_incomparable : ¬ twoPeakA ≤ twoPeakB ∧ ¬ twoPeakB ≤ twoPeakA := by
  have htA : treeHeight twoPeakExcursion twoPeakA = 1 :=
    (twoPeakA_def ▸ treeHeight_excursionProj twoPeakExcursion ptQuarter).trans twoPeak_at_quarter
  have htB : treeHeight twoPeakExcursion twoPeakB = 1 :=
    (twoPeakB_def ▸ treeHeight_excursionProj twoPeakExcursion ptThreeQuarter).trans
      twoPeak_at_threeQuarter
  have hno : ∀ {x y : ExcursionTree twoPeakExcursion},
      x ≠ y → treeHeight twoPeakExcursion x = 1 → treeHeight twoPeakExcursion y = 1 →
        ¬ x ≤ y := fun hne hx hy hle ↦ by
    have hlt := lt_of_le_of_ne hle hne; rw [excursionTree_lt_iff] at hlt
    have hh := treeHeight_strictMono twoPeakExcursion hlt
    rw [← treeHeight_def, ← treeHeight_def, hx, hy] at hh; exact lt_irrefl 1 hh
  exact ⟨hno twoPeak_AVB_distinct.2.2 htA htB, hno twoPeak_AVB_distinct.2.2.symm htB htA⟩

/-- The three-element subtree $N = \{A, V, B\} \subseteq T_g$ with the induced prefix order. -/
@[ext]
structure TwoPeakAVB where
  /-- Underlying point in `ExcursionTree twoPeakExcursion`. -/
  val : ExcursionTree twoPeakExcursion
  /-- Membership in `{twoPeakA, twoPeakV, twoPeakB}`. -/
  mem : val ∈ ({twoPeakA, twoPeakV, twoPeakB} : Set (ExcursionTree twoPeakExcursion))

namespace TwoPeakAVB

/-- Element $A = [1/4]$ in `TwoPeakAVB`. -/
noncomputable def a : TwoPeakAVB := ⟨twoPeakA, by simp⟩
/-- Element $V = [1/2]$ in `TwoPeakAVB`. -/
noncomputable def v : TwoPeakAVB := ⟨twoPeakV, by simp⟩
/-- Element $B = [3/4]$ in `TwoPeakAVB`. -/
noncomputable def b : TwoPeakAVB := ⟨twoPeakB, by simp⟩

/-- Underlying value of `a`. -/
@[simp] theorem val_a : a.val = twoPeakA := by unfold a; rfl
/-- Underlying value of `v`. -/
@[simp] theorem val_v : v.val = twoPeakV := by unfold v; rfl
/-- Underlying value of `b`. -/
@[simp] theorem val_b : b.val = twoPeakB := by unfold b; rfl

/-- Exhaustion of `TwoPeakAVB` into `{a, v, b}`. -/
theorem eq_a_or_v_or_b (x : TwoPeakAVB) : x = a ∨ x = v ∨ x = b := by
  rcases x.mem with h | h | h
  · exact Or.inl (TwoPeakAVB.ext h)
  · exact Or.inr (Or.inl (TwoPeakAVB.ext h))
  · exact Or.inr (Or.inr (TwoPeakAVB.ext (by simpa using h)))

noncomputable instance instPartialOrder : PartialOrder TwoPeakAVB :=
  PartialOrder.lift TwoPeakAVB.val (fun _ _ h ↦ TwoPeakAVB.ext h)

/-- Characterization of `≤` on `TwoPeakAVB`. -/
@[simp, grind =] theorem le_iff (x y : TwoPeakAVB) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
/-- Characterization of `<` on `TwoPeakAVB`. -/
@[simp, grind =] theorem lt_iff (x y : TwoPeakAVB) : x < y ↔ x.val < y.val := Iff.rfl

instance instFinite : Finite TwoPeakAVB :=
  Finite.of_surjective (fun i : Fin 3 ↦ match i with | 0 => a | 1 => v | 2 => b) fun x ↦ by
    rcases eq_a_or_v_or_b x with rfl | rfl | rfl <;>
      [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

end TwoPeakAVB

/-- The finite subtree $N = \{A, V, B\}$ satisfies interval-finiteness `(H)`. -/
theorem twoPeakAVB_isIntervalFinite : IsIntervalFinite TwoPeakAVB :=
  isIntervalFinite_of_finite TwoPeakAVB

/-- Strict order characterization on `TwoPeakAVB`: `x < y` holds iff `x = v` and `y ∈ {a, b}`. -/
theorem twoPeakAVB_lt_iff (x y : TwoPeakAVB) :
    x < y ↔ x = TwoPeakAVB.v ∧ (y = TwoPeakAVB.a ∨ y = TwoPeakAVB.b) := by
  constructor
  · intro hxy
    have hVltA : TwoPeakAVB.v < TwoPeakAVB.a := twoPeak_V_lt_A
    have hVltB : TwoPeakAVB.v < TwoPeakAVB.b := twoPeak_V_lt_B
    rcases TwoPeakAVB.eq_a_or_v_or_b x with rfl | rfl | rfl <;>
      rcases TwoPeakAVB.eq_a_or_v_or_b y with rfl | rfl | rfl
    all_goals try exact absurd hxy (lt_irrefl _)
    · exact absurd (hVltA.trans hxy) (lt_irrefl _)
    · exact absurd hxy.le twoPeak_AB_incomparable.1
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
    · exact absurd hxy.le twoPeak_AB_incomparable.2
    · exact absurd (hVltB.trans hxy) (lt_irrefl _)
  · rintro ⟨rfl, rfl | rfl⟩ <;> [exact twoPeak_V_lt_A; exact twoPeak_V_lt_B]

/-- Cover relation characterization on `TwoPeakAVB`: `x ⋖ y` iff `(x, y) ∈ {(V, A), (V, B)}`. -/
theorem twoPeakAVB_covBy_iff (x y : TwoPeakAVB) :
    x ⋖ y ↔ x = TwoPeakAVB.v ∧ (y = TwoPeakAVB.a ∨ y = TwoPeakAVB.b) := by
  rw [CovBy, twoPeakAVB_lt_iff]
  refine ⟨fun h ↦ h.1, fun ⟨hx, hy⟩ ↦ ⟨⟨hx, hy⟩, fun z hxz hzy ↦ ?_⟩⟩
  rw [twoPeakAVB_lt_iff] at hxz hzy
  rcases hxz.2 with rfl | rfl
  · exact twoPeak_AVB_distinct.1 (by simpa using congrArg TwoPeakAVB.val hzy.1)
  · exact twoPeak_AVB_distinct.2.1 (by simpa using congrArg TwoPeakAVB.val hzy.1.symm)

/-- The unique transitive reduction of `TwoPeakAVB` consists precisely of `(V, A)` and `(V, B)`.
-/
theorem twoPeak_AVB_transitiveReduction :
    IsTransitiveReduction (· < · : TwoPeakAVB → TwoPeakAVB → Prop)
        (fun x y ↦ x = TwoPeakAVB.v ∧ (y = TwoPeakAVB.a ∨ y = TwoPeakAVB.b)) ∧
      ∀ F : TwoPeakAVB → TwoPeakAVB → Prop,
        IsTransitiveReduction (· < ·) F →
          F = fun x y ↦ x = TwoPeakAVB.v ∧ (y = TwoPeakAVB.a ∨ y = TwoPeakAVB.b) := by
  have hcov : (· ⋖ · : TwoPeakAVB → TwoPeakAVB → Prop) =
      fun x y ↦ x = TwoPeakAVB.v ∧ (y = TwoPeakAVB.a ∨ y = TwoPeakAVB.b) :=
    funext fun x ↦ funext fun y ↦ propext (twoPeakAVB_covBy_iff x y)
  rw [← hcov]
  exact ⟨covBy_isTransitiveReduction_of_isIntervalFinite twoPeakAVB_isIntervalFinite,
    fun _ hF ↦ eq_covBy_of_isTransitiveReduction hF⟩

/-- `treeHeight twoPeakExcursion` yields a strictly monotone time labeling on `TwoPeakAVB` and a
strong time structure on its strict-order digraph. -/
theorem twoPeakAVB_treeHeight_strictMono :
    StrictMono (fun x : TwoPeakAVB ↦ treeHeight twoPeakExcursion x.val) ∧
      IsStrongTimeStructure ⟨(· < · : TwoPeakAVB → TwoPeakAVB → Prop)⟩
        (fun x : TwoPeakAVB ↦ treeHeight twoPeakExcursion x.val) := by
  have hmono : StrictMono (fun x : TwoPeakAVB ↦ treeHeight twoPeakExcursion x.val) := by
    intro x y hxy; rw [TwoPeakAVB.lt_iff, excursionTree_lt_iff] at hxy
    simpa only [treeHeight_def] using treeHeight_strictMono twoPeakExcursion hxy
  exact ⟨hmono, isStrongTimeStructure_iff.mpr fun _ _ hxy ↦ hmono hxy⟩

end PiecewiseLinearSubtree

/-! ## Section 10.2: Dense order without covers (`ℚ ∩ [0, 1]`) -/

section DenseOrderWithoutCovers

/-- `Set.Icc (0 : ℚ) 1` is densely ordered via midpoints. -/
theorem ratUnit_denselyOrdered :
    ∀ a b : Icc (0 : ℚ) 1, a < b → ∃ c : Icc (0 : ℚ) 1, a < c ∧ c < b := fun a b hab ↦
  ⟨⟨(a.1 + b.1) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩,
    by change a.1 < (a.1 + b.1) / 2; linarith [(show a.1 < b.1 from hab)],
    by change (a.1 + b.1) / 2 < b.1; linarith [(show a.1 < b.1 from hab)]⟩

/-- Any partial order `X` order-isomorphic to `Set.Icc (0 : ℚ) 1` has no covers. -/
theorem orderIso_ratUnit_no_covBy {X : Type*} [PartialOrder X] (e : X ≃o Icc (0 : ℚ) 1) :
    ∀ x y : X, ¬ (x ⋖ y) := fun x y hcov ↦ by
  obtain ⟨c, hxc, hcy⟩ := ratUnit_denselyOrdered (e x) (e y) (e.lt_iff_lt.mpr hcov.lt)
  exact hcov.2 (e.lt_symm_apply.mpr hxc) (e.symm_apply_lt.mpr hcy)

/-- Any partial order `X` order-isomorphic to `Set.Icc (0 : ℚ) 1` violates interval-finiteness. -/
theorem orderIso_ratUnit_not_isIntervalFinite {X : Type*} [PartialOrder X]
    (e : X ≃o Icc (0 : ℚ) 1) : ¬ IsIntervalFinite X := by
  rw [isIntervalFinite_iff]; intro hfin
  have h01 : e.symm ⟨0, le_rfl, zero_le_one⟩ < e.symm ⟨1, zero_le_one, le_rfl⟩ :=
    e.symm.lt_iff_lt.mpr (by change (0 : ℚ) < 1; norm_num)
  let g : ℕ → X := fun n ↦ e.symm ⟨1 / ((n : ℚ) + 1), by positivity,
    div_le_one_of_le₀ (by norm_cast; omega) (by positivity)⟩
  have hmem : ∀ n : ℕ,
      g n ∈ Icc (e.symm ⟨0, le_rfl, zero_le_one⟩) (e.symm ⟨1, zero_le_one, le_rfl⟩) := fun n ↦
    ⟨e.symm.le_iff_le.mpr (by change (0 : ℚ) ≤ 1 / ((n : ℚ) + 1); positivity),
      e.symm.le_iff_le.mpr (by
        change 1 / ((n : ℚ) + 1) ≤ (1 : ℚ)
        exact div_le_one_of_le₀ (by norm_cast; omega) (by positivity))⟩
  have hinj : Function.Injective g := fun m n hmn ↦ by
    have hval := congrArg (fun z : X ↦ (e z).1) hmn
    dsimp [g] at hval; rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at hval
    have hm0 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hn0 : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp at hval; exact Nat.cast_injective (by linarith : (m : ℚ) = n)
  exact Set.infinite_of_injective_forall_mem hinj hmem (hfin _ _ h01)

/-- Any partial order `X` order-isomorphic to `Set.Icc (0 : ℚ) 1` admits no transitive
reduction of `(· < ·)`. -/
theorem orderIso_ratUnit_not_exists_isTransitiveReduction {X : Type*} [PartialOrder X]
    (e : X ≃o Icc (0 : ℚ) 1) : ¬ ∃ F : X → X → Prop, IsTransitiveReduction (· < ·) F := by
  rintro ⟨F, hF⟩
  have hcov := (isTransitiveReduction_iff_covBy_and_transGen.mp hF).2
  have h01 : e.symm ⟨0, le_rfl, zero_le_one⟩ < e.symm ⟨1, zero_le_one, le_rfl⟩ :=
    e.symm.lt_iff_lt.mpr (by change (0 : ℚ) < 1; norm_num)
  have htr : Relation.TransGen (· ⋖ · : X → X → Prop)
      (e.symm ⟨0, le_rfl, zero_le_one⟩) (e.symm ⟨1, zero_le_one, le_rfl⟩) :=
    (iff_of_eq (congrFun (congrFun hcov _) _)).mpr h01
  obtain ⟨_, hz, -⟩ := Relation.TransGen.head'_iff.mp htr
  exact orderIso_ratUnit_no_covBy e _ _ hz

/-- Any partial order `X` order-isomorphic to `Set.Icc (0 : ℚ) 1` admits a strictly increasing
real-valued time labeling and a strong time structure on its strict-order digraph. -/
theorem orderIso_ratUnit_exists_strictMono_real {X : Type*} [PartialOrder X]
    (e : X ≃o Icc (0 : ℚ) 1) :
    ∃ f : X → ℝ, StrictMono f ∧ IsStrongTimeStructure ⟨(· < · : X → X → Prop)⟩ f :=
  ⟨fun x ↦ ((e x).1 : ℝ), fun _ _ hxy ↦ Rat.cast_lt.mpr (e.lt_iff_lt.mpr hxy),
    isStrongTimeStructure_iff.mpr fun _ _ hxy ↦ Rat.cast_lt.mpr (e.lt_iff_lt.mpr hxy)⟩

/-- There are no cover pairs in `Set.Icc (0 : ℚ) 1`. -/
theorem ratUnit_no_covBy : ∀ a b : Icc (0 : ℚ) 1, ¬ (a ⋖ b) :=
  orderIso_ratUnit_no_covBy (OrderIso.refl _)

/-- `Set.Icc (0 : ℚ) 1` admits no transitive reduction of `(· < ·)`. -/
theorem ratUnit_not_exists_isTransitiveReduction :
    ¬ ∃ F : Icc (0 : ℚ) 1 → Icc (0 : ℚ) 1 → Prop, IsTransitiveReduction (· < ·) F :=
  orderIso_ratUnit_not_exists_isTransitiveReduction (OrderIso.refl _)

/-- `Set.Icc (0 : ℚ) 1` admits a strictly increasing real-valued time labeling. -/
theorem ratUnit_exists_strictMono_real : ∃ f : Icc (0 : ℚ) 1 → ℝ, StrictMono f :=
  let ⟨f, hf, _⟩ := orderIso_ratUnit_exists_strictMono_real (OrderIso.refl _); ⟨f, hf⟩

end DenseOrderWithoutCovers

end Papers.arxiv_2606_26582
