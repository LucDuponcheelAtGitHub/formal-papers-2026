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

public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2606_26582.ContinuumTreeExamples
public import Papers.arxiv_2606_26582.ErrataCounterexamples

import Mathlib.Analysis.Real.Cardinality

/-!
# Continuum Counterexamples for Source Discrepancies (`arXiv:2606.26582v3`)

Explicit, compiling counterexamples on genuine continuum and Borel carriers for compiled-source
discrepancies in Sections 7 and 9 (and their Appendix proofs) of Shravan Luckraz, "Time Structure
in Infinite Extensive Games" (`arXiv:2606.26582v3`,
`newtreeinfinite.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). See `ErrataCounterexamples.lean` for Errata 1–2,
`FiniteAndDiamondErrata.lean` for Errata 3, 4, and 8, and `BorelKrnCounterexample.lean` for
Erratum 9.

## Main declarations

- Erratum 5 (Section 7 Example 3):
  `erratum5_sec7_example3`, `erratum5_sec7_twoPeak_not_two_connected_components`.
- Erratum 6 (Section 9 `thm:debure_continuum` & Appendix):
  `erratum6a_sec9_closed_orderDense_compact_vacuous`,
  `erratum6a_sec9_closed_order_not_open_contours`,
  `jumpPhi`, `jumpRel`, `erratum6b_sec9_open_orderDense_not_continuous_rep`.
- Erratum 7 (Section 9 `thm:polish` & Appendix):
  `erratum7a_sec9_polish_twoCycle_no_strong`, `lexProdDigraph`,
  `erratum7b_sec9_polish_lexProd_no_real_labeling`.
-/

public section

namespace Papers.arxiv_2606_26582

open Filter Function Metric Relation Set Topology

/-! ### Erratum 5: Section 7 Example 3, Piecewise-Linear Two-Peak Excursion -/

section Erratum5

/-- **Erratum 5** (Section 7 Example 3): the literal piecewise formulas disagree at `1/4` and
`3/4`, the repaired two-peak excursion with interior dip `1/2` has degree `≥ 3` (separating
`{[1/2]}ᶜ` into three nonempty disjoint open components), and degree `2` holds only when the
interior dip reaches `0`. -/
theorem erratum5_sec7_example3 :
    (¬ ∃ g : ℝ → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), g t = 4 * t) ∧
      (∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), g t = 1 - 2 * |t - 1 / 2|) ∧
      (∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, g t = 4 * (1 - t))) ∧
    (∃ U₀ U₁ U₂ : Set (ExcursionTree twoPeakExcursion),
      IsOpen U₀ ∧ IsOpen U₁ ∧ IsOpen U₂ ∧
      excursionRoot twoPeakExcursion ∈ U₀ ∧
      excursionProj twoPeakExcursion ⟨1 / 4, by norm_num, by norm_num⟩ ∈ U₁ ∧
      excursionProj twoPeakExcursion ⟨3 / 4, by norm_num, by norm_num⟩ ∈ U₂ ∧
      Disjoint U₀ U₁ ∧ Disjoint U₀ U₂ ∧ Disjoint U₁ U₂ ∧
      U₀ ∪ U₁ ∪ U₂ =
        ({excursionProj twoPeakExcursion ⟨1 / 2, by norm_num, by norm_num⟩}ᶜ)) ∧
    (∃ U V : Set (ExcursionTree twoPeakZeroDipExcursion),
      IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      excursionProj twoPeakZeroDipExcursion ⟨1 / 4, by norm_num, by norm_num⟩ ∈ U ∧
      excursionProj twoPeakZeroDipExcursion ⟨3 / 4, by norm_num, by norm_num⟩ ∈ V ∧
      U ∪ V =
        ({excursionProj twoPeakZeroDipExcursion ⟨1 / 2, by norm_num, by norm_num⟩}ᶜ)) :=
  ⟨literalTwoPeak_inconsistent, twoPeak_dip_separates, twoPeakZeroDip_separates_two⟩

/-- In `ExcursionTree twoPeakExcursion`, removing `[1/2]` cannot leave a two-component
decomposition into two connected sets. -/
theorem erratum5_sec7_twoPeak_not_two_connected_components :
    ¬ ∃ A B : Set (ExcursionTree twoPeakExcursion),
      IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = ({excursionProj twoPeakExcursion ⟨1 / 2, by norm_num, by norm_num⟩}ᶜ) := by
  rintro ⟨A, B, hA, hB, _, hAB⟩
  obtain ⟨U₀, U₁, U₂, hU₀, hU₁, hU₂, hr, hq₁, hq₃, d01, d02, d12, hcov⟩ := twoPeak_dip_separates
  let p := excursionProj twoPeakExcursion ⟨1 / 2, by norm_num, by norm_num⟩
  let r := excursionRoot twoPeakExcursion
  let q₁ := excursionProj twoPeakExcursion ⟨1 / 4, by norm_num, by norm_num⟩
  let q₃ := excursionProj twoPeakExcursion ⟨3 / 4, by norm_num, by norm_num⟩
  have hsep : ∀ C : Set (ExcursionTree twoPeakExcursion), IsConnected C → C ⊆ {p}ᶜ →
      ¬ ((r ∈ C ∧ q₁ ∈ C) ∨ (r ∈ C ∧ q₃ ∈ C) ∨ (q₁ ∈ C ∧ q₃ ∈ C)) := by
    intro C hC hCsub hcases
    have hpre : IsPreconnected C := hC.isPreconnected
    have hdisj_cover : ∀ {V₁ V₂ : Set (ExcursionTree twoPeakExcursion)},
        IsOpen V₁ → IsOpen V₂ → Disjoint V₁ V₂ → C ⊆ V₁ ∪ V₂ →
        ∀ x ∈ V₁, ∀ y ∈ V₂, ¬ (x ∈ C ∧ y ∈ C) := by
      intro V₁ V₂ hV₁ hV₂ hdisj hsub x hx y hy ⟨hxC, hyC⟩
      rcases hpre V₁ V₂ hV₁ hV₂ hsub ⟨x, hxC, hx⟩ ⟨y, hyC, hy⟩ with ⟨z, -, hz₁, hz₂⟩
      exact Set.disjoint_left.mp hdisj hz₁ hz₂
    have hsub3 : C ⊆ U₀ ∪ U₁ ∪ U₂ := hcov ▸ hCsub
    rcases hcases with ⟨hrC, hq₁C⟩ | ⟨hrC, hq₃C⟩ | ⟨hq₁C, hq₃C⟩
    · refine hdisj_cover hU₀ (hU₁.union hU₂) ?_ (by simpa [Set.union_assoc] using hsub3)
        r hr q₁ (Or.inl hq₁) ⟨hrC, hq₁C⟩
      exact Set.disjoint_union_right.mpr ⟨d01, d02⟩
    · refine hdisj_cover hU₀ (hU₁.union hU₂) ?_ (by simpa [Set.union_assoc] using hsub3)
        r hr q₃ (Or.inr hq₃) ⟨hrC, hq₃C⟩
      exact Set.disjoint_union_right.mpr ⟨d01, d02⟩
    · refine hdisj_cover (hU₀.union hU₁) hU₂ ?_ hsub3 q₁ (Or.inr hq₁) q₃ hq₃ ⟨hq₁C, hq₃C⟩
      exact Set.disjoint_union_left.mpr ⟨d02, d12⟩
  have hsubA : A ⊆ {p}ᶜ := hAB ▸ Set.subset_union_left
  have hsubB : B ⊆ {p}ᶜ := hAB ▸ Set.subset_union_right
  have hrAB : r ∈ A ∪ B := hAB.symm ▸ hcov ▸ Or.inl (Or.inl hr)
  have hq₁AB : q₁ ∈ A ∪ B := hAB.symm ▸ hcov ▸ Or.inl (Or.inr hq₁)
  have hq₃AB : q₃ ∈ A ∪ B := hAB.symm ▸ hcov ▸ Or.inr hq₃
  rcases hrAB with hrA | hrB <;> rcases hq₁AB with hq₁A | hq₁B <;>
    rcases hq₃AB with hq₃A | hq₃B
  · exact hsep A hA hsubA (Or.inl ⟨hrA, hq₁A⟩)
  · exact hsep A hA hsubA (Or.inl ⟨hrA, hq₁A⟩)
  · exact hsep A hA hsubA (Or.inr (Or.inl ⟨hrA, hq₃A⟩))
  · exact hsep B hB hsubB (Or.inr (Or.inr ⟨hq₁B, hq₃B⟩))
  · exact hsep A hA hsubA (Or.inr (Or.inr ⟨hq₁A, hq₃A⟩))
  · exact hsep B hB hsubB (Or.inr (Or.inl ⟨hrB, hq₃B⟩))
  · exact hsep B hB hsubB (Or.inl ⟨hrB, hq₁B⟩)
  · exact hsep B hB hsubB (Or.inl ⟨hrB, hq₁B⟩)

end Erratum5

/-! ### Erratum 6: Section 9 (`thm:debure_continuum`) & Appendix, Debreu-Style Representation -/

section Erratum6

/-- **Erratum 6a** (Section 9 `thm:debure_continuum`, vacuity of hypotheses): on any compact
topological space `V`, every strict partial order `r` with closed graph in `V × V` and
order-density is empty. -/
theorem erratum6a_sec9_closed_orderDense_compact_vacuous
    {V : Type*} [TopologicalSpace V] [CompactSpace V]
    {r : V → V → Prop} [IsStrictOrder V r]
    (hr_closed : IsClosed {p : V × V | r p.1 p.2})
    (hr_dense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y) :
    ∀ x y : V, ¬ r x y := by
  classical
  intro x₀ y₀ hxy
  let S : Set V := {z : V | r x₀ z ∧ r z y₀}
  have hS_closed : IsClosed S :=
    (hr_closed.preimage (continuous_const.prodMk continuous_id)).inter
      (hr_closed.preimage (continuous_id.prodMk continuous_const))
  obtain ⟨d₀, hd₀_left, hd₀_right⟩ := hr_dense x₀ y₀ hxy
  let chains : Set (Set V) := {C : Set V | C ⊆ S ∧ C.Pairwise (fun a b ↦ r a b ∨ r b a)}
  have hchain_ub : ∀ c ⊆ chains, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ chains, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain _
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hc hs).1, ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    intro a ha b hb hab
    obtain ⟨s₁, hs₁, has₁⟩ := ha
    obtain ⟨s₂, hs₂, hbs₂⟩ := hb
    rcases hchain.total hs₁ hs₂ with h12 | h21
    · exact (hc hs₂).2 (h12 has₁) hbs₂ hab
    · exact (hc hs₁).2 has₁ (h21 hbs₂) hab
  obtain ⟨C, hC_sub, hC_mem, hC_max⟩ :=
    zorn_subset_nonempty chains hchain_ub {d₀}
      ⟨Set.singleton_subset_iff.mpr ⟨hd₀_left, hd₀_right⟩, Set.pairwise_singleton _ _⟩
  let F : C → Set V := fun c ↦ S ∩ {w : V | r c.1 w}
  have hF_closed : ∀ c : C, IsClosed (F c) := fun c ↦
    hS_closed.inter (hr_closed.preimage (continuous_const.prodMk continuous_id))
  have ht_max : ∀ u : Finset C, u.Nonempty → ∃ m ∈ u, ∀ c ∈ u, c.1 = m.1 ∨ r c.1 m.1 := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro hu; exact absurd hu Finset.not_nonempty_empty
    | @insert a s _ ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨m, hm, hm_max⟩ := ih hs
        by_cases hma : a.1 = m.1
        · exact ⟨m, Finset.mem_insert_of_mem hm, fun c hc ↦ by
            rcases Finset.mem_insert.mp hc with rfl | hcs
            · exact Or.inl hma
            · exact hm_max c hcs⟩
        · rcases hC_mem.2 a.2 m.2 hma with h | h
          · exact ⟨m, Finset.mem_insert_of_mem hm, fun c hc ↦ by
              rcases Finset.mem_insert.mp hc with rfl | hcs
              · exact Or.inr h
              · exact hm_max c hcs⟩
          · exact ⟨a, Finset.mem_insert_self a s, fun c hc ↦ by
              rcases Finset.mem_insert.mp hc with rfl | hcs
              · exact Or.inl rfl
              · rcases hm_max c hcs with hcm | hcm
                · exact Or.inr (hcm ▸ h)
                · exact Or.inr (_root_.trans hcm h)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨a, Finset.mem_insert_self a ∅, fun c hc ↦ by
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hc
          subst hc
          exact Or.inl rfl⟩
  have hF_inter : (⋂ c : C, F c).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed F hF_closed
      (by simpa using h_empty)
    by_cases htne : t.Nonempty
    · obtain ⟨m, _, hm_max⟩ := ht_max t htne
      have hmS : m.1 ∈ S := hC_mem.1 m.2
      obtain ⟨d, hmd, hdy⟩ := hr_dense m.1 y₀ hmS.2
      have hdS : d ∈ S := ⟨_root_.trans hmS.1 hmd, hdy⟩
      have hd_inter : d ∈ ⋂ c ∈ t, F c := by
        refine Set.mem_iInter₂.mpr fun c hc ↦ ⟨hdS, ?_⟩
        rcases hm_max c hc with heq | hcm
        · exact heq ▸ hmd
        · exact _root_.trans hcm hmd
      exact Set.disjoint_left.mp ht (Set.mem_univ d) hd_inter
    · rw [Finset.not_nonempty_iff_eq_empty] at htne
      subst htne
      have hd₀_inter : d₀ ∈ ⋂ c ∈ (∅ : Finset C), F c := by simp
      exact Set.disjoint_left.mp ht (Set.mem_univ d₀) hd₀_inter
  obtain ⟨w, hw⟩ := hF_inter
  have hw_all : ∀ c : C, w ∈ F c := Set.mem_iInter.mp hw
  have hwS : w ∈ S := (hw_all ⟨d₀, hC_sub rfl⟩).1
  have hCw : ∀ c ∈ C, r c w := fun c hc ↦ (hw_all ⟨c, hc⟩).2
  have hins : insert w C ∈ chains := by
    refine ⟨Set.insert_subset_iff.mpr ⟨hwS, hC_mem.1⟩, ?_⟩
    rw [Set.pairwise_insert]
    exact ⟨hC_mem.2, fun c hc _ ↦ ⟨Or.inr (hCw c hc), Or.inl (hCw c hc)⟩⟩
  have hwC : w ∈ C := hC_max hins (Set.subset_insert w C) (Set.mem_insert w C)
  exact irrefl w (hCw w hwC)

/-- **Erratum 6a (contour claim)** (Appendix proof of `thm:debure_continuum`): on the compact
interval `Set.Icc (0 : ℝ) 1`, `r x y := 1 / 2 ≤ y.1 - x.1` is a nonempty closed strict partial
order whose lower contour `{x | r x 1}` is not open. -/
theorem erratum6a_sec9_closed_order_not_open_contours :
    let r : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Prop := fun x y ↦ 1 / 2 ≤ y.1 - x.1
    IsStrictOrder (Set.Icc (0 : ℝ) 1) r ∧
    IsClosed {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | r p.1 p.2} ∧
    r 0 1 ∧
    ¬ IsOpen {x : Set.Icc (0 : ℝ) 1 | r x 1} := by
  intro r
  refine ⟨{ irrefl := fun x h ↦ by dsimp [r] at h; linarith
            trans := fun x y z hxy hyz ↦ by dsimp [r] at hxy hyz ⊢; linarith },
    ?_, by change (1 / 2 : ℝ) ≤ (1 : ℝ) - 0; norm_num, ?_⟩
  · have heq : {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | r p.1 p.2} =
        (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ p.2.1 - p.1.1) ⁻¹'
          Set.Ici (1 / 2 : ℝ) := rfl
    rw [heq]
    exact isClosed_Ici.preimage
      ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp continuous_fst))
  · intro hopen
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    have hx₀ : x₀ ∈ {x : Set.Icc (0 : ℝ) 1 | r x 1} := by
      change (1 / 2 : ℝ) ≤ 1 - 1 / 2
      norm_num
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    let y : Set.Icc (0 : ℝ) 1 :=
      ⟨min 1 (1 / 2 + ε / 2),
        le_min (by norm_num) (by linarith), min_le_left _ _⟩
    have hy_gt : (1 / 2 : ℝ) < y.1 := lt_min (by norm_num) (by linarith)
    have hdist : dist y x₀ < ε := by
      change dist y.1 (1 / 2 : ℝ) < ε
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
      have hy_le : y.1 ≤ 1 / 2 + ε / 2 := min_le_right _ _
      linarith
    have hy_mem : y ∈ {x : Set.Icc (0 : ℝ) 1 | r x 1} := hball hdist
    change (1 / 2 : ℝ) ≤ 1 - y.1 at hy_mem
    linarith

/-- Piecewise jump embedding `jumpPhi x = if x < 0 then 1 + x else x`, reversing negative and
positive halves across `0`. -/
noncomputable def jumpPhi (x : ℝ) : ℝ :=
  if x < 0 then 1 + x else x

/-- Definitional expansion of `jumpPhi`. -/
lemma jumpPhi_def :
    jumpPhi = fun x : ℝ ↦ if x < 0 then 1 + x else x := by
  unfold jumpPhi
  rfl

/-- Evaluation of `jumpPhi` on negative reals. -/
@[simp, grind =]
lemma jumpPhi_of_neg {x : ℝ} (hx : x < 0) : jumpPhi x = 1 + x := by
  unfold jumpPhi
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `jumpPhi` on nonnegative reals. -/
@[simp, grind =]
lemma jumpPhi_of_nonneg {x : ℝ} (hx : 0 ≤ x) : jumpPhi x = x := by
  unfold jumpPhi
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Strict partial order on `ℝ` induced by `jumpPhi` on `ℝ \ {0}` (open in `ℝ × ℝ`, with
countable order-dense subset `ℚ \ {0}`, yet admitting no continuous strictly monotone real
representation). -/
def jumpRel (x y : ℝ) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ jumpPhi x < jumpPhi y

/-- Definitional expansion of `jumpRel`. -/
lemma jumpRel_def :
    jumpRel = fun x y : ℝ ↦ x ≠ 0 ∧ y ≠ 0 ∧ jumpPhi x < jumpPhi y := by
  unfold jumpRel
  rfl

/-- Characterization of `jumpRel`. -/
@[simp, grind =]
lemma jumpRel_iff {x y : ℝ} :
    jumpRel x y ↔ x ≠ 0 ∧ y ≠ 0 ∧ jumpPhi x < jumpPhi y := by
  unfold jumpRel
  rfl

/-- **Erratum 6b** (Section 9 `thm:debure_continuum`, open-order variant): on `ℝ`, `jumpRel` is an
open strict partial order with countable order-dense subset `ℚ \ {0}`, yet admits no continuous
strictly monotone function `f : ℝ → ℝ`. -/
theorem erratum6b_sec9_open_orderDense_not_continuous_rep :
    IsStrictOrder ℝ jumpRel ∧
      IsOpen {p : ℝ × ℝ | jumpRel p.1 p.2} ∧
      ({x : ℝ | x ≠ 0 ∧ ∃ q : ℚ, x = q}.Countable ∧
        ∀ x y : ℝ, jumpRel x y →
          ∃ d ∈ {z : ℝ | z ≠ 0 ∧ ∃ q : ℚ, z = q}, jumpRel x d ∧ jumpRel d y) ∧
      ¬ ∃ f : ℝ → ℝ, Continuous f ∧ ∀ ⦃x y : ℝ⦄, jumpRel x y → f x < f y := by
  have hstrict : IsStrictOrder ℝ jumpRel :=
    { irrefl := fun x h ↦ lt_irrefl (jumpPhi x) ((jumpRel_iff.mp h).2.2)
      trans := fun x y z hxy hyz ↦ by
        rw [jumpRel_iff] at hxy hyz ⊢
        exact ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩ }
  have hopen : IsOpen {p : ℝ × ℝ | jumpRel p.1 p.2} := by
    have heq : {p : ℝ × ℝ | jumpRel p.1 p.2} =
        ({p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ p.1 < p.2} ∪
          {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 < p.2}) ∪
        ({p : ℝ × ℝ | 0 < p.1 ∧ p.2 < 0 ∧ p.1 < 1 + p.2} ∪
          {p : ℝ × ℝ | p.1 < 0 ∧ 0 < p.2 ∧ 1 + p.1 < p.2}) := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, jumpRel_iff]
      constructor
      · rintro ⟨hx, hy, hphi⟩
        rcases lt_or_gt_of_ne hx with hx0 | hx0 <;> rcases lt_or_gt_of_ne hy with hy0 | hy0
        · rw [jumpPhi_of_neg hx0, jumpPhi_of_neg hy0] at hphi
          exact Or.inl (Or.inl ⟨hx0, hy0, by linarith⟩)
        · rw [jumpPhi_of_neg hx0, jumpPhi_of_nonneg hy0.le] at hphi
          exact Or.inr (Or.inr ⟨hx0, hy0, hphi⟩)
        · rw [jumpPhi_of_nonneg hx0.le, jumpPhi_of_neg hy0] at hphi
          exact Or.inr (Or.inl ⟨hx0, hy0, hphi⟩)
        · rw [jumpPhi_of_nonneg hx0.le, jumpPhi_of_nonneg hy0.le] at hphi
          exact Or.inl (Or.inr ⟨hx0, hy0, hphi⟩)
      · rintro ((⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩) | (⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩))
        · refine ⟨hx.ne, hy.ne, ?_⟩
          rw [jumpPhi_of_neg hx, jumpPhi_of_neg hy]; linarith
        · refine ⟨hx.ne', hy.ne', ?_⟩
          rw [jumpPhi_of_nonneg hx.le, jumpPhi_of_nonneg hy.le]; exact hxy
        · refine ⟨hx.ne', hy.ne, ?_⟩
          rw [jumpPhi_of_nonneg hx.le, jumpPhi_of_neg hy]; exact hxy
        · refine ⟨hx.ne, hy.ne', ?_⟩
          rw [jumpPhi_of_neg hx, jumpPhi_of_nonneg hy.le]; exact hxy
    rw [heq]
    have ho1 : IsOpen {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ p.1 < p.2} :=
      (isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_snd continuous_const).inter
          (isOpen_lt continuous_fst continuous_snd))
    have ho2 : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 < p.2} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_fst continuous_snd))
    have ho3 : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < 0 ∧ p.1 < 1 + p.2} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_snd continuous_const).inter
          (isOpen_lt continuous_fst (continuous_const.add continuous_snd)))
    have ho4 : IsOpen {p : ℝ × ℝ | p.1 < 0 ∧ 0 < p.2 ∧ 1 + p.1 < p.2} :=
      (isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_const.add continuous_fst) continuous_snd))
    exact (ho1.union ho2).union (ho3.union ho4)
  have hcount : ({x : ℝ | x ≠ 0 ∧ ∃ q : ℚ, x = q} : Set ℝ).Countable :=
    (Set.countable_range (fun q : ℚ ↦ (q : ℝ))).mono fun _ ⟨_, q, hq⟩ ↦
      Set.mem_range.mpr ⟨q, hq.symm⟩
  have hdense : ∀ x y : ℝ, jumpRel x y →
      ∃ d ∈ {z : ℝ | z ≠ 0 ∧ ∃ q : ℚ, z = q}, jumpRel x d ∧ jumpRel d y := by
    intro x y hxy
    rw [jumpRel_iff] at hxy
    obtain ⟨r, hxr, hry⟩ := exists_rat_btwn hxy.2.2
    by_cases hr : 0 < r
    · refine ⟨(r : ℝ), ⟨Rat.cast_ne_zero.mpr hr.ne', r, rfl⟩, ?_, ?_⟩
      · rw [jumpRel_iff, jumpPhi_of_nonneg (Rat.cast_nonneg.mpr hr.le)]
        exact ⟨hxy.1, Rat.cast_ne_zero.mpr hr.ne', hxr⟩
      · rw [jumpRel_iff, jumpPhi_of_nonneg (Rat.cast_nonneg.mpr hr.le)]
        exact ⟨Rat.cast_ne_zero.mpr hr.ne', hxy.2.1, hry⟩
    · have hr0 : r ≤ 0 := not_lt.mp hr
      have hr1 : r - 1 < 0 := by linarith
      have hd_neg : ((r - 1 : ℚ) : ℝ) < 0 := Rat.cast_lt_zero.mpr hr1
      have hphi_d : jumpPhi ((r - 1 : ℚ) : ℝ) = (r : ℝ) := by
        rw [jumpPhi_of_neg hd_neg, Rat.cast_sub, Rat.cast_one]
        ring
      refine ⟨((r - 1 : ℚ) : ℝ), ⟨hd_neg.ne, r - 1, rfl⟩, ?_, ?_⟩
      · rw [jumpRel_iff, hphi_d]
        exact ⟨hxy.1, hd_neg.ne, hxr⟩
      · rw [jumpRel_iff, hphi_d]
        exact ⟨hd_neg.ne, hxy.2.1, hry⟩
  have hnocont : ¬ ∃ f : ℝ → ℝ, Continuous f ∧ ∀ ⦃x y : ℝ⦄, jumpRel x y → f x < f y := by
    rintro ⟨f, hf_cont, hf_mono⟩
    let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 5)
    let b : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 5))
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp [a]; positivity
    have hb_neg : ∀ n : ℕ, b n < 0 := fun n ↦ by dsimp [b]; linarith [ha_pos n]
    have hq_mid : jumpRel (1 / 4) (-1 / 4) := by
      rw [jumpRel_iff, jumpPhi_of_nonneg (by norm_num), jumpPhi_of_neg (by norm_num)]
      refine ⟨by norm_num, by norm_num, by norm_num⟩
    have ha_lt : ∀ n : ℕ, f (a n) < f (1 / 4) := fun n ↦ by
      refine hf_mono (jumpRel_iff.mpr ⟨(ha_pos n).ne', by norm_num, ?_⟩)
      rw [jumpPhi_of_nonneg (ha_pos n).le, jumpPhi_of_nonneg (by norm_num)]
      have h5 : (5 : ℝ) ≤ (n : ℝ) + 5 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have ha_le : a n ≤ 1 / 5 := by
        dsimp [a]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h5
      linarith
    have hb_gt : ∀ n : ℕ, f (-1 / 4) < f (b n) := fun n ↦ by
      refine hf_mono (jumpRel_iff.mpr ⟨by norm_num, (hb_neg n).ne, ?_⟩)
      rw [jumpPhi_of_neg (by norm_num), jumpPhi_of_neg (hb_neg n)]
      have h5 : (5 : ℝ) ≤ (n : ℝ) + 5 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have ha_le : a n ≤ 1 / 5 := by
        dsimp [a]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h5
      change 1 + (-1 / 4 : ℝ) < 1 + -(1 / ((n : ℝ) + 5))
      dsimp [a] at ha_le
      linarith
    have ha_lim : Tendsto a atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have hb_lim : Tendsto b atTop (nhds 0) := by
      have hneg : (fun n : ℕ ↦ -a n) = b := rfl
      rw [← hneg, ← neg_zero]
      exact ha_lim.neg
    have hfa_le : f 0 ≤ f (1 / 4) :=
      le_of_tendsto ((hf_cont.tendsto 0).comp ha_lim)
        (Eventually.of_forall fun n ↦ (ha_lt n).le)
    have hfb_ge : f (-1 / 4) ≤ f 0 :=
      ge_of_tendsto ((hf_cont.tendsto 0).comp hb_lim)
        (Eventually.of_forall fun n ↦ (hb_gt n).le)
    exact lt_irrefl (f (1 / 4)) ((hf_mono hq_mid).trans_le (hfb_ge.trans hfa_le))
  exact ⟨hstrict, hopen, ⟨hcount, hdense⟩, hnocont⟩

end Erratum6

/-! ### Erratum 7: Section 9 (`thm:polish`) & Appendix, Borel vs Strong Time Labelings -/

section Erratum7

/-- **Erratum 7a** (Section 9 `thm:polish`, strong vs SCC-weak labeling on a finite 2-cycle):
`twoCycleDigraph` on `Fin 2` has Polish vertex space, Borel edge set, singleton SCC quotient, and
acyclic condensation, yet admits no strong time structure. -/
theorem erratum7a_sec9_polish_twoCycle_no_strong :
    PolishSpace (Fin 2) ∧
      MeasurableSet {p : Fin 2 × Fin 2 | twoCycleDigraph.Adj p.1 p.2} ∧
      Subsingleton twoCycleDigraph.SCC ∧
      twoCycleDigraph.condensation.IsAcyclic ∧
      ¬ ∃ f : Fin 2 → ℝ, IsStrongTimeStructure twoCycleDigraph f := by
  refine ⟨inferInstance, (Set.toFinite _).measurableSet, ⟨fun C₁ C₂ ↦ ?_⟩,
    Digraph.isAcyclic_condensation twoCycleDigraph, ?_⟩
  · obtain ⟨u, rfl⟩ := twoCycleDigraph.toSCC_surjective C₁
    obtain ⟨v, rfl⟩ := twoCycleDigraph.toSCC_surjective C₂
    have huv : Reachable twoCycleDigraph u v := by
      by_cases h : u = v
      · subst h; exact reachable_refl twoCycleDigraph u
      · exact Reachable.single ((twoCycleDigraph_adj u v).mpr h)
    have hvu : Reachable twoCycleDigraph v u := by
      by_cases h : v = u
      · subst h; exact reachable_refl twoCycleDigraph v
      · exact Reachable.single ((twoCycleDigraph_adj v u).mpr h)
    exact twoCycleDigraph.toSCC_eq_iff.mpr ⟨reachable_iff.mp huv, reachable_iff.mp hvu⟩
  · rintro ⟨f, hf⟩
    have hstr := isStrongTimeStructure_iff.mp hf
    exact lt_asymm (hstr ((twoCycleDigraph_adj 0 1).mpr (by decide)))
      (hstr ((twoCycleDigraph_adj 1 0).mpr (by decide)))

/-- Lexicographic strict-order digraph on the Polish space `ℝ × Bool`:
`(x, b) → (y, c)` iff `x < y` or (`x = y`, `b = false`, and `c = true`). -/
def lexProdDigraph : Digraph (ℝ × Bool) where
  Adj p q := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 = false ∧ q.2 = true)

/-- Definitional expansion of `lexProdDigraph`. -/
lemma lexProdDigraph_def :
    lexProdDigraph =
      ⟨fun p q : ℝ × Bool ↦ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 = false ∧ q.2 = true)⟩ := by
  unfold lexProdDigraph
  rfl

/-- Adjacency characterization for `lexProdDigraph`. -/
@[simp, grind =]
lemma lexProdDigraph_adj (p q : ℝ × Bool) :
    lexProdDigraph.Adj p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 = false ∧ q.2 = true) := by
  unfold lexProdDigraph
  rfl

private lemma lexProdDigraph_trans {p q r : ℝ × Bool}
    (hpq : lexProdDigraph.Adj p q) (hqr : lexProdDigraph.Adj q r) :
    lexProdDigraph.Adj p r := by
  rw [lexProdDigraph_adj] at hpq hqr ⊢
  rcases hpq with hpq1 | ⟨hpq1, hp2, hq2⟩ <;> rcases hqr with hqr1 | ⟨hqr1, hq2', hr2⟩
  · exact Or.inl (hpq1.trans hqr1)
  · exact Or.inl (hqr1 ▸ hpq1)
  · exact Or.inl (hpq1 ▸ hqr1)
  · rw [hq2] at hq2'
    cases hq2'

private lemma lexProdDigraph_irrefl (p : ℝ × Bool) : ¬ lexProdDigraph.Adj p p := by
  rw [lexProdDigraph_adj]
  rintro (h | ⟨_, h1, h2⟩)
  · exact lt_irrefl p.1 h
  · rw [h1] at h2
    cases h2

/-- **Erratum 7b** (Section 9 `thm:polish`, uncountable antichain of open intervals):
`lexProdDigraph` on `ℝ × Bool` has Polish vertex space, Borel edge set, is acyclic (so `toSCC`
is a bijection and condensation is acyclic), yet admits no real-valued strong time structure
(hence no Borel real-valued labeling). -/
theorem erratum7b_sec9_polish_lexProd_no_real_labeling :
    PolishSpace (ℝ × Bool) ∧
      MeasurableSet {p : (ℝ × Bool) × (ℝ × Bool) | lexProdDigraph.Adj p.1 p.2} ∧
      lexProdDigraph.IsAcyclic ∧
      Function.Bijective lexProdDigraph.toSCC ∧
      lexProdDigraph.condensation.IsAcyclic ∧
      ¬ ∃ f : ℝ × Bool → ℝ, IsStrongTimeStructure lexProdDigraph f := by
  have hmeas : MeasurableSet {p : (ℝ × Bool) × (ℝ × Bool) | lexProdDigraph.Adj p.1 p.2} := by
    have heq : {p : (ℝ × Bool) × (ℝ × Bool) | lexProdDigraph.Adj p.1 p.2} =
        {p : (ℝ × Bool) × (ℝ × Bool) | p.1.1 < p.2.1} ∪
          ({p : (ℝ × Bool) × (ℝ × Bool) | p.1.1 = p.2.1} ∩
            {p : (ℝ × Bool) × (ℝ × Bool) | p.1.2 = false} ∩
            {p : (ℝ × Bool) × (ℝ × Bool) | p.2.2 = true}) := by
      ext ⟨p, q⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, lexProdDigraph_adj]
      tauto
    rw [heq]
    have h1 : IsOpen {p : (ℝ × Bool) × (ℝ × Bool) | p.1.1 < p.2.1} :=
      isOpen_lt (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
    have h2 : IsClosed {p : (ℝ × Bool) × (ℝ × Bool) | p.1.1 = p.2.1} :=
      isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
    have h3 : IsClosed {p : (ℝ × Bool) × (ℝ × Bool) | p.1.2 = false} :=
      isClosed_eq (continuous_snd.comp continuous_fst) continuous_const
    have h4 : IsClosed {p : (ℝ × Bool) × (ℝ × Bool) | p.2.2 = true} :=
      isClosed_eq (continuous_snd.comp continuous_snd) continuous_const
    exact h1.measurableSet.union
      ((h2.measurableSet.inter h3.measurableSet).inter h4.measurableSet)
  have hacyc : lexProdDigraph.IsAcyclic := by
    have htrans :
        ∀ {p q : ℝ × Bool}, TransGen lexProdDigraph.Adj p q → lexProdDigraph.Adj p q := by
      intro p q h
      induction h with
      | single hpq => exact hpq
      | tail _ hbc ih => exact lexProdDigraph_trans ih hbc
    rw [Digraph.isAcyclic_iff]
    intro p hp
    exact lexProdDigraph_irrefl p (htrans hp)
  have hbij : Function.Bijective lexProdDigraph.toSCC := by
    refine ⟨fun p q h ↦ ?_, lexProdDigraph.toSCC_surjective⟩
    obtain ⟨hpq, hqp⟩ := lexProdDigraph.toSCC_eq_iff.mp h
    exact hacyc.eq_of_reflTransGen hpq hqp
  have hno : ¬ ∃ f : ℝ × Bool → ℝ, IsStrongTimeStructure lexProdDigraph f := by
    rintro ⟨f, hf⟩
    have hstr := isStrongTimeStructure_iff.mp hf
    have hrat : ∀ x : ℝ, ∃ q : ℚ, f (x, false) < (q : ℝ) ∧ (q : ℝ) < f (x, true) := fun x ↦
      exists_rat_btwn (hstr ((lexProdDigraph_adj (x, false) (x, true)).mpr
        (Or.inr ⟨rfl, rfl, rfl⟩)))
    choose g hg using hrat
    have hinj : Function.Injective g := by
      intro x y hxy
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have hfx : f (x, true) < f (y, false) :=
          hstr ((lexProdDigraph_adj (x, true) (y, false)).mpr (Or.inl hlt))
        have hcmp : (g x : ℝ) < (g y : ℝ) := (hg x).2.trans (hfx.trans (hg y).1)
        rw [hxy] at hcmp
        exact absurd hcmp (lt_irrefl _)
      · rfl
      · have hfy : f (y, true) < f (x, false) :=
          hstr ((lexProdDigraph_adj (y, true) (x, false)).mpr (Or.inl hgt))
        have hcmp : (g y : ℝ) < (g x : ℝ) := (hg y).2.trans (hfy.trans (hg x).1)
        rw [hxy] at hcmp
        exact absurd hcmp (lt_irrefl _)
    exact not_countable (Function.Injective.countable hinj)
  exact ⟨inferInstance, hmeas, hacyc, hbij, Digraph.isAcyclic_condensation lexProdDigraph, hno⟩

end Erratum7

end Papers.arxiv_2606_26582
