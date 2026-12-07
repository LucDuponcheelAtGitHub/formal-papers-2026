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

public import Papers.arxiv_2605_11539.DefectSets

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Large-Degree Cluster-Size Bounds and Almost-Sure Convergence

This module formalizes the cluster-size probability bounds (`lem:K-prob-bound`), almost-sure
convergence for $d \ge 15$ (`thm:almost-sure-convergence`), and the limiting random variables
$V_\infty(v)$ and CDF $F_\infty$ from Section 4 of Angel, Ray, and Spinka (`arXiv:2605.11539v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11539.prob_finiteDefectRootComp_eq_le`,
  `Papers.arxiv_2605_11539.prob_finiteDefectRootComp_card_eq_le`,
  `Papers.arxiv_2605_11539.prob_finiteDefectRootComp_card_gt_le`,
  `Papers.arxiv_2605_11539.ae_exists_defectRootComp_subset_ball`: cluster-size probability
  bounds and non-percolation of $K$ for $d \ge 15$ (`lem:K-prob-bound`).
* `Papers.arxiv_2605_11539.ae_eventually_eq_gameValue_of_fifteen_le`,
  `Papers.arxiv_2605_11539.ae_eventually_eq_gameValueAt_of_fifteen_le`: almost-sure
  stabilization (`thm:almost-sure-convergence`).
* `Papers.arxiv_2605_11539.limitGameValueAt`, `Papers.arxiv_2605_11539.limitGameValue`,
  `Papers.arxiv_2605_11539.limitGameCdf`, `Papers.arxiv_2605_11539.isEvenIntCdf_limitGameCdf`,
  `Papers.arxiv_2605_11539.tendsto_gameValueAt_limitGameValueAt_ae`,
  `Papers.arxiv_2605_11539.tendsto_gameValue_limitGameValue_ae`,
  `Papers.arxiv_2605_11539.limitGameValueAt_ae_eq_minmax`,
  `Papers.arxiv_2605_11539.identDistrib_limitGameValueAt_even`: limiting game values and CDF.

## Source correspondence

* Section 4, Lemma (`lem:K-prob-bound`) and Theorem (`thm:almost-sure-convergence`,
  `minmax_tree.tex`, lines 569–605).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11539

/-! ### 3. Cluster-Size Bounds (`lem:K-prob-bound`) and A.S. Convergence ($d \ge 15$) -/

theorem cookie_event_prob_eq {d : ℕ} (E₁ E₂ : Finset (TreeVertex d))
    (h1_nr : ∀ v ∈ E₁, v ≠ treeRoot d) (h2_nr : ∀ v ∈ E₂, v ≠ treeRoot d)
    (hdisj : Disjoint E₁ E₂) :
    (cookieMeasure d).real {ω | (∀ v ∈ E₁, edgeCookie ω v = 1) ∧
      (∀ v ∈ E₂, edgeCookie ω v = -1)} =
      ((1 / 2 : ℝ)) ^ (E₁.card + E₂.card) := by
  classical
  let E : Finset (NonRootTreeVertex d) :=
    (E₁.attach.image fun v ↦ ⟨v.1, h1_nr v.1 v.2⟩) ∪
      (E₂.attach.image fun v ↦ ⟨v.1, h2_nr v.1 v.2⟩)
  let Aset : NonRootTreeVertex d → Set ℤ := fun e ↦
    if e.1 ∈ E₁ then {1} else {-1}
  have hpre : {ω : CookieSpace d | (∀ v ∈ E₁, edgeCookie ω v = 1) ∧
      (∀ v ∈ E₂, edgeCookie ω v = -1)} =
      ⋂ e ∈ E, (fun ω : CookieSpace d ↦ ω e) ⁻¹' Aset e := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩ e he
      dsimp [E] at he
      rcases Finset.mem_union.mp he with he1 | he2
      · rcases Finset.mem_image.mp he1 with ⟨⟨v, hv1⟩, _, rfl⟩
        simp only [Aset, hv1, ↓reduceIte, Set.mem_singleton_iff]
        simpa [edgeCookie_def, h1_nr v hv1] using h1 v hv1
      · rcases Finset.mem_image.mp he2 with ⟨⟨v, hv2⟩, _, rfl⟩
        have hv1 : v ∉ E₁ := Finset.disjoint_right.mp hdisj hv2
        simp only [Aset, hv1, ↓reduceIte, Set.mem_singleton_iff]
        simpa [edgeCookie_def, h2_nr v hv2] using h2 v hv2
    · intro hE
      constructor
      · intro v hv1
        have hvE : (⟨v, h1_nr v hv1⟩ : NonRootTreeVertex d) ∈ E :=
          Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨v, hv1⟩, Finset.mem_attach _ _, rfl⟩)
        have h := hE ⟨v, h1_nr v hv1⟩ hvE
        simp only [Aset, hv1, ↓reduceIte, Set.mem_singleton_iff] at h
        simpa [edgeCookie_def, h1_nr v hv1] using h
      · intro v hv2
        have hvE : (⟨v, h2_nr v hv2⟩ : NonRootTreeVertex d) ∈ E :=
          Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨v, hv2⟩, Finset.mem_attach _ _, rfl⟩)
        have hv1 : v ∉ E₁ := Finset.disjoint_right.mp hdisj hv2
        have h := hE ⟨v, h2_nr v hv2⟩ hvE
        simp only [Aset, hv1, ↓reduceIte, Set.mem_singleton_iff] at h
        simpa [edgeCookie_def, h2_nr v hv2] using h
  have hind := (iIndepFun_cookieSpace d).measure_inter_preimage_eq_mul E (sets := Aset)
    (fun e _ ↦ MeasurableSet.of_discrete)
  rw [hpre, measureReal_def, hind, ENNReal.toReal_prod]
  have hsingle : ∀ e ∈ E,
      ((cookieMeasure d) ((fun ω : CookieSpace d ↦ ω e) ⁻¹' Aset e)).toReal = (1 / 2 : ℝ) := by
    intro e _
    have hlaw := (hasLaw_cookie d e).map_eq
    have heq : (cookieMeasure d) ((fun ω : CookieSpace d ↦ ω e) ⁻¹' Aset e) =
        cookieBaseMeasure (Aset e) := by
      rw [← Measure.map_apply (measurable_pi_apply e) MeasurableSet.of_discrete, hlaw]
    rw [heq]
    dsimp [Aset]
    split_ifs
    · rw [cookieBaseMeasure_singleton_one]; norm_num
    · rw [cookieBaseMeasure_singleton_neg_one]; norm_num
  rw [Finset.prod_congr rfl hsingle, Finset.prod_const]
  congr 1
  have hc1 : (E₁.attach.image fun v ↦ (⟨v.1, h1_nr v.1 v.2⟩ : NonRootTreeVertex d)).card =
      E₁.card := by
    let f₁ : {v // v ∈ E₁} → NonRootTreeVertex d := fun v ↦ ⟨v.1, h1_nr v.1 v.2⟩
    have hf₁ : Function.Injective f₁ := fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : NonRootTreeVertex d → TreeVertex d) h)
    rw [Finset.card_image_of_injective _ hf₁, Finset.card_attach]
  have hc2 : (E₂.attach.image fun v ↦ (⟨v.1, h2_nr v.1 v.2⟩ : NonRootTreeVertex d)).card =
      E₂.card := by
    let f₂ : {v // v ∈ E₂} → NonRootTreeVertex d := fun v ↦ ⟨v.1, h2_nr v.1 v.2⟩
    have hf₂ : Function.Injective f₂ := fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : NonRootTreeVertex d → TreeVertex d) h)
    rw [Finset.card_image_of_injective _ hf₂, Finset.card_attach]
  have hdisjE : Disjoint
      (E₁.attach.image fun v ↦ (⟨v.1, h1_nr v.1 v.2⟩ : NonRootTreeVertex d))
      (E₂.attach.image fun v ↦ (⟨v.1, h2_nr v.1 v.2⟩ : NonRootTreeVertex d)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨a, _, ha⟩
    rcases Finset.mem_image.mp he2 with ⟨b, _, hb⟩
    have hab : a.1 = b.1 := congrArg Subtype.val (ha.trans hb.symm)
    exact Finset.disjoint_left.mp hdisj a.2 (hab ▸ b.2)
  dsimp [E]
  rw [Finset.card_union_of_disjoint hdisjE, hc1, hc2]

private lemma prefix_treeChild_iff {d : ℕ} {u v : TreeVertex d} {i : Fin d} :
    u <+: treeChild v i ↔ u <+: v ∨ u = treeChild v i := by
  rw [treeChild_def]
  constructor
  · rintro ⟨t, ht⟩
    have hlen : u.length + t.length = v.length + 1 := by
      have := congrArg List.length ht
      simpa using this
    by_cases ht0 : t.length = 0
    · right
      have ht_nil : t = [] := List.eq_nil_of_length_eq_zero ht0
      simpa [ht_nil] using ht
    · left
      have hule : u.length ≤ v.length := by omega
      have htake := congrArg (List.take u.length) ht
      rw [List.take_left, List.take_append_of_le_length hule] at htake
      rw [htake]
      exact List.take_prefix u.length v
  · rintro (h | rfl)
    · exact h.trans (List.prefix_append v [i])
    · exact List.prefix_rfl

private lemma connected_induce_of_prefix_closed {d : ℕ} {A : Finset (TreeVertex d)}
    (hroot : treeRoot d ∈ A) (hpref : ∀ v ∈ A, ∀ u : TreeVertex d, u <+: v → u ∈ A) :
    ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected := by
  let G := (dAryTreeGraph d).induce (A : Set (TreeVertex d))
  have hreach_root : ∀ (k : ℕ) (v : TreeVertex d) (hv : v ∈ A),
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
      have hp_mem : treeParent v ∈ A := hpref v hv (treeParent v) hp_pref
      have hp_len : (treeParent v).length = k := by
        have h := vertexHeight_treeParent hne_root
        rw [vertexHeight_def, vertexHeight_def] at h; omega
      have hstep : G.Adj ⟨treeParent v, hp_mem⟩ ⟨v, hv⟩ :=
        dAryTreeGraph_adj_treeParent hne_root
      exact (ih (treeParent v) hp_mem hp_len).trans hstep.reachable
  have : Nonempty (A : Set (TreeVertex d)) := ⟨⟨treeRoot d, hroot⟩⟩
  exact ⟨fun u v ↦ (hreach_root u.1.length u.1 u.2 rfl).symm.trans
    (hreach_root v.1.length v.1 v.2 rfl)⟩

private lemma card_union_pairs_le {α : Type*} [DecidableEq α] (A : Finset α) :
    ((A.powerset ×ˢ A.powerset).filter
      fun p : Finset α × Finset α ↦ p.1 ∪ p.2 = A).card ≤ 3 ^ A.card := by
  let pairs := (A.powerset ×ˢ A.powerset).filter fun p : Finset α × Finset α ↦ p.1 ∪ p.2 = A
  let enc : Finset α × Finset α → (A → Fin 3) := fun p v ↦
    if v.1 ∈ p.1 then if v.1 ∈ p.2 then 2 else 0 else 1
  have hinj : Set.InjOn enc pairs := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp1 := Finset.mem_filter.mp hp₁
    have hp2 := Finset.mem_filter.mp hp₂
    have hp1_sub := Finset.mem_product.mp hp1.1
    have hp2_sub := Finset.mem_product.mp hp2.1
    have h1 : p₁.1 = p₂.1 := by
      ext v
      by_cases hvA : v ∈ A
      · have hv := congrFun heq ⟨v, hvA⟩
        dsimp only [enc] at hv
        by_cases h1a : v ∈ p₁.1 <;> by_cases h1b : v ∈ p₁.2 <;>
          by_cases h2a : v ∈ p₂.1 <;> by_cases h2b : v ∈ p₂.2 <;>
          simp [h1a, h1b, h2a, h2b] at hv ⊢
      · exact ⟨fun h ↦ (hvA (Finset.mem_powerset.mp hp1_sub.1 h)).elim,
          fun h ↦ (hvA (Finset.mem_powerset.mp hp2_sub.1 h)).elim⟩
    have h2 : p₁.2 = p₂.2 := by
      ext v
      by_cases hvA : v ∈ A
      · have hv := congrFun heq ⟨v, hvA⟩
        dsimp only [enc] at hv
        have hp1_u : v ∈ p₁.1 ∪ p₁.2 := hp1.2.symm ▸ hvA
        have hp2_u : v ∈ p₂.1 ∪ p₂.2 := hp2.2.symm ▸ hvA
        by_cases h1a : v ∈ p₁.1 <;> by_cases h1b : v ∈ p₁.2 <;>
          by_cases h2a : v ∈ p₂.1 <;> by_cases h2b : v ∈ p₂.2 <;>
          simp [h1a, h1b, h2a, h2b] at hv hp1_u hp2_u ⊢
      · exact ⟨fun h ↦ (hvA (Finset.mem_powerset.mp hp1_sub.2 h)).elim,
          fun h ↦ (hvA (Finset.mem_powerset.mp hp2_sub.2 h)).elim⟩
    exact Prod.ext h1 h2
  calc pairs.card
    _ ≤ (Finset.univ : Finset (A → Fin 3)).card :=
        Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = 3 ^ A.card := by simp

private lemma sum_Ico_pow_le {r : ℝ} (hr_nn : 0 ≤ r) (hr_lt1 : r < 1) (k M : ℕ) :
    ∑ j ∈ Finset.Ico (k + 1) (M + 1), r ^ j ≤ r ^ (k + 1) / (1 - r) := by
  by_cases hkm : k + 1 ≤ M + 1
  · have h1 := Finset.sum_Ico_eq_sum_range (fun j ↦ r ^ j) (k + 1) (M + 1)
    have h2 : ∑ j ∈ Finset.range (M + 1 - (k + 1)), r ^ (k + 1 + j) =
        r ^ (k + 1) * ∑ j ∈ Finset.range (M + 1 - (k + 1)), r ^ j := by
      simp_rw [pow_add, Finset.mul_sum]
    rw [h1, h2, geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hnum : (1 - r ^ (M + 1 - (k + 1))) / (1 - r) ≤ 1 / (1 - r) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      linarith [pow_nonneg hr_nn (M + 1 - (k + 1))]
    calc r ^ (k + 1) * ((1 - r ^ (M + 1 - (k + 1))) / (1 - r))
      _ ≤ r ^ (k + 1) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hnum (pow_nonneg hr_nn _)
      _ = r ^ (k + 1) / (1 - r) := by ring
  · have hemp : Finset.Ico (k + 1) (M + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr_nn _) (by linarith)

private noncomputable def pairPosUnionRad {d : ℕ} (rad : ℕ → ℕ)
    (W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ) (N : ℕ) (ω : CookieSpace d) :
    Finset (TreeVertex d) :=
  (Finset.range (N + 1)).biUnion fun n ↦
    defectPosSetRad rad W₁ n ω ∪ defectPosSetRad rad W₂ n ω

private noncomputable def pairNegUnionRad {d : ℕ} (rad : ℕ → ℕ)
    (W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ) (N : ℕ) (ω : CookieSpace d) :
    Finset (TreeVertex d) :=
  (Finset.range (N + 1)).biUnion fun n ↦
    defectNegSetRad rad W₁ n ω ∪ defectNegSetRad rad W₂ n ω

private noncomputable def pairDefectSetRad {d : ℕ} (rad : ℕ → ℕ)
    (W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ) (N : ℕ) (ω : CookieSpace d) :
    Finset (TreeVertex d) :=
  pairPosUnionRad rad W₁ W₂ N ω ∪ pairNegUnionRad rad W₁ W₂ N ω

private noncomputable def pairRootCompRad {d : ℕ} (rad : ℕ → ℕ)
    (W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ) (N : ℕ) (ω : CookieSpace d) :
    Finset (TreeVertex d) := by
  classical
  exact (pairDefectSetRad rad W₁ W₂ N ω).filter fun v ↦
    ∀ u ∈ treeBall d (rad N), u <+: v → u ∈ pairDefectSetRad rad W₁ W₂ N ω

private lemma mem_pairPosUnionRad_iff {d : ℕ} {rad : ℕ → ℕ}
    {W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ} {N : ℕ} {ω : CookieSpace d}
    {v : TreeVertex d} :
    v ∈ pairPosUnionRad rad W₁ W₂ N ω ↔
      ∃ n ≤ N, v ∈ defectPosSetRad rad W₁ n ω ∨ v ∈ defectPosSetRad rad W₂ n ω := by
  simp [pairPosUnionRad]

private lemma mem_pairNegUnionRad_iff {d : ℕ} {rad : ℕ → ℕ}
    {W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ} {N : ℕ} {ω : CookieSpace d}
    {v : TreeVertex d} :
    v ∈ pairNegUnionRad rad W₁ W₂ N ω ↔
      ∃ n ≤ N, v ∈ defectNegSetRad rad W₁ n ω ∨ v ∈ defectNegSetRad rad W₂ n ω := by
  simp [pairNegUnionRad]

private lemma pairDefectSetRad_subset_ball {d N : ℕ} {rad : ℕ → ℕ} (hrad : Monotone rad)
    (W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ) (ω : CookieSpace d) :
    pairDefectSetRad rad W₁ W₂ N ω ⊆ treeBall d (rad N) := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv1 | hv2
  · obtain ⟨n, hn, h1 | h2⟩ := mem_pairPosUnionRad_iff.mp hv1
    · have hrN : rad n ≤ rad N := hrad hn
      have hlen := (mem_defectPosSetRad_iff.mp h1).1
      exact mem_treeBall_iff.mpr (by rw [vertexHeight_def]; omega)
    · have hrN : rad n ≤ rad N := hrad hn
      have hlen := (mem_defectPosSetRad_iff.mp h2).1
      exact mem_treeBall_iff.mpr (by rw [vertexHeight_def]; omega)
  · obtain ⟨n, hn, h1 | h2⟩ := mem_pairNegUnionRad_iff.mp hv2
    · have hrN : rad n ≤ rad N := hrad hn
      have hlen := (mem_defectNegSetRad_iff.mp h1).1
      exact mem_treeBall_iff.mpr (by rw [vertexHeight_def]; omega)
    · have hrN : rad n ≤ rad N := hrad hn
      have hlen := (mem_defectNegSetRad_iff.mp h2).1
      exact mem_treeBall_iff.mpr (by rw [vertexHeight_def]; omega)

private lemma mem_pairRootCompRad_iff {d N : ℕ} {rad : ℕ → ℕ} (hrad : Monotone rad)
    {W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ pairRootCompRad rad W₁ W₂ N ω ↔
      ∀ u : TreeVertex d, u <+: v → u ∈ pairDefectSetRad rad W₁ W₂ N ω := by
  classical
  simp only [pairRootCompRad, Finset.mem_filter]
  constructor
  · rintro ⟨hv, hpref⟩ u huv
    have hvb : v ∈ treeBall d (rad N) := pairDefectSetRad_subset_ball hrad W₁ W₂ ω hv
    rw [mem_treeBall_iff, vertexHeight_def] at hvb
    exact hpref u
      (mem_treeBall_iff.mpr (by rw [vertexHeight_def]; exact huv.length_le.trans hvb)) huv
  · intro hpref
    exact ⟨hpref v List.prefix_rfl, fun u _ huv ↦ hpref u huv⟩

private lemma pairRootCompRad_subset_pairDefectSetRad {d N : ℕ} (rad : ℕ → ℕ)
    (W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ) (ω : CookieSpace d) :
    pairRootCompRad rad W₁ W₂ N ω ⊆ pairDefectSetRad rad W₁ W₂ N ω := by
  classical
  exact Finset.filter_subset _ _

private lemma treeChild_mem_pairRootCompRad_of_mem {d N : ℕ} {rad : ℕ → ℕ} (hrad : Monotone rad)
    {W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ} {ω : CookieSpace d} {v : TreeVertex d}
    (hv : v ∈ pairRootCompRad rad W₁ W₂ N ω) {i : Fin d}
    (hcs : treeChild v i ∈ pairDefectSetRad rad W₁ W₂ N ω) :
    treeChild v i ∈ pairRootCompRad rad W₁ W₂ N ω := by
  rw [mem_pairRootCompRad_iff hrad] at hv ⊢
  intro u hu
  rcases prefix_treeChild_iff.mp hu with hpref | rfl
  · exact hv u hpref
  · exact hcs

private lemma pairRootCompRad_mono {d M N : ℕ} {rad : ℕ → ℕ} (hrad : Monotone rad)
    (hMN : M ≤ N) (W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ) (ω : CookieSpace d) :
    pairRootCompRad rad W₁ W₂ M ω ⊆ pairRootCompRad rad W₁ W₂ N ω := by
  intro v hv
  rw [mem_pairRootCompRad_iff hrad] at hv ⊢
  intro u huv
  rcases Finset.mem_union.mp (hv u huv) with h1 | h2
  · obtain ⟨n, hn, hvn⟩ := mem_pairPosUnionRad_iff.mp h1
    exact Finset.mem_union_left _ (mem_pairPosUnionRad_iff.mpr ⟨n, hn.trans hMN, hvn⟩)
  · obtain ⟨n, hn, hvn⟩ := mem_pairNegUnionRad_iff.mp h2
    exact Finset.mem_union_right _ (mem_pairNegUnionRad_iff.mpr ⟨n, hn.trans hMN, hvn⟩)

private def HasDefectBoundaryRulesRad {d : ℕ} (rad : ℕ → ℕ)
    (W : ℕ → CookieSpace d → TreeVertex d → ℤ) : Prop :=
  ∀ {n : ℕ} {ω : CookieSpace d}, (∀ w, IsCookieVal (edgeCookie ω w)) →
    (∀ {v}, v ∈ defectPosSetRad rad W n ω → IsEvenVertex v →
      ∃ u ∈ treeChildren v, u ∈ defectPosSetRad rad W n ω) ∧
    (∀ {v}, v ∈ defectNegSetRad rad W n ω → IsOddVertex v →
      ∃ u ∈ treeChildren v, u ∈ defectNegSetRad rad W n ω) ∧
    (∀ {v u}, v ∈ defectPosSetRad rad W n ω → IsOddVertex v →
      u ∈ treeChildren v → u ∉ defectPosSetRad rad W n ω → edgeCookie ω u = 1) ∧
    (∀ {v u}, v ∈ defectNegSetRad rad W n ω → IsEvenVertex v →
      u ∈ treeChildren v → u ∉ defectNegSetRad rad W n ω → edgeCookie ω u = -1)

private lemma prob_pairRootCompRad_inter_eq_le {d N : ℕ} (hd : 1 ≤ d) (rad : ℕ → ℕ)
    (hrad : Monotone rad) (W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ)
    (hb₁ : HasDefectBoundaryRulesRad rad W₁) (hb₂ : HasDefectBoundaryRulesRad rad W₂)
    (Apos Aneg : Finset (TreeVertex d)) :
    (cookieMeasure d).real {ω |
      pairRootCompRad rad W₁ W₂ N ω ∩ pairPosUnionRad rad W₁ W₂ N ω = Apos ∧
      pairRootCompRad rad W₁ W₂ N ω ∩ pairNegUnionRad rad W₁ W₂ N ω = Aneg} ≤
      ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ (Apos ∪ Aneg).card := by
  let Eevt := {ω : CookieSpace d |
    pairRootCompRad rad W₁ W₂ N ω ∩ pairPosUnionRad rad W₁ W₂ N ω = Apos ∧
    pairRootCompRad rad W₁ W₂ N ω ∩ pairNegUnionRad rad W₁ W₂ N ω = Aneg}
  by_cases hne : (Eevt ∩ {ω | ∀ v : TreeVertex d, IsCookieVal (edgeCookie ω v)}).Nonempty
  · obtain ⟨ω₀, hω₀_evt, hω₀_cook⟩ := hne
    have hK₀ : pairRootCompRad rad W₁ W₂ N ω₀ = Apos ∪ Aneg := by
      have hunion : pairRootCompRad rad W₁ W₂ N ω₀ ∩ pairDefectSetRad rad W₁ W₂ N ω₀ =
          Apos ∪ Aneg := by
        rw [pairDefectSetRad, Finset.inter_union_distrib_left, hω₀_evt.1, hω₀_evt.2]
      rwa [Finset.inter_eq_left.mpr (pairRootCompRad_subset_pairDefectSetRad rad W₁ W₂ ω₀)]
        at hunion
    have hpos_ev : ∀ v ∈ Apos, IsEvenVertex v → (treeChildren v ∩ Apos).Nonempty := by
      intro v hv heven
      have hv_K : v ∈ pairRootCompRad rad W₁ W₂ N ω₀ := hK₀ ▸ Finset.mem_union_left _ hv
      have hv_pos : v ∈ pairPosUnionRad rad W₁ W₂ N ω₀ :=
        (Finset.mem_inter.mp (hω₀_evt.1 ▸ hv)).2
      obtain ⟨n, hn, hvn⟩ := mem_pairPosUnionRad_iff.mp hv_pos
      have hchild_u : ∃ u ∈ treeChildren v,
          u ∈ defectPosSetRad rad W₁ n ω₀ ∨ u ∈ defectPosSetRad rad W₂ n ω₀ := by
        rcases hvn with h1 | h2
        · obtain ⟨u, huc, hu1⟩ := (hb₁ hω₀_cook).1 h1 heven
          exact ⟨u, huc, Or.inl hu1⟩
        · obtain ⟨u, huc, hu2⟩ := (hb₂ hω₀_cook).1 h2 heven
          exact ⟨u, huc, Or.inr hu2⟩
      obtain ⟨u, hu_child, hu_union⟩ := hchild_u
      have hu_U : u ∈ pairPosUnionRad rad W₁ W₂ N ω₀ :=
        mem_pairPosUnionRad_iff.mpr ⟨n, hn, hu_union⟩
      have hu_S : u ∈ pairDefectSetRad rad W₁ W₂ N ω₀ := Finset.mem_union_left _ hu_U
      have hu_K : u ∈ pairRootCompRad rad W₁ W₂ N ω₀ := by
        obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu_child
        exact treeChild_mem_pairRootCompRad_of_mem hrad hv_K hu_S
      exact ⟨u, Finset.mem_inter.mpr
        ⟨hu_child, hω₀_evt.1 ▸ Finset.mem_inter.mpr ⟨hu_K, hu_U⟩⟩⟩
    have hneg_odd : ∀ v ∈ Aneg, IsOddVertex v → (treeChildren v ∩ Aneg).Nonempty := by
      intro v hv hodd
      have hv_K : v ∈ pairRootCompRad rad W₁ W₂ N ω₀ := hK₀ ▸ Finset.mem_union_right _ hv
      have hv_neg : v ∈ pairNegUnionRad rad W₁ W₂ N ω₀ :=
        (Finset.mem_inter.mp (hω₀_evt.2 ▸ hv)).2
      obtain ⟨n, hn, hvn⟩ := mem_pairNegUnionRad_iff.mp hv_neg
      have hchild_u : ∃ u ∈ treeChildren v,
          u ∈ defectNegSetRad rad W₁ n ω₀ ∨ u ∈ defectNegSetRad rad W₂ n ω₀ := by
        rcases hvn with h1 | h2
        · obtain ⟨u, huc, hu1⟩ := (hb₁ hω₀_cook).2.1 h1 hodd
          exact ⟨u, huc, Or.inl hu1⟩
        · obtain ⟨u, huc, hu2⟩ := (hb₂ hω₀_cook).2.1 h2 hodd
          exact ⟨u, huc, Or.inr hu2⟩
      obtain ⟨u, hu_child, hu_union⟩ := hchild_u
      have hu_U : u ∈ pairNegUnionRad rad W₁ W₂ N ω₀ :=
        mem_pairNegUnionRad_iff.mpr ⟨n, hn, hu_union⟩
      have hu_S : u ∈ pairDefectSetRad rad W₁ W₂ N ω₀ := Finset.mem_union_right _ hu_U
      have hu_K : u ∈ pairRootCompRad rad W₁ W₂ N ω₀ := by
        obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu_child
        exact treeChild_mem_pairRootCompRad_of_mem hrad hv_K hu_S
      exact ⟨u, Finset.mem_inter.mpr
        ⟨hu_child, hω₀_evt.2 ▸ Finset.mem_inter.mpr ⟨hu_K, hu_U⟩⟩⟩
    have hiso_pos := card_childBoundary_even_ge hpos_ev
    have hiso_neg := card_childBoundary_odd_ge hd hneg_odd
    classical
    let E₁ : Finset (TreeVertex d) := (childBoundary Apos).filter IsEvenVertex
    let E₂ : Finset (TreeVertex d) := (childBoundary Aneg).filter IsOddVertex
    have hdisj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact not_isOddVertex_iff.mpr (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
    have h1_nr : ∀ u ∈ E₁, u ≠ treeRoot d := by
      intro u hu
      obtain ⟨_, v, _, huc⟩ := mem_childBoundary_iff.mp (Finset.mem_filter.mp hu).1
      obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp huc
      exact treeChild_ne_treeRoot v i
    have h2_nr : ∀ u ∈ E₂, u ≠ treeRoot d := by
      intro u hu
      obtain ⟨_, v, _, huc⟩ := mem_childBoundary_iff.mp (Finset.mem_filter.mp hu).1
      obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp huc
      exact treeChild_ne_treeRoot v i
    have hsub_ae : ∀ᵐ ω ∂(cookieMeasure d),
        ω ∈ Eevt → ω ∈ {ω : CookieSpace d | (∀ u ∈ E₁, edgeCookie ω u = 1) ∧
          (∀ u ∈ E₂, edgeCookie ω u = -1)} := by
      filter_upwards [ae_forall_isCookieVal_edgeCookie d] with ω hω hω_evt
      have hK : pairRootCompRad rad W₁ W₂ N ω = Apos ∪ Aneg := by
        have hunion : pairRootCompRad rad W₁ W₂ N ω ∩ pairDefectSetRad rad W₁ W₂ N ω =
            Apos ∪ Aneg := by
          rw [pairDefectSetRad, Finset.inter_union_distrib_left, hω_evt.1, hω_evt.2]
        rwa [Finset.inter_eq_left.mpr (pairRootCompRad_subset_pairDefectSetRad rad W₁ W₂ ω)]
          at hunion
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · obtain ⟨hu_not_pos, v, hv_pos, hu_child⟩ :=
          mem_childBoundary_iff.mp (Finset.mem_filter.mp hu).1
        have hu_odd_p : IsOddVertex v := by
          have hev_u : IsEvenVertex u := (Finset.mem_filter.mp hu).2
          obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu_child
          exact isEvenVertex_treeChild_iff.mp hev_u
        have hv_U : v ∈ pairPosUnionRad rad W₁ W₂ N ω :=
          (Finset.mem_inter.mp (hω_evt.1 ▸ hv_pos)).2
        obtain ⟨n, hn, hvn⟩ := mem_pairPosUnionRad_iff.mp hv_U
        have hu_not_union :
            ¬(u ∈ defectPosSetRad rad W₁ n ω ∨ u ∈ defectPosSetRad rad W₂ n ω) := by
          intro hun
          apply hu_not_pos
          have hu_U : u ∈ pairPosUnionRad rad W₁ W₂ N ω :=
            mem_pairPosUnionRad_iff.mpr ⟨n, hn, hun⟩
          have hu_S : u ∈ pairDefectSetRad rad W₁ W₂ N ω := Finset.mem_union_left _ hu_U
          have hv_K : v ∈ pairRootCompRad rad W₁ W₂ N ω := hK ▸ Finset.mem_union_left _ hv_pos
          have hu_K : u ∈ pairRootCompRad rad W₁ W₂ N ω := by
            obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu_child
            exact treeChild_mem_pairRootCompRad_of_mem hrad hv_K hu_S
          exact hω_evt.1 ▸ Finset.mem_inter.mpr ⟨hu_K, hu_U⟩
        rcases hvn with h1 | h2
        · exact (hb₁ hω).2.2.1 h1 hu_odd_p hu_child (fun h ↦ hu_not_union (Or.inl h))
        · exact (hb₂ hω).2.2.1 h2 hu_odd_p hu_child (fun h ↦ hu_not_union (Or.inr h))
      · obtain ⟨hu_not_neg, v, hv_neg, hu_child⟩ :=
          mem_childBoundary_iff.mp (Finset.mem_filter.mp hu).1
        have hu_even_p : IsEvenVertex v := by
          have hodd_u : IsOddVertex u := (Finset.mem_filter.mp hu).2
          obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu_child
          exact isOddVertex_treeChild_iff.mp hodd_u
        have hv_U : v ∈ pairNegUnionRad rad W₁ W₂ N ω :=
          (Finset.mem_inter.mp (hω_evt.2 ▸ hv_neg)).2
        obtain ⟨n, hn, hvn⟩ := mem_pairNegUnionRad_iff.mp hv_U
        have hu_not_union :
            ¬(u ∈ defectNegSetRad rad W₁ n ω ∨ u ∈ defectNegSetRad rad W₂ n ω) := by
          intro hun
          apply hu_not_neg
          have hu_U : u ∈ pairNegUnionRad rad W₁ W₂ N ω :=
            mem_pairNegUnionRad_iff.mpr ⟨n, hn, hun⟩
          have hu_S : u ∈ pairDefectSetRad rad W₁ W₂ N ω := Finset.mem_union_right _ hu_U
          have hv_K : v ∈ pairRootCompRad rad W₁ W₂ N ω := hK ▸ Finset.mem_union_right _ hv_neg
          have hu_K : u ∈ pairRootCompRad rad W₁ W₂ N ω := by
            obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu_child
            exact treeChild_mem_pairRootCompRad_of_mem hrad hv_K hu_S
          exact hω_evt.2 ▸ Finset.mem_inter.mpr ⟨hu_K, hu_U⟩
        rcases hvn with h1 | h2
        · exact (hb₁ hω).2.2.2 h1 hu_even_p hu_child (fun h ↦ hu_not_union (Or.inl h))
        · exact (hb₂ hω).2.2.2 h2 hu_even_p hu_child (fun h ↦ hu_not_union (Or.inr h))
    have hprob_mono : (cookieMeasure d).real Eevt ≤
        (cookieMeasure d).real {ω | (∀ u ∈ E₁, edgeCookie ω u = 1) ∧
          (∀ u ∈ E₂, edgeCookie ω u = -1)} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    rw [cookie_event_prob_eq E₁ E₂ h1_nr h2_nr hdisj] at hprob_mono
    have hcard_ge : ((d : ℝ) - 1) / 2 * ((Apos ∪ Aneg).card : ℝ) ≤
        ((E₁.card + E₂.card : ℕ) : ℝ) := by
      have hd1_nn : 0 ≤ ((d : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hcard_sum : ((Apos ∪ Aneg).card : ℝ) ≤ (Apos.card : ℝ) + (Aneg.card : ℝ) := by
        exact_mod_cast Finset.card_union_le Apos Aneg
      have hpos_ge : ((d : ℝ) - 1) / 2 * (Apos.card : ℝ) ≤ (E₁.card : ℝ) :=
        hiso_pos.2.trans hiso_pos.1
      have hneg_ge : ((d : ℝ) - 1) / 2 * (Aneg.card : ℝ) ≤ (E₂.card : ℝ) :=
        hiso_neg.2.trans hiso_neg.1
      push_cast
      nlinarith
    have hexp_le : (1 / 2 : ℝ) ^ (E₁.card + E₂.card) ≤
        ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ (Apos ∪ Aneg).card := by
      rw [one_div, inv_eq_one_div, ← Real.rpow_natCast (1 / 2 : ℝ), one_div,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)),
        ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      nlinarith
    exact hprob_mono.trans hexp_le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hnull : (cookieMeasure d) Eevt = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (ae_forall_isCookieVal_edgeCookie d))
      intro hcook
      have hmem : ω ∈ Eevt ∩ {ω | ∀ v : TreeVertex d, IsCookieVal (edgeCookie ω v)} :=
        ⟨hω, hcook⟩
      rw [hne] at hmem
      exact hmem
    have hzero : (cookieMeasure d).real Eevt = 0 := by
      simp [measureReal_def, hnull]
    change (cookieMeasure d).real Eevt ≤ _
    rw [hzero]
    positivity

private lemma prob_pairRootCompRad_eq_le {d N : ℕ} (hd : 1 ≤ d) (rad : ℕ → ℕ)
    (hrad : Monotone rad) (W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ)
    (hb₁ : HasDefectBoundaryRulesRad rad W₁) (hb₂ : HasDefectBoundaryRulesRad rad W₂)
    (A : Finset (TreeVertex d)) :
    (cookieMeasure d).real {ω | pairRootCompRad rad W₁ W₂ N ω = A} ≤
      (3 : ℝ) ^ A.card * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ A.card := by
  let pairs := (A.powerset ×ˢ A.powerset).filter fun p : Finset (TreeVertex d) ×
      Finset (TreeVertex d) ↦ p.1 ∪ p.2 = A
  have hsub : {ω : CookieSpace d | pairRootCompRad rad W₁ W₂ N ω = A} ⊆
      ⋃ p ∈ pairs, {ω |
        pairRootCompRad rad W₁ W₂ N ω ∩ pairPosUnionRad rad W₁ W₂ N ω = p.1 ∧
        pairRootCompRad rad W₁ W₂ N ω ∩ pairNegUnionRad rad W₁ W₂ N ω = p.2} := by
    intro ω hω
    change pairRootCompRad rad W₁ W₂ N ω = A at hω
    have hK_sub := pairRootCompRad_subset_pairDefectSetRad (N := N) rad W₁ W₂ ω
    have hp_mem : (pairRootCompRad rad W₁ W₂ N ω ∩ pairPosUnionRad rad W₁ W₂ N ω,
        pairRootCompRad rad W₁ W₂ N ω ∩ pairNegUnionRad rad W₁ W₂ N ω) ∈ pairs := by
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      refine ⟨⟨hω ▸ Finset.inter_subset_left, hω ▸ Finset.inter_subset_left⟩, ?_⟩
      rw [← Finset.inter_union_distrib_left]
      exact (Finset.inter_eq_left.mpr hK_sub).trans hω
    exact Set.mem_biUnion hp_mem ⟨rfl, rfl⟩
  calc (cookieMeasure d).real {ω | pairRootCompRad rad W₁ W₂ N ω = A}
    _ ≤ (cookieMeasure d).real (⋃ p ∈ pairs, {ω |
          pairRootCompRad rad W₁ W₂ N ω ∩ pairPosUnionRad rad W₁ W₂ N ω = p.1 ∧
          pairRootCompRad rad W₁ W₂ N ω ∩ pairNegUnionRad rad W₁ W₂ N ω = p.2}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ pairs, (cookieMeasure d).real {ω |
          pairRootCompRad rad W₁ W₂ N ω ∩ pairPosUnionRad rad W₁ W₂ N ω = p.1 ∧
          pairRootCompRad rad W₁ W₂ N ω ∩ pairNegUnionRad rad W₁ W₂ N ω = p.2} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ pairs, ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ A.card := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_u : p.1 ∪ p.2 = A := (Finset.mem_filter.mp hp).2
        simpa [hp_u] using
          prob_pairRootCompRad_inter_eq_le (N := N) hd rad hrad W₁ W₂ hb₁ hb₂ p.1 p.2
    _ = (pairs.card : ℝ) * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ A.card := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 : ℝ) ^ A.card * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ A.card :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_pairs_le A) (by positivity)

private lemma prob_pairRootCompRad_card_eq_le {d N : ℕ} (hd : 1 ≤ d) (rad : ℕ → ℕ)
    (hrad : Monotone rad) (W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ)
    (hb₁ : HasDefectBoundaryRulesRad rad W₁) (hb₂ : HasDefectBoundaryRulesRad rad W₂)
    {k : ℕ} (hk : 1 ≤ k) :
    (cookieMeasure d).real {ω | (pairRootCompRad rad W₁ W₂ N ω).card = k} ≤
      ((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ k := by
  have hsub : {ω : CookieSpace d | (pairRootCompRad rad W₁ W₂ N ω).card = k} ⊆
      ⋃ A ∈ rootedConnectedFinsets d k, {ω | pairRootCompRad rad W₁ W₂ N ω = A} := by
    intro ω hω
    change (pairRootCompRad rad W₁ W₂ N ω).card = k at hω
    have hne : (pairRootCompRad rad W₁ W₂ N ω).Nonempty := Finset.card_pos.mp (by omega)
    have hroot : treeRoot d ∈ pairRootCompRad rad W₁ W₂ N ω := by
      obtain ⟨v, hv⟩ := hne
      rw [mem_pairRootCompRad_iff hrad] at hv ⊢
      intro u hu
      have hu_root : u = treeRoot d := by
        have : u = [] := List.prefix_nil.mp (by simpa [treeRoot_def] using hu)
        simpa [treeRoot_def] using this
      subst hu_root
      exact hv (treeRoot d) (by simp [treeRoot_def])
    have hconn : ((dAryTreeGraph d).induce
        (pairRootCompRad rad W₁ W₂ N ω : Set (TreeVertex d))).Connected :=
      connected_induce_of_prefix_closed hroot fun v hv u huv ↦ by
        rw [mem_pairRootCompRad_iff hrad] at hv ⊢
        intro w hwu
        exact hv w (hwu.trans huv)
    exact Set.mem_biUnion (mem_rootedConnectedFinsets_iff.mpr ⟨hroot, hω, hconn⟩) rfl
  calc (cookieMeasure d).real {ω | (pairRootCompRad rad W₁ W₂ N ω).card = k}
    _ ≤ (cookieMeasure d).real (⋃ A ∈ rootedConnectedFinsets d k,
          {ω | pairRootCompRad rad W₁ W₂ N ω = A}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ A ∈ rootedConnectedFinsets d k,
          (cookieMeasure d).real {ω | pairRootCompRad rad W₁ W₂ N ω = A} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ A ∈ rootedConnectedFinsets d k,
          (3 : ℝ) ^ k * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ k := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        have hcard : A.card = k := (mem_rootedConnectedFinsets_iff.mp hA).2.1
        simpa [hcard] using prob_pairRootCompRad_eq_le (N := N) hd rad hrad W₁ W₂ hb₁ hb₂ A
    _ = ((rootedConnectedFinsets d k).card : ℝ) *
          ((3 : ℝ) ^ k * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.exp 1 * (d : ℝ)) ^ k *
          ((3 : ℝ) ^ k * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ k) :=
        mul_le_mul_of_nonneg_right (card_rootedConnectedFinsets_le hd k) (by positivity)
    _ = ((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ k := by
        rw [mul_pow, mul_pow]
        ring

/-- For $d \ge 15$, the percolation factor $(3 e d) \cdot 2^{-(d-1)/2}$ is strictly less than
$1$. -/
theorem defectCluster_ratio_lt_one {d : ℕ} (hd : 15 ≤ d) :
    (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) < 1 := by
  have hpow : ∀ m : ℕ, 15 ≤ m → (3 * Real.exp 1 * (m : ℝ)) ^ (2 : ℕ) < (2 : ℝ) ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have he28 : Real.exp 1 < (2.8 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h4 : (3 * Real.exp 1 * (15 : ℝ)) ^ (2 : ℕ) < (3 * 2.8 * 15 : ℝ) ^ (2 : ℕ) := by
        gcongr
      have h5 : (3 * 2.8 * 15 : ℝ) ^ (2 : ℕ) = 15876 := by norm_num
      have h3 : (2 : ℝ) ^ (15 - 1 : ℕ) = 16384 := by norm_num
      simp only [Nat.cast_ofNat]
      linarith
    | succ m hm ih =>
      have hsq : ((m + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 2 * (m : ℝ) ^ (2 : ℕ) := by
        have hm_pos : (15 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast
        nlinarith
      have hpow_step : (2 : ℝ) ^ ((m + 1) - 1) = 2 * (2 : ℝ) ^ (m - 1) := by
        rw [show (m + 1) - 1 = (m - 1) + 1 by omega, pow_succ']
      rw [hpow_step]
      have hlhs : (3 * Real.exp 1 * ((m + 1 : ℕ) : ℝ)) ^ (2 : ℕ) ≤
          2 * (3 * Real.exp 1 * (m : ℝ)) ^ (2 : ℕ) := by
        calc (3 * Real.exp 1 * ((m + 1 : ℕ) : ℝ)) ^ (2 : ℕ)
          _ = (3 * Real.exp 1) ^ (2 : ℕ) * ((m + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by ring
          _ ≤ (3 * Real.exp 1) ^ (2 : ℕ) * (2 * (m : ℝ) ^ (2 : ℕ)) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 2 * (3 * Real.exp 1 * (m : ℝ)) ^ (2 : ℕ) := by ring
      linarith
  have hsq := hpow d hd
  have hrhs : (2 : ℝ) ^ (d - 1) = ((2 : ℝ) ^ (((d : ℝ) - 1) / 2)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ (((d : ℝ) - 1) / 2)),
      ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast [show 1 ≤ d by omega]
    ring
  rw [hrhs] at hsq
  have hlt : 3 * Real.exp 1 * (d : ℝ) < (2 : ℝ) ^ (((d : ℝ) - 1) / 2) := by
    nlinarith [sq_nonneg ((3 * Real.exp 1 * (d : ℝ)) - (2 : ℝ) ^ (((d : ℝ) - 1) / 2)),
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (((d : ℝ) - 1) / 2)]
  have h2pos : 0 < (2 : ℝ) ^ (((d : ℝ) - 1) / 2) := by positivity
  rw [show (-((d : ℝ) - 1) / 2) = -(((d : ℝ) - 1) / 2) by ring, Real.rpow_neg (by norm_num)]
  exact (mul_inv_lt_iff₀ h2pos).mpr (by simpa using hlt)

theorem ae_finite_pairRootCompRad {d : ℕ} (hd : 15 ≤ d) (rad : ℕ → ℕ) (hrad : Monotone rad)
    (W₁ W₂ : ℕ → CookieSpace d → TreeVertex d → ℤ)
    (hb₁ : ∀ {n : ℕ} {ω : CookieSpace d}, (∀ w, IsCookieVal (edgeCookie ω w)) →
      (∀ {v}, v ∈ defectPosSetRad rad W₁ n ω → IsEvenVertex v →
        ∃ u ∈ treeChildren v, u ∈ defectPosSetRad rad W₁ n ω) ∧
      (∀ {v}, v ∈ defectNegSetRad rad W₁ n ω → IsOddVertex v →
        ∃ u ∈ treeChildren v, u ∈ defectNegSetRad rad W₁ n ω) ∧
      (∀ {v u}, v ∈ defectPosSetRad rad W₁ n ω → IsOddVertex v →
        u ∈ treeChildren v → u ∉ defectPosSetRad rad W₁ n ω → edgeCookie ω u = 1) ∧
      (∀ {v u}, v ∈ defectNegSetRad rad W₁ n ω → IsEvenVertex v →
        u ∈ treeChildren v → u ∉ defectNegSetRad rad W₁ n ω → edgeCookie ω u = -1))
    (hb₂ : ∀ {n : ℕ} {ω : CookieSpace d}, (∀ w, IsCookieVal (edgeCookie ω w)) →
      (∀ {v}, v ∈ defectPosSetRad rad W₂ n ω → IsEvenVertex v →
        ∃ u ∈ treeChildren v, u ∈ defectPosSetRad rad W₂ n ω) ∧
      (∀ {v}, v ∈ defectNegSetRad rad W₂ n ω → IsOddVertex v →
        ∃ u ∈ treeChildren v, u ∈ defectNegSetRad rad W₂ n ω) ∧
      (∀ {v u}, v ∈ defectPosSetRad rad W₂ n ω → IsOddVertex v →
        u ∈ treeChildren v → u ∉ defectPosSetRad rad W₂ n ω → edgeCookie ω u = 1) ∧
      (∀ {v u}, v ∈ defectNegSetRad rad W₂ n ω → IsEvenVertex v →
        u ∈ treeChildren v → u ∉ defectNegSetRad rad W₂ n ω → edgeCookie ω u = -1)) :
    ∀ᵐ ω ∂(cookieMeasure d), ∃ N : ℕ, 1 ≤ N ∧
      rootConnectedComp {v | ∃ n : ℕ,
        v ∈ defectPosSetRad rad W₁ n ω ∨ v ∈ defectNegSetRad rad W₁ n ω ∨
        v ∈ defectPosSetRad rad W₂ n ω ∨ v ∈ defectNegSetRad rad W₂ n ω} ⊆
        (treeBall d (2 * N - 2) : Set (TreeVertex d)) := by
  let Kinf := fun (ω : CookieSpace d) ↦
    rootConnectedComp {v | ∃ n : ℕ,
      v ∈ defectPosSetRad rad W₁ n ω ∨ v ∈ defectNegSetRad rad W₁ n ω ∨
      v ∈ defectPosSetRad rad W₂ n ω ∨ v ∈ defectNegSetRad rad W₂ n ω}
  have hmem_inf : ∀ ω v, v ∈ Kinf ω → ∃ N : ℕ, v ∈ pairRootCompRad rad W₁ W₂ N ω := by
    intro ω v hv
    have htake : ∀ m : Fin (v.length + 1), ∃ n : ℕ,
        v.take m.1 ∈ defectPosSetRad rad W₁ n ω ∨ v.take m.1 ∈ defectNegSetRad rad W₁ n ω ∨
        v.take m.1 ∈ defectPosSetRad rad W₂ n ω ∨ v.take m.1 ∈ defectNegSetRad rad W₂ n ω := by
      intro m
      have hv' := hv
      dsimp only [Kinf] at hv'
      rw [rootConnectedComp_def] at hv'
      exact hv' (v.take m.1) (List.take_prefix m.1 v)
    choose fn hfn using htake
    let N : ℕ := (Finset.univ : Finset (Fin (v.length + 1))).sup fn
    refine ⟨N, (mem_pairRootCompRad_iff hrad).mpr fun u huv ↦ ?_⟩
    have hm : u.length < v.length + 1 := Nat.lt_succ_of_le huv.length_le
    have hu_eq : v.take u.length = u := by
      obtain ⟨t, rfl⟩ := huv
      exact List.take_left
    have hfn_le : fn ⟨u.length, hm⟩ ≤ N := Finset.le_sup (Finset.mem_univ _)
    have hfu := hfn ⟨u.length, hm⟩
    rw [hu_eq] at hfu
    rcases hfu with h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _ (mem_pairPosUnionRad_iff.mpr ⟨_, hfn_le, Or.inl h1⟩)
    · exact Finset.mem_union_right _ (mem_pairNegUnionRad_iff.mpr ⟨_, hfn_le, Or.inl h2⟩)
    · exact Finset.mem_union_left _ (mem_pairPosUnionRad_iff.mpr ⟨_, hfn_le, Or.inr h3⟩)
    · exact Finset.mem_union_right _ (mem_pairNegUnionRad_iff.mpr ⟨_, hfn_le, Or.inr h4⟩)
  let r : ℝ := (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := defectCluster_ratio_lt_one hd
  have hgt_bound : ∀ N k : ℕ,
      (cookieMeasure d).real {ω | k < (pairRootCompRad rad W₁ W₂ N ω).card} ≤
        r ^ (k + 1) / (1 - r) := fun N k ↦ by
    let M : ℕ := (treeBall d (rad N)).card
    have hcard_le_M : ∀ ω, (pairRootCompRad rad W₁ W₂ N ω).card ≤ M := fun ω ↦
      Finset.card_le_card ((pairRootCompRad_subset_pairDefectSetRad rad W₁ W₂ ω).trans
        (pairDefectSetRad_subset_ball hrad W₁ W₂ ω))
    have hsub : {ω : CookieSpace d | k < (pairRootCompRad rad W₁ W₂ N ω).card} ⊆
        ⋃ j ∈ Finset.Ico (k + 1) (M + 1), {ω | (pairRootCompRad rad W₁ W₂ N ω).card = j} :=
      fun ω hω ↦ Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hω, Nat.lt_succ_of_le (hcard_le_M ω)⟩) rfl
    have hsum_le : (cookieMeasure d).real {ω | k < (pairRootCompRad rad W₁ W₂ N ω).card} ≤
        ∑ j ∈ Finset.Ico (k + 1) (M + 1), r ^ j := by
      calc (cookieMeasure d).real {ω | k < (pairRootCompRad rad W₁ W₂ N ω).card}
        _ ≤ (cookieMeasure d).real (⋃ j ∈ Finset.Ico (k + 1) (M + 1),
              {ω | (pairRootCompRad rad W₁ W₂ N ω).card = j}) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ j ∈ Finset.Ico (k + 1) (M + 1),
              (cookieMeasure d).real {ω | (pairRootCompRad rad W₁ W₂ N ω).card = j} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.Ico (k + 1) (M + 1), r ^ j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
            exact prob_pairRootCompRad_card_eq_le (N := N) (by omega) rad hrad W₁ W₂ hb₁ hb₂ hj1
    exact hsum_le.trans (sum_Ico_pow_le hr_nn hr_lt1 k M)
  have hK_fin : ∀ᵐ ω ∂(cookieMeasure d), (Kinf ω).Finite := by
    have hinf_null : (cookieMeasure d) {ω | (Kinf ω).Infinite} = 0 := by
      have hsub_all : ∀ k : ℕ, {ω : CookieSpace d | (Kinf ω).Infinite} ⊆
          ⋃ N : ℕ, {ω | k < (pairRootCompRad rad W₁ W₂ N ω).card} := by
        intro k ω hinf
        obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq (k + 1)
        have hN_exists : ∀ v ∈ F, ∃ N : ℕ, v ∈ pairRootCompRad rad W₁ W₂ N ω :=
          fun v hv ↦ hmem_inf ω v (hF_sub hv)
        choose fn hfn using hN_exists
        let N : ℕ := F.attach.sup fun v ↦ fn v.1 v.2
        have hF_subN : F ⊆ pairRootCompRad rad W₁ W₂ N ω := fun v hv ↦
          pairRootCompRad_mono hrad
            (Finset.le_sup (f := fun x : F ↦ fn x.1 x.2) (Finset.mem_attach F ⟨v, hv⟩))
            W₁ W₂ ω (hfn v hv)
        have hk_lt : k < (pairRootCompRad rad W₁ W₂ N ω).card := by
          have := Finset.card_le_card hF_subN
          omega
        exact Set.mem_iUnion.mpr ⟨N, hk_lt⟩
      have hbound_k : ∀ k : ℕ,
          (cookieMeasure d).real {ω | (Kinf ω).Infinite} ≤ r ^ (k + 1) / (1 - r) := by
        intro k
        have hmon : Monotone
            (fun N : ℕ ↦ {ω : CookieSpace d | k < (pairRootCompRad rad W₁ W₂ N ω).card}) :=
          fun M N hMN ω hω ↦ lt_of_lt_of_le hω
            (Finset.card_le_card (pairRootCompRad_mono hrad hMN W₁ W₂ ω))
        have hlim : Tendsto
            (fun N : ℕ ↦ (cookieMeasure d) {ω | k < (pairRootCompRad rad W₁ W₂ N ω).card})
            atTop (𝓝 ((cookieMeasure d)
              (⋃ N : ℕ, {ω | k < (pairRootCompRad rad W₁ W₂ N ω).card}))) :=
          tendsto_measure_iUnion_atTop hmon
        have hle_lim : (cookieMeasure d).real
            (⋃ N : ℕ, {ω | k < (pairRootCompRad rad W₁ W₂ N ω).card}) ≤
            r ^ (k + 1) / (1 - r) := by
          rw [measureReal_def]
          have hlim' : Tendsto
              (fun N : ℕ ↦ (cookieMeasure d).real {ω | k < (pairRootCompRad rad W₁ W₂ N ω).card})
              atTop (𝓝 ((cookieMeasure d)
                (⋃ N : ℕ, {ω | k < (pairRootCompRad rad W₁ W₂ N ω).card})).toReal) :=
            (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
          exact le_of_tendsto hlim' (Eventually.of_forall fun N ↦ hgt_bound N k)
        exact (measureReal_mono (hsub_all k) (measure_ne_top _ _)).trans hle_lim
      have hlim0 : Tendsto (fun k : ℕ ↦ r ^ (k + 1) / (1 - r)) atTop (𝓝 0) := by
        have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).comp
          (tendsto_add_atTop_nat 1)
        simpa using hp.div_const (1 - r)
      have hreal0 : (cookieMeasure d).real {ω | (Kinf ω).Infinite} = 0 :=
        le_antisymm (ge_of_tendsto hlim0 (Eventually.of_forall hbound_k)) measureReal_nonneg
      rw [measureReal_def] at hreal0
      exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)
    simpa [ae_iff, Set.not_infinite] using hinf_null
  filter_upwards [hK_fin] with ω hω_fin
  let M : ℕ := hω_fin.toFinset.sup List.length
  let N : ℕ := M + 2
  refine ⟨N, by omega, fun v hv ↦ ?_⟩
  have hv_mem : v ∈ hω_fin.toFinset := hω_fin.mem_toFinset.mpr hv
  have hv_le : v.length ≤ M := Finset.le_sup (f := List.length) hv_mem
  exact mem_treeBall_iff.mpr (by rw [vertexHeight_def]; omega)

private lemma gameValueAt_defect_boundary_rules {d : ℕ} (hd : 1 ≤ d) :
    HasDefectBoundaryRulesRad (d := d) (fun m ↦ 2 * m) (fun m η v ↦ gameValueAt m η v) := by
  have hfun : (fun (m : ℕ) (η : CookieSpace d) (v : TreeVertex d) ↦ gameValueAt m η v) =
      fun m η v ↦ horizonGameValue (fun _ ↦ 0) (2 * m) η v := by
    ext m η v
    exact gameValueAt_def m η v
  rw [hfun]
  intro n ω hω
  have hr := defect_boundary_rules_of_horizon hd (fun _ _ _ ↦ 0)
    (fun _ _ _ _ _ ↦ Even.zero) (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ _ _ _ _ h ↦ by simp at h) (n := n) hω
  simp only [defectPosSet_def, defectNegSet_def] at hr
  exact ⟨hr.1, hr.2.1, fun hv ho hu hun ↦ (hr.2.2.1 hv ho hu hun).2,
    fun hv he hu hun ↦ (hr.2.2.2 hv he hu hun).1⟩

private lemma pairPosUnionRad_gameValueAt_eq {d : ℕ} (N : ℕ) (ω : CookieSpace d) :
    pairPosUnionRad (fun m ↦ 2 * m) (fun m η v ↦ gameValueAt m η v)
      (fun m η v ↦ gameValueAt m η v) N ω = posDefectUnion N ω := by
  ext v
  simp only [mem_pairPosUnionRad_iff, mem_posDefectUnion_iff, mem_posDefectSet_iff,
    mem_defectPosSetRad_iff, or_self]

private lemma pairNegUnionRad_gameValueAt_eq {d : ℕ} (N : ℕ) (ω : CookieSpace d) :
    pairNegUnionRad (fun m ↦ 2 * m) (fun m η v ↦ gameValueAt m η v)
      (fun m η v ↦ gameValueAt m η v) N ω = negDefectUnion N ω := by
  ext v
  simp only [mem_pairNegUnionRad_iff, mem_negDefectUnion_iff, mem_negDefectSet_iff,
    mem_defectNegSetRad_iff, or_self]

private lemma pairDefectSetRad_gameValueAt_eq {d : ℕ} (N : ℕ) (ω : CookieSpace d) :
    pairDefectSetRad (fun m ↦ 2 * m) (fun m η v ↦ gameValueAt m η v)
      (fun m η v ↦ gameValueAt m η v) N ω = finiteDefectSet N ω := by
  rw [pairDefectSetRad, finiteDefectSet_def,
    pairPosUnionRad_gameValueAt_eq, pairNegUnionRad_gameValueAt_eq]

private lemma pairRootCompRad_gameValueAt_eq {d : ℕ} (N : ℕ) (ω : CookieSpace d) :
    pairRootCompRad (fun m ↦ 2 * m) (fun m η v ↦ gameValueAt m η v)
      (fun m η v ↦ gameValueAt m η v) N ω = finiteDefectRootComp N ω := by
  ext v
  rw [mem_pairRootCompRad_iff (fun _ _ h ↦ Nat.mul_le_mul_left 2 h),
    mem_finiteDefectRootComp_iff, pairDefectSetRad_gameValueAt_eq]

/-- Core per-decomposition probability bound in `lem:K-prob-bound`:
for any $d \ge 1$, $N \ge 1$, and finsets $A^+, A^- \subseteq \mathbb{T}_d$ with $A = A^+ \cup A^-$,
$\Pr(K_N \cap \mathcal{S}_N^+ = A^+\ \text{and}\ K_N \cap \mathcal{S}_N^- = A^-)
\le 2^{-\frac{1}{2}(d-1)|A|}$. -/
theorem prob_finiteDefectRootComp_inter_eq_le {d N : ℕ} (hd : 1 ≤ d)
    (Apos Aneg : Finset (TreeVertex d)) :
    (cookieMeasure d).real {ω |
      finiteDefectRootComp N ω ∩ posDefectUnion N ω = Apos ∧
      finiteDefectRootComp N ω ∩ negDefectUnion N ω = Aneg} ≤
      ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ (Apos ∪ Aneg).card := by
  have hbound := prob_pairRootCompRad_inter_eq_le (N := N) hd (fun m ↦ 2 * m)
    (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
    (fun m η v ↦ gameValueAt m η v) (fun m η v ↦ gameValueAt m η v)
    (gameValueAt_defect_boundary_rules hd) (gameValueAt_defect_boundary_rules hd) Apos Aneg
  simpa only [pairRootCompRad_gameValueAt_eq, pairPosUnionRad_gameValueAt_eq,
    pairNegUnionRad_gameValueAt_eq] using hbound

/-- **Exact fixed-set bound (`lem:K-prob-bound`, part 1)**: for $d \ge 1$, $N \ge 1$, and any
connected set $A$ containing $\rho$ of size $k$,
$\Pr(K_N = A) \le 3^k \cdot 2^{-\frac{1}{2}(d - 1) k}$. -/
theorem prob_finiteDefectRootComp_eq_le {d N : ℕ} (hd : 1 ≤ d) (A : Finset (TreeVertex d)) :
    (cookieMeasure d).real {ω | finiteDefectRootComp N ω = A} ≤
      (3 : ℝ) ^ A.card * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ A.card := by
  have hbound := prob_pairRootCompRad_eq_le (N := N) hd (fun m ↦ 2 * m)
    (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
    (fun m η v ↦ gameValueAt m η v) (fun m η v ↦ gameValueAt m η v)
    (gameValueAt_defect_boundary_rules hd) (gameValueAt_defect_boundary_rules hd) A
  simpa only [pairRootCompRad_gameValueAt_eq] using hbound

/-- **Cluster-size probability bound (`lem:K-prob-bound`, part 2)**: for $d \ge 1$, $N \ge 1$, and
any $k \ge 1$,
$\Pr(|K_N| = k) \le (3 e d)^k \cdot 2^{-\frac{1}{2}(d - 1) k}$. -/
theorem prob_finiteDefectRootComp_card_eq_le {d N : ℕ} (hd : 1 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    (cookieMeasure d).real {ω | (finiteDefectRootComp N ω).card = k} ≤
      ((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ k := by
  have hbound := prob_pairRootCompRad_card_eq_le (N := N) hd (fun m ↦ 2 * m)
    (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
    (fun m η v ↦ gameValueAt m η v) (fun m η v ↦ gameValueAt m η v)
    (gameValueAt_defect_boundary_rules hd) (gameValueAt_defect_boundary_rules hd) hk
  simpa only [pairRootCompRad_gameValueAt_eq] using hbound

/-- Tail probability bound on `|K_N| > k` uniform in `N` for $d \ge 15$: letting
$r = (3ed) 2^{-(d-1)/2} < 1$, $\Pr(|K_N| > k) \le \frac{r^{k+1}}{1 - r}$. -/
theorem prob_finiteDefectRootComp_card_gt_le {d : ℕ} (hd : 15 ≤ d) (N k : ℕ) :
    (cookieMeasure d).real {ω | k < (finiteDefectRootComp N ω).card} ≤
      (((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ (k + 1)) /
        (1 - (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) := by
  let r : ℝ := (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := defectCluster_ratio_lt_one hd
  let M : ℕ := (treeBall d (2 * N)).card
  have hcard_le_M : ∀ ω : CookieSpace d, (finiteDefectRootComp N ω).card ≤ M := fun ω ↦
    Finset.card_le_card ((finiteDefectRootComp_subset_finiteDefectSet ω).trans
      (finiteDefectSet_subset_ball N ω))
  have hsub : {ω : CookieSpace d | k < (finiteDefectRootComp N ω).card} ⊆
      ⋃ j ∈ Finset.Ico (k + 1) (M + 1), {ω | (finiteDefectRootComp N ω).card = j} := by
    intro ω hω
    change k < (finiteDefectRootComp N ω).card at hω
    exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hω, Nat.lt_succ_of_le (hcard_le_M ω)⟩) rfl
  have hsum_le : (cookieMeasure d).real {ω | k < (finiteDefectRootComp N ω).card} ≤
      ∑ j ∈ Finset.Ico (k + 1) (M + 1), r ^ j := by
    calc (cookieMeasure d).real {ω | k < (finiteDefectRootComp N ω).card}
      _ ≤ (cookieMeasure d).real
            (⋃ j ∈ Finset.Ico (k + 1) (M + 1),
              {ω | (finiteDefectRootComp N ω).card = j}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ j ∈ Finset.Ico (k + 1) (M + 1),
            (cookieMeasure d).real {ω | (finiteDefectRootComp N ω).card = j} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.Ico (k + 1) (M + 1), r ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
          exact prob_finiteDefectRootComp_card_eq_le (by omega) hj1
  exact hsum_le.trans (sum_Ico_pow_le hr_nn hr_lt1 k M)

/-- For $d \ge 15$, almost surely the defect root component $K(\omega)$ is finite (contained in
`treeBall d (2 * N - 2)` for some `N ≥ 1`). -/
theorem ae_exists_defectRootComp_subset_ball {d : ℕ} (hd : 15 ≤ d) :
    ∀ᵐ ω ∂(cookieMeasure d),
      ∃ N : ℕ, 1 ≤ N ∧ defectRootComp ω ⊆ (treeBall d (2 * N - 2) : Set (TreeVertex d)) := by
  have hrules : HasDefectBoundaryRulesRad (d := d) (fun m ↦ 2 * m)
      (fun m η v ↦ gameValueAt m η v) :=
    gameValueAt_defect_boundary_rules (d := d) (by omega)
  have hae := ae_finite_pairRootCompRad hd (fun m ↦ 2 * m)
    (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
    (fun m η v ↦ gameValueAt m η v) (fun m η v ↦ gameValueAt m η v)
    (fun hω ↦ hrules hω) (fun hω ↦ hrules hω)
  filter_upwards [hae] with ω ⟨N, hN, hsub⟩
  refine ⟨N, hN, ?_⟩
  have hset : {v | ∃ n : ℕ,
      v ∈ defectPosSetRad (fun m ↦ 2 * m) (fun m η v ↦ gameValueAt m η v) n ω ∨
      v ∈ defectNegSetRad (fun m ↦ 2 * m) (fun m η v ↦ gameValueAt m η v) n ω ∨
      v ∈ defectPosSetRad (fun m ↦ 2 * m) (fun m η v ↦ gameValueAt m η v) n ω ∨
      v ∈ defectNegSetRad (fun m ↦ 2 * m) (fun m η v ↦ gameValueAt m η v) n ω} =
      totalDefectSet ω := by
    ext v
    simp only [Set.mem_ofPred_eq, mem_totalDefectSet_iff, mem_posDefectSet_iff,
      mem_negDefectSet_iff, mem_defectPosSetRad_iff, mem_defectNegSetRad_iff]
    exact exists_congr fun _ ↦ by tauto
  rw [defectRootComp_def, ← hset]
  exact hsub

/-- **Almost-sure stabilization (`thm:almost-sure-convergence`)**: for $d \ge 15$, almost surely
there exists $N \ge 1$ such that $V_n(\omega) = V_N(\omega)$ for all $n \ge N$. -/
theorem ae_eventually_eq_gameValue_of_fifteen_le {d : ℕ} (hd : 15 ≤ d) :
    ∀ᵐ ω ∂(cookieMeasure d), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → gameValue n ω = gameValue N ω := by
  filter_upwards [ae_forall_isCookieVal_edgeCookie d,
    ae_exists_defectRootComp_subset_ball hd] with ω hω ⟨N, hN, hK⟩
  exact ⟨N, gameValue_stabilizes_of_defectRootComp_subset_ball (by omega) hω hN hK⟩

/-- Almost-sure stabilization of `gameValueAt n ω v` at every vertex $v \in \mathbb{T}_d$ for
$d \ge 15$. -/
theorem ae_eventually_eq_gameValueAt_of_fifteen_le {d : ℕ} (hd : 15 ≤ d) (v : TreeVertex d) :
    ∀ᵐ ω ∂(cookieMeasure d),
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → gameValueAt n ω v = gameValueAt N ω v := by
  rcases isEvenVertex_or_isOddVertex v with heven | hodd
  · obtain ⟨j, hj⟩ := by simpa [isEvenVertex_iff, vertexHeight_def] using heven
    have hmp := measurePreserving_subtreeShift (d := d) v
    have hae := hmp.quasiMeasurePreserving.ae (ae_eventually_eq_gameValue_of_fifteen_le hd)
    filter_upwards [hae] with ω ⟨N, hN⟩
    refine ⟨N + j, fun n hn ↦ ?_⟩
    rw [gameValueAt_eq_gameValue_subtreeShift (j := j) ω (by omega),
      gameValueAt_eq_gameValue_subtreeShift (j := j) ω (by omega)]
    rw [hN (n - j) (by omega), hN (N + j - j) (by omega)]
  · have hae_children : ∀ i : Fin d, ∀ᵐ ω ∂(cookieMeasure d),
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          gameValueAt n ω (treeChild v i) = gameValueAt N ω (treeChild v i) := by
      intro i
      have hchild_even : IsEvenVertex (treeChild v i) := isEvenVertex_treeChild_iff.mpr hodd
      obtain ⟨j, hj⟩ := by simpa [isEvenVertex_iff, vertexHeight_def] using hchild_even
      have hmp := measurePreserving_subtreeShift (d := d) (treeChild v i)
      have hae := hmp.quasiMeasurePreserving.ae (ae_eventually_eq_gameValue_of_fifteen_le hd)
      filter_upwards [hae] with ω ⟨N, hN⟩
      refine ⟨N + j, fun n hn ↦ ?_⟩
      rw [gameValueAt_eq_gameValue_subtreeShift (j := j) ω (by omega),
        gameValueAt_eq_gameValue_subtreeShift (j := j) ω (by omega)]
      rw [hN (n - j) (by omega), hN (N + j - j) (by omega)]
    filter_upwards [ae_all_iff.mpr hae_children] with ω hω
    choose fn hfn using hω
    let M : ℕ := (Finset.univ : Finset (Fin d)).sup fn
    let N₀ : ℕ := max M v.length + 1
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hv_ltN : v.length < 2 * N₀ := by dsimp [N₀]; omega
    have hv_ltn : v.length < 2 * n := by omega
    rw [gameValueAt_def, gameValueAt_def,
      horizonGameValue_odd_eq_min' (by omega) (fun _ ↦ 0) ω hv_ltn hodd,
      horizonGameValue_odd_eq_min' (by omega) (fun _ ↦ 0) ω hv_ltN hodd]
    congr 1
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hceq : ∀ i : Fin d,
        childCookie ω v i + horizonGameValue (fun _ ↦ 0) (2 * n) ω (treeChild v i) =
          childCookie ω v i + horizonGameValue (fun _ ↦ 0) (2 * N₀) ω (treeChild v i) := by
      intro i
      have hfi : fn i ≤ N₀ := (Finset.le_sup (Finset.mem_univ i)).trans (by dsimp [N₀]; omega)
      have h1 := hfn i n (hfi.trans hn)
      have h2 := hfn i N₀ hfi
      rw [gameValueAt_def, gameValueAt_def] at h1 h2
      rw [h1, h2]
    constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by rw [hceq i]⟩

/-! ### 4. Limiting Random Variables, Reflection Symmetry (`thm:R-symmetry`), and RTP Endogeny -/

/-- The limiting game value $V_\infty(v)$ at vertex $v \in \mathbb{T}_d$ (the eventual constant
limit of $V_n(v)$ when the sequence stabilizes, and a fixed default otherwise). -/
noncomputable def limitGameValueAt {d : ℕ} (ω : CookieSpace d) (v : TreeVertex d) : ℤ :=
  limUnder atTop fun n : ℕ ↦ gameValueAt n ω v

/-- The limiting root game value $V_\infty(\omega) := V_\infty(\rho)$. -/
noncomputable def limitGameValue {d : ℕ} (ω : CookieSpace d) : ℤ :=
  limitGameValueAt ω (treeRoot d)

theorem limitGameValueAt_def {d : ℕ} (ω : CookieSpace d) (v : TreeVertex d) :
    limitGameValueAt ω v = limUnder atTop fun n : ℕ ↦ gameValueAt n ω v := by rfl

theorem limitGameValue_def {d : ℕ} (ω : CookieSpace d) :
    limitGameValue ω = limitGameValueAt ω (treeRoot d) := by rfl

/-- When `gameValueAt · ω v` is eventually constant (stabilizes at `c`), `limitGameValueAt ω v`
equals `c`. -/
theorem limitGameValueAt_eq_of_eventually_eq {d : ℕ} {ω : CookieSpace d} {v : TreeVertex d}
    {c : ℤ} (h : ∀ᶠ n : ℕ in atTop, gameValueAt n ω v = c) :
    limitGameValueAt ω v = c := by
  rw [limitGameValueAt_def]
  exact (tendsto_const_nhds.congr' (h.mono fun _ hn ↦ hn.symm)).limUnder_eq

/-- Almost-sure convergence of $V_n(v) \to V_\infty(v)$ at every vertex $v \in \mathbb{T}_d$ for
$d \ge 15$. -/
theorem tendsto_gameValueAt_limitGameValueAt_ae {d : ℕ} (hd : 15 ≤ d) (v : TreeVertex d) :
    ∀ᵐ ω ∂(cookieMeasure d),
      Tendsto (fun n : ℕ ↦ gameValueAt n ω v) atTop (𝓝 (limitGameValueAt ω v)) := by
  filter_upwards [ae_eventually_eq_gameValueAt_of_fifteen_le hd v] with ω ⟨N, hN⟩
  have hev : ∀ᶠ n : ℕ in atTop, gameValueAt n ω v = gameValueAt N ω v :=
    eventually_atTop.mpr ⟨N, hN⟩
  rw [limitGameValueAt_eq_of_eventually_eq hev]
  exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)

/-- Almost-sure convergence of $V_n \to V_\infty$ for $d \ge 15$. -/
theorem tendsto_gameValue_limitGameValue_ae {d : ℕ} (hd : 15 ≤ d) :
    ∀ᵐ ω ∂(cookieMeasure d),
      Tendsto (fun n : ℕ ↦ gameValue n ω) atTop (𝓝 (limitGameValue ω)) := by
  simpa only [gameValue_def, limitGameValue_def] using
    tendsto_gameValueAt_limitGameValueAt_ae hd (treeRoot d)

private lemma measurable_limUnder_int {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℤ} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ limUnder atTop fun n : ℕ ↦ f n ω) := by
  let S : ℤ → Set Ω := fun c ↦ ⋃ N : ℕ, ⋂ n ≥ N, (f n) ⁻¹' {c}
  have hS_meas : ∀ c : ℤ, MeasurableSet (S c) := fun c ↦
    MeasurableSet.iUnion fun N ↦ MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
      hf n (measurableSet_singleton c)
  have hS_iff : ∀ c ω, ω ∈ S c ↔ Tendsto (fun n ↦ f n ω) atTop (𝓝 c) := by
    intro c ω
    simp only [S, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      nhds_discrete, tendsto_pure, eventually_atTop]
  let z₀ : ℤ := Classical.choice (inferInstance : Nonempty ℤ)
  refine measurable_to_countable' fun c ↦ ?_
  by_cases hc : c = z₀
  · subst hc
    have heq : (fun ω ↦ limUnder atTop fun n : ℕ ↦ f n ω) ⁻¹' {z₀} =
        S z₀ ∪ (⋃ a : ℤ, S a)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_iUnion, hS_iff]
      constructor
      · intro h
        by_cases hconv : ∃ a : ℤ, Tendsto (fun n ↦ f n ω) atTop (𝓝 a)
        · obtain ⟨a, ha⟩ := hconv
          left
          rwa [← ha.limUnder_eq, h] at ha
        · exact Or.inr hconv
      · rintro (h | h)
        · exact h.limUnder_eq
        · exact limUnder_of_not_tendsto h
    rw [heq]
    exact (hS_meas z₀).union (MeasurableSet.iUnion hS_meas).compl
  · have heq : (fun ω ↦ limUnder atTop fun n : ℕ ↦ f n ω) ⁻¹' {c} = S c := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hS_iff]
      constructor
      · intro h
        by_cases hconv : ∃ a : ℤ, Tendsto (fun n ↦ f n ω) atTop (𝓝 a)
        · obtain ⟨a, ha⟩ := hconv
          rwa [← ha.limUnder_eq, h] at ha
        · exact (hc (h.symm.trans (limUnder_of_not_tendsto hconv))).elim
      · intro h
        exact h.limUnder_eq
    rw [heq]
    exact hS_meas c

@[fun_prop]
theorem measurable_limitGameValueAt {d : ℕ} (v : TreeVertex d) :
    Measurable (fun ω : CookieSpace d ↦ limitGameValueAt ω v) := by
  have heq : (fun ω : CookieSpace d ↦ limitGameValueAt ω v) =
      fun ω ↦ limUnder atTop fun n : ℕ ↦ gameValueAt n ω v :=
    funext fun ω ↦ limitGameValueAt_def ω v
  rw [heq]
  exact measurable_limUnder_int fun n ↦ measurable_gameValueAt n v

@[fun_prop]
theorem measurable_limitGameValue (d : ℕ) :
    Measurable (@limitGameValue d) := by
  have heq : (@limitGameValue d) = fun ω ↦ limitGameValueAt ω (treeRoot d) :=
    funext limitGameValue_def
  rw [heq]
  exact measurable_limitGameValueAt (treeRoot d)

/-- `limitGameValueAt ω v` satisfies the one-step min-max recursion almost surely for $d \ge 15$. -/
theorem limitGameValueAt_ae_eq_minmax {d : ℕ} (hd : 15 ≤ d) (v : TreeVertex d) :
    ∀ᵐ ω ∂(cookieMeasure d),
      limitGameValueAt ω v =
        if IsEvenVertex v then
          (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun i ↦ childCookie ω v i + limitGameValueAt ω (treeChild v i))
        else
          (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun i ↦ childCookie ω v i + limitGameValueAt ω (treeChild v i)) := by
  have hall_c : ∀ i : Fin d, ∀ᵐ ω ∂(cookieMeasure d),
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        gameValueAt n ω (treeChild v i) = gameValueAt N ω (treeChild v i) :=
    fun i ↦ ae_eventually_eq_gameValueAt_of_fifteen_le hd (treeChild v i)
  filter_upwards [ae_eventually_eq_gameValueAt_of_fifteen_le hd v,
    ae_all_iff.mpr hall_c] with ω ⟨Nv, hNv⟩ hNc
  choose fn hfn using hNc
  let M : ℕ := max Nv (max ((Finset.univ : Finset (Fin d)).sup fn) v.length) + 1
  have hv_lim : limitGameValueAt ω v = gameValueAt M ω v :=
    limitGameValueAt_eq_of_eventually_eq (eventually_atTop.mpr ⟨M, fun n hn ↦ by
      rw [hNv n (by omega), hNv M (by omega)]⟩)
  have hc_lim : ∀ i : Fin d,
      limitGameValueAt ω (treeChild v i) = gameValueAt M ω (treeChild v i) :=
    fun i ↦ limitGameValueAt_eq_of_eventually_eq (eventually_atTop.mpr ⟨M, fun n hn ↦ by
      have hfi : fn i ≤ M := (Finset.le_sup (Finset.mem_univ i)).trans (by dsimp [M]; omega)
      rw [hfn i n (hfi.trans hn), hfn i M hfi]⟩)
  have hv_lt : v.length < 2 * M := by dsimp [M]; omega
  rw [hv_lim]
  simp_rw [hc_lim]
  split_ifs with heven
  · rw [gameValueAt_def]
    simp_rw [gameValueAt_def]
    exact horizonGameValue_even_eq_sup (by omega) (fun _ ↦ 0) ω hv_lt heven
  · have hodd : IsOddVertex v := not_isEvenVertex_iff.mp heven
    rw [gameValueAt_def]
    simp_rw [gameValueAt_def]
    exact horizonGameValue_odd_eq_inf (by omega) (fun _ ↦ 0) ω hv_lt hodd

/-- Distributional shift-invariance of `limitGameValueAt` at even vertices. -/
theorem identDistrib_limitGameValueAt_even {d : ℕ} (hd : 15 ≤ d) {u : TreeVertex d}
    (hu : IsEvenVertex u) :
    IdentDistrib (fun ω ↦ limitGameValueAt ω u) limitGameValue
      (cookieMeasure d) (cookieMeasure d) := by
  obtain ⟨j, hj⟩ := by simpa [isEvenVertex_iff, vertexHeight_def] using hu
  have hmp := measurePreserving_subtreeShift (d := d) u
  have hae : (fun ω : CookieSpace d ↦ limitGameValueAt ω u) =ᵐ[cookieMeasure d]
      fun ω ↦ limitGameValue (subtreeShift u ω) := by
    filter_upwards [ae_eventually_eq_gameValueAt_of_fifteen_le hd u,
      hmp.quasiMeasurePreserving.ae (ae_eventually_eq_gameValue_of_fifteen_le hd)] with ω h1 h2
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := h2
    let N : ℕ := max N₁ (N₂ + j)
    have h_l : limitGameValueAt ω u = gameValueAt N ω u :=
      limitGameValueAt_eq_of_eventually_eq (eventually_atTop.mpr ⟨N, fun n hn ↦ by
        rw [hN₁ n (by omega), hN₁ N (by omega)]⟩)
    have h_r : limitGameValue (subtreeShift u ω) = gameValue (N - j) (subtreeShift u ω) := by
      rw [limitGameValue_def]
      exact limitGameValueAt_eq_of_eventually_eq (eventually_atTop.mpr ⟨N - j, fun n hn ↦ by
        rw [← gameValue_def, hN₂ n (by omega), hN₂ (N - j) (by omega)]⟩)
    rw [h_l, h_r, gameValueAt_eq_gameValue_subtreeShift (j := j) ω (by omega)]
  have hid_shift : IdentDistrib (fun ω ↦ limitGameValue (subtreeShift u ω)) limitGameValue
      (cookieMeasure d) (cookieMeasure d) := by
    refine ⟨((measurable_limitGameValue d).comp hmp.measurable).aemeasurable,
      (measurable_limitGameValue d).aemeasurable, ?_⟩
    change Measure.map ((@limitGameValue d) ∘ subtreeShift u) (cookieMeasure d) =
      Measure.map (@limitGameValue d) (cookieMeasure d)
    rw [← Measure.map_map (measurable_limitGameValue d) hmp.measurable, hmp.map_eq]
  exact (IdentDistrib.of_ae_eq (measurable_limitGameValueAt u).aemeasurable hae).trans hid_shift

/-- The limiting root CDF $F_\infty(i) = \Pr(V_\infty \le i)$. -/
noncomputable def limitGameCdf (d : ℕ) : ℤ → ℝ :=
  intCdf (cookieMeasure d) (@limitGameValue d)

theorem limitGameCdf_def (d : ℕ) :
    limitGameCdf d = intCdf (cookieMeasure d) (@limitGameValue d) := by rfl

theorem isEvenIntCdf_limitGameCdf {d : ℕ} (hd : 15 ≤ d) :
    IsEvenIntCdf (limitGameCdf d) := by
  rw [limitGameCdf_def]
  refine isEvenIntCdf_intCdf (cookieMeasure d) (measurable_limitGameValue d).aemeasurable ?_
  filter_upwards [ae_forall_isCookieVal_edgeCookie d,
    ae_eventually_eq_gameValue_of_fifteen_le hd] with ω hω ⟨N, hN⟩
  have hlim : limitGameValue ω = gameValue N ω := by
    rw [limitGameValue_def]
    exact limitGameValueAt_eq_of_eventually_eq (eventually_atTop.mpr ⟨N, fun n hn ↦ by
      rw [← gameValue_def]; exact hN n hn⟩)
  rw [hlim, gameValue_def]
  exact (even_gameValueAt_iff (by omega) N hω (by simp [treeRoot_def])).mpr
    (by simp [treeRoot_def])

end Papers.arxiv_2605_11539
