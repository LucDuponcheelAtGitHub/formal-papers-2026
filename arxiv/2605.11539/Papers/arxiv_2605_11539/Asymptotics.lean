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

public import Papers.arxiv_2605_11539.AsymptoticsDefect
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Large-Degree Asymptotics for the Limiting Game Value

This module formalizes the second part of Section 4.4 and Theorem 1.5 (`thm:asymptotics`) of
Angel, Ray, and Spinka (`arXiv:2605.11539v1`) under standard Lean axioms: exact probabilities for
$|K_\infty| \in \{1, 2\}$, super-exponential tail bounds on $\Pr(|V_\infty| \ge 4)$, integrability
of $V_\infty$, and asymptotic expansions as $d \to \infty$ for $\Pr(V_\infty = 0)$,
$\Pr(V_\infty = -2)$, $\Pr(V_\infty = 2)$, and $\mathbb{E}[V_\infty]$.

## Main declarations

* `Papers.arxiv_2605_11539.prob_limitDefectRootComp_ncard_eq_one`,
  `prob_limitDefectRootComp_ncard_eq_two`: exact formulas for $\Pr(|K_\infty| \in \{1, 2\})$.
* `Papers.arxiv_2605_11539.prob_abs_limitGameValue_ge_four_le`,
  `prob_abs_limitGameValue_ge_four_superexp`, `integrable_limitGameValue`,
  `expectation_abs_limitGameValue_ge_four_isBigO`, `thm_asymptotics`: tail bounds, integrability,
  and Theorem 1.5 (`minmax_tree.tex`, lines 126–138 and 812–878).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology Asymptotics
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11539

/-! ### 1. Exact Probabilities for $|K_\infty| = 1$ and $|K_\infty| = 2$ -/

private lemma childCookie_eq_apply {d : ℕ} (ω : CookieSpace d) (v : TreeVertex d) (i : Fin d) :
    childCookie ω v i = ω ⟨treeChild v i, treeChild_ne_treeRoot v i⟩ := by
  rw [← edgeCookie_treeChild_eq_childCookie, edgeCookie_def,
    dite_eq_right (treeChild_ne_treeRoot v i)]

private lemma iIndepFun_cookieSpace_sigma' {d : ℕ} {ι : Type*} {κ : ι → Type*}
    (emb : (Σ i : ι, κ i) → NonRootTreeVertex d) (hemb : Function.Injective emb) :
    iIndepFun (fun (i : ι) (ω : CookieSpace d) (j : κ i) ↦ ω (emb ⟨i, j⟩))
      (cookieMeasure d) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦
    Measurable.of_eval fun j ↦ measurable_pi_apply (emb ⟨i, j⟩)]
  have h1 : (cookieMeasure d).map (fun (ω : CookieSpace d) (p : Σ i : ι, κ i) ↦ ω (emb p)) =
      Measure.infinitePi (fun _ : Σ i : ι, κ i ↦ cookieBaseMeasure) := by
    rw [cookieMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ ↦ cookieBaseMeasure) hemb
  have h2 : (cookieMeasure d).map (fun (ω : CookieSpace d) (i : ι) (j : κ i) ↦ ω (emb ⟨i, j⟩)) =
      Measure.infinitePi (fun i : ι ↦ Measure.infinitePi (fun _ : κ i ↦ cookieBaseMeasure)) := by
    change (cookieMeasure d).map
      ((⇑(MeasurableEquiv.piCurry fun (i : ι) (_ : κ i) ↦ ℤ)) ∘ fun ω p ↦ ω (emb p)) = _
    rw [← Measure.map_map (MeasurableEquiv.piCurry _).measurable
      (Measurable.of_eval fun p ↦ measurable_pi_apply _), h1]
    exact Measure.infinitePi_map_piCurry (μ := fun _ _ ↦ cookieBaseMeasure)
  rw [h2]; congr 1; funext i; rw [cookieMeasure_def]
  exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ ↦ cookieBaseMeasure)
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (hemb h)).2).symm

private def appendNonRoot' {d : ℕ} (v : TreeVertex d) (e : NonRootTreeVertex d) :
    NonRootTreeVertex d :=
  ⟨v ++ e.1, fun h ↦ e.2 ((List.append_eq_nil_iff.mp (h.trans (treeRoot_def d))).2.trans
    (treeRoot_def d).symm)⟩

private def graftSubtree {d : ℕ} (u : TreeVertex d) (η : CookieSpace d) : CookieSpace d :=
  fun e ↦ if h : u <+: e.1 ∧ u.length < e.1.length then
      η ⟨e.1.drop u.length, fun h0 ↦ by
        have hlen := congrArg List.length h0
        have hnil : (treeRoot d).length = 0 := by rw [treeRoot_def, List.length_nil]
        rw [List.length_drop, hnil] at hlen; omega⟩
    else 0

private lemma limitGameValueAt_eq_graft_subtreeShift {d : ℕ} (u : TreeVertex d)
    (ω : CookieSpace d) :
    limitGameValueAt ω u =
      limitGameValueAt (graftSubtree u (fun e ↦ ω (appendNonRoot' u e))) u := by
  have hgame : ∀ n : ℕ, gameValueAt n ω u =
      gameValueAt n (graftSubtree u (fun e ↦ ω (appendNonRoot' u e))) u := fun n ↦ by
    rw [gameValueAt_def, gameValueAt_def]
    refine horizonGameValue_congr_subtree (fun _ ↦ 0) fun w ⟨t, ht⟩ hne _ ↦ ?_
    subst ht
    have ht_ne : t ≠ [] := fun ht ↦ hne (by simp [ht])
    have hw_ne : u ++ t ≠ treeRoot d := fun h ↦
      ht_ne (List.append_eq_nil_iff.mp (h.trans (treeRoot_def d))).2
    rw [edgeCookie_def, edgeCookie_def, dite_eq_right hw_ne, dite_eq_right hw_ne]
    dsimp only [graftSubtree, appendNonRoot']
    rw [dite_eq_left ⟨List.prefix_append u t, by simp [List.length_pos_iff.mpr ht_ne]⟩]
    congr 1; exact Subtype.ext (by simp)
  rw [limitGameValueAt_def, limitGameValueAt_def]; simp_rw [hgame]

private lemma prob_edge_and_subtree_events {d : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (e : α → NonRootTreeVertex d) (he : Function.Injective e) (u : β → TreeVertex d)
    (hEU : ∀ a b, ¬(u b <+: (e a).1 ∧ (u b).length < (e a).1.length))
    (hUU : ∀ b₁ b₂, b₁ ≠ b₂ → ¬(u b₁ <+: u b₂))
    {z : ℤ} (hz : z = 1 ∨ z = -1) (Au : β → Set ℤ)
    (hU : ∀ b, (cookieMeasure d).real {ω | limitGameValueAt ω (u b) ∈ Au b} =
      1 - limitDefectProb d) :
    (cookieMeasure d).real {ω | (∀ a, ω (e a) = z) ∧ (∀ b, limitGameValueAt ω (u b) ∈ Au b)} =
      (2 : ℝ)⁻¹ ^ Fintype.card α * (1 - limitDefectProb d) ^ Fintype.card β := by
  let κ : α ⊕ β → Type := Sum.elim (fun _ ↦ Unit) (fun _ ↦ NonRootTreeVertex d)
  let emb : (Σ x : α ⊕ β, κ x) → NonRootTreeVertex d
    | ⟨Sum.inl a, ()⟩ => e a
    | ⟨Sum.inr b, w⟩ => appendNonRoot' (u b) w
  have hemb : Function.Injective emb := by
    have hnot : ∀ a b (w : NonRootTreeVertex d), (e a).1 ≠ u b ++ w.1 := fun a b w hv ↦
      hEU a b ⟨⟨w.1, hv.symm⟩, by
        have hpos : 0 < w.1.length :=
          List.length_pos_iff.mpr fun h0 ↦ w.2 (h0.trans (treeRoot_def d).symm)
        rw [hv, List.length_append]; omega⟩
    rintro ⟨a₁ | b₁, x₁⟩ ⟨a₂ | b₂, x₂⟩ h
    · cases x₁; cases x₂; exact Sigma.ext (congrArg Sum.inl (he h)) HEq.rfl
    · exact (hnot a₁ b₂ x₂ (congrArg Subtype.val h)).elim
    · exact (hnot a₂ b₁ x₁ (congrArg Subtype.val h).symm).elim
    · have hv : u b₁ ++ x₁.1 = u b₂ ++ x₂.1 := congrArg Subtype.val h
      have hb : b₁ = b₂ := by_contra fun hne ↦ by
        rcases List.append_eq_append_iff.mp hv with ⟨a, ha, _⟩ | ⟨a, ha, _⟩
        · exact hUU b₁ b₂ hne ⟨a, ha.symm⟩
        · exact hUU b₂ b₁ (Ne.symm hne) ⟨a, ha.symm⟩
      subst hb; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (List.append_cancel_left hv)))
  let g : (x : α ⊕ β) → (κ x → ℤ) → ℤ
    | Sum.inl _ => fun f ↦ f ()
    | Sum.inr b => fun f ↦ limitGameValueAt (graftSubtree (u b) f) (u b)
  have hind := (iIndepFun_cookieSpace_sigma' emb hemb).comp g fun x ↦ match x with
    | Sum.inl _ => measurable_pi_apply ()
    | Sum.inr _ => (measurable_limitGameValueAt _).comp (Measurable.of_eval fun _ ↦ by
        dsimp only [graftSubtree]; split_ifs
        · exact measurable_pi_apply _
        · exact measurable_const)
  have hX_inr : ∀ (b : β) (ω : CookieSpace d),
      (g (Sum.inr b) ∘ fun ω j ↦ ω (emb ⟨Sum.inr b, j⟩)) ω = limitGameValueAt ω (u b) := fun b ω ↦
    (limitGameValueAt_eq_graft_subtreeShift (u b) ω).symm
  rw [show {ω : CookieSpace d | (∀ a, ω (e a) = z) ∧ (∀ b, limitGameValueAt ω (u b) ∈ Au b)} =
        ⋂ x ∈ (Finset.univ : Finset (α ⊕ β)),
          (g x ∘ fun ω j ↦ ω (emb ⟨x, j⟩)) ⁻¹' Sum.elim (fun _ ↦ {z}) Au x by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_imp_iff, Set.mem_preimage]
      exact ⟨fun ⟨h1, h2⟩ x ↦ match x with
          | Sum.inl a => h1 a
          | Sum.inr b => by rw [hX_inr]; exact h2 b,
        fun hall ↦ ⟨fun a ↦ hall (Sum.inl a),
          fun b ↦ by have h := hall (Sum.inr b); rwa [hX_inr] at h⟩⟩,
    measureReal_def, hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := Sum.elim (fun _ ↦ {z}) Au) (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_prod, Fintype.prod_sum_type]
  congr 1
  · rw [Finset.prod_congr rfl fun a _ ↦ ?_, Finset.prod_const, Finset.card_univ]
    change ((cookieMeasure d) ((fun ω : CookieSpace d ↦ ω (e a)) ⁻¹' {z})).toReal = (2 : ℝ)⁻¹
    rw [← Measure.map_apply (measurable_pi_apply (e a)) (measurableSet_singleton z),
      (hasLaw_cookie d (e a)).map_eq]
    rcases hz with rfl | rfl
    · rw [cookieBaseMeasure_singleton_one]; norm_num
    · rw [cookieBaseMeasure_singleton_neg_one]; norm_num
  · rw [Finset.prod_congr rfl fun b _ ↦ ?_, Finset.prod_const, Finset.card_univ]
    rw [← hU b, measureReal_def]; congr 2; ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sum.elim_inr, hX_inr b ω]

private lemma prob_limitGameValue_eq_zero (d : ℕ) :
    (cookieMeasure d).real {ω | limitGameValue ω = 0} = 1 - limitDefectProb d := by
  rw [show {ω : CookieSpace d | limitGameValue ω = 0} =
      {ω : CookieSpace d | limitGameValue ω ≠ 0}ᶜ by ext ω; simp, limitDefectProb_def]
  exact probReal_compl_eq_one_sub (measurable_limitGameValue d (measurableSet_singleton 0)).compl

private lemma prob_limitGameValueAt_even_eq_zero {d : ℕ} (hd : 15 ≤ d) {u : TreeVertex d}
    (hu : IsEvenVertex u) :
    (cookieMeasure d).real {ω | limitGameValueAt ω u = 0} = 1 - limitDefectProb d := by
  rw [← prob_limitGameValue_eq_zero d, measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal <| (identDistrib_limitGameValueAt_even hd hu).measure_mem_eq
    (measurableSet_singleton 0)

private lemma prob_limitGameValueAt_child_eq_neg_one {d : ℕ} (hd : 15 ≤ d) (i : Fin d) :
    (cookieMeasure d).real {ω | limitGameValueAt ω (treeChild (treeRoot d) i) = -1} =
      1 - limitDefectProb d := by
  rw [← prob_limitGameValue_eq_zero d,
    show {ω : CookieSpace d | limitGameValueAt ω (treeChild (treeRoot d) i) = -1} =
      (fun ω ↦ -limitGameValueAt ω (treeChild (treeRoot d) i) - 1) ⁻¹' {0} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]; omega,
    measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal <|
    (identDistrib_limitGameValue_neg_child_sub_one hd i).symm.measure_mem_eq
      (measurableSet_singleton 0)

private def limitOneEvent (d : ℕ) : Set (CookieSpace d) :=
  {ω | (∀ i : Fin d, childCookie ω (treeRoot d) i = -1) ∧
    (∀ i : Fin d, limitGameValueAt ω (treeChild (treeRoot d) i) = -1)}

private def limitTwoEvent (d : ℕ) (i : Fin d) : Set (CookieSpace d) :=
  {ω | childCookie ω (treeRoot d) i = 1 ∧
    (∀ j : Fin d, childCookie ω (treeChild (treeRoot d) i) j = 1) ∧
    (∀ i' : Fin d, i' ≠ i → limitGameValueAt ω (treeChild (treeRoot d) i') = -1) ∧
    (∀ j : Fin d, limitGameValueAt ω (treeChild (treeChild (treeRoot d) i) j) = 0)}

private lemma measurableSet_limitOneEvent (d : ℕ) : MeasurableSet (limitOneEvent d) := by
  rw [show limitOneEvent d = (⋂ i : Fin d, (fun ω ↦ childCookie ω (treeRoot d) i) ⁻¹' {-1}) ∩
      (⋂ i : Fin d, (fun ω ↦ limitGameValueAt ω (treeChild (treeRoot d) i)) ⁻¹' {-1}) by
    ext ω; simp [limitOneEvent]]
  exact (MeasurableSet.iInter fun i ↦ measurable_childCookie _ i (measurableSet_singleton _)).inter
    (MeasurableSet.iInter fun _ ↦ measurable_limitGameValueAt _ (measurableSet_singleton _))

private lemma measurableSet_limitTwoEvent {d : ℕ} (i : Fin d) :
    MeasurableSet (limitTwoEvent d i) := by
  rw [show limitTwoEvent d i = ((fun ω ↦ childCookie ω (treeRoot d) i) ⁻¹' {1}) ∩
      (⋂ j : Fin d, (fun ω ↦ childCookie ω (treeChild (treeRoot d) i) j) ⁻¹' {1}) ∩
      (⋂ i' : {i' : Fin d // i' ≠ i},
        (fun ω ↦ limitGameValueAt ω (treeChild (treeRoot d) i'.1)) ⁻¹' {-1}) ∩
      (⋂ j : Fin d, (fun ω ↦ limitGameValueAt ω (treeChild (treeChild (treeRoot d) i) j)) ⁻¹' {0})
    by ext ω; simp [limitTwoEvent, and_assoc]]
  exact (((measurable_childCookie _ i (measurableSet_singleton _)).inter
    (MeasurableSet.iInter fun j ↦ measurable_childCookie _ j (measurableSet_singleton _))).inter
    (MeasurableSet.iInter fun _ ↦ measurable_limitGameValueAt _ (measurableSet_singleton _))).inter
    (MeasurableSet.iInter fun _ ↦ measurable_limitGameValueAt _ (measurableSet_singleton _))

private lemma goodLimit_eq_zero_iff_ncard_zero {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) : limitGameValue ω = 0 ↔ (limitDefectRootComp ω).ncard = 0 := by
  rw [Set.ncard_eq_zero (goodLimit_finite_limitDefectRootComp hω)]
  obtain ⟨r, hr⟩ := (goodLimit_even_iff hd hω (treeRoot d)).mpr (isEvenVertex_treeRoot d)
  rw [← limitGameValue_def] at hr
  refine ⟨fun h0 ↦ Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have := mem_limitDefectRootComp_iff.mp hv (treeRoot d) (by simp [treeRoot_def])
      rw [mem_limitDefectSet_iff, ← limitGameValue_def] at this; omega,
    fun hemp ↦ by_contra fun hne ↦ by
      have hmem := treeRoot_mem_limitDefectRootComp_iff.mpr (by
        rw [mem_limitDefectSet_iff, ← limitGameValue_def ω]; omega)
      rw [hemp] at hmem; exact hmem⟩

private lemma goodLimit_val_of_limitOneEvent {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) (h1 : ω ∈ limitOneEvent d) : limitGameValue ω = -2 := by
  rw [limitGameValue_def, goodLimit_minmax_even hd hω (isEvenVertex_treeRoot d)]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [h1.1 i, h1.2 i]; norm_num) ?_
  have hle := Finset.le_sup' (f := fun j ↦ childCookie ω (treeRoot d) j +
    limitGameValueAt ω (treeChild (treeRoot d) j)) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
  rw [h1.1 ⟨0, hd⟩, h1.2 ⟨0, hd⟩] at hle; omega

private lemma goodLimit_ncard_eq_one_iff {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) : (limitDefectRootComp ω).ncard = 1 ↔ ω ∈ limitOneEvent d := by
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨v₀, hv₀⟩ := Set.ncard_eq_one.mp h1
    have hroot : treeRoot d ∈ limitDefectRootComp ω := treeRoot_mem_limitDefectRootComp_iff.mpr
      (mem_limitDefectRootComp_iff.mp (hv₀ ▸ Set.mem_singleton v₀) (treeRoot d)
        (by simp [treeRoot_def]))
    cases (Set.mem_singleton_iff.mp (hv₀ ▸ hroot)).symm
    have hnot : ∀ i : Fin d, treeChild (treeRoot d) i ∉ limitDefectSet ω := fun i hc ↦
      treeChild_ne_treeRoot (treeRoot d) i
        (Set.mem_singleton_iff.mp (hv₀ ▸ treeChild_mem_limitDefectRootComp hroot hc))
    have hneg : treeRoot d ∈ limitNegDefectSet ω :=
      (mem_limitDefectSet_iff.mp
        (mem_limitDefectRootComp_iff.mp hroot (treeRoot d) List.prefix_rfl)).elim
        (fun hp ↦
          let ⟨i, hi⟩ := goodLimit_boundary_pos_even hd hω (mem_limitPosDefectSet_iff.mpr hp)
            (isEvenVertex_treeRoot d)
          (hnot i (mem_limitDefectSet_iff.mpr (Or.inl (mem_limitPosDefectSet_iff.mp hi)))).elim)
        mem_limitNegDefectSet_iff.mpr
    exact ⟨fun i ↦ (goodLimit_boundary_neg_even hd hω hneg (isEvenVertex_treeRoot d) i
        (fun h ↦ hnot i (mem_limitDefectSet_iff.mpr
          (Or.inr (mem_limitNegDefectSet_iff.mp h))))).2,
      fun i ↦ goodLimit_val_eq_neg_one_of_not_defect hd hω
        (isOddVertex_treeChild_iff.mpr (isEvenVertex_treeRoot d)) (hnot i)⟩
  · have hval := goodLimit_val_of_limitOneEvent hd hω h1
    rw [show limitDefectRootComp ω = {treeRoot d} by
      ext v; simp only [Set.mem_singleton_iff]
      refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ treeRoot_mem_limitDefectRootComp_iff.mpr
        (by rw [mem_limitDefectSet_iff, ← limitGameValue_def, hval]; omega)⟩
      cases v with
      | nil => exact (treeRoot_def d).symm
      | cons i t =>
        have hc := mem_limitDefectRootComp_iff.mp hv (treeChild (treeRoot d) i)
          ⟨t, by simp [treeChild_def, treeRoot_def]⟩
        rw [mem_limitDefectSet_iff, h1.2 i] at hc; omega, Set.ncard_singleton]

/-- Exact probability of $|K_\infty| = 1$:
$\Pr(|K_\infty| = 1) = 2^{-d}(1 - p)^d$ for $d \ge 15$. -/
theorem prob_limitDefectRootComp_ncard_eq_one {d : ℕ} (hd : 15 ≤ d) :
    (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 1} =
      (2 : ℝ)⁻¹ ^ d * (1 - limitDefectProb d) ^ d := by
  rw [measureReal_congr_ae (by
    filter_upwards [ae_goodLimit hd] with ω hω
    exact goodLimit_ncard_eq_one_iff (by omega) hω),
    show limitOneEvent d = {ω | (∀ i : Fin d, ω ⟨treeChild (treeRoot d) i,
        treeChild_ne_treeRoot _ i⟩ = -1) ∧
      (∀ i : Fin d, limitGameValueAt ω (treeChild (treeRoot d) i) ∈ ({-1} : Set ℤ))} by
      ext ω; simp [limitOneEvent, childCookie_eq_apply],
    prob_edge_and_subtree_events (fun i : Fin d ↦ ⟨treeChild (treeRoot d) i,
        treeChild_ne_treeRoot _ i⟩)
      (fun _ _ h ↦ treeChild_injective (treeRoot d) (congrArg Subtype.val h))
      (fun i : Fin d ↦ treeChild (treeRoot d) i)
      (fun _ _ ⟨_, hlt⟩ ↦ by simp [treeChild_def, treeRoot_def] at hlt)
      (fun _ _ hne hp ↦ hne (treeChild_injective _
        (hp.eq_of_length (by simp [treeChild_def, treeRoot_def]))))
      (Or.inr rfl) (fun _ ↦ {-1}) (prob_limitGameValueAt_child_eq_neg_one hd),
    Fintype.card_fin]

private lemma goodLimit_vals_of_limitTwoEvent {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) {i : Fin d} (h2 : ω ∈ limitTwoEvent d i) :
    limitGameValueAt ω (treeChild (treeRoot d) i) = 1 ∧ limitGameValue ω = 2 := by
  have hu : limitGameValueAt ω (treeChild (treeRoot d) i) = 1 := by
    rw [goodLimit_minmax_odd hd hω (isOddVertex_treeChild_iff.mpr (isEvenVertex_treeRoot d))]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun j _ ↦ by rw [h2.2.1 j, h2.2.2.2 j]; norm_num)
    have hle := Finset.inf'_le (f := fun j ↦ childCookie ω (treeChild (treeRoot d) i) j +
      limitGameValueAt ω (treeChild (treeChild (treeRoot d) i) j))
      (Finset.mem_univ (⟨0, hd⟩ : Fin d))
    rw [h2.2.1 ⟨0, hd⟩, h2.2.2.2 ⟨0, hd⟩] at hle; omega
  refine ⟨hu, ?_⟩
  rw [limitGameValue_def, goodLimit_minmax_even hd hω (isEvenVertex_treeRoot d)]
  refine le_antisymm (Finset.sup'_le _ _ fun i' _ ↦ ?_) ?_
  · rcases eq_or_ne i' i with rfl | hne
    · rw [h2.1, hu]; norm_num
    · have := h2.2.2.1 i' hne
      rcases goodLimit_childCookie_bounds hω (treeRoot d) i' with _ | _ <;> omega
  · have hle := Finset.le_sup' (f := fun j ↦ childCookie ω (treeRoot d) j +
      limitGameValueAt ω (treeChild (treeRoot d) j)) (Finset.mem_univ i)
    rw [h2.1, hu] at hle; omega

private lemma goodLimit_eq_pair_iff {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d} (hω : GoodLimit ω)
    (i : Fin d) :
    limitDefectRootComp ω = {treeRoot d, treeChild (treeRoot d) i} ↔ ω ∈ limitTwoEvent d i := by
  let ρ : TreeVertex d := treeRoot d
  let u : TreeVertex d := treeChild ρ i
  refine ⟨fun heq ↦ ?_, fun h2 ↦ ?_⟩
  · have hρ_K : ρ ∈ limitDefectRootComp ω := heq ▸ Set.mem_insert ρ {u}
    have hu_K : u ∈ limitDefectRootComp ω := heq ▸ Set.mem_insert_of_mem ρ (Set.mem_singleton u)
    have hother_not : ∀ i' : Fin d, i' ≠ i → treeChild ρ i' ∉ limitDefectSet ω := fun i' hi' hc ↦
      (heq ▸ treeChild_mem_limitDefectRootComp hρ_K hc).elim (treeChild_ne_treeRoot ρ i')
        (fun h1 ↦ hi' (treeChild_injective ρ h1))
    have hother_val : ∀ i' : Fin d, i' ≠ i → limitGameValueAt ω (treeChild ρ i') = -1 :=
      fun i' hi' ↦ goodLimit_val_eq_neg_one_of_not_defect hd hω
        (isOddVertex_treeChild_iff.mpr (isEvenVertex_treeRoot d)) (hother_not i' hi')
    have hgc_not : ∀ j : Fin d, treeChild u j ∉ limitDefectSet ω := fun j hc ↦
      (heq ▸ treeChild_mem_limitDefectRootComp hu_K hc).elim (treeChild_ne_treeRoot u j) fun h1 ↦ by
        have := congrArg List.length h1; simp [u, treeChild_def, ρ, treeRoot_def] at this
    have hgc_val : ∀ j : Fin d, limitGameValueAt ω (treeChild u j) = 0 := fun j ↦
      goodLimit_val_eq_zero_of_not_defect hd hω
        (isEvenVertex_treeChild_iff.mpr (isOddVertex_treeChild_iff.mpr (isEvenVertex_treeRoot d)))
        (hgc_not j)
    have hu_odd : IsOddVertex u := isOddVertex_treeChild_iff.mpr (isEvenVertex_treeRoot d)
    have hu_pos : u ∈ limitPosDefectSet ω :=
      (mem_limitDefectSet_iff.mp
        (mem_limitDefectRootComp_iff.mp hu_K u List.prefix_rfl)).elim
        mem_limitPosDefectSet_iff.mpr fun hneg ↦
        let ⟨j, hj⟩ := goodLimit_boundary_neg_odd hd hω
          (mem_limitNegDefectSet_iff.mpr hneg) hu_odd
        (hgc_not j (mem_limitDefectSet_iff.mpr
          (Or.inr (mem_limitNegDefectSet_iff.mp hj)))).elim
    have hucook : ∀ j : Fin d, childCookie ω u j = 1 := fun j ↦
      (goodLimit_boundary_pos_odd hd hω hu_pos hu_odd j
        (fun h ↦ hgc_not j (mem_limitDefectSet_iff.mpr
          (Or.inl (mem_limitPosDefectSet_iff.mp h))))).2
    have hu_le1 : limitGameValueAt ω u ≤ 1 := by
      have hle := Finset.inf'_le (f := fun j ↦ childCookie ω u j +
        limitGameValueAt ω (treeChild u j)) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
      rw [← goodLimit_minmax_odd hd hω hu_odd, hucook ⟨0, hd⟩, hgc_val ⟨0, hd⟩] at hle; omega
    have hρ_ge2 : 2 ≤ limitGameValueAt ω ρ := by
      have hρ_pos : ρ ∈ limitPosDefectSet ω :=
        (mem_limitDefectSet_iff.mp
          (mem_limitDefectRootComp_iff.mp hρ_K ρ List.prefix_rfl)).elim
          mem_limitPosDefectSet_iff.mpr fun hneg ↦ by
          have : 0 < limitGameValueAt ω (treeChild ρ i) := mem_limitPosDefectSet_iff.mp hu_pos
          have := (goodLimit_boundary_neg_even hd hω (mem_limitNegDefectSet_iff.mpr hneg)
            (isEvenVertex_treeRoot d) i (by rw [mem_limitNegDefectSet_iff]; omega)).1
          omega
      obtain ⟨r, hr⟩ := (goodLimit_even_iff hd hω ρ).mpr (isEvenVertex_treeRoot d)
      have : 0 < limitGameValueAt ω ρ := mem_limitPosDefectSet_iff.mp hρ_pos; omega
    have hρcook : childCookie ω ρ i = 1 := by
      obtain ⟨i', _, hi'⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun j : Fin d ↦ childCookie ω ρ j + limitGameValueAt ω (treeChild ρ j))
      have hρeq : limitGameValueAt ω ρ =
          childCookie ω ρ i' + limitGameValueAt ω (treeChild ρ i') :=
        (goodLimit_minmax_even hd hω (isEvenVertex_treeRoot d)).trans hi'
      rcases eq_or_ne i' i with rfl | hne
      · have : limitGameValueAt ω (treeChild ρ i') ≤ 1 := hu_le1
        rcases goodLimit_childCookie_bounds hω ρ i' with h1 | _
        · exact h1
        · omega
      · have := hother_val i' hne
        rcases goodLimit_childCookie_bounds hω ρ i' with _ | _ <;> omega
    exact ⟨hρcook, hucook, hother_val, hgc_val⟩
  · obtain ⟨hu_val, hρ_val⟩ := goodLimit_vals_of_limitTwoEvent hd hω h2
    have hρ_K : ρ ∈ limitDefectRootComp ω := treeRoot_mem_limitDefectRootComp_iff.mpr
      (by rw [mem_limitDefectSet_iff, ← limitGameValue_def, hρ_val]; omega)
    ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (· ▸ hρ_K) (· ▸ treeChild_mem_limitDefectRootComp hρ_K
      (by rw [mem_limitDefectSet_iff, hu_val]; omega))⟩
    cases v with
    | nil => exact Or.inl (treeRoot_def d).symm
    | cons i₁ t =>
      have hi₁_eq : i₁ = i := by_contra fun hne ↦ by
        have hc := mem_limitDefectRootComp_iff.mp hv (treeChild ρ i₁)
          ⟨t, by simp [treeChild_def, ρ, treeRoot_def]⟩
        rw [mem_limitDefectSet_iff, h2.2.2.1 i₁ hne] at hc; omega
      cases hi₁_eq; cases t with
      | nil => exact Or.inr (by simp [treeChild_def, treeRoot_def])
      | cons j t' =>
        have hc := mem_limitDefectRootComp_iff.mp hv (treeChild u j)
          ⟨t', by simp [u, treeChild_def, ρ, treeRoot_def]⟩
        rw [mem_limitDefectSet_iff, h2.2.2.2 j] at hc; omega

private lemma goodLimit_ncard_eq_two_iff {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) :
    (limitDefectRootComp ω).ncard = 2 ↔ ∃ i : Fin d, ω ∈ limitTwoEvent d i := by
  refine ⟨fun h2 ↦ ?_, fun ⟨i, hi⟩ ↦ by
    rw [(goodLimit_eq_pair_iff hd hω i).mpr hi]
    exact Set.ncard_pair (treeChild_ne_treeRoot (treeRoot d) i).symm⟩
  obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp h2
  have hroot : treeRoot d ∈ limitDefectRootComp ω := treeRoot_mem_limitDefectRootComp_iff.mpr
    (mem_limitDefectRootComp_iff.mp (hset ▸ Set.mem_insert x {y}) (treeRoot d)
      (by simp [treeRoot_def]))
  obtain ⟨u, hu_ne, hu_eq⟩ : ∃ u, u ≠ treeRoot d ∧ limitDefectRootComp ω = {treeRoot d, u} :=
    (hset ▸ hroot).elim (fun h ↦ ⟨y, h ▸ hxy.symm, h ▸ hset⟩)
      (fun h ↦ ⟨x, h ▸ hxy, by rw [hset, Set.pair_comm, h]⟩)
  obtain ⟨i, hi⟩ := exists_treeChild_treeParent hu_ne
  have hp_eq : treeParent u = treeRoot d :=
    (hu_eq ▸ (show treeParent u ∈ limitDefectRootComp ω from
      mem_limitDefectRootComp_iff.mpr fun w hw ↦
        mem_limitDefectRootComp_iff.mp (hu_eq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton u)) w
          (hw.trans ⟨[i], by simpa [treeChild_def] using hi.symm⟩))).elim id fun h1 ↦ by
    have hlen := vertexHeight_treeParent hu_ne; rw [h1] at hlen
    have := Nat.pos_of_ne_zero (mt eq_treeRoot_iff_vertexHeight_eq_zero.mpr hu_ne); omega
  exact ⟨i, (goodLimit_eq_pair_iff hd hω i).mp ((by rw [hi, hp_eq] : u = _) ▸ hu_eq)⟩

private lemma prob_limitTwoEvent {d : ℕ} (hd : 15 ≤ d) (i : Fin d) :
    (cookieMeasure d).real (limitTwoEvent d i) =
      (2 : ℝ)⁻¹ ^ (d + 1) * (1 - limitDefectProb d) ^ (2 * d - 1) := by
  let ρ : TreeVertex d := treeRoot d
  let u : TreeVertex d := treeChild ρ i
  let e : Unit ⊕ Fin d → NonRootTreeVertex d := Sum.elim (fun _ ↦ ⟨u, treeChild_ne_treeRoot ρ i⟩)
    (fun j ↦ ⟨treeChild u j, treeChild_ne_treeRoot u j⟩)
  let v : {i' : Fin d // i' ≠ i} ⊕ Fin d → TreeVertex d :=
    Sum.elim (fun i' ↦ treeChild ρ i'.1) (fun j ↦ treeChild u j)
  let Au : {i' : Fin d // i' ≠ i} ⊕ Fin d → Set ℤ := Sum.elim (fun _ ↦ {-1}) (fun _ ↦ {0})
  have hpref12 : ∀ {i' j : Fin d}, i' ≠ i → ¬(treeChild ρ i' <+: treeChild u j) :=
    fun hi' ⟨_, ht⟩ ↦ by
      simp only [u, ρ, treeChild_def, treeRoot_def, List.nil_append, List.cons_append,
        List.cons.injEq] at ht
      exact hi' ht.1
  have he : Function.Injective e := by
    rintro (_ | j₁) (_ | j₂) h <;> first
      | rfl | exact congrArg Sum.inr (treeChild_injective u (congrArg Subtype.val h))
      | (have := congrArg (fun x : NonRootTreeVertex d ↦ x.1.length) h
         simp [e, u, ρ, treeChild_def, treeRoot_def] at this)
  have hEU : ∀ a b, ¬(v b <+: (e a).1 ∧ (v b).length < (e a).1.length) := by
    rintro (_ | j₁) (⟨i', hi'⟩ | j₂) ⟨hp, hlt⟩
    all_goals first | exact hpref12 hi' hp | simp [e, v, u, ρ, treeChild_def] at hlt
  have hUU : ∀ b₁ b₂, b₁ ≠ b₂ → ¬(v b₁ <+: v b₂) := by
    rintro (⟨i₁, hi₁⟩ | j₁) (⟨i₂, _⟩ | j₂) hne hp
    · exact hne (congrArg Sum.inl (Subtype.ext (treeChild_injective ρ
        (hp.eq_of_length (by simp [v, ρ, treeChild_def])))))
    · exact hpref12 hi₁ hp
    · have := hp.length_le; simp [v, u, ρ, treeChild_def] at this
    · exact hne (congrArg Sum.inr (treeChild_injective u
        (hp.eq_of_length (by simp [v, u, ρ, treeChild_def]))))
  rw [show limitTwoEvent d i = {ω | (∀ a, ω (e a) = 1) ∧ (∀ b, limitGameValueAt ω (v b) ∈ Au b)} by
      ext ω; simp [limitTwoEvent, e, v, Au, u, ρ, Sum.forall, childCookie_eq_apply, and_assoc],
    prob_edge_and_subtree_events e he v hEU hUU (Or.inl rfl) Au (fun b ↦ match b with
      | Sum.inl i' => prob_limitGameValueAt_child_eq_neg_one hd i'.1
      | Sum.inr j => prob_limitGameValueAt_even_eq_zero hd
          ((isEvenVertex_treeChild_iff (i := j)).mpr
            (isOddVertex_treeChild_iff.mpr (isEvenVertex_treeRoot d)))),
    show Fintype.card (Unit ⊕ Fin d) = d + 1 by simp [add_comm],
    show Fintype.card ({i' : Fin d // i' ≠ i} ⊕ Fin d) = 2 * d - 1 by
      rw [Fintype.card_sum, Fintype.card_subtype, Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega]

/-- Exact probability of $|K_\infty| = 2$:
$\Pr(|K_\infty| = 2) = d 2^{-d-1}(1 - p)^{2d-1}$ for $d \ge 15$. -/
theorem prob_limitDefectRootComp_ncard_eq_two {d : ℕ} (hd : 15 ≤ d) :
    (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 2} =
      (d : ℝ) * (2 : ℝ)⁻¹ ^ (d + 1) * (1 - limitDefectProb d) ^ (2 * d - 1) := by
  let E : Fin d → Set (CookieSpace d) := fun i ↦
    limitTwoEvent d i ∩ {ω | limitGameValueAt ω (treeChild (treeRoot d) i) = 1}
  have hE_disj : Pairwise (Disjoint on E) := fun _ i₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    have := h1.1.2.2.1 i₂ hne.symm; have : limitGameValueAt ω _ = 1 := h2.2; omega
  rw [measureReal_congr_ae (show {ω | (limitDefectRootComp ω).ncard = 2} =ᵐ[cookieMeasure d]
        ⋃ i ∈ (Finset.univ : Finset (Fin d)), E i by
      filter_upwards [ae_goodLimit hd] with ω hω
      rw [goodLimit_ncard_eq_two_iff (by omega) hω]
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and, E, Set.mem_inter_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi, (goodLimit_vals_of_limitTwoEvent (by omega) hω hi).1⟩,
        fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩⟩),
    measureReal_biUnion_finset (fun _ _ _ _ hij ↦ hE_disj hij) fun i _ ↦
      (measurableSet_limitTwoEvent i).inter
        (measurable_limitGameValueAt _ (measurableSet_singleton 1)),
    Finset.sum_congr rfl fun i _ ↦ by
      rw [measureReal_congr_ae (show E i =ᵐ[cookieMeasure d] limitTwoEvent d i by
          filter_upwards [ae_goodLimit hd] with ω hω
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,
            (goodLimit_vals_of_limitTwoEvent (by omega) hω h).1⟩⟩), prob_limitTwoEvent hd i]]
  simp [mul_assoc]

private lemma limitDefectProb_decomp {d : ℕ} (hd : 15 ≤ d) :
    limitDefectProb d =
      (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 1} +
      (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 2} +
      (cookieMeasure d).real {ω | 3 ≤ (limitDefectRootComp ω).ncard} ∧
    ((cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 1} ≤
        (cookieMeasure d).real {ω | limitGameValue ω = -2} ∧
      (cookieMeasure d).real {ω | limitGameValue ω = -2} ≤
        (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 1} +
        (cookieMeasure d).real {ω | 3 ≤ (limitDefectRootComp ω).ncard}) ∧
    ((cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 2} ≤
        (cookieMeasure d).real {ω | limitGameValue ω = 2} ∧
      (cookieMeasure d).real {ω | limitGameValue ω = 2} ≤
        (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 2} +
        (cookieMeasure d).real {ω | 3 ≤ (limitDefectRootComp ω).ncard}) := by
  let E₁ : Set (CookieSpace d) := limitOneEvent d ∩ {ω | limitGameValue ω = -2}
  let E₂ : Set (CookieSpace d) := ⋃ i : Fin d, (limitTwoEvent d i ∩ {ω | limitGameValue ω = 2})
  let E₃ : Set (CookieSpace d) := {ω | limitGameValue ω ≠ 0} \ (E₁ ∪ E₂)
  have hE₂_m : MeasurableSet E₂ := MeasurableSet.iUnion fun i ↦
    (measurableSet_limitTwoEvent i).inter (measurable_limitGameValue d (measurableSet_singleton 2))
  have hE₃_m : MeasurableSet E₃ :=
    (measurable_limitGameValue d (measurableSet_singleton 0)).compl.diff
      (((measurableSet_limitOneEvent d).inter
        (measurable_limitGameValue d (measurableSet_singleton (-2)))).union hE₂_m)
  have hE₂_v : ∀ {ω}, ω ∈ E₂ → limitGameValue ω = 2 := fun h ↦
    let ⟨_, _, hv⟩ := Set.mem_iUnion.mp h; hv
  have h12_disj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    have : limitGameValue _ = -2 := h1.2; have := hE₂_v h2; omega
  have h12_sub : E₁ ∪ E₂ ⊆ {ω | limitGameValue ω ≠ 0} := fun _ h ↦ h.elim
    (fun h1 ↦ by have : limitGameValue _ = -2 := h1.2; change limitGameValue _ ≠ 0; omega)
    (fun h2 ↦ by have := hE₂_v h2; change limitGameValue _ ≠ 0; omega)
  have hE1_iff : ∀ {ω}, GoodLimit ω → ((limitDefectRootComp ω).ncard = 1 ↔ ω ∈ E₁) := fun hω ↦
    ⟨fun h ↦ let h1 := (goodLimit_ncard_eq_one_iff (by omega) hω).mp h
      ⟨h1, goodLimit_val_of_limitOneEvent (by omega) hω h1⟩,
      fun h ↦ (goodLimit_ncard_eq_one_iff (by omega) hω).mpr h.1⟩
  have hE2_iff : ∀ {ω}, GoodLimit ω → ((limitDefectRootComp ω).ncard = 2 ↔ ω ∈ E₂) := fun hω ↦ by
    rw [goodLimit_ncard_eq_two_iff (by omega) hω]; simp only [E₂, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi, (goodLimit_vals_of_limitTwoEvent (by omega) hω hi).2⟩,
      fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩⟩
  rw [limitDefectProb_def,
    measureReal_congr_ae (show {ω | (limitDefectRootComp ω).ncard = 1} =ᵐ[cookieMeasure d] E₁ by
      filter_upwards [ae_goodLimit hd] with ω hω using hE1_iff hω),
    measureReal_congr_ae (show {ω | (limitDefectRootComp ω).ncard = 2} =ᵐ[cookieMeasure d] E₂ by
      filter_upwards [ae_goodLimit hd] with ω hω using hE2_iff hω),
    measureReal_congr_ae (show {ω | 3 ≤ (limitDefectRootComp ω).ncard} =ᵐ[cookieMeasure d] E₃ by
      filter_upwards [ae_goodLimit hd] with ω hω
      have h0 := goodLimit_eq_zero_iff_ncard_zero (by omega) hω
      have h1 := hE1_iff hω; have h2 := hE2_iff hω
      exact ⟨fun hge3 ↦ ⟨fun hz ↦ by have := h0.mp hz; omega, fun h12 ↦
          h12.elim (fun h ↦ by have := h1.mpr h; omega) (fun h ↦ by have := h2.mpr h; omega)⟩,
        fun ⟨hne0, hnot⟩ ↦ by_contra fun hlt ↦ by
          have : (limitDefectRootComp ω).ncard ≠ 0 := fun hz ↦ hne0 (h0.mpr hz)
          have : (limitDefectRootComp ω).ncard ≠ 1 := fun he1 ↦ hnot (Or.inl (h1.mp he1))
          have : (limitDefectRootComp ω).ncard ≠ 2 := fun he2 ↦ hnot (Or.inr (h2.mp he2))
          omega⟩)]
  refine ⟨by rw [(Set.union_sdiff_cancel h12_sub).symm,
      measureReal_union disjoint_sdiff_self_right hE₃_m, measureReal_union h12_disj hE₂_m],
    ⟨measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _),
      (measureReal_mono (s₁ := {ω | limitGameValue ω = -2}) (s₂ := E₁ ∪ E₃)
        (fun ω (hv : limitGameValue ω = -2) ↦ (em (ω ∈ E₁)).imp_right fun h1 ↦
          ⟨by change limitGameValue ω ≠ 0; omega,
            fun h12 ↦ h12.elim h1 fun h2 ↦ by have := hE₂_v h2; omega⟩)
        (measure_ne_top _ _)).trans (measureReal_union_le _ _)⟩,
    ⟨measureReal_mono (fun _ h ↦ hE₂_v h) (measure_ne_top _ _),
      (measureReal_mono (s₁ := {ω | limitGameValue ω = 2}) (s₂ := E₂ ∪ E₃)
        (fun ω (hv : limitGameValue ω = 2) ↦ (em (ω ∈ E₂)).imp_right fun h2 ↦
          ⟨by change limitGameValue ω ≠ 0; omega,
            fun h12 ↦ h12.elim (fun h1 ↦ by have : limitGameValue ω = -2 := h1.2; omega) h2⟩)
        (measure_ne_top _ _)).trans (measureReal_union_le _ _)⟩⟩

/-! ### 2. Tail Bound on $|V_\infty| \ge 4$, Integrability, and Theorem 1.5 (`thm:asymptotics`) -/

private lemma goodLimit_exists_chain {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d} (hω : GoodLimit ω) :
    ∀ (k : ℕ) (v : TreeVertex d), 1 ≤ k → v ∈ limitDefectRootComp ω →
      ((k : ℤ) ≤ limitGameValueAt ω v ∨ limitGameValueAt ω v ≤ -((k : ℤ) + 1)) →
      ∃ S : Finset (TreeVertex d), S.card = k ∧
        (S : Set (TreeVertex d)) ⊆ limitDefectRootComp ω ∧ ∀ w ∈ S, v.length ≤ w.length := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro v _ hv hval
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨{v}, Finset.card_singleton v,
        by simpa only [Finset.coe_singleton, Set.singleton_subset_iff],
        fun w hw ↦ by rw [Finset.mem_singleton.mp hw]⟩
    · have hex : ∃ i : Fin d, (k : ℤ) ≤ limitGameValueAt ω (treeChild v i) ∨
          limitGameValueAt ω (treeChild v i) ≤ -((k : ℤ) + 1) := by
        rcases hval with hp | hn <;> rcases isEvenVertex_or_isOddVertex v with he | ho
        · obtain ⟨i, hi⟩ := (goodLimit_even_steps hd hω he).1; exact ⟨i, Or.inl (by omega)⟩
        · exact ⟨⟨0, hd⟩, Or.inl (by have := (goodLimit_odd_steps hd hω ho).2 ⟨0, hd⟩; omega)⟩
        · exact ⟨⟨0, hd⟩, Or.inr (by have := (goodLimit_even_steps hd hω he).2 ⟨0, hd⟩; omega)⟩
        · obtain ⟨i, hi⟩ := (goodLimit_odd_steps hd hω ho).1; exact ⟨i, Or.inr (by omega)⟩
      obtain ⟨i, hi⟩ := hex
      obtain ⟨S', hS'c, hS's, hS'l⟩ := ih (treeChild v i) hk
        (treeChild_mem_limitDefectRootComp hv (mem_limitDefectSet_iff.mpr (by omega))) hi
      classical
      refine ⟨insert v S', by rw [Finset.card_insert_of_notMem fun hvS ↦ by
            have := hS'l v hvS; simp [treeChild_def] at this, hS'c],
        fun w hw ↦ (Finset.mem_insert.mp (Finset.mem_coe.mp hw)).elim (· ▸ hv)
          (fun hw' ↦ hS's (Finset.mem_coe.mpr hw')),
        fun w hw ↦ (Finset.mem_insert.mp hw).elim (· ▸ le_rfl) (fun hw' ↦ by
          have := hS'l w hw'; simp [treeChild_def] at this; omega)⟩

private lemma goodLimit_ncard_ge_two_mul_of_abs_ge_four {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) (h4 : 4 ≤ |limitGameValue ω|) :
    2 * d ≤ (limitDefectRootComp ω).ncard := by
  classical
  have hρ_K : treeRoot d ∈ limitDefectRootComp ω := treeRoot_mem_limitDefectRootComp_iff.mpr (by
    rw [mem_limitDefectSet_iff, ← limitGameValue_def]
    rcases abs_cases (limitGameValue ω) <;> omega)
  have h_fin_bound : ∀ {u : TreeVertex d} (f : Fin d → Fin d),
      (∀ j : Fin d, treeChild u j ∈ limitDefectRootComp ω) →
      (∀ j : Fin d, treeChild (treeChild u j) (f j) ∈ limitDefectRootComp ω) →
      2 * d ≤ (limitDefectRootComp ω).ncard := fun {u} f hS₁ hS₂ ↦ by
    let φ : Fin d ⊕ Fin d → TreeVertex d :=
      Sum.elim (fun j ↦ treeChild u j) (fun j ↦ treeChild (treeChild u j) (f j))
    have hinj : Function.Injective φ := by
      rintro (j₁ | j₁) (j₂ | j₂) h
      · exact congrArg Sum.inl (treeChild_injective u h)
      · have := congrArg List.length h; simp [φ, treeChild_def] at this
      · have := congrArg List.length h; simp [φ, treeChild_def] at this
      · have hp := congrArg treeParent h
        dsimp only [φ, Sum.elim] at hp; rw [treeParent_treeChild, treeParent_treeChild] at hp
        exact congrArg Sum.inr (treeChild_injective u hp)
    have hsub : ((Finset.univ.image φ : Finset (TreeVertex d)) : Set (TreeVertex d)) ⊆
        limitDefectRootComp ω := fun _ hv ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j | j, _, rfl⟩
      · exact hS₁ j
      · exact hS₂ j
    have hcard : (Finset.univ.image φ).card = 2 * d := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin]; omega
    simpa only [Set.ncard_coe_finset, hcard] using
      Set.ncard_le_ncard hsub (goodLimit_finite_limitDefectRootComp hω)
  rcases le_or_gt 0 (limitGameValue ω) with hnn | hneg
  · have hpos4 : 4 ≤ limitGameValueAt ω (treeRoot d) := by
      rw [abs_of_nonneg hnn, limitGameValue_def] at h4; exact h4
    obtain ⟨i₀, hi₀⟩ := (goodLimit_even_steps hd hω (isEvenVertex_treeRoot d)).1
    let u : TreeVertex d := treeChild (treeRoot d) i₀
    have hu_ge3 : 3 ≤ limitGameValueAt ω u := by dsimp only [u]; omega
    have hu_K : u ∈ limitDefectRootComp ω :=
      treeChild_mem_limitDefectRootComp hρ_K (mem_limitDefectSet_iff.mpr (Or.inl (by omega)))
    have hu_odd : IsOddVertex u := isOddVertex_treeChild_iff.mpr (isEvenVertex_treeRoot d)
    have hw_ge2 : ∀ j : Fin d, 2 ≤ limitGameValueAt ω (treeChild u j) := fun j ↦ by
      have := (goodLimit_odd_steps hd hω hu_odd).2 j; omega
    have hw_K : ∀ j : Fin d, treeChild u j ∈ limitDefectRootComp ω := fun j ↦
      treeChild_mem_limitDefectRootComp hu_K
        (mem_limitDefectSet_iff.mpr (Or.inl (by have := hw_ge2 j; omega)))
    choose fk hfk using fun j : Fin d ↦
      (goodLimit_even_steps hd hω ((isEvenVertex_treeChild_iff (i := j)).mpr hu_odd)).1
    exact h_fin_bound fk hw_K fun j ↦ treeChild_mem_limitDefectRootComp (hw_K j)
      (mem_limitDefectSet_iff.mpr (Or.inl (by have := hw_ge2 j; have := hfk j; omega)))
  · have hneg4 : limitGameValueAt ω (treeRoot d) ≤ -4 := by
      rw [abs_of_neg hneg, limitGameValue_def] at h4; omega
    have hu_le : ∀ i : Fin d, limitGameValueAt ω (treeChild (treeRoot d) i) ≤ -3 := fun i ↦ by
      have := (goodLimit_even_steps hd hω (isEvenVertex_treeRoot d)).2 i; omega
    have hu_K : ∀ i : Fin d, treeChild (treeRoot d) i ∈ limitDefectRootComp ω := fun i ↦
      treeChild_mem_limitDefectRootComp hρ_K
        (mem_limitDefectSet_iff.mpr (Or.inr (by have := hu_le i; omega)))
    choose fj hfj using fun i : Fin d ↦
      (goodLimit_odd_steps hd hω
        ((isOddVertex_treeChild_iff (i := i)).mpr (isEvenVertex_treeRoot d))).1
    exact h_fin_bound fj hu_K fun i ↦ treeChild_mem_limitDefectRootComp (hu_K i)
      (mem_limitDefectSet_iff.mpr (Or.inr (by have := hu_le i; have := hfj i; omega)))

private lemma goodLimit_ncard_ge_of_abs_ge {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) {n : ℕ} (hn : 1 ≤ n) (hval : (n + 1 : ℤ) ≤ |limitGameValue ω|) :
    n ≤ (limitDefectRootComp ω).ncard := by
  obtain ⟨S, hSc, hSs, _⟩ := goodLimit_exists_chain hd hω n (treeRoot d) hn
    (treeRoot_mem_limitDefectRootComp_iff.mpr (by
      rw [mem_limitDefectSet_iff, ← limitGameValue_def]
      rcases abs_cases (limitGameValue ω) <;> omega))
    (by rw [← limitGameValue_def]; rcases abs_cases (limitGameValue ω) <;> omega)
  simpa only [Set.ncard_coe_finset, hSc] using
    Set.ncard_le_ncard hSs (goodLimit_finite_limitDefectRootComp hω)

/-- Tail probability bound on $|V_\infty| \ge 4$ for $d \ge 15$:
$\Pr(|V_\infty| \ge 4) \le \frac{r^{2d}}{1 - r}$ where $r = (3ed) 2^{-(d-1)/2}$. -/
theorem prob_abs_limitGameValue_ge_four_le {d : ℕ} (hd : 15 ≤ d) :
    (cookieMeasure d).real {ω | 4 ≤ |limitGameValue ω|} ≤
      (((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ (2 * d)) /
        (1 - (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) := by
  have hgt := prob_limitDefectRootComp_ncard_gt_le hd (2 * d - 1)
  rw [show 2 * d - 1 + 1 = 2 * d by omega] at hgt
  exact (measureReal_mono_ae <| by
    filter_upwards [ae_goodLimit hd] with ω hω h4
    have := goodLimit_ncard_ge_two_mul_of_abs_ge_four (by omega) hω h4
    change 2 * d - 1 < (limitDefectRootComp ω).ncard; omega).trans hgt

/-- Super-exponential tail bound $\Pr(|V_\infty| \ge 4) \le e^{-c d^2}$ for a constant $c > 0$
and all sufficiently large $d$. -/
theorem prob_abs_limitGameValue_ge_four_superexp :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      (cookieMeasure d).real {ω | 4 ≤ |limitGameValue ω|} ≤ Real.exp (-c * (d : ℝ) ^ 2) := by
  refine ⟨Real.log 2 / 2, by positivity, eventually_atTop.mpr ⟨120, fun d hd ↦ ?_⟩⟩
  let r : ℝ := (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)
  have hr_half : r < 1 / 2 := (ratio_and_pow_bounds hd).2.1
  have hr2d : r ^ (2 * d) ≤ Real.exp (-(4 * Real.log 2 / 5) * (d : ℝ) ^ 2) :=
    (pow_le_pow_left₀ (by positivity) (ratio_and_pow_bounds hd).1 (2 * d)).trans_eq <| by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        Real.rpow_def_of_pos (by norm_num)]; congr 1; push_cast; ring
  have h2_le : (2 : ℝ) ≤ Real.exp ((3 * Real.log 2 / 10) * (d : ℝ) ^ 2) := by
    have hd120 : (120 : ℝ) ≤ d := by exact_mod_cast hd
    have hd2 : (1 : ℝ) ≤ (3 / 10 : ℝ) * (d : ℝ) ^ 2 := by nlinarith
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((3 * Real.log 2 / 10) * (d : ℝ) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  calc (cookieMeasure d).real {ω | 4 ≤ |limitGameValue ω|}
    _ ≤ r ^ (2 * d) / (1 - r) := prob_abs_limitGameValue_ge_four_le (by omega)
    _ ≤ 2 * r ^ (2 * d) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [show 0 ≤ r ^ (2 * d) by dsimp [r]; positivity]
    _ ≤ Real.exp ((3 * Real.log 2 / 10) * (d : ℝ) ^ 2) *
          Real.exp (-(4 * Real.log 2 / 5) * (d : ℝ) ^ 2) := by gcongr
    _ = Real.exp (-(Real.log 2 / 2) * (d : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma lintegral_abs_limitGameValue_ge_four_le {d : ℕ} (hd : 15 ≤ d) :
    let r : ℝ := (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)
    ∫⁻ ω, ENNReal.ofReal (|(limitGameValue ω : ℝ)| *
        Set.indicator {ω | 4 ≤ |limitGameValue ω|} 1 ω) ∂(cookieMeasure d) ≤
      ENNReal.ofReal ((2 * d : ℝ) * r ^ (2 * d) / (1 - r) + r ^ (2 * d) / (1 - r) ^ 2) := by
  intro r
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := defectCluster_ratio_lt_one hd
  let A : ℕ → Set (CookieSpace d) := fun k ↦
    {ω | 4 ≤ |limitGameValue ω| ∧ (k : ℤ) < |limitGameValue ω|}
  have hm_set : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    measurable_limitGameValue d
      (MeasurableSet.of_discrete : MeasurableSet {z : ℤ | 4 ≤ |z| ∧ (k : ℤ) < |z|})
  have hpt : ∀ ω : CookieSpace d, ENNReal.ofReal (|(limitGameValue ω : ℝ)| *
        Set.indicator {ω | 4 ≤ |limitGameValue ω|} 1 ω) =
      ∑' k : ℕ, Set.indicator (A k) (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
    by_cases h4 : 4 ≤ |limitGameValue ω|
    · have habs : |limitGameValue ω| = ((limitGameValue ω).natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [Set.indicator_of_mem (show ω ∈ {ω : CookieSpace d | 4 ≤ |limitGameValue ω|} from h4),
        Pi.one_apply, mul_one, show |(limitGameValue ω : ℝ)| = ((limitGameValue ω).natAbs : ℝ) by
          simp [Int.cast_abs], ENNReal.ofReal_natCast,
        tsum_eq_sum (s := Finset.range (limitGameValue ω).natAbs) fun k hk ↦
          Set.indicator_of_notMem (fun h : ω ∈ A k ↦ by
            rw [Finset.mem_range, not_lt] at hk; have := h.2; omega) _,
        Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (show ω ∈ A k from ⟨h4, by
          rw [Finset.mem_range] at hk; omega⟩) _,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω : CookieSpace d | 4 ≤ |limitGameValue ω|} from h4),
        mul_zero, ENNReal.ofReal_zero]
      exact (tsum_eq_zero_iff.mpr fun k ↦ Set.indicator_of_notMem (fun h : ω ∈ A k ↦ h4 h.1) _).symm
  simp_rw [hpt]
  rw [lintegral_tsum fun k ↦ (measurable_const.indicator (hm_set k)).aemeasurable]
  simp_rw [lintegral_indicator_const (hm_set _), one_mul]
  let b : ℕ → ℝ := fun k ↦ if k < 2 * d then r ^ (2 * d) / (1 - r) else r ^ k / (1 - r)
  have hterm : ∀ k : ℕ, (cookieMeasure d) (A k) ≤ ENNReal.ofReal (b k) := fun k ↦ by
    dsimp [b]; split_ifs with hk
    · calc (cookieMeasure d) (A k) ≤ (cookieMeasure d) {ω | 4 ≤ |limitGameValue ω|} :=
            measure_mono fun _ h ↦ h.1
        _ = ENNReal.ofReal ((cookieMeasure d).real {ω | 4 ≤ |limitGameValue ω|}) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (prob_abs_limitGameValue_ge_four_le hd)
    · have hgt := prob_limitDefectRootComp_ncard_gt_le hd (k - 1)
      rw [show k - 1 + 1 = k by omega] at hgt
      calc (cookieMeasure d) (A k)
        _ ≤ (cookieMeasure d) {ω | k - 1 < (limitDefectRootComp ω).ncard} := measure_mono_ae <| by
            filter_upwards [ae_goodLimit hd] with ω hω ⟨_, hlt⟩
            have := goodLimit_ncard_ge_of_abs_ge (by omega) hω (n := k) (by omega) (by omega)
            change k - 1 < (limitDefectRootComp ω).ncard; omega
        _ = ENNReal.ofReal ((cookieMeasure d).real {ω | k - 1 < (limitDefectRootComp ω).ncard}) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hgt
  have hsum_b : Summable b := by
    rw [← summable_nat_add_iff (2 * d)]
    refine (((summable_geometric_of_lt_one hr_nn hr_lt1).mul_right
      (r ^ (2 * d))).div_const (1 - r)).congr fun j ↦ ?_
    dsimp [b]; rw [ite_eq_right_iff.mpr (by omega), add_comm, pow_add]; ring
  have hbsum_val : ∑' k : ℕ, b k =
      (2 * d : ℝ) * r ^ (2 * d) / (1 - r) + r ^ (2 * d) / (1 - r) ^ 2 := by
    rw [← hsum_b.sum_add_tsum_nat_add (2 * d)]
    have hc : ∀ k ∈ Finset.range (2 * d), b k = r ^ (2 * d) / (1 - r) := fun k hk ↦ by
      rw [Finset.mem_range] at hk; dsimp [b]; exact ite_eq_left_iff.mpr (by omega)
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (fun j : ℕ ↦ b (j + 2 * d)) = fun j : ℕ ↦ r ^ j * (r ^ (2 * d) / (1 - r)) by
        ext j; dsimp [b]; rw [ite_eq_right_iff.mpr (by omega), pow_add, mul_div_assoc],
      tsum_mul_right, tsum_geometric_of_lt_one hr_nn hr_lt1]
    field_simp [show (1 - r) ≠ 0 by linarith]; push_cast; ring
  calc ∑' k : ℕ, (cookieMeasure d) (A k)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (b k) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℕ, b k) := (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
        dsimp [b]; split_ifs <;> exact div_nonneg (pow_nonneg hr_nn _) (by linarith)) hsum_b).symm
    _ = _ := by rw [hbsum_val]

/-- Integrability of the limiting game value $V_\infty$ for every $d \ge 15$. -/
theorem integrable_limitGameValue {d : ℕ} (hd : 15 ≤ d) :
    Integrable (fun ω : CookieSpace d ↦ (limitGameValue ω : ℝ)) (cookieMeasure d) := by
  refine ⟨((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp
      (measurable_limitGameValue d)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ ω, ‖(limitGameValue ω : ℝ)‖ₑ ∂(cookieMeasure d)
    _ ≤ ∫⁻ ω, (3 + ENNReal.ofReal (|(limitGameValue ω : ℝ)| *
          Set.indicator {ω | 4 ≤ |limitGameValue ω|} 1 ω)) ∂(cookieMeasure d) :=
        lintegral_mono fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          by_cases h4 : 4 ≤ |limitGameValue ω|
          · rw [Set.indicator_of_mem
              (show ω ∈ {ω : CookieSpace d | 4 ≤ |limitGameValue ω|} from h4),
              Pi.one_apply, mul_one]; exact le_add_self
          · exact ((ENNReal.ofReal_le_ofReal (by
              exact_mod_cast (show |limitGameValue ω| ≤ 3 by omega) :
              |(limitGameValue ω : ℝ)| ≤ 3)).trans_eq (by norm_num)).trans le_self_add
    _ = 3 + ∫⁻ ω, ENNReal.ofReal (|(limitGameValue ω : ℝ)| *
          Set.indicator {ω | 4 ≤ |limitGameValue ω|} 1 ω) ∂(cookieMeasure d) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨by norm_num,
        lt_of_le_of_lt (lintegral_abs_limitGameValue_ge_four_le hd) ENNReal.ofReal_lt_top⟩

private lemma expectation_abs_limitGameValue_ge_four_le {d : ℕ} (hd : 120 ≤ d) :
    ∫ ω, |(limitGameValue ω : ℝ)| *
        Set.indicator {ω | 4 ≤ |limitGameValue ω|} 1 ω ∂(cookieMeasure d) ≤
      6 * (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)) := by
  let r : ℝ := (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)
  have hr_half : r < 1 / 2 := (ratio_and_pow_bounds hd).2.1
  have hm_f : Measurable (fun ω : CookieSpace d ↦
      |(limitGameValue ω : ℝ)| * Set.indicator {ω | 4 ≤ |limitGameValue ω|} 1 ω) :=
    ((measurable_from_top (f := fun z : ℤ ↦ |(z : ℝ)|)).comp (measurable_limitGameValue d)).mul
      (measurable_const.indicator (measurable_limitGameValue d
        (MeasurableSet.of_discrete : MeasurableSet {z : ℤ | 4 ≤ |z|})))
  have hnn_f : ∀ ω : CookieSpace d, 0 ≤ |(limitGameValue ω : ℝ)| *
      Set.indicator {ω | 4 ≤ |limitGameValue ω|} 1 ω := fun ω ↦
    mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hint_le : ∫ ω, |(limitGameValue ω : ℝ)| *
      Set.indicator {ω | 4 ≤ |limitGameValue ω|} 1 ω ∂(cookieMeasure d) ≤
      (2 * d : ℝ) * r ^ (2 * d) / (1 - r) + r ^ (2 * d) / (1 - r) ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn_f) hm_f.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (lintegral_abs_limitGameValue_ge_four_le (by omega))).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg (div_nonneg (by positivity) (by linarith))
        (div_nonneg (by positivity) (sq_nonneg _))))
  have hd120 : (120 : ℝ) ≤ d := by exact_mod_cast hd
  have hr2d : r ^ (2 * d) ≤ (2 : ℝ) ^ (-(d : ℤ)) * (2 : ℝ) ^ (-(2 * d : ℤ)) :=
    (pow_le_pow_left₀ (by positivity) (ratio_and_pow_bounds hd).1 _).trans <| by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← zpow_add₀ (by norm_num), ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith)
  have h2d_mul : (2 * d : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity), one_mul]
    exact (by nlinarith : (2 * d : ℝ) ≤ (d : ℝ) ^ (2 : ℕ)).trans (ratio_and_pow_bounds hd).2.2
  have hterm1 : (2 * d : ℝ) * r ^ (2 * d) ≤ (2 : ℝ) ^ (-(2 * d : ℤ)) :=
    (mul_le_mul_of_nonneg_left hr2d (by positivity)).trans <| by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * d : ℤ)) by positivity]
  have hterm2 : r ^ (2 * d) ≤ (2 : ℝ) ^ (-(2 * d : ℤ)) :=
    hr2d.trans (mul_le_of_le_one_left (by positivity)
      (by rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
  have hz_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * d : ℤ)) := by positivity
  have hdiv1 : (2 * d : ℝ) * r ^ (2 * d) / (1 - r) ≤ 2 * (2 : ℝ) ^ (-(2 * d : ℤ)) :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hsq : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
  have hdiv2 : r ^ (2 * d) / (1 - r) ^ 2 ≤ 4 * (2 : ℝ) ^ (-(2 * d : ℤ)) :=
    (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr (by nlinarith)
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  nlinarith

/-- Tail expectation bound $\mathbb{E}[|V_\infty| \mathbf{1}_{\{|V_\infty| \ge 4\}}] =
O(d^3 2^{-2d})$ as $d \to \infty$. -/
theorem expectation_abs_limitGameValue_ge_four_isBigO :
    (fun d : ℕ ↦ ∫ ω, |(limitGameValue ω : ℝ)| *
        Set.indicator {ω | 4 ≤ |limitGameValue ω|} 1 ω ∂(cookieMeasure d)) =O[atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ))) := by
  refine IsBigO.of_bound 6 (eventually_atTop.mpr ⟨120, fun d hd ↦ ?_⟩)
  have hnn : 0 ≤ ∫ ω, |(limitGameValue ω : ℝ)| *
      Set.indicator {ω | 4 ≤ |limitGameValue ω|} 1 ω ∂(cookieMeasure d) :=
    integral_nonneg fun ω ↦
      mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  simpa [mul_assoc] using expectation_abs_limitGameValue_ge_four_le hd

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - x by linarith), sq_nonneg x]

private lemma limitDefectProb_le_one (d : ℕ) : limitDefectProb d ≤ 1 := by
  rw [limitDefectProb_def, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans (by simp)

private lemma limitDefectProb_nonneg (d : ℕ) : 0 ≤ limitDefectProb d := by
  rw [limitDefectProb_def]; exact measureReal_nonneg

private lemma inv_two_pow_eq_zpow (d : ℕ) :
    (2 : ℝ)⁻¹ ^ d = (2 : ℝ) ^ (-(d : ℤ)) := by rw [inv_pow, zpow_neg, zpow_natCast]

private lemma limitDefectProb_le_linear {d : ℕ} (hd : 120 ≤ d) :
    limitDefectProb d ≤ 452 * (d : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) := by
  have hd15 : 15 ≤ d := by omega
  have h1mx : (1 - limitDefectProb d) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (limitDefectProb_le_one d), sub_le_self _ (limitDefectProb_nonneg d)⟩
  have hK1 : (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 1} ≤
      (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [prob_limitDefectRootComp_ncard_eq_one hd15, inv_two_pow_eq_zpow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h1mx.1 h1mx.2)
  have hK2 : (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 2} ≤
      ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [prob_limitDefectRootComp_ncard_eq_two hd15, pow_succ, inv_two_pow_eq_zpow,
      show (d : ℝ) * ((2 : ℝ) ^ (-(d : ℤ)) * (2 : ℝ)⁻¹) = ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℤ)) by
        ring]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h1mx.1 h1mx.2)
  have hK3 : (cookieMeasure d).real {ω | 3 ≤ (limitDefectRootComp ω).ncard} ≤
      450 * (d : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) := by
    have hd2_le : (d : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity), one_mul]
      exact (ratio_and_pow_bounds hd).2.2
    have hsplit : (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)) =
        (d : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) * ((d : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (-(d : ℤ))) := by
      rw [show (2 : ℝ) ^ (-(2 * d : ℤ)) = (2 : ℝ) ^ (-(d : ℤ)) * (2 : ℝ) ^ (-(d : ℤ)) by
        rw [← zpow_add₀ (by norm_num)]; congr 1; ring]; ring
    exact (prob_limitDefectRootComp_ncard_ge_three_le hd).trans <| by
      rw [mul_assoc, hsplit]; nlinarith [show 0 ≤ (d : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) by positivity]
  rw [(limitDefectProb_decomp hd15).1]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(d : ℤ)) by positivity]

/-- **Theorem 1.5 (`thm:asymptotics`)**: large-degree asymptotic expansions as $d \to \infty$ for
$\Pr(V_\infty = 0)$, $\Pr(V_\infty = -2)$, $\Pr(V_\infty = 2)$, and $\mathbb{E}[V_\infty]$, each
with $O(d^3 2^{-2d})$ remainder. -/
theorem thm_asymptotics :
    ((fun d : ℕ ↦ (cookieMeasure d).real {ω | limitGameValue ω = 0} -
        (1 - ((d : ℝ) / 2 + 1) * (2 : ℝ) ^ (-(d : ℤ)))) =O[atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)))) ∧
    ((fun d : ℕ ↦ (cookieMeasure d).real {ω | limitGameValue ω = -2} -
        (2 : ℝ) ^ (-(d : ℤ))) =O[atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)))) ∧
    ((fun d : ℕ ↦ (cookieMeasure d).real {ω | limitGameValue ω = 2} -
        ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℤ))) =O[atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)))) ∧
    ((fun d : ℕ ↦ (∫ ω, (limitGameValue ω : ℝ) ∂(cookieMeasure d)) -
        ((d : ℝ) - 2) * (2 : ℝ) ^ (-(d : ℤ))) =O[atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)))) := by
  have hz_mul : ∀ d : ℕ,
      (2 : ℝ) ^ (-(d : ℤ)) * (2 : ℝ) ^ (-(d : ℤ)) = (2 : ℝ) ^ (-(2 * d : ℤ)) :=
    fun d ↦ by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have hbern : ∀ {a p : ℝ}, 0 ≤ a → 0 ≤ p → p ≤ 1 → ∀ m : ℕ,
      |a * (1 - p) ^ m - a| ≤ a * ((m : ℝ) * p) := fun {a p} ha hp0 hp1 m ↦ by
    have h1 : (1 - p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 := one_sub_mul_le_one_sub_pow hp1 m; rw [abs_le]; constructor <;> nlinarith
  have hK1_err : ∀ d : ℕ, 120 ≤ d →
      |(cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 1} - (2 : ℝ) ^ (-(d : ℤ))| ≤
        452 * (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)) := fun d hd ↦ by
    rw [prob_limitDefectRootComp_ncard_eq_one (by omega), inv_two_pow_eq_zpow]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    calc _ ≤ (2 : ℝ) ^ (-(d : ℤ)) * ((d : ℝ) * limitDefectProb d) :=
          hbern (by positivity) (limitDefectProb_nonneg d) (limitDefectProb_le_one d) d
      _ ≤ (2 : ℝ) ^ (-(d : ℤ)) * ((d : ℝ) * (452 * (d : ℝ) * (2 : ℝ) ^ (-(d : ℤ)))) := by
          gcongr; exact limitDefectProb_le_linear hd
      _ = 452 * (d : ℝ) ^ 2 * (2 : ℝ) ^ (-(2 * d : ℤ)) := by rw [← hz_mul]; ring
      _ ≤ 452 * (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)) := by gcongr; nlinarith
  have hK2_err : ∀ d : ℕ, 120 ≤ d →
      |(cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 2} -
          ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℤ))| ≤
        452 * (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)) := fun d hd ↦ by
    rw [prob_limitDefectRootComp_ncard_eq_two (by omega), pow_succ, inv_two_pow_eq_zpow,
      show (d : ℝ) * ((2 : ℝ) ^ (-(d : ℤ)) * (2 : ℝ)⁻¹) = ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℤ)) by
        ring]
    have h2d1 : ((2 * d - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast Nat.sub_le (2 * d) 1
    have hp0 : 0 ≤ limitDefectProb d := limitDefectProb_nonneg d
    have hpl := limitDefectProb_le_linear hd
    calc _ ≤ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℤ)) * (((2 * d - 1 : ℕ) : ℝ) * limitDefectProb d) :=
          hbern (by positivity) hp0 (limitDefectProb_le_one d) (2 * d - 1)
      _ ≤ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℤ)) *
            (2 * (d : ℝ) * (452 * (d : ℝ) * (2 : ℝ) ^ (-(d : ℤ)))) := by gcongr
      _ = 452 * (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)) := by rw [← hz_mul]; ring
  refine ⟨IsBigO.of_bound 1354 (eventually_atTop.mpr ⟨120, fun d hd ↦ ?_⟩),
    IsBigO.of_bound 902 (eventually_atTop.mpr ⟨120, fun d hd ↦ ?_⟩),
    IsBigO.of_bound 902 (eventually_atTop.mpr ⟨120, fun d hd ↦ ?_⟩),
    IsBigO.of_bound 3614 (eventually_atTop.mpr ⟨120, fun d hd ↦ ?_⟩)⟩
  · rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), prob_limitGameValue_eq_zero d,
      (limitDefectProb_decomp (by omega)).1]
    have h1 := hK1_err d hd; have h2 := hK2_err d hd
    have h3 := prob_limitDefectRootComp_ncard_ge_three_le hd
    have h3nn : 0 ≤ (cookieMeasure d).real {ω | 3 ≤ (limitDefectRootComp ω).ncard} :=
      measureReal_nonneg
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  · rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have h1 := hK1_err d hd; have hb := (limitDefectProb_decomp (d := d) (by omega)).2.1
    have h3 := prob_limitDefectRootComp_ncard_ge_three_le hd
    rw [abs_le] at h1 ⊢; constructor <;> linarith
  · rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have h2 := hK2_err d hd; have hb := (limitDefectProb_decomp (d := d) (by omega)).2.2
    have h3 := prob_limitDefectRootComp_ncard_ge_three_le hd
    rw [abs_le] at h2 ⊢; constructor <;> linarith
  · have hd15 : 15 ≤ d := by omega
    let s2 : Set (CookieSpace d) := {ω | limitGameValue ω = 2}
    let sm2 : Set (CookieSpace d) := {ω | limitGameValue ω = -2}
    let s4 : Set (CookieSpace d) := {ω | 4 ≤ |limitGameValue ω|}
    have hs2 : MeasurableSet s2 := measurable_limitGameValue d (measurableSet_singleton 2)
    have hsm2 : MeasurableSet sm2 := measurable_limitGameValue d (measurableSet_singleton (-2))
    have hs4 : MeasurableSet s4 :=
      measurable_limitGameValue d (MeasurableSet.of_discrete : MeasurableSet {z : ℤ | 4 ≤ |z|})
    have hae : (fun ω : CookieSpace d ↦ (limitGameValue ω : ℝ)) =ᵐ[cookieMeasure d]
        fun ω ↦ (Set.indicator s2 (fun _ ↦ (2 : ℝ)) ω + Set.indicator sm2 (fun _ ↦ (-2 : ℝ)) ω) +
          Set.indicator s4 (fun ω ↦ (limitGameValue ω : ℝ)) ω := by
      filter_upwards [ae_goodLimit hd15] with ω hω
      obtain ⟨r, hr⟩ :=
        (goodLimit_even_iff (by omega) hω (treeRoot d)).mpr (isEvenVertex_treeRoot d)
      rw [← limitGameValue_def] at hr
      by_cases h0 : limitGameValue ω = 0
      · simp [s2, sm2, s4, h0]
      · by_cases h2 : limitGameValue ω = 2
        · simp [s2, sm2, s4, h2]
        · by_cases hm2 : limitGameValue ω = -2
          · simp [s2, sm2, s4, hm2]
          · have hge4 : 4 ≤ |limitGameValue ω| := by rcases abs_cases (limitGameValue ω) <;> omega
            simp [s2, sm2, s4, h2, hm2, hge4]
    have h12 : Integrable (fun ω ↦ Set.indicator s2 (fun _ ↦ (2 : ℝ)) ω +
        Set.indicator sm2 (fun _ ↦ (-2 : ℝ)) ω) (cookieMeasure d) :=
      ((integrable_const (2 : ℝ)).indicator hs2).add ((integrable_const (-2 : ℝ)).indicator hsm2)
    have hsplit : (∫ ω, (limitGameValue ω : ℝ) ∂(cookieMeasure d)) =
        2 * (cookieMeasure d).real s2 - 2 * (cookieMeasure d).real sm2 +
        ∫ ω, Set.indicator s4 (fun ω ↦ (limitGameValue ω : ℝ)) ω ∂(cookieMeasure d) := by
      rw [integral_congr_ae hae, integral_add h12 ((integrable_limitGameValue hd15).indicator hs4),
        integral_add ((integrable_const (2 : ℝ)).indicator hs2)
          ((integrable_const (-2 : ℝ)).indicator hsm2),
        integral_indicator_const _ hs2, integral_indicator_const _ hsm2, smul_eq_mul, smul_eq_mul]
      ring
    have htail_abs : |∫ ω, Set.indicator s4 (fun ω ↦ (limitGameValue ω : ℝ)) ω ∂(cookieMeasure d)| ≤
        6 * (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)) := by
      have h1 := norm_integral_le_integral_norm (μ := cookieMeasure d)
        (Set.indicator s4 fun ω ↦ (limitGameValue ω : ℝ))
      rw [show (fun ω : CookieSpace d ↦ ‖Set.indicator s4 (fun ω ↦ (limitGameValue ω : ℝ)) ω‖) =
          fun ω ↦ |(limitGameValue ω : ℝ)| * Set.indicator s4 1 ω by
            ext ω; by_cases h4 : ω ∈ s4 <;> simp [h4], Real.norm_eq_abs] at h1
      exact h1.trans (expectation_abs_limitGameValue_ge_four_le hd)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), hsplit]
    have h1 := hK1_err d hd; have h2 := hK2_err d hd
    have hdec := limitDefectProb_decomp (d := d) hd15
    have h3 := prob_limitDefectRootComp_ncard_ge_three_le hd
    rw [abs_le] at h1 h2 htail_abs ⊢; constructor <;> linarith

end Papers.arxiv_2605_11539
