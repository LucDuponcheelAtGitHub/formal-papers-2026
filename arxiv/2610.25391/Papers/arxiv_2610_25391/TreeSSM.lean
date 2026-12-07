module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.TreeSSMDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unpinned Multi-Boundary Strong Spatial Mixing on Trees

Differentiable tree-recursion interpolation (`exists_tree_interp_curve`), root SSM derivative
estimate (`root_ssm_from_children`), and unpinned multi-boundary strong spatial mixing on trees
(`unpinned_tree_ssm`) from `[CLMM26, Proposition 8.8]` (`arXiv:2610.25391v2`). All declarations
reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.unpinned_tree_ssm`.

## Source correspondence

`section/coupling-independence.tex` and
`appendix/CLMM-clarification.tex` (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

/-! ### Differentiable Tree Interpolation and Unpinned Multi-Boundary SSM -/

section TreeInterpolationAndSSM

private lemma hasDerivAt_prod_one_sub {ι : Type*} (I : Finset ι)
    (f f' : ι → ℝ → ℝ) (t : ℝ) (hd : ∀ w ∈ I, HasDerivAt (f w) (f' w t) t)
    (h1 : ∀ w ∈ I, 1 - f w t ≠ 0) :
    HasDerivAt (fun s ↦ ∏ w ∈ I, (1 - f w s))
      (-(∏ w ∈ I, (1 - f w t)) * ∑ w ∈ I, f' w t / (1 - f w t)) t := by
  classical
  induction I using Finset.induction with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    convert ((hd a (Finset.mem_insert_self a s)).const_sub 1).mul
      (ih (fun w hw ↦ hd w (Finset.mem_insert_of_mem hw))
        (fun w hw ↦ h1 w (Finset.mem_insert_of_mem hw))) using 1
    rw [Finset.sum_insert ha]; have := h1 a (Finset.mem_insert_self a s); field_simp; ring

private lemma hasDerivAt_treeRecStep {q : ℕ} (L : Finset (Fin q)) {ι : Type*}
    (I : Finset ι) (p p' : ι → ℝ → Fin q → ℝ) (t : ℝ)
    (hd : ∀ w ∈ I, ∀ c, HasDerivAt (fun s ↦ p w s c) (p' w t c) t)
    (h1p : ∀ w ∈ I, ∀ c, 1 - p w t c ≠ 0) (hZ : treeRecZ L I (fun w ↦ p w t) ≠ 0) (a : Fin q) :
    HasDerivAt (fun s ↦ treeRecStep L I (fun w ↦ p w s) a)
      (∑ w ∈ I, treeJacStep (treeRecStep L I (fun w ↦ p w t)) (p w t) (p' w t) a) t := by
  have hW : ∀ c : Fin q, HasDerivAt (fun s ↦ treeRecWeight L I (fun w ↦ p w s) c)
      (-treeRecWeight L I (fun w ↦ p w t) c * ∑ w ∈ I, p' w t c / (1 - p w t c)) t := fun c ↦ by
    by_cases hc : c ∈ L
    · simp only [treeRecWeight_def, hc, ↓reduceIte]
      exact hasDerivAt_prod_one_sub I (fun w s ↦ p w s c) (fun w s ↦ p' w s c) t
        (fun w hw ↦ hd w hw c) (fun w hw ↦ h1p w hw c)
    · simp only [treeRecWeight_def, hc, ↓reduceIte, neg_zero, zero_mul]
      exact hasDerivAt_const t (0 : ℝ)
  have hZd : HasDerivAt (fun s ↦ treeRecZ L I (fun w ↦ p w s))
      (∑ b : Fin q, -treeRecWeight L I (fun w ↦ p w t) b *
        ∑ w ∈ I, p' w t b / (1 - p w t b)) t := by
    simp_rw [treeRecZ_def]; exact HasDerivAt.fun_sum fun b _ ↦ hW b
  refine ((hW a).div hZd hZ).congr_deriv ?_; symm
  simp_rw [treeJacStep_eq_sub, ← Finset.mul_sum, Finset.sum_sub_distrib, treeRecStep_def]
  have hcomm : ∑ w ∈ I, ∑ b : Fin q,
      treeRecWeight L I (fun y ↦ p y t) b / treeRecZ L I (fun y ↦ p y t) *
        p' w t b / (1 - p w t b) =
      (∑ b : Fin q, treeRecWeight L I (fun y ↦ p y t) b *
        ∑ w ∈ I, p' w t b / (1 - p w t b)) / treeRecZ L I (fun y ↦ p y t) := by
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomm]; simp only [neg_mul, Finset.sum_neg_distrib]; field_simp; ring

private lemma treeRecStep_congr_on {q : ℕ} (L : Finset (Fin q)) {ι : Type*} (I : Finset ι)
    {p₁ p₂ : ι → Fin q → ℝ} (h : ∀ w ∈ I, p₁ w = p₂ w) (a : Fin q) :
    treeRecStep L I p₁ a = treeRecStep L I p₂ a := by
  have hw : ∀ c, treeRecWeight L I p₁ c = treeRecWeight L I p₂ c := fun c ↦ by
    by_cases hc : c ∈ L
    · simp only [treeRecWeight_def, hc, ↓reduceIte]
      exact Finset.prod_congr rfl fun w hw ↦ by rw [h w hw]
    · simp [treeRecWeight_def, hc]
  simp only [treeRecStep_def, treeRecZ_def, hw]

private def IsChildInterpCurve {q : ℕ} (M0 η : ℝ) (n : ℕ) (p₀ p₁ : Fin q → ℝ)
    (pw pw' : ℝ → Fin q → ℝ) : Prop :=
  pw 0 = p₀ ∧ pw 1 = p₁ ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c, HasDerivAt (fun s ↦ pw s c) (pw' t c) t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c, 0 ≤ pw t c ∧ pw t c ≤ 1 / (M0 + 1)) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ c : Fin q, pw t c ≤ 1) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c, pw t c = 0 → pw' t c = 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, chiSqNorm (pw t) (pw' t) ≤ 8 * (Real.exp (-η / 2)) ^ n)

private lemma exists_tree_interp_curve {q Δ M : ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ)) (hM : η * (Δ : ℝ) ≤ (M : ℝ)) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj],
      T.IsTree → ∀ (r : V), (∀ x : V, T.dist r x ≤ n) →
      ∀ (L₁ L₂ : V → Finset (Fin q)), (∀ x : V, T.degree x ≤ Δ) →
      T.degree r + (M + 1) ≤ (L₁ r).card → T.degree r + (M + 1) ≤ (L₂ r).card →
      (∀ x : V, x ≠ r → T.degree x + M ≤ (L₁ x).card) →
      (∀ x : V, x ≠ r → T.degree x + M ≤ (L₂ x).card) →
      (∀ x : V, T.dist r x < n → L₁ x = L₂ x) →
      ∃ p p', IsChildInterpCurve (η * (Δ : ℝ)) η n
        (unpinnedMarginal T L₂ r) (unpinnedMarginal T L₁ r) p p'
  | 0, V, _, _, T, _, hT, r, _, L₁, L₂, _, hLr1, hLr2, hL1, hL2, _ => by
    classical
    set M0 : ℝ := η * (Δ : ℝ)
    have hM0_ge : 7 / η ≤ M0 := by
      dsimp only [M0]; rw [div_le_iff₀ hη₀]
      rw [div_le_iff₀ (sq_pos_of_pos hη₀)] at hΔ_lb; nlinarith
    have hM1 : 1 ≤ M := by
      have : (7 : ℝ) < M := lt_of_lt_of_le (by rw [lt_div_iff₀ hη₀]; linarith) (hM0_ge.trans hM)
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))
    have hNe1 := card_properListColorings_nonempty_of_degree_lt T L₁ fun x ↦ by
      by_cases hxr : x = r <;> [ (subst hxr; omega); (have := hL1 x hxr; omega) ]
    have hNe2 := card_properListColorings_nonempty_of_degree_lt T L₂ fun x ↦ by
      by_cases hxr : x = r <;> [ (subst hxr; omega); (have := hL2 x hxr; omega) ]
    let p₁ := unpinnedMarginal T L₁ r; let p₂ := unpinnedMarginal T L₂ r
    have hp1_le : ∀ c, p₁ c ≤ 1 / (M0 + 1) := fun c ↦
      ((tree_root_marginal_bounds hT L₁ r hM1 (Nat.succ_pos M) hL1 hLr1).2.2.1 c).2.trans
        (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
    have hp2_le : ∀ c, p₂ c ≤ 1 / (M0 + 1) := fun c ↦
      ((tree_root_marginal_bounds hT L₂ r hM1 (Nat.succ_pos M) hL2 hLr2).2.2.1 c).2.trans
        (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
    let u : ℝ → Fin q → ℝ := fun t c ↦ (1 - t) * Real.sqrt (p₂ c) + t * Real.sqrt (p₁ c)
    have hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c, (u t c) ^ 2 ≤ (1 - t) * p₂ c + t * p₁ c := by
      intro t ht c
      have h0 : 0 ≤ t * (1 - t) * (Real.sqrt (p₁ c) - Real.sqrt (p₂ c)) ^ 2 :=
        mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
      have hid : (1 - t) * (Real.sqrt (p₂ c)) ^ 2 + t * (Real.sqrt (p₁ c)) ^ 2 - (u t c) ^ 2 =
          t * (1 - t) * (Real.sqrt (p₁ c) - Real.sqrt (p₂ c)) ^ 2 := by dsimp only [u]; ring
      dsimp only [p₁, p₂] at hid h0 ⊢
      rw [Real.sq_sqrt (unpinnedMarginal_nonneg T L₂ r c),
        Real.sq_sqrt (unpinnedMarginal_nonneg T L₁ r c)] at hid; linarith
    refine ⟨fun t c ↦ (u t c) ^ 2, fun t c ↦ 2 * u t c * (Real.sqrt (p₁ c) - Real.sqrt (p₂ c)),
      funext fun c ↦ by simp [u, p₂, Real.sq_sqrt (unpinnedMarginal_nonneg T L₂ r c)],
      funext fun c ↦ by simp [u, p₁, Real.sq_sqrt (unpinnedMarginal_nonneg T L₁ r c)],
      fun t _ c ↦ ?_, fun t ht c ↦ ⟨sq_nonneg _, ?_⟩, fun t ht ↦ ?_,
      fun t _ c hc ↦ by simp [sq_eq_zero_iff.mp hc], fun t _ ↦ ?_⟩
    · have hu : HasDerivAt (fun s ↦ u s c) (Real.sqrt (p₁ c) - Real.sqrt (p₂ c)) t := by
        rw [show (fun s ↦ u s c) = fun s ↦ Real.sqrt (p₂ c) +
          s * (Real.sqrt (p₁ c) - Real.sqrt (p₂ c)) by ext; dsimp [u]; ring]
        simpa using ((hasDerivAt_id' t).mul_const
          (Real.sqrt (p₁ c) - Real.sqrt (p₂ c))).const_add (Real.sqrt (p₂ c))
      simpa [pow_one] using hu.fun_pow 2
    · exact (hconv t ht c).trans ((add_le_add
        (mul_le_mul_of_nonneg_left (hp2_le c) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (hp1_le c) ht.1)).trans_eq (by ring))
    · exact (Finset.sum_le_sum fun c _ ↦ hconv t ht c).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_unpinnedMarginal_eq_one hNe1 r, sum_unpinnedMarginal_eq_one hNe2 r]; ring)
    · rw [pow_zero, mul_one, chiSqNorm_def]
      refine (Finset.sum_le_sum (g := fun c ↦ 4 * (p₁ c + p₂ c)) fun c _ ↦ ?_).trans_eq (by
        rw [← Finset.mul_sum, Finset.sum_add_distrib,
          sum_unpinnedMarginal_eq_one hNe1 r, sum_unpinnedMarginal_eq_one hNe2 r]; ring)
      by_cases hu0 : (u t c) ^ 2 = 0
      · simp only [hu0, ↓reduceIte]
        linarith [unpinnedMarginal_nonneg T L₁ r c, unpinnedMarginal_nonneg T L₂ r c]
      · simp only [hu0, ↓reduceIte]
        have hu0' : u t c ≠ 0 := fun h ↦ hu0 (by simp [h])
        rw [show (2 * u t c * (Real.sqrt (p₁ c) - Real.sqrt (p₂ c))) ^ 2 / (u t c) ^ 2 =
          4 * (Real.sqrt (p₁ c) - Real.sqrt (p₂ c)) ^ 2 by field_simp; ring]
        have hsq1 := Real.sq_sqrt (unpinnedMarginal_nonneg T L₁ r c)
        have hsq2 := Real.sq_sqrt (unpinnedMarginal_nonneg T L₂ r c)
        have hpr : 0 ≤ Real.sqrt (p₁ c) * Real.sqrt (p₂ c) := by positivity
        dsimp only [p₁, p₂] at *; nlinarith
  | n + 1, V, _, _, T, _, hT, r, hdist, L₁, L₂, hΔ, hLr1, hLr2, hL1, hL2, hagree => by
    classical
    set M0 : ℝ := η * (Δ : ℝ)
    have hM0_ge : 7 / η ≤ M0 := by
      dsimp only [M0]; rw [div_le_iff₀ hη₀]
      rw [div_le_iff₀ (sq_pos_of_pos hη₀)] at hΔ_lb; nlinarith
    have hM0_pos : 0 < M0 := lt_of_lt_of_le (by positivity) hM0_ge
    have hM1 : 1 ≤ M := by
      have : (7 : ℝ) < M := lt_of_lt_of_le (by rw [lt_div_iff₀ hη₀]; linarith) (hM0_ge.trans hM)
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))
    have hNe1 := card_properListColorings_nonempty_of_degree_lt T L₁ fun x ↦ by
      by_cases hxr : x = r <;> [ (subst hxr; omega); (have := hL1 x hxr; omega) ]
    have hNe2 := card_properListColorings_nonempty_of_degree_lt T L₂ fun x ↦ by
      by_cases hxr : x = r <;> [ (subst hxr; omega); (have := hL2 x hxr; omega) ]
    have hLreq : L₁ r = L₂ r := hagree r (by simp)
    have hchild : ∀ w : {x // x ∈ T.neighborFinset r}, ∃ pw pw', IsChildInterpCurve M0 η n
        (unpinnedMarginal (T.induce (subtreeVerts T r w.1)) (fun x ↦ L₂ x.1)
          ⟨w.1, mem_subtreeVerts_self hT r w.1⟩)
        (unpinnedMarginal (T.induce (subtreeVerts T r w.1)) (fun x ↦ L₁ x.1)
          ⟨w.1, mem_subtreeVerts_self hT r w.1⟩) pw pw' := fun w ↦ by
      have hadj : T.Adj r w.1 := (T.mem_neighborFinset r w.1).mp w.2
      obtain ⟨hTw, hdist_eq, hΔw, hLw1_0, hLw1⟩ := subtree_branch_props hT hadj hΔ hL1
      obtain ⟨_, _, _, hLw2_0, hLw2⟩ := subtree_branch_props hT hadj hΔ hL2
      exact exists_tree_interp_curve hη₀ hη₁ hΔ_lb hM n hTw _
        (fun x ↦ by have := hdist x.1; have := hdist_eq x; omega)
        (fun x ↦ L₁ x.1) (fun x ↦ L₂ x.1) hΔw hLw1_0 hLw2_0 hLw1 hLw2
        (fun x hx ↦ hagree x.1 (by have := hdist_eq x; omega))
    let pw : V → ℝ → Fin q → ℝ := fun w ↦
      if hw : w ∈ T.neighborFinset r then (hchild ⟨w, hw⟩).choose else fun _ _ ↦ 0
    let pw' : V → ℝ → Fin q → ℝ := fun w ↦
      if hw : w ∈ T.neighborFinset r then (hchild ⟨w, hw⟩).choose_spec.choose else fun _ _ ↦ 0
    have hsp : ∀ w (hw : w ∈ T.neighborFinset r), IsChildInterpCurve M0 η n
        (unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L₂ x.1)
          ⟨w, mem_subtreeVerts_self hT r w⟩)
        (unpinnedMarginal (T.induce (subtreeVerts T r w)) (fun x ↦ L₁ x.1)
          ⟨w, mem_subtreeVerts_self hT r w⟩) (pw w) (pw' w) := fun w hw ↦ by
      simpa only [pw, pw', hw, ↓reduceDIte] using (hchild ⟨w, hw⟩).choose_spec.choose_spec
    let p : ℝ → Fin q → ℝ := fun t ↦ treeRecStep (L₁ r) (T.neighborFinset r) (fun w ↦ pw w t)
    let p' : ℝ → Fin q → ℝ := fun t a ↦
      ∑ w ∈ T.neighborFinset r, treeJacStep (p t) (pw w t) (pw' w t) a
    have hZ_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M0 + 1) ≤ treeRecZ (L₁ r) (T.neighborFinset r)
        (fun w ↦ pw w t) := fun t ht ↦ by
      have h1 : 1 / (M0 + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 := treeRecZ_ge_sub_card (L₁ r) (T.neighborFinset r)
        (fun w hw c ↦ ((hsp w hw).2.2.2.1 t ht c).1)
        (fun w hw c ↦ ((hsp w hw).2.2.2.1 t ht c).2.trans h1)
        (fun w hw ↦ (hsp w hw).2.2.2.2.1 t ht)
      have := hLr1; rw [SimpleGraph.degree] at this
      linarith [show ((T.neighborFinset r).card : ℝ) + ((M : ℝ) + 1) ≤ (L₁ r).card by
        exact_mod_cast this]
    have h1p : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ T.neighborFinset r, ∀ c, 0 < 1 - pw w t c :=
      fun t ht w hw c ↦ by
        linarith [((hsp w hw).2.2.2.1 t ht c).2,
          show 1 / (M0 + 1) < 1 by rw [div_lt_one (by linarith)]; linarith]
    refine ⟨p, p',
      funext fun a ↦ (treeRecStep_congr_on (L₁ r) (T.neighborFinset r) (fun w hw ↦ (hsp w hw).1)
        a).trans (hLreq ▸ (tree_marginal_recursion hT L₂ hNe2 r a).symm),
      funext fun a ↦ (treeRecStep_congr_on (L₁ r) (T.neighborFinset r) (fun w hw ↦ (hsp w hw).2.1)
        a).trans (tree_marginal_recursion hT L₁ hNe1 r a).symm,
      fun t ht c ↦ hasDerivAt_treeRecStep (L₁ r) (T.neighborFinset r) pw pw' t
        (fun w hw a ↦ (hsp w hw).2.2.1 t ht a) (fun w hw a ↦ (h1p t ht w hw a).ne')
        (lt_of_lt_of_le (by positivity : (0 : ℝ) < M0 + 1) (hZ_ge t ht)).ne' c,
      fun t ht c ↦ ?_, fun t ht ↦ ?_,
      fun t _ c hc ↦ Finset.sum_eq_zero fun w _ ↦ by simp [treeJacStep_eq_sub, hc], fun t ht ↦ ?_⟩
    · have hZpos := lt_of_lt_of_le (by positivity : (0 : ℝ) < M0 + 1) (hZ_ge t ht)
      exact ⟨div_nonneg (treeRecWeight_nonneg _ _
          (fun w hw a ↦ by linarith [h1p t ht w hw a]) c) hZpos.le,
        (treeRecStep_le_inv_Z (L₁ r) (T.neighborFinset r)
          (fun w hw a ↦ ((hsp w hw).2.2.2.1 t ht a).1)
          (fun w hw a ↦ by linarith [h1p t ht w hw a]) hZpos c).trans
          (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < M0 + 1) (hZ_ge t ht))⟩
    · have hZpos := lt_of_lt_of_le (by positivity : (0 : ℝ) < M0 + 1) (hZ_ge t ht)
      exact (by
        simp only [p, treeRecStep_def, ← Finset.sum_div, ← treeRecZ_def]
        exact div_self hZpos.ne' : ∑ c : Fin q, p t c = 1).le
    · have hZpos := lt_of_lt_of_le (by positivity : (0 : ℝ) < M0 + 1) (hZ_ge t ht)
      have hstep := chiSqNorm_sum_treeJacStep_le_sharp (L₁ r) (T.neighborFinset r) hM0_pos
        (fun w hw c ↦ ((hsp w hw).2.2.2.1 t ht c).1) (fun w hw c ↦ ((hsp w hw).2.2.2.1 t ht c).2)
        hZpos (fun w hw c hc ↦ (hsp w hw).2.2.2.2.2.1 t ht c hc)
      have hfac := treeRec_contraction_factor_le_exp (L₁ r) (T.neighborFinset r) hη₀ hη₁ hM0_ge rfl
        (by exact_mod_cast hΔ r)
        (by have := hLr1; rw [SimpleGraph.degree] at this
            linarith [show ((T.neighborFinset r).card : ℝ) + ((M : ℝ) + 1) ≤ (L₁ r).card by
              exact_mod_cast this])
        (fun w hw c ↦ ((hsp w hw).2.2.2.1 t ht c).1) (fun w hw c ↦ ((hsp w hw).2.2.2.1 t ht c).2)
        (fun w hw ↦ (hsp w hw).2.2.2.2.1 t ht)
      have hsum_chi : ∑ w ∈ T.neighborFinset r, chiSqNorm (pw w t) (pw' w t) ≤
          ((T.neighborFinset r).card : ℝ) * (8 * (Real.exp (-η / 2)) ^ n) :=
        (Finset.sum_le_sum fun w hw ↦ (hsp w hw).2.2.2.2.2.2 t ht).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      exact (hstep.trans (mul_le_mul_of_nonneg_left hsum_chi (by positivity))).trans
        ((by ring : _ = ((T.neighborFinset r).card : ℝ) *
          ((1 + 1 / M0) * (1 + 1 / (2 * M0)) /
            (Real.exp 1 * treeRecZ (L₁ r) (T.neighborFinset r) (fun w ↦ pw w t))) *
          (8 * (Real.exp (-η / 2)) ^ n)).trans_le
          ((mul_le_mul_of_nonneg_right hfac (by positivity)).trans_eq (by rw [pow_succ]; ring)))

private lemma unpinnedMarginal_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) {q : ℕ}
    (L₂ : V₂ → Finset (Fin q)) (v : V₁) (c : Fin q) :
    unpinnedMarginal G₁ (fun x ↦ L₂ (e x)) v c = unpinnedMarginal G₂ L₂ (e v) c := by
  have hcard : ∀ (P : (V₂ → Fin q) → Prop) [DecidablePred P],
      ((properListColorings G₁ (fun x ↦ L₂ (e x))).filter
        (fun f ↦ P (fun y ↦ f (e.symm y)))).card =
        ((properListColorings G₂ L₂).filter P).card := fun P _ ↦
    Finset.card_bij (fun f _ y ↦ f (e.symm y))
      (fun f hf ↦ by
        simp only [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff] at hf ⊢
        exact ⟨⟨fun y ↦ by simpa using hf.1.1 (e.symm y),
          fun x y hxy ↦ hf.1.2 _ _ (e.symm.map_adj_iff.mpr hxy)⟩, hf.2⟩)
      (fun f₁ _ f₂ _ h ↦ funext fun x ↦ by simpa using congr_fun h (e x))
      (fun g hg ↦ ⟨fun x ↦ g (e x), by
        simp only [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff] at hg ⊢
        exact ⟨⟨fun x ↦ hg.1.1 (e x), fun x y hxy ↦ hg.1.2 _ _ (e.map_adj_iff.mpr hxy)⟩,
          by simpa using hg.2⟩, funext fun y ↦ by simp⟩)
  have h1 : ((properListColorings G₁ (fun x ↦ L₂ (e x))).filter (fun f ↦ f v = c)).card =
      ((properListColorings G₂ L₂).filter (fun g ↦ g (e v) = c)).card := by
    simpa using hcard (fun g ↦ g (e v) = c)
  have h2 : (properListColorings G₁ (fun x ↦ L₂ (e x))).card =
      (properListColorings G₂ L₂).card := by simpa using hcard (fun _ ↦ True)
  simp only [unpinnedMarginal_eq_div, h1, h2]

private lemma root_ssm_from_children {q Δ n : ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ)) (hq : (q : ℝ) = (1 + η) * (Δ : ℝ))
    {Lr : Finset (Fin q)} {c : Fin q} (hc : c ∈ Lr) {ι : Type*} (I : Finset ι)
    (hIΔ : I.card ≤ Δ) (hILr : (I.card : ℝ) + η * (Δ : ℝ) ≤ (Lr.card : ℝ))
    (pw pw' : ι → ℝ → Fin q → ℝ)
    (hcurve : ∀ w ∈ I, IsChildInterpCurve (η * (Δ : ℝ)) η n (pw w 0) (pw w 1) (pw w) (pw' w))
    (hlb0 : (1 - 1 / (η * (Δ : ℝ) + 1)) ^ (Δ : ℝ) / (q : ℝ) ≤
      treeRecStep Lr I (fun w ↦ pw w 0) c) :
    |treeRecStep Lr I (fun w ↦ pw w 1) c / treeRecStep Lr I (fun w ↦ pw w 0) c - 1| ≤
      clmmC_SSM q Δ η * (Real.exp (-η / 4)) ^ (n + 2) := by
  set M0 : ℝ := η * (Δ : ℝ)
  have hΔ_pos : (0 : ℝ) < Δ := lt_of_lt_of_le (by positivity) hΔ_lb
  have hq_pos : (0 : ℝ) < q := by nlinarith
  have hM0_ge : 7 / η ≤ M0 := by
    dsimp only [M0]; rw [div_le_iff₀ hη₀]; rw [div_le_iff₀ (sq_pos_of_pos hη₀)] at hΔ_lb; nlinarith
  have hM0_pos : 0 < M0 := lt_of_lt_of_le (by positivity) hM0_ge
  have h1m0_pos : 0 < 1 - 1 / (M0 + 1) := by
    linarith [show 1 / (M0 + 1) < 1 by rw [div_lt_one (by linarith)]; linarith]
  let pr : ℝ → Fin q → ℝ := fun t ↦ treeRecStep Lr I (fun w ↦ pw w t)
  let pr' : ℝ → Fin q → ℝ := fun t a ↦ ∑ w ∈ I, treeJacStep (pr t) (pw w t) (pw' w t) a
  set xr : ℝ := (I.card : ℝ) / (Lr.card : ℝ)
  have hLr_pos : (0 : ℝ) < Lr.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c, hc⟩)
  have hxr0 : 0 ≤ xr := by positivity
  have hxr1 : xr ≤ 1 / (1 + η) := by
    rw [div_le_div_iff₀ hLr_pos (by linarith)]
    have : (I.card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hIΔ
    linarith [show (I.card : ℝ) * η ≤ M0 by dsimp only [M0]; nlinarith]
  have hZ_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Lr.card : ℝ) * Real.exp (-xr * (1 + 1 / (2 * M0))) ≤
        treeRecZ Lr I (fun w ↦ pw w t) := fun t ht ↦ by
    simpa only [xr, neg_div] using treeRecZ_ge_card_mul_exp Lr ⟨c, hc⟩ I hM0_pos
      (fun w hw a ↦ ((hcurve w hw).2.2.2.1 t ht a).1)
      (fun w hw a ↦ ((hcurve w hw).2.2.2.1 t ht a).2)
      (fun w hw ↦ (hcurve w hw).2.2.2.2.1 t ht)
  set B_deriv : ℝ := 2 * Real.sqrt 2 * Real.sqrt ((1 + 1 / M0) * (1 + 1 / (2 * M0))) *
      Real.sqrt (xr * (1 - xr)) / Real.sqrt M0 *
      Real.exp (xr * (1 + 1 / (2 * M0)) - 1 / 2) * (Real.exp (-η / 4)) ^ n
  have hderiv_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖pr' t c‖ ≤ B_deriv := fun t ht ↦ by
    set Z := treeRecZ Lr I (fun w ↦ pw w t)
    have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) (hZ_exp t ht)
    have h1p : ∀ w ∈ I, ∀ a, 0 < 1 - pw w t a := fun w hw a ↦ by
      linarith [((hcurve w hw).2.2.2.1 t ht a).2,
        show 1 / (M0 + 1) < 1 by rw [div_lt_one (by linarith)]; linarith]
    have hpr_nn : ∀ a, 0 ≤ pr t a := fun a ↦
      div_nonneg (treeRecWeight_nonneg _ _ (fun w hw b ↦ by linarith [h1p w hw b]) a) hZpos.le
    have hpr_le : pr t c ≤ 1 / Z :=
      treeRecStep_le_inv_Z Lr I (fun w hw a ↦ ((hcurve w hw).2.2.2.1 t ht a).1)
        (fun w hw a ↦ by linarith [h1p w hw a]) hZpos c
    have hsq1 : (pr' t c) ^ 2 ≤ pr t c * chiSqNorm (pr t) (pr' t) :=
      sq_le_mul_chiSqNorm (φ := pr' t) hpr_nn
        (fun a ha ↦ Finset.sum_eq_zero fun w _ ↦ by rw [treeJacStep_eq_sub, ha, zero_mul]) c
    have hc1 := chiSqNorm_sum_treeJacStep_le_sharp Lr I hM0_pos
      (fun w hw a ↦ ((hcurve w hw).2.2.2.1 t ht a).1)
      (fun w hw a ↦ ((hcurve w hw).2.2.2.1 t ht a).2) hZpos
      (fun w hw a ha ↦ (hcurve w hw).2.2.2.2.2.1 t ht a ha)
    have hsum_chi : ∑ w ∈ I, chiSqNorm (pw w t) (pw' w t) ≤
        (I.card : ℝ) * (8 * (Real.exp (-η / 2)) ^ n) :=
      (Finset.sum_le_sum fun w hw ↦ (hcurve w hw).2.2.2.2.2.2 t ht).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hIZ2 : (I.card : ℝ) / Z ^ 2 ≤
        (xr * (1 - xr) / M0) * Real.exp (2 * (xr * (1 + 1 / (2 * M0)))) := by
      have hZ2 := pow_le_pow_left₀ (by positivity) (hZ_exp t ht) 2
      have hIL2 : (I.card : ℝ) / (Lr.card : ℝ) ^ 2 ≤ xr * (1 - xr) / M0 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hLr_pos) hM0_pos,
          show xr * (1 - xr) * (Lr.card : ℝ) ^ 2 =
            (I.card : ℝ) * ((Lr.card : ℝ) - (I.card : ℝ)) by dsimp only [xr]; field_simp]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      calc (I.card : ℝ) / Z ^ 2
          ≤ (I.card : ℝ) / ((Lr.card : ℝ) * Real.exp (-xr * (1 + 1 / (2 * M0)))) ^ 2 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hZ2
        _ = ((I.card : ℝ) / (Lr.card : ℝ) ^ 2) * Real.exp (2 * (xr * (1 + 1 / (2 * M0)))) := by
            rw [mul_pow, ← Real.exp_nat_mul,
              show ((2 : ℕ) : ℝ) * (-xr * (1 + 1 / (2 * M0))) =
                -(2 * (xr * (1 + 1 / (2 * M0)))) by push_cast; ring, Real.exp_neg]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hIL2 (Real.exp_pos _).le
    have h1xr : 0 ≤ xr * (1 - xr) :=
      mul_nonneg hxr0 (by linarith [hxr1.trans (by rw [div_le_one (by linarith)]; linarith)])
    have hb_sq : B_deriv ^ 2 = ((1 + 1 / M0) * (1 + 1 / (2 * M0)) / Real.exp 1) *
        ((xr * (1 - xr) / M0) * Real.exp (2 * (xr * (1 + 1 / (2 * M0))))) *
        (8 * (Real.exp (-η / 2)) ^ n) := by
      dsimp only [B_deriv]; rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity), Real.sq_sqrt h1xr,
        Real.sq_sqrt hM0_pos.le, ← Real.exp_nat_mul, ← pow_mul, mul_comm n 2, pow_mul,
        ← Real.exp_nat_mul (-η / 4), show ((2 : ℕ) : ℝ) * (xr * (1 + 1 / (2 * M0)) - 1 / 2) =
          2 * (xr * (1 + 1 / (2 * M0))) - 1 by push_cast; ring,
        Real.exp_sub, show ((2 : ℕ) : ℝ) * (-η / 4) = -η / 2 by push_cast; ring]; field_simp; ring
    have hsq_bd : (pr' t c) ^ 2 ≤ B_deriv ^ 2 := by
      rw [hb_sq]
      calc (pr' t c) ^ 2
          ≤ (1 / Z) * (((1 + 1 / M0) * (1 + 1 / (2 * M0)) / (Real.exp 1 * Z)) *
              ((I.card : ℝ) * (8 * (Real.exp (-η / 2)) ^ n))) :=
            hsq1.trans (mul_le_mul hpr_le
              (hc1.trans (mul_le_mul_of_nonneg_left hsum_chi (by positivity)))
              (chiSqNorm_nonneg hpr_nn _) (by positivity))
        _ = ((1 + 1 / M0) * (1 + 1 / (2 * M0)) / Real.exp 1) * ((I.card : ℝ) / Z ^ 2) *
              (8 * (Real.exp (-η / 2)) ^ n) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hIZ2 (by positivity)) (by positivity)
    have hB_nn : 0 ≤ B_deriv := by
      have : 0 ≤ 1 - xr := by linarith [hxr1.trans (by rw [div_le_one (by linarith)]; linarith)]
      dsimp only [B_deriv]; positivity
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hsq_bd).trans_eq (Real.sqrt_sq hB_nn)
  have hmvt : |pr 1 c - pr 0 c| ≤ B_deriv := by
    rw [← Real.norm_eq_abs]
    exact norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht ↦ (hasDerivAt_treeRecStep Lr I pw pw' t
        (fun w hw a ↦ (hcurve w hw).2.2.1 t ht a)
        (fun w hw a ↦ by linarith [((hcurve w hw).2.2.2.1 t ht a).2,
          show 1 / (M0 + 1) < 1 by rw [div_lt_one (by linarith)]; linarith])
        (lt_of_lt_of_le (by positivity) (hZ_exp t ht)).ne' c).hasDerivWithinAt)
      (fun t ht ↦ hderiv_le t ⟨ht.1, ht.2.le⟩)
  have hp0_pos : 0 < pr 0 c := lt_of_lt_of_le (by positivity) hlb0
  rw [show pr 1 c / pr 0 c - 1 = (pr 1 c - pr 0 c) / pr 0 c by field_simp,
    abs_div, abs_of_pos hp0_pos]
  have hB_nn : 0 ≤ B_deriv := (abs_nonneg _).trans hmvt
  have hrc := root_ssm_constant_le hη₀ hη₁ hM0_ge rfl hxr0 hxr1
  calc |pr 1 c - pr 0 c| / pr 0 c
      ≤ B_deriv / ((1 - 1 / (M0 + 1)) ^ (Δ : ℝ) / (q : ℝ)) :=
        (div_le_div_of_nonneg_right hmvt hp0_pos.le).trans
          (div_le_div_of_nonneg_left hB_nn (by positivity) hlb0)
    _ = ((q : ℝ) / Real.sqrt M0 * Real.exp (1 / η)) *
          (2 * Real.sqrt 2 * Real.sqrt ((1 + 1 / M0) * (1 + 1 / (2 * M0))) *
            Real.sqrt (xr * (1 - xr)) * Real.exp (xr * (1 + 1 / (2 * M0)) - 1 / 2) *
            (Real.exp (-1 / η) / (1 - 1 / (M0 + 1)) ^ (Δ : ℝ))) *
          (Real.exp (-η / 4)) ^ n := by
        set K := 2 * Real.sqrt 2 * Real.sqrt ((1 + 1 / M0) * (1 + 1 / (2 * M0))) *
          Real.sqrt (xr * (1 - xr)) * Real.exp (xr * (1 + 1 / (2 * M0)) - 1 / 2)
        have hB_eq : B_deriv = K / Real.sqrt M0 * (Real.exp (-η / 4)) ^ n := by
          dsimp only [B_deriv, K]; ring
        have he1 : Real.exp (1 / η) * Real.exp (-1 / η) = 1 := by
          rw [← Real.exp_add, show 1 / η + -1 / η = 0 by ring, Real.exp_zero]
        rw [hB_eq, div_div_eq_mul_div,
          show K / Real.sqrt M0 * Real.exp (-η / 4) ^ n * (q : ℝ) / (1 - 1 / (M0 + 1)) ^ (Δ : ℝ) =
            ((q : ℝ) / Real.sqrt M0) * (Real.exp (1 / η) * Real.exp (-1 / η)) *
              (K / (1 - 1 / (M0 + 1)) ^ (Δ : ℝ)) * Real.exp (-η / 4) ^ n by rw [he1]; ring]
        ring
    _ ≤ ((q : ℝ) / Real.sqrt M0 * Real.exp (1 / η)) *
          (2 * Real.exp (-η / 4)) * (Real.exp (-η / 4)) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrc (by positivity)) (by positivity)
    _ = clmmC_SSM q Δ η * (Real.exp (-η / 4)) ^ (n + 2) := by
        change _ = (2 * (q : ℝ) / Real.sqrt (η * (Δ : ℝ)) * Real.exp (1 / η + η / 4)) *
          (Real.exp (-η / 4)) ^ (n + 2)
        have he : Real.exp (1 / η + η / 4) * Real.exp (-η / 4) = Real.exp (1 / η) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [pow_succ, pow_succ]; dsimp only [M0]
        calc (q : ℝ) / Real.sqrt (η * (Δ : ℝ)) * Real.exp (1 / η) *
              (2 * Real.exp (-η / 4)) * Real.exp (-η / 4) ^ n
            = 2 * (q : ℝ) / Real.sqrt (η * (Δ : ℝ)) *
                (Real.exp (1 / η + η / 4) * Real.exp (-η / 4)) *
                Real.exp (-η / 4) * Real.exp (-η / 4) ^ n := by rw [he]; ring
          _ = _ := by ring

private lemma unpinned_tree_ssm_marg_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q : ℕ}
    (L : V → Finset (Fin q)) (r : V) (n : ℕ) (c : Fin q)
    {S : Finset V} (hmem_S : ∀ x : V, x ∈ S ↔ T.dist r x = n + 2)
    {B : Set V} [DecidablePred (· ∈ B)] (hB : ∀ x, x ∈ B ↔ T.dist r x < n + 2)
    (hrB : r ∈ B) (π : S → Fin q) (hπ : IsFeasiblePinning T L S π) :
    listColoringMarginal T L S π r c =
      unpinnedMarginal (T.induce B) (fun x ↦ effectiveList T L S π x.1) ⟨r, hrB⟩ c := by
  have hrS : r ∉ S := by rw [hmem_S]; simp
  rw [listColoringMarginal_eq_induce hπ hrS c]
  let H := T.induce {x : V | x ∉ S}
  let B' : Set {x : V | x ∉ S} := {x | x.1 ∈ B}
  have hNeH : (properListColorings H (fun x ↦ effectiveList T L S π x.1)).Nonempty := by
    have h1 := card_pinExtensions_eq_unpinned hπ (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
    simp only [Finset.filter_true] at h1
    obtain ⟨f, hf, hfp⟩ := hπ
    rw [← Finset.card_pos, ← h1]
    exact Finset.card_pos.mpr
      ⟨f, Finset.mem_filter.mpr ⟨mem_properListColorings.mpr hf, fun a ↦ hfp a⟩⟩
  have hclosed : ∀ x ∈ B', ∀ y, H.Adj x y → y ∈ B' := fun x hx y hxy ↦ by
    have htri : T.dist r y.1 ≤ T.dist r x.1 + T.dist x.1 y.1 := hT.connected.dist_triangle
    have hadj : T.dist x.1 y.1 = 1 := dist_eq_one_iff_adj.mpr hxy
    have hyS : T.dist r y.1 ≠ n + 2 := fun h ↦ y.2 ((hmem_S y.1).mpr h)
    have hx' := (hB x.1).mp hx
    exact (hB y.1).mpr (by omega)
  rw [unpinnedMarginal_component_eq hNeH B' hclosed hrB c]
  let e : H.induce B' ≃g T.induce B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, fun h ↦ by
        have := (hB x.1).mp x.2; rw [hmem_S] at h; omega⟩, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  convert unpinnedMarginal_iso e (fun x ↦ effectiveList T L S π x.1) ⟨⟨r, hrS⟩, hrB⟩ c

private lemma unpinned_tree_ssm_deg_add {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (r : V) (n : ℕ)
    {S : Finset V} (hmem_S : ∀ x : V, x ∈ S ↔ T.dist r x = n + 2)
    {B : Set V} [DecidablePred (· ∈ B)] (hB : ∀ x, x ∈ B ↔ T.dist r x < n + 2) (x : B) :
    (T.induce B).degree x + (T.neighborFinset x.1 ∩ S).card ≤ T.degree x.1 := by
  classical
  let s₁ := ((T.induce B).neighborFinset x).map ⟨Subtype.val, Subtype.coe_injective⟩
  have hdisj : Disjoint s₁ (T.neighborFinset x.1 ∩ S) := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    rcases Finset.mem_map.mp hz₁ with ⟨⟨y, hyB⟩, _, rfl⟩
    have hyS := (hmem_S y).mp (Finset.mem_inter.mp hz₂).2
    have hyB' := (hB y).mp hyB
    omega
  have hsub : s₁ ∪ (T.neighborFinset x.1 ∩ S) ⊆ T.neighborFinset x.1 :=
    Finset.union_subset (fun z hz ↦ by
      rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
      exact (T.mem_neighborFinset _ _).mpr (((T.induce B).mem_neighborFinset x y).mp hy))
      Finset.inter_subset_left
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hc

/-- Unpinned multi-boundary strong spatial mixing on trees (`prop:SSM-TID-on-tree`, SSM part). -/
theorem unpinned_tree_ssm {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q Δ : ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ))
    (hq : (q : ℝ) = (1 + η) * (Δ : ℝ))
    (L : V → Finset (Fin q)) (hΔ : ∀ x : V, T.degree x ≤ Δ)
    (hL : ∀ x : V, T.degree x + (q - Δ) ≤ (L x).card)
    (r : V) {c : Fin q} (hc : c ∈ L r) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (σ τ : sphereFinset T r ℓ → Fin q)
    (hσ : IsFeasiblePinning T L (sphereFinset T r ℓ) σ)
    (hτ : IsFeasiblePinning T L (sphereFinset T r ℓ) τ) :
    0 < listColoringMarginal T L (sphereFinset T r ℓ) σ r c ∧
    0 < listColoringMarginal T L (sphereFinset T r ℓ) τ r c ∧
    |listColoringMarginal T L (sphereFinset T r ℓ) σ r c /
      listColoringMarginal T L (sphereFinset T r ℓ) τ r c - 1| ≤
      clmmC_SSM q Δ η * (Real.exp (-η / 4)) ^ ℓ := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 2 := ⟨ℓ - 2, by omega⟩
  let S := sphereFinset T r (n + 2)
  set M : ℕ := q - Δ
  set M0 : ℝ := η * (Δ : ℝ)
  have hΔ_pos : (0 : ℝ) < Δ := lt_of_lt_of_le (by positivity) hΔ_lb
  have hq_ge_Δ : Δ ≤ q := by exact_mod_cast (by nlinarith : (Δ : ℝ) ≤ (q : ℝ))
  have hM_eq : (M : ℝ) = M0 := by dsimp only [M, M0]; rw [Nat.cast_sub hq_ge_Δ]; linarith
  have hM0_ge : 7 / η ≤ M0 := by
    dsimp only [M0]; rw [div_le_iff₀ hη₀]
    rw [div_le_iff₀ (sq_pos_of_pos hη₀)] at hΔ_lb; nlinarith
  have hM0_pos : 0 < M0 := lt_of_lt_of_le (by positivity) hM0_ge
  have h1m0_pos : 0 < 1 - 1 / (M0 + 1) := by
    linarith [show 1 / (M0 + 1) < 1 by rw [div_lt_one (by linarith)]; linarith]
  have hM1 : 1 ≤ M := by
    have : (7 : ℝ) < M :=
      lt_of_lt_of_le (by rw [lt_div_iff₀ hη₀]; linarith) (hM0_ge.trans hM_eq.symm.le)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ M)
  have hmem_S : ∀ x : V, x ∈ S ↔ T.dist r x = n + 2 := fun x ↦ by
    simp only [S, mem_sphereFinset_iff,
      edist_eq_length_of_isPath hT (treePath_isPath hT r x), length_treePath]
    exact ⟨fun h ↦ Nat.cast_injective (R := ℕ∞) h, fun h ↦ congr_arg ((↑) : ℕ → ℕ∞) h⟩
  let B : Set V := {x : V | T.dist r x < n + 2}
  have hrB : r ∈ B := by simp [B]
  let r₀ : B := ⟨r, hrB⟩; let TB := T.induce B
  have hTB : TB.IsTree := isTree_induce_of_path_closed hT hrB fun u hu x hx ↦ by
    rw [mem_treePath_iff_dist hT] at hx
    change T.dist r u < n + 2 at hu; change T.dist r x < n + 2; omega
  have hTB_dist : ∀ x : B, TB.dist r₀ x = T.dist r x.1 := fun x ↦ induce_dist_eq hT hTB r₀ x
  have hTB_r₀_lt : TB.dist r₀ r₀ < n + 1 := by simp
  have hmarg_eq : ∀ (π : S → Fin q), IsFeasiblePinning T L S π →
      listColoringMarginal T L S π r c =
        unpinnedMarginal TB (fun x ↦ effectiveList T L S π x.1) r₀ c := fun π hπ ↦
    unpinned_tree_ssm_marg_eq hT L r n c hmem_S (fun _ ↦ Iff.rfl) hrB π hπ
  have hdeg_TB_add : ∀ x : B, TB.degree x + (T.neighborFinset x.1 ∩ S).card ≤ T.degree x.1 :=
    fun x ↦ unpinned_tree_ssm_deg_add r n hmem_S (fun _ ↦ Iff.rfl) x
  have hΔ_TB : ∀ x : B, TB.degree x ≤ Δ := fun x ↦ by
    have := hdeg_TB_add x; have := hΔ x.1; omega
  have hslack_TB : ∀ (π : S → Fin q) (x : B),
      TB.degree x + M ≤ (effectiveList T L S π x.1).card := fun π x ↦ by
    have := hdeg_TB_add x; have := hL x.1
    have := effectiveList_card_add_ge (G := T) (L := L) S π x.1; omega
  have heff_eq_L : ∀ (π : S → Fin q) (x : B), TB.dist r₀ x < n + 1 →
      effectiveList T L S π x.1 = L x.1 := fun π x hx ↦ by
    rw [hTB_dist] at hx; ext a; simp only [mem_effectiveList_iff, and_iff_left_iff_imp]
    rintro _ ⟨z, hzS⟩ hadj _; dsimp only at hadj
    have htri : T.dist r z ≤ T.dist r x.1 + T.dist x.1 z := hT.connected.dist_triangle
    have := dist_eq_one_iff_adj.mpr hadj; have := (hmem_S z).mp hzS; omega
  let Lσ : B → Finset (Fin q) := fun x ↦ effectiveList T L S σ x.1
  let Lτ : B → Finset (Fin q) := fun x ↦ effectiveList T L S τ x.1
  have hLσ_r : Lσ r₀ = L r := heff_eq_L σ r₀ hTB_r₀_lt
  have hLτ_r : Lτ r₀ = L r := heff_eq_L τ r₀ hTB_r₀_lt
  have hlb_root : ∀ (π : S → Fin q), (1 - 1 / (M0 + 1)) ^ (Δ : ℝ) / (q : ℝ) ≤
      unpinnedMarginal TB (fun x ↦ effectiveList T L S π x.1) r₀ c := fun π ↦ by
    have hb := ((tree_root_marginal_bounds hTB (fun x ↦ effectiveList T L S π x.1) r₀ hM1 hM1
      (fun x _ ↦ hslack_TB π x) (hslack_TB π r₀)).2.2.2 c
        (by rw [heff_eq_L π r₀ hTB_r₀_lt]; exact hc)).2
    rw [heff_eq_L π r₀ hTB_r₀_lt, hM_eq] at hb
    have hpow : (1 - 1 / (M0 + 1)) ^ (Δ : ℝ) ≤ (1 - 1 / (M0 + 1)) ^ TB.degree r₀ := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_of_le_one h1m0_pos.le (by linarith [show 0 < 1 / (M0 + 1) by positivity])
        (hΔ_TB r₀)
    have hcard_q : (((L r).card : ℕ) : ℝ) ≤ (q : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (L r))
    have hLr_pos : (0 : ℝ) < (L r).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c, hc⟩)
    exact (div_le_div_of_nonneg_left (by positivity) hLr_pos hcard_q).trans
      ((div_le_div_of_nonneg_right hpow hLr_pos.le).trans hb)
  have hq_pos : (0 : ℝ) < q := by nlinarith
  refine ⟨by rw [hmarg_eq σ hσ]; exact lt_of_lt_of_le (by positivity) (hlb_root σ),
    by rw [hmarg_eq τ hτ]; exact lt_of_lt_of_le (by positivity) (hlb_root τ), ?_⟩
  let I := TB.neighborFinset r₀
  have hchild : ∀ w : {x // x ∈ I}, ∃ pw pw', IsChildInterpCurve M0 η n
      (unpinnedMarginal (TB.induce (subtreeVerts TB r₀ w.1)) (fun x ↦ Lτ x.1)
        ⟨w.1, mem_subtreeVerts_self hTB r₀ w.1⟩)
      (unpinnedMarginal (TB.induce (subtreeVerts TB r₀ w.1)) (fun x ↦ Lσ x.1)
        ⟨w.1, mem_subtreeVerts_self hTB r₀ w.1⟩) pw pw' := fun w ↦ by
    have hadj : TB.Adj r₀ w.1 := (TB.mem_neighborFinset r₀ w.1).mp w.2
    obtain ⟨hTw, hdist_eq, hΔw, hLwσ_0, hLwσ⟩ :=
      subtree_branch_props hTB hadj hΔ_TB (fun x _ ↦ hslack_TB σ x)
    obtain ⟨_, _, _, hLwτ_0, hLwτ⟩ :=
      subtree_branch_props hTB hadj hΔ_TB (fun x _ ↦ hslack_TB τ x)
    refine exists_tree_interp_curve hη₀ hη₁ hΔ_lb hM_eq.symm.le n hTw _
      (fun x ↦ by
        have h1 : T.dist r x.1.1 < n + 2 := x.1.2
        have := hTB_dist x.1; have := hdist_eq x; omega)
      (fun x ↦ Lσ x.1) (fun x ↦ Lτ x.1) hΔw hLwσ_0 hLwτ_0 hLwσ hLwτ
      (fun x hx ↦ by
        have hlt : TB.dist r₀ x.1 < n + 1 := by have := hdist_eq x; omega
        exact (heff_eq_L σ x.1 hlt).trans (heff_eq_L τ x.1 hlt).symm)
  let pw : B → ℝ → Fin q → ℝ := fun w ↦
    if hw : w ∈ I then (hchild ⟨w, hw⟩).choose else fun _ _ ↦ 0
  let pw' : B → ℝ → Fin q → ℝ := fun w ↦
    if hw : w ∈ I then (hchild ⟨w, hw⟩).choose_spec.choose else fun _ _ ↦ 0
  have hsp : ∀ w (hw : w ∈ I), IsChildInterpCurve M0 η n
      (unpinnedMarginal (TB.induce (subtreeVerts TB r₀ w)) (fun x ↦ Lτ x.1)
        ⟨w, mem_subtreeVerts_self hTB r₀ w⟩)
      (unpinnedMarginal (TB.induce (subtreeVerts TB r₀ w)) (fun x ↦ Lσ x.1)
        ⟨w, mem_subtreeVerts_self hTB r₀ w⟩) (pw w) (pw' w) := fun w hw ↦ by
    simpa only [pw, pw', hw, ↓reduceDIte] using (hchild ⟨w, hw⟩).choose_spec.choose_spec
  have hNeσ := card_properListColorings_nonempty_of_degree_lt TB Lσ fun x ↦ by
    dsimp only [Lσ]; have := hslack_TB σ x; omega
  have hNeτ := card_properListColorings_nonempty_of_degree_lt TB Lτ fun x ↦ by
    dsimp only [Lτ]; have := hslack_TB τ x; omega
  have hpr0 : treeRecStep (L r) I (fun w ↦ pw w 0) c = unpinnedMarginal TB Lτ r₀ c := by
    rw [tree_marginal_recursion hTB Lτ hNeτ r₀ c, hLτ_r]
    exact treeRecStep_congr_on (L r) I (fun w hw ↦ (hsp w hw).1) c
  have hpr1 : treeRecStep (L r) I (fun w ↦ pw w 1) c = unpinnedMarginal TB Lσ r₀ c := by
    rw [tree_marginal_recursion hTB Lσ hNeσ r₀ c, hLσ_r]
    exact treeRecStep_congr_on (L r) I (fun w hw ↦ (hsp w hw).2.1) c
  rw [hmarg_eq σ hσ, hmarg_eq τ hτ]
  change |unpinnedMarginal TB Lσ r₀ c / unpinnedMarginal TB Lτ r₀ c - 1| ≤ _
  rw [← hpr1, ← hpr0]
  refine root_ssm_from_children hη₀ hη₁ hΔ_lb hq hc I (hΔ_TB r₀) ?_ pw pw'
    (fun w hw ↦ by
      have h := hsp w hw
      exact ⟨rfl, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
    (hpr0.symm ▸ hlb_root τ)
  have h2 : TB.degree r₀ + M ≤ (L r).card := hLσ_r ▸ hslack_TB σ r₀
  rw [SimpleGraph.degree] at h2
  linarith [show (I.card : ℝ) + (M : ℝ) ≤ ((L r).card : ℝ) by exact_mod_cast h2]

end TreeInterpolationAndSSM

end Papers.arxiv_2610_25391
