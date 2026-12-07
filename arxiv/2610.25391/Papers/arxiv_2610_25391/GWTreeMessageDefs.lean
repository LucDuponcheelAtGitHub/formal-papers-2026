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

public import Papers.arxiv_2610_25391.GWBlockTree

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Marked Galton–Watson and Block-Tree Message Definitions and Depth Splitting

Formalizes the infinite-horizon marked Galton–Watson tree message passing recursion
`φ_{ℓ, S}` (`gwTreeMsgCut`, `gwTreeMsgX`, `gwTreeMsgY`) from
`section/coupling-independence.tex` (lines 673–710), together
with the block-tree near-mark event `blockNearMarkEvent` (`\mathcal{E}`), the bound
`p_{\mathcal{E}} \le \delta (1 + m + m^2)` (`prop:block-message-bound`, part 1), cumulative
costs `blockCumCost`, depth-unfolding bounds, and the depth-$j$ prefix/frontier tree-splitting
measure identity (`splitAtDepth_map`).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.gwNodeIsBad`, `Papers.arxiv_2610_25391.gwNodeIsBadPlus`,
  `Papers.arxiv_2610_25391.gwTreeMsgCut`, `Papers.arxiv_2610_25391.gwTreeMsgCutX`,
  `Papers.arxiv_2610_25391.gwTreeMsgCutY`, `Papers.arxiv_2610_25391.gwTreeMsgX`,
  `Papers.arxiv_2610_25391.gwTreeMsgY`: marked Galton–Watson tree message passing recursion.
- `Papers.arxiv_2610_25391.blockNearMarkEvent`,
  `Papers.arxiv_2610_25391.blockNearMarkEvent_prob_le`,
  `Papers.arxiv_2610_25391.blockCumCost`,
  `Papers.arxiv_2610_25391.blockTreeMsgCutX_compl_le`,
  `Papers.arxiv_2610_25391.blockTreeMsgCutY_compl_le`,
  `Papers.arxiv_2610_25391.blockTreeMsgCutY_le_depthThree`,
  `Papers.arxiv_2610_25391.splitAtDepth_map`.

## Source correspondence

`appendix/Poisson-estimation.tex` and
`section/coupling-independence.tex` (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology Matrix

/-! ### 1. Marked Galton–Watson Tree Message Passing (`φ_{ℓ, S}`, `X`, `Y`) -/

section GWTreeMessages

private lemma msgStep_mono_bad {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (b₁ b₂ : Bool)
    (hb : b₁ = true → b₂ = true) (n : ℕ) {f g : ℕ → ℝ}
    (hg0 : ∀ i ∈ Finset.range n, 0 ≤ g i) (hfg : ∀ i ∈ Finset.range n, f i ≤ g i) :
    (if b₁ then ∑ i ∈ Finset.range n, f i else β * (Finset.range n).fold max 0 f) ≤
      (if b₂ then ∑ i ∈ Finset.range n, g i else β * (Finset.range n).fold max 0 g) := by
  have hfold : (Finset.range n).fold max 0 f ≤ (Finset.range n).fold max 0 g :=
    (Finset.fold_max_le _).mpr ⟨(Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl),
      fun i hi ↦ (hfg i hi).trans ((Finset.le_fold_max _).mpr (Or.inr ⟨i, hi, le_rfl⟩))⟩
  cases hb1 : b₁
  · cases hb2 : b₂
    · exact mul_le_mul_of_nonneg_left hfold hβ0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((mul_le_of_le_one_left ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)) hβ1).trans
        hfold).trans ((Finset.fold_max_le _).mpr
          ⟨Finset.sum_nonneg hg0, fun i hi ↦ Finset.single_le_sum hg0 hi⟩)
  · simp only [hb hb1, ↓reduceIte]; exact Finset.sum_le_sum hfg

/-- Bad-node indicator on a Galton–Watson tree: `u` is marked bad in `B` if there is an alive
high-degree node `v` with `D - 3 < ω v` at tree distance at most `r` from `u`. -/
def gwNodeIsBad (D r : ℕ) (ω : List ℕ → ℕ) (u : List ℕ) : Bool :=
  decide (((ulamHarrisBallFinset ω (u.length + r)).filter
    (fun v ↦ decide (D - 3 < ω v && ulamHarrisTreeDist u v ≤ r))).Nonempty)

/-- Extended bad-node indicator `B^+ = B ∪ {u | depth(u) < 2 * L_b}` on a GW tree. -/
def gwNodeIsBadPlus (D r L_b : ℕ) (ω : List ℕ → ℕ) (u : List ℕ) : Bool :=
  gwNodeIsBad D r ω u || decide (u.length < 2 * L_b)

/-- Characterization of `gwNodeIsBad D r ω u = true`. -/
theorem gwNodeIsBad_eq_true_iff (D r : ℕ) (ω : List ℕ → ℕ) (u : List ℕ) :
    gwNodeIsBad D r ω u = true ↔
      ∃ v : List ℕ, ulamHarrisAlive ω v = true ∧ D - 3 < ω v ∧ ulamHarrisTreeDist u v ≤ r := by
  rw [gwNodeIsBad, decide_eq_true_eq, Finset.Nonempty]
  simp only [Finset.mem_filter, mem_ulamHarrisBallFinset, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨v, ⟨_, hv⟩, hdeg, hdist⟩ ↦ ⟨v, hv, hdeg, hdist⟩, fun ⟨v, hv, hdeg, hdist⟩ ↦ ?_⟩
  have := List.commonPrefixLength_le_length_left u v
  have := List.commonPrefixLength_le_length_right u v
  exact ⟨v, ⟨by rw [ulamHarrisTreeDist_def] at hdist; omega, hv⟩, hdeg, hdist⟩

/-- Characterization of `gwNodeIsBadPlus D r L_b ω u = true`. -/
theorem gwNodeIsBadPlus_eq_true_iff (D r L_b : ℕ) (ω : List ℕ → ℕ) (u : List ℕ) :
    gwNodeIsBadPlus D r L_b ω u = true ↔
      gwNodeIsBad D r ω u = true ∨ u.length < 2 * L_b := by simp [gwNodeIsBadPlus]

/-- Measurability of `fun ω ↦ ulamHarrisAlive ω u` on `List ℕ → ℕ`. -/
theorem measurable_ulamHarrisAlive' :
    ∀ u : List ℕ, Measurable (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω u)
  | [] => by simp_rw [ulamHarrisAlive_nil]; exact measurable_const
  | i :: u => by
    simp_rw [ulamHarrisAlive_cons]
    exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp
      (((measurable_of_countable (fun k : ℕ ↦ decide (i < k))).comp (measurable_pi_apply [])).prodMk
        ((measurable_ulamHarrisAlive' u).comp (measurable_ulamHarrisShift [i])))

/-- Measurability of `gwNodeIsBad D r · u` on `List ℕ → ℕ`. -/
@[fun_prop]
theorem measurable_gwNodeIsBad (D r : ℕ) (u : List ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ gwNodeIsBad D r ω u) := by
  refine measurable_to_bool ?_
  rw [show (fun ω : List ℕ → ℕ ↦ gwNodeIsBad D r ω u) ⁻¹' {true} =
      ⋃ v ∈ {v : List ℕ | ulamHarrisTreeDist u v ≤ r},
        ((fun ω ↦ ulamHarrisAlive ω v) ⁻¹' {true} ∩ (fun ω ↦ ω v) ⁻¹' Set.Ioi (D - 3)) by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, gwNodeIsBad_eq_true_iff,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, exists_prop]; tauto]
  exact MeasurableSet.biUnion (Set.to_countable _) fun v _ ↦
    ((measurable_ulamHarrisAlive' v) (measurableSet_singleton true)).inter
      ((measurable_pi_apply v) measurableSet_Ioi)

/-- Measurability of `gwNodeIsBadPlus D r L_b · u` on `List ℕ → ℕ`. -/
@[fun_prop]
theorem measurable_gwNodeIsBadPlus (D r L_b : ℕ) (u : List ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ gwNodeIsBadPlus D r L_b ω u) :=
  (measurable_of_countable (fun b : Bool ↦ b || decide (u.length < 2 * L_b))).comp
    (measurable_gwNodeIsBad D r u)

/-- Finite-horizon marked Galton–Watson tree message passing `φ_{ℓ, S}` at node `u`. -/
@[expose] noncomputable def gwTreeMsgCut (α : ℝ) (D R : ℕ) (ω : List ℕ → ℕ)
    (isBad : List ℕ → Bool) : ℕ → List ℕ → ℝ
  | 0, _ => 0
  | ℓ + 1, u =>
    2 * ((D : ℝ) ^ R + 1) +
      if isBad u then ∑ i ∈ Finset.range (ω u), gwTreeMsgCut α D R ω isBad ℓ (u ++ [i])
      else α * (Finset.range (ω u)).fold max 0 (fun i ↦ gwTreeMsgCut α D R ω isBad ℓ (u ++ [i]))

/-- Zero-horizon value of `gwTreeMsgCut`. -/
@[simp]
lemma gwTreeMsgCut_zero (α : ℝ) (D R : ℕ) (ω : List ℕ → ℕ) (isBad : List ℕ → Bool)
    (u : List ℕ) : gwTreeMsgCut α D R ω isBad 0 u = 0 := by rfl

/-- Step equation for `gwTreeMsgCut` at horizon `ℓ + 1`. -/
lemma gwTreeMsgCut_succ (α : ℝ) (D R : ℕ) (ω : List ℕ → ℕ) (isBad : List ℕ → Bool)
    (ℓ : ℕ) (u : List ℕ) :
    gwTreeMsgCut α D R ω isBad (ℓ + 1) u =
      2 * ((D : ℝ) ^ R + 1) +
        if isBad u then ∑ i ∈ Finset.range (ω u), gwTreeMsgCut α D R ω isBad ℓ (u ++ [i])
        else α * (Finset.range (ω u)).fold max 0
          (fun i ↦ gwTreeMsgCut α D R ω isBad ℓ (u ++ [i])) := by rfl

/-- Finite-horizon GW root message `φ_{ℓ - 1, B}(α; ρ)` (`gwTreeMsgCutX`). -/
@[expose] noncomputable def gwTreeMsgCutX (α : ℝ) (D R r ℓ : ℕ) (ω : List ℕ → ℕ) : ℝ :=
  gwTreeMsgCut α D R ω (gwNodeIsBad D r ω) ℓ []

/-- Definitional equation for `gwTreeMsgCutX`. -/
lemma gwTreeMsgCutX_def (α : ℝ) (D R r ℓ : ℕ) (ω : List ℕ → ℕ) :
    gwTreeMsgCutX α D R r ℓ ω = gwTreeMsgCut α D R ω (gwNodeIsBad D r ω) ℓ [] := rfl

/-- Finite-horizon GW root message `φ_{ℓ - 1, B^+}(α; ρ)` (`gwTreeMsgCutY`). -/
@[expose] noncomputable def gwTreeMsgCutY (α : ℝ) (D R r ℓ : ℕ) (ω : List ℕ → ℕ) : ℝ :=
  gwTreeMsgCut α D R ω (gwNodeIsBadPlus D r (blockLen α r) ω) ℓ []

/-- Definitional equation for `gwTreeMsgCutY`. -/
lemma gwTreeMsgCutY_def (α : ℝ) (D R r ℓ : ℕ) (ω : List ℕ → ℕ) :
    gwTreeMsgCutY α D R r ℓ ω =
      gwTreeMsgCut α D R ω (gwNodeIsBadPlus D r (blockLen α r) ω) ℓ [] := rfl

/-- Infinite-horizon GW root message `X = lim_{ℓ → ∞} φ_{ℓ, B}(α; ρ)` in `ℝ≥0∞`. -/
noncomputable def gwTreeMsgX (α : ℝ) (D R r : ℕ) (ω : List ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ ℓ : ℕ, ENNReal.ofReal (gwTreeMsgCutX α D R r ℓ ω)

/-- Definitional equation for `gwTreeMsgX`. -/
lemma gwTreeMsgX_def (α : ℝ) (D R r : ℕ) (ω : List ℕ → ℕ) :
    gwTreeMsgX α D R r ω = ⨆ ℓ : ℕ, ENNReal.ofReal (gwTreeMsgCutX α D R r ℓ ω) := by rfl

/-- Infinite-horizon GW root message `Y = lim_{ℓ → ∞} φ_{ℓ, B^+}(α; ρ)` in `ℝ≥0∞`. -/
noncomputable def gwTreeMsgY (α : ℝ) (D R r : ℕ) (ω : List ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ ℓ : ℕ, ENNReal.ofReal (gwTreeMsgCutY α D R r ℓ ω)

/-- Definitional equation for `gwTreeMsgY`. -/
lemma gwTreeMsgY_def (α : ℝ) (D R r : ℕ) (ω : List ℕ → ℕ) :
    gwTreeMsgY α D R r ω = ⨆ ℓ : ℕ, ENNReal.ofReal (gwTreeMsgCutY α D R r ℓ ω) := by rfl

/-- Nonnegativity of `gwTreeMsgCut` for `0 ≤ α`. -/
theorem gwTreeMsgCut_nonneg {α : ℝ} (hα0 : 0 ≤ α) (D R : ℕ) (ω : List ℕ → ℕ)
    (isBad : List ℕ → Bool) : ∀ (ℓ : ℕ) (u : List ℕ), 0 ≤ gwTreeMsgCut α D R ω isBad ℓ u
  | 0, _ => le_rfl
  | ℓ + 1, u => by
    rw [gwTreeMsgCut]; split_ifs
    · exact add_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ gwTreeMsgCut_nonneg hα0 D R ω isBad ℓ _)
    · exact add_nonneg (by positivity)
        (mul_nonneg hα0 ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)))

/-- Monotonicity of `gwTreeMsgCut` in the horizon `ℓ`. -/
theorem gwTreeMsgCut_mono {α : ℝ} (hα0 : 0 ≤ α) (D R : ℕ) (ω : List ℕ → ℕ)
    (isBad : List ℕ → Bool) : ∀ {ℓ₁ ℓ₂ : ℕ}, ℓ₁ ≤ ℓ₂ → ∀ (u : List ℕ),
      gwTreeMsgCut α D R ω isBad ℓ₁ u ≤ gwTreeMsgCut α D R ω isBad ℓ₂ u
  | 0, ℓ₂, _, u => by simpa [gwTreeMsgCut] using gwTreeMsgCut_nonneg hα0 D R ω isBad ℓ₂ u
  | _ + 1, 0, h12, _ => by omega
  | ℓ₁ + 1, ℓ₂ + 1, h12, u => by
    have ih := fun v ↦ gwTreeMsgCut_mono hα0 D R ω isBad (Nat.succ_le_succ_iff.mp h12) v
    simp only [gwTreeMsgCut]; split_ifs
    · exact add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ih (u ++ [i]))
    · exact add_le_add le_rfl <| mul_le_mul_of_nonneg_left ((Finset.fold_max_le _).mpr
        ⟨(Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl), fun i hi ↦ (ih (u ++ [i])).trans
          ((Finset.le_fold_max _).mpr (Or.inr ⟨i, hi, le_rfl⟩))⟩) hα0

/-- Monotonicity of `gwTreeMsgCut` when enlarging the bad-node set `isBad`. -/
theorem gwTreeMsgCut_mono_bad {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (D R : ℕ) (ω : List ℕ → ℕ)
    {isBad₁ isBad₂ : List ℕ → Bool} (hbad : ∀ u, isBad₁ u = true → isBad₂ u = true) :
    ∀ (ℓ : ℕ) (u : List ℕ), gwTreeMsgCut α D R ω isBad₁ ℓ u ≤ gwTreeMsgCut α D R ω isBad₂ ℓ u
  | 0, _ => le_rfl
  | ℓ + 1, u => add_le_add le_rfl (msgStep_mono_bad hα0 hα1 (isBad₁ u) (isBad₂ u) (hbad u) (ω u)
      (fun _ _ ↦ gwTreeMsgCut_nonneg hα0 D R ω isBad₂ ℓ _)
      (fun _ _ ↦ gwTreeMsgCut_mono_bad hα0 hα1 D R ω hbad ℓ _))

/-- Monotone domination `gwTreeMsgCutX ≤ gwTreeMsgCutY` for `0 ≤ α ≤ 1`. -/
theorem gwTreeMsgCutX_le_gwTreeMsgCutY {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (D R r ℓ : ℕ) (ω : List ℕ → ℕ) : gwTreeMsgCutX α D R r ℓ ω ≤ gwTreeMsgCutY α D R r ℓ ω :=
  gwTreeMsgCut_mono_bad hα0 hα1 D R ω (fun u hu ↦ by simp [gwNodeIsBadPlus, hu]) ℓ []

/-- Monotone domination `gwTreeMsgX ≤ gwTreeMsgY` for `0 ≤ α ≤ 1`. -/
theorem gwTreeMsgX_le_gwTreeMsgY {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (D R r : ℕ) (ω : List ℕ → ℕ) : gwTreeMsgX α D R r ω ≤ gwTreeMsgY α D R r ω :=
  iSup_mono fun ℓ ↦ ENNReal.ofReal_le_ofReal (gwTreeMsgCutX_le_gwTreeMsgCutY hα0 hα1 D R r ℓ ω)

/-- Measurability of a random `Finset.range (m x)` maximum fold. -/
theorem measurable_fold_max {α : Type*} [MeasurableSpace α] {m : α → ℕ}
    (hm : Measurable m) (f : ℕ → α → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ (Finset.range (m x)).fold max (0 : ℝ) (f · x)) := by
  refine Measurable.comp (g := fun p : ℕ × α ↦ (Finset.range p.1).fold max (0 : ℝ) (f · p.2))
    (measurable_from_prod_countable_right fun k ↦ ?_) (hm.prodMk measurable_id)
  induction k with
  | zero => simp [measurable_const]
  | succ k ih =>
    rw [show (fun x : α ↦ (Finset.range (k + 1)).fold max (0 : ℝ) (f · x)) =
        fun x ↦ max (f k x) ((Finset.range k).fold max (0 : ℝ) (f · x)) from funext fun _ ↦ by
        rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]]
    exact (hf k).max ih

private lemma measurable_treeRec {α : Type*} [MeasurableSpace α] (cost : List ℕ → α → ℝ)
    (hcost : ∀ u, Measurable (cost u)) (deg : List ℕ → α → ℕ) (hdeg : ∀ u, Measurable (deg u))
    (bad : List ℕ → α → Bool) (hbad : ∀ u, Measurable (bad u)) (β : ℝ)
    (f : ℕ → List ℕ → α → ℝ) (hf0 : ∀ u x, f 0 u x = 0)
    (hfs : ∀ h u x, f (h + 1) u x = cost u x + if bad u x then
      ∑ i ∈ Finset.range (deg u x), f h (u ++ [i]) x
      else β * (Finset.range (deg u x)).fold max 0 (fun i ↦ f h (u ++ [i]) x)) :
    ∀ h u, Measurable (f h u)
  | 0, u => by rw [funext (hf0 u)]; exact measurable_const
  | h + 1, u => by
    have hchild (i : ℕ) := measurable_treeRec cost hcost deg hdeg bad hbad β f hf0 hfs h (u ++ [i])
    rw [funext (hfs h u)]
    exact (hcost u).add (Measurable.ite ((hbad u) (measurableSet_singleton true))
      (Measurable.comp (g := fun p : ℕ × α ↦ ∑ i ∈ Finset.range p.1, f h (u ++ [i]) p.2)
        (measurable_from_prod_countable_right fun k ↦
          Finset.measurable_sum (Finset.range k) fun i _ ↦ hchild i)
        ((hdeg u).prodMk measurable_id))
      (measurable_const.mul (measurable_fold_max (hdeg u) (fun i x ↦ f h (u ++ [i]) x) hchild)))

/-- Measurability of `gwTreeMsgCutX α D R r ℓ`. -/
@[fun_prop]
theorem measurable_gwTreeMsgCutX (α : ℝ) (D R r ℓ : ℕ) : Measurable (gwTreeMsgCutX α D R r ℓ) :=
  measurable_treeRec _ (fun _ ↦ measurable_const) _ measurable_pi_apply
    (fun u ω ↦ gwNodeIsBad D r ω u) (measurable_gwNodeIsBad D r) α
    (fun l u ω ↦ gwTreeMsgCut α D R ω (gwNodeIsBad D r ω) l u) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    ℓ []

/-- Measurability of `gwTreeMsgCutY α D R r ℓ`. -/
@[fun_prop]
theorem measurable_gwTreeMsgCutY (α : ℝ) (D R r ℓ : ℕ) : Measurable (gwTreeMsgCutY α D R r ℓ) :=
  measurable_treeRec _ (fun _ ↦ measurable_const) _ measurable_pi_apply
    (fun u ω ↦ gwNodeIsBadPlus D r (blockLen α r) ω u)
    (measurable_gwNodeIsBadPlus D r (blockLen α r)) α
    (fun l u ω ↦ gwTreeMsgCut α D R ω (gwNodeIsBadPlus D r (blockLen α r) ω) l u)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) ℓ []

/-- Measurability of `gwTreeMsgX α D R r`. -/
@[fun_prop]
theorem measurable_gwTreeMsgX (α : ℝ) (D R r : ℕ) : Measurable (gwTreeMsgX α D R r) :=
  Measurable.iSup fun ℓ ↦ ENNReal.measurable_ofReal.comp (measurable_gwTreeMsgCutX α D R r ℓ)

/-- Measurability of `gwTreeMsgY α D R r`. -/
@[fun_prop]
theorem measurable_gwTreeMsgY (α : ℝ) (D R r : ℕ) : Measurable (gwTreeMsgY α D R r) :=
  Measurable.iSup fun ℓ ↦ ENNReal.measurable_ofReal.comp (measurable_gwTreeMsgCutY α D R r ℓ)

/-- Monotone convergence of `ENNReal.ofReal (gwTreeMsgCutX ... ℓ ω)` to `gwTreeMsgX ... ω`. -/
theorem tendsto_ofReal_gwTreeMsgCutX {α : ℝ} (hα0 : 0 ≤ α) (D R r : ℕ) (ω : List ℕ → ℕ) :
    Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal (gwTreeMsgCutX α D R r ℓ ω)) atTop
      (𝓝 (gwTreeMsgX α D R r ω)) :=
  tendsto_atTop_iSup fun _ _ h ↦ ENNReal.ofReal_le_ofReal
    (gwTreeMsgCut_mono hα0 D R ω (gwNodeIsBad D r ω) h [])

/-- Monotone convergence of `ENNReal.ofReal (gwTreeMsgCutY ... ℓ ω)` to `gwTreeMsgY ... ω`. -/
theorem tendsto_ofReal_gwTreeMsgCutY {α : ℝ} (hα0 : 0 ≤ α) (D R r : ℕ) (ω : List ℕ → ℕ) :
    Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal (gwTreeMsgCutY α D R r ℓ ω)) atTop
      (𝓝 (gwTreeMsgY α D R r ω)) :=
  tendsto_atTop_iSup fun _ _ h ↦ ENNReal.ofReal_le_ofReal
    (gwTreeMsgCut_mono hα0 D R ω (gwNodeIsBadPlus D r (blockLen α r) ω) h [])

/-- Real convergence of `gwTreeMsgCutX` when `gwTreeMsgX α D R r ω ≠ ⊤`. -/
theorem tendsto_gwTreeMsgCutX_of_lt_top {α : ℝ} (hα0 : 0 ≤ α) (D R r : ℕ) {ω : List ℕ → ℕ}
    (hfin : gwTreeMsgX α D R r ω ≠ ⊤) :
    Tendsto (fun ℓ : ℕ ↦ gwTreeMsgCutX α D R r ℓ ω) atTop (𝓝 (gwTreeMsgX α D R r ω).toReal) :=
  ((ENNReal.continuousAt_toReal hfin).tendsto.comp
    (tendsto_ofReal_gwTreeMsgCutX hα0 D R r ω)).congr fun ℓ ↦
    ENNReal.toReal_ofReal (gwTreeMsgCut_nonneg hα0 D R ω _ ℓ [])

/-- Real convergence of `gwTreeMsgCutY` when `gwTreeMsgY α D R r ω ≠ ⊤`. -/
theorem tendsto_gwTreeMsgCutY_of_lt_top {α : ℝ} (hα0 : 0 ≤ α) (D R r : ℕ) {ω : List ℕ → ℕ}
    (hfin : gwTreeMsgY α D R r ω ≠ ⊤) :
    Tendsto (fun ℓ : ℕ ↦ gwTreeMsgCutY α D R r ℓ ω) atTop (𝓝 (gwTreeMsgY α D R r ω).toReal) :=
  ((ENNReal.continuousAt_toReal hfin).tendsto.comp
    (tendsto_ofReal_gwTreeMsgCutY hα0 D R r ω)).congr fun ℓ ↦
    ENNReal.toReal_ofReal (gwTreeMsgCut_nonneg hα0 D R ω _ ℓ [])

end GWTreeMessages

/-! ### 2. Block-Tree Quantities, Event $\mathcal{E}$, Cost Bounds, and Depth Splitting -/

section BlockTreeQuantities

/-- Discrete measurable space on `List ℕ`. -/
local instance instMeasurableSpaceListNat : MeasurableSpace (List ℕ) := ⊤
local instance instDiscreteMeasurableSpaceListNat : DiscreteMeasurableSpace (List ℕ) :=
  ⟨fun _ ↦ trivial⟩

/-- Sample space `(List ℕ → ℕ) × (List ℕ → Bool)` of a marked block tree. -/
abbrev MarkedBlockTree := (List ℕ → ℕ) × (List ℕ → Bool)

/-- Subtype of Ulam–Harris tree words of length `< j`. -/
abbrev PrefixDom (j : ℕ) := {u : List ℕ // u.length < j}

/-- Subtype of Ulam–Harris tree words at generation `j`. -/
abbrev FrontierDom (j : ℕ) := {u : List ℕ // u.length = j}

/-- Measurability of `fun ω ↦ ulamHarrisGenFinset ω k` on `List ℕ → ℕ`. -/
theorem measurable_ulamHarrisGenFinset :
    ∀ k : ℕ, Measurable (fun ω : List ℕ → ℕ ↦ ulamHarrisGenFinset ω k)
  | 0 => by simp_rw [ulamHarrisGenFinset_zero]; exact measurable_const
  | k + 1 => by
    let F : Finset (List ℕ) × (List ℕ → ℕ) → Finset (List ℕ) :=
      fun q ↦ q.1.biUnion fun u ↦ (Finset.range (q.2 u)).image (fun i ↦ u ++ [i])
    have hs (s : Finset (List ℕ)) : Measurable (fun ω ↦ F (s, ω)) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [F, measurable_const]
      | insert u s _ ih =>
        have hstep : (fun ω ↦ F (insert u s, ω)) =
            fun ω ↦ (Finset.range (ω u)).image (fun i ↦ u ++ [i]) ∪ F (s, ω) :=
          funext fun ω ↦ Finset.biUnion_insert
        rw [hstep]
        exact (measurable_of_countable (fun p : Finset (List ℕ) × Finset (List ℕ) ↦ p.1 ∪ p.2)).comp
          (((measurable_of_countable (fun m : ℕ ↦ (Finset.range m).image (u ++ [·]))).comp
            (measurable_pi_apply u)).prodMk ih)
    have hsucc : (fun ω : List ℕ → ℕ ↦ ulamHarrisGenFinset ω (k + 1)) =
        fun ω ↦ F (ulamHarrisGenFinset ω k, ω) :=
      funext fun ω ↦ ulamHarrisGenFinset_succ ω k
    rw [hsucc]
    exact (measurable_from_prod_countable_right hs).comp
      ((measurable_ulamHarrisGenFinset k).prodMk measurable_id)

/-- Event $\mathcal{E}$ on a marked block tree: an alive marked node exists at depth $\le 2$. -/
def blockNearMarkEvent : Set ((List ℕ → ℕ) × (List ℕ → Bool)) :=
  {p | ∃ v : List ℕ, v.length ≤ 2 ∧ ulamHarrisAlive p.1 v = true ∧ p.2 v = true}

/-- Characterization of membership in `blockNearMarkEvent`. -/
theorem mem_blockNearMarkEvent_iff {p : (List ℕ → ℕ) × (List ℕ → Bool)} :
    p ∈ blockNearMarkEvent ↔
      ∃ v : List ℕ, v.length ≤ 2 ∧ ulamHarrisAlive p.1 v = true ∧ p.2 v = true := Iff.rfl

/-- `blockNearMarkEvent` is measurable. -/
theorem measurableSet_blockNearMarkEvent : MeasurableSet blockNearMarkEvent := by
  rw [show blockNearMarkEvent = ⋃ v ∈ {v : List ℕ | v.length ≤ 2},
      ((fun p : MarkedBlockTree ↦ ulamHarrisAlive p.1 v) ⁻¹' {true} ∩
        (fun p : MarkedBlockTree ↦ p.2 v) ⁻¹' {true}) by
    ext p; simp only [mem_blockNearMarkEvent_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop]]
  exact MeasurableSet.biUnion (Set.to_countable _) fun v _ ↦
    (((measurable_ulamHarrisAlive' v).comp measurable_fst) (measurableSet_singleton true)).inter
      (((measurable_pi_apply v).comp measurable_snd) (measurableSet_singleton true))

/-- Cumulative block-tree cost $C_h = \sum_{\mathrm{depth}(u) < h} a(1 + Z_u)$. -/
noncomputable def blockCumCost (a : ℝ) (h : ℕ) (ω : List ℕ → ℕ) : ℝ :=
  a * ∑ j ∈ Finset.range h, ((ulamHarrisGenSize ω j : ℝ) + (ulamHarrisGenSize ω (j + 1) : ℝ))

/-- Definitional equation for `blockCumCost`. -/
lemma blockCumCost_def (a : ℝ) (h : ℕ) (ω : List ℕ → ℕ) :
    blockCumCost a h ω =
      a * ∑ j ∈ Finset.range h, ((ulamHarrisGenSize ω j : ℝ) + (ulamHarrisGenSize ω (j + 1) : ℝ)) :=
  by rfl

/-- Expansion of `blockCumCost` as the sum over generations `< h` of `a * (1 + ω u)`. -/
theorem blockCumCost_eq_sum (a : ℝ) (h : ℕ) (ω : List ℕ → ℕ) :
    blockCumCost a h ω =
      ∑ j ∈ Finset.range h, ∑ u ∈ ulamHarrisGenFinset ω j, a * (1 + (ω u : ℝ)) := by
  simp only [blockCumCost, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← ulamHarrisGenSize_apply, ulamHarrisGenSize_succ_eq_sum]; push_cast; rfl

/-- Nonnegativity of `blockCumCost a h ω` for `0 ≤ a`. -/
theorem blockCumCost_nonneg {a : ℝ} (ha : 0 ≤ a) (h : ℕ) (ω : List ℕ → ℕ) :
    0 ≤ blockCumCost a h ω := mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Measurability of `blockCumCost a h`. -/
@[fun_prop]
theorem measurable_blockCumCost (a : ℝ) (h : ℕ) : Measurable (blockCumCost a h) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range h) fun j _ ↦
    ((measurable_of_countable _).comp (measurable_ulamHarrisGenSize j)).add
      ((measurable_of_countable _).comp (measurable_ulamHarrisGenSize (j + 1))))

/-- Upper bound `blockCumCost a h ω ≤ 2 * a * ulamHarrisBallSize ω k` for `h ≤ k` and `0 ≤ a`. -/
theorem blockCumCost_le_two_mul_ballSize {a : ℝ} (ha : 0 ≤ a) {h k : ℕ} (h1 : h ≤ k)
    (ω : List ℕ → ℕ) : blockCumCost a h ω ≤ 2 * a * (ulamHarrisBallSize ω k : ℝ) := by
  rw [blockCumCost, ulamHarrisBallSize_eq_sum, Finset.sum_add_distrib]; push_cast
  have hs1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : h ≤ k + 1))
    (f := fun j ↦ (ulamHarrisGenSize ω j : ℝ)) fun _ _ _ ↦ by positivity
  have hs2 : ∑ j ∈ Finset.range h, (ulamHarrisGenSize ω (j + 1) : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), (ulamHarrisGenSize ω j : ℝ) := by
    rw [Finset.sum_range_succ']; exact (le_add_of_nonneg_right (by positivity)).trans (add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h1) fun _ _ _ ↦ by positivity)
      le_rfl)
  exact (mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) ha).trans_eq (by ring)

private lemma measurable_blockIsBad (extraParent : Bool) (u : List ℕ) :
    Measurable (fun p : MarkedBlockTree ↦ blockIsBad p.1 p.2 extraParent u) := by
  refine measurable_to_bool ?_
  rw [show (fun p : MarkedBlockTree ↦ blockIsBad p.1 p.2 extraParent u) ⁻¹' {true} =
      (if extraParent = true ∧ u.length ≤ 1 then Set.univ else ∅) ∪
      ⋃ v ∈ {v : List ℕ | ulamHarrisTreeDist u v ≤ 2},
        ((fun p : MarkedBlockTree ↦ ulamHarrisAlive p.1 v) ⁻¹' {true} ∩
          (fun p : MarkedBlockTree ↦ p.2 v) ⁻¹' {true}) by
    ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, blockIsBad_eq_true_iff,
      Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    by_cases h : extraParent = true ∧ u.length ≤ 1 <;> simp [h]; tauto]
  exact MeasurableSet.union (by split_ifs <;> simp) (MeasurableSet.biUnion (Set.to_countable _)
    fun v _ ↦ (((measurable_ulamHarrisAlive' v).comp measurable_fst)
      (measurableSet_singleton true)).inter
        (((measurable_pi_apply v).comp measurable_snd) (measurableSet_singleton true)))

/-- Measurability of `fun p ↦ blockTreeMsgCut α D R L_b p.1 p.2 extraParent h u` on
`MarkedBlockTree`. -/
theorem measurable_blockTreeMsgCut (α : ℝ) (D R L_b : ℕ) (extraParent : Bool) :
    ∀ (h : ℕ) (u : List ℕ),
      Measurable (fun p : MarkedBlockTree ↦ blockTreeMsgCut α D R L_b p.1 p.2 extraParent h u) :=
  measurable_treeRec _ (fun u ↦ measurable_const.mul (measurable_const.add
      ((measurable_of_countable _).comp ((measurable_pi_apply u).comp measurable_fst))))
    _ (fun u ↦ (measurable_pi_apply u).comp measurable_fst)
    (fun u p ↦ blockIsBad p.1 p.2 extraParent u) (measurable_blockIsBad extraParent)
    (blockDecay α L_b) _ (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Measurability of `fun p : MarkedBlockTree ↦ blockTreeMsgCutX α D R L_b h p.1 p.2`. -/
@[fun_prop]
theorem measurable_blockTreeMsgCutX (α : ℝ) (D R L_b h : ℕ) :
    Measurable (fun p : MarkedBlockTree ↦ blockTreeMsgCutX α D R L_b h p.1 p.2) :=
  measurable_blockTreeMsgCut α D R L_b false h []

/-- Measurability of `fun p : MarkedBlockTree ↦ blockTreeMsgCutY α D R L_b h p.1 p.2`. -/
@[fun_prop]
theorem measurable_blockTreeMsgCutY (α : ℝ) (D R L_b h : ℕ) :
    Measurable (fun p : MarkedBlockTree ↦ blockTreeMsgCutY α D R L_b h p.1 p.2) :=
  measurable_blockTreeMsgCut α D R L_b true h []

private lemma ulamHarrisTreeDist_append_left (u w v : List ℕ) :
    ulamHarrisTreeDist (u ++ w) (u ++ v) = ulamHarrisTreeDist w v := by
  have hcpl :
      List.commonPrefixLength (u ++ w) (u ++ v) = u.length + List.commonPrefixLength w v := by
    induction u with
    | nil => simp
    | cons a u ih => simp [List.commonPrefixLength_cons_cons, ih]; omega
  simp only [ulamHarrisTreeDist_def, hcpl, List.length_append]; omega

private lemma ulamHarrisTreeDist_prefix_shift {ω : List ℕ → ℕ} {mark : List ℕ → Bool}
    {u w v : List ℕ} (hva : ulamHarrisAlive ω v = true) (hvm : mark v = true)
    (hdist : ulamHarrisTreeDist (u ++ w) v ≤ 2) (huv : u.length < v.length) :
    ∃ v' : List ℕ, ulamHarrisAlive (ulamHarrisShift u ω) v' = true ∧
      mark (u ++ v') = true ∧ ulamHarrisTreeDist w v' ≤ 2 := by
  have := List.commonPrefixLength_le_length_right (u ++ w) v
  have hdist0 := hdist; simp only [ulamHarrisTreeDist_def, List.length_append] at hdist0
  obtain ⟨_, _, htake⟩ :=
    List.le_commonPrefixLength_iff.mp (by omega : u.length ≤ (u ++ w).commonPrefixLength v)
  have hu_eq : u = v.take u.length := by rwa [List.take_left] at htake
  have hv_eq : u ++ v.drop u.length = v := by nth_rw 1 [hu_eq]; exact List.take_append_drop _ _
  rw [← hv_eq, ulamHarrisAlive_append, Bool.and_eq_true] at hva
  rw [← hv_eq, ulamHarrisTreeDist_append_left] at hdist
  exact ⟨v.drop u.length, hva.2, hv_eq.symm ▸ hvm, hdist⟩

private lemma blockIsBad_shift_extraParent_true (ω : List ℕ → ℕ) (mark : List ℕ → Bool)
    (ep : Bool) (u w : List ℕ) (hb : blockIsBad ω mark ep (u ++ w) = true) :
    blockIsBad (ulamHarrisShift u ω) (fun z ↦ mark (u ++ z)) true w = true := by
  rw [blockIsBad_eq_true_iff] at hb ⊢
  by_cases hw : w.length ≤ 1
  · exact Or.inl ⟨rfl, hw⟩
  · rcases hb with ⟨_, hlen⟩ | ⟨v, hva, hvm, hdist⟩
    · simp only [List.length_append] at hlen; omega
    · have := List.commonPrefixLength_le_length_right (u ++ w) v
      have hdist' := hdist; simp only [ulamHarrisTreeDist_def, List.length_append] at hdist'
      by_cases huv : u.length < v.length
      · exact Or.inr (ulamHarrisTreeDist_prefix_shift hva hvm hdist huv)
      · obtain ⟨_, _, htake⟩ :=
          List.le_commonPrefixLength_iff.mp (by omega : u.length ≤ (u ++ w).commonPrefixLength v)
        have hvu : v = u := by
          have h := htake.symm; rw [List.take_of_length_le (by omega), List.take_left] at h; exact h
        exact Or.inr ⟨[], ulamHarrisAlive_nil _, by simpa [hvu] using hvm,
          by simp [ulamHarrisTreeDist_def]; omega⟩

private lemma blockIsBad_shift_compl (ω : List ℕ → ℕ) (mark : List ℕ → Bool)
    (hcompl : (ω, mark) ∉ blockNearMarkEvent) (u : List ℕ) (hu : u.length = 1 ∨ u.length = 2)
    (ep : Bool) (hep : ep = true → u.length = 2) (w : List ℕ)
    (hb : blockIsBad ω mark ep (u ++ w) = true) :
    blockIsBad (ulamHarrisShift u ω) (fun z ↦ mark (u ++ z)) false w = true := by
  rw [blockIsBad_eq_true_iff] at hb ⊢
  rcases hb with ⟨h1, hlen⟩ | ⟨v, hva, hvm, hdist⟩
  · have := hep h1; simp only [List.length_append] at hlen; omega
  · have hvlen : 3 ≤ v.length := by by_contra! hlt; exact hcompl ⟨v, by omega, hva, hvm⟩
    exact Or.inr (ulamHarrisTreeDist_prefix_shift hva hvm hdist (by rcases hu with h | h <;> omega))

/-- Subtree monotonicity for `blockTreeMsgCut` under local offspring agreement and bad-node
domination. -/
theorem blockTreeMsgCut_mono_local_bad {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b : ℕ)
    (ω ω' : List ℕ → ℕ) (mark mark' : List ℕ → Bool) (ep ep' : Bool) (u : List ℕ)
    (hω : ∀ w, ω (u ++ w) = ω' w)
    (hbad : ∀ w, blockIsBad ω mark ep (u ++ w) = true → blockIsBad ω' mark' ep' w = true) :
    ∀ (h : ℕ) (w : List ℕ),
      blockTreeMsgCut α D R L_b ω mark ep h (u ++ w) ≤ blockTreeMsgCut α D R L_b ω' mark' ep' h w
  | 0, _ => le_rfl
  | h + 1, w => by
    simp only [blockTreeMsgCut_succ, hω w, List.append_assoc]
    exact add_le_add le_rfl (msgStep_mono_bad (pow_nonneg hα0 L_b) (pow_le_one₀ hα0 hα1.le)
      _ _ (hbad w) (ω' w) (fun _ _ ↦ blockTreeMsgCut_nonneg hα0 hα1 D R L_b ω' mark' ep' h _)
      (fun i _ ↦ blockTreeMsgCut_mono_local_bad hα0 hα1 D R L_b ω ω' mark mark' ep ep' u
        hω hbad h (w ++ [i])))

/-- One-step contraction bound for `blockTreeMsgCutX` on the complement of `blockNearMarkEvent`. -/
theorem blockTreeMsgCutX_compl_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (D R L_b h : ℕ) {ω : List ℕ → ℕ} {mark : List ℕ → Bool}
    (hcompl : (ω, mark) ∉ blockNearMarkEvent) :
    blockTreeMsgCutX α D R L_b h ω mark ≤
      blockCostScale α D R * (1 + (ω [] : ℝ)) + blockDecay α L_b *
        (Finset.range (ω [])).fold max 0 (fun i ↦ blockTreeMsgCutX α D R L_b (h - 1)
          (ulamHarrisShift [i] ω) (fun z ↦ mark ([i] ++ z))) := by
  have ha : 0 ≤ blockCostScale α D R := (blockCostScale_pos hα1 D R).le
  have hβ0 : 0 ≤ blockDecay α L_b := pow_nonneg hα0 L_b
  cases h with
  | zero =>
    rw [blockTreeMsgCutX_def, blockTreeMsgCut_zero]
    exact add_nonneg (mul_nonneg ha (by positivity))
      (mul_nonneg hβ0 ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)))
  | succ h =>
    have hb0 : blockIsBad ω mark false [] = false := by
      cases hb : blockIsBad ω mark false []; · rfl
      exfalso; rw [blockIsBad_eq_true_iff] at hb; rcases hb with ⟨hc, _⟩ | ⟨v, hva, hvm, hdist⟩
      · cases hc
      · exact hcompl ⟨v, by simp [ulamHarrisTreeDist_def] at hdist; omega, hva, hvm⟩
    rw [blockTreeMsgCutX_def, blockTreeMsgCut_succ, hb0]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((Finset.fold_max_le _).mpr
      ⟨(Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl), fun i hi ↦ ?_⟩) hβ0)
    have hsub := blockTreeMsgCut_mono_local_bad hα0 hα1 D R L_b ω _ mark _ false false [i]
      (fun _ ↦ rfl) (blockIsBad_shift_compl ω mark hcompl [i] (Or.inl rfl) false (by simp)) h []
    rw [List.append_nil] at hsub
    exact hsub.trans ((Finset.le_fold_max _).mpr (Or.inr ⟨i, hi, le_rfl⟩))

private lemma blockTreeMsgCut_depth_unfold {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b : ℕ)
    (ω : List ℕ → ℕ) (mark : List ℕ → Bool) (extraParent : Bool) :
    ∀ (k h : ℕ), blockTreeMsgCut α D R L_b ω mark extraParent h [] ≤
      blockCumCost (blockCostScale α D R) k ω +
        ∑ u ∈ ulamHarrisGenFinset ω k, blockTreeMsgCut α D R L_b ω mark extraParent (h - k) u
  | 0, _ => by simp [blockCumCost, ulamHarrisGenFinset_zero]
  | k + 1, h => by
    have ha : 0 ≤ blockCostScale α D R := (blockCostScale_pos hα1 D R).le
    have ih := blockTreeMsgCut_depth_unfold hα0 hα1 D R L_b ω mark extraParent k h
    by_cases hk : h ≤ k
    · simp only [Nat.sub_eq_zero_of_le hk, Nat.sub_eq_zero_of_le (by omega : h ≤ k + 1),
        blockTreeMsgCut_zero, Finset.sum_const_zero, add_zero] at ih ⊢
      refine ih.trans ?_; rw [blockCumCost_eq_sum, blockCumCost_eq_sum, Finset.sum_range_succ]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ha (by positivity))
    · have hsub : h - k = (h - (k + 1)) + 1 := by omega
      have hstep : ∑ u ∈ ulamHarrisGenFinset ω k,
          blockTreeMsgCut α D R L_b ω mark extraParent (h - k) u ≤
          ∑ u ∈ ulamHarrisGenFinset ω k, blockCostScale α D R * (1 + (ω u : ℝ)) +
            ∑ u ∈ ulamHarrisGenFinset ω (k + 1),
              blockTreeMsgCut α D R L_b ω mark extraParent (h - (k + 1)) u := by
        calc ∑ u ∈ ulamHarrisGenFinset ω k,
              blockTreeMsgCut α D R L_b ω mark extraParent (h - k) u
            ≤ ∑ u ∈ ulamHarrisGenFinset ω k, (blockCostScale α D R * (1 + (ω u : ℝ)) +
                ∑ i ∈ Finset.range (ω u),
                  blockTreeMsgCut α D R L_b ω mark extraParent (h - (k + 1)) (u ++ [i])) := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              rw [hsub, blockTreeMsgCut_succ]
              have hm := msgStep_mono_bad (pow_nonneg hα0 L_b) (pow_le_one₀ hα0 hα1.le)
                (blockIsBad ω mark extraParent u) true (fun _ ↦ rfl) (ω u)
                (f := fun i ↦ blockTreeMsgCut α D R L_b ω mark extraParent (h - (k + 1)) (u ++ [i]))
                (g := fun i ↦ blockTreeMsgCut α D R L_b ω mark extraParent (h - (k + 1)) (u ++ [i]))
                (fun _ _ ↦ blockTreeMsgCut_nonneg hα0 hα1 D R L_b ω mark extraParent _ _)
                (fun _ _ ↦ le_rfl)
              exact add_le_add le_rfl (by simpa [blockDecay_def] using hm)
          _ = ∑ u ∈ ulamHarrisGenFinset ω k, blockCostScale α D R * (1 + (ω u : ℝ)) +
              ∑ u ∈ ulamHarrisGenFinset ω (k + 1),
                blockTreeMsgCut α D R L_b ω mark extraParent (h - (k + 1)) u := by
              rw [Finset.sum_add_distrib, ulamHarrisGenFinset_succ, Finset.sum_biUnion fun u _ v _
                huv ↦ Finset.disjoint_left.mpr fun w hwu hwv ↦ huv <| by
                  rcases Finset.mem_image.mp hwu with ⟨_, _, rfl⟩
                  rcases Finset.mem_image.mp hwv with ⟨_, _, heq⟩
                  simpa using congrArg List.dropLast heq.symm]
              exact congrArg _ (Finset.sum_congr rfl fun u _ ↦ (Finset.sum_image fun _ _ _ _ heq ↦
                List.singleton_inj.mp (List.append_cancel_left heq)).symm)
      refine ih.trans ((add_le_add le_rfl hstep).trans_eq ?_)
      rw [blockCumCost_eq_sum, blockCumCost_eq_sum, Finset.sum_range_succ]; ring

/-- Generation-2 unfolding bound for `blockTreeMsgCutY` on `(blockNearMarkEvent)ᶜ`. -/
theorem blockTreeMsgCutY_compl_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (D R L_b h : ℕ) {ω : List ℕ → ℕ} {mark : List ℕ → Bool}
    (hcompl : (ω, mark) ∉ blockNearMarkEvent) :
    blockTreeMsgCutY α D R L_b h ω mark ≤ blockCumCost (blockCostScale α D R) 2 ω +
      ∑ u ∈ ulamHarrisGenFinset ω 2,
        blockTreeMsgCutX α D R L_b (h - 2) (ulamHarrisShift u ω) (fun z ↦ mark (u ++ z)) := by
  refine (blockTreeMsgCut_depth_unfold hα0 hα1 D R L_b ω mark true 2 h).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun u hu ↦ ?_))
  have hu2 := (mem_ulamHarrisGenFinset.mp hu).1
  have hsub := blockTreeMsgCut_mono_local_bad hα0 hα1 D R L_b ω _ mark _ true false u
    (fun _ ↦ rfl) (blockIsBad_shift_compl ω mark hcompl u (Or.inr hu2) true (fun _ ↦ hu2))
    (h - 2) []
  rwa [List.append_nil] at hsub

/-- Generation-3 unfolding bound for `blockTreeMsgCutY` everywhere. -/
theorem blockTreeMsgCutY_le_depthThree {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (D R L_b h : ℕ) (ω : List ℕ → ℕ) (mark : List ℕ → Bool) :
    blockTreeMsgCutY α D R L_b h ω mark ≤ blockCumCost (blockCostScale α D R) 3 ω +
      ∑ u ∈ ulamHarrisGenFinset ω 3,
        blockTreeMsgCutY α D R L_b (h - 3) (ulamHarrisShift u ω) (fun z ↦ mark (u ++ z)) :=
  (blockTreeMsgCut_depth_unfold hα0 hα1 D R L_b ω mark true 3 h).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun u _ ↦ by
      have hsub := blockTreeMsgCut_mono_local_bad hα0 hα1 D R L_b ω _ mark _ true true u
        (fun _ ↦ rfl) (blockIsBad_shift_extraParent_true ω mark true u) (h - 3) []
      rwa [List.append_nil] at hsub))

private lemma infinitePi_prod_map_pair {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : ι → Measure α) (μ₂ : ι → Measure β) [∀ i, IsProbabilityMeasure (μ₁ i)]
    [∀ i, IsProbabilityMeasure (μ₂ i)] :
    ((Measure.infinitePi μ₁).prod (Measure.infinitePi μ₂)).map
        (fun p : (ι → α) × (ι → β) ↦ fun i ↦ (p.1 i, p.2 i)) =
      Measure.infinitePi (fun i ↦ (μ₁ i).prod (μ₂ i)) := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hm : Measurable (fun p : (ι → α) × (ι → β) ↦ fun i ↦ (p.1 i, p.2 i)) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hms := MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  rw [Measure.map_apply hm hms, Measure.prod_apply (hm hms)]
  have hinner (x : ι → α) : Measure.infinitePi μ₂ (Prod.mk x ⁻¹'
      ((fun p : (ι → α) × (ι → β) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹' Set.pi (s : Set ι) t)) =
      ∏ i ∈ s, μ₂ i (Prod.mk (x i) ⁻¹' t i) := by
    rw [show Prod.mk x ⁻¹' ((fun p : (ι → α) × (ι → β) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹'
        Set.pi (s : Set ι) t) = Set.pi (s : Set ι) (fun i ↦ Prod.mk (x i) ⁻¹' t i) by ext y; simp]
    exact Measure.infinitePi_pi μ₂ fun i _ ↦ measurable_prodMk_left (ht i)
  let f : ι → α → ℝ≥0∞ := fun i a ↦ if i ∈ s then μ₂ i (Prod.mk a ⁻¹' t i) else 1
  have hf (i : ι) : Measurable (f i) := by
    dsimp only [f]; split_ifs; exacts [measurable_measure_prodMk_left (ht i), measurable_const]
  simp_rw [hinner]
  rw [show (fun x : ι → α ↦ ∏ i ∈ s, μ₂ i (Prod.mk (x i) ⁻¹' t i)) = fun x ↦ ∏ i ∈ s, f i (x i) by
      ext x; exact Finset.prod_congr rfl fun i hi ↦ by simp [f, hi],
    lintegral_prod_eq_prod_lintegral_of_indepFun s (fun i (x : ι → α) ↦ f i (x i))
      (iIndepFun_infinitePi (P := μ₁) (X := f) hf) (fun i ↦ (hf i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← lintegral_map (hf i) (measurable_pi_apply i),
    (measurePreserving_eval_infinitePi μ₁ i).map_eq]
  simp only [f, hi, ↓reduceIte]; exact (Measure.prod_apply (ht i)).symm

/-- Projection of a marked block tree to its depth-`< j` prefix nodes. -/
def blockPref (j : ℕ) (p : MarkedBlockTree) : PrefixDom j → ℕ × Bool :=
  fun u ↦ (p.1 u.1, p.2 u.1)

/-- Definitional equation for `blockPref`. -/
lemma blockPref_def (j : ℕ) (p : MarkedBlockTree) (u : PrefixDom j) :
    blockPref j p u = (p.1 u.1, p.2 u.1) := by rfl

/-- Projection of a marked block tree to the family of descendant subtrees at generation `j`. -/
def blockSub (j : ℕ) (p : MarkedBlockTree) : FrontierDom j → MarkedBlockTree :=
  fun u ↦ (ulamHarrisShift u.1 p.1, fun w ↦ p.2 (u.1 ++ w))

/-- Definitional equation for `blockSub`. -/
lemma blockSub_def (j : ℕ) (p : MarkedBlockTree) (u : FrontierDom j) :
    blockSub j p u = (ulamHarrisShift u.1 p.1, fun w ↦ p.2 (u.1 ++ w)) := by rfl

/-- Measurability of `blockPref j`. -/
@[fun_prop]
theorem measurable_blockPref (j : ℕ) : Measurable (blockPref j) :=
  measurable_pi_iff.mpr fun u ↦
    ((measurable_pi_apply u.1).comp measurable_fst).prodMk
      ((measurable_pi_apply u.1).comp measurable_snd)

/-- Measurability of `blockSub j`. -/
@[fun_prop]
theorem measurable_blockSub (j : ℕ) : Measurable (blockSub j) :=
  measurable_pi_iff.mpr fun u ↦ ((measurable_ulamHarrisShift u.1).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun w ↦ (measurable_pi_apply (u.1 ++ w)).comp measurable_snd)

private def pairTreeEquiv : MarkedBlockTree ≃ᵐ (List ℕ → ℕ × Bool) where
  toFun p u := (p.1 u, p.2 u)
  invFun q := (fun u ↦ (q u).1, fun u ↦ (q u).2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun u ↦
    ((measurable_pi_apply u).comp measurable_fst).prodMk
      ((measurable_pi_apply u).comp measurable_snd)
  measurable_invFun := (measurable_pi_iff.mpr fun u ↦
      measurable_fst.comp (measurable_pi_apply u)).prodMk
    (measurable_pi_iff.mpr fun u ↦ measurable_snd.comp (measurable_pi_apply u))

/-- Tree-splitting independence identity at generation `j` for `markedBlockTreeMeasure`. -/
theorem splitAtDepth_map (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) (j : ℕ) :
    (markedBlockTreeMeasure μ_Z δ).map (fun p ↦ (blockPref j p, blockSub j p)) =
      ((markedBlockTreeMeasure μ_Z δ).map (blockPref j)).prod
        (Measure.infinitePi (fun _ : FrontierDom j ↦ markedBlockTreeMeasure μ_Z δ)) := by
  let P := markedBlockTreeMeasure μ_Z δ
  let ν := μ_Z.prod (bernoulliMeasure true false δ)
  have hP_flat : P.map pairTreeEquiv = Measure.infinitePi (fun _ : List ℕ ↦ ν) :=
    infinitePi_prod_map_pair (fun _ ↦ μ_Z) (fun _ ↦ bernoulliMeasure true false δ)
  let e : PrefixDom j → List ℕ := Subtype.val
  let g : FrontierDom j × List ℕ → List ℕ := fun x ↦ x.1.1 ++ x.2
  have hg : Function.Injective g := fun ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ heq ↦ by
    have htake := congrArg (List.take j) heq
    simp only [g, List.take_left' u₁.2, List.take_left' u₂.2] at htake
    cases Subtype.ext htake; exact Prod.ext rfl (List.append_cancel_left heq)
  have heg : Disjoint (Set.range e) (Set.range g) := Set.disjoint_left.mpr <| by
    rintro _ ⟨u, rfl⟩ ⟨⟨v, w⟩, h⟩
    have := congrArg List.length h; simp only [e, g, List.length_append, v.2] at this
    have := u.2; omega
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : List ℕ ↦ ν) hg heg
  let ψ : (FrontierDom j → List ℕ → ℕ × Bool) → (FrontierDom j → MarkedBlockTree) :=
    fun h u ↦ pairTreeEquiv.symm (h u)
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun u ↦
    pairTreeEquiv.symm.measurable.comp (measurable_pi_apply u)
  let cEquiv := MeasurableEquiv.curry (FrontierDom j) (List ℕ) (ℕ × Bool)
  have h1 := congrArg (Measure.map (Prod.map id (ψ ∘ cEquiv))) hpair
  rw [← hP_flat, Measure.map_map (by fun_prop) pairTreeEquiv.measurable,
    Measure.map_map (measurable_id.prodMap (hψ.comp cEquiv.measurable)) (by fun_prop),
    show (Prod.map id (ψ ∘ cEquiv) ∘ (fun x ↦ (fun a ↦ x (e a), fun b ↦ x (g b))) ∘
      ⇑pairTreeEquiv) = fun p ↦ (blockPref j p, blockSub j p) by ext p u <;> rfl,
    ← Measure.map_prod_map _ _ measurable_id (hψ.comp cEquiv.measurable), Measure.map_id,
    ← Measure.map_map hψ cEquiv.measurable,
    Measure.infinitePi_map_curry (fun (_ : FrontierDom j) (_ : List ℕ) ↦ ν),
    Measure.infinitePi_map_pi _ (fun _ ↦ pairTreeEquiv.symm.measurable),
    show Measure.map (fun x a ↦ x (e a)) (Measure.map (⇑pairTreeEquiv) P) = P.map (blockPref j) by
      rw [Measure.map_map (by fun_prop) pairTreeEquiv.measurable]; rfl,
    show (fun (_ : FrontierDom j) ↦ (Measure.infinitePi fun _ : List ℕ ↦ ν).map pairTreeEquiv.symm)
      = fun _ ↦ P by
      ext1 _; rw [← hP_flat, Measure.map_map pairTreeEquiv.symm.measurable pairTreeEquiv.measurable]
      simp] at h1
  exact h1

/-- Upper bound $p_{\mathcal{E}} \le \delta (1 + m + m^2)$ (`prop:block-message-bound`, part 1). -/
theorem blockNearMarkEvent_prob_le (μ_Z : Measure ℕ) [HasFiniteOffspringMean μ_Z]
    (δ : unitInterval) :
    (markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent ≤
      (δ : ℝ) * (1 + offspringMean μ_Z + (offspringMean μ_Z) ^ 2) := by
  have := ‹HasFiniteOffspringMean μ_Z›.toIsProbabilityMeasure
  let P := markedBlockTreeMeasure μ_Z δ
  let P_m := Measure.infinitePi (fun _ : List ℕ ↦ bernoulliMeasure true false δ)
  let c : ℕ → MarkedBlockTree → ℝ≥0∞ :=
    fun k p ↦ ∑ v ∈ ulamHarrisGenFinset p.1 k, if p.2 v then (1 : ℝ≥0∞) else 0
  have hc_meas (k : ℕ) : Measurable (c k) :=
    Measurable.comp (g := fun q : Finset (List ℕ) × (List ℕ → Bool) ↦
        ∑ v ∈ q.1, if q.2 v then (1 : ℝ≥0∞) else 0)
      (measurable_from_prod_countable_right fun s ↦ Finset.measurable_sum s fun v _ ↦
        (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ≥0∞) else 0)).comp
          (measurable_pi_apply v))
      (((measurable_ulamHarrisGenFinset k).comp measurable_fst).prodMk measurable_snd)
  have hind : blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)) ≤
      fun p ↦ c 0 p + c 1 p + c 2 p := fun p ↦ by
    by_cases hp : p ∈ blockNearMarkEvent
    · rw [Set.indicator_of_mem hp]; rcases hp with ⟨v, hlen, hva, hvm⟩
      have h1 : (1 : ℝ≥0∞) ≤ c v.length p := by
        simpa [c, hvm] using Finset.single_le_sum (f := fun w ↦ if p.2 w then (1 : ℝ≥0∞) else 0)
          (fun _ _ ↦ zero_le) (mem_ulamHarrisGenFinset.mpr ⟨rfl, hva⟩)
      rcases (by omega : v.length = 0 ∨ v.length = 1 ∨ v.length = 2) with h | h | h
      · exact (h ▸ h1).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right zero_le) zero_le)
      · exact (h ▸ h1).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le) zero_le)
      · exact (h ▸ h1).trans (le_add_of_nonneg_left zero_le)
    · simp [hp]
  have hck (k : ℕ) : ∫⁻ p, c k p ∂P = ENNReal.ofReal ((δ : ℝ) * (offspringMean μ_Z) ^ k) := by
    rw [show P = (gwTreeMeasure μ_Z).prod P_m from markedBlockTreeMeasure_def μ_Z δ,
      lintegral_prod (c k) (hc_meas k).aemeasurable]
    have hinner (ω : List ℕ → ℕ) :
        ∫⁻ mark, c k (ω, mark) ∂P_m = (ulamHarrisGenSize ω k : ℝ≥0∞) * ENNReal.ofReal (δ : ℝ) := by
      dsimp only [c]
      rw [lintegral_finsetSum (f := fun v (mark : List ℕ → Bool) ↦ if mark v then (1 : ℝ≥0∞) else 0)
        _ fun v _ ↦ (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ≥0∞) else 0)).comp
          (measurable_pi_apply v)]
      have hterm (v : List ℕ) :
          ∫⁻ mark, (if mark v then (1 : ℝ≥0∞) else 0) ∂P_m = ENNReal.ofReal (δ : ℝ) := by
        rw [← lintegral_map (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ≥0∞) else 0))
            (measurable_pi_apply v), (measurePreserving_eval_infinitePi _ v).map_eq,
          lintegral_countable', tsum_bool]
        simp only [Bool.false_eq_true, ite_true, ite_false, zero_mul, one_mul, zero_add]
        rw [bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) δ .of_discrete
          (by simp) (by simp)]
        exact ENNReal.ofReal_coe_nnreal.symm
      simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, ulamHarrisGenSize_apply]
    simp_rw [hinner]
    rw [lintegral_mul_const (ENNReal.ofReal (δ : ℝ))
      (f := fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω k : ℝ≥0∞))
      ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_ulamHarrisGenSize k))]
    have hint : Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω k : ℝ)) (gwTreeMeasure μ_Z) :=
      (integrable_map_measure (f := fun ω ↦ ulamHarrisGenSize ω k) (g := fun n : ℕ ↦ (n : ℝ))
        (by fun_prop) (measurable_ulamHarrisGenSize k).aemeasurable).mp
        (by rw [gwTreeMeasure_map_ulamHarrisGenSize μ_Z k]
            exact (instHasFiniteOffspringMeanGwDescendantMeasure μ_Z k).integrable_natCast)
    rw [show ∫⁻ ω, (ulamHarrisGenSize ω k : ℝ≥0∞) ∂(gwTreeMeasure μ_Z) =
          ENNReal.ofReal ((offspringMean μ_Z) ^ k) by
        simp_rw [← ENNReal.ofReal_natCast]
        rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ Nat.cast_nonneg _),
          ← integral_map (measurable_ulamHarrisGenSize k).aemeasurable (by fun_prop),
          gwTreeMeasure_map_ulamHarrisGenSize μ_Z k, ← offspringMean_def,
          offspringMean_gwDescendantMeasure μ_Z k],
      ← ENNReal.ofReal_mul (pow_nonneg (offspringMean_nonneg μ_Z) k), mul_comm]
  have hm_nn : 0 ≤ offspringMean μ_Z := offspringMean_nonneg μ_Z
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg δ.2.1 (by positivity)) ?_
  rw [← one_mul (P blockNearMarkEvent),
    ← lintegral_indicator_const measurableSet_blockNearMarkEvent 1]
  refine (lintegral_mono hind).trans_eq ?_
  rw [lintegral_add_left (f := fun p ↦ c 0 p + c 1 p) ((hc_meas 0).add (hc_meas 1)),
    lintegral_add_left (f := c 0) (hc_meas 0),
    hck 0, hck 1, hck 2, pow_zero, mul_one, pow_one,
    ← ENNReal.ofReal_add δ.2.1 (mul_nonneg δ.2.1 hm_nn),
    ← ENNReal.ofReal_add (add_nonneg δ.2.1 (mul_nonneg δ.2.1 hm_nn))
      (mul_nonneg δ.2.1 (pow_nonneg hm_nn 2))]
  congr 1; ring

end BlockTreeQuantities

end Papers.arxiv_2610_25391
