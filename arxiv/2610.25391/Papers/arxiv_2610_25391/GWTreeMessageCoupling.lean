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

public import Papers.arxiv_2610_25391.GWTreeMessageDefs
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Independence.InfinitePi

/-!
# Block-Tree Coupling for Marked Galton–Watson Messages

Constructs the probability coupling between an ordinary Galton–Watson tree `gwTreeMeasure μ`
and a marked block tree `markedBlockTreeMeasure (blockVarLaw μ D L_b) δ` by gluing conditional
blocks of depth `L_b`, proving exact marginal pushforwards and the almost-sure pointwise
domination `gwTreeMsgX ≤ blockTreeMsgX` and `gwTreeMsgY ≤ blockTreeMsgY`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.CplNode`, `Papers.arxiv_2610_25391.cplNodeMeasure`,
  `Papers.arxiv_2610_25391.cplPickTree`, `Papers.arxiv_2610_25391.blockGlueTree`,
  `Papers.arxiv_2610_25391.cplPiMeasure`, `Papers.arxiv_2610_25391.projBlk`.
- `Papers.arxiv_2610_25391.cplPiMeasure_map_blockGlueTree`,
  `Papers.arxiv_2610_25391.cplPiMeasure_map_projBlk`,
  `Papers.arxiv_2610_25391.gwTree_le_blockTree_exp_of_bound`.

## Source correspondence

`appendix/Poisson-estimation.tex` (`arXiv:2610.25391v2`, lines
264–277 and 690–716).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Single-Block Coupling Space, Tree Gluing, and Marginals -/

section CouplingConstruction

/-- Single-block coupling sample `((T^+, T^-), mark)` carrying conditioned positive/negative
blocks and a Bernoulli mark bit. -/
abbrev CplNode := ((List ℕ → ℕ) × (List ℕ → ℕ)) × Bool

/-- Product coupling law `((GW[| E]) ⊗ (GW[| Eᶜ])) ⊗ Ber(δ)` on `CplNode`. -/
noncomputable def cplNodeMeasure (μ : Measure ℕ) (D L_b : ℕ) (δ : unitInterval) :
    Measure CplNode :=
  (((gwTreeMeasure μ)[| blockMarkEvent D L_b]).prod
    ((gwTreeMeasure μ)[| (blockMarkEvent D L_b)ᶜ])).prod
    (bernoulliMeasure true false δ)

/-- Definitional equation for `cplNodeMeasure`. -/
lemma cplNodeMeasure_def (μ : Measure ℕ) (D L_b : ℕ) (δ : unitInterval) :
    cplNodeMeasure μ D L_b δ =
      (((gwTreeMeasure μ)[| blockMarkEvent D L_b]).prod
        ((gwTreeMeasure μ)[| (blockMarkEvent D L_b)ᶜ])).prod
        (bernoulliMeasure true false δ) := by rfl

/-- `cplNodeMeasure` is a probability measure whenever the mark event and its complement both
have positive probability. -/
theorem isProbabilityMeasure_cplNodeMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (D L_b : ℕ) (δ : unitInterval)
    (hpos : gwTreeMeasure μ (blockMarkEvent D L_b) ≠ 0)
    (hneg : gwTreeMeasure μ (blockMarkEvent D L_b)ᶜ ≠ 0) :
    IsProbabilityMeasure (cplNodeMeasure μ D L_b δ) := by
  have := cond_isProbabilityMeasure hpos
  have := cond_isProbabilityMeasure hneg
  rw [cplNodeMeasure_def]; infer_instance

/-- Selected block tree configuration `if x.2 then x.1.1 else x.1.2` from a `CplNode`. -/
def cplPickTree (x : CplNode) : List ℕ → ℕ :=
  if x.2 then x.1.1 else x.1.2

/-- Definitional equation for `cplPickTree`. -/
lemma cplPickTree_def (x : CplNode) :
    cplPickTree x = if x.2 then x.1.1 else x.1.2 := by rfl

/-- Measurability of `cplPickTree`. -/
@[fun_prop]
theorem measurable_cplPickTree : Measurable cplPickTree := by
  refine measurable_pi_iff.mpr fun v ↦ ?_
  rw [show (fun x : CplNode ↦ cplPickTree x v) = fun x ↦ if x.2 then x.1.1 v else x.1.2 v from
    funext fun x ↦ by dsimp only [cplPickTree]; split_ifs <;> rfl]
  exact Measurable.ite (measurable_snd (measurableSet_singleton true))
    (by fun_prop) (by fun_prop)

/-- Marginal law of `cplPickTree` under `cplNodeMeasure` equals `gwTreeMeasure μ`. -/
theorem cplNodeMeasure_map_cplPickTree (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (D L_b : ℕ) (δ : unitInterval)
    (hpos : gwTreeMeasure μ (blockMarkEvent D L_b) ≠ 0)
    (hneg : gwTreeMeasure μ (blockMarkEvent D L_b)ᶜ ≠ 0)
    (hδ : (δ : ℝ) = blockMarkProb μ D L_b) :
    (cplNodeMeasure μ D L_b δ).map cplPickTree = gwTreeMeasure μ := by
  let E := blockMarkEvent D L_b
  let P := gwTreeMeasure μ
  let M := (P[| E]).prod (P[| Eᶜ])
  let B := bernoulliMeasure true false δ
  have := cond_isProbabilityMeasure hpos
  have := cond_isProbabilityMeasure hneg
  have hmp_def : blockMarkProb μ D L_b = (gwTreeMeasure μ).real (blockMarkEvent D L_b) := rfl
  have hB1 : B {true} = P E := by
    dsimp only [B]
    rw [bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) δ .of_discrete
        (by simp) (by simp),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, hδ, hmp_def, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top P E)]
  have hB0 : B {false} = P Eᶜ := by
    dsimp only [B]
    rw [bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false) δ .of_discrete
        (by simp) (by simp),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, hδ,
      hmp_def, ← probReal_compl_eq_one_sub (measurableSet_blockMarkEvent D L_b),
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top P Eᶜ)]
  ext s hs
  rw [cplNodeMeasure_def, Measure.map_apply measurable_cplPickTree hs,
    Measure.prod_apply_symm (measurable_cplPickTree hs), lintegral_countable', tsum_bool]
  have hT : M ((fun x ↦ (x, true)) ⁻¹' (cplPickTree ⁻¹' s)) = P[| E] s := by
    change M (Prod.fst ⁻¹' s) = P[| E] s
    rw [← Measure.map_apply measurable_fst hs, Measure.map_fst_prod, measure_univ, one_smul]
  have hF : M ((fun x ↦ (x, false)) ⁻¹' (cplPickTree ⁻¹' s)) = P[| Eᶜ] s := by
    change M (Prod.snd ⁻¹' s) = P[| Eᶜ] s
    rw [← Measure.map_apply measurable_snd hs, Measure.map_snd_prod, measure_univ, one_smul]
  change M ((fun x ↦ (x, false)) ⁻¹' (cplPickTree ⁻¹' s)) * B {false} +
      M ((fun x ↦ (x, true)) ⁻¹' (cplPickTree ⁻¹' s)) * B {true} = P s
  rw [hT, hF, hB1, hB0, add_comm, cond_apply (measurableSet_blockMarkEvent D L_b),
    cond_apply (measurableSet_blockMarkEvent D L_b).compl]
  rw [mul_comm (P E)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top P E), mul_one,
    mul_comm (P Eᶜ)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hneg (measure_ne_top P Eᶜ), mul_one,
    Set.inter_comm E s, Set.inter_comm Eᶜ s]
  exact measure_inter_add_sdiff s (measurableSet_blockMarkEvent D L_b)

/-- Injective child-block index mapping `List ℕ → ℕ`, placing all alive depth-`L_b` frontier
nodes of `cplPickTree x` into `Finset.range (blockSize L_b x.1.1 + blockSize L_b x.1.2)`. -/
def blockChildIndex (L_b : ℕ) (x : CplNode) (v : List ℕ) : ℕ :=
  if v ∈ ulamHarrisGenFinset (cplPickTree x) L_b then
    ((ulamHarrisGenFinset (cplPickTree x) L_b).filter
      (fun u ↦ Encodable.encode u < Encodable.encode v)).card
  else
    blockSize L_b x.1.1 + blockSize L_b x.1.2 + Encodable.encode v

/-- Definitional equation for `blockChildIndex`. -/
lemma blockChildIndex_def (L_b : ℕ) (x : CplNode) (v : List ℕ) :
    blockChildIndex L_b x v =
      if v ∈ ulamHarrisGenFinset (cplPickTree x) L_b then
        ((ulamHarrisGenFinset (cplPickTree x) L_b).filter
          (fun u ↦ Encodable.encode u < Encodable.encode v)).card
      else
        blockSize L_b x.1.1 + blockSize L_b x.1.2 + Encodable.encode v := by rfl

private lemma ulamHarrisGenSize_pick_le_sum (L_b : ℕ) (x : CplNode) :
    ulamHarrisGenSize (cplPickTree x) L_b ≤ blockSize L_b x.1.1 + blockSize L_b x.1.2 := by
  have hle (T : List ℕ → ℕ) : ulamHarrisGenSize T L_b ≤ blockSize L_b T := by
    have hbs_def : blockSize L_b T = ulamHarrisBallSize T L_b := rfl
    rw [hbs_def, ulamHarrisBallSize_eq_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self L_b))
  rw [cplPickTree_def]; split_ifs
  · exact (hle x.1.1).trans (Nat.le_add_right _ _)
  · exact (hle x.1.2).trans (Nat.le_add_left _ _)

/-- For any frontier node `v ∈ ulamHarrisGenFinset (cplPickTree x) L_b`,
`blockChildIndex L_b x v < blockSize L_b x.1.1 + blockSize L_b x.1.2`. -/
theorem blockChildIndex_lt_blockSize (L_b : ℕ) (x : CplNode) {v : List ℕ}
    (hv : v ∈ ulamHarrisGenFinset (cplPickTree x) L_b) :
    blockChildIndex L_b x v < blockSize L_b x.1.1 + blockSize L_b x.1.2 := by
  rw [blockChildIndex_def, ite_eq_left hv]
  have hss : (ulamHarrisGenFinset (cplPickTree x) L_b).filter
      (fun u ↦ Encodable.encode u < Encodable.encode v) ⊂
      ulamHarrisGenFinset (cplPickTree x) L_b :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
      have hmem : v ∈ (ulamHarrisGenFinset (cplPickTree x) L_b).filter
          (fun u ↦ Encodable.encode u < Encodable.encode v) := heq.symm ▸ hv
      exact (lt_irrefl _) (Finset.mem_filter.mp hmem).2⟩
  exact (Finset.card_lt_card hss).trans_le
    ((ulamHarrisGenSize_apply _ _).symm ▸ ulamHarrisGenSize_pick_le_sum L_b x)

/-- Injectivity of `blockChildIndex L_b x` on all `List ℕ`. -/
theorem blockChildIndex_injective (L_b : ℕ) (x : CplNode) :
    Function.Injective (blockChildIndex L_b x) := by
  intro v₁ v₂ heq
  let F := ulamHarrisGenFinset (cplPickTree x) L_b
  let Z := blockSize L_b x.1.1 + blockSize L_b x.1.2
  by_cases h1 : v₁ ∈ F <;> by_cases h2 : v₂ ∈ F
  · rw [blockChildIndex_def, ite_eq_left h1, blockChildIndex_def, ite_eq_left h2] at heq
    have hlt_card {a b : List ℕ} (ha : a ∈ F) (hb : b ∈ F)
        (hlt : Encodable.encode a < Encodable.encode b) :
        (F.filter (fun u ↦ Encodable.encode u < Encodable.encode a)).card <
          (F.filter (fun u ↦ Encodable.encode u < Encodable.encode b)).card :=
      Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
        ⟨fun u hu ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans hlt⟩,
          fun hset ↦ by
            have : a ∈ F.filter (fun u ↦ Encodable.encode u < Encodable.encode a) :=
              hset ▸ Finset.mem_filter.mpr ⟨ha, hlt⟩
            exact (lt_irrefl _) (Finset.mem_filter.mp this).2⟩
    rcases lt_trichotomy (Encodable.encode v₁) (Encodable.encode v₂) with hlt | hce | hgt
    · exact absurd heq (hlt_card h1 h2 hlt).ne
    · exact Encodable.encode_injective hce
    · exact absurd heq.symm (hlt_card h2 h1 hgt).ne
  · have hlt := blockChildIndex_lt_blockSize L_b x h1
    have hge : Z ≤ blockChildIndex L_b x v₂ := by
      rw [blockChildIndex_def, ite_eq_right h2]
      exact Nat.le_add_right _ _
    dsimp only [Z] at hge; omega
  · have hlt := blockChildIndex_lt_blockSize L_b x h2
    have hge : Z ≤ blockChildIndex L_b x v₁ := by
      rw [blockChildIndex_def, ite_eq_right h1]
      exact Nat.le_add_right _ _
    dsimp only [Z] at hge; omega
  · rw [blockChildIndex_def, ite_eq_right h1, blockChildIndex_def, ite_eq_right h2] at heq
    exact Encodable.encode_injective (Nat.add_left_cancel heq)

/-- Measurability of `fun x : CplNode ↦ blockChildIndex L_b x v`. -/
@[fun_prop]
theorem measurable_blockChildIndex (L_b : ℕ) (v : List ℕ) :
    Measurable (fun x : CplNode ↦ blockChildIndex L_b x v) := by
  let g : Finset (List ℕ) × ℕ → ℕ := fun p ↦
    if v ∈ p.1 then (p.1.filter (fun u ↦ Encodable.encode u < Encodable.encode v)).card
    else p.2 + Encodable.encode v
  have hg : Measurable g := measurable_of_countable g
  have h1 : Measurable (fun x : CplNode ↦ ulamHarrisGenFinset (cplPickTree x) L_b) :=
    (measurable_ulamHarrisGenFinset L_b).comp measurable_cplPickTree
  have h2 : Measurable (fun x : CplNode ↦ blockSize L_b x.1.1 + blockSize L_b x.1.2) :=
    ((measurable_blockSize L_b).comp (measurable_fst.comp measurable_fst)).add
      ((measurable_blockSize L_b).comp (measurable_snd.comp measurable_fst))
  exact hg.comp (h1.prodMk h2)

/-- Glued ordinary tree configuration `blockGlueTree L_b hL ξ : List ℕ → ℕ` constructed by
recursively gluing depth-`L_b` blocks along `blockChildIndex`. -/
def blockGlueTree (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) (x : List ℕ) : ℕ :=
  if _hx : x.length < L_b then
    cplPickTree (ξ []) x
  else
    blockGlueTree L_b hL
      (fun w ↦ ξ (blockChildIndex L_b (ξ []) (x.take L_b) :: w)) (x.drop L_b)
termination_by x.length
decreasing_by
  simp only [List.length_drop]
  have : L_b ≤ x.length := by omega
  omega

/-- Evaluation of `blockGlueTree` inside the root block (`x.length < L_b`). -/
theorem blockGlueTree_of_lt (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode)
    {x : List ℕ} (hx : x.length < L_b) :
    blockGlueTree L_b hL ξ x = cplPickTree (ξ []) x := by
  rw [blockGlueTree, dite_eq_left hx]

/-- Recursive step of `blockGlueTree` beyond depth `L_b` (`L_b ≤ x.length`). -/
theorem blockGlueTree_of_le (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode)
    {x : List ℕ} (hx : L_b ≤ x.length) :
    blockGlueTree L_b hL ξ x =
      blockGlueTree L_b hL
        (fun w ↦ ξ (blockChildIndex L_b (ξ []) (x.take L_b) :: w)) (x.drop L_b) := by
  rw [blockGlueTree, dite_eq_right (Nat.not_lt.mpr hx)]

private lemma measurable_blockGlueTree_eval (L_b : ℕ) (hL : 1 ≤ L_b) :
    ∀ k : ℕ, ∀ x : List ℕ, x.length < k →
      Measurable (fun ξ : List ℕ → CplNode ↦ blockGlueTree L_b hL ξ x)
  | 0, _, hx => by omega
  | k + 1, x, hx => by
    by_cases hlt : x.length < L_b
    · simp_rw [blockGlueTree_of_lt L_b hL _ hlt]
      exact (measurable_pi_apply x).comp (measurable_cplPickTree.comp (measurable_pi_apply []))
    · have hle : L_b ≤ x.length := Nat.le_of_not_lt hlt
      simp_rw [blockGlueTree_of_le L_b hL _ hle]
      have ih := measurable_blockGlueTree_eval L_b hL k (x.drop L_b) (by simp; omega)
      let F : ℕ × (ℕ → List ℕ → CplNode) → ℕ :=
        fun p ↦ blockGlueTree L_b hL (p.2 p.1) (x.drop L_b)
      have hF : Measurable F := measurable_from_prod_countable_right fun i ↦
        ih.comp (measurable_pi_apply i)
      have harg : Measurable (fun ξ : List ℕ → CplNode ↦
          (blockChildIndex L_b (ξ []) (x.take L_b), fun i w ↦ ξ (i :: w))) :=
        ((measurable_blockChildIndex L_b (x.take L_b)).comp (measurable_pi_apply [])).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (i :: w))
      exact hF.comp harg

/-- Measurability of `blockGlueTree L_b hL`. -/
@[fun_prop]
theorem measurable_blockGlueTree (L_b : ℕ) (hL : 1 ≤ L_b) :
    Measurable (blockGlueTree L_b hL) :=
  measurable_pi_iff.mpr fun x ↦
    measurable_blockGlueTree_eval L_b hL (x.length + 1) x (Nat.lt_succ_self _)

/-- Product coupling measure `Measure.infinitePi (fun _ : List ℕ ↦ cplNodeMeasure μ D L_b δ)`
on `List ℕ → CplNode`. -/
noncomputable def cplPiMeasure (μ : Measure ℕ) (D L_b : ℕ) (δ : unitInterval) :
    Measure (List ℕ → CplNode) :=
  Measure.infinitePi (fun _ : List ℕ ↦ cplNodeMeasure μ D L_b δ)

/-- Definitional equation for `cplPiMeasure`. -/
lemma cplPiMeasure_def (μ : Measure ℕ) (D L_b : ℕ) (δ : unitInterval) :
    cplPiMeasure μ D L_b δ = Measure.infinitePi (fun _ : List ℕ ↦ cplNodeMeasure μ D L_b δ) := by
  rfl

private noncomputable def cplRootEquiv :
    (List ℕ → CplNode) ≃ᵐ CplNode × (ℕ → List ℕ → CplNode) where
  toFun ξ := (ξ [], fun i w ↦ ξ (i :: w))
  invFun p w := match w with | [] => p.1 | i :: u => p.2 i u
  left_inv ξ := funext fun w ↦ by cases w <;> rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply []).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (i :: w))
  measurable_invFun := measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: w => (measurable_pi_apply w).comp ((measurable_pi_apply i).comp measurable_snd)

@[simp]
private lemma cplRootEquiv_apply (ξ : List ℕ → CplNode) :
    cplRootEquiv ξ = (ξ [], fun i w ↦ ξ (i :: w)) := rfl

private lemma cplPiMeasure_map_rootShift (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (D L_b : ℕ) (δ : unitInterval)
    (hpos : gwTreeMeasure μ (blockMarkEvent D L_b) ≠ 0)
    (hneg : gwTreeMeasure μ (blockMarkEvent D L_b)ᶜ ≠ 0) :
    (cplPiMeasure μ D L_b δ).map cplRootEquiv =
      (cplNodeMeasure μ D L_b δ).prod
        (Measure.infinitePi fun _ : ℕ ↦ cplPiMeasure μ D L_b δ) := by
  have := isProbabilityMeasure_cplNodeMeasure μ D L_b δ hpos hneg
  let ν := cplNodeMeasure μ D L_b δ
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : List ℕ ↦ ν)
    (e := fun _ : Unit ↦ ([] : List ℕ)) (g := fun p : ℕ × List ℕ ↦ p.1 :: p.2)
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl)
    (Set.disjoint_left.mpr <| by rintro _ ⟨_, rfl⟩ ⟨⟨_, _⟩, h⟩; simp at h)
  have hmp := congrArg (Measure.map (Prod.map (fun f : Unit → CplNode ↦ f ())
    (MeasurableEquiv.curry ℕ (List ℕ) CplNode))) hpair
  rw [Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop)
    (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at hmp
  simp only [Function.comp_def] at hmp
  rw [Measure.infinitePi_map_eval,
    Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : List ℕ) ↦ ν)] at hmp
  exact hmp

/-- Pushforward of `cplPiMeasure` under `blockGlueTree L_b hL` is `gwTreeMeasure μ`. -/
theorem cplPiMeasure_map_blockGlueTree (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (D L_b : ℕ) (hL : 1 ≤ L_b) (δ : unitInterval)
    (hpos : gwTreeMeasure μ (blockMarkEvent D L_b) ≠ 0)
    (hneg : gwTreeMeasure μ (blockMarkEvent D L_b)ᶜ ≠ 0)
    (hδ : (δ : ℝ) = blockMarkProb μ D L_b) :
    (cplPiMeasure μ D L_b δ).map (blockGlueTree L_b hL) = gwTreeMeasure μ := by
  have := isProbabilityMeasure_cplNodeMeasure μ D L_b δ hpos hneg
  have hP_prob : IsProbabilityMeasure (cplPiMeasure μ D L_b δ) := by
    rw [cplPiMeasure_def]; infer_instance
  rw [gwTreeMeasure_def]
  refine Measure.eq_infinitePi _ fun s t _ ↦ ?_
  let M : ℕ := (s.image List.length).sup id + 1
  have hM : ∀ x ∈ s, x.length < M * L_b := fun x hx ↦ by
    have hx_le : x.length ≤ (s.image List.length).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem List.length hx)
    calc x.length < (s.image List.length).sup id + 1 := by omega
      _ = ((s.image List.length).sup id + 1) * 1 := (mul_one _).symm
      _ ≤ M * L_b := Nat.mul_le_mul_left M hL
  rw [Measure.map_apply (measurable_blockGlueTree L_b hL)
    (MeasurableSet.pi s.countable_toSet fun _ _ ↦ .of_discrete)]
  suffices hgen : ∀ Q : ℕ, ∀ (s : Finset (List ℕ)), (∀ x ∈ s, x.length < Q * L_b) →
      cplPiMeasure μ D L_b δ (blockGlueTree L_b hL ⁻¹' Set.pi (s : Set (List ℕ)) t) =
        ∏ x ∈ s, μ (t x) from hgen M s hM
  intro Q
  induction Q generalizing t with
  | zero =>
    intro s hs
    have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by have := hs x hx; omega
    subst hs0; simp
  | succ Q ih =>
    intro s hs
    classical
    let s₀ := s.filter (fun x ↦ x.length < L_b)
    let s₁ := s.filter (fun x ↦ L_b ≤ x.length)
    have hs_union : s = s₀ ∪ s₁ := by
      ext x; simp only [s₀, s₁, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hx ↦ ?_, by rintro (h | h) <;> exact h.1⟩
      by_cases h : x.length < L_b
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, Nat.le_of_not_lt h⟩
    have hs_disj : Disjoint s₀ s₁ := Finset.disjoint_left.mpr fun x h0 h1 ↦ by
      simp only [s₀, s₁, Finset.mem_filter] at h0 h1; omega
    let V := s₁.image (fun x ↦ x.take L_b)
    let J : List ℕ → Finset (List ℕ) :=
      fun v ↦ (s₁.filter (fun x ↦ x.take L_b = v)).image (List.drop L_b)
    have hV_len {v : List ℕ} (hv : v ∈ V) : v.length = L_b := by
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      exact List.length_take_of_le (Finset.mem_filter.mp hx).2
    have hJ_len {v u : List ℕ} (hv : v ∈ V) (hu : u ∈ J v) :
        v ++ u ∈ s₁ ∧ u.length < Q * L_b := by
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hx1, htake⟩
      have hx_len := hs x (Finset.mem_filter.mp hx1).1
      have hLx := (Finset.mem_filter.mp hx1).2
      have hvu : v ++ x.drop L_b = x := by rw [← htake]; exact List.take_append_drop L_b x
      refine ⟨by rw [hvu]; exact hx1, ?_⟩
      rw [List.length_drop]; rw [Nat.succ_mul] at hx_len; omega
    have hJ_inj {v : List ℕ} (hv : v ∈ V) {u : List ℕ} :
        (v ++ u).take L_b = v ∧ (v ++ u).drop L_b = u := by
      rw [List.take_left' (hV_len hv), List.drop_left' (hV_len hv)]
      exact ⟨rfl, rfl⟩
    let A₀ : Set CplNode := {x₀ | ∀ x ∈ s₀, cplPickTree x₀ x ∈ t x}
    have hA₀ : MeasurableSet A₀ := by
      rw [show A₀ = cplPickTree ⁻¹' Set.pi (s₀ : Set (List ℕ)) t from rfl]
      exact measurable_cplPickTree (MeasurableSet.pi s₀.countable_toSet fun _ _ ↦ .of_discrete)
    let B : List ℕ → Set (List ℕ → CplNode) := fun v ↦
      {η | ∀ u ∈ J v, blockGlueTree L_b hL η u ∈ t (v ++ u)}
    have hB (v : List ℕ) : MeasurableSet (B v) := by
      rw [show B v = blockGlueTree L_b hL ⁻¹' Set.pi (J v : Set (List ℕ)) (fun u ↦ t (v ++ u))
        from rfl]
      exact (measurable_blockGlueTree L_b hL)
        (MeasurableSet.pi (J v).countable_toSet fun _ _ ↦ .of_discrete)
    let E_pair : Set (CplNode × (ℕ → List ℕ → CplNode)) :=
      {p | p.1 ∈ A₀ ∧ ∀ v ∈ V, p.2 (blockChildIndex L_b p.1 v) ∈ B v}
    have hE_pair : MeasurableSet E_pair := by
      have h1 : MeasurableSet (A₀ ×ˢ (Set.univ : Set (ℕ → List ℕ → CplNode))) :=
        hA₀.prod MeasurableSet.univ
      have h2 (v : List ℕ) : MeasurableSet
          {p : CplNode × (ℕ → List ℕ → CplNode) | p.2 (blockChildIndex L_b p.1 v) ∈ B v} := by
        let ev : ℕ × (ℕ → List ℕ → CplNode) → List ℕ → CplNode := fun q ↦ q.2 q.1
        have hev : Measurable ev :=
          measurable_from_prod_countable_right fun i ↦ measurable_pi_apply i
        have hcomp : Measurable (fun p : CplNode × (ℕ → List ℕ → CplNode) ↦
            p.2 (blockChildIndex L_b p.1 v)) :=
          hev.comp (((measurable_blockChildIndex L_b v).comp measurable_fst).prodMk measurable_snd)
        exact hcomp (hB v)
      rw [show E_pair = (A₀ ×ˢ Set.univ) ∩ ⋂ v ∈ (V : Set (List ℕ)),
          {p : CplNode × (ℕ → List ℕ → CplNode) | p.2 (blockChildIndex L_b p.1 v) ∈ B v} by
        ext p; simp [E_pair]]
      exact h1.inter (MeasurableSet.biInter V.countable_toSet fun v _ ↦ h2 v)
    have hpre : blockGlueTree L_b hL ⁻¹' Set.pi (s : Set (List ℕ)) t = cplRootEquiv ⁻¹' E_pair := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, E_pair, Set.mem_ofPred_eq,
        cplRootEquiv_apply, A₀, B]
      refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun v hv u hu ↦ ?_⟩, fun ⟨h0, h1⟩ x hx ↦ ?_⟩
      · have hx_s := Finset.mem_filter.mp hx
        rw [← blockGlueTree_of_lt L_b hL ξ hx_s.2]
        exact h x hx_s.1
      · have hvu := (hJ_len hv hu).1
        have hx_len := (Finset.mem_filter.mp hvu).2
        have hgl := blockGlueTree_of_le L_b hL ξ hx_len
        rw [(hJ_inj hv).1, (hJ_inj hv).2] at hgl
        rw [← hgl]
        exact h (v ++ u) (Finset.mem_filter.mp hvu).1
      · rw [hs_union, Finset.mem_union] at hx
        rcases hx with hx0 | hx1
        · rw [blockGlueTree_of_lt L_b hL ξ (Finset.mem_filter.mp hx0).2]
          exact h0 x hx0
        · have hx_le := (Finset.mem_filter.mp hx1).2
          have hv : x.take L_b ∈ V := Finset.mem_image_of_mem _ hx1
          have hu : x.drop L_b ∈ J (x.take L_b) :=
            Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx1, rfl⟩, rfl⟩
          have hvu : x.take L_b ++ x.drop L_b = x := List.take_append_drop L_b x
          rw [blockGlueTree_of_le L_b hL ξ hx_le]
          simpa [hvu] using h1 (x.take L_b) hv (x.drop L_b) hu
    let P_sub := Measure.infinitePi fun _ : ℕ ↦ cplPiMeasure μ D L_b δ
    have h_inner (x₀ : CplNode) :
        P_sub {g | ∀ v ∈ V, g (blockChildIndex L_b x₀ v) ∈ B v} =
          ∏ v ∈ V, ∏ u ∈ J v, μ (t (v ++ u)) := by
      let projV : (ℕ → List ℕ → CplNode) → (↥V → List ℕ → CplNode) :=
        fun g v ↦ g (blockChildIndex L_b x₀ v.1)
      have hproj_m : Measurable projV := measurable_pi_iff.mpr fun v ↦ measurable_pi_apply _
      have hproj_inj : Function.Injective (fun v : ↥V ↦ blockChildIndex L_b x₀ v.1) :=
        fun v₁ v₂ h ↦ Subtype.ext (blockChildIndex_injective L_b x₀ h)
      have hmap : P_sub.map projV = Measure.infinitePi (fun _ : ↥V ↦ cplPiMeasure μ D L_b δ) :=
        Measure.map_infinitePi_infinitePi_of_inj hproj_inj
      have hset : {g | ∀ v ∈ V, g (blockChildIndex L_b x₀ v) ∈ B v} =
          projV ⁻¹' Set.pi (Finset.univ : Finset ↥V) (fun v ↦ B v.1) := by
        ext g; simp [projV]
      rw [hset, ← Measure.map_apply hproj_m
          (MeasurableSet.pi Finset.univ.countable_toSet fun v _ ↦ hB v.1),
        hmap, Measure.infinitePi_pi _ fun v _ ↦ hB v.1,
        Finset.prod_coe_sort V (fun v ↦ cplPiMeasure μ D L_b δ (B v))]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      exact ih (fun u ↦ t (v ++ u)) (fun _ ↦ .of_discrete) (J v)
        (fun u hu ↦ (hJ_len hv hu).2)
    have hprod_s1 : ∏ v ∈ V, ∏ u ∈ J v, μ (t (v ++ u)) = ∏ x ∈ s₁, μ (t x) := by
      have hs1_eq : s₁ = V.biUnion fun v ↦ (J v).image (fun u ↦ v ++ u) := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_image, V, J]
        refine ⟨fun hx ↦ ⟨x.take L_b, ⟨x, hx, rfl⟩, x.drop L_b,
            ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩, List.take_append_drop L_b x⟩, ?_⟩
        rintro ⟨v, ⟨y, hy, rfl⟩, u, ⟨z, hz, rfl⟩, rfl⟩
        have htz := (Finset.mem_filter.mp hz).2
        rw [← htz, List.take_append_drop L_b z]
        exact (Finset.mem_filter.mp hz).1
      have hdisj : Set.PairwiseDisjoint (V : Set (List ℕ))
          (fun v ↦ (J v).image (fun u ↦ v ++ u)) := fun v₁ hv₁ v₂ hv₂ hne ↦
        Finset.disjoint_left.mpr fun w hw1 hw2 ↦ hne <| by
          rcases Finset.mem_image.mp hw1 with ⟨u₁, _, rfl⟩
          rcases Finset.mem_image.mp hw2 with ⟨u₂, _, heq⟩
          have h1 := congrArg (List.take L_b) heq.symm
          rwa [List.take_left' (hV_len hv₁), List.take_left' (hV_len hv₂)] at h1
      conv_rhs => rw [hs1_eq, Finset.prod_biUnion hdisj]
      exact Finset.prod_congr rfl fun v _ ↦
        (Finset.prod_image (f := fun x ↦ μ (t x))
          fun _ _ _ _ heq ↦ List.append_cancel_left heq).symm
    have hA₀_eq : cplNodeMeasure μ D L_b δ A₀ = ∏ x ∈ s₀, μ (t x) := by
      rw [show A₀ = cplPickTree ⁻¹' Set.pi (s₀ : Set (List ℕ)) t from rfl,
        ← Measure.map_apply measurable_cplPickTree
          (MeasurableSet.pi s₀.countable_toSet fun _ _ ↦ .of_discrete),
        cplNodeMeasure_map_cplPickTree μ D L_b δ hpos hneg hδ,
        gwTreeMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete]
    rw [hpre, ← Measure.map_apply cplRootEquiv.measurable hE_pair,
      cplPiMeasure_map_rootShift μ D L_b δ hpos hneg, Measure.prod_apply hE_pair]
    have h_fub (x₀ : CplNode) :
        (Measure.infinitePi fun _ : ℕ ↦ cplPiMeasure μ D L_b δ) (Prod.mk x₀ ⁻¹' E_pair) =
          A₀.indicator (fun _ ↦ ∏ x ∈ s₁, μ (t x)) x₀ := by
      by_cases hx₀ : x₀ ∈ A₀
      · rw [Set.indicator_of_mem hx₀, show Prod.mk x₀ ⁻¹' E_pair =
          {g | ∀ v ∈ V, g (blockChildIndex L_b x₀ v) ∈ B v} by ext g; simp [E_pair, hx₀],
          h_inner x₀, hprod_s1]
      · rw [Set.indicator_of_notMem hx₀,
          show Prod.mk x₀ ⁻¹' E_pair = ∅ by ext g; simp [E_pair, hx₀],
          measure_empty]
    simp_rw [h_fub]
    rw [lintegral_indicator hA₀, lintegral_const, Measure.restrict_apply_univ,
      hA₀_eq, mul_comm, hs_union, Finset.prod_union hs_disj]

end CouplingConstruction

/-! ### 2. Block-Tree Projection and Deterministic Message Domination -/

section CouplingDomination

/-- Projection of a coupling array `ξ : List ℕ → CplNode` onto a `MarkedBlockTree` `(Z, mark)`
with `Z w = blockSize L_b (ξ w).1.1 + blockSize L_b (ξ w).1.2` and `mark w = (ξ w).2`. -/
def projBlk (L_b : ℕ) (ξ : List ℕ → CplNode) : MarkedBlockTree :=
  (fun w ↦ blockSize L_b (ξ w).1.1 + blockSize L_b (ξ w).1.2, fun w ↦ (ξ w).2)

/-- Definitional equation for `projBlk`. -/
lemma projBlk_def (L_b : ℕ) (ξ : List ℕ → CplNode) :
    projBlk L_b ξ =
      (fun w ↦ blockSize L_b (ξ w).1.1 + blockSize L_b (ξ w).1.2, fun w ↦ (ξ w).2) := by rfl

/-- Measurability of `projBlk L_b`. -/
@[fun_prop]
theorem measurable_projBlk (L_b : ℕ) : Measurable (projBlk L_b) :=
  (measurable_pi_iff.mpr fun w ↦
    ((measurable_blockSize L_b).comp
      (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply w)))).add
    ((measurable_blockSize L_b).comp
      (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply w))))).prodMk
    (measurable_pi_iff.mpr fun w ↦ measurable_snd.comp (measurable_pi_apply w))

private lemma infinitePi_prod_map_pair' {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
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

private noncomputable def pairTreeEquiv' : MarkedBlockTree ≃ᵐ (List ℕ → ℕ × Bool) where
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

/-- Pushforward of `cplPiMeasure μ D L_b δ` under `projBlk L_b` equals
`markedBlockTreeMeasure (blockVarLaw μ D L_b) δ`. -/
theorem cplPiMeasure_map_projBlk (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (D L_b : ℕ) (δ : unitInterval)
    (hpos : gwTreeMeasure μ (blockMarkEvent D L_b) ≠ 0)
    (hneg : gwTreeMeasure μ (blockMarkEvent D L_b)ᶜ ≠ 0) :
    (cplPiMeasure μ D L_b δ).map (projBlk L_b) =
      markedBlockTreeMeasure (blockVarLaw μ D L_b) δ := by
  have := isProbabilityMeasure_cplNodeMeasure μ D L_b δ hpos hneg
  have := cond_isProbabilityMeasure hpos
  have := cond_isProbabilityMeasure hneg
  have hlaw := (blockSize_prod_hasLaw_blockVarLaw μ D L_b hpos hneg).2
  have hvar_prob : IsProbabilityMeasure (blockVarLaw μ D L_b) := by
    rw [← hlaw.map_eq]; infer_instance
  let toPair : CplNode → ℕ × Bool := fun x ↦ (blockSize L_b x.1.1 + blockSize L_b x.1.2, x.2)
  have hm_pair : Measurable toPair :=
    (((measurable_blockSize L_b).comp (measurable_fst.comp measurable_fst)).add
      ((measurable_blockSize L_b).comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  let sumFn : (List ℕ → ℕ) × (List ℕ → ℕ) → ℕ :=
    fun p ↦ blockSize L_b p.1 + blockSize L_b p.2
  have hm_sum : Measurable sumFn :=
    ((measurable_blockSize L_b).comp measurable_fst).add
      ((measurable_blockSize L_b).comp measurable_snd)
  have hnode : (cplNodeMeasure μ D L_b δ).map toPair =
      (blockVarLaw μ D L_b).prod (bernoulliMeasure true false δ) := by
    rw [cplNodeMeasure_def, show toPair = Prod.map sumFn id from rfl,
      ← Measure.map_prod_map _ _ hm_sum measurable_id, hlaw.map_eq, Measure.map_id]
  refine pairTreeEquiv'.map_measurableEquiv_injective ?_
  rw [Measure.map_map pairTreeEquiv'.measurable (measurable_projBlk L_b),
    show ⇑pairTreeEquiv' ∘ projBlk L_b = fun ξ w ↦ toPair (ξ w) by
      funext ξ w; rw [Function.comp_apply, projBlk_def]; rfl,
    cplPiMeasure_def, Measure.infinitePi_map_pi _ (fun _ ↦ hm_pair),
    markedBlockTreeMeasure_def, gwTreeMeasure_def]
  simp_rw [hnode]
  exact (infinitePi_prod_map_pair' (fun _ ↦ blockVarLaw μ D L_b)
    (fun _ ↦ bernoulliMeasure true false δ)).symm

private lemma ae_cplPiMeasure_notMem_blockMark (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (D L_b : ℕ) (δ : unitInterval)
    (hpos : gwTreeMeasure μ (blockMarkEvent D L_b) ≠ 0)
    (hneg : gwTreeMeasure μ (blockMarkEvent D L_b)ᶜ ≠ 0) :
    ∀ᵐ ξ ∂cplPiMeasure μ D L_b δ, ∀ w : List ℕ, (ξ w).1.2 ∉ blockMarkEvent D L_b := by
  have := isProbabilityMeasure_cplNodeMeasure μ D L_b δ hpos hneg
  have := cond_isProbabilityMeasure hpos
  have := cond_isProbabilityMeasure hneg
  refine ae_all_iff.mpr fun w ↦ ?_
  have hm : Measurable (fun ξ : List ℕ → CplNode ↦ (ξ w).1.2) :=
    measurable_snd.comp (measurable_fst.comp (measurable_pi_apply w))
  rw [ae_iff, show {ξ : List ℕ → CplNode | ¬ (ξ w).1.2 ∉ blockMarkEvent D L_b} =
      (fun ξ ↦ (ξ w).1.2) ⁻¹' blockMarkEvent D L_b by ext; simp,
    ← Measure.map_apply hm (measurableSet_blockMarkEvent D L_b),
    show (fun ξ : List ℕ → CplNode ↦ (ξ w).1.2) =
      (Prod.snd ∘ Prod.fst : CplNode → List ℕ → ℕ) ∘ (fun ξ ↦ ξ w) from rfl,
    ← Measure.map_map (measurable_snd.comp measurable_fst) (measurable_pi_apply w),
    cplPiMeasure_def, (measurePreserving_eval_infinitePi _ w).map_eq, cplNodeMeasure_def,
    ← Measure.map_map measurable_snd measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul,
    Measure.map_snd_prod, measure_univ, one_smul,
    cond_apply (measurableSet_blockMarkEvent D L_b).compl]
  simp

private def blkAddr (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) (x : List ℕ) : List ℕ :=
  if _hx : x.length < L_b then []
  else blockChildIndex L_b (ξ []) (x.take L_b) ::
    blkAddr L_b hL (fun w ↦ ξ (blockChildIndex L_b (ξ []) (x.take L_b) :: w)) (x.drop L_b)
termination_by x.length
decreasing_by
  simp only [List.length_drop]
  have : L_b ≤ x.length := by omega
  omega

private def blkShift (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) (x : List ℕ) :
    List ℕ → CplNode :=
  if _hx : x.length < L_b then ξ
  else blkShift L_b hL (fun w ↦ ξ (blockChildIndex L_b (ξ []) (x.take L_b) :: w)) (x.drop L_b)
termination_by x.length
decreasing_by
  simp only [List.length_drop]
  have : L_b ≤ x.length := by omega
  omega

private def blkRem (L_b : ℕ) (hL : 1 ≤ L_b) (x : List ℕ) : List ℕ :=
  if _hx : x.length < L_b then x else blkRem L_b hL (x.drop L_b)
termination_by x.length
decreasing_by
  simp only [List.length_drop]
  have : L_b ≤ x.length := by omega
  omega

private lemma blkAddr_of_lt {L_b : ℕ} (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) {x : List ℕ}
    (hx : x.length < L_b) : blkAddr L_b hL ξ x = [] := by
  rw [blkAddr, dite_eq_left hx]

private lemma blkAddr_of_le {L_b : ℕ} (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) {x : List ℕ}
    (hx : L_b ≤ x.length) :
    blkAddr L_b hL ξ x = blockChildIndex L_b (ξ []) (x.take L_b) ::
      blkAddr L_b hL (fun w ↦ ξ (blockChildIndex L_b (ξ []) (x.take L_b) :: w)) (x.drop L_b) := by
  rw [blkAddr, dite_eq_right (Nat.not_lt.mpr hx)]

private lemma blkShift_of_lt {L_b : ℕ} (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) {x : List ℕ}
    (hx : x.length < L_b) : blkShift L_b hL ξ x = ξ := by
  rw [blkShift, dite_eq_left hx]

private lemma blkShift_of_le {L_b : ℕ} (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) {x : List ℕ}
    (hx : L_b ≤ x.length) :
    blkShift L_b hL ξ x =
      blkShift L_b hL (fun w ↦ ξ (blockChildIndex L_b (ξ []) (x.take L_b) :: w)) (x.drop L_b) := by
  rw [blkShift, dite_eq_right (Nat.not_lt.mpr hx)]

private lemma blkRem_of_lt {L_b : ℕ} (hL : 1 ≤ L_b) {x : List ℕ} (hx : x.length < L_b) :
    blkRem L_b hL x = x := by
  rw [blkRem, dite_eq_left hx]

private lemma blkRem_of_le {L_b : ℕ} (hL : 1 ≤ L_b) {x : List ℕ} (hx : L_b ≤ x.length) :
    blkRem L_b hL x = blkRem L_b hL (x.drop L_b) := by
  rw [blkRem, dite_eq_right (Nat.not_lt.mpr hx)]

private lemma blkRem_length_lt (L_b : ℕ) (hL : 1 ≤ L_b) (x : List ℕ) :
    (blkRem L_b hL x).length < L_b := by
  fun_induction blkRem L_b hL x with
  | case1 x hx => exact hx
  | case2 x _ ih => exact ih

private lemma blkShift_eq (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) (x : List ℕ) :
    blkShift L_b hL ξ x = fun z ↦ ξ (blkAddr L_b hL ξ x ++ z) := by
  fun_induction blkAddr L_b hL ξ x with
  | case1 ξ x hx =>
    rw [blkShift_of_lt hL ξ hx]; rfl
  | case2 ξ x hx ih =>
    rw [blkShift_of_le hL ξ (Nat.le_of_not_lt hx), ih]
    funext z; simp [List.cons_append]

private lemma blkData_spec (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) (x : List ℕ) :
    x.length = (blkAddr L_b hL ξ x).length * L_b + (blkRem L_b hL x).length ∧
    blockGlueTree L_b hL ξ x = cplPickTree (ξ (blkAddr L_b hL ξ x)) (blkRem L_b hL x) := by
  fun_induction blkAddr L_b hL ξ x with
  | case1 ξ x hx =>
    rw [blkRem_of_lt hL hx, blockGlueTree_of_lt L_b hL ξ hx]
    simp
  | case2 ξ x hx ih =>
    have hle : L_b ≤ x.length := Nat.le_of_not_lt hx
    rw [blkRem_of_le hL hle, blockGlueTree_of_le L_b hL ξ hle, List.length_cons, Nat.succ_mul]
    rcases ih with ⟨hlen, htree⟩
    rw [List.length_drop] at hlen
    refine ⟨by omega, ?_⟩
    simpa [List.cons_append] using htree

private lemma blkAddr_step_drop (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode)
    {v u : List ℕ} (hv : v.length = L_b) :
    blkAddr L_b hL ξ (v ++ u) =
      blockChildIndex L_b (ξ []) v ::
        blkAddr L_b hL (fun w ↦ ξ (blockChildIndex L_b (ξ []) v :: w)) u := by
  have hle : L_b ≤ (v ++ u).length := by simp [hv]
  rw [blkAddr_of_le hL ξ hle, List.take_left' hv, List.drop_left' hv]

private lemma blockGlueTree_shift_eq (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode)
    {v : List ℕ} (hv : v.length = L_b) :
    ulamHarrisShift v (blockGlueTree L_b hL ξ) =
      blockGlueTree L_b hL (fun w ↦ ξ (blockChildIndex L_b (ξ []) v :: w)) := by
  ext u
  have hle : L_b ≤ (v ++ u).length := by simp [hv]
  rw [ulamHarrisShift_apply, blockGlueTree_of_le L_b hL ξ hle,
    List.take_left' hv, List.drop_left' hv]

private lemma blkAddr_take_commonPrefix (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) :
    ∀ (q : ℕ) (x v : List ℕ), q * L_b ≤ List.commonPrefixLength x v →
      q ≤ List.commonPrefixLength (blkAddr L_b hL ξ x) (blkAddr L_b hL ξ v)
  | 0, _, _, _ => Nat.zero_le _
  | q + 1, x, v, hq => by
    have hq' := List.le_commonPrefixLength_iff.mp hq
    have hq_pos : L_b ≤ (q + 1) * L_b := by nlinarith
    have hx_len : L_b ≤ x.length := by omega
    have hv_len : L_b ≤ v.length := by omega
    have htake : x.take L_b = v.take L_b := by
      have ht := congrArg (List.take L_b) hq'.2.2
      rwa [List.take_take, List.take_take, min_eq_left hq_pos] at ht
    rw [blkAddr_of_le hL ξ hx_len, blkAddr_of_le hL ξ hv_len, htake,
      List.commonPrefixLength_cons_cons, ite_eq_left rfl]
    refine Nat.succ_le_succ (blkAddr_take_commonPrefix L_b hL _ q (x.drop L_b) (v.drop L_b) ?_)
    rw [Nat.succ_mul] at hq'
    refine List.le_commonPrefixLength_iff.mpr ⟨?_, ?_, ?_⟩
    · simp only [List.length_drop]; omega
    · simp only [List.length_drop]; omega
    · have hdrop := congrArg (List.drop L_b) hq'.2.2
      rwa [List.drop_take, List.drop_take, show q * L_b + L_b - L_b = q * L_b by omega] at hdrop

private lemma blkData_alive (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) :
    ∀ k : ℕ, ∀ x : List ℕ, x.length < k →
      ulamHarrisAlive (blockGlueTree L_b hL ξ) x = true →
      ulamHarrisAlive (projBlk L_b ξ).1 (blkAddr L_b hL ξ x) = true ∧
      ulamHarrisAlive (cplPickTree (ξ (blkAddr L_b hL ξ x))) (blkRem L_b hL x) = true
  | 0, _, hx, _ => by omega
  | k + 1, x, hx, halive => by
    by_cases hlt : x.length < L_b
    · rw [blkAddr_of_lt hL ξ hlt, blkRem_of_lt hL hlt]
      refine ⟨ulamHarrisAlive_nil _, ?_⟩
      rwa [show ulamHarrisAlive (cplPickTree (ξ [])) x =
          ulamHarrisAlive (blockGlueTree L_b hL ξ) x from
        ulamHarrisAlive_congr_of_length_lt fun w hw ↦
          (blockGlueTree_of_lt L_b hL ξ (hw.trans hlt)).symm]
    · have hle : L_b ≤ x.length := Nat.le_of_not_lt hlt
      let v := x.take L_b
      let u := x.drop L_b
      let c := blockChildIndex L_b (ξ []) v
      have hvu : v ++ u = x := List.take_append_drop L_b x
      have hal' := halive
      rw [← hvu, ulamHarrisAlive_append, Bool.and_eq_true] at hal'
      have hv_len : v.length = L_b := List.length_take_of_le hle
      have hv_alive : ulamHarrisAlive (cplPickTree (ξ [])) v = true := by
        rw [show ulamHarrisAlive (cplPickTree (ξ [])) v =
            ulamHarrisAlive (blockGlueTree L_b hL ξ) v from
          ulamHarrisAlive_congr_of_length_lt fun w hw ↦
            (blockGlueTree_of_lt L_b hL ξ (hw.trans_eq hv_len)).symm]
        exact hal'.1
      have hv_mem : v ∈ ulamHarrisGenFinset (cplPickTree (ξ [])) L_b :=
        mem_ulamHarrisGenFinset.mpr ⟨hv_len, hv_alive⟩
      have hc_lt : c < (projBlk L_b ξ).1 [] := blockChildIndex_lt_blockSize L_b (ξ []) hv_mem
      have hu_alive : ulamHarrisAlive (blockGlueTree L_b hL (fun w ↦ ξ (c :: w))) u = true := by
        simpa [blockGlueTree_shift_eq L_b hL ξ hv_len] using hal'.2
      have ih := blkData_alive L_b hL (fun w ↦ ξ (c :: w)) k u (by simp [u]; omega) hu_alive
      rw [blkAddr_of_le hL ξ hle, blkRem_of_le hL hle]
      refine ⟨?_, ?_⟩
      · rw [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hc_lt, ih.1⟩
      · simpa [List.cons_append] using ih.2

private lemma gwNodeIsBad_imp_blockIsBad (D r L_b : ℕ) (hL : 1 ≤ L_b) (hrL : r ≤ L_b)
    (ξ : List ℕ → CplNode) (hclean : ∀ w : List ℕ, (ξ w).1.2 ∉ blockMarkEvent D L_b)
    (ep : Bool) {x : List ℕ} (_hx : ulamHarrisAlive (blockGlueTree L_b hL ξ) x = true)
    (hbad : gwNodeIsBad D r (blockGlueTree L_b hL ξ) x = true) :
    blockIsBad (projBlk L_b ξ).1 (projBlk L_b ξ).2 ep (blkAddr L_b hL ξ x) = true := by
  rcases (gwNodeIsBad_eq_true_iff D r (blockGlueTree L_b hL ξ) x).mp hbad with
    ⟨v, hv_alive, hv_deg, hdist⟩
  obtain ⟨hwv_alive, hremv_alive⟩ := blkData_alive L_b hL ξ (v.length + 1) v (Nat.lt_succ_self _)
    hv_alive
  obtain ⟨hv_len, hv_tree⟩ := blkData_spec L_b hL ξ v
  obtain ⟨hx_len, _⟩ := blkData_spec L_b hL ξ x
  have hmark_v : (projBlk L_b ξ).2 (blkAddr L_b hL ξ v) = true := by
    have hmem : cplPickTree (ξ (blkAddr L_b hL ξ v)) ∈ blockMarkEvent D L_b :=
      ⟨blkRem L_b hL v, blkRem_length_lt L_b hL v, hremv_alive, hv_tree ▸ hv_deg⟩
    by_contra hfalse
    have hfb : (ξ (blkAddr L_b hL ξ v)).2 = false := Bool.eq_false_iff.mpr hfalse
    have hpick : cplPickTree (ξ (blkAddr L_b hL ξ v)) = (ξ (blkAddr L_b hL ξ v)).1.2 := by
      simp [cplPickTree, hfb]
    exact hclean _ (hpick ▸ hmem)
  have hdist_blk : ulamHarrisTreeDist (blkAddr L_b hL ξ x) (blkAddr L_b hL ξ v) ≤ 2 := by
    let lca := List.commonPrefixLength x v
    let q := lca / L_b
    have hq_le : q * L_b ≤ lca := Nat.div_mul_le_self lca L_b
    have hlca_lt : lca < (q + 1) * L_b := by
      rw [Nat.succ_mul]; exact Nat.lt_div_mul_add (by omega)
    have hqc : q ≤ List.commonPrefixLength (blkAddr L_b hL ξ x) (blkAddr L_b hL ξ v) :=
      blkAddr_take_commonPrefix L_b hL ξ q x v hq_le
    have hxl := List.commonPrefixLength_le_length_left x v
    have hvl := List.commonPrefixLength_le_length_right x v
    rw [ulamHarrisTreeDist_def] at hdist
    have hx_bnd : x.length ≤ lca + r := by omega
    have hv_bnd : v.length ≤ lca + r := by omega
    have hx_q : (blkAddr L_b hL ξ x).length ≤ q + 1 := by
      have : (blkAddr L_b hL ξ x).length * L_b < (q + 2) * L_b := by
        calc (blkAddr L_b hL ξ x).length * L_b ≤ x.length := by omega
          _ ≤ lca + r := hx_bnd
          _ < (q + 1) * L_b + L_b := by omega
          _ = (q + 2) * L_b := by ring
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right (by omega)).mp this)
    have hv_q : (blkAddr L_b hL ξ v).length ≤ q + 1 := by
      have : (blkAddr L_b hL ξ v).length * L_b < (q + 2) * L_b := by
        calc (blkAddr L_b hL ξ v).length * L_b ≤ v.length := by omega
          _ ≤ lca + r := hv_bnd
          _ < (q + 1) * L_b + L_b := by omega
          _ = (q + 2) * L_b := by ring
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right (by omega)).mp this)
    rw [ulamHarrisTreeDist_def]; omega
  exact (blockIsBad_eq_true_iff _ _ _ _).mpr
    (Or.inr ⟨blkAddr L_b hL ξ v, hwv_alive, hmark_v, hdist_blk⟩)

private lemma gwNodeIsBadPlus_imp_blockIsBad (D r L_b : ℕ) (hL : 1 ≤ L_b) (hrL : r ≤ L_b)
    (ξ : List ℕ → CplNode) (hclean : ∀ w : List ℕ, (ξ w).1.2 ∉ blockMarkEvent D L_b)
    {x : List ℕ} (hx : ulamHarrisAlive (blockGlueTree L_b hL ξ) x = true)
    (hbad : gwNodeIsBadPlus D r L_b (blockGlueTree L_b hL ξ) x = true) :
    blockIsBad (projBlk L_b ξ).1 (projBlk L_b ξ).2 true (blkAddr L_b hL ξ x) = true := by
  rcases (gwNodeIsBadPlus_eq_true_iff D r L_b (blockGlueTree L_b hL ξ) x).mp hbad with h1 | h2
  · exact gwNodeIsBad_imp_blockIsBad D r L_b hL hrL ξ hclean true hx h1
  · obtain ⟨hx_len, _⟩ := blkData_spec L_b hL ξ x
    have hw1 : (blkAddr L_b hL ξ x).length ≤ 1 := by
      by_contra! hgt
      have : 2 * L_b ≤ (blkAddr L_b hL ξ x).length * L_b := Nat.mul_le_mul_right L_b hgt
      omega
    exact (blockIsBad_eq_true_iff _ _ _ _).mpr (Or.inl ⟨rfl, hw1⟩)

private lemma geom_sum_le_inv_one_sub {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, α ^ j ≤ 1 / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [le_div_iff₀ h1α]
  have hmul : (∑ j ∈ Finset.range n, α ^ j) * (1 - α) = 1 - α ^ n := by
    rw [mul_sub, mul_one, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp_rw [← pow_succ]
    rw [Finset.sum_range_sub' (fun j ↦ α ^ j) n, pow_zero]
  linarith [pow_nonneg hα0 n]

private lemma card_ballFilter_split {T : List ℕ → ℕ} {L_b : ℕ} (hL : 1 ≤ L_b)
    {y : List ℕ} (hy_len : y.length < L_b) (hy_alive : ulamHarrisAlive T y = true) :
    ((ulamHarrisBallFinset T (L_b - 1)).filter (y <+: ·)).card =
      1 + ∑ i ∈ Finset.range (T y),
        ((ulamHarrisBallFinset T (L_b - 1)).filter (y ++ [i] <+: ·)).card := by
  let B := ulamHarrisBallFinset T (L_b - 1)
  have hdisj : Set.PairwiseDisjoint (Finset.range (T y) : Set ℕ)
      (fun i ↦ B.filter (y ++ [i] <+: ·)) := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun u hui huj ↦ hij <| by
      rcases (Finset.mem_filter.mp hui).2 with ⟨wi, rfl⟩
      rcases (Finset.mem_filter.mp huj).2 with ⟨wj, heq⟩
      have h := congrArg (List.take (y.length + 1)) heq
      rw [List.take_left' (by simp : (y ++ [j]).length = y.length + 1),
        List.take_left' (by simp : (y ++ [i]).length = y.length + 1)] at h
      exact List.singleton_inj.mp (List.append_cancel_left h).symm
  have hunion : B.filter (y <+: ·) =
      insert y ((Finset.range (T y)).biUnion fun i ↦ B.filter (y ++ [i] <+: ·)) := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      mem_ulamHarrisBallFinset, B]
    refine ⟨fun ⟨⟨hu_len, hu_alive⟩, hpre⟩ ↦ ?_, ?_⟩
    · by_cases huy : u = y
      · exact Or.inl huy
      · right
        rcases hpre with ⟨w, rfl⟩
        cases w with
        | nil => exact absurd (List.append_nil y) huy
        | cons i w' =>
          have hpre_i : y ++ [i] <+: y ++ i :: w' := ⟨w', by rw [List.append_assoc]; rfl⟩
          have hal := ulamHarrisAlive_of_prefix hpre_i hu_alive
          rw [ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq] at hal
          exact ⟨i, hal.2, ⟨hu_len, hu_alive⟩, hpre_i⟩
    · rintro (rfl | ⟨i, _, ⟨hu_len, hu_alive⟩, hpre⟩)
      · exact ⟨⟨by omega, hy_alive⟩, List.prefix_rfl⟩
      · exact ⟨⟨hu_len, hu_alive⟩, (List.prefix_append y [i]).trans hpre⟩
  have hy_not : y ∉ (Finset.range (T y)).biUnion fun i ↦ B.filter (y ++ [i] <+: ·) := by
    simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and]
    intro i _ _ hpre
    have hlen := hpre.length_le
    simp at hlen
  rw [hunion, Finset.card_insert_of_notMem hy_not, Finset.card_biUnion hdisj, add_comm]

private lemma sum_genFilter_split {T : List ℕ → ℕ} {L_b : ℕ}
    {y : List ℕ} (hy_len : y.length < L_b) (f : List ℕ → ℝ) :
    ∑ v ∈ (ulamHarrisGenFinset T L_b).filter (y <+: ·), f v =
      ∑ i ∈ Finset.range (T y),
        ∑ v ∈ (ulamHarrisGenFinset T L_b).filter (y ++ [i] <+: ·), f v := by
  let G := ulamHarrisGenFinset T L_b
  have hdisj : Set.PairwiseDisjoint (Finset.range (T y) : Set ℕ)
      (fun i ↦ G.filter (y ++ [i] <+: ·)) := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun v hvi hvj ↦ hij <| by
      rcases (Finset.mem_filter.mp hvi).2 with ⟨wi, rfl⟩
      rcases (Finset.mem_filter.mp hvj).2 with ⟨wj, heq⟩
      have h := congrArg (List.take (y.length + 1)) heq
      rw [List.take_left' (by simp : (y ++ [j]).length = y.length + 1),
        List.take_left' (by simp : (y ++ [i]).length = y.length + 1)] at h
      exact List.singleton_inj.mp (List.append_cancel_left h).symm
  have hunion : G.filter (y <+: ·) =
      (Finset.range (T y)).biUnion fun i ↦ G.filter (y ++ [i] <+: ·) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      mem_ulamHarrisGenFinset, G]
    refine ⟨fun ⟨⟨hv_len, hv_alive⟩, hpre⟩ ↦ ?_, ?_⟩
    · rcases hpre with ⟨w, rfl⟩
      cases w with
      | nil => rw [List.append_nil] at hv_len; omega
      | cons i w' =>
        have hpre_i : y ++ [i] <+: y ++ i :: w' := ⟨w', by rw [List.append_assoc]; rfl⟩
        have hal := ulamHarrisAlive_of_prefix hpre_i hv_alive
        rw [ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq] at hal
        exact ⟨i, hal.2, ⟨hv_len, hv_alive⟩, hpre_i⟩
    · rintro ⟨i, _, ⟨hv_len, hv_alive⟩, hpre⟩
      exact ⟨⟨hv_len, hv_alive⟩, (List.prefix_append y [i]).trans hpre⟩
  rw [hunion, Finset.sum_biUnion hdisj]

private lemma blkData_append_lt (L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode) :
    ∀ k : ℕ, ∀ x : List ℕ, x.length < k → blkRem L_b hL x = [] →
      (∀ y : List ℕ, y.length < L_b →
        blkAddr L_b hL ξ (x ++ y) = blkAddr L_b hL ξ x ∧ blkRem L_b hL (x ++ y) = y) ∧
      (∀ y : List ℕ, y.length = L_b →
        blkAddr L_b hL ξ (x ++ y) =
          blkAddr L_b hL ξ x ++ [blockChildIndex L_b (ξ (blkAddr L_b hL ξ x)) y] ∧
        blkRem L_b hL (x ++ y) = [])
  | 0, _, hx, _ => by omega
  | k + 1, x, hx, hrem => by
    by_cases hlt : x.length < L_b
    · rw [blkRem_of_lt hL hlt] at hrem; subst hrem
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [List.nil_append]
        rw [blkAddr_of_lt hL ξ hy, blkAddr_of_lt hL ξ (by simp; omega), blkRem_of_lt hL hy]
        exact ⟨rfl, rfl⟩
      · simp only [List.nil_append]
        have hle_y : L_b ≤ y.length := by omega
        have hnil : ([] : List ℕ).length < L_b := by simp; omega
        rw [blkAddr_of_le hL ξ hle_y, List.take_of_length_le hy.le, List.drop_of_length_le hy.le,
          blkAddr_of_lt hL ξ hnil, blkAddr_of_lt hL _ hnil,
          blkRem_of_le hL hle_y, List.drop_of_length_le hy.le, blkRem_of_lt hL hnil]
        exact ⟨rfl, rfl⟩
    · have hle : L_b ≤ x.length := Nat.le_of_not_lt hlt
      rw [blkRem_of_le hL hle] at hrem
      have hdrop_len : (x.drop L_b).length < k := by simp; omega
      let c₀ := blockChildIndex L_b (ξ []) (x.take L_b)
      have ih := blkData_append_lt L_b hL (fun w ↦ ξ (c₀ :: w)) k (x.drop L_b) hdrop_len hrem
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · have hxy_le : L_b ≤ (x ++ y).length := by simp; omega
        rw [blkAddr_of_le hL ξ hxy_le, List.take_append_of_le_length hle,
          List.drop_append_of_le_length hle, (ih.1 y hy).1, blkAddr_of_le hL ξ hle,
          blkRem_of_le hL hxy_le, List.drop_append_of_le_length hle, (ih.1 y hy).2]
        exact ⟨rfl, rfl⟩
      · have hxy_le : L_b ≤ (x ++ y).length := by simp; omega
        rw [blkAddr_of_le hL ξ hxy_le, List.take_append_of_le_length hle,
          List.drop_append_of_le_length hle, (ih.2 y hy).1, blkAddr_of_le hL ξ hle,
          blkRem_of_le hL hxy_le, List.drop_append_of_le_length hle, (ih.2 y hy).2]
        dsimp only [c₀]
        exact ⟨by simp [List.cons_append], rfl⟩

private lemma gwTreeMsgCut_good_block_bound {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b : ℕ)
    (ω : List ℕ → ℕ) (isBad : List ℕ → Bool) (T_w : List ℕ → ℕ) (x : List ℕ)
    (hω_eq : ∀ y : List ℕ, y.length < L_b → ω (x ++ y) = T_w y)
    (hgood : ∀ y : List ℕ, y.length < L_b → ulamHarrisAlive T_w y = true → isBad (x ++ y) = false)
    (Φ : ℝ) (hΦ0 : 0 ≤ Φ) (H0 : ℕ)
    (hfront : ∀ y : List ℕ, y.length = L_b → ulamHarrisAlive T_w y = true →
      ∀ ℓ' ≤ H0, gwTreeMsgCut α D R ω isBad ℓ' (x ++ y) ≤ Φ) :
    ∀ d : ℕ, d ≤ L_b → ∀ y : List ℕ, y.length = L_b - d → ulamHarrisAlive T_w y = true →
      ∀ ℓ' ≤ H0 + d,
        gwTreeMsgCut α D R ω isBad ℓ' (x ++ y) ≤
          2 * ((D : ℝ) ^ R + 1) * (∑ j ∈ Finset.range d, α ^ j) + α ^ d * Φ
  | 0, _, y, hy_len, hy_alive, ℓ', hℓ => by
    rw [Nat.sub_zero] at hy_len
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, one_mul, zero_add]
    exact hfront y hy_len hy_alive ℓ' (by simpa using hℓ)
  | d + 1, hd, y, hy_len, hy_alive, ℓ', hℓ => by
    have ih := gwTreeMsgCut_good_block_bound hα0 hα1 D R L_b ω isBad T_w x hω_eq hgood Φ hΦ0
      H0 hfront d (by omega)
    cases ℓ' with
    | zero =>
      rw [gwTreeMsgCut_zero]
      exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hα0 _))
        (mul_nonneg (pow_nonneg hα0 _) hΦ0)
    | succ ℓ'' =>
      have hylt : y.length < L_b := by omega
      rw [gwTreeMsgCut_succ, hgood y hylt hy_alive, hω_eq y hylt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hbound : 0 ≤ 2 * ((D : ℝ) ^ R + 1) * (∑ j ∈ Finset.range d, α ^ j) + α ^ d * Φ :=
        add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hα0 _))
          (mul_nonneg (pow_nonneg hα0 _) hΦ0)
      have hfold : (Finset.range (T_w y)).fold max 0
          (fun i ↦ gwTreeMsgCut α D R ω isBad ℓ'' ((x ++ y) ++ [i])) ≤
          2 * ((D : ℝ) ^ R + 1) * (∑ j ∈ Finset.range d, α ^ j) + α ^ d * Φ := by
        refine (Finset.fold_max_le _).mpr ⟨hbound, fun i hi ↦ ?_⟩
        rw [List.append_assoc]
        have hyi_len : (y ++ [i]).length = L_b - d := by simp [hy_len]; omega
        have hyi_alive : ulamHarrisAlive T_w (y ++ [i]) = true := by
          rw [ulamHarrisAlive_snoc, hy_alive, Bool.true_and, decide_eq_true_eq]
          exact Finset.mem_range.mp hi
        exact ih (y ++ [i]) hyi_len hyi_alive ℓ'' (by omega)
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfold hα0)).trans_eq ?_
      rw [Finset.sum_range_succ', pow_zero]
      simp_rw [pow_succ']
      rw [← Finset.mul_sum]
      ring

private lemma gwTreeMsgCut_bad_block_bound {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (D R L_b : ℕ)
    (hL : 1 ≤ L_b) (ω : List ℕ → ℕ) (isBad : List ℕ → Bool) (T_w : List ℕ → ℕ) (x : List ℕ)
    (hω_eq : ∀ y : List ℕ, y.length < L_b → ω (x ++ y) = T_w y)
    (Φ : List ℕ → ℝ) (hΦ0 : ∀ v, 0 ≤ Φ v) (H0 : ℕ)
    (hfront : ∀ y : List ℕ, y.length = L_b → ulamHarrisAlive T_w y = true →
      ∀ ℓ' ≤ H0, gwTreeMsgCut α D R ω isBad ℓ' (x ++ y) ≤ Φ y) :
    ∀ d : ℕ, d ≤ L_b → ∀ y : List ℕ, y.length = L_b - d → ulamHarrisAlive T_w y = true →
      ∀ ℓ' ≤ H0 + d,
        gwTreeMsgCut α D R ω isBad ℓ' (x ++ y) ≤
          2 * ((D : ℝ) ^ R + 1) *
            (((ulamHarrisBallFinset T_w (L_b - 1)).filter (y <+: ·)).card : ℝ) +
            ∑ v ∈ (ulamHarrisGenFinset T_w L_b).filter (y <+: ·), Φ v
  | 0, _, y, hy_len, hy_alive, ℓ', hℓ => by
    rw [Nat.sub_zero] at hy_len
    have hB : (ulamHarrisBallFinset T_w (L_b - 1)).filter (y <+: ·) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
        mem_ulamHarrisBallFinset]
      intro hu hpre; have := hpre.length_le; omega
    have hG : (ulamHarrisGenFinset T_w L_b).filter (y <+: ·) = {y} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_singleton, mem_ulamHarrisGenFinset]
      refine ⟨fun ⟨⟨hv_len, _⟩, hpre⟩ ↦ (hpre.eq_of_length (by omega)).symm, ?_⟩
      rintro rfl
      exact ⟨⟨hy_len, hy_alive⟩, List.prefix_rfl⟩
    rw [hB, hG, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add, Finset.sum_singleton]
    exact hfront y hy_len hy_alive ℓ' (by simpa using hℓ)
  | d + 1, hd, y, hy_len, hy_alive, ℓ', hℓ => by
    have ih := gwTreeMsgCut_bad_block_bound hα0 hα1 D R L_b hL ω isBad T_w x hω_eq Φ hΦ0
      H0 hfront d (by omega)
    cases ℓ' with
    | zero =>
      rw [gwTreeMsgCut_zero]
      exact add_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun v _ ↦ hΦ0 v)
    | succ ℓ'' =>
      have hylt : y.length < L_b := by omega
      have hstep : gwTreeMsgCut α D R ω isBad (ℓ'' + 1) (x ++ y) ≤
          2 * ((D : ℝ) ^ R + 1) +
            ∑ i ∈ Finset.range (T_w y), gwTreeMsgCut α D R ω isBad ℓ'' ((x ++ y) ++ [i]) := by
        rw [gwTreeMsgCut_succ, hω_eq y hylt]
        refine add_le_add le_rfl ?_
        split_ifs
        · exact le_rfl
        · have hmax : (Finset.range (T_w y)).fold max (0 : ℝ)
              (fun i ↦ gwTreeMsgCut α D R ω isBad ℓ'' ((x ++ y) ++ [i])) ≤
              ∑ i ∈ Finset.range (T_w y), gwTreeMsgCut α D R ω isBad ℓ'' ((x ++ y) ++ [i]) :=
            (Finset.fold_max_le _).mpr ⟨Finset.sum_nonneg fun _ _ ↦
              gwTreeMsgCut_nonneg hα0 D R ω isBad _ _,
              fun i hi ↦ Finset.single_le_sum
                (f := fun j ↦ gwTreeMsgCut α D R ω isBad ℓ'' ((x ++ y) ++ [j]))
                (fun _ _ ↦ gwTreeMsgCut_nonneg hα0 D R ω isBad _ _) hi⟩
          exact (mul_le_of_le_one_left
            ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)) hα1).trans hmax
      have hsum_ih : ∑ i ∈ Finset.range (T_w y),
            gwTreeMsgCut α D R ω isBad ℓ'' ((x ++ y) ++ [i]) ≤
          2 * ((D : ℝ) ^ R + 1) * ∑ i ∈ Finset.range (T_w y),
              (((ulamHarrisBallFinset T_w (L_b - 1)).filter (y ++ [i] <+: ·)).card : ℝ) +
            ∑ i ∈ Finset.range (T_w y),
              ∑ v ∈ (ulamHarrisGenFinset T_w L_b).filter (y ++ [i] <+: ·), Φ v := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [List.append_assoc]
        have hyi_len : (y ++ [i]).length = L_b - d := by simp [hy_len]; omega
        have hyi_alive : ulamHarrisAlive T_w (y ++ [i]) = true := by
          rw [ulamHarrisAlive_snoc, hy_alive, Bool.true_and, decide_eq_true_eq]
          exact Finset.mem_range.mp hi
        exact ih (y ++ [i]) hyi_len hyi_alive ℓ'' (by omega)
      refine hstep.trans ((add_le_add le_rfl hsum_ih).trans_eq ?_)
      have hcard := card_ballFilter_split hL hylt hy_alive
      have hgen := sum_genFilter_split (T := T_w) hylt Φ
      rw [hcard, hgen]
      push_cast; ring

private lemma gwTreeMsgCut_le_blockTreeMsgCut {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (D R L_b : ℕ) (hL : 1 ≤ L_b) (ξ : List ℕ → CplNode)
    (ep : Bool) (isBad : List ℕ → Bool)
    (hbad : ∀ x : List ℕ, ulamHarrisAlive (blockGlueTree L_b hL ξ) x = true →
      isBad x = true →
      blockIsBad (projBlk L_b ξ).1 (projBlk L_b ξ).2 ep (blkAddr L_b hL ξ x) = true) :
    ∀ (h : ℕ) (w x : List ℕ), blkAddr L_b hL ξ x = w → blkRem L_b hL x = [] →
      ulamHarrisAlive (blockGlueTree L_b hL ξ) x = true →
      ∀ ℓ ≤ h * L_b,
        gwTreeMsgCut α D R (blockGlueTree L_b hL ξ) isBad ℓ x ≤
          blockTreeMsgCut α D R L_b (projBlk L_b ξ).1 (projBlk L_b ξ).2 ep h w
  | 0, w, x, _, _, _, ℓ, hℓ => by
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0; simp [gwTreeMsgCut_zero, blockTreeMsgCut_zero]
  | h + 1, w, x, hwx, hrem, hx_alive, ℓ, hℓ => by
    let ω := blockGlueTree L_b hL ξ
    let Z := (projBlk L_b ξ).1
    let M := (projBlk L_b ξ).2
    let T_w := cplPickTree (ξ w)
    have happ := blkData_append_lt L_b hL ξ (x.length + 1) x (Nat.lt_succ_self _) hrem
    rw [hwx] at happ
    have hω_eq : ∀ y : List ℕ, y.length < L_b → ω (x ++ y) = T_w y := fun y hy ↦ by
      obtain ⟨_, htree⟩ := blkData_spec L_b hL ξ (x ++ y)
      rw [(happ.1 y hy).1, (happ.1 y hy).2] at htree
      exact htree
    have hshift_alive : ∀ y : List ℕ, y.length ≤ L_b →
        ulamHarrisAlive T_w y = true → ulamHarrisAlive ω (x ++ y) = true := fun y hy hal ↦ by
      rw [ulamHarrisAlive_append, Bool.and_eq_true]
      refine ⟨hx_alive, ?_⟩
      rwa [show ulamHarrisAlive (ulamHarrisShift x ω) y = ulamHarrisAlive T_w y from
        ulamHarrisAlive_congr_of_length_lt fun u hu ↦ hω_eq u (hu.trans_le hy)]
    have hfront : ∀ y : List ℕ, y.length = L_b → ulamHarrisAlive T_w y = true →
        ∀ ℓ' ≤ h * L_b,
          gwTreeMsgCut α D R ω isBad ℓ' (x ++ y) ≤
            blockTreeMsgCut α D R L_b Z M ep h (w ++ [blockChildIndex L_b (ξ w) y]) :=
      fun y hy hy_al ℓ' hℓ' ↦ gwTreeMsgCut_le_blockTreeMsgCut hα0 hα1 D R L_b hL ξ ep isBad hbad
        h (w ++ [blockChildIndex L_b (ξ w) y]) (x ++ y) (happ.2 y hy).1 (happ.2 y hy).2
        (hshift_alive y hy.le hy_al) ℓ' hℓ'
    have hcost_le : 2 * ((D : ℝ) ^ R + 1) ≤ blockCostScale α D R := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      rw [blockCostScale_def, le_div_iff₀ h1α]
      have h_le1 : 1 - α ≤ 1 := by linarith
      calc 2 * ((D : ℝ) ^ R + 1) * (1 - α)
          ≤ 2 * ((D : ℝ) ^ R + 1) * 1 := mul_le_mul_of_nonneg_left h_le1 (by positivity)
        _ = 2 * (1 + (D : ℝ) ^ R) := by ring
    rw [blockTreeMsgCut_succ]
    by_cases hbw : blockIsBad Z M ep w = true
    · have hbw' : blockIsBad (projBlk L_b ξ).1 (projBlk L_b ξ).2 ep w = true := hbw
      simp only [hbw', ↓reduceIte]
      let Φ : List ℕ → ℝ := fun v ↦
        blockTreeMsgCut α D R L_b Z M ep h (w ++ [blockChildIndex L_b (ξ w) v])
      have hΦ0 : ∀ v, 0 ≤ Φ v := fun v ↦ blockTreeMsgCut_nonneg hα0 hα1 D R L_b Z M ep h _
      have hbnd := gwTreeMsgCut_bad_block_bound hα0 hα1.le D R L_b hL ω isBad T_w x hω_eq
        Φ hΦ0 (h * L_b) hfront L_b le_rfl [] (by simp) (ulamHarrisAlive_nil T_w) ℓ
        (by rw [Nat.succ_mul] at hℓ; exact hℓ)
      rw [List.append_nil] at hbnd
      have hcard_le : ((ulamHarrisBallFinset T_w (L_b - 1)).filter ([] <+: ·)).card ≤ Z w := by
        have h1 : ((ulamHarrisBallFinset T_w (L_b - 1)).filter ([] <+: ·)).card ≤
            (ulamHarrisBallFinset T_w L_b).card := Finset.card_le_card fun u hu ↦ by
          rw [Finset.mem_filter, mem_ulamHarrisBallFinset] at hu
          exact mem_ulamHarrisBallFinset.mpr ⟨by omega, hu.1.2⟩
        have h2 : (ulamHarrisBallFinset T_w L_b).card = blockSize L_b T_w :=
          (ulamHarrisBallSize_apply T_w L_b).symm
        have h3 : blockSize L_b T_w ≤ Z w := by
          change blockSize L_b (cplPickTree (ξ w)) ≤
            blockSize L_b (ξ w).1.1 + blockSize L_b (ξ w).1.2
          dsimp only [cplPickTree]; split_ifs
          · exact Nat.le_add_right _ _
          · exact Nat.le_add_left _ _
        exact h1.trans (h2 ▸ h3)
      have hterm1 : 2 * ((D : ℝ) ^ R + 1) *
            (((ulamHarrisBallFinset T_w (L_b - 1)).filter ([] <+: ·)).card : ℝ) ≤
          blockCostScale α D R * (1 + (Z w : ℝ)) :=
        (mul_le_mul hcost_le (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg _)
          (blockCostScale_pos hα1 D R).le).trans
          (mul_le_mul_of_nonneg_left (by linarith) (blockCostScale_pos hα1 D R).le)
      have hterm2 : ∑ v ∈ (ulamHarrisGenFinset T_w L_b).filter ([] <+: ·), Φ v ≤
          ∑ i ∈ Finset.range (Z w), blockTreeMsgCut α D R L_b Z M ep h (w ++ [i]) := by
        have hfilt :
            (ulamHarrisGenFinset T_w L_b).filter ([] <+: ·) = ulamHarrisGenFinset T_w L_b := by
          ext v; simp [List.nil_prefix]
        rw [hfilt, ← Finset.sum_image
          (f := fun i ↦ blockTreeMsgCut α D R L_b Z M ep h (w ++ [i]))
          (g := blockChildIndex L_b (ξ w))
          fun _ _ _ _ heq ↦ blockChildIndex_injective L_b (ξ w) heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun c hc ↦ by
            rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
            exact Finset.mem_range.mpr (blockChildIndex_lt_blockSize L_b (ξ w) hv))
          (fun i _ _ ↦ blockTreeMsgCut_nonneg hα0 hα1 D R L_b Z M ep h _)
      exact hbnd.trans (add_le_add hterm1 hterm2)
    · have hbw_f : blockIsBad (projBlk L_b ξ).1 (projBlk L_b ξ).2 ep w = false :=
        Bool.eq_false_iff.mpr hbw
      simp only [hbw_f, Bool.false_eq_true, ↓reduceIte]
      let Φ : ℝ := (Finset.range (Z w)).fold max 0
        (fun i ↦ blockTreeMsgCut α D R L_b Z M ep h (w ++ [i]))
      have hΦ0 : 0 ≤ Φ := (Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)
      have hgood : ∀ y : List ℕ, y.length < L_b → ulamHarrisAlive T_w y = true →
          isBad (x ++ y) = false := fun y hy hy_al ↦ by
        by_contra hne
        have hbad_xy : isBad (x ++ y) = true := Bool.eq_true_of_not_eq_false hne
        have hb := hbad (x ++ y) (hshift_alive y hy.le hy_al) hbad_xy
        rw [(happ.1 y hy).1] at hb
        exact hbw hb
      have hfront' : ∀ y : List ℕ, y.length = L_b → ulamHarrisAlive T_w y = true →
          ∀ ℓ' ≤ h * L_b, gwTreeMsgCut α D R ω isBad ℓ' (x ++ y) ≤ Φ := fun y hy hy_al ℓ' hℓ' ↦ by
        refine (hfront y hy hy_al ℓ' hℓ').trans ((Finset.le_fold_max _).mpr ?_)
        right
        have hc_lt : blockChildIndex L_b (ξ w) y < Z w :=
          blockChildIndex_lt_blockSize L_b (ξ w) (mem_ulamHarrisGenFinset.mpr ⟨hy, hy_al⟩)
        exact ⟨blockChildIndex L_b (ξ w) y, Finset.mem_range.mpr hc_lt, le_rfl⟩
      have hbnd := gwTreeMsgCut_good_block_bound hα0 hα1 D R L_b ω isBad T_w x hω_eq hgood
        Φ hΦ0 (h * L_b) hfront' L_b le_rfl [] (by simp) (ulamHarrisAlive_nil T_w) ℓ
        (by rw [Nat.succ_mul] at hℓ; exact hℓ)
      rw [List.append_nil] at hbnd
      have hgeom : 2 * ((D : ℝ) ^ R + 1) * (∑ j ∈ Finset.range L_b, α ^ j) ≤
          blockCostScale α D R * (1 + (Z w : ℝ)) := by
        have h1 : 2 * ((D : ℝ) ^ R + 1) * (∑ j ∈ Finset.range L_b, α ^ j) ≤
            blockCostScale α D R := by
          rw [blockCostScale_def]
          have hmul := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hα0 hα1 L_b)
            (by positivity : 0 ≤ 2 * ((D : ℝ) ^ R + 1))
          exact hmul.trans_eq (by ring)
        exact h1.trans (le_mul_of_one_le_right (blockCostScale_pos hα1 D R).le (by linarith))
      exact hbnd.trans (add_le_add hgeom (by rw [blockDecay_def]))

/-- Coupling bridge theorem: under `cplPiMeasure μ D L_b δ`, almost-sure finiteness and
positive exponential moment integrability of `blockTreeMsgX` and `blockTreeMsgY` imply the
same conclusions for `gwTreeMsgX` and `gwTreeMsgY` under `gwTreeMeasure μ`. -/
theorem gwTree_le_blockTree_exp_of_bound (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (D R r : ℕ)
    (hpos : gwTreeMeasure μ (blockMarkEvent D (blockLen α r)) ≠ 0)
    (hneg : gwTreeMeasure μ (blockMarkEvent D (blockLen α r))ᶜ ≠ 0)
    (δ : unitInterval) (hδ : (δ : ℝ) = blockMarkProb μ D (blockLen α r))
    (hfin : ∀ᵐ p ∂markedBlockTreeMeasure (blockVarLaw μ D (blockLen α r)) δ,
      blockTreeMsgX α D R (blockLen α r) p.1 p.2 ≠ ⊤ ∧
      blockTreeMsgY α D R (blockLen α r) p.1 p.2 ≠ ⊤)
    {s : ℝ} (hs : 0 < s)
    (hintX : Integrable (fun p : MarkedBlockTree ↦
      Real.exp (s * (blockTreeMsgX α D R (blockLen α r) p.1 p.2).toReal))
      (markedBlockTreeMeasure (blockVarLaw μ D (blockLen α r)) δ))
    (hintY : Integrable (fun p : MarkedBlockTree ↦
      Real.exp (s * (blockTreeMsgY α D R (blockLen α r) p.1 p.2).toReal))
      (markedBlockTreeMeasure (blockVarLaw μ D (blockLen α r)) δ)) :
    (∀ᵐ ω ∂gwTreeMeasure μ, gwTreeMsgX α D R r ω ≠ ⊤ ∧ gwTreeMsgY α D R r ω ≠ ⊤) ∧
    Integrable (fun ω : List ℕ → ℕ ↦ Real.exp (s * (gwTreeMsgX α D R r ω).toReal))
      (gwTreeMeasure μ) ∧
    Integrable (fun ω : List ℕ → ℕ ↦ Real.exp (s * (gwTreeMsgY α D R r ω).toReal))
      (gwTreeMeasure μ) := by
  let L_b := blockLen α r
  have hL : 1 ≤ L_b := blockLen_pos hα0 hα1 r
  have hrL : r ≤ L_b := by have := three_mul_le_blockLen α r; omega
  let P_cpl := cplPiMeasure μ D L_b δ
  let P_blk := markedBlockTreeMeasure (blockVarLaw μ D L_b) δ
  have h_gw : P_cpl.map (blockGlueTree L_b hL) = gwTreeMeasure μ :=
    cplPiMeasure_map_blockGlueTree μ D L_b hL δ hpos hneg hδ
  have h_blk : P_cpl.map (projBlk L_b) = P_blk :=
    cplPiMeasure_map_projBlk μ D L_b δ hpos hneg
  have hm_bX : Measurable (fun p : MarkedBlockTree ↦ blockTreeMsgX α D R L_b p.1 p.2) := by
    simp_rw [blockTreeMsgX_def]
    exact Measurable.iSup fun h ↦ ENNReal.measurable_ofReal.comp
      (measurable_blockTreeMsgCutX α D R L_b h)
  have hm_bY : Measurable (fun p : MarkedBlockTree ↦ blockTreeMsgY α D R L_b p.1 p.2) := by
    simp_rw [blockTreeMsgY_def]
    exact Measurable.iSup fun h ↦ ENNReal.measurable_ofReal.comp
      (measurable_blockTreeMsgCutY α D R L_b h)
  have hfin_set : MeasurableSet {p : MarkedBlockTree |
      blockTreeMsgX α D R L_b p.1 p.2 ≠ ⊤ ∧ blockTreeMsgY α D R L_b p.1 p.2 ≠ ⊤} :=
    ((hm_bX (measurableSet_singleton ⊤)).compl).inter
      ((hm_bY (measurableSet_singleton ⊤)).compl)
  have hfin_cpl : ∀ᵐ ξ ∂P_cpl,
      blockTreeMsgX α D R L_b (projBlk L_b ξ).1 (projBlk L_b ξ).2 ≠ ⊤ ∧
      blockTreeMsgY α D R L_b (projBlk L_b ξ).1 (projBlk L_b ξ).2 ≠ ⊤ := by
    dsimp only [P_blk] at h_blk
    rw [← h_blk] at hfin
    exact (ae_map_iff (measurable_projBlk L_b).aemeasurable hfin_set).mp hfin
  have hae_clean := ae_cplPiMeasure_notMem_blockMark μ D L_b δ hpos hneg
  have hdom (ξ : List ℕ → CplNode) (hclean : ∀ w : List ℕ, (ξ w).1.2 ∉ blockMarkEvent D L_b) :
      gwTreeMsgX α D R r (blockGlueTree L_b hL ξ) ≤
        blockTreeMsgX α D R L_b (projBlk L_b ξ).1 (projBlk L_b ξ).2 ∧
      gwTreeMsgY α D R r (blockGlueTree L_b hL ξ) ≤
        blockTreeMsgY α D R L_b (projBlk L_b ξ).1 (projBlk L_b ξ).2 := by
    have hrem0 : blkRem L_b hL [] = [] :=
      blkRem_of_lt hL (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
    have haddr0 : blkAddr L_b hL ξ [] = [] :=
      blkAddr_of_lt hL ξ (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
    have hx_le (ℓ : ℕ) : gwTreeMsgCutX α D R r ℓ (blockGlueTree L_b hL ξ) ≤
        blockTreeMsgCutX α D R L_b ℓ (projBlk L_b ξ).1 (projBlk L_b ξ).2 := by
      rw [gwTreeMsgCutX_def, blockTreeMsgCutX_def]
      exact gwTreeMsgCut_le_blockTreeMsgCut hα0.le hα1 D R L_b hL ξ false
        (gwNodeIsBad D r (blockGlueTree L_b hL ξ))
        (fun x hx hb ↦ gwNodeIsBad_imp_blockIsBad D r L_b hL hrL ξ hclean false hx hb)
        ℓ [] [] haddr0 hrem0 (ulamHarrisAlive_nil _) ℓ (Nat.le_mul_of_pos_right ℓ hL)
    have hy_le (ℓ : ℕ) : gwTreeMsgCutY α D R r ℓ (blockGlueTree L_b hL ξ) ≤
        blockTreeMsgCutY α D R L_b ℓ (projBlk L_b ξ).1 (projBlk L_b ξ).2 := by
      rw [gwTreeMsgCutY_def, blockTreeMsgCutY_def]
      exact gwTreeMsgCut_le_blockTreeMsgCut hα0.le hα1 D R L_b hL ξ true
        (gwNodeIsBadPlus D r (blockLen α r) (blockGlueTree L_b hL ξ))
        (fun x hx hb ↦ gwNodeIsBadPlus_imp_blockIsBad D r L_b hL hrL ξ hclean hx hb)
        ℓ [] [] haddr0 hrem0 (ulamHarrisAlive_nil _) ℓ (Nat.le_mul_of_pos_right ℓ hL)
    refine ⟨?_, ?_⟩
    · rw [gwTreeMsgX_def, blockTreeMsgX_def]
      exact iSup_mono fun ℓ ↦ ENNReal.ofReal_le_ofReal (hx_le ℓ)
    · rw [gwTreeMsgY_def, blockTreeMsgY_def]
      exact iSup_mono fun ℓ ↦ ENNReal.ofReal_le_ofReal (hy_le ℓ)
  have hfin_gw_cpl : ∀ᵐ ξ ∂P_cpl,
      gwTreeMsgX α D R r (blockGlueTree L_b hL ξ) ≠ ⊤ ∧
      gwTreeMsgY α D R r (blockGlueTree L_b hL ξ) ≠ ⊤ := by
    filter_upwards [hae_clean, hfin_cpl] with ξ hclean ⟨hbx, hby⟩
    obtain ⟨hdx, hdy⟩ := hdom ξ hclean
    exact ⟨(lt_of_le_of_lt hdx (lt_top_iff_ne_top.mpr hbx)).ne,
      (lt_of_le_of_lt hdy (lt_top_iff_ne_top.mpr hby)).ne⟩
  have hgw_set : MeasurableSet {ω : List ℕ → ℕ |
      gwTreeMsgX α D R r ω ≠ ⊤ ∧ gwTreeMsgY α D R r ω ≠ ⊤} :=
    (((measurable_gwTreeMsgX α D R r) (measurableSet_singleton ⊤)).compl).inter
      (((measurable_gwTreeMsgY α D R r) (measurableSet_singleton ⊤)).compl)
  have hfin_gw : ∀ᵐ ω ∂gwTreeMeasure μ, gwTreeMsgX α D R r ω ≠ ⊤ ∧ gwTreeMsgY α D R r ω ≠ ⊤ := by
    rw [← h_gw]
    exact (ae_map_iff (measurable_blockGlueTree L_b hL).aemeasurable hgw_set).mpr hfin_gw_cpl
  have hintX_cpl : Integrable (fun ξ : List ℕ → CplNode ↦
      Real.exp (s * (blockTreeMsgX α D R L_b (projBlk L_b ξ).1 (projBlk L_b ξ).2).toReal))
      P_cpl := by
    dsimp only [P_blk] at h_blk
    rw [← h_blk] at hintX
    exact (integrable_map_measure
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul hm_bX.ennreal_toReal)).aestronglyMeasurable
      (measurable_projBlk L_b).aemeasurable).mp hintX
  have hintY_cpl : Integrable (fun ξ : List ℕ → CplNode ↦
      Real.exp (s * (blockTreeMsgY α D R L_b (projBlk L_b ξ).1 (projBlk L_b ξ).2).toReal))
      P_cpl := by
    dsimp only [P_blk] at h_blk
    rw [← h_blk] at hintY
    exact (integrable_map_measure
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul hm_bY.ennreal_toReal)).aestronglyMeasurable
      (measurable_projBlk L_b).aemeasurable).mp hintY
  have hintX_gw_cpl : Integrable (fun ξ : List ℕ → CplNode ↦
      Real.exp (s * (gwTreeMsgX α D R r (blockGlueTree L_b hL ξ)).toReal)) P_cpl := by
    refine hintX_cpl.mono'
      ((Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_gwTreeMsgX α D R
        r).comp (measurable_blockGlueTree L_b hL)).ennreal_toReal)).aestronglyMeasurable)
      ?_
    filter_upwards [hae_clean, hfin_cpl] with ξ hclean ⟨hbx, _⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hbx (hdom ξ hclean).1) hs.le)
  have hintY_gw_cpl : Integrable (fun ξ : List ℕ → CplNode ↦
      Real.exp (s * (gwTreeMsgY α D R r (blockGlueTree L_b hL ξ)).toReal)) P_cpl := by
    refine hintY_cpl.mono'
      ((Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_gwTreeMsgY α D R
        r).comp (measurable_blockGlueTree L_b hL)).ennreal_toReal)).aestronglyMeasurable)
      ?_
    filter_upwards [hae_clean, hfin_cpl] with ξ hclean ⟨_, hby⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hby (hdom ξ hclean).2) hs.le)
  have hintX_gw : Integrable (fun ω : List ℕ → ℕ ↦
      Real.exp (s * (gwTreeMsgX α D R r ω).toReal)) (gwTreeMeasure μ) := by
    rw [← h_gw]
    exact (integrable_map_measure
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_gwTreeMsgX α D R r).ennreal_toReal)).aestronglyMeasurable
      (measurable_blockGlueTree L_b hL).aemeasurable).mpr hintX_gw_cpl
  have hintY_gw : Integrable (fun ω : List ℕ → ℕ ↦
      Real.exp (s * (gwTreeMsgY α D R r ω).toReal)) (gwTreeMeasure μ) := by
    rw [← h_gw]
    exact (integrable_map_measure
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_gwTreeMsgY α D R r).ennreal_toReal)).aestronglyMeasurable
      (measurable_blockGlueTree L_b hL).aemeasurable).mpr hintY_gw_cpl
  exact ⟨hfin_gw, hintX_gw, hintY_gw⟩

end CouplingDomination

end Papers.arxiv_2610_25391

