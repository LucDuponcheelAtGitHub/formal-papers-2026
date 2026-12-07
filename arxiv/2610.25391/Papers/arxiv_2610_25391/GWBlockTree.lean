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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2610_25391.PoissonGW
public import Papers.arxiv_2610_25391.RandomGraphDefs
public import TauCeti.Data.List.CommonPrefix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias
import TauCeti.Probability.Independence.InfinitePi

/-!
# Block-Tree Decomposition and Block Offspring Moments

Formalizes the block-tree decomposition, block-mark probability bounds, conditional block-size
laws $S^+$, $S^-$, and $Z = S^+ + S^-$, exponential and $L^p$ moments
(`prop:moments-block-random-variable`), and block-tree message recursion (`blockDecay`,
`blockCostScale`, `blockIsBad`, `blockTreeMsgCut`, `blockTreeMsgX`, `blockTreeMsgY`) from
`appendix/Poisson-estimation.tex` (`arXiv:2610.25391v2`, lines
153–276). All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Block Length, Block-Mark Event, and Block-Size Laws -/

section BlockDefs

/-- Block length $L_{\mathrm{block}}(\alpha) = \lceil \max \{3r, 4 \ln 4 / \ln(1/\alpha)\} \rceil$
for contraction factor $\alpha \in (0, 1)$ and local tree radius $r$. -/
@[expose] noncomputable def blockLen (α : ℝ) (r : ℕ) : ℕ :=
  Nat.ceil (max (3 * (r : ℝ)) (4 * Real.log 4 / Real.log (1 / α)))

/-- The block length satisfies $3 r \le L_{\mathrm{block}}$. -/
theorem three_mul_le_blockLen (α : ℝ) (r : ℕ) : 3 * r ≤ blockLen α r :=
  (Nat.cast_le (α := ℝ)).mp (by push_cast; exact (le_max_left _ _).trans (Nat.le_ceil _))

/-- For $\alpha \in (0, 1)$, $4 \ln 4 / \ln(1/\alpha) \le L_{\mathrm{block}}$. -/
theorem four_log_four_div_le_blockLen (α : ℝ) (r : ℕ) :
    4 * Real.log 4 / Real.log (1 / α) ≤ (blockLen α r : ℝ) :=
  (le_max_right (3 * (r : ℝ)) _).trans (Nat.le_ceil _)

/-- For $\alpha \in (0, 1)$, the block length is at least $1$. -/
theorem blockLen_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) : 1 ≤ blockLen α r := by
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα0 hα1)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  exact Nat.cast_pos.mp <| lt_of_lt_of_le (by positivity) (four_log_four_div_le_blockLen α r)

/-- Total population $S(\omega) = T_{L_b}(\omega)$ of a block of depth $L_b$. -/
@[expose] def blockSize (L_b : ℕ) (ω : List ℕ → ℕ) : ℕ := ulamHarrisBallSize ω L_b

/-- Every block contains at least its root, so $1 \le \mathrm{blockSize}\;L_b\;\omega$. -/
theorem blockSize_pos (L_b : ℕ) (ω : List ℕ → ℕ) : 1 ≤ blockSize L_b ω := by
  rw [blockSize, ulamHarrisBallSize_eq_sum]
  exact (ulamHarrisGenSize_zero ω) ▸
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos L_b))

/-- Measurability of `blockSize L_b` for the product $\sigma$-algebra. -/
@[fun_prop]
theorem measurable_blockSize (L_b : ℕ) : Measurable (blockSize L_b) :=
  measurable_ulamHarrisBallSize L_b

/-- Event $\mathrm{BlockMark}$: an alive internal node at depth $< L_b$ has $> D - 3$ children. -/
@[expose] def blockMarkEvent (D L_b : ℕ) : Set (List ℕ → ℕ) :=
  {ω : List ℕ → ℕ | ∃ u : List ℕ, u.length < L_b ∧ ulamHarrisAlive ω u = true ∧ D - 3 < ω u}

@[grind =]
theorem mem_blockMarkEvent_iff {D L_b : ℕ} {ω : List ℕ → ℕ} :
    ω ∈ blockMarkEvent D L_b ↔
      ∃ u : List ℕ, u.length < L_b ∧ ulamHarrisAlive ω u = true ∧ D - 3 < ω u := Iff.rfl

/-- Characterization of `blockMarkEvent` via `ulamHarrisGenFinset`. -/
theorem mem_blockMarkEvent_iff_exists_gen {D L_b : ℕ} {ω : List ℕ → ℕ} :
    ω ∈ blockMarkEvent D L_b ↔
      ∃ j ∈ Finset.range L_b, ∃ u ∈ ulamHarrisGenFinset ω j, D - 3 < ω u := by
  refine ⟨fun ⟨u, hl, ha, hd⟩ ↦ ⟨u.length, Finset.mem_range.mpr hl, u,
      mem_ulamHarrisGenFinset.mpr ⟨rfl, ha⟩, hd⟩, fun ⟨j, hj, u, hu, hd⟩ ↦ ?_⟩
  rcases mem_ulamHarrisGenFinset.mp hu with ⟨rfl, ha⟩
  exact ⟨u, Finset.mem_range.mp hj, ha, hd⟩

private lemma measurable_ulamHarrisAlive :
    ∀ u : List ℕ, Measurable (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω u)
  | [] => by simp_rw [ulamHarrisAlive_nil]; exact measurable_const
  | i :: u => by
    simp_rw [ulamHarrisAlive_cons]
    exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp
      (((measurable_of_countable (fun k : ℕ ↦ decide (i < k))).comp
        (measurable_pi_apply [])).prodMk
        ((measurable_ulamHarrisAlive u).comp (measurable_ulamHarrisShift [i])))

/-- `blockMarkEvent D L_b` is measurable for the product $\sigma$-algebra on `List ℕ → ℕ`. -/
theorem measurableSet_blockMarkEvent (D L_b : ℕ) : MeasurableSet (blockMarkEvent D L_b) := by
  have hEq : blockMarkEvent D L_b = ⋃ u ∈ {u : List ℕ | u.length < L_b},
      ({ω : List ℕ → ℕ | ulamHarrisAlive ω u = true} ∩ {ω | D - 3 < ω u}) := by
    ext ω; simp only [mem_blockMarkEvent_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, exists_prop]
  rw [hEq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun u _ ↦
    ((measurable_ulamHarrisAlive u) (measurableSet_singleton true)).inter
      ((measurable_pi_apply u) measurableSet_Ioi)

/-- For $1 \le L_b$, the root high-degree event is contained in `blockMarkEvent D L_b`. -/
theorem root_high_subset_blockMarkEvent {D L_b : ℕ} (hL : 1 ≤ L_b) :
    {ω : List ℕ → ℕ | D - 3 < ω []} ⊆ blockMarkEvent D L_b :=
  fun _ hω ↦ ⟨[], hL, rfl, hω⟩

/-- If the root has zero offspring, the block contains no high-degree internal node. -/
theorem root_zero_subset_compl_blockMarkEvent (D L_b : ℕ) :
    {ω : List ℕ → ℕ | ω [] = 0} ⊆ (blockMarkEvent D L_b)ᶜ := by
  rintro ω hω0 ⟨u, _, hu_alive, hu_deg⟩
  rw [Set.mem_ofPred_eq] at hω0
  cases u with
  | nil => omega
  | cons i v =>
    rw [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq] at hu_alive; omega

private lemma gwTree_root_eval_measure (μ : Measure ℕ) [IsProbabilityMeasure μ] (S : Set ℕ) :
    gwTreeMeasure μ {ω : List ℕ → ℕ | ω [] ∈ S} = μ S := by
  rw [show {ω : List ℕ → ℕ | ω [] ∈ S} = (fun ω : List ℕ → ℕ ↦ ω []) ⁻¹' S from rfl,
    ← Measure.map_apply (measurable_pi_apply []) .of_discrete, gwTreeMeasure_map_eval]

/-- Probability $\delta = \mathbb{P}(\mathrm{BlockMark})$ under `gwTreeMeasure μ`. -/
@[expose] noncomputable def blockMarkProb (μ : Measure ℕ) (D L_b : ℕ) : ℝ :=
  (gwTreeMeasure μ).real (blockMarkEvent D L_b)

/-- Nonnegativity of `blockMarkProb`. -/
theorem blockMarkProb_nonneg (μ : Measure ℕ) (D L_b : ℕ) : 0 ≤ blockMarkProb μ D L_b :=
  measureReal_nonneg

/-- Upper bound `blockMarkProb μ D L_b ≤ 1` for a probability offspring law `μ`. -/
theorem blockMarkProb_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (D L_b : ℕ) :
    blockMarkProb μ D L_b ≤ 1 :=
  measureReal_le_one

private lemma poissonMeasure_high_ne_zero {r : ℝ≥0} (hr : r ≠ 0) (D : ℕ) :
    poissonMeasure r {k : ℕ | D - 3 < k} ≠ 0 := by
  have h1 : 0 < poissonMeasure r {D + 1} := pos_iff_ne_zero.mpr
    ((TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff r _).mpr (Or.inl hr))
  exact (h1.trans_le (measure_mono (Set.singleton_subset_iff.mpr (by dsimp; omega)))).ne'

/-- Lower bound $\mathbb{P}(K > D - 3) \le \delta$ for $1 \le L_b$. -/
theorem blockMarkProb_ge_highDegProb (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {D L_b : ℕ} (hL : 1 ≤ L_b) :
    μ.real {k : ℕ | D - 3 < k} ≤ blockMarkProb μ D L_b := by
  rw [blockMarkProb, Measure.real, Measure.real, ← gwTree_root_eval_measure μ {k | D - 3 < k}]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (root_high_subset_blockMarkEvent hL))

/-- For positive Poisson rate and $1 \le L_b$, $\delta = \mathrm{blockMarkProb} \in (0, 1)$. -/
theorem blockMarkProb_mem_Ioo {r : ℝ≥0} (hr : r ≠ 0) (D : ℕ) {L_b : ℕ} (hL : 1 ≤ L_b) :
    blockMarkProb (poissonMeasure r) D L_b ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp_pos : 0 < (poissonMeasure r).real {k : ℕ | D - 3 < k} :=
    ENNReal.toReal_pos (poissonMeasure_high_ne_zero hr D) (measure_ne_top _ _)
  have h0 : 0 < (gwTreeMeasure (poissonMeasure r)).real {ω : List ℕ → ℕ | ω [] = 0} := by
    rw [Measure.real, show {ω : List ℕ → ℕ | ω [] = 0} = {ω | ω [] ∈ ({0} : Set ℕ)} from rfl,
      gwTree_root_eval_measure, ← Measure.real,
      TauCeti.Probability.poissonMeasure_real_singleton_zero]
    exact Real.exp_pos _
  have hcompl := h0.trans_le (measureReal_mono (root_zero_subset_compl_blockMarkEvent D L_b)
    (measure_ne_top _ _))
  refine ⟨lt_of_lt_of_le hp_pos (blockMarkProb_ge_highDegProb _ hL), ?_⟩
  rw [blockMarkProb]
  linarith [probReal_compl_eq_one_sub (μ := gwTreeMeasure (poissonMeasure r))
    (measurableSet_blockMarkEvent D L_b)]

/-- Conditional law of block size $S^+ \sim S \mid \mathrm{BlockMark}$. -/
noncomputable def blockPosLaw (μ : Measure ℕ) (D L_b : ℕ) : Measure ℕ :=
  ((gwTreeMeasure μ)[| blockMarkEvent D L_b]).map (blockSize L_b)

/-- Conditional law of block size $S^- \sim S \mid \overline{\mathrm{BlockMark}}$. -/
noncomputable def blockNegLaw (μ : Measure ℕ) (D L_b : ℕ) : Measure ℕ :=
  ((gwTreeMeasure μ)[| (blockMarkEvent D L_b)ᶜ]).map (blockSize L_b)

/-- Block offspring law $Z \sim S^+ + S^-$ as the additive convolution of `blockPosLaw` and
`blockNegLaw`. -/
noncomputable def blockVarLaw (μ : Measure ℕ) (D L_b : ℕ) : Measure ℕ :=
  blockPosLaw μ D L_b ∗ blockNegLaw μ D L_b

private lemma gwTree_blockMark_ne_zero {r : ℝ≥0} (hr : r ≠ 0) (D : ℕ) {L_b : ℕ} (hL : 1 ≤ L_b) :
    gwTreeMeasure (poissonMeasure r) (blockMarkEvent D L_b) ≠ 0 := by
  have h := (blockMarkProb_mem_Ioo hr D hL).1
  rw [blockMarkProb, Measure.real] at h; exact (ENNReal.toReal_pos_iff.mp h).1.ne'

private lemma gwTree_compl_blockMark_ne_zero {r : ℝ≥0} (hr : r ≠ 0) (D : ℕ)
    {L_b : ℕ} (hL : 1 ≤ L_b) :
    gwTreeMeasure (poissonMeasure r) (blockMarkEvent D L_b)ᶜ ≠ 0 := by
  have h := (blockMarkProb_mem_Ioo hr D hL).2; rw [blockMarkProb] at h
  have hpos : 0 < (gwTreeMeasure (poissonMeasure r)).real (blockMarkEvent D L_b)ᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_blockMarkEvent D L_b)]; linarith
  rw [Measure.real] at hpos; exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'

/-- `blockPosLaw (poissonMeasure r) D L_b` is a probability measure for `r ≠ 0` and `1 ≤ L_b`. -/
theorem isProbabilityMeasure_blockPosLaw {r : ℝ≥0} (hr : r ≠ 0) (D : ℕ) {L_b : ℕ} (hL : 1 ≤ L_b) :
    IsProbabilityMeasure (blockPosLaw (poissonMeasure r) D L_b) := by
  have := cond_isProbabilityMeasure (gwTree_blockMark_ne_zero hr D hL)
  rw [blockPosLaw]; infer_instance

/-- `blockNegLaw (poissonMeasure r) D L_b` is a probability measure for `r ≠ 0` and `1 ≤ L_b`. -/
theorem isProbabilityMeasure_blockNegLaw {r : ℝ≥0} (hr : r ≠ 0) (D : ℕ) {L_b : ℕ} (hL : 1 ≤ L_b) :
    IsProbabilityMeasure (blockNegLaw (poissonMeasure r) D L_b) := by
  have := cond_isProbabilityMeasure (gwTree_compl_blockMark_ne_zero hr D hL)
  rw [blockNegLaw]; infer_instance

/-- `blockVarLaw (poissonMeasure r) D L_b` is a probability measure for `r ≠ 0` and `1 ≤ L_b`. -/
theorem isProbabilityMeasure_blockVarLaw {r : ℝ≥0} (hr : r ≠ 0) (D : ℕ) {L_b : ℕ} (hL : 1 ≤ L_b) :
    IsProbabilityMeasure (blockVarLaw (poissonMeasure r) D L_b) := by
  have := isProbabilityMeasure_blockPosLaw hr D hL
  have := isProbabilityMeasure_blockNegLaw hr D hL
  rw [blockVarLaw]; infer_instance

/-- On the product of the conditional block spaces, component block sizes are independent with
laws `blockPosLaw` and `blockNegLaw`, and their sum has law `blockVarLaw`. -/
theorem blockSize_prod_hasLaw_blockVarLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] (D L_b : ℕ)
    (hpos : gwTreeMeasure μ (blockMarkEvent D L_b) ≠ 0)
    (hneg : gwTreeMeasure μ (blockMarkEvent D L_b)ᶜ ≠ 0) :
    let P_pos := (gwTreeMeasure μ)[| blockMarkEvent D L_b]
    let P_neg := (gwTreeMeasure μ)[| (blockMarkEvent D L_b)ᶜ]
    (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦ blockSize L_b p.1) ⟂ᵢ[P_pos.prod P_neg]
      (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦ blockSize L_b p.2) ∧
    HasLaw (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦ blockSize L_b p.1 + blockSize L_b p.2)
      (blockVarLaw μ D L_b) (P_pos.prod P_neg) := by
  intro P_pos P_neg
  have := cond_isProbabilityMeasure hpos; have := cond_isProbabilityMeasure hneg
  refine ⟨indepFun_prod (measurable_blockSize L_b) (measurable_blockSize L_b),
    ((measurable_blockSize L_b).comp measurable_fst |>.add
      ((measurable_blockSize L_b).comp measurable_snd)).aemeasurable, ?_⟩
  rw [blockVarLaw, blockPosLaw, blockNegLaw, Measure.conv,
    show (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦ blockSize L_b p.1 + blockSize L_b p.2) =
      (fun x : ℕ × ℕ ↦ x.1 + x.2) ∘ Prod.map (blockSize L_b) (blockSize L_b) from rfl,
    ← Measure.map_map measurable_add
      ((measurable_blockSize L_b).prodMap (measurable_blockSize L_b)),
    Measure.map_prod_map _ _ (measurable_blockSize L_b) (measurable_blockSize L_b)]

end BlockDefs

/-! ### 2. Exponential Moment of the Block Variable (`prop:moments-block-random-variable` (1)) -/

section ExpMoment

private lemma integrable_exp_cond_blockSize (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (L_b : ℕ) {E : Set (List ℕ → ℕ)} (hE : (gwTreeMeasure μ) E ≠ 0) {t : ℝ}
    (hint : Integrable (fun ω ↦ Real.exp (t * (blockSize L_b ω : ℝ))) (gwTreeMeasure μ)) :
    Integrable (fun z : ℕ ↦ Real.exp (t * (z : ℝ)))
      (((gwTreeMeasure μ)[| E]).map (blockSize L_b)) := by
  have := cond_isProbabilityMeasure hE
  refine (integrable_map_measure (by fun_prop) (measurable_blockSize L_b).aemeasurable).mpr ?_
  rw [ProbabilityTheory.cond]
  exact (hint.restrict (s := E)).smul_measure (ENNReal.inv_ne_top.mpr hE)

/-- Existence of a positive exponential moment for $Z = S^+ + S^-$
(`prop:moments-block-random-variable`, part 1). -/
theorem exists_pos_integrable_exp_blockVarLaw (r : ℝ≥0) (hr : r ≠ 0) (D : ℕ)
    {L_b : ℕ} (hL : 1 ≤ L_b) :
    ∃ t > 0, Integrable (fun z : ℕ ↦ Real.exp (t * (z : ℝ)))
      (blockVarLaw (poissonMeasure r) D L_b) := by
  have hK_exp : Integrable (fun k : ℕ ↦ Real.exp (1 * (k : ℝ))) (poissonMeasure r) :=
    (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) .of_discrete).mp
      (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r 1)
  obtain ⟨t, ht, hS_exp⟩ := population_exp_moment_exists (poissonMeasure r) zero_lt_one hK_exp L_b
  have hpos := integrable_exp_cond_blockSize (poissonMeasure r) L_b
    (gwTree_blockMark_ne_zero hr D hL) hS_exp
  have hneg := integrable_exp_cond_blockSize (poissonMeasure r) L_b
    (gwTree_compl_blockMark_ne_zero hr D hL) hS_exp
  have := isProbabilityMeasure_blockPosLaw hr D hL
  have := isProbabilityMeasure_blockNegLaw hr D hL
  refine ⟨t, ht, (by fun_prop : Measurable fun z : ℕ ↦ Real.exp (t * (z : ℝ))).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le), blockVarLaw,
    Measure.lintegral_conv (by fun_prop)]
  have hrew : (fun x : ℕ ↦ ∫⁻ y : ℕ, ENNReal.ofReal (Real.exp (t * ((x + y : ℕ) : ℝ)))
      ∂blockNegLaw (poissonMeasure r) D L_b) =
      fun x : ℕ ↦ ENNReal.ofReal (Real.exp (t * (x : ℝ))) *
        ∫⁻ y : ℕ, ENNReal.ofReal (Real.exp (t * (y : ℝ)))
          ∂blockNegLaw (poissonMeasure r) D L_b := by
    ext x; simp_rw [Nat.cast_add, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact lintegral_const_mul _ (by fun_prop)
  rw [hrew, lintegral_mul_const _ (by fun_prop)]
  exact ENNReal.mul_lt_top
    ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).mp hpos.2)
    ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).mp hneg.2)

end ExpMoment

/-! ### 3. Size-Biased Offspring, Distinguished-Path Tree, and $L^p$ Bounds -/

section BlockLpMoments

/-- Size-biased Poisson measure $K^* \sim \mathrm{Poisson}(r).\mathrm{weighted}(\mathrm{id})$. -/
noncomputable def poissonSizeBiased (r : ℝ≥0) : Measure ℕ :=
  (poissonMeasure r).weighted (fun n : ℕ ↦ (n : ℝ≥0))

/-- For `r ≠ 0`, `poissonSizeBiased r` equals the shifted law `1 + Poisson(r)`. -/
theorem poissonSizeBiased_eq_map_succ {r : ℝ≥0} (hr : r ≠ 0) :
    poissonSizeBiased r = (poissonMeasure r).map Nat.succ := by
  rw [poissonSizeBiased, TauCeti.Probability.weighted_poissonMeasure, ite_eq_right hr]

/-- `poissonSizeBiased r` is a probability measure for `r ≠ 0`. -/
theorem isProbabilityMeasure_poissonSizeBiased {r : ℝ≥0} (hr : r ≠ 0) :
    IsProbabilityMeasure (poissonSizeBiased r) := by
  rw [poissonSizeBiased_eq_map_succ hr]; infer_instance

/-- High-degree conditioned Poisson measure $K^+ \sim K \mid K > D - 3$. -/
noncomputable def poissonCondHigh (r : ℝ≥0) (D : ℕ) : Measure ℕ :=
  (poissonMeasure r)[| {k : ℕ | D - 3 < k}]

/-- `poissonCondHigh r D` is a probability measure for `r ≠ 0`. -/
theorem isProbabilityMeasure_poissonCondHigh {r : ℝ≥0} (hr : r ≠ 0) (D : ℕ) :
    IsProbabilityMeasure (poissonCondHigh r D) :=
  cond_isProbabilityMeasure (poissonMeasure_high_ne_zero hr D)

private lemma integrable_pow_poisson (r : ℝ≥0) (p : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) (poissonMeasure r) := by
  simpa only [Real.rpow_natCast] using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (Nat.cast_nonneg p)

private lemma poissonSizeBiased_lp_le {r : ℝ≥0} (hr : r ≠ 0) {p : ℕ} (hp : 1 ≤ p) :
    (∫ k : ℕ, (k : ℝ) ^ p ∂poissonSizeBiased r) ^ (1 / (p : ℝ)) ≤
      1 + (Real.exp 1 - 1) * (r : ℝ) + (p : ℝ) := by
  rw [poissonSizeBiased_eq_map_succ hr, integral_map (by fun_prop) (by fun_prop)]
  simpa [Nat.cast_add, Nat.cast_one] using poissonMeasure_add_one_lp_le r hp

private lemma integrable_natCast_pow_poissonSizeBiased {r : ℝ≥0} (hr : r ≠ 0) (p : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) (poissonSizeBiased r) := by
  rw [poissonSizeBiased_eq_map_succ hr]
  refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
    ((((integrable_pow_poisson r p).add (integrable_const (1 : ℝ))).const_mul
      ((2 : ℝ) ^ p)).mono' (by fun_prop) (.of_forall fun k ↦ ?_))
  rw [Function.comp_apply, Nat.cast_succ, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt (k : ℝ) 1 with hk | hk
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) p).trans (le_mul_of_one_le_right
      (by positivity) (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) p]))
  · exact ((pow_le_pow_left₀ (by positivity) (by linarith) p).trans_eq
      (mul_pow 2 (k : ℝ) p)).trans (by gcongr; linarith)

private lemma integrable_natCast_pow_poissonCondHigh {r : ℝ≥0} (hr : r ≠ 0) (D p : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) (poissonCondHigh r D) := by
  rw [poissonCondHigh, ProbabilityTheory.cond]
  exact ((integrable_pow_poisson r p).restrict (s := {k : ℕ | D - 3 < k})).smul_measure
    (ENNReal.inv_ne_top.mpr (poissonMeasure_high_ne_zero hr D))

private noncomputable def modifiedPathMeasure (r : ℝ≥0) (D j : ℕ) (u : List ℕ) : Measure ℕ :=
  if u = List.replicate j 0 then poissonCondHigh r D
  else if u.length < j ∧ u = List.replicate u.length 0 then poissonSizeBiased r
  else poissonMeasure r

private lemma isProbabilityMeasure_modifiedPathMeasure {r : ℝ≥0} (hr : r ≠ 0) (D j : ℕ)
    (u : List ℕ) : IsProbabilityMeasure (modifiedPathMeasure r D j u) := by
  dsimp only [modifiedPathMeasure]; split_ifs
  exacts [isProbabilityMeasure_poissonCondHigh hr D, isProbabilityMeasure_poissonSizeBiased hr,
    inferInstance]

private lemma measurable_natCast_ennreal {α : Type*} [MeasurableSpace α] {f : α → ℕ}
    (hf : Measurable f) : Measurable (fun x ↦ (f x : ℝ≥0∞)) :=
  (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp hf

private def genHighCount (D j : ℕ) (ω : List ℕ → ℕ) : ℕ :=
  ∑ u ∈ ulamHarrisGenFinset ω j, if D - 3 < ω u then 1 else 0

private lemma genHighCount_zero (D : ℕ) (ω : List ℕ → ℕ) :
    genHighCount D 0 ω = if D - 3 < ω [] then 1 else 0 := by
  rw [genHighCount, ulamHarrisGenFinset_zero, Finset.sum_singleton]

private lemma genHighCount_succ (D j : ℕ) (ω : List ℕ → ℕ) :
    genHighCount D (j + 1) ω =
      ∑ i ∈ Finset.range (ω []), genHighCount D j (ulamHarrisShift [i] ω) := by
  rw [genHighCount, ulamHarrisGenFinset_succ_eq_biUnion_ulamHarrisShift, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  · intro i _ k _ hik
    refine Finset.disjoint_left.mpr fun _ hwi hwk ↦ hik ?_
    rcases Finset.mem_map.mp hwi with ⟨u, _, rfl⟩
    rcases Finset.mem_map.mp hwk with ⟨v, _, heq⟩; exact (List.cons.inj heq).1.symm

private noncomputable def rootShiftEquiv : (List ℕ → ℕ) ≃ᵐ ℕ × (ℕ → List ℕ → ℕ) where
  toFun ω := (ω [], fun i ↦ ulamHarrisShift [i] ω)
  invFun p u := match u with | [] => p.1 | i :: w => p.2 i w
  left_inv ω := funext fun u ↦ by cases u <;> rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply []).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
  measurable_invFun := measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: w => (measurable_pi_apply w).comp ((measurable_pi_apply i).comp measurable_snd)

@[simp]
private lemma rootShiftEquiv_apply (ω : List ℕ → ℕ) :
    rootShiftEquiv ω = (ω [], fun i ↦ ulamHarrisShift [i] ω) := rfl

private lemma measurable_genHighCount (D : ℕ) : ∀ j : ℕ, Measurable (genHighCount D j)
  | 0 => by
    rw [funext fun ω ↦ genHighCount_zero D ω]
    exact (measurable_of_countable (fun k : ℕ ↦ if D - 3 < k then 1 else 0)).comp
      (measurable_pi_apply [])
  | j + 1 => by
    have hstep : Measurable (fun z : ℕ × (ℕ → List ℕ → ℕ) ↦
        ∑ i ∈ Finset.range z.1, genHighCount D j (z.2 i)) :=
      measurable_from_prod_countable_right fun k ↦ Finset.measurable_sum (Finset.range k)
        fun i _ ↦ (measurable_genHighCount D j).comp (measurable_pi_apply i)
    rw [funext fun ω ↦ genHighCount_succ D j ω]
    exact hstep.comp rootShiftEquiv.measurable

private lemma infinitePi_map_rootShift (μ_node : List ℕ → Measure ℕ)
    [∀ u, IsProbabilityMeasure (μ_node u)] :
    (Measure.infinitePi μ_node).map rootShiftEquiv = (μ_node []).prod
      (Measure.infinitePi (fun i : ℕ ↦ Measure.infinitePi (fun w ↦ μ_node ([i] ++ w)))) := by
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp μ_node
    (e := fun _ : Unit ↦ ([] : List ℕ)) (g := fun p : ℕ × List ℕ ↦ p.1 :: p.2)
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl)
    (Set.disjoint_left.mpr <| by rintro _ ⟨_, rfl⟩ ⟨⟨_, _⟩, h⟩; simp at h)
  have hmp := congrArg (Measure.map (Prod.map (fun f : Unit → ℕ ↦ f ())
    (MeasurableEquiv.curry ℕ (List ℕ) ℕ))) hpair
  rw [Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop)
    (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at hmp
  simp only [Function.comp_def] at hmp
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_curry (fun i w ↦ μ_node (i :: w))] at hmp
  exact hmp

private lemma infinitePi_map_tailShift (Q : ℕ → Measure (List ℕ → ℕ))
    [∀ i, IsProbabilityMeasure (Q i)] :
    (Measure.infinitePi Q).map (fun g : ℕ → List ℕ → ℕ ↦ (g 0, fun k ↦ g (k + 1))) =
      (Q 0).prod (Measure.infinitePi fun k : ℕ ↦ Q (k + 1)) := by
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp Q
    (e := fun _ : Unit ↦ (0 : ℕ)) (g := Nat.succ) Nat.succ_injective
    (Set.disjoint_left.mpr <| by rintro _ ⟨_, rfl⟩ ⟨k, hk⟩; simp at hk)
  have hmp := congrArg (Measure.map (Prod.map (fun f : Unit → List ℕ → ℕ ↦ f ()) id)) hpair
  rw [Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop)
    (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id] at hmp
  simpa [Function.comp_def, Measure.infinitePi_map_eval] using hmp

private lemma cond_gwTreeMeasure_root_high (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {S : Set ℕ} (hSm : MeasurableSet S) (hS : μ S ≠ 0) :
    (gwTreeMeasure μ)[| {ω : List ℕ → ℕ | ω [] ∈ S}] = gwTwoStageTreeMeasure (μ[| S]) μ := by
  let A : Set (List ℕ → ℕ) := {ω | ω [] ∈ S}
  have hAm : MeasurableSet A := (measurable_pi_apply []) hSm
  have := cond_isProbabilityMeasure hS
  refine rootShiftEquiv.map_measurableEquiv_injective ?_
  have h_lhs : ((gwTreeMeasure μ)[| A]).map rootShiftEquiv =
      (μ[| S]).prod (Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure μ) := by
    ext E hEm
    have hpreA : rootShiftEquiv ⁻¹' (S ×ˢ Set.univ) = A := by ext ω; simp [A]
    rw [Measure.map_apply rootShiftEquiv.measurable hEm, cond_apply hAm,
      gwTree_root_eval_measure μ S, ← hpreA, ← Set.preimage_inter,
      ← Measure.map_apply rootShiftEquiv.measurable ((hSm.prod MeasurableSet.univ).inter hEm),
      show (rootShiftEquiv : (List ℕ → ℕ) → _) = fun ω ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω)
        from rfl,
      gwTreeMeasure_map_root_shift μ, Set.inter_comm,
      ← Measure.restrict_apply' (hSm.prod MeasurableSet.univ), ← Measure.prod_restrict S Set.univ,
      Measure.restrict_univ]
    conv_rhs => rw [ProbabilityTheory.cond, Measure.prod_smul_left, smul_apply, smul_eq_mul]
  rw [h_lhs]; exact (gwTwoStageTreeMeasure_map_root_shift (μ[| S]) μ).symm

private lemma lintegral_genHighCount_mul_ballSize {r : ℝ≥0} (hr : r ≠ 0) (D : ℕ)
    (Φ : ℕ → ℝ≥0∞) : ∀ j h x : ℕ, j ≤ h →
      ∫⁻ ω : List ℕ → ℕ, (genHighCount D j ω : ℝ≥0∞) * Φ (x + ulamHarrisBallSize ω h)
          ∂gwTreeMeasure (poissonMeasure r) =
        (r : ℝ≥0∞) ^ j * poissonMeasure r {k : ℕ | D - 3 < k} *
          ∫⁻ ω : List ℕ → ℕ, Φ (x + ulamHarrisBallSize ω h)
            ∂Measure.infinitePi (modifiedPathMeasure r D j)
  | 0, h, x, _ => by
    let S_H : Set ℕ := {k : ℕ | D - 3 < k}; let A : Set (List ℕ → ℕ) := {ω | ω [] ∈ S_H}
    have hAm : MeasurableSet A := (measurable_pi_apply []) .of_discrete
    have h_ind : (fun ω : List ℕ → ℕ ↦ (genHighCount D 0 ω : ℝ≥0∞) *
        Φ (x + ulamHarrisBallSize ω h)) = A.indicator (fun ω ↦ Φ (x + ulamHarrisBallSize ω h)) := by
      ext ω; by_cases hω : D - 3 < ω [] <;> simp [A, S_H, genHighCount_zero, hω]
    have hpm : modifiedPathMeasure r D 0 =
        fun u : List ℕ ↦ if u = [] then (poissonMeasure r)[| S_H] else poissonMeasure r := by
      ext1 u; dsimp only [modifiedPathMeasure, poissonCondHigh]; simp [List.replicate_zero]; rfl
    have hν0 : Measure.infinitePi (modifiedPathMeasure r D 0) =
        gwTwoStageTreeMeasure ((poissonMeasure r)[| S_H]) (poissonMeasure r) := by
      rw [gwTwoStageTreeMeasure_def]; simp_rw [hpm]
    rw [h_ind, lintegral_indicator hAm, pow_zero, one_mul,
      hν0, ← cond_gwTreeMeasure_root_high (poissonMeasure r) .of_discrete
        (poissonMeasure_high_ne_zero hr D),
      ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul,
      gwTree_root_eval_measure (poissonMeasure r) S_H, ← mul_assoc,
      ENNReal.mul_inv_cancel (poissonMeasure_high_ne_zero hr D) (measure_ne_top _ _), one_mul]
  | j + 1, 0, x, hjh => absurd hjh (Nat.not_succ_le_zero j)
  | j + 1, h + 1, x, hjh => by
    let S_H : Set ℕ := {k : ℕ | D - 3 < k}
    let Psub := Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure (poissonMeasure r))
    let Q : ℕ → Measure (List ℕ → ℕ) :=
      fun i ↦ Measure.infinitePi (fun w ↦ modifiedPathMeasure r D (j + 1) ([i] ++ w))
    let Pmod := Measure.infinitePi Q
    have := isProbabilityMeasure_modifiedPathMeasure hr D (j + 1)
    have := isProbabilityMeasure_modifiedPathMeasure hr D j
    let S (m : ℕ) (g : ℕ → List ℕ → ℕ) : ℕ := ∑ k ∈ Finset.range m, ulamHarrisBallSize (g k) h
    have hSum (m : ℕ) : Measurable (S m) := Finset.measurable_sum (Finset.range m) fun k _ ↦
      (measurable_ulamHarrisBallSize h).comp (measurable_pi_apply k)
    let F_lhs : ℕ × (ℕ → List ℕ → ℕ) → ℝ≥0∞ :=
      fun z ↦ ∑ i ∈ Finset.range z.1, (genHighCount D j (z.2 i) : ℝ≥0∞) * Φ (x + 1 + S z.1 z.2)
    have hF_lhs_meas : Measurable F_lhs := measurable_from_prod_countable_right fun m ↦
      Finset.measurable_sum (Finset.range m) fun i _ ↦ (measurable_natCast_ennreal
        ((measurable_genHighCount D j).comp (measurable_pi_apply i))).mul
        ((measurable_of_countable Φ).comp (measurable_const.add (hSum m)))
    rw [show (fun ω : List ℕ → ℕ ↦ (genHighCount D (j + 1) ω : ℝ≥0∞) *
          Φ (x + ulamHarrisBallSize ω (h + 1))) = fun ω ↦ F_lhs (rootShiftEquiv ω) from
        funext fun ω ↦ by simp [F_lhs, S, genHighCount_succ,
          ulamHarrisBallSize_succ_eq_add_sum_ulamHarrisShift, Finset.sum_mul, add_assoc],
      ← lintegral_map hF_lhs_meas rootShiftEquiv.measurable,
      show (rootShiftEquiv : (List ℕ → ℕ) → _) = fun ω ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω)
        from rfl,
      gwTreeMeasure_map_root_shift (poissonMeasure r),
      lintegral_prod F_lhs hF_lhs_meas.aemeasurable]
    have hswap_inner (m : ℕ) : ∫⁻ g, F_lhs (m, g) ∂Psub =
        (m : ℝ≥0∞) * ∫⁻ g, (genHighCount D j (g 0) : ℝ≥0∞) * Φ (x + 1 + S m g) ∂Psub := by
      let ti : ℕ → (ℕ → List ℕ → ℕ) → ℝ≥0∞ :=
        fun i g ↦ (genHighCount D j (g i) : ℝ≥0∞) * Φ (x + 1 + S m g)
      have hti (i : ℕ) : Measurable (ti i) := (measurable_natCast_ennreal
        ((measurable_genHighCount D j).comp (measurable_pi_apply i))).mul
        ((measurable_of_countable Φ).comp (measurable_const.add (hSum m)))
      change ∫⁻ g, ∑ i ∈ Finset.range m, ti i g ∂Psub = (m : ℝ≥0∞) * ∫⁻ g, ti 0 g ∂Psub
      rw [lintegral_finsetSum (Finset.range m) fun i _ ↦ hti i]
      have hterm (i : ℕ) (hi : i ∈ Finset.range m) : ∫⁻ g, ti i g ∂Psub = ∫⁻ g, ti 0 g ∂Psub := by
        have hi' : i < m := Finset.mem_range.mp hi
        let σ := Equiv.swap 0 i
        have hP : Psub.map (MeasurableEquiv.piCongrLeft (fun _ ↦ List ℕ → ℕ) σ) = Psub :=
          Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ gwTreeMeasure (poissonMeasure r)) σ
        conv_rhs => rw [← hP, lintegral_map (hti 0) (by fun_prop)]
        refine lintegral_congr fun g ↦ ?_
        have hsum : S m (fun k ↦ g (σ k)) = S m g := Finset.sum_equiv σ (fun k ↦ by
          simp only [Finset.mem_range, σ, Equiv.swap_apply_def]; split_ifs <;> omega)
          (fun _ _ ↦ rfl)
        simp [ti, σ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, hsum, S]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hQ0 : Q 0 = Measure.infinitePi (modifiedPathMeasure r D j) := by
      dsimp only [Q]; congr 1; ext1 w; simp [modifiedPathMeasure, List.replicate_succ]
    have hQsucc : (fun k : ℕ ↦ Q (k + 1)) = fun _ ↦ gwTreeMeasure (poissonMeasure r) := by
      ext1 k; simp [Q, modifiedPathMeasure, List.replicate_succ, gwTreeMeasure_def]
    have hsplit (m : ℕ) : (m : ℝ≥0∞) * ∫⁻ g, (genHighCount D j (g 0) : ℝ≥0∞) *
          Φ (x + 1 + S m g) ∂Psub =
        (r : ℝ≥0∞) ^ j * poissonMeasure r S_H * ((m : ℝ≥0∞) * ∫⁻ g, Φ (x + 1 + S m g) ∂Pmod) := by
      cases m with
      | zero => simp
      | succ m =>
        let ts : (ℕ → List ℕ → ℕ) → (List ℕ → ℕ) × (ℕ → List ℕ → ℕ) :=
          fun g ↦ (g 0, fun k ↦ g (k + 1))
        have hts_m : Measurable ts := (measurable_pi_apply 0).prodMk
          (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
        let R : (List ℕ → ℕ) × (ℕ → List ℕ → ℕ) → ℝ≥0∞ :=
          fun p ↦ Φ (x + 1 + S m p.2 + ulamHarrisBallSize p.1 h)
        let L : (List ℕ → ℕ) × (ℕ → List ℕ → ℕ) → ℝ≥0∞ :=
          fun p ↦ (genHighCount D j p.1 : ℝ≥0∞) * R p
        have hRm : Measurable R := (measurable_of_countable Φ).comp (((measurable_const.add
          (hSum m)).comp measurable_snd).add
            ((measurable_ulamHarrisBallSize h).comp measurable_fst))
        have hLm : Measurable L := (measurable_natCast_ennreal
          ((measurable_genHighCount D j).comp measurable_fst)).mul hRm
        rw [show (fun g ↦ (genHighCount D j (g 0) : ℝ≥0∞) * Φ (x + 1 + S (m + 1) g)) =
              fun g ↦ L (ts g) from
            funext fun g ↦ by simp [L, R, S, ts, Finset.sum_range_succ', add_assoc],
          show (fun g ↦ Φ (x + 1 + S (m + 1) g)) = fun g ↦ R (ts g) from
            funext fun g ↦ by simp [R, S, ts, Finset.sum_range_succ', add_assoc],
          ← lintegral_map hLm hts_m, ← lintegral_map hRm hts_m,
          infinitePi_map_tailShift (fun _ : ℕ ↦ gwTreeMeasure (poissonMeasure r)),
          infinitePi_map_tailShift Q, hQ0, hQsucc,
          show Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure (poissonMeasure r)) = Psub from rfl,
          lintegral_prod_symm L hLm.aemeasurable, lintegral_prod_symm R hRm.aemeasurable]
        have h_ih (gt : ℕ → List ℕ → ℕ) : ∫⁻ g₀, L (g₀, gt) ∂gwTreeMeasure (poissonMeasure r) =
            (r : ℝ≥0∞) ^ j * poissonMeasure r S_H * ∫⁻ g₀, R (g₀, gt) ∂Q 0 := by
          simpa [L, R, S, S_H, hQ0, add_assoc] using lintegral_genHighCount_mul_ballSize hr D Φ j h
            (x + 1 + S m gt) (Nat.succ_le_succ_iff.mp hjh)
        simp_rw [h_ih, lintegral_const_mul _ (Measurable.lintegral_prod_left' hRm), ← hQ0]; ring
    rw [lintegral_congr fun m ↦ (hswap_inner m).trans (hsplit m),
      lintegral_const_mul _ (measurable_of_countable _)]
    have h_sb : ∫⁻ m : ℕ, (m : ℝ≥0∞) * ∫⁻ g, Φ (x + 1 + S m g) ∂Pmod ∂poissonMeasure r =
        (r : ℝ≥0∞) * ∫⁻ m : ℕ, ∫⁻ g, Φ (x + 1 + S m g) ∂Pmod
          ∂modifiedPathMeasure r D (j + 1) [] := by
      let ψ : ℕ → ℝ≥0∞ := fun m ↦ ∫⁻ g, Φ (x + 1 + S m g) ∂Pmod
      calc ∫⁻ m : ℕ, (m : ℝ≥0∞) * ψ m ∂poissonMeasure r
          = ∫⁻ m : ℕ, ψ m ∂((poissonMeasure r).withDensity (fun n : ℕ ↦ (n : ℝ≥0∞))) :=
            (lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
              (measurable_of_countable _)).symm
        _ = (r : ℝ≥0∞) * ∫⁻ m : ℕ, ψ m ∂((poissonMeasure r).map Nat.succ) := by
            rw [TauCeti.Probability.withDensity_natCast_poissonMeasure r, lintegral_smul_measure,
              smul_eq_mul]
        _ = (r : ℝ≥0∞) * ∫⁻ m : ℕ, ψ m ∂modifiedPathMeasure r D (j + 1) [] := by
            rw [show modifiedPathMeasure r D (j + 1) [] = (poissonMeasure r).map Nat.succ by
              simp [modifiedPathMeasure, poissonSizeBiased_eq_map_succ hr]]
    let G : ℕ × (ℕ → List ℕ → ℕ) → ℝ≥0∞ := fun z ↦ Φ (x + 1 + S z.1 z.2)
    have hGm : Measurable G := measurable_from_prod_countable_right fun m ↦
      (measurable_of_countable Φ).comp (measurable_const.add (hSum m))
    have h_rhs_eq : ∫⁻ ω : List ℕ → ℕ, Φ (x + ulamHarrisBallSize ω (h + 1))
          ∂Measure.infinitePi (modifiedPathMeasure r D (j + 1)) =
        ∫⁻ m : ℕ, ∫⁻ g, G (m, g) ∂Pmod ∂modifiedPathMeasure r D (j + 1) [] := by
      rw [show (fun ω ↦ Φ (x + ulamHarrisBallSize ω (h + 1))) = fun ω ↦ G (rootShiftEquiv ω) from
          funext fun ω ↦ by simp [G, S, ulamHarrisBallSize_succ_eq_add_sum_ulamHarrisShift,
            add_assoc],
        ← lintegral_map hGm rootShiftEquiv.measurable,
        infinitePi_map_rootShift (modifiedPathMeasure r D (j + 1)),
        lintegral_prod G hGm.aemeasurable]
    rw [h_sb, ← h_rhs_eq, pow_succ]; ring

/-- Union bound $\delta \le \sum_{j = 0}^{L_b - 1} r^j p_{\mathscr{H}}$ under
`gwTreeMeasure (poissonMeasure r)`. -/
theorem blockMarkProb_le_sum_gen (r : ℝ≥0) (D L_b : ℕ) :
    blockMarkProb (poissonMeasure r) D L_b ≤
      ∑ j ∈ Finset.range L_b, (r : ℝ) ^ j * (poissonMeasure r).real {k : ℕ | D - 3 < k} := by
  by_cases hr : r = 0
  · subst hr
    have hzero : gwTreeMeasure (poissonMeasure 0) (blockMarkEvent D L_b) = 0 := by
      rw [gwTreeMeasure_def, TauCeti.Probability.poissonMeasure_zero, Measure.infinitePi_dirac,
        Measure.dirac_apply' _ (measurableSet_blockMarkEvent D L_b)]
      have hn : (fun _ : List ℕ ↦ (0 : ℕ)) ∉ blockMarkEvent D L_b := by
        rintro ⟨u, _, _, hd⟩; simp at hd
      simp [hn]
    rw [blockMarkProb, Measure.real, hzero, ENNReal.toReal_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  let P := gwTreeMeasure (poissonMeasure r)
  have hle : (blockMarkEvent D L_b).indicator (fun _ ↦ (1 : ℝ≥0∞)) ≤
      fun ω ↦ ∑ j ∈ Finset.range L_b, (genHighCount D j ω : ℝ≥0∞) := fun ω ↦ by
    by_cases hω : ω ∈ blockMarkEvent D L_b
    · rw [Set.indicator_of_mem hω]
      rcases mem_blockMarkEvent_iff_exists_gen.mp hω with ⟨j, hj, u, hu, hdeg⟩
      have h1 : 1 ≤ genHighCount D j ω := Nat.succ_le_of_lt <| Finset.sum_pos'
        (fun _ _ ↦ Nat.zero_le _) ⟨u, hu, by simp [hdeg]⟩
      exact (Nat.one_le_cast.mpr h1).trans
        (Finset.single_le_sum (f := fun k ↦ (genHighCount D k ω : ℝ≥0∞)) (fun _ _ ↦ zero_le) hj)
    · simp [hω]
  have hlint : P (blockMarkEvent D L_b) ≤
      ∑ j ∈ Finset.range L_b, (r : ℝ≥0∞) ^ j * poissonMeasure r {k : ℕ | D - 3 < k} :=
    calc P (blockMarkEvent D L_b)
        = ∫⁻ ω, (blockMarkEvent D L_b).indicator (fun _ ↦ 1) ω ∂P := by
          rw [lintegral_indicator_const (measurableSet_blockMarkEvent D L_b) 1, one_mul]
      _ ≤ ∫⁻ ω, ∑ j ∈ Finset.range L_b, (genHighCount D j ω : ℝ≥0∞) ∂P := lintegral_mono hle
      _ = ∑ j ∈ Finset.range L_b, ∫⁻ ω, (genHighCount D j ω : ℝ≥0∞) ∂P :=
          lintegral_finsetSum _ fun j _ ↦ measurable_natCast_ennreal (measurable_genHighCount D j)
      _ = ∑ j ∈ Finset.range L_b, (r : ℝ≥0∞) ^ j * poissonMeasure r {k : ℕ | D - 3 < k} :=
          Finset.sum_congr rfl fun j hj ↦ by
            have := isProbabilityMeasure_modifiedPathMeasure hr D j
            simpa using lintegral_genHighCount_mul_ballSize hr D (fun _ ↦ 1) j L_b 0
              (Finset.mem_range.mp hj).le
  have hfin : ∑ j ∈ Finset.range L_b,
      (r : ℝ≥0∞) ^ j * poissonMeasure r {k : ℕ | D - 3 < k} ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ ↦
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (measure_ne_top _ _)
  rw [blockMarkProb, Measure.real]
  refine (ENNReal.toReal_mono hfin hlint).trans_eq ?_
  rw [ENNReal.toReal_sum fun j _ ↦
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, Measure.real]

private lemma ofReal_pow_rpow_inv {c : ℝ} (hc : 0 ≤ c) {p : ℕ} (hp : 1 ≤ p) :
    (ENNReal.ofReal (c ^ p)) ^ (1 / (p : ℝ)) = ENNReal.ofReal c := by
  rw [← Real.rpow_natCast, ← ENNReal.ofReal_rpow_of_nonneg hc (Nat.cast_nonneg p),
    ← ENNReal.rpow_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), ENNReal.rpow_one]

private lemma sum_range_pow_le_pow {x : ℝ} (hx : 2 ≤ x) (L_b : ℕ) :
    ∑ j ∈ Finset.range L_b, x ^ j ≤ x ^ L_b := by
  induction L_b with
  | zero => simp
  | succ L_b ih =>
    rw [Finset.sum_range_succ, pow_succ']; nlinarith [pow_nonneg (by linarith : 0 ≤ x) L_b]

private lemma lintegral_ofReal_pow_add_le' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g h : α → ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hgm : Measurable g)
    (hhm : Measurable h) (hle : ∀ a, f a ≤ g a + h a) {p : ℕ} (hp : 1 ≤ p) :
    (∫⁻ a, ENNReal.ofReal ((f a) ^ p) ∂μ) ^ (1 / (p : ℝ)) ≤
      (∫⁻ a, ENNReal.ofReal ((g a) ^ p) ∂μ) ^ (1 / (p : ℝ)) +
        (∫⁻ a, ENNReal.ofReal ((h a) ^ p) ∂μ) ^ (1 / (p : ℝ)) := by
  have hc {u : α → ℝ} (hu : 0 ≤ u) :
      ∫⁻ a, ENNReal.ofReal ((u a) ^ p) ∂μ = ∫⁻ a, (ENNReal.ofReal (u a)) ^ (p : ℝ) ∂μ :=
    lintegral_congr fun a ↦ by
      rw [← Real.rpow_natCast, ENNReal.ofReal_rpow_of_nonneg (hu a) (by positivity)]
  rw [hc hf, hc hg, hc hh]
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun a ↦ ENNReal.rpow_le_rpow ?_ (by positivity))
    (by positivity)).trans (ENNReal.lintegral_Lp_add_le (μ := μ)
    (ENNReal.measurable_ofReal.comp hgm).aemeasurable
    (ENNReal.measurable_ofReal.comp hhm).aemeasurable (Nat.one_le_cast.mpr hp))
  change ENNReal.ofReal (f a) ≤ ENNReal.ofReal (g a) + ENNReal.ofReal (h a)
  rw [← ENNReal.ofReal_add (hg a) (hh a)]; exact ENNReal.ofReal_le_ofReal (hle a)

private lemma blockParams_bounds {η d : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hd : 60 / η ≤ d)
    {p : ℕ} (hp : 1 ≤ p) :
    0 < d ∧ 60 < d ∧ 1 + (6 / η) * (d + (p : ℝ)) ≤ (7 / η) * (d + (p : ℝ)) ∧
      3 ≤ (7 / η) * (d + (p : ℝ)) ∧ d + 1 ≤ (7 / η) * (d + (p : ℝ)) ∧
      (1 + ((erCutoffD η d - 3 : ℕ) : ℝ) ≤ (7 / η) * (d + (p : ℝ))) := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hd_gt : 60 < d := ((lt_div_iff₀ hη0).mpr (by nlinarith) : (60 : ℝ) < 60 / η).trans_le hd
  have h7 : 7 ≤ 7 / η := (le_div_iff₀ hη0).mpr (by nlinarith)
  have h1 : (1 : ℝ) ≤ (1 / η) * (d + (p : ℝ)) := by
    have : 1 ≤ 1 / η := one_le_one_div hη0 hη1.le
    have : 1 ≤ d + (p : ℝ) := by linarith [show (1 : ℝ) ≤ p from Nat.one_le_cast.mpr hp]
    nlinarith
  have hD_le : (erCutoffD η d : ℝ) ≤ (1 + η / 3) * d := by
    have : (erCutoffD η d : ℝ) = (⌊(1 + η / 3) * d⌋ : ℝ) := by
      rw [erCutoffD_def]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
    exact this ▸ Int.floor_le _
  have h1D : 1 + ((erCutoffD η d - 3 : ℕ) : ℝ) ≤ (erCutoffD η d : ℝ) + 1 := by
    linarith [show ((erCutoffD η d - 3 : ℕ) : ℝ) ≤ (erCutoffD η d : ℝ) from
      Nat.cast_le.mpr (Nat.sub_le _ 3)]
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  refine ⟨hd_pos, hd_gt, ?_, by nlinarith, by nlinarith, by nlinarith⟩
  linarith [show (7 / η) * (d + (p : ℝ)) =
    (6 / η) * (d + (p : ℝ)) + (1 / η) * (d + (p : ℝ)) by ring]

private lemma blockPosLaw_lp_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {d : ℝ} (hd : 60 / η ≤ d)
    {L_b : ℕ} (hL : 1 ≤ L_b) {p : ℕ} (hp : 1 ≤ p) :
    let r : ℝ≥0 := ⟨d + 1, by linarith [show 0 < d from lt_of_lt_of_le (by positivity) hd]⟩
    let D : ℕ := erCutoffD η d
    let b_p : ℝ := (7 / η) * (d + (p : ℝ))
    (∫⁻ z : ℕ, ENNReal.ofReal ((z : ℝ) ^ p) ∂blockPosLaw (poissonMeasure r) D L_b) ^
      (1 / (p : ℝ)) ≤ ENNReal.ofReal (b_p ^ (2 * L_b)) := by
  intro r D b_p
  obtain ⟨hd_pos, hd_gt, h1B_le, hbp_ge_3, hr_le_bp, _⟩ := blockParams_bounds hη0 hη1 hd hp
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp (by change d + 1 ≠ 0; linarith)
  have hmom := poisson_inequality_moments hη0 hη1 d hd hp
  set B_p : ℝ := (6 / η) * (d + (p : ℝ)); have hB_nn : 0 ≤ B_p := by positivity
  have hnode_bound (j u : _) :
      (∫ k : ℕ, (k : ℝ) ^ p ∂modifiedPathMeasure r D j u) ^ (1 / (p : ℝ)) ≤ B_p := by
    dsimp only [modifiedPathMeasure]; split_ifs
    · exact hmom.2.2
    · refine (poissonSizeBiased_lp_le hr_ne hp).trans ?_
      have he : Real.exp 1 - 1 < 2 := by linarith [Real.exp_one_lt_three]
      have h6 : 6 < 6 / η := (lt_div_iff₀ hη0).mpr (by nlinarith)
      have hadd : 1 + (Real.exp 1 - 1) * (r : ℝ) + (p : ℝ) ≤ 6 * (d + (p : ℝ)) := by
        have : (Real.exp 1 - 1) * (d + 1) ≤ 2 * (d + 1) := by gcongr
        change 1 + (Real.exp 1 - 1) * (d + 1) + (p : ℝ) ≤ _; linarith
      exact hadd.trans (by dsimp only [B_p]; gcongr)
    · exact hmom.1
  have hnode_int (j u : _) :
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) (modifiedPathMeasure r D j u) := by
    dsimp only [modifiedPathMeasure]; split_ifs
    exacts [integrable_natCast_pow_poissonCondHigh hr_ne D p,
      integrable_natCast_pow_poissonSizeBiased hr_ne p, integrable_pow_poisson r p]
  have hν_bound (j : ℕ) :
      ∫⁻ ω : List ℕ → ℕ, ENNReal.ofReal ((ulamHarrisBallSize ω L_b : ℝ) ^ p)
          ∂Measure.infinitePi (modifiedPathMeasure r D j) ≤ ENNReal.ofReal (b_p ^ (p * L_b)) := by
    have := isProbabilityMeasure_modifiedPathMeasure hr_ne D j
    have hint : Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisBallSize ω L_b : ℝ) ^ p)
        (Measure.infinitePi (modifiedPathMeasure r D j)) := by
      simpa only [Real.rpow_natCast] using integrable_ulamHarrisBallSize_pow_infinitePi
        (modifiedPathMeasure r D j) (Nat.one_le_cast.mpr hp) hB_nn
        (fun u ↦ by simpa only [Real.rpow_natCast] using hnode_int j u)
        (fun u ↦ by simpa only [Real.rpow_natCast] using hnode_bound j u) L_b
    have hlp : (∫ ω : List ℕ → ℕ, (ulamHarrisBallSize ω L_b : ℝ) ^ p
          ∂Measure.infinitePi (modifiedPathMeasure r D j)) ^ (1 / (p : ℝ)) ≤ b_p ^ L_b := by
      simpa only [Real.rpow_natCast] using
        (heterogeneous_population_lp_le (modifiedPathMeasure r D j) (Nat.one_le_cast.mpr hp)
          hB_nn (fun u ↦ by simpa only [Real.rpow_natCast] using hnode_int j u)
          (fun u ↦ by simpa only [Real.rpow_natCast] using hnode_bound j u) L_b).trans
          (pow_le_pow_left₀ (by linarith) h1B_le L_b)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
      hlp (Nat.cast_nonneg p)
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
      Real.rpow_natCast, ← pow_mul, mul_comm L_b p] at hpow
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal hpow
  let P := gwTreeMeasure (poissonMeasure r)
  let Φ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((n : ℝ) ^ p)
  have hmark_ind : (blockMarkEvent D L_b).indicator
        (fun ω ↦ ENNReal.ofReal ((blockSize L_b ω : ℝ) ^ p)) ≤
      fun ω ↦ ∑ j ∈ Finset.range L_b,
        (genHighCount D j ω : ℝ≥0∞) * Φ (0 + ulamHarrisBallSize ω L_b) := fun ω ↦ by
    by_cases hω : ω ∈ blockMarkEvent D L_b
    · rw [Set.indicator_of_mem hω, blockSize,
        show ENNReal.ofReal ((ulamHarrisBallSize ω L_b : ℝ) ^ p) =
          Φ (0 + ulamHarrisBallSize ω L_b) by simp [Φ]]
      rcases mem_blockMarkEvent_iff_exists_gen.mp hω with ⟨j, hj, u, hu, hdeg⟩
      have h1 : (1 : ℝ≥0∞) ≤ (genHighCount D j ω : ℝ≥0∞) := Nat.one_le_cast.mpr <|
        Nat.succ_le_of_lt <| Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨u, hu, by simp [hdeg]⟩
      exact (one_mul _).symm.le.trans ((mul_le_mul' h1 le_rfl).trans
        (Finset.single_le_sum (f := fun k ↦ (genHighCount D k ω : ℝ≥0∞) *
          Φ (0 + ulamHarrisBallSize ω L_b)) (fun _ _ ↦ zero_le) hj))
    · simp [hω]
  have hS_meas : Measurable (fun ω ↦ Φ (0 + ulamHarrisBallSize ω L_b)) :=
    (measurable_of_countable Φ).comp (measurable_const.add (measurable_ulamHarrisBallSize L_b))
  have h_sum_bound : ∫⁻ ω in blockMarkEvent D L_b,
        ENNReal.ofReal ((blockSize L_b ω : ℝ) ^ p) ∂P ≤
      poissonMeasure r {k : ℕ | D - 3 < k} * ENNReal.ofReal (b_p ^ (p * L_b) * (r : ℝ) ^ L_b) :=
    calc ∫⁻ ω in blockMarkEvent D L_b, ENNReal.ofReal ((blockSize L_b ω : ℝ) ^ p) ∂P
        = ∫⁻ ω, (blockMarkEvent D L_b).indicator
            (fun ω ↦ ENNReal.ofReal ((blockSize L_b ω : ℝ) ^ p)) ω ∂P :=
          (lintegral_indicator (measurableSet_blockMarkEvent D L_b) _).symm
      _ ≤ ∫⁻ ω, ∑ j ∈ Finset.range L_b,
            (genHighCount D j ω : ℝ≥0∞) * Φ (0 + ulamHarrisBallSize ω L_b) ∂P :=
          lintegral_mono hmark_ind
      _ = ∑ j ∈ Finset.range L_b, ∫⁻ ω,
            (genHighCount D j ω : ℝ≥0∞) * Φ (0 + ulamHarrisBallSize ω L_b) ∂P :=
          lintegral_finsetSum _ fun j _ ↦
            (measurable_natCast_ennreal (measurable_genHighCount D j)).mul hS_meas
      _ ≤ ∑ j ∈ Finset.range L_b,
            (r : ℝ≥0∞) ^ j * poissonMeasure r {k : ℕ | D - 3 < k} *
              ENNReal.ofReal (b_p ^ (p * L_b)) := Finset.sum_le_sum fun j hj ↦ by
          rw [lintegral_genHighCount_mul_ballSize hr_ne D Φ j L_b 0 (Finset.mem_range.mp hj).le]
          exact mul_le_mul_right (by simpa [Φ] using hν_bound j) _
      _ = poissonMeasure r {k : ℕ | D - 3 < k} * ENNReal.ofReal (b_p ^ (p * L_b)) *
            ∑ j ∈ Finset.range L_b, (r : ℝ≥0∞) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ poissonMeasure r {k : ℕ | D - 3 < k} * ENNReal.ofReal (b_p ^ (p * L_b)) *
            ENNReal.ofReal ((r : ℝ) ^ L_b) := mul_le_mul_right (by
          rw [show (∑ j ∈ Finset.range L_b, (r : ℝ≥0∞) ^ j) =
              ENNReal.ofReal (∑ j ∈ Finset.range L_b, (r : ℝ) ^ j) by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal]]
          exact ENNReal.ofReal_le_ofReal (sum_range_pow_le_pow
            (by change 2 ≤ d + 1; linarith) L_b)) _
      _ = poissonMeasure r {k : ℕ | D - 3 < k} *
            ENNReal.ofReal (b_p ^ (p * L_b) * (r : ℝ) ^ L_b) := by
          rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
  have hδ_ge : poissonMeasure r {k : ℕ | D - 3 < k} ≤ P (blockMarkEvent D L_b) :=
    gwTree_root_eval_measure (poissonMeasure r) {k : ℕ | D - 3 < k} ▸
      measure_mono (root_high_subset_blockMarkEvent hL)
  have hpos_lp : ∫⁻ z : ℕ, ENNReal.ofReal ((z : ℝ) ^ p) ∂blockPosLaw (poissonMeasure r) D L_b ≤
      ENNReal.ofReal ((b_p ^ (2 * L_b)) ^ p) := by
    rw [blockPosLaw, lintegral_map (f := fun z : ℕ ↦ ENNReal.ofReal ((z : ℝ) ^ p))
        (measurable_of_countable _) (measurable_blockSize L_b),
      ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    refine ((mul_le_mul_left (ENNReal.inv_le_inv.mpr hδ_ge) _).trans
      (mul_le_mul_right h_sum_bound _)).trans ?_
    rw [mul_left_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel (poissonMeasure_high_ne_zero hr_ne D) (measure_ne_top _ _), one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbp1 : 1 ≤ b_p := by linarith [hbp_ge_3]
    calc b_p ^ (p * L_b) * (r : ℝ) ^ L_b
        ≤ b_p ^ (p * L_b) * b_p ^ L_b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.coe_nonneg hr_le_bp L_b) (by positivity)
      _ ≤ b_p ^ (p * L_b) * b_p ^ (p * L_b) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbp1 (Nat.le_mul_of_pos_left L_b hp))
            (by positivity)
      _ = (b_p ^ (2 * L_b)) ^ p := by rw [← pow_add, ← pow_mul]; congr 1; ring
  exact (ENNReal.rpow_le_rpow hpos_lp (by positivity)).trans_eq
    (ofReal_pow_rpow_inv (by positivity) hp)

private lemma sum_range_succ_pow_le {x : ℕ} (L_b : ℕ) :
    ∑ j ∈ Finset.range (L_b + 1), x ^ j ≤ (1 + x) ^ L_b := by
  induction L_b with
  | zero => simp
  | succ L_b ih =>
    rw [Finset.sum_range_succ]
    have hxpow : x ^ (L_b + 1) ≤ x * (1 + x) ^ L_b := by
      rw [pow_succ']; exact Nat.mul_le_mul_left x (pow_le_pow_left' (Nat.le_add_left x 1) L_b)
    calc (∑ j ∈ Finset.range (L_b + 1), x ^ j) + x ^ (L_b + 1)
        ≤ (1 + x) ^ L_b + x * (1 + x) ^ L_b := Nat.add_le_add ih hxpow
      _ = (1 + x) ^ (L_b + 1) := by rw [pow_succ']; ring

/-- Deterministic upper bound on `blockSize L_b ω` outside `blockMarkEvent D L_b`. -/
theorem blockSize_le_of_notMem_blockMarkEvent {D L_b : ℕ} {ω : List ℕ → ℕ}
    (hω : ω ∉ blockMarkEvent D L_b) :
    blockSize L_b ω ≤ (1 + (D - 3)) ^ L_b := by
  have hgen (j : ℕ) (hj : j ≤ L_b) : ulamHarrisGenSize ω j ≤ (D - 3) ^ j := by
    induction j with
    | zero => simp [ulamHarrisGenSize_zero]
    | succ j ih =>
      rw [ulamHarrisGenSize_succ_eq_sum, pow_succ]
      have hle : ∀ u ∈ ulamHarrisGenFinset ω j, ω u ≤ D - 3 := fun u hu ↦ by
        by_contra! hgt
        exact hω (mem_blockMarkEvent_iff_exists_gen.mpr
          ⟨j, Finset.mem_range.mpr (by omega), u, hu, hgt⟩)
      exact (Finset.sum_le_sum hle).trans <| by
        rw [Finset.sum_const, smul_eq_mul, ← ulamHarrisGenSize_apply]
        exact Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hj))
  rw [blockSize, ulamHarrisBallSize_eq_sum]
  exact (Finset.sum_le_sum fun j hj ↦ hgen j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
    (sum_range_succ_pow_le L_b)

private lemma blockNegLaw_lp_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {d : ℝ} (hd : 60 / η ≤ d)
    {L_b : ℕ} (hL : 1 ≤ L_b) {p : ℕ} (hp : 1 ≤ p) :
    let r : ℝ≥0 := ⟨d + 1, by linarith [show 0 < d from lt_of_lt_of_le (by positivity) hd]⟩
    let D : ℕ := erCutoffD η d
    let b_p : ℝ := (7 / η) * (d + (p : ℝ))
    (∫⁻ z : ℕ, ENNReal.ofReal ((z : ℝ) ^ p) ∂blockNegLaw (poissonMeasure r) D L_b) ^
      (1 / (p : ℝ)) ≤ ENNReal.ofReal (b_p ^ L_b) := by
  intro r D b_p
  obtain ⟨hd_pos, _, _, _, _, hD_le_bp⟩ := blockParams_bounds hη0 hη1 hd hp
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp (by change d + 1 ≠ 0; linarith)
  let P := gwTreeMeasure (poissonMeasure r)
  have := cond_isProbabilityMeasure (gwTree_compl_blockMark_ne_zero hr_ne D hL)
  have hae : ∀ᵐ ω ∂P[| (blockMarkEvent D L_b)ᶜ], ω ∉ blockMarkEvent D L_b :=
    ae_cond_mem (measurableSet_blockMarkEvent D L_b).compl
  rw [blockNegLaw, lintegral_map (f := fun z : ℕ ↦ ENNReal.ofReal ((z : ℝ) ^ p))
    (measurable_of_countable _) (measurable_blockSize L_b)]
  have hle : ∫⁻ ω, ENNReal.ofReal ((blockSize L_b ω : ℝ) ^ p) ∂P[| (blockMarkEvent D L_b)ᶜ] ≤
      ENNReal.ofReal ((b_p ^ L_b) ^ p) := by
    refine (lintegral_mono_ae (hae.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (((Nat.cast_le (α := ℝ)).mpr (blockSize_le_of_notMem_blockMarkEvent hω)).trans
          (by push_cast; exact pow_le_pow_left₀ (by positivity) hD_le_bp L_b)) p))).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.rpow_le_rpow hle (by positivity)).trans_eq
    (ofReal_pow_rpow_inv (by positivity) hp)

private lemma blockVarLaw_one_add_lp_aux {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {d : ℝ}
    (hd : 60 / η ≤ d) {L_b : ℕ} (hL : 1 ≤ L_b) {p : ℕ} (hp : 1 ≤ p) :
    let r : ℝ≥0 := ⟨d + 1, by linarith [show 0 < d from lt_of_lt_of_le (by positivity) hd]⟩
    let D : ℕ := erCutoffD η d
    let b_p : ℝ := (7 / η) * (d + (p : ℝ))
    Integrable (fun z : ℕ ↦ (1 + (z : ℝ)) ^ p) (blockVarLaw (poissonMeasure r) D L_b) ∧
    (∫ z : ℕ, (1 + (z : ℝ)) ^ p ∂blockVarLaw (poissonMeasure r) D L_b) ^ (1 / (p : ℝ)) ≤
      b_p ^ (3 * L_b) := by
  intro r D b_p
  obtain ⟨hd_pos, _, _, hbp_ge_3, _, _⟩ := blockParams_bounds hη0 hη1 hd hp
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp (by change d + 1 ≠ 0; linarith)
  have := isProbabilityMeasure_blockPosLaw hr_ne D hL
  have := isProbabilityMeasure_blockNegLaw hr_ne D hL
  have := isProbabilityMeasure_blockVarLaw hr_ne D hL
  set μ₁ := blockPosLaw (poissonMeasure r) D L_b
  set μ₂ := blockNegLaw (poissonMeasure r) D L_b
  have h1 : (∫⁻ z : ℕ, ENNReal.ofReal ((1 + (z : ℝ)) ^ p) ∂(μ₁ ∗ μ₂)) ^ (1 / (p : ℝ)) =
      (∫⁻ q : ℕ × ℕ, ENNReal.ofReal ((1 + (q.1 : ℝ) + (q.2 : ℝ)) ^ p) ∂(μ₁.prod μ₂)) ^
        (1 / (p : ℝ)) := by
    rw [Measure.conv, lintegral_map (f := fun z : ℕ ↦ ENNReal.ofReal ((1 + (z : ℝ)) ^ p))
      (measurable_of_countable _) measurable_add]
    congr 1; refine lintegral_congr fun q ↦ ?_; push_cast; ring_nf
  have hm1 := lintegral_ofReal_pow_add_le' (μ₁.prod μ₂)
    (fun q : ℕ × ℕ ↦ 1 + (q.1 : ℝ) + (q.2 : ℝ)) (fun _ ↦ (1 : ℝ))
    (fun q ↦ (q.1 : ℝ) + (q.2 : ℝ)) (fun _ ↦ by positivity) (fun _ ↦ zero_le_one)
    (fun _ ↦ by positivity) measurable_const (by fun_prop) (fun q ↦ by linarith) hp
  have hm2 := lintegral_ofReal_pow_add_le' (μ₁.prod μ₂)
    (fun q : ℕ × ℕ ↦ (q.1 : ℝ) + (q.2 : ℝ)) (fun q ↦ (q.1 : ℝ)) (fun q ↦ (q.2 : ℝ))
    (fun _ ↦ by positivity) (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
    (by fun_prop) (by fun_prop) (fun _ ↦ le_rfl) hp
  have hfst : ∫⁻ q : ℕ × ℕ, ENNReal.ofReal ((q.1 : ℝ) ^ p) ∂(μ₁.prod μ₂) =
      ∫⁻ z : ℕ, ENNReal.ofReal ((z : ℝ) ^ p) ∂μ₁ := by
    rw [lintegral_prod _ (by fun_prop)]
    exact lintegral_congr fun z ↦ by dsimp only; rw [lintegral_const, measure_univ, mul_one]
  have hsnd : ∫⁻ q : ℕ × ℕ, ENNReal.ofReal ((q.2 : ℝ) ^ p) ∂(μ₁.prod μ₂) =
      ∫⁻ z : ℕ, ENNReal.ofReal ((z : ℝ) ^ p) ∂μ₂ := by
    rw [lintegral_prod_symm _ (by fun_prop)]
    exact lintegral_congr fun z ↦ by dsimp only; rw [lintegral_const, measure_univ, mul_one]
  have hcomb_real : 1 + b_p ^ (2 * L_b) + b_p ^ L_b ≤ b_p ^ (3 * L_b) := by
    have hbp1 : 1 ≤ b_p := by linarith [hbp_ge_3]
    have h3le : 3 ≤ b_p ^ L_b := hbp_ge_3.trans (le_self_pow₀ hbp1 (by omega))
    calc 1 + b_p ^ (2 * L_b) + b_p ^ L_b
        ≤ b_p ^ (2 * L_b) + b_p ^ (2 * L_b) + b_p ^ (2 * L_b) := by
          gcongr; exacts [one_le_pow₀ hbp1, by omega]
      _ = 3 * b_p ^ (2 * L_b) := by ring
      _ ≤ b_p ^ L_b * b_p ^ (2 * L_b) := by gcongr
      _ = b_p ^ (3 * L_b) := by rw [← pow_add]; congr 1; omega
  have hlint_le : (∫⁻ z : ℕ, ENNReal.ofReal ((1 + (z : ℝ)) ^ p) ∂(μ₁ ∗ μ₂)) ^ (1 / (p : ℝ)) ≤
      ENNReal.ofReal (b_p ^ (3 * L_b)) := by
    calc (∫⁻ z : ℕ, ENNReal.ofReal ((1 + (z : ℝ)) ^ p) ∂(μ₁ ∗ μ₂)) ^ (1 / (p : ℝ))
        ≤ 1 + (ENNReal.ofReal (b_p ^ (2 * L_b)) + ENNReal.ofReal (b_p ^ L_b)) := by
          rw [h1]; refine hm1.trans (add_le_add ?_ (hm2.trans (add_le_add ?_ ?_)))
          · simp
          · rw [hfst]; exact blockPosLaw_lp_le hη0 hη1 hd hL hp
          · rw [hsnd]; exact blockNegLaw_lp_le hη0 hη1 hd hL hp
      _ = ENNReal.ofReal (1 + b_p ^ (2 * L_b) + b_p ^ L_b) := by
          rw [← add_assoc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (b_p ^ (3 * L_b)) := ENNReal.ofReal_le_ofReal hcomb_real
  have hlint_top : ∫⁻ z : ℕ, ENNReal.ofReal ((1 + (z : ℝ)) ^ p) ∂(μ₁ ∗ μ₂) < ⊤ := by
    have hpow := ENNReal.rpow_le_rpow hlint_le (Nat.cast_nonneg p)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
      ENNReal.rpow_one] at hpow
    exact hpow.trans_lt (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg p) ENNReal.ofReal_ne_top)
  have hint : Integrable (fun z : ℕ ↦ (1 + (z : ℝ)) ^ p) (μ₁ ∗ μ₂) :=
    ⟨(by fun_prop : Measurable fun z : ℕ ↦ (1 + (z : ℝ)) ^ p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).mpr hlint_top⟩
  refine ⟨hint, ?_⟩
  rw [blockVarLaw, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
  exact hlint_le

/-- $L^p$-norm upper bound on $1 + Z$ for `blockVarLaw` (`prop:moments-block-random-variable`). -/
theorem blockVarLaw_one_add_lp_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {d : ℝ} (hd : 60 / η ≤ d)
    {L_b : ℕ} (hL : 1 ≤ L_b) {p : ℕ} (hp : 1 ≤ p) :
    let r : ℝ≥0 := ⟨d + 1, by linarith [show 0 < d from lt_of_lt_of_le (by positivity) hd]⟩
    let D : ℕ := erCutoffD η d
    let b_p : ℝ := (7 / η) * (d + (p : ℝ))
    (∫ z : ℕ, (1 + (z : ℝ)) ^ p ∂blockVarLaw (poissonMeasure r) D L_b) ^ (1 / (p : ℝ)) ≤
      b_p ^ (3 * L_b) :=
  (blockVarLaw_one_add_lp_aux hη0 hη1 hd hL hp).2

/-- Integrability of $(1 + Z)^p$ under `blockVarLaw (poissonMeasure r) D L_b`. -/
theorem integrable_one_add_pow_blockVarLaw {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {d : ℝ}
    (hd : 60 / η ≤ d) {L_b : ℕ} (hL : 1 ≤ L_b) (p : ℕ) :
    let r : ℝ≥0 := ⟨d + 1, by linarith [show 0 < d from lt_of_lt_of_le (by positivity) hd]⟩
    let D : ℕ := erCutoffD η d
    Integrable (fun z : ℕ ↦ (1 + (z : ℝ)) ^ p) (blockVarLaw (poissonMeasure r) D L_b) := by
  intro r D
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp (by change d + 1 ≠ 0; linarith)
  have := isProbabilityMeasure_blockVarLaw hr_ne D hL
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · exact (blockVarLaw_one_add_lp_aux hη0 hη1 hd hL (Nat.one_le_iff_ne_zero.mpr hp0)).1

/-- Explicit logarithmic moment bound for `prop:moments-block-random-variable`:
$\frac{\ln \mathbb{E}[(1 + Z)^p]}{p} \le 3 (\ln(7 / \eta) + 1) L_b \ln(d + p)$ for $p \ge 2$
and $d \ge 60 / \eta$. -/
theorem blockVarLaw_log_moment_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {d : ℝ} (hd : 60 / η ≤ d)
    {L_b : ℕ} (hL : 1 ≤ L_b) {p : ℕ} (hp : 2 ≤ p) :
    let r : ℝ≥0 := ⟨d + 1, by linarith [show 0 < d from lt_of_lt_of_le (by positivity) hd]⟩
    let D : ℕ := erCutoffD η d
    Real.log (∫ z : ℕ, (1 + (z : ℝ)) ^ p ∂blockVarLaw (poissonMeasure r) D L_b) / (p : ℝ) ≤
      (3 * (Real.log (7 / η) + 1)) * (L_b : ℝ) * Real.log (d + (p : ℝ)) := by
  intro r D
  obtain ⟨hd_pos, hd_gt, _, _, _, _⟩ := blockParams_bounds hη0 hη1 hd (by omega : 1 ≤ p)
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp (by change d + 1 ≠ 0; linarith)
  have := isProbabilityMeasure_blockVarLaw hr_ne D hL
  set b_p : ℝ := (7 / η) * (d + (p : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint := integrable_one_add_pow_blockVarLaw hη0 hη1 hd hL p
  have hlp := blockVarLaw_one_add_lp_le hη0 hη1 hd hL (by omega : 1 ≤ p)
  dsimp only at hint hlp
  have hpow : ∫ z : ℕ, (1 + (z : ℝ)) ^ p ∂blockVarLaw (poissonMeasure r) D L_b ≤
      b_p ^ (3 * p * L_b) := by
    have hpow' := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) hlp (Nat.cast_nonneg p)
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_natCast, ← pow_mul] at hpow'
    exact hpow'.trans_eq (by congr 1; ring)
  have h_ge_one : 1 ≤ ∫ z : ℕ, (1 + (z : ℝ)) ^ p ∂blockVarLaw (poissonMeasure r) D L_b := by
    calc (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂blockVarLaw (poissonMeasure r) D L_b := by simp
      _ ≤ ∫ z : ℕ, (1 + (z : ℝ)) ^ p ∂blockVarLaw (poissonMeasure r) D L_b :=
          integral_mono (integrable_const _) hint fun z ↦
            one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) z])
  have hlog : Real.log (∫ z : ℕ, (1 + (z : ℝ)) ^ p ∂blockVarLaw (poissonMeasure r) D L_b) ≤
      (3 * (p : ℝ) * (L_b : ℝ)) * Real.log b_p :=
    (Real.log_le_log (by linarith) hpow).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  have hdiv :
      Real.log (∫ z : ℕ, (1 + (z : ℝ)) ^ p ∂blockVarLaw (poissonMeasure r) D L_b) / (p : ℝ) ≤
        3 * (L_b : ℝ) * Real.log b_p := by rw [div_le_iff₀ hp_pos]; exact hlog.trans_eq (by ring)
  have hlog_dp : 1 < Real.log (d + (p : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith [Real.exp_one_lt_three, show (2 : ℝ) ≤ p from Nat.ofNat_le_cast.mpr hp]
  have hlog_7 : 0 < Real.log (7 / η) := Real.log_pos (by rw [one_lt_div hη0]; linarith)
  have hlog_bp : Real.log b_p ≤ (Real.log (7 / η) + 1) * Real.log (d + (p : ℝ)) := by
    dsimp only [b_p]; rw [Real.log_mul (by positivity) (by positivity)]; nlinarith
  exact hdiv.trans <| (mul_le_mul_of_nonneg_left hlog_bp (by positivity)).trans_eq (by ring)

/-- **Moments of the block offspring variable** (`arXiv:2610.25391v2`,
`prop:moments-block-random-variable`). -/
theorem moments_block_random_variable {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C_η > 0, ∀ (d : ℝ) (hd : 60 / η ≤ d) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (rad : ℕ),
      let r : ℝ≥0 := ⟨d + 1, by linarith [show 0 < d from lt_of_lt_of_le (by positivity) hd]⟩
      let D : ℕ := erCutoffD η d
      let L_b : ℕ := blockLen α rad
      let μ_Z : Measure ℕ := blockVarLaw (poissonMeasure r) D L_b
      (∃ t > 0, Integrable (fun z : ℕ ↦ Real.exp (t * (z : ℝ))) μ_Z) ∧
      ∀ p : ℕ, 2 ≤ p →
        Real.log (∫ z : ℕ, (1 + (z : ℝ)) ^ p ∂μ_Z) / (p : ℝ) ≤
          C_η * (L_b : ℝ) * Real.log (d + (p : ℝ)) := by
  have hlog7 : 0 < Real.log (7 / η) := Real.log_pos (by rw [one_lt_div hη0]; linarith)
  refine ⟨3 * (Real.log (7 / η) + 1), by positivity, fun d hd α hα0 hα1 rad ↦ ?_⟩
  intro r D L_b μ_Z
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp (by change d + 1 ≠ 0; linarith)
  have hL : 1 ≤ L_b := blockLen_pos hα0 hα1 rad
  exact ⟨exists_pos_integrable_exp_blockVarLaw r hr_ne D hL,
    fun p hp ↦ blockVarLaw_log_moment_le hη0 hη1 hd hL hp⟩

end BlockLpMoments

/-! ### 4. Block-Tree Message Parameters and Marked Block-Tree Recursion -/

section BlockTreeMessages

/-- Block decay parameter $\beta = \alpha^{L_{\mathrm{block}}}$. -/
@[expose] def blockDecay (α : ℝ) (L_b : ℕ) : ℝ := α ^ L_b

/-- Definitional equation for `blockDecay`. -/
lemma blockDecay_def (α : ℝ) (L_b : ℕ) : blockDecay α L_b = α ^ L_b := rfl

/-- Positivity of `blockDecay` for `0 < α`. -/
theorem blockDecay_pos {α : ℝ} (hα : 0 < α) (L_b : ℕ) : 0 < blockDecay α L_b :=
  pow_pos hα L_b

/-- Strict contraction `blockDecay α L_b < 1` for `α ∈ (0, 1)` and `1 ≤ L_b`. -/
theorem blockDecay_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {L_b : ℕ} (hL : 1 ≤ L_b) :
    blockDecay α L_b < 1 :=
  pow_lt_one₀ hα0.le hα1 (by omega)

/-- Block-tree cost scaling $a = 2(1 + D^R) / (1 - \alpha)$. -/
noncomputable def blockCostScale (α : ℝ) (D R : ℕ) : ℝ :=
  2 * (1 + (D : ℝ) ^ R) / (1 - α)

/-- Definitional equation for `blockCostScale`. -/
lemma blockCostScale_def (α : ℝ) (D R : ℕ) :
    blockCostScale α D R = 2 * (1 + (D : ℝ) ^ R) / (1 - α) := by rfl

/-- Positivity of `blockCostScale` for `α < 1`. -/
theorem blockCostScale_pos {α : ℝ} (hα1 : α < 1) (D R : ℕ) : 0 < blockCostScale α D R := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [blockCostScale]; positivity

/-- Probability measure on marked block trees `(ω, mark)` with offspring law `μ_Z` and
independent `Bernoulli(δ)` node marks. -/
@[expose] noncomputable def markedBlockTreeMeasure (μ_Z : Measure ℕ) (δ : unitInterval) :
    Measure ((List ℕ → ℕ) × (List ℕ → Bool)) :=
  (gwTreeMeasure μ_Z).prod (Measure.infinitePi (fun _ : List ℕ ↦ bernoulliMeasure true false δ))

/-- Product of `gwTreeMeasure μ_Z` and i.i.d. `Bernoulli(δ)` marks is a probability measure. -/
instance instIsProbabilityMeasureMarkedBlockTreeMeasure (μ_Z : Measure ℕ)
    [IsProbabilityMeasure μ_Z] (δ : unitInterval) :
    IsProbabilityMeasure (markedBlockTreeMeasure μ_Z δ) := by
  rw [markedBlockTreeMeasure]; infer_instance

/-- Definitional equation for `markedBlockTreeMeasure`. -/
lemma markedBlockTreeMeasure_def (μ_Z : Measure ℕ) (δ : unitInterval) :
    markedBlockTreeMeasure μ_Z δ =
      (gwTreeMeasure μ_Z).prod
        (Measure.infinitePi (fun _ : List ℕ ↦ bernoulliMeasure true false δ)) :=
  rfl

/-- Tree graph distance between two Ulam–Harris words $u, v \in \mathrm{List}\;\mathbb{N}$. -/
def ulamHarrisTreeDist (u v : List ℕ) : ℕ :=
  u.length + v.length - 2 * List.commonPrefixLength u v

/-- Definitional equation for `ulamHarrisTreeDist`. -/
lemma ulamHarrisTreeDist_def (u v : List ℕ) :
    ulamHarrisTreeDist u v = u.length + v.length - 2 * List.commonPrefixLength u v := by rfl

/-- Bad-block indicator: a block `u` is bad if it lies within distance $\le 2$ of an external
marked parent (`extraParent = true ∧ u.length ≤ 1`) or within distance $\le 2$ of an alive
marked block `v`. -/
def blockIsBad (ω : List ℕ → ℕ) (mark : List ℕ → Bool) (extraParent : Bool) (u : List ℕ) : Bool :=
  (extraParent && decide (u.length ≤ 1)) ||
    decide (((ulamHarrisBallFinset ω (u.length + 2)).filter
      (fun v ↦ mark v && decide (ulamHarrisTreeDist u v ≤ 2))).Nonempty)

/-- Equivalence of `blockIsBad` with the existential tree-distance condition. -/
theorem blockIsBad_eq_true_iff (ω : List ℕ → ℕ) (mark : List ℕ → Bool)
    (extraParent : Bool) (u : List ℕ) :
    blockIsBad ω mark extraParent u = true ↔
      (extraParent = true ∧ u.length ≤ 1) ∨
        ∃ v : List ℕ, ulamHarrisAlive ω v = true ∧ mark v = true ∧ ulamHarrisTreeDist u v ≤ 2 := by
  simp only [blockIsBad, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [Finset.Nonempty, Finset.mem_filter, mem_ulamHarrisBallFinset]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨v, ⟨_, hv⟩, hm, hd⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, hv, hm, hd⟩
  · rintro (h | ⟨v, hv, hm, hd⟩)
    · exact Or.inl h
    · have hc := List.commonPrefixLength_le_length_left u v
      have hcv := List.commonPrefixLength_le_length_right u v
      rw [ulamHarrisTreeDist] at hd
      exact Or.inr ⟨v, ⟨by omega, hv⟩, hm, hd⟩

/-- Finite-depth block-tree message passing recursion `blockTreeMsgCut` at node `u` through
horizon `h`, with cost `blockCostScale α D R * (1 + ω u)` and good rule `β max` / bad rule sum. -/
@[expose] noncomputable def blockTreeMsgCut (α : ℝ) (D R L_b : ℕ) (ω : List ℕ → ℕ)
    (mark : List ℕ → Bool) (extraParent : Bool) : ℕ → List ℕ → ℝ
  | 0, _ => 0
  | h + 1, u =>
    blockCostScale α D R * (1 + (ω u : ℝ)) +
      if blockIsBad ω mark extraParent u then
        ∑ i ∈ Finset.range (ω u), blockTreeMsgCut α D R L_b ω mark extraParent h (u ++ [i])
      else
        blockDecay α L_b * (Finset.range (ω u)).fold max 0
          (fun i ↦ blockTreeMsgCut α D R L_b ω mark extraParent h (u ++ [i]))

/-- Zero-horizon value of `blockTreeMsgCut`. -/
@[simp]
lemma blockTreeMsgCut_zero (α : ℝ) (D R L_b : ℕ) (ω : List ℕ → ℕ) (mark : List ℕ → Bool)
    (extraParent : Bool) (u : List ℕ) :
    blockTreeMsgCut α D R L_b ω mark extraParent 0 u = 0 := rfl

/-- Step equation for `blockTreeMsgCut` at horizon `h + 1`. -/
lemma blockTreeMsgCut_succ (α : ℝ) (D R L_b : ℕ) (ω : List ℕ → ℕ) (mark : List ℕ → Bool)
    (extraParent : Bool) (h : ℕ) (u : List ℕ) :
    blockTreeMsgCut α D R L_b ω mark extraParent (h + 1) u =
      blockCostScale α D R * (1 + (ω u : ℝ)) +
        if blockIsBad ω mark extraParent u then
          ∑ i ∈ Finset.range (ω u), blockTreeMsgCut α D R L_b ω mark extraParent h (u ++ [i])
        else
          blockDecay α L_b * (Finset.range (ω u)).fold max 0
            (fun i ↦ blockTreeMsgCut α D R L_b ω mark extraParent h (u ++ [i])) := rfl

/-- Finite-depth root message $X_h$ on the block tree (`extraParent = false`). -/
@[expose] noncomputable def blockTreeMsgCutX (α : ℝ) (D R L_b h : ℕ)
    (ω : List ℕ → ℕ) (mark : List ℕ → Bool) : ℝ :=
  blockTreeMsgCut α D R L_b ω mark false h []

/-- Definitional equation for `blockTreeMsgCutX`. -/
lemma blockTreeMsgCutX_def (α : ℝ) (D R L_b h : ℕ) (ω : List ℕ → ℕ) (mark : List ℕ → Bool) :
    blockTreeMsgCutX α D R L_b h ω mark = blockTreeMsgCut α D R L_b ω mark false h [] := rfl

/-- Finite-depth root message $Y_h$ on the block tree with an extra marked parent. -/
@[expose] noncomputable def blockTreeMsgCutY (α : ℝ) (D R L_b h : ℕ)
    (ω : List ℕ → ℕ) (mark : List ℕ → Bool) : ℝ :=
  blockTreeMsgCut α D R L_b ω mark true h []

/-- Definitional equation for `blockTreeMsgCutY`. -/
lemma blockTreeMsgCutY_def (α : ℝ) (D R L_b h : ℕ) (ω : List ℕ → ℕ) (mark : List ℕ → Bool) :
    blockTreeMsgCutY α D R L_b h ω mark = blockTreeMsgCut α D R L_b ω mark true h [] := rfl

/-- Infinite-horizon block-tree root message $\mathsf{X}^{\mathrm{block}}$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def blockTreeMsgX (α : ℝ) (D R L_b : ℕ)
    (ω : List ℕ → ℕ) (mark : List ℕ → Bool) : ℝ≥0∞ :=
  ⨆ h : ℕ, ENNReal.ofReal (blockTreeMsgCutX α D R L_b h ω mark)

/-- Definitional equation for `blockTreeMsgX`. -/
lemma blockTreeMsgX_def (α : ℝ) (D R L_b : ℕ) (ω : List ℕ → ℕ) (mark : List ℕ → Bool) :
    blockTreeMsgX α D R L_b ω mark =
      ⨆ h : ℕ, ENNReal.ofReal (blockTreeMsgCutX α D R L_b h ω mark) := by rfl

/-- Infinite-horizon block-tree root message $\mathsf{Y}^{\mathrm{block}}$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def blockTreeMsgY (α : ℝ) (D R L_b : ℕ)
    (ω : List ℕ → ℕ) (mark : List ℕ → Bool) : ℝ≥0∞ :=
  ⨆ h : ℕ, ENNReal.ofReal (blockTreeMsgCutY α D R L_b h ω mark)

/-- Definitional equation for `blockTreeMsgY`. -/
lemma blockTreeMsgY_def (α : ℝ) (D R L_b : ℕ) (ω : List ℕ → ℕ) (mark : List ℕ → Bool) :
    blockTreeMsgY α D R L_b ω mark =
      ⨆ h : ℕ, ENNReal.ofReal (blockTreeMsgCutY α D R L_b h ω mark) := by rfl

/-- Nonnegativity of `blockTreeMsgCut` for `0 ≤ α < 1`. -/
theorem blockTreeMsgCut_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b : ℕ)
    (ω : List ℕ → ℕ) (mark : List ℕ → Bool) (extraParent : Bool) :
    ∀ (h : ℕ) (u : List ℕ), 0 ≤ blockTreeMsgCut α D R L_b ω mark extraParent h u
  | 0, _ => le_rfl
  | h + 1, u => by
    rw [blockTreeMsgCut]
    have ha : 0 ≤ blockCostScale α D R := (blockCostScale_pos hα1 D R).le
    have hβ : 0 ≤ blockDecay α L_b := pow_nonneg hα0 L_b
    split_ifs
    · exact add_nonneg (mul_nonneg ha (by positivity)) (Finset.sum_nonneg fun i _ ↦
        blockTreeMsgCut_nonneg hα0 hα1 D R L_b ω mark extraParent h _)
    · exact add_nonneg (mul_nonneg ha (by positivity))
        (mul_nonneg hβ ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)))

/-- Monotonicity of `blockTreeMsgCut` in the finite truncation horizon `h`. -/
theorem blockTreeMsgCut_mono {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b : ℕ)
    (ω : List ℕ → ℕ) (mark : List ℕ → Bool) (extraParent : Bool) :
    ∀ {h₁ h₂ : ℕ}, h₁ ≤ h₂ → ∀ (u : List ℕ),
      blockTreeMsgCut α D R L_b ω mark extraParent h₁ u ≤
        blockTreeMsgCut α D R L_b ω mark extraParent h₂ u
  | 0, h₂, _, u => by
    simpa [blockTreeMsgCut] using blockTreeMsgCut_nonneg hα0 hα1 D R L_b ω mark extraParent h₂ u
  | _ + 1, 0, h12, _ => by omega
  | h₁ + 1, h₂ + 1, h12, u => by
    have ih := fun v ↦
      blockTreeMsgCut_mono hα0 hα1 D R L_b ω mark extraParent (Nat.succ_le_succ_iff.mp h12) v
    simp only [blockTreeMsgCut]
    have hβ : 0 ≤ blockDecay α L_b := pow_nonneg hα0 L_b
    split_ifs
    · exact add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ih (u ++ [i]))
    · exact add_le_add le_rfl <| mul_le_mul_of_nonneg_left ((Finset.fold_max_le _).mpr
        ⟨(Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl), fun i hi ↦ (ih (u ++ [i])).trans
          ((Finset.le_fold_max _).mpr (Or.inr ⟨i, hi, le_rfl⟩))⟩) hβ

end BlockTreeMessages

end Papers.arxiv_2610_25391
