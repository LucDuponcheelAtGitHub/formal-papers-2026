module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.CDF
public import Papers.arxiv_2609_26162.GraphConnectivity
public import Papers.arxiv_2609_26162.SpatialGeometry

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_26162.Distributions
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Cdf

/-!
# Spatial Minimum Spanning Trees on the Unit Square
Formalization of Theorem 2.6 (`thm_spat_mst`, lines 476–488) and Section 10 (lines 1909–2013) of
Ghurumuruhan Ganesan, *"Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights"* (`arXiv:2609.26162v1`).

## Formalization notes
In `arXiv:2609.26162v1`, Theorem 2.6 (lines 476–488) omits the homogeneous supercritical
hypothesis $p(u, v) = p \ge M (\log n)/n$ ($0 < p < 1$) used throughout Section 10
(lines 1910, 1949, 1957, 2012); `thm_spat_mst_subcritical_counterexample` proves necessity.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal
open Real (sqrt log exp rpow rpow_nonneg rpow_le_rpow rpow_pos_of_pos)
open Finset (mem_filter mem_image mem_powersetCard card_univ sum_const sum_le_sum)
open ENNReal (ofReal toReal toReal_mono ofReal_ne_top ofReal_le_ofReal)
open Measure (prod_apply prod_prod map_apply)
open Metric (closedBall mem_closedBall isClosed_closedBall)

local notation "Pt" => EuclideanSpace ℝ (Fin 2)
local notation "sFac" => spatialMstFactor
local notation:max "homGM(" μX ", " μW ", " n ", " p ")" =>
  graphMeasure μX μW (fun _ : Edge n ↦ p)
local notation:max "Cfg " n:max => GraphConfig n (EuclideanSpace ℝ (Fin 2))
local notation "rGraph" => randomGraph
local notation "vMark" => vertexMark
local notation "gCell" => gridCell
local notation "eState" => edgeState
local notation "eWt" => edgeWeight
local notation "uSq" => unitSquare
private alias mul_le_right := mul_le_mul_of_nonneg_right
private alias mul_le_left := mul_le_mul_of_nonneg_left
private alias div_le_right := div_le_div_of_nonneg_right
private alias isProb_gm := isProbabilityMeasure_graphMeasure

private lemma mReal_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A B : Set Ω} (h : A ⊆ B) : P.real A ≤ P.real B := measureReal_mono h (measure_ne_top P B)

private lemma mReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A B : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ B) : P.real A ≤ P.real B :=
  toReal_mono (measure_ne_top P B) (measure_mono_ae h)

private lemma isProb_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → α} (hg : Measurable g) : IsProbabilityMeasure (P.map g) :=
  ⟨by rw [map_apply hg .univ, preimage_univ, measure_univ]⟩

private lemma sFac_symm (α : ℝ) (x y : Pt) : sFac α x y = sFac α y x := by
  rw [spatialMstFactor_def, spatialMstFactor_def, dist_comm]

private lemma sFac_nn (α : ℝ) (x y : Pt) : 0 ≤ sFac α x y :=
  spatialMstFactor_def α x y ▸ rpow_nonneg (div_nonneg dist_nonneg (Real.sqrt_nonneg 2)) α

private lemma sFac_le_one {α : ℝ} (hα : 0 ≤ α) {x y : Pt} (hx : x ∈ uSq) (hy : y ∈ uSq) :
    sFac α x y ≤ 1 :=
  spatialMstFactor_def α x y ▸ Real.rpow_le_one (div_nonneg dist_nonneg (Real.sqrt_nonneg 2))
    ((div_le_one (Real.sqrt_pos.mpr two_pos)).mpr (dist_le_sqrt_two_of_mem_unitSquare hx hy)) hα

private lemma m_sFac (α : ℝ) : Measurable (uncurry (sFac α)) :=
  (show uncurry (sFac α) = fun p : Pt × Pt ↦ (dist p.1 p.2 / sqrt 2) ^ α from
    (by ext ⟨x, y⟩; exact spatialMstFactor_def α x y)) ▸
    (continuous_dist.measurable.div_const (sqrt 2)).pow_const α

@[simp] private lemma mem_conn0 {n : ℕ} {S : Type} (ω : GraphConfig n S) :
    ω ∈ eventConn (∅ : Finset (Fin n)) ↔ (rGraph ω).Connected := by
  rw [eventConn_def, mem_ofPred_eq, graphRemove_def]; exact SimpleGraph.Iso.connected_iff
    ⟨⟨Subtype.val, fun v ↦ ⟨v, Finset.notMem_empty v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private lemma mst_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) {c : Sym2 V → ℝ}
    (hc1 : ∀ e, c e ≤ 1) : minSpanningTreeCost G c ≤ (Fintype.card V : ℝ) := by
  by_cases hV : IsEmpty V
  · rw [minSpanningTreeCost_def, largestCompTreeCosts_eq_empty_of_isEmpty, Real.sInf_empty]
    exact Nat.cast_nonneg _
  · classical
    have : Nonempty V := not_isEmpty_iff.mp hV
    obtain ⟨C, T, _, _, hT, hsum⟩ :=
      mem_largestCompTreeCosts_iff.mp (minSpanningTreeCost_mem_largestCompTreeCosts G c)
    have hcard : T.edgeFinset.card ≤ Fintype.card V := by
      have := hT.card_edgeFinset
      have := Fintype.card_le_of_injective (α := C.supp) Subtype.val Subtype.val_injective; omega
    exact hsum ▸ (sum_le_sum fun e _ ↦ hc1 (Sym2.map Subtype.val e)).trans
      (by simpa using (Nat.cast_le (α := ℝ)).mpr hcard)

private lemma compl_Ioc_0 {μW : Measure ℝ} (hW0 : μW (Iic 0) = 0) (hW1 : μW (Ioi 1) = 0) :
    μW (Ioc (0 : ℝ) 1)ᶜ = 0 :=
  (congrArg μW (by ext y; rcases le_or_gt y 0 with h | h <;> simp [h, not_lt])).trans
    (measure_union_null hW0 hW1)

section SpatialHelpers

variable {μX : Measure Pt} [IsProbabilityMeasure μX] {f : Pt → ℝ} {ε₁ ε₂ : ℝ}
  {μW : Measure ℝ} [IsProbabilityMeasure μW]

private lemma ae_good {n : ℕ} (hμ : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (hW0 : μW (Iic 0) = 0) (hW1 : μW (Ioi 1) = 0) {pEdge : Edge n → ℝ}
    (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) : ∀ᵐ ω ∂graphMeasure μX μW pEdge,
      (∀ v : Fin n, vMark ω v ∈ uSq) ∧ ∀ e : Edge n, eWt ω e ∈ Ioc (0 : ℝ) 1 := by
  have hm {α : Type} [MeasurableSpace α] {g : Cfg n → α} (hg : Measurable g) {ν : Measure α}
      (hl : HasLaw g ν (graphMeasure μX μW pEdge)) {s : Set α} (hs : MeasurableSet s)
      (h0 : ν sᶜ = 0) : ∀ᵐ ω ∂graphMeasure μX μW pEdge, g ω ∈ s :=
    ae_iff.mpr <| (map_apply hg hs.compl).symm.trans (hl.map_eq ▸ h0)
  exact (eventually_all.mpr fun v ↦ hm (measurable_vertexMark v) (hasLaw_vertexMark μX μW hp v)
    unitSquare_measurableSet (measure_compl_unitSquare_eq_zero hμ)).and (eventually_all.mpr
    fun e ↦ hm (measurable_edgeWeight e) (hasLaw_edgeWeight μX μW hp e) measurableSet_Ioc
      (compl_Ioc_0 hW0 hW1))

private lemma mst_ae_bds {n : ℕ} (hμ : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (hW0 : μW (Iic 0) = 0) (hW1 : μW (Ioi 1) = 0) {α : ℝ} (hα : 0 ≤ α) {pEdge : Edge n → ℝ}
    (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) : ∀ᵐ ω ∂graphMeasure μX μW pEdge,
      0 ≤ mstCost (sFac α) ω ∧ mstCost (sFac α) ω ≤ (n : ℝ) := by
  filter_upwards [ae_good hμ hW0 hW1 hp] with ω ⟨hX, hW⟩
  refine ⟨mstCost_nonneg (sFac_nn α) fun e ↦ (hW e).1.le, ?_⟩; rw [mstCost_def]
  refine (mst_le_card (rGraph ω) fun e ↦ ?_).trans_eq (by simp)
  induction e using Sym2.ind with | _ u v =>
    by_cases h : u = v; · subst h; simp
    rw [edgeCostFn_mk (sFac_symm α) ω h]; exact (mul_le_of_le_one_right
      (sFac_nn α _ _) (hW _).2).trans (sFac_le_one hα (hX u) (hX v))

private lemma int_mst {n : ℕ} (hμ : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (hW0 : μW (Iic 0) = 0) (hW1 : μW (Ioi 1) = 0) {α : ℝ} (hα : 0 ≤ α) {pEdge : Edge n → ℝ}
    (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) :
    Integrable (mstCost (sFac α)) (graphMeasure μX μW pEdge) := by
  have := isProb_gm μX μW hp
  refine (integrable_const (n : ℝ)).mono' (measurable_mstCost (m_sFac α)).aestronglyMeasurable ?_
  filter_upwards [mst_ae_bds hμ hW0 hW1 hα hp] with ω ⟨h0, hn⟩
  rwa [Real.norm_of_nonneg h0]

private lemma pt_cdf_le (hμ : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (hW0 : μW (Iic 0) = 0) (hW1 : μW (Ioi 1) = 0) {α : ℝ} (hα : 0 < α)
    (hsum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (2 / α) * cdf μW (1 / (k + 1 : ℝ))) :
    ∃ C_pt ≥ 1, ∀ (x₀ : Pt), ∀ t ∈ Ioo (0 : ℝ) 1,
      (μX.prod μW).real {yw | sFac α x₀ yw.1 * yw.2 ≤ t} ≤ C_pt * t ^ (2 / α) := by
  let Q := μX.prod μW; let r := sFac α
  rcases (hasBoundedUnitSquareDensity_iff μX f ε₁ ε₂).mp hμ with ⟨hε₁, hε₁₂, _, _, _⟩
  have hε₂ : 0 ≤ ε₂ := hε₁.le.trans hε₁₂
  let wt (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) ^ (2 / α) * μW.real (Iic (1 / (k + 1 : ℝ)))
  have hsum' : Summable wt := hsum.congr fun k ↦ (by dsimp [wt]; rw [cdf_eq_real])
  let C₀ := 2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (2 / α) * ∑' k : ℕ, wt k
  refine ⟨max C₀ 1, le_max_right _ _, fun x₀ t ⟨ht0, _⟩ ↦ ?_⟩
  have hae_w : ∀ᵐ yw ∂Q, yw.2 ∈ Ioc (0 : ℝ) 1 := by
    rw [ae_iff]; convert (show Q (univ ×ˢ (Ioc (0 : ℝ) 1)ᶜ) = 0 from
      (by rw [prod_prod, compl_Ioc_0 hW0 hW1, mul_zero])) using 2; ext; simp
  let E (k : ℕ) : Set (Pt × ℝ) := closedBall x₀
    (sqrt 2 * (2 * ((k + 1 : ℕ) : ℝ) * t) ^ (1 / α)) ×ˢ Iic (1 / (k + 1 : ℝ))
  have hae_sub : ∀ᵐ yw ∂Q, yw ∈ {yw | r x₀ yw.1 * yw.2 ≤ t} → yw ∈ ⋃ k : ℕ, E k := by
    filter_upwards [hae_w] with yw ⟨hw0, hw1⟩ hle; set k := Nat.floor (1 / yw.2) - 1
    have hk1 : k + 1 = Nat.floor (1 / yw.2) :=
      Nat.sub_add_cancel (Nat.le_floor (by simpa using (one_le_div hw0).mpr hw1))
    have hhi : 1 / yw.2 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
      have := (Nat.lt_floor_add_one (1 / yw.2)).le; rw [← hk1] at this
      push_cast at this ⊢; linarith
    refine mem_iUnion.mpr ⟨k, ?_, (le_div_iff₀ (by positivity)).mpr (by
      rw [mul_comm]; exact (le_div_iff₀ hw0).mp (by
        have := hk1 ▸ Nat.floor_le (by positivity : 0 ≤ 1 / yw.2); push_cast at this; exact this))⟩
    have h1 : r x₀ yw.1 ≤ 2 * ((k + 1 : ℕ) : ℝ) * t :=
      (le_mul_of_one_le_right (sFac_nn α _ _) ((div_le_iff₀ hw0).mp hhi)).trans
        ((by ring : _ = 2 * ((k + 1 : ℕ) : ℝ) * (r x₀ yw.1 * yw.2)).trans_le
          (mul_le_left hle (by positivity)))
    dsimp only [r] at h1; rw [spatialMstFactor_def] at h1
    have hpow := rpow_le_rpow
      (rpow_nonneg (div_nonneg dist_nonneg (Real.sqrt_nonneg 2)) _) h1
      (by positivity : 0 ≤ 1 / α)
    rw [← Real.rpow_mul (div_nonneg dist_nonneg (Real.sqrt_nonneg 2)), mul_one_div_cancel hα.ne',
      Real.rpow_one, div_le_iff₀ (Real.sqrt_pos.mpr two_pos), mul_comm, dist_comm] at hpow
    exact mem_closedBall.mpr hpow
  let c : ℝ := 2 * (ε₂ * Real.pi) * (2 : ℝ) ^ (2 / α) * t ^ (2 / α); let g (k : ℕ) := c * wt k
  have hg0 (k : ℕ) : 0 ≤ g k := (by dsimp [g, c, wt]; positivity)
  have hterm (k : ℕ) : Q.real (E k) ≤ g k := by
    dsimp only [E, g, wt]; rw [measureReal_prod_prod]
    have hball : μX.real (closedBall x₀
        (sqrt 2 * (2 * ((k + 1 : ℕ) : ℝ) * t) ^ (1 / α))) ≤ c * ((k + 1 : ℕ) : ℝ) ^ (2 / α) :=
      ((measureReal_le_of_hasBoundedUnitSquareDensity hμ isClosed_closedBall.measurableSet)
        |>.trans (mul_le_left (volume_closedBall_inter_unitSquare_le x₀ (by positivity)) hε₂))
        |>.trans_eq <| by
        dsimp only [c]; rw [mul_pow, Real.sq_sqrt two_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity), show (1 / α) * (2 : ℕ) = 2 / α from (by push_cast; ring),
          Real.mul_rpow (by positivity) ht0.le, Real.mul_rpow two_pos.le (by positivity)]; ring
    exact (mul_le_right hball (by positivity)).trans_eq (by rw [← mul_assoc])
  have hunion : Q (⋃ k : ℕ, E k) ≤ ofReal (∑' k : ℕ, g k) :=
    (ENNReal.ofReal_tsum_of_nonneg hg0 (hsum'.mul_left c)).symm ▸ (measure_iUnion_le E).trans
      (tsum_le_tsum fun k ↦ ENNReal.ofReal_toReal (measure_ne_top Q (E k)) ▸
        ofReal_le_ofReal (hterm k))
  refine ((mReal_mono_ae hae_sub).trans ((toReal_mono ofReal_ne_top hunion).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hg0)))).trans ?_
  rw [tsum_mul_left]; exact (show c * _ = C₀ * t ^ (2 / α) from (by dsimp [c, C₀]; ring)).trans_le
    (mul_le_right (le_max_left _ _) (rpow_nonneg ht0.le _))

private def IsAcyclicOn {n : ℕ} (S : Finset (Fin n)) (π : Fin n → Fin n) : Prop :=
  ∃ len : Fin n → ℕ, ∀ u ∈ S, len (π u) < len u

private lemma ex_peel {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {c : Sym2 (Fin n) → ℝ} (hc : ∀ e, 0 ≤ c e) {t : ℝ} (ht : 0 < t)
    (hlt : minSpanningTreeCost G c < ((n : ℝ) / 3) * t) :
    ∃ (S : Finset (Fin n)) (π : Fin n → Fin n),
      IsAcyclicOn S π ∧ S.card = (n + 1) / 2 ∧ ∀ u ∈ S, G.Adj u (π u) ∧ c s(u, π u) ≤ t := by
  classical
  obtain ⟨T, hTG, hT, hTcost⟩ := exists_isTree_edgeCost_eq_minSpanningTreeCost hG c
  let r₀ : Fin n := ⟨0, by omega⟩; choose p hp huniq using fun v ↦ hT.existsUnique_path v r₀
  let len (v : Fin n) := (p v).length; let par (v : Fin n) := if v = r₀ then r₀ else (p v).snd
  have hpar (v : Fin n) (hv : v ≠ r₀) : T.Adj v (par v) ∧ len (par v) + 1 = len v := by
    have hnil := SimpleGraph.Walk.not_nil_of_ne (p := p v) hv
    have hpeq : par v = (p v).snd := (by simp [par, hv])
    exact ⟨hpeq ▸ (p v).adj_snd hnil, by
      dsimp [len]; rw [hpeq, ← huniq ((p v).snd) (p v).tail (hp v).tail]
      exact (p v).length_tail_add_one hnil⟩
  let V₀ := Finset.univ.erase r₀
  have hinj : InjOn (fun v : Fin n ↦ s(v, par v)) V₀ := fun u hu w hw heq ↦
    Or.elim (Sym2.eq_iff.mp heq) (fun h ↦ h.1) fun ⟨h1, h2⟩ ↦
      (by have := (hpar u (Finset.ne_of_mem_erase hu)).2
          have := (hpar w (Finset.ne_of_mem_erase hw)).2; rw [h1, h2] at *; omega)
  let U_low := V₀.filter fun v ↦ c s(v, par v) ≤ t; let U_hi := V₀ \ U_low
  have hpart : U_hi.card + U_low.card = n - 1 :=
    (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ V₀)).trans
      (by simp [V₀, Finset.card_erase_of_mem])
  have hk_le : (n + 1) / 2 ≤ U_low.card := by
    by_contra! hsmall
    have hhi_ge : (n : ℝ) / 3 ≤ (U_hi.card : ℝ) := by
      have : (n : ℝ) ≤ 3 * (U_hi.card : ℝ) := (by exact_mod_cast (by omega : n ≤ 3 * U_hi.card))
      linarith
    have himg : U_hi.image (fun v ↦ s(v, par v)) ⊆ T.edgeFinset := fun e he ↦ by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      exact SimpleGraph.mem_edgeFinset.mpr
        (hpar v (Finset.ne_of_mem_erase (Finset.sdiff_subset hv))).1
    linarith [hTcost, (mul_le_right hhi_ge ht.le).trans <|
      (by simp : _ = ∑ _v ∈ U_hi, t).trans_le <|
      (sum_le_sum fun v hv ↦ le_of_lt (not_le.mp fun hle ↦ (Finset.mem_sdiff.mp hv).2
        (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hle⟩))).trans <|
      (Finset.sum_image (hinj.mono Finset.sdiff_subset)).symm.trans_le
        ((Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ hc _).trans_eq
          (edgeCost_def T c).symm)]
  obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq hk_le
  have hnr (u) (hu : u ∈ S) : u ≠ r₀ := Finset.ne_of_mem_erase (Finset.filter_subset _ _ (hSU hu))
  exact ⟨S, par, ⟨len, fun u hu ↦ (by have := (hpar u (hnr u hu)).2; omega)⟩, hScard,
    fun u hu ↦ ⟨hTG (hpar u (hnr u hu)).1, (mem_filter.mp (hSU hu)).2⟩⟩

private def slPeel (α t : ℝ) (x₀ : Pt) : Set (Pt × (Bool × ℝ)) :=
  {q | q.2.1 = true ∧ sFac α q.1 x₀ * q.2.2 ≤ t}

private lemma m_peel3 (α t : ℝ) :
    MeasurableSet {q : (Pt × (Bool × ℝ)) × Pt | q.1 ∈ slPeel α t q.2} :=
  ((MeasurableSet.of_discrete (s := ({true} : Set Bool))).preimage
    (measurable_fst.comp (measurable_snd.comp measurable_fst))).inter (measurableSet_Iic.preimage
    (((m_sFac α).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (measurable_snd.comp (measurable_snd.comp measurable_fst))))

private def peelAtom {n : ℕ} (α t : ℝ) (u v : Fin n) : Set (Cfg n) :=
  if h : u ≠ v then {ω | (vMark ω u, (eState ω (mkEdge u v h), eWt ω (mkEdge u v h))) ∈
    slPeel α t (vMark ω v)} else ∅

private def peelEv {n : ℕ} (α t : ℝ) (S : Finset (Fin n)) (π : Fin n → Fin n) : Set (Cfg n) :=
  ⋂ w ∈ S, peelAtom α t w (π w)

private lemma m_peelEv {n : ℕ} (α t : ℝ) (S : Finset (Fin n)) (π : Fin n → Fin n) :
    MeasurableSet (peelEv α t S π) :=
  Finset.measurableSet_biInter S fun w _ ↦ if h : w ≠ π w then
    (by simp only [peelAtom, ne_eq, h, not_false_eq_true, ↓reduceDIte]
        exact (m_peel3 α t).preimage (((measurable_vertexMark w).prodMk
          ((measurable_edgeState _).prodMk (measurable_edgeWeight _))).prodMk
          (measurable_vertexMark (π w))))
  else (by simp [peelAtom, h])

omit [IsProbabilityMeasure μX] in
private lemma slPeel_le {p α t C_pt : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hpt : ∀ x₀, (μX.prod μW).real {yw | sFac α x₀ yw.1 * yw.2 ≤ t} ≤ C_pt * t ^ (2 / α))
    (x₀ : Pt) : MeasurableSet (slPeel α t x₀) ∧ (μX.prod
      ((bernoulliBoolMeasure p).prod μW)).real (slPeel α t x₀) ≤ p * C_pt * t ^ (2 / α) := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hp
  have hA : MeasurableSet (slPeel α t x₀) :=
    (m_peel3 α t).preimage (measurable_id.prodMk measurable_const)
  have hB : MeasurableSet {yw : Pt × ℝ | sFac α x₀ yw.1 * yw.2 ≤ t} :=
    measurableSet_Iic.preimage (((m_sFac α).comp (measurable_const.prodMk measurable_fst)).mul
      measurable_snd)
  refine ⟨hA, ?_⟩
  have hprod : (μX.prod ((bernoulliBoolMeasure p).prod μW)) (slPeel α t x₀) =
      ofReal p * (μX.prod μW) {yw | sFac α x₀ yw.1 * yw.2 ≤ t} := by
    rw [prod_apply hA, prod_apply hB, ← lintegral_const_mul _ (measurable_measure_prodMk_left hB)]
    refine lintegral_congr fun y ↦ ?_
    rw [show Prod.mk y ⁻¹' slPeel α t x₀ = ({true} : Set Bool) ×ˢ {w : ℝ | sFac α x₀ y * w ≤ t}
      from (by ext ⟨b, w⟩; simp [slPeel, sFac_symm]), prod_prod,
      bernoulliBoolMeasure_singleton_true]; rfl
  rw [measureReal_def, hprod, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.1, ← measureReal_def]
  exact (mul_le_left (hpt x₀) hp.1).trans_eq (by ring)

private lemma peelEv_le {n : ℕ} {p α t C_pt : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hC_pt : 0 ≤ C_pt)
    (ht0 : 0 ≤ t)
    (hpt : ∀ x₀, (μX.prod μW).real {yw | sFac α x₀ yw.1 * yw.2 ≤ t} ≤ C_pt * t ^ (2 / α))
    (π : Fin n → Fin n) : ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m → IsAcyclicOn S π →
      homGM(μX, μW, n, p).real (peelEv α t S π) ≤ (p * C_pt * t ^ (2 / α)) ^ m
  | 0, S, hm, _ => by
      have := isProb_gm μX μW (fun _ : Edge n ↦ hp)
      rw [Finset.card_eq_zero.mp hm]; simp [peelEv]
  | m + 1, S, hm, ⟨len, hlen⟩ => by
      classical
      have := isProbabilityMeasure_graphCoordMeasure μX μW (fun _ : Edge n ↦ hp)
      have := isProb_gm μX μW (fun _ : Edge n ↦ hp)
      obtain ⟨v, hvS, hv_max⟩ := Finset.exists_max_image S len (Finset.card_pos.mp (by omega))
      let S₀ := S.erase v; have hins : insert v S₀ = S := Finset.insert_erase hvS
      have hne : v ≠ π v := fun h ↦ (by have := hlen v hvS; rw [← h] at this; omega)
      have hnot (w) (hw : w ∈ S₀) : π w ≠ v := fun heq ↦ by
        have := hlen w (Finset.mem_of_mem_erase hw)
        have := hv_max w (Finset.mem_of_mem_erase hw); rw [heq] at *; omega
      have ih := peelEv_le hp hC_pt ht0 hpt π m S₀
        (by rw [Finset.card_erase_of_mem hvS]; omega)
        ⟨len, fun w hw ↦ hlen w (Finset.mem_of_mem_erase hw)⟩
      let coord := graphCoordMeasure μX μW (fun _ : Edge n ↦ p); let e₀ := mkEdge v (π v) hne
      let f_ind := (peelEv α t S π).indicator (1 : Cfg n → ℝ)
      let g₀ := (peelEv α t S₀ π).indicator (1 : Cfg n → ℝ)
      have hf_int : Integrable f_ind (Measure.pi coord) :=
        (integrable_const (1 : ℝ)).indicator (m_peelEv α t S π)
      have hg₀_int : Integrable g₀ (Measure.pi coord) :=
        (integrable_const (1 : ℝ)).indicator (m_peelEv α t S₀ π)
      let upd (ω : Cfg n) (q : GraphFiber Pt n (.inl v) × GraphFiber Pt n (.inr e₀)) :=
        update (update ω (Sum.inl v) q.1) (Sum.inr e₀) q.2
      let toPt (q : GraphFiber Pt n (.inl v) × GraphFiber Pt n (.inr e₀)) : Pt × (Bool × ℝ) := q
      have hsplit (ω q) : f_ind (upd ω q) =
          g₀ ω * (slPeel α t (vMark ω (π v))).indicator (1 : Pt × (Bool × ℝ) → ℝ) (toPt q) := by
        let ω' := upd ω q
        have hmne (u) (huv : u ≠ v) : vMark ω' u = vMark ω u :=
          (by rw [vertexMark_def, vertexMark_def]; simp [ω', upd, huv]; rfl)
        have hins_iff : ω' ∈ peelEv α t S π ↔
            ω ∈ peelEv α t S₀ π ∧ toPt q ∈ slPeel α t (vMark ω (π v)) := by
          rw [← hins]; simp only [peelEv, mem_iInter, Finset.mem_insert, forall_eq_or_imp]
          refine and_comm.trans (and_congr (forall₂_congr fun w hw ↦ ?_) ?_)
          · have hwv : w ≠ v := ne_of_mem_of_not_mem hw (Finset.notMem_erase v S)
            have hw_ne : w ≠ π w := fun h ↦
              (by have := hlen w (Finset.mem_of_mem_erase hw); rw [← h] at this; omega)
            have he_ne : mkEdge w (π w) hw_ne ≠ e₀ := fun heq ↦
              Or.elim ((mkEdge_eq_iff _ _).mp heq) (fun h ↦ hwv h.1) (fun h ↦ hnot w hw h.2)
            simp only [peelAtom, ne_eq, hw_ne, not_false_eq_true, ↓reduceDIte, mem_ofPred_eq]
            rw [hmne w hwv, hmne (π w) (hnot w hw), edgeState_def, edgeState_def,
              edgeWeight_def, edgeWeight_def]; simp [ω', upd, he_ne]
          · simp only [peelAtom, ne_eq, hne, not_false_eq_true, ↓reduceDIte, mem_ofPred_eq]
            rw [hmne (π v) hne.symm, vertexMark_def, vertexMark_def, edgeState_def, edgeWeight_def]
            simp [ω', upd, e₀]; rfl
        simp only [f_ind, g₀, indicator_apply, Pi.one_apply]
        by_cases h1 : ω ∈ peelEv α t S₀ π <;>
          by_cases h2 : toPt q ∈ slPeel α t (vMark ω (π v)) <;> simp [ω', hins_iff, h1, h2]
      have hinner_le (ω : Cfg n) :
          ∫ q, f_ind (upd ω q) ∂(coord (.inl v)).prod (coord (.inr e₀)) ≤
            g₀ ω * (p * C_pt * t ^ (2 / α)) := by
        simp_rw [hsplit ω]; rw [integral_const_mul]
        refine mul_le_left ?_ (indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        obtain ⟨hA_meas, hA_le⟩ := slPeel_le hp hpt (vMark ω (π v))
        change ∫ q : Pt × (Bool × ℝ),
          (slPeel α t (vMark ω (π v))).indicator (1 : Pt × (Bool × ℝ) → ℝ) q
          ∂μX.prod ((bernoulliBoolMeasure p).prod μW) ≤ _
        exact (integral_indicator_one hA_meas).trans_le hA_le
      rw [graphMeasure_def] at ih ⊢
      refine ((integral_indicator_one (m_peelEv α t S π)).symm.trans
        (TauCeti.integral_pi_eq_integral_integral_update coord Sum.inl_ne_inr hf_int)).trans_le
        ((integral_mono (((TauCeti.measurePreserving_update_update coord Sum.inl_ne_inr)
          |>.integrable_comp_of_integrable hf_int).integral_prod_left)
          (hg₀_int.mul_const _) hinner_le).trans ?_)
      rw [integral_mul_const, integral_indicator_one (m_peelEv α t S₀ π)]
      exact (mul_le_right ih (mul_nonneg (mul_nonneg hp.1 hC_pt)
        (rpow_nonneg ht0 _))).trans_eq (pow_succ _ m).symm

private lemma lower_tail {n : ℕ} (hn : 4 ≤ n) (hμ : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (hW0 : μW (Iic 0) = 0) (hW1 : μW (Ioi 1) = 0) {α C_pt p : ℝ} (hα : 0 < α) (hC_pt : 1 ≤ C_pt)
    (hpt : ∀ x₀, ∀ t ∈ Ioo (0 : ℝ) 1,
      (μX.prod μW).real {yw | sFac α x₀ yw.1 * yw.2 ≤ t} ≤ C_pt * t ^ (2 / α))
    (hp : p ∈ Ioo (0 : ℝ) 1) (hnp : 1 ≤ (n : ℝ) * p) :
    homGM(μX, μW, n, p).real (eventConn ∅ ∩ {ω | mstCost (sFac α) ω <
      ((1 / 3 : ℝ) * (8 * C_pt) ^ (-(α / 2))) * (n : ℝ) / ((n : ℝ) * p) ^ (α / 2)}) ≤
      (1 / 2 : ℝ) ^ (n / 2) := by
  classical
  let P := homGM(μX, μW, n, p); let r := sFac α; have hp_Icc := Ioo_subset_Icc_self hp
  have : IsProbabilityMeasure P := isProb_gm μX μW (fun _ ↦ hp_Icc)
  set base : ℝ := 8 * C_pt * ((n : ℝ) * p); have hbase : 1 < base := (by dsimp [base]; nlinarith)
  set t : ℝ := base ^ (-(α / 2)); have ht_pos : 0 < t := rpow_pos_of_pos (by linarith) _
  have ht_lt1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg hbase (by linarith)
  have ht_eq : ((n : ℝ) / 3) * t =
      ((1 / 3 : ℝ) * (8 * C_pt) ^ (-(α / 2))) * (n : ℝ) / ((n : ℝ) * p) ^ (α / 2) := by
    rw [show t = (8 * C_pt) ^ (-(α / 2)) * (((n : ℝ) * p) ^ (α / 2))⁻¹ from
      (by dsimp only [t, base]; rw [Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_neg (mul_nonneg (Nat.cast_nonneg n) hp.1.le)])]; ring
  let k := (n + 1) / 2
  let Idx := Σ S : (Finset.univ : Finset (Fin n)).powersetCard k, (S.1 → Fin n)
  let extMap (q : Idx) (u : Fin n) : Fin n := if hu : u ∈ q.1.1 then q.2 ⟨u, hu⟩ else u
  let valid : Finset Idx := Finset.univ.filter fun q ↦ IsAcyclicOn q.1.1 (extMap q)
  have hcard_idx : (Fintype.card Idx : ℝ) ≤ (4 * (n : ℝ)) ^ k := by
    have h1 : Fintype.card Idx = n.choose k * n ^ k := by
      rw [Fintype.card_sigma, Finset.sum_congr rfl fun S _ ↦ (by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          (mem_powersetCard.mp S.2).2])]; simp [Finset.card_powersetCard]
    exact_mod_cast h1 ▸ (Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow n k).trans
      ((Nat.pow_le_pow_right (by norm_num) (by omega : n ≤ 2 * k)).trans_eq
        (by rw [pow_mul]; norm_num)))).trans_eq (Nat.mul_pow 4 n k).symm
  have hae_sub : ∀ᵐ ω ∂P, ω ∈ eventConn ∅ ∩ {ω | mstCost r ω < ((n : ℝ) / 3) * t} →
      ω ∈ ⋃ q ∈ valid, peelEv α t q.1.1 (extMap q) := by
    filter_upwards [ae_good hμ hW0 hW1 (fun _ ↦ hp_Icc)] with ω ⟨_, hW⟩ ⟨hconn, hlt⟩
    obtain ⟨S, π, ⟨len, hlen⟩, hScard, hadj⟩ := ex_peel hn ((mem_conn0 ω).mp hconn)
      (edgeCostFn_nonneg (sFac_nn α) fun e ↦ (hW e).1.le) ht_pos (mstCost_def r ω ▸ hlt)
    let q : Idx := ⟨⟨S, mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩, fun u ↦ π u.1⟩
    refine mem_biUnion (mem_filter.mpr ⟨Finset.mem_univ q,
      ⟨len, fun u hu ↦ (by simpa [q, extMap, hu] using hlen u hu)⟩⟩) ?_
    simp only [peelEv, mem_iInter]; intro u hu
    have hu_ne : u ≠ π u := fun h ↦ (by have := hlen u hu; rw [← h] at this; omega)
    have hex : extMap q u = π u := (by simp [q, extMap, hu])
    obtain ⟨h1, h2⟩ := hadj u hu; rw [randomGraph_adj_of_ne ω hu_ne] at h1
    rw [edgeCostFn_mk (sFac_symm α) ω hu_ne] at h2
    rw [hex]; simp only [peelAtom, ne_eq, hu_ne, not_false_eq_true, ↓reduceDIte, mem_ofPred_eq,
      slPeel]
    exact ⟨h1, h2⟩
  have hprod_half : p * C_pt * t ^ (2 / α) = 1 / (8 * (n : ℝ)) := by
    rw [show t ^ (2 / α) = base⁻¹ from (by
      dsimp only [t]; rw [← Real.rpow_mul (by linarith : 0 ≤ base),
        show -(α / 2) * (2 / α) = (-1 : ℝ) from (by field_simp [hα.ne']), Real.rpow_neg_one])]
    dsimp only [base]
    field_simp [(by positivity : (n : ℝ) ≠ 0), hp.1.ne', (zero_lt_one.trans_le hC_pt).ne']
  rw [← ht_eq]
  refine (mReal_mono_ae hae_sub).trans ((measureReal_biUnion_finset_le valid _).trans ?_)
  have hhalf : (4 * (n : ℝ)) ^ k * (1 / (8 * (n : ℝ))) ^ k = (1 / 2 : ℝ) ^ k :=
    (by rw [← mul_pow]; congr 1; field_simp [(by positivity : (n : ℝ) ≠ 0)]; ring)
  exact ((sum_le_sum (g := fun _ ↦ (1 / (8 * (n : ℝ))) ^ k) fun q hq ↦
    (peelEv_le hp_Icc (zero_le_one.trans hC_pt) ht_pos.le (fun x₀ ↦ hpt x₀ t ⟨ht_pos, ht_lt1⟩)
      (extMap q) k q.1.1 (mem_powersetCard.mp q.1.2).2 (mem_filter.mp hq).2).trans_eq
      (by rw [hprod_half])).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans
    ((mul_le_right ((Nat.cast_le.mpr (Finset.card_le_univ valid)).trans hcard_idx)
      (by positivity)).trans (hhalf.trans_le
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))))

private def cellNat (m : ℕ) (x : Pt) : ℕ :=
  ∑ i : Fin (m * m), (gCell m i).indicator (fun _ ↦ i.1) x

private def cellIdx {m : ℕ} (hm : 1 ≤ m) (x : Pt) : Fin (m * m) :=
  ⟨cellNat m x % (m * m), Nat.mod_lt _ (Nat.mul_pos hm hm)⟩

private lemma cIdx_mem {m : ℕ} (hm : 1 ≤ m) {x : Pt} {i : Fin (m * m)} (hx : x ∈ gCell m i) :
    cellIdx hm x = i := by
  have hsum : cellNat m x = i.1 := (Finset.sum_eq_single i
    (fun j _ hji ↦ indicator_of_notMem
      (Disjoint.notMem_of_mem_left (pairwise_disjoint_gridCell m hji.symm) hx) _)
    fun hi ↦ absurd (Finset.mem_univ i) hi).trans (indicator_of_mem hx _)
  exact Fin.ext (by simp [cellIdx, hsum, Nat.mod_eq_of_lt i.2])

private lemma m_cellIdx {m : ℕ} (hm : 1 ≤ m) : Measurable (cellIdx hm) :=
  (Measurable.of_discrete (f := fun k : ℕ ↦
    (⟨k % (m * m), Nat.mod_lt k (Nat.mul_pos hm hm)⟩ : Fin (m * m)))).comp
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.indicator (gridCell_measurableSet m i))

private lemma m_prod_fin {a b : ℕ} (S : Set ((Fin a → Fin b) × SimpleGraph (Fin a))) :
    MeasurableSet S := by
  have : MeasurableSingletonClass (SimpleGraph (Fin a)) := ⟨measurableSet_singleton_simpleGraph⟩
  have : MeasurableSingletonClass (Fin a → Fin b) := ⟨fun f ↦
    (by rw [show ({f} : Set _) = univ.pi fun i ↦ {f i} from (by ext; simp [funext_iff])]
        exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)⟩
  exact S.toFinite.measurableSet

private lemma no_cross_le {n : ℕ} {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hA : A.Nonempty) :
    homGM(μX, μW, n, p).real {ω | ¬ ∃ u ∈ A, ∃ w ∈ B, (rGraph ω).Adj u w} ≤
      exp (-(B.card : ℝ) * p) := by
  obtain ⟨u₀, hu₀⟩ := hA; let P := homGM(μX, μW, n, p); have hp_Icc := Ioo_subset_Icc_self hp
  have : IsProbabilityMeasure P := isProb_gm μX μW (fun _ ↦ hp_Icc)
  have hu₀_ne (w : B) : u₀ ≠ w.1 := fun heq ↦ Finset.disjoint_left.mp hdisj hu₀ (heq ▸ w.2)
  let emb (w : B) : Edge n := mkEdge u₀ w.1 (hu₀_ne w)
  have hinj : Injective emb := fun w₁ w₂ heq ↦ Or.elim ((mkEdge_eq_iff _ _).mp heq)
    (fun h ↦ Subtype.ext h.2) fun h ↦ absurd (h.1 ▸ w₂.2) (Finset.disjoint_left.mp hdisj hu₀)
  let E_star : Finset (Edge n) := Finset.univ.image emb
  have hsub : {ω : Cfg n | ¬ ∃ u ∈ A, ∃ w ∈ B, (rGraph ω).Adj u w} ⊆
      ⋂ e ∈ E_star, {ω | eState ω e = false} := fun ω hno ↦ by
    simp only [mem_iInter, mem_ofPred_eq]; intro e he; obtain ⟨w, _, rfl⟩ := mem_image.mp he
    exact Bool.eq_false_iff.mpr fun ht ↦
      hno ⟨u₀, hu₀, w.1, w.2, (randomGraph_adj_of_ne ω (hu₀_ne w)).mpr ht⟩
  have hprod := (iIndepFun_edgeState μX μW (fun _ : Edge n ↦ hp_Icc)).meas_biInter (S := E_star)
    (s := fun e ↦ {ω | eState ω e = false}) (fun e _ ↦ ⟨{false}, .of_discrete, rfl⟩)
  have hterm (e : Edge n) : P.real {ω | eState ω e = false} = 1 - p :=
    ((hasLaw_edgeState μX μW (fun _ : Edge n ↦ hp_Icc) e).measureReal_eq
      (.of_discrete (s := {false}))).trans (bernoulliBoolMeasure_real_singleton_false hp_Icc)
  refine (mReal_mono hsub).trans ?_
  rw [measureReal_def, hprod, ENNReal.toReal_prod, Finset.prod_congr rfl fun e _ ↦
    (measureReal_def P _).symm.trans (hterm e), Finset.prod_const,
    Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hp.2.le) (Real.one_sub_le_exp_neg p) B.card).trans_eq
    (by rw [← Real.exp_nat_mul]; ring_nf)

private lemma nat_mul_rpow {n : ℕ} (hn : (0 : ℝ) < n) (z : ℝ) :
    (n : ℝ) * (n : ℝ) ^ z = (n : ℝ) ^ (1 + z) := by rw [Real.rpow_add hn 1 z, Real.rpow_one]

private lemma one_le_log16 {n : ℕ} (hn : 16 ≤ n) : 1 ≤ log n := by
  have h1 := Real.exp_one_lt_d9; have hn16 : (16 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn)
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (by linarith))

private lemma upper_tail (hμ : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (hW0 : μW (Iic 0) = 0) (hW1 : μW (Ioi 1) = 0) {α : ℝ} (hα : 0 < α) :
    ∃ M_up ≥ 1, ∃ C_up > 0, ∀ {n : ℕ}, 16 ≤ n → ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 →
      M_up * log n / n ≤ p →
        homGM(μX, μW, n, p).real {ω | ¬ ((rGraph ω).Connected ∧ mstCost (sFac α) ω ≤
          C_up * (n : ℝ) * (log n / ((n : ℝ) * p)) ^ (α / 2))} ≤ 3 * (n : ℝ) ^ (-(3 + α)) := by
  obtain ⟨Mi, hMi, Ni, h_ic⟩ := prob_induce_connected_const
  rcases (hasBoundedUnitSquareDensity_iff μX f ε₁ ε₂).mp hμ with ⟨hε₁, _, _, _, _⟩
  let ζ₀ : ℝ := max 1 (max (2 * (max Mi (Ni : ℝ) + 1) / ε₁) (16 * (4 + α) / ε₁))
  have hζ₀_ge1 : 1 ≤ ζ₀ := le_max_left _ _; have hζ₀_pos : 0 < ζ₀ := zero_lt_one.trans_le hζ₀_ge1
  have hζ₀_ind := (div_le_iff₀ hε₁).mp ((le_max_left _ _).trans (le_max_right _ _) : _ ≤ ζ₀)
  have hζ₀_exp := (div_le_iff₀ hε₁).mp ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ ζ₀)
  let M_up : ℝ := 4 * ζ₀; let C_up : ℝ := (8 : ℝ) ^ α * ζ₀ ^ (α / 2)
  refine ⟨M_up, (by linarith), C_up, (by positivity), fun {n} hn {p} hp hp_lb ↦ ?_⟩
  classical
  rcases hp with ⟨hp0, hp1⟩; have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  let P := homGM(μX, μW, n, p); let r := sFac α
  have : IsProbabilityMeasure P := isProb_gm μX μW hpE
  have hn_pos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n))
  have hlog_ge1 := one_le_log16 hn
  have hnp_ge : 4 * ζ₀ * log n ≤ (n : ℝ) * p :=
    (by have := mul_le_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this)
  set s : ℝ := sqrt (ζ₀ * log n / ((n : ℝ) * p))
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs1 : s ≤ 1 / 2 := (Real.sqrt_le_sqrt
    ((div_le_iff₀ (mul_pos hn_pos hp0)).mpr (by linarith) : _ ≤ (1 / 4 : ℝ))).trans_eq
    (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 from (by norm_num), Real.sqrt_sq (by norm_num)])
  obtain ⟨m, hm1, hs_le, hinv_lt⟩ := exists_grid_side_in_Ico hs0 hs1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hmp : (m : ℝ) ^ 2 * (ζ₀ * log n) ≤ (n : ℝ) * p := by
    have hsq : ζ₀ * log n / ((n : ℝ) * p) ≤ 1 / (m : ℝ) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ ζ₀ * log n / ((n : ℝ) * p)), ← one_div_pow]
      exact pow_le_pow_left₀ hs0.le hs_le 2
    have := (div_le_div_iff₀ (by positivity) (by positivity)).mp hsq; linarith
  have hm_sq_le_n : ((m * m : ℕ) : ℝ) ≤ (n : ℝ) := by
    simpa [sq, Nat.cast_mul] using
      (by nlinarith [one_le_mul_of_one_le_of_one_le hζ₀_ge1 hlog_ge1] : (m : ℝ) ^ 2 ≤ (n : ℝ))
  let kr : ℝ := (ε₁ / 2) * (n : ℝ) / (m : ℝ) ^ 2
  have hkr_p : (ε₁ / 2) * ζ₀ * log n ≤ kr * p := by
    rw [mul_assoc (ε₁ / 2), show kr * p = (ε₁ / 2) * (((n : ℝ) * p) / (m : ℝ) ^ 2) from
      (by dsimp [kr]; ring)]
    exact mul_le_left ((le_div_iff₀' (by positivity)).mpr hmp) (by positivity)
  let cOf (X : Fin n → Pt) (v : Fin n) := cellIdx hm1 (X v)
  let mc (ω : Cfg n) := cOf (vMark ω)
  let fib (c : Fin n → Fin (m * m)) (i : Fin (m * m)) := Finset.univ.filter fun v ↦ c v = i
  let GC : Set (Fin n → Fin (m * m)) := {c | ∀ i, kr ≤ ((fib c i).card : ℝ)}
  let CG (c : Fin n → Fin (m * m)) (G : SimpleGraph (Fin n)) (i : Fin (m * m)) : Prop :=
    (G.induce {v : Fin n | c v = i}).Connected ∧
      ∀ hi : i.1 + 1 < m * m, ∃ u w : Fin n, c u = i ∧ c w = ⟨i.1 + 1, hi⟩ ∧ G.Adj u w
  let GG (c : Fin n → Fin (m * m)) (G : SimpleGraph (Fin n)) : Prop := ∀ i, CG c G i
  let Uv : ℝ := C_up * (n : ℝ) * (log n / ((n : ℝ) * p)) ^ (α / 2)
  have hae_stitch : ∀ᵐ ω ∂P, mc ω ∈ GC ∧ GG (mc ω) (rGraph ω) →
      (rGraph ω).Connected ∧ mstCost r ω ≤ Uv := by
    filter_upwards [ae_good hμ hW0 hW1 hpE] with ω ⟨hX, hW⟩ ⟨_, hGg⟩
    have hgrid (v : Fin n) : vMark ω v ∈ gCell m (mc ω v) := by
      have hXv : vMark ω v ∈ ⋃ i, gCell m i := by rw [iUnion_gridCell_eq_unitSquare hm1]; exact hX v
      obtain ⟨i, hi⟩ := mem_iUnion.mp hXv; simpa [mc, cOf, cIdx_mem hm1 hi] using hi
    have hadj_d {a b : Pt} {i j : Fin (m * m)} (ha : a ∈ gCell m i) (hb : b ∈ gCell m j)
        (hij : i.1 + 1 = j.1) : dist a b ≤ 4 / (m : ℝ) := by
      have hjb : b ∈ gCell m ⟨i.1 + 1, hij ▸ j.2⟩ := by
        rwa [show (⟨i.1 + 1, hij ▸ j.2⟩ : Fin (m * m)) = j from Fin.ext hij]
      exact dist_le_four_div_of_mem_adjacent_gridCell (hij ▸ j.2) ha hjb
    let M_edge : ℝ := C_up * (log n / ((n : ℝ) * p)) ^ (α / 2)
    have hcost_bd (u w : Fin n) (hadj : (rGraph ω).Adj u w)
        (hstep : mc ω u = mc ω w ∨ (mc ω u).1 + 1 = (mc ω w).1 ∨ (mc ω w).1 + 1 = (mc ω u).1) :
        edgeCostFn r ω s(u, w) ≤ M_edge := by
      have hdist4 : dist (vMark ω u) (vMark ω w) ≤ 4 / (m : ℝ) := by
        rcases hstep with heq | h1 | h2
        · have hgw : vMark ω w ∈ gCell m (mc ω u) := by rw [heq]; exact hgrid w
          exact (dist_le_of_mem_gridCell (hgrid u) hgw).trans
            (div_le_right (by nlinarith [Real.sq_sqrt two_pos.le]) hm_pos.le)
        · exact hadj_d (hgrid u) (hgrid w) h1
        · exact (dist_comm (vMark ω u) (vMark ω w)).trans_le (hadj_d (hgrid w) (hgrid u) h2)
      have hdist8s : dist (vMark ω u) (vMark ω w) / sqrt 2 ≤ 8 * s :=
        (div_le_self dist_nonneg (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num))).trans
          (hdist4.trans (by rw [div_eq_mul_one_div]; linarith))
      have hfac_le : r (vMark ω u) (vMark ω w) ≤ M_edge := by
        dsimp only [r]; rw [spatialMstFactor_def]
        refine (rpow_le_rpow (div_nonneg dist_nonneg (Real.sqrt_nonneg 2))
          hdist8s hα.le).trans_eq ?_
        rw [Real.mul_rpow (by norm_num) hs0.le]; dsimp only [s, M_edge, C_up]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * α = α / 2 from (by ring), mul_div_assoc,
          Real.mul_rpow hζ₀_pos.le (by positivity)]; ring
      rw [edgeCostFn_mk (sFac_symm α) ω hadj.ne]
      exact (mul_le_of_le_one_right (sFac_nn α _ _) (hW _).2).trans hfac_le
    obtain ⟨hGconn, hmst⟩ := connected_and_minSpanningTreeCost_le_of_partition
      (Nat.mul_le_mul hm1 hm1) (mc ω) (fun i ↦ (hGg i).1) (fun i hi ↦ (hGg i).2 hi) hcost_bd
    refine ⟨hGconn, ?_⟩; rw [mstCost_def]
    have hcard_le : ((Fintype.card (Fin n) - 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
      (by rw [Fintype.card_fin]; exact_mod_cast Nat.sub_le n 1)
    exact hmst.trans ((mul_le_right hcard_le (by dsimp [M_edge, C_up]; positivity)).trans_eq
      (by dsimp [Uv, M_edge]; ring))
  let ε₄ : ℝ := (n : ℝ) ^ (-(4 + α)); let ε₃ : ℝ := (n : ℝ) ^ (-(3 + α))
  have hexp_n : exp (-(4 + α) * log n) = ε₄ :=
    (by dsimp [ε₄]; rw [Real.rpow_def_of_pos hn_pos, mul_comm (log n)])
  have hn_mul : (n : ℝ) * ε₄ = ε₃ := (nat_mul_rpow hn_pos _).trans (by dsimp [ε₃]; congr 1; ring)
  have hfin_u {E : Fin (m * m) → Set (Cfg n)} {a : ℝ} (ha : 0 ≤ a)
      (hE : ∀ i, P.real (E i) ≤ a * ε₄) :
      P.real (⋃ i ∈ (Finset.univ : Finset (Fin (m * m))), E i) ≤ a * ε₃ := by
    refine (measureReal_biUnion_finset_le Finset.univ E).trans
      ((sum_le_sum fun i _ ↦ hE i).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_right hm_sq_le_n (mul_nonneg ha (rpow_nonneg hn_pos.le _))).trans_eq
      (by rw [← mul_left_comm, hn_mul])
  have hbad_prof : P.real {ω | mc ω ∉ GC} ≤ ε₃ := by
    have hcell_tail (i : Fin (m * m)) : P.real {ω | ((fib (mc ω) i).card : ℝ) < kr} ≤ 1 * ε₄ := by
      rw [one_mul]
      let Y (v : Fin n) (ω : Cfg n) : ℝ := (gCell m i).indicator 1 (vMark ω v)
      have hY_ind : iIndepFun Y P := (iIndepFun_vertexMark μX μW hpE).comp _
        (fun _ ↦ measurable_const.indicator (gridCell_measurableSet m i))
      have hY_m (v) : Measurable (Y v) :=
        (measurable_const.indicator (gridCell_measurableSet m i)).comp (measurable_vertexMark v)
      have hY_01 (v ω) : Y v ω ∈ Icc (0 : ℝ) 1 :=
        if h : vMark ω v ∈ gCell m i then (by simp [Y, h]) else (by simp [Y, h])
      have hY_mean (v) : ∫ ω, Y v ω ∂P = μX.real (gCell m i) := by
        rw [show Y v = ((fun ω ↦ vMark ω v) ⁻¹' gCell m i).indicator 1 from
          (by ext; simp [Y, indicator]),
          integral_indicator_one ((gridCell_measurableSet m i).preimage (measurable_vertexMark v))]
        exact (hasLaw_vertexMark μX μW hpE v).measureReal_eq (gridCell_measurableSet m i)
      let mean_i := ∫ ω, ∑ v : Fin n, Y v ω ∂P
      have hmean_ge : ε₁ * (n : ℝ) / (m : ℝ) ^ 2 ≤ mean_i := by
        have h1 : mean_i = (n : ℝ) * μX.real (gCell m i) := by
          dsimp [mean_i]; rw [integral_finsetSum Finset.univ fun v _ ↦
            Integrable.of_mem_Icc 0 1 (hY_m v).aemeasurable (ae_of_all _ (hY_01 v))]; simp [hY_mean]
        exact (by ring : _ = (ε₁ / (m : ℝ) ^ 2) * (n : ℝ)).trans_le
          ((mul_le_right (measureReal_gridCell_bounds hμ i).1 hn_pos.le).trans_eq
            (by rw [h1, mul_comm]))
      have hsub_ch : {ω | ((fib (mc ω) i).card : ℝ) < kr} ⊆
          {ω | ∑ v : Fin n, Y v ω ≤ (1 - (1 / 2 : ℝ)) * mean_i} := fun ω hlt ↦ by
        simp only [mem_ofPred_eq] at hlt ⊢
        have hsum_le : ∑ v : Fin n, Y v ω ≤ ((fib (mc ω) i).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          exact sum_le_sum fun v _ ↦ if hv : vMark ω v ∈ gCell m i then
            (by simp [Y, hv, mc, cOf, cIdx_mem hm1 hv])
          else (by simp only [Y, indicator_of_notMem hv]; positivity)
        exact hsum_le.trans (hlt.le.trans ((by dsimp [kr]; ring :
          kr = (1 - (1 / 2 : ℝ)) * (ε₁ * (n : ℝ) / (m : ℝ) ^ 2)).trans_le
            (mul_le_left hmean_ge (by norm_num))))
      refine ((mReal_mono hsub_ch).trans
        (sum_Icc_le_one_sub_mul_le hY_ind (fun v ↦ (hY_m v).aemeasurable)
          (fun v ↦ ae_of_all _ (hY_01 v)) (by norm_num))).trans
        ((Real.exp_le_exp.mpr ?_).trans_eq hexp_n)
      have := mul_le_left ((le_div_iff₀' (by positivity : 0 < (m : ℝ) ^ 2)).mpr
        (hmp.trans (mul_le_of_le_one_right hn_pos.le hp1.le))) hε₁.le
      rw [← mul_div_assoc] at this; nlinarith
    exact (mReal_mono fun _ hnot ↦ (by
      simp only [GC, mem_ofPred_eq, not_forall, not_le] at hnot
      exact mem_biUnion (Finset.mem_univ hnot.choose) hnot.choose_spec)).trans
      ((hfin_u zero_le_one hcell_tail).trans_eq (one_mul _))
  have hm_mc : Measurable mc :=
    measurable_pi_iff.mpr fun v ↦ (m_cellIdx hm1).comp (measurable_vertexMark v)
  have hind_GP : IndepFun (fun ω ↦ rGraph ω) mc P :=
    (indepFun_randomGraph_mark_weight μX μW hpE).comp measurable_id
      ((measurable_pi_iff.mpr fun v ↦ (m_cellIdx hm1).comp (measurable_pi_apply v)).comp
        measurable_fst)
  have hbad_c (c) (hc : c ∈ GC) : P.real {ω | ¬ GG c (rGraph ω)} ≤ 2 * ε₃ := by
    have hMN_pos : (0 : ℝ) < max Mi (Ni : ℝ) + 1 := (by positivity)
    have hk_p_ge (i : Fin (m * m)) : max Mi (Ni : ℝ) + 1 ≤ ((fib c i).card : ℝ) * p ∧
        8 * (4 + α) * log n ≤ ((fib c i).card : ℝ) * p :=
      (by have hip := mul_le_right (hc i) hp0.le; exact ⟨by nlinarith, by nlinarith⟩)
    have hcell_bad (i : Fin (m * m)) : P.real {ω | ¬ CG c (rGraph ω) i} ≤ 2 * ε₄ := by
      let F := fib c i
      have hk1 : max Mi (Ni : ℝ) + 1 ≤ (F.card : ℝ) :=
        (hk_p_ge i).1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hp1.le)
      have hN_le : Ni ≤ F.card :=
        (Nat.cast_le (α := ℝ)).mp ((le_max_right Mi _).trans (by linarith))
      have hk_pos : (0 : ℝ) < (F.card : ℝ) := lt_of_lt_of_le hMN_pos hk1
      have hM_lb : Mi * log F.card / F.card ≤ p := by
        rw [div_le_iff₀ hk_pos, mul_comm p]
        have hV_le_n : (F.card : ℝ) ≤ (n : ℝ) :=
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
        exact (mul_le_mul (by linarith [le_max_left Mi (Ni : ℝ)] : Mi ≤ (ε₁ / 2) * ζ₀)
          (Real.log_le_log hk_pos hV_le_n) (Real.log_nonneg (by
            linarith [le_max_right Mi (Ni : ℝ), hk1, Nat.cast_nonneg (α := ℝ) Ni]))
          (by positivity)).trans (hkr_p.trans (mul_le_right (hc i) hp0.le))
      have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_simpleGraph⟩
      let S_conn : Set (SimpleGraph (Fin n)) := {G | (G.induce {v | c v = i}).Connected}
      have hcompl := measureReal_add_measureReal_compl (μ := P)
        (measurable_randomGraph (.of_discrete (s := S_conn))); rw [probReal_univ] at hcompl
      have hge := h_ic F hN_le ⟨hp0, hp1⟩ hM_lb μX μW
      rw [show (F : Set (Fin n)) = {v | c v = i} from (by ext; simp [F, fib])] at hge
      change P.real (rGraph ⁻¹' S_conn) ≥ _ at hge
      have hb1 : P.real {ω | ¬ ((rGraph ω).induce {v : Fin n | c v = i}).Connected} ≤ ε₄ :=
        (by change P.real (rGraph ⁻¹' S_conn)ᶜ ≤ _; linarith [hge, hcompl] :
          _ ≤ exp (-(F.card : ℝ) * p / 8))
          |>.trans ((Real.exp_le_exp.mpr (by linarith [(hk_p_ge i).2])).trans_eq hexp_n)
      have hb2_pos (hi : i.1 + 1 < m * m) :
          P.real {ω | ¬ ∃ u w : Fin n,
            c u = i ∧ c w = ⟨i.1 + 1, hi⟩ ∧ (rGraph ω).Adj u w} ≤ ε₄ := by
        have hne_i : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
          (by have := (hk_p_ge i).1; simp [F, hemp] at this; linarith)
        have hdisj_i : Disjoint F (fib c ⟨i.1 + 1, hi⟩) :=
          Finset.disjoint_left.mpr fun v hv1 hv2 ↦ (by
            have := congrArg Fin.val ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
            dsimp at this; omega)
        refine (mReal_mono ?_).trans ((no_cross_le ⟨hp0, hp1⟩ hdisj_i hne_i).trans
          ((Real.exp_le_exp.mpr (by linarith [(hk_p_ge ⟨i.1 + 1, hi⟩).2,
            show (0 : ℝ) ≤ (4 + α) * log n from (by positivity)])).trans_eq hexp_n))
        exact fun _ hno ⟨u, hu, w, hw, hadj⟩ ↦
          hno ⟨u, w, (mem_filter.mp hu).2, (mem_filter.mp hw).2, hadj⟩
      have hb2 : P.real {ω | ∃ hi : i.1 + 1 < m * m,
          ¬ ∃ u w : Fin n, c u = i ∧ c w = ⟨i.1 + 1, hi⟩ ∧ (rGraph ω).Adj u w} ≤ ε₄ :=
        if hi : i.1 + 1 < m * m then (by simpa only [hi, exists_true_left] using hb2_pos hi)
        else (by simp [hi, ε₄, rpow_nonneg hn_pos.le])
      exact (mReal_mono (B := {ω | ¬ ((rGraph ω).induce {v | c v = i}).Connected} ∪
          {ω | ∃ hi : i.1 + 1 < m * m,
            ¬ ∃ u w, c u = i ∧ c w = ⟨i.1 + 1, hi⟩ ∧ (rGraph ω).Adj u w})
        fun _ h ↦ (by simp only [CG, mem_ofPred_eq, not_and_or, not_forall] at h; exact h)).trans
        ((measureReal_union_le _ _).trans (by linarith))
    exact (mReal_mono fun _ hng ↦ (by
      simp only [GG, mem_ofPred_eq, not_forall] at hng
      exact mem_biUnion (Finset.mem_univ hng.choose) hng.choose_spec)).trans
      (hfin_u two_pos.le hcell_bad)
  have hbad_joint : P.real {ω | mc ω ∈ GC ∧ ¬ GG (mc ω) (rGraph ω)} ≤ 2 * ε₃ := by
    let BadP : Set ((Fin n → Fin (m * m)) × SimpleGraph (Fin n)) :=
      {cg | cg.1 ∈ GC ∧ ¬ GG cg.1 cg.2}
    have hBP := m_prod_fin BadP
    have := isProb_map (P := P) hm_mc; have := isProb_map (P := P) measurable_randomGraph
    have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_simpleGraph⟩
    have hc_pos (c) (hc : c ∈ GC) :
        (P.map (fun ω ↦ rGraph ω)) (Prod.mk c ⁻¹' BadP) ≤ ofReal (2 * ε₃) := by
      rw [show Prod.mk c ⁻¹' BadP = {G | ¬ GG c G} from (by ext G; simp [BadP, hc]),
        map_apply measurable_randomGraph .of_discrete, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ofReal_le_ofReal (hbad_c c hc)
    have hmeas_le : P {ω | mc ω ∈ GC ∧ ¬ GG (mc ω) (rGraph ω)} ≤ ofReal (2 * ε₃) := by
      change P ((fun ω ↦ (mc ω, rGraph ω)) ⁻¹' BadP) ≤ _
      rw [← map_apply (hm_mc.prodMk measurable_randomGraph) hBP,
        hind_GP.symm.map_prod_eq_prod_map_map hm_mc.aemeasurable
          measurable_randomGraph.aemeasurable, prod_apply hBP]
      exact (lintegral_mono fun c ↦ if hc : c ∈ GC then hc_pos c hc else
        (by simp [show Prod.mk c ⁻¹' BadP = ∅ from (by ext G; simp [BadP, hc])])).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])
    exact (toReal_mono ofReal_ne_top hmeas_le).trans_eq
      (ENNReal.toReal_ofReal (by dsimp [ε₃]; positivity))
  have hae_bad : ∀ᵐ ω ∂P, ω ∈ {ω | ¬ ((rGraph ω).Connected ∧ mstCost r ω ≤ Uv)} →
      ω ∈ {ω | mc ω ∉ GC} ∪ {ω | mc ω ∈ GC ∧ ¬ GG (mc ω) (rGraph ω)} := by
    filter_upwards [hae_stitch] with ω hst hnot
    exact if hp_in : mc ω ∈ GC then
      Or.inr ⟨hp_in, fun hg ↦ hnot (hst ⟨hp_in, hg⟩)⟩
    else Or.inl hp_in
  exact (mReal_mono_ae hae_bad).trans ((measureReal_union_le _ _).trans (by linarith))

end SpatialHelpers

private lemma sq_le_pow2 : ∀ k : ℕ, (2 * (k + 10) + 1) ^ 2 ≤ 2 ^ (k + 10)
  | 0 => by norm_num
  | k + 1 => (by ring_nf; omega : (2 * (k + 1 + 10) + 1) ^ 2 ≤ 2 * (2 * (k + 10) + 1) ^ 2).trans
      ((Nat.mul_le_mul_left 2 (sq_le_pow2 k)).trans_eq
        (Nat.add_right_comm k 1 10 ▸ (pow_succ' 2 (k + 10)).symm))

private lemma half_pow_le {n : ℕ} (hn : 20 ≤ n) : (1 / 2 : ℝ) ^ (n / 2) ≤ 1 / (n : ℝ) ^ 2 := by
  have hk := sq_le_pow2 (n / 2 - 10)
  rw [Nat.sub_add_cancel (by omega : 10 ≤ n / 2)] at hk; rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (Nat.pow_le_pow_left (by omega) 2).trans hk)

/-- Spatial MST deviation and expectation bounds: for spatial random marked graphs
on `[0, 1]^2` with bounded positive vertex density, homogeneous supercritical edge probability
`p ≥ M * log n / n`, edge weights `W ∈ (0, 1]` a.s., and `∑_{k ≥ 1} k ^ (2 / α) F(1 / k) < ∞`
(`α > 0`), both high-probability and expectation two-sided bounds of orders `n / (n * p) ^ (α / 2)`
and `n * (log n / (n * p)) ^ (α / 2)` hold with a single constant `lam₁ > 0`. -/
theorem thm_spat_mst {μX : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μX]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ} (hμ : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hW0 : μW (Iic 0) = 0) (hW1 : μW (Ioi 1) = 0)
    {α : ℝ} (hα : 0 < α)
    (hsum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (2 / α) * cdf μW (1 / (k + 1 : ℝ))) :
    ∃ M > 0, ∃ lam₁ > 0, ∃ lam₂ > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 → M * Real.log n / n ≤ p →
        (graphMeasure μX μW (fun _ : Edge n ↦ p)).real (eventConn ∅ ∩
          {ω | lam₁ * (n : ℝ) / ((n : ℝ) * p) ^ (α / 2) ≤ mstCost (spatialMstFactor α) ω ∧
            mstCost (spatialMstFactor α) ω ≤
              lam₂ * (n : ℝ) * (Real.log n / ((n : ℝ) * p)) ^ (α / 2)}) ≥ 1 - lam₁ * p ∧
        (lam₁ * (n : ℝ) / ((n : ℝ) * p) ^ (α / 2) ≤
            ∫ ω, mstCost (spatialMstFactor α) ω ∂graphMeasure μX μW (fun _ : Edge n ↦ p) ∧
          ∫ ω, mstCost (spatialMstFactor α) ω ∂graphMeasure μX μW (fun _ : Edge n ↦ p) ≤
            lam₂ * (n : ℝ) * (Real.log n / ((n : ℝ) * p)) ^ (α / 2)) := by
  let r := sFac α
  obtain ⟨C_pt, hC_pt_ge1, hpt⟩ := pt_cdf_le hμ hW0 hW1 hα hsum
  obtain ⟨M, hM_ge1, C_up, _, hup⟩ := upper_tail hμ hW0 hW1 hα
  have hM : 0 < M := zero_lt_one.trans_le hM_ge1
  let c_low : ℝ := (1 / 3 : ℝ) * (8 * C_pt) ^ (-(α / 2))
  have hc_low : 0 < c_low := (by dsimp [c_low]; positivity)
  let lam₁ : ℝ := c_low / 2; have hlam₁ : 0 < lam₁ := (by dsimp [lam₁]; positivity)
  let lam₂ : ℝ := C_up + 1
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / (lam₁ * M))
  refine ⟨M, hM, lam₁, hlam₁, lam₂, (by dsimp [lam₂]; positivity), max 20 N₂,
    fun {n} hn {p} hp hp_lb ↦ ?_⟩
  classical
  let P := homGM(μX, μW, n, p)
  have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp
  have : IsProbabilityMeasure P := isProb_gm μX μW hpE
  have hn20 : 20 ≤ n := (le_max_left _ _).trans hn
  have hn_N₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n))
  have hlog_ge1 := one_le_log16 (by omega : 16 ≤ n)
  have hnp_ge1 : 1 ≤ (n : ℝ) * p := by
    have := (div_le_iff₀ hn_pos).mp hp_lb
    linarith [one_le_mul_of_one_le_of_one_le hM_ge1 hlog_ge1]
  let d_lo : ℝ := ((n : ℝ) * p) ^ (α / 2); let f_hi : ℝ := (log n / ((n : ℝ) * p)) ^ (α / 2)
  let Lv : ℝ := c_low * (n : ℝ) / d_lo; let Uv : ℝ := C_up * (n : ℝ) * f_hi
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast (by omega : 1 ≤ n))
  have hbad2 : P.real {ω | ¬ ((rGraph ω).Connected ∧ mstCost r ω ≤ Uv)} ≤ (n : ℝ) ^ (-(2 + α)) :=
    (hup (by omega) hp hp_lb).trans ((mul_le_right
      (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ n)
      (rpow_nonneg hn_pos.le _)).trans_eq ((nat_mul_rpow hn_pos _).trans (by congr 1; ring)))
  have hbad_low : P.real (eventConn ∅ ∩ {ω | mstCost r ω < Lv}) ≤ 1 / (n : ℝ) ^ 2 :=
    (lower_tail (by omega) hμ hW0 hW1 hα hC_pt_ge1 hpt hp hnp_ge1).trans (half_pow_le hn20)
  have hint_mst := int_mst hμ hW0 hW1 hα.le hpE
  have hae_mst := mst_ae_bds hμ hW0 hW1 hα.le hpE
  have hr_meas : Measurable (mstCost (n := n) r) := measurable_mstCost (m_sFac α)
  have hbad_up_sq : P.real {ω | ¬ ((rGraph ω).Connected ∧ mstCost r ω ≤ Uv)} ≤ 1 / (n : ℝ) ^ 2 :=
    hbad2.trans (by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith))
  let GS : Set (Cfg n) := eventConn ∅ ∩ {ω | Lv ≤ mstCost r ω ∧ mstCost r ω ≤ Uv}
  have hGS : MeasurableSet GS := (measurableSet_eventConn ∅).inter
    ((measurableSet_Ici.preimage hr_meas).inter (measurableSet_Iic.preimage hr_meas))
  have hcompl_sub : GSᶜ ⊆ {ω | ¬ ((rGraph ω).Connected ∧ mstCost r ω ≤ Uv)} ∪
      (eventConn ∅ ∩ {ω | mstCost r ω < Lv}) := fun ω hω ↦ by
    simp only [GS, mem_compl_iff, mem_inter_iff, mem_ofPred_eq] at hω
    exact if h1 : (rGraph ω).Connected ∧ mstCost r ω ≤ Uv then Or.inr ⟨(mem_conn0 ω).mpr h1.1,
      lt_of_not_ge fun hge ↦ hω ⟨(mem_conn0 ω).mpr h1.1, hge, h1.2⟩⟩ else Or.inl h1
  have hprob_good : 1 - 2 * (1 / (n : ℝ) ^ 2) ≤ P.real GS := by
    have hbad_tot : P.real GSᶜ ≤ 2 * (1 / (n : ℝ) ^ 2) := (mReal_mono hcompl_sub).trans
      ((measureReal_union_le _ _).trans (by linarith [hbad_up_sq, hbad_low]))
    have hsum_c := measureReal_add_measureReal_compl hGS (μ := P); rw [probReal_univ] at hsum_c
    linarith
  have h2n_le_lamp : 2 * (1 / (n : ℝ) ^ 2) ≤ lam₁ * p := by
    have hgt : 2 < (n : ℝ) * (lam₁ * M) :=
      (div_lt_iff₀ (mul_pos hlam₁ hM)).mp (hN₂.trans_le (by exact_mod_cast hn_N₂))
    exact ((by ring : 2 * (1 / (n : ℝ) ^ 2) = 2 / (n : ℝ) ^ 2).trans_le
      ((div_le_right (by nlinarith [hlog_ge1] : 2 ≤ lam₁ * M * (n : ℝ) * log n)
        (by positivity)).trans_eq (by field_simp [hn_pos.ne']))).trans
      (mul_le_left hp_lb hlam₁.le)
  have hL_ge : lam₁ * (n : ℝ) / d_lo ≤ Lv :=
    div_le_right (mul_le_right (by dsimp [lam₁]; linarith) hn_pos.le) (by positivity)
  have hU_le : Uv ≤ lam₂ * (n : ℝ) * f_hi :=
    mul_le_right (mul_le_right (by dsimp [lam₂]; linarith) hn_pos.le) (by positivity)
  have hm_good := mReal_mono (P := P) (A := GS) (B := eventConn ∅ ∩
      {ω | lam₁ * (n : ℝ) / d_lo ≤ mstCost r ω ∧ mstCost r ω ≤ lam₂ * (n : ℝ) * f_hi})
    fun _ ⟨hc, h1, h2⟩ ↦ ⟨hc, hL_ge.trans h1, h2.trans hU_le⟩
  have hexp_lo : lam₁ * (n : ℝ) / d_lo ≤ ∫ ω, mstCost r ω ∂P := by
    have hGood_half : 1 / 2 ≤ P.real GS := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast (by omega : 2 ≤ n))
      have : 1 / (n : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith [hprob_good]
    have hind_le : ∀ᵐ ω ∂P, GS.indicator (fun _ ↦ Lv) ω ≤ mstCost r ω := by
      filter_upwards [hae_mst] with ω ⟨h0, _⟩
      exact if hG : ω ∈ GS then (by rw [indicator_of_mem hG]; exact hG.2.1)
        else (by rw [indicator_of_notMem hG]; exact h0)
    exact ((by dsimp [lam₁, Lv]; ring : _ = (1 / 2 : ℝ) * Lv).trans_le
      (mul_le_right hGood_half (by dsimp [Lv, c_low, d_lo]; positivity))).trans <|
      (by rw [integral_indicator hGS, setIntegral_const, smul_eq_mul] :
        _ = ∫ ω, GS.indicator (fun _ ↦ Lv) ω ∂P).trans_le
      (integral_mono_ae ((integrable_const Lv).indicator hGS) hint_mst hind_le)
  have hexp_hi : ∫ ω, mstCost r ω ∂P ≤ lam₂ * (n : ℝ) * f_hi := by
    let BU : Set (Cfg n) := {ω | ¬ mstCost r ω ≤ Uv}
    have hBU : MeasurableSet BU := (measurableSet_Iic.preimage hr_meas).compl
    have hBU_p : P.real BU ≤ f_hi := by
      have hquot : (n : ℝ) ^ (-1 : ℝ) ≤ log n / ((n : ℝ) * p) := by
        rw [Real.rpow_neg_one, ← one_div]
        exact div_le_div₀ (zero_le_one.trans hlog_ge1) hlog_ge1 (mul_pos hn_pos hp.1)
          (mul_le_of_le_one_right hn_pos.le hp.2.le)
      have hrpow : (n : ℝ) ^ (-(α / 2)) ≤ f_hi := by
        dsimp [f_hi]
        rw [show -(α / 2) = (-1 : ℝ) * (α / 2) from (by ring), Real.rpow_mul hn_pos.le]
        exact rpow_le_rpow (by positivity) hquot (by positivity)
      exact ((mReal_mono (B := {ω | ¬ ((rGraph ω).Connected ∧ mstCost r ω ≤ Uv)})
        fun (_ : Cfg n) (h : _ ∈ BU) hc ↦ h hc.2).trans hbad2).trans
        ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans hrpow)
    have hdom_pw : ∀ᵐ ω ∂P, mstCost r ω ≤ Uv + BU.indicator (fun _ ↦ (n : ℝ)) ω := by
      filter_upwards [hae_mst] with ω ⟨_, hn_le⟩
      have : 0 ≤ Uv := (by dsimp [Uv, f_hi]; positivity)
      exact if hb : ω ∈ BU then (by rw [indicator_of_mem hb]; linarith)
        else (by rw [indicator_of_notMem hb, add_zero]; exact not_not.mp hb)
    refine (integral_mono_ae hint_mst ((integrable_const Uv).add
      ((integrable_const (n : ℝ)).indicator hBU)) hdom_pw).trans ?_
    change (∫ ω, Uv + BU.indicator (fun _ ↦ (n : ℝ)) ω ∂P) ≤ _
    rw [integral_add (integrable_const Uv) ((integrable_const _).indicator hBU), integral_const,
      probReal_univ, one_smul, integral_indicator hBU, setIntegral_const, smul_eq_mul,
      mul_comm (P.real BU)]
    dsimp only [lam₂, Uv]; linarith [mul_le_left hBU_p hn_pos.le]
  exact ⟨by linarith [hm_good, hprob_good, h2n_le_lamp], hexp_lo, hexp_hi⟩

/-- **Subcritical counterexample without `p ≥ M * log n / n`**: taking uniform marks
on `unitSquare`, deterministic edge weights `W = 1` (`Measure.dirac 1`), `α = 1`, and subcritical
edge probability `p_n = 1 / (n + 2) ^ 3`, all explicit bounded-weight and tail-summability
hypotheses hold while both high-probability connectivity and the expectation lower bound fail for
all sufficiently large `n`. -/
theorem thm_spat_mst_subcritical_counterexample :
    let μX : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict unitSquare
    let μW : Measure ℝ := Measure.dirac 1
    let pSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2) ^ 3
    HasBoundedUnitSquareDensity μX (fun _ ↦ 1) 1 1 ∧ μW (Iic 0) = 0 ∧ μW (Ioi 1) = 0 ∧
      Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (2 / (1 : ℝ)) * cdf μW (1 / (k + 1 : ℝ))) ∧
      (∀ n, pSeq n ∈ Ioo (0 : ℝ) 1) ∧
      ∀ lam₁ > 0, ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
        (graphMeasure μX μW (fun _ : Edge n ↦ pSeq n)).real (eventConn ∅) < 1 - lam₁ * pSeq n ∧
        ∫ ω, mstCost (spatialMstFactor 1) ω ∂graphMeasure μX μW (fun _ : Edge n ↦ pSeq n) <
          lam₁ * (n : ℝ) / ((n : ℝ) * pSeq n) ^ ((1 : ℝ) / 2) := by
  intro μX μW pSeq
  have hU : HasBoundedUnitSquareDensity μX (fun _ ↦ 1) 1 1 := hasBoundedUnitSquareDensity_uniform
  have h0_d : μW (Iic 0) = 0 := (by simp [μW]); have h1_d : μW (Ioi 1) = 0 := (by simp [μW])
  have hp_Ioo_fn (n : ℕ) : pSeq n ∈ Ioo (0 : ℝ) 1 := by
    dsimp [pSeq]
    have hgt1 : (1 : ℝ) < ((n : ℝ) + 2) ^ 3 := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2 ^ 3)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]) 3)
    exact ⟨by positivity, (div_lt_one (zero_lt_one.trans hgt1)).mpr hgt1⟩
  refine ⟨hU, h0_d, h1_d, ?_, hp_Ioo_fn, ?_⟩
  · rw [← summable_nat_add_iff 1]; refine summable_zero.congr fun k ↦ ?_
    have hlt1 : (1 / ((k + 1 : ℕ) + 1 : ℝ)) < 1 :=
      (div_lt_one (by positivity)).mpr (by push_cast; linarith)
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      indicator_of_notMem (by simpa using hlt1), ENNReal.toReal_zero, mul_zero]
  · intro lam₁ hlam₁; obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (max (2 * lam₁) (1 / lam₁ + 1)))
    refine ⟨N, fun {n} hn ↦ ?_⟩
    let p := pSeq n; have hp_Ioo := hp_Ioo_fn n
    have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp_Ioo
    let P := homGM(μX, μW, n, p); have : IsProbabilityMeasure P := isProb_gm μX μW hpE
    have hn_real : (N : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn)
    have hn_ge2 : 2 ≤ n := (by exact_mod_cast ((le_max_left _ _).trans_lt (hN.trans_le hn_real)).le)
    have hcube : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 3 := (pow_one ((n : ℝ) + 2)).symm.trans_le
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega))
    let AE : Set (Cfg n) := ⋃ e ∈ (Finset.univ : Finset (Edge n)), {ω | eState ω e = true}
    have hAE : MeasurableSet AE := Finset.measurableSet_biUnion _ fun e _ ↦
      (MeasurableSet.of_discrete (s := {true})).preimage (measurable_edgeState e)
    have hAE_p : P.real AE ≤ 1 / ((n : ℝ) + 2) := by
      refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
      have hterm (e : Edge n) : P.real {ω | eState ω e = true} = p :=
        ((hasLaw_edgeState μX μW hpE e).measureReal_eq (.of_discrete (s := {true}))).trans
          (bernoulliBoolMeasure_real_singleton_true (Ioo_subset_Icc_self hp_Ioo))
      simp_rw [hterm, sum_const, card_univ, card_edge, nsmul_eq_mul]
      exact (mul_le_right ((Nat.cast_le.mpr (Nat.choose_le_pow n 2)).trans
        (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n] : _ ≤ ((n : ℝ) + 2) ^ 2))
        hp_Ioo.1.le).trans_eq (by dsimp [p, pSeq]; field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)])
    have hconn_sub : eventConn (∅ : Finset (Fin n)) ⊆ AE := fun ω hconn ↦ by
      rw [mem_conn0] at hconn; let u₀ : Fin n := ⟨0, by omega⟩; let u₁ : Fin n := ⟨1, by omega⟩
      obtain ⟨w⟩ := hconn.preconnected u₀ u₁
      obtain ⟨h_adj, he_true⟩ := w.adj_snd (SimpleGraph.Walk.not_nil_of_ne
        fun h ↦ (by simpa [u₀, u₁] using congrArg Fin.val h))
      exact mem_biUnion (Finset.mem_univ (mkEdge u₀ w.snd h_adj)) he_true
    refine ⟨?_, ?_⟩
    · have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := (Nat.cast_le (α := ℝ)).mpr hn_ge2
      have h1 : P.real (eventConn ∅) ≤ 1 / 4 := (mReal_mono hconn_sub).trans
        (hAE_p.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)))
      have h2 : lam₁ * p < 1 / 2 := by
        dsimp only [p, pSeq]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
        linarith [((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hN.trans_le hn_real)]
      linarith
    · have hdom : ∀ᵐ ω ∂P, mstCost (sFac 1) ω ≤ AE.indicator (fun _ ↦ (n : ℝ)) ω := by
        filter_upwards [mst_ae_bds hU h0_d h1_d zero_le_one hpE, ae_good hU h0_d h1_d hpE]
          with ω ⟨_, hn_le⟩ ⟨_, hW⟩
        by_cases hA : ω ∈ AE
        · rw [indicator_of_mem hA]; exact hn_le
        · have hbot : rGraph ω = ⊥ := by
            ext u v; simp only [SimpleGraph.bot_adj, iff_false, randomGraph_adj]
            rintro ⟨huv, he⟩; exact hA (mem_biUnion (Finset.mem_univ (mkEdge u v huv)) he)
          rw [indicator_of_notMem hA, mstCost_def, hbot]
          exact (minSpanningTreeCost_le_edgeCost _ (edgeCostFn_nonneg
            (sFac_nn 1) fun e ↦ (hW e).1.le)).trans_eq (edgeCost_bot _)
      have hint_le1 : ∫ ω, mstCost (sFac 1) ω ∂P ≤ 1 :=
        (integral_mono_ae (int_mst hU h0_d h1_d zero_le_one hpE)
            ((integrable_const (n : ℝ)).indicator hAE) hdom).trans <| by
          rw [integral_indicator hAE, setIntegral_const, smul_eq_mul]
          exact (mul_le_right hAE_p (Nat.cast_nonneg n)).trans
            (by rw [one_div_mul_eq_div]; exact (div_le_one (by positivity)).mpr (by linarith))
      have hnp_le1 : (n : ℝ) * p ≤ 1 := by
        dsimp only [p, pSeq]; rw [mul_one_div]; exact (div_le_one (by positivity)).mpr (by linarith)
      have hrhs_ge : lam₁ * (n : ℝ) ≤ lam₁ * (n : ℝ) / ((n : ℝ) * p) ^ ((1 : ℝ) / 2) :=
        le_div_self (by positivity)
          (rpow_pos_of_pos (mul_pos (by exact_mod_cast (by omega : 0 < n)) hp_Ioo.1) _)
          (Real.rpow_le_one (mul_nonneg (Nat.cast_nonneg n) hp_Ioo.1.le) hnp_le1 (by norm_num))
      have h1_lt : 1 < lam₁ * (n : ℝ) := (div_lt_iff₀' hlam₁).mp (by
        linarith [((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hN.trans_le hn_real)])
      linarith

end Papers.arxiv_2609_26162

end
