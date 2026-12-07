module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_26162.GraphConnectivity
public import Papers.arxiv_2609_26162.SpatialGeometry
public import Papers.arxiv_2609_26162.SpatialMastUpper

import Papers.arxiv_2609_26162.Distributions
import Papers.arxiv_2609_26162.MastUpper
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spatial Maximum-Cost Spanning Trees on the Unit Square

Formalization of Theorem 2.3(a) (`thm_spat_mast_a`), the combined Theorem 2.3 (`thm_spat_mast`),
Section 6, and the single-$\theta$ counterexample
(`thm_spat_mast_a_single_theta_counterexample`) of Ghurumuruhan Ganesan, *"Extremal Spanning Trees
of Random Marked Graphs with Independent Edge Weights"* (`arXiv:2609.26162v1`), building on the
upper-bound results in `SpatialMastUpper`.

## Main declarations

- `thm_spat_mast_a`: high-probability connectivity and lower bound for spatial MASTs on $[0, 1]^2$
  via grid matchings and truncated Chernoff concentration (Theorem 2.3(a), `(2.18)`).
- `thm_spat_mast`: combined statement of Theorem 2.3, combining
  `thm_spat_mast_a` with `thm_spat_mast_b` and `spatialMast_edgeCostMeasure_sq_not_integrable`
  from `SpatialMastUpper`.
- `thm_spat_mast_a_single_theta_counterexample`: counterexample proving that the literal
  single-$\theta$ formulation of Theorem 2.3(a) fails for every $\theta > 0$.

## Formalization notes

In `arXiv:2609.26162v1`, Theorem 2.3(a) (lines 336–338) writes a single
constant $\theta > 0$ in both $p \ge \theta (\log n) / n$ and the small-constant bound `(2.18)`,
whereas Section 6 (line 1238) chooses a separate supercritical threshold $n p \ge M \log n$.
`thm_spat_mast_a` states `∃ M > 0, ∃ θ > 0, ∃ N₀ : ℕ`, and
`thm_spat_mast_a_single_theta_counterexample` establishes that the single-$\theta$ formulation
fails for every $\theta > 0$.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal

local notation "Pt" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Spatial MAST Lower Bound via Grid Matchings and Truncated Chernoff (`thm_spat_mast_a`) -/

private def graphOfState {n : ℕ} (s : Edge n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, s (mkEdge u v h) = true
  symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, by rwa [mkEdge_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private lemma graphOfState_edgeState {n : ℕ} {S : Type} (ω : GraphConfig n S) :
    graphOfState (edgeState ω) = randomGraph ω := by
  ext u v; simp [graphOfState, randomGraph_adj]

private lemma connected_iff_eventConn_empty {n : ℕ} {S : Type} (ω : GraphConfig n S) :
    ω ∈ eventConn (∅ : Finset (Fin n)) ↔ (randomGraph ω).Connected := by
  rw [eventConn_def, mem_ofPred_eq, graphRemove_def]
  exact SimpleGraph.Iso.connected_iff
    ⟨⟨Subtype.val, fun v ↦ ⟨v, Finset.notMem_empty v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private def cellVerts {n : ℕ} (m : ℕ) (i : Fin (m * m)) (x : Fin n → Pt) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun v ↦ x v ∈ gridCell m i

private lemma mem_cellVerts {n m : ℕ} {i : Fin (m * m)} {x : Fin n → Pt} {v : Fin n} :
    v ∈ cellVerts m i x ↔ x v ∈ gridCell m i := by
  classical simp [cellVerts]

private lemma disjoint_cellVerts {n m : ℕ} {i j : Fin (m * m)} (hij : i ≠ j) (x : Fin n → Pt) :
    Disjoint (cellVerts m i x) (cellVerts m j x) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (pairwise_disjoint_gridCell m hij).notMem_of_mem_left
      (mem_cellVerts.mp h1) (mem_cellVerts.mp h2)

private lemma measurableSet_cellVerts_eq {n m : ℕ} (i : Fin (m * m)) (V : Finset (Fin n)) :
    MeasurableSet {x : Fin n → Pt | cellVerts m i x = V} := by
  have heq : {x : Fin n → Pt | cellVerts m i x = V} =
      (⋂ v ∈ V, (fun x : Fin n → Pt ↦ x v) ⁻¹' gridCell m i) ∩
      (⋂ v ∈ Finset.univ \ V, (fun x : Fin n → Pt ↦ x v) ⁻¹' (gridCell m i)ᶜ) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.ext_iff, mem_cellVerts]
    exact ⟨fun h ↦ ⟨fun v hv ↦ (h v).mpr hv, fun v hv hmem ↦ hv ((h v).mp hmem)⟩,
      fun ⟨h1, h2⟩ v ↦ ⟨fun hmem ↦ by_contra fun hnot ↦ h2 v hnot hmem, h1 v⟩⟩
  rw [heq]
  exact (Finset.measurableSet_biInter V fun v _ ↦
      (gridCell_measurableSet m i).preimage (measurable_pi_apply v)).inter
    (Finset.measurableSet_biInter (Finset.univ \ V) fun v _ ↦
      (gridCell_measurableSet m i).compl.preimage (measurable_pi_apply v))

private lemma measurableSet_cellVerts_pred {n m : ℕ} (i : Fin (m * m))
    (Q : (Edge n → Bool) → Finset (Fin n) → Prop) :
    MeasurableSet {ω : GraphConfig n Pt | Q (edgeState ω) (cellVerts m i (vertexMark ω))} := by
  classical
  let T : Finset ((Edge n → Bool) × Finset (Fin n)) :=
    Finset.univ.filter fun p ↦ Q p.1 p.2
  have heq : {ω : GraphConfig n Pt | Q (edgeState ω) (cellVerts m i (vertexMark ω))} =
      ⋃ p ∈ T, ((fun ω : GraphConfig n Pt ↦ edgeState ω) ⁻¹' {p.1}) ∩
        ((fun ω : GraphConfig n Pt ↦ vertexMark ω) ⁻¹' {x | cellVerts m i x = p.2}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, T,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨fun h ↦ ⟨edgeState ω, cellVerts m i (vertexMark ω), h, rfl, rfl⟩,
      fun ⟨_, _, hQ, h1, h2⟩ ↦ h1 ▸ h2 ▸ hQ⟩
  rw [heq]
  refine Finset.measurableSet_biUnion T fun p _ ↦ ?_
  have hs : Measurable (fun ω : GraphConfig n Pt ↦ edgeState ω) :=
    measurable_fst.comp (splitConfig n Pt).measurable
  have hx : Measurable (fun ω : GraphConfig n Pt ↦ vertexMark ω) :=
    measurable_fst.comp (measurable_snd.comp (splitConfig n Pt).measurable)
  exact ((MeasurableSet.of_discrete (s := {p.1})).preimage hs).inter
    ((measurableSet_cellVerts_eq i p.2).preimage hx)

private lemma choose_le_exp_eps {L r : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hrL : (r : ℝ) ≤ ε * (L : ℝ)) (hr_le : r ≤ L) :
    ((L.choose r : ℕ) : ℝ) ≤ Real.exp (ε * (1 + Real.log (1 / ε)) * (L : ℝ)) := by
  have hterm : ((L.choose r : ℕ) : ℝ) * ε ^ r ≤ Real.exp (ε * (L : ℝ)) := by
    have hbin : ((L.choose r : ℕ) : ℝ) * ε ^ r ≤ (ε + 1) ^ L := by
      have h1 : ((L.choose r : ℕ) : ℝ) * ε ^ r =
          ε ^ r * (1 : ℝ) ^ (L - r) * (L.choose r : ℝ) := by simp [mul_comm]
      rw [h1, add_pow]
      exact Finset.single_le_sum
        (fun j _ ↦ by positivity : ∀ j ∈ Finset.range (L + 1),
          0 ≤ ε ^ j * (1 : ℝ) ^ (L - j) * (L.choose j : ℝ))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le))
    exact hbin.trans ((pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ε) L).trans_eq
      (by rw [← Real.exp_nat_mul, mul_comm]))
  have hlog_pos : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1.le)
  have hpow : (ε ^ r)⁻¹ = Real.exp ((r : ℝ) * Real.log (1 / ε)) := by
    rw [← inv_pow, ← one_div, Real.exp_nat_mul, Real.exp_log (one_div_pos.mpr hε0)]
  have hdiv : ((L.choose r : ℕ) : ℝ) ≤ Real.exp (ε * (L : ℝ)) * (ε ^ r)⁻¹ := by
    rw [← div_eq_mul_inv]; exact (le_div_iff₀ (pow_pos hε0 r)).mpr hterm
  refine hdiv.trans ?_
  rw [hpow, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hrL hlog_pos])

private lemma choose_eps_small {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 2 * ε * (1 + Real.log (1 / ε)) ≤ c := by
  let u : ℝ := min (1 / 2) (c / 6)
  have hu0 : 0 < u := lt_min (by norm_num) (div_pos hc (by norm_num))
  have hu_half : u ≤ 1 / 2 := min_le_left _ _
  have hu_c : u ≤ c / 6 := min_le_right _ _
  refine ⟨u ^ 2, sq_pos_of_pos hu0, by nlinarith, ?_⟩
  have hlog : Real.log (1 / u ^ 2) ≤ 2 * u⁻¹ := by
    rw [one_div, ← inv_pow, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)]
  have h1u : 1 + Real.log (1 / u ^ 2) ≤ 3 * u⁻¹ := by
    linarith [(one_le_inv₀ hu0).mpr (by linarith : u ≤ 1)]
  have hmul : 2 * u ^ 2 * (1 + Real.log (1 / u ^ 2)) ≤ 6 * u := by
    have hcalc : 2 * u ^ 2 * (3 * u⁻¹) = 6 * u := by
      field_simp [hu0.ne']
      ring
    exact (mul_le_mul_of_nonneg_left h1u (by positivity)).trans_eq hcalc
  linarith

private lemma prob_piBool_no_cross_edge {n : ℕ} {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (Measure.pi fun _ : Edge n ↦ bernoulliBoolMeasure p)
        {s : Edge n → Bool | ∀ u ∈ A, ∀ v ∈ B, ¬ (graphOfState s).Adj u v} ≤
      ENNReal.ofReal (Real.exp (-p * ((A.card : ℝ) * (B.card : ℝ)))) := by
  classical
  have := isProbabilityMeasure_bernoulliBoolMeasure (Ioo_subset_Icc_self hp)
  let fAB : {u // u ∈ A} × {v // v ∈ B} → Edge n := fun q ↦
    mkEdge q.1.1 q.2.1 fun heq ↦ Finset.disjoint_left.mp hAB q.1.2 (heq ▸ q.2.2)
  have hinj : Injective fAB := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq ↦ by
    rw [mkEdge_eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · exact absurd (h1 ▸ v₂.2) (Finset.disjoint_left.mp hAB u₁.2)
  let E_AB : Finset (Edge n) := Finset.univ.image fAB
  have hcard_E : E_AB.card = A.card * B.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe]
  let box : Edge n → Set Bool := fun e ↦ if e ∈ E_AB then {false} else univ
  have heq : {s : Edge n → Bool | ∀ u ∈ A, ∀ v ∈ B, ¬ (graphOfState s).Adj u v} = univ.pi box := by
    ext s; simp only [mem_ofPred_eq, mem_univ_pi]
    refine ⟨fun h e ↦ ?_, fun he u hu v hv ⟨huv, hs⟩ ↦ ?_⟩
    · dsimp [box]; split_ifs with he
      · obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp he
        have huv : u.1 ≠ v.1 := fun h0 ↦ Finset.disjoint_left.mp hAB u.2 (h0 ▸ v.2)
        cases hval : s (fAB (u, v))
        · rfl
        · exact absurd ⟨huv, hval⟩ (h u.1 u.2 v.1 v.2)
      · trivial
    · have hspec := he (fAB (⟨u, hu⟩, ⟨v, hv⟩))
      have hmem : fAB (⟨u, hu⟩, ⟨v, hv⟩) ∈ E_AB := Finset.mem_image_of_mem fAB (Finset.mem_univ _)
      simp only [box, hmem, ↓reduceIte, mem_singleton_iff] at hspec
      exact Bool.noConfusion (hspec.symm.trans hs)
  rw [heq, Measure.pi_pi]
  have hprod : ∏ e : Edge n, bernoulliBoolMeasure p (box e) =
      ENNReal.ofReal ((1 - p) ^ E_AB.card) := by
    have hite : ∀ e : Edge n, bernoulliBoolMeasure p (box e) =
        if e ∈ E_AB then ENNReal.ofReal (1 - p) else 1 := fun e ↦ by
      dsimp [box]; split_ifs
      · exact bernoulliBoolMeasure_singleton_false p
      · exact measure_univ
    simp_rw [hite, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    exact (ENNReal.ofReal_pow (sub_nonneg.mpr hp.2.le) E_AB.card).symm
  rw [hprod, hcard_E]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 - p) ^ (A.card * B.card) ≤ (Real.exp (-p)) ^ (A.card * B.card) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hp.2.le) (Real.one_sub_le_exp_neg p) _
  exact h1.trans_eq (by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring)

private def cellMatchGood {n : ℕ} (m L r : ℕ) (i : Fin (m * m))
    (s : Edge n → Bool) (x : Fin n → Pt) : Prop :=
  2 * L ≤ (cellVerts m i x).card ∧
    ∃ M : Finset (Sym2 (Fin n)), IsMatching (graphOfState s) M ∧
      (∀ e ∈ M, ∀ v ∈ e, v ∈ cellVerts m i x) ∧ r + 1 ≤ M.card

private lemma prob_cellVerts_lt_le {n m L : ℕ} {ε₁ ε₂ p : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX] (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hp : p ∈ Ioo (0 : ℝ) 1)
    (i : Fin (m * m)) (hm_sq : (m : ℝ) ^ 2 ≤ (n : ℝ) * p)
    (h2L : 2 * (L : ℝ) ≤ ε₁ / (8 * p)) :
    (graphMeasure μX μW (fun _ : Edge n ↦ p)).real
        {ω | (cellVerts m i (vertexMark ω)).card < 2 * L} ≤
      Real.exp (-ε₁ / (32 * p)) := by
  have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp
  have := isProbabilityMeasure_graphMeasure μX μW hpE
  let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
  let ind : Pt → ℝ := (gridCell m i).indicator 1
  have hind_meas : Measurable ind := measurable_const.indicator (gridCell_measurableSet m i)
  let X : Fin n → GraphConfig n Pt → ℝ := fun v ω ↦ ind (vertexMark ω v)
  have hX_indep : iIndepFun X P :=
    (iIndepFun_vertexMark μX μW hpE).comp (fun _ ↦ ind) (fun _ ↦ hind_meas)
  have hX_meas : ∀ v : Fin n, AEMeasurable (X v) P :=
    fun v ↦ (hind_meas.comp (measurable_vertexMark v)).aemeasurable
  have hX_01 : ∀ v : Fin n, ∀ᵐ ω ∂P, X v ω ∈ Icc (0 : ℝ) 1 := fun v ↦
    ae_of_all _ fun ω ↦ by
      dsimp [X, ind]; by_cases h : vertexMark ω v ∈ gridCell m i <;> simp [h]
  have hX_int : ∀ v : Fin n, ∫ ω, X v ω ∂P = μX.real (gridCell m i) := fun v ↦
    ((hasLaw_vertexMark μX μW hpE v).integral_comp hind_meas.aestronglyMeasurable).trans
      (integral_indicator_one (gridCell_measurableSet m i))
  have hmean : ∫ ω, ∑ v : Fin n, X v ω ∂P = (n : ℝ) * μX.real (gridCell m i) := by
    rw [integral_finsetSum Finset.univ fun v _ ↦ Integrable.of_mem_Icc 0 1 (hX_meas v) (hX_01 v)]
    simp [hX_int]
  have hcard_eq : ∀ ω : GraphConfig n Pt,
      ((cellVerts m i (vertexMark ω)).card : ℝ) = ∑ v : Fin n, X v ω := fun ω ↦ by
    classical
    simp only [cellVerts, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [X, ind]; by_cases h : vertexMark ω v ∈ gridCell m i <;> simp [h]
  have hm_pos : (0 : ℝ) < m := by
    by_contra! hle
    have hm0 : m = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg m)
    subst hm0; exact Fin.elim0 i
  have hε₁_pos : 0 < ε₁ := (hasBoundedUnitSquareDensity_iff μX f ε₁ ε₂).mp hμX |>.1
  have hmean_ge : ε₁ / (4 * p) ≤ (n : ℝ) * μX.real (gridCell m i) := by
    have hq := (measureReal_gridCell_bounds hμX i).1
    have h1 : ε₁ / (4 * p) ≤ (n : ℝ) * (ε₁ / (m : ℝ) ^ 2) := by
      have hm2 : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
      have h4p : 0 < 4 * p := mul_pos (by norm_num) hp.1
      rw [mul_div_assoc', div_le_div_iff₀ h4p hm2]
      have hmul := mul_le_mul_of_nonneg_left hm_sq hε₁_pos.le
      have hp4 : p ≤ 4 * p := by linarith [hp.1]
      nlinarith [mul_le_mul_of_nonneg_left hp4 (mul_nonneg (Nat.cast_nonneg n) hε₁_pos.le)]
    exact h1.trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n))
  have h84 : ε₁ / (8 * p) = (ε₁ / (4 * p)) / 2 := by ring
  have hsub : {ω : GraphConfig n Pt | (cellVerts m i (vertexMark ω)).card < 2 * L} ⊆
      {ω | ∑ v : Fin n, X v ω ≤ (1 - 1 / 2) * ∫ ω', ∑ v : Fin n, X v ω' ∂P} := fun ω hω ↦ by
    rw [mem_ofPred_eq, hmean, ← hcard_eq ω]
    have hlt : ((cellVerts m i (vertexMark ω)).card : ℝ) < 2 * (L : ℝ) := by exact_mod_cast hω
    linarith
  refine (measureReal_mono hsub).trans ((sum_Icc_le_one_sub_mul_le hX_indep hX_meas hX_01
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_)
  rw [hmean]
  have h32 : -ε₁ / (32 * p) = -(ε₁ / (4 * p)) / 8 := by ring
  have h18 : -((n : ℝ) * μX.real (gridCell m i)) * (1 / 2 : ℝ) ^ 2 / 2 =
      -((n : ℝ) * μX.real (gridCell m i)) / 8 := by ring
  exact Real.exp_le_exp.mpr (by linarith)

private lemma prob_cellMatch_bad_le {n m L r : ℕ} {ε₁ p ε : ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hp : p ∈ Ioo (0 : ℝ) 1) (hε₁ : 0 < ε₁) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (hε_ent : 2 * ε * (1 + Real.log (1 / ε)) ≤ ε₁ / 256)
    (hr_le_eps : (r : ℝ) ≤ ε * (L : ℝ)) (hpL : ε₁ / 32 ≤ p * (L : ℝ)) (i : Fin (m * m)) :
    (graphMeasure μX μW (fun _ : Edge n ↦ p)).real
        {ω | 2 * L ≤ (cellVerts m i (vertexMark ω)).card ∧
          ¬ cellMatchGood m L r i (edgeState ω) (vertexMark ω)} ≤
      Real.exp (-(ε₁ ^ 2 / 8192) / p) := by
  classical
  have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp
  have := isProbabilityMeasure_graphMeasure μX μW hpE
  have := isProbabilityMeasure_bernoulliBoolMeasure (Ioo_subset_Icc_self hp)
  let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
  let πB : Measure (Edge n → Bool) := Measure.pi fun _ : Edge n ↦ bernoulliBoolMeasure p
  let πX : Measure (Fin n → Pt) := Measure.pi fun _ : Fin n ↦ μX
  let πW : Measure (Edge n → ℝ) := Measure.pi fun _ : Edge n ↦ μW
  let Bad : Set (GraphConfig n Pt) :=
    {ω | 2 * L ≤ (cellVerts m i (vertexMark ω)).card ∧
      ¬ cellMatchGood m L r i (edgeState ω) (vertexMark ω)}
  have hBad_meas : MeasurableSet Bad := by
    let Q : (Edge n → Bool) → Finset (Fin n) → Prop := fun s V ↦
      2 * L ≤ V.card ∧ ¬ (2 * L ≤ V.card ∧ ∃ M : Finset (Sym2 (Fin n)),
        IsMatching (graphOfState s) M ∧ (∀ e ∈ M, ∀ v ∈ e, v ∈ V) ∧ r + 1 ≤ M.card)
    exact measurableSet_cellVerts_pred i Q
  let φ := splitConfig n Pt
  have hmp := measurePreserving_splitConfig (n := n) μX μW hpE
  have hU_meas : MeasurableSet (φ.symm ⁻¹' Bad) := φ.symm.measurable hBad_meas
  have hP_eq : P Bad = ∫⁻ xw, πB {s | φ.symm (s, xw) ∈ Bad} ∂(πX.prod πW) := by
    have hpre : P Bad = (πB.prod (πX.prod πW)) (φ.symm ⁻¹' Bad) := by
      change (graphMeasure μX μW (fun _ : Edge n ↦ p)) Bad =
        ((Measure.pi fun _ ↦ bernoulliBoolMeasure p).prod
          ((Measure.pi fun _ ↦ μX).prod (Measure.pi fun _ ↦ μW))) (φ.symm ⁻¹' Bad)
      rw [← hmp.measure_preimage hU_meas.nullMeasurableSet]
      refine congrArg _ (Set.ext fun ω ↦ ?_)
      change ω ∈ Bad ↔ φ.symm (φ ω) ∈ Bad
      rw [MeasurableEquiv.symm_apply_apply]
    rw [hpre, Measure.prod_apply_symm hU_meas]; rfl
  have hr_le_L : r ≤ L := by
    have : (r : ℝ) ≤ (L : ℝ) := hr_le_eps.trans (mul_le_of_le_one_left (Nat.cast_nonneg L)
      (by linarith))
    exact_mod_cast this
  let t : ℕ := L - r
  have ht_ge : (L : ℝ) / 2 ≤ (t : ℝ) := by
    rw [Nat.cast_sub hr_le_L]; linarith [mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg L)]
  have hchoose_sq : (((L.choose t : ℕ) : ℝ)) ^ 2 * Real.exp (-p * ((t : ℝ) * (t : ℝ))) ≤
      Real.exp (-(ε₁ ^ 2 / 8192) / p) := by
    rw [Nat.choose_symm hr_le_L]
    have hch := choose_le_exp_eps hε0 (by linarith : ε < 1) hr_le_eps hr_le_L
    have hch2 : (((L.choose r : ℕ) : ℝ)) ^ 2 ≤
        Real.exp (2 * ε * (1 + Real.log (1 / ε)) * (L : ℝ)) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hch 2).trans_eq ?_
      rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    have hpt2 : (ε₁ / 128) * (L : ℝ) ≤ p * ((t : ℝ) * (t : ℝ)) := by
      have ht2 : (L : ℝ) ^ 2 / 4 ≤ (t : ℝ) * (t : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left ht2 hp.1.le]
    have hL_ge : ε₁ / (32 * p) ≤ (L : ℝ) :=
      (div_le_iff₀ (mul_pos (by norm_num) hp.1)).mpr (by linarith)
    refine (mul_le_mul hch2 (Real.exp_le_exp.mpr (by linarith : -p * ((t : ℝ) * (t : ℝ)) ≤
      -(ε₁ / 128) * (L : ℝ))) (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 2 * ε * (1 + Real.log (1 / ε)) * (L : ℝ) + -(ε₁ / 128) * (L : ℝ) ≤
        -(ε₁ / 256) * (L : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hε_ent (Nat.cast_nonneg L)]
    have h3 := mul_le_mul_of_nonneg_left hL_ge (by positivity : (0 : ℝ) ≤ ε₁ / 256)
    have h4 : -(ε₁ / 256) * (ε₁ / (32 * p)) = -(ε₁ ^ 2 / 8192) / p := by ring
    linarith
  have hslice : ∀ xw : (Fin n → Pt) × (Edge n → ℝ),
      πB {s | φ.symm (s, xw) ∈ Bad} ≤ ENNReal.ofReal (Real.exp (-(ε₁ ^ 2 / 8192) / p)) := by
    intro ⟨x, w⟩
    have hst : ∀ s, edgeState (φ.symm (s, (x, w))) = s := fun _ ↦ rfl
    have hmk : ∀ s, vertexMark (φ.symm (s, (x, w))) = x := fun _ ↦ rfl
    by_cases hV : 2 * L ≤ (cellVerts m i x).card
    · obtain ⟨L_s, hLs_sub, hLs_card⟩ :=
        Finset.exists_subset_card_eq (by omega : L ≤ (cellVerts m i x).card)
      have hdiff_card : L ≤ (cellVerts m i x \ L_s).card := by
        rw [Finset.card_sdiff_of_subset hLs_sub]; omega
      obtain ⟨P_s, hPs_sub, hPs_card⟩ := Finset.exists_subset_card_eq hdiff_card
      have hdisj : Disjoint L_s P_s :=
        Finset.disjoint_of_subset_right hPs_sub Finset.disjoint_sdiff
      have hPs_V : P_s ⊆ cellVerts m i x := hPs_sub.trans Finset.sdiff_subset
      have hsub : {s : Edge n → Bool | φ.symm (s, (x, w)) ∈ Bad} ⊆
          ⋃ A ∈ L_s.powersetCard t, ⋃ B ∈ P_s.powersetCard t,
            {s | ∀ u ∈ A, ∀ v ∈ B, ¬ (graphOfState s).Adj u v} := by
        intro s hs
        have hnot : ¬ cellMatchGood m L r i s x := by
          have := hs.2; rwa [hst s, hmk s] at this
        obtain ⟨M, hM_bip, hM_max⟩ := exists_max_bipartiteMatching (graphOfState s) L_s P_s
        obtain ⟨hM_m, hM_ends⟩ := (isBipartiteMatching_def _ _ _ _).mp hM_bip
        have hM_le : M.card ≤ r := by
          by_contra! hgt
          apply hnot; refine ⟨hV, M, hM_m, fun e he v hv ↦ ?_, by omega⟩
          obtain ⟨u, huL, w', hwP, rfl⟩ := hM_ends e he
          exact (Sym2.mem_iff.mp hv).elim (fun h ↦ h ▸ hLs_sub huL) (fun h ↦ h ▸ hPs_V hwP)
        obtain ⟨A', hA'L, B', hB'P, hA'c, hB'c, hno⟩ :=
          exists_unmatched_no_edge_of_bipartite_matching hdisj hM_bip hM_max hM_le
        obtain ⟨A, hAA', hAc⟩ :=
          Finset.exists_subset_card_eq (show t ≤ A'.card by dsimp [t]; omega)
        obtain ⟨B, hBB', hBc⟩ :=
          Finset.exists_subset_card_eq (show t ≤ B'.card by dsimp [t]; omega)
        refine mem_biUnion (Finset.mem_powersetCard.mpr ⟨hAA'.trans hA'L, hAc⟩) ?_
        refine mem_biUnion (Finset.mem_powersetCard.mpr ⟨hBB'.trans hB'P, hBc⟩) ?_
        exact fun u hu v hv ↦ hno u (hAA' hu) v (hBB' hv)
      refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
      have hinner : ∀ A ∈ L_s.powersetCard t,
          πB (⋃ B ∈ P_s.powersetCard t, {s | ∀ u ∈ A, ∀ v ∈ B, ¬ (graphOfState s).Adj u v}) ≤
            ((L.choose t : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-p * ((t : ℝ) * (t : ℝ)))) := by
        intro A hA
        obtain ⟨hAL, hAc⟩ := Finset.mem_powersetCard.mp hA
        refine (measure_biUnion_finset_le _ _).trans ?_
        have hterm : ∀ B ∈ P_s.powersetCard t,
            πB {s | ∀ u ∈ A, ∀ v ∈ B, ¬ (graphOfState s).Adj u v} ≤
              ENNReal.ofReal (Real.exp (-p * ((t : ℝ) * (t : ℝ)))) := by
          intro B hB; obtain ⟨hBP, hBc⟩ := Finset.mem_powersetCard.mp hB
          simpa [hAc, hBc] using prob_piBool_no_cross_edge hp (hdisj.mono hAL hBP)
        exact (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.card_powersetCard, hPs_card])
      refine (Finset.sum_le_sum hinner).trans ?_
      rw [Finset.sum_const, Finset.card_powersetCard, hLs_card, nsmul_eq_mul, ← mul_assoc]
      have hcast : ((L.choose t : ℕ) : ℝ≥0∞) * ((L.choose t : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-p * ((t : ℝ) * (t : ℝ)))) =
          ENNReal.ofReal ((((L.choose t : ℕ) : ℝ)) ^ 2 * Real.exp (-p * ((t : ℝ) * (t : ℝ)))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← sq,
          ← ENNReal.ofReal_mul (sq_nonneg _)]
      rw [hcast]; exact ENNReal.ofReal_le_ofReal hchoose_sq
    · have hempty : {s : Edge n → Bool | φ.symm (s, (x, w)) ∈ Bad} = ∅ := by
        ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hs ↦ hV (by simpa [hmk s] using hs.1)
      simp [hempty]
  have hmeas : P Bad ≤ ENNReal.ofReal (Real.exp (-(ε₁ ^ 2 / 8192) / p)) := by
    rw [hP_eq]; exact (lintegral_mono hslice).trans_eq (by simp)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

private lemma truncated_chernoff_matching_weights {n k : ℕ} {δ₀ δ₁ : ℝ}
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hW_int2 : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    (hW_mean : δ₀ ≤ (∫ w, w ∂μW) ^ 2) (hW_sq : ∫ w, w ^ 2 ∂μW ≤ δ₁)
    {F : Finset (Edge n)} (hkF : k ≤ F.card) :
    (Measure.pi fun _ : Edge n ↦ μW)
        {w : Edge n → ℝ | (∀ e, 0 ≤ w e) ∧ ∑ e ∈ F, w e < (Real.sqrt δ₀ / 4) * (k : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(δ₀ / (32 * δ₁)) * (k : ℝ))) := by
  let πW : Measure (Edge n → ℝ) := Measure.pi fun _ : Edge n ↦ μW
  have hW_int1 : Integrable (fun w : ℝ ↦ w) μW :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hW_int2).integrable
      one_le_two
  have hμw_nn : 0 ≤ ∫ w, w ∂μW := integral_nonneg_of_ae (ae_nonneg_of_Iic_zero hW_pos)
  have hμw_ge : Real.sqrt δ₀ ≤ ∫ w, w ∂μW :=
    (Real.sqrt_le_sqrt hW_mean).trans_eq (Real.sqrt_sq hμw_nn)
  let T : ℝ := 2 * δ₁ / Real.sqrt δ₀
  have hT_pos : 0 < T := by dsimp [T]; positivity
  let truncW : ℝ → ℝ := fun w ↦ min (max w 0) T
  let U : ℝ → ℝ := fun w ↦ truncW w / T
  have hU_meas : Measurable U :=
    (((measurable_id.max measurable_const).min measurable_const).div_const T)
  have hU_01 : ∀ w : ℝ, U w ∈ Icc (0 : ℝ) 1 := fun w ↦ by
    dsimp [U, truncW]
    exact ⟨div_nonneg (le_min (le_max_right w 0) hT_pos.le) hT_pos.le,
      (div_le_one hT_pos).mpr (min_le_right _ _)⟩
  have htrunc_int : Integrable truncW μW :=
    (integrable_const T).mono'
      ((measurable_id.max measurable_const).min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (le_min (le_max_right w 0) hT_pos.le)]; exact min_le_right _ _)
  have htrunc_mean : Real.sqrt δ₀ / 2 ≤ ∫ w, truncW w ∂μW := by
    have hdiff_le : ∀ᵐ w ∂μW, w - w ^ 2 / T ≤ truncW w := by
      filter_upwards [ae_nonneg_of_Iic_zero hW_pos] with w hw
      dsimp [truncW]; rw [max_eq_left hw]
      by_cases hle : w ≤ T
      · rw [min_eq_left hle]; linarith [div_nonneg (sq_nonneg w) hT_pos.le]
      · rw [min_eq_right (not_le.mp hle).le]
        have hlt : T < w := not_le.mp hle
        linarith [(le_div_iff₀ hT_pos).mpr (by nlinarith : w * T ≤ w ^ 2)]
    have h1 : ∫ w, (w - w ^ 2 / T) ∂μW ≤ ∫ w, truncW w ∂μW :=
      integral_mono_ae (hW_int1.sub (hW_int2.div_const T)) htrunc_int hdiff_le
    rw [integral_sub hW_int1 (hW_int2.div_const T), integral_div] at h1
    have h2 : (∫ w, w ^ 2 ∂μW) / T ≤ Real.sqrt δ₀ / 2 :=
      (div_le_div_of_nonneg_right hW_sq hT_pos.le).trans_eq
        (by dsimp [T]; field_simp [hδ₁.ne', (Real.sqrt_pos.mpr hδ₀).ne'])
    linarith
  have hU_mean : δ₀ / (4 * δ₁) ≤ ∫ w, U w ∂μW := by
    rw [show ∫ w, U w ∂μW = (∫ w, truncW w ∂μW) / T from integral_div T truncW]
    refine (div_le_div_of_nonneg_right htrunc_mean hT_pos.le).trans_eq' ?_
    dsimp [T]
    have hs0 : Real.sqrt δ₀ ≠ 0 := (Real.sqrt_pos.mpr hδ₀).ne'
    field_simp [hδ₁.ne', hs0]
    nlinarith [Real.sq_sqrt hδ₀.le, Real.mul_self_sqrt hδ₀.le]
  let Y : F → (Edge n → ℝ) → ℝ := fun e w ↦ U (w e.1)
  have hY_indep : iIndepFun Y πW :=
    ((iIndepFun_pi (μ := fun _ : Edge n ↦ μW) fun _ ↦ aemeasurable_id).precomp
      Subtype.val_injective).comp (fun _ ↦ U) (fun _ ↦ hU_meas)
  have hY_meas : ∀ e : F, AEMeasurable (Y e) πW :=
    fun e ↦ (hU_meas.comp (measurable_pi_apply e.1)).aemeasurable
  have hY_01 : ∀ e : F, ∀ᵐ w ∂πW, Y e w ∈ Icc (0 : ℝ) 1 :=
    fun e ↦ ae_of_all _ fun w ↦ hU_01 (w e.1)
  have hY_int : ∀ e : F, ∫ w, Y e w ∂πW = ∫ u, U u ∂μW := fun e ↦
    (measurePreserving_eval (fun _ : Edge n ↦ μW) e.1).hasLaw.integral_comp
      hU_meas.aestronglyMeasurable
  have hsum_mean : ∫ w, ∑ e : F, Y e w ∂πW = (F.card : ℝ) * ∫ u, U u ∂μW := by
    rw [integral_finsetSum Finset.univ fun e _ ↦ Integrable.of_mem_Icc 0 1 (hY_meas e) (hY_01 e)]
    simp [hY_int]
  have hsub : {w : Edge n → ℝ | (∀ e, 0 ≤ w e) ∧ ∑ e ∈ F, w e < (Real.sqrt δ₀ / 4) * (k : ℝ)} ⊆
      {w | ∑ e : F, Y e w ≤ (1 - 1 / 2) * ∫ w', ∑ e : F, Y e w' ∂πW} := by
    intro w ⟨hw0, hsum_lt⟩
    rw [mem_ofPred_eq, hsum_mean]
    have htr_le : ∑ e : F, truncW (w e.1) ≤ ∑ e ∈ F, w e := by
      rw [← Finset.sum_coe_sort F]
      exact Finset.sum_le_sum fun e _ ↦ by
        dsimp [truncW]; rw [max_eq_left (hw0 e.1)]; exact min_le_left _ _
    have hU_sum : ∑ e : F, Y e w = (∑ e : F, truncW (w e.1)) / T := by
      dsimp [Y, U]; rw [Finset.sum_div]
    rw [hU_sum, div_le_iff₀ hT_pos]
    have hmean_T : Real.sqrt δ₀ / 2 ≤ (∫ u, U u ∂μW) * T := by
      rw [integral_div, div_mul_cancel₀ _ hT_pos.ne']; exact htrunc_mean
    have hk_le : (k : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hkF
    linarith [show (Real.sqrt δ₀ / 4) * (k : ℝ) ≤
      (1 - 1 / 2) * ((F.card : ℝ) * ((∫ u, U u ∂μW) * T)) by nlinarith [Real.sqrt_nonneg δ₀]]
  have hchern := sum_Icc_le_one_sub_mul_le hY_indep hY_meas hY_01 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hreal : πW.real {w : Edge n → ℝ |
      (∀ e, 0 ≤ w e) ∧ ∑ e ∈ F, w e < (Real.sqrt δ₀ / 4) * (k : ℝ)} ≤
      Real.exp (-(δ₀ / (32 * δ₁)) * (k : ℝ)) := by
    refine (measureReal_mono hsub).trans (hchern.trans (Real.exp_le_exp.mpr ?_))
    rw [hsum_mean]
    have hk_le : (k : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hkF
    have hmul := mul_le_mul hk_le hU_mean (by positivity) (Nat.cast_nonneg _)
    linarith [show -((F.card : ℝ) * ∫ u, U u ∂μW) * (1 / 2 : ℝ) ^ 2 / 2 =
      -((F.card : ℝ) * ∫ u, U u ∂μW) / 8 by ring,
      show -(δ₀ / (32 * δ₁)) * (k : ℝ) = -((k : ℝ) * (δ₀ / (4 * δ₁))) / 8 by ring]
  rw [← ENNReal.ofReal_toReal (measure_ne_top πW _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma two_mul_exp_neg_le_exp_neg_half {a : ℝ} (ha : Real.log 2 ≤ a / 2) :
    2 * Real.exp (-a) ≤ Real.exp (-(a / 2)) := by
  have h2 : (2 : ℝ) ≤ Real.exp (a / 2) :=
    (Real.exp_log zero_lt_two).symm.trans_le (Real.exp_le_exp.mpr ha)
  exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

/-- Lower-deviation and connectivity bound for spatial maximum spanning trees: for spatial
random marked graphs on `unitSquare` with density bounded between `ε₁` and `ε₂`, `α ≥ 0`, and
positive edge weights satisfying `δ₀ ≤ (E[W])²` and `E[W²] ≤ δ₁`, there exist constants `M > 0`,
`θ > 0`, and `N₀ : ℕ` such that for `n ≥ N₀` and `p ≥ M * log n / n`,
`P(E_con ∩ {mastCost ≥ θ * n * (n * p) ^ (α / 2)}) ≥ 1 - exp (-θ * n * p) - n * exp (-θ / p)`. -/
theorem thm_spat_mast_a {ε₁ ε₂ α δ₀ δ₁ : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX]
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    (hα0 : 0 ≤ α) (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hW_int2 : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    (hW_mean : δ₀ ≤ (∫ w, w ∂μW) ^ 2)
    (hW_sq : ∫ w, w ^ 2 ∂μW ≤ δ₁) :
    ∃ M > 0, ∃ θ > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 → M * Real.log n / n ≤ p →
        let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
        P.real (eventConn ∅ ∩
            {ω | θ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) ≤ mastCost (spatialMastFactor α) ω}) ≥
          1 - Real.exp (-θ * (n : ℝ) * p) - (n : ℝ) * Real.exp (-θ / p) := by
  have hε₁ : 0 < ε₁ := (hasBoundedUnitSquareDensity_iff μX f ε₁ ε₂).mp hμX |>.1
  obtain ⟨ε, hε0, hε_le, hε_ent⟩ := choose_eps_small (by positivity : 0 < ε₁ / 256)
  let c_cell : ℝ := min (ε₁ / 32) (ε₁ ^ 2 / 8192)
  have hc_cell : 0 < c_cell := lt_min (by positivity) (by positivity)
  let c_k : ℝ := ε * ε₁ / 128
  have hc_k : 0 < c_k := by dsimp [c_k]; positivity
  let c_cost : ℝ := (2 * Real.sqrt 2) ^ (-α) * (Real.sqrt δ₀ / 4) * c_k
  have hc_cost : 0 < c_cost := by dsimp [c_cost]; positivity
  let c_w : ℝ := δ₀ * c_k / (32 * δ₁)
  have hc_w : 0 < c_w := by dsimp [c_w]; positivity
  let c_1 : ℝ := min (1 / 24) c_w
  have hc_1 : 0 < c_1 := lt_min (by norm_num) hc_w
  let θ : ℝ := min 1 (min c_cost (min (c_1 / 2) (c_cell / 2)))
  have hθ_pos : 0 < θ := lt_min one_pos (lt_min hc_cost (lt_min (by positivity) (by positivity)))
  obtain ⟨M_conn, hM_conn, N_conn, hconn_b⟩ :=
    lemma_deg_b (a₀ := 1 / 6) (b₀ := 1) (γ₀ := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := max M_conn (max (4 / Real.log 2) (2 / c_1))
  have hM_pos : 0 < M := lt_of_lt_of_le hM_conn (le_max_left _ _)
  let p_max : ℝ := min (ε₁ / 64) (c_cell / (2 * Real.log 2))
  have hp_max : 0 < p_max := lt_min (by positivity) (by positivity)
  obtain ⟨N_p, hNp⟩ := exists_nat_gt (Real.exp (1 / p_max))
  refine ⟨M, hM_pos, θ, hθ_pos, max N_conn (max 4 N_p), fun {n} hn {p} hp hp_lb ↦ ?_⟩
  intro P
  have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp
  have : IsProbabilityMeasure P := isProbabilityMeasure_graphMeasure μX μW hpE
  have hn4 : 4 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : Real.log 2 ≤ Real.log n :=
    Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n))
  have hlog_pos : 0 < Real.log n := hlog2.trans_le hlog_ge2
  by_cases hp_big : θ / Real.log n ≤ p
  · have hθp : θ / p ≤ Real.log n :=
      (div_le_iff₀ hp.1).mpr (((div_le_iff₀ hlog_pos).mp hp_big).trans_eq (mul_comm _ _))
    have h1n : 1 / (n : ℝ) ≤ Real.exp (-θ / p) := by
      rw [one_div, ← Real.exp_log hn_pos, ← Real.exp_neg, neg_div]
      exact Real.exp_le_exp.mpr (neg_le_neg hθp)
    have hge1 : 1 ≤ (n : ℝ) * Real.exp (-θ / p) := by
      have := mul_le_mul_of_nonneg_left h1n hn_pos.le; rwa [mul_one_div_cancel hn_pos.ne'] at this
    have hexp_nn : 0 ≤ Real.exp (-θ * (n : ℝ) * p) := (Real.exp_pos _).le
    have hprob_nn : 0 ≤ P.real (eventConn ∅ ∩
        {ω | θ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) ≤ mastCost (spatialMastFactor α) ω}) :=
      measureReal_nonneg
    linarith
  · have hp_lt_pmax : p < p_max := by
      have hθ1 : θ ≤ 1 := min_le_left _ _
      have hp_lt1 : p < 1 / Real.log n :=
        (not_le.mp hp_big).trans_le (div_le_div_of_nonneg_right hθ1 hlog_pos.le)
      have hn_gt : Real.exp (1 / p_max) < (n : ℝ) :=
        hNp.trans_le (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn))
      have hlog_gt : 1 / p_max < Real.log n := by
        rw [← Real.log_exp (1 / p_max)]; exact Real.log_lt_log (Real.exp_pos _) hn_gt
      have hinv : 1 / Real.log n < p_max := by
        rw [div_lt_iff₀ hlog_pos, ← div_lt_iff₀' hp_max]; exact hlog_gt
      exact hp_lt1.trans hinv
    have hnp_ge : M * Real.log n ≤ (n : ℝ) * p := by
      have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    have hnp_ge4 : 4 ≤ (n : ℝ) * p := by
      have hM4 : 4 / Real.log 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have h1 := (div_mul_cancel₀ (4 : ℝ) hlog2.ne').symm.trans_le
        (mul_le_mul hM4 hlog_ge2 hlog2.le hM_pos.le)
      linarith
    have hs_pos : 0 < 1 / Real.sqrt ((n : ℝ) * p) := by positivity
    have hs_half : 1 / Real.sqrt ((n : ℝ) * p) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le two_pos ?_
      rw [← Real.sqrt_sq zero_le_two]
      exact Real.sqrt_le_sqrt (by linarith)
    obtain ⟨m, hm1, hm_lo, hm_hi⟩ := exists_grid_side_in_Ico hs_pos hs_half
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hm_sq_le : (m : ℝ) ^ 2 ≤ (n : ℝ) * p := by
      have h1 : (m : ℝ) ≤ Real.sqrt ((n : ℝ) * p) :=
        (one_div_le_one_div (Real.sqrt_pos.mpr (by linarith)) hm_pos).mp hm_lo
      exact (pow_le_pow_left₀ hm_pos.le h1 2).trans_eq (Real.sq_sqrt (by linarith))
    have hm_sq_ge : (n : ℝ) * p ≤ 4 * (m : ℝ) ^ 2 := by
      have h1 : Real.sqrt ((n : ℝ) * p) < 2 * (m : ℝ) := by
        rw [div_lt_iff₀ hm_pos] at hm_hi
        have := mul_lt_mul_of_pos_right hm_hi (Real.sqrt_pos.mpr (by linarith : 0 < (n : ℝ) * p))
        have hs0 : Real.sqrt ((n : ℝ) * p) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        linarith [show 2 * (1 / Real.sqrt ((n : ℝ) * p)) * (m : ℝ) * Real.sqrt ((n : ℝ) * p) =
          2 * (m : ℝ) by field_simp [hs0]]
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1.le 2
      rw [Real.sq_sqrt (by linarith)] at h2; linarith
    have hp_lt_eps : p < ε₁ / 64 := hp_lt_pmax.trans_le (min_le_left _ _)
    let L : ℕ := Nat.floor (ε₁ / (16 * p))
    have hp0 : 0 < p := hp.1
    have hL_le : (L : ℝ) ≤ ε₁ / (16 * p) := Nat.floor_le (by positivity)
    have h2L : 2 * (L : ℝ) ≤ ε₁ / (8 * p) :=
      (mul_le_mul_of_nonneg_left hL_le zero_le_two).trans_eq (by ring)
    have hL_ge : ε₁ / (32 * p) ≤ (L : ℝ) := by
      have hlt : ε₁ / (16 * p) < (L : ℝ) + 1 := Nat.lt_floor_add_one (ε₁ / (16 * p))
      have h4 : (4 : ℝ) ≤ ε₁ / (16 * p) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith [show ε₁ / (32 * p) = (ε₁ / (16 * p)) / 2 by ring]
    have hpL : ε₁ / 32 ≤ p * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_left hL_ge hp0.le
      linarith [show p * (ε₁ / (32 * p)) = ε₁ / 32 by field_simp [hp0.ne']]
    let r : ℕ := Nat.floor (ε * (L : ℝ))
    have hr_le_eps : (r : ℝ) ≤ ε * (L : ℝ) := Nat.floor_le (by positivity)
    let k : ℕ := m * m * (r + 1)
    have hk_ge : c_k * (n : ℝ) ≤ (k : ℝ) := by
      have hr1 : ε * (L : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one (ε * (L : ℝ))
      have hmul : ((n : ℝ) * p / 4) * (ε * (ε₁ / (32 * p))) ≤ (m : ℝ) ^ 2 * ((r : ℝ) + 1) :=
        mul_le_mul (by linarith) ((mul_le_mul_of_nonneg_left hL_ge hε0.le).trans hr1.le)
          (by positivity) (by positivity)
      have heq1 : ((n : ℝ) * p / 4) * (ε * (ε₁ / (32 * p))) = c_k * (n : ℝ) := by
        dsimp [c_k]
        field_simp [hp0.ne']
        ring
      have heq2 : ((k : ℝ)) = (m : ℝ) ^ 2 * ((r : ℝ) + 1) := by dsimp [k]; push_cast; ring
      linarith
    let E_match : Set (GraphConfig n Pt) :=
      ⋂ i : Fin (m * m), {ω | cellMatchGood m L r i (edgeState ω) (vertexMark ω)}
    let E_dist : Set (GraphConfig n Pt) :=
      {ω | ∀ u v : Fin n, u ≠ v → 0 < dist (vertexMark ω u) (vertexMark ω v)}
    let E_wt : Set (GraphConfig n Pt) := {ω | ∀ e : Edge n, 0 ≤ edgeWeight ω e}
    let E_net : Set (GraphConfig n Pt) := eventConn ∅ ∩ E_match ∩ E_dist ∩ E_wt
    let A : Set (GraphConfig n Pt) :=
      eventConn ∅ ∩ {ω | θ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) ≤ mastCost (spatialMastFactor α) ω}
    have hEm_meas : MeasurableSet E_match :=
      MeasurableSet.iInter fun i ↦ measurableSet_cellVerts_pred i fun s V ↦
        2 * L ≤ V.card ∧ ∃ M : Finset (Sym2 (Fin n)),
          IsMatching (graphOfState s) M ∧ (∀ e ∈ M, ∀ v ∈ e, v ∈ V) ∧ r + 1 ≤ M.card
    have hEdist_meas : MeasurableSet E_dist := by
      have heq : E_dist = ⋂ u : Fin n, ⋂ v : Fin n,
          if u = v then univ else
            {ω : GraphConfig n Pt | 0 < dist (vertexMark ω u) (vertexMark ω v)} := by
        ext ω; simp only [E_dist, mem_ofPred_eq, mem_iInter]
        refine forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
        by_cases huv : u = v <;> simp [huv]
      rw [heq]
      refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
      split_ifs
      · exact MeasurableSet.univ
      · exact measurableSet_lt measurable_const
          (continuous_dist.measurable.comp ((measurable_vertexMark u).prodMk
            (measurable_vertexMark v)))
    have hEwt_meas : MeasurableSet E_wt := by
      rw [show E_wt = ⋂ e : Edge n, {ω | 0 ≤ edgeWeight ω e} by ext ω; simp [E_wt]]
      exact MeasurableSet.iInter fun e ↦ measurableSet_le measurable_const (measurable_edgeWeight e)
    have hA_meas : MeasurableSet A :=
      (measurableSet_eventConn ∅).inter
        (measurableSet_le measurable_const (measurable_mastCost (measurable_spatialMastFactor α)))
    have hEnet_meas : MeasurableSet E_net :=
      (((measurableSet_eventConn ∅).inter hEm_meas).inter hEdist_meas).inter hEwt_meas
    have hp_Mconn : M_conn * Real.log n / n ≤ p :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le)
        hn_pos.le).trans hp_lb
    have hconn_prob := hconn_b ((le_max_left _ _).trans hn) hp hp_Mconn
      (uniformEdgeProb_const hn4 hp) ∅ (by simp) μX μW
    have hcompl_conn : P.real (eventConn (S := Pt) (∅ : Finset (Fin n)))ᶜ ≤
        Real.exp (-(1 / 24 : ℝ) * (n : ℝ) * p) := by
      have hsum := measureReal_add_measureReal_compl (measurableSet_eventConn (S := Pt) ∅) (μ := P)
      rw [probReal_univ] at hsum
      have halg : -((1 / 6 : ℝ) * (n : ℝ) * p) / 4 = -(1 / 24 : ℝ) * (n : ℝ) * p := by ring
      rw [halg] at hconn_prob; dsimp [P] at hsum ⊢; linarith
    have hcompl_match : P.real E_matchᶜ ≤ (n : ℝ) * Real.exp (-θ / p) := by
      rw [show E_matchᶜ = ⋃ i : Fin (m * m),
          {ω : GraphConfig n Pt | ¬ cellMatchGood m L r i (edgeState ω) (vertexMark ω)} by
        simp [E_match, compl_iInter, compl_ofPred]]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      have hcell_i : ∀ i : Fin (m * m),
          P.real {ω | ¬ cellMatchGood m L r i (edgeState ω) (vertexMark ω)} ≤
            Real.exp (-θ / p) := fun i ↦ by
        have hsub : {ω : GraphConfig n Pt | ¬ cellMatchGood m L r i (edgeState ω) (vertexMark ω)} ⊆
            {ω | (cellVerts m i (vertexMark ω)).card < 2 * L} ∪
            {ω | 2 * L ≤ (cellVerts m i (vertexMark ω)).card ∧
              ¬ cellMatchGood m L r i (edgeState ω) (vertexMark ω)} := fun ω hω ↦ by
          by_cases hv : (cellVerts m i (vertexMark ω)).card < 2 * L
          · exact Or.inl hv
          · exact Or.inr ⟨not_lt.mp hv, hω⟩
        have h1 : P.real {ω | (cellVerts m i (vertexMark ω)).card < 2 * L} ≤
            Real.exp (-ε₁ / (32 * p)) := prob_cellVerts_lt_le μX hμX μW hp i hm_sq_le h2L
        have h2 : P.real {ω | 2 * L ≤ (cellVerts m i (vertexMark ω)).card ∧
            ¬ cellMatchGood m L r i (edgeState ω) (vertexMark ω)} ≤
            Real.exp (-(ε₁ ^ 2 / 8192) / p) :=
          prob_cellMatch_bad_le μX μW hp hε₁ hε0 hε_le hε_ent hr_le_eps hpL i
        have he1 : Real.exp (-ε₁ / (32 * p)) ≤ Real.exp (-c_cell / p) :=
          Real.exp_le_exp.mpr (by
            rw [neg_div, neg_div, show ε₁ / (32 * p) = (ε₁ / 32) / p by ring]
            exact neg_le_neg (div_le_div_of_nonneg_right (min_le_left _ _) hp.1.le))
        have he2 : Real.exp (-(ε₁ ^ 2 / 8192) / p) ≤ Real.exp (-c_cell / p) :=
          Real.exp_le_exp.mpr (by
            rw [neg_div, neg_div]
            exact neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) hp.1.le))
        have h2exp : 2 * Real.exp (-c_cell / p) ≤ Real.exp (-θ / p) := by
          have hp_cc : p < c_cell / (2 * Real.log 2) := hp_lt_pmax.trans_le (min_le_right _ _)
          have ha : Real.log 2 ≤ (c_cell / p) / 2 := by
            rw [div_div, le_div_iff₀ (mul_pos hp.1 two_pos)]
            have hmul := ((lt_div_iff₀ (mul_pos two_pos hlog2)).mp hp_cc).le
            linarith [show Real.log 2 * (p * 2) = p * (2 * Real.log 2) by ring]
          have hstep := two_mul_exp_neg_le_exp_neg_half ha
          rw [neg_div]
          refine hstep.trans (Real.exp_le_exp.mpr ?_)
          have hθc : θ ≤ c_cell / 2 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          rw [neg_div, show -(c_cell / p / 2) = -((c_cell / 2) / p) by ring]
          exact neg_le_neg (div_le_div_of_nonneg_right hθc hp.1.le)
        have huni := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
        linarith
      refine (Finset.sum_le_sum fun i _ ↦ hcell_i i).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm2_le_n : ((m * m : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast; rw [← sq]
        exact hm_sq_le.trans (mul_le_of_le_one_right hn_pos.le hp.2.le)
      exact mul_le_mul_of_nonneg_right hm2_le_n (Real.exp_pos _).le
    have hEdist_zero : P E_distᶜ = 0 := ae_iff.mp (ae_distinct_marks_dist_pos μX hμX μW hpE)
    have hEwt_zero : P E_wtᶜ = 0 := by
      have hae_w : ∀ᵐ ω ∂P, ∀ e : Edge n, 0 ≤ edgeWeight ω e := by
        rw [eventually_all]; intro e
        have h0 : P ((fun ω ↦ edgeWeight ω e) ⁻¹' Iic 0) = 0 := by
          rwa [← (hasLaw_edgeWeight μX μW hpE e).map_eq,
            Measure.map_apply (measurable_edgeWeight e) measurableSet_Iic] at hW_pos
        exact ae_iff.mpr (measure_mono_null (fun _ hω ↦ (not_le.mp hω).le) h0)
      exact ae_iff.mp hae_w
    have hdiff_le : P.real (E_net \ A) ≤ Real.exp (-c_w * (n : ℝ) * p) := by
      classical
      have := isProbabilityMeasure_bernoulliBoolMeasure (Ioo_subset_Icc_self hp)
      let πB : Measure (Edge n → Bool) := Measure.pi fun _ : Edge n ↦ bernoulliBoolMeasure p
      let πX : Measure (Fin n → Pt) := Measure.pi fun _ : Fin n ↦ μX
      let πW : Measure (Edge n → ℝ) := Measure.pi fun _ : Edge n ↦ μW
      let φ := splitConfig n Pt
      have hmp := measurePreserving_splitConfig (n := n) μX μW hpE
      have hU_meas : MeasurableSet (φ.symm ⁻¹' (E_net \ A)) :=
        φ.symm.measurable (hEnet_meas.diff hA_meas)
      have hprod : P (E_net \ A) =
          ∫⁻ s, (∫⁻ x, πW {w | φ.symm (s, (x, w)) ∈ E_net \ A} ∂πX) ∂πB := by
        have hpre : P (E_net \ A) = (πB.prod (πX.prod πW)) (φ.symm ⁻¹' (E_net \ A)) := by
          change (graphMeasure μX μW (fun _ : Edge n ↦ p)) (E_net \ A) =
            ((Measure.pi fun _ ↦ bernoulliBoolMeasure p).prod
              ((Measure.pi fun _ ↦ μX).prod (Measure.pi fun _ ↦ μW))) (φ.symm ⁻¹' (E_net \ A))
          rw [← hmp.measure_preimage hU_meas.nullMeasurableSet]
          refine congrArg _ (Set.ext fun ω ↦ ?_)
          change ω ∈ E_net \ A ↔ φ.symm (φ ω) ∈ E_net \ A
          rw [MeasurableEquiv.symm_apply_apply]
        rw [hpre, Measure.prod_apply hU_meas]
        exact lintegral_congr fun s ↦ Measure.prod_apply (hU_meas.preimage measurable_prodMk_left)
      have hslice : ∀ (s : Edge n → Bool) (x : Fin n → Pt),
          πW {w | φ.symm (s, (x, w)) ∈ E_net \ A} ≤
            ENNReal.ofReal (Real.exp (-c_w * (n : ℝ) * p)) := by
        intro s x
        have hst : ∀ w, edgeState (φ.symm (s, (x, w))) = s := fun _ ↦ rfl
        have hmk : ∀ w, vertexMark (φ.symm (s, (x, w))) = x := fun _ ↦ rfl
        have hwt : ∀ w, edgeWeight (φ.symm (s, (x, w))) = w := fun _ ↦ rfl
        by_cases hgood : (graphOfState s).Connected ∧
            (∀ i : Fin (m * m), cellMatchGood m L r i s x) ∧
            (∀ u v : Fin n, u ≠ v → 0 < dist (x u) (x v))
        · obtain ⟨hG_conn, hcells, hdist_pos⟩ := hgood
          choose M_cell hM_match hM_in hM_card using fun i ↦ (hcells i).2
          let W_all : Finset (Sym2 (Fin n)) := Finset.univ.biUnion M_cell
          have hdisj_M :
              ((Finset.univ : Finset (Fin (m * m))) : Set (Fin (m * m))).PairwiseDisjoint M_cell :=
            fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun e hei hej ↦
              Sym2.ind (fun u v hei hej ↦
                Finset.disjoint_left.mp (disjoint_cellVerts hij x)
                  (hM_in i s(u, v) hei u (Sym2.mem_mk_left u v))
                  (hM_in j s(u, v) hej u (Sym2.mem_mk_left u v))) e hei hej
          have hW_match : IsMatching (graphOfState s) W_all := by
            rw [isMatching_def]; refine ⟨fun e he ↦ ?_, ?_⟩
            · obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
              exact ((isMatching_def _ _).mp (hM_match i)).1 e hei
            · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
              obtain ⟨i₁, _, hei₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₁)
              obtain ⟨i₂, _, hei₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₂)
              by_cases hij : i₁ = i₂
              · subst hij; exact ((isMatching_def _ _).mp (hM_match i₁)).2 hei₁ hei₂ hne v hv₁ hv₂
              · exact Finset.disjoint_left.mp (disjoint_cellVerts hij x)
                  (hM_in i₁ e₁ hei₁ v hv₁) (hM_in i₂ e₂ hei₂ v hv₂)
          have hW_card : k ≤ W_all.card := by
            rw [Finset.card_biUnion hdisj_M]
            exact (by simp [k] : k ≤ ∑ _i : Fin (m * m), (r + 1)).trans
              (Finset.sum_le_sum fun i _ ↦ hM_card i)
          let F : Finset (Edge n) := Finset.univ.filter fun e ↦ e.1 ∈ W_all
          have hF_map : F.map ⟨Subtype.val, Subtype.val_injective⟩ = W_all := by
            ext z; simp only [F, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Subtype.exists]
            exact ⟨fun ⟨_, _, hz, rfl⟩ ↦ hz, fun hz ↦
              ⟨z, (graphOfState s).not_isDiag_of_mem_edgeSet
                (((isMatching_def _ _).mp hW_match).1 z hz), hz, rfl⟩⟩
          have hF_card : k ≤ F.card := by
            rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hF_map]; exact hW_card
          have hfactor_ge : ∀ e ∈ F,
              (2 * Real.sqrt 2) ^ (-α) * ((n : ℝ) * p) ^ (α / 2) ≤
                Sym2.lift ⟨fun u v ↦ spatialMastFactor α (x u) (x v),
                  fun u v ↦ spatialMastFactor_symm α (x u) (x v)⟩ e.1 := by
            intro ⟨z, hz⟩ heF
            obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp heF).2
            refine Sym2.ind (fun u v hz hzi ↦ ?_) z hz hzi
            have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hz
            have hu_cell : x u ∈ gridCell m i :=
              mem_cellVerts.mp (hM_in i s(u, v) hzi u (Sym2.mem_mk_left u v))
            have hv_cell : x v ∈ gridCell m i :=
              mem_cellVerts.mp (hM_in i s(u, v) hzi v (Sym2.mem_mk_right u v))
            have hdist_le : dist (x u) (x v) ≤ 2 * Real.sqrt 2 / Real.sqrt ((n : ℝ) * p) := by
              have h2 : Real.sqrt 2 / (m : ℝ) ≤ 2 * Real.sqrt 2 / Real.sqrt ((n : ℝ) * p) := by
                have := mul_le_mul_of_nonneg_left hm_hi.le (Real.sqrt_nonneg 2)
                linarith [show Real.sqrt 2 * (1 / (m : ℝ)) = Real.sqrt 2 / (m : ℝ) by ring,
                  show Real.sqrt 2 * (2 * (1 / Real.sqrt ((n : ℝ) * p))) =
                    2 * Real.sqrt 2 / Real.sqrt ((n : ℝ) * p) by ring]
              exact (dist_le_of_mem_gridCell hu_cell hv_cell).trans h2
            simp only [Sym2.lift_mk, spatialMastFactor_def]
            refine (Real.rpow_le_rpow_of_nonpos (hdist_pos u v huv) hdist_le
              (neg_nonpos.mpr hα0)).trans_eq' ?_
            rw [Real.div_rpow (by positivity) (Real.sqrt_nonneg _),
              Real.sqrt_eq_rpow ((n : ℝ) * p),
              ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) * p),
              show (1 / 2 : ℝ) * -α = -(α / 2) by ring,
              div_eq_mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) * p), neg_neg]
          have hsub_w : {w : Edge n → ℝ | φ.symm (s, (x, w)) ∈ E_net \ A} ⊆
              {w | (∀ e, 0 ≤ w e) ∧ ∑ e ∈ F, w e < (Real.sqrt δ₀ / 4) * (k : ℝ)} := by
            intro w ⟨hnet, hnotA⟩
            have hw0 : ∀ e, 0 ≤ w e := fun e ↦ by simpa [hwt w] using hnet.2 e
            refine ⟨hw0, ?_⟩
            by_contra! hsum_ge
            apply hnotA
            let ωw := φ.symm (s, (x, w))
            have hG_eq : randomGraph ωw = graphOfState s := by
              rw [← graphOfState_edgeState ωw, hst w]
            have hconn_w : ωw ∈ eventConn (∅ : Finset (Fin n)) :=
              (connected_iff_eventConn_empty ωw).mpr (hG_eq ▸ hG_conn)
            have hmast_ge : ∑ e ∈ W_all, edgeCostFn (spatialMastFactor α) ωw e ≤
                mastCost (spatialMastFactor α) ωw := by
              rw [mastCost_def]
              exact sum_le_maxSpanningTreeCost_of_isMatching (hG_eq ▸ hG_conn)
                (hG_eq ▸ hW_match) (edgeCostFn_nonneg (spatialMastFactor_nn α) fun e ↦ by
                  rw [hwt w]; exact hw0 e)
            have hsum_F : ((2 * Real.sqrt 2) ^ (-α) * ((n : ℝ) * p) ^ (α / 2)) *
                (∑ e ∈ F, w e) ≤ ∑ e ∈ W_all, edgeCostFn (spatialMastFactor α) ωw e := by
              rw [← hF_map, Finset.sum_map, Finset.mul_sum]
              refine Finset.sum_le_sum fun e heF ↦ ?_
              have hfg := hfactor_ge e heF
              obtain ⟨z, hz⟩ := e
              refine Sym2.ind (fun u v hz hfg ↦ ?_) z hz hfg
              have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hz
              simp only [Function.Embedding.coeFn_mk, Sym2.lift_mk] at hfg ⊢
              rw [edgeCostFn_mk (spatialMastFactor_symm α) ωw huv, hmk w, hwt w]
              exact mul_le_mul_of_nonneg_right hfg (hw0 _)
            have hcost_ge : θ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) ≤
                ((2 * Real.sqrt 2) ^ (-α) * ((n : ℝ) * p) ^ (α / 2)) * (∑ e ∈ F, w e) := by
              have h1 := mul_le_mul_of_nonneg_left hsum_ge
                (by positivity : 0 ≤ (2 * Real.sqrt 2) ^ (-α) * ((n : ℝ) * p) ^ (α / 2))
              have h2 : c_cost * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) ≤
                  (2 * Real.sqrt 2) ^ (-α) * ((n : ℝ) * p) ^ (α / 2) *
                    (Real.sqrt δ₀ / 4 * (k : ℝ)) := by
                have := mul_le_mul_of_nonneg_left hk_ge
                  (by positivity : 0 ≤ (2 * Real.sqrt 2) ^ (-α) * (Real.sqrt δ₀ / 4) *
                    ((n : ℝ) * p) ^ (α / 2))
                dsimp [c_cost]; linarith
              have hθ_le : θ ≤ c_cost := (min_le_right _ _).trans (min_le_left _ _)
              have h3 : θ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) ≤
                  c_cost * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_le hn_pos.le)
                  (by positivity)
              exact h3.trans (h2.trans h1)
            exact ⟨hconn_w, hcost_ge.trans (hsum_F.trans hmast_ge)⟩
          refine (measure_mono hsub_w).trans
            ((truncated_chernoff_matching_weights μW hW_pos hδ₀ hδ₁ hW_int2 hW_mean hW_sq
              hF_card).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
          have h2 := mul_le_mul_of_nonneg_left hk_ge (by positivity : 0 ≤ δ₀ / (32 * δ₁))
          have h3 : c_w * (n : ℝ) * p ≤ c_w * (n : ℝ) :=
            mul_le_of_le_one_right (by positivity) hp.2.le
          have heq : (δ₀ / (32 * δ₁)) * (c_k * (n : ℝ)) = c_w * (n : ℝ) := by dsimp [c_w]; ring
          linarith
        · have hempty : {w : Edge n → ℝ | φ.symm (s, (x, w)) ∈ E_net \ A} = ∅ := by
            ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro ⟨⟨⟨⟨hc, hm⟩, hd⟩, _⟩, _⟩; apply hgood
            have hG : (graphOfState s).Connected := by
              have h1 := (connected_iff_eventConn_empty _).mp hc
              rwa [← graphOfState_edgeState, hst w] at h1
            exact ⟨hG, fun i ↦ by simpa [hst w, hmk w] using mem_iInter.mp hm i,
              fun u v huv ↦ by simpa [hmk w] using hd u v huv⟩
          rw [hempty, measure_empty]; simp
      have hle : P (E_net \ A) ≤ ENNReal.ofReal (Real.exp (-c_w * (n : ℝ) * p)) := by
        rw [hprod]; exact (lintegral_mono fun s ↦ lintegral_mono (hslice s)).trans_eq (by simp)
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_pos _).le)
    -- Combine all bounds
    have hEnet_compl : P.real E_netᶜ ≤
        Real.exp (-(1 / 24 : ℝ) * (n : ℝ) * p) + (n : ℝ) * Real.exp (-θ / p) := by
      have hsub : E_netᶜ ⊆ (eventConn ∅)ᶜ ∪ E_matchᶜ ∪ E_distᶜ ∪ E_wtᶜ := by
        intro ω hω
        simp only [E_net, mem_compl_iff, mem_inter_iff] at hω
        by_cases h1 : ω ∈ eventConn ∅
        · by_cases h2 : ω ∈ E_match
          · by_cases h3 : ω ∈ E_dist
            · exact Or.inr fun h4 ↦ hω ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
            · exact Or.inl (Or.inr h3)
          · exact Or.inl (Or.inl (Or.inr h2))
        · exact Or.inl (Or.inl (Or.inl h1))
      have hd0 : P.real E_distᶜ = 0 := by rw [measureReal_def, hEdist_zero, ENNReal.toReal_zero]
      have hw0 : P.real E_wtᶜ = 0 := by rw [measureReal_def, hEwt_zero, ENNReal.toReal_zero]
      have h1 := measureReal_mono (μ := P) hsub
      have h2 := measureReal_union_le (μ := P) ((eventConn ∅)ᶜ ∪ E_matchᶜ ∪ E_distᶜ) E_wtᶜ
      have h3 := measureReal_union_le (μ := P) ((eventConn ∅)ᶜ ∪ E_matchᶜ) E_distᶜ
      have h4 := measureReal_union_le (μ := P) (eventConn (S := Pt) (∅ : Finset (Fin n)))ᶜ E_matchᶜ
      dsimp [P] at h1 h2 h3 h4 hd0 hw0 hcompl_conn hcompl_match
      linarith
    have hA_compl : P.real Aᶜ ≤
        Real.exp (-(1 / 24 : ℝ) * (n : ℝ) * p) + Real.exp (-c_w * (n : ℝ) * p) +
          (n : ℝ) * Real.exp (-θ / p) := by
      have hsub : Aᶜ ⊆ E_netᶜ ∪ (E_net \ A) := fun ω hω ↦ by
        by_cases h : ω ∈ E_net
        · exact Or.inr ⟨h, hω⟩
        · exact Or.inl h
      have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
      linarith [hEnet_compl, hdiff_le]
    have hexp_sum : Real.exp (-(1 / 24 : ℝ) * (n : ℝ) * p) + Real.exp (-c_w * (n : ℝ) * p) ≤
        Real.exp (-θ * (n : ℝ) * p) := by
      have he1 : Real.exp (-(1 / 24 : ℝ) * (n : ℝ) * p) ≤ Real.exp (-c_1 * (n : ℝ) * p) :=
        Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_right (min_le_left (1 / 24 : ℝ) c_w)
            (mul_nonneg hn_pos.le hp.1.le)
          linarith)
      have he2 : Real.exp (-c_w * (n : ℝ) * p) ≤ Real.exp (-c_1 * (n : ℝ) * p) :=
        Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_right (min_le_right (1 / 24 : ℝ) c_w)
            (mul_nonneg hn_pos.le hp.1.le)
          linarith)
      have ha : Real.log 2 ≤ (c_1 * (n : ℝ) * p) / 2 := by
        have hM_c1 : 2 / c_1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        have h1 : (2 / c_1) * Real.log 2 ≤ (n : ℝ) * p :=
          (mul_le_mul hM_c1 hlog_ge2 hlog2.le hM_pos.le).trans hnp_ge
        have h2 := mul_le_mul_of_nonneg_left h1 hc_1.le
        rw [← mul_assoc, mul_div_cancel₀ _ hc_1.ne'] at h2; linarith
      have h2e := two_mul_exp_neg_le_exp_neg_half ha
      have hθ1 : θ ≤ c_1 / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : Real.exp (-(c_1 * (n : ℝ) * p / 2)) ≤ Real.exp (-θ * (n : ℝ) * p) :=
        Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_right hθ1 (mul_nonneg hn_pos.le hp.1.le)
          linarith)
      have halg : -(c_1 * (n : ℝ) * p) = -c_1 * (n : ℝ) * p := by ring
      rw [halg] at h2e; linarith
    have hsum_A := measureReal_add_measureReal_compl hA_meas (μ := P)
    rw [probReal_univ] at hsum_A
    dsimp [P, A] at hsum_A hA_compl ⊢
    linarith

/-! ### 2. Combined Statement of Theorem 2.3 (`thm_spat_mast`) -/

/-- Combined spatial MAST theorem uniting the lower deviation bound (`thm_spat_mast_a`), the
upper deviation, expectation, and variance bounds (`thm_spat_mast_b`), and the unbounded second
moment of the spatial edge cost when `1 ≤ α` (`spatialMast_edgeCostMeasure_sq_not_integrable`). -/
theorem thm_spat_mast {ε₁ ε₂ α δ₀ δ₁ : ℝ} {f : Pt → ℝ}
    (μX : Measure Pt) [IsProbabilityMeasure μX]
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Iic 0) = 0)
    (hα0 : 0 ≤ α) (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hW_int2 : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    (hW_mean : δ₀ ≤ (∫ w, w ∂μW) ^ 2)
    (hW_sq : ∫ w, w ^ 2 ∂μW ≤ δ₁) :
    (∃ M > 0, ∃ θ > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 → M * Real.log n / n ≤ p →
        let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
        P.real (eventConn ∅ ∩
            {ω | θ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) ≤ mastCost (spatialMastFactor α) ω}) ≥
          1 - Real.exp (-θ * (n : ℝ) * p) - (n : ℝ) * Real.exp (-θ / p)) ∧
    (∀ {s : ℝ}, 0 < α → α < 1 → 2 / α + 1 ≤ s → Integrable (fun w : ℝ ↦ w ^ s) μW →
      ∃ γ > 0, ∃ γ₀ > 0, ∃ N₀ : ℕ,
        ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 → γ * Real.log n / n ≤ p →
          let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
          let r := spatialMastFactor α
          ∫ ω, mastCost r ω ∂P ≤ γ * (n : ℝ) * ((n : ℝ) * p) ^ (α / 2) ∧
            P.real {ω | mastCost r ω ≤
                γ * (n : ℝ) * spatialMastNu α n * ((n : ℝ) * p) ^ (α / 2)} ≥
              1 - γ / Real.log n - γ * p ∧
            (α < 2 / 3 → variance (mastCost r) P ≤
              γ₀ * (n : ℝ) ^ 2 * p * ((n : ℝ) * p) ^ α)) ∧
    (1 ≤ α → ¬ Integrable (fun x : ℝ ↦ x ^ 2)
      (edgeCostMeasure μX μW (spatialMastFactor α))) :=
  ⟨thm_spat_mast_a μX hμX μW hW_pos hα0 hδ₀ hδ₁ hW_int2 hW_mean hW_sq,
   fun hα_pos hα1 hs hW_mom ↦ thm_spat_mast_b μX hμX μW hW_pos hα_pos hα1 hs hW_mom,
   fun hα1 ↦ spatialMast_edgeCostMeasure_sq_not_integrable μX hμX μW hW_pos hα1⟩

/-! ### 3. Single-$\theta$ Counterexample (`thm_spat_mast_a_single_theta_counterexample`) -/

private def edgeSetAt {n : ℕ} (v : Fin n) : Finset (Edge n) :=
  Finset.univ.filter fun e ↦ v ∈ e.1

private lemma card_edgeSetAt {n : ℕ} (v : Fin n) : (edgeSetAt v).card = n - 1 := by
  classical
  have hbij : (Finset.univ.erase v).card = (edgeSetAt v).card := by
    refine Finset.card_bij
      (fun u hu ↦ mkEdge v u (Finset.ne_of_mem_erase hu).symm)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v u⟩)
      (fun u₁ hu₁ _ _ heq ↦ ?_) (fun ⟨z, hz⟩ he ↦ ?_)
    · rw [mkEdge_eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact absurd h2 (Finset.ne_of_mem_erase hu₁)
    · simp only [edgeSetAt, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine Sym2.ind (fun a b hz he ↦ ?_) z hz he
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hz
      rcases Sym2.mem_iff.mp he with rfl | rfl
      · exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩, rfl⟩
      · exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]

private lemma edgeSetAt_inter_eq {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    edgeSetAt u ∩ edgeSetAt v = {mkEdge u v huv} := by
  ext e
  simp only [Finset.mem_inter, edgeSetAt, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hu, hv⟩
    obtain ⟨z, hz⟩ := e
    refine Sym2.ind (fun a b _ hu hv ↦ ?_) z hz hu hv
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hv with h1 | h2
    · exact absurd h1.symm huv
    · subst h2
      rfl
    · subst h1
      exact Subtype.ext Sym2.eq_swap
    · exact absurd h2.symm huv
  · rintro rfl
    exact ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩

private lemma card_edgeSetAt_union {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    (edgeSetAt u ∪ edgeSetAt v).card = 2 * n - 3 := by
  have h := Finset.card_union_add_card_inter (edgeSetAt u) (edgeSetAt v)
  rw [card_edgeSetAt u, card_edgeSetAt v, edgeSetAt_inter_eq huv, Finset.card_singleton] at h
  omega

private lemma probReal_edgeState_false_finset {n : ℕ}
    (μX : Measure Pt) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (F : Finset (Edge n)) :
    (graphMeasure μX μW (fun _ : Edge n ↦ p)).real
        {ω | ∀ e ∈ F, edgeState ω e = false} = (1 - p) ^ F.card := by
  classical
  have := isProbabilityMeasure_bernoulliBoolMeasure hp
  let πB : Measure (Edge n → Bool) := Measure.pi fun _ : Edge n ↦ bernoulliBoolMeasure p
  have hmp : MeasurePreserving (fun ω : GraphConfig n Pt ↦ edgeState ω)
      (graphMeasure μX μW (fun _ : Edge n ↦ p)) πB :=
    measurePreserving_fst.comp (measurePreserving_splitConfig μX μW fun _ ↦ hp)
  let box : Edge n → Set Bool := fun e ↦ if e ∈ F then {false} else univ
  have hbox_meas : MeasurableSet (univ.pi box) :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  have hpre : {ω : GraphConfig n Pt | ∀ e ∈ F, edgeState ω e = false} =
      (fun ω ↦ edgeState ω) ⁻¹' (univ.pi box) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, box]
    refine forall_congr' fun e ↦ ?_
    by_cases h : e ∈ F <;> simp [h]
  have hprod : πB (univ.pi box) = ENNReal.ofReal ((1 - p) ^ F.card) := by
    rw [Measure.pi_pi]
    have hite : ∀ e : Edge n, bernoulliBoolMeasure p (box e) =
        if e ∈ F then ENNReal.ofReal (1 - p) else 1 := fun e ↦ by
      dsimp [box]
      split_ifs
      · exact bernoulliBoolMeasure_singleton_false p
      · exact measure_univ
    simp_rw [hite, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    exact (ENNReal.ofReal_pow (sub_nonneg.mpr hp.2) F.card).symm
  rw [hpre, measureReal_def, hmp.measure_preimage hbox_meas.nullMeasurableSet, hprod,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp.2) F.card)]

private lemma not_isolated_of_connected {n : ℕ} (hn : 2 ≤ n)
    {ω : GraphConfig n Pt} (hconn : ω ∈ eventConn (∅ : Finset (Fin n))) (v : Fin n) :
    ¬ ∀ e ∈ edgeSetAt v, edgeState ω e = false := by
  intro hiso
  rw [connected_iff_eventConn_empty] at hconn
  have : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by norm_num)⟩⟩
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨w⟩ := hconn.preconnected v u
  obtain ⟨hadj, he⟩ := w.adj_snd (SimpleGraph.Walk.not_nil_of_ne huv.symm)
  have hf := hiso (mkEdge v w.snd hadj)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v w.snd⟩)
  rw [he] at hf
  exact Bool.noConfusion hf

private lemma probReal_eventConn_le_isolated_chebyshev {n : ℕ} (hn : 2 ≤ n)
    (μX : Measure Pt) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
    let m := (n : ℝ) * (1 - p) ^ (n - 1)
    0 < m ∧ P.real (eventConn (∅ : Finset (Fin n))) ≤ 1 / m + p / (1 - p) := by
  classical
  intro P m
  have hpIcc : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp
  have := isProbabilityMeasure_graphMeasure μX μW hpIcc
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : 0 < m := mul_pos hn_pos (pow_pos h1p_pos _)
  refine ⟨hm_pos, ?_⟩
  let A : Fin n → Set (GraphConfig n Pt) := fun v ↦ {ω | ∀ e ∈ edgeSetAt v, edgeState ω e = false}
  have hA_meas : ∀ v : Fin n, MeasurableSet (A v) := fun v ↦ by
    rw [show A v = ⋂ e ∈ edgeSetAt v, (fun ω : GraphConfig n Pt ↦ edgeState ω e) ⁻¹' {false} from
      Set.ext fun ω ↦ by simp [A]]
    exact Finset.measurableSet_biInter _ fun e _ ↦
      (MeasurableSet.of_discrete (s := {false})).preimage (measurable_edgeState e)
  let Z : Fin n → GraphConfig n Pt → ℝ := fun v ↦ (A v).indicator 1
  have hZ_meas : ∀ v : Fin n, Measurable (Z v) :=
    fun v ↦ measurable_const.indicator (hA_meas v)
  have hZ_memLp : ∀ v : Fin n, MemLp (Z v) 2 P := fun v ↦
    memLp_of_bounded (a := 0) (b := 1)
      (ae_of_all _ fun ω ↦ by by_cases h : ω ∈ A v <;> simp [Z, h])
      (hZ_meas v).aestronglyMeasurable 2
  have hZ_mul : ∀ u v : Fin n, (fun ω ↦ Z u ω * Z v ω) = (A u ∩ A v).indicator 1 := by
    intro u v
    ext ω
    dsimp [Z]
    by_cases hu : ω ∈ A u <;> by_cases hv : ω ∈ A v <;> simp [hu, hv]
  let I : GraphConfig n Pt → ℝ := fun ω ↦ ∑ v : Fin n, Z v ω
  have hI_memLp : MemLp I 2 P := memLp_finsetSum Finset.univ fun v _ ↦ hZ_memLp v
  have hZ_int : ∀ v : Fin n, ∫ ω, Z v ω ∂P = (1 - p) ^ (n - 1) := fun v ↦ by
    rw [show Z v = (A v).indicator 1 from rfl, integral_indicator_one (hA_meas v),
      probReal_edgeState_false_finset μX μW (Ioo_subset_Icc_self hp) (edgeSetAt v),
      card_edgeSetAt]
  have hI_mean : ∫ ω, I ω ∂P = m := by
    rw [integral_finsetSum Finset.univ fun v _ ↦ (hZ_memLp v).integrable one_le_two]
    simp only [hZ_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, m]
  have hZZ_int : ∀ u v : Fin n, ∫ ω, Z u ω * Z v ω ∂P = P.real (A u ∩ A v) := fun u v ↦ by
    rw [hZ_mul, integral_indicator_one ((hA_meas u).inter (hA_meas v))]
  have hI_sq_int : ∫ ω, I ω ^ 2 ∂P ≤ m + m ^ 2 / (1 - p) := by
    have heq_sq : (fun ω ↦ I ω ^ 2) = fun ω ↦ ∑ u : Fin n, ∑ v : Fin n, Z u ω * Z v ω := by
      ext ω
      simp only [I, sq, Finset.sum_mul_sum]
    have hint_uv : ∀ u v : Fin n, Integrable (fun ω ↦ Z u ω * Z v ω) P := fun u v ↦ by
      rw [hZ_mul]
      exact (integrable_const (1 : ℝ)).indicator ((hA_meas u).inter (hA_meas v))
    rw [heq_sq, integral_finsetSum Finset.univ fun u _ ↦
      integrable_finsetSum Finset.univ fun v _ ↦ hint_uv u v]
    have hsum_u : ∀ u : Fin n, (∫ ω, ∑ v : Fin n, Z u ω * Z v ω ∂P) ≤
        (1 - p) ^ (n - 1) + (n : ℝ) * (((1 - p) ^ (n - 1)) ^ 2 / (1 - p)) := by
      intro u
      rw [integral_finsetSum Finset.univ fun v _ ↦ hint_uv u v]
      simp_rw [hZZ_int]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), inter_self,
        probReal_edgeState_false_finset μX μW (Ioo_subset_Icc_self hp) (edgeSetAt u),
        card_edgeSetAt]
      have hoff : ∀ v ∈ Finset.univ.erase u,
          P.real (A u ∩ A v) = ((1 - p) ^ (n - 1)) ^ 2 / (1 - p) := fun v hv ↦ by
        have hinter : A u ∩ A v =
            {ω | ∀ e ∈ edgeSetAt u ∪ edgeSetAt v, edgeState ω e = false} := by
          ext ω
          simp [A, Finset.mem_union, or_imp, forall_and]
        rw [hinter, probReal_edgeState_false_finset μX μW (Ioo_subset_Icc_self hp),
          card_edgeSetAt_union hn (Finset.ne_of_mem_erase hv).symm]
        refine (eq_div_iff h1p_pos.ne').mpr ?_
        rw [← pow_succ, show 2 * n - 3 + 1 = (n - 1) * 2 by omega, pow_mul]
      rw [Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_fin, nsmul_eq_mul]
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      linarith [mul_le_mul_of_nonneg_right hcast
        (div_nonneg (sq_nonneg ((1 - p) ^ (n - 1))) h1p_pos.le)]
    refine (Finset.sum_le_sum fun u _ ↦ hsum_u u).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, m]
    ring
  have hvar : variance I P ≤ m + (p / (1 - p)) * m ^ 2 := by
    rw [variance_eq_sub hI_memLp]
    change ∫ ω, I ω ^ 2 ∂P - (∫ ω, I ω ∂P) ^ 2 ≤ _
    rw [hI_mean]
    have halg : m ^ 2 / (1 - p) - m ^ 2 = (p / (1 - p)) * m ^ 2 := by
      field_simp [h1p_pos.ne']
      ring
    linarith
  have hsub_conn :
      eventConn (∅ : Finset (Fin n)) ⊆ {ω : GraphConfig n Pt | m ≤ |I ω - m|} := by
    intro ω hconn
    have hI0 : I ω = 0 := Finset.sum_eq_zero fun v _ ↦ by
      have hnot : ω ∉ A v := not_isolated_of_connected hn hconn v
      simp [Z, hnot]
    rw [mem_ofPred_eq, hI0, zero_sub, abs_neg, abs_of_pos hm_pos]
  have hcheb :
      P {ω : GraphConfig n Pt | m ≤ |I ω - m|} ≤ ENNReal.ofReal (variance I P / m ^ 2) := by
    simpa only [← hI_mean] using meas_ge_le_variance_div_sq hI_memLp hm_pos
  have hreal_cheb : P.real {ω : GraphConfig n Pt | m ≤ |I ω - m|} ≤ 1 / m + p / (1 - p) := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
    have hdiv : (m + (p / (1 - p)) * m ^ 2) / m ^ 2 = 1 / m + p / (1 - p) := by
      field_simp [hm_pos.ne']
    exact (div_le_div_of_nonneg_right hvar (sq_nonneg m)).trans_eq hdiv
  exact (measureReal_mono hsub_conn).trans hreal_cheb

private lemma tendsto_nat_mul_exp_neg_rpow {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-θ * (n : ℝ) ^ c)) atTop (nhds 0) := by
  have hy : Tendsto (fun n : ℕ ↦ θ * (n : ℝ) ^ c) atTop atTop :=
    Tendsto.const_mul_atTop hθ ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop)
  have hbase : Tendsto (fun y : ℝ ↦ y ^ (1 / c) * Real.exp (-y)) atTop (nhds 0) := by
    simpa [neg_one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / c) 1 zero_lt_one
  have hcomp : Tendsto (fun n : ℕ ↦ θ ^ (-(1 / c)) *
      ((θ * (n : ℝ) ^ c) ^ (1 / c) * Real.exp (-(θ * (n : ℝ) ^ c)))) atTop (nhds 0) := by
    simpa using (hbase.comp hy).const_mul (θ ^ (-(1 / c)))
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hn_nn : (0 : ℝ) ≤ n := by positivity
  rw [Real.mul_rpow hθ.le (Real.rpow_nonneg hn_nn c), ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add hθ, neg_add_cancel, Real.rpow_zero, one_mul,
    ← Real.rpow_mul hn_nn, mul_one_div_cancel hc.ne', Real.rpow_one, neg_mul]

private lemma mastCost_spatialZero_le {n : ℕ} (hn : 1 ≤ n)
    {ω : GraphConfig n Pt} (hW : ∀ e : Edge n, edgeWeight ω e = 1) :
    mastCost (spatialMastFactor 0) ω ≤ ((n - 1 : ℕ) : ℝ) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [mastCost_def]
  obtain ⟨C, T, _, _, hT, hsum⟩ := mem_largestCompTreeCosts_iff.mp
    (maxSpanningTreeCost_mem_largestCompTreeCosts (randomGraph ω)
      (edgeCostFn (spatialMastFactor 0) ω))
  rw [hsum]
  have hterm : ∀ e ∈ T.edgeFinset,
      edgeCostFn (spatialMastFactor 0) ω (Sym2.map Subtype.val e) ≤ 1 := by
    intro e _
    refine Sym2.ind (fun u v ↦ ?_) e
    simp only [Sym2.map_mk]
    by_cases huv : u.1 = v.1
    · simp [huv]
    · rw [edgeCostFn_mk (spatialMastFactor_symm 0) ω huv, spatialMastFactor_def, neg_zero,
        Real.rpow_zero, hW (mkEdge u.1 v.1 huv), one_mul]
  have hcs : Fintype.card C.supp ≤ n :=
    (Fintype.card_subtype_le (· ∈ (C.supp : Set (Fin n)))).trans_eq (Fintype.card_fin n)
  have hle : T.edgeFinset.card ≤ n - 1 := by
    have := hT.card_edgeFinset
    omega
  calc
    ∑ e ∈ T.edgeFinset, edgeCostFn (spatialMastFactor 0) ω (Sym2.map Subtype.val e)
      ≤ ∑ _e ∈ T.edgeFinset, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (T.edgeFinset.card : ℝ) := by simp
    _ ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle

/-- **Counterexample to the literal single-`\theta` spatial MAST lower bound**:
fixing uniform vertex marks on `unitSquare`, deterministic edge weights `W = 1`
(`Measure.dirac 1`), `α = 0`, and `δ₀ = δ₁ = 1`, all standing density and weight-moment
assumptions hold, yet for every single constant `θ > 0` there is a sequence `pSeq n → 0`
eventually satisfying `pSeq n ∈ Ioo 0 1` and `θ * Real.log n / n ≤ pSeq n` for which the
lower-bound inequality with the same constant `θ` strictly fails (`pSeq n = θ * Real.log n / n`
when `θ < 1`, and `pSeq n = 1 / Real.sqrt n` when `1 ≤ θ`). -/
theorem thm_spat_mast_a_single_theta_counterexample :
    let μX : Measure Pt := volume.restrict unitSquare
    let μW : Measure ℝ := Measure.dirac (1 : ℝ)
    HasBoundedUnitSquareDensity μX (fun _ ↦ 1) 1 1 ∧
      μW (Iic 0) = 0 ∧
      Integrable (fun w : ℝ ↦ w ^ 2) μW ∧
      (1 : ℝ) ≤ (∫ w, w ∂μW) ^ 2 ∧
      ∫ w, w ^ 2 ∂μW ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → ∃ pSeq : ℕ → ℝ,
        Tendsto pSeq atTop (nhds 0) ∧
        ∀ᶠ n in atTop,
          pSeq n ∈ Ioo (0 : ℝ) 1 ∧
          θ * Real.log n / n ≤ pSeq n ∧
          (graphMeasure μX μW (fun _ : Edge n ↦ pSeq n)).real
              (eventConn ∅ ∩
                {ω | θ * (n : ℝ) * ((n : ℝ) * pSeq n) ^ ((0 : ℝ) / 2) ≤
                  mastCost (spatialMastFactor 0) ω}) <
            1 - Real.exp (-θ * (n : ℝ) * pSeq n) - (n : ℝ) * Real.exp (-θ / pSeq n) := by
  intro μX μW
  refine ⟨hasBoundedUnitSquareDensity_uniform, by simp [μW], integrable_dirac (by simp),
    by simp [μW], by simp [μW], fun θ hθ ↦ ?_⟩
  have hlog_sqrt_lim :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  by_cases hθ_lt : θ < 1
  · let pSeq : ℕ → ℝ := fun n ↦ θ * Real.log n / n
    have hp_tend : Tendsto pSeq atTop (nhds 0) := by
      have h := (((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop).const_mul θ
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      simp [pSeq, Real.rpow_one, mul_div_assoc']
    refine ⟨pSeq, hp_tend, ?_⟩
    have hp_small : ∀ᶠ n : ℕ in atTop, pSeq n < (1 - θ) / 2 :=
      hp_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (1 - θ) / 2))
    have hlog_sqrt : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      filter_upwards [hlog_sqrt_lim.eventually (gt_mem_nhds one_pos),
        eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      exact ((div_lt_one (Real.rpow_pos_of_pos hn_pos _)).mp hn).le
    let c : ℝ := 2 * θ / (1 + θ)
    have hc_lt : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hinv_m_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * (1 - pSeq n) ^ (n - 1)))
        atTop (nhds 0) := by
      have hpow_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - c))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (sub_pos.mpr hc_lt)).comp tendsto_natCast_atTop_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_tend ?_ ?_
      · filter_upwards [eventually_ge_atTop 2, hp_small] with n _ hps
        have h1p : 0 < 1 - pSeq n := by linarith
        positivity
      · filter_upwards [eventually_ge_atTop 2, hp_small] with n hn2 hps
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hlog2 : 0 < Real.log n :=
          (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hn2))
        have hp_nn : 0 ≤ pSeq n := div_nonneg (mul_nonneg hθ.le hlog2.le) hn_pos.le
        have h1p_ge : (1 + θ) / 2 ≤ 1 - pSeq n := by linarith
        have h1p_pos : 0 < 1 - pSeq n := by linarith
        have hlog_inv := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1p_pos)
        rw [one_div, Real.log_inv] at hlog_inv
        have hsub : (1 - pSeq n)⁻¹ - 1 = pSeq n / (1 - pSeq n) := by
          rw [inv_eq_one_div, div_sub_one h1p_pos.ne', sub_sub_cancel]
        have hlog_ge : -(pSeq n / (1 - pSeq n)) ≤ Real.log (1 - pSeq n) := by linarith
        have hp_div_le : pSeq n / (1 - pSeq n) ≤ c * (Real.log n / n) := by
          refine (div_le_div_of_nonneg_left hp_nn (by linarith) h1p_ge).trans_eq ?_
          dsimp [pSeq, c]
          field_simp [(by linarith : 1 + θ ≠ 0), hn_pos.ne']
        have hm_le : -c * Real.log n ≤ ((n - 1 : ℕ) : ℝ) * Real.log (1 - pSeq n) := by
          have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
          have h1 : ((n - 1 : ℕ) : ℝ) * (pSeq n / (1 - pSeq n)) ≤ c * Real.log n := by
            calc ((n - 1 : ℕ) : ℝ) * (pSeq n / (1 - pSeq n))
                ≤ (n : ℝ) * (c * (Real.log n / n)) :=
                  mul_le_mul hn1 hp_div_le (div_nonneg hp_nn h1p_pos.le) hn_pos.le
              _ = c * Real.log n := by field_simp [hn_pos.ne']
          nlinarith [mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg (n - 1))]
        have hexp_le : (n : ℝ) ^ (-c) ≤ (1 - pSeq n) ^ (n - 1) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n) (-c)]
          refine (Real.exp_le_exp.mpr hm_le).trans_eq ?_
          rw [Real.exp_nat_mul, Real.exp_log h1p_pos]
        have hm_ge : (n : ℝ) ^ (1 - c) ≤ (n : ℝ) * (1 - pSeq n) ^ (n - 1) := by
          rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
          exact mul_le_mul_of_nonneg_left hexp_le hn_pos.le
        rw [Real.rpow_neg hn_pos.le, ← one_div]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _) hm_ge
    have hcheb_tend : Tendsto (fun n : ℕ ↦
        1 / ((n : ℝ) * (1 - pSeq n) ^ (n - 1)) + pSeq n / (1 - pSeq n)) atTop (nhds 0) := by
      simpa using hinv_m_tend.add ((hp_tend.div (tendsto_const_nhds.sub hp_tend)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)).congr fun _ ↦ rfl)
    have h1_tend : Tendsto (fun n : ℕ ↦ Real.exp (-θ * (n : ℝ) * pSeq n)) atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(θ ^ 2))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (sq_pos_of_pos hθ)).comp tendsto_natCast_atTop_atTop
      refine hpow.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      rw [Real.rpow_def_of_pos hn_pos]
      congr 1
      dsimp [pSeq]
      field_simp [hn_pos.ne']
    have h2_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-θ / pSeq n)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_nat_mul_exp_neg_rpow one_pos (by norm_num : (0 : ℝ) < 1 / 2))
        (Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 2, hlog_sqrt] with n hn2 hls
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog2 : 0 < Real.log n :=
        (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hn2))
      have hsq_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / Real.log n := by
        rw [le_div_iff₀ hlog2]
        refine (mul_le_mul_of_nonneg_left hls (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
        rw [← Real.rpow_add hn_pos]
        norm_num
      have heq : -θ / pSeq n = -((n : ℝ) / Real.log n) := by
        dsimp [pSeq]
        field_simp [hθ.ne', hn_pos.ne', hlog2.ne']
      have hexp_le : -θ / pSeq n ≤ -(1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hn_pos.le
    have hrhs_tend : Tendsto (fun n : ℕ ↦
        1 - Real.exp (-θ * (n : ℝ) * pSeq n) - (n : ℝ) * Real.exp (-θ / pSeq n))
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub h1_tend).sub h2_tend
    filter_upwards [eventually_ge_atTop 2, hp_small,
      hcheb_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hrhs_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hn2 hps hcheb hrhs
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog2 : 0 < Real.log n :=
      (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hn2))
    have hp_Ioo : pSeq n ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (mul_pos hθ hlog2) hn_pos, hps.trans (by linarith)⟩
    refine ⟨hp_Ioo, le_rfl, ?_⟩
    have := isProbabilityMeasure_graphMeasure μX μW fun _ : Edge n ↦ Ioo_subset_Icc_self hp_Ioo
    have hconn_le := (probReal_eventConn_le_isolated_chebyshev hn2 μX μW hp_Ioo).2
    have hsub_le : (graphMeasure μX μW (fun _ : Edge n ↦ pSeq n)).real
        (eventConn ∅ ∩ {ω | θ * (n : ℝ) * ((n : ℝ) * pSeq n) ^ ((0 : ℝ) / 2) ≤
          mastCost (spatialMastFactor 0) ω}) ≤
        (graphMeasure μX μW (fun _ : Edge n ↦ pSeq n)).real (eventConn ∅) :=
      measureReal_mono inter_subset_left
    linarith
  · have hθ_ge : 1 ≤ θ := not_lt.mp hθ_lt
    let pSeq : ℕ → ℝ := fun n ↦ 1 / Real.sqrt n
    have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ (Real.sqrt_eq_rpow n).symm
    have hp_tend : Tendsto pSeq atTop (nhds 0) := by
      simpa [pSeq, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_atTop
    refine ⟨pSeq, hp_tend, ?_⟩
    have hlog_bd : ∀ᶠ n : ℕ in atTop, θ * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      filter_upwards [hlog_sqrt_lim.eventually (gt_mem_nhds (inv_pos.mpr hθ)),
        eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 := mul_lt_mul_of_pos_left
        ((div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hn) hθ
      rw [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul, ← Real.sqrt_eq_rpow] at h1
      exact h1.le
    have h1_tend : Tendsto (fun n : ℕ ↦ Real.exp (-θ * (n : ℝ) * pSeq n)) atTop (nhds 0) := by
      refine (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (hsqrt_atTop.const_mul_atTop hθ))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hdiv : (n : ℝ) / Real.sqrt n = Real.sqrt n :=
        (div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne').mpr (Real.mul_self_sqrt hn_pos.le).symm
      change Real.exp (-(θ * Real.sqrt n)) = Real.exp (-θ * (n : ℝ) * (1 / Real.sqrt n))
      rw [neg_mul, neg_mul, mul_one_div, mul_div_assoc, hdiv]
    have h2_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-θ / pSeq n)) atTop (nhds 0) := by
      refine (tendsto_nat_mul_exp_neg_rpow hθ (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      congr 2
      rw [show pSeq n = (Real.sqrt n)⁻¹ from one_div _, div_inv_eq_mul, Real.sqrt_eq_rpow]
    have hrhs_tend : Tendsto (fun n : ℕ ↦
        1 - Real.exp (-θ * (n : ℝ) * pSeq n) - (n : ℝ) * Real.exp (-θ / pSeq n))
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub h1_tend).sub h2_tend
    filter_upwards [eventually_ge_atTop 2, hlog_bd,
      hrhs_tend.eventually (lt_mem_nhds zero_lt_one)] with n hn2 hlog hrhs
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_gt1 : 1 < Real.sqrt (n : ℝ) :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := zero_lt_one.trans hsqrt_gt1
    have hp_Ioo : pSeq n ∈ Ioo (0 : ℝ) 1 :=
      ⟨one_div_pos.mpr hsqrt_pos, (div_lt_one hsqrt_pos).mpr hsqrt_gt1⟩
    have hp_lb : θ * Real.log n / n ≤ pSeq n := by
      refine (div_le_div_of_nonneg_right hlog hn_pos.le).trans_eq ?_
      dsimp [pSeq]
      rw [div_eq_div_iff hn_pos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hn_pos.le]
    refine ⟨hp_Ioo, hp_lb, ?_⟩
    have hpE : ∀ _ : Edge n, pSeq n ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp_Ioo
    let P := graphMeasure μX μW (fun _ : Edge n ↦ pSeq n)
    have := isProbabilityMeasure_graphMeasure μX μW hpE
    have hae_w : ∀ᵐ ω ∂P, ∀ e : Edge n, edgeWeight ω e = 1 :=
      eventually_all.mpr fun e ↦ ae_iff.mpr <| by
        change P ((fun ω ↦ edgeWeight ω e) ⁻¹' {(1 : ℝ)}ᶜ) = 0
        rw [← Measure.map_apply (measurable_edgeWeight e) (MeasurableSet.singleton 1).compl,
          (hasLaw_edgeWeight μX μW hpE e).map_eq,
          Measure.dirac_apply' _ (MeasurableSet.singleton 1).compl]
        simp
    have hzero : P (eventConn ∅ ∩
        {ω | θ * (n : ℝ) * ((n : ℝ) * pSeq n) ^ ((0 : ℝ) / 2) ≤
          mastCost (spatialMastFactor 0) ω}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae_w)
      intro ω ⟨_, hcost⟩ hW
      have hle := mastCost_spatialZero_le (by omega : 1 ≤ n) hW
      have hcast : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
      rw [mem_ofPred_eq, zero_div, Real.rpow_zero, mul_one] at hcost
      have htn : (n : ℝ) ≤ θ * (n : ℝ) := by nlinarith
      linarith
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
    linarith

end Papers.arxiv_2609_26162
end
