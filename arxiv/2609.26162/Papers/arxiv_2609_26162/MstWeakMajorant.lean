module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_26162.RandomMarkedGraph

import Papers.arxiv_2609_26162.MstLightSubgraph
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Bridgeless MST Fourth-Moment Majorant (`arXiv:2609.26162`, Section 8)

Second-moment peeling estimates and the deterministic bridgeless MST majorant `bridgelessMaj` with
its fourth-moment bound (`fourth_moment_bridgelessMaj_le`) used in `MstWeak.lean` for Efron–Stein
bad-event truncation.

## Main declarations

- `sq_sum_le_card_mul_sum_sq`: Cauchy–Schwarz sum inequality `(∑ f) ^ 2 ≤ card * ∑ f ^ 2`.
- `integrable_sq_of_rpow_ge_two`: second-moment integrability and bound from `|w| ^ s` (`s ≥ 2`).
- `second_moment_sum_edgeCostFn_le`: `L^2` and second-moment bound on `∑ e, edgeCostFn r ω e.1`.
- `bridgelessMaj`, `bridgelessMaj_def`: pairwise square-root sum over distinct edges bounding MST
  costs on bridgeless graphs.
- `fourth_moment_bridgelessMaj_le`: second- and fourth-moment bounds for `bridgelessMaj`.
- `minSpanningTreeCost_le_bridgelessMaj`: deterministic upper bound on `minSpanningTreeCost` by
  `bridgelessMaj` on bridgeless graphs.

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162v1`):
  - Section 8 (lines 1650–1705): fourth-moment Efron–Stein majorant on bad configurations.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Second-Moment Peeling and Bridgeless MST Fourth-Moment Majorant -/

/-- Cauchy–Schwarz sum inequality `(∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2`. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmid : (∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum] at h0
  linarith

/-- Second-moment integrability and bound `∫ w ^ 2 ≤ 1 + B` from `∫ |w| ^ s ≤ B` for `s ≥ 2`. -/
theorem integrable_sq_of_rpow_ge_two {μW : Measure ℝ} [IsProbabilityMeasure μW]
    {s B : ℝ} (hs : 2 ≤ s) (hW_int : Integrable (fun w ↦ |w| ^ s) μW)
    (hW_mom : ∫ w, |w| ^ s ∂μW ≤ B) :
    Integrable (fun w : ℝ ↦ w ^ 2) μW ∧ ∫ w : ℝ, w ^ 2 ∂μW ≤ 1 + B := by
  have hpt : ∀ w : ℝ, w ^ 2 ≤ 1 + |w| ^ s := fun w ↦ by
    rw [← sq_abs, ← Real.rpow_two]
    by_cases h1 : |w| ≤ 1
    · exact (Real.rpow_le_one (abs_nonneg w) h1 zero_le_two).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg w) s))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hs).trans
        (le_add_of_nonneg_left zero_le_one)
  have hrhs : Integrable (fun w ↦ 1 + |w| ^ s) μW := (integrable_const 1).add hW_int
  have hint : Integrable (fun w : ℝ ↦ w ^ 2) μW := hrhs.mono'
    (measurable_id.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (sq_nonneg w)]; exact hpt w)
  refine ⟨hint, (integral_mono hint hrhs hpt).trans ?_⟩
  rw [integral_add (integrable_const 1) hW_int, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact add_le_add le_rfl hW_mom

private lemma lintegral_edgeCostFn_sq_peel {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r)) (hr_symm : ∀ x y, r x y = r y x)
    {B : ℝ} (hB : 0 ≤ B) (hW2 : ∫ w : ℝ, w ^ 2 ∂μW ≤ 1 + B)
    (hW2_int : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    (hr_int2 : ∀ x : S, Integrable (fun y ↦ (r x y) ^ 2) μX ∧ ∫ y, (r x y) ^ 2 ∂μX ≤ B)
    {g : GraphConfig n S → ℝ≥0∞} (hg_m : Measurable g) {u w : Fin n} (huw : u ≠ w)
    (hg_e : ∀ ω y, g (Function.update ω (.inr (mkEdge u w huw)) y) = g ω)
    (hg_w : ∀ ω x, g (Function.update ω (.inl w) x) = g ω) :
    ∫⁻ ω, g ω * ENNReal.ofReal (edgeCostFn r ω (mkEdge u w huw).1 ^ 2) ∂graphMeasure μX μW pEdge ≤
      ENNReal.ofReal (B * (1 + B)) * ∫⁻ ω, g ω ∂graphMeasure μX μW pEdge := by
  classical
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  have := isProbabilityMeasure_bernoulliBoolMeasure (hp (mkEdge u w huw))
  let coord := graphCoordMeasure μX μW pEdge; let e := mkEdge u w huw
  have hm_gc : Measurable fun ω ↦ g ω * ENNReal.ofReal (edgeCostFn r ω e.1 ^ 2) :=
    hg_m.mul (((measurable_edgeCostFn hr_meas e.1).pow_const 2).ennreal_ofReal)
  have hm_gr : Measurable fun ω ↦
      g ω * ENNReal.ofReal (r (vertexMark ω u) (vertexMark ω w) ^ 2) :=
    hg_m.mul (((hr_meas.comp ((measurable_vertexMark u).prodMk
      (measurable_vertexMark w))).pow_const 2).ennreal_ofReal)
  have hW_le : ∫⁻ y : Bool × ℝ, ENNReal.ofReal (y.2 ^ 2) ∂(bernoulliBoolMeasure (pEdge e)).prod μW ≤
      ENNReal.ofReal (1 + B) := by
    rw [lintegral_prod _ ((measurable_snd.pow_const 2).ennreal_ofReal).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one,
      ← ofReal_integral_eq_lintegral_ofReal hW2_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hW2
  have hmsnd : Measurable fun y : Bool × ℝ ↦ ENNReal.ofReal (y.2 ^ 2) :=
    (measurable_snd.pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ ω, g ω * ENNReal.ofReal (edgeCostFn r ω e.1 ^ 2) ∂Measure.pi coord ≤
      ENNReal.ofReal (1 + B) *
        ∫⁻ ω, g ω * ENNReal.ofReal (r (vertexMark ω u) (vertexMark ω w) ^ 2) ∂Measure.pi coord := by
    rw [← TauCeti.lintegral_pi_update coord hm_gc (.inr e)]
    have hstep : ∀ ω, (∫⁻ y, g (Function.update ω (.inr e) y) *
        ENNReal.ofReal (edgeCostFn r (Function.update ω (.inr e) y) e.1 ^ 2) ∂coord (.inr e)) ≤
        (g ω * ENNReal.ofReal (r (vertexMark ω u) (vertexMark ω w) ^ 2)) *
          ENNReal.ofReal (1 + B) := fun ω ↦ by
      have heq : ∀ y : GraphFiber S n (.inr e), g (Function.update ω (.inr e) y) *
          ENNReal.ofReal (edgeCostFn r (Function.update ω (.inr e) y) e.1 ^ 2) =
          (g ω * ENNReal.ofReal (r (vertexMark ω u) (vertexMark ω w) ^ 2)) *
            ENNReal.ofReal (y.2 ^ 2) := fun y ↦ by
        rw [hg_e ω y]; change _ * ENNReal.ofReal (edgeCostFn r _ s(u, w) ^ 2) = _
        rw [edgeCostFn_mk hr_symm _ huw, vertexMark_def, vertexMark_def, edgeWeight_def,
          show mkEdge u w huw = e from rfl,
          Function.update_of_ne (show (.inl u : Fin n ⊕ Edge n) ≠ .inr e by simp),
          Function.update_of_ne (show (.inl w : Fin n ⊕ Edge n) ≠ .inr e by simp),
          Function.update_self]
        change g ω * ENNReal.ofReal ((r (vertexMark ω u) (vertexMark ω w) * y.2) ^ 2) = _
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc]
      simp_rw [heq]; change (∫⁻ y : Bool × ℝ, _ * ENNReal.ofReal (y.2 ^ 2)
        ∂(bernoulliBoolMeasure (pEdge e)).prod μW) ≤ _
      rw [lintegral_const_mul _ hmsnd]
      exact mul_le_mul_of_nonneg_left hW_le zero_le
    exact (lintegral_mono hstep).trans_eq (by rw [lintegral_mul_const _ hm_gr, mul_comm])
  have h2 : ∫⁻ ω, g ω * ENNReal.ofReal (r (vertexMark ω u) (vertexMark ω w) ^ 2)
        ∂Measure.pi coord ≤ ENNReal.ofReal B * ∫⁻ ω, g ω ∂Measure.pi coord := by
    rw [← TauCeti.lintegral_pi_update coord hm_gr (.inl w)]
    have hstep : ∀ ω, (∫⁻ x, g (Function.update ω (.inl w) x) *
        ENNReal.ofReal (r (vertexMark (Function.update ω (.inl w) x) u)
          (vertexMark (Function.update ω (.inl w) x) w) ^ 2) ∂coord (.inl w)) ≤
        g ω * ENNReal.ofReal B := fun ω ↦ by
      have heq : ∀ x : GraphFiber S n (.inl w), g (Function.update ω (.inl w) x) *
          ENNReal.ofReal (r (vertexMark (Function.update ω (.inl w) x) u)
            (vertexMark (Function.update ω (.inl w) x) w) ^ 2) =
          g ω * ENNReal.ofReal (r (vertexMark ω u) x ^ 2) := fun x ↦ by
        rw [hg_w ω x, vertexMark_def, vertexMark_def,
          Function.update_of_ne (fun h ↦ huw (Sum.inl.inj h)), Function.update_self]
        rfl
      have hmx : Measurable fun x : S ↦ ENNReal.ofReal (r (vertexMark ω u) x ^ 2) :=
        ((hr_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal
      simp_rw [heq]; change (∫⁻ x : S, g ω * ENNReal.ofReal (r (vertexMark ω u) x ^ 2) ∂μX) ≤ _
      rw [lintegral_const_mul _ hmx, ← ofReal_integral_eq_lintegral_ofReal
        (hr_int2 (vertexMark ω u)).1 (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hr_int2 (vertexMark ω u)).2)
        zero_le
    exact (lintegral_mono hstep).trans_eq (by rw [lintegral_mul_const _ hg_m, mul_comm])
  rw [graphMeasure_def]
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)).trans_eq
    (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (1 + B) B])

/-- Second-moment and `L^2` bound for the total edge-cost sum `∑ e : Edge n, edgeCostFn r ω e.1`
under `graphMeasure`. -/
theorem second_moment_sum_edgeCostFn_le {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r)) (hr_symm : ∀ x y, r x y = r y x)
    {B : ℝ} (hB : 0 < B) (hW2_int : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    (hW2 : ∫ w : ℝ, w ^ 2 ∂μW ≤ 1 + B)
    (hr_int2 : ∀ x : S, Integrable (fun y ↦ (r x y) ^ 2) μX ∧ ∫ y, (r x y) ^ 2 ∂μX ≤ B) :
    let P := graphMeasure μX μW pEdge
    MemLp (fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1) 2 P ∧
      ∫ ω, (∑ e : Edge n, edgeCostFn r ω e.1) ^ 2 ∂P ≤ (n : ℝ) ^ 4 * (B * (1 + B)) := by
  intro P; have := isProbabilityMeasure_graphMeasure μX μW hp
  have he_sq : ∀ e : Edge n, Integrable (fun ω ↦ edgeCostFn r ω e.1 ^ 2) P ∧
      ∫ ω, edgeCostFn r ω e.1 ^ 2 ∂P ≤ B * (1 + B) := fun ⟨z, hz⟩ ↦ by
    induction z using Sym2.ind with | _ u w =>
      have huw : u ≠ w := Sym2.mk_isDiag_iff.not.mp hz
      have hpeel := lintegral_edgeCostFn_sq_peel μX μW hp hr_meas hr_symm hB.le hW2 hW2_int
        hr_int2 (g := fun _ ↦ 1) measurable_const huw (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      simp only [one_mul, lintegral_const, measure_univ, mul_one] at hpeel
      exact integrable_and_integral_le_of_lintegral_le
        ((measurable_edgeCostFn hr_meas _).pow_const 2) (fun _ ↦ sq_nonneg _) (by positivity) hpeel
  have hStop_lp : MemLp (fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1) 2 P :=
    memLp_finsetSum Finset.univ fun e _ ↦
      (memLp_two_iff_integrable_sq (measurable_edgeCostFn hr_meas e.1).aestronglyMeasurable).mpr
        (he_sq e).1
  refine ⟨hStop_lp, ?_⟩
  have hrhs_int : Integrable (fun ω ↦
      (Fintype.card (Edge n) : ℝ) * ∑ e : Edge n, edgeCostFn r ω e.1 ^ 2) P :=
    (integrable_finsetSum Finset.univ fun e _ ↦ (he_sq e).1).const_mul _
  have hcard_le : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [card_edge]; exact_mod_cast Nat.choose_le_pow n 2
  calc ∫ ω, (∑ e : Edge n, edgeCostFn r ω e.1) ^ 2 ∂P
      ≤ ∫ ω, (Fintype.card (Edge n) : ℝ) * ∑ e : Edge n, edgeCostFn r ω e.1 ^ 2 ∂P :=
        integral_mono hStop_lp.integrable_sq hrhs_int fun ω ↦ by
          simpa using sq_sum_le_card_mul_sum_sq Finset.univ fun e : Edge n ↦ edgeCostFn r ω e.1
    _ = (Fintype.card (Edge n) : ℝ) * ∑ e : Edge n, ∫ ω, edgeCostFn r ω e.1 ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun e _ ↦ (he_sq e).1]
    _ ≤ (Fintype.card (Edge n) : ℝ) * ((Fintype.card (Edge n) : ℝ) * (B * (1 + B))) :=
        mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum fun e _ ↦ (he_sq e).2).trans_eq (by simp)) (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (B * (1 + B))) :=
        mul_le_mul hcard_le (mul_le_mul_of_nonneg_right hcard_le (by positivity))
          (by positivity) (sq_nonneg _)
    _ = (n : ℝ) ^ 4 * (B * (1 + B)) := by ring

/-- Pairwise square-root edge-cost sum over distinct edges, serving as a fourth-moment integrable
majorant for MST costs on bridgeless graphs. -/
def bridgelessMaj {n : ℕ} {S : Type} (r : S → S → ℝ) (ω : GraphConfig n S) : ℝ :=
  ∑ q ∈ (Finset.univ : Finset (Edge n × Edge n)).filter (fun q ↦ q.1 ≠ q.2),
    Real.sqrt (edgeCostFn r ω q.1.1 * edgeCostFn r ω q.2.1)

/-- Definitional unfolding of `bridgelessMaj`. -/
theorem bridgelessMaj_def {n : ℕ} {S : Type} (r : S → S → ℝ) (ω : GraphConfig n S) :
    bridgelessMaj r ω =
      ∑ q ∈ (Finset.univ : Finset (Edge n × Edge n)).filter (fun q ↦ q.1 ≠ q.2),
        Real.sqrt (edgeCostFn r ω q.1.1 * edgeCostFn r ω q.2.1) := by rfl

/-- Second- and fourth-moment integrability and bound `∫ bridgelessMaj^4 ≤ n^16 * (B * (1 + B))^2`
under `graphMeasure`. -/
theorem fourth_moment_bridgelessMaj_le {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r)) (hr_symm : ∀ x y, r x y = r y x)
    {B : ℝ} (hB : 0 < B) (hW2_int : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    (hW2 : ∫ w : ℝ, w ^ 2 ∂μW ≤ 1 + B)
    (hr_int2 : ∀ x : S, Integrable (fun y ↦ (r x y) ^ 2) μX ∧ ∫ y, (r x y) ^ 2 ∂μX ≤ B) :
    Integrable (fun ω ↦ bridgelessMaj r ω ^ 2) (graphMeasure μX μW pEdge) ∧
      Integrable (fun ω ↦ bridgelessMaj r ω ^ 4) (graphMeasure μX μW pEdge) ∧
      ∫ ω, bridgelessMaj r ω ^ 4 ∂graphMeasure μX μW pEdge ≤
        (n : ℝ) ^ 16 * (B * (1 + B)) ^ 2 := by
  classical
  have := isProbabilityMeasure_graphMeasure μX μW hp
  let P := graphMeasure μX μW pEdge
  let pairs := (Finset.univ : Finset (Edge n × Edge n)).filter fun q ↦ q.1 ≠ q.2
  have hR_meas : Measurable (bridgelessMaj (n := n) r) := Finset.measurable_sum _ fun q _ ↦
    ((measurable_edgeCostFn hr_meas q.1.1).mul (measurable_edgeCostFn hr_meas q.2.1)).sqrt
  have hpair_int : ∀ q ∈ pairs, Integrable (fun ω ↦ edgeCostFn r ω q.1.1 ^ 2 *
      edgeCostFn r ω q.2.1 ^ 2) P ∧ ∫ ω, edgeCostFn r ω q.1.1 ^ 2 *
        edgeCostFn r ω q.2.1 ^ 2 ∂P ≤ (B * (1 + B)) ^ 2 := fun ⟨e₁, e₂⟩ hq ↦ by
    have he₁₂ : e₁ ≠ e₂ := (Finset.mem_filter.mp hq).2
    obtain ⟨z₁, hz₁⟩ := e₁; obtain ⟨z₂, hz₂⟩ := e₂
    induction z₁ using Sym2.ind with | _ u₁ v₁ =>
      induction z₂ using Sym2.ind with | _ a b =>
        have huv₁ : u₁ ≠ v₁ := Sym2.mk_isDiag_iff.not.mp hz₁
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hz₂
        have hex : ∃ u₂ w : Fin n, ∃ hu₂w : u₂ ≠ w,
            (⟨s(a, b), hz₂⟩ : Edge n) = mkEdge u₂ w hu₂w ∧ w ≠ u₁ ∧ w ≠ v₁ := by
          by_cases ha : a ≠ u₁ ∧ a ≠ v₁
          · exact ⟨b, a, hab.symm, Subtype.ext Sym2.eq_swap, ha.1, ha.2⟩
          · refine ⟨a, b, hab, rfl, fun hbu₁ ↦ ?_, fun hbv₁ ↦ ?_⟩
            · rcases not_and_or.mp ha with hau₁ | hav₁
              · rw [not_ne_iff] at hau₁; exact hab (hau₁.trans hbu₁.symm)
              · rw [not_ne_iff] at hav₁
                exact he₁₂ (Subtype.ext (by dsimp; rw [hav₁, hbu₁, Sym2.eq_swap]))
            · rcases not_and_or.mp ha with hau₁ | hav₁
              · rw [not_ne_iff] at hau₁; exact he₁₂ (Subtype.ext (by dsimp; rw [hau₁, hbv₁]))
              · rw [not_ne_iff] at hav₁; exact hab (hav₁.trans hbv₁.symm)
        obtain ⟨u₂, w, hu₂w, he₂_eq, hwu₁, hwv₁⟩ := hex
        let e₁₀ : Edge n := mkEdge u₁ v₁ huv₁
        have hpeel2 := lintegral_edgeCostFn_sq_peel μX μW hp hr_meas hr_symm hB.le hW2 hW2_int
          hr_int2 (g := fun ω ↦ ENNReal.ofReal (edgeCostFn r ω e₁₀.1 ^ 2))
          (((measurable_edgeCostFn hr_meas e₁₀.1).pow_const 2).ennreal_ofReal) hu₂w
          (fun ω y ↦ by
            have hne_inr : (.inr (mkEdge u₁ v₁ huv₁) : Fin n ⊕ Edge n) ≠
                .inr (mkEdge u₂ w hu₂w) := fun h ↦ (he₂_eq ▸ he₁₂) (Sum.inr.inj h)
            change ENNReal.ofReal (edgeCostFn r _ s(u₁, v₁) ^ 2) =
              ENNReal.ofReal (edgeCostFn r ω s(u₁, v₁) ^ 2)
            simp only [edgeCostFn_mk hr_symm _ huv₁, vertexMark_def, edgeWeight_def,
              Function.update_of_ne hne_inr,
              Function.update_of_ne (show (.inl u₁ : Fin n ⊕ Edge n) ≠ .inr _ by simp),
              Function.update_of_ne (show (.inl v₁ : Fin n ⊕ Edge n) ≠ .inr _ by simp)])
          (fun ω x ↦ by
            change ENNReal.ofReal (edgeCostFn r _ s(u₁, v₁) ^ 2) =
              ENNReal.ofReal (edgeCostFn r ω s(u₁, v₁) ^ 2)
            simp [edgeCostFn_mk hr_symm _ huv₁, vertexMark_def, edgeWeight_def,
              Ne.symm hwu₁, Ne.symm hwv₁])
        have hpeel1 := lintegral_edgeCostFn_sq_peel μX μW hp hr_meas hr_symm hB.le hW2 hW2_int
          hr_int2 (g := fun _ ↦ 1) measurable_const huv₁ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        simp only [one_mul, lintegral_const, measure_univ, mul_one] at hpeel1
        have htot : ∫⁻ ω, ENNReal.ofReal (edgeCostFn r ω e₁₀.1 ^ 2 *
            edgeCostFn r ω (mkEdge u₂ w hu₂w).1 ^ 2) ∂P ≤ ENNReal.ofReal ((B * (1 + B)) ^ 2) := by
          simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
          exact (hpeel2.trans (mul_le_mul_of_nonneg_left hpeel1 zero_le)).trans_eq
            (by rw [← ENNReal.ofReal_mul (by positivity), sq])
        rw [he₂_eq]; exact integrable_and_integral_le_of_lintegral_le
          (((measurable_edgeCostFn hr_meas _).pow_const 2).mul
            ((measurable_edgeCostFn hr_meas _).pow_const 2))
          (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity) htot
  have hcard_le : (pairs.card : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hc : (pairs.card : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) ^ 2 := by
      have h := Finset.card_le_univ pairs
      rw [Fintype.card_prod, card_edge, ← sq] at h; exact_mod_cast h
    exact hc.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.choose_le_pow n 2 : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2) 2).trans_eq
      (by ring))
  have hR4_pt : ∀ ω, bridgelessMaj r ω ^ 4 ≤ (pairs.card : ℝ) ^ 3 *
      ∑ q ∈ pairs, edgeCostFn r ω q.1.1 ^ 2 * edgeCostFn r ω q.2.1 ^ 2 := fun ω ↦ by
    let f : Edge n × Edge n → ℝ := fun q ↦ Real.sqrt (edgeCostFn r ω q.1.1 * edgeCostFn r ω q.2.1)
    change (∑ q ∈ pairs, f q) ^ 4 ≤ _
    have hs1 := sq_sum_le_card_mul_sum_sq pairs f
    have hs2 := sq_sum_le_card_mul_sum_sq pairs (fun q ↦ f q ^ 2)
    have hsq4 : ∀ q ∈ pairs, (f q ^ 2) ^ 2 ≤
        edgeCostFn r ω q.1.1 ^ 2 * edgeCostFn r ω q.2.1 ^ 2 := fun q _ ↦ by
      dsimp [f]; by_cases hnn : 0 ≤ edgeCostFn r ω q.1.1 * edgeCostFn r ω q.2.1
      · rw [Real.sq_sqrt hnn, mul_pow]
      · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnn)]
        simp [mul_nonneg (sq_nonneg _) (sq_nonneg _)]
    calc (∑ q ∈ pairs, f q) ^ 4 = ((∑ q ∈ pairs, f q) ^ 2) ^ 2 := by ring
      _ ≤ ((pairs.card : ℝ) * ∑ q ∈ pairs, f q ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hs1 2
      _ = (pairs.card : ℝ) ^ 2 * (∑ q ∈ pairs, f q ^ 2) ^ 2 := mul_pow _ _ 2
      _ ≤ (pairs.card : ℝ) ^ 2 * ((pairs.card : ℝ) * ∑ q ∈ pairs, (f q ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
      _ ≤ (pairs.card : ℝ) ^ 3 *
          ∑ q ∈ pairs, edgeCostFn r ω q.1.1 ^ 2 * edgeCostFn r ω q.2.1 ^ 2 := by
          rw [← mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsq4) (by positivity)
  have hrhs_int : Integrable (fun ω ↦ (pairs.card : ℝ) ^ 3 *
      ∑ q ∈ pairs, edgeCostFn r ω q.1.1 ^ 2 * edgeCostFn r ω q.2.1 ^ 2) P :=
    (integrable_finsetSum pairs fun q hq ↦ (hpair_int q hq).1).const_mul _
  have hR4_int : Integrable (fun ω ↦ bridgelessMaj r ω ^ 4) P := hrhs_int.mono'
    (hR_meas.pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hR4_pt ω)
  have hR2_int : Integrable (fun ω ↦ bridgelessMaj r ω ^ 2) P :=
    ((integrable_const (1 : ℝ)).add hR4_int).mono' (hR_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith only [sq_nonneg (bridgelessMaj r ω ^ 2 - 1)])
  refine ⟨hR2_int, hR4_int, (integral_mono hR4_int hrhs_int hR4_pt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum pairs fun q hq ↦ (hpair_int q hq).1]
  calc (pairs.card : ℝ) ^ 3 *
        ∑ q ∈ pairs, ∫ ω, edgeCostFn r ω q.1.1 ^ 2 * edgeCostFn r ω q.2.1 ^ 2 ∂P
      ≤ (pairs.card : ℝ) ^ 3 * ((pairs.card : ℝ) * (B * (1 + B)) ^ 2) :=
        mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum fun q hq ↦ (hpair_int q hq).2).trans_eq (by simp)) (by positivity)
    _ = (pairs.card : ℝ) ^ 4 * (B * (1 + B)) ^ 2 := by ring
    _ ≤ (n : ℝ) ^ 16 * (B * (1 + B)) ^ 2 := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 4).trans_eq (by ring)) (sq_nonneg _)

/-- Every connected bridgeless graph `G` satisfies `minSpanningTreeCost G ≤ bridgelessMaj r ω`. -/
theorem minSpanningTreeCost_le_bridgelessMaj {n : ℕ} {V : Type*} [Fintype V]
    (f : V ↪ Fin n) {G : SimpleGraph V} (hconn : G.Connected)
    (hbridge : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Connected) {S : Type} {r : S → S → ℝ}
    {ω : GraphConfig n S} (hW_nn : ∀ e, 0 ≤ edgeWeight ω e) (hr_nn : ∀ x y, 0 ≤ r x y) :
    minSpanningTreeCost G (fun e ↦ edgeCostFn r ω (Sym2.map f e)) ≤ bridgelessMaj r ω := by
  classical
  let c : Sym2 V → ℝ := fun e ↦ edgeCostFn r ω (Sym2.map f e)
  have hc : ∀ e, 0 ≤ c e := fun _ ↦ edgeCostFn_nonneg hr_nn hW_nn _
  obtain ⟨T, hTG, hT, hT_min⟩ := exists_isTree_edgeCost_eq_minSpanningTreeCost hconn c
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  rw [← hT_min, edgeCost_def]
  have htree_edge : ∀ (e₁ : Sym2 V) (he₁ : e₁ ∈ T.edgeFinset), ∃ e₂ : Edge n,
      (⟨Sym2.map f e₁, (Sym2.isDiag_map f.injective).not.mpr
        (T.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he₁))⟩ : Edge n) ≠ e₂ ∧
      c e₁ ≤ Real.sqrt (edgeCostFn r ω (Sym2.map f e₁) * edgeCostFn r ω e₂.1) := fun e₁ he₁ ↦ by
    obtain ⟨T', hTeT', hT'Ge, hT'⟩ :=
      (hbridge e₁ (edgeSet_mono hTG (mem_edgeFinset.mp he₁))).exists_isTree_le_of_le_of_isAcyclic
        (SimpleGraph.deleteEdges_mono hTG) (hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _))
    let _ : DecidableRel T'.Adj := Classical.decRel T'.Adj
    have hTe_eq : (T.deleteEdges {e₁}).edgeFinset = T.edgeFinset.erase e₁ := by
      ext x; simp [mem_edgeFinset, and_comm]
    have hsub : T.edgeFinset.erase e₁ ⊆ T'.edgeFinset := hTe_eq ▸ edgeFinset_mono hTeT'
    have hsdiff_card : (T'.edgeFinset \ T.edgeFinset.erase e₁).card = 1 := by
      have h1 := hT.card_edgeFinset; have h2 := hT'.card_edgeFinset
      have h3 := Finset.card_erase_add_one he₁
      have h4 := Finset.card_sdiff_add_card_eq_card hsub; omega
    obtain ⟨e₂, he₂_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have he₂_mem : e₂ ∈ T'.edgeFinset \ T.edgeFinset.erase e₁ :=
      he₂_eq ▸ Finset.mem_singleton_self _
    have he₂_Ge : e₂ ∈ (G.deleteEdges {e₁}).edgeSet :=
      edgeSet_mono hT'Ge (mem_edgeFinset.mp (Finset.mem_sdiff.mp he₂_mem).1)
    have he₂_ne : e₂ ≠ e₁ := by
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at he₂_Ge; exact he₂_Ge.2
    have hcost_T' : edgeCost T' c = edgeCost T c - c e₁ + c e₂ := by
      rw [edgeCost_def, edgeCost_def, ← Finset.sum_sdiff hsub, he₂_eq, Finset.sum_singleton,
        ← Finset.add_sum_erase _ _ he₁]; ring
    have hle_c : c e₁ ≤ c e₂ := by
      linarith [minSpanningTreeCost_le_edgeCost_of_isTree hconn
        (hT'Ge.trans (SimpleGraph.deleteEdges_le _)) hT' c, hT_min, hcost_T']
    refine ⟨⟨Sym2.map f e₂, (Sym2.isDiag_map f.injective).not.mpr
        (SimpleGraph.not_isDiag_of_mem_edgeSet _ he₂_Ge)⟩,
      fun h ↦ he₂_ne ((Sym2.map.injective f.injective) (congrArg Subtype.val h)).symm,
      (Real.sqrt_mul_self (hc e₁)).symm.trans_le
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle_c (hc e₁)))⟩
  let g_e : Edge n → ℝ := fun e₁ ↦
    ∑ e₂ ∈ Finset.univ.erase e₁, Real.sqrt (edgeCostFn r ω e₁.1 * edgeCostFn r ω e₂.1)
  have hT_map : ∑ e₁ ∈ T.edgeFinset, c e₁ ≤
      ∑ e₁ ∈ T.edgeFinset.attach.map
        ⟨fun e ↦ ⟨Sym2.map f e.1, (Sym2.isDiag_map f.injective).not.mpr
          (T.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp e.2))⟩,
          fun _ _ h ↦ Subtype.ext ((Sym2.map.injective f.injective) (congrArg Subtype.val h))⟩,
        g_e e₁ := by
    rw [Finset.sum_map, ← Finset.sum_attach T.edgeFinset c]
    refine Finset.sum_le_sum fun ⟨e₁, he₁⟩ _ ↦ ?_
    obtain ⟨e₂, hne, hle⟩ := htree_edge e₁ he₁; dsimp only [g_e]
    exact hle.trans (Finset.single_le_sum
      (f := fun x : Edge n ↦ Real.sqrt (edgeCostFn r ω (Sym2.map f e₁) * edgeCostFn r ω x.1))
      (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩))
  refine hT_map.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _).trans_eq ?_)
  dsimp only [g_e, bridgelessMaj]
  have herase : ∀ e₁ : Edge n, Finset.univ.erase e₁ = Finset.univ.filter (fun e₂ ↦ e₁ ≠ e₂) :=
    fun e₁ ↦ by ext e₂; simp [ne_comm]
  simp_rw [herase, Finset.sum_filter]
  exact (Fintype.sum_prod_type' fun (e₁ e₂ : Edge n) ↦ if e₁ ≠ e₂ then
    Real.sqrt (edgeCostFn r ω e₁.1 * edgeCostFn r ω e₂.1) else 0).symm

end Papers.arxiv_2609_26162
end
