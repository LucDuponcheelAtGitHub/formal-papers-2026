module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_26162.Distributions
public import Papers.arxiv_2609_26162.GraphConnectivity

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Lower MST Deviation and Effective-Light Subgraph Connectivity

Generic high-probability lower bound for minimum spanning tree cost in terms of the edge-cost
inverse cumulative distribution function (`lemma_mst_low`), together with the effective-and-light
subgraph `lightSubgraph` and its vertex-deletion connectivity and minimum-degree estimates
(`lightSubgraph_connected_and_deg`).

## Main declarations

- `two_le_of_uniformEdgeProb`, `edgeCostMeasure_Iic_zero`, `ae_edgeWeight_nonneg`,
  `measureReal_equiv_prod_slice_le`, `integrable_and_integral_le_of_lintegral_le`,
  `setIntegral_le_sqrt_of_sq_int`, `sum_pEdge_le`
- `lemma_mst_low`: lower deviation bound for `mstCost` via Efron–Stein variance of bad edges
- `lightSubgraph`, `lightSubgraph_adj`, `lightSubgraph_adj_of_symm`,
  `lightSubgraph_le_randomGraph`, `edgeCostFn_le_of_mem_lightSubgraph`, `measurable_lightSubgraph`
- `lightSubgraph_connected_and_deg`: connectivity and logarithmic minimum degree of
  `lightSubgraph` after deleting at most four vertices

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162v1`):
  - Section 8 (Lemma 5, lines 1404–1500): `lemma_mst_low`.
  - Section 8 (lines 1506–1575): `lightSubgraph`, `edgeCostFn_le_of_mem_lightSubgraph`,
    `lightSubgraph_connected_and_deg`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Measure Preliminaries and Lower MST Deviation (`lemma_mst_low`) -/

section LemmaMstLow

/-- Any `Fin n` carrying `UniformEdgeProb pEdge a₀ b₀ γ₀ p` with `1 ≤ n` satisfies `2 ≤ n`. -/
theorem two_le_of_uniformEdgeProb {n : ℕ} (hn : 1 ≤ n) {pEdge : Edge n → ℝ}
    {a₀ b₀ γ₀ p : ℝ} (hconn : UniformEdgeProb pEdge a₀ b₀ γ₀ p) : 2 ≤ n := by
  by_contra hlt; obtain rfl : n = 1 := by omega
  rcases uniformEdgeProb_iff.mp hconn with ⟨ha₀, _, _, hγ₀1, hp0, _, _, hS⟩
  have h1 := (hS 0 Finset.univ (by simp; linarith)).1
  have her : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by ext x; simp [Fin.eq_zero x]
  rw [her, Finset.sum_empty, Nat.cast_one, mul_one] at h1; linarith [mul_pos ha₀ hp0]

/-- When edge weights are almost surely positive (`μW (Set.Iic 0) = 0`) and `r` is everywhere
strictly positive, `edgeCostMeasure μX μW r` assigns measure zero to `Set.Iic 0`. -/
theorem edgeCostMeasure_Iic_zero {S : Type} [MeasurableSpace S]
    (μX : Measure S) (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Set.Iic 0) = 0) {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_pos : ∀ x y, 0 < r x y) : (edgeCostMeasure μX μW r) (Set.Iic 0) = 0 := by
  have hm : Measurable (fun q : (S × S) × ℝ ↦ r q.1.1 q.1.2 * q.2) :=
    (hr_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))).mul measurable_snd
  rw [edgeCostMeasure_def, Measure.map_apply hm measurableSet_Iic]
  exact measure_mono_null (t := Set.univ ×ˢ Set.Iic 0)
    (fun q hq ↦ ⟨trivial, nonpos_of_mul_nonpos_right hq (hr_pos q.1.1 q.1.2)⟩)
    (by rw [Measure.prod_prod, hW_pos, mul_zero])

/-- Under `μW (Set.Iic 0) = 0`, all edge weights `edgeWeight ω e` are non-negative almost
everywhere under `graphMeasure μX μW pEdge`. -/
theorem ae_edgeWeight_nonneg {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Set.Iic 0) = 0) {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂(graphMeasure μX μW pEdge), ∀ e : Edge n, 0 ≤ edgeWeight ω e := by
  rw [ae_all_iff]; intro e; rw [ae_iff, show {ω : GraphConfig n S | ¬ 0 ≤ edgeWeight ω e} =
      (fun ω ↦ edgeWeight ω e) ⁻¹' Set.Iio 0 by ext; simp,
    ← Measure.map_apply (measurable_edgeWeight e) measurableSet_Iio,
    (hasLaw_edgeWeight μX μW hp e).map_eq]
  exact measure_mono_null Set.Iio_subset_Iic_self hW_pos

private lemma markov_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_int : Integrable Z μ) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    {c : ℝ} (hc : 0 < c) {A : Set Ω} (hA : MeasurableSet A) (hle : ∀ ω ∈ A, c ≤ Z ω) :
    μ.real A ≤ (∫ ω, Z ω ∂μ) / c := by
  rw [le_div_iff₀ hc, mul_comm, show c * μ.real A = ∫ _ω in A, c ∂μ by
    rw [setIntegral_const, smul_eq_mul, mul_comm]]
  exact (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A))
    hZ_int.integrableOn hA hle).trans (setIntegral_le_integral hZ_int (ae_of_all _ hZ_nn))

/-- Disintegration bound along a measure-preserving measurable equivalence with a product of
probability spaces: if every `x ∈ E` slice has `ν.real`-measure at most `c`, then `ρ.real A` is
at most `c + μ.real Eᶜ`. -/
theorem measureReal_equiv_prod_slice_le {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {ρ : Measure γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {e : γ ≃ᵐ α × β}
    (hmp : MeasurePreserving e ρ (μ.prod ν)) {E : Set α} (hE : MeasurableSet E)
    {A : Set γ} (hA : MeasurableSet A) {c : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ x ∈ E, ν.real {y | e.symm (x, y) ∈ A} ≤ c) :
    ρ.real A ≤ c + μ.real Eᶜ := by
  have hB : MeasurableSet (e.symm ⁻¹' A) := hA.preimage e.symm.measurable
  have heq : ρ A = (μ.prod ν) (e.symm ⁻¹' A) := by
    rw [← hmp.map_eq, Measure.map_apply e.measurable hB]; congr 1; ext z; simp
  rw [measureReal_def, heq, Measure.prod_apply hB]
  have hsl : ∀ x : α, ν {y | e.symm (x, y) ∈ A} ≤ ENNReal.ofReal c + Eᶜ.indicator 1 x := fun x ↦ by
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_notMem (fun h : x ∈ Eᶜ ↦ h hx), add_zero]
      have h := ENNReal.ofReal_le_ofReal (hslice x hx)
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)] at h
    · have hxc : x ∈ Eᶜ := hx
      simp only [Set.indicator_of_mem hxc, Pi.one_apply]
      exact (prob_le_one (μ := ν)).trans le_add_self
  have hint : ∫⁻ x, ν (Prod.mk x ⁻¹' (e.symm ⁻¹' A)) ∂μ ≤ ENNReal.ofReal c + μ Eᶜ :=
    (lintegral_mono hsl).trans_eq ((lintegral_add_left measurable_const _).trans
      (by rw [lintegral_const, measure_univ, mul_one, lintegral_indicator_one hE.compl]))
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    measure_ne_top μ _⟩) hint).trans_eq ?_
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top μ _),
    ENNReal.toReal_ofReal hc, ← measureReal_def]

/-- A non-negative measurable function whose `ENNReal.ofReal` lower Lebesgue integral is bounded
by `ENNReal.ofReal C` is Bochner integrable with integral at most `C`. -/
theorem integrable_and_integral_le_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hfm : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) {C : ℝ}
    (hC : 0 ≤ C) (hle : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ C := by
  have hint : Integrable f μ := ⟨hfm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn)]

/-- Cauchy–Schwarz set-integral bound: for an integrable square-integrable random variable `Z` on a
probability space `μ` with `∫ ω, Z ω ^ 2 ∂μ ≤ M_sq` and `μ.real A ≤ δ` (`M_sq, δ > 0`),
`∫ ω in A, Z ω ∂μ ≤ Real.sqrt (M_sq * δ)`. -/
theorem setIntegral_le_sqrt_of_sq_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZi : Integrable Z μ)
    (hZ2i : Integrable (fun ω ↦ Z ω ^ 2) μ) {M_sq δ : ℝ} (hM : 0 < M_sq) (hδ : 0 < δ)
    (hZ2_le : ∫ ω, Z ω ^ 2 ∂μ ≤ M_sq) {A : Set Ω} (hA : MeasurableSet A) (hPA : μ.real A ≤ δ) :
    ∫ ω in A, Z ω ∂μ ≤ Real.sqrt (M_sq * δ) := by
  let t : ℝ := Real.sqrt (M_sq / δ); have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hM hδ)
  have hpt : ∀ ω ∈ A, Z ω ≤ Z ω ^ 2 / (2 * t) + t / 2 := fun ω _ ↦ by
    rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Z ω - t)]
  have hi_rhs : IntegrableOn (fun ω ↦ Z ω ^ 2 / (2 * t) + t / 2) A μ :=
    (hZ2i.integrableOn.div_const (2 * t)).add (integrableOn_const (hs := measure_ne_top μ A))
  calc ∫ ω in A, Z ω ∂μ ≤ ∫ ω in A, (Z ω ^ 2 / (2 * t) + t / 2) ∂μ :=
        setIntegral_mono_on hZi.integrableOn hi_rhs hA hpt
    _ = (∫ ω in A, Z ω ^ 2 ∂μ) / (2 * t) + t / 2 * μ.real A := by
        rw [integral_add (hZ2i.integrableOn.div_const _)
          (integrableOn_const (hs := measure_ne_top μ A)), integral_div, setIntegral_const,
          smul_eq_mul]; ring
    _ ≤ M_sq / (2 * t) + t / 2 * δ := add_le_add
        (div_le_div_of_nonneg_right
          ((setIntegral_le_integral hZ2i (ae_of_all _ fun _ ↦ sq_nonneg _)).trans hZ2_le)
          (by positivity))
        (mul_le_mul_of_nonneg_left hPA (by positivity))
    _ = Real.sqrt (M_sq * δ) := by
        have ht2 : M_sq = t ^ 2 * δ := by
          dsimp [t]; rw [Real.sq_sqrt (div_nonneg hM.le hδ.le), div_mul_cancel₀ _ hδ.ne']
        have hmul : t * δ = Real.sqrt (M_sq * δ) := calc
          t * δ = Real.sqrt (M_sq / δ) * Real.sqrt (δ ^ 2) := by rw [Real.sqrt_sq hδ.le]
          _ = Real.sqrt (M_sq / δ * δ ^ 2) := (Real.sqrt_mul (div_nonneg hM.le hδ.le) _).symm
          _ = Real.sqrt (M_sq * δ) := by congr 1; field_simp [hδ.ne']
        rw [← hmul, ht2]; field_simp [ht.ne']; ring

private lemma sum_incident_pEdge_eq {n : ℕ} (pEdge : Edge n → ℝ) (u : Fin n) :
    ∑ e ∈ Finset.univ.filter (fun e : Edge n ↦ u ∈ e.1), pEdge e =
      ∑ v ∈ Finset.univ.erase u, edgeProb pEdge u v := by
  refine (Finset.sum_bij (fun v hv ↦ mkEdge u v (Finset.ne_of_mem_erase hv).symm)
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u v⟩)
    (fun _ _ _ _ h ↦ Sym2.congr_right.mp (Subtype.mk.inj h)) (fun ⟨z, hz⟩ he ↦ ?_)
    (fun v hv ↦ edgeProb_of_ne pEdge (Finset.ne_of_mem_erase hv).symm)).symm
  induction z using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hz
    rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he).2 with rfl | rfl
    · exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩, Subtype.ext Sym2.eq_swap⟩

/-- Under `UniformEdgeProb pEdge a₀ b₀ γ₀ p`, twice the sum of all edge probabilities is at most
`b₀ * n ^ 2 * p`. -/
theorem sum_pEdge_le {n : ℕ} {pEdge : Edge n → ℝ} {a₀ b₀ γ₀ p : ℝ}
    (hconn : UniformEdgeProb pEdge a₀ b₀ γ₀ p) :
    2 * ∑ e : Edge n, pEdge e ≤ b₀ * (n : ℝ) ^ 2 * p := by
  rcases uniformEdgeProb_iff.mp hconn with ⟨_, _, _, hγ₀1, _, _, _, hS⟩
  have h2 : ∀ e : Edge n, 2 * pEdge e = ∑ u : Fin n, if u ∈ e.1 then pEdge e else 0 := fun e ↦ by
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ e.1) = e.1.toFinset by ext; simp,
      Finset.sum_const, Sym2.card_toFinset_of_not_isDiag e.1 e.2, nsmul_eq_mul, Nat.cast_ofNat]
  calc 2 * ∑ e : Edge n, pEdge e = ∑ e : Edge n, ∑ u : Fin n, if u ∈ e.1 then pEdge e else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ h2 e
    _ = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, edgeProb pEdge u v := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter]; exact sum_incident_pEdge_eq pEdge u
    _ ≤ ∑ _u : Fin n, b₀ * (n : ℝ) * p := Finset.sum_le_sum fun u _ ↦ (hS u Finset.univ
        (by rw [Finset.card_fin]; exact mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith))).2
    _ = b₀ * (n : ℝ) ^ 2 * p := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Under `UniformEdgeProb pEdge a₀ b₀ γ₀ p`, almost surely positive edge weights
(`μW (Set.Iic 0) = 0`), and a positive symmetric measurable mark factor `r`, there exist constants
`θ₁, θ₂ > 0` such that whenever `θ₁ * log n / n ≤ p`, `randomGraph ω` is connected and
`mstCost r ω ≥ θ₂ * n * invCdf (edgeCostMeasure μX μW r) (θ₂ / (n * p))` with probability at
least `1 - θ₁ * p`. -/
theorem lemma_mst_low {a₀ b₀ γ₀ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2) :
    ∃ θ₁ > 0, ∃ θ₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {p : ℝ} {pEdge : Edge n → ℝ},
      UniformEdgeProb pEdge a₀ b₀ γ₀ p → θ₁ * Real.log n / n ≤ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        (μW : Measure ℝ) [IsProbabilityMeasure μW], μW (Set.Iic 0) = 0 →
      ∀ {r : S → S → ℝ}, Measurable (Function.uncurry r) →
        (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) →
        (graphMeasure μX μW pEdge).real
          (eventConn ∅ ∩ {ω | mstCost r ω ≥ θ₂ * (n : ℝ) *
            invCdf (edgeCostMeasure μX μW r) (θ₂ / ((n : ℝ) * p))}) ≥ 1 - θ₁ * p := by
  let θ₂ : ℝ := min (1 / 4) (1 / (4 * b₀))
  have hθ₂ : 0 < θ₂ := lt_min (by norm_num) (by positivity)
  have hθb : θ₂ * b₀ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 4) (1 / (4 * b₀))) hb₀.le
    linarith [show 1 / (4 * b₀) * b₀ = (1 / 4 : ℝ) by field_simp [hb₀.ne']]
  obtain ⟨M₀, hM₀, N₀, hconn_b⟩ := lemma_deg_b ha₀ hb₀ hγ₀0 hγ₀1 0
  let N_min : ℕ := max N₀ 4
  let θ₁ : ℝ := max (max M₀ 2)
    (max (8 / a₀) (max (((N_min : ℝ) + 1) / Real.log 2) (1 + 2 * (4 * b₀ + 3) / (θ₂ * b₀))))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ₁ : 0 < θ₁ := lt_of_lt_of_le (lt_max_of_lt_left hM₀) (le_max_left _ _)
  refine ⟨θ₁, hθ₁, θ₂, hθ₂,
    fun {n} hn1 {p pEdge} hconn hp_lb {S} _ μX _ μW _ hW_pos {r} hr_meas hr_pos hr_symm ↦ ?_⟩
  have hn2 : 2 ≤ n := two_le_of_uniformEdgeProb hn1 hconn
  rcases uniformEdgeProb_iff.mp hconn with ⟨_, _, _, _, hp0, hp1, hpIoo, hS_cond⟩
  have hpIcc : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ Set.Ioo_subset_Icc_self (hpIoo e)
  have := isProbabilityMeasure_graphCoordMeasure μX μW hpIcc
  let P := graphMeasure μX μW pEdge
  have : IsProbabilityMeasure P := isProbabilityMeasure_graphMeasure μX μW hpIcc
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_simpleGraph⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_gt_min : N_min < n := by
    by_contra! hle
    have hθN : ((N_min : ℝ) + 1) / Real.log 2 ≤ θ₁ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hprod : (N_min : ℝ) + 1 ≤ θ₁ * Real.log n := calc
      (N_min : ℝ) + 1 = (((N_min : ℝ) + 1) / Real.log 2) * Real.log 2 := by
        field_simp [hlog2_pos.ne']
      _ ≤ θ₁ * Real.log n := mul_le_mul hθN (Real.log_le_log zero_lt_two (by exact_mod_cast hn2))
          hlog2_pos.le hθ₁.le
    have hn_le : (n : ℝ) ≤ (N_min : ℝ) := by exact_mod_cast hle
    linarith [(one_lt_div hn_pos).mpr (by linarith : (n : ℝ) < θ₁ * Real.log n)]
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ 4).trans hn_gt_min.le
  have hn4 : 4 ≤ n := (le_max_right N₀ 4).trans hn_gt_min.le
  have hlogn_ge1 : 1 ≤ Real.log n := by
    have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    exact (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hnp_ge2 : 2 ≤ (n : ℝ) * p := by
    have h := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rw [mul_div_cancel₀ _ hn_pos.ne'] at h
    nlinarith [(le_max_right M₀ 2).trans (le_max_left _ _ : max M₀ 2 ≤ θ₁)]
  let μ_cost := edgeCostMeasure μX μW r; have := isProbabilityMeasure_edgeCostMeasure μX μW hr_meas
  let z : ℝ := θ₂ / ((n : ℝ) * p); have hz0 : 0 < z := div_pos hθ₂ (by positivity)
  have hz1 : z < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [min_le_left (1 / 4) (1 / (4 * b₀))])
  let t_bad : ℝ := invCdf μ_cost z / 2
  have ht_nn : 0 ≤ t_bad := div_nonneg (invCdf_nonneg μ_cost z) zero_le_two
  have hcdf_t :=
    cdf_half_invCdf_le μ_cost (edgeCostMeasure_Iic_zero μX μW hW_pos hr_meas hr_pos) hz0 hz1
  let A : Edge n → Set (GraphConfig n S) :=
    fun e ↦ {ω | edgeState ω e = true ∧ edgeCostFn r ω e.1 ≤ t_bad}
  have hA_meas : ∀ e, MeasurableSet (A e) := fun e ↦
    ((measurableSet_singleton true).preimage (measurable_edgeState e)).inter
      ((measurableSet_Iic : MeasurableSet (Set.Iic t_bad)).preimage
        (measurable_edgeCostFn hr_meas _))
  have hA_prob_le : ∀ e : Edge n, P.real (A e) ≤ pEdge e * z := fun ⟨z_e, hz_e⟩ ↦ by
    induction z_e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hz_e; let e := mkEdge u v huv
      let S_mw : Set ((Fin n → S) × (Edge n → ℝ)) :=
        (fun mw ↦ Function.uncurry r (mw.1 u, mw.1 v) * mw.2 e) ⁻¹' Set.Iic t_bad
      have hSmw_m : MeasurableSet S_mw :=
        (measurableSet_Iic : MeasurableSet (Set.Iic t_bad)).preimage
          ((hr_meas.comp (((measurable_pi_apply u).comp measurable_fst).prodMk
            ((measurable_pi_apply v).comp measurable_fst))).mul
            ((measurable_pi_apply e).comp measurable_snd))
      have heq_A : A e = (randomGraph ⁻¹' {G | G.Adj u v}) ∩
          ((fun ω ↦ (vertexMark ω, edgeWeight ω)) ⁻¹' S_mw) := by
        ext ω
        simp only [A, S_mw, e, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          Set.mem_Iic, randomGraph_adj_of_ne ω huv, Function.uncurry_apply_pair]
        rw [show (mkEdge u v huv).1 = s(u, v) from rfl, edgeCostFn_mk hr_symm ω huv]
      have h1 : P.real (randomGraph ⁻¹' {G | G.Adj u v}) = pEdge e := by
        dsimp only [P]
        rw [show randomGraph ⁻¹' {G : SimpleGraph (Fin n) | G.Adj u v} =
          (fun ω ↦ edgeState ω e) ⁻¹' {true} by
            ext ω
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
              randomGraph_adj_of_ne ω huv, e],
          measureReal_def,
          ← Measure.map_apply (measurable_edgeState e) (measurableSet_singleton true),
          (hasLaw_edgeState μX μW hpIcc e).map_eq,
          bernoulliBoolMeasure_singleton_true, ENNReal.toReal_ofReal (hpIcc e).1]
      have h2 : P.real ((fun ω ↦ (vertexMark ω, edgeWeight ω)) ⁻¹' S_mw) ≤ z := by
        dsimp only [P]
        rw [show (fun ω : GraphConfig n S ↦ (vertexMark ω, edgeWeight ω)) ⁻¹' S_mw =
          (fun ω ↦ edgeCostFn r ω e.1) ⁻¹' Set.Iic t_bad by
            ext ω; simp [S_mw, e, edgeCostFn_mk hr_symm ω huv],
          measureReal_def,
          ← Measure.map_apply (measurable_edgeCostFn hr_meas e.1) measurableSet_Iic,
          (hasLaw_edgeCostFn μX μW hpIcc hr_meas hr_symm e).map_eq,
          ← measureReal_def, ← ProbabilityTheory.cdf_eq_real]
        exact hcdf_t
      change P.real (A e) ≤ pEdge e * z
      rw [heq_A, measureReal_def,
        (indepFun_randomGraph_mark_weight μX μW hpIcc).measure_inter_preimage_eq_mul _ S_mw
          MeasurableSet.of_discrete hSmw_m,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, h1]
      exact mul_le_mul_of_nonneg_left h2 (hpIcc e).1
  let μ₀ : ℝ := ∑ e : Edge n, P.real (A e)
  have hμ₀_le : μ₀ ≤ θ₂ * b₀ * (n : ℝ) / 2 :=
    ((Finset.sum_le_sum fun e _ ↦ hA_prob_le e).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right
        (by linarith [sum_pEdge_le hconn] : ∑ e, pEdge e ≤ b₀ * (n : ℝ) ^ 2 * p / 2)
        hz0.le).trans_eq (by dsimp [z]; field_simp [hn_pos.ne', hp0.ne']))
  let N_bad : GraphConfig n S → ℝ := fun ω ↦ ∑ e : Edge n, (A e).indicator 1 ω
  have hNbad_m : Measurable N_bad := Finset.measurable_sum _ fun e _ ↦
    (measurable_const (a := (1 : ℝ))).indicator (hA_meas e)
  have hNbad_lp : MemLp N_bad 2 P :=
    memLp_of_bounded (a := 0) (b := (Fintype.card (Edge n) : ℝ)) (ae_of_all P fun ω ↦
      ⟨Finset.sum_nonneg fun e _ ↦ by by_cases h : ω ∈ A e <;> simp [h],
        (Finset.sum_le_sum fun e _ ↦ show (A e).indicator (1 : GraphConfig n S → ℝ) ω ≤ 1 by
          by_cases h : ω ∈ A e <;> simp [h]).trans_eq (by simp)⟩)
      hNbad_m.aestronglyMeasurable 2
  have hNbad_int : ∫ ω, N_bad ω ∂P = μ₀ := by
    have hA_int : ∀ e, Integrable ((A e).indicator (1 : GraphConfig n S → ℝ)) P :=
      fun e ↦ (integrable_const (1 : ℝ)).indicator (hA_meas e)
    dsimp only [N_bad]
    rw [integral_finsetSum _ fun e _ ↦ hA_int e]
    exact Finset.sum_congr rfl fun e _ ↦ integral_indicator_one (hA_meas e)
  let gV : Fin n → GraphConfig n S → ℝ := fun v ω ↦
    ∑ e ∈ Finset.univ.filter (fun e : Edge n ↦ v ∉ e.1), (A e).indicator 1 ω
  let gE : Edge n → GraphConfig n S → ℝ := fun e ω ↦
    ∑ e' ∈ Finset.univ.erase e, (A e').indicator 1 ω
  have hgV_meas : ∀ v, Measurable (gV v) := fun v ↦ Finset.measurable_sum _ fun e _ ↦
    (measurable_const (a := (1 : ℝ))).indicator (hA_meas e)
  have hgE_meas : ∀ e, Measurable (gE e) := fun e ↦ Finset.measurable_sum _ fun e' _ ↦
    (measurable_const (a := (1 : ℝ))).indicator (hA_meas e')
  have hgV_lp : ∀ v, MemLp (gV v) 2 P := fun v ↦ memLp_finsetSum _ fun e _ ↦
    memLp_of_bounded (a := 0) (b := 1) (ae_of_all _ fun ω ↦ by
      by_cases h : ω ∈ A e <;> simp [h])
      ((measurable_const (a := (1 : ℝ))).indicator (hA_meas e)).aestronglyMeasurable 2
  have hgE_lp : ∀ e, MemLp (gE e) 2 P := fun e ↦ memLp_finsetSum _ fun e' _ ↦
    memLp_of_bounded (a := 0) (b := 1) (ae_of_all _ fun ω ↦ by
      by_cases h : ω ∈ A e' <;> simp [h])
      ((measurable_const (a := (1 : ℝ))).indicator (hA_meas e')).aestronglyMeasurable 2
  have hAe_upd_v : ∀ v (e : Edge n), v ∉ e.1 → ∀ ω ω', (∀ j, j ≠ .inl v → ω j = ω' j) →
      (A e).indicator (1 : GraphConfig n S → ℝ) ω = (A e).indicator 1 ω' :=
    fun v ⟨ze, hze⟩ hv ω ω' h ↦ by
      induction ze using Sym2.ind with | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hze
        change (A (mkEdge a b hab)).indicator (1 : GraphConfig n S → ℝ) ω =
          (A (mkEdge a b hab)).indicator (1 : GraphConfig n S → ℝ) ω'
        have hiff : ω ∈ A (mkEdge a b hab) ↔ ω' ∈ A (mkEdge a b hab) := by
          simp only [A, Set.mem_ofPred_eq, show (mkEdge a b hab).1 = s(a, b) from rfl,
            edgeCostFn_mk hr_symm _ hab, edgeState_def, vertexMark_def, edgeWeight_def,
            h (.inr (mkEdge a b hab)) (by simp), h (.inl a) (fun heq ↦ hv (by cases heq; simp)),
            h (.inl b) (fun heq ↦ hv (by cases heq; simp))]
        by_cases hω : ω ∈ A (mkEdge a b hab)
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]; rfl
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hiff.mpr hω)]
  have hAe_upd_e : ∀ e (e' : Edge n), e' ≠ e → ∀ ω ω', (∀ j, j ≠ .inr e → ω j = ω' j) →
      (A e').indicator (1 : GraphConfig n S → ℝ) ω = (A e').indicator 1 ω' :=
    fun e ⟨ze, hze⟩ hne ω ω' h ↦ by
      induction ze using Sym2.ind with | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hze
        change (A (mkEdge a b hab)).indicator (1 : GraphConfig n S → ℝ) ω =
          (A (mkEdge a b hab)).indicator (1 : GraphConfig n S → ℝ) ω'
        have hiff : ω ∈ A (mkEdge a b hab) ↔ ω' ∈ A (mkEdge a b hab) := by
          simp only [A, Set.mem_ofPred_eq, show (mkEdge a b hab).1 = s(a, b) from rfl,
            edgeCostFn_mk hr_symm _ hab, edgeState_def, vertexMark_def, edgeWeight_def,
            h (.inl a) (by simp), h (.inl b) (by simp),
            h (.inr (mkEdge a b hab)) fun heq ↦ hne (Sum.inr.inj heq)]
        by_cases hω : ω ∈ A (mkEdge a b hab)
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]; rfl
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hiff.mpr hω)]
  have hgV_indep : ∀ v ω ω', (∀ j, j ≠ .inl v → ω j = ω' j) → gV v ω = gV v ω' := fun v ω ω' h ↦
    Finset.sum_congr rfl fun e he ↦ hAe_upd_v v e (Finset.mem_filter.mp he).2 ω ω' h
  have hgE_indep : ∀ e ω ω', (∀ j, j ≠ .inr e → ω j = ω' j) → gE e ω = gE e ω' := fun e ω ω' h ↦
    Finset.sum_congr rfl fun e' he' ↦ hAe_upd_e e e' (Finset.ne_of_mem_erase he') ω ω' h
  have hvar_efr := variance_le_sum_delete_sq_of_memLp μX μW hpIcc hNbad_m hNbad_lp hgV_meas
    hgV_indep hgV_lp hgE_meas hgE_indep hgE_lp
  have hdiffE : ∀ e ω, (N_bad ω - gE e ω) ^ 2 = (A e).indicator 1 ω := fun e ω ↦ by
    have h : N_bad ω - gE e ω = (A e).indicator 1 ω := by
      dsimp [N_bad, gE]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), add_sub_cancel_right]
    rw [h]; by_cases hω : ω ∈ A e <;> simp [hω]
  have hsumE : ∑ e : Edge n, ∫ ω, (N_bad ω - gE e ω) ^ 2 ∂P = μ₀ := by
    simp_rw [hdiffE]; exact Finset.sum_congr rfl fun e _ ↦ integral_indicator_one (hA_meas e)
  have hdiffV : ∀ v ω, N_bad ω - gV v ω =
      ∑ e ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1), (A e).indicator 1 ω := fun v ω ↦ by
    dsimp [N_bad, gV]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Edge n ↦ v ∈ e.1),
      add_sub_cancel_right]
  have hind_lint : ∀ {s : Set (GraphConfig n S)}, MeasurableSet s →
      (∫⁻ ω, ENNReal.ofReal (s.indicator (1 : GraphConfig n S → ℝ) ω) ∂P) =
        ENNReal.ofReal (P.real s) := fun {s} hs ↦ by
    have h : (fun ω ↦ ENNReal.ofReal (s.indicator (1 : GraphConfig n S → ℝ) ω)) =
        s.indicator 1 := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    rw [h, lintegral_indicator_one hs, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P s)]
  have hind_pair : ∀ e₁ e₂ : Edge n, e₁ ≠ e₂ →
      P.real (A e₁ ∩ A e₂) ≤ pEdge e₂ * P.real (A e₁) := fun ⟨z₁, hz₁⟩ e₂ hne ↦ by
    induction z₁ using Sym2.ind with | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hz₁; let e₁ := mkEdge a b hab
      obtain ⟨z₂, hz₂⟩ := e₂; induction z₂ using Sym2.ind with | _ c d =>
        have hcd : c ≠ d := Sym2.mk_isDiag_iff.not.mp hz₂; let e₂ := mkEdge c d hcd
        have := isProbabilityMeasure_bernoulliBoolMeasure (hpIcc e₂)
        have h_upd : ∫⁻ ω, ENNReal.ofReal ((A e₁ ∩ A e₂).indicator 1 ω) ∂P ≤
            ENNReal.ofReal (pEdge e₂ * P.real (A e₁)) := by
          have h12 : ∀ ω, (A e₁ ∩ A e₂).indicator (1 : GraphConfig n S → ℝ) ω ≤
              (A e₁).indicator (1 : GraphConfig n S → ℝ) ω *
                (if edgeState ω e₂ = true then (1 : ℝ) else 0) := fun ω ↦ by
            by_cases h1 : ω ∈ A e₁ <;> by_cases h2 : ω ∈ A e₂
            · simp [h1, h2, h2.1]
            · rw [Set.indicator_of_notMem (fun h : ω ∈ A e₁ ∩ A e₂ ↦ h2 h.2),
                Set.indicator_of_mem h1, Pi.one_apply]
              split_ifs <;> norm_num
            · simp [h1, h2]
            · simp [h1, h2]
          have hm1 : Measurable fun ω : GraphConfig n S ↦
              ENNReal.ofReal ((A e₁).indicator 1 ω) *
                ENNReal.ofReal (if edgeState ω e₂ = true then (1 : ℝ) else 0) :=
            (((measurable_const (a := (1 : ℝ))).indicator (hA_meas e₁)).ennreal_ofReal).mul
              ((Measurable.ite ((measurableSet_singleton true).preimage (measurable_edgeState e₂))
                measurable_const measurable_const).ennreal_ofReal)
          dsimp only [P]; rw [graphMeasure_def]
          calc ∫⁻ ω, ENNReal.ofReal ((A e₁ ∩ A e₂).indicator 1 ω)
                  ∂Measure.pi (graphCoordMeasure μX μW pEdge)
              ≤ ∫⁻ ω, ENNReal.ofReal ((A e₁).indicator 1 ω) *
                  ENNReal.ofReal (if edgeState ω e₂ = true then (1 : ℝ) else 0)
                  ∂Measure.pi (graphCoordMeasure μX μW pEdge) :=
                lintegral_mono fun ω ↦ by
                  have hnn : 0 ≤ (A e₁).indicator (1 : GraphConfig n S → ℝ) ω := by
                    by_cases h : ω ∈ A e₁ <;> simp [h]
                  exact (ENNReal.ofReal_le_ofReal (h12 ω)).trans_eq (ENNReal.ofReal_mul hnn)
            _ = ∫⁻ ω, ∫⁻ (y : Bool × ℝ),
                  ENNReal.ofReal ((A e₁).indicator 1 (Function.update ω (.inr e₂) y)) *
                    ENNReal.ofReal (if y.1 = true then (1 : ℝ) else 0)
                  ∂((bernoulliBoolMeasure (pEdge e₂)).prod μW)
                  ∂Measure.pi (graphCoordMeasure μX μW pEdge) := by
                rw [← TauCeti.lintegral_pi_update (graphCoordMeasure μX μW pEdge) hm1 (.inr e₂)]
                refine lintegral_congr fun ω ↦ ?_
                rw [graphCoordMeasure_inr]
                exact lintegral_congr fun y ↦ by simp [edgeState_def, e₂]
            _ = ∫⁻ ω, ENNReal.ofReal ((A e₁).indicator 1 ω) * ENNReal.ofReal (pEdge e₂)
                  ∂Measure.pi (graphCoordMeasure μX μW pEdge) := by
                refine lintegral_congr fun ω ↦ ?_
                have hA₁_upd : ∀ y : Bool × ℝ, (A e₁).indicator (1 : GraphConfig n S → ℝ)
                    (Function.update ω (.inr e₂) y) = (A e₁).indicator 1 ω := fun y ↦
                  hAe_upd_e e₂ e₁ hne (Function.update ω (.inr e₂) y) ω
                    fun j hj ↦ Function.update_of_ne hj y ω
                simp_rw [hA₁_upd]
                have hm_fst : Measurable fun y : Bool × ℝ ↦
                    ENNReal.ofReal (if y.1 = true then (1 : ℝ) else 0) :=
                  (measurable_of_countable (fun b : Bool ↦
                    ENNReal.ofReal (if b = true then (1 : ℝ) else 0))).comp measurable_fst
                rw [lintegral_const_mul _ hm_fst]
                congr 1
                have hind_y : (fun y : Bool × ℝ ↦
                    ENNReal.ofReal (if y.1 = true then (1 : ℝ) else 0)) =
                    (({true} : Set Bool) ×ˢ Set.univ).indicator 1 := by
                  ext ⟨b, _⟩; cases b <;> simp
                rw [hind_y,
                  lintegral_indicator_one ((measurableSet_singleton true).prod MeasurableSet.univ),
                  Measure.prod_prod, measure_univ, mul_one, bernoulliBoolMeasure_singleton_true]
            _ = ENNReal.ofReal (pEdge e₂ * P.real (A e₁)) := by
                have hm_A₁ : Measurable fun ω : GraphConfig n S ↦
                    ENNReal.ofReal ((A e₁).indicator 1 ω) :=
                  ((measurable_const (a := (1 : ℝ))).indicator (hA_meas e₁)).ennreal_ofReal
                rw [lintegral_mul_const _ hm_A₁, mul_comm, ← graphMeasure_def]
                change ENNReal.ofReal (pEdge e₂) *
                  (∫⁻ ω, ENNReal.ofReal ((A e₁).indicator (1 : GraphConfig n S → ℝ) ω) ∂P) = _
                rw [hind_lint (hA_meas e₁), ← ENNReal.ofReal_mul (hpIcc e₂).1]
        rw [hind_lint ((hA_meas e₁).inter (hA_meas e₂))] at h_upd
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hpIcc e₂).1 measureReal_nonneg)).mp h_upd
  have hsumV :
      ∑ v : Fin n, ∫ ω, (N_bad ω - gV v ω) ^ 2 ∂P ≤ 2 * (2 * b₀ + 1) * (n : ℝ) * p * μ₀ := by
    have hv_bd : ∀ v : Fin n, ∫ ω, (N_bad ω - gV v ω) ^ 2 ∂P ≤
        (b₀ * (n : ℝ) * p + 1) * ∑ e ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1),
          P.real (A e) := fun v ↦ by
      let Ev := Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1)
      have heq_v : (fun ω ↦ (N_bad ω - gV v ω) ^ 2) =
          fun ω ↦ ∑ e₁ ∈ Ev, ∑ e₂ ∈ Ev, (A e₁ ∩ A e₂).indicator 1 ω := by
        ext ω; rw [hdiffV v ω, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
        by_cases h1 : ω ∈ A e₁ <;> by_cases h2 : ω ∈ A e₂ <;> simp [h1, h2]
      have hint_pair_v : ∀ e₁ ∈ Ev, ∀ e₂ ∈ Ev,
          Integrable (fun ω ↦ (A e₁ ∩ A e₂).indicator (1 : GraphConfig n S → ℝ) ω) P :=
        fun e₁ _ e₂ _ ↦ (integrable_const (1 : ℝ)).indicator ((hA_meas e₁).inter (hA_meas e₂))
      rw [heq_v, integral_finsetSum Ev fun e₁ he₁ ↦ integrable_finsetSum Ev fun e₂ he₂ ↦
        hint_pair_v e₁ he₁ e₂ he₂, Finset.mul_sum]
      refine Finset.sum_le_sum fun e₁ he₁ ↦ ?_
      rw [integral_finsetSum Ev fun e₂ he₂ ↦ hint_pair_v e₁ he₁ e₂ he₂,
        show ∑ e₂ ∈ Ev, ∫ ω, (A e₁ ∩ A e₂).indicator (1 : GraphConfig n S → ℝ) ω ∂P =
          ∑ e₂ ∈ Ev, P.real (A e₁ ∩ A e₂) from Finset.sum_congr rfl fun e₂ _ ↦
            integral_indicator_one ((hA_meas e₁).inter (hA_meas e₂))]
      have hterm : ∑ e₂ ∈ Ev, P.real (A e₁ ∩ A e₂) ≤
          (1 + ∑ e₂ ∈ Ev.erase e₁, pEdge e₂) * P.real (A e₁) := by
        rw [← Finset.add_sum_erase Ev _ he₁, Set.inter_self, add_mul, one_mul, Finset.sum_mul]
        refine add_le_add le_rfl (Finset.sum_le_sum fun e₂ he₂ ↦ ?_)
        exact hind_pair e₁ e₂ (Finset.ne_of_mem_erase he₂).symm
      have hsum_Ev : ∑ e₂ ∈ Ev.erase e₁, pEdge e₂ ≤ b₀ * (n : ℝ) * p := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
          (hpIcc _).1).trans ?_
        rw [sum_incident_pEdge_eq pEdge v]
        exact (hS_cond v Finset.univ (by
          rw [Finset.card_fin]; exact mul_le_of_le_one_left hn_pos.le (by linarith))).2
      exact hterm.trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)
    refine (Finset.sum_le_sum fun v _ ↦ hv_bd v).trans ?_
    rw [← Finset.mul_sum]
    have hdouble : ∑ v : Fin n, ∑ e ∈ Finset.univ.filter (fun e : Edge n ↦ v ∈ e.1), P.real (A e) =
        2 * μ₀ := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      calc ∑ e : Edge n, ∑ v : Fin n, (if v ∈ e.1 then P.real (A e) else 0)
          = ∑ e : Edge n, 2 * P.real (A e) := Finset.sum_congr rfl fun e _ ↦ by
              rw [← Finset.sum_filter,
                show Finset.univ.filter (· ∈ e.1) = e.1.toFinset by ext; simp,
                Finset.sum_const, Sym2.card_toFinset_of_not_isDiag e.1 e.2, nsmul_eq_mul,
                Nat.cast_ofNat]
        _ = 2 * μ₀ := (Finset.mul_sum _ _ _).symm
    rw [hdouble]
    have hnp1 : 1 ≤ (n : ℝ) * p := by linarith
    calc (b₀ * (n : ℝ) * p + 1) * (2 * μ₀) ≤ ((2 * b₀ + 1) * (n : ℝ) * p) * (2 * μ₀) := by
          gcongr; nlinarith
      _ = 2 * (2 * b₀ + 1) * (n : ℝ) * p * μ₀ := by ring
  have hvar_le : ProbabilityTheory.variance N_bad P ≤ (4 * b₀ + 3) * (n : ℝ) * p * μ₀ := by
    have hnp1 : 1 ≤ (n : ℝ) * p := by linarith
    nlinarith [hvar_efr, hsumV, hsumE,
      show 0 ≤ μ₀ from Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg]
  have hNbad_tail : P.real {ω | θ₂ * b₀ * (n : ℝ) < N_bad ω} ≤
      2 * (4 * b₀ + 3) / (θ₂ * b₀) * p := by
    have hc_pos : 0 < θ₂ * b₀ * (n : ℝ) / 2 := by positivity
    have hsub : {ω | θ₂ * b₀ * (n : ℝ) < N_bad ω} ⊆
        {ω | θ₂ * b₀ * (n : ℝ) / 2 ≤ |N_bad ω - ∫ ω', N_bad ω' ∂P|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hNbad_int]
      exact (by linarith : θ₂ * b₀ * (n : ℝ) / 2 ≤ N_bad ω - μ₀).trans (le_abs_self _)
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hNbad_lp hc_pos
    have hcheb_real : P.real {ω | θ₂ * b₀ * (n : ℝ) / 2 ≤ |N_bad ω - ∫ ω', N_bad ω' ∂P|} ≤
        ProbabilityTheory.variance N_bad P / (θ₂ * b₀ * (n : ℝ) / 2) ^ 2 := by
      rw [measureReal_def]; refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq ?_
      exact ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    refine ((measureReal_mono hsub (measure_ne_top P _)).trans hcheb_real).trans ?_
    rw [div_le_iff₀ (sq_pos_of_ne_zero hc_pos.ne')]
    exact (hvar_le.trans (mul_le_mul_of_nonneg_left hμ₀_le (by positivity))).trans_eq
      (by field_simp [hθ₂.ne', hb₀.ne'])
  have hconn_prob := hconn_b hnN₀ ⟨hp0, hp1⟩
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left M₀ 2).trans (le_max_left _ _)) (by linarith)) hn_pos.le).trans hp_lb)
    hconn ∅ (by simp) μX μW
  have hc1 : P.real (eventConn (S := S) ∅)ᶜ ≤ p := by
    have h1 := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rw [mul_div_cancel₀ _ hn_pos.ne'] at h1
    have h8 := (div_le_iff₀' ha₀).mp ((le_max_left _ _).trans (le_max_right _ _) : 8 / a₀ ≤ θ₁)
    have hexp : Real.exp (-(a₀ * (n : ℝ) * p) / 4) ≤ p := calc
      Real.exp (-(a₀ * (n : ℝ) * p) / 4) ≤ Real.exp (-(2 * Real.log n)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 / (n : ℝ) ^ 2 := by
          rw [Real.exp_neg, show (2 : ℝ) * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
            Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
      _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos
          (by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1])
      _ ≤ p := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hs := measureReal_add_measureReal_compl (measurableSet_eventConn (S := S) ∅) (μ := P)
    rw [probReal_univ (μ := P)] at hs; linarith
  let E_good : Set (GraphConfig n S) := eventConn ∅ ∩ {ω | N_bad ω ≤ θ₂ * b₀ * (n : ℝ)} ∩
    {ω | ∀ e : Edge n, 0 ≤ edgeWeight ω e}
  have hsub_target : E_good ⊆ eventConn ∅ ∩
      {ω | mstCost r ω ≥ θ₂ * (n : ℝ) * invCdf μ_cost z} := by
    rintro ω ⟨⟨hconn_ω, hcnt_le⟩, hW_nn⟩; refine ⟨hconn_ω, ?_⟩
    change θ₂ * (n : ℝ) * invCdf μ_cost z ≤ mstCost r ω
    have hiso : randomGraph ω ≃g graphRemove (randomGraph ω) ∅ :=
      ⟨⟨fun v ↦ ⟨v, Finset.notMem_empty v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun {_ _} ↦ by rw [graphRemove_def]; exact Iff.rfl⟩
    obtain ⟨T, hTG, hT, hT_min⟩ := exists_isTree_edgeCost_eq_minSpanningTreeCost
      (hiso.connected_iff.mpr (by rw [eventConn_def] at hconn_ω; exact hconn_ω))
      (edgeCostFn r ω)
    let _ : DecidableRel T.Adj := Classical.decRel T.Adj
    let _ : DecidableEq (Sym2 (Fin n)) := Classical.decEq _
    rw [mstCost_def, ← hT_min, edgeCost_def]
    let T_good := T.edgeFinset.filter (fun e ↦ t_bad < edgeCostFn r ω e)
    let T_bad := T.edgeFinset.filter (fun e ↦ edgeCostFn r ω e ≤ t_bad)
    have hpart : T_good.card + T_bad.card = T.edgeFinset.card := by
      simpa only [T_good, T_bad, not_lt] using Finset.card_filter_add_card_filter_not
        (s := T.edgeFinset) (p := fun e ↦ t_bad < edgeCostFn r ω e)
    have hT_bad_le : (T_bad.card : ℝ) ≤ N_bad ω := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      let emb : {e : Sym2 (Fin n) // e ∈ T_bad} ↪ Edge n :=
        ⟨fun e ↦
          ⟨e.1, T.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (Finset.mem_filter.mp e.2).1)⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      refine (le_of_eq ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (Finset.univ.map emb))
        fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      rw [Finset.sum_map, ← Finset.sum_coe_sort T_bad (fun _ ↦ (1 : ℝ))]
      refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
      obtain ⟨heT, he_le⟩ := Finset.mem_filter.mp he
      have heG : e ∈ (randomGraph ω).edgeSet := edgeSet_mono hTG (mem_edgeFinset.mp heT)
      induction e using Sym2.ind with | _ u v =>
        have huv : u ≠ v :=
          (randomGraph ω).not_isDiag_of_mem_edgeSet heG |> Sym2.mk_isDiag_iff.not.mp
        have hmemA : ω ∈ A (mkEdge u v huv) :=
          ⟨(randomGraph_adj_of_ne ω huv).mp ((mem_edgeSet (randomGraph ω)).mp heG), he_le⟩
        exact (Set.indicator_of_mem hmemA (1 : GraphConfig n S → ℝ)).symm
    have htc := hT.card_edgeFinset; rw [Fintype.card_fin] at htc
    have hT_card : (T.edgeFinset.card : ℝ) = (n : ℝ) - 1 := by
      rw [show T.edgeFinset.card = n - 1 by omega, Nat.cast_sub hn1, Nat.cast_one]
    have hgood_card : (n : ℝ) / 2 ≤ (T_good.card : ℝ) := by
      have hp_r : (T_good.card : ℝ) + (T_bad.card : ℝ) = (T.edgeFinset.card : ℝ) := by
        exact_mod_cast hpart
      have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hcnt_le' : N_bad ω ≤ θ₂ * b₀ * (n : ℝ) := hcnt_le
      have hbn : θ₂ * b₀ * (n : ℝ) ≤ (n : ℝ) / 4 := by
        linarith only [mul_le_mul_of_nonneg_right hθb hn_pos.le]
      linarith only [hp_r, hT_card, hn4_r, hT_bad_le, hcnt_le', hbn]
    have hcost_nn := edgeCostFn_nonneg (fun x y ↦ (hr_pos x y).le) hW_nn
    calc θ₂ * (n : ℝ) * invCdf μ_cost z
        ≤ (1 / 4 : ℝ) * (n : ℝ) * invCdf μ_cost z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le)
            (invCdf_nonneg μ_cost z)
      _ = ((n : ℝ) / 2) * t_bad := by dsimp [t_bad]; ring
      _ ≤ (T_good.card : ℝ) * t_bad := mul_le_mul_of_nonneg_right hgood_card ht_nn
      _ ≤ ∑ e ∈ T_good, edgeCostFn r ω e := by
          rw [show (T_good.card : ℝ) * t_bad = ∑ _e ∈ T_good, t_bad by simp]
          exact Finset.sum_le_sum fun e he ↦ (Finset.mem_filter.mp he).2.le
      _ ≤ ∑ e ∈ T.edgeFinset, edgeCostFn r ω e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦ hcost_nn e
  have hE_compl : E_goodᶜ ⊆ (eventConn ∅)ᶜ ∪ {ω | θ₂ * b₀ * (n : ℝ) < N_bad ω} ∪
      {ω | ∀ e : Edge n, 0 ≤ edgeWeight ω e}ᶜ := fun ω hω ↦ by
    by_cases h1 : ω ∈ eventConn ∅
    · by_cases h2 : N_bad ω ≤ θ₂ * b₀ * (n : ℝ)
      · exact Or.inr fun h3 ↦ hω ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inl (Or.inr (lt_of_not_ge h2))
    · exact Or.inl (Or.inl h1)
  have hc3 : P.real {ω : GraphConfig n S | ∀ e : Edge n, 0 ≤ edgeWeight ω e}ᶜ = 0 := by
    dsimp [P]; rw [measureReal_def, show ({ω : GraphConfig n S | ∀ e, 0 ≤ edgeWeight ω e})ᶜ =
        {ω | ¬ ∀ e, 0 ≤ edgeWeight ω e} from rfl,
      ae_iff.mp (ae_edgeWeight_nonneg μX μW hW_pos hpIcc), ENNReal.toReal_zero]
  have htarget_meas : MeasurableSet
      (eventConn ∅ ∩ {ω : GraphConfig n S | mstCost r ω ≥ θ₂ * (n : ℝ) * invCdf μ_cost z}) :=
    (measurableSet_eventConn ∅).inter (measurableSet_Ici.preimage (measurable_mstCost hr_meas))
  have hm1 := (measureReal_mono ((Set.compl_subset_compl.mpr hsub_target).trans hE_compl)
    (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  have hθ_sum : 1 + 2 * (4 * b₀ + 3) / (θ₂ * b₀) ≤ θ₁ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hθ_mul : (1 + 2 * (4 * b₀ + 3) / (θ₂ * b₀)) * p ≤ θ₁ * p :=
    mul_le_mul_of_nonneg_right hθ_sum hp0.le
  have hθ_exp : (1 + 2 * (4 * b₀ + 3) / (θ₂ * b₀)) * p =
      p + 2 * (4 * b₀ + 3) / (θ₂ * b₀) * p := by ring
  have hs := measureReal_add_measureReal_compl htarget_meas (μ := P)
  rw [probReal_univ (μ := P)] at hs
  linarith only [hs, hm1, hc1, hNbad_tail, hc3, hθ_mul, hθ_exp]

end LemmaMstLow

/-! ### 2. Effective-and-Light Subgraph `lightSubgraph` and Connectivity -/

section LightSubgraph

/-- Subgraph `G_{light} ⊆ randomGraph ω` retaining edges whose mark factor satisfies
`r(X_u, X_v) ≤ K` (symmetrized) and whose edge weight satisfies `W(e) ≤ W_max`. -/
def lightSubgraph {n : ℕ} {S : Type} (r : S → S → ℝ) (K W_max : ℝ)
    (ω : GraphConfig n S) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, edgeState ω (mkEdge u v h) = true ∧
    r (vertexMark ω u) (vertexMark ω v) ≤ K ∧ r (vertexMark ω v) (vertexMark ω u) ≤ K ∧
    edgeWeight ω (mkEdge u v h) ≤ W_max
  symm := ⟨fun _ _ ⟨h, hs, hr1, hr2, hw⟩ ↦
    ⟨h.symm, by rw [mkEdge_swap]; exact hs, hr2, hr1, by rw [mkEdge_swap]; exact hw⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency characterization for `lightSubgraph`. -/
@[simp] theorem lightSubgraph_adj {n : ℕ} {S : Type} (r : S → S → ℝ) (K W_max : ℝ)
    (ω : GraphConfig n S) (u v : Fin n) :
    (lightSubgraph r K W_max ω).Adj u v ↔ ∃ h : u ≠ v, edgeState ω (mkEdge u v h) = true ∧
      r (vertexMark ω u) (vertexMark ω v) ≤ K ∧ r (vertexMark ω v) (vertexMark ω u) ≤ K ∧
      edgeWeight ω (mkEdge u v h) ≤ W_max := Iff.rfl

/-- Under symmetric `r`, adjacency in `lightSubgraph` simplifies to `r(X_u, X_v) ≤ K`. -/
theorem lightSubgraph_adj_of_symm {n : ℕ} {S : Type} {r : S → S → ℝ}
    (hr_symm : ∀ x y, r x y = r y x) (K W_max : ℝ) (ω : GraphConfig n S) (u v : Fin n) :
    (lightSubgraph r K W_max ω).Adj u v ↔ ∃ h : u ≠ v, edgeState ω (mkEdge u v h) = true ∧
      r (vertexMark ω u) (vertexMark ω v) ≤ K ∧ edgeWeight ω (mkEdge u v h) ≤ W_max := by
  simp only [lightSubgraph_adj, hr_symm (vertexMark ω v) (vertexMark ω u), and_self_left]

/-- `lightSubgraph` is always a subgraph of `randomGraph`. -/
theorem lightSubgraph_le_randomGraph {n : ℕ} {S : Type} (r : S → S → ℝ) (K W_max : ℝ)
    (ω : GraphConfig n S) : lightSubgraph r K W_max ω ≤ randomGraph ω :=
  fun _ _ ⟨h, hs, _⟩ ↦ (randomGraph_adj_of_ne ω h).mpr hs

/-- Every edge of `lightSubgraph r K W_max ω` under symmetric `r` has cost at most `K * W_max`. -/
theorem edgeCostFn_le_of_mem_lightSubgraph {n : ℕ} {S : Type} {r : S → S → ℝ}
    (hr_pos : ∀ x y, 0 < r x y) (hr_symm : ∀ x y, r x y = r y x)
    {K W_max : ℝ} (hK : 0 ≤ K) (hW_max : 0 ≤ W_max)
    {ω : GraphConfig n S} [DecidableRel (lightSubgraph r K W_max ω).Adj]
    {e : Sym2 (Fin n)} (he : e ∈ (lightSubgraph r K W_max ω).edgeFinset) :
    edgeCostFn r ω e ≤ K * W_max := by
  induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, lightSubgraph_adj] at he
    obtain ⟨h, _, hr1, _, hw⟩ := he
    rw [edgeCostFn_mk hr_symm ω h]
    by_cases hw0 : 0 ≤ edgeWeight ω (mkEdge u v h)
    · exact mul_le_mul hr1 hw hw0 hK
    · exact (mul_neg_of_pos_of_neg (hr_pos _ _) (lt_of_not_ge hw0)).le.trans
        (mul_nonneg hK hW_max)

/-- Measurability of `lightSubgraph r K W_max` as a `SimpleGraph (Fin n)`-valued random variable. -/
theorem measurable_lightSubgraph {n : ℕ} {S : Type} [MeasurableSpace S]
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r)) (K W_max : ℝ) :
    Measurable (lightSubgraph (n := n) r K W_max) := by
  rw [SimpleGraph.measurable_iff_adj]; intro u v
  by_cases h : u = v
  · subst h; simp only [lightSubgraph_adj, ne_eq, not_true_eq_false, IsEmpty.exists_iff]
    exact measurable_const
  · simp only [lightSubgraph_adj, ne_eq, h, not_false_eq_true, exists_true_left]
    refine measurable_to_prop ?_
    have hs := (measurableSet_singleton true).preimage
      (measurable_edgeState (S := S) (mkEdge u v h))
    have hr1 := (measurableSet_Iic : MeasurableSet (Set.Iic K)).preimage (hr_meas.comp
      ((measurable_vertexMark (n := n) u).prodMk (measurable_vertexMark v)))
    have hr2 := (measurableSet_Iic : MeasurableSet (Set.Iic K)).preimage (hr_meas.comp
      ((measurable_vertexMark (n := n) v).prodMk (measurable_vertexMark u)))
    have hw := (measurableSet_Iic : MeasurableSet (Set.Iic W_max)).preimage
      (measurable_edgeWeight (S := S) (mkEdge u v h))
    have heq : (fun ω : GraphConfig n S ↦ edgeState ω (mkEdge u v h) = true ∧
        r (vertexMark ω u) (vertexMark ω v) ≤ K ∧ r (vertexMark ω v) (vertexMark ω u) ≤ K ∧
        edgeWeight ω (mkEdge u v h) ≤ W_max) ⁻¹' {True} =
        {ω | edgeState ω (mkEdge u v h) = true} ∩ ({ω | r (vertexMark ω u) (vertexMark ω v) ≤ K} ∩
          ({ω | r (vertexMark ω v) (vertexMark ω u) ≤ K} ∩
            {ω | edgeWeight ω (mkEdge u v h) ≤ W_max})) := by ext ω; simp
    exact heq ▸ hs.inter (hr1.inter (hr2.inter hw))

private lemma prob_non_effective_vertex_le {k : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] {r : S → S → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) {a₀ b₀ γ₀ p B K : ℝ}
    (ha₀ : 0 < a₀) (hK : 1 ≤ K) (hK_sq : B * b₀ / K ^ 2 ≤ a₀ / 8)
    (hr_int2 : ∀ x : S, Integrable (fun y ↦ (r x y) ^ 2) μX ∧ ∫ y, (r x y) ^ 2 ∂μX ≤ B)
    {pEdge : Edge (k + 1) → ℝ} (hconn : UniformEdgeProb pEdge a₀ b₀ γ₀ p) (u : Fin (k + 1)) :
    (Measure.pi fun _ : Fin (k + 1) ↦ μX).real
      {m : Fin (k + 1) → S | a₀ / 2 * ((k + 1 : ℕ) : ℝ) * p ≤
        ∑ v ∈ Finset.univ.erase u, if r (m u) (m v) ≤ K then 0 else edgeProb pEdge u v} ≤
      Real.exp (-(a₀ / 4) * ((k + 1 : ℕ) : ℝ) * p) := by
  classical
  rcases uniformEdgeProb_iff.mp hconn with ⟨_, _, _, hγ₀1, hp0, _, hpIoo, hS_cond⟩
  let n_r : ℝ := ((k + 1 : ℕ) : ℝ); have hn_pos : 0 < n_r := by dsimp [n_r]; positivity
  have huniv_erase : Finset.univ.erase u =
      (Finset.univ : Finset (Fin k)).map ⟨u.succAbove, u.succAbove_right_injective⟩ :=
    (Finset.eq_of_subset_of_card_le
      (fun v hv ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
                     exact Finset.mem_erase.mpr ⟨u.succAbove_ne j, Finset.mem_univ _⟩)
      (by simp [Finset.card_erase_of_mem (Finset.mem_univ u)])).symm
  let πk : Measure (Fin k → S) := Measure.pi fun _ : Fin k ↦ μX
  have hsum_b₀ : ∑ j : Fin k, edgeProb pEdge u (u.succAbove j) ≤ b₀ * n_r * p := by
    have h := (hS_cond u Finset.univ
      (by rw [Finset.card_fin]; exact mul_le_of_le_one_left hn_pos.le (by linarith))).2
    rwa [huniv_erase, Finset.sum_map] at h
  have hslice : ∀ x : S, πk.real {w : Fin k → S | a₀ / 2 * n_r * p ≤
      ∑ j : Fin k, if r x (w j) ≤ K then 0 else edgeProb pEdge u (u.succAbove j)} ≤
      Real.exp (-(a₀ / 4) * n_r * p) := fun x ↦ by
    let U : Fin k → (Fin k → S) → ℝ :=
      fun j w ↦ if r x (w j) ≤ K then 0 else edgeProb pEdge u (u.succAbove j)
    have hU_meas : ∀ j, Measurable (U j) := fun j ↦ Measurable.ite
      ((measurableSet_Iic : MeasurableSet (Set.Iic K)).preimage (hr_meas.comp
        ((measurable_const (a := x)).prodMk (measurable_pi_apply j))))
      (measurable_const (a := (0 : ℝ)))
      (measurable_const (a := edgeProb pEdge u (u.succAbove j)))
    have hU_01 : ∀ j w, U j w ∈ Set.Icc (0 : ℝ) 1 := fun j w ↦ by
      dsimp [U]; split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · rw [edgeProb_of_ne pEdge (u.succAbove_ne j).symm]; exact Set.Ioo_subset_Icc_self (hpIoo _)
    have hind : iIndepFun U πk := (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun j y ↦ if r x y ≤ K then 0 else edgeProb pEdge u (u.succAbove j))
      (fun j ↦ Measurable.ite ((measurableSet_Iic : MeasurableSet (Set.Iic K)).preimage
        (hr_meas.comp ((measurable_const (a := x)).prodMk measurable_id)))
        (measurable_const (a := (0 : ℝ)))
        (measurable_const (a := edgeProb pEdge u (u.succAbove j))))
    have hm_set : MeasurableSet {y : S | K < r x y} :=
      (measurableSet_Ioi : MeasurableSet (Set.Ioi K)).preimage
        (hr_meas.comp ((measurable_const (a := x)).prodMk measurable_id))
    have htail_x : μX.real {y : S | K < r x y} ≤ B / K ^ 2 :=
      (markov_measureReal_le (hr_int2 x).1 (fun _ ↦ sq_nonneg _) (by positivity : 0 < K ^ 2)
        hm_set fun _ hy ↦ pow_le_pow_left₀ (by linarith) (le_of_lt hy) 2).trans
        (div_le_div_of_nonneg_right (hr_int2 x).2 (by positivity))
    have hU_exp : ∀ j, ∫ w, U j w ∂πk ≤ edgeProb pEdge u (u.succAbove j) * (B / K ^ 2) := fun j ↦ by
      let A_j : Set (Fin k → S) := (fun w : Fin k → S ↦ w j) ⁻¹' {y : S | K < r x y}
      have heq : U j = A_j.indicator (fun _ ↦ edgeProb pEdge u (u.succAbove j)) := by
        ext w; by_cases h : r x (w j) ≤ K <;>
          simp [U, A_j, Set.indicator, h, not_lt_of_ge, lt_of_not_ge]
      rw [heq, integral_indicator_const _ (hm_set.preimage (measurable_pi_apply j)), smul_eq_mul,
        mul_comm, measureReal_def,
        show πk A_j = (πk.map (fun w : Fin k → S ↦ w j)) {y : S | K < r x y} from
          (Measure.map_apply (measurable_pi_apply j) hm_set).symm,
        (measurePreserving_eval (fun _ : Fin k ↦ μX) j).map_eq, ← measureReal_def,
        edgeProb_of_ne pEdge (u.succAbove_ne j).symm]
      exact mul_le_mul_of_nonneg_left htail_x (hpIoo _).1.le
    let m_x : ℝ := ∑ j : Fin k, ∫ w, U j w ∂πk
    have hm_x_nn : 0 ≤ m_x := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun w ↦ (hU_01 j w).1
    have hm_x_le : m_x ≤ a₀ / 8 * n_r * p := calc
      m_x ≤ (∑ j : Fin k, edgeProb pEdge u (u.succAbove j)) * (B / K ^ 2) :=
          (Finset.sum_le_sum fun j _ ↦ hU_exp j).trans_eq (Finset.sum_mul _ _ _).symm
      _ ≤ (b₀ * n_r * p) * (B / K ^ 2) := mul_le_mul_of_nonneg_right hsum_b₀
          (div_nonneg ((integral_nonneg fun _ ↦ sq_nonneg _).trans (hr_int2 x).2) (by positivity))
      _ = (B * b₀ / K ^ 2) * n_r * p := by ring
      _ ≤ a₀ / 8 * n_r * p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_sq hn_pos.le) hp0.le
    rcases hm_x_nn.eq_or_lt with hm0 | hm_pos
    · have hsum_int : Integrable (fun w ↦ ∑ j : Fin k, U j w) πk :=
        integrable_finsetSum Finset.univ fun j _ ↦
          Integrable.of_mem_Icc 0 1 (hU_meas j).aemeasurable (ae_of_all _ (hU_01 j))
      have hexp0 : ∫ w, (∑ j : Fin k, U j w) ∂πk = 0 :=
        (integral_finsetSum Finset.univ fun j _ ↦
          Integrable.of_mem_Icc 0 1 (hU_meas j).aemeasurable (ae_of_all _ (hU_01 j))).trans hm0.symm
      have hm_le := markov_measureReal_le hsum_int
        (fun w ↦ Finset.sum_nonneg fun j _ ↦ (hU_01 j w).1)
        (by positivity : 0 < a₀ / 2 * n_r * p)
        ((measurableSet_Ici : MeasurableSet (Set.Ici _)).preimage
          (Finset.measurable_sum Finset.univ fun j _ ↦ hU_meas j)) fun _ hw ↦ hw
      rw [hexp0, zero_div] at hm_le; exact hm_le.trans (Real.exp_pos _).le
    · let δ : ℝ := (a₀ / 2 * n_r * p) / m_x - 1
      have hδ3 : 3 ≤ δ := by
        linarith [(le_div_iff₀ hm_pos).mpr (by linarith : 4 * m_x ≤ a₀ / 2 * n_r * p)]
      have h1δ : (1 + δ) * m_x = a₀ / 2 * n_r * p := by dsimp [δ]; field_simp [hm_pos.ne']; ring
      have hchern := hind.measureReal_sum_ge_one_add_mul_le_exp (s := Finset.univ) (δ := δ)
        (fun j _ ↦ (hU_meas j).aemeasurable) (fun j _ ↦ ae_of_all _ (hU_01 j)) (by linarith)
      change πk.real {w | (1 + δ) * m_x ≤ ∑ j : Fin k, U j w} ≤
        Real.exp (-m_x * δ ^ 2 / (2 + 2 * δ / 3)) at hchern
      rw [h1δ] at hchern; refine hchern.trans (Real.exp_le_exp.mpr ?_)
      have hmδ : 3 / 8 * a₀ * n_r * p ≤ m_x * δ := by
        linarith [show m_x * δ = a₀ / 2 * n_r * p - m_x by dsimp [δ]; field_simp [hm_pos.ne']]
      have hrate : a₀ / 4 * n_r * p ≤ m_x * δ ^ 2 / (2 + 2 * δ / 3) := by
        rw [le_div_iff₀ (by linarith : 0 < 2 + 2 * δ / 3)]
        calc a₀ / 4 * n_r * p * (2 + 2 * δ / 3) ≤ (3 / 8 * a₀ * n_r * p) * δ := by
              nlinarith [show 0 ≤ a₀ * n_r * p by positivity]
          _ ≤ (m_x * δ) * δ := mul_le_mul_of_nonneg_right hmδ (by linarith)
          _ = m_x * δ ^ 2 := by ring
      linarith [hrate,
        show -m_x * δ ^ 2 / (2 + 2 * δ / 3) = -(m_x * δ ^ 2 / (2 + 2 * δ / 3)) by ring]
  let A_m : Set (Fin (k + 1) → S) := {m | a₀ / 2 * n_r * p ≤
    ∑ v ∈ Finset.univ.erase u, if r (m u) (m v) ≤ K then 0 else edgeProb pEdge u v}
  have hAm_meas : MeasurableSet A_m :=
    (measurableSet_Ici : MeasurableSet (Set.Ici _)).preimage <|
      Finset.measurable_sum _ fun v _ ↦ Measurable.ite
        ((measurableSet_Iic : MeasurableSet (Set.Iic K)).preimage (hr_meas.comp
          ((measurable_pi_apply (X := fun _ : Fin (k + 1) ↦ S) u).prodMk (measurable_pi_apply v))))
        (measurable_const (a := (0 : ℝ))) (measurable_const (a := edgeProb pEdge u v))
  refine (measureReal_equiv_prod_slice_le
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μX) u)
    MeasurableSet.univ hAm_meas (Real.exp_pos (-(a₀ / 4) * n_r * p)).le
    fun x _ ↦ ?_).trans_eq (by rw [Set.compl_univ, measureReal_empty, add_zero])
  simpa [A_m, huniv_erase] using hslice x

private def crossEdges {n : ℕ} (S_cut T_cut : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter fun e ↦ ∃ u ∈ S_cut, ∃ v ∈ T_cut, e.1 = s(u, v)

private lemma sum_crossEdges_eq {n : ℕ} {S_cut T_cut : Finset (Fin n)} (hST : Disjoint S_cut T_cut)
    (g : Edge n → ℝ) :
    ∑ e ∈ crossEdges S_cut T_cut, g e =
      ∑ u ∈ S_cut, ∑ v ∈ T_cut, if h : u = v then 0 else g (mkEdge u v h) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p hp ↦ mkEdge p.1 p.2
      (fun heq ↦ Finset.disjoint_left.mp hST (Finset.mem_product.mp hp).1
        (heq ▸ (Finset.mem_product.mp hp).2)))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, (Finset.mem_product.mp hp).1,
      p.2, (Finset.mem_product.mp hp).2, rfl⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_) (fun p hp ↦ ?_)).symm
  · rcases Sym2.eq_iff.mp (Subtype.mk.inj heq) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ (Finset.mem_product.mp hp₂).2)
        (Finset.disjoint_left.mp hST (Finset.mem_product.mp hp₁).1)
  · obtain ⟨_, u, hu, v, hv, hval⟩ := Finset.mem_filter.mp he
    exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, Subtype.ext hval.symm⟩
  · have hne : p.1 ≠ p.2 := fun heq ↦ Finset.disjoint_left.mp hST (Finset.mem_product.mp hp).1
      (heq ▸ (Finset.mem_product.mp hp).2)
    simp [hne]

private lemma prob_induce_cut_sum_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {Z : Edge n → Ω → ℝ} (hind : iIndepFun Z ν) (hZm : ∀ e, Measurable (Z e))
    (hZ01 : ∀ e ω, Z e ω ∈ Set.Icc (0 : ℝ) 1) (V' : Finset (Fin n)) (hV'_ge2 : 2 ≤ V'.card)
    {a : ℝ} (ha_log : 16 * Real.log V'.card ≤ a)
    (ha_cut : ∀ S_cut ⊆ V', 1 ≤ S_cut.card → 2 * S_cut.card ≤ V'.card →
      a * (S_cut.card : ℝ) ≤ ∑ e ∈ crossEdges S_cut (V' \ S_cut), ∫ ω, Z e ω ∂ν) :
    ν.real {ω | ∃ S_cut ⊆ V', 1 ≤ S_cut.card ∧ 2 * S_cut.card ≤ V'.card ∧
      ∑ e ∈ crossEdges S_cut (V' \ S_cut), Z e ω ≤ a / 2} ≤ 2 * Real.exp (-a / 16) := by
  classical
  have := hind.isProbabilityMeasure
  let k := V'.card; have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog2 : Real.log 2 ≤ Real.log k := Real.log_le_log zero_lt_two (by exact_mod_cast hV'_ge2)
  have ha_pos : 0 < a := by linarith [Real.log_pos one_lt_two]
  let cuts := V'.powerset.filter (fun S_cut ↦ 1 ≤ S_cut.card ∧ 2 * S_cut.card ≤ k)
  have hsub : {ω | ∃ S_cut ⊆ V', 1 ≤ S_cut.card ∧ 2 * S_cut.card ≤ k ∧
      ∑ e ∈ crossEdges S_cut (V' \ S_cut), Z e ω ≤ a / 2} ⊆
      ⋃ S_cut ∈ cuts, {ω | ∑ e ∈ crossEdges S_cut (V' \ S_cut), Z e ω ≤ a / 2} :=
    fun _ ⟨S_cut, hSV, h1, h2, hs⟩ ↦ Set.mem_biUnion
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSV, h1, h2⟩) hs
  have hcuts_eq : cuts = (Finset.Icc 1 (k / 2)).biUnion (fun r ↦ V'.powersetCard r) := by
    ext S_cut; simp only [cuts, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_powersetCard]
    exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨S_cut.card, ⟨h1, by omega⟩, h, rfl⟩,
      fun ⟨r, ⟨h1, h2⟩, h, hc⟩ ↦ ⟨h, hc ▸ h1, by omega⟩⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le cuts _).trans ?_)
  rw [hcuts_eq, Finset.sum_biUnion fun r₁ _ r₂ _ hr ↦ Finset.disjoint_left.mpr fun S hS1 hS2 ↦
    hr ((Finset.mem_powersetCard.mp hS1).2.symm.trans (Finset.mem_powersetCard.mp hS2).2)]
  let q : ℝ := Real.exp (-a / 16)
  have hq_half : q ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp (a / 16) :=
      (Real.exp_log zero_lt_two).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    rw [show q = (Real.exp (a / 16))⁻¹ by dsimp [q]; rw [← Real.exp_neg]; congr 1; ring, one_div]
    exact inv_anti₀ (by positivity) h2
  have hterm : ∀ r ∈ Finset.Icc 1 (k / 2),
      ∑ S_cut ∈ V'.powersetCard r,
        ν.real {ω | ∑ e ∈ crossEdges S_cut (V' \ S_cut), Z e ω ≤ a / 2} ≤ q ^ r := by
    intro r hr; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    calc _ ≤ ∑ _S ∈ V'.powersetCard r, Real.exp (-(a / 8) * (r : ℝ)) :=
          Finset.sum_le_sum fun S_cut hS ↦ by
            obtain ⟨hSV, hSr⟩ := Finset.mem_powersetCard.mp hS
            let m_S := ∑ e ∈ crossEdges S_cut (V' \ S_cut), ∫ ω, Z e ω ∂ν
            have hm_ge : a * (r : ℝ) ≤ m_S := hSr ▸ ha_cut S_cut hSV (by omega) (by omega)
            have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            have hsub_m : {ω | ∑ e ∈ crossEdges S_cut (V' \ S_cut), Z e ω ≤ a / 2} ⊆
                {ω | ∑ e ∈ crossEdges S_cut (V' \ S_cut), Z e ω ≤ (1 - 1 / 2) * m_S} :=
              fun _ hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; nlinarith
            exact (measureReal_mono hsub_m (measure_ne_top _ _)).trans
              ((hind.measureReal_sum_le_one_sub_mul_le_exp
                (fun e _ ↦ (hZm e).aemeasurable) (fun e _ ↦ ae_of_all _ (hZ01 e))
                (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith)))
      _ = ((k.choose r : ℕ) : ℝ) * Real.exp (-(a / 8) * (r : ℝ)) := by
          simp [Finset.card_powersetCard, k]
      _ ≤ (k : ℝ) ^ r * Real.exp (-(a / 8) * (r : ℝ)) := by
          gcongr; exact_mod_cast Nat.choose_le_pow k r
      _ = ((k : ℝ) * Real.exp (-a / 8)) ^ r := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      _ ≤ q ^ r := pow_le_pow_left₀ (by positivity) (by
          have hk_exp : (k : ℝ) ≤ Real.exp (a / 16) :=
            (Real.exp_log hk_pos).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
          calc (k : ℝ) * Real.exp (-a / 8) ≤ Real.exp (a / 16) * Real.exp (-a / 8) :=
                mul_le_mul_of_nonneg_right hk_exp (Real.exp_pos _).le
            _ = q := by rw [← Real.exp_add]; congr 1; ring) r
  refine (Finset.sum_le_sum hterm).trans ?_
  have hIcc : Finset.Icc 1 (k / 2) =
      (Finset.range (k / 2)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
  rw [show (∑ x ∈ Finset.range (k / 2), q ^ (x + 1)) =
    q * ∑ x ∈ Finset.range (k / 2), q ^ x by rw [Finset.mul_sum]; simp [pow_succ']]
  have hgeom : ∑ i ∈ Finset.range (k / 2), q ^ i ≤ 2 := by
    have h1 : (1 - q) * ∑ i ∈ Finset.range (k / 2), q ^ i ≤ 1 := by
      linarith [mul_geom_sum q (k / 2), pow_nonneg (Real.exp_pos (-a / 16)).le (k / 2)]
    nlinarith [Finset.sum_nonneg
      fun i (_ : i ∈ Finset.range (k / 2)) ↦ pow_nonneg (Real.exp_pos (-a / 16)).le i]
  exact (mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le).trans_eq (mul_comm _ _)

private lemma exists_cut_of_not_connected_induce {n : ℕ} {G : SimpleGraph (Fin n)}
    {V' : Finset (Fin n)} (hV' : V'.Nonempty) (hnot : ¬ (G.induce (V' : Set (Fin n))).Connected) :
    ∃ S_cut ⊆ V', 1 ≤ S_cut.card ∧ 2 * S_cut.card ≤ V'.card ∧
      ∀ u ∈ S_cut, ∀ v ∈ V' \ S_cut, ¬ G.Adj u v := by
  classical
  have : Nonempty {v : Fin n // v ∈ (V' : Set (Fin n))} := let ⟨v, hv⟩ := hV'; ⟨⟨v, hv⟩⟩
  obtain ⟨S₀, hS₀_ne, hS₀_card, hno⟩ := exists_cut_of_not_connected hnot
  let emb : {v : Fin n // v ∈ (V' : Set (Fin n))} ↪ Fin n := Function.Embedding.subtype _
  refine ⟨S₀.map emb, fun u hu ↦ by obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hu; exact v.2,
    by simpa using Finset.card_pos.mpr hS₀_ne, ?_, fun u hu v hv hadj ↦ ?_⟩
  · rw [Finset.card_map]; simpa [Fintype.card_coe] using hS₀_card
  · obtain ⟨u', hu'S, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨hvV', hv_not⟩ := Finset.mem_sdiff.mp hv
    exact hno u' hu'S ⟨v, hvV'⟩ (fun hm ↦ hv_not (Finset.mem_map_of_mem emb hm)) hadj

/-- High-probability connectivity and minimum degree of `lightSubgraph` after deleting at most `4`
vertices. -/
theorem lightSubgraph_connected_and_deg {a₀ b₀ γ₀ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hγ₀0 : 0 < γ₀) (hγ₀1 : γ₀ < 1 / 2)
    {B : ℝ} (hB : 0 < B) (β : ℝ) (hβ : 0 < β) :
    ∃ lam₀ ≥ 16 / a₀, ∃ K ≥ 1, ∃ M > 2 * lam₀, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ} {pEdge : Edge n → ℝ},
        UniformEdgeProb pEdge a₀ b₀ γ₀ p → M * Real.log n / n ≤ p →
        ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
          (μW : Measure ℝ) [IsProbabilityMeasure μW], μW (Set.Iic 0) = 0 →
        ∀ {r : S → S → ℝ}, Measurable (Function.uncurry r) → (∀ x y, r x y = r y x) →
          (∀ x : S, Integrable (fun y ↦ (r x y) ^ 2) μX ∧ ∫ y, (r x y) ^ 2 ∂μX ≤ B) →
          let φ_n := invCdf μW (lam₀ * Real.log n / ((n : ℝ) * p))
          let H := lightSubgraph r K (2 * φ_n)
          ∀ B_del : Finset (Fin n), B_del.card ≤ 4 →
            (graphMeasure μX μW pEdge).real
              {ω | (graphRemove (H ω) B_del).Connected ∧
                ∀ v : Fin n, lam₀ * a₀ / 8 * Real.log n ≤
                  (((H ω).neighborSet v \ (B_del : Set (Fin n))).ncard : ℝ)} ≥
              1 - 2 / (n : ℝ) ^ β := by
  have h12γ : 0 < 1 - 2 * γ₀ := by linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 / (1 - 2 * γ₀) + 2)
  let lam₀ : ℝ := max (16 / a₀) (32 * (β + 3) / a₀)
  have hlam₀_ge : 16 / a₀ ≤ lam₀ := le_max_left _ _
  have hlam₀ : 0 < lam₀ := (div_pos (by norm_num) ha₀).trans_le hlam₀_ge
  let K : ℝ := max 1 (Real.sqrt (8 * B * b₀ / a₀) + 1); have hK1 : 1 ≤ K := le_max_left _ _
  have hK_sq : B * b₀ / K ^ 2 ≤ a₀ / 8 := by
    have hK_gt : Real.sqrt (8 * B * b₀ / a₀) < K := (lt_add_one _).trans_le (le_max_right _ _)
    have hsq_ge : 8 * B * b₀ / a₀ ≤ K ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hK_gt.le 2)
    rw [div_le_iff₀ (by positivity)]; linarith [(div_le_iff₀ ha₀).mp hsq_ge]
  let M : ℝ := max (2 * lam₀ + 1) (4 * (β + 2) / a₀)
  refine ⟨lam₀, hlam₀_ge, K, hK1, M, (lt_add_one _).trans_le (le_max_left _ _), max 16 N₁,
    fun {n} hn {p pEdge} hconn hp_lb {S} _ μX _ μW _ hW_pos {r} hr_meas hr_symm hr_int2 ↦ ?_⟩
  dsimp only; intro B_del hB_del; classical
  rcases uniformEdgeProb_iff.mp hconn with ⟨_, _, _, _, hp0, _, hpIoo, hS_cond⟩
  have hpIcc : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ Set.Ioo_subset_Icc_self (hpIoo e)
  have := isProbabilityMeasure_graphCoordMeasure μX μW hpIcc
  have : ∀ e : Edge n, IsProbabilityMeasure (bernoulliBoolMeasure (pEdge e)) :=
    fun e ↦ isProbabilityMeasure_bernoulliBoolMeasure (hpIcc e)
  let P := graphMeasure μX μW pEdge
  have : IsProbabilityMeasure P := isProbabilityMeasure_graphMeasure μX μW hpIcc
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_simpleGraph⟩
  have hn16 : 16 ≤ n := (le_max_left 16 N₁).trans hn
  have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hb_card : 4 + 2 * (1 - 2 * γ₀) < (1 - 2 * γ₀) * (n : ℝ) := by
    have hn_ge : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right 16 N₁).trans hn
    have hmul := mul_lt_mul_of_pos_left (hN₁.trans_le hn_ge) h12γ
    field_simp [h12γ.ne'] at hmul; linarith
  have hnp_lb : M * Real.log n ≤ (n : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  let z_n : ℝ := lam₀ * Real.log n / ((n : ℝ) * p)
  have hz_pos : 0 < z_n := div_pos (mul_pos hlam₀ hlogn_pos) (by positivity)
  have hz_lt1 : z_n < 1 := (div_lt_one (by positivity)).mpr
    (by nlinarith [le_max_left (2 * lam₀ + 1) (4 * (β + 2) / a₀)])
  obtain ⟨W_max, hW_def⟩ : ∃ W_max, 2 * invCdf μW z_n = W_max := ⟨_, rfl⟩
  obtain ⟨q_W, hqW_def⟩ : ∃ q_W, ProbabilityTheory.cdf μW W_max = q_W := ⟨_, rfl⟩
  rw [hW_def]
  have hqW_ge : z_n ≤ q_W := hqW_def ▸ hW_def ▸ le_cdf_two_mul_invCdf μW hW_pos hz_pos hz_lt1
  have hqW_pos : 0 < q_W := hz_pos.trans_le hqW_ge
  have hqW_eq : μW.real (Set.Iic W_max) = q_W :=
    (ProbabilityTheory.cdf_eq_real μW W_max).symm.trans hqW_def
  have hnpq_ge : lam₀ * Real.log n ≤ (n : ℝ) * p * q_W := calc
    lam₀ * Real.log n = ((n : ℝ) * p) * z_n := by dsimp [z_n]; field_simp [hn_pos.ne', hp0.ne']
    _ ≤ ((n : ℝ) * p) * q_W := mul_le_mul_of_nonneg_left hqW_ge (by positivity)
    _ = (n : ℝ) * p * q_W := by ring
  let πX : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ μX
  let πEW : Measure (Edge n → Bool × ℝ) :=
    Measure.pi fun e : Edge n ↦ (bernoulliBoolMeasure (pEdge e)).prod μW
  have : IsProbabilityMeasure πEW := by dsimp [πEW]; infer_instance
  let E_eff_X : Set (Fin n → S) := {m | ∀ u : Fin n,
    (∑ v ∈ Finset.univ.erase u, if r (m u) (m v) ≤ K then 0 else edgeProb pEdge u v) <
      a₀ / 2 * (n : ℝ) * p}
  have hE_eff_meas : MeasurableSet E_eff_X := by
    rw [show E_eff_X = ⋂ u : Fin n, {m : Fin n → S |
        (∑ v ∈ Finset.univ.erase u, if r (m u) (m v) ≤ K then 0 else edgeProb pEdge u v) <
          a₀ / 2 * (n : ℝ) * p} by ext m; simp [E_eff_X]]
    exact MeasurableSet.iInter fun u ↦ (measurableSet_Iio : MeasurableSet (Set.Iio _)).preimage
      (Finset.measurable_sum _ fun v _ ↦ Measurable.ite
        ((measurableSet_Iic : MeasurableSet (Set.Iic K)).preimage (hr_meas.comp
          ((measurable_pi_apply (X := fun _ : Fin n ↦ S) u).prodMk (measurable_pi_apply v))))
        (measurable_const (a := (0 : ℝ))) (measurable_const (a := edgeProb pEdge u v)))
  have hrpow_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
  have hE_eff_compl : πX.real E_eff_Xᶜ ≤ 1 / (n : ℝ) ^ β := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h1_sum : πX.real E_eff_Xᶜ ≤ (n : ℝ) * Real.exp (-(a₀ / 4) * (n : ℝ) * p) := by
      subst hk
      rw [show E_eff_Xᶜ = ⋃ u ∈ (Finset.univ : Finset (Fin (k + 1))),
          {m : Fin (k + 1) → S | a₀ / 2 * ((k + 1 : ℕ) : ℝ) * p ≤
            ∑ v ∈ Finset.univ.erase u, if r (m u) (m v) ≤ K then 0 else edgeProb pEdge u v} by
        ext m; simp [E_eff_X, not_lt]]
      exact (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun u _ ↦
        prob_non_effective_vertex_le μX hr_meas ha₀ hK1 hK_sq hr_int2 hconn u).trans_eq (by simp))
    have h1 : 4 * (β + 2) / a₀ * Real.log n ≤ (n : ℝ) * p :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogn_pos.le).trans hnp_lb
    have h2 := (div_le_iff₀' ha₀).mp ((div_mul_eq_mul_div (4 * (β + 2)) a₀ (Real.log n)) ▸ h1)
    have hexp_np : Real.exp (-(a₀ / 4) * (n : ℝ) * p) ≤ 1 / ((n : ℝ) ^ 2 * (n : ℝ) ^ β) := calc
      Real.exp (-(a₀ / 4) * (n : ℝ) * p) ≤ Real.exp (-(β + 2) * Real.log n) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (-(β + 2)) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      _ = 1 / ((n : ℝ) ^ 2 * (n : ℝ) ^ β) := by
          rw [show -(β + 2) = -(2 + β) by ring, Real.rpow_neg hn_pos.le, Real.rpow_add hn_pos,
            Real.rpow_two, one_div]
    calc πX.real E_eff_Xᶜ ≤ (n : ℝ) * Real.exp (-(a₀ / 4) * (n : ℝ) * p) := h1_sum
      _ ≤ (n : ℝ) ^ 2 * (1 / ((n : ℝ) ^ 2 * (n : ℝ) ^ β)) :=
          mul_le_mul (by nlinarith) hexp_np (Real.exp_pos _).le (by positivity)
      _ = 1 / (n : ℝ) ^ β := by field_simp [hn_pos.ne', hrpow_pos.ne']
  have hb_card' : 4 < (1 - 2 * γ₀) * (n : ℝ) := by linarith only [hb_card, h12γ]
  have hb_ring : (1 - 2 * γ₀) * (n : ℝ) = (n : ℝ) - 2 * (γ₀ * (n : ℝ)) := by ring
  let target : Set (GraphConfig n S) :=
    {ω | (graphRemove (lightSubgraph r K W_max ω) B_del).Connected ∧
      ∀ v : Fin n, lam₀ * a₀ / 8 * Real.log n ≤ (degRemove (lightSubgraph r K W_max ω) B_del v : ℝ)}
  have htarget_meas : MeasurableSet target := by
    have heq : target = lightSubgraph r K W_max ⁻¹' {G | (graphRemove G B_del).Connected ∧
        ∀ v : Fin n, lam₀ * a₀ / 8 * Real.log n ≤
          ((G.neighborSet v \ (B_del : Set (Fin n))).ncard : ℝ)} := by
      ext ω; simp only [target, Set.mem_preimage, Set.mem_ofPred_eq]
      exact and_congr_right' (forall_congr' fun v ↦ by
        rw [degRemove_def, ← Set.ncard_coe_finset, Finset.coe_sdiff, coe_neighborFinset])
    rw [heq]; exact MeasurableSet.of_discrete.preimage (measurable_lightSubgraph hr_meas K W_max)
  have hcompl_le : P.real targetᶜ ≤ 1 / (n : ℝ) ^ β + πX.real E_eff_Xᶜ := by
    refine measureReal_equiv_prod_slice_le
      (measurePreserving_sumPiEquivProdPi (graphCoordMeasure μX μW pEdge))
      hE_eff_meas htarget_meas.compl (by positivity) fun (m : Fin n → S) hm ↦ ?_
    suffices h : πEW.real {z : Edge n → Bool × ℝ | Sum.rec m z ∈ targetᶜ} ≤ 1 / (n : ℝ) ^ β by
      exact (le_of_eq (by congr 1)).trans h
    let isEff : Edge n → Prop := fun e ↦
      Sym2.lift ⟨fun u v ↦ r (m u) (m v) ≤ K ∧ r (m v) (m u) ≤ K,
        fun _ _ ↦ propext and_comm⟩ e.1
    have heff_mk : ∀ {u v : Fin n} (h : u ≠ v), isEff (mkEdge u v h) ↔ r (m u) (m v) ≤ K :=
      fun {u v} _ ↦ by simp [isEff, hr_symm (m v) (m u)]
    let f_e : ∀ e : Edge n, Bool × ℝ → ℝ :=
      fun e bw ↦ if isEff e ∧ bw.1 = true ∧ bw.2 ≤ W_max then 1 else 0
    have hfe_m : ∀ e, Measurable (f_e e) := fun e ↦ by
      by_cases he : isEff e
      · have hset : {bw : Bool × ℝ | isEff e ∧ bw.1 = true ∧ bw.2 ≤ W_max} =
            ({true} : Set Bool) ×ˢ Set.Iic W_max := by ext ⟨b, w⟩; simp [he]
        exact Measurable.ite (hset ▸ (measurableSet_singleton true).prod measurableSet_Iic)
          measurable_const measurable_const
      · simp [f_e, he]
    let Z : Edge n → (Edge n → Bool × ℝ) → ℝ := fun e z ↦ f_e e (z e)
    have hZm : ∀ e, Measurable (Z e) := fun e ↦ (hfe_m e).comp (measurable_pi_apply e)
    have hZ01 : ∀ e z, Z e z ∈ Set.Icc (0 : ℝ) 1 := fun e z ↦ by
      dsimp [Z, f_e]; split_ifs <;> norm_num
    have hindZ : iIndepFun Z πEW := (iIndepFun_pi fun _ ↦ aemeasurable_id).comp f_e hfe_m
    have hZ_int : ∀ e, ∫ z, Z e z ∂πEW = if isEff e then pEdge e * q_W else 0 := fun e ↦ by
      by_cases he : isEff e
      · let A_e : Set (Edge n → Bool × ℝ) :=
          (fun z : Edge n → Bool × ℝ ↦ z e) ⁻¹' (({true} : Set Bool) ×ˢ Set.Iic W_max)
        have hAe_m : MeasurableSet A_e :=
          ((measurableSet_singleton true).prod measurableSet_Iic).preimage (measurable_pi_apply e)
        have heq : Z e = A_e.indicator 1 := by
          ext z; dsimp [Z, f_e, A_e]
          by_cases h : (z e).1 = true ∧ (z e).2 ≤ W_max <;> simp [he, h]
        rw [ite_eq_left he, heq, integral_indicator_one hAe_m, measureReal_def,
          ← Measure.map_apply (measurable_pi_apply e)
            ((measurableSet_singleton true).prod measurableSet_Iic),
          (measurePreserving_eval (fun e ↦ (bernoulliBoolMeasure (pEdge e)).prod μW) e).map_eq,
          Measure.prod_prod, bernoulliBoolMeasure_singleton_true, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (hpIcc e).1, ← measureReal_def, hqW_eq]
      · simp [Z, f_e, he]
    let a_cut : ℝ := a₀ / 2 * ((n : ℝ) * p * q_W)
    have ha_pos : 0 < a_cut := by dsimp [a_cut]; positivity
    have ha_ge_lam : a₀ * lam₀ / 2 * Real.log n ≤ a_cut := by
      dsimp [a_cut]; linarith only [mul_le_mul_of_nonneg_left hnpq_ge ha₀.le]
    have ha_ge_β : 16 * (β + 3) * Real.log n ≤ a_cut := by
      have h32 : 32 * (β + 3) ≤ a₀ * lam₀ := by
        have := (div_le_iff₀ ha₀).mp (le_max_right (16 / a₀) (32 * (β + 3) / a₀))
        linarith only [this]
      have hmul := mul_le_mul_of_nonneg_right h32 hlogn_pos.le
      linarith only [hmul, ha_ge_lam]
    have heff_sum_lb : ∀ (u : Fin n) (T_u : Finset (Fin n)), γ₀ * (n : ℝ) ≤ (T_u.card : ℝ) →
        a_cut ≤ ∑ e ∈ crossEdges {u} (T_u.erase u), ∫ z, Z e z ∂πEW := fun u T_u hTu ↦ by
      rw [sum_crossEdges_eq (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u T_u)),
        Finset.sum_singleton]
      have hsplit : ∑ v ∈ T_u.erase u, edgeProb pEdge u v =
          (∑ v ∈ T_u.erase u, if r (m u) (m v) ≤ K then edgeProb pEdge u v else 0) +
            ∑ v ∈ T_u.erase u, if r (m u) (m v) ≤ K then 0 else edgeProb pEdge u v := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      have hbad := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase u (Finset.subset_univ T_u))
        (f := fun v ↦ if r (m u) (m v) ≤ K then 0 else edgeProb pEdge u v) fun v hv _ ↦ by
          split_ifs; · exact le_rfl
          · rw [edgeProb_of_ne pEdge (Finset.ne_of_mem_erase hv).symm]; exact (hpIcc _).1
      have hm_u : (∑ v ∈ Finset.univ.erase u, if r (m u) (m v) ≤ K then 0 else edgeProb pEdge u v) <
          a₀ / 2 * (n : ℝ) * p := hm u
      have hS_u := (hS_cond u T_u hTu).1
      have heff_S : a₀ / 2 * (n : ℝ) * p ≤
          ∑ v ∈ T_u.erase u, if r (m u) (m v) ≤ K then edgeProb pEdge u v else 0 := by
        linarith only [hS_u, hm_u, hsplit, hbad]
      calc a_cut = (a₀ / 2 * (n : ℝ) * p) * q_W := by dsimp [a_cut]; ring
        _ ≤ (∑ v ∈ T_u.erase u, if r (m u) (m v) ≤ K then edgeProb pEdge u v else 0) * q_W :=
            mul_le_mul_of_nonneg_right heff_S hqW_pos.le
        _ = _ := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v hv ↦ ?_
            have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
            simp only [huv, ↓reduceDIte, hZ_int, heff_mk huv, edgeProb_of_ne pEdge huv]
            split_ifs <;> ring
    let V' : Finset (Fin n) := Finset.univ \ B_del
    have hV'_card : V'.card = n - B_del.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
    have hV'_ge2 : 2 ≤ V'.card := by omega
    have hV'_le_n : (V'.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (hV'_card ▸ Nat.sub_le n B_del.card)
    have hconn_fail : πEW.real {z : Edge n → Bool × ℝ |
        ¬ (graphRemove (lightSubgraph r K W_max (Sum.rec m z)) B_del).Connected} ≤
        2 * Real.exp (-a_cut / 16) := by
      have hsub : {z : Edge n → Bool × ℝ |
          ¬ (graphRemove (lightSubgraph r K W_max (Sum.rec m z)) B_del).Connected} ⊆
          {z | ∃ S_cut ⊆ V', 1 ≤ S_cut.card ∧ 2 * S_cut.card ≤ V'.card ∧
            ∑ e ∈ crossEdges S_cut (V' \ S_cut), Z e z ≤ a_cut / 2} := fun z hz ↦ by
        have hiso : (lightSubgraph r K W_max (Sum.rec m z)).induce (V' : Set (Fin n)) ≃g
            graphRemove (lightSubgraph r K W_max (Sum.rec m z)) B_del :=
          ⟨⟨fun v ↦ ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩,
            fun v ↦ ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩, by rw [graphRemove_def]; exact Iff.rfl⟩
        obtain ⟨S_cut, hSV, hS1, hS2, hno⟩ :=
          exists_cut_of_not_connected_induce (Finset.card_pos.mp (by omega))
            (fun hc ↦ hz (hiso.connected_iff.mp hc))
        refine ⟨S_cut, hSV, hS1, hS2, ?_⟩
        have h0 : ∑ e ∈ crossEdges S_cut (V' \ S_cut), Z e z = 0 := Finset.sum_eq_zero fun e he ↦ by
          obtain ⟨_, u, hu, v, hv, heq⟩ := Finset.mem_filter.mp he
          have huv : u ≠ v := fun h ↦ (Finset.mem_sdiff.mp hv).2 (h ▸ hu)
          have hnadj := hno u hu v hv; rw [lightSubgraph_adj_of_symm hr_symm] at hnadj
          have hmk : e = mkEdge u v huv := Subtype.ext heq
          subst hmk; dsimp [Z, f_e]; rw [heff_mk huv]
          exact ite_eq_right_iff.mpr fun ⟨hr_le, hb, hw⟩ ↦ absurd ⟨huv, hb, hr_le, hw⟩ hnadj
        rw [h0]; positivity
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans
        (prob_induce_cut_sum_le hindZ hZm hZ01 V' hV'_ge2 ?_ fun S_cut hSV _ hS2 ↦ ?_)
      · have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < V'.card)) hV'_le_n
        have h16β : 16 * Real.log n ≤ 16 * (β + 3) * Real.log n :=
          mul_le_mul_of_nonneg_right (by linarith only [hβ]) hlogn_pos.le
        linarith only [hlog_le, h16β, ha_ge_β]
      · have hcard_T : γ₀ * (n : ℝ) ≤ ((V' \ S_cut).card : ℝ) := by
          rw [Finset.card_sdiff_of_subset hSV, Nat.cast_sub (by omega), hV'_card,
            Nat.cast_sub (by omega)]
          have h1 : (2 * S_cut.card : ℝ) ≤ ((n - B_del.card : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * S_cut.card ≤ n - B_del.card)
          rw [Nat.cast_sub (by omega)] at h1
          have hBr : (B_del.card : ℝ) ≤ 4 := by exact_mod_cast hB_del
          linarith only [h1, hBr, hb_card', hb_ring]
        rw [sum_crossEdges_eq disjoint_sdiff_self_right]
        calc a_cut * (S_cut.card : ℝ) = ∑ _u ∈ S_cut, a_cut := by simp [mul_comm]
          _ ≤ ∑ u ∈ S_cut, ∑ e ∈ crossEdges {u} ((V' \ S_cut).erase u), ∫ z, Z e z ∂πEW :=
              Finset.sum_le_sum fun u _ ↦ heff_sum_lb u (V' \ S_cut) hcard_T
          _ = _ := Finset.sum_congr rfl fun u hu ↦ by
              rw [sum_crossEdges_eq (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u _)),
                Finset.sum_singleton,
                Finset.erase_eq_of_notMem fun hm ↦ (Finset.mem_sdiff.mp hm).2 hu]
    have hdeg_fail : ∀ v : Fin n, πEW.real {z : Edge n → Bool × ℝ | ¬ lam₀ * a₀ / 8 * Real.log n ≤
        (degRemove (lightSubgraph r K W_max (Sum.rec m z)) B_del v : ℝ)} ≤
        Real.exp (-a_cut / 8) := fun v ↦ by
      have hV'_γ : γ₀ * (n : ℝ) ≤ (V'.card : ℝ) := by
        rw [hV'_card, Nat.cast_sub (by omega)]
        have hBr : (B_del.card : ℝ) ≤ 4 := by exact_mod_cast hB_del
        have hγn_nn : 0 ≤ γ₀ * (n : ℝ) := mul_nonneg hγ₀0.le hn_pos.le
        linarith only [hBr, hb_card', hb_ring, hγn_nn]
      let s_v := crossEdges {v} (V'.erase v); let m_v := ∑ e ∈ s_v, ∫ z, Z e z ∂πEW
      have hm_v_ge : a_cut ≤ m_v := heff_sum_lb v V' hV'_γ
      have hdeg_eq : ∀ z : Edge n → Bool × ℝ,
          (degRemove (lightSubgraph r K W_max (Sum.rec m z)) B_del v : ℝ) =
          ∑ e ∈ s_v, Z e z := fun z ↦ by
        rw [degRemove_def, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
          sum_crossEdges_eq (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v V')),
          Finset.sum_singleton]
        have hset : (lightSubgraph r K W_max (Sum.rec m z)).neighborFinset v \ B_del =
            (V'.erase v).filter (fun u ↦ (lightSubgraph r K W_max (Sum.rec m z)).Adj v u) := by
          ext u; simp only [V', Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter,
            Finset.mem_erase, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hadj, huB⟩ ↦ ⟨⟨hadj.ne', huB⟩, hadj⟩, fun ⟨⟨_, huB⟩, hadj⟩ ↦ ⟨hadj, huB⟩⟩
        rw [hset, Finset.sum_filter]; refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hvu : v ≠ u := (Finset.mem_erase.mp hu).1.symm
        let ωz : GraphConfig n S := Sum.rec m z
        have hadj_iff : (lightSubgraph r K W_max ωz).Adj v u ↔
            (r (m v) (m u) ≤ K ∧ (z (mkEdge v u hvu)).1 = true ∧
              (z (mkEdge v u hvu)).2 ≤ W_max) := by
          rw [lightSubgraph_adj_of_symm hr_symm]
          exact ⟨fun ⟨_, hb, hr, hw⟩ ↦ ⟨hr, hb, hw⟩, fun ⟨hr, hb, hw⟩ ↦ ⟨hvu, hb, hr, hw⟩⟩
        rw [dite_eq_right hvu]
        dsimp only [Z, f_e]
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd ⟨(heff_mk hvu).mpr (hadj_iff.mp h1).1, (hadj_iff.mp h1).2⟩ h2
        · exact absurd (hadj_iff.mpr ⟨(heff_mk hvu).mp h3.1, h3.2⟩) h1
        · rfl
      have hsub_v : {z : Edge n → Bool × ℝ | ¬ lam₀ * a₀ / 8 * Real.log n ≤
          (degRemove (lightSubgraph r K W_max (Sum.rec m z)) B_del v : ℝ)} ⊆
          {z | ∑ e ∈ s_v, Z e z ≤ (1 - 1 / 2) * m_v} := fun z hz ↦ by
        simp only [Set.mem_ofPred_eq, not_le] at hz ⊢; rw [← hdeg_eq z]
        linarith only [hz, ha_ge_lam, hm_v_ge]
      exact (measureReal_mono hsub_v (measure_ne_top _ _)).trans
        ((hindZ.measureReal_sum_le_one_sub_mul_le_exp (fun e _ ↦ (hZm e).aemeasurable)
          (fun e _ ↦ ae_of_all _ (hZ01 e)) (by norm_num)).trans
          (Real.exp_le_exp.mpr (by linarith only [hm_v_ge])))
    have hunion : {z : Edge n → Bool × ℝ | Sum.rec m z ∈ targetᶜ} ⊆
        {z | ¬ (graphRemove (lightSubgraph r K W_max (Sum.rec m z)) B_del).Connected} ∪
          ⋃ v ∈ (Finset.univ : Finset (Fin n)), {z | ¬ lam₀ * a₀ / 8 * Real.log n ≤
            (degRemove (lightSubgraph r K W_max (Sum.rec m z)) B_del v : ℝ)} := fun z hz ↦ by
      by_cases hc : (graphRemove (lightSubgraph r K W_max (Sum.rec m z)) B_del).Connected
      · obtain ⟨v, hv⟩ := not_forall.mp fun hall ↦ hz ⟨hc, hall⟩
        exact Or.inr (Set.mem_biUnion (Finset.mem_univ v) hv)
      · exact Or.inl hc
    have hexp16 : Real.exp (-a_cut / 16) ≤ 1 / ((n : ℝ) ^ 3 * (n : ℝ) ^ β) := calc
      Real.exp (-a_cut / 16) ≤ Real.exp (-(β + 3) * Real.log n) :=
        Real.exp_le_exp.mpr (by linarith only [ha_ge_β])
      _ = (n : ℝ) ^ (-(β + 3)) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      _ = 1 / ((n : ℝ) ^ 3 * (n : ℝ) ^ β) := by
          rw [show -(β + 3) = -(3 + β) by ring, Real.rpow_neg hn_pos.le, Real.rpow_add hn_pos,
            show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 by norm_cast, one_div]
    have hexp8 : Real.exp (-a_cut / 8) ≤ 1 / ((n : ℝ) ^ 3 * (n : ℝ) ^ β) :=
      (Real.exp_le_exp.mpr (by linarith only [ha_pos])).trans hexp16
    have hsum_deg : (∑ v : Fin n, πEW.real {z : Edge n → Bool × ℝ | ¬ lam₀ * a₀ / 8 * Real.log n ≤
        (degRemove (lightSubgraph r K W_max (Sum.rec m z)) B_del v : ℝ)}) ≤
        (n : ℝ) * Real.exp (-a_cut / 8) :=
      (Finset.sum_le_sum fun v _ ↦ hdeg_fail v).trans_eq (by simp)
    have hm1 := (measureReal_mono hunion (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add hconn_fail
        ((measureReal_biUnion_finset_le _ _).trans hsum_deg)))
    have hn2_ge4 : 4 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn16_r]
    have hn3_ge4 : 4 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      rw [pow_succ']; nlinarith only [hn2_ge4, hn16_r]
    have hn3_ge4_const : 4 ≤ (n : ℝ) ^ 3 := by linarith only [hn3_ge4, hn16_r]
    have h1 : 2 * Real.exp (-a_cut / 16) ≤ (1 / 2) / (n : ℝ) ^ β :=
      (mul_le_mul_of_nonneg_left hexp16 zero_le_two).trans
        (by rw [mul_one_div, div_le_div_iff₀ (by positivity) hrpow_pos]
            nlinarith only [hn3_ge4_const, hrpow_pos])
    have h2 : (n : ℝ) * Real.exp (-a_cut / 8) ≤ (1 / 2) / (n : ℝ) ^ β :=
      (mul_le_mul_of_nonneg_left hexp8 hn_pos.le).trans
        (by rw [mul_one_div, div_le_div_iff₀ (by positivity) hrpow_pos]
            nlinarith only [hn3_ge4, hrpow_pos])
    have h12_eq : (1 / 2) / (n : ℝ) ^ β + (1 / 2) / (n : ℝ) ^ β = 1 / (n : ℝ) ^ β := by ring
    linarith only [hm1, h1, h2, h12_eq]
  have htarget_eq :
      {ω : GraphConfig n S | (graphRemove (lightSubgraph r K W_max ω) B_del).Connected ∧
        ∀ v : Fin n, lam₀ * a₀ / 8 * Real.log n ≤
          (((lightSubgraph r K W_max ω).neighborSet v \ (B_del : Set (Fin n))).ncard : ℝ)} =
      target := by
    ext ω; simp only [target, Set.mem_ofPred_eq]
    exact and_congr_right' (forall_congr' fun v ↦ by
      rw [degRemove_def, ← Set.ncard_coe_finset, Finset.coe_sdiff, coe_neighborFinset])
  have hs := measureReal_add_measureReal_compl htarget_meas (μ := P)
  rw [probReal_univ (μ := P)] at hs
  have h2_eq : 1 / (n : ℝ) ^ β + 1 / (n : ℝ) ^ β = 2 / (n : ℝ) ^ β := by ring
  rw [htarget_eq]; linarith only [hs, hcompl_le, hE_eff_compl, h2_eq]

end LightSubgraph

end Papers.arxiv_2609_26162

end

end
