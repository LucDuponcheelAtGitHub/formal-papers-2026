module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph K. Miller, "A Formalization of the
   Mean-Field Derivation of the Vlasov Equation", arXiv:2607.08986 (v2),
   https://arxiv.org/abs/2607.08986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08986.NewtonFlow
import Mathlib.Analysis.ODE.Gronwall

/-!
# Characteristic Flows and Lagrangian Vlasov Solutions

This module constructs the global characteristic flow `charFlow` (`charX`, `charV`) of the
Vlasov vector field from Joseph K. Miller, *A Formalization of the Mean-Field Derivation of the
Vlasov Equation* (`arXiv:2607.08986v2`), proves exponential Lipschitz continuity, uniform linear
growth, and first-moment preservation along characteristic flows, shows that pushforwards along
characteristic flows solve the weak Vlasov equation via dominated differentiation under the
integral sign, and deduces that the $N$-particle empirical measure curve is a global Lagrangian
Vlasov solution.

## Main declarations

* `Papers.arxiv_2607_08986.charFlow`, `Papers.arxiv_2607_08986.charX`,
  `Papers.arxiv_2607_08986.charV`: global characteristic flow driven by a spatial marginal curve.
* `Papers.arxiv_2607_08986.continuousOn_uncurry_vlasovField`,
  `Papers.arxiv_2607_08986.continuous_uncurry_vlasovField`: joint continuity of the Vlasov
  vector field.
* `Papers.arxiv_2607_08986.isCharacteristicFlow_charFlow`,
  `Papers.arxiv_2607_08986.isCharacteristicFlowOn_charFlow`: ODE satisfaction globally and on
  $[0, T]$.
* `Papers.arxiv_2607_08986.dist_of_isCharacteristicFlowOn_le`,
  `Papers.arxiv_2607_08986.lipschitzWith_of_isCharacteristicFlowOn`,
  `Papers.arxiv_2607_08986.lipschitzWith_charFlow`,
  `Papers.arxiv_2607_08986.continuousOn_of_isCharacteristicFlowOn`,
  `Papers.arxiv_2607_08986.exists_norm_le_of_isCharacteristicFlowOn`: spatial Lipschitz,
  joint continuity, and linear growth estimates for characteristic flows.
* `Papers.arxiv_2607_08986.hasFiniteFirstMoment_map_of_isCharacteristicFlowOn`,
  `Papers.arxiv_2607_08986.hasFiniteFirstMoment_map_charFlow`: moment preservation under
  characteristic transport.
* `Papers.arxiv_2607_08986.isLagrangianVlasovSolutionOn_of_isCharacteristicFlowOn`:
  differentiation under the integral sign showing that characteristic pushforwards solve the
  weak and Lagrangian Vlasov equations.
* `Papers.arxiv_2607_08986.isLagrangianVlasovSolution_empiricalMeasureCurve`: every
  $N$-particle Newton empirical measure curve ($N > 0$) is a global Lagrangian Vlasov solution.
* `Papers.arxiv_2607_08986.isLagrangianVlasovSolution_newtonEmpiricalMeasureCurve`: the
  empirical measure curve `newtonEmpiricalMeasureCurve` of the unique global Cauchy–Lipschitz
  $N$-particle Newton solution ($N > 0$) is a global Lagrangian Vlasov solution directly from
  `[AssW W]` and initial particle data `(x₀, v₀)`.

## Source correspondence

* Section 1.3, Definition 1.2 (`\label{def:Lagrangian}`) and Section 3.3 lines 870–876 ->
  `charFlow`, `charX`, `charV`, `isCharacteristicFlow_charFlow`, `isCharacteristicFlowOn_charFlow`,
  `isLagrangianVlasovSolutionOn_of_isCharacteristicFlowOn`,
  `isLagrangianVlasovSolution_empiricalMeasureCurve`,
  `isLagrangianVlasovSolution_newtonEmpiricalMeasureCurve`
-/

public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_08986

/-- Pushforward of a probability measure along an a.e.-measurable map is a probability measure. -/
private theorem isProbabilityMeasure_map_of_aemeasurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : AEMeasurable f μ) : IsProbabilityMeasure (Measure.map f μ) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-! ### Characteristic Flow Construction and Properties -/

/-- The global characteristic flow $\Phi(t, z) = (X(t, z), V(t, z))$ of the Vlasov phase-space
vector field `vlasovField gradW ρ` starting from initial point $z$ at $t = 0$. -/
def charFlow {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  ODE.nonautFlowGlobal (vlasovField gradW ρ) 0 z t

/-- Unfolding lemma for `charFlow`. -/
theorem charFlow_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (t : ℝ) (z : PhaseSpace d) :
    charFlow gradW ρ t z = ODE.nonautFlowGlobal (vlasovField gradW ρ) 0 z t := by rfl

/-- Spatial position component $X(t, z)$ of `charFlow`. -/
def charX {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (t : ℝ) (z : PhaseSpace d) : PhysSpace d :=
  (charFlow gradW ρ t z).1

/-- Unfolding lemma for `charX`. -/
theorem charX_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (t : ℝ) (z : PhaseSpace d) :
    charX gradW ρ t z = (charFlow gradW ρ t z).1 := by rfl

/-- Velocity component $V(t, z)$ of `charFlow`. -/
def charV {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (t : ℝ) (z : PhaseSpace d) : PhysSpace d :=
  (charFlow gradW ρ t z).2

/-- Unfolding lemma for `charV`. -/
theorem charV_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (t : ℝ) (z : PhaseSpace d) :
    charV gradW ρ t z = (charFlow gradW ρ t z).2 := by rfl

/-- Reconstruction of `charFlow` from `(charX, charV)`. -/
@[simp]
theorem charFlow_eq_prod {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (t : ℝ) (z : PhaseSpace d) :
    (charX gradW ρ t z, charV gradW ρ t z) = charFlow gradW ρ t z :=
  Prod.ext rfl rfl

/-- Initial condition for `charFlow` at $t = 0$. -/
@[simp]
theorem charFlow_zero {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (z : PhaseSpace d) :
    charFlow gradW ρ 0 z = z :=
  ODE.nonautFlowGlobal_init (vlasovField gradW ρ) 0 z

/-- Initial condition for `charX` at $t = 0$. -/
@[simp]
theorem charX_zero {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (z : PhaseSpace d) :
    charX gradW ρ 0 z = z.1 := by simp [charX_def]

/-- Initial condition for `charV` at $t = 0$. -/
@[simp]
theorem charV_zero {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (z : PhaseSpace d) :
    charV gradW ρ 0 z = z.2 := by simp [charV_def]

/-- Joint continuity on $s \times \mathbb{R}^{2d}$ of `uncurry (vlasovField gradW ρ)`. -/
theorem continuousOn_uncurry_vlasovField {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {ρ : ℝ → Measure (PhysSpace d)} {s : Set ℝ}
    (hρ_prob : ∀ t ∈ s, IsProbabilityMeasure (ρ t))
    (h_cont : ∀ x, ContinuousOn (fun t ↦ convolveFunctionMeasure gradW (ρ t) x) s) :
    ContinuousOn (uncurry (vlasovField gradW ρ)) (s ×ˢ univ) := by
  rintro ⟨t₀, z₀⟩ ⟨ht₀, -⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ :=
    Metric.continuousWithinAt_iff.mp (h_cont z₀.1 t₀ ht₀) (ε / 2) (half_pos hε)
  let M : ℝ := max 1 (L : ℝ)
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  refine ⟨min δ₁ (ε / (2 * M)), lt_min hδ₁ (by positivity), ?_⟩
  rintro ⟨t, z⟩ ⟨ht, -⟩ hdist
  have : IsProbabilityMeasure (ρ t) := hρ_prob t ht
  have hlip := lipschitzWith_vlasovField_of_isProbabilityMeasure hL ρ t
  have ht_dist : dist t t₀ < δ₁ :=
    (le_max_left (dist t t₀) (dist z z₀)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hz_dist : dist z z₀ < ε / (2 * M) :=
    (le_max_right (dist t t₀) (dist z z₀)).trans_lt (hdist.trans_le (min_le_right _ _))
  have h_time : dist (vlasovField gradW ρ t z₀) (vlasovField gradW ρ t₀ z₀) < ε / 2 := by
    rw [vlasovField_def, vlasovField_def, Prod.dist_eq, dist_self, dist_neg_neg,
      max_eq_right dist_nonneg]
    exact hδ₁_bound ht ht_dist
  have h_space : dist (vlasovField gradW ρ t z) (vlasovField gradW ρ t z₀) < ε / 2 := by
    calc dist (vlasovField gradW ρ t z) (vlasovField gradW ρ t z₀)
        ≤ ↑(max 1 L) * dist z z₀ := hlip.dist_le_mul z z₀
      _ = M * dist z z₀ := by simp [M]
      _ < M * (ε / (2 * M)) := by gcongr
      _ = ε / 2 := by field_simp [hM_pos.ne']
  exact (dist_triangle _ _ _).trans_lt (add_lt_add h_space h_time) |>.trans_eq (add_halves ε)

/-- Joint continuity on $\mathbb{R} \times \mathbb{R}^{2d}$ of `uncurry (vlasovField gradW ρ)`. -/
theorem continuous_uncurry_vlasovField {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {ρ : ℝ → Measure (PhysSpace d)}
    (hρ_prob : ∀ t, IsProbabilityMeasure (ρ t))
    (h_cont : ∀ x, Continuous (fun t ↦ convolveFunctionMeasure gradW (ρ t) x)) :
    Continuous (uncurry (vlasovField gradW ρ)) := by
  rw [← continuousOn_univ, ← univ_prod_univ]
  exact continuousOn_uncurry_vlasovField hL (fun t _ ↦ hρ_prob t)
    (fun x ↦ (h_cont x).continuousOn)

/-- The constructed global characteristic flow `(charX, charV)` satisfies `IsCharacteristicFlow`
whenever $\rho_t$ is a probability measure at every time and the convolved force field is
continuous in $t$ for each $x$. -/
theorem isCharacteristicFlow_charFlow {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    (ρ : ℝ → Measure (PhysSpace d))
    (hρ_prob : ∀ t, IsProbabilityMeasure (ρ t))
    (h_cont : ∀ x, Continuous (fun t ↦ convolveFunctionMeasure gradW (ρ t) x)) :
    IsCharacteristicFlow gradW ρ (charX gradW ρ) (charV gradW ρ) := by
  have hF_cont := continuous_uncurry_vlasovField hL hρ_prob h_cont
  have hF_lip : ∀ t : ℝ, ∀ x y,
      ‖vlasovField gradW ρ t x - vlasovField gradW ρ t y‖ ≤ (max 1 (L : ℝ)) * ‖x - y‖ := by
    intro t x y
    have : IsProbabilityMeasure (ρ t) := hρ_prob t
    simpa only [dist_eq_norm, NNReal.coe_max, NNReal.coe_one] using
      (lipschitzWith_vlasovField_of_isProbabilityMeasure hL ρ t).dist_le_mul x y
  rw [isCharacteristicFlow_def]
  refine ⟨fun z ↦ ⟨charX_zero gradW ρ z, charV_zero gradW ρ z⟩, fun t z ↦ ?_, fun t z ↦ ?_⟩
  · have hd := (ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 z t).fst
    rw [vlasovField_def] at hd; exact hd
  · have hd := (ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 z t).snd
    rw [vlasovField_def] at hd; exact hd

/-- On $[0, T]$ ($0 \le T$), the constructed characteristic flow `(charX, charV)` satisfies
`IsCharacteristicFlowOn` whenever $\rho_t$ is a probability measure on $[0, T]$ and the convolved
force field is continuous on $[0, T]$ for each $x$. -/
theorem isCharacteristicFlowOn_charFlow {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    (ρ : ℝ → Measure (PhysSpace d)) {T : ℝ} (hT : 0 ≤ T)
    (hρ_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (ρ t))
    (h_cont : ∀ x, ContinuousOn (fun t ↦ convolveFunctionMeasure gradW (ρ t) x) (Set.Icc 0 T)) :
    IsCharacteristicFlowOn gradW ρ (charX gradW ρ) (charV gradW ρ) T := by
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hF_cont := continuousOn_uncurry_vlasovField hL hρ_prob h_cont
  have hF_lip : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y,
      ‖vlasovField gradW ρ t x - vlasovField gradW ρ t y‖ ≤ (max 1 (L : ℝ)) * ‖x - y‖ := by
    intro t ht x y
    have : IsProbabilityMeasure (ρ t) := hρ_prob t ht
    simpa only [dist_eq_norm, NNReal.coe_max, NNReal.coe_one] using
      (lipschitzWith_vlasovField_of_isProbabilityMeasure hL ρ t).dist_le_mul x y
  have hEq : ∀ z, ∀ s ∈ Set.Icc (0 : ℝ) T,
      charFlow gradW ρ s z = ODE.nonautFlow (vlasovField gradW ρ) 0 T 0 z s :=
    fun z s hs ↦ ODE.nonautFlowGlobal_eq_nonautFlow h0T hs hF_cont hF_lip z
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z,
      HasDerivWithinAt (fun s ↦ charFlow gradW ρ s z)
        (vlasovField gradW ρ t (charFlow gradW ρ t z)) (Set.Icc 0 T) t := by
    intro t ht z
    have hd := ODE.hasDerivWithinAt_nonautFlow h0T hF_cont hF_lip z ht
    rw [← hEq z t ht] at hd
    exact hd.congr (fun s hs ↦ hEq z s hs) (hEq z t ht)
  rw [isCharacteristicFlowOn_def]
  refine ⟨fun z ↦ ⟨charX_zero gradW ρ z, charV_zero gradW ρ z⟩,
    fun t ht z ↦ ?_, fun t ht z ↦ ?_⟩
  · have hd := (hderiv t ht z).fst; rw [vlasovField_def] at hd; exact hd
  · have hd := (hderiv t ht z).snd; rw [vlasovField_def] at hd; exact hd

/-- Any characteristic flow `(charX, charV)` on $[0, T]$ ($0 \le T$) driven by a curve of
probability measures $\rho_t$ is $\exp(\max(1, L) t)$-Lipschitz in the initial phase-space state
$z$ for every $t \in [0, T]$. -/
theorem dist_of_isCharacteristicFlowOn_le {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {ρ : ℝ → Measure (PhysSpace d)} {charX charV : ℝ → PhaseSpace d → PhysSpace d}
    {T : ℝ} (hflow : IsCharacteristicFlowOn gradW ρ charX charV T)
    (hρ_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (ρ t))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (z₁ z₂ : PhaseSpace d) :
    dist (charX t z₁, charV t z₁) (charX t z₂, charV t z₂) ≤
      dist z₁ z₂ * Real.exp ((max 1 (L : ℝ)) * t) := by
  let Φ : ℝ → PhaseSpace d → PhaseSpace d := fun s z ↦ (charX s z, charV s z)
  have hΦ_deriv : ∀ z, ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r ↦ Φ r z) (vlasovField gradW ρ s (Φ s z)) (Set.Icc 0 T) s :=
    fun z s hs ↦ hflow.hasDerivWithinAt hs z
  have hΦ_cont : ∀ z, ContinuousOn (fun r ↦ Φ r z) (Set.Icc 0 T) :=
    fun z s hs ↦ (hΦ_deriv z s hs).continuousWithinAt
  have hΦ_right : ∀ z, ∀ s ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (fun r ↦ Φ r z) (vlasovField gradW ρ s (Φ s z)) (Set.Ici s) s :=
    fun z s hs ↦ (hΦ_deriv z s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hv_lip : ∀ s ∈ Set.Ico (0 : ℝ) T,
      LipschitzOnWith (max 1 L) (vlasovField gradW ρ s) Set.univ := by
    intro s hs
    have : IsProbabilityMeasure (ρ s) := hρ_prob s (Ico_subset_Icc_self hs)
    exact (lipschitzWith_vlasovField_of_isProbabilityMeasure hL ρ s).lipschitzOnWith
  have h0 : dist (Φ 0 z₁) (Φ 0 z₂) ≤ dist z₁ z₂ := by
    simp only [Φ, hflow.init_eq, le_rfl]
  have hgr := dist_le_of_trajectories_ODE_of_mem hv_lip (hΦ_cont z₁) (hΦ_right z₁)
    (fun _ _ ↦ trivial) (hΦ_cont z₂) (hΦ_right z₂) (fun _ _ ↦ trivial) h0 t ht
  simpa only [Φ, sub_zero, NNReal.coe_max, NNReal.coe_one] using hgr

/-- Any characteristic flow `(charX, charV)` on $[0, T]$ is Lipschitz in the initial phase-space
state $z$ at every $t \in [0, T]$. -/
theorem lipschitzWith_of_isCharacteristicFlowOn {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {ρ : ℝ → Measure (PhysSpace d)} {charX charV : ℝ → PhaseSpace d → PhysSpace d}
    {T : ℝ} (hflow : IsCharacteristicFlowOn gradW ρ charX charV T)
    (hρ_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (ρ t))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    LipschitzWith (Real.toNNReal (Real.exp ((max 1 (L : ℝ)) * t)))
      (fun z ↦ (charX t z, charV t z)) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  exact dist_of_isCharacteristicFlowOn_le hL hflow hρ_prob ht z₁ z₂

/-- The constructed characteristic flow `charFlow gradW ρ t` is Lipschitz in the initial
phase-space position $z$ on $[0, T]$. -/
theorem lipschitzWith_charFlow {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    (ρ : ℝ → Measure (PhysSpace d)) {T : ℝ} (hT : 0 ≤ T)
    (hρ_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (ρ t))
    (h_cont : ∀ x, ContinuousOn (fun t ↦ convolveFunctionMeasure gradW (ρ t) x) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    LipschitzWith (Real.toNNReal (Real.exp ((max 1 (L : ℝ)) * t))) (charFlow gradW ρ t) :=
  lipschitzWith_of_isCharacteristicFlowOn hL
    (isCharacteristicFlowOn_charFlow hL ρ hT hρ_prob h_cont) hρ_prob ht

/-- Joint continuity on $[0, T] \times (\mathbb{R}^d \times \mathbb{R}^d)$ of any characteristic
flow `(charX, charV)` on $[0, T]$ driven by a curve of probability measures. -/
theorem continuousOn_of_isCharacteristicFlowOn {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {ρ : ℝ → Measure (PhysSpace d)} {charX charV : ℝ → PhaseSpace d → PhysSpace d}
    {T : ℝ} (hflow : IsCharacteristicFlowOn gradW ρ charX charV T)
    (hρ_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (ρ t)) :
    ContinuousOn (fun p : ℝ × PhaseSpace d ↦ (charX p.1 p.2, charV p.1 p.2))
      (Set.Icc 0 T ×ˢ Set.univ) := by
  rintro ⟨t₀, z₀⟩ ⟨ht₀, -⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.continuousWithinAt_iff.mp
    (hflow.hasDerivWithinAt ht₀ z₀).continuousWithinAt
    (ε / 2) (half_pos hε)
  let K : ℝ := Real.exp ((max 1 (L : ℝ)) * T)
  have hK_pos : 0 < K := Real.exp_pos _
  refine ⟨min δ₁ (ε / (2 * K)), lt_min hδ₁ (by positivity), ?_⟩
  rintro ⟨t, z⟩ ⟨ht, -⟩ hdist
  have ht_dist : dist t t₀ < δ₁ :=
    (le_max_left (dist t t₀) (dist z z₀)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hz_dist : dist z z₀ < ε / (2 * K) :=
    (le_max_right (dist t t₀) (dist z z₀)).trans_lt (hdist.trans_le (min_le_right _ _))
  have h_time : dist (charX t z₀, charV t z₀) (charX t₀ z₀, charV t₀ z₀) < ε / 2 :=
    hδ₁_bound ht ht_dist
  have h_space : dist (charX t z, charV t z) (charX t z₀, charV t z₀) < ε / 2 := by
    have hexp_le : Real.exp ((max 1 (L : ℝ)) * t) ≤ K :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (le_max_of_le_left zero_le_one))
    calc dist (charX t z, charV t z) (charX t z₀, charV t z₀)
        ≤ dist z z₀ * Real.exp ((max 1 (L : ℝ)) * t) :=
          dist_of_isCharacteristicFlowOn_le hL hflow hρ_prob ht z z₀
      _ ≤ dist z z₀ * K := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < (ε / (2 * K)) * K := by gcongr
      _ = ε / 2 := by field_simp [hK_pos.ne']
  exact (dist_triangle _ _ _).trans_lt (add_lt_add h_space h_time) |>.trans_eq (add_halves ε)

/-- Uniform linear growth bound on $[0, T]$ for any characteristic flow `(charX, charV)` driven by
a curve of probability measures. -/
theorem exists_norm_le_of_isCharacteristicFlowOn {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {ρ : ℝ → Measure (PhysSpace d)} {charX charV : ℝ → PhaseSpace d → PhysSpace d}
    {T : ℝ} (hflow : IsCharacteristicFlowOn gradW ρ charX charV T)
    (hρ_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (ρ t)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : PhaseSpace d,
      ‖(charX t z, charV t z)‖ ≤ C₀ + Real.exp ((max 1 (L : ℝ)) * T) * ‖z‖ := by
  have hcont0 : ContinuousOn (fun t ↦ (charX t 0, charV t 0)) (Set.Icc 0 T) :=
    fun t ht ↦ (hflow.hasDerivWithinAt ht 0).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont0
  refine ⟨max C 0, le_max_right C 0, fun t ht z ↦ ?_⟩
  have hlip := dist_of_isCharacteristicFlowOn_le hL hflow hρ_prob ht z 0
  rw [dist_zero_right] at hlip
  have hexp_le : Real.exp ((max 1 (L : ℝ)) * t) ≤ Real.exp ((max 1 (L : ℝ)) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (le_max_of_le_left zero_le_one))
  calc ‖(charX t z, charV t z)‖
      ≤ ‖(charX t 0, charV t 0)‖ + dist (charX t z, charV t z) (charX t 0, charV t 0) := by
        rw [dist_eq_norm]; exact norm_le_insert' _ _
    _ ≤ max C 0 + ‖z‖ * Real.exp ((max 1 (L : ℝ)) * t) :=
        add_le_add ((hC t ht).trans (le_max_left C 0)) hlip
    _ ≤ max C 0 + Real.exp ((max 1 (L : ℝ)) * T) * ‖z‖ := by
        rw [mul_comm ‖z‖]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg z))

/-- Pushing forward a phase-space measure $f_0 \in \mathcal{P}_1$ along a characteristic flow
`(charX t, charV t)` preserves `HasFiniteFirstMoment`. -/
theorem hasFiniteFirstMoment_map_of_isCharacteristicFlowOn {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {ρ : ℝ → Measure (PhysSpace d)} {charX charV : ℝ → PhaseSpace d → PhysSpace d}
    {T : ℝ} (hflow : IsCharacteristicFlowOn gradW ρ charX charV T)
    (hρ_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (ρ t))
    {f₀ : Measure (PhaseSpace d)} (hf₀ : HasFiniteFirstMoment f₀)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasFiniteFirstMoment (Measure.map (fun z ↦ (charX t z, charV t z)) f₀) := by
  have : IsProbabilityMeasure f₀ := hf₀.isProbabilityMeasure
  have hcont : Continuous (fun z ↦ (charX t z, charV t z)) :=
    (lipschitzWith_of_isCharacteristicFlowOn hL hflow hρ_prob ht).continuous
  have hmeas : Measurable (fun z ↦ (charX t z, charV t z)) := hcont.measurable
  rw [hasFiniteFirstMoment_iff]
  refine ⟨isProbabilityMeasure_map_of_aemeasurable hmeas.aemeasurable, ?_⟩
  have hsum_cont : Continuous (fun z : PhaseSpace d ↦ ‖z.1‖ + ‖z.2‖) :=
    (continuous_norm.comp continuous_fst).add (continuous_norm.comp continuous_snd)
  rw [integrable_map_measure hsum_cont.aestronglyMeasurable hmeas.aemeasurable]
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_le_of_isCharacteristicFlowOn hL hflow hρ_prob
  let K : ℝ := Real.exp ((max 1 (L : ℝ)) * T)
  have hdom : Integrable (fun z : PhaseSpace d ↦ 2 * C₀ + (2 * K) * ‖z‖) f₀ :=
    (integrable_const (2 * C₀)).add (hf₀.integrable_norm.const_mul (2 * K))
  refine hdom.mono' (hsum_cont.comp hcont).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hb := hC₀ t ht z
  simp only [Function.comp_apply,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hfst : ‖charX t z‖ ≤ ‖(charX t z, charV t z)‖ := le_max_left _ _
  have hsnd : ‖charV t z‖ ≤ ‖(charX t z, charV t z)‖ := le_max_right _ _
  linarith

/-- Pushing forward $f_0 \in \mathcal{P}_1$ along `charFlow gradW ρ t` preserves
`HasFiniteFirstMoment`. -/
theorem hasFiniteFirstMoment_map_charFlow {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    (ρ : ℝ → Measure (PhysSpace d)) {T : ℝ} (hT : 0 ≤ T)
    (hρ_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (ρ t))
    (h_cont : ∀ x, ContinuousOn (fun t ↦ convolveFunctionMeasure gradW (ρ t) x) (Set.Icc 0 T))
    {f₀ : Measure (PhaseSpace d)} (hf₀ : HasFiniteFirstMoment f₀)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasFiniteFirstMoment (Measure.map (charFlow gradW ρ t) f₀) :=
  hasFiniteFirstMoment_map_of_isCharacteristicFlowOn hL
    (isCharacteristicFlowOn_charFlow hL ρ hT hρ_prob h_cont) hρ_prob hf₀ ht

/-! ### Differentiation Under the Integral Sign and Lagrangian Vlasov Solutions -/

/-- Differentiation under the integral sign on a closed interval $[a, b]$. -/
private theorem hasDerivWithinAt_integral_of_dominated_Icc {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : ℝ → α → E} {a b : ℝ} {bound : α → ℝ}
    (hF_meas : ∀ s ∈ Set.Icc a b, AEStronglyMeasurable (F s) μ)
    (hF_int : ∀ s ∈ Set.Icc a b, Integrable (F s) μ)
    (hF'_meas : ∀ s ∈ Set.Icc a b, AEStronglyMeasurable (F' s) μ)
    (h_bound : ∀ s ∈ Set.Icc a b, ∀ z, ‖F' s z‖ ≤ bound z)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ z, ∀ s ∈ Set.Icc a b, HasDerivWithinAt (F · z) (F' s z) (Set.Icc a b) s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun s ↦ ∫ z, F s z ∂μ) (∫ z, F' t z ∂μ) (Set.Icc a b) t := by
  have hF'_int : Integrable (F' t) μ :=
    bound_integrable.mono' (hF'_meas t ht) (.of_forall (h_bound t ht))
  have hlip : ∀ z, ∀ s ∈ Set.Icc a b, ‖F s z - F t z‖ ≤ bound z * ‖s - t‖ := fun z s hs ↦
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun r hr ↦ h_diff z r hr)
      (fun r hr ↦ h_bound r hr z) (convex_Icc a b) ht hs
  have heq : ∀ᶠ s in 𝓝[Set.Icc a b] t,
      ‖s - t‖⁻¹ * ‖(∫ z, F s z ∂μ - ∫ z, F t z ∂μ) - (s - t) • ∫ z, F' t z ∂μ‖ =
        ‖∫ z, ‖s - t‖⁻¹ • (F s z - F t z - (s - t) • F' t z) ∂μ‖ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hint1 : Integrable (fun z ↦ F s z - F t z) μ := (hF_int s hs).sub (hF_int t ht)
    have hint2 : Integrable (fun z ↦ (s - t) • F' t z) μ := hF'_int.smul (s - t)
    have hsub1 : (∫ z, F s z ∂μ) - (∫ z, F t z ∂μ) = ∫ z, (F s z - F t z) ∂μ :=
      (integral_sub (hF_int s hs) (hF_int t ht)).symm
    have hsmul1 : (s - t) • (∫ z, F' t z ∂μ) = ∫ z, (s - t) • F' t z ∂μ :=
      (integral_smul (s - t) (F' t)).symm
    rw [hsub1, hsmul1, ← integral_sub hint1 hint2,
      ← norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg (s - t))),
      ← integral_smul ‖s - t‖⁻¹ (fun z ↦ F s z - F t z - (s - t) • F' t z)]
  rw [hasDerivWithinAt_iff_tendsto, tendsto_congr' heq, ← tendsto_zero_iff_norm_tendsto_zero,
    ← show (∫ z, ‖t - t‖⁻¹ • (F t z - F t z - (t - t) • F' t z) ∂μ) = 0 by simp]
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun z ↦ bound z + bound z)
    ?_ ?_ (bound_integrable.add bound_integrable) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (((hF_meas s hs).sub (hF_meas t ht)).sub ((hF'_meas t ht).const_smul (s - t))).const_smul
      ‖s - t‖⁻¹
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine .of_forall fun z ↦ ?_
    have hnn : 0 ≤ ‖s - t‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    calc ‖‖s - t‖⁻¹ • (F s z - F t z - (s - t) • F' t z)‖
        = ‖‖s - t‖⁻¹ • (F s z - F t z) - ‖s - t‖⁻¹ • ((s - t) • F' t z)‖ := by rw [smul_sub]
      _ ≤ ‖‖s - t‖⁻¹ • (F s z - F t z)‖ + ‖‖s - t‖⁻¹ • ((s - t) • F' t z)‖ := norm_sub_le _ _
      _ = ‖s - t‖⁻¹ * ‖F s z - F t z‖ + ‖s - t‖⁻¹ * (‖s - t‖ * ‖F' t z‖) := by
          rw [norm_smul_of_nonneg hnn, norm_smul_of_nonneg hnn, norm_smul]
      _ ≤ ‖s - t‖⁻¹ * (bound z * ‖s - t‖) + ‖s - t‖⁻¹ * (‖s - t‖ * bound z) := by
          gcongr
          · exact hlip z s hs
          · exact h_bound t ht z
      _ ≤ bound z + bound z := by
          have hb : 0 ≤ bound z := (norm_nonneg _).trans (h_bound t ht z)
          by_cases hst : ‖s - t‖ = 0
          · simp [hst, hb]
          · have h1 : ‖s - t‖⁻¹ * (bound z * ‖s - t‖) = bound z := by field_simp [hst]
            have h2 : ‖s - t‖⁻¹ * (‖s - t‖ * bound z) = bound z := by field_simp [hst]
            linarith
  · refine .of_forall fun z ↦ ?_
    have hd := hasDerivWithinAt_iff_tendsto.mp (h_diff z t ht)
    simp only [sub_self, norm_zero, inv_zero, zero_smul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hd.congr fun s ↦ (norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg (s - t))) _).symm

/-- Decomposition of the Fréchet derivative of a smooth phase-space test function $\varphi$. -/
private theorem fderiv_apply_eq_inner_gradX_gradV {d : ℕ}
    {φ : PhaseSpace d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {gradXφ gradVφ : PhaseSpace d → PhysSpace d}
    (hgradX : ∀ z, gradXφ z = gradient (fun x ↦ φ (x, z.2)) z.1)
    (hgradV : ∀ z, gradVφ z = gradient (fun v ↦ φ (z.1, v)) z.2)
    (z : PhaseSpace d) (dx dv : PhysSpace d) :
    fderiv ℝ φ z (dx, dv) = inner ℝ dx (gradXφ z) + inner ℝ dv (gradVφ z) := by
  have hdiff : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)).differentiableAt
  have hx : HasFDerivAt (fun x : PhysSpace d ↦ φ (x, z.2))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (PhysSpace d) (PhysSpace d))) z.1 :=
    hdiff.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  have hv : HasFDerivAt (fun v : PhysSpace d ↦ φ (z.1, v))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ (PhysSpace d) (PhysSpace d))) z.2 :=
    hdiff.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hgx : inner ℝ dx (gradXφ z) = fderiv ℝ φ z (dx, 0) := by
    rw [hgradX z, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hx.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hgv : inner ℝ dv (gradVφ z) = fderiv ℝ φ z (0, dv) := by
    rw [hgradV z, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hv.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [hgx, hgv, ← map_add]
  congr 1; ext <;> simp

/-- Continuity of the spatial gradient `gradXφ` of a smooth phase-space function $\varphi$. -/
private theorem continuous_gradX {d : ℕ} {φ : PhaseSpace d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {gradXφ : PhaseSpace d → PhysSpace d}
    (hgradX : ∀ z, gradXφ z = gradient (fun x ↦ φ (x, z.2)) z.1) :
    Continuous gradXφ := by
  have h1 : gradXφ = fun z ↦ (InnerProductSpace.toDual ℝ (PhysSpace d)).symm
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (PhysSpace d) (PhysSpace d))) := by
    ext z v
    have hdiff : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)).differentiableAt
    have hx : HasFDerivAt (fun x : PhysSpace d ↦ φ (x, z.2))
        ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (PhysSpace d) (PhysSpace d))) z.1 :=
      hdiff.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
    rw [hgradX z, gradient, hx.fderiv]
  rw [h1]
  exact (InnerProductSpace.toDual ℝ (PhysSpace d)).symm.continuous.comp
    ((ContinuousLinearMap.compL ℝ (PhysSpace d) (PhaseSpace d) ℝ).continuous.comp
      (hφ.continuous_fderiv (by simp)) |>.clm_apply continuous_const)

/-- Continuity of the velocity gradient `gradVφ` of a smooth phase-space function $\varphi$. -/
private theorem continuous_gradV {d : ℕ} {φ : PhaseSpace d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {gradVφ : PhaseSpace d → PhysSpace d}
    (hgradV : ∀ z, gradVφ z = gradient (fun v ↦ φ (z.1, v)) z.2) :
    Continuous gradVφ := by
  have h1 : gradVφ = fun z ↦ (InnerProductSpace.toDual ℝ (PhysSpace d)).symm
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ (PhysSpace d) (PhysSpace d))) := by
    ext z v
    have hdiff : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)).differentiableAt
    have hv : HasFDerivAt (fun v : PhysSpace d ↦ φ (z.1, v))
        ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ (PhysSpace d) (PhysSpace d))) z.2 :=
      hdiff.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
    rw [hgradV z, gradient, hv.fderiv]
  rw [h1]
  exact (InnerProductSpace.toDual ℝ (PhysSpace d)).symm.continuous.comp
    ((ContinuousLinearMap.compL ℝ (PhysSpace d) (PhaseSpace d) ℝ).continuous.comp
      (hφ.continuous_fderiv (by simp)) |>.clm_apply continuous_const)

/-- If a phase-space measure curve $f$ on $[0, T]$ ($0 \le T$) with $f(0) \in \mathcal{P}_1$ is
pushed forward by a characteristic flow `(charX, charV)` driven by $t \mapsto \rho_t =
(\pi_x)_\# f_t$, then $f$ is a windowed Lagrangian Vlasov solution on $[0, T]$ with finite first
moment at every $t \in [0, T]$. -/
theorem isLagrangianVlasovSolutionOn_of_isCharacteristicFlowOn {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {f : ℝ → Measure (PhaseSpace d)} {charX charV : ℝ → PhaseSpace d → PhysSpace d} {T : ℝ}
    (hflow : IsCharacteristicFlowOn gradW (fun t ↦ spatialMarginal (f t)) charX charV T)
    (hmap : ∀ t ∈ Set.Icc (0 : ℝ) T, f t = Measure.map (fun z ↦ (charX t z, charV t z)) (f 0))
    (hmeas : ∀ s ∈ Set.Icc (0 : ℝ) T, AEMeasurable (fun z ↦ (charX s z, charV s z)) (f 0))
    (hf₀ : HasFiniteFirstMoment (f 0)) :
    IsLagrangianVlasovSolutionOn gradW f T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t)) := by
  let ρ : ℝ → Measure (PhysSpace d) := fun s ↦ spatialMarginal (f s)
  let Φ : ℝ → PhaseSpace d → PhaseSpace d := fun s z ↦ (charX s z, charV s z)
  have : IsProbabilityMeasure (f 0) := hf₀.isProbabilityMeasure
  have hρ_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (ρ t) := by
    intro t ht
    have : IsProbabilityMeasure (f t) := by
      rw [hmap t ht]; exact isProbabilityMeasure_map_of_aemeasurable (hmeas t ht)
    change IsProbabilityMeasure (spatialMarginal (f t))
    rw [spatialMarginal_def]
    exact isProbabilityMeasure_map_of_aemeasurable measurable_fst.aemeasurable
  have hmom : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t) := by
    intro t ht; rw [hmap t ht]
    exact hasFiniteFirstMoment_map_of_isCharacteristicFlowOn hL hflow hρ_prob hf₀ ht
  refine ⟨(isLagrangianVlasovSolutionOn_def gradW f T).mpr
    ⟨(isVlasovSolutionOn_def gradW f T).mpr ?_, charX, charV, hflow, hmap, hmeas⟩, hmom⟩
  intro φ hφ hsupp gradXφ gradVφ hgradX hgradV
  rw [weakEvolutionEqOn_def]
  intro t ht
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_le_of_isCharacteristicFlowOn hL hflow hρ_prob
  let M : ℝ := max 1 (L : ℝ)
  have hM_nn : 0 ≤ M := le_max_of_le_left zero_le_one
  let K : ℝ := Real.exp (M * T)
  have hΦ_cont : ∀ s ∈ Set.Icc (0 : ℝ) T, Continuous (Φ s) :=
    fun s hs ↦ (lipschitzWith_of_isCharacteristicFlowOn hL hflow hρ_prob hs).continuous
  have hΦ_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, Measurable (Φ s) :=
    fun s hs ↦ (hΦ_cont s hs).measurable
  have hconv0_le : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖convolveFunctionMeasure gradW (ρ s) 0‖ ≤
        ‖gradW 0‖ + (L : ℝ) * (C₀ + K * ∫ z, ‖z‖ ∂(f 0)) := by
    intro s hs
    have : IsProbabilityMeasure (ρ s) := hρ_prob s hs
    have hρs_int : Integrable (fun y : PhysSpace d ↦ ‖y‖) (ρ s) :=
      (hmom s hs).integrable_norm_spatialMarginal
    have hint := integrable_sub_of_lipschitzWith hL hρs_int 0
    have hdom : Integrable (fun y : PhysSpace d ↦ ‖gradW 0‖ + (L : ℝ) * ‖y‖) (ρ s) :=
      (integrable_const ‖gradW 0‖).add (hρs_int.const_mul (L : ℝ))
    have h1 : ‖convolveFunctionMeasure gradW (ρ s) 0‖ ≤
        ‖gradW 0‖ + (L : ℝ) * ∫ y, ‖y‖ ∂(ρ s) := by
      rw [convolveFunctionMeasure_def]
      calc ‖∫ y, gradW (0 - y) ∂(ρ s)‖
          ≤ ∫ y, ‖gradW (0 - y)‖ ∂(ρ s) := norm_integral_le_integral_norm _
        _ ≤ ∫ y, (‖gradW 0‖ + (L : ℝ) * ‖y‖) ∂(ρ s) :=
            integral_mono hint.norm hdom fun y ↦ by
              simpa using norm_sub_le_of_lipschitzWith hL 0 y
        _ = ‖gradW 0‖ + (L : ℝ) * ∫ y, ‖y‖ ∂(ρ s) := by
            rw [integral_add (integrable_const _) (hρs_int.const_mul _), integral_const,
              integral_const_mul]; simp [Measure.real]
    have h2 : ∫ y, ‖y‖ ∂(ρ s) ≤ C₀ + K * ∫ z, ‖z‖ ∂(f 0) := by
      have hmap_ρ : ρ s = Measure.map (charX s) (f 0) := by
        change spatialMarginal (f s) = Measure.map (charX s) (f 0)
        rw [spatialMarginal_def, hmap s hs, Measure.map_map measurable_fst (hΦ_meas s hs)]; rfl
      have hdom_z : Integrable (fun z : PhaseSpace d ↦ C₀ + K * ‖z‖) (f 0) :=
        (integrable_const C₀).add (hf₀.integrable_norm.const_mul K)
      have hint_charX : Integrable (fun z ↦ ‖charX s z‖) (f 0) :=
        hdom_z.mono' (hΦ_meas s hs).fst.norm.aestronglyMeasurable (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (le_max_left ‖charX s z‖ ‖charV s z‖).trans (hC₀ s hs z))
      rw [hmap_ρ, integral_map (hΦ_meas s hs).fst.aemeasurable continuous_norm.aestronglyMeasurable]
      calc ∫ z, ‖charX s z‖ ∂(f 0)
          ≤ ∫ z, (C₀ + K * ‖z‖) ∂(f 0) :=
            integral_mono hint_charX hdom_z fun z ↦ (le_max_left _ _).trans (hC₀ s hs z)
        _ = C₀ + K * ∫ z, ‖z‖ ∂(f 0) := by
            rw [integral_add (integrable_const _) (hf₀.integrable_norm.const_mul _),
              integral_const, integral_const_mul]; simp [Measure.real]
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L)))
  obtain ⟨Bφ, hBφ_nn, hBφ⟩ : ∃ Bφ : ℝ, 0 ≤ Bφ ∧ ∀ w, ‖fderiv ℝ φ w‖ ≤ Bφ := by
    obtain ⟨C', hC'⟩ :=
      (hsupp.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
    exact ⟨max C' 0, le_max_right C' 0, fun w ↦ (hC' w).trans (le_max_left C' 0)⟩
  let C₁ : ℝ := ‖gradW 0‖ + (L : ℝ) * (C₀ + K * ∫ z, ‖z‖ ∂(f 0))
  let F : ℝ → PhaseSpace d → ℝ := fun s z ↦ φ (Φ s z)
  let F' : ℝ → PhaseSpace d → ℝ := fun s z ↦
    inner ℝ (charV s z) (gradXφ (Φ s z)) -
      inner ℝ (convolveFunctionMeasure gradW (ρ s) (charX s z)) (gradVφ (Φ s z))
  let bound : PhaseSpace d → ℝ := fun z ↦ Bφ * (C₁ + M * (C₀ + K * ‖z‖))
  have hφ_cont : Continuous φ := hφ.continuous
  obtain ⟨Mφ, hMφ⟩ := hsupp.exists_bound_of_continuous hφ_cont
  have hF_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (F s) (f 0) :=
    fun s hs ↦ (hφ_cont.comp (hΦ_cont s hs)).aestronglyMeasurable
  have hF_int : ∀ s ∈ Set.Icc (0 : ℝ) T, Integrable (F s) (f 0) :=
    fun s hs ↦ (integrable_const Mφ).mono' (hF_meas s hs) (.of_forall fun z ↦ hMφ (Φ s z))
  have hF'_eq : ∀ s z, F' s z = fderiv ℝ φ (Φ s z) (vlasovField gradW ρ s (Φ s z)) := by
    intro s z; dsimp [F']
    rw [vlasovField_def, fderiv_apply_eq_inner_gradX_gradV hφ hgradX hgradV (Φ s z) (charV s z)
      (-convolveFunctionMeasure gradW (ρ s) (charX s z)), inner_neg_left, sub_eq_add_neg]
  have hρ_lip : ∀ s ∈ Set.Icc (0 : ℝ) T, LipschitzWith (max 1 L) (vlasovField gradW ρ s) := by
    intro s hs; have : IsProbabilityMeasure (ρ s) := hρ_prob s hs
    exact lipschitzWith_vlasovField_of_isProbabilityMeasure hL ρ s
  have hF'_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (F' s) (f 0) := by
    intro s hs
    have h1 : Continuous fun z ↦ fderiv ℝ φ (Φ s z) :=
      (hφ.continuous_fderiv (by simp)).comp (hΦ_cont s hs)
    have h2 : Continuous fun z ↦ vlasovField gradW ρ s (Φ s z) :=
      (hρ_lip s hs).continuous.comp (hΦ_cont s hs)
    rw [funext (hF'_eq s)]; exact (h1.clm_apply h2).aestronglyMeasurable
  have h_bound : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ z, ‖F' s z‖ ≤ bound z := by
    intro s hs z; rw [hF'_eq s z]
    have hv_norm : ‖vlasovField gradW ρ s (Φ s z)‖ ≤ C₁ + M * (C₀ + K * ‖z‖) := by
      have hlip_0 := (hρ_lip s hs).dist_le_mul (Φ s z) 0
      rw [dist_zero_right] at hlip_0
      have hv0 : ‖vlasovField gradW ρ s 0‖ ≤ C₁ := by
        rw [vlasovField_def, Prod.fst_zero, Prod.snd_zero, Prod.norm_mk, norm_zero, norm_neg,
          max_eq_right (norm_nonneg _)]
        exact hconv0_le s hs
      calc ‖vlasovField gradW ρ s (Φ s z)‖
          ≤ ‖vlasovField gradW ρ s 0‖ +
            dist (vlasovField gradW ρ s (Φ s z)) (vlasovField gradW ρ s 0) := by
            rw [dist_eq_norm]; exact norm_le_insert' _ _
        _ ≤ C₁ + M * ‖Φ s z‖ := add_le_add hv0 (by simpa [M] using hlip_0)
        _ ≤ C₁ + M * (C₀ + K * ‖z‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC₀ s hs z) hM_nn)
    exact ((fderiv ℝ φ (Φ s z)).le_opNorm _).trans
      (mul_le_mul (hBφ (Φ s z)) hv_norm (norm_nonneg _) hBφ_nn)
  have bound_integrable : Integrable bound (f 0) :=
    ((integrable_const C₁).add
      (((integrable_const C₀).add (hf₀.integrable_norm.const_mul K)).const_mul M)).const_mul Bφ
  have h_diff : ∀ z, ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (F · z) (F' s z) (Set.Icc 0 T) s := by
    intro z s hs; rw [hF'_eq s z]
    exact (((hφ.differentiable (by simp)).differentiableAt).hasFDerivAt).comp_hasDerivWithinAt s
      (hflow.hasDerivWithinAt hs z)
  have hmain := hasDerivWithinAt_integral_of_dominated_Icc hF_meas hF_int hF'_meas h_bound
    bound_integrable h_diff ht
  have hcongr_lhs : ∀ s ∈ Set.Icc (0 : ℝ) T, ∫ z, φ z ∂(f s) = ∫ z, F s z ∂(f 0) := fun s hs ↦ by
    rw [hmap s hs, integral_map (hΦ_meas s hs).aemeasurable hφ_cont.aestronglyMeasurable]
  have hcongr_rhs : ∫ z, F' t z ∂(f 0) =
      (∫ z, (inner ℝ z.2 (gradXφ z) -
        inner ℝ (convolveFunctionMeasure gradW (spatialMarginal (f t)) z.1) (gradVφ z)) ∂(f t)) +
        0 := by
    rw [add_zero]
    have hg_cont : Continuous (fun z : PhaseSpace d ↦
        inner ℝ z.2 (gradXφ z) -
          inner ℝ (convolveFunctionMeasure gradW (ρ t) z.1) (gradVφ z)) := by
      have : IsProbabilityMeasure (ρ t) := hρ_prob t ht
      have hconv_cont : Continuous (fun z : PhaseSpace d ↦
          convolveFunctionMeasure gradW (ρ t) z.1) :=
        (lipschitzWith_convolveFunctionMeasure_of_isProbabilityMeasure
          hL (ρ t)).continuous.comp continuous_fst
      exact (continuous_snd.inner (continuous_gradX hφ hgradX)).sub
        (hconv_cont.inner (continuous_gradV hφ hgradV))
    change ∫ z, F' t z ∂(f 0) =
      ∫ z, (inner ℝ z.2 (gradXφ z) -
        inner ℝ (convolveFunctionMeasure gradW (ρ t) z.1) (gradVφ z)) ∂(f t)
    rw [hmap t ht, integral_map (hΦ_meas t ht).aemeasurable hg_cont.aestronglyMeasurable]
  rw [← hcongr_rhs]
  exact hmain.congr hcongr_lhs (hcongr_lhs t ht)

/-! ### Empirical Measure Curve Is a Global Lagrangian Vlasov Solution -/

/-- Pushforward of a finite sum of Dirac measures along a measurable map. -/
private theorem map_finset_sum_dirac' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) {ι : Type*} (s : Finset ι) (p : ι → α) :
    Measure.map f (∑ i ∈ s, Measure.dirac (p i)) = ∑ i ∈ s, Measure.dirac (f (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf,
      Measure.map_dirac' hf, ih]

/-- For any $N > 0$ and any solution $(X, V)$ of the $N$-particle Newton system under `AssW W`,
the empirical measure curve `empiricalMeasureCurve N X V` is a global Lagrangian Vlasov solution. -/
theorem isLagrangianVlasovSolution_empiricalMeasureCurve {d : ℕ} {N : ℕ} (hN : 0 < N)
    (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    {L : NNReal} (hL : LipschitzWith L gradW)
    {X V : ℝ → Fin N → PhysSpace d} (hSol : IsNewtonSolution N gradW X V) :
    IsLagrangianVlasovSolution gradW (empiricalMeasureCurve N X V) := by
  rcases (isNewtonSolution_def N gradW X V).mp hSol with ⟨hSolX, hSolV⟩
  let μ : ℝ → Measure (PhaseSpace d) := empiricalMeasureCurve N X V
  let ρ : ℝ → Measure (PhysSpace d) := fun t ↦ spatialMarginal (μ t)
  have hρ_prob : ∀ t, IsProbabilityMeasure (ρ t) := fun t ↦ by
    change IsProbabilityMeasure (spatialMarginal (empiricalMeasureCurve N X V t))
    rw [empiricalMeasureCurve_apply]
    exact
      (hasFiniteFirstMoment_empiricalMeasure hN (X t) (V t)).isProbabilityMeasure_spatialMarginal
  have hX_cont : ∀ j : Fin N, Continuous (fun t ↦ X t j) :=
    fun j ↦ continuous_iff_continuousAt.mpr fun t ↦ (hSolX t j).continuousAt
  have h_cont : ∀ x, Continuous (fun t ↦ convolveFunctionMeasure gradW (ρ t) x) := by
    intro x
    have hfun : (fun t ↦ convolveFunctionMeasure gradW (ρ t) x) =
        fun t ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, gradW (x - X t j) :=
      funext fun t ↦ by
        change convolveFunctionMeasure gradW
          (spatialMarginal (empiricalMeasureCurve N X V t)) x = _
        rw [empiricalMeasureCurve_apply,
          convolveFunctionMeasure_spatialMarginal_empiricalMeasure N gradW (X t) (V t) x]
    rw [hfun]
    have hsum : Continuous (fun t ↦ ∑ j : Fin N, gradW (x - X t j)) := by
      classical
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hL.continuous.comp (continuous_const.sub (hX_cont a))).add ih
    exact hsum.const_smul (N : ℝ)⁻¹
  have hflow : IsCharacteristicFlow gradW ρ (charX gradW ρ) (charV gradW ρ) :=
    isCharacteristicFlow_charFlow hL ρ hρ_prob h_cont
  have hF_cont := continuous_uncurry_vlasovField hL hρ_prob h_cont
  have hF_lip : ∀ t : ℝ, ∀ z₁ z₂,
      ‖vlasovField gradW ρ t z₁ - vlasovField gradW ρ t z₂‖ ≤ (max 1 (L : ℝ)) * ‖z₁ - z₂‖ := by
    intro t z₁ z₂
    have : IsProbabilityMeasure (ρ t) := hρ_prob t
    simpa only [dist_eq_norm, NNReal.coe_max, NNReal.coe_one] using
      (lipschitzWith_vlasovField_of_isProbabilityMeasure hL ρ t).dist_le_mul z₁ z₂
  have hgradW0 : gradW 0 = 0 := by rw [hgradW 0, AssW.gradient_zero W]
  have htraj : ∀ (i : Fin N) (t : ℝ),
      (X t i, V t i) = charFlow gradW ρ t (X 0 i, V 0 i) := by
    intro i t
    refine ODE.eq_nonautFlowGlobal_of_hasDerivAt (γ := fun s ↦ (X s i, V s i))
      hF_cont hF_lip rfl (fun s ↦ ?_) t
    have hforce : (-(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (X s i - X s j)) =
        -convolveFunctionMeasure gradW (ρ s) (X s i) := by
      have hdiag : (∑ j : Fin N, gradW (X s i - X s j)) =
          ∑ j ∈ Finset.univ.erase i, gradW (X s i - X s j) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ gradW (X s i - X s j))
          (Finset.mem_univ i), sub_self, hgradW0, zero_add]
      change _ = -convolveFunctionMeasure gradW
        (spatialMarginal (empiricalMeasureCurve N X V s)) (X s i)
      rw [empiricalMeasureCurve_apply,
        convolveFunctionMeasure_spatialMarginal_empiricalMeasure, hdiag, neg_smul]
    rw [vlasovField_def, ← hforce]
    exact (hSolX s i).prodMk (hSolV s i)
  have hΦ_meas : ∀ t : ℝ, Measurable (charFlow gradW ρ t) := by
    intro t
    let a : ℝ := min 0 t
    let b : ℝ := max 0 t
    have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨min_le_left 0 t, le_max_left 0 t⟩
    have ht_mem : t ∈ Set.Icc a b := ⟨min_le_right 0 t, le_max_right 0 t⟩
    have hlip : LipschitzWith (Real.toNNReal (Real.exp ((max 1 (L : ℝ)) * |t - 0|)))
        (charFlow gradW ρ t) := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm, charFlow, charFlow,
        ODE.nonautFlowGlobal_eq_nonautFlow h0_mem ht_mem hF_cont.continuousOn
          (fun τ _ ↦ hF_lip τ) z₁,
        ODE.nonautFlowGlobal_eq_nonautFlow h0_mem ht_mem hF_cont.continuousOn
          (fun τ _ ↦ hF_lip τ) z₂]
      exact ODE.dist_nonautFlow_self_le h0_mem ht_mem hF_cont.continuousOn
        (fun τ _ ↦ hF_lip τ) z₁ z₂
    exact hlip.continuous.measurable
  rw [isLagrangianVlasovSolution_def]
  refine ⟨empiricalMeasureSolvesVlasov N W gradW hgradW X V hSol,
    charX gradW ρ, charV gradW ρ, hflow, fun t ↦ ?_, fun s ↦ (hΦ_meas s).aemeasurable⟩
  have hfun : (fun z ↦ (charX gradW ρ t z, charV gradW ρ t z)) = charFlow gradW ρ t :=
    funext (charFlow_eq_prod gradW ρ t)
  rw [hfun, empiricalMeasureCurve_apply, empiricalMeasureCurve_apply, empiricalMeasure_def,
    empiricalMeasure_def, Measure.map_smul,
    map_finset_sum_dirac' (hΦ_meas t) Finset.univ (fun i : Fin N ↦ (X 0 i, V 0 i))]
  · simp only [← htraj _ t]
  · exact (hΦ_meas t).aemeasurable

/-- For any $N > 0$, potential $W$ satisfying `AssW W`, and initial particle positions and
velocities $(x_0, v_0)$, the empirical measure curve of the unique global Cauchy–Lipschitz
$N$-particle Newton solution (`newtonEmpiricalMeasureCurve`) is a global Lagrangian Vlasov
solution. -/
theorem isLagrangianVlasovSolution_newtonEmpiricalMeasureCurve {d : ℕ} {N : ℕ} (hN : 0 < N)
    (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (x₀ v₀ : Fin N → PhysSpace d) :
    IsLagrangianVlasovSolution gradW (newtonEmpiricalMeasureCurve N gradW x₀ v₀) := by
  obtain ⟨L, hL_grad⟩ := AssW.exists_lipschitzWith_gradient W
  have hL : LipschitzWith L gradW := by
    rwa [show gradW = gradient W from funext hgradW]
  have heq : newtonEmpiricalMeasureCurve N gradW x₀ v₀ =
      empiricalMeasureCurve N (newtonX N gradW x₀ v₀) (newtonV N gradW x₀ v₀) :=
    funext (newtonEmpiricalMeasureCurve_def N gradW x₀ v₀)
  rw [heq]
  exact isLagrangianVlasovSolution_empiricalMeasureCurve hN W gradW hgradW hL
    (isNewtonSolution_newtonFlow N hL x₀ v₀)

end Papers.arxiv_2607_08986

end
